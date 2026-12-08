/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import LeanForControl.Analysis.FixedPoint
public import LeanForControl.MatrixAlgebra.PosDef
public import LeanForControl.MatrixAlgebra.Spectrum
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Examples: the Thompson metric on positive definite matrices

A result the rest of the library does not use (no blueprint nodes).  `lambdaMin` is the
smallest real eigenvalue, next to the library's `lambdaMax`.

The **Thompson distance** between real positive definite matrices,
`thompsonDist X Y = log max {λ_max(X⁻¹Y), λ_max(Y⁻¹X)}`, and the metric space
`PosDefThompson n` of positive definite `n × n` matrices with this distance.  The Loewner order
`A ≤ B ↔ B - A ⪰ 0` is Mathlib's (`open scoped MatrixOrder`).  The distance

* has the order-interval description `d_T(X, Y) ≤ r ↔ e^{-r} Y ≤ X ≤ e^r Y`;
* is invariant under inversion and congruence `X ↦ M X Mᵀ`, `M` invertible;
* contracts under translations `X ↦ X + S`, `S ⪰ 0`;

and the space is complete.  As an application, the linear-fractional Riccati map
`P ↦ M (P⁻¹ + Q₀)⁻¹ Mᵀ + Q₁` is a contraction, and the discrete algebraic Riccati equation has a
unique positive definite solution, the limit of the Riccati iteration from any positive definite
start.  The Riccati map `riccatiMap M Q₀ Q₁` asks only `Q₀ ⪰ 0` and `Q₁ ≻ 0`, so the same map
serves the discrete algebraic Riccati equation, where `Q₀ = B R⁻¹ Bᵀ` may be singular.
-/

@[expose] public section

open Set Filter Topology Function
open scoped NNReal MatrixOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `λ_min(S)`: the smallest real eigenvalue of `S`, the infimum of its real spectrum (`0` if it
has none).  For a symmetrizable `S` the spectrum is real, and this is its smallest eigenvalue. -/
noncomputable def lambdaMin (S : Matrix n n ℝ) : ℝ :=
  sInf (spectrum ℝ S)

/-! ## Eigenvalue bounds in the Loewner order -/

omit [DecidableEq n] in
/- Proof sketch: $B - A \succeq 0$ gives $v^{\top} (B - A) v \ge 0$. -/
/-- The Loewner order compares quadratic forms: `A ≤ B` gives `vᵀ A v ≤ vᵀ B v`. -/
theorem dotProduct_mulVec_le_of_le {A B : Matrix n n ℝ}
    (h : A ≤ B)
    (v : n → ℝ) :
    v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v) := by
  have := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg v
  rwa [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] at this

omit [DecidableEq n] in
/- Proof sketch: $B - A$ is symmetric with $v^{\top} (B - A) v \ge 0$ for all $v$. -/
/-- Symmetric matrices are ordered by their quadratic forms: `vᵀ A v ≤ vᵀ B v` for all `v` gives
`A ≤ B`. -/
theorem le_of_dotProduct_mulVec_le {A B : Matrix n n ℝ}
    (hA : A.IsHermitian)
    (hB : B.IsHermitian)
    (h : ∀ v, v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v)) :
    A ≤ B :=
  Matrix.le_iff.mpr <| .of_dotProduct_mulVec_nonneg (hB.sub hA) fun v => by
    rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg]
    exact h v

/- Proof sketch: With $S = Y^{1/2}$, $Y^{-1} X = S^{-1} Z S$ for the symmetric matrix $Z = S^{-1} X
S^{-1}$, so the two have the same spectrum. The eigenvalues of $Z$ are at most $t$ if and only if
$Z \preceq t I$, and the congruence by $S$ turns this into $X \preceq t Y$. -/
/-- For `Y ≻ 0` and symmetric `X`, every real eigenvalue of `Y⁻¹ X` is at most `t` if and only if
`X ≤ t Y`. -/
theorem forall_mem_spectrum_inv_mul_le_iff {X Y : Matrix n n ℝ}
    (hX : X.IsHermitian)
    (hY : Y.PosDef)
    (t : ℝ) :
    (∀ μ ∈ spectrum ℝ (Y⁻¹ * X), μ ≤ t) ↔ X ≤ t • Y := by
  obtain ⟨S, hSu, hSh, rfl⟩ : ∃ S : Matrix n n ℝ, IsUnit S ∧ star S = S ∧ S * S = Y :=
    ⟨CFC.sqrt Y, hY.isStrictlyPositive.isUnit_cfcSqrt, (CFC.sqrt_nonneg Y).isSelfAdjoint,
      CFC.sqrt_mul_sqrt_self Y hY.posSemidef.nonneg⟩
  have hdet := (isUnit_iff_isUnit_det S).mp hSu
  have hSi : S⁻¹ᴴ = S⁻¹ := by rw [conjTranspose_nonsing_inv, ← star_eq_conjTranspose, hSh]
  -- `Z = S⁻¹ X S⁻¹` is symmetric and similar to `(S S)⁻¹ X`
  have hZ : (S⁻¹ * X * S⁻¹).IsHermitian := by
    have := isHermitian_conjTranspose_mul_mul S⁻¹ hX
    rwa [hSi] at this
  have hspec : spectrum ℝ ((S * S)⁻¹ * X) = spectrum ℝ (S⁻¹ * X * S⁻¹) := by
    rw [← spectrum.units_conjugate' (u := hSu.unit) (a := S⁻¹ * X * S⁻¹)]
    simp [Matrix.mul_inv_rev, Matrix.mul_assoc, nonsing_inv_mul _ hdet]
  have hcongr : t • (S * S) - X = star S * (t • 1 - S⁻¹ * X * S⁻¹) * S := by
    simp [hSh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, nonsing_inv_mul _ hdet,
      mul_nonsing_inv_cancel_left _ _ hdet]
  rw [hspec, ← le_algebraMap_iff_spectrum_le hZ.isSelfAdjoint, Algebra.algebraMap_eq_smul_one,
    Matrix.le_iff, Matrix.le_iff, hcongr, Matrix.IsUnit.posSemidef_star_left_conjugate_iff hSu]

/- Proof sketch: Apply `forall_mem_spectrum_inv_mul_le_iff` to $-X$ and $-t$; the spectrum of
$-Y^{-1} X$ is the negative of that of $Y^{-1} X$. -/
/-- For `Y ≻ 0` and symmetric `X`, every real eigenvalue of `Y⁻¹ X` is at least `t` if and only if
`t Y ≤ X`. -/
theorem forall_mem_spectrum_inv_mul_ge_iff {X Y : Matrix n n ℝ}
    (hX : X.IsHermitian)
    (hY : Y.PosDef)
    (t : ℝ) :
    (∀ μ ∈ spectrum ℝ (Y⁻¹ * X), t ≤ μ) ↔ t • Y ≤ X := by
  rw [← neg_le_neg_iff, ← neg_smul, ← forall_mem_spectrum_inv_mul_le_iff hX.neg hY,
    Matrix.mul_neg, ← spectrum.neg_eq]
  exact ⟨fun h μ hμ => by linarith [h (-μ) hμ], fun h μ hμ => by
    linarith [h (-μ) (by simpa using hμ)]⟩

/- Proof sketch: The eigenvalues of $S$ are at most $\lambda_{\max}(S)$
(`forall_mem_spectrum_inv_mul_le_iff` with $Y = I$, in its continuous functional calculus form). -/
/-- A symmetric matrix lies below its largest eigenvalue: `S ≤ λ_max(S) I`. -/
theorem le_lambdaMax_smul_one {S : Matrix n n ℝ}
    (hS : S.IsHermitian) :
    S ≤ lambdaMax S • 1 := by
  rw [← Algebra.algebraMap_eq_smul_one, le_algebraMap_iff_spectrum_le hS.isSelfAdjoint]
  exact fun μ hμ => S.le_lambdaMax hμ

/- Proof sketch: $S \preceq \lambda_{\max}(S) I \preceq c I$ (`le_lambdaMax_smul_one`). -/
/-- A symmetric matrix lies below every upper bound of its largest eigenvalue:
`λ_max(S) ≤ c` gives `S ≤ c I`. -/
theorem le_smul_one_of_lambdaMax_le {S : Matrix n n ℝ} {c : ℝ}
    (hS : S.IsHermitian)
    (h : lambdaMax S ≤ c) :
    S ≤ c • 1 :=
  (le_lambdaMax_smul_one hS).trans (smul_le_smul_of_nonneg_right h zero_le_one)

/- Proof sketch: The eigenvalues of $S$ are at least $\lambda_{\min}(S)$. -/
/-- A symmetric matrix lies above its smallest eigenvalue: `λ_min(S) I ≤ S`. -/
theorem lambdaMin_smul_one_le {S : Matrix n n ℝ}
    (hS : S.IsHermitian) :
    lambdaMin S • 1 ≤ S := by
  rw [← Algebra.algebraMap_eq_smul_one, algebraMap_le_iff_le_spectrum hS.isSelfAdjoint]
  exact fun μ hμ => csInf_le S.finite_real_spectrum.bddBelow hμ

/- Proof sketch: The spectrum of a positive semidefinite matrix is nonnegative. -/
/-- The largest eigenvalue of a positive semidefinite matrix is nonnegative. -/
theorem lambdaMax_nonneg {S : Matrix n n ℝ}
    (hS : S.PosSemidef) :
    0 ≤ lambdaMax S :=
  Real.sSup_nonneg fun _ hμ => (posSemidef_iff_isHermitian_and_spectrum_nonneg.mp hS).2 hμ

/- Proof sketch: The spectrum of a positive semidefinite matrix is nonnegative. -/
/-- The smallest eigenvalue of a positive semidefinite matrix is nonnegative. -/
theorem lambdaMin_nonneg {S : Matrix n n ℝ}
    (hS : S.PosSemidef) :
    0 ≤ lambdaMin S :=
  Real.sInf_nonneg fun _ hμ => (posSemidef_iff_isHermitian_and_spectrum_nonneg.mp hS).2 hμ

/- Proof sketch: The spectrum is finite and nonempty, so its infimum is an eigenvalue, and the
eigenvalues of a positive definite matrix are positive. -/
/-- The smallest eigenvalue of a positive definite matrix is positive. -/
theorem lambdaMin_pos [Nonempty n] {S : Matrix n n ℝ}
    (hS : S.PosDef) :
    0 < lambdaMin S :=
  hS.isStrictlyPositive.spectrum_pos <| Set.Nonempty.csInf_mem
    ⟨_, hS.isHermitian.eigenvalues_mem_spectrum_real (Classical.arbitrary n)⟩
    S.finite_real_spectrum

/- Proof sketch: An eigenvector $v$ of $Y^{-1} X$ for $\mu$ satisfies $X v = \mu Y v$, so
$v^{\top} X v = \mu \, v^{\top} Y v$ with both quadratic forms positive. -/
/-- For `X, Y ≻ 0` the real eigenvalues of `Y⁻¹ X` are positive. -/
theorem pos_of_mem_spectrum_inv_mul {X Y : Matrix n n ℝ} {μ : ℝ}
    (hX : X.PosDef)
    (hY : Y.PosDef)
    (hμ : μ ∈ spectrum ℝ (Y⁻¹ * X)) :
    0 < μ := by
  obtain ⟨v, hv, hμv⟩ := (mem_spectrum_iff_exists_eigenpair _ μ).1 hμ
  have hXv : X *ᵥ v = μ • (Y *ᵥ v) := by
    have := congrArg (Y *ᵥ ·) hμv
    simpa [mulVec_mulVec, ← Matrix.mul_assoc,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det Y).mp hY.isUnit), mulVec_smul] using this
  have h1 := hX.dotProduct_mulVec_pos hv
  have h2 := hY.dotProduct_mulVec_pos hv
  rw [hXv, dotProduct_smul, smul_eq_mul] at h1
  exact pos_of_mul_pos_left h1 h2.le

/- Proof sketch: An empty spectrum would give $X \preceq 0 \cdot Y = 0$
(`forall_mem_spectrum_inv_mul_le_iff`), impossible for $X \succ 0$. -/
/-- For `X, Y ≻ 0` and `n` nonempty, `Y⁻¹ X` has a real eigenvalue. -/
theorem spectrum_inv_mul_nonempty [Nonempty n] {X Y : Matrix n n ℝ}
    (hX : X.PosDef)
    (hY : Y.PosDef) :
    (spectrum ℝ (Y⁻¹ * X)).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hX0 := (forall_mem_spectrum_inv_mul_le_iff hX.isHermitian hY 0).1 (by simp [h])
  rw [zero_smul] at hX0
  have := hX.diag_pos (i := Classical.arbitrary n)
  rw [le_antisymm hX0 hX.posSemidef.nonneg] at this
  exact lt_irrefl _ this

/- Proof sketch: The spectrum is finite and nonempty (`spectrum_inv_mul_nonempty`); apply
`forall_mem_spectrum_inv_mul_le_iff`. -/
/-- For `X, Y ≻ 0`, `λ_max(Y⁻¹ X) ≤ t` if and only if `X ≤ t Y`. -/
theorem lambdaMax_inv_mul_le_iff [Nonempty n] {X Y : Matrix n n ℝ} {t : ℝ}
    (hX : X.PosDef)
    (hY : Y.PosDef) :
    lambdaMax (Y⁻¹ * X) ≤ t ↔ X ≤ t • Y := by
  rw [lambdaMax_le_iff (spectrum_inv_mul_nonempty hX hY),
    forall_mem_spectrum_inv_mul_le_iff hX.isHermitian hY]

/-! ## The Thompson distance -/

/-- The **Thompson distance** between positive definite matrices,
`log max {λ_max(X⁻¹Y), λ_max(Y⁻¹X)}`. -/
noncomputable def thompsonDist (X Y : Matrix n n ℝ) : ℝ :=
  Real.log (max (lambdaMax (X⁻¹ * Y)) (lambdaMax (Y⁻¹ * X)))

/- Proof sketch: The spectrum of a matrix with an empty index type is empty. -/
/-- For `n` empty the Thompson distance is zero. -/
theorem thompsonDist_of_isEmpty [IsEmpty n] (X Y : Matrix n n ℝ) :
    thompsonDist X Y = 0 := by
  simp [thompsonDist]

/- Proof sketch: $\lambda_{\max}(X^{-1} Y)$ is positive (`pos_of_mem_spectrum_inv_mul`), so
$d_{T}(X, Y) \le r$ if and only if both largest eigenvalues are at most $e^{r}$; apply
`lambdaMax_inv_mul_le_iff` to each. -/
/-- For `n` nonempty, `d_T(X, Y) ≤ r ↔ Y ≤ e^r X ∧ X ≤ e^r Y`, for every real `r`. -/
theorem thompsonDist_le_iff_le_exp_smul [Nonempty n] {X Y : Matrix n n ℝ}
    (hX : X.PosDef)
    (hY : Y.PosDef)
    (r : ℝ) :
    thompsonDist X Y ≤ r ↔ Y ≤ Real.exp r • X ∧ X ≤ Real.exp r • Y := by
  obtain ⟨μ, hμ⟩ := spectrum_inv_mul_nonempty hY hX
  have hpos : 0 < lambdaMax (X⁻¹ * Y) :=
    (pos_of_mem_spectrum_inv_mul hY hX hμ).trans_le (le_lambdaMax _ hμ)
  rw [thompsonDist, Real.log_le_iff_le_exp (lt_max_of_lt_left hpos), max_le_iff,
    lambdaMax_inv_mul_le_iff hY hX, lambdaMax_inv_mul_le_iff hX hY]

/- Proof sketch: For every $r$, $d_{T}(X, Y) \le r$ if and only if $Y \preceq e^{r} X$ and $e^{-r} X
\preceq Y$ (`thompsonDist_le_iff_le_exp_smul`), that is, every eigenvalue $\lambda$ of $X^{-1} Y$
satisfies $e^{-r} \le \lambda \le e^{r}$ (`forall_mem_spectrum_inv_mul_le_iff`,
`forall_mem_spectrum_inv_mul_ge_iff`), that is, $|\log \lambda| \le r$, since the eigenvalues are
positive (`pos_of_mem_spectrum_inv_mul`). The two sides have the same upper bounds, so they are
equal. For $n = 0$ both sides are $0$. -/
/-- The Thompson distance is the largest `|log λ|` over the eigenvalues `λ` of `X⁻¹Y`. -/
theorem thompsonDist_eq_sSup_abs_log {X Y : Matrix n n ℝ}
    (hX : X.PosDef)
    (hY : Y.PosDef) :
    thompsonDist X Y = sSup ((fun μ => |Real.log μ|) '' spectrum ℝ (X⁻¹ * Y)) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [thompsonDist_of_isEmpty, spectrum.of_subsingleton]
  refine eq_of_forall_ge_iff fun r => ?_
  rw [thompsonDist_le_iff_le_exp_smul hX hY, csSup_le_iff (finite_real_spectrum.image _).bddAbove
    ((spectrum_inv_mul_nonempty hY hX).image _), Set.forall_mem_image,
    ← forall_mem_spectrum_inv_mul_le_iff hY.isHermitian hX,
    ← inv_smul_le_iff_of_pos (Real.exp_pos r),
    ← forall_mem_spectrum_inv_mul_ge_iff hY.isHermitian hX,
    ← forall₂_and]
  refine forall₂_congr fun μ hμ => ?_
  have hμ0 := pos_of_mem_spectrum_inv_mul hY hX hμ
  rw [abs_le, Real.log_le_iff_le_exp hμ0, Real.le_log_iff_exp_le hμ0, Real.exp_neg, and_comm]

/- Proof sketch: A supremum of absolute values (`thompsonDist_eq_sSup_abs_log`). -/
/-- The Thompson distance between positive definite matrices is nonnegative. -/
theorem thompsonDist_nonneg {X Y : Matrix n n ℝ}
    (hX : X.PosDef)
    (hY : Y.PosDef) :
    0 ≤ thompsonDist X Y := by
  rw [thompsonDist_eq_sSup_abs_log hX hY]
  exact Real.sSup_nonneg fun _ ⟨μ, _, h⟩ => h ▸ abs_nonneg _

/- Proof sketch: $X^{-1} X = I$, whose largest eigenvalue is $1$, and $\log 1 = 0$. For $n = 0$ the
spectrum is empty and both sides are $0$. -/
/-- The Thompson distance from a positive definite matrix to itself is zero. -/
theorem thompsonDist_self {X : Matrix n n ℝ}
    (hX : X.PosDef) :
    thompsonDist X X = 0 := by
  rw [thompsonDist, max_self, nonsing_inv_mul _ ((isUnit_iff_isUnit_det X).mp hX.isUnit),
    lambdaMax]
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [spectrum.of_subsingleton]
  · simp [spectrum.one_eq]

/- Proof sketch: The maximum is symmetric in its two arguments. -/
/-- The Thompson distance is symmetric. -/
theorem thompsonDist_comm (X Y : Matrix n n ℝ) :
    thompsonDist X Y = thompsonDist Y X := by
  rw [thompsonDist, thompsonDist, max_comm]

/- Proof sketch: $\lambda_{\max}(Y^{-1} X) \le e^{r}$ if and only if $Y^{-1/2} X Y^{-1/2} \preceq
e^{r} I$, that is, after the congruence by $Y^{1/2}$, $X \preceq e^{r} Y$. In the same way
$\lambda_{\max}(X^{-1} Y) \le e^{r}$ if and only if $Y \preceq e^{r} X$, that is, $e^{-r} Y \preceq
X$. -/
/-- **Order-interval description** of the Thompson distance:
`d_T(X, Y) ≤ r ↔ e^{-r} Y ≤ X ≤ e^r Y` in the Loewner order. -/
theorem thompsonDist_le_iff {X Y : Matrix n n ℝ} {r : ℝ}
    (hX : X.PosDef)
    (hY : Y.PosDef)
    (hr : 0 ≤ r) :
    thompsonDist X Y ≤ r ↔ Real.exp (-r) • Y ≤ X ∧ X ≤ Real.exp r • Y := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp only [thompsonDist_of_isEmpty, hr, true_iff]
    exact ⟨(Subsingleton.elim _ _).le, (Subsingleton.elim _ _).le⟩
  rw [thompsonDist_le_iff_le_exp_smul hX hY, Real.exp_neg, inv_smul_le_iff_of_pos (Real.exp_pos r)]

/- Proof sketch: With $a = d_{T}(X, Y)$ and $b = d_{T}(Y, Z)$, the order-interval description
(`thompsonDist_le_iff`) gives $e^{-a} Y \preceq X \preceq e^{a} Y$ and $e^{-b} Z \preceq Y \preceq
e^{b} Z$, hence $e^{-(a + b)} Z \preceq X \preceq e^{a + b} Z$, and again by the order-interval
description $d_{T}(X, Z) \le a + b$. -/
/-- The Thompson distance satisfies the triangle inequality. -/
theorem thompsonDist_triangle {X Y Z : Matrix n n ℝ}
    (hX : X.PosDef)
    (hY : Y.PosDef)
    (hZ : Z.PosDef) :
    thompsonDist X Z ≤ thompsonDist X Y + thompsonDist Y Z := by
  set a := thompsonDist X Y
  set b := thompsonDist Y Z
  have ha : 0 ≤ a := thompsonDist_nonneg hX hY
  have hb : 0 ≤ b := thompsonDist_nonneg hY hZ
  obtain ⟨h₁, h₂⟩ := (thompsonDist_le_iff hX hY ha).1 le_rfl
  obtain ⟨h₃, h₄⟩ := (thompsonDist_le_iff hY hZ hb).1 le_rfl
  refine (thompsonDist_le_iff hX hZ (add_nonneg ha hb)).2 ⟨?_, ?_⟩
  · calc Real.exp (-(a + b)) • Z = Real.exp (-a) • Real.exp (-b) • Z := by
          rw [smul_smul, ← Real.exp_add, neg_add]
      _ ≤ Real.exp (-a) • Y := smul_le_smul_of_nonneg_left h₃ (Real.exp_pos _).le
      _ ≤ X := h₁
  · calc X ≤ Real.exp a • Y := h₂
      _ ≤ Real.exp a • Real.exp b • Z := smul_le_smul_of_nonneg_left h₄ (Real.exp_pos _).le
      _ = Real.exp (a + b) • Z := by rw [smul_smul, ← Real.exp_add]

/- Proof sketch: The order-interval description (`thompsonDist_le_iff`) with $r = 0$ gives $Y
\preceq X \preceq Y$, and the Loewner order is antisymmetric. -/
/-- Positive definite matrices at Thompson distance zero are equal. -/
theorem eq_of_thompsonDist_eq_zero {X Y : Matrix n n ℝ}
    (hX : X.PosDef)
    (hY : Y.PosDef)
    (h : thompsonDist X Y = 0) :
    X = Y := by
  obtain ⟨h₁, h₂⟩ := (thompsonDist_le_iff hX hY le_rfl).1 h.le
  simp only [neg_zero, Real.exp_zero, one_smul] at h₁ h₂
  exact le_antisymm h₂ h₁

/-! ## Inversion, congruence and translation -/

/- Proof sketch: The block matrix $\begin{pmatrix} B & I \\ I & A^{-1} \end{pmatrix}$ is positive
semidefinite if and only if its Schur complement $A^{-1} - B^{-1}$ is, and also if and only if its
other Schur complement $B - A$ is. -/
/-- Inversion reverses the Loewner order on positive definite matrices: `A ≤ B` gives
`B⁻¹ ≤ A⁻¹`. -/
theorem PosDef.inv_anti {A B : Matrix n n ℝ}
    (hA : A.PosDef)
    (hAB : A ≤ B) :
    B⁻¹ ≤ A⁻¹ := by
  have hB : B.PosDef := by simpa using hA.add_posSemidef (Matrix.le_iff.mp hAB)
  have := hB.isUnit.invertible
  have := hA.inv.isUnit.invertible
  have h₁ := PosDef.fromBlocks₁₁ (1 : Matrix n n ℝ) A⁻¹ hB
  have h₂ := PosDef.fromBlocks₂₂ B (1 : Matrix n n ℝ) hA.inv
  rw [nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det A).mp hA.isUnit)] at h₂
  simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at h₁ h₂
  rw [Matrix.le_iff, ← h₁, h₂]
  exact hAB

/- Proof sketch: Inversion reverses the order (`PosDef.inv_anti`):
$c^{-1} B^{-1} = (c B)^{-1} \preceq A^{-1}$. -/
/-- Inversion reverses a scaled Loewner bound: for `A ≻ 0`, `B` invertible and `c > 0`,
`A ≤ c B` gives `B⁻¹ ≤ c A⁻¹`. -/
theorem PosDef.inv_le_smul_inv {A B : Matrix n n ℝ} {c : ℝ}
    (hA : A.PosDef)
    (hB : IsUnit B)
    (hc : 0 < c)
    (h : A ≤ c • B) :
    B⁻¹ ≤ c • A⁻¹ := by
  have hinv : (c • B)⁻¹ = c⁻¹ • B⁻¹ := by
    simpa [Units.smul_def] using
      inv_smul' B (Units.mk0 c hc.ne') ((isUnit_iff_isUnit_det B).mp hB)
  rw [← inv_smul_le_iff_of_pos hc, ← hinv]
  exact hA.inv_anti h

/- Proof sketch: Let $s = \alpha r / (\alpha + \beta) \in [0, r]$ and
$\theta = e^{s - r} \in (0, 1]$. Then $A - e^{s} B = \theta (A - e^{r} B) + (1 - \theta) A \preceq
(1 - \theta) \alpha I$, and
$(1 - \theta) \alpha I \preceq (e^{s} - 1) S$: for $\beta > 0$ because $(1 - \theta) \alpha I
\preceq ((1 - \theta) \alpha / \beta) S$ and $\alpha (1 - e^{-(r - s)}) \le \alpha (r - s) = \beta s
\le \beta (e^{s} - 1)$; for $\beta = 0$ because then $(1 - \theta) \alpha = 0$. -/
set_option linter.unusedFintypeInType false in
/-- The translation bound in order form: if `A ≤ e^r B`, `A ≤ α I` and `β I ≤ S` with `S ⪰ 0`,
then `A + S ≤ e^s (B + S)` for `s = α / (α + β) r`. -/
theorem add_le_exp_smul_add {A B S : Matrix n n ℝ} {α β r : ℝ}
    (hr : 0 ≤ r)
    (hα : 0 ≤ α)
    (hβ : 0 ≤ β)
    (hAB : A ≤ Real.exp r • B)
    (hA : A ≤ α • 1)
    (hS : β • 1 ≤ S)
    (hS₀ : 0 ≤ S) :
    A + S ≤ Real.exp (α / (α + β) * r) • (B + S) := by
  set s := α / (α + β) * r
  have hs₀ : 0 ≤ s := mul_nonneg (div_nonneg hα (add_nonneg hα hβ)) hr
  have hsr : s ≤ r :=
    mul_le_of_le_one_left hr (div_le_one_of_le₀ (le_add_of_nonneg_right hβ) (add_nonneg hα hβ))
  set θ := Real.exp (s - r)
  have hθ₀ : 0 ≤ θ := (Real.exp_pos _).le
  have hθ₁ : θ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hes : s ≤ Real.exp s - 1 := by linarith [Real.add_one_le_exp s]
  have hA' : (1 - θ) • A ≤ ((1 - θ) * α) • 1 := by
    rw [← smul_smul]
    exact smul_le_smul_of_nonneg_left hA (by linarith)
  have key : (1 - θ) • A ≤ (Real.exp s - 1) • S := by
    rcases hβ.eq_or_lt with hβ₀ | hβ₀
    · have h0 : (1 - θ) * α = 0 := by
        rcases hα.eq_or_lt with hα₀ | hα₀
        · simp [← hα₀]
        · have : s = r := by simp [s, ← hβ₀, div_self hα₀.ne']
          simp [θ, this]
      rw [h0, zero_smul] at hA'
      exact hA'.trans (smul_nonneg (by linarith) hS₀)
    · have hscal : (1 - θ) * α / β ≤ Real.exp s - 1 := by
        rw [div_le_iff₀ hβ₀]
        have h₁ : 1 - θ ≤ r - s := by
          have := Real.one_sub_le_exp_neg (r - s)
          rw [neg_sub] at this
          linarith
        have h₂ : α * (r - s) = β * s := by
          simp only [s]
          field_simp
          ring
        nlinarith
      calc (1 - θ) • A ≤ ((1 - θ) * α) • 1 := hA'
        _ = ((1 - θ) * α / β) • (β • (1 : Matrix n n ℝ)) := by
          rw [smul_smul, div_mul_cancel₀ _ hβ₀.ne']
        _ ≤ ((1 - θ) * α / β) • S :=
          smul_le_smul_of_nonneg_left hS (div_nonneg (mul_nonneg (by linarith) hα) hβ)
        _ ≤ (Real.exp s - 1) • S := smul_le_smul_of_nonneg_right hscal hS₀
  have hθA : θ • A ≤ Real.exp s • B := by
    calc θ • A ≤ θ • (Real.exp r • B) := smul_le_smul_of_nonneg_left hAB hθ₀
      _ = Real.exp s • B := by rw [smul_smul, ← Real.exp_add, sub_add_cancel]
  calc A + S = θ • A + (1 - θ) • A + S := by module
    _ ≤ Real.exp s • B + (Real.exp s - 1) • S + S := add_le_add (add_le_add hθA key) le_rfl
    _ = Real.exp s • (B + S) := by module

/- Proof sketch: $(X^{-1})^{-1} Y^{-1} = X Y^{-1} = X (Y^{-1} X) X^{-1}$ is similar to $Y^{-1} X$,
and likewise $(Y^{-1})^{-1} X^{-1}$ is similar to $X^{-1} Y$: the two largest eigenvalues are
exchanged. -/
/-- The Thompson distance is invariant under inversion. -/
theorem thompsonDist_inv {X Y : Matrix n n ℝ}
    (hX : X.PosDef)
    (hY : Y.PosDef) :
    thompsonDist X⁻¹ Y⁻¹ = thompsonDist X Y := by
  have hsim : ∀ {A B : Matrix n n ℝ}, A.PosDef → spectrum ℝ (A * B⁻¹) = spectrum ℝ (B⁻¹ * A) :=
    fun {A B} hA => by
      rw [← spectrum.units_conjugate (u := hA.isUnit.unit) (a := B⁻¹ * A)]
      simp [Matrix.mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).mp hA.isUnit)]
  rw [thompsonDist, thompsonDist,
    nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det X).mp hX.isUnit),
    nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det Y).mp hY.isUnit), lambdaMax, lambdaMax,
    hsim hX, hsim hY, max_comm, lambdaMax, lambdaMax]

/- Proof sketch: $(M X M^{\top})^{-1} (M Y M^{\top}) = M^{-\top} (X^{-1} Y) M^{\top}$ is similar to
$X^{-1} Y$, and symmetrically. -/
/-- The Thompson distance is invariant under congruence by an invertible matrix. -/
theorem thompsonDist_congr {X Y M : Matrix n n ℝ}
    (hM : IsUnit M) :
    thompsonDist (M * X * Mᵀ) (M * Y * Mᵀ) = thompsonDist X Y := by
  have hdet := (isUnit_iff_isUnit_det M).mp hM
  have hsim : ∀ A B : Matrix n n ℝ,
      spectrum ℝ ((M * A * Mᵀ)⁻¹ * (M * B * Mᵀ)) = spectrum ℝ (A⁻¹ * B) := fun A B => by
    rw [← spectrum.units_conjugate' (u := (isUnit_transpose M).2 hM |>.unit) (a := A⁻¹ * B)]
    simp [Matrix.mul_inv_rev, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hdet]
  rw [thompsonDist, thompsonDist, lambdaMax, lambdaMax, hsim, hsim, lambdaMax, lambdaMax]

/- Proof sketch: Let $r = d_{T}(X, Y)$, $\beta = \lambda_{\min}(S)$ and $s = \alpha r / (\alpha +
\beta)$; by the order-interval description (`thompsonDist_le_iff`) it suffices to show $X + S
\preceq e^{s} (Y + S)$ (and symmetrically). With $\theta = e^{s - r} \in (0, 1]$ and $X \preceq
e^{r} Y$, $X - e^{s} Y = \theta (X - e^{r} Y) + (1 - \theta) X \preceq (1 - \theta) \alpha I \preceq
(1 - \theta) (\alpha / \beta) S$ when $\beta > 0$. So it suffices that $\alpha (1 - e^{-(r - s)})
\le \beta (e^{s} - 1)$, which follows from $1 - e^{-x} \le x$, $e^{y} - 1 \ge y$ and $\alpha (r - s)
= \beta s$. For $\beta = 0$ the bound is the special case $X + S \preceq e^{r} (Y + S)$. -/
/-- Translation by a positive semidefinite matrix contracts the Thompson distance:
`d_T(X + S, Y + S) ≤ α / (α + λ_min(S)) d_T(X, Y)` with `α = max {λ_max(X), λ_max(Y)}`. -/
theorem thompsonDist_add_le {X Y S : Matrix n n ℝ}
    (hX : X.PosDef)
    (hY : Y.PosDef)
    (hS : S.PosSemidef) :
    thompsonDist (X + S) (Y + S) ≤
      max (lambdaMax X) (lambdaMax Y) / (max (lambdaMax X) (lambdaMax Y) + lambdaMin S) *
        thompsonDist X Y := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [thompsonDist_of_isEmpty]
  set α := max (lambdaMax X) (lambdaMax Y)
  set r := thompsonDist X Y
  have hr : 0 ≤ r := thompsonDist_nonneg hX hY
  have hα : 0 ≤ α := (lambdaMax_nonneg hX.posSemidef).trans (le_max_left _ _)
  have hβ := lambdaMin_nonneg hS
  have hSβ := lambdaMin_smul_one_le hS.isHermitian
  have hXα : X ≤ α • 1 := le_smul_one_of_lambdaMax_le hX.isHermitian (le_max_left _ _)
  have hYα : Y ≤ α • 1 := le_smul_one_of_lambdaMax_le hY.isHermitian (le_max_right _ _)
  -- `Y ≤ e^r X` and `X ≤ e^r Y`; translate each by `S`
  obtain ⟨hYX, hXY⟩ := (thompsonDist_le_iff_le_exp_smul hX hY r).1 le_rfl
  exact (thompsonDist_le_iff_le_exp_smul (hX.add_posSemidef hS) (hY.add_posSemidef hS) _).2
    ⟨add_le_exp_smul_add hr hα hβ hYX hYα hSβ hS.nonneg,
      add_le_exp_smul_add hr hα hβ hXY hXα hSβ hS.nonneg⟩

end Matrix

/-! ## The metric space -/

open Matrix

/-- The positive definite `n × n` matrices with the **Thompson metric** `thompsonDist`
(`PosDefThompson.dist_eq`). -/
structure PosDefThompson (n : Type*) [Fintype n] where
  /-- The underlying matrix. -/
  val : Matrix n n ℝ
  /-- It is positive definite. -/
  posDef : val.PosDef

namespace PosDefThompson

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable instance : MetricSpace (PosDefThompson n) where
  dist X Y := thompsonDist X.val Y.val
  dist_self X := thompsonDist_self X.posDef
  dist_comm X Y := thompsonDist_comm X.val Y.val
  dist_triangle X Y Z := thompsonDist_triangle X.posDef Y.posDef Z.posDef
  eq_of_dist_eq_zero {X Y} h := by
    obtain ⟨X, hX⟩ := X
    obtain ⟨Y, hY⟩ := Y
    cases eq_of_thompsonDist_eq_zero hX hY h
    rfl

/- Proof sketch: By definition. -/
/-- The distance of `PosDefThompson n` is the Thompson distance. -/
theorem dist_eq (X Y : PosDefThompson n) : dist X Y = thompsonDist X.val Y.val :=
  rfl

/- Proof sketch: For $r = d_{T}(X, Y)$, $e^{-r} Y \preceq X \preceq e^{r} Y$
(`thompsonDist_le_iff`), so $e^{-r} v^{\top} Y v \le v^{\top} X v \le e^{r} v^{\top} Y v$ and the
logarithms differ by at most $r$. -/
/-- For `v ≠ 0`, the map `X ↦ log (vᵀ X v)` is `1`-Lipschitz for the Thompson metric. -/
theorem lipschitzWith_log_dotProduct_mulVec {v : n → ℝ}
    (hv : v ≠ 0) :
    LipschitzWith 1 fun X : PosDefThompson n => Real.log (v ⬝ᵥ (X.val *ᵥ v)) := by
  have hpos : ∀ X : PosDefThompson n, 0 < v ⬝ᵥ (X.val *ᵥ v) := fun X => by
    simpa using X.posDef.dotProduct_mulVec_pos hv
  refine LipschitzWith.of_dist_le_mul fun X Y => ?_
  set r := thompsonDist X.val Y.val
  obtain ⟨h₁, h₂⟩ :=
    (thompsonDist_le_iff X.posDef Y.posDef (thompsonDist_nonneg X.posDef Y.posDef)).1 le_rfl
  have h₁ := dotProduct_mulVec_le_of_le h₁ v
  have h₂ := dotProduct_mulVec_le_of_le h₂ v
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h₁ h₂
  -- the logarithm turns the factors `e^{∓r}` into `∓r`
  have l₁ := Real.log_le_log (mul_pos (Real.exp_pos _) (hpos Y)) h₁
  have l₂ := Real.log_le_log (hpos X) h₂
  rw [Real.log_mul (Real.exp_pos _).ne' (hpos Y).ne', Real.log_exp] at l₁ l₂
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq, abs_sub_le_iff]
  constructor <;> linarith

/- Proof sketch: Let $(X_k)$ be a Cauchy sequence. For each $v \ne 0$, $\log v^{\top} X_k v$ is a
Cauchy sequence of reals (`lipschitzWith_log_dotProduct_mulVec`), so $v^{\top} X_k v$ converges to a
positive limit $L(v)$. By polarization, $(X_k)_{ij} = \frac{1}{4} \bigl((e_i + e_j)^{\top} X_k (e_i
+ e_j) - (e_i - e_j)^{\top} X_k (e_i - e_j)\bigr)$, so $X_k$ converges entrywise to a symmetric
matrix $X$ with $v^{\top} X v = L(v) > 0$ for $v \ne 0$: $X \succ 0$. Given $\varepsilon > 0$, for
$j, k \ge N$, $e^{-\varepsilon} X_j \preceq X_k \preceq e^{\varepsilon} X_j$
(`thompsonDist_le_iff`); letting $j \to \infty$ in each quadratic form gives $e^{-\varepsilon} X
\preceq X_k \preceq e^{\varepsilon} X$, that is, $d_{T}(X_k, X) \le \varepsilon$. -/
/-- The positive definite matrices with the Thompson metric form a complete metric space.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.11(i). -/
theorem completeSpace : CompleteSpace (PosDefThompson n) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  -- the quadratic forms `vᵀ X_k v` converge, to a positive limit for `v ≠ 0`
  have hq : ∀ v : n → ℝ, ∃ L, Tendsto (fun k => v ⬝ᵥ ((u k).val *ᵥ v)) atTop (𝓝 L) ∧
      (v ≠ 0 → 0 < L) := by
    intro v
    by_cases hv : v = 0
    · exact ⟨0, by simp [hv], fun h => (h hv).elim⟩
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete
      ((lipschitzWith_log_dotProduct_mulVec hv).uniformContinuous.comp_cauchySeq hu)
    refine ⟨Real.exp L, ((Real.continuous_exp.tendsto L).comp hL).congr fun k => ?_,
      fun _ => Real.exp_pos L⟩
    exact Real.exp_log (by simpa using (u k).posDef.dotProduct_mulVec_pos hv)
  choose L hL hLpos using hq
  -- polarization: the entries of a symmetric matrix are differences of quadratic forms
  have hpol : ∀ X : Matrix n n ℝ, X.IsHermitian → ∀ i j, X i j =
      ((Pi.single i 1 + Pi.single j 1) ⬝ᵥ (X *ᵥ (Pi.single i 1 + Pi.single j 1)) -
        (Pi.single i 1 - Pi.single j 1) ⬝ᵥ (X *ᵥ (Pi.single i 1 - Pi.single j 1))) / 4 := by
    intro X hX i j
    have hji : X j i = X i j := by simpa using hX.apply i j
    simp only [mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct,
      dotProduct_sub, mulVec_single_one, single_one_dotProduct]
    simp [hji]
    ring
  -- the entrywise limit
  set Xl : Matrix n n ℝ := fun i j =>
    (L (Pi.single i 1 + Pi.single j 1) - L (Pi.single i 1 - Pi.single j 1)) / 4
  have hXl : Tendsto (fun k => (u k).val) atTop (𝓝 Xl) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
      (((hL _).sub (hL _)).div_const 4).congr fun k => (hpol _ (u k).posDef.isHermitian i j).symm
  have hqXl : ∀ v, v ⬝ᵥ (Xl *ᵥ v) = L v := fun v => tendsto_nhds_unique
    (((continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)).tendsto
      Xl).comp hXl) (hL v)
  have hXlh : Xl.IsHermitian :=
    (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).mem_of_tendsto hXl
      (Eventually.of_forall fun k => (u k).posDef.isHermitian)
  have hXlpd : Xl.PosDef := .of_dotProduct_mulVec_pos hXlh fun v hv => by
    rw [star_trivial, hqXl]
    exact hLpos v hv
  refine ⟨⟨Xl, hXlpd⟩, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu (ε / 2) (half_pos hε)
  refine ⟨N, fun k hk => (le_of_eq_of_le (dist_eq _ _) ?_).trans_lt (half_lt_self hε)⟩
  -- `e^{-ε/2} X_j ≤ X_k ≤ e^{ε/2} X_j` for `j ≥ N`, in the limit `j → ∞`
  have hbd : ∀ v, Real.exp (-(ε / 2)) * L v ≤ v ⬝ᵥ ((u k).val *ᵥ v) ∧
      v ⬝ᵥ ((u k).val *ᵥ v) ≤ Real.exp (ε / 2) * L v := fun v => by
    have hj : ∀ j ≥ N, Real.exp (-(ε / 2)) * v ⬝ᵥ ((u j).val *ᵥ v) ≤ v ⬝ᵥ ((u k).val *ᵥ v) ∧
        v ⬝ᵥ ((u k).val *ᵥ v) ≤ Real.exp (ε / 2) * v ⬝ᵥ ((u j).val *ᵥ v) := fun j hj => by
      obtain ⟨h₁, h₂⟩ :=
        (thompsonDist_le_iff (u k).posDef (u j).posDef (half_pos hε).le).1 (hN k hk j hj).le
      have h₁ := dotProduct_mulVec_le_of_le h₁ v
      have h₂ := dotProduct_mulVec_le_of_le h₂ v
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h₁ h₂
      exact ⟨h₁, h₂⟩
    exact ⟨le_of_tendsto ((hL v).const_mul _) (eventually_atTop.2 ⟨N, fun j hjN => (hj j hjN).1⟩),
      ge_of_tendsto ((hL v).const_mul _) (eventually_atTop.2 ⟨N, fun j hjN => (hj j hjN).2⟩)⟩
  refine (thompsonDist_le_iff (u k).posDef hXlpd (half_pos hε).le).2 ⟨?_, ?_⟩
  · refine le_of_dotProduct_mulVec_le (hXlh.smul (IsSelfAdjoint.all _))
      (u k).posDef.isHermitian fun v => ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hqXl]
    exact (hbd v).1
  · refine le_of_dotProduct_mulVec_le (u k).posDef.isHermitian
      (hXlh.smul (IsSelfAdjoint.all _)) fun v => ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hqXl]
    exact (hbd v).2


end PosDefThompson

/-! ## The linear-fractional Riccati map -/

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/- Proof sketch: $P^{-1} + Q_0 \succ 0$, so its inverse is positive definite, and the congruence by
$M$ is positive semidefinite. -/
/-- For `Q₀ ⪰ 0` and `P ≻ 0`, the matrix `M (P⁻¹ + Q₀)⁻¹ Mᵀ` (the Riccati map minus `Q₁`) is
positive semidefinite. -/
theorem posSemidef_riccati_sub {M Q₀ P : Matrix n n ℝ}
    (hQ₀ : Q₀.PosSemidef)
    (hP : P.PosDef) :
    (M * (P⁻¹ + Q₀)⁻¹ * Mᵀ).PosSemidef := by
  simpa using (hP.inv.add_posSemidef hQ₀).inv.posSemidef.mul_mul_conjTranspose_same M

/- Proof sketch: $P^{-1} \succ 0$, so $P^{-1} + Q_0 \succ 0$ and its inverse is positive definite;
the congruence by $M$ is positive semidefinite, and adding $Q_1 \succ 0$ gives a positive definite
matrix. -/
/-- For `Q₀ ⪰ 0`, `Q₁ ≻ 0` and `P ≻ 0`, the matrix `M (P⁻¹ + Q₀)⁻¹ Mᵀ + Q₁` is positive definite. -/
theorem posDef_riccati {M Q₀ Q₁ P : Matrix n n ℝ}
    (hQ₀ : Q₀.PosSemidef)
    (hQ₁ : Q₁.PosDef)
    (hP : P.PosDef) :
    (M * (P⁻¹ + Q₀)⁻¹ * Mᵀ + Q₁).PosDef :=
  PosDef.posSemidef_add (posSemidef_riccati_sub hQ₀ hP) hQ₁

/- Proof sketch: $P^{-1} + Q_0 \succeq Q_0$, inversion reverses the Loewner order
(`PosDef.inv_anti`), and congruence by $M$ preserves it. -/
/-- For `Q₀ ≻ 0` and `P ≻ 0`, `M (P⁻¹ + Q₀)⁻¹ Mᵀ ≤ M Q₀⁻¹ Mᵀ`. -/
theorem riccati_sub_le {M Q₀ P : Matrix n n ℝ}
    (hQ₀ : Q₀.PosDef)
    (hP : P.PosDef) :
    M * (P⁻¹ + Q₀)⁻¹ * Mᵀ ≤ M * Q₀⁻¹ * Mᵀ := by
  have := star_right_conjugate_le_conjugate
    (hQ₀.inv_anti (le_add_of_nonneg_left hP.inv.posSemidef.nonneg)) M
  rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this

/- Proof sketch: Let $r = d_{T}(X, Y)$, so $X \preceq e^{r} Y$ and $Y \preceq e^{r} X$
(`thompsonDist_le_iff`). Inversion reverses the order (`PosDef.inv_anti`): $Y^{-1} \preceq e^{r}
X^{-1}$. The translation bound in order form (`add_le_exp_smul_add`, with $S = Q_0$ and $\alpha =
b$) gives $Y^{-1} + Q_0 \preceq e^{s} (X^{-1} + Q_0)$ with $s = \theta_2 r$, $\theta_2 = b / (b +
\lambda_{\min}(Q_0))$; inverting and the congruence by $M$ give $M (X^{-1} + Q_0)^{-1} M^{\top}
\preceq e^{s} M (Y^{-1} + Q_0)^{-1} M^{\top}$, and the translation bound again (with $S = Q_1$ and
$\alpha = a$) gives $\mathsf{R}(X) \preceq e^{\theta_1 s} \mathsf{R}(Y)$, $\theta_1 = a / (a +
\lambda_{\min}(Q_1))$. The same holds with $X$ and $Y$ exchanged, so the order-interval description
gives $d_{T}(\mathsf{R}(X), \mathsf{R}(Y)) \le \theta_1 \theta_2 r$. -/
/-- The contraction estimate for the Riccati map `R(X) = M (X⁻¹ + Q₀)⁻¹ Mᵀ + Q₁`, for any `M`:
if `M (X⁻¹ + Q₀)⁻¹ Mᵀ, M (Y⁻¹ + Q₀)⁻¹ Mᵀ ≤ a I` and `X⁻¹, Y⁻¹ ≤ b I`, then
`d_T(R(X), R(Y)) ≤ a / (a + λ_min(Q₁)) (b / (b + λ_min(Q₀)) d_T(X, Y))`. -/
theorem thompsonDist_riccati_le {M Q₀ Q₁ X Y : Matrix n n ℝ} {a b : ℝ}
    (hQ₀ : Q₀.PosSemidef)
    (hQ₁ : Q₁.PosDef)
    (hX : X.PosDef)
    (hY : Y.PosDef)
    (ha : 0 ≤ a)
    (hb : 0 ≤ b)
    (haX : M * (X⁻¹ + Q₀)⁻¹ * Mᵀ ≤ a • 1)
    (haY : M * (Y⁻¹ + Q₀)⁻¹ * Mᵀ ≤ a • 1)
    (hbX : X⁻¹ ≤ b • 1)
    (hbY : Y⁻¹ ≤ b • 1) :
    thompsonDist (M * (X⁻¹ + Q₀)⁻¹ * Mᵀ + Q₁) (M * (Y⁻¹ + Q₀)⁻¹ * Mᵀ + Q₁) ≤
      a / (a + lambdaMin Q₁) * (b / (b + lambdaMin Q₀) * thompsonDist X Y) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [thompsonDist_of_isEmpty]
  set r := thompsonDist X Y
  have hr : 0 ≤ r := thompsonDist_nonneg hX hY
  have hβ₀ := lambdaMin_nonneg hQ₀
  have hβ₁ := lambdaMin_nonneg hQ₁.posSemidef
  have hs : 0 ≤ b / (b + lambdaMin Q₀) * r := mul_nonneg (div_nonneg hb (add_nonneg hb hβ₀)) hr
  -- one direction of the order interval, for either order of `X` and `Y`: invert, translate by
  -- `Q₀`, invert, congruence by `M`, translate by `Q₁`
  have key : ∀ {X Y : Matrix n n ℝ}, X.PosDef → Y.PosDef → M * (X⁻¹ + Q₀)⁻¹ * Mᵀ ≤ a • 1 →
      Y⁻¹ ≤ b • 1 → X ≤ Real.exp r • Y →
      M * (X⁻¹ + Q₀)⁻¹ * Mᵀ + Q₁ ≤ Real.exp (a / (a + lambdaMin Q₁) *
        (b / (b + lambdaMin Q₀) * r)) • (M * (Y⁻¹ + Q₀)⁻¹ * Mᵀ + Q₁) := by
    intro X Y hX hY haX hbY hXY
    have hinv : Y⁻¹ ≤ Real.exp r • X⁻¹ := hX.inv_le_smul_inv hY.isUnit (Real.exp_pos r) hXY
    have htrans₀ := add_le_exp_smul_add hr hb hβ₀ hinv hbY
      (lambdaMin_smul_one_le hQ₀.isHermitian) hQ₀.nonneg
    have hinv₀ : (X⁻¹ + Q₀)⁻¹ ≤ Real.exp (b / (b + lambdaMin Q₀) * r) • (Y⁻¹ + Q₀)⁻¹ :=
      (hY.inv.add_posSemidef hQ₀).inv_le_smul_inv (hX.inv.add_posSemidef hQ₀).isUnit
        (Real.exp_pos _) htrans₀
    have hcongr := star_right_conjugate_le_conjugate hinv₀ M
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, Matrix.mul_smul,
      Matrix.smul_mul] at hcongr
    exact add_le_exp_smul_add hs ha hβ₁ hcongr haX (lambdaMin_smul_one_le hQ₁.isHermitian)
      hQ₁.posSemidef.nonneg
  obtain ⟨hYX, hXY⟩ := (thompsonDist_le_iff_le_exp_smul hX hY r).1 le_rfl
  exact (thompsonDist_le_iff_le_exp_smul (posDef_riccati hQ₀ hQ₁ hX)
    (posDef_riccati hQ₀ hQ₁ hY) _).2 ⟨key hY hX haY hbX hYX, key hX hY haX hbY hXY⟩

end Matrix

namespace PosDefThompson

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The **linear-fractional Riccati map** `P ↦ M (P⁻¹ + Q₀)⁻¹ Mᵀ + Q₁` on positive definite
matrices, for `Q₀ ⪰ 0` and `Q₁ ≻ 0`. -/
noncomputable def riccatiMap (M Q₀ Q₁ : Matrix n n ℝ) (hQ₀ : Q₀.PosSemidef) (hQ₁ : Q₁.PosDef)
    (P : PosDefThompson n) : PosDefThompson n :=
  ⟨M * (P.val⁻¹ + Q₀)⁻¹ * Mᵀ + Q₁, posDef_riccati hQ₀ hQ₁ P.posDef⟩

variable {M Q₀ Q₁ : Matrix n n ℝ}

/- Proof sketch: Let $\mathsf{R}_0(X) = M (X^{-1} + Q_0)^{-1} M^{\top}$, and for $X, Y \succ 0$ let
$a = \lambda_{\max}(M Q_0^{-1} M^{\top})$ and $b = \max\{\lambda_{\max}(X^{-1}),
\lambda_{\max}(Y^{-1})\}$. Since $(X^{-1} + Q_0)^{-1} \preceq Q_0^{-1}$, $\mathsf{R}_0(X) \preceq M
Q_0^{-1} M^{\top} \preceq a I$ (`riccati_sub_le`), and likewise for $Y$. The translation bound,
inversion and congruence, in their order-interval forms (`thompsonDist_riccati_le`), give
$d_{T}(\mathsf{R}(X), \mathsf{R}(Y)) \le \theta_1 \theta_2 \, d_{T}(X, Y)$ with $\theta_1 = a / (a
+ \lambda_{\min}(Q_1)) = \rho_1$ and $\theta_2 = b / (b + \lambda_{\min}(Q_0)) \le 1$, so
$\theta_1 \theta_2 \le \rho_1$; and $\rho_1 < 1$ because $\lambda_{\min}(Q_1) > 0$ (for $n = 0$,
$\rho_1 = 0$). The invertibility of $M$ is not used. -/
/-- The linear-fractional Riccati map is a contraction with factor
`ρ₁ = λ_max(M Q₀⁻¹ Mᵀ) / (λ_max(M Q₀⁻¹ Mᵀ) + λ_min(Q₁)) < 1`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.11(ii). -/
theorem riccati_contractingWith {ρ₁ : ℝ≥0}
    (hQ₀ : Q₀.PosDef)
    (hQ₁ : Q₁.PosDef)
    (hρ₁ : (ρ₁ : ℝ) =
      lambdaMax (M * Q₀⁻¹ * Mᵀ) / (lambdaMax (M * Q₀⁻¹ * Mᵀ) + lambdaMin Q₁)) :
    ContractingWith ρ₁ (riccatiMap M Q₀ Q₁ hQ₀.posSemidef hQ₁) := by
  set a := lambdaMax (M * Q₀⁻¹ * Mᵀ)
  have hMQ : (M * Q₀⁻¹ * Mᵀ).PosSemidef := by
    simpa using hQ₀.inv.posSemidef.mul_mul_conjTranspose_same M
  have ha : 0 ≤ a := lambdaMax_nonneg hMQ
  have hβ₁ := lambdaMin_nonneg hQ₁.posSemidef
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun P P' => ?_⟩
  · -- `ρ₁ < 1`: `λ_min(Q₁) > 0`, or `n` is empty and `a = 0`
    rw [← NNReal.coe_lt_coe, hρ₁, NNReal.coe_one]
    rcases isEmpty_or_nonempty n with hn | hn
    · simp [a]
    · exact (div_lt_one (by linarith [lambdaMin_pos hQ₁])).2 (by linarith [lambdaMin_pos hQ₁])
  -- the estimate `thompsonDist_riccati_le` with `a = λ_max(M Q₀⁻¹ Mᵀ)` and `θ₂ ≤ 1`
  set b := max (lambdaMax P.val⁻¹) (lambdaMax P'.val⁻¹)
  have hb : 0 ≤ b := (lambdaMax_nonneg P.posDef.inv.posSemidef).trans (le_max_left _ _)
  have haP : ∀ P : PosDefThompson n, M * (P.val⁻¹ + Q₀)⁻¹ * Mᵀ ≤ a • 1 := fun P =>
    (riccati_sub_le hQ₀ P.posDef).trans (le_lambdaMax_smul_one hMQ.isHermitian)
  have hd := thompsonDist_nonneg P.posDef P'.posDef
  rw [dist_eq, dist_eq, hρ₁]
  calc thompsonDist (riccatiMap M Q₀ Q₁ hQ₀.posSemidef hQ₁ P).val
        (riccatiMap M Q₀ Q₁ hQ₀.posSemidef hQ₁ P').val
      ≤ a / (a + lambdaMin Q₁) * (b / (b + lambdaMin Q₀) * thompsonDist P.val P'.val) :=
        thompsonDist_riccati_le hQ₀.posSemidef hQ₁ P.posDef P'.posDef ha hb (haP P) (haP P')
          (le_smul_one_of_lambdaMax_le P.posDef.inv.isHermitian (le_max_left _ _))
          (le_smul_one_of_lambdaMax_le P'.posDef.inv.isHermitian (le_max_right _ _))
    _ ≤ a / (a + lambdaMin Q₁) * thompsonDist P.val P'.val := by
        gcongr
        have hβ₀ := lambdaMin_nonneg hQ₀.posSemidef
        exact mul_le_of_le_one_left hd
          (div_le_one_of_le₀ (le_add_of_nonneg_right hβ₀) (add_nonneg hb hβ₀))

/- Proof sketch: `riccati_contractingWith` with $\rho_1 = a / (a + \lambda_{\min}(Q_1)) \ge 0$,
where $a = \lambda_{\max}(M Q_0^{-1} M^{\top}) \ge 0$. -/
/-- The linear-fractional Riccati map is a contraction. -/
theorem exists_riccati_contractingWith
    (hQ₀ : Q₀.PosDef)
    (hQ₁ : Q₁.PosDef) :
    ∃ ρ₁ : ℝ≥0, ContractingWith ρ₁ (riccatiMap M Q₀ Q₁ hQ₀.posSemidef hQ₁) := by
  have hMQ : (M * Q₀⁻¹ * Mᵀ).PosSemidef := by
    simpa using hQ₀.inv.posSemidef.mul_mul_conjTranspose_same M
  exact ⟨⟨_, div_nonneg (lambdaMax_nonneg hMQ)
    (add_nonneg (lambdaMax_nonneg hMQ) (lambdaMin_nonneg hQ₁.posSemidef))⟩,
    riccati_contractingWith hQ₀ hQ₁ rfl⟩

/- Proof sketch: $0 \preceq (P^{-1} + Q_0)^{-1} \preceq Q_0^{-1}$ because $P^{-1} + Q_0 \succeq Q_0$
and inversion reverses the Loewner order; congruence by $M$ preserves it, so $0 \preceq
\mathsf{R}_0(P) \preceq M Q_0^{-1} M^{\top}$; add $Q_1$. -/
/-- The Riccati map takes values in the order interval `Q₁ ≤ X ≤ M Q₀⁻¹ Mᵀ + Q₁`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.11(ii). -/
theorem riccati_mem_Icc
    (hQ₀ : Q₀.PosDef)
    (hQ₁ : Q₁.PosDef)
    (P : PosDefThompson n) :
    (riccatiMap M Q₀ Q₁ hQ₀.posSemidef hQ₁ P).val ∈ Icc Q₁ (M * Q₀⁻¹ * Mᵀ + Q₁) := by
  simp only [riccatiMap, mem_Icc, le_add_iff_nonneg_left, add_le_add_iff_right]
  exact ⟨(posSemidef_riccati_sub hQ₀.posSemidef P.posDef).nonneg, riccati_sub_le hQ₀ P.posDef⟩

/- Proof sketch: As in `riccati_contractingWith`, the estimate `thompsonDist_riccati_le` with $a =
\lambda_{\max}(M Q_0^{-1} M^{\top})$ gives $\theta_1 = \rho_1$. For $X, Y \in \mathcal{I}$,
$\lambda_{\min}(Q_1) I \preceq Q_1 \preceq X, Y$, and inversion reverses the order
(`PosDef.inv_anti`), so $X^{-1}, Y^{-1} \preceq b I$ with $b = 1 / \lambda_{\min}(Q_1)$, and
$\theta_2 = b / (b + \lambda_{\min}(Q_0)) = \rho_2$. For $n = 0$ both sides are $0$. -/
/-- On the order interval `Q₁ ≤ X ≤ M Q₀⁻¹ Mᵀ + Q₁` the Riccati map is a contraction with factor
`ρ₁ ρ₂`, `ρ₂ = 1 / (1 + λ_min(Q₀) λ_min(Q₁))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.11(ii). -/
theorem riccati_lipschitzOnWith_Icc {ρ₁ ρ₂ : ℝ≥0}
    (hQ₀ : Q₀.PosDef)
    (hQ₁ : Q₁.PosDef)
    (hρ₁ : (ρ₁ : ℝ) =
      lambdaMax (M * Q₀⁻¹ * Mᵀ) / (lambdaMax (M * Q₀⁻¹ * Mᵀ) + lambdaMin Q₁))
    (hρ₂ : (ρ₂ : ℝ) = 1 / (1 + lambdaMin Q₀ * lambdaMin Q₁)) :
    LipschitzOnWith (ρ₁ * ρ₂) (riccatiMap M Q₀ Q₁ hQ₀.posSemidef hQ₁)
      {P | P.val ∈ Icc Q₁ (M * Q₀⁻¹ * Mᵀ + Q₁)} := by
  refine LipschitzOnWith.of_dist_le_mul fun X hX Y hY => ?_
  rw [dist_eq, dist_eq, NNReal.coe_mul, hρ₁, hρ₂]
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [thompsonDist_of_isEmpty]
  set a := lambdaMax (M * Q₀⁻¹ * Mᵀ)
  set s := lambdaMin Q₁
  set t := lambdaMin Q₀
  have hMQ : (M * Q₀⁻¹ * Mᵀ).PosSemidef := by
    simpa using hQ₀.inv.posSemidef.mul_mul_conjTranspose_same M
  have ha : 0 ≤ a := lambdaMax_nonneg hMQ
  have hs : 0 < s := lambdaMin_pos hQ₁
  have haZ : ∀ Z : PosDefThompson n, M * (Z.val⁻¹ + Q₀)⁻¹ * Mᵀ ≤ a • 1 := fun Z =>
    (riccati_sub_le hQ₀ Z.posDef).trans (le_lambdaMax_smul_one hMQ.isHermitian)
  -- `b = 1 / λ_min(Q₁)`: `λ_min(Q₁) I ≤ Q₁ ≤ Z`, and inversion reverses the order
  have hbZ : ∀ Z : PosDefThompson n, Q₁ ≤ Z.val → Z.val⁻¹ ≤ s⁻¹ • 1 := fun Z hZ => by
    simpa using PosDef.one.inv_le_smul_inv Z.posDef.isUnit (inv_pos.2 hs)
      ((le_inv_smul_iff_of_pos hs).2 ((lambdaMin_smul_one_le hQ₁.isHermitian).trans hZ))
  -- the estimate `thompsonDist_riccati_le`, with `θ₁ = ρ₁` and `θ₂ = ρ₂`
  have h := thompsonDist_riccati_le hQ₀.posSemidef hQ₁ X.posDef Y.posDef ha
    (inv_nonneg.2 hs.le) (haZ X) (haZ Y) (hbZ X hX.1) (hbZ Y hY.1)
  rw [show s⁻¹ / (s⁻¹ + t) = 1 / (1 + t * s) by field_simp, ← mul_assoc] at h
  exact h

/- Proof sketch: The space $(\mathbb{S}^n_{\succ 0}, d_{T})$ is complete (`completeSpace`) and
nonempty, and $\mathsf{R}$ is a contraction with factor $\rho_1$ (`riccati_contractingWith`): apply
Banach's theorem (`ContractingWith.banach_existsUniqueFixedPt`). -/
/-- The Riccati map has exactly one fixed point.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.11(iii). -/
theorem riccati_existsUnique_isFixedPt
    (hQ₀ : Q₀.PosDef)
    (hQ₁ : Q₁.PosDef) :
    ∃! Pstar, IsFixedPt (riccatiMap M Q₀ Q₁ hQ₀.posSemidef hQ₁) Pstar := by
  obtain ⟨ρ₁, hT⟩ := exists_riccati_contractingWith (M := M) hQ₀ hQ₁
  have := completeSpace (n := n)
  have : Nonempty (PosDefThompson n) := ⟨⟨1, PosDef.one⟩⟩
  exact hT.banach_existsUniqueFixedPt

/- Proof sketch: By Banach's theorem for the contraction $\mathsf{R}$ (`riccati_contractingWith`),
the Picard iteration converges to the fixed point (`ContractingWith.banach_tendstoFixedPt`). -/
/-- The Riccati iteration converges to the fixed point from every positive definite start.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.11(iii). -/
theorem riccati_tendsto_iterate {Pstar : PosDefThompson n}
    (hQ₀ : Q₀.PosDef)
    (hQ₁ : Q₁.PosDef)
    (hPstar : IsFixedPt (riccatiMap M Q₀ Q₁ hQ₀.posSemidef hQ₁) Pstar)
    (P₀ : PosDefThompson n) :
    Tendsto (fun k => (riccatiMap M Q₀ Q₁ hQ₀.posSemidef hQ₁)^[k] P₀) atTop (𝓝 Pstar) := by
  obtain ⟨ρ₁, hT⟩ := exists_riccati_contractingWith (M := M) hQ₀ hQ₁
  exact hT.banach_tendstoFixedPt hPstar P₀

/- Proof sketch: $\mathsf{R}$ maps every positive definite matrix into $\mathcal{I}$
(`riccati_mem_Icc`). -/
/-- The Riccati map maps the order interval `Q₁ ≤ X ≤ M Q₀⁻¹ Mᵀ + Q₁` into itself. -/
theorem riccati_mapsTo_Icc
    (hQ₀ : Q₀.PosDef)
    (hQ₁ : Q₁.PosDef) :
    MapsTo (riccatiMap M Q₀ Q₁ hQ₀.posSemidef hQ₁) {P | P.val ∈ Icc Q₁ (M * Q₀⁻¹ * Mᵀ + Q₁)}
      {P | P.val ∈ Icc Q₁ (M * Q₀⁻¹ * Mᵀ + Q₁)} :=
  fun P _ => riccati_mem_Icc hQ₀ hQ₁ P

/- Proof sketch: $\mathsf{R}$ maps $\mathcal{I}$ into itself (`riccati_mapsTo_Icc`) and is Lipschitz
on it with factor $\rho_1 \rho_2$ (`riccati_lipschitzOnWith_Icc`); $\rho_1 \rho_2 < 1$ because
$\rho_1 < 1$ (`riccati_contractingWith`) and $\rho_2 \le 1$. -/
/-- The Riccati map restricted to the order interval `Q₁ ≤ X ≤ M Q₀⁻¹ Mᵀ + Q₁` is a contraction
with factor `ρ₁ ρ₂`. -/
theorem riccati_contractingWith_Icc {ρ₁ ρ₂ : ℝ≥0}
    (hQ₀ : Q₀.PosDef)
    (hQ₁ : Q₁.PosDef)
    (hρ₁ : (ρ₁ : ℝ) =
      lambdaMax (M * Q₀⁻¹ * Mᵀ) / (lambdaMax (M * Q₀⁻¹ * Mᵀ) + lambdaMin Q₁))
    (hρ₂ : (ρ₂ : ℝ) = 1 / (1 + lambdaMin Q₀ * lambdaMin Q₁)) :
    ContractingWith (ρ₁ * ρ₂) ((riccati_mapsTo_Icc (M := M) hQ₀ hQ₁).restrict _ _ _) := by
  refine ⟨(mul_le_of_le_one_right bot_le ?_).trans_lt (riccati_contractingWith hQ₀ hQ₁ hρ₁).1,
    (riccati_lipschitzOnWith_Icc hQ₀ hQ₁ hρ₁ hρ₂).mapsToRestrict _⟩
  have := mul_nonneg (lambdaMin_nonneg hQ₀.posSemidef) (lambdaMin_nonneg hQ₁.posSemidef)
  rw [← NNReal.coe_le_coe, hρ₂, NNReal.coe_one]
  exact div_le_one_of_le₀ (le_add_of_nonneg_right this) (by positivity)

/- Proof sketch: $P_1$ and the fixed point lie in $\mathcal{I}$ (`riccati_mem_Icc`), and the
restriction of $\mathsf{R}$ to $\mathcal{I}$ is a contraction with factor $\ell = \rho_1 \rho_2$
(`riccati_contractingWith_Icc`). Banach's geometric bound for the restriction, started at $P_1$
(`ContractingWith.banach_geometricConvergence`), is
$d_{T}(P_{k+1}, P^\star) \le \ell^k d_{T}(P_1, P^\star)$. -/
/-- From `P₁` on, the Riccati iteration converges geometrically with factor `ρ₁ ρ₂`:
`d_T(P_{k+1}, P⋆) ≤ (ρ₁ ρ₂)^k d_T(P₁, P⋆)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.11(iii). -/
theorem riccati_geometric_Icc {Pstar : PosDefThompson n} {ρ₁ ρ₂ : ℝ≥0}
    (hQ₀ : Q₀.PosDef)
    (hQ₁ : Q₁.PosDef)
    (hρ₁ : (ρ₁ : ℝ) =
      lambdaMax (M * Q₀⁻¹ * Mᵀ) / (lambdaMax (M * Q₀⁻¹ * Mᵀ) + lambdaMin Q₁))
    (hρ₂ : (ρ₂ : ℝ) = 1 / (1 + lambdaMin Q₀ * lambdaMin Q₁))
    (hPstar : IsFixedPt (riccatiMap M Q₀ Q₁ hQ₀.posSemidef hQ₁) Pstar)
    (P₀ : PosDefThompson n)
    (k : ℕ) :
    dist ((riccatiMap M Q₀ Q₁ hQ₀.posSemidef hQ₁)^[k + 1] P₀) Pstar ≤
      (ρ₁ * ρ₂) ^ k * dist (riccatiMap M Q₀ Q₁ hQ₀.posSemidef hQ₁ P₀) Pstar := by
  have hT := riccati_contractingWith_Icc hQ₀ hQ₁ hρ₁ hρ₂
  -- Banach's geometric bound for the restriction to the interval, from `P₁` to the fixed point
  have hxstar : IsFixedPt ((riccati_mapsTo_Icc (M := M) hQ₀ hQ₁).restrict _ _ _)
      ⟨Pstar, hPstar ▸ riccati_mem_Icc hQ₀ hQ₁ Pstar⟩ := Subtype.ext hPstar
  have h := ContractingWith.banach_geometricConvergence hT hxstar
    ⟨_, riccati_mem_Icc hQ₀ hQ₁ P₀⟩ k
  rw [Subtype.dist_eq, Subtype.dist_eq, MapsTo.coe_iterate_restrict, NNReal.coe_mul] at h
  rw [iterate_succ_apply]
  exact h

/- Proof sketch: For the restriction of $\mathsf{R}$ to $\mathcal{I}$, a contraction with factor
$\ell = \rho_1 \rho_2$ (`riccati_contractingWith_Icc`), started at $P_1 \in \mathcal{I}$, Banach's
a-priori bound (`ContractingWith.banach_apriori`) is
$d_{T}(P_{k+1}, P^\star) \le \ell^k d_{T}(P_1, P_2) / (1 - \ell)$. -/
/-- From `P₁` on, the Riccati iteration satisfies the a-priori bound with factor `ρ₁ ρ₂`:
`d_T(P_{k+1}, P⋆) ≤ (ρ₁ ρ₂)^k / (1 - ρ₁ ρ₂) d_T(P₁, P₂)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.11(iii). -/
theorem riccati_apriori_Icc {Pstar : PosDefThompson n} {ρ₁ ρ₂ : ℝ≥0}
    (hQ₀ : Q₀.PosDef)
    (hQ₁ : Q₁.PosDef)
    (hρ₁ : (ρ₁ : ℝ) =
      lambdaMax (M * Q₀⁻¹ * Mᵀ) / (lambdaMax (M * Q₀⁻¹ * Mᵀ) + lambdaMin Q₁))
    (hρ₂ : (ρ₂ : ℝ) = 1 / (1 + lambdaMin Q₀ * lambdaMin Q₁))
    (hPstar : IsFixedPt (riccatiMap M Q₀ Q₁ hQ₀.posSemidef hQ₁) Pstar)
    (P₀ : PosDefThompson n)
    (k : ℕ) :
    dist ((riccatiMap M Q₀ Q₁ hQ₀.posSemidef hQ₁)^[k + 1] P₀) Pstar ≤
      (ρ₁ * ρ₂) ^ k / (1 - ρ₁ * ρ₂) *
        dist (riccatiMap M Q₀ Q₁ hQ₀.posSemidef hQ₁ P₀)
          ((riccatiMap M Q₀ Q₁ hQ₀.posSemidef hQ₁)^[2] P₀) := by
  have hT := riccati_contractingWith_Icc hQ₀ hQ₁ hρ₁ hρ₂
  -- Banach's a-priori bound for the restriction to the interval, started at `P₁`
  have hxstar : IsFixedPt ((riccati_mapsTo_Icc (M := M) hQ₀ hQ₁).restrict _ _ _)
      ⟨Pstar, hPstar ▸ riccati_mem_Icc hQ₀ hQ₁ Pstar⟩ := Subtype.ext hPstar
  have h := ContractingWith.banach_apriori hT hxstar ⟨_, riccati_mem_Icc hQ₀ hQ₁ P₀⟩ k
  rw [Subtype.dist_eq, Subtype.dist_eq, MapsTo.coe_iterate_restrict, NNReal.coe_mul] at h
  rw [iterate_succ_apply]
  exact h

/- Proof sketch: As for `riccati_apriori_Icc`, with Banach's a-posteriori bound
(`ContractingWith.banach_aposteriori`) for the restriction started at $P_1$:
$d_{T}(P_k, P^\star) \le \ell \, d_{T}(P_{k-1}, P_k) / (1 - \ell)$. -/
/-- From `P₁` on, the Riccati iteration satisfies the a-posteriori bound with factor `ρ₁ ρ₂`:
`d_T(P_k, P⋆) ≤ ρ₁ ρ₂ / (1 - ρ₁ ρ₂) d_T(P_{k-1}, P_k)` for `k ≥ 2`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.11(iii). -/
theorem riccati_aposteriori_Icc {Pstar : PosDefThompson n} {ρ₁ ρ₂ : ℝ≥0} {k : ℕ}
    (hQ₀ : Q₀.PosDef)
    (hQ₁ : Q₁.PosDef)
    (hρ₁ : (ρ₁ : ℝ) =
      lambdaMax (M * Q₀⁻¹ * Mᵀ) / (lambdaMax (M * Q₀⁻¹ * Mᵀ) + lambdaMin Q₁))
    (hρ₂ : (ρ₂ : ℝ) = 1 / (1 + lambdaMin Q₀ * lambdaMin Q₁))
    (hPstar : IsFixedPt (riccatiMap M Q₀ Q₁ hQ₀.posSemidef hQ₁) Pstar)
    (P₀ : PosDefThompson n)
    (hk : 2 ≤ k) :
    dist ((riccatiMap M Q₀ Q₁ hQ₀.posSemidef hQ₁)^[k] P₀) Pstar ≤
      ρ₁ * ρ₂ / (1 - ρ₁ * ρ₂) *
        dist ((riccatiMap M Q₀ Q₁ hQ₀.posSemidef hQ₁)^[k - 1] P₀)
          ((riccatiMap M Q₀ Q₁ hQ₀.posSemidef hQ₁)^[k] P₀) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 + 1 := ⟨k - 2, by omega⟩
  have hT := riccati_contractingWith_Icc hQ₀ hQ₁ hρ₁ hρ₂
  -- Banach's a-posteriori bound for the restriction to the interval, started at `P₁`
  have hxstar : IsFixedPt ((riccati_mapsTo_Icc (M := M) hQ₀ hQ₁).restrict _ _ _)
      ⟨Pstar, hPstar ▸ riccati_mem_Icc hQ₀ hQ₁ Pstar⟩ := Subtype.ext hPstar
  have h := ContractingWith.banach_aposteriori hT hxstar ⟨_, riccati_mem_Icc hQ₀ hQ₁ P₀⟩
    (k := j + 1) (Nat.le_add_left 1 j)
  rw [Subtype.dist_eq, Subtype.dist_eq, MapsTo.coe_iterate_restrict,
    MapsTo.coe_iterate_restrict, NNReal.coe_mul, Nat.add_sub_cancel] at h
  rw [Nat.add_sub_cancel]
  exact h

end PosDefThompson

/-! ## The discrete algebraic Riccati equation -/

namespace Matrix

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {A Q P_K : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ} {K : Matrix m n ℝ}

/- Proof sketch: The Woodbury identity $(P^{-1} + B R^{-1} B^{\top})^{-1} = P - P B (R + B^{\top} P
B)^{-1} B^{\top} P$, multiplied by $A^{\top}$ on the left and $A$ on the right. -/
/-- For `P ≻ 0`, the right-hand side of the discrete algebraic Riccati equation is the
linear-fractional Riccati map with `M = Aᵀ`, `Q₀ = B R⁻¹ Bᵀ`, `Q₁ = Q`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.11(iv). -/
theorem dare_eq_riccati {P : Matrix n n ℝ}
    (hP : P.PosDef)
    (hR : R.PosDef) :
    Aᵀ * P * A - Aᵀ * P * B * (R + Bᵀ * P * B)⁻¹ * Bᵀ * P * A + Q =
      Aᵀ * (P⁻¹ + B * R⁻¹ * Bᵀ)⁻¹ * A + Q := by
  -- the Woodbury identity `(P⁻¹ + B R⁻¹ Bᵀ)⁻¹ = P - P B (R + Bᵀ P B)⁻¹ Bᵀ P`
  have hS : (R + Bᵀ * P * B).PosDef := by
    simpa using hR.add_posSemidef (hP.posSemidef.conjTranspose_mul_mul_same B)
  have hPP := nonsing_inv_nonsing_inv P ((isUnit_iff_isUnit_det P).1 hP.isUnit)
  have hRR := nonsing_inv_nonsing_inv R ((isUnit_iff_isUnit_det R).1 hR.isUnit)
  rw [add_mul_mul_inv_eq_sub _ _ _ _ (isUnit_nonsing_inv_iff.2 hP.isUnit)
    (isUnit_nonsing_inv_iff.2 hR.isUnit) (by rw [hPP, hRR]; exact hS.isUnit), hPP, hRR]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

end Matrix

namespace PosDefThompson

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {A Q P_K : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ} {K : Matrix m n ℝ}

/- Proof sketch: For $X \succ 0$, let $S = R + B^{\top} X B \succ 0$ and $G = S^{-1} B^{\top} X A$.
Completing the square, with `dare_eq_riccati`, gives $Q + K^{\top} R K + (A - BK)^{\top} X (A - BK)
- \mathsf{R}(X) = (K - G)^{\top} S (K - G) \succeq 0$: the gain $u = -Kx$ costs at least the
minimum $x^{\top} \mathsf{R}(X) x$. With $\mathsf{R}_0(X) \succeq 0$ this gives $Q
\preceq \mathsf{R}(X) \preceq Q + K^{\top} R K + (A - BK)^{\top} X (A - BK)$. If $X \preceq c P_K$
with $c \ge 1$, the equation for $P_K$ bounds the right-hand side by $c P_K - (c - 1)(Q + K^{\top} R
K) \preceq c P_K$. -/
/-- For a gain `K` with Lyapunov solution `P_K ≻ 0` and `c ≥ 1`, the DARE Riccati map maps the
order interval `Q ≤ X ≤ c P_K` into itself.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.11(v). -/
theorem dare_riccati_mapsTo_Icc {c : ℝ}
    (hQ : Q.PosDef)
    (hR : R.PosDef)
    (hP_K_eq : P_K = (A - B * K)ᵀ * P_K * (A - B * K) + Q + Kᵀ * R * K)
    (hc : 1 ≤ c) :
    MapsTo (riccatiMap Aᵀ (B * R⁻¹ * Bᵀ) Q (hR.inv.posSemidef.mul_mul_conjTranspose_same B) hQ)
      {X | X.val ∈ Icc Q (c • P_K)} {X | X.val ∈ Icc Q (c • P_K)} := by
  rintro ⟨P, hP⟩ ⟨-, hPc⟩
  refine ⟨le_add_of_nonneg_left (posSemidef_riccati_sub
    (hR.inv.posSemidef.mul_mul_conjTranspose_same B) hP).nonneg, ?_⟩
  set S := R + Bᵀ * P * B with hSdef
  have hS : S.PosDef := by
    simpa using hR.add_posSemidef (hP.posSemidef.conjTranspose_mul_mul_same B)
  have hPt : Pᵀ = P := by simpa using hP.isHermitian.eq
  have hSt : Sᵀ = S := by simpa using hS.isHermitian.eq
  have hdet := (isUnit_iff_isUnit_det S).1 hS.isUnit
  -- completing the square in the input: the gain `u = -K x` is feasible
  have hsq : Aᵀ * (P⁻¹ + B * R⁻¹ * Bᵀ)⁻¹ * Aᵀᵀ + Q ≤
      Q + Kᵀ * R * K + (A - B * K)ᵀ * P * (A - B * K) := by
    rw [transpose_transpose, ← dare_eq_riccati hP hR, le_iff]
    set G := S⁻¹ * (Bᵀ * P * A)
    have hSG : S * G = Bᵀ * P * A := mul_nonsing_inv_cancel_left _ _ hdet
    have hGS : Gᵀ * S = Aᵀ * P * B := by
      rw [transpose_mul, transpose_nonsing_inv, hSt, Matrix.mul_assoc,
        nonsing_inv_mul _ hdet, Matrix.mul_one]
      simp [hPt, Matrix.mul_assoc]
    have : Q + Kᵀ * R * K + (A - B * K)ᵀ * P * (A - B * K) -
        (Aᵀ * P * A - Aᵀ * P * B * S⁻¹ * Bᵀ * P * A + Q) = (K - G)ᴴ * S * (K - G) := by
      have hexp : (K - G)ᴴ * S * (K - G) = Kᵀ * S * K - Kᵀ * (S * G) - Gᵀ * S * K +
          Gᵀ * S * G := by
        simp only [conjTranspose_eq_transpose_of_trivial, transpose_sub, Matrix.sub_mul,
          Matrix.mul_sub, Matrix.mul_assoc]
        abel
      rw [hexp, hSG, hGS]
      simp only [G, hSdef, transpose_sub, transpose_mul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      abel
    rw [this]
    exact hS.posSemidef.conjTranspose_mul_mul_same _
  have hconj : (A - B * K)ᵀ * P * (A - B * K) ≤ (A - B * K)ᵀ * (c • P_K) * (A - B * K) := by
    have := star_left_conjugate_le_conjugate hPc (A - B * K)
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have hPK : (A - B * K)ᵀ * P_K * (A - B * K) = P_K - (Q + Kᵀ * R * K) := by
    rw [eq_sub_iff_add_eq, ← add_assoc]
    exact hP_K_eq.symm
  have hQKRK : 0 ≤ Q + Kᵀ * R * K := by
    simpa using (hQ.posSemidef.add (hR.posSemidef.conjTranspose_mul_mul_same K)).nonneg
  -- the equation for `P_K` bounds the cost of the gain `K` by `c P_K`
  change Aᵀ * (P⁻¹ + B * R⁻¹ * Bᵀ)⁻¹ * Aᵀᵀ + Q ≤ c • P_K
  calc _ ≤ Q + Kᵀ * R * K + (A - B * K)ᵀ * P * (A - B * K) := hsq
    _ ≤ Q + Kᵀ * R * K + (A - B * K)ᵀ * (c • P_K) * (A - B * K) := add_le_add le_rfl hconj
    _ = c • P_K - (c - 1) • (Q + Kᵀ * R * K) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, hPK]
      module
    _ ≤ c • P_K := sub_le_self _ (smul_nonneg (by linarith) hQKRK)

/- Proof sketch: For $X, Y \in \mathcal{I}_c$, $\mathsf{R}_0(X) = \mathsf{R}(X) - Q \preceq c P_K
\preceq c \lambda_{\max}(P_K) I$ (`dare_riccati_mapsTo_Icc`), and likewise for $Y$. The contraction
estimate (`thompsonDist_riccati_le`, valid for any $M$, here $M = A^{\top}$ possibly singular) with
$a = c \lambda_{\max}(P_K)$ and $b = \max\{\lambda_{\max}(X^{-1}), \lambda_{\max}(Y^{-1})\}$ gives
$d_{T}(\mathsf{R}(X), \mathsf{R}(Y)) \le \rho_c \theta_2 \, d_{T}(X, Y)$ with $\theta_2 = b / (b +
\lambda_{\min}(Q_0)) \le 1$. -/
/-- On the order interval `Q ≤ X ≤ c P_K` the DARE Riccati map is a contraction with factor
`ρ_c = c λ_max(P_K) / (c λ_max(P_K) + λ_min(Q))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.11(v). -/
theorem dare_riccati_lipschitzOnWith_Icc {c : ℝ} {ρ_c : ℝ≥0}
    (hQ : Q.PosDef)
    (hR : R.PosDef)
    (hP_K : P_K.PosDef)
    (hP_K_eq : P_K = (A - B * K)ᵀ * P_K * (A - B * K) + Q + Kᵀ * R * K)
    (hc : 1 ≤ c)
    (hρ_c : (ρ_c : ℝ) = c * lambdaMax P_K / (c * lambdaMax P_K + lambdaMin Q)) :
    LipschitzOnWith ρ_c
      (riccatiMap Aᵀ (B * R⁻¹ * Bᵀ) Q (hR.inv.posSemidef.mul_mul_conjTranspose_same B) hQ)
      {X | X.val ∈ Icc Q (c • P_K)} := by
  have hQ₀ : (B * R⁻¹ * Bᵀ).PosSemidef := hR.inv.posSemidef.mul_mul_conjTranspose_same B
  set L := c * lambdaMax P_K
  have hL : 0 ≤ L := mul_nonneg (by linarith) (lambdaMax_nonneg hP_K.posSemidef)
  -- on the interval, `R₀(X) = R(X) - Q ≤ c P_K ≤ L I`
  have ha : ∀ Z ∈ {X : PosDefThompson n | X.val ∈ Icc Q (c • P_K)},
      Aᵀ * (Z.val⁻¹ + B * R⁻¹ * Bᵀ)⁻¹ * Aᵀᵀ ≤ L • 1 := by
    intro Z hZ
    have h : Aᵀ * (Z.val⁻¹ + B * R⁻¹ * Bᵀ)⁻¹ * Aᵀᵀ + Q ≤ c • P_K :=
      (dare_riccati_mapsTo_Icc hQ hR hP_K_eq hc hZ).2
    calc _ ≤ c • P_K := (le_add_of_nonneg_right hQ.posSemidef.nonneg).trans h
      _ ≤ c • (lambdaMax P_K • 1) :=
        smul_le_smul_of_nonneg_left (le_lambdaMax_smul_one hP_K.isHermitian) (by linarith)
      _ = L • 1 := smul_smul _ _ _
  refine LipschitzOnWith.of_dist_le_mul fun X hX Y hY => ?_
  set b := max (lambdaMax X.val⁻¹) (lambdaMax Y.val⁻¹)
  have hb : 0 ≤ b := (lambdaMax_nonneg X.posDef.inv.posSemidef).trans (le_max_left _ _)
  have hθ : b / (b + lambdaMin (B * R⁻¹ * Bᵀ)) ≤ 1 :=
    div_le_one_of_le₀ (le_add_of_nonneg_right (lambdaMin_nonneg hQ₀))
      (add_nonneg hb (lambdaMin_nonneg hQ₀))
  -- the contraction estimate, with factor `θ₂ = b / (b + λ_min(Q₀)) ≤ 1` from the inversion step
  have hd := thompsonDist_riccati_le hQ₀ hQ X.posDef Y.posDef hL hb (ha X hX) (ha Y hY)
    (le_smul_one_of_lambdaMax_le X.posDef.inv.isHermitian (le_max_left _ _))
    (le_smul_one_of_lambdaMax_le Y.posDef.inv.isHermitian (le_max_right _ _))
  rw [dist_eq, dist_eq, hρ_c]
  exact hd.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (thompsonDist_nonneg X.posDef Y.posDef) hθ)
    (div_nonneg hL (add_nonneg hL (lambdaMin_nonneg hQ.posSemidef))))

/- Proof sketch: The interval is invariant (`dare_riccati_mapsTo_Icc`) and $\mathsf{R}$ is Lipschitz
on it with factor $\rho_c = c \lambda_{\max}(P_K) / (c \lambda_{\max}(P_K) + \lambda_{\min}(Q))$
(`dare_riccati_lipschitzOnWith_Icc`); $\rho_c < 1$ because $\lambda_{\min}(Q) > 0$. -/
/-- For `n` nonempty, a gain `K` with Lyapunov solution `P_K ≻ 0` and `c ≥ 1`, the DARE Riccati map
restricted to the order interval `Q ≤ X ≤ c P_K` is a contraction. -/
theorem exists_dare_riccati_contractingWith_Icc [Nonempty n] {c : ℝ}
    (hQ : Q.PosDef)
    (hR : R.PosDef)
    (hP_K : P_K.PosDef)
    (hP_K_eq : P_K = (A - B * K)ᵀ * P_K * (A - B * K) + Q + Kᵀ * R * K)
    (hc : 1 ≤ c) :
    ∃ ρ_c : ℝ≥0,
      ContractingWith ρ_c ((dare_riccati_mapsTo_Icc hQ hR hP_K_eq hc).restrict _ _ _) := by
  have hL : 0 ≤ c * lambdaMax P_K := mul_nonneg (by linarith) (lambdaMax_nonneg hP_K.posSemidef)
  have hβ := lambdaMin_pos hQ
  exact ⟨(c * lambdaMax P_K / (c * lambdaMax P_K + lambdaMin Q)).toNNReal,
    Real.toNNReal_lt_one.2 ((div_lt_one (by linarith)).2 (by linarith)),
    (dare_riccati_lipschitzOnWith_Icc hQ hR hP_K hP_K_eq hc
      (Real.coe_toNNReal _ (div_nonneg hL (add_nonneg hL hβ.le)))).mapsToRestrict _⟩

/- Proof sketch: Every value $\mathsf{R}(X)$ satisfies $Q \preceq \mathsf{R}(X)$, and $\mathsf{R}(X)
\preceq e^{r} P_K$ for $r = d_{T}(\mathsf{R}(X), P_K)$ (`thompsonDist_le_iff_le_exp_smul`). So
$P_1 = \mathsf{R}(P_0)$ and $P^\star = \mathsf{R}(P^\star)$ lie in $\mathcal{I}_c$ for
$c = e^{\max\{d_{T}(P_1, P_K), d_{T}(P^\star, P_K)\}} \ge 1$. The set $\mathcal{I}_c$ is invariant
(`dare_riccati_mapsTo_Icc`) and $\mathsf{R}$ is a contraction on it with factor $\rho_c < 1$
(`exists_dare_riccati_contractingWith_Icc`), so by Banach's theorem
(`ContractingWith.banach_tendstoFixedPt`) the iteration of the restriction of $\mathsf{R}$ to
$\mathcal{I}_c$, started at $P_1$, converges to $P^\star$. No completeness is needed, the fixed
point being given. For $n = 0$ all distances
are $0$. -/
/-- Given a gain `K` with Lyapunov solution `P_K ≻ 0`, the DARE Riccati iteration converges to its
fixed point from every positive definite start.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.11(v). -/
theorem dare_riccati_tendsto_iterate {Pstar : PosDefThompson n}
    (hQ : Q.PosDef)
    (hR : R.PosDef)
    (hP_K : P_K.PosDef)
    (hP_K_eq : P_K = (A - B * K)ᵀ * P_K * (A - B * K) + Q + Kᵀ * R * K)
    (hPstar : IsFixedPt
      (riccatiMap Aᵀ (B * R⁻¹ * Bᵀ) Q (hR.inv.posSemidef.mul_mul_conjTranspose_same B) hQ) Pstar)
    (P₀ : PosDefThompson n) :
    Tendsto
      (fun k => (riccatiMap Aᵀ (B * R⁻¹ * Bᵀ) Q
        (hR.inv.posSemidef.mul_mul_conjTranspose_same B) hQ)^[k] P₀) atTop (𝓝 Pstar) := by
  set f := riccatiMap Aᵀ (B * R⁻¹ * Bᵀ) Q (hR.inv.posSemidef.mul_mul_conjTranspose_same B) hQ
  rcases isEmpty_or_nonempty n with hn | hn
  · exact tendsto_iff_dist_tendsto_zero.2 (by simp [dist_eq, thompsonDist_of_isEmpty])
  -- an interval `I_c` containing `P₁ = R(P₀)` and `P⋆`
  set PK : PosDefThompson n := ⟨P_K, hP_K⟩
  set d := max (dist (f P₀) PK) (dist Pstar PK)
  set c := Real.exp d
  have hc : 1 ≤ c := Real.one_le_exp (le_max_of_le_left dist_nonneg)
  set I := {X : PosDefThompson n | X.val ∈ Icc Q (c • P_K)}
  have hmem : ∀ Z, dist (f Z) PK ≤ d → f Z ∈ I := fun Z hZ =>
    ⟨le_add_of_nonneg_left (posSemidef_riccati_sub
        (hR.inv.posSemidef.mul_mul_conjTranspose_same B) Z.posDef).nonneg,
      ((thompsonDist_le_iff_le_exp_smul (f Z).posDef hP_K _).1 le_rfl).2.trans
        (smul_le_smul_of_nonneg_right (Real.exp_le_exp.2 hZ) hP_K.posSemidef.nonneg)⟩
  have hPI : Pstar ∈ I := by
    rw [← hPstar.eq]
    exact hmem Pstar (by rw [hPstar.eq]; exact le_max_right _ _)
  -- Banach for the restriction of `R` to `I_c`, a contraction with fixed point `P⋆`, from `P₁`
  obtain ⟨ρ, hT⟩ := exists_dare_riccati_contractingWith_Icc hQ hR hP_K hP_K_eq hc
  have hfix : IsFixedPt ((dare_riccati_mapsTo_Icc hQ hR hP_K_eq hc).restrict f I I)
      ⟨Pstar, hPI⟩ := Subtype.ext hPstar.eq
  have h := ContractingWith.banach_tendstoFixedPt hT hfix ⟨f P₀, hmem P₀ (le_max_left _ _)⟩
  rw [← tendsto_add_atTop_iff_nat 1]
  refine ((continuous_subtype_val.tendsto _).comp h).congr fun k => ?_
  rw [Function.comp_apply, MapsTo.iterate_restrict, Function.iterate_succ_apply]
  rfl

end PosDefThompson

namespace Matrix

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
  {A Q P_K : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ} {K : Matrix m n ℝ}

/- Proof sketch: By `dare_eq_riccati`, the positive definite solutions are the fixed points of the
Riccati map $\mathsf{R}$ of `dare_riccati_mapsTo_Icc`. Existence: the interval $\mathcal{I}_1 = \{Q
\preceq X \preceq P_K\}$ contains $P_K$ (by the equation for $P_K$), is invariant
(`dare_riccati_mapsTo_Icc`), and $\mathsf{R}$ is a contraction on it
(`exists_dare_riccati_contractingWith_Icc`). It is closed for $d_{T}$: if $d_{T}(X, Z) < r$ with
$Z \in \mathcal{I}_1$, then $e^{-r} Q \preceq X \preceq e^{r} P_K$ (`thompsonDist_le_iff`), and
$r \to 0$ gives $X \in \mathcal{I}_1$. So it is complete (`completeSpace`), and Banach's theorem
(`ContractingWith.exists_fixedPoint'`) gives a fixed point $P^\star$. Uniqueness: from a second
solution $P$ the Riccati iteration is constant, and it converges to $P^\star$
(`dare_riccati_tendsto_iterate`), so $P = P^\star$. For $n = 0$, $P_K$ is the solution. -/
/-- Given a gain `K` with Lyapunov solution `P_K ≻ 0`, the discrete algebraic Riccati equation has
exactly one positive definite solution.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.11(v). -/
theorem dare_existsUnique_posDef
    (hQ : Q.PosDef)
    (hR : R.PosDef)
    (hP_K : P_K.PosDef)
    (hP_K_eq : P_K = (A - B * K)ᵀ * P_K * (A - B * K) + Q + Kᵀ * R * K) :
    ∃! P : Matrix n n ℝ, P.PosDef ∧
      P = Aᵀ * P * A - Aᵀ * P * B * (R + Bᵀ * P * B)⁻¹ * Bᵀ * P * A + Q := by
  classical
  set f := PosDefThompson.riccatiMap Aᵀ (B * R⁻¹ * Bᵀ) Q
    (hR.inv.posSemidef.mul_mul_conjTranspose_same B) hQ
  -- the positive definite solutions are the fixed points of the Riccati map
  have hfix : ∀ P (hP : P.PosDef),
      P = Aᵀ * P * A - Aᵀ * P * B * (R + Bᵀ * P * B)⁻¹ * Bᵀ * P * A + Q ↔ IsFixedPt f ⟨P, hP⟩ := by
    intro P hP
    rw [dare_eq_riccati hP hR, IsFixedPt, eq_comm]
    simp [f, PosDefThompson.riccatiMap]
  obtain ⟨Y, hY⟩ : ∃ Y, IsFixedPt f Y := by
    rcases isEmpty_or_nonempty n with hn | hn
    · exact ⟨⟨P_K, hP_K⟩, (hfix P_K hP_K).1 (Subsingleton.elim _ _)⟩
    -- Banach on the interval `I₁ = {Q ≤ X ≤ P_K}`
    set I := {X : PosDefThompson n | X.val ∈ Icc Q ((1 : ℝ) • P_K)}
    have hPK : (⟨P_K, hP_K⟩ : PosDefThompson n) ∈ I := by
      refine ⟨?_, (one_smul ℝ P_K).ge⟩
      calc Q ≤ (A - B * K)ᵀ * P_K * (A - B * K) + Q + Kᵀ * R * K :=
            le_add_of_le_of_nonneg (le_add_of_nonneg_left (by
              simpa using (hP_K.posSemidef.conjTranspose_mul_mul_same (A - B * K)).nonneg))
              (by simpa using (hR.posSemidef.conjTranspose_mul_mul_same K).nonneg)
        _ = P_K := hP_K_eq.symm
    -- `I₁` is closed: the order-interval description passes to Thompson limits
    have hclosed : IsClosed I := by
      refine isClosed_of_closure_subset fun X hX => ?_
      have key : ∀ r > 0, Real.exp (-r) • Q ≤ X.val ∧ X.val ≤ Real.exp r • ((1 : ℝ) • P_K) := by
        intro r hr
        obtain ⟨Z, ⟨hQZ, hZP⟩, hXZ⟩ := Metric.mem_closure_iff.1 hX r hr
        obtain ⟨h₁, h₂⟩ := (thompsonDist_le_iff X.posDef Z.posDef hr.le).1 hXZ.le
        exact ⟨(smul_le_smul_of_nonneg_left hQZ (Real.exp_pos _).le).trans h₁,
          h₂.trans (smul_le_smul_of_nonneg_left hZP (Real.exp_pos _).le)⟩
      -- let `r → 0⁺`: the factors `e^{∓r}` tend to `1`
      have hlim : ∀ (g : ℝ → ℝ) (S : Matrix n n ℝ), Continuous g → g 0 = 1 →
          Tendsto (fun r => g r • S) (𝓝[>] 0) (𝓝 S) := fun g S hg hg0 =>
        ((hg.smul continuous_const).tendsto' 0 S (by simp [hg0])).mono_left nhdsWithin_le_nhds
      exact ⟨le_of_tendsto (hlim _ Q (Real.continuous_exp.comp continuous_neg) (by simp))
          (eventually_nhdsWithin_of_forall fun r hr => (key r hr).1),
        ge_of_tendsto (hlim _ _ Real.continuous_exp Real.exp_zero)
          (eventually_nhdsWithin_of_forall fun r hr => (key r hr).2)⟩
    have hmaps := PosDefThompson.dare_riccati_mapsTo_Icc hQ hR hP_K_eq le_rfl
    obtain ⟨ρ, hT⟩ :=
      PosDefThompson.exists_dare_riccati_contractingWith_Icc hQ hR hP_K hP_K_eq le_rfl
    have := PosDefThompson.completeSpace (n := n)
    obtain ⟨Y, -, hY, -⟩ := ContractingWith.exists_fixedPoint' hclosed.isComplete hmaps hT hPK
      (edist_ne_top _ _)
    exact ⟨Y, hY⟩
  refine ⟨Y.val, ⟨Y.posDef, (hfix _ Y.posDef).2 hY⟩, fun P ⟨hP, hPeq⟩ => ?_⟩
  -- a second solution is a fixed point, and the iteration from it converges to `Y`
  have h := PosDefThompson.dare_riccati_tendsto_iterate hQ hR hP_K hP_K_eq hY ⟨P, hP⟩
  rw [show (fun k => f^[k] ⟨P, hP⟩) = fun _ => ⟨P, hP⟩ from
    funext fun k => (((hfix P hP).1 hPeq).iterate k).eq] at h
  exact congrArg PosDefThompson.val (tendsto_const_nhds_iff.1 h)

end Matrix
