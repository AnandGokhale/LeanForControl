/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import ControlLib.Contraction.Neural.NonEuclidean
public import ControlLib.Contraction.Norms.Dual
public import ControlLib.Contraction.Norms.NormDesign.HurwitzSchur

/-!
# Recurrent neural networks: Euclidean contractivity certificates

Mixed slopes in the Euclidean norm, the eight linear matrix inequality certificates for the
Hopfield and firing-rate models in continuous and discrete time, their relations (activation
classes, time domains, duality), and symmetric synaptic matrices, the leaky discrete-time model,
Schur and Hurwitz diagonal stability, worst-case vertices and interconnections.
-/

@[expose] public section

open Matrix Set
open scoped NNReal MatrixOrder

namespace Neural

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Mixed slopes in the Euclidean norm -/

/-- `μ₂(-I₂) = -1`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 10.11. -/
@[blueprint "ctds:rem:neural-mixed-slopes:uniform-min"
  (title := "Euclidean log norm at the lower uniform vertex")
  (latexEnv := "lemma")
  (statement := /-- $\mu_2(-I_2) = -1$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~10.11. -/)
  (proof := /-- $-I_2$ is symmetric with eigenvalue $-1$. -/)]
theorem logNorm_two_neg_one :
    (VectorNorm.lpNorm ℝ 2).logNorm (-1 : Matrix (Fin 2) (Fin 2) ℝ) = -1 := by
  refine le_antisymm ((logNorm_euclidean_le_iff _ _).2 fun v => ?_) ?_
  · simp [neg_mulVec]
  · have h := (logNorm_euclidean_le_iff (-1 : Matrix (Fin 2) (Fin 2) ℝ) _).1 le_rfl ![1, 0]
    simp [dotProduct, Fin.sum_univ_two, neg_mulVec] at h
    linarith

/-- For the skew-symmetric `A = [0, a; -a, 0]`, `μ₂(-I₂ + A) = -1`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 10.11. -/
@[blueprint "ctds:rem:neural-mixed-slopes:uniform-max"
  (title := "Euclidean log norm at the upper uniform vertex")
  (latexEnv := "lemma")
  (statement := /-- For $A = \left[\begin{smallmatrix} 0 & a \\ -a & 0 \end{smallmatrix}\right]$,
    $\mu_2(-I_2 + A) = -1$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~10.11. -/)
  (proof := /-- The symmetric part of $-I_2 + A$ is $-I_2$. -/)]
theorem logNorm_two_neg_one_add_skew (a : ℝ) :
    (VectorNorm.lpNorm ℝ 2).logNorm (-1 + !![(0 : ℝ), a; -a, 0]) = -1 := by
  refine le_antisymm ((logNorm_euclidean_le_iff _ _).2 fun v => ?_) ?_
  · simp [dotProduct, Fin.sum_univ_two, mulVec]
    nlinarith
  · have h := (logNorm_euclidean_le_iff (-1 + !![(0 : ℝ), a; -a, 0]) _).1 le_rfl ![1, 0]
    simp [dotProduct, Fin.sum_univ_two, mulVec] at h
    linarith

/-- For `a > 0`, `μ₂(-I₂ + diag(1, 0) A) = -1 + a/2`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 10.11. -/
@[blueprint "ctds:rem:neural-mixed-slopes:mixed"
  (title := "Euclidean log norm at a mixed vertex")
  (latexEnv := "lemma")
  (statement := /-- For $a > 0$, $\mu_2(-I_2 + \operatorname{diag}(1, 0) A) = -1 + a/2$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~10.11. -/)
  (proof := /-- The symmetric part is $\left[\begin{smallmatrix} -1 & a/2 \\ a/2 & -1
    \end{smallmatrix}\right]$, with largest eigenvalue $-1 + a/2$. -/)]
theorem logNorm_two_neg_one_add_diagonal_mul_skew {a : ℝ} (ha : 0 < a) :
    (VectorNorm.lpNorm ℝ 2).logNorm (-1 + diagonal ![1, 0] * !![(0 : ℝ), a; -a, 0]) = -1 + a / 2 :=
      by
  refine le_antisymm ((logNorm_euclidean_le_iff _ _).2 fun v => ?_) ?_
  · simp [dotProduct, Fin.sum_univ_two, mulVec]
    nlinarith [mul_nonneg ha.le (sq_nonneg (v 0 - v 1))]
  · have h := (logNorm_euclidean_le_iff
      (-1 + diagonal ![1, 0] * !![(0 : ℝ), a; -a, 0]) _).1 le_rfl ![1, 1]
    simp [dotProduct, Fin.sum_univ_two, mulVec] at h
    linarith

/-- For `a ≥ 2`, the firing-rate model with `C = I₂` and the skew-symmetric `A` is not absolutely
contracting in `‖·‖₂` over the `(0, 1)` slope-restricted activations, although both uniform
vertices have log norm `-1`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 10.11. -/
@[blueprint "ctds:rem:neural-mixed-slopes:no-absolute"
  (title := "Mixed slopes exclude absolute Euclidean contractivity")
  (latexEnv := "lemma")
  (statement := /-- For $a \ge 2$, $C = I_2$ and $A = \left[\begin{smallmatrix} 0 & a \\ -a & 0
    \end{smallmatrix}\right]$, $\sup_\Phi \operatorname{osL}_2(f_{\mathrm{FR}}(\cdot, u)) \ge 0$
    over the $(0, 1)$ slope-restricted activation functions.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~10.11. -/)
  (proof := /-- \cref{ctds:cor:neural-vertices:firing-rate} and
    \cref{ctds:rem:neural-mixed-slopes:mixed}. -/)]
theorem zero_le_iSup_oneSidedLipschitz_firingRateField_skew {a : ℝ} (ha : 2 ≤ a)
    (u : Fin 2 → ℝ) :
    0 ≤ ⨆ (φ : Fin 2 → ℝ → ℝ) (_ : ∀ i, SlopeRestricted 0 1 (φ i)),
      (VectorNorm.lpNorm ℝ 2).oneSidedLipschitz univ
        (firingRateField 1 !![(0 : ℝ), a; -a, 0] φ u) := by
  rw [iSup_oneSidedLipschitz_firingRateField (c := 1) zero_le_one _ u]
  refine le_trans ?_ (le_iSup₂ (f := fun (d : Fin 2 → ℝ) (_ : ∀ i, d i = 0 ∨ d i = 1) =>
    (((VectorNorm.lpNorm ℝ 2).logNorm (firingRateVertex 1 !![(0 : ℝ), a; -a, 0] d) : ℝ) : EReal))
    ![1, 0] (fun i => by fin_cases i <;> simp))
  rw [firingRateVertex, show diagonal (1 : Fin 2 → ℝ) = 1 from diagonal_one,
    logNorm_two_neg_one_add_diagonal_mul_skew (by linarith)]
  exact_mod_cast (by linarith : (0 : ℝ) ≤ -1 + a / 2)

/-! ### Quadratic forms and incremental multipliers -/

/-- If `-[A, B; C, D] ⪰ 0`, then `aᵀAa + aᵀBb + bᵀCa + bᵀDb ≤ 0` for all `a`, `b`. -/
@[blueprint "lem:neural-form-nonpos-of-posSemidef-neg-fromBlocks"
  (title := "Quadratic form of a negative semidefinite block matrix")
  (latexEnv := "lemma")
  (statement := /-- If $\left[\begin{smallmatrix} A & B \\ C & D \end{smallmatrix}\right]
    \preceq 0$, then $a^\top A a + a^\top B b + b^\top C a + b^\top D b \le 0$ for all vectors
    $a$, $b$. -/)
  (proof := /-- Evaluate the quadratic form at $(a, b)$
    (\cref{lem:lure-dotProduct-fromBlocks-mulVec}). -/)]
theorem form_nonpos_of_posSemidef_neg_fromBlocks {k l : Type*} [Fintype k] [Fintype l]
    {A : Matrix k k ℝ} {B : Matrix k l ℝ} {C : Matrix l k ℝ} {D : Matrix l l ℝ}
    (h : (-fromBlocks A B C D).PosSemidef) (a : k → ℝ) (b : l → ℝ) :
    a ⬝ᵥ (A *ᵥ a) + a ⬝ᵥ (B *ᵥ b) + b ⬝ᵥ (C *ᵥ a) + b ⬝ᵥ (D *ᵥ b) ≤ 0 := by
  have := h.dotProduct_mulVec_nonneg (Sum.elim a b)
  rw [star_trivial, neg_mulVec, dotProduct_neg, Lure.dotProduct_fromBlocks_mulVec] at this
  linarith

/-- **The `1`-Lipschitz multiplier**: for `1`-Lipschitz activation functions and `Λ = [λ] ⪰ 0`,
`(Φ(s) - Φ(t))ᵀ Λ (Φ(s) - Φ(t)) ≤ (s - t)ᵀ Λ (s - t)`. -/
@[blueprint "lem:neural-dotProduct-diagonal-mulVec-elementwise-le"
  (title := "Diagonal multiplier of $1$-Lipschitz activation functions")
  (latexEnv := "lemma")
  (statement := /-- For $1$-Lipschitz activation functions with elementwise map $\Phi$
    (\cref{def:elementwiseMap}), $\lambda \ge 0$ and $s, t \in \mathbb{R}^n$,
    $(\Phi(s) - \Phi(t))^\top [\lambda] (\Phi(s) - \Phi(t)) \le (s - t)^\top [\lambda] (s - t)$.
    -/)
  (proof := /-- Entrywise, $(\varphi_i(s_i) - \varphi_i(t_i))^2 \le (s_i - t_i)^2$. -/)]
theorem dotProduct_diagonal_mulVec_elementwise_le {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, LipschitzWith 1 (φ i)) {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) (s t : ι → ℝ) :
    (elementwiseMap φ s - elementwiseMap φ t) ⬝ᵥ
        (diagonal lam *ᵥ (elementwiseMap φ s - elementwiseMap φ t)) ≤
      (s - t) ⬝ᵥ (diagonal lam *ᵥ (s - t)) := by
  simp only [mulVec_diagonal, dotProduct, Pi.sub_apply, elementwiseMap_apply]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : |φ i (s i) - φ i (t i)| ≤ |s i - t i| := by
    simpa [Real.dist_eq] using (hφ i).dist_le_mul (s i) (t i)
  have h2 : (φ i (s i) - φ i (t i)) ^ 2 ≤ (s i - t i) ^ 2 := sq_le_sq.2 h1
  nlinarith [hlam i]

/-- **The slope-restricted multiplier**: for `(0, 1)` slope-restricted activation functions and
`Λ = [λ] ⪰ 0`, `0 ≤ (Φ(s) - Φ(t))ᵀ Λ (s - t - (Φ(s) - Φ(t)))`. -/
@[blueprint "lem:neural-zero-le-dotProduct-diagonal-mulVec-elementwise"
  (title := "Diagonal multiplier of $(0, 1)$ slope-restricted activation functions")
  (latexEnv := "lemma")
  (statement := /-- For $(0, 1)$ slope-restricted activation functions with elementwise map
    $\Phi$ (\cref{def:elementwiseMap}), $\lambda \ge 0$ and $s, t \in \mathbb{R}^n$,
    $0 \le (\Phi(s) - \Phi(t))^\top [\lambda] \bigl(s - t - (\Phi(s) - \Phi(t))\bigr)$. -/)
  (proof := /-- Entrywise, with $\delta = \varphi_i(s_i) - \varphi_i(t_i)$ and $z = s_i - t_i$,
    $0 \le \delta z \le z^2$ gives $\delta (z - \delta) \ge 0$; for $z = 0$, $\delta = 0$. -/)]
theorem zero_le_dotProduct_diagonal_mulVec_elementwise {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, SlopeRestricted 0 1 (φ i)) {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) (s t : ι → ℝ) :
    0 ≤ (elementwiseMap φ s - elementwiseMap φ t) ⬝ᵥ
        (diagonal lam *ᵥ (s - t - (elementwiseMap φ s - elementwiseMap φ t))) := by
  simp only [mulVec_diagonal, dotProduct, Pi.sub_apply, elementwiseMap_apply]
  refine Finset.sum_nonneg fun i _ => ?_
  obtain ⟨h1, h2⟩ := hφ i (s i) (t i)
  set d := φ i (s i) - φ i (t i)
  set z := s i - t i
  have key : 0 ≤ d * (z - d) := by
    rcases eq_or_ne z 0 with hz | hz
    · have : s i = t i := by linarith [show s i - t i = 0 from hz]
      simp [d, this]
    · have hz2 : 0 < z ^ 2 := by positivity
      nlinarith [sq_nonneg (d - z), sq_nonneg d]
  nlinarith [hlam i]

/-- **Gram block matrices**: for `Λ ⪰ 0`, `[XᵀΛX, XᵀΛY; YᵀΛX, YᵀΛY] ⪰ 0`. -/
@[blueprint "lem:neural-posSemidef-fromBlocks-gram"
  (title := "Positive semidefinite Gram block matrices")
  (latexEnv := "lemma")
  (statement := /-- For $\Lambda \succeq 0$ and matrices $X$, $Y$ with as many rows as $\Lambda$,
    \[ \begin{bmatrix} X^\top \Lambda X & X^\top \Lambda Y \\ Y^\top \Lambda X &
    Y^\top \Lambda Y \end{bmatrix} \succeq 0. \] -/)
  (proof := /-- The matrix is $[X, Y]^\top \Lambda [X, Y]$. -/)]
theorem posSemidef_fromBlocks_gram {k m l : Type*} [Fintype k] [Finite m] [Finite l]
    {Λ : Matrix k k ℝ} (hΛ : Λ.PosSemidef) (X : Matrix k m ℝ) (Y : Matrix k l ℝ) :
    (fromBlocks (Xᵀ * Λ * X) (Xᵀ * Λ * Y) (Yᵀ * Λ * X) (Yᵀ * Λ * Y)).PosSemidef := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite l
  have := hΛ.conjTranspose_mul_mul_same (fromCols X Y)
  simpa [conjTranspose_eq_transpose_of_trivial, transpose_fromCols, fromRows_mul_fromCols,
    Matrix.mul_assoc, mul_fromCols] using this

/-- If `-[A, B; C, D] ⪰ 0`, then `-A ⪰ 0`. -/
@[blueprint "lem:neural-posSemidef-of-neg-fromBlocks-inl"
  (title := "Upper left block of a negative semidefinite block matrix")
  (latexEnv := "lemma")
  (statement := /-- If $\left[\begin{smallmatrix} A & B \\ C & D \end{smallmatrix}\right]
    \preceq 0$, then $A \preceq 0$. -/)
  (proof := /-- A principal submatrix of a positive semidefinite matrix is positive
    semidefinite. -/)]
theorem posSemidef_of_neg_fromBlocks_inl {k l : Type*}
    {A : Matrix k k ℝ} {B : Matrix k l ℝ} {C : Matrix l k ℝ} {D : Matrix l l ℝ}
    (h : (-fromBlocks A B C D).PosSemidef) : (-A).PosSemidef := by
  convert h.submatrix Sum.inl using 1
  ext i j
  simp

/-- If `-[A, B; C, D] ⪰ 0`, then `-D ⪰ 0`. -/
@[blueprint "lem:neural-posSemidef-of-neg-fromBlocks-inr"
  (title := "Lower right block of a negative semidefinite block matrix")
  (latexEnv := "lemma")
  (statement := /-- If $\left[\begin{smallmatrix} A & B \\ C & D \end{smallmatrix}\right]
    \preceq 0$, then $D \preceq 0$. -/)
  (proof := /-- A principal submatrix of a positive semidefinite matrix is positive
    semidefinite. -/)]
theorem posSemidef_of_neg_fromBlocks_inr {k l : Type*}
    {A : Matrix k k ℝ} {B : Matrix k l ℝ} {C : Matrix l k ℝ} {D : Matrix l l ℝ}
    (h : (-fromBlocks A B C D).PosSemidef) : (-D).PosSemidef := by
  convert h.submatrix Sum.inr using 1
  ext i j
  simp

/-- For `λ` with nonzero entries, `[λ]⁻¹ = [λ⁻¹]`. -/
@[blueprint "lem:neural-inv-diagonal-of-ne-zero"
  (title := "Inverse of an invertible diagonal matrix")
  (latexEnv := "lemma")
  (statement := /-- If $\lambda_i \neq 0$ for all $i$, then $[\lambda]^{-1} = [\lambda^{-1}]$,
    with $\lambda^{-1}$ the entrywise inverse. -/)
  (proof := /-- $[\lambda][\lambda^{-1}] = I_n$. -/)]
theorem inv_diagonal_of_ne_zero {lam : ι → ℝ} (hlam : ∀ i, lam i ≠ 0) :
    (diagonal lam)⁻¹ = diagonal lam⁻¹ := by
  refine inv_eq_right_inv ?_
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  simp [hlam i]

/-- For `Λ ≻ 0`, `BᵀΛB ⪯ 0` forces `B = 0`. -/
@[blueprint "lem:neural-eq-zero-of-posSemidef-neg-transpose-mul-mul"
  (title := "Vanishing of a negative semidefinite congruence")
  (latexEnv := "lemma")
  (statement := /-- If $\Lambda \succ 0$ and $B^\top \Lambda B \preceq 0$, then $B = 0$. -/)
  (proof := /-- For every $v$, $(Bv)^\top \Lambda (Bv) \le 0$ forces $Bv = 0$. -/)]
theorem eq_zero_of_posSemidef_neg_transpose_mul_mul {k l : Type*} [Fintype k] [Finite l]
    {Λ : Matrix k k ℝ} (hΛ : Λ.PosDef) {B : Matrix k l ℝ}
    (h : (-(Bᵀ * Λ * B)).PosSemidef) : B = 0 := by
  have := Fintype.ofFinite l
  refine Matrix.ext_iff_mulVec.2 fun v => ?_
  by_contra hv
  have h1 := hΛ.dotProduct_mulVec_pos (x := B *ᵥ v) (by simpa using hv)
  have h2 := h.dotProduct_mulVec_nonneg v
  rw [star_trivial, neg_mulVec, dotProduct_neg, Lure.dotProduct_transpose_mul_mul_mulVec] at h2
  rw [star_trivial] at h1
  simp only [zero_mulVec] at *
  linarith

/-- **Block diagonal semidefinite matrices**: if `X ⪰ 0` and `Y ⪰ 0`, then `[X, 0; 0, Y] ⪰ 0`. -/
@[blueprint "lem:neural-posSemidef-fromBlocks-diag"
  (title := "Block diagonal positive semidefinite matrices")
  (latexEnv := "lemma")
  (statement := /-- If $X \succeq 0$ and $Y \succeq 0$, then
    $\left[\begin{smallmatrix} X & 0 \\ 0 & Y \end{smallmatrix}\right] \succeq 0$. -/)
  (proof := /-- The quadratic form at $(a, b)$ is $a^\top X a + b^\top Y b$
    (\cref{lem:lure-dotProduct-fromBlocks-mulVec}). -/)]
theorem posSemidef_fromBlocks_diag {k l : Type*} [Finite k] [Finite l]
    {X : Matrix k k ℝ} {Y : Matrix l l ℝ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    (fromBlocks X 0 0 Y).PosSemidef := by
  have := Fintype.ofFinite k
  have := Fintype.ofFinite l
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · rw [IsHermitian, fromBlocks_conjTranspose, hX.isHermitian.eq, hY.isHermitian.eq]
    simp
  · rw [← Sum.elim_comp_inl_inr v, star_trivial, Lure.dotProduct_fromBlocks_mulVec]
    simp only [zero_mulVec, dotProduct_zero, add_zero]
    exact add_nonneg (by simpa using hX.dotProduct_mulVec_nonneg (v ∘ Sum.inl))
      (by simpa using hY.dotProduct_mulVec_nonneg (v ∘ Sum.inr))

omit [DecidableEq ι] in
/-- **Lipschitz bounds in a weighted Euclidean norm**: if `ℓ ≥ 0` and
`(T x - T y)ᵀ P (T x - T y) ≤ ℓ² (x - y)ᵀ P (x - y)` for all `x`, `y`, then `T` is Lipschitz
with constant `ℓ` in `‖·‖_{2,P^{1/2}}`. -/
@[blueprint "lem:neural-lipschitzConstant-weightedEuclidean-le-ofReal"
  (title := "Lipschitz bounds from quadratic bounds in a weighted Euclidean norm")
  (latexEnv := "lemma")
  (statement := /-- Let $P \succ 0$ and $\ell \ge 0$.  If
    $(T(x) - T(y))^\top P (T(x) - T(y)) \le \ell^2 (x - y)^\top P (x - y)$ for all $x, y$, then
    the minimal Lipschitz constant of $T$ in $\|\cdot\|_{2,P^{1/2}}$
    (\cref{def:vectorNorm-lipschitzConstant}, \cref{def:vectorNorm-weightedEuclidean}) is at
    most $\ell$. -/)
  (proof := /-- \cref{lem:vectorNorm-lipschitzConstant-le-iff} and
    \cref{lem:vectorNorm-weightedEuclidean-le-of-sq-le}. -/)]
theorem lipschitzConstant_weightedEuclidean_le_ofReal {P : Matrix ι ι ℝ} (hP : P.PosDef)
    {T : (ι → ℝ) → ι → ℝ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (h : ∀ x y, (T x - T y) ⬝ᵥ (P *ᵥ (T x - T y)) ≤ ℓ ^ 2 * ((x - y) ⬝ᵥ (P *ᵥ (x - y)))) :
    (VectorNorm.weightedEuclidean hP).lipschitzConstant univ T ≤ ENNReal.ofReal ℓ := by
  change _ ≤ ((ℓ.toNNReal : ℝ≥0) : ENNReal)
  rw [VectorNorm.lipschitzConstant_le_iff]
  intro x _ y _
  rw [Real.coe_toNNReal _ hℓ]
  exact VectorNorm.weightedEuclidean_le_of_sq_le hP hℓ (h x y)

/-! ### Dual norms and transposes -/

omit [DecidableEq ι] in
/-- `|xᵀ y| ≤ N(x) N*(y)`. -/
@[blueprint "lem:neural-abs-dotProduct-le-mul-dual"
  (title := "Hölder inequality for a norm and its dual")
  (latexEnv := "lemma")
  (statement := /-- For every norm $N$ on $\mathbb{R}^n$ and all $x, y$,
    $|x^\top y| \le N(x)\, N^*(y)$ (\cref{def:vectorNorm-dual}). -/)
  (proof := /-- $N^*(y)$ is the operator norm of $x \mapsto x^\top y$. -/)]
theorem abs_dotProduct_le_mul_dual (N : VectorNorm ℝ (ι → ℝ)) (x y : ι → ℝ) :
    |x ⬝ᵥ y| ≤ N x * N.dual y := by
  have h := (VectorNorm.dotFunctional N y).le_opNorm (WithVectorNorm.of N x)
  have e : VectorNorm.dotFunctional N y (WithVectorNorm.of N x) = x ⬝ᵥ y := by
    simp [VectorNorm.dotFunctional]
  rw [e, Real.norm_eq_abs, WithVectorNorm.norm_of, mul_comm] at h
  exact h

omit [DecidableEq ι] in
/-- If `b ≥ 0` and `xᵀ y ≤ b N(x)` for all `x`, then `N*(y) ≤ b`. -/
@[blueprint "lem:neural-dual-le-of-dotProduct-le"
  (title := "Upper bounds on a dual norm")
  (latexEnv := "lemma")
  (statement := /-- Let $N$ be a norm on $\mathbb{R}^n$, $y \in \mathbb{R}^n$ and $b \ge 0$.  If
    $x^\top y \le b\, N(x)$ for all $x$, then $N^*(y) \le b$ (\cref{def:vectorNorm-dual}). -/)
  (proof := /-- Apply the bound to $x$ and $-x$ to get $|x^\top y| \le b\, N(x)$, a bound on the
    operator norm of $x \mapsto x^\top y$. -/)]
theorem dual_le_of_dotProduct_le (N : VectorNorm ℝ (ι → ℝ)) {y : ι → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x, x ⬝ᵥ y ≤ b * N x) : N.dual y ≤ b := by
  change ‖VectorNorm.dotFunctional N y‖ ≤ b
  refine ContinuousLinearMap.opNorm_le_bound _ hb fun z => ?_
  have e : VectorNorm.dotFunctional N y z = z.vec ⬝ᵥ y := by
    simp [VectorNorm.dotFunctional]
  rw [e, Real.norm_eq_abs, abs_le, WithVectorNorm.norm_def]
  constructor
  · have := h (-z.vec)
    rw [neg_dotProduct, map_neg_eq_map] at this
    linarith
  · exact h z.vec

omit [DecidableEq ι] in
/-- Every `x` has a dual vector: some `y` with `N*(y) ≤ 1` and `xᵀ y = N(x)`. -/
@[blueprint "lem:neural-exists-dual-le-one-dotProduct-eq"
  (title := "Dual vectors")
  (latexEnv := "lemma")
  (statement := /-- For every norm $N$ on $\mathbb{R}^n$ and every $x$, there is $y$ with
    $N^*(y) \le 1$ and $x^\top y = N(x)$ (\cref{def:vectorNorm-dual}). -/)
  (proof := /-- The Hahn--Banach theorem gives a functional $g$ of norm at most $1$ with
    $g(x) = N(x)$; it is $z \mapsto z^\top y$ with $y_i = g(e_i)$. -/)]
theorem exists_dual_le_one_dotProduct_eq (N : VectorNorm ℝ (ι → ℝ)) (x : ι → ℝ) :
    ∃ y, N.dual y ≤ 1 ∧ x ⬝ᵥ y = N x := by
  classical
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' ℝ (WithVectorNorm.of N x)
  set y : ι → ℝ := fun i => g (WithVectorNorm.of N (Pi.single i 1))
  have hy : VectorNorm.dotFunctional N y = g := by
    ext z
    have hz : z = ∑ i, z.vec i • WithVectorNorm.of N (Pi.single i 1) := by
      apply (WithVectorNorm.equiv N).symm.injective
      ext j
      simp [map_sum, Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hz]
    simp [VectorNorm.dotFunctional, map_sum, y, dotProduct]
  refine ⟨y, ?_, ?_⟩
  · change ‖VectorNorm.dotFunctional N y‖ ≤ 1
    rwa [hy]
  · have := congrArg (· (WithVectorNorm.of N x)) hy
    simpa [hgx, VectorNorm.dotFunctional] using this

/-- `‖Aᵀ‖_{N*} = ‖A‖_N`. -/
@[blueprint "lem:neural-opNorm-dual-transpose"
  (title := "Induced norm of the transpose in the dual norm")
  (latexEnv := "lemma")
  (statement := /-- For every norm $N$ on $\mathbb{R}^n$ and $A \in \mathbb{R}^{n \times n}$,
    $\|A^\top\|_{N^*} = \|A\|_N$ (\cref{def:vectorNorm-opNorm}, \cref{def:vectorNorm-dual}). -/)
  (proof := /-- $x^\top A^\top y = (A x)^\top y$.  The bound $|x^\top y| \le N(x) N^*(y)$
    (\cref{lem:neural-abs-dotProduct-le-mul-dual}) and \cref{lem:neural-dual-le-of-dotProduct-le}
    give $\|A^\top\|_{N^*} \le \|A\|_N$; a dual vector of $A x$
    (\cref{lem:neural-exists-dual-le-one-dotProduct-eq}) gives the reverse bound. -/)]
theorem opNorm_dual_transpose (N : VectorNorm ℝ (ι → ℝ)) (A : Matrix ι ι ℝ) :
    N.dual.opNorm Aᵀ = N.opNorm A := by
  have hT : ∀ x y : ι → ℝ, x ⬝ᵥ (Aᵀ *ᵥ y) = (A *ᵥ x) ⬝ᵥ y := fun x y => by
    rw [dotProduct_mulVec, vecMul_transpose]
  refine le_antisymm (N.dual.opNorm_le_bound _ (N.opNorm_nonneg A) fun y => ?_)
    (N.opNorm_le_bound _ (N.dual.opNorm_nonneg _) fun x => ?_)
  · refine dual_le_of_dotProduct_le N (by positivity [N.opNorm_nonneg A, apply_nonneg N.dual y])
      fun x => ?_
    rw [hT]
    have h1 := (le_abs_self _).trans (abs_dotProduct_le_mul_dual N (A *ᵥ x) y)
    have h2 := N.le_opNorm A x
    nlinarith [apply_nonneg N.dual y, apply_nonneg N x]
  · obtain ⟨y, hy, hxy⟩ := exists_dual_le_one_dotProduct_eq N (A *ᵥ x)
    rw [← hxy, ← hT]
    have h1 := (le_abs_self _).trans (abs_dotProduct_le_mul_dual N x (Aᵀ *ᵥ y))
    have h2 := N.dual.le_opNorm Aᵀ y
    have h3 := mul_le_mul_of_nonneg_left h2 (apply_nonneg N x)
    have h4 := mul_le_mul_of_nonneg_left hy
      (mul_nonneg (apply_nonneg N x) (N.dual.opNorm_nonneg Aᵀ))
    nlinarith

/-- `μ_{N*}(Aᵀ) = μ_N(A)`. -/
@[blueprint "lem:neural-logNorm-dual-transpose"
  (title := "Log norm of the transpose in the dual norm")
  (latexEnv := "lemma")
  (statement := /-- For every norm $N$ on $\mathbb{R}^n$ and $A \in \mathbb{R}^{n \times n}$,
    $\mu_{N^*}(A^\top) = \mu_N(A)$ (\cref{def:vectorNorm-logNorm}, \cref{def:vectorNorm-dual}). -/)
  (proof := /-- $I_n + h A^\top = (I_n + h A)^\top$, so
    \cref{lem:neural-opNorm-dual-transpose} makes the two difference quotients equal. -/)]
theorem logNorm_dual_transpose (N : VectorNorm ℝ (ι → ℝ)) (A : Matrix ι ι ℝ) :
    N.dual.logNorm Aᵀ = N.logNorm A := by
  rw [VectorNorm.logNorm_eq_derivWithin, VectorNorm.logNorm_eq_derivWithin]
  congr 1
  funext h
  rw [show (1 : Matrix ι ι ℝ) + h • Aᵀ = (1 + h • A)ᵀ by simp, opNorm_dual_transpose]

/-! ### Euclidean contractivity certificates -/

/-- **Certificate, continuous-time firing-rate model, 1-Lipschitz activations**: if the certificate
holds, the
model is strongly infinitesimally contracting with rate `c` with respect to `‖·‖_{2,P^{1/2}}`, for
every input.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.12, equation
(10.11). -/
@[blueprint "ctds:thm:neural-certificates:firing-rate-Lipschitz-ct"
  (title := "Certificate, continuous-time firing-rate, $1$-Lipschitz")
  (statement := /-- Let $C \succ 0$ be diagonal, $P \succ 0$, $\Lambda = [\lambda] \succ 0$ and $c >
    0$.  If the certificate \cref{ctds:eq:neural-certificates:firing-rate-Lipschitz-ct} holds, then
    for $1$-Lipschitz activation
    functions and every input $u$ the continuous-time firing-rate model is strongly infinitesimally
    contracting with rate $c$ with respect to
    $\|\cdot\|_{2,P^{1/2}}$ (\cref{def:vectorNorm-weightedEuclidean}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.12, equation (10.11). -/)
  (proof := /-- The model is a Lur'e system with matrices $(-C, I_n, A)$ or $(-C, A, I_n)$ (in
    discrete time $C = 0$); the elementwise multipliers (\cref{ctds:lemma:imm-elementwise:iii}) turn
    the Lur'e LMI into the certificate, and the absolute contractivity theorem
    (\cref{ctds:thm:absolute-contractivity:i-ct}, \cref{ctds:thm:absolute-contractivity:i-dt})
    concludes. -/)]
theorem oneSidedLipschitz_firingRateField_le_of_firingRateLipschitzCTCertificate
    {γ : ι → ℝ} {A P : Matrix ι ι ℝ} (hP : P.PosDef)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) {c : ℝ}
    (hcert : IsFiringRateLipschitzCTCertificate γ A P lam c) {φ : ι → ℝ → ℝ}
      (hφ : ∀ i, LipschitzWith 1 (φ i)) (u : ι → ℝ) :
    (VectorNorm.weightedEuclidean hP).oneSidedLipschitz univ (firingRateField γ A φ u) ≤
      ((-c : ℝ) : EReal) := by
  rw [VectorNorm.oneSidedLipschitz_weightedEuclidean_le_iff]
  intro x _ y _
  set a := x - y
  set b := elementwiseMap φ (A *ᵥ x + u) - elementwiseMap φ (A *ᵥ y + u)
  have hf : firingRateField γ A φ u x - firingRateField γ A φ u y = -(diagonal γ *ᵥ a) + b := by
    simp only [firingRateField, firingRateMap, a, b, mulVec_sub]; abel
  have hab : A *ᵥ x + u - (A *ᵥ y + u) = A *ᵥ a := by simp [a, mulVec_sub]
  have hm : b ⬝ᵥ (diagonal lam *ᵥ b) ≤ (A *ᵥ a) ⬝ᵥ (diagonal lam *ᵥ (A *ᵥ a)) := by
    have := dotProduct_diagonal_mulVec_elementwise_le hφ (fun i => (hlam i).le)
      (A *ᵥ x + u) (A *ᵥ y + u)
    rwa [hab] at this
  have hd : a ⬝ᵥ (diagonal γ *ᵥ (P *ᵥ a)) = (diagonal γ *ᵥ a) ⬝ᵥ (P *ᵥ a) := by
    rw [(isSymm_diagonal _).dotProduct_mulVec_comm, dotProduct_comm]
  have hq := form_nonpos_of_posSemidef_neg_fromBlocks hcert a b
  have hs := fun v w => hP.isHermitian.isSymm.dotProduct_mulVec_comm (x := v) (y := w)
  simp only [add_mulVec, sub_mulVec, smul_mulVec, ← mulVec_mulVec, neg_mulVec, dotProduct_add,
    dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul] at hq ⊢
  rw [hf]
  simp only [neg_dotProduct, add_dotProduct]
  rw [hs a (diagonal γ *ᵥ a), Lure.dotProduct_transpose_mulVec_left] at hq
  linarith [hs b a]

/-- **Certificate, discrete-time firing-rate model, 1-Lipschitz activations**: if the certificate
holds, the
model is strongly contracting with factor `ℓ` with respect to `‖·‖_{2,P^{1/2}}`, for every input.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.12, equation
(10.12). -/
@[blueprint "ctds:thm:neural-certificates:firing-rate-Lipschitz-dt"
  (title := "Certificate, discrete-time firing-rate, $1$-Lipschitz")
  (statement := /-- Let $P \succ 0$, $\Lambda = [\lambda] \succ 0$ and $\ell \in [0, 1)$.  If the
    certificate \cref{ctds:eq:neural-certificates:firing-rate-Lipschitz-dt} holds, then for
    $1$-Lipschitz activation
    functions and every input $u$ the discrete-time firing-rate model is strongly contracting with
    factor $\ell$ with respect to
    $\|\cdot\|_{2,P^{1/2}}$ (\cref{def:vectorNorm-weightedEuclidean}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.12, equation (10.12). -/)
  (proof := /-- The model is a Lur'e system with matrices $(-C, I_n, A)$ or $(-C, A, I_n)$ (in
    discrete time $C = 0$); the elementwise multipliers (\cref{ctds:lemma:imm-elementwise:iii}) turn
    the Lur'e LMI into the certificate, and the absolute contractivity theorem
    (\cref{ctds:thm:absolute-contractivity:i-ct}, \cref{ctds:thm:absolute-contractivity:i-dt})
    concludes. -/)]
theorem lipschitzConstant_firingRateMap_le_of_firingRateLipschitzDTCertificate {A P : Matrix ι ι ℝ}
    (hP : P.PosDef) {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) {ℓ : ℝ}
    (hℓ : ℓ ∈ Ico (0 : ℝ) 1)
    (hcert : IsFiringRateLipschitzDTCertificate A P lam ℓ) {φ : ι → ℝ → ℝ}
      (hφ : ∀ i, LipschitzWith 1 (φ i)) (u : ι → ℝ) :
    (VectorNorm.weightedEuclidean hP).lipschitzConstant univ (firingRateMap A φ u) ≤
      ENNReal.ofReal ℓ := by
  refine lipschitzConstant_weightedEuclidean_le_ofReal hP hℓ.1 fun x y => ?_
  set a := x - y
  set b := firingRateMap A φ u x - firingRateMap A φ u y
  have hab : A *ᵥ x + u - (A *ᵥ y + u) = A *ᵥ a := by simp [a, mulVec_sub]
  have hm : b ⬝ᵥ (diagonal lam *ᵥ b) ≤ (A *ᵥ a) ⬝ᵥ (diagonal lam *ᵥ (A *ᵥ a)) := by
    have := dotProduct_diagonal_mulVec_elementwise_le hφ (fun i => (hlam i).le)
      (A *ᵥ x + u) (A *ᵥ y + u)
    rwa [hab] at this
  have hq := form_nonpos_of_posSemidef_neg_fromBlocks hcert a b
  simp only [sub_mulVec, smul_mulVec, ← mulVec_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, zero_mulVec,
    dotProduct_zero] at hq
  rw [Lure.dotProduct_transpose_mulVec_left] at hq
  linarith

/-- The continuous-time `(0, 1)` slope-restricted firing-rate certificate gives the bound
`osL ≤ -c` for every real `c`, every `γ` and every `Λ ⪰ 0`. -/
@[blueprint "lem:neural-oneSidedLipschitz-firingRateField-le-of-isFiringRateSlopeCTCertificate"
  (title := "The slope-restricted firing-rate certificate, any rate")
  (latexEnv := "lemma")
  (statement := /-- Let $P \succ 0$, $\lambda \ge 0$ and $c \in \mathbb{R}$.  If the certificate
    \cref{ctds:eq:neural-certificates:firing-rate-slope-ct} holds, then for $(0, 1)$
    slope-restricted activation functions and every input $u$,
    $\operatorname{osL}(f_{\mathrm{FR}}(\cdot, u)) \le -c$ with respect to
    $\|\cdot\|_{2,P^{1/2}}$ (\cref{def:vectorNorm-weightedEuclidean}). -/)
  (proof := /-- With $a = x - y$ and $b$ the increment of the activations, the slope multiplier
    $b^\top \Lambda (A a - b) \ge 0$
    (\cref{lem:neural-zero-le-dotProduct-diagonal-mulVec-elementwise}) and the quadratic form of
    the certificate (\cref{lem:neural-form-nonpos-of-posSemidef-neg-fromBlocks}) give
    $(f(x) - f(y))^\top P a \le -c\, a^\top P a$. -/)]
theorem oneSidedLipschitz_firingRateField_le_of_isFiringRateSlopeCTCertificate
    {γ : ι → ℝ} {A P : Matrix ι ι ℝ} (hP : P.PosDef) {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {c : ℝ} (hcert : IsFiringRateSlopeCTCertificate γ A P lam c) {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, SlopeRestricted 0 1 (φ i)) (u : ι → ℝ) :
    (VectorNorm.weightedEuclidean hP).oneSidedLipschitz univ (firingRateField γ A φ u) ≤
      ((-c : ℝ) : EReal) := by
  rw [VectorNorm.oneSidedLipschitz_weightedEuclidean_le_iff]
  intro x _ y _
  set a := x - y
  set b := elementwiseMap φ (A *ᵥ x + u) - elementwiseMap φ (A *ᵥ y + u)
  have hf : firingRateField γ A φ u x - firingRateField γ A φ u y = -(diagonal γ *ᵥ a) + b := by
    simp only [firingRateField, firingRateMap, a, b, mulVec_sub]; abel
  have hab : A *ᵥ x + u - (A *ᵥ y + u) = A *ᵥ a := by simp [a, mulVec_sub]
  have hm : 0 ≤ b ⬝ᵥ (diagonal lam *ᵥ (A *ᵥ a - b)) := by
    have := zero_le_dotProduct_diagonal_mulVec_elementwise hφ hlam
      (A *ᵥ x + u) (A *ᵥ y + u)
    rwa [hab] at this
  have hd : a ⬝ᵥ (diagonal γ *ᵥ (P *ᵥ a)) = (diagonal γ *ᵥ a) ⬝ᵥ (P *ᵥ a) := by
    rw [(isSymm_diagonal _).dotProduct_mulVec_comm, dotProduct_comm]
  have hq := form_nonpos_of_posSemidef_neg_fromBlocks hcert a b
  have hs := fun v w => hP.isHermitian.isSymm.dotProduct_mulVec_comm (x := v) (y := w)
  simp only [add_mulVec, sub_mulVec, smul_mulVec, ← mulVec_mulVec, dotProduct_add,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, mulVec_sub] at hq hm ⊢
  rw [hf]
  simp only [neg_dotProduct, add_dotProduct]
  rw [hs a (diagonal γ *ᵥ a), Lure.dotProduct_transpose_mulVec_left] at hq
  linarith [hs b a, (isSymm_diagonal lam).dotProduct_mulVec_comm (x := b) (y := (A *ᵥ a))]

/-- **Certificate, continuous-time firing-rate model, (0, 1) slope-restricted activations**: if the
certificate holds, the
model is strongly infinitesimally contracting with rate `c` with respect to `‖·‖_{2,P^{1/2}}`, for
every input.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.12, equation
(10.13). -/
@[blueprint "ctds:thm:neural-certificates:firing-rate-slope-ct"
  (title := "Certificate, continuous-time firing-rate, $(0, 1)$ slope-restricted")
  (statement := /-- Let $C \succ 0$ be diagonal, $P \succ 0$, $\Lambda = [\lambda] \succ 0$ and $c >
    0$.  If the certificate \cref{ctds:eq:neural-certificates:firing-rate-slope-ct} holds, then for
    $(0, 1)$ slope-restricted activation
    functions and every input $u$ the continuous-time firing-rate model is strongly infinitesimally
    contracting with rate $c$ with respect to
    $\|\cdot\|_{2,P^{1/2}}$ (\cref{def:vectorNorm-weightedEuclidean}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.12, equation (10.13). -/)
  (proof := /-- The model is a Lur'e system with matrices $(-C, I_n, A)$ or $(-C, A, I_n)$ (in
    discrete time $C = 0$); the elementwise multipliers (\cref{ctds:lemma:imm-elementwise:iii}) turn
    the Lur'e LMI into the certificate, and the absolute contractivity theorem
    (\cref{ctds:thm:absolute-contractivity:i-ct}, \cref{ctds:thm:absolute-contractivity:i-dt})
    concludes. -/)]
theorem oneSidedLipschitz_firingRateField_le_of_firingRateSlopeCTCertificate
    {γ : ι → ℝ} {A P : Matrix ι ι ℝ}
    (hP : P.PosDef)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) {c : ℝ}
    (hcert : IsFiringRateSlopeCTCertificate γ A P lam c) {φ : ι → ℝ → ℝ}
      (hφ : ∀ i, SlopeRestricted 0 1 (φ i)) (u : ι → ℝ) :
    (VectorNorm.weightedEuclidean hP).oneSidedLipschitz univ (firingRateField γ A φ u) ≤
      ((-c : ℝ) : EReal) := by
  exact oneSidedLipschitz_firingRateField_le_of_isFiringRateSlopeCTCertificate hP
    (fun i => (hlam i).le) hcert hφ u

/-- **Certificate, discrete-time firing-rate model, (0, 1) slope-restricted activations**: if the
certificate holds, the
model is strongly contracting with factor `ℓ` with respect to `‖·‖_{2,P^{1/2}}`, for every input.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.12, equation
(10.14). -/
@[blueprint "ctds:thm:neural-certificates:firing-rate-slope-dt"
  (title := "Certificate, discrete-time firing-rate, $(0, 1)$ slope-restricted")
  (statement := /-- Let $P \succ 0$, $\Lambda = [\lambda] \succ 0$ and $\ell \in [0, 1)$.  If the
    certificate \cref{ctds:eq:neural-certificates:firing-rate-slope-dt} holds, then for $(0, 1)$
    slope-restricted activation
    functions and every input $u$ the discrete-time firing-rate model is strongly contracting with
    factor $\ell$ with respect to
    $\|\cdot\|_{2,P^{1/2}}$ (\cref{def:vectorNorm-weightedEuclidean}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.12, equation (10.14). -/)
  (proof := /-- The model is a Lur'e system with matrices $(-C, I_n, A)$ or $(-C, A, I_n)$ (in
    discrete time $C = 0$); the elementwise multipliers (\cref{ctds:lemma:imm-elementwise:iii}) turn
    the Lur'e LMI into the certificate, and the absolute contractivity theorem
    (\cref{ctds:thm:absolute-contractivity:i-ct}, \cref{ctds:thm:absolute-contractivity:i-dt})
    concludes. -/)]
theorem lipschitzConstant_firingRateMap_le_of_firingRateSlopeDTCertificate {A P : Matrix ι ι ℝ}
    (hP : P.PosDef) {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) {ℓ : ℝ}
    (hℓ : ℓ ∈ Ico (0 : ℝ) 1)
    (hcert : IsFiringRateSlopeDTCertificate A P lam ℓ) {φ : ι → ℝ → ℝ}
      (hφ : ∀ i, SlopeRestricted 0 1 (φ i)) (u : ι → ℝ) :
    (VectorNorm.weightedEuclidean hP).lipschitzConstant univ (firingRateMap A φ u) ≤
      ENNReal.ofReal ℓ := by
  refine lipschitzConstant_weightedEuclidean_le_ofReal hP hℓ.1 fun x y => ?_
  set a := x - y
  set b := firingRateMap A φ u x - firingRateMap A φ u y
  have hab : A *ᵥ x + u - (A *ᵥ y + u) = A *ᵥ a := by simp [a, mulVec_sub]
  have hm : 0 ≤ b ⬝ᵥ (diagonal lam *ᵥ (A *ᵥ a - b)) := by
    have := zero_le_dotProduct_diagonal_mulVec_elementwise hφ (fun i => (hlam i).le)
      (A *ᵥ x + u) (A *ᵥ y + u)
    rwa [hab] at this
  have hq := form_nonpos_of_posSemidef_neg_fromBlocks hcert a b
  simp only [sub_mulVec, smul_mulVec, ← mulVec_mulVec, neg_mulVec,
    dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, mulVec_sub, neg_smul] at hq hm
  rw [Lure.dotProduct_transpose_mulVec_left] at hq
  linarith [(isSymm_diagonal lam).dotProduct_mulVec_comm (x := b) (y := (A *ᵥ a))]

/-- **Certificate, continuous-time Hopfield model, 1-Lipschitz activations**: if the certificate
holds, the
model is strongly infinitesimally contracting with rate `c` with respect to `‖·‖_{2,P^{1/2}}`, for
every input.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.12, equation
(10.15). -/
@[blueprint "ctds:thm:neural-certificates:Hopfield-Lipschitz-ct"
  (title := "Certificate, continuous-time Hopfield, $1$-Lipschitz")
  (statement := /-- Let $C \succ 0$ be diagonal, $P \succ 0$, $\Lambda = [\lambda] \succ 0$ and $c >
    0$.  If the certificate \cref{ctds:eq:neural-certificates:Hopfield-Lipschitz-ct} holds, then for
    $1$-Lipschitz activation
    functions and every input $u$ the continuous-time Hopfield model is strongly infinitesimally
    contracting with rate $c$ with respect to
    $\|\cdot\|_{2,P^{1/2}}$ (\cref{def:vectorNorm-weightedEuclidean}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.12, equation (10.15). -/)
  (proof := /-- The model is a Lur'e system with matrices $(-C, I_n, A)$ or $(-C, A, I_n)$ (in
    discrete time $C = 0$); the elementwise multipliers (\cref{ctds:lemma:imm-elementwise:iii}) turn
    the Lur'e LMI into the certificate, and the absolute contractivity theorem
    (\cref{ctds:thm:absolute-contractivity:i-ct}, \cref{ctds:thm:absolute-contractivity:i-dt})
    concludes. -/)]
theorem oneSidedLipschitz_hopfieldField_le_of_hopfieldLipschitzCTCertificate
    {γ : ι → ℝ} {A P : Matrix ι ι ℝ}
    (hP : P.PosDef)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) {c : ℝ}
    (hcert : IsHopfieldLipschitzCTCertificate γ A P lam c) {φ : ι → ℝ → ℝ}
      (hφ : ∀ i, LipschitzWith 1 (φ i)) (u : ι → ℝ) :
    (VectorNorm.weightedEuclidean hP).oneSidedLipschitz univ (hopfieldField γ A φ u) ≤
      ((-c : ℝ) : EReal) := by
  rw [VectorNorm.oneSidedLipschitz_weightedEuclidean_le_iff]
  intro x _ y _
  set a := x - y
  set b := elementwiseMap φ x - elementwiseMap φ y
  have hf : hopfieldField γ A φ u x - hopfieldField γ A φ u y =
      -(diagonal γ *ᵥ a) + A *ᵥ b := by
    simp only [hopfieldField, hopfieldMap, a, b, mulVec_sub]; abel
  have hm : b ⬝ᵥ (diagonal lam *ᵥ b) ≤ a ⬝ᵥ (diagonal lam *ᵥ a) :=
    dotProduct_diagonal_mulVec_elementwise_le hφ (fun i => (hlam i).le) x y
  have hd : a ⬝ᵥ (diagonal γ *ᵥ (P *ᵥ a)) = (diagonal γ *ᵥ a) ⬝ᵥ (P *ᵥ a) := by
    rw [(isSymm_diagonal _).dotProduct_mulVec_comm, dotProduct_comm]
  have hq := form_nonpos_of_posSemidef_neg_fromBlocks hcert a b
  have hs := fun v w => hP.isHermitian.isSymm.dotProduct_mulVec_comm (x := v) (y := w)
  simp only [add_mulVec, sub_mulVec, smul_mulVec, ← mulVec_mulVec, neg_mulVec, dotProduct_add,
    dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul] at hq ⊢
  rw [hf]
  simp only [neg_dotProduct, add_dotProduct]
  rw [hs a (diagonal γ *ᵥ a), Lure.dotProduct_transpose_mulVec_left] at hq
  linarith [hs (A *ᵥ b) a]

/-- **Certificate, discrete-time Hopfield model, 1-Lipschitz activations**: if the certificate
holds, the
model is strongly contracting with factor `ℓ` with respect to `‖·‖_{2,P^{1/2}}`, for every input.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.12, equation
(10.16). -/
@[blueprint "ctds:thm:neural-certificates:Hopfield-Lipschitz-dt"
  (title := "Certificate, discrete-time Hopfield, $1$-Lipschitz")
  (statement := /-- Let $P \succ 0$, $\Lambda = [\lambda] \succ 0$ and $\ell \in [0, 1)$.  If the
    certificate \cref{ctds:eq:neural-certificates:Hopfield-Lipschitz-dt} holds, then for
    $1$-Lipschitz activation
    functions and every input $u$ the discrete-time Hopfield model is strongly contracting with
    factor $\ell$ with respect to
    $\|\cdot\|_{2,P^{1/2}}$ (\cref{def:vectorNorm-weightedEuclidean}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.12, equation (10.16). -/)
  (proof := /-- The model is a Lur'e system with matrices $(-C, I_n, A)$ or $(-C, A, I_n)$ (in
    discrete time $C = 0$); the elementwise multipliers (\cref{ctds:lemma:imm-elementwise:iii}) turn
    the Lur'e LMI into the certificate, and the absolute contractivity theorem
    (\cref{ctds:thm:absolute-contractivity:i-ct}, \cref{ctds:thm:absolute-contractivity:i-dt})
    concludes. -/)]
theorem lipschitzConstant_hopfieldMap_le_of_hopfieldLipschitzDTCertificate {A P : Matrix ι ι ℝ}
    (hP : P.PosDef) {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) {ℓ : ℝ}
    (hℓ : ℓ ∈ Ico (0 : ℝ) 1)
    (hcert : IsHopfieldLipschitzDTCertificate A P lam ℓ) {φ : ι → ℝ → ℝ}
      (hφ : ∀ i, LipschitzWith 1 (φ i)) (u : ι → ℝ) :
    (VectorNorm.weightedEuclidean hP).lipschitzConstant univ (hopfieldMap A φ u) ≤
      ENNReal.ofReal ℓ := by
  refine lipschitzConstant_weightedEuclidean_le_ofReal hP hℓ.1 fun x y => ?_
  set a := x - y
  set b := elementwiseMap φ x - elementwiseMap φ y
  have hT : hopfieldMap A φ u x - hopfieldMap A φ u y = A *ᵥ b := by
    simp only [hopfieldMap, b, mulVec_sub]; abel
  have hm : b ⬝ᵥ (diagonal lam *ᵥ b) ≤ a ⬝ᵥ (diagonal lam *ᵥ a) :=
    dotProduct_diagonal_mulVec_elementwise_le hφ (fun i => (hlam i).le) x y
  have hq := form_nonpos_of_posSemidef_neg_fromBlocks hcert a b
  simp only [sub_mulVec, smul_mulVec, ← mulVec_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, zero_mulVec,
    dotProduct_zero] at hq
  rw [Lure.dotProduct_transpose_mulVec_left] at hq
  rw [hT]
  linarith

/-- **Certificate, continuous-time Hopfield model, (0, 1) slope-restricted activations**: if the
certificate holds, the
model is strongly infinitesimally contracting with rate `c` with respect to `‖·‖_{2,P^{1/2}}`, for
every input.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.12, equation
(10.17). -/
@[blueprint "ctds:thm:neural-certificates:Hopfield-slope-ct"
  (title := "Certificate, continuous-time Hopfield, $(0, 1)$ slope-restricted")
  (statement := /-- Let $C \succ 0$ be diagonal, $P \succ 0$, $\Lambda = [\lambda] \succ 0$ and $c >
    0$.  If the certificate \cref{ctds:eq:neural-certificates:Hopfield-slope-ct} holds, then for
    $(0, 1)$ slope-restricted activation
    functions and every input $u$ the continuous-time Hopfield model is strongly infinitesimally
    contracting with rate $c$ with respect to
    $\|\cdot\|_{2,P^{1/2}}$ (\cref{def:vectorNorm-weightedEuclidean}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.12, equation (10.17). -/)
  (proof := /-- The model is a Lur'e system with matrices $(-C, I_n, A)$ or $(-C, A, I_n)$ (in
    discrete time $C = 0$); the elementwise multipliers (\cref{ctds:lemma:imm-elementwise:iii}) turn
    the Lur'e LMI into the certificate, and the absolute contractivity theorem
    (\cref{ctds:thm:absolute-contractivity:i-ct}, \cref{ctds:thm:absolute-contractivity:i-dt})
    concludes. -/)]
theorem oneSidedLipschitz_hopfieldField_le_of_hopfieldSlopeCTCertificate
    {γ : ι → ℝ} {A P : Matrix ι ι ℝ}
    (hP : P.PosDef)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) {c : ℝ}
    (hcert : IsHopfieldSlopeCTCertificate γ A P lam c) {φ : ι → ℝ → ℝ}
      (hφ : ∀ i, SlopeRestricted 0 1 (φ i)) (u : ι → ℝ) :
    (VectorNorm.weightedEuclidean hP).oneSidedLipschitz univ (hopfieldField γ A φ u) ≤
      ((-c : ℝ) : EReal) := by
  rw [VectorNorm.oneSidedLipschitz_weightedEuclidean_le_iff]
  intro x _ y _
  set a := x - y
  set b := elementwiseMap φ x - elementwiseMap φ y
  have hf : hopfieldField γ A φ u x - hopfieldField γ A φ u y =
      -(diagonal γ *ᵥ a) + A *ᵥ b := by
    simp only [hopfieldField, hopfieldMap, a, b, mulVec_sub]; abel
  have hm : 0 ≤ b ⬝ᵥ (diagonal lam *ᵥ (a - b)) :=
    zero_le_dotProduct_diagonal_mulVec_elementwise hφ (fun i => (hlam i).le) x y
  have hd : a ⬝ᵥ (diagonal γ *ᵥ (P *ᵥ a)) = (diagonal γ *ᵥ a) ⬝ᵥ (P *ᵥ a) := by
    rw [(isSymm_diagonal _).dotProduct_mulVec_comm, dotProduct_comm]
  have hq := form_nonpos_of_posSemidef_neg_fromBlocks hcert a b
  have hs := fun v w => hP.isHermitian.isSymm.dotProduct_mulVec_comm (x := v) (y := w)
  simp only [add_mulVec, sub_mulVec, smul_mulVec, ← mulVec_mulVec, neg_mulVec, dotProduct_add,
    dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, mulVec_sub, neg_smul] at hq hm ⊢
  rw [hf]
  simp only [neg_dotProduct, add_dotProduct]
  rw [hs a (diagonal γ *ᵥ a), Lure.dotProduct_transpose_mulVec_left] at hq
  linarith [hs (A *ᵥ b) a, (isSymm_diagonal lam).dotProduct_mulVec_comm (x := b) (y := a)]

/-- **Certificate, discrete-time Hopfield model, (0, 1) slope-restricted activations**: if the
certificate holds, the
model is strongly contracting with factor `ℓ` with respect to `‖·‖_{2,P^{1/2}}`, for every input.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.12, equation
(10.18). -/
@[blueprint "ctds:thm:neural-certificates:Hopfield-slope-dt"
  (title := "Certificate, discrete-time Hopfield, $(0, 1)$ slope-restricted")
  (statement := /-- Let $P \succ 0$, $\Lambda = [\lambda] \succ 0$ and $\ell \in [0, 1)$.  If the
    certificate \cref{ctds:eq:neural-certificates:Hopfield-slope-dt} holds, then for $(0, 1)$
    slope-restricted activation
    functions and every input $u$ the discrete-time Hopfield model is strongly contracting with
    factor $\ell$ with respect to
    $\|\cdot\|_{2,P^{1/2}}$ (\cref{def:vectorNorm-weightedEuclidean}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.12, equation (10.18). -/)
  (proof := /-- The model is a Lur'e system with matrices $(-C, I_n, A)$ or $(-C, A, I_n)$ (in
    discrete time $C = 0$); the elementwise multipliers (\cref{ctds:lemma:imm-elementwise:iii}) turn
    the Lur'e LMI into the certificate, and the absolute contractivity theorem
    (\cref{ctds:thm:absolute-contractivity:i-ct}, \cref{ctds:thm:absolute-contractivity:i-dt})
    concludes. -/)]
theorem lipschitzConstant_hopfieldMap_le_of_hopfieldSlopeDTCertificate {A P : Matrix ι ι ℝ}
    (hP : P.PosDef) {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) {ℓ : ℝ}
    (hℓ : ℓ ∈ Ico (0 : ℝ) 1)
    (hcert : IsHopfieldSlopeDTCertificate A P lam ℓ) {φ : ι → ℝ → ℝ}
      (hφ : ∀ i, SlopeRestricted 0 1 (φ i)) (u : ι → ℝ) :
    (VectorNorm.weightedEuclidean hP).lipschitzConstant univ (hopfieldMap A φ u) ≤
      ENNReal.ofReal ℓ := by
  refine lipschitzConstant_weightedEuclidean_le_ofReal hP hℓ.1 fun x y => ?_
  set a := x - y
  set b := elementwiseMap φ x - elementwiseMap φ y
  have hT : hopfieldMap A φ u x - hopfieldMap A φ u y = A *ᵥ b := by
    simp only [hopfieldMap, b, mulVec_sub]; abel
  have hm : 0 ≤ b ⬝ᵥ (diagonal lam *ᵥ (a - b)) :=
    zero_le_dotProduct_diagonal_mulVec_elementwise hφ (fun i => (hlam i).le) x y
  have hq := form_nonpos_of_posSemidef_neg_fromBlocks hcert a b
  simp only [sub_mulVec, smul_mulVec, ← mulVec_mulVec, neg_mulVec,
    dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, mulVec_sub, neg_smul] at hq hm
  rw [Lure.dotProduct_transpose_mulVec_left] at hq
  rw [hT]
  linarith [(isSymm_diagonal lam).dotProduct_mulVec_comm (x := b) (y := a)]

/-! ### Relations among the certificates -/

/-- **Activation classes, continuous-time firing-rate**: the `1`-Lipschitz certificate implies the
`(0, 1)`
slope-restricted certificate with the same data.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.13 (i). -/
@[blueprint "ctds:thm:neural-certificates-relations:classes:firing-rate-ct"
  (title := "From $1$-Lipschitz to slope-restricted certificates, continuous-time firing-rate")
  (statement := /-- For diagonal $\Lambda \succeq 0$, if the continuous-time firing-rate certificate
    for $1$-Lipschitz
    activation functions holds with $P$, $\Lambda$ and rate $c$, then the
    certificate for $(0, 1)$ slope-restricted activation functions holds with the same data
    (\cref{ctds:eq:neural-certificates:firing-rate-Lipschitz-ct},
    \cref{ctds:eq:neural-certificates:firing-rate-slope-ct}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.13 (i). -/)
  (proof := /-- As quadratic forms in the increments, the slope-restricted certificate is the
    $1$-Lipschitz one plus the nonpositive term $-\Delta\Phi^\top \Lambda \Delta\Phi +
    \Delta y^\top \Lambda \Delta y - (\Delta y - \Delta\Phi)^\top \Lambda (\Delta y - \Delta\Phi)$
    rearranged. -/)]
theorem isFiringRateSlopeCTCertificate_of_firingRateLipschitzCTCertificate
    {γ : ι → ℝ} {A P : Matrix ι ι ℝ}
    {lam : ι → ℝ} {c : ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (h : IsFiringRateLipschitzCTCertificate γ A P lam c) :
      IsFiringRateSlopeCTCertificate γ A P lam c := by
  have hΛ : (diagonal lam).PosSemidef := PosSemidef.diagonal (fun i => hlam i)
  have := h.add (posSemidef_fromBlocks_gram hΛ A (-1))
  unfold IsFiringRateSlopeCTCertificate
  convert this using 1
  rw [fromBlocks_neg, fromBlocks_neg, fromBlocks_add]
  congr 1 <;> (try simp only [transpose_neg, transpose_one, Matrix.mul_neg, Matrix.mul_one,
    Matrix.neg_mul, Matrix.one_mul, neg_neg, neg_smul, two_smul]) <;> abel

/-- **Activation classes, discrete-time firing-rate**: the `1`-Lipschitz certificate implies the
`(0, 1)`
slope-restricted certificate with the same data.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.13 (i). -/
@[blueprint "ctds:thm:neural-certificates-relations:classes:firing-rate-dt"
  (title := "From $1$-Lipschitz to slope-restricted certificates, discrete-time firing-rate")
  (statement := /-- For diagonal $\Lambda \succeq 0$, if the discrete-time firing-rate certificate
    for $1$-Lipschitz
    activation functions holds with $P$, $\Lambda$ and factor $\ell$, then the
    certificate for $(0, 1)$ slope-restricted activation functions holds with the same data
    (\cref{ctds:eq:neural-certificates:firing-rate-Lipschitz-dt},
    \cref{ctds:eq:neural-certificates:firing-rate-slope-dt}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.13 (i). -/)
  (proof := /-- As quadratic forms in the increments, the slope-restricted certificate is the
    $1$-Lipschitz one plus the nonpositive term $-\Delta\Phi^\top \Lambda \Delta\Phi +
    \Delta y^\top \Lambda \Delta y - (\Delta y - \Delta\Phi)^\top \Lambda (\Delta y - \Delta\Phi)$
    rearranged. -/)]
theorem isFiringRateSlopeDTCertificate_of_firingRateLipschitzDTCertificate {A P : Matrix ι ι ℝ}
    {lam : ι → ℝ} {ℓ : ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (h : IsFiringRateLipschitzDTCertificate A P lam ℓ) :
      IsFiringRateSlopeDTCertificate A P lam ℓ := by
  have hΛ : (diagonal lam).PosSemidef := PosSemidef.diagonal (fun i => hlam i)
  have := h.add (posSemidef_fromBlocks_gram hΛ A (-1))
  unfold IsFiringRateSlopeDTCertificate
  convert this using 1
  rw [fromBlocks_neg, fromBlocks_neg, fromBlocks_add]
  congr 1 <;> simp only [transpose_neg, transpose_one, Matrix.mul_neg, Matrix.mul_one,
    Matrix.neg_mul, Matrix.one_mul, neg_neg, neg_smul, two_smul] <;> abel

/-- **Activation classes, continuous-time Hopfield**: the `1`-Lipschitz certificate implies the
`(0, 1)`
slope-restricted certificate with the same data.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.13 (i). -/
@[blueprint "ctds:thm:neural-certificates-relations:classes:Hopfield-ct"
  (title := "From $1$-Lipschitz to slope-restricted certificates, continuous-time Hopfield")
  (statement := /-- For diagonal $\Lambda \succeq 0$, if the continuous-time Hopfield certificate
    for $1$-Lipschitz
    activation functions holds with $P$, $\Lambda$ and rate $c$, then the
    certificate for $(0, 1)$ slope-restricted activation functions holds with the same data
    (\cref{ctds:eq:neural-certificates:Hopfield-Lipschitz-ct},
    \cref{ctds:eq:neural-certificates:Hopfield-slope-ct}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.13 (i). -/)
  (proof := /-- As quadratic forms in the increments, the slope-restricted certificate is the
    $1$-Lipschitz one plus the nonpositive term $-\Delta\Phi^\top \Lambda \Delta\Phi +
    \Delta y^\top \Lambda \Delta y - (\Delta y - \Delta\Phi)^\top \Lambda (\Delta y - \Delta\Phi)$
    rearranged. -/)]
theorem isHopfieldSlopeCTCertificate_of_hopfieldLipschitzCTCertificate
    {γ : ι → ℝ} {A P : Matrix ι ι ℝ}
    {lam : ι → ℝ} {c : ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (h : IsHopfieldLipschitzCTCertificate γ A P lam c) :
      IsHopfieldSlopeCTCertificate γ A P lam c := by
  have hΛ : (diagonal lam).PosSemidef := PosSemidef.diagonal (fun i => hlam i)
  have := h.add (posSemidef_fromBlocks_gram hΛ (1 : Matrix ι ι ℝ) (-1))
  unfold IsHopfieldSlopeCTCertificate
  convert this using 1
  rw [fromBlocks_neg, fromBlocks_neg, fromBlocks_add]
  congr 1 <;> simp only [transpose_neg, transpose_one, Matrix.mul_neg, Matrix.mul_one,
    Matrix.neg_mul, Matrix.one_mul, neg_neg, neg_smul, two_smul] <;> abel

/-- **Activation classes, discrete-time Hopfield**: the `1`-Lipschitz certificate implies the
`(0, 1)`
slope-restricted certificate with the same data.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.13 (i). -/
@[blueprint "ctds:thm:neural-certificates-relations:classes:Hopfield-dt"
  (title := "From $1$-Lipschitz to slope-restricted certificates, discrete-time Hopfield")
  (statement := /-- For diagonal $\Lambda \succeq 0$, if the discrete-time Hopfield certificate for
    $1$-Lipschitz
    activation functions holds with $P$, $\Lambda$ and factor $\ell$, then the
    certificate for $(0, 1)$ slope-restricted activation functions holds with the same data
    (\cref{ctds:eq:neural-certificates:Hopfield-Lipschitz-dt},
    \cref{ctds:eq:neural-certificates:Hopfield-slope-dt}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.13 (i). -/)
  (proof := /-- As quadratic forms in the increments, the slope-restricted certificate is the
    $1$-Lipschitz one plus the nonpositive term $-\Delta\Phi^\top \Lambda \Delta\Phi +
    \Delta y^\top \Lambda \Delta y - (\Delta y - \Delta\Phi)^\top \Lambda (\Delta y - \Delta\Phi)$
    rearranged. -/)]
theorem isHopfieldSlopeDTCertificate_of_hopfieldLipschitzDTCertificate {A P : Matrix ι ι ℝ}
    {lam : ι → ℝ} {ℓ : ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (h : IsHopfieldLipschitzDTCertificate A P lam ℓ) :
      IsHopfieldSlopeDTCertificate A P lam ℓ := by
  have hΛ : (diagonal lam).PosSemidef := PosSemidef.diagonal (fun i => hlam i)
  have := h.add (posSemidef_fromBlocks_gram hΛ (1 : Matrix ι ι ℝ) (-1))
  unfold IsHopfieldSlopeDTCertificate
  convert this using 1
  rw [fromBlocks_neg, fromBlocks_neg, fromBlocks_add]
  congr 1 <;> simp only [transpose_neg, transpose_one, Matrix.mul_neg, Matrix.mul_one,
    Matrix.neg_mul, Matrix.one_mul, neg_neg, neg_smul, two_smul] <;> abel

/-- **Time domains, firing-rate**: for `C = γI`, `ℓ > 0` and `P ≻ 0`, the discrete-time
certificate with `P`, `Λ`, `ℓ` gives the continuous-time one with `P`, `Λ/ℓ`, rate `γ - ℓ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.13 (ii). -/
@[blueprint "ctds:thm:neural-certificates-relations:time:firing-rate-Lipschitz"
  (title := "From discrete to continuous time, firing-rate, $1$-Lipschitz")
  (statement := /-- Let $C = \gamma I_n$, $\ell > 0$ and $P = P^\top \succ 0$. If
    the
    discrete-time firing-rate certificate for $1$-Lipschitz activation functions holds with $P$,
    $\Lambda$ and $\ell$
    (\cref{ctds:eq:neural-certificates:firing-rate-Lipschitz-dt}), the continuous-time one
    (\cref{ctds:eq:neural-certificates:firing-rate-Lipschitz-ct}) holds with $P$, $\Lambda/\ell$ and
    rate
    $c = \gamma - \ell$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.13 (ii). -/)
  (proof := /-- Compare the two quadratic forms in the increments; the discrete-time inequality,
    divided by $\ell$, dominates the continuous-time one by a completed square. -/)]
theorem isFiringRateLipschitzCTCertificate_of_firingRateLipschitzDTCertificate {A P : Matrix ι ι ℝ}
    (hP : P.PosDef) {lam : ι → ℝ} {γ ℓ : ℝ} (hℓ : 0 < ℓ)
      (h : IsFiringRateLipschitzDTCertificate A P lam ℓ) :
    IsFiringRateLipschitzCTCertificate (fun _ => γ) A P (ℓ⁻¹ • lam) (γ - ℓ) := by
  have := (h.add (posSemidef_fromBlocks_gram hP.posSemidef (ℓ • (1 : Matrix ι ι ℝ)) (-1))).smul
    (inv_nonneg.2 hℓ.le)
  unfold IsFiringRateLipschitzCTCertificate
  convert this using 1
  rw [fromBlocks_neg, fromBlocks_neg, fromBlocks_add, fromBlocks_smul, ← smul_one_eq_diagonal,
    diagonal_smul]
  congr 1 <;> simp only [transpose_neg, transpose_one, transpose_smul, Matrix.mul_neg,
    Matrix.mul_one, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, neg_neg,
    neg_zero, zero_add]
    <;> match_scalars <;> field_simp <;> ring

/-- **Time domains, firing-rate**: for `C = γI` and `ℓ > 0`, the discrete-time
certificate with `P`, `Λ`, `ℓ` gives the continuous-time one with `P`, `Λ/ℓ`, rate `γ - ℓ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.13 (ii). -/
@[blueprint "ctds:thm:neural-certificates-relations:time:firing-rate-slope"
  (title := "From discrete to continuous time, firing-rate, $(0, 1)$ slope-restricted")
  (statement := /-- Let $C = \gamma I_n$ and $\ell > 0$. If
    the
    discrete-time firing-rate certificate for $(0, 1)$ slope-restricted activation functions holds
    with $P$, $\Lambda$ and $\ell$
    (\cref{ctds:eq:neural-certificates:firing-rate-slope-dt}), the continuous-time one
    (\cref{ctds:eq:neural-certificates:firing-rate-slope-ct}) holds with $P$, $\Lambda/\ell$ and
    rate
    $c = \gamma - \ell$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.13 (ii). -/)
  (proof := /-- Compare the two quadratic forms in the increments; the discrete-time inequality,
    divided by $\ell$, dominates the continuous-time one by a completed square. -/)]
theorem isFiringRateSlopeCTCertificate_of_firingRateSlopeDTCertificate {A P : Matrix ι ι ℝ}
    {lam : ι → ℝ} {γ ℓ : ℝ} (hℓ : 0 < ℓ)
      (h : IsFiringRateSlopeDTCertificate A P lam ℓ) :
    IsFiringRateSlopeCTCertificate (fun _ => γ) A P (ℓ⁻¹ • lam) (γ - ℓ) := by
  have hP : P.PosSemidef := by
    have := (posSemidef_of_neg_fromBlocks_inl h).smul (inv_nonneg.2 (sq_nonneg ℓ))
    rwa [neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at this
  have := (h.add (posSemidef_fromBlocks_gram hP (ℓ • (1 : Matrix ι ι ℝ)) (-1))).smul
    (inv_nonneg.2 hℓ.le)
  unfold IsFiringRateSlopeCTCertificate
  convert this using 1
  rw [fromBlocks_neg, fromBlocks_neg, fromBlocks_add, fromBlocks_smul, ← smul_one_eq_diagonal,
    diagonal_smul]
  congr 1 <;> simp only [transpose_neg, transpose_one, transpose_smul, Matrix.mul_neg,
    Matrix.mul_one, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, neg_neg]
    <;> match_scalars <;> field_simp <;> ring

/-- **Time domains, Hopfield**: for `C = γI`, `ℓ > 0` and `P ≻ 0`, the discrete-time
certificate with `P`, `Λ`, `ℓ` gives the continuous-time one with `P`, `Λ/ℓ`, rate `γ - ℓ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.13 (ii). -/
@[blueprint "ctds:thm:neural-certificates-relations:time:Hopfield-Lipschitz"
  (title := "From discrete to continuous time, Hopfield, $1$-Lipschitz")
  (statement := /-- Let $C = \gamma I_n$, $\ell > 0$ and $P = P^\top \succ 0$. If
    the
    discrete-time Hopfield certificate for $1$-Lipschitz activation functions holds with $P$,
    $\Lambda$ and $\ell$
    (\cref{ctds:eq:neural-certificates:Hopfield-Lipschitz-dt}), the continuous-time one
    (\cref{ctds:eq:neural-certificates:Hopfield-Lipschitz-ct}) holds with $P$, $\Lambda/\ell$ and
    rate
    $c = \gamma - \ell$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.13 (ii). -/)
  (proof := /-- Compare the two quadratic forms in the increments; the discrete-time inequality,
    divided by $\ell$, dominates the continuous-time one by a completed square. -/)]
theorem isHopfieldLipschitzCTCertificate_of_hopfieldLipschitzDTCertificate {A P : Matrix ι ι ℝ}
    (hP : P.PosDef) {lam : ι → ℝ} {γ ℓ : ℝ} (hℓ : 0 < ℓ)
      (h : IsHopfieldLipschitzDTCertificate A P lam ℓ) :
    IsHopfieldLipschitzCTCertificate (fun _ => γ) A P (ℓ⁻¹ • lam) (γ - ℓ) := by
  have := (h.add (posSemidef_fromBlocks_gram hP.posSemidef (ℓ • (1 : Matrix ι ι ℝ)) (-A))).smul
    (inv_nonneg.2 hℓ.le)
  unfold IsHopfieldLipschitzCTCertificate
  convert this using 1
  rw [fromBlocks_neg, fromBlocks_neg, fromBlocks_add, fromBlocks_smul, ← smul_one_eq_diagonal,
    diagonal_smul]
  congr 1 <;> simp only [transpose_neg, transpose_one, transpose_smul, Matrix.mul_neg,
    Matrix.mul_one, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, neg_neg,
    neg_zero, zero_add]
    <;> match_scalars <;> field_simp <;> ring

/-- **Time domains, Hopfield**: for `C = γI` and `ℓ > 0`, the discrete-time
certificate with `P`, `Λ`, `ℓ` gives the continuous-time one with `P`, `Λ/ℓ`, rate `γ - ℓ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.13 (ii). -/
@[blueprint "ctds:thm:neural-certificates-relations:time:Hopfield-slope"
  (title := "From discrete to continuous time, Hopfield, $(0, 1)$ slope-restricted")
  (statement := /-- Let $C = \gamma I_n$ and $\ell > 0$. If
    the
    discrete-time Hopfield certificate for $(0, 1)$ slope-restricted activation functions holds with
    $P$, $\Lambda$ and $\ell$
    (\cref{ctds:eq:neural-certificates:Hopfield-slope-dt}), the continuous-time one
    (\cref{ctds:eq:neural-certificates:Hopfield-slope-ct}) holds with $P$, $\Lambda/\ell$ and rate
    $c = \gamma - \ell$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.13 (ii). -/)
  (proof := /-- Compare the two quadratic forms in the increments; the discrete-time inequality,
    divided by $\ell$, dominates the continuous-time one by a completed square. -/)]
theorem isHopfieldSlopeCTCertificate_of_hopfieldSlopeDTCertificate {A P : Matrix ι ι ℝ}
    {lam : ι → ℝ} {γ ℓ : ℝ} (hℓ : 0 < ℓ)
      (h : IsHopfieldSlopeDTCertificate A P lam ℓ) :
    IsHopfieldSlopeCTCertificate (fun _ => γ) A P (ℓ⁻¹ • lam) (γ - ℓ) := by
  have hP : P.PosSemidef := by
    have := (posSemidef_of_neg_fromBlocks_inl h).smul (inv_nonneg.2 (sq_nonneg ℓ))
    rwa [neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at this
  have := (h.add (posSemidef_fromBlocks_gram hP (ℓ • (1 : Matrix ι ι ℝ)) (-A))).smul
    (inv_nonneg.2 hℓ.le)
  unfold IsHopfieldSlopeCTCertificate
  convert this using 1
  rw [fromBlocks_neg, fromBlocks_neg, fromBlocks_add, fromBlocks_smul, ← smul_one_eq_diagonal,
    diagonal_smul]
  congr 1 <;> simp only [transpose_neg, transpose_one, transpose_smul, Matrix.mul_neg,
    Matrix.mul_one, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, neg_neg]
    <;> match_scalars <;> field_simp <;> ring

/-- **Duality, Lipschitz certificates**: in continuous time, the firing-rate certificate holds for
`A`
with `P`, `Λ`, `c` if and only if the Hopfield certificate holds for `Aᵀ` with `P⁻¹`, `Λ⁻¹`,
`c`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.13 (iii). -/
@[blueprint "ctds:thm:neural-certificates-relations:duality:Lipschitz"
  (title := "Duality of the continuous-time certificates, $1$-Lipschitz")
  (statement := /-- For diagonal $C \succ 0$, $P \succ 0$ and diagonal $\Lambda \succ 0$, the
    continuous-time
    firing-rate certificate for $1$-Lipschitz activation functions holds for $A$ with $P$, $\Lambda$
    and
    $c$ if and only if the Hopfield certificate holds for $A^\top$ with $P^{-1}$, $\Lambda^{-1}$
    and $c$ (\cref{ctds:eq:neural-certificates:firing-rate-Lipschitz-ct},
    \cref{ctds:eq:neural-certificates:Hopfield-Lipschitz-ct}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.13 (iii). -/)
  (proof := /-- Congruence with $\operatorname{diag}(P^{-1}, \Lambda^{-1})$ and a block
    permutation. -/)]
theorem isFiringRateLipschitzCTCertificate_iff_hopfieldLipschitzCTCertificate_transpose
    {γ : ι → ℝ} {A P : Matrix ι ι ℝ}
    (hP : P.PosDef) {lam : ι → ℝ}
    (hlam : ∀ i, 0 < lam i) (c : ℝ) :
    IsFiringRateLipschitzCTCertificate γ A P lam c ↔ IsHopfieldLipschitzCTCertificate γ Aᵀ P⁻¹ lam⁻¹
      c := by
  have hPt : Pᵀ = P := by simpa using hP.isHermitian.eq
  have hQ := hP.inv
  have hQt : (P⁻¹)ᵀ = P⁻¹ := by simpa using hQ.isHermitian.eq
  have hΛ : (diagonal lam).PosDef := PosDef.diagonal hlam
  have hΛi : (diagonal lam⁻¹).PosDef := PosDef.diagonal fun i => inv_pos.2 (hlam i)
  have hinv : (diagonal lam)⁻¹ = diagonal lam⁻¹ := inv_diagonal_of_ne_zero fun i => (hlam i).ne'
  have hinv' : (diagonal lam⁻¹)⁻¹ = diagonal lam := by
    rw [inv_diagonal_of_ne_zero (lam := lam⁻¹) fun i => by simpa using (hlam i).ne', inv_inv]
  have hdet : IsUnit P.det := hP.isUnit.map Matrix.detMonoidHom
  have hQP : P⁻¹ * P = 1 := nonsing_inv_mul P hdet
  have hPQ : P * P⁻¹ = 1 := mul_nonsing_inv P hdet
  have hQPX : ∀ X : Matrix ι ι ℝ, P⁻¹ * (P * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hQP, Matrix.one_mul]
  have := hΛ.isUnit.invertible
  have := hΛi.isUnit.invertible
  unfold IsFiringRateLipschitzCTCertificate IsHopfieldLipschitzCTCertificate
  rw [fromBlocks_neg, fromBlocks_neg, neg_neg, neg_neg, transpose_transpose]
  have e1 : -P = (-P)ᴴ := by rw [conjTranspose_neg, conjTranspose_eq_transpose_of_trivial, hPt]
  have e2 : -(A * P⁻¹) = (-(P⁻¹ * Aᵀ))ᴴ := by
    rw [conjTranspose_neg, conjTranspose_eq_transpose_of_trivial, transpose_mul, hQt,
      transpose_transpose]
  conv_lhs => rw [show fromBlocks _ (-P) (-P) (diagonal lam) =
    fromBlocks _ (-P) (-P)ᴴ (diagonal lam) from by rw [← e1]]
  rw [e2, PosDef.fromBlocks₂₂ _ _ hΛ, PosDef.fromBlocks₂₂ _ _ hΛi, hinv', hinv,
    ← (hQ.isUnit).posSemidef_star_left_conjugate_iff]
  refine iff_of_eq (congrArg _ ?_)
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hQt, ← e1, ← e2]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hQPX, hPQ, Matrix.mul_one,
    neg_neg]
  abel

/-- **Duality, slope certificates**: in continuous time, the firing-rate certificate holds for `A`
with `P`, `Λ`, `c` if and only if the Hopfield certificate holds for `Aᵀ` with `P⁻¹`, `Λ⁻¹`,
`c`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.13 (iii). -/
@[blueprint "ctds:thm:neural-certificates-relations:duality:slope"
  (title := "Duality of the continuous-time certificates, $(0, 1)$ slope-restricted")
  (statement := /-- For diagonal $C \succ 0$, $P \succ 0$ and diagonal $\Lambda \succ 0$, the
    continuous-time
    firing-rate certificate for $(0, 1)$ slope-restricted activation functions holds for $A$ with
    $P$, $\Lambda$ and
    $c$ if and only if the Hopfield certificate holds for $A^\top$ with $P^{-1}$, $\Lambda^{-1}$
    and $c$ (\cref{ctds:eq:neural-certificates:firing-rate-slope-ct},
    \cref{ctds:eq:neural-certificates:Hopfield-slope-ct}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.13 (iii). -/)
  (proof := /-- Congruence with $\operatorname{diag}(P^{-1}, \Lambda^{-1})$ and a block
    permutation. -/)]
theorem isFiringRateSlopeCTCertificate_iff_hopfieldSlopeCTCertificate_transpose
    {γ : ι → ℝ} {A P : Matrix ι ι ℝ}
    (hP : P.PosDef) {lam : ι → ℝ}
    (hlam : ∀ i, 0 < lam i) (c : ℝ) :
    IsFiringRateSlopeCTCertificate γ A P lam c ↔ IsHopfieldSlopeCTCertificate γ Aᵀ P⁻¹ lam⁻¹ c := by
  have hQt : (P⁻¹)ᵀ = P⁻¹ := by simpa using hP.inv.isHermitian.eq
  have hdet : IsUnit P.det := hP.isUnit.map Matrix.detMonoidHom
  have hQPX : ∀ X : Matrix ι ι ℝ, P⁻¹ * (P * X) = X := fun X => by
    rw [← Matrix.mul_assoc, nonsing_inv_mul P hdet, Matrix.one_mul]
  have hPQ : P * P⁻¹ = 1 := mul_nonsing_inv P hdet
  have hΛΛi : diagonal lam * diagonal lam⁻¹ = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; simp [(hlam i).ne']
  have hΛiΛX : ∀ X : Matrix ι ι ℝ, diagonal lam⁻¹ * (diagonal lam * X) = X := fun X => by
    rw [← Matrix.mul_assoc, diagonal_mul_diagonal]
    convert Matrix.one_mul X
    rw [← diagonal_one]
    congr 1; funext i; simp [(hlam i).ne']
  set U : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks P⁻¹ 0 0 (diagonal lam⁻¹)
  have hU : IsUnit U := by
    have h1 : U * fromBlocks P 0 0 (diagonal lam) = 1 := by
      rw [fromBlocks_multiply, ← fromBlocks_one]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, nonsing_inv_mul P hdet]
      congr 1
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext i; simp [(hlam i).ne']
    exact (isUnit_iff_isUnit_det U).2 (isUnit_det_of_right_inverse h1)
  unfold IsFiringRateSlopeCTCertificate IsHopfieldSlopeCTCertificate
  rw [← hU.posSemidef_star_left_conjugate_iff]
  refine iff_of_eq (congrArg _ ?_)
  rw [star_eq_conjTranspose, fromBlocks_conjTranspose]
  simp only [conjTranspose_eq_transpose_of_trivial, hQt, diagonal_transpose, transpose_zero,
    transpose_transpose, U, fromBlocks_neg, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add]
  congr 1 <;> simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hQPX, hPQ,
    hΛΛi, hΛiΛX, Matrix.mul_one, neg_neg, neg_smul] <;> abel

/-- **Duality of absolute contractivity, continuous time**: the firing-rate model with `A` is
absolutely contracting with rate `c` in a norm if and only if the Hopfield model with `Aᵀ` is, in
the dual norm.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.13 (iv). -/
@[blueprint "ctds:thm:neural-certificates-relations:absolute:ct"
  (title := "Duality of absolute contractivity, continuous time")
  (statement := /-- For diagonal $C \succeq 0$, finite $d_{\min} \le d_{\max}$ and every norm $N$,
    the
    firing-rate model with synaptic matrix $A$ is absolutely contracting with rate $c$ with respect
    to
    $N$ over the $(d_{\min}, d_{\max})$ slope-restricted activation functions, for every input, if
    and only if the Hopfield model with $A^\top$ is, with respect to the dual norm $N^*$
    (\cref{def:vectorNorm-dual}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.13 (iv). -/)
  (proof := /-- By \cref{ctds:cor:neural-vertices:firing-rate} and
    \cref{ctds:cor:neural-vertices:Hopfield}, both sides are vertex conditions; the vertex matrices
    are transposes, $(-C + [d] A)^\top = -C + A^\top [d]$, and $\mu_N(B) = \mu_{N^*}(B^\top)$. -/)]
theorem absolute_firingRateField_iff_hopfieldField_transpose {γ : ι → ℝ} {A : Matrix ι ι ℝ}
    {dmin dmax : ℝ} (hd : dmin ≤ dmax)
    (N : VectorNorm ℝ (ι → ℝ)) (c : ℝ) :
    (∀ φ : ι → ℝ → ℝ, (∀ i, SlopeRestricted dmin dmax (φ i)) → ∀ u,
      N.oneSidedLipschitz univ (firingRateField γ A φ u) ≤ ((-c : ℝ) : EReal)) ↔
    (∀ φ : ι → ℝ → ℝ, (∀ i, SlopeRestricted dmin dmax (φ i)) → ∀ u,
      N.dual.oneSidedLipschitz univ (hopfieldField γ Aᵀ φ u) ≤ ((-c : ℝ) : EReal)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact iff_of_true (fun _ _ _ => by rw [oneSidedLipschitz_of_isEmpty]; exact bot_le)
      (fun _ _ _ => by rw [oneSidedLipschitz_of_isEmpty]; exact bot_le)
  have key : ∀ u, (⨆ (φ : ι → ℝ → ℝ) (_ : ∀ i, SlopeRestricted dmin dmax (φ i)),
      N.oneSidedLipschitz univ (firingRateField γ A φ u)) =
      ⨆ (φ : ι → ℝ → ℝ) (_ : ∀ i, SlopeRestricted dmin dmax (φ i)),
        N.dual.oneSidedLipschitz univ (hopfieldField γ Aᵀ φ u) := fun u => by
    rw [iSup_oneSidedLipschitz_firingRateField hd N u,
      iSup_oneSidedLipschitz_hopfieldField hd N.dual u]
    refine iSup_congr fun d => iSup_congr fun _ => ?_
    rw [hopfieldVertex, firingRateVertex, ← logNorm_dual_transpose N]
    simp [transpose_add, transpose_mul]
  constructor
  · intro h φ hφ u
    refine (le_iSup₂ (f := fun (φ : ι → ℝ → ℝ) (_ : ∀ i, SlopeRestricted dmin dmax (φ i)) =>
      N.dual.oneSidedLipschitz univ (hopfieldField γ Aᵀ φ u)) φ hφ).trans ?_
    rw [← key u]
    exact iSup₂_le fun φ hφ => h φ hφ u
  · intro h φ hφ u
    refine (le_iSup₂ (f := fun (φ : ι → ℝ → ℝ) (_ : ∀ i, SlopeRestricted dmin dmax (φ i)) =>
      N.oneSidedLipschitz univ (firingRateField γ A φ u)) φ hφ).trans ?_
    rw [key u]
    exact iSup₂_le fun φ hφ => h φ hφ u

omit [DecidableEq ι] in
/-- **Duality of absolute contractivity, discrete time**: the same duality with factors.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.13 (iv). -/
@[blueprint "ctds:thm:neural-certificates-relations:absolute:dt"
  (title := "Duality of absolute contractivity, discrete time")
  (statement := /-- In the setting of \cref{ctds:thm:neural-certificates-relations:absolute:ct}, the
    discrete-time firing-rate model with $A$ is absolutely contracting with factor $\ell$ with
    respect to $N$ if and only if the discrete-time Hopfield model with $A^\top$ is, with respect to
    $N^*$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.13 (iv). -/)
  (proof := /-- As in continuous time, with $\|B\|_N = \|B^\top\|_{N^*}$ and
    \cref{ctds:cor:neural-vertices:firing-rate-dt}, \cref{ctds:cor:neural-vertices:Hopfield-dt}.
    -/)]
theorem absolute_firingRateMap_iff_hopfieldMap_transpose {A : Matrix ι ι ℝ}
    {dmin dmax : ℝ} (hd : dmin ≤ dmax) (N : VectorNorm ℝ (ι → ℝ)) (ℓ : ℝ) :
    (∀ φ : ι → ℝ → ℝ, (∀ i, SlopeRestricted dmin dmax (φ i)) → ∀ u,
      N.lipschitzConstant univ (firingRateMap A φ u) ≤ ENNReal.ofReal ℓ) ↔
    (∀ φ : ι → ℝ → ℝ, (∀ i, SlopeRestricted dmin dmax (φ i)) → ∀ u,
      N.dual.lipschitzConstant univ (hopfieldMap Aᵀ φ u) ≤ ENNReal.ofReal ℓ) := by
  classical
  have key : ∀ u, (⨆ (φ : ι → ℝ → ℝ) (_ : ∀ i, SlopeRestricted dmin dmax (φ i)),
      N.lipschitzConstant univ (firingRateMap A φ u)) =
      ⨆ (φ : ι → ℝ → ℝ) (_ : ∀ i, SlopeRestricted dmin dmax (φ i)),
        N.dual.lipschitzConstant univ (hopfieldMap Aᵀ φ u) := fun u => by
    rw [iSup_lipschitzConstant_firingRateMap hd N u,
      iSup_lipschitzConstant_hopfieldMap hd N.dual u]
    refine iSup_congr fun d => iSup_congr fun _ => ?_
    rw [← opNorm_dual_transpose N]
    simp [transpose_mul]
  constructor
  · intro h φ hφ u
    refine (le_iSup₂ (f := fun (φ : ι → ℝ → ℝ) (_ : ∀ i, SlopeRestricted dmin dmax (φ i)) =>
      N.dual.lipschitzConstant univ (hopfieldMap Aᵀ φ u)) φ hφ).trans ?_
    rw [← key u]
    exact iSup₂_le fun φ hφ => h φ hφ u
  · intro h φ hφ u
    refine (le_iSup₂ (f := fun (φ : ι → ℝ → ℝ) (_ : ∀ i, SlopeRestricted dmin dmax (φ i)) =>
      N.lipschitzConstant univ (firingRateMap A φ u)) φ hφ).trans ?_
    rw [key u]
    exact iSup₂_le fun φ hφ => h φ hφ u

/-- The dual norm of `‖·‖_{2,P^{1/2}}` is `‖·‖_{2,P^{-1/2}}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.13 (iv). -/
@[blueprint "ctds:thm:neural-certificates-relations:absolute:dual-euclidean"
  (title := "Dual of a weighted Euclidean norm")
  (statement := /-- For $P \succ 0$, the dual norm (\cref{def:vectorNorm-dual}) of
    $\|\cdot\|_{2,P^{1/2}}$ is
    $\|\cdot\|_{2,P^{-1/2}}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.13 (iv). -/)
  (proof := /-- Cauchy--Schwarz in the inner product $x^\top P y$:
    $x^\top y = x^\top P (P^{-1} y)$, with equality at $x \propto P^{-1} y$. -/)]
theorem dual_weightedEuclidean {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    (VectorNorm.weightedEuclidean hP).dual = VectorNorm.weightedEuclidean hP.inv := by
  ext y
  set N := VectorNorm.weightedEuclidean hP
  set w := P⁻¹ *ᵥ y
  have hyw : P *ᵥ w = y := by
    simp [w, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det P).1 hP.isUnit)]
  have hn : VectorNorm.weightedEuclidean hP.inv y = ‖WithVectorNorm.of N w‖ := by
    rw [WithVectorNorm.norm_of, VectorNorm.weightedEuclidean_apply,
      VectorNorm.weightedEuclidean_apply, hyw, dotProduct_comm]
  have happ : ∀ x : WithVectorNorm N, VectorNorm.dotFunctional N y x =
      inner ℝ x (WithVectorNorm.of N w) :=
    fun x => by
      rw [WithVectorNorm.inner_weightedEuclidean]
      simp [VectorNorm.dotFunctional, hyw]
  change ‖VectorNorm.dotFunctional N y‖ = _
  rw [hn]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_) ?_
  · rw [happ, Real.norm_eq_abs, mul_comm]
    exact abs_real_inner_le_norm _ _
  · have h := (VectorNorm.dotFunctional N y).le_opNorm (WithVectorNorm.of N w)
    rw [happ, real_inner_self_eq_norm_sq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h
    nlinarith [norm_nonneg (WithVectorNorm.of N w), norm_nonneg (VectorNorm.dotFunctional N y)]

/-! ### Symmetric firing-rate networks in Euclidean norms -/

/-- Every real eigenvalue of `B` is at most `μ_N(B)`. -/
@[blueprint "lem:neural-le-logNorm-of-mem-spectrum"
  (title := "Real eigenvalues are bounded by the log norm")
  (latexEnv := "lemma")
  (statement := /-- For every norm $N$ on $\mathbb{R}^n$, every real eigenvalue $\lambda$ of
    $B \in \mathbb{R}^{n \times n}$ satisfies $\lambda \le \mu_N(B)$
    (\cref{def:vectorNorm-logNorm}). -/)
  (proof := /-- A real eigenpair of $B$ is a complex eigenpair of $B$, so $\lambda$ is at most the
    spectral abscissa, which is at most the log norm. -/)]
theorem le_logNorm_of_mem_spectrum (N : VectorNorm ℝ (ι → ℝ)) {B : Matrix ι ι ℝ} {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ B) : μ ≤ N.logNorm B := by
  obtain ⟨v, hv0, hv⟩ := (mem_spectrum_iff_exists_eigenpair B μ).1 hμ
  have hC : (μ : ℂ) ∈ spectrum ℂ B.complexify := by
    refine (mem_spectrum_iff_exists_eigenpair _ _).2 ⟨fun i => (v i : ℂ), ?_, ?_⟩
    · intro h
      exact hv0 (funext fun i => by simpa using congrFun h i)
    · ext i
      have := congrFun hv i
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this ⊢
      simp only [complexify_apply]
      exact_mod_cast this
  simpa using (re_le_spectralAbscissa B hC).trans (spectralAbscissa_le_logNorm N B)

/-- For a symmetric `A` on a nonempty index set, `λ_max(A) - 1` is an eigenvalue of `-I + A`. -/
@[blueprint "lem:neural-sub-one-mem-spectrum-lambdaMax"
  (title := "The shifted largest eigenvalue")
  (latexEnv := "lemma")
  (statement := /-- For a symmetric $A \in \mathbb{R}^{n \times n}$ with $n \ge 1$,
    $\lambda_{\max}(A) - 1$ is an eigenvalue of $-I_n + A$ (\cref{def:lambdaMax}). -/)
  (proof := /-- The real spectrum of $A$ is finite and nonempty, so it contains its supremum
    $\lambda_{\max}(A)$; an eigenvector $v$ gives $(-I_n + A) v = (\lambda_{\max}(A) - 1) v$. -/)]
theorem sub_one_mem_spectrum_lambdaMax {A : Matrix ι ι ℝ} (hA : A.IsSymm) [Nonempty ι] :
    A.lambdaMax - 1 ∈ spectrum ℝ (-1 + A) := by
  have hH : A.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hA
  have hmem : A.lambdaMax ∈ spectrum ℝ A :=
    Set.Nonempty.csSup_mem ⟨_, hH.eigenvalues_mem_spectrum_real (Classical.arbitrary ι)⟩
      A.finite_real_spectrum
  obtain ⟨v, hv0, hv⟩ := (mem_spectrum_iff_exists_eigenpair A _).1 hmem
  refine (mem_spectrum_iff_exists_eigenpair _ _).2 ⟨v, hv0, ?_⟩
  rw [add_mulVec, hv, neg_mulVec, one_mulVec, sub_smul, one_smul]
  abel


/-- `Q_a(A)² + 4aA = 4a Q_a(A)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.8. -/
@[blueprint "ctds:ex:symmetric-firing-rate-Euclidean:identity"
  (title := "The shifted square root identity")
  (latexEnv := "lemma")
  (statement := /-- For a symmetric $A$, $a > 0$ and $\lambda_{\max}(A) \le a$,
    $Q_a(A)^2 + 4 a A = 4 a Q_a(A)$ (\cref{ctds:ex:symmetric-firing-rate-Euclidean:Q}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.8. -/)
  (proof := /-- With $S = (I_n - A/a)^{1/2}$, $S^2 = I_n - A/a$ and
    $Q_a(A)^2 = 4a^2 (I_n + 2S + S^2) = 4a Q_a(A) - 4aA$. -/)]
theorem shiftedSqrtWeight_sq_add {A : Matrix ι ι ℝ} (hA : A.IsSymm) {a : ℝ} (ha : 0 < a)
    (hAa : A.lambdaMax ≤ a) :
    shiftedSqrtWeight a A * shiftedSqrtWeight a A + (4 * a) • A = (4 * a) • shiftedSqrtWeight a A :=
      by
  have hH : A.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hA
  have h1 : A ≤ a • 1 := (le_lambdaMax_smul_one hH).trans
    (smul_le_smul_of_nonneg_right hAa zero_le_one)
  have h2 : (0 : Matrix ι ι ℝ) ≤ 1 - a⁻¹ • A := by
    rw [sub_nonneg]
    have := smul_le_smul_of_nonneg_left h1 (inv_nonneg.2 ha.le)
    rwa [smul_smul, inv_mul_cancel₀ ha.ne', one_smul] at this
  have hS := CFC.sqrt_mul_sqrt_self (1 - a⁻¹ • A) h2
  simp only [shiftedSqrtWeight, smul_mul_smul_comm, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, hS]
  generalize CFC.sqrt (1 - a⁻¹ • A) = S
  match_scalars <;> field_simp <;> ring

/-- `Q_a(A) ≻ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.8. -/
@[blueprint "ctds:ex:symmetric-firing-rate-Euclidean:posDef"
  (title := "The shifted square root weight is positive definite")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:ex:symmetric-firing-rate-Euclidean:identity},
    $Q_a(A) \succ 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.8. -/)
  (proof := /-- $Q_a(A) = 2a(I_n + S)$ with $S \succeq 0$. -/)]
theorem posDef_shiftedSqrtWeight {A : Matrix ι ι ℝ} {a : ℝ}
    (ha : 0 < a) :
    (shiftedSqrtWeight a A).PosDef := by
  have hS : (CFC.sqrt (1 - a⁻¹ • A)).PosSemidef := by
    rw [← Matrix.nonneg_iff_posSemidef]
    exact CFC.sqrt_nonneg _
  exact (PosDef.one.add_posSemidef hS).smul (by positivity)

/-- If `λ_max(A) < 0`, the certificate holds with `(P, Λ, c) = (-A, I, 1)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.8 (i). -/
@[blueprint "ctds:ex:symmetric-firing-rate-Euclidean:negative"
  (title := "Certificate for a negative definite synaptic matrix")
  (latexEnv := "lemma")
  (statement := /-- For $C = I_n$ and a symmetric $A$ with $\lambda_{\max}(A) < 0$, the certificate
    \cref{ctds:eq:neural-certificates:firing-rate-slope-ct} holds with $(P, \Lambda, c) = (-A, I_n,
    1)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.8 (i). -/)
  (proof := /-- The block matrix is $\left[\begin{smallmatrix} 0 & 0 \\ 0 & -2I_n
    \end{smallmatrix}\right]
    \preceq 0$ after substitution. -/)]
theorem isFiringRateSlopeCTCertificate_of_lambdaMax_neg {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    IsFiringRateSlopeCTCertificate 1 A (-A) 1 1 := by
  unfold IsFiringRateSlopeCTCertificate
  convert @posSemidef_fromBlocks_diag ι ι _ _ 0 ((2 : ℝ) • 1) PosSemidef.zero
    (PosSemidef.one.smul zero_le_two) using 1
  rw [hA.eq, show diagonal (1 : ι → ℝ) = 1 from diagonal_one, fromBlocks_neg, Matrix.mul_one,
    Matrix.mul_one, Matrix.one_mul, Matrix.one_mul]
  congr 1 <;> module

/-- If `-A ≻ 0`, the model is strongly infinitesimally contracting with rate `1` with respect to
`‖·‖_{2,(-A)^{1/2}}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.8 (i). -/
@[blueprint "ctds:ex:symmetric-firing-rate-Euclidean:negative:rate"
  (title := "Rate one for a negative definite synaptic matrix")
  (latexEnv := "lemma")
  (statement := /-- For $C = I_n$, $(0, 1)$ slope-restricted activation functions and a symmetric
    $A$ with
    $\lambda_{\max}(A) < 0$, the firing-rate model is strongly infinitesimally contracting with rate
    $1$ with respect to $\|\cdot\|_{2,(-A)^{1/2}}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.8 (i). -/)
  (proof := /-- \cref{ctds:ex:symmetric-firing-rate-Euclidean:negative} and
    \cref{ctds:thm:neural-certificates:firing-rate-slope-ct}. -/)]
theorem oneSidedLipschitz_firingRateField_le_of_lambdaMax_neg {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hnegA : (-A).PosDef) {φ : ι → ℝ → ℝ} (hφ : ∀ i, SlopeRestricted 0 1 (φ i))
    (u : ι → ℝ) :
    (VectorNorm.weightedEuclidean hnegA).oneSidedLipschitz univ (firingRateField 1 A φ u) ≤
      ((-1 : ℝ) : EReal) := by
  refine oneSidedLipschitz_firingRateField_le_of_isFiringRateSlopeCTCertificate hnegA
    (lam := 1) (fun _ => zero_le_one) ?_ hφ u
  unfold IsFiringRateSlopeCTCertificate
  convert @posSemidef_fromBlocks_diag ι ι _ _ 0 ((2 : ℝ) • 1) PosSemidef.zero
    (PosSemidef.one.smul zero_le_two) using 1
  rw [hA.eq, show diagonal (1 : ι → ℝ) = 1 from diagonal_one, fromBlocks_neg, Matrix.mul_one,
    Matrix.mul_one, Matrix.one_mul, Matrix.one_mul]
  congr 1 <;> module

/-- If `a > 0` and `λ_max(A) ≤ a`, the certificate holds with `(Q_a(A)², 4aI, 1 - a)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.8 (ii). -/
@[blueprint "ctds:ex:symmetric-firing-rate-Euclidean:certificate"
  (title := "Certificate with the shifted square root weight")
  (latexEnv := "lemma")
  (statement := /-- For a symmetric $A$, $a > 0$ and $\lambda_{\max}(A) \le a$, the certificate
    \cref{ctds:eq:neural-certificates:firing-rate-slope-ct} holds with $C = I_n$ and
    $(P, \Lambda, c) = (Q_a(A)^2, 4a I_n, 1 - a)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.8 (ii). -/)
  (proof := /-- The identity \cref{ctds:ex:symmetric-firing-rate-Euclidean:identity} and a Schur
    complement
    in the commuting matrices $A$ and $Q_a(A)$. -/)]
theorem isFiringRateSlopeCTCertificate_shiftedSqrtWeight {A : Matrix ι ι ℝ} (hA : A.IsSymm) {a : ℝ}
    (ha : 0 < a) (hAa : A.lambdaMax ≤ a) :
    IsFiringRateSlopeCTCertificate 1 A (shiftedSqrtWeight a A * shiftedSqrtWeight a A)
      (fun _ => 4 * a) (1 - a) := by
  have hId := shiftedSqrtWeight_sq_add hA ha hAa
  have hQt : (shiftedSqrtWeight a A)ᵀ = shiftedSqrtWeight a A := by
    have hS : IsSelfAdjoint (CFC.sqrt (1 - a⁻¹ • A)) :=
      IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
    rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hS
    simp [shiftedSqrtWeight, hS]
  set Q := shiftedSqrtWeight a A
  unfold IsFiringRateSlopeCTCertificate
  convert (posSemidef_fromBlocks_gram (k := ι) (m := ι) (l := ι) PosSemidef.one Q
    ((-2 : ℝ) • (1 : Matrix ι ι ℝ))).smul
    (by positivity : (0 : ℝ) ≤ 2 * a) using 1
  rw [hA.eq, show diagonal (1 : ι → ℝ) = 1 from diagonal_one, ← smul_one_eq_diagonal,
    fromBlocks_neg, fromBlocks_smul, hQt]
  have h12 : Q * Q + A * (4 * a) • (1 : Matrix ι ι ℝ) = (4 * a) • Q := by
    rw [Matrix.mul_smul, Matrix.mul_one, hId]
  have h21 : Q * Q + ((4 * a) • (1 : Matrix ι ι ℝ)) * A = (4 * a) • Q := by
    rw [Matrix.smul_mul, Matrix.one_mul, hId]
  rw [h12, h21]
  congr 1 <;> simp only [transpose_smul, transpose_one, Matrix.mul_one, Matrix.one_mul,
    Matrix.smul_mul, Matrix.mul_smul] <;> module

/-- If `0 < λ_max(A) < 1`, the model is strongly infinitesimally contracting with rate
`1 - λ_max(A)` with respect to `‖·‖_{2,Q_{λ_max(A)}(A)}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.8 (ii). -/
@[blueprint "ctds:ex:symmetric-firing-rate-Euclidean:certificate:rate"
  (title := "Rate for $0 < \\lambda_{\\max}(A) < 1$")
  (latexEnv := "lemma")
  (statement := /-- For $C = I_n$, $(0, 1)$ slope-restricted activations and a symmetric $A$ with
    $0 < \lambda_{\max}(A) < 1$, the firing-rate model is strongly infinitesimally contracting with
    rate $1 - \lambda_{\max}(A)$ with respect to $\|\cdot\|_{2,Q_{\lambda_{\max}(A)}(A)}$, the
    weighted Euclidean norm with weight $Q^2$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.8 (ii). -/)
  (proof := /-- \cref{ctds:ex:symmetric-firing-rate-Euclidean:certificate} with $a =
    \lambda_{\max}(A)$
    and \cref{ctds:thm:neural-certificates:firing-rate-slope-ct}. -/)]
theorem oneSidedLipschitz_firingRateField_le_shiftedSqrtWeight {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hpos : 0 < A.lambdaMax)
    (hQ : (shiftedSqrtWeight A.lambdaMax A * shiftedSqrtWeight A.lambdaMax A).PosDef)
      {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, SlopeRestricted 0 1 (φ i)) (u : ι → ℝ) :
    (VectorNorm.weightedEuclidean hQ).oneSidedLipschitz univ (firingRateField 1 A φ u) ≤
      ((-(1 - A.lambdaMax) : ℝ) : EReal) := by
  exact oneSidedLipschitz_firingRateField_le_of_isFiringRateSlopeCTCertificate hQ
      (fun _ => by positivity) (isFiringRateSlopeCTCertificate_shiftedSqrtWeight hA hpos le_rfl)
      hφ u

/-- If `λ_max(A) = 0`, for each `ε ∈ (0, 1)` the model is strongly infinitesimally contracting
with rate `1 - ε` with respect to `‖·‖_{2,Q_ε(A)}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.8 (ii). -/
@[blueprint "ctds:ex:symmetric-firing-rate-Euclidean:certificate:zero"
  (title := "Rates for $\\lambda_{\\max}(A) = 0$")
  (latexEnv := "lemma")
  (statement := /-- For a symmetric $A$ with $\lambda_{\max}(A) = 0$ and each $\varepsilon \in (0,
    1)$, the
    firing-rate model is strongly infinitesimally contracting with rate $1 - \varepsilon$ with
    respect
    to $\|\cdot\|_{2,Q_\varepsilon(A)}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.8 (ii). -/)
  (proof := /-- \cref{ctds:ex:symmetric-firing-rate-Euclidean:certificate} with $a = \varepsilon$.
    -/)]
theorem oneSidedLipschitz_firingRateField_le_shiftedSqrtWeight_of_lambdaMax_eq_zero
    {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hzero : A.lambdaMax = 0) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hQ : (shiftedSqrtWeight ε A * shiftedSqrtWeight ε A).PosDef) {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, SlopeRestricted 0 1 (φ i)) (u : ι → ℝ) :
    (VectorNorm.weightedEuclidean hQ).oneSidedLipschitz univ (firingRateField 1 A φ u) ≤
      ((-(1 - ε) : ℝ) : EReal) := by
  exact oneSidedLipschitz_firingRateField_le_of_isFiringRateSlopeCTCertificate hQ
      (fun _ => by linarith [hε.1])
      (isFiringRateSlopeCTCertificate_shiftedSqrtWeight hA hε.1 (hzero ▸ hε.1.le)) hφ u

/-- If `λ_max(A) = 1`, `osL(f_FR) ≤ 0` with respect to `‖·‖_{2,Q₁(A)}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.8 (iii). -/
@[blueprint "ctds:ex:symmetric-firing-rate-Euclidean:critical"
  (title := "Nonexpansivity in the critical case")
  (latexEnv := "lemma")
  (statement := /-- For a symmetric $A$ with $\lambda_{\max}(A) = 1$,
    $\operatorname{osL}(f_{\mathrm{FR}}) \le 0$
    with respect to $\|\cdot\|_{2,Q_1(A)}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.8 (iii). -/)
  (proof := /-- \cref{ctds:ex:symmetric-firing-rate-Euclidean:certificate} with $a = 1$ and rate
    $0$. -/)]
theorem oneSidedLipschitz_firingRateField_le_zero_of_lambdaMax_eq_one {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hone : A.lambdaMax = 1)
      (hQ : (shiftedSqrtWeight 1 A * shiftedSqrtWeight 1 A).PosDef)
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, SlopeRestricted 0 1 (φ i)) (u : ι → ℝ) :
    (VectorNorm.weightedEuclidean hQ).oneSidedLipschitz univ (firingRateField 1 A φ u) ≤ 0 := by
  have := oneSidedLipschitz_firingRateField_le_of_isFiringRateSlopeCTCertificate hQ
    (fun _ => by norm_num) (isFiringRateSlopeCTCertificate_shiftedSqrtWeight hA one_pos hone.le)
    hφ u
  simpa using this

/-- In the critical case the identity activation attains `osL(f_FR) = 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.8 (iii). -/
@[blueprint "ctds:ex:symmetric-firing-rate-Euclidean:critical:equality"
  (title := "Equality in the critical case")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:ex:symmetric-firing-rate-Euclidean:critical},
    equality holds for
    the identity activation function.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.8 (iii). -/)
  (proof := /-- The model is linear with matrix $-I_n + A$, which has the eigenvalue $0$. -/)]
theorem oneSidedLipschitz_firingRateField_id_eq_zero_of_lambdaMax_eq_one {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hone : A.lambdaMax = 1)
      (hQ : (shiftedSqrtWeight 1 A * shiftedSqrtWeight 1 A).PosDef) (u : ι → ℝ) :
    (VectorNorm.weightedEuclidean hQ).oneSidedLipschitz univ (firingRateField 1 A (fun _ => id) u)
      = 0 := by
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [lambdaMax_of_isEmpty] at hone
    norm_num at hone
  refine le_antisymm (oneSidedLipschitz_firingRateField_le_zero_of_lambdaMax_eq_one hA hone hQ
    (fun _ y₁ y₂ => ?_) u) ?_
  · simp only [id]
    constructor <;> nlinarith [sq_nonneg (y₁ - y₂)]
  · rw [show (fun _ : ι => (id : ℝ → ℝ)) = fun _ y => 1 * y by funext _ y; simp,
      oneSidedLipschitz_firingRateField_linear, one_smul,
      show diagonal (1 : ι → ℝ) = 1 from diagonal_one]
    have := le_logNorm_of_mem_spectrum (VectorNorm.weightedEuclidean hQ)
      (sub_one_mem_spectrum_lambdaMax hA)
    rw [hone, sub_self] at this
    exact_mod_cast this

/-- If `λ_max(A) > 1`, the identity activation gives `osL(f_FR) ≥ λ_max(A) - 1` in every norm.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.8. -/
@[blueprint "ctds:ex:symmetric-firing-rate-Euclidean:expansive"
  (title := "Loss of nonexpansivity for $\\lambda_{\\max}(A) > 1$")
  (latexEnv := "lemma")
  (statement := /-- For a symmetric $A$ with $\lambda_{\max}(A) > 1$ and the identity activation
    function,
    $\operatorname{osL}_N(f_{\mathrm{FR}}) \ge \lambda_{\max}(A) - 1 > 0$ for every norm $N$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.8. -/)
  (proof := /-- The model is linear with matrix $-I_n + A$, and the log norm bounds the spectral
    abscissa from above. -/)]
theorem le_oneSidedLipschitz_firingRateField_id {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hgt : 1 < A.lambdaMax) (N : VectorNorm ℝ (ι → ℝ)) (u : ι → ℝ) :
    ((A.lambdaMax - 1 : ℝ) : EReal) ≤
      N.oneSidedLipschitz univ (firingRateField 1 A (fun _ => id) u) := by
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [lambdaMax_of_isEmpty] at hgt
    norm_num at hgt
  rw [show (fun _ : ι => (id : ℝ → ℝ)) = fun _ y => 1 * y by funext _ y; simp,
    oneSidedLipschitz_firingRateField_linear, one_smul,
    show diagonal (1 : ι → ℝ) = 1 from diagonal_one]
  exact_mod_cast le_logNorm_of_mem_spectrum N (sub_one_mem_spectrum_lambdaMax hA)

/-! ### The leaky discrete-time firing-rate model -/

/-- **Leaky discrete-time firing-rate model**: under Schur diagonal stability
`AᵀPA ⪯ ρ²P` with diagonal `P ≻ 0`, the update `x ↦ (1 - h)x + hΦ(Ax + u)` is strongly contracting
with factor `1 - h(1 - ρ)` with respect to `‖·‖_{2,P^{1/2}}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.9, equation
(10.29). -/
@[blueprint "ctds:ex:discrete-firing-rate-Farina"
  (title := "Contractivity of the leaky discrete-time firing-rate model")
  (latexEnv := "lemma")
  (statement := /-- Let $h \in (0, 1]$, $u \in \mathbb{R}^n$, $1$-Lipschitz activation functions,
    and
    $A^\top P A - \rho^2 P \preceq 0$ for a diagonal $P \succ 0$ and $\rho \in [0, 1)$.  Then
    $x_{k+1} = (1 - h) x_k + h \Phi(A x_k + u)$ is strongly contracting with factor
    $1 - h(1 - \rho)$ with respect to $\|\cdot\|_{2,P^{1/2}}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.9, equation (10.29). -/)
  (proof := /-- In a diagonally weighted Euclidean norm, $\|[d]A\| \le \|A\| \le \rho$ for $|d_i|
    \le 1$,
    so the update without leak has factor $\rho$; averaging with the identity gives
    $1 - h + h \rho$. -/)]
theorem lipschitzConstant_leaky_firingRateMap_le {A : Matrix ι ι ℝ} {p : ι → ℝ}
    (hp : (diagonal p).PosDef) {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1)
    (hS : (-(Aᵀ * diagonal p * A - (ρ ^ 2) • diagonal p)).PosSemidef) {h : ℝ}
    (hh : h ∈ Ioc (0 : ℝ) 1) {φ : ι → ℝ → ℝ} (hφ : ∀ i, LipschitzWith 1 (φ i)) (u : ι → ℝ) :
    (VectorNorm.weightedEuclidean hp).lipschitzConstant univ
        (fun x => (1 - h) • x + h • firingRateMap A φ u x) ≤
      ENNReal.ofReal (1 - h * (1 - ρ)) := by
  have hℓ : 0 ≤ 1 - h * (1 - ρ) := by nlinarith [hρ.1, hρ.2, hh.1, hh.2]
  have hp0 : ∀ i, 0 ≤ p i := fun i => by
    simpa using hp.posSemidef.diag_nonneg (i := i)
  change _ ≤ (((1 - h * (1 - ρ)).toNNReal : ℝ≥0) : ENNReal)
  rw [VectorNorm.lipschitzConstant_le_iff]
  intro x _ y _
  rw [Real.coe_toNNReal _ hℓ]
  set N := VectorNorm.weightedEuclidean hp
  set a := x - y
  set b := firingRateMap A φ u x - firingRateMap A φ u y
  have hT : (1 - h) • x + h • firingRateMap A φ u x - ((1 - h) • y + h • firingRateMap A φ u y) =
      (1 - h) • a + h • b := by
    simp only [a, b, smul_sub]; abel
  have hb : N b ≤ ρ * N a := by
    refine VectorNorm.weightedEuclidean_le_of_sq_le hp hρ.1 ?_
    have h1 := dotProduct_diagonal_mulVec_elementwise_le hφ hp0 (A *ᵥ x + u) (A *ᵥ y + u)
    have hab : A *ᵥ x + u - (A *ᵥ y + u) = A *ᵥ a := by simp [a, mulVec_sub]
    rw [hab] at h1
    have h2 := hS.dotProduct_mulVec_nonneg a
    have e : a ⬝ᵥ ((Aᵀ * diagonal p * A) *ᵥ a) = (A *ᵥ a) ⬝ᵥ (diagonal p *ᵥ (A *ᵥ a)) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simp only [star_trivial, neg_mulVec, sub_mulVec, smul_mulVec, dotProduct_neg, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, e] at h2
    exact h1.trans (by linarith)
  rw [hT]
  calc N ((1 - h) • a + h • b) ≤ N ((1 - h) • a) + N (h • b) := map_add_le_add N _ _
    _ = (1 - h) * N a + h * N b := by
      rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg (by linarith [hh.2]),
        Real.norm_of_nonneg hh.1.le]
    _ ≤ (1 - h) * N a + h * (ρ * N a) := by gcongr; exact hh.1.le
    _ = (1 - h * (1 - ρ)) * N a := by ring

/-- `1 - h(1 - ρ) < 1` for `h > 0` and `ρ < 1`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.9. -/
@[blueprint "ctds:ex:discrete-firing-rate-Farina:factor-lt-one"
  (title := "The leaky factor is below one")
  (latexEnv := "lemma")
  (statement := /-- For $h > 0$ and $\rho < 1$, $1 - h(1 - \rho) < 1$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.9. -/)
  (proof := /-- $h(1 - \rho) > 0$. -/)]
theorem leaky_factor_lt_one {ρ h : ℝ} (hρ : ρ < 1) (hh : 0 < h) : 1 - h * (1 - ρ) < 1 := by
  have : 0 < h * (1 - ρ) := mul_pos hh (by linarith)
  linarith

/-! ### Discrete-time certificates and Schur diagonal stability -/

/-- The discrete-time `1`-Lipschitz firing-rate certificate holds for some `P`, `Λ` if and only if
`AᵀΛA ⪯ ℓ²Λ` for some diagonal `Λ ≻ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.11 (i). -/
@[blueprint "ctds:ex:neural-Schur-diagonal:Lipschitz:firing-rate"
  (title := "The discrete-time $1$-Lipschitz firing-rate certificate and diagonal stability")
  (latexEnv := "lemma")
  (statement := /-- For $\ell \in (0, 1)$, the certificate
    \cref{ctds:eq:neural-certificates:firing-rate-Lipschitz-dt}
    holds for some $P \succ 0$ and diagonal $\Lambda \succ 0$ if and only if
    $A^\top \Lambda A \preceq \ell^2 \Lambda$ for some diagonal $\Lambda \succ 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.11 (i). -/)
  (proof := /-- The certificate is block diagonal; its blocks give $A^\top \Lambda A \preceq \ell^2
    P$ and
    $P \preceq \Lambda$ (firing-rate) or $\Lambda \preceq \ell^2 P$ and $A^\top P A \preceq \Lambda$
    (Hopfield); eliminate $P$. -/)]
theorem exists_firingRateLipschitzDTCertificate_iff {A : Matrix ι ι ℝ} {ℓ : ℝ} :
    (∃ (P : Matrix ι ι ℝ) (lam : ι → ℝ), P.PosDef ∧ (∀ i, 0 < lam i) ∧
      IsFiringRateLipschitzDTCertificate A P lam ℓ) ↔
      ∃ lam : ι → ℝ, (∀ i, 0 < lam i) ∧
        (-(Aᵀ * diagonal lam * A - (ℓ ^ 2) • diagonal lam)).PosSemidef := by
  constructor
  · rintro ⟨P, lam, -, hlam, h⟩
    refine ⟨lam, hlam, ?_⟩
    have h1 := posSemidef_of_neg_fromBlocks_inl h
    have h2 := (posSemidef_of_neg_fromBlocks_inr h).smul (sq_nonneg ℓ)
    convert h1.add h2 using 1
    module
  · rintro ⟨lam, hlam, h⟩
    refine ⟨diagonal lam, lam, PosDef.diagonal hlam, hlam, ?_⟩
    unfold IsFiringRateLipschitzDTCertificate
    rw [sub_self, fromBlocks_neg, neg_zero]
    exact posSemidef_fromBlocks_diag h PosSemidef.zero

/-- The discrete-time `1`-Lipschitz Hopfield certificate holds for some `P`, `Λ` if and only if
`AᵀΛA ⪯ ℓ²Λ` for some diagonal `Λ ≻ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.11 (i). -/
@[blueprint "ctds:ex:neural-Schur-diagonal:Lipschitz:Hopfield"
  (title := "The discrete-time $1$-Lipschitz Hopfield certificate and diagonal stability")
  (latexEnv := "lemma")
  (statement := /-- For $\ell \in (0, 1)$, the certificate
    \cref{ctds:eq:neural-certificates:Hopfield-Lipschitz-dt}
    holds for some $P \succ 0$ and diagonal $\Lambda \succ 0$ if and only if
    $A^\top \Lambda A \preceq \ell^2 \Lambda$ for some diagonal $\Lambda \succ 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.11 (i). -/)
  (proof := /-- The certificate is block diagonal; its blocks give $A^\top \Lambda A \preceq \ell^2
    P$ and
    $P \preceq \Lambda$ (firing-rate) or $\Lambda \preceq \ell^2 P$ and $A^\top P A \preceq \Lambda$
    (Hopfield); eliminate $P$. -/)]
theorem exists_hopfieldLipschitzDTCertificate_iff {A : Matrix ι ι ℝ} {ℓ : ℝ}
    (hℓ : ℓ ∈ Ioo (0 : ℝ) 1) :
    (∃ (P : Matrix ι ι ℝ) (lam : ι → ℝ), P.PosDef ∧ (∀ i, 0 < lam i) ∧
      IsHopfieldLipschitzDTCertificate A P lam ℓ) ↔
      ∃ lam : ι → ℝ, (∀ i, 0 < lam i) ∧
        (-(Aᵀ * diagonal lam * A - (ℓ ^ 2) • diagonal lam)).PosSemidef := by
  constructor
  · rintro ⟨P, lam, -, hlam, h⟩
    refine ⟨lam, hlam, ?_⟩
    have h1 := (posSemidef_of_neg_fromBlocks_inl h).conjTranspose_mul_mul_same A
    have h2 := (posSemidef_of_neg_fromBlocks_inr h).smul (sq_nonneg ℓ)
    convert h1.add h2 using 1
    rw [conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul]
    module
  · rintro ⟨lam, hlam, h⟩
    have hℓ2 : ℓ ^ 2 ≠ 0 := by have := hℓ.1; positivity
    refine ⟨(ℓ ^ 2)⁻¹ • diagonal lam, lam, (PosDef.diagonal hlam).smul (by positivity), hlam, ?_⟩
    unfold IsHopfieldLipschitzDTCertificate
    rw [smul_smul, mul_inv_cancel₀ hℓ2, one_smul, sub_self, fromBlocks_neg, neg_zero]
    refine posSemidef_fromBlocks_diag PosSemidef.zero ?_
    convert h.smul (inv_nonneg.2 (sq_nonneg ℓ)) using 1
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_neg, smul_smul,
      inv_mul_cancel₀ hℓ2, one_smul]

/-- `AᵀΛA ⪯ ℓ²Λ` for some `ℓ ∈ (0, 1)` and diagonal `Λ ≻ 0` if and only if `A` is Schur diagonally
stable.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.11 (i). -/
@[blueprint "ctds:ex:neural-Schur-diagonal:Lipschitz:schur"
  (title := "Discrete-time certificates and Schur diagonal stability")
  (latexEnv := "lemma")
  (statement := /-- $A^\top \Lambda A \preceq \ell^2 \Lambda$ holds for some $\ell \in (0, 1)$ and
    diagonal
    $\Lambda \succ 0$ if and only if $A$ is Schur diagonally stable
    (\cref{ctds:sec:stability-notions:schur-diagonally-stable}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.11 (i). -/)
  (proof := /-- A strict inequality $A^\top \Lambda A \prec \Lambda$ leaves room for a factor
    $\ell < 1$ by compactness of the unit sphere. -/)]
theorem exists_factor_iff_isSchurDiagonallyStable (A : Matrix ι ι ℝ) :
    (∃ ℓ ∈ Ioo (0 : ℝ) 1, ∃ lam : ι → ℝ, (∀ i, 0 < lam i) ∧
      (-(Aᵀ * diagonal lam * A - (ℓ ^ 2) • diagonal lam)).PosSemidef) ↔
      A.IsSchurDiagonallyStable := by
  constructor
  · rintro ⟨ℓ, hℓ, lam, hlam, h⟩
    have h1 : 0 < 1 - ℓ ^ 2 := by nlinarith [hℓ.1, hℓ.2]
    refine ⟨lam, hlam, ?_⟩
    convert PosDef.posSemidef_add h ((PosDef.diagonal hlam).smul h1) using 1
    module
  · rintro ⟨p, hp, hM⟩
    rcases isEmpty_or_nonempty ι with hι | hι
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, p, hp, ?_⟩
      refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => by simp [dotProduct]
      ext i; exact isEmptyElim i
    set M := -(Aᵀ * diagonal p * A - diagonal p)
    set a := M.lambdaMin
    set b := (diagonal p).lambdaMax
    have ha : 0 < a := lambdaMin_pos hM
    have hb : 0 ≤ b := lambdaMax_nonneg (PosDef.diagonal hp).posSemidef
    have hMa : (M - a • 1).PosSemidef := Matrix.le_iff.1 (lambdaMin_smul_one_le hM.isHermitian)
    have hΛb : (b • 1 - diagonal p).PosSemidef :=
      Matrix.le_iff.1 (le_lambdaMax_smul_one (PosDef.diagonal hp).isHermitian)
    set ε := min (1 / 2) (a / (b + 1))
    have hε : 0 < ε := lt_min (by norm_num) (div_pos ha (by linarith))
    have hε2 : ε ≤ 1 / 2 := min_le_left _ _
    have hεb : ε * b ≤ a := by
      have : ε ≤ a / (b + 1) := min_le_right _ _
      rw [le_div_iff₀ (by linarith)] at this
      nlinarith
    refine ⟨√(1 - ε), ⟨Real.sqrt_pos.2 (by linarith), ?_⟩, p, hp, ?_⟩
    · rw [Real.sqrt_lt' one_pos]; linarith
    rw [Real.sq_sqrt (by linarith)]
    have := (hMa.add (PosSemidef.one.smul (sub_nonneg.2 hεb))).add (hΛb.smul hε.le)
    convert this using 1
    simp only [M]
    module

/-- The discrete-time slope-restricted firing-rate certificate holds for `A` with `P`, `Λ` if
and only if the Hopfield one holds for `Aᵀ` with `ℓ⁻²P⁻¹`, `Λ⁻¹`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.11 (ii). -/
@[blueprint "ctds:ex:neural-Schur-diagonal:duality"
  (title := "Duality of the discrete-time slope-restricted certificates")
  (latexEnv := "lemma")
  (statement := /-- For $P \succ 0$, diagonal $\Lambda \succ 0$ and $\ell > 0$, the certificate
    \cref{ctds:eq:neural-certificates:firing-rate-slope-dt} holds for $A$ with $P$ and $\Lambda$ if
    and only if \cref{ctds:eq:neural-certificates:Hopfield-slope-dt} holds for $A^\top$ with
    $\ell^{-2} P^{-1}$ and $\Lambda^{-1}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.11 (ii). -/)
  (proof := /-- Congruence with $\operatorname{diag}(\ell^{-2} P^{-1}, \Lambda^{-1})$ and a block
    permutation. -/)]
theorem isFiringRateSlopeDTCertificate_iff_isHopfieldSlopeDTCertificate_transpose
    {A P : Matrix ι ι ℝ} (hP : P.PosDef) {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) {ℓ : ℝ}
    (hℓ : 0 < ℓ) :
    IsFiringRateSlopeDTCertificate A P lam ℓ ↔
      IsHopfieldSlopeDTCertificate Aᵀ ((ℓ ^ 2)⁻¹ • P⁻¹) lam⁻¹ ℓ := by
  have hPt : Pᵀ = P := by simpa using hP.isHermitian.eq
  have hdet : IsUnit P.det := hP.isUnit.map Matrix.detMonoidHom
  have hℓ2 : ℓ ^ 2 ≠ 0 := by positivity
  have hΛ : (diagonal lam).PosDef := PosDef.diagonal hlam
  have hΛt : (diagonal lam)ᵀ = diagonal lam := diagonal_transpose _
  have hΛi : (diagonal lam⁻¹).PosDef := PosDef.diagonal fun i => inv_pos.2 (hlam i)
  have hinv' : (diagonal lam⁻¹)⁻¹ = diagonal lam := by
    rw [inv_diagonal_of_ne_zero (lam := lam⁻¹) fun i => by simpa using (hlam i).ne', inv_inv]
  have hΛΛi : diagonal lam * diagonal lam⁻¹ = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; simp [(hlam i).ne']
  have hΛiΛ : diagonal lam⁻¹ * diagonal lam = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; simp [(hlam i).ne']
  have hPinv : (ℓ ^ 2 • P)⁻¹ = (ℓ ^ 2)⁻¹ • P⁻¹ := by
    refine inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hℓ2, nonsing_inv_mul P hdet, one_smul]
  have hQ : (ℓ ^ 2 • ((ℓ ^ 2)⁻¹ • P⁻¹)) = P⁻¹ := by
    rw [smul_smul, mul_inv_cancel₀ hℓ2, one_smul]
  have hP2 : (ℓ ^ 2 • P).PosDef := hP.smul (by positivity)
  have := hP2.isUnit.invertible
  have := hP.inv.isUnit.invertible
  unfold IsFiringRateSlopeDTCertificate IsHopfieldSlopeDTCertificate
  rw [fromBlocks_neg, fromBlocks_neg, neg_smul, neg_neg, neg_smul, neg_neg, hQ,
    transpose_transpose]
  have e1 : -(diagonal lam * A) = (-(Aᵀ * diagonal lam))ᴴ := by
    rw [conjTranspose_neg, conjTranspose_eq_transpose_of_trivial, transpose_mul, hΛt,
      transpose_transpose]
  have e2 : -diagonal lam⁻¹ = (-diagonal lam⁻¹)ᴴ := by
    rw [conjTranspose_neg, conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
  conv_rhs => rw [show fromBlocks P⁻¹ (-diagonal lam⁻¹) (-diagonal lam⁻¹) _ =
    fromBlocks P⁻¹ (-diagonal lam⁻¹) (-diagonal lam⁻¹)ᴴ _ from by rw [← e2]]
  rw [e1, PosDef.fromBlocks₁₁ _ _ hP2, PosDef.fromBlocks₁₁ _ _ hP.inv, hPinv,
    nonsing_inv_nonsing_inv P hdet]
  conv_rhs => rw [← (hΛ.isUnit).posSemidef_star_left_conjugate_iff]
  refine iff_of_eq (congrArg _ ?_)
  have hΛΛiX : ∀ X : Matrix ι ι ℝ, diagonal lam * (diagonal lam⁻¹ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hΛΛi, Matrix.one_mul]
  rw [← e1, ← e2, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hΛt]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hΛΛiX, hΛiΛ,
    Matrix.mul_one, neg_neg]
  module

/-- `AᵀΛA ⪯ ℓ²Λ` if and only if `AΛ⁻¹Aᵀ ⪯ ℓ²Λ⁻¹`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.11 (ii). -/
@[blueprint "ctds:ex:neural-Schur-diagonal:duality:lambda"
  (title := "Duality of the diagonal stability inequality")
  (latexEnv := "lemma")
  (statement := /-- For diagonal $\Lambda \succ 0$, $A^\top \Lambda A \preceq \ell^2 \Lambda$ if and
    only if
    $A \Lambda^{-1} A^\top \preceq \ell^2 \Lambda^{-1}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.11 (ii). -/)
  (proof := /-- Both are equivalent to $\|\Lambda^{1/2} A \Lambda^{-1/2}\|_2 \le \ell$, and a matrix
    and
    its transpose have the same spectral norm. -/)]
theorem schur_diagonal_iff_transpose {A : Matrix ι ι ℝ} {lam : ι → ℝ}
    (hlam : ∀ i, 0 < lam i) (ℓ : ℝ) :
    (-(Aᵀ * diagonal lam * A - (ℓ ^ 2) • diagonal lam)).PosSemidef ↔
      (-(A * diagonal lam⁻¹ * Aᵀ - (ℓ ^ 2) • diagonal lam⁻¹)).PosSemidef := by
  have hΛ : (diagonal lam).PosDef := PosDef.diagonal hlam
  have hΛi : (diagonal lam⁻¹).PosDef := PosDef.diagonal fun i => inv_pos.2 (hlam i)
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, sub_zero]
    constructor
    · intro h
      rw [eq_zero_of_posSemidef_neg_transpose_mul_mul hΛ h]
      simpa using PosSemidef.zero
    · intro h
      have := eq_zero_of_posSemidef_neg_transpose_mul_mul hΛi (B := Aᵀ) (by simpa using h)
      rw [show A = 0 by simpa using congrArg transpose this]
      simpa using PosSemidef.zero
  have := hΛ.isUnit.invertible
  have := hΛi.isUnit.invertible
  have hinv : (diagonal lam)⁻¹ = diagonal lam⁻¹ := inv_diagonal_of_ne_zero fun i => (hlam i).ne'
  have hinv' : (diagonal lam⁻¹)⁻¹ = diagonal lam := by
    rw [inv_diagonal_of_ne_zero (lam := lam⁻¹) fun i => by simpa using (hlam i).ne', inv_inv]
  have k1 : (-(Aᵀ * diagonal lam * A - (ℓ ^ 2) • diagonal lam)).PosSemidef ↔
      (fromBlocks (diagonal lam⁻¹) A Aᴴ ((ℓ ^ 2) • diagonal lam)).PosSemidef := by
    rw [PosDef.fromBlocks₁₁ _ _ hΛi, hinv', conjTranspose_eq_transpose_of_trivial, neg_sub]
  have k2 : (-(A * diagonal lam⁻¹ * Aᵀ - (ℓ ^ 2) • diagonal lam⁻¹)).PosSemidef ↔
      (fromBlocks ((ℓ ^ 2) • diagonal lam⁻¹) A Aᴴ (diagonal lam)).PosSemidef := by
    rw [PosDef.fromBlocks₂₂ _ _ hΛ, hinv, conjTranspose_eq_transpose_of_trivial, neg_sub]
  rw [k1, k2]
  set U : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks (ℓ • 1) 0 0 (ℓ⁻¹ • 1)
  have hU : IsUnit U := by
    have h1 : U * fromBlocks (ℓ⁻¹ • 1) 0 0 (ℓ • 1) = 1 := by
      rw [fromBlocks_multiply, ← fromBlocks_one]
      simp [smul_smul, hℓ]
    exact (isUnit_iff_isUnit_det U).2 (isUnit_det_of_right_inverse h1)
  rw [← hU.posSemidef_star_left_conjugate_iff]
  refine iff_of_eq (congrArg _ ?_)
  rw [star_eq_conjTranspose, fromBlocks_conjTranspose]
  simp only [U, fromBlocks_multiply, conjTranspose_smul, conjTranspose_one, conjTranspose_zero,
    star_trivial, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, smul_zero, add_zero]
  have h1 : ℓ⁻¹ * ℓ = 1 := inv_mul_cancel₀ hℓ
  have h2 : ℓ * ℓ⁻¹ = 1 := mul_inv_cancel₀ hℓ
  have h3 : ℓ⁻¹ * (ℓ ^ 2 * ℓ⁻¹) = 1 := by field_simp
  rw [h1, h2, h3, one_smul, one_smul, one_smul, sq]

/-- With `S = ΛA`, `AᵀΛA ⪯ ℓ²Λ` if and only if `[ℓ²Λ, Sᵀ; S, Λ] ⪰ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.11 (iii). -/
@[blueprint "ctds:ex:neural-Schur-diagonal:LMI"
  (title := "Linear matrix inequality for diagonal stability")
  (latexEnv := "lemma")
  (statement := /-- With $S = \Lambda A$, $A^\top \Lambda A \preceq \ell^2 \Lambda$ if and only if
    $\left[\begin{smallmatrix} \ell^2 \Lambda & S^\top \\ S & \Lambda \end{smallmatrix}\right]
    \succeq 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.11 (iii). -/)
  (proof := /-- Schur complement with respect to the block $\Lambda \succ 0$:
    $\ell^2 \Lambda - S^\top \Lambda^{-1} S = \ell^2 \Lambda - A^\top \Lambda A$. -/)]
theorem schur_diagonal_iff_fromBlocks {A : Matrix ι ι ℝ} {lam : ι → ℝ}
    (hlam : ∀ i, 0 < lam i) (ℓ : ℝ) :
    (-(Aᵀ * diagonal lam * A - (ℓ ^ 2) • diagonal lam)).PosSemidef ↔
      (fromBlocks ((ℓ ^ 2) • diagonal lam) (diagonal lam * A)ᵀ (diagonal lam * A)
        (diagonal lam)).PosSemidef := by
  have hΛ : (diagonal lam).PosDef := PosDef.diagonal hlam
  have := hΛ.isUnit.invertible
  have hinv : (diagonal lam)⁻¹ = diagonal lam⁻¹ := inv_diagonal_of_ne_zero fun i => (hlam i).ne'
  have hΛiΛ : diagonal lam⁻¹ * diagonal lam = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; simp [(hlam i).ne']
  have e : fromBlocks ((ℓ ^ 2) • diagonal lam) (diagonal lam * A)ᵀ (diagonal lam * A)
      (diagonal lam) = fromBlocks ((ℓ ^ 2) • diagonal lam) (diagonal lam * A)ᵀ
      ((diagonal lam * A)ᵀ)ᴴ (diagonal lam) := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose]
  rw [e, PosDef.fromBlocks₂₂ _ _ hΛ, conjTranspose_eq_transpose_of_trivial, transpose_transpose]
  refine iff_of_eq (congrArg _ ?_)
  rw [hinv, transpose_mul, diagonal_transpose]
  have : Aᵀ * diagonal lam * diagonal lam⁻¹ * (diagonal lam * A) = Aᵀ * diagonal lam * A := by
    rw [Matrix.mul_assoc (Aᵀ * diagonal lam), ← Matrix.mul_assoc (diagonal lam⁻¹), hΛiΛ,
      Matrix.one_mul]
  rw [this]
  abel

/-- With `S = ΛA`, the discrete-time slope-restricted firing-rate certificate is the block
inequality `[-ℓ²P, Sᵀ; S, P - 2Λ] ⪯ 0`, linear in `(P, Λ, S)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.11 (iii). -/
@[blueprint "ctds:ex:neural-Schur-diagonal:LMI:linear"
  (title := "The slope-restricted certificate is linear in $(P, \\Lambda, S)$")
  (latexEnv := "lemma")
  (statement := /-- With $S = \Lambda A$, the certificate
    \cref{ctds:eq:neural-certificates:firing-rate-slope-dt}
    reads $\left[\begin{smallmatrix} -\ell^2 P & S^\top \\ S & P - 2\Lambda \end{smallmatrix}\right]
    \preceq 0$, linear in $(P, \Lambda, S)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.11 (iii). -/)
  (proof := /-- $A^\top \Lambda = (\Lambda A)^\top$. -/)]
theorem isFiringRateSlopeDTCertificate_iff_linear (A P : Matrix ι ι ℝ) (lam : ι → ℝ) (ℓ : ℝ) :
    IsFiringRateSlopeDTCertificate A P lam ℓ ↔
      (-fromBlocks (-(ℓ ^ 2) • P) (diagonal lam * A)ᵀ (diagonal lam * A)
        (P - (2 : ℝ) • diagonal lam)).PosSemidef := by
  unfold IsFiringRateSlopeDTCertificate
  rw [transpose_mul, diagonal_transpose]

/-- At `ℓ = 0` the discrete-time Hopfield certificate holds for no `P ≻ 0` and `Λ ≻ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.11 (iv). -/
@[blueprint "ctds:ex:neural-Schur-diagonal:zero-factor:Hopfield-Lipschitz"
  (title := "No zero factor for the Hopfield certificate, $1$-Lipschitz")
  (latexEnv := "lemma")
  (statement := /-- At $\ell = 0$, the certificate
    \cref{ctds:eq:neural-certificates:Hopfield-Lipschitz-dt} holds for no
    $P \succ 0$ and diagonal $\Lambda \succ 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.11 (iv). -/)
  (proof := /-- The upper left block would be $\Lambda \preceq 0$ (Lipschitz) or the off-diagonal
    block
    $\Lambda$ would face a zero diagonal block (slope-restricted). -/)]
theorem not_hopfieldLipschitzDTCertificate_zero [Nonempty ι] (A : Matrix ι ι ℝ) {P : Matrix ι ι ℝ}
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) :
    ¬ IsHopfieldLipschitzDTCertificate A P lam 0 := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty ι›
  have := (posSemidef_of_neg_fromBlocks_inl h).diag_nonneg (i := i)
  simp at this
  linarith [hlam i]

/-- At `ℓ = 0` the discrete-time Hopfield certificate holds for no `P ≻ 0` and `Λ ≻ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.11 (iv). -/
@[blueprint "ctds:ex:neural-Schur-diagonal:zero-factor:Hopfield-slope"
  (title := "No zero factor for the Hopfield certificate, slope-restricted")
  (latexEnv := "lemma")
  (statement := /-- At $\ell = 0$, the certificate
    \cref{ctds:eq:neural-certificates:Hopfield-slope-dt} holds for no
    $P \succ 0$ and diagonal $\Lambda \succ 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.11 (iv). -/)
  (proof := /-- The upper left block would be $\Lambda \preceq 0$ (Lipschitz) or the off-diagonal
    block
    $\Lambda$ would face a zero diagonal block (slope-restricted). -/)]
theorem not_hopfieldSlopeDTCertificate_zero [Nonempty ι] (A : Matrix ι ι ℝ) {P : Matrix ι ι ℝ}
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) :
    ¬ IsHopfieldSlopeDTCertificate A P lam 0 := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty ι›
  set D := Aᵀ * P * A - (2 : ℝ) • diagonal lam
  have := form_nonpos_of_posSemidef_neg_fromBlocks h (Pi.single i ((|D i i| + 1) / lam i))
    (Pi.single i 1)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_smul,
    mulVec_single, MulOpposite.op_div, MulOpposite.op_add, MulOpposite.op_one, col_zero,
    Pi.zero_apply, smul_zero, dotProduct_zero, col_diagonal, one_smul, dotProduct_single,
    Pi.single_eq_same, isUnit_iff_ne_zero, (hlam i).ne', IsUnit.div_mul_cancel, zero_add,
    dotProduct_smul, one_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_mul,
    MulOpposite.unop_add, MulOpposite.unop_op, MulOpposite.unop_one, MulOpposite.unop_inv, col_sub,
    col_smul, Pi.sub_apply, Pi.smul_apply, dotProduct_sub, single_dotProduct, col_apply,
    smul_eq_mul] at this
  have hD : D i i = (Aᵀ * P * A) i i - 2 * lam i := by simp [D]
  have e : lam i * ((|D i i| + 1) * (lam i)⁻¹) = |D i i| + 1 := by field_simp [(hlam i).ne']
  rw [e, ← hD] at this
  linarith [neg_abs_le (D i i), abs_nonneg (D i i)]

/-- At `ℓ = 0` the discrete-time firing-rate certificate holds for `A = 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.11 (iv). -/
@[blueprint "ctds:ex:neural-Schur-diagonal:zero-factor:firing-rate-Lipschitz"
  (title := "Zero factor for the firing-rate certificate, $1$-Lipschitz")
  (latexEnv := "lemma")
  (statement := /-- At $\ell = 0$ and $A = 0$, the certificate
    \cref{ctds:eq:neural-certificates:firing-rate-Lipschitz-dt} holds
    for some $P \succ 0$ and diagonal $\Lambda \succ 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.11 (iv). -/)
  (proof := /-- Take $P = I_n$ and $\Lambda = I_n$ (Lipschitz) or $\Lambda = I_n$, $P = I_n$ with
    $P - 2\Lambda = -I_n$ (slope-restricted). -/)]
theorem exists_firingRateLipschitzDTCertificate_zero :
    ∃ (P : Matrix ι ι ℝ) (lam : ι → ℝ), P.PosDef ∧ (∀ i, 0 < lam i) ∧
      IsFiringRateLipschitzDTCertificate 0 P lam 0 := by
  refine ⟨1, 1, PosDef.one, fun _ => one_pos, ?_⟩
  unfold IsFiringRateLipschitzDTCertificate
  simpa using PosSemidef.zero

/-- At `ℓ = 0` the discrete-time firing-rate certificate holds for `A = 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.11 (iv). -/
@[blueprint "ctds:ex:neural-Schur-diagonal:zero-factor:firing-rate-slope"
  (title := "Zero factor for the firing-rate certificate, slope-restricted")
  (latexEnv := "lemma")
  (statement := /-- At $\ell = 0$ and $A = 0$, the certificate
    \cref{ctds:eq:neural-certificates:firing-rate-slope-dt} holds
    for some $P \succ 0$ and diagonal $\Lambda \succ 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.11 (iv). -/)
  (proof := /-- Take $P = I_n$ and $\Lambda = I_n$ (Lipschitz) or $\Lambda = I_n$, $P = I_n$ with
    $P - 2\Lambda = -I_n$ (slope-restricted). -/)]
theorem exists_firingRateSlopeDTCertificate_zero :
    ∃ (P : Matrix ι ι ℝ) (lam : ι → ℝ), P.PosDef ∧ (∀ i, 0 < lam i) ∧ IsFiringRateSlopeDTCertificate
      0 P lam 0 := by
  refine ⟨1, 1, PosDef.one, fun _ => one_pos, ?_⟩
  unfold IsFiringRateSlopeDTCertificate
  convert @posSemidef_fromBlocks_diag ι ι _ _ 0 1 PosSemidef.zero PosSemidef.one using 1
  rw [show diagonal (1 : ι → ℝ) = 1 from diagonal_one, fromBlocks_neg]
  congr 1
  · simp
  · simp
  · simp
  · rw [two_smul]; abel

/-! ### Certificates, contractivity and diagonal stability -/

/-- If the continuous-time slope-restricted firing-rate certificate holds with `C = I`, then
`Λ(A - I) + (A - I)ᵀΛ ⪯ -2cP`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.12 (i). -/
@[blueprint "ctds:ex:neural-Hurwitz-diagonal:necessity"
  (title := "The certificate implies a diagonal Lyapunov inequality")
  (latexEnv := "lemma")
  (statement := /-- For $C = I_n$, if \cref{ctds:eq:neural-certificates:firing-rate-slope-ct} holds
    with $P \succ 0$,
    diagonal $\Lambda \succ 0$ and $c > 0$, then $\Lambda (A - I_n) + (A - I_n)^\top \Lambda
    \preceq -2cP$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.12 (i). -/)
  (proof := /-- Evaluate the quadratic form of the certificate at $(x, x)$. -/)]
theorem lyapunov_of_isFiringRateSlopeCTCertificate {A P : Matrix ι ι ℝ}
    {lam : ι → ℝ} {c : ℝ}
    (hcert : IsFiringRateSlopeCTCertificate 1 A P lam c) :
    (-(diagonal lam * (A - 1) + (A - 1)ᵀ * diagonal lam) - (2 * c) • P).PosSemidef := by
  have := hcert.conjTranspose_mul_mul_same (fromRows (1 : Matrix ι ι ℝ) 1)
  convert this using 1
  rw [conjTranspose_eq_transpose_of_trivial, transpose_fromRows, fromBlocks_neg, Matrix.mul_assoc,
    fromBlocks_mul_fromRows, fromCols_mul_fromRows,
    show diagonal (1 : ι → ℝ) = 1 from diagonal_one]
  simp only [transpose_one, Matrix.one_mul, Matrix.mul_one, transpose_sub,
    Matrix.mul_sub, Matrix.sub_mul]
  module

/-- If the certificate holds, `A - I` is Hurwitz diagonally stable.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.12 (i). -/
@[blueprint "ctds:ex:neural-Hurwitz-diagonal:necessity:hds"
  (title := "The certificate implies Hurwitz diagonal stability")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:ex:neural-Hurwitz-diagonal:necessity}, $A - I_n$ is
    Hurwitz
    diagonally stable (\cref{ctds:sec:stability-notions:hurwitz-diagonally-stable}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.12 (i). -/)
  (proof := /-- $-2cP \prec 0$ in \cref{ctds:ex:neural-Hurwitz-diagonal:necessity}. -/)]
theorem isHurwitzDiagonallyStable_of_isFiringRateSlopeCTCertificate {A P : Matrix ι ι ℝ}
    (hP : P.PosDef) {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) {c : ℝ}
    (hc : 0 < c) (hcert : IsFiringRateSlopeCTCertificate 1 A P lam c) :
    (A - 1).IsHurwitzDiagonallyStable := by
  refine ⟨lam, hlam, ?_⟩
  have := PosDef.posSemidef_add (lyapunov_of_isFiringRateSlopeCTCertificate hcert)
    (hP.smul (by positivity : (0 : ℝ) < 2 * c))
  convert this using 1
  abel

/-- If the certificate holds, every eigenvalue `λ` of `A` satisfies `Re λ + |λ| ≤ 2(1 - c)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.12 (ii). -/
@[blueprint "ctds:ex:neural-Hurwitz-diagonal:spectral"
  (title := "Spectral test for the certificate")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:ex:neural-Hurwitz-diagonal:necessity}, every
    eigenvalue
    $\lambda$ of $A$ satisfies $\operatorname{Re}(\lambda) + |\lambda| \le 2(1 - c)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.12 (ii). -/)
  (proof := /-- Evaluate the complex quadratic form of the certificate at $(v, \theta A v)$ for an
    eigenvector $v$ and an optimal $\theta \in \mathbb{C}$. -/)]
theorem re_add_norm_le_of_isFiringRateSlopeCTCertificate {A P : Matrix ι ι ℝ} (hP : P.PosDef)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) {c : ℝ}
    (hcert : IsFiringRateSlopeCTCertificate 1 A P lam c) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ A.complexify) :
    μ.re + ‖μ‖ ≤ 2 * (1 - c) := by
  set L := diagonal lam
  have hs := fun v w => hP.isHermitian.isSymm.dotProduct_mulVec_comm (x := v) (y := w)
  have hR : ∀ a b : ι → ℝ, (c - 1) * (a ⬝ᵥ (P *ᵥ a)) + a ⬝ᵥ (P *ᵥ b) + (A *ᵥ a) ⬝ᵥ (L *ᵥ b) -
      b ⬝ᵥ (L *ᵥ b) ≤ 0 := fun a b => by
    have hq := form_nonpos_of_posSemidef_neg_fromBlocks hcert a b
    rw [show diagonal (1 : ι → ℝ) = 1 from diagonal_one] at hq
    simp only [add_mulVec, sub_mulVec, smul_mulVec, ← mulVec_mulVec,
      neg_smul, neg_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_neg,
      smul_eq_mul, Matrix.mul_one, Matrix.one_mul] at hq
    rw [Lure.dotProduct_transpose_mulVec_left, hs b a,
      (isSymm_diagonal lam).dotProduct_mulVec_comm (x := b)] at hq
    linarith
  obtain ⟨w, hw0, hw⟩ := (mem_spectrum_iff_exists_eigenpair _ _).1 hμ
  set vr : ι → ℝ := fun i => (w i).re
  set vi : ι → ℝ := fun i => (w i).im
  have hAr : A *ᵥ vr = μ.re • vr - μ.im • vi := by
    rw [complexify_mulVec_re, hw]
    ext i
    simp [vr, vi, Complex.mul_re]
  have hAi : A *ᵥ vi = μ.im • vr + μ.re • vi := by
    rw [complexify_mulVec_im, hw]
    ext i
    simp [vr, vi, Complex.mul_im]
    ring
  have hH : ∀ t₁ t₂ : ℝ, (c - 1 + t₁) * (vr ⬝ᵥ (P *ᵥ vr) + vi ⬝ᵥ (P *ᵥ vi)) +
      (μ.re * t₁ + μ.im * t₂ - (t₁ ^ 2 + t₂ ^ 2)) * (vr ⬝ᵥ (L *ᵥ vr) + vi ⬝ᵥ (L *ᵥ vi)) ≤ 0 := by
    intro t₁ t₂
    have h1 := hR vr (t₁ • vr - t₂ • vi)
    have h2 := hR vi (t₂ • vr + t₁ • vi)
    rw [hAr] at h1
    rw [hAi] at h2
    have hP12 := hs vi vr
    have hL12 := (isSymm_diagonal lam).dotProduct_mulVec_comm (x := vi) (y := vr)
    simp only [mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_sub,
      dotProduct_smul, add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul] at h1 h2
    rw [hP12] at h2
    rw [hL12] at h1 h2
    linear_combination h1 + h2
  have hL : L.PosDef := PosDef.diagonal hlam
  have hne : vr ≠ 0 ∨ vi ≠ 0 := by
    by_contra h
    push Not at h
    exact hw0 (funext fun i => Complex.ext (congrFun h.1 i) (congrFun h.2 i))
  have hpos : ∀ {Q : Matrix ι ι ℝ}, Q.PosDef → 0 < vr ⬝ᵥ (Q *ᵥ vr) + vi ⬝ᵥ (Q *ᵥ vi) := by
    intro Q hQ
    have h0 : ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ (Q *ᵥ x) := fun x => by
      simpa using hQ.posSemidef.dotProduct_mulVec_nonneg x
    have h1 : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Q *ᵥ x) := fun x hx => by
      simpa using hQ.dotProduct_mulVec_pos hx
    rcases hne with h | h
    · linarith [h1 _ h, h0 vi]
    · linarith [h0 vr, h1 _ h]
  have hp := hpos hP
  have hl := hpos hL
  set p := vr ⬝ᵥ (P *ᵥ vr) + vi ⬝ᵥ (P *ᵥ vi)
  set l := vr ⬝ᵥ (L *ᵥ vr) + vi ⬝ᵥ (L *ᵥ vi)
  have ha : 0 ≤ 1 - c := by
    have := hH 0 0
    nlinarith
  have hq : μ.im ^ 2 ≤ 4 * (1 - c) ^ 2 - 4 * (1 - c) * μ.re := by
    have := hH (1 - c) (μ.im / 2)
    have e : c - 1 + (1 - c) = 0 := by ring
    rw [e, zero_mul, zero_add] at this
    nlinarith
  have hb : 0 ≤ 2 * (1 - c) - μ.re := by
    rcases ha.eq_or_lt with h | h
    · by_contra hneg
      have := hH μ.re 0
      rw [← h] at hneg
      have e : c - 1 = 0 := by linarith
      rw [e] at this
      nlinarith
    · nlinarith [sq_nonneg μ.im]
  have hn : ‖μ‖ ^ 2 = μ.re ^ 2 + μ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  nlinarith [norm_nonneg μ]

/-- For a normal `A` and `c ∈ (0, 1]`, the spectral condition gives the certificate with
`Λ = I` and `P = 2(1 - c)I - (A + Aᵀ)/2`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.12 (ii). -/
@[blueprint "ctds:ex:neural-Hurwitz-diagonal:spectral:converse"
  (title := "Spectral test for normal synaptic matrices")
  (latexEnv := "lemma")
  (statement := /-- If $A$ is normal, $c \in (0, 1]$ and $\operatorname{Re}(\lambda) + |\lambda| \le
    2(1 - c)$ for
    every eigenvalue, then \cref{ctds:eq:neural-certificates:firing-rate-slope-ct} holds with
    $C = I_n$, $\Lambda = I_n$ and $P = 2(1 - c) I_n - (A + A^\top)/2$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.12 (ii). -/)
  (proof := /-- Diagonalize $A$ unitarily; the certificate splits into $2 \times 2$ blocks, one per
    eigenvalue, each negative semidefinite by the spectral condition. -/)]
theorem isFiringRateSlopeCTCertificate_of_normal {A : Matrix ι ι ℝ} (hA : A * Aᵀ = Aᵀ * A)
    {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) 1)
    (hspec : ∀ μ ∈ spectrum ℂ A.complexify, μ.re + ‖μ‖ ≤ 2 * (1 - c)) :
    IsFiringRateSlopeCTCertificate 1 A ((2 * (1 - c)) • 1 - (1 / 2 : ℝ) • (A + Aᵀ)) 1 c := by
  sorry

/-- For `A = [0, 4; -4, 0]`, `A - I₂` is Hurwitz diagonally stable.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.12 (iii). -/
@[blueprint "ctds:ex:neural-Hurwitz-diagonal:insufficiency:hds"
  (title := "A Hurwitz diagonally stable example")
  (latexEnv := "lemma")
  (statement := /-- For $A = \left[\begin{smallmatrix} 0 & 4 \\ -4 & 0 \end{smallmatrix}\right]$, $A
    - I_2$ is
    Hurwitz diagonally stable.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.12 (iii). -/)
  (proof := /-- $\Lambda = I_2$: $(A - I_2) + (A - I_2)^\top = -2 I_2$. -/)]
theorem isHurwitzDiagonallyStable_skew_four :
    (!![(0 : ℝ), 4; -4, 0] - 1).IsHurwitzDiagonallyStable := by
  refine ⟨1, fun _ => one_pos, ?_⟩
  convert (PosDef.one (n := Fin 2) (R := ℝ)).smul (two_pos (α := ℝ)) using 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- For `A = [0, 4; -4, 0]`, the ReLU and `u = 0`, the firing-rate model is infinitesimally
nonexpansive with respect to no norm.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.12 (iii). -/
@[blueprint "ctds:ex:neural-Hurwitz-diagonal:insufficiency"
  (title := "Diagonal stability does not give nonexpansivity")
  (latexEnv := "lemma")
  (statement := /-- For $A = \left[\begin{smallmatrix} 0 & 4 \\ -4 & 0 \end{smallmatrix}\right]$, $C
    = I_2$, the
    ReLU (\cref{def:relu}) in both components and $u = 0$, the firing-rate model is not
    infinitesimally nonexpansive with respect to any norm on $\mathbb{R}^2$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.12 (iii). -/)
  (proof := /-- On the two open cones where $(Ax)_1$ and $(Ax)_2$ have opposite signs the Jacobian
    is
    constant; the product of the two matrix exponentials along a closed orbit has spectral radius
    larger than $1$. -/)]
theorem not_oneSidedLipschitz_firingRateField_relu_skew_le (N : VectorNorm ℝ (Fin 2 → ℝ)) :
    ¬ N.oneSidedLipschitz univ (firingRateField 1 !![(0 : ℝ), 4; -4, 0] (fun _ => relu) 0) ≤ 0 := by
  sorry

/-- For the cyclic skew-symmetric `A`, `A - I₃` is Hurwitz diagonally stable.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.12 (iv). -/
@[blueprint "ctds:ex:neural-Hurwitz-diagonal:conservatism:hds"
  (title := "A conservative example is Hurwitz diagonally stable")
  (latexEnv := "lemma")
  (statement := /-- For $A = \beta \left[\begin{smallmatrix} 0 & 1 & -1 \\ -1 & 0 & 1 \\ 1 & -1 & 0
    \end{smallmatrix}\right]$ with $2/\sqrt3 \le \beta < \sqrt2$, $A - I_3$ is Hurwitz diagonally
    stable.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.12 (iv). -/)
  (proof := /-- $A$ is skew-symmetric, so $\Lambda = I_3$ works. -/)]
theorem isHurwitzDiagonallyStable_cyclic {β : ℝ} :
    (β • !![(0 : ℝ), 1, -1; -1, 0, 1; 1, -1, 0] - 1).IsHurwitzDiagonallyStable := by
  refine ⟨1, fun _ => one_pos, ?_⟩
  convert (PosDef.one (n := Fin 3) (R := ℝ)).smul (two_pos (α := ℝ)) using 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The cyclic example is strongly infinitesimally contracting with rate `1 - β/√2` in `‖·‖₂`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.12 (iv). -/
@[blueprint "ctds:ex:neural-Hurwitz-diagonal:conservatism:contracting"
  (title := "A conservative example is contracting")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:ex:neural-Hurwitz-diagonal:conservatism:hds}, the
    firing-rate model
    with $C = I_3$ and $(0, 1)$ slope-restricted activations is strongly infinitesimally contracting
    with rate $1 - \beta/\sqrt2$ with respect to $\|\cdot\|_2$, for every input.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.12 (iv). -/)
  (proof := /-- The vertex evaluation for skew-symmetric synaptic matrices
    (\cref{ctds:cor:Lure-skew:i}). -/)]
theorem oneSidedLipschitz_firingRateField_cyclic_le {β : ℝ} (hβ : 2 / √3 ≤ β)
    {φ : Fin 3 → ℝ → ℝ}
    (hφ : ∀ i, SlopeRestricted 0 1 (φ i)) (u : Fin 3 → ℝ) :
    (VectorNorm.lpNorm ℝ 2).oneSidedLipschitz univ
      (firingRateField 1 (β • !![(0 : ℝ), 1, -1; -1, 0, 1; 1, -1, 0]) φ u) ≤
      ((-(1 - β / √2) : ℝ) : EReal) := by
  have hβ0 : 0 ≤ β := le_trans (by positivity) hβ
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hs0 : 0 < √2 := by positivity
  refine (le_iSup₂ (f := fun (φ : Fin 3 → ℝ → ℝ) (_ : ∀ i, SlopeRestricted 0 1 (φ i)) =>
    (VectorNorm.lpNorm ℝ 2).oneSidedLipschitz univ
      (firingRateField 1 (β • !![(0 : ℝ), 1, -1; -1, 0, 1; 1, -1, 0]) φ u)) φ hφ).trans ?_
  rw [iSup_oneSidedLipschitz_firingRateField (c := 1) zero_le_one _ u]
  refine iSup₂_le fun d hd => ?_
  refine EReal.coe_le_coe_iff.2 ((logNorm_euclidean_le_iff _ _).2 fun v => ?_)
  have key : √2 * (v 0 * (d 0 * (v 1 - v 2)) + v 1 * (d 1 * (v 2 - v 0)) +
      v 2 * (d 2 * (v 0 - v 1))) ≤ v 0 * v 0 + v 1 * v 1 + v 2 * v 2 := by
    rcases hd 0 with h0 | h0 <;> rcases hd 1 with h1 | h1 <;> rcases hd 2 with h2 | h2 <;>
      rw [h0, h1, h2] <;>
      nlinarith [sq_nonneg (v 0 - √2 * (v 1 - v 2) / 2), sq_nonneg (v 0 + √2 * (v 1 - v 2) / 2),
        sq_nonneg (v 1 - √2 * (v 2 - v 0) / 2), sq_nonneg (v 1 + √2 * (v 2 - v 0) / 2),
        sq_nonneg (v 2 - √2 * (v 0 - v 1) / 2), sq_nonneg (v 2 + √2 * (v 0 - v 1) / 2),
        sq_nonneg (v 1 + v 2), sq_nonneg (v 2 + v 0), sq_nonneg (v 0 + v 1)]
  set Q := v 0 * (d 0 * (v 1 - v 2)) + v 1 * (d 1 * (v 2 - v 0)) + v 2 * (d 2 * (v 0 - v 1))
  set W := v 0 * v 0 + v 1 * v 1 + v 2 * v 2
  have hQ : Q ≤ W / √2 := by
    rw [le_div_iff₀ hs0]
    linarith
  have hβQ := mul_le_mul_of_nonneg_left hQ hβ0
  suffices v ⬝ᵥ (firingRateVertex 1 (β • !![(0 : ℝ), 1, -1; -1, 0, 1; 1, -1, 0]) d *ᵥ v) =
      -W + β * Q by
    rw [this]
    calc -W + β * Q ≤ -W + β * (W / √2) := by linarith
      _ = -(1 - β / √2) * (v ⬝ᵥ v) := by
        simp only [W, dotProduct, Fin.sum_univ_three]
        ring
  simp only [dotProduct, mulVec, firingRateVertex, diagonal_one', smul_of, smul_cons, smul_eq_mul,
    mul_zero, mul_one, mul_neg, Matrix.smul_empty, Matrix.add_apply, Matrix.neg_apply,
    Matrix.mul_apply, diagonal_apply, of_apply, cons_val', cons_val_fin_one, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Fin.sum_univ_three, Fin.isValue, cons_val_zero,
    cons_val_one, cons_val, one_apply_eq, add_zero, neg_mul, one_mul, ne_eq, zero_ne_one,
    not_false_eq_true, one_apply_ne, neg_zero, zero_add, Fin.reduceEq, one_ne_zero, neg_add_rev, W,
    Q]
  ring

/-- The cyclic example satisfies the slope-restricted certificate for no `P`, `Λ`, `c > 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.12 (iv). -/
@[blueprint "ctds:ex:neural-Hurwitz-diagonal:conservatism:no-certificate"
  (title := "A conservative example has no certificate")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:ex:neural-Hurwitz-diagonal:conservatism:hds}, the
    certificate
    \cref{ctds:eq:neural-certificates:firing-rate-slope-ct} holds for no $P \succ 0$, diagonal
    $\Lambda \succ 0$ and $c > 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.12 (iv). -/)
  (proof := /-- The eigenvalue $i \beta \sqrt3$ violates the spectral test
    (\cref{ctds:ex:neural-Hurwitz-diagonal:spectral}) since $\beta \sqrt3 \ge 2$. -/)]
theorem not_isFiringRateSlopeCTCertificate_cyclic {β : ℝ} (hβ : 2 / √3 ≤ β)
    {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : P.PosDef) {lam : Fin 3 → ℝ} (hlam : ∀ i, 0 < lam i) {c : ℝ} (hc : 0 < c) :
    ¬ IsFiringRateSlopeCTCertificate 1 (β • !![(0 : ℝ), 1, -1; -1, 0, 1; 1, -1, 0]) P lam c := by
  intro hcert
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3p : 0 < √3 := by positivity
  set μ : ℂ := ⟨0, β * √3⟩
  have hμ : μ ∈ spectrum ℂ (β • !![(0 : ℝ), 1, -1; -1, 0, 1; 1, -1, 0]).complexify := by
    refine (mem_spectrum_iff_exists_eigenpair _ _).2
      ⟨![1, ⟨-1 / 2, √3 / 2⟩, ⟨-1 / 2, -(√3 / 2)⟩], fun h => ?_, ?_⟩
    · have := congrFun h 0
      simp at this
    · ext i
      fin_cases i <;>
        simp only [mulVec, dotProduct, smul_of, smul_cons, smul_eq_mul, mul_zero, mul_one, mul_neg,
          Matrix.smul_empty, Fin.zero_eta, Fin.isValue, complexify_apply, of_apply, cons_val',
          cons_val_fin_one, cons_val_zero, Fin.sum_univ_three, Complex.ofReal_zero, cons_val_one,
          zero_add, cons_val, Complex.ofReal_neg, neg_mul, Pi.smul_apply, Complex.ext_iff,
          Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.neg_re, neg_zero, add_neg_cancel, Complex.add_im, Complex.mul_im, add_zero,
          Complex.neg_im, neg_neg, true_and, μ, Fin.mk_one, zero_sub, Fin.reduceFinMk,
          sub_neg_eq_add] <;>
        (try constructor) <;>
        first | ring1 | linear_combination (β / 2) * h3 | linear_combination (-β / 2) * h3
  have h := re_add_norm_le_of_isFiringRateSlopeCTCertificate hP hlam hcert hμ
  have hn : |μ.im| ≤ ‖μ‖ := Complex.abs_im_le_norm μ
  have hβ3 : 2 ≤ β * √3 := by
    rw [div_le_iff₀ h3p] at hβ
    linarith
  simp only [μ] at h hn
  rw [abs_of_nonneg (by linarith)] at hn
  linarith

/-! ### Worst-case vertices and minimal synaptic corrections -/

/-- **Subgradient**: for a unit eigenvector `x` of the symmetric part of `-C + [d]A` for its largest
eigenvalue, `gᵢ = xᵢ(Ax)ᵢ` is a subgradient of `d ↦ μ₂(-C + [d]A)` at `d`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.13 (i). -/
@[blueprint "ctds:ex:neural-worst-vertex:subgradient"
  (title := "A subgradient of the Euclidean log norm in the slopes")
  (latexEnv := "lemma")
  (statement := /-- Let $\phi_A(d) = \mu_2(-C + [d] A)$.  If $x$ is a unit eigenvector of the
    symmetric part of
    $-C + [d] A$ for its largest eigenvalue and $g_i = x_i (A x)_i$, then
    $\phi_A(d') \ge \phi_A(d) + g^\top (d' - d)$ for all $d'$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.13 (i). -/)
  (proof := /-- $\mu_2(B) = \max_{\|y\|_2 = 1} y^\top B y$ and $x^\top (-C + [d'] A) x =
    \phi_A(d) + g^\top (d' - d)$. -/)]
theorem logNorm_diagonal_subgradient {c : ι → ℝ} {A : Matrix ι ι ℝ} {d : ι → ℝ} {x : ι → ℝ}
    (hx : x ⬝ᵥ x = 1)
    (hev : ((1 / 2 : ℝ) • ((-diagonal c + diagonal d * A) + (-diagonal c + diagonal d * A)ᵀ)) *ᵥ x =
      ((1 / 2 : ℝ) • ((-diagonal c + diagonal d * A) + (-diagonal c + diagonal d * A)ᵀ)).lambdaMax •
        x)
    (d' : ι → ℝ) :
    (VectorNorm.lpNorm ℝ 2).logNorm (-diagonal c + diagonal d * A) +
        (fun i => x i * (A *ᵥ x) i) ⬝ᵥ (d' - d) ≤
      (VectorNorm.lpNorm ℝ 2).logNorm (-diagonal c + diagonal d' * A) := by
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [dotProduct] at hx
  set M := -diagonal c + diagonal d * A
  have h1 := (logNorm_euclidean_le_iff (-diagonal c + diagonal d' * A) _).1 le_rfl x
  rw [hx, mul_one] at h1
  have h2 : x ⬝ᵥ (M *ᵥ x) = (VectorNorm.lpNorm ℝ 2).logNorm M := by
    have hT : x ⬝ᵥ (Mᵀ *ᵥ x) = x ⬝ᵥ (M *ᵥ x) := by
      rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    have hS := congrArg (x ⬝ᵥ ·) hev
    simp only [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, hT, hx,
      smul_eq_mul, mul_one] at hS
    rw [logNorm_euclidean_eq_lambdaMax, ← one_div, ← hS]
    ring
  have h3 : x ⬝ᵥ ((-diagonal c + diagonal d' * A) *ᵥ x) =
      x ⬝ᵥ (M *ᵥ x) + (fun i => x i * (A *ᵥ x) i) ⬝ᵥ (d' - d) := by
    simp only [M, add_mulVec, ← mulVec_mulVec, mulVec_diagonal, dotProduct, Pi.add_apply,
      Pi.sub_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- **Greedy vertex search**: moving each slope to the endpoint indicated by the sign of the
subgradient strictly increases the Euclidean log norm, unless no slope moves.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.13 (ii). -/
@[blueprint "ctds:ex:neural-worst-vertex:search"
  (title := "Greedy vertex search increases the log norm")
  (latexEnv := "lemma")
  (statement := /-- For a vertex $d$ and $g$ as in \cref{ctds:ex:neural-worst-vertex:subgradient},
    let $d^+_i =
    d_{\max}$ if $g_i > 0$, $d^+_i = d_{\min}$ if $g_i < 0$ and $d^+_i = d_i$ if $g_i = 0$.  If
    $d^+ \neq d$ then $\phi_A(d^+) > \phi_A(d)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.13 (ii). -/)
  (proof := /-- $g^\top (d^+ - d) > 0$ when $d^+ \neq d$; apply
    \cref{ctds:ex:neural-worst-vertex:subgradient}. -/)]
theorem logNorm_greedy_lt {c : ι → ℝ} {A : Matrix ι ι ℝ} {dmin dmax : ℝ} (hd : dmin < dmax)
    {d : ι → ℝ} (hdv : ∀ i, d i = dmin ∨ d i = dmax) {x : ι → ℝ} (hx : x ⬝ᵥ x = 1)
    (hev : ((1 / 2 : ℝ) • ((-diagonal c + diagonal d * A) + (-diagonal c + diagonal d * A)ᵀ)) *ᵥ x =
      ((1 / 2 : ℝ) • ((-diagonal c + diagonal d * A) + (-diagonal c + diagonal d * A)ᵀ)).lambdaMax •
        x)
    (hne : (fun i => if 0 < x i * (A *ᵥ x) i then dmax
      else if x i * (A *ᵥ x) i < 0 then dmin else d i) ≠ d) :
    (VectorNorm.lpNorm ℝ 2).logNorm (-diagonal c + diagonal d * A) <
      (VectorNorm.lpNorm ℝ 2).logNorm (-diagonal c + diagonal (fun i =>
        if 0 < x i * (A *ᵥ x) i then dmax
        else if x i * (A *ᵥ x) i < 0 then dmin else d i) * A) := by
  set e := fun i => if 0 < x i * (A *ᵥ x) i then dmax
    else if x i * (A *ᵥ x) i < 0 then dmin else d i
  have key := logNorm_diagonal_subgradient hx hev e
  suffices 0 < (fun i => x i * (A *ᵥ x) i) ⬝ᵥ (e - d) by linarith
  have hle : ∀ i, d i ≤ dmax ∧ dmin ≤ d i := fun i => by
    rcases hdv i with h | h <;> rw [h] <;> constructor <;> linarith
  have hterm : ∀ i, 0 ≤ x i * (A *ᵥ x) i * (e i - d i) := fun i => by
    simp only [e]
    split_ifs with h1 h2
    · exact mul_nonneg h1.le (by linarith [hle i])
    · exact mul_nonneg_of_nonpos_of_nonpos h2.le (by linarith [hle i])
    · simp
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  refine Finset.sum_pos' (fun i _ => hterm i) ⟨i, Finset.mem_univ _, ?_⟩
  simp only [Pi.sub_apply]
  change 0 < x i * (A *ᵥ x) i * (e i - d i)
  simp only [e] at hi ⊢
  split_ifs at hi ⊢ with h1 h2
  · have : d i = dmin := (hdv i).resolve_right (Ne.symm hi)
    rw [this]; exact mul_pos h1 (by linarith)
  · have : d i = dmax := (hdv i).resolve_left (Ne.symm hi)
    rw [this]; exact mul_pos_of_neg_of_neg h2 (by linarith)
  · exact absurd rfl hi

/-- Each vertex value `μ₂(-C + [d]A)` is a lower bound on the worst one-sided Lipschitz constant
over the class.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.13 (ii). -/
@[blueprint "ctds:ex:neural-worst-vertex:search:lower-bound"
  (title := "Vertex values are lower bounds on the worst case")
  (latexEnv := "lemma")
  (statement := /-- For $n \ge 1$ and every vertex $d$, $\phi_A(d) \le \sup_\Phi
    \operatorname{osL}_2(f_{\mathrm{FR}}(\cdot, u))$
    over the $(d_{\min}, d_{\max})$ slope-restricted activation functions.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.13 (ii). -/)
  (proof := /-- \cref{ctds:cor:neural-vertices:firing-rate}. -/)]
theorem logNorm_vertex_le_iSup [Nonempty ι] {c : ι → ℝ} {A : Matrix ι ι ℝ}
    {dmin dmax : ℝ} (hd : dmin < dmax) {d : ι → ℝ} (hdv : ∀ i, d i = dmin ∨ d i = dmax)
    (u : ι → ℝ) :
    (((VectorNorm.lpNorm ℝ 2).logNorm (-diagonal c + diagonal d * A) : ℝ) : EReal) ≤
      ⨆ (φ : ι → ℝ → ℝ) (_ : ∀ i, SlopeRestricted dmin dmax (φ i)),
        (VectorNorm.lpNorm ℝ 2).oneSidedLipschitz univ (firingRateField c A φ u) := by
  rw [iSup_oneSidedLipschitz_firingRateField hd.le (VectorNorm.lpNorm ℝ 2) u]
  exact le_iSup₂ (f := fun (d : ι → ℝ) (_ : ∀ i, d i = dmin ∨ d i = dmax) =>
    (((VectorNorm.lpNorm ℝ 2).logNorm (firingRateVertex c A d) : ℝ) : EReal)) d hdv

/-- A quadratic form of a diagonal matrix with entries at most `δ` is at most `δ ‖v‖²`. -/
@[blueprint "lem:neural-dotProduct-diagonal-mulVec-le"
  (title := "Quadratic form of a bounded diagonal matrix")
  (latexEnv := "lemma")
  (statement := /-- If $m_i \le \delta$ for every $i$, then
    $v^\top [m] v \le \delta\, v^\top v$ for every $v \in \mathbb{R}^n$. -/)
  (proof := /-- $v^\top [m] v = \sum_i m_i v_i^2$. -/)]
theorem dotProduct_diagonal_mulVec_le {m : ι → ℝ} {δ : ℝ} (hm : ∀ i, m i ≤ δ) (v : ι → ℝ) :
    v ⬝ᵥ (diagonal m *ᵥ v) ≤ δ * (v ⬝ᵥ v) := by
  simp only [mulVec_diagonal, dotProduct, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by nlinarith [hm i, mul_self_nonneg (v i)]

/-- If `δ ≥ -minᵢ Cᵢᵢ` or `d_min > 0`, the set `𝒦_δ` is nonempty.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.13 (iii). -/
@[blueprint "ctds:ex:neural-worst-vertex:nearest:nonempty"
  (title := "Matrices with a prescribed worst case exist")
  (latexEnv := "lemma")
  (statement := /-- If $\delta \ge -\min_i C_{ii}$ or $d_{\min} > 0$, the set $\mathcal{K}_\delta$
    (\cref{ctds:ex:neural-worst-vertex:nearest:set}) is nonempty.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.13 (iii). -/)
  (proof := /-- If $\delta \ge -\min_i C_{ii}$, $B = 0$ belongs to the set; if $d_{\min} > 0$, $B =
    -\beta I_n$ for large $\beta$ does. -/)]
theorem worstCaseSet_nonempty [Nonempty ι] {c : ι → ℝ} (hc : 0 ≤ c)
    {dmin dmax δ : ℝ}
    (hd : dmin < dmax) (hδ : -(⨅ i, c i) ≤ δ ∨ 0 < dmin) :
    (worstCaseSet c dmin dmax δ).Nonempty := by
  rcases hδ with hδ | hδ
  · refine ⟨0, fun d _ => (logNorm_euclidean_le_iff _ _).2 fun v => ?_⟩
    rw [Matrix.mul_zero, add_zero, diagonal_neg c]
    exact dotProduct_diagonal_mulVec_le (fun i => by
      have := ciInf_le (Finite.bddBelow_range c) i
      linarith) v
  · set β := max 0 (-δ) / dmin
    have hβ : 0 ≤ β := div_nonneg (le_max_left _ _) hδ.le
    refine ⟨-β • 1, fun d hdv => (logNorm_euclidean_le_iff _ _).2 fun v => ?_⟩
    have e : -diagonal c + diagonal d * (-β • (1 : Matrix ι ι ℝ)) =
        diagonal fun i => -c i - β * d i := by
      ext i j
      rcases eq_or_ne i j with rfl | hij <;> simp [*, diagonal_apply_ne]
      ring
    rw [e]
    refine dotProduct_diagonal_mulVec_le (fun i => ?_) v
    have hdi : dmin ≤ d i := by rcases hdv i with h | h <;> rw [h]; exact hd.le
    have h1 : β * dmin = max 0 (-δ) := div_mul_cancel₀ _ hδ.ne'
    have hci : 0 ≤ c i := hc i
    nlinarith [mul_le_mul_of_nonneg_left hdi hβ, le_max_right 0 (-δ)]

/-- The set `𝒦_δ` is closed.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.13 (iii). -/
@[blueprint "ctds:ex:neural-worst-vertex:nearest:closed"
  (title := "The matrices with a prescribed worst case form a closed set")
  (latexEnv := "lemma")
  (statement := /-- The set $\mathcal{K}_\delta$
    (\cref{ctds:ex:neural-worst-vertex:nearest:set}) is closed.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.13 (iii). -/)
  (proof := /-- The log norm is continuous. -/)]
theorem isClosed_worstCaseSet {c : ι → ℝ} {dmin dmax δ : ℝ} :
    IsClosed (worstCaseSet c dmin dmax δ) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact Set.subsingleton_of_subsingleton.isClosed
  have : worstCaseSet c dmin dmax δ = ⋂ (d : ι → ℝ) (_ : ∀ i, d i = dmin ∨ d i = dmax)
      (v : ι → ℝ), {B | v ⬝ᵥ ((-diagonal c + diagonal d * B) *ᵥ v) ≤ δ * (v ⬝ᵥ v)} := by
    ext B
    simp [worstCaseSet, Matrix.logNorm_euclidean_le_iff]
  rw [this]
  refine isClosed_iInter fun d => isClosed_iInter fun _ => isClosed_iInter fun v => ?_
  exact isClosed_le (by fun_prop) continuous_const

/-- The set `𝒦_δ` is convex.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.13 (iii). -/
@[blueprint "ctds:ex:neural-worst-vertex:nearest:convex"
  (title := "The matrices with a prescribed worst case form a convex set")
  (latexEnv := "lemma")
  (statement := /-- The set $\mathcal{K}_\delta$
    (\cref{ctds:ex:neural-worst-vertex:nearest:set}) is convex.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.13 (iii). -/)
  (proof := /-- For each vertex, $B \mapsto \mu_2(-C + [d] B)$ is convex; equivalently, one LMI in
    $B$ per vertex. -/)]
theorem convex_worstCaseSet {c : ι → ℝ} {dmin dmax δ : ℝ} :
    Convex ℝ (worstCaseSet c dmin dmax δ) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact Set.subsingleton_of_subsingleton.convex
  intro B₁ h₁ B₂ h₂ a b ha hb hab d hd
  rw [Matrix.logNorm_euclidean_le_iff]
  intro v
  have e : -diagonal c + diagonal d * (a • B₁ + b • B₂) =
      a • (-diagonal c + diagonal d * B₁) + b • (-diagonal c + diagonal d * B₂) := by
    obtain rfl : b = 1 - a := by linarith
    simp only [Matrix.mul_add, Matrix.mul_smul]
    module
  rw [e, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 := (Matrix.logNorm_euclidean_le_iff _ _).1 (h₁ d hd) v
  have h2 := (Matrix.logNorm_euclidean_le_iff _ _).1 (h₂ d hd) v
  have h3 : a * (δ * (v ⬝ᵥ v)) + b * (δ * (v ⬝ᵥ v)) = δ * (v ⬝ᵥ v) := by
    rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

open scoped RealInnerProductSpace in
/-- In a real inner product space, every point has a unique nearest point in a nonempty complete
convex set. -/
@[blueprint "lem:existsUnique-norm-sub-le-of-isComplete-convex"
  (title := "Unique nearest point in a complete convex set")
  (latexEnv := "lemma")
  (statement := /-- Let $K$ be a nonempty complete convex subset of a real inner product space.
    Every $u$ has a unique $v \in K$ with $\|u - v\| \le \|u - w\|$ for all $w \in K$. -/)
  (proof := /-- Existence is the projection theorem. If $v$ and $v'$ are both nearest, the
    variational inequalities $\langle u - v, v' - v\rangle \le 0$ and
    $\langle u - v', v - v'\rangle \le 0$ add up to $\|v' - v\|^2 \le 0$. -/)]
theorem existsUnique_norm_sub_le_of_isComplete_convex {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {K : Set F} (hne : K.Nonempty) (hcpl : IsComplete K)
    (hcvx : Convex ℝ K) (u : F) :
    ∃! v ∈ K, ∀ w ∈ K, ‖u - v‖ ≤ ‖u - w‖ := by
  have : Nonempty K := hne.to_subtype
  have hbdd : BddBelow (range fun w : K => ‖u - w‖) :=
    ⟨0, forall_mem_range.2 fun _ => norm_nonneg _⟩
  have hiff : ∀ v ∈ K, (∀ w ∈ K, ‖u - v‖ ≤ ‖u - w‖) ↔ ‖u - v‖ = ⨅ w : K, ‖u - w‖ :=
    fun v hv => ⟨fun h => le_antisymm (le_ciInf fun w => h w w.2) (ciInf_le hbdd ⟨v, hv⟩),
      fun h w hw => h ▸ ciInf_le hbdd ⟨w, hw⟩⟩
  obtain ⟨v, hv, hvmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hcpl hcvx u
  refine ⟨v, ⟨hv, (hiff v hv).2 hvmin⟩, fun v' ⟨hv', hv'min⟩ => ?_⟩
  have h1 := (norm_eq_iInf_iff_real_inner_le_zero hcvx hv).1 hvmin v' hv'
  have h2 := (norm_eq_iInf_iff_real_inner_le_zero hcvx hv').1 ((hiff v' hv').1 hv'min) v hv
  have h3 : ⟪v' - v, v' - v⟫ ≤ 0 := by
    have := add_nonpos h1 h2
    simp only [inner_sub_left, inner_sub_right, real_inner_comm] at this ⊢
    linarith
  rw [real_inner_self_eq_norm_sq] at h3
  have : ‖v' - v‖ = 0 := by nlinarith [norm_nonneg (v' - v)]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

/-- Each matrix has a unique nearest matrix in `𝒦_δ` in the Frobenius norm.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.13 (iii). -/
@[blueprint "ctds:ex:neural-worst-vertex:nearest:unique"
  (title := "Unique nearest matrix with a prescribed worst case")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:ex:neural-worst-vertex:nearest:nonempty}, each
    $A \in \mathbb{R}^{n \times n}$ has a unique nearest matrix in $\mathcal{K}_\delta$ with respect
    to
    the Frobenius norm.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.13 (iii). -/)
  (proof := /-- Projection onto a nonempty closed convex subset of a Euclidean space. -/)]
theorem existsUnique_nearest_worstCaseSet [Nonempty ι] {c : ι → ℝ} (hc : 0 ≤ c)
    {dmin dmax δ : ℝ}
    (hd : dmin < dmax) (hδ : -(⨅ i, c i) ≤ δ ∨ 0 < dmin) (A : Matrix ι ι ℝ) :
    ∃! B ∈ worstCaseSet c dmin dmax δ, ∀ B' ∈ worstCaseSet c dmin dmax δ,
      ∑ i, ∑ j, (A i j - B i j) ^ 2 ≤ ∑ i, ∑ j, (A i j - B' i j) ^ 2 := by
  set K := worstCaseSet c dmin dmax δ
  let f : Matrix ι ι ℝ → EuclideanSpace ℝ (ι × ι) := fun B => WithLp.toLp 2 fun p => B p.1 p.2
  let g : EuclideanSpace ℝ (ι × ι) → Matrix ι ι ℝ := fun x => Matrix.of fun i j => x.ofLp (i, j)
  have hgf : ∀ B, g (f B) = B := fun B => rfl
  have hfg : ∀ x, f (g x) = x := fun x => rfl
  have hg : Continuous g := by fun_prop
  have hnorm : ∀ B B', ‖f B - f B'‖ ^ 2 = ∑ i, ∑ j, (B i j - B' i j) ^ 2 := fun B B' => by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fintype.sum_prod_type]
    simp [f, Real.norm_eq_abs, sq_abs]
  have hle : ∀ B B' B'', ∑ i, ∑ j, (B i j - B' i j) ^ 2 ≤ ∑ i, ∑ j, (B i j - B'' i j) ^ 2 ↔
      ‖f B - f B'‖ ≤ ‖f B - f B''‖ := fun B B' B'' => by
    rw [← hnorm, ← hnorm, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  set K' := g ⁻¹' K
  have hK' : IsComplete K' :=
    ((isClosed_worstCaseSet (c := c) (dmin := dmin) (dmax := dmax) (δ := δ)).preimage
      hg).isComplete
  have hcvx : Convex ℝ K' := fun x hx y hy a b ha hb hab => by
    have e : g (a • x + b • y) = a • g x + b • g y := rfl
    simp only [K', mem_preimage, e]
    exact convex_worstCaseSet hx hy ha hb hab
  obtain ⟨B₀, hB₀⟩ := worstCaseSet_nonempty hc hd hδ
  obtain ⟨v, ⟨hv, hvmin⟩, huniq⟩ := existsUnique_norm_sub_le_of_isComplete_convex
    (K := K') ⟨f B₀, hB₀⟩ hK' hcvx (f A)
  refine ⟨g v, ⟨hv, fun B' hB' => (hle _ _ _).2 (hvmin _ hB')⟩, fun B ⟨hB, hBmin⟩ => ?_⟩
  have := huniq (f B) ⟨hB, fun w hw => by
    rw [← hfg w]; exact (hle _ _ _).1 (hBmin _ hw)⟩
  rw [← this, hgf]

/-! ### Interconnections of firing-rate networks -/

/-- **Subnetworks**: if the continuous-time slope firing-rate certificate holds for `A` with
`C = I`,
it holds for every principal submatrix `A_SS` with `P_SS`, `Λ_S` and the same rate.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.14 (i). -/
@[blueprint "ctds:ex:neural-interconnections:subnetworks:slope"
  (title := "Certificates of subnetworks, slope-restricted")
  (latexEnv := "lemma")
  (statement := /-- For $C = I_n$, if the certificate
    \cref{ctds:eq:neural-certificates:firing-rate-slope-ct} holds for
    $A$ with $P$, $\Lambda$ and $c$, then for every set of indices $S$ (a subnetwork) it holds for
    the
    principal submatrix $A_{SS}$ with $P_{SS}$, $\Lambda_S$ and $c$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.14 (i). -/)
  (proof := /-- Restrict the quadratic form of the certificate to vectors supported on $S$ in both
    blocks. -/)]
theorem isFiringRateSlopeCTCertificate_submatrix {A P : Matrix ι ι ℝ} {lam : ι → ℝ} {c : ℝ}
    (h : IsFiringRateSlopeCTCertificate 1 A P lam c) (S : Set ι) [DecidablePred (· ∈ S)] :
    IsFiringRateSlopeCTCertificate 1 (A.submatrix (Subtype.val : S → ι) Subtype.val)
      (P.submatrix Subtype.val Subtype.val) (fun i : S => lam i) c := by
  unfold IsFiringRateSlopeCTCertificate at *
  convert h.submatrix (Sum.map (Subtype.val : S → ι) Subtype.val) using 1
  ext (i | i) (j | j) <;> simp [mul_diagonal, diagonal_mul, diagonal_apply, Subtype.val_inj]

/-- **Subnetworks**: if the continuous-time Lipschitz firing-rate certificate holds for `A` with
`C = I`,
it holds for every principal submatrix `A_SS` with `P_SS`, `Λ_S` and the same rate.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.14 (i). -/
@[blueprint "ctds:ex:neural-interconnections:subnetworks:Lipschitz"
  (title := "Certificates of subnetworks, $1$-Lipschitz")
  (latexEnv := "lemma")
  (statement := /-- For $C = I_n$, if the certificate
    \cref{ctds:eq:neural-certificates:firing-rate-Lipschitz-ct} holds for
    $A$ with $P$, $\Lambda$ and $c$, then for every set of indices $S$ (a subnetwork) it holds for
    the
    principal submatrix $A_{SS}$ with $P_{SS}$, $\Lambda_S$ and $c$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.14 (i). -/)
  (proof := /-- Restrict the quadratic form of the certificate to vectors supported on $S$ in both
    blocks. -/)]
theorem isFiringRateLipschitzCTCertificate_submatrix {A P : Matrix ι ι ℝ} {lam : ι → ℝ} {c : ℝ}
    (h : IsFiringRateLipschitzCTCertificate 1 A P lam c) (S : Set ι) [DecidablePred (· ∈ S)] :
    IsFiringRateLipschitzCTCertificate 1 (A.submatrix (Subtype.val : S → ι) Subtype.val)
      (P.submatrix Subtype.val Subtype.val) (fun i : S => lam i) c := by
  unfold IsFiringRateLipschitzCTCertificate at *
  have hlam : ∀ i, 0 ≤ lam i := fun i => by
    simpa using (posSemidef_of_neg_fromBlocks_inr h).diag_nonneg (i := i)
  set B : Matrix {k // k ∉ S} S ℝ := A.submatrix Subtype.val Subtype.val
  have hE := posSemidef_fromBlocks_diag
    ((PosSemidef.diagonal (fun k : {k // k ∉ S} => hlam k)).conjTranspose_mul_mul_same B)
    (PosSemidef.zero (n := S))
  convert (h.submatrix (Sum.map (Subtype.val : S → ι) Subtype.val)).add hE using 1
  ext (i | i) (j | j)
  · simp only [diagonal_one', mul_one, one_mul, transpose_submatrix, diagonal_neg, Matrix.neg_apply,
      fromBlocks_apply₁₁, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, submatrix_apply,
      smul_eq_mul, Matrix.mul_apply, transpose_apply, diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, neg_add_rev, neg_sub,
      conjTranspose_eq_transpose_of_trivial, Sum.map_inl, B]
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ S)]
    ring
  all_goals simp [diagonal_apply, Subtype.val_inj]

/-- **Coupling**: if `A_SS - I` is not Hurwitz diagonally stable, the slope-restricted certificate
fails whatever the coupling blocks.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.14 (ii). -/
@[blueprint "ctds:ex:neural-interconnections:coupling"
  (title := "Coupling cannot repair a subnetwork")
  (latexEnv := "lemma")
  (statement := /-- If $A_{SS} - I$ is not Hurwitz diagonally stable for some set of indices $S$,
    the certificate
    \cref{ctds:eq:neural-certificates:firing-rate-slope-ct} with $C = I_n$ holds for no $P \succ 0$,
    diagonal $\Lambda \succ 0$ and $c > 0$, whatever the blocks of $A$ outside $S \times S$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.14 (ii). -/)
  (proof := /-- \cref{ctds:ex:neural-interconnections:subnetworks:slope} and
    \cref{ctds:ex:neural-Hurwitz-diagonal:necessity:hds}. -/)]
theorem not_isFiringRateSlopeCTCertificate_of_submatrix {A : Matrix ι ι ℝ} (S : Set ι)
    [DecidablePred (· ∈ S)]
    (hS : ¬ (A.submatrix (Subtype.val : S → ι) Subtype.val - 1).IsHurwitzDiagonallyStable)
    {P : Matrix ι ι ℝ} (hP : P.PosDef) {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) {c : ℝ}
    (hc : 0 < c) :
    ¬ IsFiringRateSlopeCTCertificate 1 A P lam c := by
  exact fun h => hS (isHurwitzDiagonallyStable_of_isFiringRateSlopeCTCertificate
    (hP.submatrix Subtype.val_injective) (fun i => hlam i) hc
    (isFiringRateSlopeCTCertificate_submatrix h S))

end Neural
