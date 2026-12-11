/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Contraction.Norms.LogNorm
public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.Algebra.Algebra.StrictPositivity
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Architect

/-!
# `Contraction.Norms.WeightedNorm` — weighted norms

A weighted norm is a norm like any other (`VectorNorm`, `Defs.lean`), so every result proved for an
arbitrary norm (regular pairings, the curve norm derivative, the logarithmic norm and Lumer's
property) applies to it unchanged.  This file has:

* the named weighted norms of `ℝⁿ`: `weightedEuclidean hP` (`√(xᵀ P x)`, `P ≻ 0`), `weightedL1 hη`
  (`∑ᵢ ηᵢ |xᵢ|`) and `weightedLinfty hη` (`maxᵢ |xᵢ| / ηᵢ`), `η > 0`;
* the isometries between the spaces carrying related norms;
* the relations between weights, as equalities of norms (`weightedEuclidean_eq_weighted_sqrt`,
  `weighted_lpNorm_two_eq_weightedEuclidean`, `weightedEuclidean_one`, …);
* monotonic norms: monotonic iff absolute (`isMonotone_iff_absolute`), and the diagonally weighted
  ℓᵖ norms and the diagonally weighted Euclidean norms are monotonic
  (`isMonotone_weighted_lpNorm_diagonal`, `isMonotone_weightedEuclidean_diagonal`);
* the comparison `‖v‖∞ ≤ ‖v‖₂ ≤ ‖v‖₁ ≤ √n ‖v‖₂ ≤ n ‖v‖∞` of the ℓᵖ norms, and Hölder's inequality
  `|xᵀ y| ≤ ‖x‖_p ‖y‖_q` with its equality case (`abs_dotProduct_le_lpNorm_mul`,
  `exists_dotProduct_eq_lpNorm`);
* the transfer theorems `opNorm_weighted`, `logNorm_weighted`, `oneSidedLipschitz_weighted`:
  `‖A‖_R = ‖R A R⁻¹‖`, `μ_R(A) = μ(R A R⁻¹)` and the same for one-sided Lipschitz constants;
* the ℓ∞ log norm as the log norm on `n → ℝ` (`logNorm_lpNorm_top`), and the inner product
  `xᵀ P y` of `ℝⁿ` carrying `weightedEuclidean hP`;
* the operator-weighted Euclidean norm `weightedInner hP` (`√⟪P z, z⟫`, `P` strictly positive) of
  a real inner product space, its inner product `⟪P z, w⟫`, the Loewner sandwich
  (`sqrt_mul_weightedInner_le_of_smul_le`, `weightedInner_le_sqrt_mul_of_le_smul`), the
  existence of a sandwich between strictly positive operators in finite dimension
  (`IsStrictlyPositive.exists_pos_smul_le`, `IsStrictlyPositive.exists_le_smul`) and its log
  norm as an LMI (`logNorm_weightedInner_le_iff_lmi`: `μ_P(S) ≤ b ↔ S† P + P S ⪯ 2 b P`).

References: F. Bullo, *Contraction Theory for Dynamical Systems* (ed. 1.0, 2022), Section 2.3 and
Lemma 2.11.
-/

@[expose] public section

open scoped LogNorm

/-! ### The weighted norms of `ℝⁿ`, as data -/

namespace VectorNorm

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The inner product `⟪x, y⟫ = xᵀ P y` on `ℝⁿ`, for `P ≻ 0`: its norm is the weighted Euclidean
norm. -/
@[reducible] noncomputable def weightedEuclideanCore {P : Matrix n n ℝ} (hP : P.PosDef) :
    InnerProductSpace.Core ℝ (n → ℝ) where
  inner x y := x ⬝ᵥ (P *ᵥ y)
  conj_inner_symm x y := by
    have hT : Pᵀ = P := by simpa [conjTranspose_eq_transpose_of_trivial] using hP.isHermitian.eq
    rw [conj_trivial, dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]
  re_inner_nonneg x := by
    simpa using hP.posSemidef.dotProduct_mulVec_nonneg x
  add_left x y z := add_dotProduct _ _ _
  smul_left x y r := by
    simp only [conj_trivial]
    exact smul_dotProduct _ _ _
  definite x hx := by
    by_contra h
    have := hP.dotProduct_mulVec_pos h
    simp only [star_trivial] at this
    exact this.ne' hx

/-- **The weighted Euclidean norm** `x ↦ √(xᵀ P x)`, for `P ≻ 0`. -/
@[blueprint "def:vectorNorm-weightedEuclidean"
  (title := "Weighted Euclidean norm")
  (statement := /-- For $P \succ 0$, the norm $x \mapsto \sqrt{x^\top P x}$ on $\mathbb{R}^n$. -/)]
noncomputable def weightedEuclidean {P : Matrix n n ℝ} (hP : P.PosDef) : VectorNorm ℝ (n → ℝ) where
  toFun x := √(x ⬝ᵥ (P *ᵥ x))
  map_zero' := by simp
  -- the triangle inequality of the norm of the inner product `xᵀ P y`
  add_le' x y := by
    let G := @InnerProductSpace.Core.toNormedAddCommGroup ℝ _ _ _ _ (weightedEuclideanCore hP)
    exact @norm_add_le _ G.toSeminormedAddCommGroup.toSeminormedAddGroup x y
  neg' x := by simp [mulVec_neg]
  smul' a x := by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      Real.sqrt_mul (mul_self_nonneg a), Real.sqrt_mul_self_eq_abs, Real.norm_eq_abs]
  eq_zero_of_map_eq_zero' x h := by
    by_contra hx
    have := hP.dotProduct_mulVec_pos hx
    simp only [star_trivial] at this
    exact (Real.sqrt_pos.2 this).ne' h

omit [DecidableEq n] in
@[simp] lemma weightedEuclidean_apply {P : Matrix n n ℝ} (hP : P.PosDef) (x : n → ℝ) :
    weightedEuclidean hP x = √(x ⬝ᵥ (P *ᵥ x)) := rfl

omit [DecidableEq n] in
lemma weightedEuclidean_sq {P : Matrix n n ℝ} (hP : P.PosDef) (x : n → ℝ) :
    weightedEuclidean hP x ^ 2 = x ⬝ᵥ (P *ᵥ x) := by
  rw [weightedEuclidean_apply, Real.sq_sqrt]
  simpa using hP.posSemidef.dotProduct_mulVec_nonneg x

omit [DecidableEq n] in
/-- A bound `aᵀPa ≤ ρ² bᵀPb` with `ρ ≥ 0` on the squared weighted Euclidean norms is the bound
`‖a‖_{2,P^{1/2}} ≤ ρ ‖b‖_{2,P^{1/2}}` on the norms. -/
@[blueprint "lem:vectorNorm-weightedEuclidean-le-of-sq-le"
  (title := "Weighted Euclidean bound from the squared bound")
  (latexEnv := "lemma")
  (statement := /-- Let $P \succ 0$, $\rho \ge 0$ and $a, b \in \mathbb{R}^n$.  If
    $a^\top P a \le \rho^2\, b^\top P b$, then
    $\|a\|_{2,P^{1/2}} \le \rho \|b\|_{2,P^{1/2}}$
    (\cref{def:vectorNorm-weightedEuclidean}). -/)
  (proof := /-- Take square roots: $\sqrt{a^\top P a} \le \sqrt{\rho^2\, b^\top P b}
    = \rho \sqrt{b^\top P b}$, since $\rho \ge 0$. -/)]
theorem weightedEuclidean_le_of_sq_le {P : Matrix n n ℝ} (hP : P.PosDef)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {a b : n → ℝ}
    (h : a ⬝ᵥ (P *ᵥ a) ≤ ρ ^ 2 * (b ⬝ᵥ (P *ᵥ b))) :
    weightedEuclidean hP a ≤ ρ * weightedEuclidean hP b :=
  calc weightedEuclidean hP a
      = Real.sqrt (a ⬝ᵥ (P *ᵥ a)) := weightedEuclidean_apply hP a
    _ ≤ Real.sqrt (ρ ^ 2 * (b ⬝ᵥ (P *ᵥ b))) := Real.sqrt_le_sqrt h
    _ = ρ * weightedEuclidean hP b := by
        rw [Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ, weightedEuclidean_apply]

/-- **The diagonally weighted Euclidean norm**: for `diagonal η ≻ 0`, that is `η > 0`, the
weighted Euclidean norm of `diagonal η` is `x ↦ √(∑ᵢ ηᵢ xᵢ²)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.2.1. -/
@[blueprint "ctds:sec:norms:weightedEuclidean-diagonal"
  (title := "Diagonally weighted $\\ell_2$ norm")
  (statement := /-- For $\eta \in \mathbb{R}^n$ with the diagonal matrix $[\eta]$ positive
    definite (that is, $\eta_i > 0$ for each $i$), the weighted Euclidean norm
    (\cref{def:vectorNorm-weightedEuclidean}) of $[\eta]$, which is the $\ell_2$ norm weighted by
    $[\eta]^{1/2}$ (\cref{thm:vectorNorm-weightedEuclidean-eq-weighted-sqrt}), is
    $\|x\|_{2,[\eta]^{1/2}} = \bigl(\sum_{i=1}^n \eta_i x_i^2\bigr)^{1/2}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.2.1. -/)
  (proof := /-- $x^\top [\eta] x = \sum_i x_i \eta_i x_i = \sum_i \eta_i x_i^2$. -/)]
theorem weightedEuclidean_diagonal_apply {η : n → ℝ} (hη : (diagonal η).PosDef) (x : n → ℝ) :
    weightedEuclidean hη x = √(∑ i, η i * x i ^ 2) := by
  simp only [weightedEuclidean_apply, mulVec_diagonal, dotProduct]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The diagonally weighted ℓ¹ norm** `x ↦ ∑ᵢ ηᵢ |xᵢ|`, for `η > 0`. -/
@[blueprint "def:vectorNorm-weightedL1"
  (title := "Diagonally weighted $\\ell_1$ norm")
  (statement := /-- For $\eta \in \mathbb{R}^n_{>0}$, the norm
    $x \mapsto \sum_i \eta_i |x_i|$ on $\mathbb{R}^n$. -/)]
noncomputable def weightedL1 {η : n → ℝ} (hη : ∀ i, 0 < η i) : VectorNorm ℝ (n → ℝ) :=
  (lpNorm ℝ 1).weighted (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => (hη i).ne'.isUnit))

@[simp] lemma weightedL1_apply {η : n → ℝ} (hη : ∀ i, 0 < η i) (x : n → ℝ) :
    weightedL1 hη x = ∑ i, η i * |x i| := by
  rw [weightedL1, weighted_apply, lpNorm_one_apply]
  simp [mulVec_diagonal, abs_of_pos (hη _)]

/-- **The diagonally weighted ℓ∞ norm** `x ↦ maxᵢ |xᵢ| / ηᵢ`, for `η > 0`. -/
@[blueprint "def:vectorNorm-weightedLinfty"
  (title := "Diagonally weighted $\\ell_\\infty$ norm")
  (statement := /-- For $\eta \in \mathbb{R}^n_{>0}$, the norm
    $x \mapsto \max_i |x_i| / \eta_i$ on $\mathbb{R}^n$. -/)]
noncomputable def weightedLinfty {η : n → ℝ} (hη : ∀ i, 0 < η i) : VectorNorm ℝ (n → ℝ) :=
  (lpNorm ℝ ⊤).weighted
    (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => (inv_pos.2 (hη i)).ne'.isUnit) :
      IsUnit (diagonal fun i => (η i)⁻¹))

@[simp] lemma weightedLinfty_apply {η : n → ℝ} (hη : ∀ i, 0 < η i) (x : n → ℝ) :
    weightedLinfty hη x = ⨆ i, |x i| / η i := by
  rw [weightedLinfty, weighted_apply, lpNorm_top_apply]
  simp [mulVec_diagonal, abs_of_pos (hη _), div_eq_inv_mul]

end VectorNorm

/-! ### Changes of coordinates that preserve the norm -/

namespace WithVectorNorm

open VectorNorm

variable {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- **A linear isomorphism `f : V → W`, from `V` carrying `N.comap f` onto `W` carrying `N`**: it
preserves the norm. -/
@[blueprint "def:withVectorNorm-comapLinearIsometryEquiv"
  (title := "A change of coordinates as an isometry")
  (statement := /-- For a norm $N$ on $W$ (\cref{def:vectorNorm}) and a linear isomorphism
    $f : V \to W$, the map $x \mapsto f x$ is a linear isometric isomorphism from $V$ carrying
    $x \mapsto N(f x)$ (\cref{def:vectorNorm-comap}) onto $W$ carrying $N$
    (\cref{def:withVectorNorm}). -/)]
def comapLinearIsometryEquiv {W : Type*} [AddCommGroup W] [Module 𝕜 W] (N : VectorNorm 𝕜 W)
    (f : V ≃ₗ[𝕜] W) : WithVectorNorm (N.comap f.toLinearMap f.injective) ≃ₗᵢ[𝕜] WithVectorNorm N :=
  { ((equiv (N.comap f.toLinearMap f.injective)).symm.trans f).trans (equiv N) with
    norm_map' := fun _ => rfl }

@[simp] lemma comapLinearIsometryEquiv_apply {W : Type*} [AddCommGroup W] [Module 𝕜 W]
    (N : VectorNorm 𝕜 W) (f : V ≃ₗ[𝕜] W) (x : WithVectorNorm (N.comap f.toLinearMap f.injective)) :
    comapLinearIsometryEquiv N f x = of N (f x.vec) := rfl

/-- **The space carrying an induced norm is isometric to the normed space it is read from.** -/
@[blueprint "def:withVectorNorm-inducedLinearIsometryEquiv"
  (title := "An induced norm as an isometry")
  (statement := /-- For a normed space $F$ and a linear isomorphism $f : V \to F$, the map
    $x \mapsto f x$ is a linear isometric isomorphism from $V$ carrying $x \mapsto \|f x\|$
    (\cref{def:vectorNorm-induced}, \cref{def:withVectorNorm}) onto $F$. -/)]
noncomputable def inducedLinearIsometryEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : V ≃ₗ[𝕜] F) : WithVectorNorm (induced f) ≃ₗᵢ[𝕜] F :=
  { (equiv (induced f)).symm.trans f with norm_map' := fun _ => rfl }

@[simp] lemma inducedLinearIsometryEquiv_apply {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] (f : V ≃ₗ[𝕜] F) (x : WithVectorNorm (induced f)) :
    inducedLinearIsometryEquiv f x = f x.vec := rfl

variable {n : Type*} [Fintype n]

variable (𝕜) in
/-- **`𝕜ⁿ` carrying the ℓᵖ norm is isometric to Mathlib's ℓᵖ space** `WithLp p (n → 𝕜)`. -/
@[blueprint "def:withVectorNorm-lpNormLinearIsometryEquiv"
  (title := "The two $\\ell_p$ spaces")
  (statement := /-- For $p \in [1, \infty]$, the identity of $\mathbb{K}^n$ is a linear isometric
    isomorphism from $\mathbb{K}^n$ carrying the $\ell_p$ norm (\cref{def:vectorNorm-lpNorm}),
    which is induced (\cref{def:vectorNorm-induced}) by the $\ell_p$ space, onto that space. -/)]
noncomputable def lpNormLinearIsometryEquiv (p : ENNReal) [Fact (1 ≤ p)] :
    WithVectorNorm (lpNorm 𝕜 p : VectorNorm 𝕜 (n → 𝕜)) ≃ₗᵢ[𝕜] WithLp p (n → 𝕜) :=
  inducedLinearIsometryEquiv (WithLp.linearEquiv p 𝕜 (n → 𝕜)).symm

@[simp] lemma lpNormLinearIsometryEquiv_apply (p : ENNReal) [Fact (1 ≤ p)]
    (x : WithVectorNorm (lpNorm 𝕜 p : VectorNorm 𝕜 (n → 𝕜))) :
    lpNormLinearIsometryEquiv 𝕜 p x = WithLp.toLp p x.vec := rfl

end WithVectorNorm

/-! ### Relations between weights, as equalities of norms -/

namespace VectorNorm

open Matrix

section Algebra

variable {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- **Pullbacks compose**: pulling `N` back along `f`, then along `g`, is pulling it back along
`f ∘ g`. -/
@[blueprint "lem:vectorNorm-comap-comap"
  (title := "Pullbacks compose")
  (latexEnv := "lemma")
  (statement := /-- For a norm $N$ on $W$ (\cref{def:vectorNorm}) and injective linear maps
    $g : U \to V$, $f : V \to W$, pulling $N$ back (\cref{def:vectorNorm-comap}) along $f$ and
    then along $g$ is pulling it back along $f \circ g$. -/)
  (proof := /-- Both sides are $x \mapsto N(f(g x))$. -/)]
lemma comap_comap {U W : Type*} [AddCommGroup U] [Module 𝕜 U] [AddCommGroup W] [Module 𝕜 W]
    (N : VectorNorm 𝕜 W) {f : V →ₗ[𝕜] W} (hf : Function.Injective f) {g : U →ₗ[𝕜] V}
    (hg : Function.Injective g) : (N.comap f hf).comap g hg = N.comap (f ∘ₗ g) (hf.comp hg) := by
  ext; rfl

/-- **Pulling back along the identity changes nothing.** -/
@[blueprint "lem:vectorNorm-comap-id"
  (title := "Pullback along the identity")
  (latexEnv := "lemma")
  (statement := /-- A norm $N$ on $V$ (\cref{def:vectorNorm}) pulled back
    (\cref{def:vectorNorm-comap}) along the identity of $V$ is $N$. -/)
  (proof := /-- Both sides are $x \mapsto N(x)$. -/)]
lemma comap_id (N : VectorNorm 𝕜 V) : N.comap LinearMap.id Function.injective_id = N := by
  ext; rfl

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The identity matrix as a weight changes nothing.** -/
@[blueprint "lem:vectorNorm-weighted-one"
  (title := "The identity matrix as a weight")
  (latexEnv := "lemma")
  (statement := /-- A norm $N$ on $\mathbb{K}^n$ weighted (\cref{def:vectorNorm-weighted}) by
    $I_n$ is $N$. -/)
  (proof := /-- $N(I_n x) = N(x)$ for every $x$. -/)]
lemma weighted_one (N : VectorNorm 𝕜 (n → 𝕜)) :
    N.weighted (isUnit_one : IsUnit (1 : Matrix n n 𝕜)) = N := by
  ext; simp

/-- **Matrix weights compose**: weighting `N` by `R`, then by `S`, is weighting `N` by `R S`. -/
@[blueprint "lem:vectorNorm-weighted-weighted"
  (title := "Matrix weights compose")
  (latexEnv := "lemma")
  (statement := /-- For a norm $N$ on $\mathbb{K}^n$ and invertible $R, S \in
    \mathbb{K}^{n \times n}$, weighting $N$ by $R$ (\cref{def:vectorNorm-weighted}) and then by
    $S$ is weighting $N$ by $R S$: $N(R(S x)) = N((R S) x)$. -/)
  (proof := /-- $R(S x) = (R S) x$ for every $x$. -/)]
lemma weighted_weighted (N : VectorNorm 𝕜 (n → 𝕜)) {R S : Matrix n n 𝕜} (hR : IsUnit R)
    (hS : IsUnit S) : (N.weighted hR).weighted hS = N.weighted (hR.mul hS) := by
  ext; simp [mulVec_mulVec]

end Algebra

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped MatrixOrder in
/-- **The weighted Euclidean norm is the Euclidean norm weighted by `P^½`**:
`√(xᵀ P x) = ‖P^½ x‖₂` for `P ≻ 0`. -/
@[blueprint "thm:vectorNorm-weightedEuclidean-eq-weighted-sqrt"
  (title := "Weighted Euclidean norm as a weighted $\\ell_2$ norm")
  (statement := /-- For $P \succ 0$, the weighted Euclidean norm
    (\cref{def:vectorNorm-weightedEuclidean}) is the $\ell_2$ norm weighted
    (\cref{def:vectorNorm-weighted}) by the square root $P^{1/2}$, which is invertible:
    $\sqrt{x^\top P x} = \|P^{1/2} x\|_2$. -/)
  (proof := /-- $P^{1/2}$ is symmetric with $P^{1/2} P^{1/2} = P$, and invertible because $P$ is.
    So $\|P^{1/2} x\|_2^2 = x^\top (P^{1/2})^\top P^{1/2} x = x^\top P x$, and both norms are
    nonnegative. -/)]
theorem weightedEuclidean_eq_weighted_sqrt {P : Matrix n n ℝ} (hP : P.PosDef) :
    weightedEuclidean hP =
      (lpNorm ℝ 2).weighted ((CFC.isUnit_sqrt_iff P hP.posSemidef.nonneg).2 hP.isUnit) := by
  ext x
  rw [weightedEuclidean_apply, weighted_apply, lpNorm_two_apply]
  nth_rw 1 [← CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg,
    ← (CFC.sqrt_nonneg P).isSelfAdjoint.isHermitian.eq]
  rw [conjTranspose_eq_transpose_of_trivial, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp [dotProduct, sq]

/-- **The Euclidean norm weighted by `R` is the weighted Euclidean norm of `Rᴴ R`**:
`‖R x‖₂ = √(xᵀ Rᴴ R x)` for an invertible `R`. -/
@[blueprint "thm:vectorNorm-weighted-lpNorm-two-eq-weightedEuclidean"
  (title := "Weighted $\\ell_2$ norm as a weighted Euclidean norm")
  (statement := /-- For an invertible $R \in \mathbb{R}^{n \times n}$, the matrix $R^\top R$ is
    positive definite, and the $\ell_2$ norm weighted by $R$ (\cref{def:vectorNorm-weighted}) is
    the weighted Euclidean norm (\cref{def:vectorNorm-weightedEuclidean}) of $R^\top R$:
    $\|R x\|_2 = \sqrt{x^\top R^\top R x}$. -/)
  (proof := /-- $\|R x\|_2^2 = (R x)^\top (R x) = x^\top R^\top R x$, and both norms are
    nonnegative. -/)]
theorem weighted_lpNorm_two_eq_weightedEuclidean {R : Matrix n n ℝ} (hR : IsUnit R) :
    (lpNorm ℝ 2).weighted hR =
      weightedEuclidean (PosDef.conjTranspose_mul_self R (mulVec_injective_iff_isUnit.2 hR)) := by
  ext x
  rw [weighted_apply, lpNorm_two_apply, weightedEuclidean_apply,
    conjTranspose_eq_transpose_of_trivial, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp [dotProduct, sq]

/-- **The weighted Euclidean norm of the identity matrix is the Euclidean norm.** -/
@[blueprint "lem:vectorNorm-weightedEuclidean-one"
  (title := "Weighted Euclidean norm of the identity")
  (latexEnv := "lemma")
  (statement := /-- The weighted Euclidean norm (\cref{def:vectorNorm-weightedEuclidean}) of
    $P = I_n$ is the $\ell_2$ norm (\cref{def:vectorNorm-lpNorm}):
    $\sqrt{x^\top x} = \|x\|_2$. -/)
  (proof := /-- $x^\top I_n x = \sum_i x_i^2 = \|x\|_2^2$. -/)]
lemma weightedEuclidean_one :
    weightedEuclidean (PosDef.one : (1 : Matrix n n ℝ).PosDef) = lpNorm ℝ 2 := by
  ext x
  simp [EuclideanSpace.norm_eq, dotProduct, sq]

/-- The weights `ηᵢ = wᵢ^{1/2} / vᵢ^{1/2}` of positive `v`, `w` form an invertible diagonal. -/
@[blueprint "lem:isUnit-diagonal-sqrt-div"
  (title := "Square-root ratio weights are invertible")
  (latexEnv := "lemma")
  (statement := /-- For $v, w \in \mathbb{R}^n_{>0}$, the diagonal matrix
    $[w \oslash v]^{1/2}$ with entries $w_i^{1/2} / v_i^{1/2}$ is invertible. -/)
  (proof := /-- Its diagonal entries are positive. -/)]
lemma isUnit_diagonal_sqrt_div {v w : n → ℝ} (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) :
    IsUnit (diagonal fun i => w i ^ ((2 : ENNReal)⁻¹).toReal / v i ^ ((2 : ENNReal)⁻¹).toReal) :=
  isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => (by
    have := hv i; have := hw i; positivity : (0 : ℝ) < _).ne'.isUnit)

/-- The weighted Euclidean norm of `[w ⊘ v]` is the ℓ² norm weighted by `[w ⊘ v]^½`. -/
@[blueprint "lem:weightedEuclidean-diagonal-eq-weighted-lpNorm-two"
  (title := "Diagonal weighted Euclidean norm as a weighted $\\ell_2$ norm")
  (latexEnv := "lemma")
  (statement := /-- For $v, w \in \mathbb{R}^n_{>0}$, the weighted Euclidean norm
    (\cref{def:vectorNorm-weightedEuclidean}) of $P = [w \oslash v]$ is the $\ell_2$ norm
    weighted (\cref{def:vectorNorm-weighted}) by $[w \oslash v]^{1/2}$
    (\cref{lem:isUnit-diagonal-sqrt-div}):
    $\sqrt{x^\top [w \oslash v] x} = \|[w \oslash v]^{1/2} x\|_2$. -/)
  (proof := /-- Both sides are the square root of $\sum_i (w_i / v_i) x_i^2$. -/)]
lemma weightedEuclidean_diagonal_eq_weighted_lpNorm_two {v w : n → ℝ}
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) (hP : (diagonal fun i => w i / v i).PosDef)
    (hη : IsUnit (diagonal fun i => w i ^ ((2 : ENNReal)⁻¹).toReal /
      v i ^ ((2 : ENNReal)⁻¹).toReal)) :
    weightedEuclidean hP = (lpNorm ℝ 2).weighted hη := by
  ext x
  rw [VectorNorm.weightedEuclidean_diagonal_apply, VectorNorm.weighted_apply,
    VectorNorm.lpNorm_apply, EuclideanSpace.norm_eq]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  have hsq {a : ℝ} (ha : 0 ≤ a) : (a ^ ((2 : ENNReal)⁻¹).toReal) ^ 2 = a := by
    simpa using Real.rpow_inv_natCast_pow ha (two_ne_zero (α := ℕ))
  simp only [mulVec_diagonal, Real.norm_eq_abs, sq_abs, mul_pow, div_pow, hsq (hw i).le,
    hsq (hv i).le]

/-- **The diagonally weighted ℓ¹ norm with unit weights is the ℓ¹ norm.** -/
@[blueprint "lem:vectorNorm-weightedL1-one"
  (title := "Weighted $\\ell_1$ norm with unit weights")
  (latexEnv := "lemma")
  (statement := /-- The diagonally weighted $\ell_1$ norm (\cref{def:vectorNorm-weightedL1}) with
    $\eta = \mathbb{1}_n$ is the $\ell_1$ norm (\cref{def:vectorNorm-lpNorm}):
    $\sum_i |x_i| = \|x\|_1$. -/)
  (proof := /-- $\sum_i 1 \cdot |x_i| = \sum_i |x_i|$. -/)]
lemma weightedL1_one :
    weightedL1 (fun _ => one_pos : ∀ _ : n, (0 : ℝ) < 1) = lpNorm ℝ 1 := by
  ext x
  simp [PiLp.norm_eq_of_L1]

/-- The diagonally weighted ℓ¹ norm is the ℓ¹ norm weighted by `diagonal η`. -/
lemma weightedL1_eq_weighted {η : n → ℝ} (hη : ∀ i, 0 < η i) :
    weightedL1 hη =
      (lpNorm ℝ 1).weighted (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => (hη i).ne'.isUnit)) :=
  rfl

/-- The diagonally weighted ℓ∞ norm is the ℓ∞ norm weighted by `diagonal η⁻¹`. -/
lemma weightedLinfty_eq_weighted {η : n → ℝ} (hη : ∀ i, 0 < η i) :
    weightedLinfty hη =
      (lpNorm ℝ ⊤).weighted
        (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => (inv_pos.2 (hη i)).ne'.isUnit) :
          IsUnit (diagonal fun i => (η i)⁻¹)) :=
  rfl

/-! ### Monotonic norms -/

section Monotone

variable {𝕜 : Type*} [RCLike 𝕜]

omit [Fintype n] [DecidableEq n] in
/-- **Monotonic and absolute norms**: a norm on `𝕜ⁿ` is monotonic iff it is absolute, that is, iff
any two vectors whose entries have the same moduli have the same norm.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.2.2. -/
@[blueprint "ctds:fact:weighted-norm:absolute"
  (title := "Monotonic and absolute norms")
  (statement := /-- A norm $N$ on $\mathbb{K}^n$ (\cref{def:vectorNorm}) is monotonic
    (\cref{ctds:fact:weighted-norm:monotonic}) if and only if it is \emph{absolute}: for all
    $v, w \in \mathbb{K}^n$, $|v_i| = |w_i|$ for each $i \in \{1, \dots, n\}$ implies
    $N(v) = N(w)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.2.2. -/)
  (proof := /-- Monotonic implies absolute: if $|v_i| = |w_i|$ for each $i$, monotonicity applied
    in both directions gives $N(v) \le N(w)$ and $N(w) \le N(v)$.

    Absolute implies monotonic.  First, scaling one entry by $\alpha \in [0, 1]$ does not increase
    the norm: let $F_j$ be the diagonal matrix with $j$th diagonal entry $-1$ and the others $1$;
    then $F_j x$ has the same moduli as $x$, so $N(F_j x) = N(x)$, and the vector equal to $x$
    except for the entry $\alpha x_j$ is $\frac{1 + \alpha}{2} x + \frac{1 - \alpha}{2} F_j x$,
    whose norm is at most $\frac{1 + \alpha}{2} N(x) + \frac{1 - \alpha}{2} N(F_j x) = N(x)$.
    Now let $|v_i| \le |w_i|$ for each $i$, and set $\alpha_i = |v_i| / |w_i| \in [0, 1]$ if
    $w_i \neq 0$ and $\alpha_i = 0$ otherwise, so that $|v_i| = \alpha_i |w_i|$.  By absoluteness
    $N(v) = N(\alpha_1 w_1, \dots, \alpha_n w_n)$, and scaling the entries of $w$ one at a time
    gives $N(\alpha_1 w_1, \dots, \alpha_n w_n) \le N(w)$. -/)]
theorem isMonotone_iff_absolute [Finite n] (N : VectorNorm 𝕜 (n → 𝕜)) :
    N.IsMonotone ↔ ∀ v w : n → 𝕜, (∀ i, ‖v i‖ = ‖w i‖) → N v = N w := by
  classical
  refine ⟨fun hN v w hvw => (hN v w fun i => (hvw i).le).antisymm (hN w v fun i => (hvw i).ge),
    fun hN v w hvw => ?_⟩
  -- scaling the entry `j` of `x` by `α ∈ [0, 1]` does not increase the norm: the result is a
  -- convex combination of `x` and of `x` with the entry `j` negated, which has the norm of `x`
  have hscale (x : n → 𝕜) (j : n) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
      N (Function.update x j (α * x j)) ≤ N x := by
    have hflip : N (Function.update x j (-x j)) = N x := hN _ _ fun i => by
      rcases eq_or_ne i j with rfl | hij <;> simp [*]
    have hcomb : Function.update x j (α * x j) =
        (((1 + α) / 2 : ℝ) : 𝕜) • x + (((1 - α) / 2 : ℝ) : 𝕜) • Function.update x j (-x j) := by
      ext i
      rcases eq_or_ne i j with rfl | hij
      · simp only [Function.update_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        ring
      · simp only [Function.update_of_ne hij, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        ring
    calc N (Function.update x j (α * x j))
        ≤ (1 + α) / 2 * N x + (1 - α) / 2 * N (Function.update x j (-x j)) := by
          rw [hcomb]
          refine (map_add_le_add N _ _).trans_eq ?_
          rw [map_smul_eq_mul, map_smul_eq_mul, RCLike.norm_of_nonneg (by linarith),
            RCLike.norm_of_nonneg (by linarith)]
      _ = N x := by rw [hflip]; ring
  -- with `αᵢ = |vᵢ| / |wᵢ| ∈ [0, 1]` (`0` if `wᵢ = 0`), `u s` is `w` with each entry `i ∈ s`
  -- scaled by `αᵢ`; `v` has the moduli of `u univ = (α₁ w₁, …, αₙ wₙ)`
  cases nonempty_fintype n
  let α i := ‖v i‖ / ‖w i‖
  have hα₀ i : 0 ≤ α i := by positivity
  have hα₁ i : α i ≤ 1 := div_le_one_of_le₀ (hvw i) (norm_nonneg _)
  let u (s : Finset n) i := if i ∈ s then (α i : 𝕜) * w i else w i
  calc N v = N (u Finset.univ) := hN _ _ fun i => by
        rcases eq_or_ne (w i) 0 with hw | hw
        · simpa [u, hw] using hvw i
        · simp [u, α, norm_ne_zero_iff.2 hw]
    -- scaling the entries of `w` one at a time
    _ ≤ N w := by
      induction (Finset.univ : Finset n) using Finset.induction_on with
      | empty => simp [u]
      | insert j s hj ih =>
        refine le_trans (le_of_eq_of_le ?_ (hscale (u s) j (hα₀ j) (hα₁ j))) ih
        congr 1
        ext i
        rcases eq_or_ne i j with rfl | hij <;> simp [u, *]

/-- **Diagonally weighted ℓᵖ norms are monotonic**: for `p ∈ [1, ∞]` and an invertible diagonal
matrix `diagonal η` (for instance `η > 0`), the norm `x ↦ ‖diagonal η x‖_p` is monotonic.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.2.2. -/
@[blueprint "ctds:sec:properties-norms:weighted-lpNorm-diagonal-monotone"
  (title := "Diagonally weighted $\\ell_p$ norms are monotonic")
  (statement := /-- For $p \in [1, \infty]$ and $\eta \in \mathbb{K}^n$ with $\eta_i \neq 0$ for
    each $i$ (for instance $\eta \in \mathbb{R}^n_{>0}$), the diagonally weighted $\ell_p$ norm
    $\|x\|_{p,[\eta]} = \|[\eta] x\|_p$ (\cref{def:vectorNorm-lpNorm},
    \cref{def:vectorNorm-weighted}) is monotonic (\cref{ctds:fact:weighted-norm:monotonic}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.2.2. -/)
  (proof := /-- The entries of $[\eta] x$ are $\eta_i x_i$, so $\|[\eta] x\|_p$ depends only on
    $|x_1|, \dots, |x_n|$: the norm is absolute, hence monotonic
    (\cref{ctds:fact:weighted-norm:absolute}). -/)]
theorem isMonotone_weighted_lpNorm_diagonal (p : ENNReal) [Fact (1 ≤ p)] {η : n → 𝕜}
    (hη : IsUnit (diagonal η)) : ((lpNorm 𝕜 p).weighted hη).IsMonotone := by
  -- the entries of `[η] x` are `ηᵢ xᵢ`, whose moduli depend only on those of `x`
  refine (isMonotone_iff_absolute _).2 fun v w hvw => ?_
  have h i : ‖(diagonal η *ᵥ v) i‖ = ‖(diagonal η *ᵥ w) i‖ := by
    simp [mulVec_diagonal, hvw i]
  rw [weighted_apply, weighted_apply, lpNorm_apply, lpNorm_apply]
  rcases eq_or_ne p ⊤ with rfl | hp
  · simp only [PiLp.norm_eq_ciSup, h]
  · have hp₀ : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
    simp only [PiLp.norm_eq_sum hp₀, h]

/-- A diagonally weighted Euclidean norm is monotonic. -/
@[blueprint "lem:isMonotone-weightedEuclidean-diagonal"
  (title := "Diagonally weighted Euclidean norms are monotonic")
  (latexEnv := "lemma")
  (statement := /-- For $\eta \in \mathbb{R}^n_{>0}$, the weighted Euclidean norm
    (\cref{def:vectorNorm-weightedEuclidean}) of $[\eta]$,
    $x \mapsto \bigl(\sum_i \eta_i x_i^2\bigr)^{1/2}$, is monotonic
    (\cref{ctds:fact:weighted-norm:monotonic}). -/)
  (proof := /-- If $|v_i| \le |w_i|$ for each $i$, then
    $\sum_i \eta_i v_i^2 \le \sum_i \eta_i w_i^2$ since $\eta_i > 0$; take square roots. -/)]
theorem isMonotone_weightedEuclidean_diagonal {η : n → ℝ} (hη : (diagonal η).PosDef) :
    (weightedEuclidean hη).IsMonotone := fun v w hvw => by
  simp only [VectorNorm.weightedEuclidean_diagonal_apply]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (sq_le_sq.2 (hvw i)) (posDef_diagonal_iff.1 hη i).le)

end Monotone

/-! ### Comparing the ℓᵖ norms -/

section Comparison

variable {𝕜 : Type*} [RCLike 𝕜]

omit [DecidableEq n] in
/-- **The ℓ∞ norm is at most the ℓ² norm**: `‖v‖∞ ≤ ‖v‖₂`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (3.4). -/
@[blueprint "ctds:eq:equivalent-ellp-norms:i"
  (title := "The $\\ell_\\infty$ norm is at most the $\\ell_2$ norm")
  (latexEnv := "lemma")
  (statement := /-- For every $v \in \mathbb{K}^n$, $\|v\|_\infty \le \|v\|_2$
    (\cref{def:vectorNorm-lpNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(3.4). -/)
  (proof := /-- For each $j$, $|v_j|^2 \le \sum_i |v_i|^2$; take square roots and the maximum
    over $j$. -/)]
theorem lpNorm_top_le_lpNorm_two (v : n → 𝕜) : lpNorm 𝕜 ⊤ v ≤ lpNorm 𝕜 2 v := by
  rw [lpNorm_apply, lpNorm_apply, PiLp.norm_eq_ciSup]
  exact Real.iSup_le (fun i => PiLp.norm_apply_le (WithLp.toLp 2 v) i) (norm_nonneg _)

omit [DecidableEq n] in
/-- **The ℓ² norm is at most the ℓ¹ norm**: `‖v‖₂ ≤ ‖v‖₁`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (3.4). -/
@[blueprint "ctds:eq:equivalent-ellp-norms:ii"
  (title := "The $\\ell_2$ norm is at most the $\\ell_1$ norm")
  (latexEnv := "lemma")
  (statement := /-- For every $v \in \mathbb{K}^n$, $\|v\|_2 \le \|v\|_1$
    (\cref{def:vectorNorm-lpNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(3.4). -/)
  (proof := /-- $\|v\|_2^2 = \sum_i |v_i|^2 \le \bigl(\sum_i |v_i|\bigr)^2 = \|v\|_1^2$, since the
    cross terms $|v_i| |v_j|$ are nonnegative; both norms are nonnegative. -/)]
theorem lpNorm_two_le_lpNorm_one (v : n → 𝕜) : lpNorm 𝕜 2 v ≤ lpNorm 𝕜 1 v := by
  refine le_of_sq_le_sq ?_ (apply_nonneg _ _)
  rw [lpNorm_two_sq, lpNorm_one_apply]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _

omit [DecidableEq n] in
/-- **The ℓ¹ norm is at most `√n` times the ℓ² norm**: `‖v‖₁ ≤ √n ‖v‖₂`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (3.4). -/
@[blueprint "ctds:eq:equivalent-ellp-norms:iii"
  (title := "The $\\ell_1$ norm is at most $\\sqrt{n}$ times the $\\ell_2$ norm")
  (latexEnv := "lemma")
  (statement := /-- For every $v \in \mathbb{K}^n$, $\|v\|_1 \le \sqrt{n} \, \|v\|_2$
    (\cref{def:vectorNorm-lpNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(3.4). -/)
  (proof := /-- The Cauchy--Schwarz inequality for the vectors $(1, \dots, 1)$ and
    $(|v_1|, \dots, |v_n|)$: $\bigl(\sum_i |v_i|\bigr)^2 \le n \sum_i |v_i|^2$. -/)]
theorem lpNorm_one_le_sqrt_card_mul_lpNorm_two (v : n → 𝕜) :
    lpNorm 𝕜 1 v ≤ √(Fintype.card n) * lpNorm 𝕜 2 v := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), lpNorm_one_apply, lpNorm_two_sq]
  simpa using Finset.univ.sum_mul_sq_le_sq_mul_sq (fun _ => (1 : ℝ)) fun i => ‖v i‖

omit [DecidableEq n] in
/-- **`√n` times the ℓ² norm is at most `n` times the ℓ∞ norm**: `√n ‖v‖₂ ≤ n ‖v‖∞`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (3.4). -/
@[blueprint "ctds:eq:equivalent-ellp-norms:iv"
  (title := "$\\sqrt{n}$ times the $\\ell_2$ norm is at most $n$ times the $\\ell_\\infty$ norm")
  (latexEnv := "lemma")
  (statement := /-- For every $v \in \mathbb{K}^n$, $\sqrt{n} \, \|v\|_2 \le n \|v\|_\infty$
    (\cref{def:vectorNorm-lpNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(3.4). -/)
  (proof := /-- $\|v\|_2^2 = \sum_i |v_i|^2 \le n \|v\|_\infty^2$, so
    $\|v\|_2 \le \sqrt{n} \, \|v\|_\infty$; multiply by $\sqrt{n}$. -/)]
theorem sqrt_card_mul_lpNorm_two_le_card_mul_lpNorm_top (v : n → 𝕜) :
    √(Fintype.card n) * lpNorm 𝕜 2 v ≤ Fintype.card n * lpNorm 𝕜 ⊤ v := by
  have htwo_le_top : lpNorm 𝕜 2 v ≤ √(Fintype.card n) * lpNorm 𝕜 ⊤ v := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), lpNorm_two_sq]
    calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : n, lpNorm 𝕜 ⊤ v ^ 2 := by
          gcongr with i
          rw [lpNorm_top_apply]
          exact le_ciSup (Finite.bddAbove_range fun i => ‖v i‖) i
      _ = _ := by simp
  calc √(Fintype.card n) * lpNorm 𝕜 2 v
      ≤ √(Fintype.card n) * (√(Fintype.card n) * lpNorm 𝕜 ⊤ v) := by gcongr
    _ = Fintype.card n * lpNorm 𝕜 ⊤ v := by
      rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]

omit [DecidableEq n] in
/-- Hölder's inequality for the `ℓ_p` norms on `ℝⁿ`: `|xᵀ y| ≤ ‖x‖_p ‖y‖_q` for conjugate
exponents `1/p + 1/q = 1`. -/
@[blueprint "lem:vectorNorm-abs-dotProduct-le-lpNorm-mul"
  (title := "Hölder's inequality")
  (latexEnv := "lemma")
  (statement := /-- For $p, q \in [1, \infty]$ with $1/p + 1/q = 1$ and
    $x, y \in \mathbb{R}^n$, $|x^\top y| \le \|x\|_p \, \|y\|_q$
    (\cref{def:vectorNorm-lpNorm}). -/)
  (proof := /-- The triangle inequality gives $|x^\top y| \le \sum_i |x_i| |y_i|$. For
    $p = \infty$ or $q = \infty$ each $|x_i|$, respectively $|y_i|$, is at most the $\ell_\infty$
    norm. Otherwise the finite-sum Hölder inequality bounds the sum. -/)]
theorem abs_dotProduct_le_lpNorm_mul
    {p q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q)
    (x y : n → ℝ) :
    |x ⬝ᵥ y| ≤ lpNorm ℝ p x * lpNorm ℝ q y := by
  have := hpq
  have habs : |x ⬝ᵥ y| ≤ ∑ i, |x i| * |y i| := by
    simpa [dotProduct, abs_mul] using Finset.abs_sum_le_sum_abs (fun i ↦ x i * y i) Finset.univ
  by_cases hp : p = ⊤
  · have hq : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one p q).1 hp
    subst hp hq
    rw [lpNorm_one_apply, Finset.mul_sum]
    refine habs.trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (WithLp.toLp ⊤ x) i) (abs_nonneg _)
  by_cases hq : q = ⊤
  · have hp1 : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one q p).1 hq
    subst hq hp1
    rw [lpNorm_one_apply, Finset.sum_mul]
    refine habs.trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (WithLp.toLp ⊤ y) i) (abs_nonneg _)
  have hr := ENNReal.HolderConjugate.toReal_of_ne_top hp hq
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero p q) hp
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero q p) hq
  rw [lpNorm_apply, lpNorm_apply, PiLp.norm_eq_sum hp0, PiLp.norm_eq_sum hq0]
  refine habs.trans ?_
  simpa [abs_abs] using
    Real.inner_le_Lp_mul_Lq Finset.univ (fun i ↦ |x i|) (fun i ↦ |y i|) hr

omit [DecidableEq n] in
/-- Hölder's inequality is attained: for conjugate exponents `1/p + 1/q = 1`, some `z` with
`‖z‖_p ≤ 1` has `zᵀ y = ‖y‖_q`. -/
@[blueprint "lem:vectorNorm-exists-dotProduct-eq-lpNorm"
  (title := "Hölder's inequality is attained")
  (latexEnv := "lemma")
  (statement := /-- For $p, q \in [1, \infty]$ with $1/p + 1/q = 1$ and $y \in \mathbb{R}^n$,
    there exists $z \in \mathbb{R}^n$ with $\|z\|_p \le 1$ and $z^\top y = \|y\|_q$
    (\cref{def:vectorNorm-lpNorm}). -/)
  (proof := /-- Let $s_i = \pm 1$ be the sign of $y_i$. For $q = \infty$ take $z = s_i e_i$ at an
    index $i$ maximizing $|y_i|$. For $q = 1$ take $z = s$. Otherwise take $z_i = s_i g_i$, where
    $g \ge 0$ with $\sum_i g_i^p \le 1$ attains the finite-sum Hölder inequality for
    $(|y_i|)_i$. -/)]
theorem exists_dotProduct_eq_lpNorm
    {p q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q)
    (y : n → ℝ) :
    ∃ z, lpNorm ℝ p z ≤ 1 ∧ z ⬝ᵥ y = lpNorm ℝ q y := by
  classical
  have := hpq
  set s : n → ℝ := fun i ↦ if 0 ≤ y i then 1 else -1 with hs
  have hsy : ∀ i, s i * y i = |y i| := fun i ↦ by
    by_cases h : 0 ≤ y i
    · simp [hs, h, abs_of_nonneg h]
    · simp [hs, h, abs_of_neg (not_le.1 h)]
  have hsabs : ∀ i, |s i| = 1 := fun i ↦ by by_cases h : 0 ≤ y i <;> simp [hs, h]
  by_cases hq : q = ⊤
  · have hp : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one q p).1 hq
    subst hq hp
    rcases isEmpty_or_nonempty n with hn | hn
    · exact ⟨0, by simp, by simp [Subsingleton.elim y 0]⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun i ↦ |y i|
    refine ⟨Pi.single i (s i), ?_, ?_⟩
    · rw [lpNorm_one_apply, Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
        (by simp)]
      simp [Real.norm_eq_abs, hsabs]
    · rw [single_dotProduct, hsy]
      exact le_antisymm (PiLp.norm_apply_le (WithLp.toLp ⊤ y) i) (lpNorm_top_le hi)
  by_cases hq1 : q = 1
  · have hp : p = ⊤ := (ENNReal.HolderConjugate.eq_top_iff_eq_one p q).2 hq1
    subst hq1 hp
    refine ⟨s, ?_, ?_⟩
    · rw [lpNorm_top_apply]
      exact Real.iSup_le (fun i ↦ by rw [Real.norm_eq_abs, hsabs]) zero_le_one
    · simp only [dotProduct, hsy, lpNorm_one_apply, Real.norm_eq_abs]
  have hp : p ≠ ⊤ := (ENNReal.HolderConjugate.ne_top_iff_ne_one p q).2 hq1
  have : q.HolderConjugate p := inferInstance
  have hr := ENNReal.HolderConjugate.toReal_of_ne_top hq hp
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero p q) hp
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero q p) hq
  obtain ⟨⟨g, hg, hgv⟩, -⟩ := NNReal.isGreatest_Lp Finset.univ (fun i ↦ ‖y i‖₊) hr
  have hg' : ∑ i, (g i : ℝ) ^ p.toReal ≤ 1 := by
    have := NNReal.coe_le_coe.2 hg
    push_cast at this
    exact this
  have hgv' : ∑ i, |y i| * (g i : ℝ) = (∑ i, |y i| ^ q.toReal) ^ (1 / q.toReal) := by
    have := congrArg (fun r : NNReal ↦ (r : ℝ)) hgv
    push_cast at this
    simpa [Real.norm_eq_abs] using this
  refine ⟨fun i ↦ s i * g i, ?_, ?_⟩
  · rw [lpNorm_apply, PiLp.norm_eq_sum hp0]
    simp only [Real.norm_eq_abs, abs_mul, hsabs, one_mul, NNReal.abs_eq]
    exact Real.rpow_le_one (Finset.sum_nonneg fun i _ ↦ by positivity) hg' (by positivity)
  · rw [lpNorm_apply, PiLp.norm_eq_sum hq0]
    simp only [Real.norm_eq_abs, ← hgv', dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hsy i]
    ring

end Comparison

/-! ### Transfer theorems: induced norms, log norms and one-sided Lipschitz constants in a
weighted norm -/

section Transfer

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **The induced norm in a weighted norm**: the induced norm of `A` in `x ↦ N (f x)` is the
induced norm of `f A f⁻¹` in `N`. -/
@[blueprint "thm:vectorNorm-opNorm-comap"
  (title := "Induced norm in a weighted norm")
  (statement := /-- For a norm $N$ on $\mathbb{K}^n$, a linear isomorphism $f$ of
    $\mathbb{K}^n$ and $A \in \mathbb{K}^{n \times n}$, the induced norm
    (\cref{def:vectorNorm-opNorm}) of $A$ in $x \mapsto N(f x)$
    (\cref{def:vectorNorm-comap}) equals the induced norm in $N$
    of the matrix of $f A f^{-1}$. -/)
  (proof := /-- $f$ is an isometry from $\mathbb{K}^n$ carrying $x \mapsto N(f x)$ onto
    $\mathbb{K}^n$ carrying $N$ (\cref{def:withVectorNorm-comapLinearIsometryEquiv}) and carries
    $A$ to $f A f^{-1}$; conjugation by an isometry preserves operator norms. -/)]
theorem opNorm_comap (N : VectorNorm 𝕜 (n → 𝕜)) (f : (n → 𝕜) ≃ₗ[𝕜] (n → 𝕜))
    (A : Matrix n n 𝕜) :
    (N.comap f.toLinearMap f.injective).opNorm A =
      N.opNorm (LinearMap.toMatrix' (f.conj (toLin' A))) := by
  -- `f` is an isometry onto `𝕜ⁿ` carrying `N`, and carries `A` to `f A f⁻¹`
  let e := WithVectorNorm.comapLinearIsometryEquiv N f
  have h : N.toContinuousLinearMap (LinearMap.toMatrix' (f.conj (toLin' A))) =
      (e : _ →L[𝕜] _) ∘L (N.comap f.toLinearMap f.injective).toContinuousLinearMap A ∘L
        (e.symm : _ →L[𝕜] _) := by
    ext x
    simp [e, LinearEquiv.conj_apply]
    rfl
  rw [opNorm_def, opNorm_def, h, ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

/-- **The induced norm in a matrix-weighted norm**: `‖A‖` in `x ↦ N (R x)` is `‖R A R⁻¹‖` in
`N`. -/
@[blueprint "thm:vectorNorm-opNorm-weighted"
  (title := "Induced norm in a matrix-weighted norm")
  (statement := /-- For a norm $N$ on $\mathbb{K}^n$, an invertible $R$ and
    $A \in \mathbb{K}^{n \times n}$, the induced norm (\cref{def:vectorNorm-opNorm}) of $A$ in
    $x \mapsto N(R x)$ (\cref{def:vectorNorm-weighted}) is the induced norm of $R A R^{-1}$ in
    $N$. -/)
  (proof := /-- \cref{thm:vectorNorm-opNorm-comap} with $f = R$; the matrix of
    $x \mapsto R A R^{-1} x$ is $R A R^{-1}$. -/)]
theorem opNorm_weighted (N : VectorNorm 𝕜 (n → 𝕜)) {R : Matrix n n 𝕜} (hR : IsUnit R)
    (A : Matrix n n 𝕜) :
    (N.weighted hR).opNorm A = N.opNorm (R * A * R⁻¹) := by
  -- the matrix of `x ↦ R A R⁻¹ x` is `R A R⁻¹`
  rw [weighted, opNorm_comap]
  simp [LinearEquiv.conj_apply, invOf_eq_nonsing_inv, ← toLin'_mul]

end Transfer

/-- **The log norm in a weighted norm**: the log norm of `A` in `x ↦ N (f x)` is the log norm of
`f A f⁻¹` in `N`. -/
@[blueprint "thm:vectorNorm-logNorm-comap"
  (title := "Log norm in a weighted norm")
  (statement := /-- For a norm $N$ on $\mathbb{R}^n$, a linear isomorphism $f$ of $\mathbb{R}^n$
    and $A \in \mathbb{R}^{n \times n}$, the log norm (\cref{def:vectorNorm-logNorm}) of $A$ in
    $x \mapsto N(f x)$ (\cref{def:vectorNorm-comap}) equals the log norm in $N$ of the matrix of
    $f A f^{-1}$. -/)
  (proof := /-- $f$ is an isometry from $\mathbb{R}^n$ carrying $x \mapsto N(f x)$ onto
    $\mathbb{R}^n$ carrying $N$ (\cref{def:withVectorNorm-comapLinearIsometryEquiv}) and carries
    $A$ to $f A f^{-1}$; apply \cref{lem:logNorm-conj}. -/)]
theorem logNorm_comap (N : VectorNorm ℝ (n → ℝ)) (f : (n → ℝ) ≃ₗ[ℝ] (n → ℝ))
    (A : Matrix n n ℝ) :
    (N.comap f.toLinearMap f.injective).logNorm A =
      N.logNorm (LinearMap.toMatrix' (f.conj (toLin' A))) := by
  -- `f` is an isometry onto `ℝⁿ` carrying `N`, and carries `A` to `f A f⁻¹`
  let e := (WithVectorNorm.comapLinearIsometryEquiv N f).toContinuousLinearEquiv
  have h : N.toContinuousLinearMap (LinearMap.toMatrix' (f.conj (toLin' A))) =
      e ∘L (N.comap f.toLinearMap f.injective).toContinuousLinearMap A ∘L e.symm := by
    ext x
    simp [e, LinearEquiv.conj_apply]
    rfl
  rw [logNorm, logNorm, h, _root_.logNorm_conj e fun _ => rfl]

/-- **The log norm in a matrix-weighted norm**: `μ(A)` in `x ↦ N (R x)` is `μ(R A R⁻¹)` in
`N`. -/
@[blueprint "thm:vectorNorm-logNorm-weighted"
  (title := "Log norm in a matrix-weighted norm")
  (statement := /-- For a norm $N$ on $\mathbb{R}^n$, an invertible $R$ and
    $A \in \mathbb{R}^{n \times n}$, the log norm (\cref{def:vectorNorm-logNorm}) of $A$ in
    $x \mapsto N(R x)$ (\cref{def:vectorNorm-weighted}) is the log norm of $R A R^{-1}$ in
    $N$. -/)
  (proof := /-- \cref{thm:vectorNorm-logNorm-comap} with $f = R$; the matrix of
    $x \mapsto R A R^{-1} x$ is $R A R^{-1}$. -/)]
theorem logNorm_weighted (N : VectorNorm ℝ (n → ℝ)) {R : Matrix n n ℝ} (hR : IsUnit R)
    (A : Matrix n n ℝ) :
    (N.weighted hR).logNorm A = N.logNorm (R * A * R⁻¹) := by
  -- the matrix of `x ↦ R A R⁻¹ x` is `R A R⁻¹`
  rw [weighted, logNorm_comap]
  simp [LinearEquiv.conj_apply, invOf_eq_nonsing_inv, ← toLin'_mul]

omit [Fintype n] [DecidableEq n] in
/-- **The one-sided Lipschitz constant in a weighted norm**: that of `F` on `C` in `x ↦ N (f x)`
is that of `f F f⁻¹` on `f C` in `N`. -/
@[blueprint "thm:vectorNorm-oneSidedLipschitz-comap"
  (title := "One-sided Lipschitz constant in a weighted norm")
  (statement := /-- For a norm $N$ on $\mathbb{R}^n$, a linear isomorphism $f$ of
    $\mathbb{R}^n$, $C \subseteq \mathbb{R}^n$ and $F : \mathbb{R}^n \to \mathbb{R}^n$, the
    one-sided Lipschitz constant (\cref{def:vectorNorm-oneSidedLipschitz}) of $F$ on $C$ in
    $x \mapsto N(f x)$ (\cref{def:vectorNorm-comap}) equals that of $y \mapsto f(F(f^{-1} y))$
    on $f(C)$ in $N$. -/)
  (proof := /-- $f$ is an isometry from $\mathbb{R}^n$ carrying $x \mapsto N(f x)$ onto
    $\mathbb{R}^n$ carrying $N$ (\cref{def:withVectorNorm-comapLinearIsometryEquiv}); apply
    \cref{lem:oneSidedLipschitz-conj}. -/)]
theorem oneSidedLipschitz_comap (N : VectorNorm ℝ (n → ℝ)) (f : (n → ℝ) ≃ₗ[ℝ] (n → ℝ))
    (C : Set (n → ℝ)) (F : (n → ℝ) → n → ℝ) :
    (N.comap f.toLinearMap f.injective).oneSidedLipschitz C F =
      N.oneSidedLipschitz (f '' C) fun y => f (F (f.symm y)) := by
  -- `f` is an isometry onto `ℝⁿ` carrying `N`
  rw [oneSidedLipschitz, oneSidedLipschitz,
    ← oneSidedLipschitz_conj (WithVectorNorm.comapLinearIsometryEquiv N f), Set.image_image,
    Set.image_image]
  rfl

/-- **The one-sided Lipschitz constant in a matrix-weighted norm**: that of `F` on `C` in
`x ↦ N (R x)` is that of `y ↦ R F (R⁻¹ y)` on `R C` in `N`. -/
@[blueprint "thm:vectorNorm-oneSidedLipschitz-weighted"
  (title := "One-sided Lipschitz constant in a matrix-weighted norm")
  (statement := /-- For a norm $N$ on $\mathbb{R}^n$, an invertible $R$,
    $C \subseteq \mathbb{R}^n$ and $F : \mathbb{R}^n \to \mathbb{R}^n$, the one-sided Lipschitz
    constant (\cref{def:vectorNorm-oneSidedLipschitz}) of $F$ on $C$ in $x \mapsto N(R x)$
    (\cref{def:vectorNorm-weighted}) equals that of $y \mapsto R F(R^{-1} y)$ on $R C$ in
    $N$. -/)
  (proof := /-- \cref{thm:vectorNorm-oneSidedLipschitz-comap} with $f = R$. -/)]
theorem oneSidedLipschitz_weighted (N : VectorNorm ℝ (n → ℝ)) {R : Matrix n n ℝ} (hR : IsUnit R)
    (C : Set (n → ℝ)) (F : (n → ℝ) → n → ℝ) :
    (N.weighted hR).oneSidedLipschitz C F =
      N.oneSidedLipschitz ((R *ᵥ ·) '' C) fun y => R *ᵥ F (R⁻¹ *ᵥ y) := by
  -- the inverse of `x ↦ R x` is `y ↦ R⁻¹ y`
  let _ := hR.invertible
  rw [weighted, oneSidedLipschitz_comap, ← invOf_eq_nonsing_inv]
  rfl

/-! ### The ℓ∞ log norm and the sup norm of `n → ℝ` -/

/-- **The ℓ∞ log norm is the log norm on `n → ℝ`**, whose native norm is the sup norm: the form in
which a Jacobian matrix meets the log norm. -/
@[blueprint "thm:vectorNorm-logNorm-lpNorm-top"
  (title := "The $\\ell_\\infty$ log norm and the sup norm")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$, the log norm
    (\cref{def:vectorNorm-logNorm}) of $A$ in the $\ell_\infty$ norm
    (\cref{def:vectorNorm-lpNorm}) is the log norm (\cref{def:logNorm}) of $x \mapsto A x$ on
    $\mathbb{R}^n$ with the sup norm. -/)
  (proof := /-- The identity of $\mathbb{R}^n$ is an isometry from $\mathbb{R}^n$ carrying the
    $\ell_\infty$ norm onto $\mathbb{R}^n$ with the sup norm, and carries $A$ to $A$; apply
    \cref{lem:logNorm-conj}. -/)]
theorem logNorm_lpNorm_top (A : Matrix n n ℝ) :
    (lpNorm ℝ ⊤).logNorm A = μ A.toCLM := by
  -- the identity is an isometry from `ℝⁿ` carrying the ℓ∞ norm onto `ℝⁿ` with the sup norm
  let e := (WithVectorNorm.continuousLinearEquiv (lpNorm ℝ ⊤ : VectorNorm ℝ (n → ℝ))).symm
  rw [logNorm, ← _root_.logNorm_conj e fun x => (PiLp.norm_toLp x.vec).symm]
  rfl

end VectorNorm

/-! ### The inner product of a weighted Euclidean norm -/

namespace WithVectorNorm

open VectorNorm Matrix
open scoped RealInnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℝ} (hP : P.PosDef)

/-- **`ℝⁿ` carrying the weighted Euclidean norm is an inner product space**, with
`⟪x, y⟫ = xᵀ P y`; its norm is `√(xᵀ P x)`. -/
@[blueprint "def:withVectorNorm-innerProductSpace"
  (title := "The inner product of a weighted Euclidean norm")
  (statement := /-- For $P \succ 0$, $\mathbb{R}^n$ carrying the weighted Euclidean norm
    (\cref{def:vectorNorm-weightedEuclidean}) is an inner product space with
    $\langle x, y \rangle = x^\top P y$, whose norm is $\sqrt{x^\top P x}$. -/)]
noncomputable instance innerProductSpaceWeightedEuclidean :
    InnerProductSpace ℝ (WithVectorNorm (weightedEuclidean hP)) where
  inner x y := x.vec ⬝ᵥ (P *ᵥ y.vec)
  norm_sq_eq_re_inner x := weightedEuclidean_sq hP x.vec
  conj_inner_symm x y := (weightedEuclideanCore hP).conj_inner_symm x.vec y.vec
  add_left _ _ _ := add_dotProduct _ _ _
  smul_left x y r := (weightedEuclideanCore hP).smul_left x.vec y.vec r

omit [DecidableEq n] in
lemma inner_weightedEuclidean (x y : WithVectorNorm (weightedEuclidean hP)) :
    ⟪x, y⟫ = x.vec ⬝ᵥ (P *ᵥ y.vec) := rfl

end WithVectorNorm

/-! ### The operator-weighted Euclidean norm of an inner product space -/

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

open scoped InnerProductSpace in
/-- **Cauchy–Schwarz for a positive operator**: if `T ⪰ 0`, then
`‖⟪T x, y⟫‖² ≤ Re ⟪T x, x⟫ Re ⟪T y, y⟫`. -/
@[blueprint "lem:continuousLinearMap-isPositive-norm-inner-sq-le"
  (title := "Cauchy--Schwarz for a positive operator")
  (latexEnv := "lemma")
  (statement := /-- Let $T \succeq 0$ be a positive operator on an inner product space over
    $\mathbb{R}$ or $\mathbb{C}$.  Then
    $|\langle T x, y \rangle|^2 \le \operatorname{Re} \langle T x, x \rangle \,
    \operatorname{Re} \langle T y, y \rangle$ for all $x$ and $y$. -/)
  (proof := /-- $(x, y) \mapsto \langle T x, y \rangle$ is a semi-inner product: linear in $x$,
    conjugate symmetric since $T$ is symmetric, and with
    $\operatorname{Re} \langle T x, x \rangle \ge 0$ since $T \succeq 0$.  The Cauchy--Schwarz
    inequality holds for every semi-inner product, and
    $|\langle T y, x \rangle| = |\langle T x, y \rangle|$. -/)]
theorem IsPositive.norm_inner_sq_le {T : E →L[𝕜] E} (hT : T.IsPositive) (x y : E) :
    ‖⟪T x, y⟫_𝕜‖ ^ 2 ≤ RCLike.re ⟪T x, x⟫_𝕜 * RCLike.re ⟪T y, y⟫_𝕜 := by
  -- the semi-inner product `⟪T ·, ·⟫`
  let c : PreInnerProductSpace.Core 𝕜 E :=
    { inner x y := ⟪T x, y⟫_𝕜
      conj_inner_symm x y := by rw [hT.inner_left_eq_inner_right, inner_conj_symm]
      re_inner_nonneg x := hT.re_inner_nonneg_left x
      add_left x y z := by rw [map_add, inner_add_left]
      smul_left x y r := by rw [map_smul, inner_smul_left] }
  have h : ‖⟪T x, y⟫_𝕜‖ * ‖⟪T y, x⟫_𝕜‖ ≤ RCLike.re ⟪T x, x⟫_𝕜 * RCLike.re ⟪T y, y⟫_𝕜 :=
    InnerProductSpace.Core.inner_mul_inner_self_le (c := c) x y
  rwa [hT.inner_left_eq_inner_right y x, norm_inner_symm y (T x), ← sq] at h

open scoped InnerProductSpace in
/-- **A positive operator vanishes where its quadratic form does**: if `T ⪰ 0` and
`⟪T x, x⟫ = 0`, then `T x = 0`. -/
@[blueprint "lem:continuousLinearMap-isPositive-apply-eq-zero-of-inner-eq-zero"
  (title := "A positive operator vanishes where its quadratic form does")
  (latexEnv := "lemma")
  (statement := /-- Let $T \succeq 0$ be a positive operator on an inner product space over
    $\mathbb{R}$ or $\mathbb{C}$.  If $\langle T x, x \rangle = 0$, then $T x = 0$. -/)
  (proof := /-- Cauchy--Schwarz for $T$ (\cref{lem:continuousLinearMap-isPositive-norm-inner-sq-le})
    at $x$ and $T x$ gives
    $|\langle T x, T x \rangle|^2 \le \operatorname{Re} \langle T x, x \rangle \,
    \operatorname{Re} \langle T T x, T x \rangle = 0$, so $\langle T x, T x \rangle = 0$. -/)]
theorem IsPositive.apply_eq_zero_of_inner_eq_zero {T : E →L[𝕜] E} (hT : T.IsPositive) {x : E}
    (hx : ⟪T x, x⟫_𝕜 = 0) :
    T x = 0 := by
  -- Cauchy–Schwarz at `x` and `T x`: `‖⟪T x, T x⟫‖² ≤ Re ⟪T x, x⟫ Re ⟪T T x, T x⟫ = 0`
  have h := hT.norm_inner_sq_le x (T x)
  rw [hx, map_zero, zero_mul] at h
  exact inner_self_eq_zero.1 (norm_eq_zero.1
    (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _))))

open scoped InnerProductSpace in
/-- **A bounded positive operator is cocoercive**: `0 ⪯ C ⪯ β I` gives
`‖C x‖² ≤ β Re ⟪C x, x⟫`. -/
@[blueprint "lem:continuousLinearMap-norm-apply-sq-le-mul-inner"
  (title := "A bounded positive operator is cocoercive")
  (latexEnv := "lemma")
  (statement := /-- Let $E$ be an inner product space over $\mathbb{R}$ or $\mathbb{C}$,
    $\beta \in \mathbb{R}$ and $C : E \to E$ bounded linear with $0 \preceq C \preceq \beta I$.
    Then $\|C x\|^2 \le \beta \operatorname{Re} \langle C x, x \rangle$ for every $x \in E$. -/)
  (proof := /-- If $C x = 0$ both sides vanish.  Otherwise Cauchy--Schwarz for $C$
    (\cref{lem:continuousLinearMap-isPositive-norm-inner-sq-le}) at $x$ and $C x$, with
    $\operatorname{Re} \langle C (C x), C x \rangle \le \beta \|C x\|^2$, gives
    $\|C x\|^4 = |\langle C x, C x \rangle|^2
    \le \operatorname{Re} \langle C x, x \rangle \, \beta \|C x\|^2$; divide by
    $\|C x\|^2 > 0$. -/)]
theorem norm_apply_sq_le_mul_inner {C : E →L[𝕜] E} {β : ℝ}
    (hC : 0 ≤ C)
    (hCβ : C ≤ (β : 𝕜) • 1)
    (x : E) :
    ‖C x‖ ^ 2 ≤ β * RCLike.re ⟪C x, x⟫_𝕜 := by
  have hC' := nonneg_iff_isPositive.1 hC
  rcases eq_or_ne (C x) 0 with h0 | h0
  · rw [h0, norm_zero, inner_zero_left, map_zero]
    simp
  -- `Re ⟪C (C x), C x⟫ ≤ β ‖C x‖²`
  have h1 := (le_def.1 hCβ).re_inner_nonneg_left (C x)
  rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
    RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K] at h1
  simp only [map_sub, RCLike.re_ofReal_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re,
    sub_nonneg] at h1
  -- Cauchy–Schwarz at `x` and `C x`: `‖C x‖⁴ ≤ Re ⟪C x, x⟫ Re ⟪C (C x), C x⟫`
  have h2 := hC'.norm_inner_sq_le x (C x)
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h2
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < ‖C x‖ ^ 2)
  calc ‖C x‖ ^ 2 * ‖C x‖ ^ 2 = (‖C x‖ ^ 2) ^ 2 := by ring
    _ ≤ RCLike.re ⟪C x, x⟫_𝕜 * RCLike.re ⟪C (C x), C x⟫_𝕜 := h2
    _ ≤ RCLike.re ⟪C x, x⟫_𝕜 * (β * ‖C x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (hC'.re_inner_nonneg_left x)
    _ = β * RCLike.re ⟪C x, x⟫_𝕜 * ‖C x‖ ^ 2 := by ring

/-- **The identity operator is positive in the Loewner order**: `0 ≤ 1` on `E →L[𝕜] E`, for any
inner product space `E` (complete or not). -/
@[blueprint "lem:continuousLinearMap-zeroLEOneClass"
  (title := "The identity operator is positive")
  (latexEnv := "lemma")
  (statement := /-- On an inner product space $E$ over $\mathbb{R}$ or $\mathbb{C}$, the identity
    operator is positive in the Loewner order: $0 \preceq I$. -/)
  (proof := /-- $\langle z, z \rangle \ge 0$ for every $z$. -/)]
instance instZeroLEOneClass : ZeroLEOneClass (E →L[𝕜] E) :=
  ⟨nonneg_iff_isPositive.2 isPositive_one⟩

/-! ### Loewner bounds as quadratic-form bounds -/

section Real

open scoped RealInnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- **A Loewner lower bound gives a quadratic-form bound**: `c I ⪯ T` gives
`c ‖u‖² ≤ ⟪T u, u⟫` for every `u`. -/
@[blueprint "lem:continuousLinearMap-mul-norm-sq-le-inner-of-smul-one-le"
  (title := "A Loewner lower bound gives a quadratic-form bound")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real inner product space, $T : X \to X$ bounded linear and
    $c \in \mathbb{R}$.  If $c I \preceq T$ in the Loewner order, then
    $c \|u\|^2 \le \langle T u, u \rangle$ for every $u \in X$. -/)
  (proof := /-- $T - c I \succeq 0$, and
    $\langle (T - c I) u, u \rangle = \langle T u, u \rangle - c \|u\|^2$. -/)]
theorem mul_norm_sq_le_inner_of_smul_one_le {T : X →L[ℝ] X} {c : ℝ}
    (h : c • 1 ≤ T)
    (u : X) :
    c * ‖u‖ ^ 2 ≤ ⟪T u, u⟫ := by
  have h' := (le_def.1 h).inner_nonneg_left u
  rwa [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, sub_nonneg] at h'

/-- **A Loewner lower bound is a quadratic-form bound**: for `T` self-adjoint, `c I ⪯ T` if and
only if `c ‖u‖² ≤ ⟪T u, u⟫` for every `u`. -/
@[blueprint "lem:continuousLinearMap-smul-one-le-iff-mul-norm-sq-le-inner"
  (title := "A Loewner lower bound is a quadratic-form bound")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real Hilbert space, $T : X \to X$ bounded linear and
    self-adjoint, and $c \in \mathbb{R}$.  Then $c I \preceq T$ in the Loewner order if and only
    if $c \|u\|^2 \le \langle T u, u \rangle$ for every $u \in X$. -/)
  (proof := /-- $T - c I$ is self-adjoint, so $T - c I \succeq 0$ means
    $\langle (T - c I) u, u \rangle = \langle T u, u \rangle - c \|u\|^2 \ge 0$ for every
    $u$. -/)]
theorem smul_one_le_iff_mul_norm_sq_le_inner [CompleteSpace X] {T : X →L[ℝ] X} {c : ℝ}
    (hT : IsSelfAdjoint T) :
    c • 1 ≤ T ↔ ∀ u, c * ‖u‖ ^ 2 ≤ ⟪T u, u⟫ := by
  rw [le_def, isPositive_iff', and_iff_right (hT.sub ((IsSelfAdjoint.all c).smul (.one _)))]
  simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, sub_nonneg]

/-- **A Loewner upper bound is a quadratic-form bound**: for `T` self-adjoint, `T ⪯ c I` if and
only if `⟪T u, u⟫ ≤ c ‖u‖²` for every `u`. -/
@[blueprint "lem:continuousLinearMap-le-smul-one-iff-inner-le-mul-norm-sq"
  (title := "A Loewner upper bound is a quadratic-form bound")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real Hilbert space, $T : X \to X$ bounded linear and
    self-adjoint, and $c \in \mathbb{R}$.  Then $T \preceq c I$ in the Loewner order if and only
    if $\langle T u, u \rangle \le c \|u\|^2$ for every $u \in X$. -/)
  (proof := /-- $c I - T$ is self-adjoint, so $c I - T \succeq 0$ means
    $\langle (c I - T) u, u \rangle = c \|u\|^2 - \langle T u, u \rangle \ge 0$ for every
    $u$. -/)]
theorem le_smul_one_iff_inner_le_mul_norm_sq [CompleteSpace X] {T : X →L[ℝ] X} {c : ℝ}
    (hT : IsSelfAdjoint T) :
    T ≤ c • 1 ↔ ∀ u, ⟪T u, u⟫ ≤ c * ‖u‖ ^ 2 := by
  rw [le_def, isPositive_iff', and_iff_right (((IsSelfAdjoint.all c).smul (.one _)).sub hT)]
  simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, sub_nonneg]

/-- **A gradient-step bound from Loewner bounds**: if `s I ⪯ B ⪯ β I`, then
`‖B x - s x‖² ≤ (β - s) (⟪B x, x⟫ - s ‖x‖²)`. -/
@[blueprint "lem:continuousLinearMap-norm-sub-smul-apply-sq-le"
  (title := "A shifted operator with Loewner bounds is cocoercive")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real inner product space, $B : X \to X$ bounded linear and
    $s, \beta \in \mathbb{R}$ with $s I \preceq B \preceq \beta I$ in the Loewner order.  Then
    $\|B x - s x\|^2 \le (\beta - s) \bigl(\langle B x, x \rangle - s \|x\|^2\bigr)$ for every
    $x \in X$. -/)
  (proof := /-- $C = B - s I$ satisfies $0 \preceq C \preceq (\beta - s) I$, so
    $\|C x\|^2 \le (\beta - s) \langle C x, x \rangle$
    (\cref{lem:continuousLinearMap-norm-apply-sq-le-mul-inner}), and
    $\langle C x, x \rangle = \langle B x, x \rangle - s \|x\|^2$. -/)]
theorem norm_sub_smul_apply_sq_le {B : X →L[ℝ] X} {s β : ℝ}
    (hs : s • 1 ≤ B)
    (hβ : B ≤ β • 1)
    (x : X) :
    ‖B x - s • x‖ ^ 2 ≤ (β - s) * (⟪B x, x⟫ - s * ‖x‖ ^ 2) := by
  -- `C = B - s I` has `0 ⪯ C ⪯ (β - s) I`
  have hC : B - s • 1 ≤ (β - s) • (1 : X →L[ℝ] X) := by
    rw [sub_smul]
    exact sub_le_sub_right hβ _
  have h := norm_apply_sq_le_mul_inner (β := β - s) (sub_nonneg.2 hs) hC x
  simpa only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, RCLike.re_to_real] using h

/-- **The Lyapunov LMI is a quadratic-form bound**: for `P` self-adjoint,
`S† P + P S ⪯ 2 b P` if and only if `⟪P z, S z⟫ ≤ b ⟪P z, z⟫` for every `z`. -/
@[blueprint "lem:continuousLinearMap-lmi-iff-inner-le"
  (title := "The Lyapunov LMI is a quadratic-form bound")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real Hilbert space, $P, S : X \to X$ bounded linear with $P$
    self-adjoint, and $b \in \mathbb{R}$.  Then
    \[ S^{\dagger} P + P S \preceq 2 b P \]
    in the Loewner order, $S^{\dagger}$ the adjoint of $S$, if and only if
    $\langle P z, S z \rangle \le b \langle P z, z \rangle$ for every $z \in X$. -/)
  (proof := /-- Both sides of the Loewner inequality are self-adjoint, and since $P$ is,
    $\langle (2 b P - S^{\dagger} P - P S) z, z \rangle
    = 2 \bigl(b \langle P z, z \rangle - \langle P z, S z \rangle\bigr)$. -/)]
theorem lmi_iff_inner_le [CompleteSpace X] {P S : X →L[ℝ] X} {b : ℝ}
    (hP : IsSelfAdjoint P) :
    adjoint S ∘L P + P ∘L S ≤ (2 * b) • P ↔ ∀ z, ⟪P z, S z⟫ ≤ b * ⟪P z, z⟫ := by
  -- both sides of the Loewner inequality are self-adjoint
  have hsa : IsSelfAdjoint ((2 * b) • P - (adjoint S ∘L P + P ∘L S)) := by
    refine ((IsSelfAdjoint.all _).smul hP).sub ?_
    rw [show adjoint S ∘L P = star (P ∘L S) by
      rw [star_eq_adjoint, adjoint_comp, hP.adjoint_eq]]
    exact IsSelfAdjoint.star_add_self _
  rw [le_def, isPositive_iff', and_iff_right hsa]
  refine forall_congr' fun z => ?_
  -- `⟪(2b P - (S† P + P S)) z, z⟫ = 2 (b ⟪P z, z⟫ - ⟪P z, S z⟫)`, `P` being self-adjoint
  rw [sub_apply, smul_apply, add_apply, comp_apply, comp_apply, inner_sub_left, inner_add_left,
    real_inner_smul_left, adjoint_inner_left, ← adjoint_inner_right P (S z) z, hP.adjoint_eq,
    real_inner_comm (P z) (S z)]
  constructor <;> intro h <;> linarith

end Real

end ContinuousLinearMap

namespace VectorNorm

open scoped RealInnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- **The operator-weighted Euclidean norm** `z ↦ √⟪P z, z⟫` of a real inner product space, for a
strictly positive operator `P`: positive in the Loewner order and invertible.  On `ℝⁿ` with
`P` a matrix it is `weightedEuclidean`. -/
@[blueprint "def:vectorNorm-weightedInner"
  (title := "Operator-weighted Euclidean norm")
  (statement := /-- Let $X$ be a real inner product space and $P : X \to X$ a bounded linear
    operator that is strictly positive: $P \succeq 0$ in the Loewner order and $P$ is invertible.
    The map $z \mapsto \|z\|_{P} = \sqrt{\langle P z, z \rangle}$ is a norm on $X$
    (\cref{def:vectorNorm}).  On $\mathbb{R}^n$ with $P$ a matrix it is the weighted Euclidean
    norm (\cref{def:vectorNorm-weightedEuclidean}). -/)]
noncomputable def weightedInner {P : X →L[ℝ] X} (hP : IsStrictlyPositive P) : VectorNorm ℝ X where
  toFun z := √⟪P z, z⟫
  map_zero' := by simp
  -- the triangle inequality of the seminorm of the semi-inner product `⟪P z, w⟫`
  add_le' z w := by
    have hP' := ContinuousLinearMap.nonneg_iff_isPositive.1 hP.nonneg
    let c : PreInnerProductSpace.Core ℝ X :=
      { inner z w := ⟪P z, w⟫
        conj_inner_symm z w := by
          rw [conj_trivial, hP'.inner_left_eq_inner_right, real_inner_comm]
        re_inner_nonneg z := hP'.inner_nonneg_left z
        add_left z w v := by rw [map_add, inner_add_left]
        smul_left z w r := by rw [map_smul, inner_smul_left] }
    let G := @InnerProductSpace.Core.toSeminormedAddCommGroup ℝ _ _ _ _ c
    exact @norm_add_le _ G.toSeminormedAddGroup z w
  neg' z := by simp
  smul' a z := by
    rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial, ← mul_assoc,
      Real.sqrt_mul (mul_self_nonneg a), Real.sqrt_mul_self_eq_abs, Real.norm_eq_abs]
  -- `⟪P z, z⟫ = 0` gives `P z = 0`, and `P` is injective
  eq_zero_of_map_eq_zero' z h := by
    have hP' := ContinuousLinearMap.nonneg_iff_isPositive.1 hP.nonneg
    have hPz := hP'.apply_eq_zero_of_inner_eq_zero
      ((Real.sqrt_eq_zero (hP'.inner_nonneg_left z)).1 h)
    obtain ⟨u, rfl⟩ := hP.isUnit
    have h1 : (↑u⁻¹ * ↑u : X →L[ℝ] X) z = 0 :=
      (congrArg (↑u⁻¹ : X →L[ℝ] X) hPz).trans (map_zero _)
    rwa [u.inv_mul] at h1

@[simp] lemma weightedInner_apply {P : X →L[ℝ] X} (hP : IsStrictlyPositive P) (z : X) :
    weightedInner hP z = √⟪P z, z⟫ := rfl

/-- **The identity weight gives the norm of the space**: `‖z‖_I = ‖z‖`. -/
@[blueprint "lem:vectorNorm-weightedInner-one"
  (title := "The identity weight gives the norm of the space")
  (latexEnv := "lemma")
  (statement := /-- On a real inner product space, the operator-weighted Euclidean norm
    (\cref{def:vectorNorm-weightedInner}) of the identity, which is strictly positive
    (\cref{lem:continuousLinearMap-zeroLEOneClass}), is the norm: $\|z\|_{I} = \|z\|$. -/)
  (proof := /-- $\sqrt{\langle z, z \rangle} = \|z\|$. -/)]
lemma weightedInner_one (z : X) :
    weightedInner isStrictlyPositive_one z = ‖z‖ := by
  rw [weightedInner_apply, one_apply_eq_self, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg z)]

/-- **Loewner sandwich, lower bound**: if `a Q ⪯ P` for strictly positive operators `P`, `Q`, then
`√a ‖z‖_Q ≤ ‖z‖_P`. -/
@[blueprint "lem:vectorNorm-sqrt-mul-weightedInner-le-of-smul-le"
  (title := "Loewner order and weighted norms: lower bound")
  (latexEnv := "lemma")
  (statement := /-- Let $P$ and $Q$ be strictly positive operators on a real inner product space
    and $a \in \mathbb{R}$.  If $a Q \preceq P$ in the Loewner order, then
    $\sqrt{a} \, \|z\|_{Q} \le \|z\|_{P}$ for every $z$
    (\cref{def:vectorNorm-weightedInner}), with $\sqrt{a} = 0$ for $a < 0$. -/)
  (proof := /-- For $a \le 0$ the left side is $0$.  For $a > 0$, $a Q \preceq P$ says
    $a \langle Q z, z \rangle \le \langle P z, z \rangle$; take square roots. -/)]
theorem sqrt_mul_weightedInner_le_of_smul_le {P Q : X →L[ℝ] X} (hP : IsStrictlyPositive P)
    (hQ : IsStrictlyPositive Q)
    {a : ℝ}
    (h : a • Q ≤ P)
    (z : X) :
    √a * weightedInner hQ z ≤ weightedInner hP z := by
  rcases le_or_gt a 0 with ha | ha
  · rw [Real.sqrt_eq_zero_of_nonpos ha, zero_mul]
    exact Real.sqrt_nonneg _
  -- `a Q ⪯ P` says `a ⟪Q z, z⟫ ≤ ⟪P z, z⟫`
  have h' := (ContinuousLinearMap.le_def.1 h).inner_nonneg_left z
  rw [sub_apply, smul_apply, inner_sub_left,
    inner_smul_left, conj_trivial, sub_nonneg] at h'
  rw [weightedInner_apply, weightedInner_apply, ← Real.sqrt_mul ha.le]
  exact Real.sqrt_le_sqrt h'

/-- **Loewner sandwich, upper bound**: if `P ⪯ b Q` for strictly positive operators `P`, `Q`, then
`‖z‖_P ≤ √b ‖z‖_Q`. -/
@[blueprint "lem:vectorNorm-weightedInner-le-sqrt-mul-of-le-smul"
  (title := "Loewner order and weighted norms: upper bound")
  (latexEnv := "lemma")
  (statement := /-- Let $P$ and $Q$ be strictly positive operators on a real inner product space
    and $b \in \mathbb{R}$.  If $P \preceq b Q$ in the Loewner order, then
    $\|z\|_{P} \le \sqrt{b} \, \|z\|_{Q}$ for every $z$
    (\cref{def:vectorNorm-weightedInner}). -/)
  (proof := /-- $P \preceq b Q$ says $\langle P z, z \rangle \le b \langle Q z, z \rangle$, and
    the left side is nonnegative, so the right side is too; take square roots, with
    $\sqrt{b \, s} = \sqrt{b} \sqrt{s}$ for $s \ge 0$. -/)]
theorem weightedInner_le_sqrt_mul_of_le_smul {P Q : X →L[ℝ] X} (hP : IsStrictlyPositive P)
    (hQ : IsStrictlyPositive Q)
    {b : ℝ}
    (h : P ≤ b • Q)
    (z : X) :
    weightedInner hP z ≤ √b * weightedInner hQ z := by
  -- `P ⪯ b Q` says `⟪P z, z⟫ ≤ b ⟪Q z, z⟫`
  have h' := (ContinuousLinearMap.le_def.1 h).inner_nonneg_left z
  rw [sub_apply, smul_apply, inner_sub_left,
    inner_smul_left, conj_trivial, sub_nonneg] at h'
  rw [weightedInner_apply, weightedInner_apply, ← Real.sqrt_mul' _
    ((ContinuousLinearMap.nonneg_iff_isPositive.1 hQ.nonneg).inner_nonneg_left z)]
  exact Real.sqrt_le_sqrt h'

end VectorNorm

namespace IsStrictlyPositive

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {P Q : X →L[ℝ] X}

open scoped RealInnerProductSpace in
/-- **A strictly positive operator lies above a positive multiple of any self-adjoint one**: in
finite dimension, for `P` strictly positive and `Q` self-adjoint there is `a > 0` with
`a Q ⪯ P`. -/
@[blueprint "lem:isStrictlyPositive-exists-pos-smul-le"
  (title := "A strictly positive operator lies above a positive multiple")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space, $P$ a strictly
    positive operator on $X$ ($P \succeq 0$ and $P$ invertible) and $Q$ a self-adjoint operator
    on $X$.  Then there is $a > 0$ with $a Q \preceq P$ in the Loewner order. -/)
  (proof := /-- If $\langle P z, z \rangle = 0$, then $\|z\|_{P} = 0$, so $z = 0$
    (\cref{def:vectorNorm-weightedInner}).  The unit sphere is compact (finite dimension), so the
    continuous function $z \mapsto \langle P z, z \rangle$, positive on it, has a minimum
    $p > 0$ there: $\langle P z, z \rangle \ge p \|z\|^2$ for all $z$ (if $X = \{0\}$, every
    $a > 0$ works).  With $a = p / (\|Q\| + 1)$,
    $a \langle Q z, z \rangle \le a \|Q\| \|z\|^2 \le p \|z\|^2 \le \langle P z, z \rangle$; since
    $P - a Q$ is self-adjoint, this is $a Q \preceq P$. -/)]
theorem exists_pos_smul_le (hP : IsStrictlyPositive P) (hQ : IsSelfAdjoint Q) :
    ∃ a > (0 : ℝ), a • Q ≤ P := by
  have : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  have hP' := ContinuousLinearMap.nonneg_iff_isPositive.1 hP.nonneg
  -- `⟪P z, z⟫ ≥ p ‖z‖²` with `p > 0` the minimum of `⟪P z, z⟫` on the unit sphere
  obtain ⟨p, hp, hpz⟩ : ∃ p > (0 : ℝ), ∀ z, p * ‖z‖ ^ 2 ≤ ⟪P z, z⟫ := by
    rcases (Metric.sphere (0 : X) 1).eq_empty_or_nonempty with hS | hS
    · -- the sphere is empty only for `X = {0}`
      refine ⟨1, one_pos, fun z => ?_⟩
      obtain rfl : z = 0 := by
        by_contra hz
        have : ‖z‖⁻¹ • z ∈ Metric.sphere (0 : X) 1 := by simp [norm_smul, hz]
        simp [hS] at this
      simp
    obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_sphere (0 : X) 1).exists_isMinOn hS
      (by fun_prop : Continuous fun z => ⟪P z, z⟫).continuousOn
    refine ⟨⟪P z₀, z₀⟫, (hP'.inner_nonneg_left z₀).lt_of_ne fun h => ?_, fun z => ?_⟩
    · have := (VectorNorm.weightedInner hP).eq_zero_of_map_eq_zero' z₀
        (by rw [← h, Real.sqrt_zero] : √⟪P z₀, z₀⟫ = 0)
      simp [this] at hz₀
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
    have := hmin (show ‖z‖⁻¹ • z ∈ Metric.sphere (0 : X) 1 by simp [norm_smul, hz])
    simp only [Set.mem_ofPred_eq, map_smul, inner_smul_left, inner_smul_right, conj_trivial] at this
    calc ⟪P z₀, z₀⟫ * ‖z‖ ^ 2 ≤ ‖z‖⁻¹ * (‖z‖⁻¹ * ⟪P z, z⟫) * ‖z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right this (sq_nonneg _)
      _ = ⟪P z, z⟫ := by field_simp
  -- with `a = p / (‖Q‖ + 1)`, `a ⟪Q z, z⟫ ≤ a ‖Q‖ ‖z‖² ≤ p ‖z‖² ≤ ⟪P z, z⟫`
  refine ⟨p / (‖Q‖ + 1), by positivity, ContinuousLinearMap.le_def.2
    ((ContinuousLinearMap.isPositive_iff' _).2 ⟨hP'.isSelfAdjoint.sub
      ((IsSelfAdjoint.all _).smul hQ), fun z => ?_⟩)⟩
  rw [sub_apply, smul_apply, inner_sub_left, inner_smul_left, conj_trivial, sub_nonneg]
  calc p / (‖Q‖ + 1) * ⟪Q z, z⟫ ≤ p / (‖Q‖ + 1) * (‖Q‖ * ‖z‖ ^ 2) := by
        gcongr
        calc ⟪Q z, z⟫ ≤ ‖Q z‖ * ‖z‖ := real_inner_le_norm _ _
          _ ≤ ‖Q‖ * ‖z‖ * ‖z‖ := by gcongr; exact Q.le_opNorm z
          _ = ‖Q‖ * ‖z‖ ^ 2 := by ring
    _ ≤ p * ‖z‖ ^ 2 := by
        rw [← mul_assoc]
        gcongr
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg Q]
    _ ≤ ⟪P z, z⟫ := hpz z

/-- **A self-adjoint operator lies below a positive multiple of any strictly positive one**: in
finite dimension, for `Q` strictly positive and `P` self-adjoint there is `b > 0` with
`P ⪯ b Q`. -/
@[blueprint "lem:isStrictlyPositive-exists-le-smul"
  (title := "A self-adjoint operator lies below a positive multiple of a strictly positive one")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space, $Q$ a strictly
    positive operator on $X$ ($Q \succeq 0$ and $Q$ invertible) and $P$ a self-adjoint operator
    on $X$.  Then there is $b > 0$ with $P \preceq b Q$ in the Loewner order. -/)
  (proof := /-- By \cref{lem:isStrictlyPositive-exists-pos-smul-le} there is $a > 0$ with
    $a P \preceq Q$.  Then $a^{-1} Q - P = a^{-1} (Q - a P) \succeq 0$, so $P \preceq b Q$ with
    $b = a^{-1}$. -/)]
theorem exists_le_smul (hQ : IsStrictlyPositive Q) (hP : IsSelfAdjoint P) :
    ∃ b > (0 : ℝ), P ≤ b • Q := by
  -- `a P ⪯ Q` with `a > 0`, and `a⁻¹ Q - P = a⁻¹ (Q - a P)`
  obtain ⟨a, ha, h⟩ := exists_pos_smul_le hQ hP
  refine ⟨a⁻¹, inv_pos.2 ha, ContinuousLinearMap.le_def.2 ?_⟩
  rw [show a⁻¹ • Q - P = a⁻¹ • (Q - a • P) by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]]
  exact (ContinuousLinearMap.le_def.1 h).smul_of_nonneg (inv_nonneg.2 ha.le)

end IsStrictlyPositive

namespace WithVectorNorm

open VectorNorm
open scoped RealInnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {P : X →L[ℝ] X}
  (hP : IsStrictlyPositive P)

/-- **`X` carrying the operator-weighted Euclidean norm is an inner product space**, with
`⟪z, w⟫_P = ⟪P z, w⟫`; its norm is `√⟪P z, z⟫`. -/
@[blueprint "def:withVectorNorm-innerProductSpaceWeightedInner"
  (title := "The inner product of an operator-weighted Euclidean norm")
  (statement := /-- For a strictly positive operator $P$ on a real inner product space $X$, the
    space $X$ carrying $\|\cdot\|_{P}$ (\cref{def:vectorNorm-weightedInner}) is an inner product
    space with $\langle z, w \rangle_{P} = \langle P z, w \rangle$, whose norm is
    $\sqrt{\langle P z, z \rangle}$. -/)]
noncomputable instance innerProductSpaceWeightedInner :
    InnerProductSpace ℝ (WithVectorNorm (weightedInner hP)) where
  inner z w := ⟪P z.vec, w.vec⟫
  norm_sq_eq_re_inner z :=
    Real.sq_sqrt ((ContinuousLinearMap.nonneg_iff_isPositive.1 hP.nonneg).inner_nonneg_left z.vec)
  conj_inner_symm z w := by
    rw [conj_trivial,
      (ContinuousLinearMap.nonneg_iff_isPositive.1 hP.nonneg).inner_left_eq_inner_right,
      real_inner_comm]
  add_left z w v := by
    simp only [WithVectorNorm.vec_add, map_add, inner_add_left]
  smul_left z w r := by
    simp only [WithVectorNorm.vec_smul, map_smul, inner_smul_left]

lemma inner_weightedInner (z w : WithVectorNorm (weightedInner hP)) :
    ⟪z, w⟫ = ⟪P z.vec, w.vec⟫ := rfl

end WithVectorNorm

namespace VectorNorm

open ContinuousLinearMap
open scoped RealInnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {P : X →L[ℝ] X}

/-- **The operator-weighted log norm as an LMI**: for a strictly positive `P` on a
finite-dimensional real inner product space, the log norm of `S` in `‖·‖_P` is at most `b` iff
`S† P + P S ⪯ 2 b P`.  The log norm in `‖·‖_P` is that of `S` read on `X` carrying `‖·‖_P`. -/
@[blueprint "thm:logNorm-weightedInner-le-iff-lmi"
  (title := "The operator-weighted log norm as an LMI")
  (statement := /-- Let $X$ be a nontrivial finite-dimensional real inner product space, $P$ a
    strictly positive operator on $X$, $S : X \to X$ linear and $b \in \mathbb{R}$.  The log norm
    (\cref{def:logNorm}) of $S$ on $X$ carrying $\|\cdot\|_{P}$
    (\cref{def:vectorNorm-weightedInner}, \cref{def:withVectorNorm-continuousLinearEquiv})
    satisfies $\mu_{P}(S) \le b$ if and only if
    \[ S^{\dagger} P + P S \preceq 2 b P \]
    in the Loewner order, $S^{\dagger}$ the adjoint of $S$. -/)
  (proof := /-- $X$ carrying $\|\cdot\|_{P}$ is an inner product space with
    $\langle z, w \rangle_{P} = \langle P z, w \rangle$
    (\cref{def:withVectorNorm-innerProductSpaceWeightedInner}), so $\mu_{P}(S) \le b$ if and only
    if $\langle P S z, z \rangle \le b \langle P z, z \rangle$ for all $z$
    (\cref{thm:logNorm-le-iff-inner-le}).  Since $P$ is self-adjoint,
    $\langle P S z, z \rangle = \langle P z, S z \rangle$, and the quadratic-form bound
    $\langle P z, S z \rangle \le b \langle P z, z \rangle$ for all $z$ is the LMI
    (\cref{lem:continuousLinearMap-lmi-iff-inner-le}). -/)]
theorem logNorm_weightedInner_le_iff_lmi [Nontrivial X] (hP : IsStrictlyPositive P)
    (S : X →L[ℝ] X)
    (b : ℝ) :
    μ ((WithVectorNorm.continuousLinearEquiv (weightedInner hP) :
          X →L[ℝ] WithVectorNorm (weightedInner hP)) ∘L S ∘L
        ((WithVectorNorm.continuousLinearEquiv (weightedInner hP)).symm :
          WithVectorNorm (weightedInner hP) →L[ℝ] X)) ≤ b ↔
      adjoint S ∘L P + P ∘L S ≤ (2 * b) • P := by
  have : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  have hP' := nonneg_iff_isPositive.1 hP.nonneg
  -- `μ_P(S) ≤ b` iff `⟪P S z, z⟫ ≤ b ⟪P z, z⟫` for all `z`, and `⟪P S z, z⟫ = ⟪P z, S z⟫`
  have hPS (z : X) : ⟪P (S z), z⟫ = ⟪P z, S z⟫ := by
    rw [hP'.inner_left_eq_inner_right, real_inner_comm]
  rw [logNorm_le_iff_inner_le, lmi_iff_inner_le hP'.isSelfAdjoint]
  refine ⟨fun h z => ?_, fun h z => ?_⟩
  · have h1 : ⟪P (S z), z⟫ ≤ b * √⟪P z, z⟫ ^ 2 := h (WithVectorNorm.of _ z)
    rwa [Real.sq_sqrt (hP'.inner_nonneg_left z), hPS] at h1
  · change ⟪P (S z.vec), z.vec⟫ ≤ b * √⟪P z.vec, z.vec⟫ ^ 2
    rw [Real.sq_sqrt (hP'.inner_nonneg_left z.vec), hPS]
    exact h z.vec

end VectorNorm
