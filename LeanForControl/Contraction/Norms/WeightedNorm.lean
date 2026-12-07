import LeanForControl.Contraction.Norms.LogNorm
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Architect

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
* the transfer theorems `opNorm_weighted`, `logNorm_weighted`, `oneSidedLipschitz_weighted`:
  `‖A‖_R = ‖R A R⁻¹‖`, `μ_R(A) = μ(R A R⁻¹)` and the same for one-sided Lipschitz constants;
* the ℓ∞ log norm as the log norm on `n → ℝ` (`logNorm_lpNorm_top`), and the inner product
  `xᵀ P y` of `ℝⁿ` carrying `weightedEuclidean hP`.

References: F. Bullo, *Contraction Theory for Dynamical Systems* (ed. 1.0, 2022), Section 2.3 and
Lemma 2.11.
-/

open scoped LogNorm

/-! ### The weighted norms of `ℝⁿ`, as data -/

namespace VectorNorm

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The inner product `⟪x, y⟫ = xᵀ P y` on `ℝⁿ`, for `P ≻ 0`: its norm is the weighted Euclidean
norm. -/
@[reducible] private noncomputable def weightedEuclideanCore {P : Matrix n n ℝ} (hP : P.PosDef) :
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

/-- **The diagonally weighted ℓ¹ norm** `x ↦ ∑ᵢ ηᵢ |xᵢ|`, for `η > 0`. -/
@[blueprint "def:vectorNorm-weightedL1"
  (title := "Diagonally weighted $\\ell_1$ norm")
  (statement := /-- For $\eta \in \mathbb{R}^n_{>0}$, the norm
    $x \mapsto \sum_i \eta_i |x_i|$ on $\mathbb{R}^n$. -/)]
noncomputable def weightedL1 {η : n → ℝ} (hη : ∀ i, 0 < η i) : VectorNorm ℝ (n → ℝ) :=
  (lpNorm ℝ 1).weighted (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => (hη i).ne'.isUnit))

@[simp] lemma weightedL1_apply {η : n → ℝ} (hη : ∀ i, 0 < η i) (x : n → ℝ) :
    weightedL1 hη x = ∑ i, η i * |x i| := by
  simp [weightedL1, PiLp.norm_eq_of_L1, mulVec_diagonal, abs_of_pos (hη _)]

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
  rw [weightedLinfty, weighted_apply, lpNorm_apply, PiLp.norm_eq_ciSup]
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
  rw [weightedEuclidean_apply, weighted_apply, lpNorm_apply, EuclideanSpace.norm_eq]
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
  rw [weighted_apply, lpNorm_apply, EuclideanSpace.norm_eq, weightedEuclidean_apply,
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
  rw [opNorm, opNorm, h, ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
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
