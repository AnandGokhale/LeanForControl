/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import ControlLib.Contraction.Norms.Defs
public import Architect
import Mathlib.Analysis.Matrix.Hermitian

/-!
# The Moore–Penrose pseudoinverse of a real matrix

For `A ∈ ℝ^{m×n}`, the pseudoinverse `A.pseudoinverse ∈ ℝ^{n×m}` (written `A†` on paper) sends
`y` to the unique `x ⊥ ker A` whose image `A x` is the orthogonal projection of `y` onto `im A`,
in the Euclidean inner product.

* `Matrix.mul_pseudoinverse_mul_self`, `Matrix.pseudoinverse_mul_self_mul_pseudoinverse`,
  `Matrix.isSymm_mul_pseudoinverse`, `Matrix.isSymm_pseudoinverse_mul_self` — the four Penrose
  conditions `A A† A = A`, `A† A A† = A†`, `(A A†)ᵀ = A A†`, `(A† A)ᵀ = A† A`; the first and third
  say that `A A†` is the orthogonal projector onto `im A`.
* `Matrix.setOf_mulVec_eq` — for `y ∈ im A`, the solutions of `A x = y` are `A† y + ker A`.
* `Matrix.mul_pseudoinverse_eq_one_of_rank_eq_card_rows` — `R R† = I` for `R` of full row rank.
-/

@[expose] public section

open scoped Pointwise

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **The Moore–Penrose pseudoinverse** `A†` of a real matrix `A`: `A† y` is the unique vector
orthogonal to `ker A` whose image under `A` is the orthogonal projection of `y` onto `im A`.
It is built from the Euclidean operator `S` of `A` restricted to `(ker A)ᗮ`, which is injective:
project onto `range S = im A`, then invert `S`. -/
@[blueprint "def:pseudoinverse"
  (title := "Moore--Penrose pseudoinverse")
  (statement := /-- For a real matrix $A \in \mathbb{R}^{m \times n}$, the \emph{Moore--Penrose
    pseudoinverse} $A^{\dagger} \in \mathbb{R}^{n \times m}$ is the matrix of the linear map that
    sends $y \in \mathbb{R}^m$ to the unique $x \in \ker(A)^{\perp}$ with $Ax = \Pi y$, where $\Pi$
    is the orthogonal projection onto $\operatorname{im}(A)$, for the Euclidean inner
    product. -/)]
noncomputable def pseudoinverse (A : Matrix m n ℝ) : Matrix n m ℝ :=
  let K := (LinearMap.ker (toEuclideanLin A))ᗮ
  let S := (toEuclideanLin A).domRestrict K
  let e := LinearEquiv.ofInjective S
    (LinearMap.injective_domRestrict_iff.2 (Submodule.orthogonal_disjoint _).symm)
  toEuclideanLin.symm <|
    K.subtype ∘ₗ e.symm.toLinearMap ∘ₗ (LinearMap.range S).orthogonalProjectionOnto.toLinearMap

variable (A : Matrix m n ℝ)

/-- `A† y` lies in `(ker A)ᗮ`. -/
private lemma toEuclideanLin_pseudoinverse_mem (y : EuclideanSpace ℝ m) :
    toEuclideanLin A.pseudoinverse y ∈ (LinearMap.ker (toEuclideanLin A))ᗮ := by
  simp only [pseudoinverse, LinearEquiv.apply_symm_apply, LinearMap.comp_apply]
  exact Subtype.prop _

/-- `A (A† y)` is the orthogonal projection of `y` onto the image of `A` restricted to
`(ker A)ᗮ`. -/
private lemma toEuclideanLin_apply_pseudoinverse (y : EuclideanSpace ℝ m) :
    toEuclideanLin A (toEuclideanLin A.pseudoinverse y) =
      (LinearMap.range ((toEuclideanLin A).domRestrict
        (LinearMap.ker (toEuclideanLin A))ᗮ)).starProjection y := by
  simp only [pseudoinverse, LinearEquiv.apply_symm_apply, LinearMap.comp_apply]
  rw [Submodule.starProjection_apply,
    ← LinearEquiv.apply_symm_apply (LinearEquiv.ofInjective _ _)
      ((LinearMap.range _).orthogonalProjectionOnto y), LinearEquiv.ofInjective_apply]
  rfl

omit [Fintype m] [DecidableEq m] in
/-- `A` is injective on `(ker A)ᗮ`. -/
private lemma eq_of_mem_orthogonal_ker {x x' : EuclideanSpace ℝ n}
    (hx : x ∈ (LinearMap.ker (toEuclideanLin A))ᗮ) (hx' : x' ∈ (LinearMap.ker (toEuclideanLin A))ᗮ)
    (h : toEuclideanLin A x = toEuclideanLin A x') : x = x' := by
  have hker : x - x' ∈ LinearMap.ker (toEuclideanLin A) := by simp [map_sub, h]
  have := Submodule.mem_inf.2 ⟨hker, sub_mem hx hx'⟩
  rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at this

omit [Fintype m] [DecidableEq m] in
/-- `A` does not see the component along `ker A`: `A (Π x) = A x` for `Π` the orthogonal
projection onto `(ker A)ᗮ`. -/
private lemma toEuclideanLin_starProjection (x : EuclideanSpace ℝ n) :
    toEuclideanLin A ((LinearMap.ker (toEuclideanLin A))ᗮ.starProjection x) =
      toEuclideanLin A x := by
  have h :=
    Submodule.sub_starProjection_mem_orthogonal (K := (LinearMap.ker (toEuclideanLin A))ᗮ) x
  rw [Submodule.orthogonal_orthogonal, LinearMap.mem_ker, map_sub, sub_eq_zero] at h
  exact h.symm

/-- **First Penrose condition**: `A A† A = A`. -/
@[blueprint "lem:mul-pseudoinverse-mul-self"
  (title := "First Penrose condition")
  (latexEnv := "lemma")
  (statement := /-- For a real matrix $A$, $A A^{\dagger} A = A$, with $A^{\dagger}$ the
    Moore--Penrose pseudoinverse (\cref{def:pseudoinverse}). -/)
  (proof := /-- For $x \in \mathbb{R}^n$, the vector $Ax$ lies in $\operatorname{im}(A)$, so its
    orthogonal projection onto $\operatorname{im}(A)$ is itself, and $A^{\dagger}Ax$ is a vector
    with image $Ax$ under $A$. -/)]
theorem mul_pseudoinverse_mul_self : A * A.pseudoinverse * A = A := by
  refine toEuclideanLin.injective (LinearMap.ext fun x => ?_)
  simp only [toLpLin_mul_same, LinearMap.comp_apply]
  rw [toEuclideanLin_apply_pseudoinverse, Submodule.starProjection_eq_self_iff]
  exact ⟨⟨_, Submodule.starProjection_apply_mem _ x⟩, toEuclideanLin_starProjection A x⟩

/-- **Second Penrose condition**: `A† A A† = A†`. -/
@[blueprint "lem:pseudoinverse-mul-self-mul-pseudoinverse"
  (title := "Second Penrose condition")
  (latexEnv := "lemma")
  (statement := /-- For a real matrix $A$, $A^{\dagger} A A^{\dagger} = A^{\dagger}$, with
    $A^{\dagger}$ the Moore--Penrose pseudoinverse (\cref{def:pseudoinverse}). -/)
  (proof := /-- For $y \in \mathbb{R}^m$, set $x = A^{\dagger}y$.  By the first Penrose condition
    (\cref{lem:mul-pseudoinverse-mul-self}), $A A^{\dagger}(Ax) = Ax$, so $A^{\dagger}Ax$ and $x$
    are two vectors of $\ker(A)^{\perp}$ with the same image under $A$.  Their difference lies in
    $\ker(A) \cap \ker(A)^{\perp} = \{0\}$. -/)]
theorem pseudoinverse_mul_self_mul_pseudoinverse :
    A.pseudoinverse * A * A.pseudoinverse = A.pseudoinverse := by
  refine toEuclideanLin.injective (LinearMap.ext fun y => ?_)
  simp only [toLpLin_mul_same, LinearMap.comp_apply]
  refine eq_of_mem_orthogonal_ker A (toEuclideanLin_pseudoinverse_mem A _)
    (toEuclideanLin_pseudoinverse_mem A y) ?_
  simpa using LinearMap.congr_fun (congrArg toEuclideanLin (mul_pseudoinverse_mul_self A))
    (toEuclideanLin A.pseudoinverse y)

/-- **Third Penrose condition**: `A A†` is symmetric. -/
@[blueprint "lem:isSymm-mul-pseudoinverse"
  (title := "Third Penrose condition")
  (latexEnv := "lemma")
  (statement := /-- For a real matrix $A$, the matrix $A A^{\dagger}$ is symmetric, with
    $A^{\dagger}$ the Moore--Penrose pseudoinverse (\cref{def:pseudoinverse}).  With
    \cref{lem:mul-pseudoinverse-mul-self}, $A A^{\dagger}$ is the orthogonal projector onto
    $\operatorname{im}(A)$. -/)
  (proof := /-- By definition, $A A^{\dagger} y$ is the orthogonal projection of $y$ onto
    $\operatorname{im}(A)$, and an orthogonal projection is self-adjoint: its matrix is
    symmetric. -/)]
theorem isSymm_mul_pseudoinverse : (A * A.pseudoinverse).IsSymm := by
  rw [← isHermitian_iff_isSymm, ← isSymmetric_toEuclideanLin_iff]
  have h : toEuclideanLin (A * A.pseudoinverse) =
      (LinearMap.range ((toEuclideanLin A).domRestrict
        (LinearMap.ker (toEuclideanLin A))ᗮ)).starProjection.toLinearMap :=
    LinearMap.ext fun y => by simpa using toEuclideanLin_apply_pseudoinverse A y
  rw [h]
  exact Submodule.starProjection_isSymmetric _

/-- **Fourth Penrose condition**: `A† A` is symmetric. -/
@[blueprint "lem:isSymm-pseudoinverse-mul-self"
  (title := "Fourth Penrose condition")
  (latexEnv := "lemma")
  (statement := /-- For a real matrix $A$, the matrix $A^{\dagger} A$ is symmetric, with
    $A^{\dagger}$ the Moore--Penrose pseudoinverse (\cref{def:pseudoinverse}). -/)
  (proof := /-- For $x \in \mathbb{R}^n$, the vector $A^{\dagger}Ax$ lies in $\ker(A)^{\perp}$
    and has image $Ax$ under $A$ (\cref{lem:mul-pseudoinverse-mul-self}), so $x - A^{\dagger}Ax$
    lies in $\ker(A)$.  Hence $A^{\dagger}A$ is the orthogonal projection onto
    $\ker(A)^{\perp}$, which is self-adjoint: its matrix is symmetric. -/)]
theorem isSymm_pseudoinverse_mul_self : (A.pseudoinverse * A).IsSymm := by
  rw [← isHermitian_iff_isSymm, ← isSymmetric_toEuclideanLin_iff]
  have h : toEuclideanLin (A.pseudoinverse * A) =
      (LinearMap.ker (toEuclideanLin A))ᗮ.starProjection.toLinearMap := by
    refine LinearMap.ext fun x => eq_of_mem_orthogonal_ker A ?_
      (Submodule.starProjection_apply_mem _ x) ?_
    · simpa using toEuclideanLin_pseudoinverse_mem A (toEuclideanLin A x)
    · rw [ContinuousLinearMap.coe_coe, toEuclideanLin_starProjection]
      simpa using LinearMap.congr_fun (congrArg toEuclideanLin (mul_pseudoinverse_mul_self A)) x
  rw [h]
  exact Submodule.starProjection_isSymmetric _

/-- **The solutions of a solvable linear system**: for `y ∈ im A`, the solutions of `A x = y` are
`A† y + ker A`. -/
@[blueprint "lem:setOf-mulVec-eq"
  (title := "Solutions of a linear system through the pseudoinverse")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{m \times n}$ and $y \in \operatorname{im}(A)$.  Then
    the solution set of $Ax = y$ is $A^{\dagger}y + \ker(A)$, with $A^{\dagger}$ the
    Moore--Penrose pseudoinverse (\cref{def:pseudoinverse}). -/)
  (proof := /-- Write $y = Az$.  By the first Penrose condition
    (\cref{lem:mul-pseudoinverse-mul-self}), $A A^{\dagger}y = A A^{\dagger}Az = Az = y$, so
    $A^{\dagger}y$ is a solution, and $Ax = y$ if and only if $A(x - A^{\dagger}y) = 0$. -/)]
theorem setOf_mulVec_eq {y : m → ℝ} (hy : y ∈ LinearMap.range A.mulVecLin) :
    {x | A *ᵥ x = y} = A.pseudoinverse *ᵥ y +ᵥ (LinearMap.ker A.mulVecLin : Set (n → ℝ)) := by
  obtain ⟨z, rfl⟩ := hy
  ext x
  rw [Set.mem_vadd_set_iff_neg_vadd_mem]
  simp only [mulVecLin_apply, Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker, vadd_eq_add,
    mulVec_add, mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc, mul_pseudoinverse_mul_self,
    neg_add_eq_zero]
  exact eq_comm

/-- A matrix `R ∈ ℝ^{k×n}` of full row rank `k` satisfies `R R† = I_k`. -/
@[blueprint "lem:mul-pseudoinverse-eq-one-of-rank-eq-card-rows"
  (title := "Pseudoinverse of a full row-rank matrix")
  (latexEnv := "lemma")
  (statement := /-- If $R \in \mathbb{R}^{k \times n}$ has full row rank $k$, then its
    Moore--Penrose pseudoinverse $R^\dagger$ (\cref{def:pseudoinverse}) satisfies
    $R R^\dagger = I_k$. -/)
  (proof := /-- The matrix $R$ is onto, and $(R R^\dagger - I_k) R = 0$
    (\cref{lem:mul-pseudoinverse-mul-self}), so $R R^\dagger - I_k$ vanishes on the image of
    $R$, which is $\mathbb{R}^k$. -/)]
theorem mul_pseudoinverse_eq_one_of_rank_eq_card_rows
    {R : Matrix m n ℝ}
    (hR : R.rank = Fintype.card m) :
    R * R.pseudoinverse = 1 := by
  have hsurj : LinearMap.range R.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank, hR, Module.finrank_fintype_fun_eq_card]
  have h0 : (R * R.pseudoinverse - 1) * R = 0 := by
    rw [Matrix.sub_mul, mul_pseudoinverse_mul_self, Matrix.one_mul, sub_self]
  rw [← sub_eq_zero]
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro y
  obtain ⟨x, hx⟩ : y ∈ LinearMap.range R.mulVecLin := hsurj ▸ Submodule.mem_top
  rw [← hx]
  simp only [Matrix.toLin'_apply, Matrix.mulVecLin_apply, mulVec_mulVec, h0, zero_mulVec,
    map_zero, LinearMap.zero_apply]

end Matrix

/-- `A⁺`, the Moore–Penrose pseudoinverse `Matrix.pseudoinverse A`. Scoped:
`open scoped Pseudoinverse`. -/
scoped[Pseudoinverse] postfix:max "⁺" => Matrix.pseudoinverse

/-- `‖v‖₂`, the Euclidean norm `VectorNorm.lpNorm ℝ 2 v` of a vector `v : n → ℝ`. Scoped:
`open scoped Pseudoinverse`. -/
scoped[Pseudoinverse] notation "‖" v "‖₂" => VectorNorm.lpNorm ℝ 2 v

open scoped Pseudoinverse

namespace Matrix

/-- For `A` of full row rank, `(A† )ᵀ A†` is a right inverse of `A Aᵀ`. -/
private lemma mul_transpose_mul_eq_one_of_rank_eq_card_rows
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m) :
    A * Aᵀ * (A.pseudoinverseᵀ * A.pseudoinverse) = 1 := by
  set P := A.pseudoinverse
  have h1 : A * P = 1 := mul_pseudoinverse_eq_one_of_rank_eq_card_rows hA
  have hsym : (P * A)ᵀ = P * A := isSymm_pseudoinverse_mul_self A
  calc A * Aᵀ * (Pᵀ * P) = A * (P * A)ᵀ * P := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = A * P * (A * P) := by rw [hsym]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h1, Matrix.one_mul]

/-- A matrix `A` of full row rank has `A Aᵀ` invertible.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 3.2. -/
@[blueprint "lem:isUnit-mul-transpose-of-rank-eq-card-rows"
  (title := "Invertibility of the Gram matrix of a full row-rank matrix")
  (latexEnv := "lemma")
  (statement := /-- If $A \in \mathbb{R}^{m \times n}$ has full row rank $m$, then
    $A A^{\mathsf T} \in \mathbb{R}^{m \times m}$ is invertible.

    Reference: Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter}
    (1st ed.), Corollary 3.2.
  -/)
  (proof := /-- With $P = A^{\dagger}$ the Moore--Penrose pseudoinverse
    (\cref{def:pseudoinverse}), $A P = I$
    (\cref{lem:mul-pseudoinverse-eq-one-of-rank-eq-card-rows}) and $P A$ is symmetric
    (\cref{lem:isSymm-pseudoinverse-mul-self}), so
    $A A^{\mathsf T} P^{\mathsf T} P = A (P A)^{\mathsf T} P = A P A P = I$. -/)]
theorem isUnit_mul_transpose_of_rank_eq_card_rows
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m) :
    IsUnit (A * Aᵀ) := by
  classical
  exact (isUnit_iff_isUnit_det _).2
    (isUnit_det_of_right_inverse (mul_transpose_mul_eq_one_of_rank_eq_card_rows hA))

/-- **Right inverse**: a matrix `A` of full row rank has pseudoinverse `A† = Aᵀ (A Aᵀ)⁻¹`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 3.2. -/
@[blueprint "cor:pseudoinverse-eq-transpose-mul-inv"
  (title := "Right inverse")
  (statement := /-- If $A \in \mathbb{R}^{m \times n}$ has full row rank $m$, then its
    Moore--Penrose pseudoinverse (\cref{def:pseudoinverse}) is
    $A^{\dagger} = A^{\mathsf T} (A A^{\mathsf T})^{-1}$.

    Reference: Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter}
    (1st ed.), Corollary 3.2.
  -/)
  (proof := /-- Write $P = A^{\dagger}$. Then $A P = I$
    (\cref{lem:mul-pseudoinverse-eq-one-of-rank-eq-card-rows}) and $P A$ is symmetric
    (\cref{lem:isSymm-pseudoinverse-mul-self}), so
    $A A^{\mathsf T} P^{\mathsf T} P = A (P A)^{\mathsf T} P = A P A P = I$: the matrix
    $A A^{\mathsf T}$ is invertible with inverse $P^{\mathsf T} P$. By the second Penrose condition
    (\cref{lem:pseudoinverse-mul-self-mul-pseudoinverse}),
    $P = P A P = (P A)^{\mathsf T} P = A^{\mathsf T} P^{\mathsf T} P
    = A^{\mathsf T} (A A^{\mathsf T})^{-1}$. -/)]
theorem pseudoinverse_eq_transpose_mul_inv
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m) :
    A⁺ = Aᵀ * (A * Aᵀ)⁻¹ := by
  set P := A.pseudoinverse
  have hsym : (P * A)ᵀ = P * A := isSymm_pseudoinverse_mul_self A
  have hinv : A * Aᵀ * (Pᵀ * P) = 1 := mul_transpose_mul_eq_one_of_rank_eq_card_rows hA
  calc P = P * A * P := (pseudoinverse_mul_self_mul_pseudoinverse A).symm
    _ = (P * A)ᵀ * P := by rw [hsym]
    _ = Aᵀ * (A * Aᵀ)⁻¹ := by
      rw [Matrix.inv_eq_right_inv hinv, transpose_mul, Matrix.mul_assoc]

/-- A matrix `A` of full column rank satisfies `A† A = I`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 3.3. -/
@[blueprint "lem:pseudoinverse-mul-self-eq-one-of-rank-eq-card-cols"
  (title := "Pseudoinverse of a full column-rank matrix")
  (latexEnv := "lemma")
  (statement := /-- If $A \in \mathbb{R}^{m \times n}$ has full column rank $n$, then its
    Moore--Penrose pseudoinverse $A^{\dagger}$ (\cref{def:pseudoinverse}) satisfies
    $A^{\dagger} A = I_n$.

    Reference: Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter}
    (1st ed.), Corollary 3.3.
  -/)
  (proof := /-- The matrix $A$ is one-to-one, as its kernel has dimension $n - n = 0$, and
    $A (A^{\dagger} A - I_n) = 0$ (\cref{lem:mul-pseudoinverse-mul-self}), so
    $A^{\dagger} A - I_n = 0$. -/)]
theorem pseudoinverse_mul_self_eq_one_of_rank_eq_card_cols
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : A.rank = Fintype.card n) :
    A⁺ * A = 1 := by
  have hker : LinearMap.ker A.mulVecLin = ⊥ := by
    have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [← Matrix.rank, hA, Module.finrank_fintype_fun_eq_card] at h
    exact Submodule.finrank_eq_zero.1 (by omega)
  have h0 : A * (A.pseudoinverse * A - 1) = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, mul_pseudoinverse_mul_self, Matrix.mul_one, sub_self]
  rw [← sub_eq_zero]
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  have hv : (A.pseudoinverse * A - 1) *ᵥ v ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, h0, zero_mulVec]
  rw [hker, Submodule.mem_bot] at hv
  simpa [Matrix.toLin'_apply, sub_mulVec] using hv

/-- For `A` of full column rank, `A† (A†)ᵀ` is a right inverse of `Aᵀ A`. -/
private lemma transpose_mul_self_mul_eq_one_of_rank_eq_card_cols
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : A.rank = Fintype.card n) :
    Aᵀ * A * (A.pseudoinverse * A.pseudoinverseᵀ) = 1 := by
  set P := A.pseudoinverse
  have h1 : P * A = 1 := pseudoinverse_mul_self_eq_one_of_rank_eq_card_cols hA
  have hsym : (A * P)ᵀ = A * P := isSymm_mul_pseudoinverse A
  calc Aᵀ * A * (P * Pᵀ) = Aᵀ * (A * P)ᵀ * Pᵀ := by
        rw [hsym]; simp only [Matrix.mul_assoc]
    _ = (P * A)ᵀ * (P * A)ᵀ := by rw [transpose_mul, transpose_mul]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h1, transpose_one, Matrix.one_mul]

/-- A matrix `A` of full column rank has `Aᵀ A` invertible.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 3.3. -/
@[blueprint "lem:isUnit-transpose-mul-self-of-rank-eq-card-cols"
  (title := "Invertibility of the Gram matrix of a full column-rank matrix")
  (latexEnv := "lemma")
  (statement := /-- If $A \in \mathbb{R}^{m \times n}$ has full column rank $n$, then
    $A^{\mathsf T} A \in \mathbb{R}^{n \times n}$ is invertible.

    Reference: Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter}
    (1st ed.), Corollary 3.3.
  -/)
  (proof := /-- With $P = A^{\dagger}$ the Moore--Penrose pseudoinverse
    (\cref{def:pseudoinverse}), $P A = I$
    (\cref{lem:pseudoinverse-mul-self-eq-one-of-rank-eq-card-cols}) and $A P$ is symmetric
    (\cref{lem:isSymm-mul-pseudoinverse}), so
    $A^{\mathsf T} A P P^{\mathsf T} = A^{\mathsf T} (A P)^{\mathsf T} P^{\mathsf T}
    = (P A)^{\mathsf T} (P A)^{\mathsf T} = I$. -/)]
theorem isUnit_transpose_mul_self_of_rank_eq_card_cols
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : A.rank = Fintype.card n) :
    IsUnit (Aᵀ * A) := by
  classical
  exact (isUnit_iff_isUnit_det _).2
    (isUnit_det_of_right_inverse (transpose_mul_self_mul_eq_one_of_rank_eq_card_cols hA))

/-- **Left inverse**: a matrix `A` of full column rank has pseudoinverse `A† = (Aᵀ A)⁻¹ Aᵀ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 3.3. -/
@[blueprint "cor:pseudoinverse-eq-inv-mul-transpose"
  (title := "Left inverse")
  (statement := /-- If $A \in \mathbb{R}^{m \times n}$ has full column rank $n$, then its
    Moore--Penrose pseudoinverse (\cref{def:pseudoinverse}) is
    $A^{\dagger} = (A^{\mathsf T} A)^{-1} A^{\mathsf T}$.

    Reference: Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter}
    (1st ed.), Corollary 3.3.
  -/)
  (proof := /-- Write $P = A^{\dagger}$. Then $P A = I$
    (\cref{lem:pseudoinverse-mul-self-eq-one-of-rank-eq-card-cols}) and $A P$ is symmetric
    (\cref{lem:isSymm-mul-pseudoinverse}), so
    $A^{\mathsf T} A P P^{\mathsf T} = A^{\mathsf T} (A P)^{\mathsf T} P^{\mathsf T}
    = (P A)^{\mathsf T} (P A)^{\mathsf T} = I$: the matrix $A^{\mathsf T} A$ is invertible with
    inverse $P P^{\mathsf T}$. Hence $(A^{\mathsf T} A)^{-1} A^{\mathsf T} = P (A P)^{\mathsf T}
    = P A P = P$ by the second Penrose condition
    (\cref{lem:pseudoinverse-mul-self-mul-pseudoinverse}). -/)]
theorem pseudoinverse_eq_inv_mul_transpose
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : A.rank = Fintype.card n) :
    A⁺ = (Aᵀ * A)⁻¹ * Aᵀ := by
  set P := A.pseudoinverse
  have h1 : P * A = 1 := pseudoinverse_mul_self_eq_one_of_rank_eq_card_cols hA
  have hsym : (A * P)ᵀ = A * P := isSymm_mul_pseudoinverse A
  have hinv : Aᵀ * A * (P * Pᵀ) = 1 := transpose_mul_self_mul_eq_one_of_rank_eq_card_cols hA
  rw [Matrix.inv_eq_right_inv hinv, Matrix.mul_assoc, ← transpose_mul, hsym, ← Matrix.mul_assoc,
    h1, Matrix.one_mul]

/-- `A A†` maps each `y` to its orthogonal projection onto the range of `A`, in
`EuclideanSpace`. -/
private lemma toEuclideanLin_mul_pseudoinverse_apply
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) :
    toEuclideanLin (A * A.pseudoinverse) y =
      (LinearMap.range (toEuclideanLin A)).starProjection y := by
  have hrange : LinearMap.range ((toEuclideanLin A).domRestrict
      (LinearMap.ker (toEuclideanLin A))ᗮ) = LinearMap.range (toEuclideanLin A) := by
    refine le_antisymm (LinearMap.range_domRestrict_le_range _ _) ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨_, Submodule.starProjection_apply_mem _ x⟩, toEuclideanLin_starProjection A x⟩
  rw [toLpLin_mul_same, LinearMap.comp_apply, toEuclideanLin_apply_pseudoinverse]
  simp_rw [hrange]

/-- `A† y` has the least norm among the solutions of `A x = y`, in `EuclideanSpace`. -/
private lemma norm_toEuclideanLin_pseudoinverse_lt
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) {x : EuclideanSpace ℝ n} {y : EuclideanSpace ℝ m}
    (hx : toEuclideanLin A x = y) (hne : x ≠ toEuclideanLin A.pseudoinverse y) :
    ‖toEuclideanLin A.pseudoinverse y‖ < ‖x‖ := by
  set p := toEuclideanLin A.pseudoinverse y
  have hp : toEuclideanLin A p = y := by
    have h := toEuclideanLin_mul_pseudoinverse_apply A y
    rw [toLpLin_mul_same, LinearMap.comp_apply] at h
    rw [h, Submodule.starProjection_eq_self_iff]
    exact ⟨x, hx⟩
  have hker : x - p ∈ LinearMap.ker (toEuclideanLin A) := by
    rw [LinearMap.mem_ker, map_sub, hx, hp, sub_self]
  have horth : inner ℝ p (x - p) = 0 :=
    Submodule.inner_left_of_mem_orthogonal hker (toEuclideanLin_pseudoinverse_mem A y)
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [add_sub_cancel] at hpyth
  have hpos : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  nlinarith [norm_nonneg x, norm_nonneg p]

/-- `x` minimizes `‖y - A x‖` iff `A x = A A† y`, in `EuclideanSpace`. -/
private lemma isMinOn_norm_sub_toEuclideanLin_iff
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) :
    IsMinOn (fun x ↦ ‖y - toEuclideanLin A x‖) Set.univ x ↔
      toEuclideanLin A x = toEuclideanLin A (toEuclideanLin A.pseudoinverse y) := by
  set K := LinearMap.range (toEuclideanLin A)
  set p := toEuclideanLin A (toEuclideanLin A.pseudoinverse y)
  have hp : p = K.starProjection y := by
    have h := toEuclideanLin_mul_pseudoinverse_apply A y
    rwa [toLpLin_mul_same, LinearMap.comp_apply] at h
  have key : ∀ z, ‖y - toEuclideanLin A z‖ ^ 2 = ‖y - p‖ ^ 2 + ‖p - toEuclideanLin A z‖ ^ 2 := by
    intro z
    have h1 : y - p ∈ Kᗮ := hp ▸ Submodule.sub_starProjection_mem_orthogonal y
    have h2 : p - toEuclideanLin A z ∈ K :=
      sub_mem (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ z)
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (y - p)
      (p - toEuclideanLin A z) (Submodule.inner_left_of_mem_orthogonal h2 h1)
    rw [sub_add_sub_cancel] at h
    simpa only [sq] using h
  rw [isMinOn_univ_iff]
  constructor
  · intro h
    have h3 : ‖y - toEuclideanLin A x‖ ≤ ‖y - p‖ := h (toEuclideanLin A.pseudoinverse y)
    have h4 := key x
    have h5 : ‖p - toEuclideanLin A x‖ = 0 := by
      nlinarith [norm_nonneg (y - toEuclideanLin A x), norm_nonneg (y - p),
        norm_nonneg (p - toEuclideanLin A x)]
    rw [norm_eq_zero, sub_eq_zero] at h5
    exact h5.symm
  · intro hx z
    change ‖y - toEuclideanLin A x‖ ≤ ‖y - toEuclideanLin A z‖
    rw [hx]
    nlinarith [norm_nonneg (y - p), norm_nonneg (y - toEuclideanLin A z),
      sq_nonneg ‖p - toEuclideanLin A z‖, key z]

/-- **The projection matrix**: the residual `y - A A⁺ y` is orthogonal to the range of `A`, so
`A A⁺ y` is the orthogonal projection of `y` onto the range of `A`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 3.3. -/
@[blueprint "lem:sub-mul-pseudoinverse-mulVec-dotProduct-mulVec"
  (title := "The projection matrix")
  (latexEnv := "lemma")
  (statement := /-- For a real matrix $A$ with Moore--Penrose pseudoinverse $A^{\dagger}$
    (\cref{def:pseudoinverse}) and every $y$, the residual $y - A A^{\dagger} y$ is orthogonal to
    $\operatorname{im}(A)$: $(y - A A^{\dagger} y)^{\mathsf T} A x = 0$ for every $x$. So
    $A A^{\dagger} y$ is the orthogonal projection of $y$ onto $\operatorname{im}(A)$. For $A$ of
    full column rank, $A A^{\dagger} = A (A^{\mathsf T} A)^{-1} A^{\mathsf T}$
    (\cref{cor:pseudoinverse-eq-inv-mul-transpose}).

    Reference: Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter}
    (1st ed.), Corollary 3.3.
  -/)
  (proof := /-- By definition $A A^{\dagger} y$ is the orthogonal projection of $y$ onto the
    image of $A$ restricted to $\ker(A)^{\perp}$, and that image is all of
    $\operatorname{im}(A)$: $A x = A \Pi x$ for $\Pi$ the orthogonal projection onto
    $\ker(A)^{\perp}$. The residual of an orthogonal projection is orthogonal to the
    subspace. -/)]
theorem sub_mul_pseudoinverse_mulVec_dotProduct_mulVec
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (y : m → ℝ) (x : n → ℝ) :
    (y - (A * A⁺) *ᵥ y) ⬝ᵥ (A *ᵥ x) = 0 := by
  have h := toEuclideanLin_mul_pseudoinverse_apply A (WithLp.toLp 2 y)
  have horth := Submodule.inner_right_of_mem_orthogonal
    (LinearMap.mem_range_self (toEuclideanLin A) (WithLp.toLp 2 x))
    (Submodule.sub_starProjection_mem_orthogonal
      (K := LinearMap.range (toEuclideanLin A)) (WithLp.toLp 2 y))
  rw [← h] at horth
  simpa [toLpLin_apply, ← WithLp.toLp_sub, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
    using horth

/-- **The pseudoinverse gives the minimum-norm solution**: if `A x = y`, then `‖A⁺ y‖₂ ≤ ‖x‖₂`,
with equality only for `x = A⁺ y`. Any rank.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 3.2. -/
@[blueprint "thm:norm-pseudoinverse-mulVec-lt"
  (title := "The pseudoinverse gives the minimum-norm solution")
  (statement := /-- Let $A \in \mathbb{R}^{m \times n}$, of any rank, with Moore--Penrose
    pseudoinverse $A^{\dagger}$ (\cref{def:pseudoinverse}), and let $Ax = y$. Then
    $x = A^{\dagger} y$ or $\|A^{\dagger} y\|_2 < \|x\|_2$: $A^{\dagger} y$ is the unique
    minimum-norm solution of $Ax = y$. For $A$ of full row rank,
    $A^{\dagger} y = A^{\mathsf T} (A A^{\mathsf T})^{-1} y$
    (\cref{cor:pseudoinverse-eq-transpose-mul-inv}).

    Reference: Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter}
    (1st ed.), Corollary 3.2.
  -/)
  (proof := /-- As $y$ lies in $\operatorname{im}(A)$, $A A^{\dagger} y = y$
    (\cref{lem:sub-mul-pseudoinverse-mulVec-dotProduct-mulVec}), so
    $x - A^{\dagger} y \in \ker(A)$, while $A^{\dagger} y \in \ker(A)^{\perp}$ by construction. By
    the Pythagorean theorem $\|x\|_2^2 = \|A^{\dagger} y\|_2^2 + \|x - A^{\dagger} y\|_2^2$, and
    the last term is positive for $x \neq A^{\dagger} y$. -/)]
theorem norm_pseudoinverse_mulVec_lt
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) {x : n → ℝ} {y : m → ℝ} (hx : A *ᵥ x = y)
    (hne : x ≠ A⁺ *ᵥ y) :
    ‖A⁺ *ᵥ y‖₂ < ‖x‖₂ := by
  exact norm_toEuclideanLin_pseudoinverse_lt A (congrArg (WithLp.toLp 2) hx)
    (fun h ↦ hne (congrArg WithLp.ofLp h))

/-- **The pseudoinverse gives a least-squares solution**: `x` minimizes `‖y - A x‖₂` if and only if
`A x = A A⁺ y`. Any rank; in particular `A⁺ y` is a minimizer.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 3.3. -/
@[blueprint "thm:isMinOn-norm-sub-mulVec-iff"
  (title := "The pseudoinverse gives a least-squares solution")
  (statement := /-- Let $A \in \mathbb{R}^{m \times n}$, of any rank, with Moore--Penrose
    pseudoinverse $A^{\dagger}$ (\cref{def:pseudoinverse}), and let $y \in \mathbb{R}^m$. Then
    $x$ minimizes $\|y - Ax\|_2$ over $\mathbb{R}^n$ if and only if $Ax = A A^{\dagger} y$. In
    particular $A^{\dagger} y$ is a minimizer.

    Reference: Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter}
    (1st ed.), Corollary 3.3.
  -/)
  (proof := /-- Let $p = A A^{\dagger} y$, the orthogonal projection of $y$ onto
    $\operatorname{im}(A)$ (\cref{lem:sub-mul-pseudoinverse-mulVec-dotProduct-mulVec}). For
    every $x$, $y - Ax = (y - p) + (p - Ax)$ with $y - p \perp \operatorname{im}(A)$ and
    $p - Ax \in \operatorname{im}(A)$, so $\|y - Ax\|_2^2 = \|y - p\|_2^2 + \|p - Ax\|_2^2$,
    which is least exactly when $Ax = p$. -/)]
theorem isMinOn_norm_sub_mulVec_iff
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (y : m → ℝ) (x : n → ℝ) :
    IsMinOn (fun x ↦ ‖y - A *ᵥ x‖₂) Set.univ x ↔ A *ᵥ x = A *ᵥ (A⁺ *ᵥ y) := by
  have h := isMinOn_norm_sub_toEuclideanLin_iff A (WithLp.toLp 2 y) (WithLp.toLp 2 x)
  rw [isMinOn_univ_iff] at h ⊢
  constructor
  · intro hmin
    exact congrArg WithLp.ofLp (h.1 fun Z ↦ hmin (WithLp.ofLp Z))
  · intro hx z
    exact h.2 (congrArg (WithLp.toLp 2) hx) (WithLp.toLp 2 z)

/-- **The least-squares solution of a full column-rank system**: for `A` of full column rank,
`A⁺ y` is the unique minimizer of `‖y - A x‖₂`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 3.3. -/
@[blueprint "cor:isMinOn-norm-sub-mulVec-iff-eq-of-rank-eq-card-cols"
  (title := "Least-squares solution of a full column-rank system")
  (statement := /-- If $A \in \mathbb{R}^{m \times n}$ has full column rank $n$, then for every
    $y \in \mathbb{R}^m$ the vector
    $A^{\dagger} y = (A^{\mathsf T} A)^{-1} A^{\mathsf T} y$
    (\cref{cor:pseudoinverse-eq-inv-mul-transpose}) is the unique minimizer of $\|y - Ax\|_2$
    over $\mathbb{R}^n$.

    Reference: Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter}
    (1st ed.), Corollary 3.3.
  -/)
  (proof := /-- By \cref{thm:isMinOn-norm-sub-mulVec-iff}, $x$ is a minimizer if and only
    if $Ax = A A^{\dagger} y$; applying $A^{\dagger}$ and using $A^{\dagger} A = I$
    (\cref{lem:pseudoinverse-mul-self-eq-one-of-rank-eq-card-cols}) this says
    $x = A^{\dagger} y$. -/)]
theorem isMinOn_norm_sub_mulVec_iff_eq_of_rank_eq_card_cols
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : A.rank = Fintype.card n)
    (y : m → ℝ) (x : n → ℝ) :
    IsMinOn (fun x ↦ ‖y - A *ᵥ x‖₂) Set.univ x ↔ x = A⁺ *ᵥ y := by
  have e : ∀ v, A⁺ *ᵥ (A *ᵥ v) = v := fun v ↦ by
    rw [mulVec_mulVec, pseudoinverse_mul_self_eq_one_of_rank_eq_card_cols hA, one_mulVec]
  rw [isMinOn_norm_sub_mulVec_iff]
  constructor
  · intro h
    calc x = A⁺ *ᵥ (A *ᵥ x) := (e x).symm
      _ = A⁺ *ᵥ y := by rw [h, e]
  · rintro rfl
    rfl

end Matrix
