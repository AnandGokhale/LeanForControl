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
