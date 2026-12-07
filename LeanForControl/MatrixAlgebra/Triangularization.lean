import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Polynomial.Basic
import Architect

/-!
# Triangularization over `ℂ`

Schur's theorem: every complex square matrix is unitarily similar to an upper triangular one.
The diagonal of the triangular form lists the eigenvalues with their algebraic multiplicities
(Mathlib's `Matrix.charpoly_of_isUpperTriangular`, with the characteristic polynomial unchanged
by similarity). A real matrix is triangularized through its complexification.

Upper triangularity is Mathlib's `Matrix.IsUpperTriangular`, for a linearly ordered index type.

## Implementation notes

The proof on `Fin d` is ported from the `LinearSystems` library (`Foundations/Spectrum.lean`,
sorry-free): induction on `d`, splitting off a unit eigenvector as the first column of a unitary
matrix. Those steps are private.

Reference: standard. This file is general linear algebra and carries no control-theoretic
citation.
-/

namespace Matrix

section Fin

/-- A unitary matrix whose first column is a given eigenvector direction of `A` for `μ`. -/
private theorem exists_unitary_first_col_eigenvector {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) (μ : 𝕜) (hμ : A.charpoly.IsRoot μ) :
    ∃ W : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜, Wᴴ * W = 1 ∧ ∀ r, (A * W) r 0 = μ * W r 0 := by
  have hspec : μ ∈ spectrum 𝕜 A := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hμ
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hspec
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hspec
  have hAv : A *ᵥ v = μ • v := by
    rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hv
    exact hv.symm
  obtain ⟨x, hx⟩ : ∃ x : EuclideanSpace 𝕜 (Fin (n + 1)), WithLp.ofLp x = v :=
    ⟨WithLp.toLp 2 v, rfl⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [WithLp.ofLp_zero] at hx
    exact hv0 hx.symm
  have hw1 : ‖((‖x‖ : 𝕜))⁻¹ • x‖ = 1 := norm_smul_inv_norm hx0
  have hon : Orthonormal 𝕜 (({0} : Set (Fin (n + 1))).domRestrict
      fun _ => ((‖x‖ : 𝕜))⁻¹ • x) :=
    ⟨fun _ => hw1, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb0 : b 0 = ((‖x‖ : 𝕜))⁻¹ • x := hb 0 rfl
  have hWu := (EuclideanSpace.basisFun (Fin (n + 1)) 𝕜).toMatrix_orthonormalBasis_mem_unitary b
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hWu
  refine ⟨_, hWu, fun r => ?_⟩
  have hWr : ∀ r, (EuclideanSpace.basisFun (Fin (n + 1)) 𝕜).toBasis.toMatrix (⇑b) r 0 =
      ((‖x‖ : 𝕜))⁻¹ * v r := fun r => by
    change WithLp.ofLp (b 0) r = _
    rw [hb0, WithLp.ofLp_smul, hx]
    rfl
  have := congrFun hAv r
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
  rw [Matrix.mul_apply, hWr]
  simp only [hWr]
  calc ∑ k, A r k * (((‖x‖ : 𝕜))⁻¹ * v k) = ((‖x‖ : 𝕜))⁻¹ * ∑ k, A r k * v k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = _ := by rw [this]; ring

/-- Schur triangularization on `Fin d`: a unitary `U` with `Uᴴ A U` upper triangular. -/
private theorem schur_triangularization_fin :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
      ∃ U : Matrix (Fin n) (Fin n) ℂ, Uᴴ * U = 1 ∧ ∀ i j, j < i → (Uᴴ * A * U) i j = 0 := by
  intro n
  induction n with
  | zero =>
    intro A
    exact ⟨1, by simp, fun i => i.elim0⟩
  | succ n ih =>
    intro A
    obtain ⟨μ, hroot⟩ : ∃ μ, A.charpoly.IsRoot μ := Complex.exists_root (by
      rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]
      exact_mod_cast Nat.succ_pos n)
    obtain ⟨W, hW, hAW⟩ := exists_unitary_first_col_eigenvector A μ hroot
    set B := Wᴴ * A * W with hBdef
    have hB0 : ∀ i, B i 0 = μ * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i 0 := by
      intro i
      rw [hBdef, Matrix.mul_assoc, Matrix.mul_apply, ← hW, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by rw [hAW]; ring
    have hBs : ∀ i : Fin n, B i.succ 0 = 0 := fun i => by
      rw [hB0, one_apply_ne (Fin.succ_ne_zero i), mul_zero]
    set A' := B.submatrix Fin.succ Fin.succ with hA'
    obtain ⟨U', hU', htri⟩ := ih A'
    set V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of (vecCons (vecCons 1 0) fun i => vecCons 0 (U' i)) with hV
    have hV00 : V 0 0 = 1 := rfl
    have hV0s : ∀ j : Fin n, V 0 j.succ = 0 := fun _ => rfl
    have hVs0 : ∀ i : Fin n, V i.succ 0 = 0 := fun _ => rfl
    have hVss : ∀ i j : Fin n, V i.succ j.succ = U' i j := fun _ _ => rfl
    have hz : ∀ j : Fin n, ¬ (0 : Fin (n + 1)) = j.succ := fun j h => Fin.succ_ne_zero j h.symm
    have hVV : Vᴴ * V = 1 := by
      ext i j
      have hU'ij : ∀ i j, ∑ k, (starRingEnd ℂ) (U' k i) * U' k j = if i = j then 1 else 0 :=
        fun i j => by
          have := congrFun (congrFun hU' i) j
          simpa [Matrix.mul_apply, Matrix.one_apply] using this
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_succ, hV00, hV0s, hVs0, hVss, hU'ij,
          Matrix.one_apply, Fin.succ_ne_zero, hz]
    have hC : Wᴴ * W * V = V := by rw [hW, Matrix.one_mul]
    refine ⟨W * V, ?_, ?_⟩
    · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hC, hVV]
    have hUAU : (W * V)ᴴ * A * (W * V) = Vᴴ * B * V := by
      rw [hBdef, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hUAU]
    have hCs0 : ∀ i : Fin n, (Vᴴ * B * V) i.succ 0 = 0 := fun i => by
      simp [Matrix.mul_apply, Fin.sum_univ_succ, hV00, hV0s, hVs0, hVss, hBs]
    have hCss : ∀ i j : Fin n, (Vᴴ * B * V) i.succ j.succ = (U'ᴴ * A' * U') i j := fun i j => by
      simp [Matrix.mul_apply, Fin.sum_univ_succ, hV0s, hVss, hA']
    intro i j hij
    induction i using Fin.cases with
    | zero => exact absurd hij (Fin.not_lt_zero j)
    | succ i =>
      induction j using Fin.cases with
      | zero => exact hCs0 i
      | succ j => rw [hCss]; exact htri i j (Fin.succ_lt_succ_iff.mp hij)

end Fin

variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]

/-- **Schur triangularization.** Every complex square matrix is unitarily similar to an upper
triangular matrix: `Uᴴ A U` is upper triangular for a unitary `U`. -/
@[blueprint "thm:schur-triangularization"
  (title := "Schur triangularization")
  (statement := /-- For every $A \in \mathbb{C}^{n \times n}$, with $n$ linearly ordered, there
    is a unitary $U \in \mathbb{C}^{n \times n}$ such that $U^{*} A U$ is upper triangular. -/)
  (proof := /-- Induction on the dimension. An eigenvalue $\mu$ exists since $\mathbb{C}$ is
    algebraically closed; extend a unit eigenvector to an orthonormal basis and let $W$ be the
    unitary matrix with these columns, the eigenvector first. Then the first column of
    $W^{*} A W$ is $\mu e_1$; triangularize the lower right block by a unitary $U'$ of one size
    less, and take $U = W \operatorname{diag}(1, U')$. A general linearly ordered index set is
    reduced to $\{0, \dots, n-1\}$ by the order isomorphism, which preserves both unitarity and
    upper triangularity. -/)]
theorem schur_triangularization (A : Matrix n n ℂ) :
    ∃ U ∈ Matrix.unitaryGroup n ℂ, (star U * A * U).IsUpperTriangular := by
  set o : n ≃o Fin (Fintype.card n) := (Fintype.orderIsoFinOfCardEq n rfl).symm
  set e : n ≃ Fin (Fintype.card n) := o.toEquiv
  obtain ⟨U', hU', htri⟩ := schur_triangularization_fin _ (A.submatrix e.symm e.symm)
  refine ⟨U'.submatrix e e, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv, hU', Matrix.submatrix_one_equiv]
  · intro i j hij
    have h := htri (e i) (e j) (o.lt_iff_lt.2 hij)
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix]
    have hA : A = (A.submatrix e.symm e.symm).submatrix e e := by simp
    rw [hA, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    exact h

end Matrix
