/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.MatrixAlgebra.Pseudoinverse
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases

/-!
# Examples: adjoints, least squares and minimum-norm solutions for matrices

Worked examples for real matrices with the Euclidean inner product:
* the two problems in the plane: the minimum-norm solution of `x₁ + x₂ = 2` and the least-squares
  solution of `x = 1, x = 3`;
* the adjoint of a matrix is its transpose, and with weighted inner products `xᵀWx'`, `yᵀVy'` it is
  `W⁻¹AᵀV`;
* the four fundamental subspaces of `A = [1 1 0; 0 1 1]`;
* the minimum-norm solution of `Ax = (1, 2)` for that `A`, through `A† = Aᵀ(AAᵀ)⁻¹`;
* fitting a line to four data points, through `A† = (AᵀA)⁻¹Aᵀ`;
* identifying the impulse response of a first-order system from a Toeplitz system.

The norms are written as dot products `x ⬝ᵥ x`, the Euclidean norm squared.
-/

set_option linter.privateModule false

@[expose] public section

open Matrix

/-! ## The two problems in the plane -/

-- The solutions of `x₁ + x₂ = 2` are the points `(t, 2 - t)`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.1.
example : {x : Fin 2 → ℝ | x 0 + x 1 = 2} = Set.range (fun t : ℝ ↦ ![t, 2 - t]) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · intro h
    refine ⟨x 0, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp
      linarith
  · rintro ⟨t, rfl⟩
    simp

-- Along the line of solutions the squared norm is `2t² - 4t + 4`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.1.
example (t : ℝ) : ![t, 2 - t] ⬝ᵥ ![t, 2 - t] = 2 * t ^ 2 - 4 * t + 4 := by
  simp [dotProduct, Fin.sum_univ_two]
  ring

-- `x* = (1, 1)` is the minimum-norm solution of `x₁ + x₂ = 2`: every other solution is longer.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.1.
example (x : Fin 2 → ℝ) (hx : x 0 + x 1 = 2) (hne : x ≠ ![1, 1]) :
    (![1, 1] : Fin 2 → ℝ) ⬝ᵥ ![1, 1] < x ⬝ᵥ x := by
  have h0 : x 0 ≠ 1 := by
    intro h0
    apply hne
    ext i
    fin_cases i
    · simp [h0]
    · simp
      linarith
  have := sq_pos_of_ne_zero (sub_ne_zero.2 h0)
  simp [dotProduct, Fin.sum_univ_two]
  nlinarith

-- The null space of `x ↦ x₁ + x₂` is the line `{(t, -t)}`, and `x* = (1, 1)` is orthogonal to it.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.1.
example : {x : Fin 2 → ℝ | x 0 + x 1 = 0} = Set.range (fun t : ℝ ↦ ![t, -t]) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · intro h
    refine ⟨x 0, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp
      linarith
  · rintro ⟨t, rfl⟩
    simp

example (t : ℝ) : (![1, 1] : Fin 2 → ℝ) ⬝ᵥ ![t, -t] = 0 := by
  simp [dotProduct, Fin.sum_univ_two]

-- The system `x = 1`, `x = 3` has no solution.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.1.
example : ¬∃ x : ℝ, x = 1 ∧ x = 3 := by
  rintro ⟨x, h1, h3⟩
  linarith

-- The squared residual of `x ↦ (x, x)` against `(1, 3)` is `2x² - 8x + 10`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.1.
example (x : ℝ) :
    (![1, 3] - ![x, x] : Fin 2 → ℝ) ⬝ᵥ (![1, 3] - ![x, x]) = 2 * x ^ 2 - 8 * x + 10 := by
  simp [dotProduct, Fin.sum_univ_two]
  ring

-- The least-squares solution is `x* = 2 = (1 + 3) / 2`: every other `x` has a larger residual.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.1.
example (x : ℝ) (hx : x ≠ 2) :
    (![1, 3] - ![2, 2] : Fin 2 → ℝ) ⬝ᵥ (![1, 3] - ![2, 2]) <
      (![1, 3] - ![x, x] : Fin 2 → ℝ) ⬝ᵥ (![1, 3] - ![x, x]) := by
  have := sq_pos_of_ne_zero (sub_ne_zero.2 hx)
  simp [dotProduct, Fin.sum_univ_two]
  nlinarith

-- The residual `(1, 3) - (2, 2) = (-1, 1)` is orthogonal to the range `{(x, x)}`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.1.
example (x : ℝ) : (![1, 3] - ![2, 2] : Fin 2 → ℝ) ⬝ᵥ ![x, x] = 0 := by
  simp [dotProduct, Fin.sum_univ_two]
  ring

/-! ## The adjoint of a matrix -/

-- For the Euclidean inner products, `yᵀ(Ax) = (Aᵀy)ᵀx`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.2.
example {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    y ⬝ᵥ (A *ᵥ x) = (Aᵀ *ᵥ y) ⬝ᵥ x := by
  rw [dotProduct_mulVec, mulVec_transpose]

-- The adjoint of `x ↦ Ax` is unique: a map `A'` with `yᵀ(Ax) = (A'y)ᵀx` for all `x`, `y` is
-- `y ↦ Aᵀy`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.2.
example {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) (A' : (m → ℝ) → n → ℝ) :
    (∀ x y, y ⬝ᵥ (A *ᵥ x) = A' y ⬝ᵥ x) ↔ A' = fun y ↦ Aᵀ *ᵥ y := by
  have h1 : ∀ x y, y ⬝ᵥ (A *ᵥ x) = (Aᵀ *ᵥ y) ⬝ᵥ x := fun x y ↦ by
    rw [dotProduct_mulVec, mulVec_transpose]
  refine ⟨fun h ↦ ?_, ?_⟩
  · funext y
    have : ∀ x, (A' y - Aᵀ *ᵥ y) ⬝ᵥ x = 0 := fun x ↦ by
      rw [sub_dotProduct, ← h, h1, sub_self]
    exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 (this _))
  · rintro rfl x y
    exact h1 x y

-- In Mathlib's terms: the adjoint of the Euclidean operator of `A` is that of `Aᵀ`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.2.
example {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) : LinearMap.adjoint (toEuclideanLin A) = toEuclideanLin Aᵀ := by
  rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint]

/-! ## The adjoint for weighted inner products -/

section Weighted

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
  (W : Matrix n n ℝ) (V : Matrix m m ℝ) (A : Matrix m n ℝ)

/-- The weighted adjoint identity `⟨W⁻¹AᵀVy, x⟩_W = ⟨y, Ax⟩_V` for positive definite `W`, `V`. -/
private lemma weighted_adjoint_identity (hW : W.PosDef) (hV : V.PosDef) (x : n → ℝ) (y : m → ℝ) :
    ((W⁻¹ * Aᵀ * V) *ᵥ y) ⬝ᵥ (W *ᵥ x) = y ⬝ᵥ (V *ᵥ (A *ᵥ x)) := by
  have hWt : Wᵀ = W := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hW.1.eq
  have hVt : Vᵀ = V := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hV.1.eq
  have hdet : IsUnit W.det := isUnit_iff_ne_zero.2 hW.det_pos.ne'
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, mulVec_mulVec,
    mulVec_mulVec]
  congr 2
  rw [transpose_mul, transpose_mul, transpose_nonsing_inv, hWt, hVt, transpose_transpose,
    Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.mul_one]

-- A symmetric weight `W` gives a symmetric form `⟨x, x'⟩_W = xᵀWx'`; with `xᵀWx > 0` for `x ≠ 0`
-- it is an inner product.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.3.
example (hW : Wᵀ = W) (x x' : n → ℝ) : x ⬝ᵥ (W *ᵥ x') = x' ⬝ᵥ (W *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hW, dotProduct_comm]

example (hW : W.PosDef) (x : n → ℝ) (hx : x ≠ 0) : 0 < x ⬝ᵥ (W *ᵥ x) := by
  simpa using hW.dotProduct_mulVec_pos hx

-- For symmetric positive definite weights `W`, `V`, the map `y ↦ W⁻¹AᵀVy` is an adjoint of
-- `x ↦ Ax`: `⟨W⁻¹AᵀVy, x⟩_W = ⟨y, Ax⟩_V`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.3.
example (hW : W.PosDef) (hV : V.PosDef) (x : n → ℝ) (y : m → ℝ) :
    ((W⁻¹ * Aᵀ * V) *ᵥ y) ⬝ᵥ (W *ᵥ x) = y ⬝ᵥ (V *ᵥ (A *ᵥ x)) :=
  weighted_adjoint_identity W V A hW hV x y

-- It is the only adjoint: a map `A'` with `⟨A'y, x⟩_W = ⟨y, Ax⟩_V` for all `x`, `y` is
-- `y ↦ W⁻¹AᵀVy`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.3.
example (hW : W.PosDef) (hV : V.PosDef) (A' : (m → ℝ) → n → ℝ) :
    (∀ x y, A' y ⬝ᵥ (W *ᵥ x) = y ⬝ᵥ (V *ᵥ (A *ᵥ x))) ↔ A' = fun y ↦ (W⁻¹ * Aᵀ * V) *ᵥ y := by
  have hkey := weighted_adjoint_identity W V A hW hV
  refine ⟨fun h ↦ ?_, ?_⟩
  · funext y
    set d := A' y - (W⁻¹ * Aᵀ * V) *ᵥ y
    have hd : ∀ x, d ⬝ᵥ (W *ᵥ x) = 0 := fun x ↦ by
      rw [sub_dotProduct, h, hkey, sub_self]
    by_contra hne
    have hpos : 0 < d ⬝ᵥ (W *ᵥ d) := by
      have := hW.dotProduct_mulVec_pos (x := d) (sub_ne_zero.2 hne)
      rwa [star_trivial] at this
    exact hpos.ne' (hd d)
  · rintro rfl
    exact hkey

end Weighted

-- For `A = [1 2; 0 1]`, `W = diag(2, 1)`, `V = diag(1, 3)`: `W⁻¹ = diag(½, 1)` and the weighted
-- adjoint is `W⁻¹AᵀV = [½ 0; 2 3]`, which is not the transpose `Aᵀ = [1 0; 2 1]`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.3.
example : (!![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![1 / 2, 0; 0, 1] := by
  apply inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

example : (!![1 / 2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) * (!![1, 2; 0, 1])ᵀ * !![1, 0; 0, 3] =
    !![1 / 2, 0; 2, 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, transpose_apply, vecHead, vecTail]

example : (!![1 / 2, 0; 2, 3] : Matrix (Fin 2) (Fin 2) ℝ) ≠ (!![1, 2; 0, 1])ᵀ := by
  intro h
  have := congrFun (congrFun h 0) 0
  norm_num [transpose_apply] at this

/-! ## The four subspaces of a `2 × 3` matrix -/

section FourSubspaces

/-- `A = [1 1 0; 0 1 1]` acts by `x ↦ (x₀ + x₁, x₁ + x₂)`. -/
private lemma foursub_mulVec (x : Fin 3 → ℝ) :
    !![(1 : ℝ), 1, 0; 0, 1, 1] *ᵥ x = ![x 0 + x 1, x 1 + x 2] := by
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]

/-- `A Aᵀ = [2 1; 1 2]` for `A = [1 1 0; 0 1 1]`. -/
private lemma foursub_mul_transpose :
    !![(1 : ℝ), 1, 0; 0, 1, 1] * (!![(1 : ℝ), 1, 0; 0, 1, 1])ᵀ = !![2, 1; 1, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three]

/-- `A = [1 1 0; 0 1 1]` has rank `2`. -/
private lemma foursub_rank : (!![(1 : ℝ), 1, 0; 0, 1, 1]).rank = 2 := by
  rw [← rank_self_mul_transpose, foursub_mul_transpose]
  have hu : IsUnit (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [isUnit_iff_isUnit_det, det_fin_two_of]
    norm_num
  simp [rank_of_isUnit _ hu]

-- The null space of `A = [1 1 0; 0 1 1]` is the line spanned by `(1, -1, 1)`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.5.
example :
    LinearMap.ker (!![(1 : ℝ), 1, 0; 0, 1, 1]).mulVecLin = Submodule.span ℝ {![1, -1, 1]} := by
  ext x
  rw [LinearMap.mem_ker, mulVecLin_apply, foursub_mulVec, Submodule.mem_span_singleton]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    refine ⟨x 0, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp
      linarith
    · simp
      linarith
  · rintro ⟨a, rfl⟩
    ext i
    fin_cases i <;> simp

-- `(1, -1, 1)` is orthogonal to both rows `(1, 1, 0)`, `(0, 1, 1)`: the null space is orthogonal
-- to the range of `Aᵀ`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.5.
example : (![1, -1, 1] : Fin 3 → ℝ) ⬝ᵥ ![1, 1, 0] = 0 ∧
    (![1, -1, 1] : Fin 3 → ℝ) ⬝ᵥ ![0, 1, 1] = 0 := by
  constructor <;> simp [dotProduct, Fin.sum_univ_three]

-- The ranks: `A` has rank `2`, so its null space has dimension `3 - 2 = 1` and the range of `Aᵀ`
-- has dimension `2`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.5.
example : (!![(1 : ℝ), 1, 0; 0, 1, 1]).rank = 2 := foursub_rank

example : Module.finrank ℝ (LinearMap.ker (!![(1 : ℝ), 1, 0; 0, 1, 1]).mulVecLin) = 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (!![(1 : ℝ), 1, 0; 0, 1, 1]).mulVecLin
  rw [← rank, foursub_rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega

-- `A` is onto `ℝ²` and `Aᵀ` is one-to-one.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.5.
example : LinearMap.range (!![(1 : ℝ), 1, 0; 0, 1, 1]).mulVecLin = ⊤ := by
  refine LinearMap.range_eq_top.2 fun y ↦ ⟨![y 0, 0, y 1], ?_⟩
  rw [mulVecLin_apply, foursub_mulVec]
  ext i
  fin_cases i <;> simp

-- The Gram matrices `A Aᵀ = [2 1; 1 2]` (invertible, determinant `3`) and
-- `Aᵀ A = [1 1 0; 1 2 1; 0 1 1]`, which kills `(1, -1, 1)`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.5.
example : (!![(1 : ℝ), 1, 0; 0, 1, 1] * (!![(1 : ℝ), 1, 0; 0, 1, 1])ᵀ).det = 3 := by
  rw [foursub_mul_transpose, det_fin_two_of]
  norm_num

example : (!![(1 : ℝ), 1, 0; 0, 1, 1])ᵀ * !![(1 : ℝ), 1, 0; 0, 1, 1] =
    !![1, 1, 0; 1, 2, 1; 0, 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

example : ((!![(1 : ℝ), 1, 0; 0, 1, 1])ᵀ * !![(1 : ℝ), 1, 0; 0, 1, 1]) *ᵥ ![1, -1, 1] = 0 := by
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply,
    Fin.sum_univ_two]

-- `AᵀA` has the null space of `A` (here by Mathlib's general fact).
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.5.
example : LinearMap.ker ((!![(1 : ℝ), 1, 0; 0, 1, 1])ᵀ * !![(1 : ℝ), 1, 0; 0, 1, 1]).mulVecLin =
    LinearMap.ker (!![(1 : ℝ), 1, 0; 0, 1, 1]).mulVecLin :=
  ker_mulVecLin_transpose_mul_self _

end FourSubspaces

/-! ## A minimum-norm solution, worked -/

-- For `A = [1 1 0; 0 1 1]`, of full row rank, the pseudoinverse is `A† = Aᵀ(AAᵀ)⁻¹` with
-- `(AAᵀ)⁻¹ = ⅓[2 -1; -1 2]`, and the minimum-norm solution of `Ax = (1, 2)` is
-- `A†(1, 2) = (0, 1, 1)`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.6.
example : (!![(2 : ℝ), 1; 1, 2])⁻¹ = (1 / 3 : ℝ) • !![2, -1; -1, 2] := by
  apply inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

example : (!![(1 : ℝ), 1, 0; 0, 1, 1]).pseudoinverse *ᵥ ![1, 2] = ![0, 1, 1] := by
  have hinv : (!![(2 : ℝ), 1; 1, 2])⁻¹ = (1 / 3 : ℝ) • !![2, -1; -1, 2] := by
    apply inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  rw [pseudoinverse_eq_transpose_mul_inv (by rw [foursub_rank, Fintype.card_fin]),
    foursub_mul_transpose, hinv]
  ext i
  fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
    Matrix.mul_apply]

-- The solutions of `Ax = (1, 2)` are `x* + t(1, -1, 1)`, with squared norm `3t² + 2`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.6.
example (x : Fin 3 → ℝ) :
    !![(1 : ℝ), 1, 0; 0, 1, 1] *ᵥ x = ![1, 2] ↔ ∃ t : ℝ, x = ![0, 1, 1] + t • ![1, -1, 1] := by
  rw [foursub_mulVec]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    refine ⟨x 0, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp
      linarith
    · simp
      linarith
  · rintro ⟨t, rfl⟩
    ext i
    fin_cases i
    · norm_num
    · norm_num
      ring

example (t : ℝ) :
    (![0, 1, 1] + t • ![1, -1, 1] : Fin 3 → ℝ) ⬝ᵥ (![0, 1, 1] + t • ![1, -1, 1]) =
      3 * t ^ 2 + 2 := by
  simp [dotProduct, Fin.sum_univ_three]
  ring

-- Every other solution is longer than `x* = (0, 1, 1)`, whose squared norm is `2`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.6.
example (x : Fin 3 → ℝ) (hx : !![(1 : ℝ), 1, 0; 0, 1, 1] *ᵥ x = ![1, 2]) (hne : x ≠ ![0, 1, 1]) :
    (![0, 1, 1] : Fin 3 → ℝ) ⬝ᵥ ![0, 1, 1] < x ⬝ᵥ x := by
  rw [foursub_mulVec] at hx
  have h0 := congrFun hx 0
  have h1 := congrFun hx 1
  simp at h0 h1
  have ht : x 0 ≠ 0 := by
    intro h
    apply hne
    ext i
    fin_cases i
    · simp [h]
    · simp
      linarith
    · simp
      linarith
  have hx1 : x 1 = 1 - x 0 := by linarith
  have hx2 : x 2 = 1 + x 0 := by linarith
  have := sq_pos_of_ne_zero ht
  simp [dotProduct, Fin.sum_univ_three, hx1, hx2]
  nlinarith

/-! ## Fitting a line to data -/

section LineFit

/-- The design matrix of the line `a + bt` at the times `0, 1, 2, 3`. -/
private abbrev lineFitMatrix : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; 1, 1; 1, 2; 1, 3]

private lemma lineFit_mulVec (x : Fin 2 → ℝ) :
    lineFitMatrix *ᵥ x = ![x 0, x 0 + x 1, x 0 + 2 * x 1, x 0 + 3 * x 1] := by
  ext i
  fin_cases i <;> simp [lineFitMatrix, mulVec, dotProduct, Fin.sum_univ_two]

private lemma lineFit_transpose_mul_self : lineFitMatrixᵀ * lineFitMatrix = !![4, 6; 6, 14] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [lineFitMatrix, Matrix.mul_apply, Fin.sum_univ_four]

private lemma lineFit_rank : lineFitMatrix.rank = 2 := by
  rw [← rank_transpose_mul_self, lineFit_transpose_mul_self]
  have hu : IsUnit (!![4, 6; 6, 14] : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [isUnit_iff_isUnit_det, det_fin_two_of]
    norm_num
  simp [rank_of_isUnit _ hu]

-- The data `(0, 1), (1, 2), (2, 2), (3, 4)` lie on no line: `Ax = y` has no solution.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.8.
example : ¬∃ x : Fin 2 → ℝ, lineFitMatrix *ᵥ x = ![1, 2, 2, 4] := by
  rintro ⟨x, hx⟩
  rw [lineFit_mulVec] at hx
  have h0 := congrFun hx 0
  have h1 := congrFun hx 1
  have h2 := congrFun hx 2
  simp at h0 h1 h2
  linarith

-- The normal equations: `AᵀA = [4 6; 6 14]` and `Aᵀy = (9, 18)`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.8.
example : lineFitMatrixᵀ * lineFitMatrix = !![4, 6; 6, 14] := lineFit_transpose_mul_self

example : lineFitMatrixᵀ *ᵥ ![1, 2, 2, 4] = ![9, 18] := by
  ext i
  fin_cases i <;> norm_num [lineFitMatrix, mulVec, dotProduct, Fin.sum_univ_four]

-- The best line is `0.9 + 0.9 t`: `A†y = (AᵀA)⁻¹Aᵀy = (9/10, 9/10)`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.8.
example : lineFitMatrix.pseudoinverse *ᵥ ![1, 2, 2, 4] = ![9 / 10, 9 / 10] := by
  have hinv : (!![(4 : ℝ), 6; 6, 14])⁻¹ = (1 / 20 : ℝ) • !![14, -6; -6, 4] := by
    apply inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  rw [pseudoinverse_eq_inv_mul_transpose (by rw [lineFit_rank, Fintype.card_fin]),
    lineFit_transpose_mul_self, hinv, ← mulVec_mulVec]
  ext i
  fin_cases i <;> norm_num [lineFitMatrix, mulVec, dotProduct, Fin.sum_univ_two,
    Fin.sum_univ_four]

-- The residual `r = (1/10, 2/10, -7/10, 4/10)` is orthogonal to the columns of `A`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.8.
example :
    ![1, 2, 2, 4] - lineFitMatrix *ᵥ ![9 / 10, 9 / 10] = ![1 / 10, 2 / 10, -7 / 10, 4 / 10] := by
  rw [lineFit_mulVec]
  ext i
  fin_cases i <;> norm_num

example : lineFitMatrixᵀ *ᵥ ![1 / 10, 2 / 10, -7 / 10, 4 / 10] = 0 := by
  ext i
  fin_cases i <;> norm_num [lineFitMatrix, mulVec, dotProduct, Fin.sum_univ_four]

-- Every other line has a larger squared residual than `7/10`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.8.
example (x : Fin 2 → ℝ) (hx : x ≠ ![9 / 10, 9 / 10]) :
    (7 / 10 : ℝ) <
      (![1, 2, 2, 4] - lineFitMatrix *ᵥ x) ⬝ᵥ (![1, 2, 2, 4] - lineFitMatrix *ᵥ x) := by
  have hres : (![1, 2, 2, 4] - lineFitMatrix *ᵥ x) ⬝ᵥ (![1, 2, 2, 4] - lineFitMatrix *ᵥ x) =
      (1 - x 0) ^ 2 + (2 - x 0 - x 1) ^ 2 + (2 - x 0 - 2 * x 1) ^ 2 +
        (4 - x 0 - 3 * x 1) ^ 2 := by
    rw [lineFit_mulVec]
    simp [dotProduct, Fin.sum_univ_four]
    ring
  rw [hres]
  have hne : x 0 ≠ 9 / 10 ∨ x 1 ≠ 9 / 10 := by
    by_contra h
    rw [not_or, not_ne_iff, not_ne_iff] at h
    apply hx
    ext i
    fin_cases i <;> simp [h.1, h.2]
  have key : (1 - x 0) ^ 2 + (2 - x 0 - x 1) ^ 2 + (2 - x 0 - 2 * x 1) ^ 2 +
      (4 - x 0 - 3 * x 1) ^ 2 - 7 / 10 =
      (2 * (x 0 - 9 / 10) + 3 * (x 1 - 9 / 10)) ^ 2 + 5 * (x 1 - 9 / 10) ^ 2 := by ring
  rcases hne with h | h
  · by_cases h1 : x 1 = 9 / 10
    · have : (2 * (x 0 - 9 / 10) + 3 * (x 1 - 9 / 10)) ^ 2 > 0 := by
        rw [h1]
        have := sq_pos_of_ne_zero (sub_ne_zero.2 h)
        nlinarith
      nlinarith [sq_nonneg (x 1 - 9 / 10)]
    · have := sq_pos_of_ne_zero (sub_ne_zero.2 h1)
      nlinarith [sq_nonneg (2 * (x 0 - 9 / 10) + 3 * (x 1 - 9 / 10))]
  · have := sq_pos_of_ne_zero (sub_ne_zero.2 h)
    nlinarith [sq_nonneg (2 * (x 0 - 9 / 10) + 3 * (x 1 - 9 / 10))]

end LineFit

/-! ## Identifying a first-order system -/

section SysId

/-- The lower-triangular Toeplitz matrix of the input `u = (1, 1, 0, 1)`. -/
private abbrev sysIdMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 1, 1, 0, 0; 0, 1, 1, 0; 1, 0, 1, 1]

private lemma sysId_inv :
    sysIdMatrix⁻¹ = !![1, 0, 0, 0; -1, 1, 0, 0; 1, -1, 1, 0; -2, 1, -1, 1] := by
  apply inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [sysIdMatrix, Matrix.mul_apply, Fin.sum_univ_four]

private lemma sysId_isUnit : IsUnit sysIdMatrix := by
  refine (isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse (B := sysIdMatrix⁻¹) ?_)
  rw [sysId_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [sysIdMatrix, Matrix.mul_apply, Fin.sum_univ_four]

-- The Toeplitz matrix of `u = (1, 1, 0, 1)`: entry `(i, j)` is `u(i - j)` for `j ≤ i`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.10.
example : (Matrix.of fun i j : Fin 4 ↦ if j ≤ i then (![1, 1, 0, 1] : Fin 4 → ℝ) (i - j) else 0) =
    sysIdMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

-- The Toeplitz matrix is invertible, so least squares recovers the impulse response exactly:
-- `(UᵀU)⁻¹Uᵀy = U⁻¹y = H = (0, 1, 1/2, 1/4)`, and `H` is the only solution of `UH = y`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.10.
example : sysIdMatrix.pseudoinverse = sysIdMatrix⁻¹ := by
  have h := pseudoinverse_eq_inv_mul_transpose (A := sysIdMatrix) (by
    rw [rank_of_isUnit _ sysId_isUnit])
  have hdet : IsUnit sysIdMatrixᵀ.det := by
    rw [det_transpose]
    exact (isUnit_iff_isUnit_det _).1 sysId_isUnit
  rw [h, Matrix.mul_inv_rev, Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.mul_one]

example : sysIdMatrix⁻¹ *ᵥ ![0, 1, 3 / 2, 3 / 4] = ![0, 1, 1 / 2, 1 / 4] := by
  rw [sysId_inv]
  ext i
  fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_four]

example (h : Fin 4 → ℝ) : sysIdMatrix *ᵥ h = ![0, 1, 3 / 2, 3 / 4] ↔ h = ![0, 1, 1 / 2, 1 / 4] := by
  have hdet := (isUnit_iff_isUnit_det _).1 sysId_isUnit
  have hH : sysIdMatrix⁻¹ *ᵥ ![0, 1, 3 / 2, 3 / 4] = ![0, 1, 1 / 2, 1 / 4] := by
    rw [sysId_inv]
    ext i
    fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_four]
  constructor
  · intro hh
    rw [← hH, ← hh, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  · rintro rfl
    rw [← hH, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]

-- The impulse response `H(k) = c aᵏ⁻¹ b = 2^{-(k-1)}` for `k ≥ 1` of `x(k+1) = ½ x(k) + u(k)`,
-- `y = x`, matches the identified `H` at `k = 1, 2, 3`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.10.
example (k : ℕ) (hk : 1 ≤ k) : (1 : ℝ) * (1 / 2) ^ (k - 1) * 1 = 2 ^ (-((k : ℤ) - 1)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  push_cast
  rw [add_sub_cancel_left, _root_.zpow_neg, zpow_natCast, one_div, inv_pow]
  ring

-- The state of `x(k+1) = ½ x(k) + u(k)` from `x(0) = 0` under `u = (1, 1, 0)` is
-- `(0, 1, 3/2, 3/4)`, which is the measured output `y`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.10.
example (x : Fin 4 → ℝ) (h0 : x 0 = 0) (h1 : x 1 = 1 / 2 * x 0 + 1) (h2 : x 2 = 1 / 2 * x 1 + 1)
    (h3 : x 3 = 1 / 2 * x 2 + 0) : x = ![0, 1, 3 / 2, 3 / 4] := by
  have e1 : x 1 = 1 := by rw [h1, h0]; norm_num
  have e2 : x 2 = 3 / 2 := by rw [h2, e1]; norm_num
  have e3 : x 3 = 3 / 4 := by rw [h3, e2]; norm_num
  ext i
  fin_cases i
  exacts [h0, e1, e2, e3]

end SysId
