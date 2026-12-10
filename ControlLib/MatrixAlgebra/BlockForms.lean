/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import ControlLib.Contraction.Norms.Defs
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Quadratic forms of block matrices

Facts on the Euclidean norm `VectorNorm.lpNorm ℝ 2` of coordinate vectors, the quadratic form
of a block matrix at a stacked vector, congruences, Lyapunov and skew-symmetric forms, and the
facts on positive semidefinite block matrices with a zero diagonal block that the Lur'e
chapter uses.  A stacked vector `[a; b]` is `Sum.elim a b`, and a matrix inequality `X ⪯ 0`
is `(-X).PosSemidef`.
-/

@[expose] public section

open Matrix

namespace Lure

variable {m n p q : ℕ}

/-- The squared ℓ² norm of a real coordinate vector is its dot product with itself. -/
@[blueprint "lem:vectorNorm-lpNorm-two-sq-eq-dotProduct"
  (title := "Squared Euclidean norm as a dot product")
  (latexEnv := "lemma")
  (statement := /-- For $v \in \mathbb{R}^m$, $\|v\|_2^2 = v^\top v$
    (\cref{def:vectorNorm-lpNorm}). -/)]
theorem _root_.VectorNorm.lpNorm_two_sq_eq_dotProduct (v : Fin m → ℝ) :
    VectorNorm.lpNorm ℝ 2 v ^ 2 = v ⬝ᵥ v := by
  rw [VectorNorm.lpNorm_two_sq]
  simp [dotProduct, pow_two]

/-- The ℓ² norm is nonnegative. -/
@[blueprint "lem:vectorNorm-lpNorm-two-nonneg"
  (title := "Nonnegativity of the Euclidean norm")
  (latexEnv := "lemma")
  (statement := /-- For $v \in \mathbb{R}^m$, $\|v\|_2 \ge 0$ (\cref{def:vectorNorm-lpNorm}). -/)]
theorem _root_.VectorNorm.lpNorm_two_nonneg (v : Fin m → ℝ) : 0 ≤ VectorNorm.lpNorm ℝ 2 v := by
  rw [VectorNorm.lpNorm_apply]
  exact norm_nonneg _

/-- The quadratic form of a block matrix at a stacked vector, block by block. -/
@[blueprint "lem:lure-dotProduct-fromBlocks-mulVec"
  (title := "Quadratic form of a block matrix")
  (latexEnv := "lemma")
  (statement := /-- For finite index sets $k$ and $l$, matrices $A \in \mathbb{R}^{k \times k}$,
    $B \in \mathbb{R}^{k \times l}$, $C \in \mathbb{R}^{l \times k}$,
    $D \in \mathbb{R}^{l \times l}$ and vectors $a \in \mathbb{R}^k$, $b \in \mathbb{R}^l$,
    \[ \begin{bmatrix} a \\ b \end{bmatrix}^\top \begin{bmatrix} A & B \\ C & D \end{bmatrix}
      \begin{bmatrix} a \\ b \end{bmatrix}
      = a^\top A a + a^\top B b + b^\top C a + b^\top D b. \] -/)]
theorem dotProduct_fromBlocks_mulVec {k l : Type*} [Fintype k] [Fintype l]
    (A : Matrix k k ℝ) (B : Matrix k l ℝ) (C : Matrix l k ℝ) (D : Matrix l l ℝ)
    (a : k → ℝ) (b : l → ℝ) :
    Sum.elim a b ⬝ᵥ (fromBlocks A B C D *ᵥ Sum.elim a b) =
      a ⬝ᵥ (A *ᵥ a) + a ⬝ᵥ (B *ᵥ b) + b ⬝ᵥ (C *ᵥ a) + b ⬝ᵥ (D *ᵥ b) := by
  rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    sumElim_dotProduct_sumElim, dotProduct_add, dotProduct_add]
  ring

/-- The increment of `(x, u) ↦ Ax + Bu` is `AΔx + BΔu`. -/
@[blueprint "lem:lure-mulVec-add-mulVec-sub"
  (title := "Increment of an affine combination")
  (latexEnv := "lemma")
  (statement := /-- For matrices $A$ and $B$ with the same number of rows and vectors $x_1, x_2$,
    $u_1, u_2$ of compatible sizes,
    \[ A x_1 + B u_1 - (A x_2 + B u_2) = A (x_1 - x_2) + B (u_1 - u_2). \] -/)]
theorem mulVec_add_mulVec_sub
    {k l r : Type*} [Fintype l] [Fintype r]
    (A : Matrix k l ℝ)
    (B : Matrix k r ℝ)
    (x₁ x₂ : l → ℝ)
    (u₁ u₂ : r → ℝ) :
    A *ᵥ x₁ + B *ᵥ u₁ - (A *ᵥ x₂ + B *ᵥ u₂) = A *ᵥ (x₁ - x₂) + B *ᵥ (u₁ - u₂) := by
  rw [mulVec_sub, mulVec_sub]
  abel

/-- A congruence leaves a quadratic form: `wᵀ (Tᵀ M T) w = (T w)ᵀ M (T w)`. -/
@[blueprint "lem:lure-dotProduct-transpose-mul-mul-mulVec"
  (title := "Quadratic form of a congruence")
  (latexEnv := "lemma")
  (statement := /-- For $T \in \mathbb{R}^{k \times l}$, $M \in \mathbb{R}^{k \times k}$ and $w \in
    \mathbb{R}^l$,
    \[ w^\top (T^\top M T) w = (T w)^\top M (T w). \] -/)]
theorem dotProduct_transpose_mul_mul_mulVec
    {k l : Type*} [Fintype k] [Fintype l]
    (T : Matrix k l ℝ)
    (M : Matrix k k ℝ)
    (w : l → ℝ) :
    w ⬝ᵥ ((Tᵀ * M * T) *ᵥ w) = (T *ᵥ w) ⬝ᵥ (M *ᵥ (T *ᵥ w)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- A congruence `Tᵀ M T` of a symmetric matrix `M` is symmetric. -/
@[blueprint "lem:lure-isSymm-transpose-mul-mul"
  (title := "Symmetry of a congruence")
  (latexEnv := "lemma")
  (statement := /-- If $M \in \mathbb{R}^{k \times k}$ is symmetric, then $T^\top M T$ is symmetric
    for every $T \in \mathbb{R}^{k \times l}$. -/)]
theorem isSymm_transpose_mul_mul
    {k l : Type*} [Fintype k]
    (T : Matrix k l ℝ)
    {M : Matrix k k ℝ}
    (hM : M.IsSymm) :
    (Tᵀ * M * T).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hM.eq, Matrix.mul_assoc]

/-- A real symmetric matrix is Hermitian. -/
@[blueprint "lem:lure-isHermitian-of-isSymm"
  (title := "Real symmetric matrices are Hermitian")
  (latexEnv := "lemma")
  (statement := /-- A real symmetric matrix is Hermitian. -/)]
theorem isHermitian_of_isSymm
    {k : Type*} {X : Matrix k k ℝ}
    (h : X.IsSymm) :
    X.IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact h

/-- A positive semidefinite block matrix with a zero lower-right block has a zero
upper-right block.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), proof of
Theorem 9.15(ii). -/
@[blueprint "ctds:thm:absolute-contractivity:corner"
  (title := "Positive semidefinite block matrix with a zero corner")
  (latexEnv := "lemma")
  (statement := /-- For finite index sets $k$, $l$ and real matrices
    $X \in \mathbb{R}^{k \times k}$, $Y \in \mathbb{R}^{k \times l}$ and
    $Z \in \mathbb{R}^{l \times k}$, if
    \[ \begin{bmatrix} X & Y \\ Z & 0 \end{bmatrix} \succeq 0, \]
    then $Y = 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    proof of Theorem~9.15 (ii). -/)]
theorem eq_zero_of_posSemidef_fromBlocks_zero
    {k l : Type*} [Finite k] [Finite l]
    {X : Matrix k k ℝ} {Y : Matrix k l ℝ} {Z : Matrix l k ℝ}
    (h : (fromBlocks X Y Z (0 : Matrix l l ℝ)).PosSemidef) :
    Y = 0 := by
  classical
  have := Fintype.ofFinite k
  have := Fintype.ofFinite l
  -- a positive semidefinite matrix is symmetric, so the lower-left block is `Yᵀ`
  have hH : (fromBlocks X Y Z (0 : Matrix l l ℝ))ᴴ = fromBlocks X Y Z (0 : Matrix l l ℝ) :=
    h.isHermitian
  have hZ : Z = Yᵀ := by
    ext j i
    have hji := congrFun (congrFun hH (Sum.inr j)) (Sum.inl i)
    rw [conjTranspose_apply, fromBlocks_apply₁₂, fromBlocks_apply₂₁, star_trivial] at hji
    rw [transpose_apply, hji]
  -- hence `bᵀ Z a = aᵀ Y b`
  have hsym : ∀ (a : k → ℝ) (b : l → ℝ), b ⬝ᵥ (Z *ᵥ a) = a ⬝ᵥ (Y *ᵥ b) := by
    intro a b
    rw [hZ, dotProduct_mulVec, vecMul_transpose]
    exact dotProduct_comm _ _
  -- the quadratic form at `[a; t b]` is `aᵀXa + 2t aᵀYb`, since the lower-right block is zero
  have hq : ∀ (a : k → ℝ) (b : l → ℝ) (t : ℝ),
      0 ≤ a ⬝ᵥ (X *ᵥ a) + 2 * t * (a ⬝ᵥ (Y *ᵥ b)) := by
    intro a b t
    have hnn := h.dotProduct_mulVec_nonneg (Sum.elim a (t • b))
    rw [star_trivial, dotProduct_fromBlocks_mulVec] at hnn
    simp only [zero_mulVec, dotProduct_zero, mulVec_smul, dotProduct_smul,
      smul_dotProduct, smul_eq_mul] at hnn
    rw [hsym a b] at hnn
    linarith
  -- the choice `t = -(q + 1) / (2s)` makes `q + 2ts = -1`
  have hcancel : ∀ q s : ℝ, s ≠ 0 → 2 * (-(q + 1) / 2 * s⁻¹) * s = -(q + 1) := by
    intro q s hs
    calc 2 * (-(q + 1) / 2 * s⁻¹) * s = -(q + 1) * (s⁻¹ * s) := by ring
      _ = -(q + 1) := by rw [inv_mul_cancel₀ hs, mul_one]
  -- an affine function of `t` that is nonnegative on `ℝ` has zero slope: `aᵀYb = 0`
  have hs : ∀ (a : k → ℝ) (b : l → ℝ), a ⬝ᵥ (Y *ᵥ b) = 0 := by
    intro a b
    by_contra hne
    have ht := hq a b (-(a ⬝ᵥ (X *ᵥ a) + 1) / 2 * (a ⬝ᵥ (Y *ᵥ b))⁻¹)
    rw [hcancel _ _ hne] at ht
    linarith
  -- evaluate at the standard basis vectors `eᵢ`, `eⱼ`
  ext i j
  have h1 := hs (fun x ↦ if x = i then (1 : ℝ) else 0) (fun y ↦ if y = j then (1 : ℝ) else 0)
  have h2 : (fun x ↦ if x = i then (1 : ℝ) else 0) ⬝ᵥ
      (Y *ᵥ fun y ↦ if y = j then (1 : ℝ) else 0) = Y i j := by
    simp [dotProduct, mulVec]
  rw [h2] at h1
  exact h1

/-- If `P ≻ 0` and `(Bv)ᵀ P (Bv) ≤ 0` for every `v`, then `B = 0`. -/
@[blueprint "lem:lure-eq-zero-of-posDef-of-form-nonpos"
  (title := "A matrix with a nonpositive weighted form vanishes")
  (latexEnv := "lemma")
  (statement := /-- If $P \in \mathbb{R}^{n \times n}$ is positive definite, $B \in
    \mathbb{R}^{n \times m}$, and $(B v)^\top P (B v) \le 0$ for every $v \in \mathbb{R}^m$, then $B
    = 0$. -/)]
theorem eq_zero_of_posDef_of_form_nonpos
    {P : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hP : P.PosDef)
    (h : ∀ v, (B *ᵥ v) ⬝ᵥ (P *ᵥ (B *ᵥ v)) ≤ 0) :
    B = 0 := by
  -- `Bv = 0` for every `v`, by positive definiteness
  have hBv : ∀ v : Fin m → ℝ, B *ᵥ v = 0 := by
    intro v
    by_contra hne
    have hpos := hP.dotProduct_mulVec_pos hne
    rw [star_trivial] at hpos
    linarith [h v]
  -- each column `B eⱼ` vanishes
  ext i j
  simpa [mulVec_single_one] using congrFun (hBv (Pi.single j 1)) i

/-- `PJ + JᵀP + 2cP` is symmetric when `P` is. -/
@[blueprint "lem:lure-isSymm-lyapunov"
  (title := "Symmetry of the Lyapunov matrix")
  (latexEnv := "lemma")
  (statement := /-- If $P \in \mathbb{R}^{n \times n}$ is symmetric, then $P J + J^\top P + 2 c P$
    is symmetric for every $J \in \mathbb{R}^{n \times n}$ and $c \in \mathbb{R}$. -/)]
theorem isSymm_lyapunov
    {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsSymm)
    (J : Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) :
    (P * J + Jᵀ * P + (2 * c) • P).IsSymm := by
  change (P * J + Jᵀ * P + (2 * c) • P)ᵀ = _
  simp only [transpose_add, transpose_mul, transpose_smul, transpose_transpose, hP.eq]
  abel

/-- The form of `PJ + JᵀP + 2cP` at `v` is `2 (Jv)ᵀPv + 2c vᵀPv`. -/
@[blueprint "lem:lure-dotProduct-lyapunov-mulVec"
  (title := "Quadratic form of the Lyapunov matrix")
  (latexEnv := "lemma")
  (statement := /-- If $P \in \mathbb{R}^{n \times n}$ is symmetric, then for every $J \in
    \mathbb{R}^{n \times n}$, $c \in \mathbb{R}$ and $v \in \mathbb{R}^n$,
    \[ v^\top (P J + J^\top P + 2 c P) v = 2 (J v)^\top P v + 2 c v^\top P v. \] -/)]
theorem dotProduct_lyapunov_mulVec
    {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsSymm)
    (J : Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ)
    (v : Fin n → ℝ) :
    v ⬝ᵥ ((P * J + Jᵀ * P + (2 * c) • P) *ᵥ v) =
      2 * ((J *ᵥ v) ⬝ᵥ (P *ᵥ v)) + 2 * c * (v ⬝ᵥ (P *ᵥ v)) := by
  rw [add_mulVec, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_add, dotProduct_smul,
    smul_eq_mul, ← mulVec_mulVec, ← mulVec_mulVec, hP.dotProduct_mulVec_comm (x := v) (y := J *ᵥ v),
    dotProduct_mulVec v Jᵀ, vecMul_transpose]
  ring

/-- For skew-symmetric `K`, `vᵀKw = -wᵀKv`. -/
@[blueprint "lem:lure-dotProduct-mulVec-of-skew"
  (title := "Antisymmetry of a skew-symmetric bilinear form")
  (latexEnv := "lemma")
  (statement := /-- If $K \in \mathbb{R}^{n \times n}$ satisfies $K^\top = -K$, then
    $v^\top K w = -w^\top K v$ for all $v, w \in \mathbb{R}^n$. -/)]
theorem dotProduct_mulVec_of_skew
    {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : Kᵀ = -K)
    (v w : Fin n → ℝ) :
    v ⬝ᵥ (K *ᵥ w) = -(w ⬝ᵥ (K *ᵥ v)) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hK, neg_mulVec, neg_dotProduct, dotProduct_comm]

/-- For skew-symmetric `K`, `vᵀKv = 0`. -/
@[blueprint "lem:lure-dotProduct-mulVec-self-of-skew"
  (title := "Skew-symmetric quadratic forms vanish")
  (latexEnv := "lemma")
  (statement := /-- If $K \in \mathbb{R}^{n \times n}$ satisfies $K^\top = -K$, then $v^\top K v =
    0$ for every $v \in \mathbb{R}^n$. -/)]
theorem dotProduct_mulVec_self_of_skew
    {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : Kᵀ = -K)
    (v : Fin n → ℝ) :
    v ⬝ᵥ (K *ᵥ v) = 0 := by
  linarith [dotProduct_mulVec_of_skew hK v v]

/-- Vectors supported on `S` and on `Sᶜ` are orthogonal. -/
@[blueprint "lem:lure-dotProduct-eq-zero-of-disjoint"
  (title := "Vectors with disjoint supports are orthogonal")
  (latexEnv := "lemma")
  (statement := /-- Let $S \subseteq \{1, \dots, n\}$. If $v \in \mathbb{R}^n$ vanishes outside $S$
    and $w \in \mathbb{R}^n$ vanishes on $S$, then $v^\top w = 0$. -/)]
theorem dotProduct_eq_zero_of_disjoint
    {S : Finset (Fin n)} {v w : Fin n → ℝ}
    (hv : ∀ i, i ∉ S → v i = 0)
    (hw : ∀ i, i ∈ S → w i = 0) :
    v ⬝ᵥ w = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by
    by_cases hi : i ∈ S
    · rw [hw i hi, mul_zero]
    · rw [hv i hi, zero_mul]

/-- A coordinate is bounded by the Euclidean norm: `|vᵢ| ≤ ‖v‖₂`. -/
@[blueprint "lem:vectorNorm-abs-apply-le-lpNorm-two"
  (title := "Coordinates are bounded by the Euclidean norm")
  (latexEnv := "lemma")
  (statement := /-- For $v \in \mathbb{R}^n$ and every index $i$, $|v_i| \le \|v\|_2$
    (\cref{def:vectorNorm-lpNorm}). -/)]
theorem _root_.VectorNorm.abs_apply_le_lpNorm_two
    (v : Fin n → ℝ)
    (i : Fin n) :
    |v i| ≤ VectorNorm.lpNorm ℝ 2 v := by
  have h : v i ^ 2 ≤ VectorNorm.lpNorm ℝ 2 v ^ 2 := by
    rw [VectorNorm.lpNorm_two_sq_eq_dotProduct, pow_two]
    exact Finset.single_le_sum (f := fun j ↦ v j * v j) (fun j _ ↦ mul_self_nonneg (v j))
      (Finset.mem_univ i)
  exact (sq_le_sq.1 h).trans_eq (abs_of_nonneg (VectorNorm.lpNorm_two_nonneg v))

/-- The Cauchy–Schwarz inequality for the Euclidean norm: `|vᵀw| ≤ ‖v‖₂ ‖w‖₂`. -/
@[blueprint "lem:vectorNorm-abs-dotProduct-le-lpNorm-two"
  (title := "Cauchy--Schwarz inequality for the Euclidean norm")
  (latexEnv := "lemma")
  (statement := /-- For $v, w \in \mathbb{R}^n$, $|v^\top w| \le \|v\|_2 \|w\|_2$
    (\cref{def:vectorNorm-lpNorm}). -/)]
theorem _root_.VectorNorm.abs_dotProduct_le_lpNorm_two
    (v w : Fin n → ℝ) :
    |v ⬝ᵥ w| ≤ VectorNorm.lpNorm ℝ 2 v * VectorNorm.lpNorm ℝ 2 w := by
  have h : (v ⬝ᵥ w) ^ 2 ≤ (VectorNorm.lpNorm ℝ 2 v * VectorNorm.lpNorm ℝ 2 w) ^ 2 := by
    rw [mul_pow, VectorNorm.lpNorm_two_sq_eq_dotProduct, VectorNorm.lpNorm_two_sq_eq_dotProduct]
    simpa [dotProduct, pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
  exact (sq_le_sq.1 h).trans_eq
    (abs_of_nonneg (mul_nonneg (VectorNorm.lpNorm_two_nonneg v) (VectorNorm.lpNorm_two_nonneg w)))

/-- The upper-left block of a symmetric block matrix is symmetric. -/
@[blueprint "lem:lure-isSymm-toBlocks11"
  (title := "Upper-left block of a symmetric block matrix")
  (latexEnv := "lemma")
  (statement := /-- If $M \in \mathbb{R}^{(k + l) \times (k + l)}$ is symmetric, then its upper-left
    block $M_{11} \in \mathbb{R}^{k \times k}$ is symmetric. -/)]
theorem isSymm_toBlocks₁₁
    {k l : Type*} {M : Matrix (k ⊕ l) (k ⊕ l) ℝ}
    (hM : M.IsSymm) :
    M.toBlocks₁₁.IsSymm :=
  IsSymm.ext fun i j ↦ hM.apply (Sum.inl i) (Sum.inl j)

/-- The form of `M` at `[a; 0]` is the form of its upper-left block at `a`. -/
@[blueprint "lem:lure-dotProduct-mulVec-sumElim-zero"
  (title := "Quadratic form at a vector with a zero block")
  (latexEnv := "lemma")
  (statement := /-- For finite index sets $k$ and $l$, $M \in \mathbb{R}^{(k + l) \times (k + l)}$
    with upper-left block $M_{11}$, and $a \in \mathbb{R}^k$,
    \[ \begin{bmatrix} a \\ 0 \end{bmatrix}^\top M \begin{bmatrix} a \\ 0 \end{bmatrix}
      = a^\top M_{11} a. \] -/)]
theorem dotProduct_mulVec_sumElim_zero
    {k l : Type*} [Fintype k] [Fintype l]
    (M : Matrix (k ⊕ l) (k ⊕ l) ℝ)
    (a : k → ℝ) :
    Sum.elim a (0 : l → ℝ) ⬝ᵥ (M *ᵥ Sum.elim a 0) = a ⬝ᵥ (M.toBlocks₁₁ *ᵥ a) := by
  conv_lhs => rw [← fromBlocks_toBlocks M]
  rw [dotProduct_fromBlocks_mulVec]
  simp

/-- A symmetric block matrix `[X, Y; Yᵀ, 0]` is positive semidefinite if and only if
`X ⪰ 0` and `Y = 0`. -/
@[blueprint "lem:lure-posSemidef-fromBlocks-zero-iff"
  (title := "Semidefinite block matrices with a zero diagonal block")
  (latexEnv := "lemma")
  (statement := /-- For finite index sets $k$ and $l$, a symmetric $X \in \mathbb{R}^{k \times k}$
    and $Y \in \mathbb{R}^{k \times l}$,
    \[ \begin{bmatrix} X & Y \\ Y^\top & 0 \end{bmatrix} \succeq 0
      \quad \Longleftrightarrow \quad X \succeq 0 \text{ and } Y = 0. \] -/)]
theorem posSemidef_fromBlocks_zero_iff
    {k l : Type*} [Finite k] [Finite l]
    {X : Matrix k k ℝ} {Y : Matrix k l ℝ}
    (hX : X.IsSymm) :
    (fromBlocks X Y Yᵀ (0 : Matrix l l ℝ)).PosSemidef ↔ X.PosSemidef ∧ Y = 0 := by
  have := Fintype.ofFinite k
  have := Fintype.ofFinite l
  refine ⟨fun h ↦ ⟨h.submatrix Sum.inl, eq_zero_of_posSemidef_fromBlocks_zero h⟩, ?_⟩
  rintro ⟨hX', rfl⟩
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_of_isSymm (IsSymm.fromBlocks hX (by simp) (by simp [IsSymm]))) fun v ↦ ?_
  rw [← Sum.elim_comp_inl_inr v, star_trivial, dotProduct_fromBlocks_mulVec]
  simpa using hX'.dotProduct_mulVec_nonneg (v ∘ Sum.inl)

/-- A real vector has a nonnegative squared Euclidean norm `vᵀv`. -/
@[blueprint "lem:lure-dotProduct-self-nonneg-real"
  (title := "Nonnegativity of the squared norm")
  (latexEnv := "lemma")
  (statement := /-- For a finite index set $k$ and $v \in \mathbb{R}^k$, $v^\top v \ge 0$. -/)]
theorem dotProduct_self_nonneg_real
    {k : Type*} [Fintype k]
    (v : k → ℝ) :
    0 ≤ v ⬝ᵥ v := by
  simpa using dotProduct_star_self_nonneg v

/-- A nonzero real vector has a positive squared Euclidean norm `vᵀv`. -/
@[blueprint "lem:lure-dotProduct-self-pos-real"
  (title := "Positivity of the squared norm")
  (latexEnv := "lemma")
  (statement := /-- For a finite index set $k$ and a nonzero $v \in \mathbb{R}^k$, $v^\top v > 0$.
    -/)]
theorem dotProduct_self_pos_real
    {k : Type*} [Fintype k]
    {v : k → ℝ}
    (hv : v ≠ 0) :
    0 < v ⬝ᵥ v :=
  (dotProduct_self_nonneg_real v).lt_of_ne fun h ↦ hv (dotProduct_self_eq_zero.1 h.symm)

/-- Moving `Fᵀ` across a symmetric form: `uᵀFᵀPw = wᵀPFu` for `P = Pᵀ`. -/
@[blueprint "lem:lure-dotProduct-transpose-mulVec-mulVec"
  (title := "Moving a transpose across a symmetric form")
  (latexEnv := "lemma")
  (statement := /-- If $P \in \mathbb{R}^{n \times n}$ is symmetric, then for every $F \in
    \mathbb{R}^{n \times n}$ and $u, w \in \mathbb{R}^n$,
    \[ u^\top F^\top P w = w^\top P F u. \] -/)]
theorem dotProduct_transpose_mulVec_mulVec
    {P F : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsSymm)
    (u w : Fin n → ℝ) :
    u ⬝ᵥ (Fᵀ *ᵥ (P *ᵥ w)) = w ⬝ᵥ (P *ᵥ (F *ᵥ u)) := by
  rw [dotProduct_mulVec u Fᵀ, vecMul_transpose, hP.dotProduct_mulVec_comm]

/-- Moving a transpose across the dot product: `aᵀ (Eᵀ b) = (E a)ᵀ b`. -/
@[blueprint "lem:lure-dotProduct-transpose-mulVec-left"
  (title := "Moving a transpose across the dot product")
  (latexEnv := "lemma")
  (statement := /-- For $E \in \mathbb{R}^{k \times l}$, $a \in \mathbb{R}^l$ and $b \in
    \mathbb{R}^k$, $a^\top (E^\top b) = (E a)^\top b$. -/)]
theorem dotProduct_transpose_mulVec_left
    {k l : Type*} [Fintype k] [Fintype l]
    (E : Matrix k l ℝ)
    (a : l → ℝ)
    (b : k → ℝ) :
    a ⬝ᵥ (Eᵀ *ᵥ b) = (E *ᵥ a) ⬝ᵥ b := by
  rw [dotProduct_mulVec, vecMul_transpose]

/-- A quadratic form is homogeneous of degree two: `(sz)ᵀ Θ (sz) = s² zᵀΘz`. -/
@[blueprint "lem:lure-smul-dotProduct-mulVec-smul"
  (title := "Homogeneity of a quadratic form")
  (latexEnv := "lemma")
  (statement := /-- For a finite index set $\iota$, $\Theta \in \mathbb{R}^{\iota \times \iota}$,
    $s \in \mathbb{R}$ and $z \in \mathbb{R}^\iota$,
    \[ (s z)^\top \Theta (s z) = s^2\, z^\top \Theta z. \] -/)
  (proof := /-- Pull the scalar $s$ out of both factors of the bilinear expression. -/)]
theorem smul_dotProduct_mulVec_smul
    {ι : Type*} [Fintype ι]
    (Θ : Matrix ι ι ℝ)
    (s : ℝ)
    (z : ι → ℝ) :
    (s • z) ⬝ᵥ (Θ *ᵥ (s • z)) = s ^ 2 * (z ⬝ᵥ (Θ *ᵥ z)) := by
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- A quadratic form along the line `ε ↦ z + ε e`:
`(z + εe)ᵀ Θ (z + εe) = zᵀΘz + ε (zᵀΘe + eᵀΘz) + ε² eᵀΘe`. -/
@[blueprint "lem:lure-dotProduct-add-smul-mulVec-add-smul"
  (title := "Quadratic form along a line")
  (latexEnv := "lemma")
  (statement := /-- For a finite index set $\iota$, $\Theta \in \mathbb{R}^{\iota \times \iota}$,
    $z, e \in \mathbb{R}^\iota$ and $\varepsilon \in \mathbb{R}$,
    \[ (z + \varepsilon e)^\top \Theta (z + \varepsilon e) = z^\top \Theta z
      + \varepsilon \bigl(z^\top \Theta e + e^\top \Theta z\bigr)
      + \varepsilon^2\, e^\top \Theta e. \] -/)
  (proof := /-- Expand the bilinear expression and collect the powers of $\varepsilon$. -/)]
theorem dotProduct_add_smul_mulVec_add_smul
    {ι : Type*} [Fintype ι]
    (Θ : Matrix ι ι ℝ)
    (z e : ι → ℝ)
    (ε : ℝ) :
    (z + ε • e) ⬝ᵥ (Θ *ᵥ (z + ε • e)) =
      z ⬝ᵥ (Θ *ᵥ z) + ε * (z ⬝ᵥ (Θ *ᵥ e) + e ⬝ᵥ (Θ *ᵥ z)) + ε ^ 2 * (e ⬝ᵥ (Θ *ᵥ e)) := by
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  ring

/-- The form of `[X Y]ᵀ R [X Y] - diag(ρ² S, 0)` at `[a; b]` is
`(Xa + Yb)ᵀ R (Xa + Yb) - ρ² aᵀ S a`. -/
@[blueprint "lem:lure-dotProduct-metricMatrix-mulVec"
  (title := "Quadratic form of a congruence minus a diagonal block")
  (latexEnv := "lemma")
  (statement := /-- For $\rho \in \mathbb{R}$, $R, S, X \in \mathbb{R}^{n \times n}$,
    $Y \in \mathbb{R}^{n \times q}$, $a \in \mathbb{R}^n$ and $b \in \mathbb{R}^q$,
    \[ \begin{bmatrix} a \\ b \end{bmatrix}^\top
      \left( \begin{bmatrix} X & Y \end{bmatrix}^\top R \begin{bmatrix} X & Y \end{bmatrix}
      - \begin{bmatrix} \rho^2 S & 0 \\ 0 & 0 \end{bmatrix} \right)
      \begin{bmatrix} a \\ b \end{bmatrix}
      = (X a + Y b)^\top R (X a + Y b) - \rho^2\, a^\top S a. \] -/)
  (proof := /-- Expand the block form (\cref{lem:lure-dotProduct-fromBlocks-mulVec}) and move
    each transpose across the dot product, $a^\top (X^\top R Y) b = (X a)^\top R (Y b)$. -/)]
theorem dotProduct_metricMatrix_mulVec (ρ : ℝ) (R S X : Matrix (Fin n) (Fin n) ℝ)
    (Y : Matrix (Fin n) (Fin q) ℝ) (a : Fin n → ℝ) (b : Fin q → ℝ) :
    Sum.elim a b ⬝ᵥ
        (fromBlocks (Xᵀ * R * X - (ρ ^ 2) • S) (Xᵀ * R * Y) (Yᵀ * R * X) (Yᵀ * R * Y) *ᵥ
          Sum.elim a b) =
      (X *ᵥ a + Y *ᵥ b) ⬝ᵥ (R *ᵥ (X *ᵥ a + Y *ᵥ b)) - ρ ^ 2 * (a ⬝ᵥ (S *ᵥ a)) := by
  -- `aᵀ (Xᵀ R Y) b = (X a)ᵀ R (Y b)`
  have key : ∀ (r s : ℕ) (X : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin n) (Fin s) ℝ)
      (a : Fin r → ℝ) (b : Fin s → ℝ),
      a ⬝ᵥ ((Xᵀ * R * Y) *ᵥ b) = (X *ᵥ a) ⬝ᵥ (R *ᵥ (Y *ᵥ b)) := by
    intro r s X Y a b
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [dotProduct_fromBlocks_mulVec, sub_mulVec, dotProduct_sub,
    smul_mulVec, dotProduct_smul, smul_eq_mul, key, key, key, key, mulVec_add,
    add_dotProduct, dotProduct_add, dotProduct_add]
  ring

end Lure
