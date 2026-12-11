/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Architect

/-!
# Kronecker products acting on vectors

The entries of `(A ⊗ B) x` for a vector `x : ι × κ → ℝ` indexed by pairs, and the two cases
`A = I` and `B = I`.  Mathlib's `Matrix.kronecker_mulVec_vec` states the action on a matrix
stacked column by column, not on a vector indexed by pairs.

* `Matrix.kronecker_mulVec_apply` — `((A ⊗ B) x)_{(i, a)} = Σⱼ A_{ij} Σ_b B_{ab} x_{(j, b)}`.
* `Matrix.kronecker_one_left_mulVec_apply` — `(I ⊗ B) x` acts by `B` on each block.
* `Matrix.kronecker_one_right_mulVec_apply` — `(A ⊗ I) x` mixes the blocks by `A`.
-/

@[expose] public section

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A Kronecker product acting on a vector indexed by pairs, block by block. -/
@[blueprint "lem:kronecker-mulVec-apply"
  (title := "Kronecker product acting on a vector")
  (latexEnv := "lemma")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$, $B \in \mathbb{R}^{d \times d}$ and
    $x \in \mathbb{R}^{n d}$, the entry $(i, a)$ of $(A \otimes B) x$ is
    $\sum_j A_{ij} \sum_b B_{ab}\, x_{(j, b)}$. -/)
  (proof := /-- Expand the matrix-vector product over the index pairs $(j, b)$. -/)]
theorem kronecker_mulVec_apply (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (x : ι × κ → ℝ)
    (i : ι) (a : κ) :
    (kroneckerMap (· * ·) A B *ᵥ x) (i, a) = ∑ j, A i j * ∑ b, B a b * x (j, b) := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

/-- `(Iₙ ⊗ B) x` acts on each block by `B`. -/
@[blueprint "lem:kronecker-one-left-mulVec-apply"
  (title := "Kronecker product with the identity on the left")
  (latexEnv := "lemma")
  (statement := /-- For $B \in \mathbb{R}^{d \times d}$ and $x \in \mathbb{R}^{n d}$, the entry
    $(i, a)$ of $(I_n \otimes B) x$ is $\sum_b B_{ab}\, x_{(i, b)}$: block $i$ of
    $(I_n \otimes B) x$ is $B x_i$. -/)
  (proof := /-- Take $A = I_n$ in \cref{lem:kronecker-mulVec-apply}. -/)]
theorem kronecker_one_left_mulVec_apply [DecidableEq ι] (B : Matrix κ κ ℝ) (x : ι × κ → ℝ)
    (i : ι) (a : κ) :
    (kroneckerMap (· * ·) (1 : Matrix ι ι ℝ) B *ᵥ x) (i, a) = ∑ b, B a b * x (i, b) := by
  simp [kronecker_mulVec_apply, Matrix.one_apply]

/-- `(A ⊗ I_d) x` mixes the blocks by `A`, coordinate by coordinate. -/
@[blueprint "lem:kronecker-one-right-mulVec-apply"
  (title := "Kronecker product with the identity on the right")
  (latexEnv := "lemma")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$ and $x \in \mathbb{R}^{n d}$, the entry
    $(i, a)$ of $(A \otimes I_d) x$ is $\sum_j A_{ij}\, x_{(j, a)}$: block $i$ of
    $(A \otimes I_d) x$ is $\sum_j A_{ij} x_j$. -/)
  (proof := /-- Take $B = I_d$ in \cref{lem:kronecker-mulVec-apply}. -/)]
theorem kronecker_one_right_mulVec_apply [DecidableEq κ] (A : Matrix ι ι ℝ) (x : ι × κ → ℝ)
    (i : ι) (a : κ) :
    (kroneckerMap (· * ·) A (1 : Matrix κ κ ℝ) *ᵥ x) (i, a) = ∑ j, A i j * x (j, a) := by
  simp [kronecker_mulVec_apply, Matrix.one_apply]

end Matrix
