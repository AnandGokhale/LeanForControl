/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Eigenvector expansions for real symmetric matrices

Coordinates of real vectors in the orthonormal eigenbasis `b₁, …, bₙ` of a real symmetric
matrix `S`, written with the dot product of `ι → ℝ`: the expansion `x = Σᵢ (bᵢ ⬝ᵥ x) bᵢ`,
Parseval's identity, the eigen-coordinates of `S x`, the quadratic form `x ⬝ᵥ S x` and the
squared norm of `S x` as weighted sums of squared eigen-coordinates, the multiplicity of a
root of the characteristic polynomial as a count of eigenvalues, and the eigen-coordinates of a
vector orthogonal to an eigenvector `𝟙` of a simple eigenvalue.
-/

@[expose] public section

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}

namespace Matrix.IsHermitian

/-- Expansion in the eigenbasis: `x = Σᵢ (bᵢ ⬝ᵥ x) bᵢ`. -/
@[blueprint "lem:isHermitian-sum-eigenvectorBasis-smul"
  (title := "Expansion in an orthonormal eigenbasis")
  (latexEnv := "lemma")
  (statement := /-- Let $S \in \mathbb{R}^{n \times n}$ be symmetric with orthonormal eigenbasis
    $b_1, \dots, b_n$.  Every $x \in \mathbb{R}^n$ satisfies
    $x = \sum_i (b_i^\top x)\, b_i$. -/)
  (proof := /-- The expansion of a vector in an orthonormal basis, read through the
    identification of $\mathbb{R}^n$ with Euclidean space. -/)]
theorem sum_eigenvectorBasis_smul (hS : S.IsHermitian) (x : ι → ℝ) :
    ∑ i, (⇑(hS.eigenvectorBasis i) ⬝ᵥ x) • ⇑(hS.eigenvectorBasis i) = x := by
  have h := congrArg WithLp.ofLp ((hS.eigenvectorBasis).sum_repr' (WithLp.toLp 2 x))
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using h

/-- The eigenbasis is orthonormal for the dot product. -/
@[blueprint "lem:isHermitian-eigenvectorBasis-dotProduct"
  (title := "Orthonormality of the eigenbasis")
  (latexEnv := "lemma")
  (statement := /-- For a symmetric $S \in \mathbb{R}^{n \times n}$ with orthonormal eigenbasis
    $b_1, \dots, b_n$, $b_i^\top b_j = 1$ if $i = j$ and $b_i^\top b_j = 0$ otherwise. -/)
  (proof := /-- The Euclidean inner product of two real vectors is their dot product. -/)]
theorem eigenvectorBasis_dotProduct (hS : S.IsHermitian) (i j : ι) :
    ⇑(hS.eigenvectorBasis i) ⬝ᵥ ⇑(hS.eigenvectorBasis j) = if i = j then 1 else 0 := by
  have h := (hS.eigenvectorBasis).inner_eq_ite i j
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  simpa [dotProduct_comm] using h

/-- Parseval: `x ⬝ᵥ y = Σᵢ (bᵢ ⬝ᵥ x) (bᵢ ⬝ᵥ y)`. -/
@[blueprint "lem:isHermitian-dotProduct-eq-sum-eigenvectorBasis"
  (title := "Parseval's identity in an eigenbasis")
  (latexEnv := "lemma")
  (statement := /-- For a symmetric $S \in \mathbb{R}^{n \times n}$ with orthonormal eigenbasis
    $b_1, \dots, b_n$ and all $x, y \in \mathbb{R}^n$,
    $x^\top y = \sum_i (b_i^\top x)(b_i^\top y)$. -/)
  (proof := /-- Expand $x$ in the eigenbasis
    (\cref{lem:isHermitian-sum-eigenvectorBasis-smul}) and distribute the dot product. -/)]
theorem dotProduct_eq_sum_eigenvectorBasis (hS : S.IsHermitian) (x y : ι → ℝ) :
    x ⬝ᵥ y = ∑ i, (⇑(hS.eigenvectorBasis i) ⬝ᵥ x) * (⇑(hS.eigenvectorBasis i) ⬝ᵥ y) := by
  conv_lhs => rw [← hS.sum_eigenvectorBasis_smul x]
  simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul]

/-- The eigen-coordinates of `S x`: `bᵢ ⬝ᵥ (S x) = λᵢ (bᵢ ⬝ᵥ x)`. -/
@[blueprint "lem:isHermitian-eigenvectorBasis-dotProduct-mulVec"
  (title := "Eigen-coordinates of a matrix-vector product")
  (latexEnv := "lemma")
  (statement := /-- For a symmetric $S \in \mathbb{R}^{n \times n}$ with orthonormal eigenbasis
    $b_1, \dots, b_n$ and eigenvalues $\lambda_1, \dots, \lambda_n$,
    $b_i^\top S x = \lambda_i\, b_i^\top x$ for every $x \in \mathbb{R}^n$. -/)
  (proof := /-- By symmetry, $b_i^\top S x = x^\top S b_i = \lambda_i\, x^\top b_i$. -/)]
theorem eigenvectorBasis_dotProduct_mulVec (hS : S.IsHermitian) (i : ι) (x : ι → ℝ) :
    ⇑(hS.eigenvectorBasis i) ⬝ᵥ (S *ᵥ x) =
      hS.eigenvalues i * (⇑(hS.eigenvectorBasis i) ⬝ᵥ x) := by
  rw [hS.isSymm.dotProduct_mulVec_comm, hS.mulVec_eigenvectorBasis, dotProduct_smul,
    smul_eq_mul, dotProduct_comm x]

/-- The quadratic form in the eigenbasis: `x ⬝ᵥ (S x) = Σᵢ λᵢ (bᵢ ⬝ᵥ x)²`. -/
@[blueprint "lem:isHermitian-dotProduct-mulVec-eq-sum"
  (title := "The quadratic form in an eigenbasis")
  (latexEnv := "lemma")
  (statement := /-- For a symmetric $S \in \mathbb{R}^{n \times n}$ with orthonormal eigenbasis
    $b_1, \dots, b_n$ and eigenvalues $\lambda_1, \dots, \lambda_n$,
    $x^\top S x = \sum_i \lambda_i (b_i^\top x)^2$ for every $x \in \mathbb{R}^n$. -/)
  (proof := /-- Apply Parseval's identity
    (\cref{lem:isHermitian-dotProduct-eq-sum-eigenvectorBasis}) to $x$ and $S x$, and
    \cref{lem:isHermitian-eigenvectorBasis-dotProduct-mulVec}. -/)]
theorem dotProduct_mulVec_eq_sum (hS : S.IsHermitian) (x : ι → ℝ) :
    x ⬝ᵥ (S *ᵥ x) = ∑ i, hS.eigenvalues i * (⇑(hS.eigenvectorBasis i) ⬝ᵥ x) ^ 2 := by
  rw [hS.dotProduct_eq_sum_eigenvectorBasis]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hS.eigenvectorBasis_dotProduct_mulVec]; ring

/-- The squared norm of `S x` in the eigenbasis: `(S x) ⬝ᵥ (S x) = Σᵢ λᵢ² (bᵢ ⬝ᵥ x)²`. -/
@[blueprint "lem:isHermitian-mulVec-dotProduct-mulVec-eq-sum"
  (title := "The squared norm of a matrix-vector product in an eigenbasis")
  (latexEnv := "lemma")
  (statement := /-- For a symmetric $S \in \mathbb{R}^{n \times n}$ with orthonormal eigenbasis
    $b_1, \dots, b_n$ and eigenvalues $\lambda_1, \dots, \lambda_n$,
    $(S x)^\top (S x) = \sum_i \lambda_i^2 (b_i^\top x)^2$ for every $x \in \mathbb{R}^n$. -/)
  (proof := /-- Apply Parseval's identity
    (\cref{lem:isHermitian-dotProduct-eq-sum-eigenvectorBasis}) to $S x$ and $S x$, and
    \cref{lem:isHermitian-eigenvectorBasis-dotProduct-mulVec}. -/)]
theorem mulVec_dotProduct_mulVec_eq_sum (hS : S.IsHermitian) (x : ι → ℝ) :
    (S *ᵥ x) ⬝ᵥ (S *ᵥ x) =
      ∑ i, hS.eigenvalues i ^ 2 * (⇑(hS.eigenvectorBasis i) ⬝ᵥ x) ^ 2 := by
  rw [hS.dotProduct_eq_sum_eigenvectorBasis]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hS.eigenvectorBasis_dotProduct_mulVec]; ring

/-- Eigen-coordinates of an eigenvector: if `S w = μ w`, then `(λᵢ - μ) (bᵢ ⬝ᵥ w) = 0`. -/
@[blueprint "lem:isHermitian-sub-mul-eigenvectorBasis-dotProduct-eq-zero"
  (title := "Eigen-coordinates of an eigenvector")
  (latexEnv := "lemma")
  (statement := /-- For a symmetric $S \in \mathbb{R}^{n \times n}$ with orthonormal eigenbasis
    $b_1, \dots, b_n$ and eigenvalues $\lambda_1, \dots, \lambda_n$, if $S w = \mu w$, then
    $(\lambda_i - \mu)\, b_i^\top w = 0$ for every $i$. -/)
  (proof := /-- Both sides of \cref{lem:isHermitian-eigenvectorBasis-dotProduct-mulVec}
    with $x = w$ equal $\mu\, b_i^\top w$ and $\lambda_i\, b_i^\top w$. -/)]
theorem sub_mul_eigenvectorBasis_dotProduct_eq_zero (hS : S.IsHermitian) {μ : ℝ}
    {w : ι → ℝ} (hw : S *ᵥ w = μ • w) (i : ι) :
    (hS.eigenvalues i - μ) * (⇑(hS.eigenvectorBasis i) ⬝ᵥ w) = 0 := by
  have h := hS.eigenvectorBasis_dotProduct_mulVec i w
  rw [hw, dotProduct_smul, smul_eq_mul] at h
  linarith

/-- If no eigenvalue but `λ_{i₀}` equals `c` and `S 𝟙 = c 𝟙`, then `b_{i₀}` is orthogonal to
every `v ⊥ 𝟙`. -/
@[blueprint "lem:isHermitian-eigenvectorBasis-dotProduct-eq-zero"
  (title := "The eigenvector of a simple eigenvalue of the all-ones vector")
  (latexEnv := "lemma")
  (statement := /-- Let $S \in \mathbb{R}^{n \times n}$ be symmetric with orthonormal eigenbasis
    $b_1, \dots, b_n$ and eigenvalues $\lambda_1, \dots, \lambda_n$, let
    $S \mathbb{1}_n = c \mathbb{1}_n$, and let $\lambda_i \neq c$ for every $i \neq i_0$.  Then
    $b_{i_0}^\top v = 0$ for every $v$ with $v^\top \mathbb{1}_n = 0$. -/)
  (proof := /-- By \cref{lem:isHermitian-sub-mul-eigenvectorBasis-dotProduct-eq-zero}, the
    eigen-coordinates of $\mathbb{1}_n$ vanish off $i_0$.  Parseval's identity
    (\cref{lem:isHermitian-dotProduct-eq-sum-eigenvectorBasis}) then gives
    $v^\top \mathbb{1}_n = (b_{i_0}^\top v)(b_{i_0}^\top \mathbb{1}_n)$, and
    $b_{i_0}^\top \mathbb{1}_n \neq 0$ because $\mathbb{1}_n^\top \mathbb{1}_n = n \neq 0$. -/)]
theorem eigenvectorBasis_dotProduct_eq_zero (hS : S.IsHermitian) {c : ℝ}
    (hc : S *ᵥ 1 = c • 1) {i₀ : ι} (h : ∀ i, i ≠ i₀ → hS.eigenvalues i ≠ c) {v : ι → ℝ}
    (hv : v ⬝ᵥ 1 = 0) :
    ⇑(hS.eigenvectorBasis i₀) ⬝ᵥ v = 0 := by
  have : Nonempty ι := ⟨i₀⟩
  -- the eigen-coordinates of `𝟙` vanish off `i₀`
  have h1 : ∀ i, i ≠ i₀ → ⇑(hS.eigenvectorBasis i) ⬝ᵥ (1 : ι → ℝ) = 0 := fun i hi ↦
    (mul_eq_zero.1 (hS.sub_mul_eigenvectorBasis_dotProduct_eq_zero hc i)).resolve_left
      (sub_ne_zero.2 (h i hi))
  have hsum : ∀ x : ι → ℝ, x ⬝ᵥ 1 =
      (⇑(hS.eigenvectorBasis i₀) ⬝ᵥ x) * (⇑(hS.eigenvectorBasis i₀) ⬝ᵥ (1 : ι → ℝ)) := by
    intro x
    rw [hS.dotProduct_eq_sum_eigenvectorBasis]
    exact Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [h1 i hi, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ i₀) h)
  have hn : (1 : ι → ℝ) ⬝ᵥ 1 ≠ 0 := by
    simp [dotProduct_one, Fintype.card_ne_zero]
  rcases mul_eq_zero.1 ((hsum v).symm.trans hv) with h0 | h0
  · exact h0
  · exact absurd (by rw [hsum, h0, mul_zero]) hn

/-- The multiplicity of `c` as a root of the characteristic polynomial is the number of
eigenvalues equal to `c`. -/
@[blueprint "lem:isHermitian-rootMultiplicity-charpoly-eq-card"
  (title := "Root multiplicities of the characteristic polynomial")
  (latexEnv := "lemma")
  (statement := /-- For a symmetric $S \in \mathbb{R}^{n \times n}$ with eigenvalues
    $\lambda_1, \dots, \lambda_n$ and every $c \in \mathbb{R}$, the multiplicity of $c$ as a
    root of the characteristic polynomial of $S$ is the number of indices $k$ with
    $\lambda_k = c$. -/)
  (proof := /-- The roots of the characteristic polynomial, counted with multiplicity, are the
    eigenvalues $\lambda_1, \dots, \lambda_n$. -/)]
theorem rootMultiplicity_charpoly_eq_card (hS : S.IsHermitian) (c : ℝ) :
    S.charpoly.rootMultiplicity c = (Finset.univ.filter fun k ↦ c = hS.eigenvalues k).card := by
  rw [← Polynomial.count_roots, hS.roots_charpoly_eq_eigenvalues, Multiset.count_map]
  rfl

/-- If `c` is a simple root of the characteristic polynomial, at most one eigenvalue equals
`c`. -/
@[blueprint "lem:isHermitian-eq-of-eigenvalues-eq"
  (title := "A simple root is a single eigenvalue")
  (latexEnv := "lemma")
  (statement := /-- Let $S \in \mathbb{R}^{n \times n}$ be symmetric with eigenvalues
    $\lambda_1, \dots, \lambda_n$, and let $c$ be a simple root of its characteristic
    polynomial.  If $\lambda_i = \lambda_j = c$, then $i = j$. -/)
  (proof := /-- Exactly one index $k$ has $\lambda_k = c$, by
    \cref{lem:isHermitian-rootMultiplicity-charpoly-eq-card}. -/)]
theorem eq_of_eigenvalues_eq (hS : S.IsHermitian) {c : ℝ}
    (h : S.charpoly.rootMultiplicity c = 1) {i j : ι} (hi : hS.eigenvalues i = c)
    (hj : hS.eigenvalues j = c) :
    i = j := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 ((hS.rootMultiplicity_charpoly_eq_card c).symm.trans h)
  have hi' : i ∈ Finset.univ.filter fun k ↦ c = hS.eigenvalues k := by simp [hi]
  have hj' : j ∈ Finset.univ.filter fun k ↦ c = hS.eigenvalues k := by simp [hj]
  rw [ha, Finset.mem_singleton] at hi' hj'
  rw [hi', hj']

/-- A nonvanishing eigen-coordinate of `v ⊥ 𝟙` belongs to an eigenvalue `≠ c`, when `S 𝟙 = c 𝟙`
and `c` is a simple eigenvalue. -/
@[blueprint "lem:isHermitian-eigenvalues-ne-of-dotProduct-ne-zero"
  (title := "Eigen-coordinates on the complement of the all-ones vector")
  (latexEnv := "lemma")
  (statement := /-- Let $S \in \mathbb{R}^{n \times n}$ be symmetric with orthonormal eigenbasis
    $b_1, \dots, b_n$ and eigenvalues $\lambda_1, \dots, \lambda_n$. Let
    $S \mathbb{1}_n = c \mathbb{1}_n$, with $c$ a simple root of the characteristic polynomial
    of $S$, and let $v^\top \mathbb{1}_n = 0$. If $b_i^\top v \neq 0$, then
    $\lambda_i \neq c$. -/)
  (proof := /-- If $\lambda_i = c$, then no other eigenvalue equals $c$
    (\cref{lem:isHermitian-eq-of-eigenvalues-eq}), so $b_i^\top v = 0$
    (\cref{lem:isHermitian-eigenvectorBasis-dotProduct-eq-zero}). -/)]
theorem eigenvalues_ne_of_dotProduct_ne_zero (hS : S.IsHermitian) {c : ℝ}
    (hc : S *ᵥ 1 = c • 1) (hmult : S.charpoly.rootMultiplicity c = 1) {v : ι → ℝ}
    (hv : v ⬝ᵥ 1 = 0) {i : ι} (hi : ⇑(hS.eigenvectorBasis i) ⬝ᵥ v ≠ 0) :
    hS.eigenvalues i ≠ c := fun hic ↦
  hi (hS.eigenvectorBasis_dotProduct_eq_zero hc
    (fun _ hj hjc ↦ hj (hS.eq_of_eigenvalues_eq hmult hjc hic)) hv)

end Matrix.IsHermitian
