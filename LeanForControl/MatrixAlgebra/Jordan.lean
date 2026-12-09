/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
public import LeanForControl.MatrixAlgebra.Exponential
public import Architect
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Jordan normal form

Jordan blocks and Jordan matrices, the Jordan normal form of a complex matrix (existence and
uniqueness of the blocks), the real Jordan form of a real matrix, semisimple eigenvalues, and the
two growth classifications they explain: `e^{tA}` is bounded on `t ≥ 0` exactly when every
eigenvalue has `Re λ ≤ 0` and those with `Re λ = 0` are semisimple, and the powers `Aᵏ` are
bounded exactly when every eigenvalue has `|λ| ≤ 1` and those with `|λ| = 1` are semisimple.

A Jordan matrix with blocks `(μ b, k b)` is laid out on an arbitrary finite index type `n` by an
equivalence `e : (Σ b, Fin (k b)) ≃ n`, so that no ordering of `n` is needed.

## Implementation notes

The existence and uniqueness proofs are ported from the `LinearSystems` library
(`Foundations/JordanForm.lean`, sorry-free): Jordan chains are linearly independent, `ℂⁿ` is the
direct sum of the generalized eigenspaces (Mathlib), and a nilpotent map has a basis of chains
(`Module.End.nilpotent_chain_basis`). The remaining steps work on `Fin d`; they are private, in
the namespace `Matrix.JordanFormProof`. The growth classifications are ported from the same
library (`Stability/LTI.lean`).

Reference: standard. This file is general linear algebra and carries no control-theoretic
citation.
-/

@[expose] public section

namespace Matrix

open Polynomial Filter Topology

/-! ### Jordan blocks -/

section JordanBlock

variable {R : Type*}

/-- The `k × k` **Jordan block** `J_k(μ)`: `μ` on the diagonal, `1` on the superdiagonal, `0`
elsewhere. -/
@[blueprint "def:jordanBlock"
  (title := "Jordan block")
  (statement := /-- The \emph{Jordan block} of size $k$ with eigenvalue $\mu$ is the $k \times k$
    matrix $J_k(\mu)$ with $\mu$ on the diagonal, $1$ on the first superdiagonal and $0$
    elsewhere: $J_k(\mu)_{ij} = \mu$ if $i = j$, $1$ if $j = i + 1$, and $0$ otherwise. -/)]
def jordanBlock [Zero R] [One R] (k : ℕ) (μ : R) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j => if i = j then μ else if (j : ℕ) = (i : ℕ) + 1 then 1 else 0

/-- The entries of the Jordan block: `μ` on the diagonal, `1` on the superdiagonal, `0`
elsewhere. -/
theorem jordanBlock_apply [Zero R] [One R] (k : ℕ) (μ : R) (i j : Fin k) :
    jordanBlock k μ i j = if i = j then μ else if (j : ℕ) = (i : ℕ) + 1 then 1 else 0 :=
  rfl

/-- The diagonal entries of the Jordan block `J_k(μ)` are `μ`. -/
@[simp]
theorem jordanBlock_apply_eq [Zero R] [One R] (k : ℕ) (μ : R) (i : Fin k) :
    jordanBlock k μ i i = μ :=
  ite_eq_left rfl

/-- The **Jordan matrix** with blocks `J_{k b}(μ b)`, `b = 0, …, q - 1`: the block diagonal matrix
`diag(J_{k 0}(μ 0), …, J_{k (q-1)}(μ (q-1)))`, laid out on `n` by the equivalence `e`. -/
@[blueprint "def:jordanMatrix"
  (title := "Jordan matrix")
  (statement := /-- Given scalars $\mu_0, \dots, \mu_{q-1}$ and sizes $k_0, \dots, k_{q-1}$,
    the \emph{Jordan matrix} is the block diagonal matrix
    $\operatorname{diag}\bigl(J_{k_0}(\mu_0), \dots, J_{k_{q-1}}(\mu_{q-1})\bigr)$ of Jordan
    blocks (\cref{def:jordanBlock}), its rows and columns labelled by a finite index set $n$
    through a bijection between $n$ and the pairs (block $b$, position $j < k_b$). -/)]
def jordanMatrix [Zero R] [One R] {n : Type*} {q : ℕ} (μ : Fin q → R) (k : Fin q → ℕ)
    (e : (Σ b, Fin (k b)) ≃ n) : Matrix n n R :=
  Matrix.reindex e e (Matrix.blockDiagonal' fun b => jordanBlock (k b) (μ b))

/-- The entries of the Jordan matrix are those of the block diagonal matrix of its Jordan blocks,
read through `e`. -/
@[simp]
theorem jordanMatrix_apply [Zero R] [One R] {n : Type*} {q : ℕ} (μ : Fin q → R)
    (k : Fin q → ℕ) (e : (Σ b, Fin (k b)) ≃ n) (s t : n) :
    jordanMatrix μ k e s t =
      Matrix.blockDiagonal' (fun b => jordanBlock (k b) (μ b)) (e.symm s) (e.symm t) :=
  rfl

/-- Powers of the nilpotent Jordan block are shifts, `(J_k(0)ʲ)_{rc} = 1` iff `c = r + j`. -/
private theorem jordanBlock_zero_pow {R : Type*} [CommRing R] (k j : ℕ) :
    (jordanBlock k (0 : R)) ^ j =
      Matrix.of fun r c : Fin k => if (c : ℕ) = r + j then 1 else 0 := by
  induction j with
  | zero =>
    ext r c
    simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
  | succ j ih =>
    ext r c
    rw [pow_succ, ih, Matrix.mul_apply]
    simp only [of_apply, jordanBlock_apply, ite_mul, one_mul, zero_mul]
    by_cases hc : (c : ℕ) = r + (j + 1)
    · rw [ite_eq_left hc, Finset.sum_eq_single ⟨r + j, by have := c.isLt; omega⟩]
      · simp [Fin.ext_iff, hc, add_assoc]
      · intro t _ ht
        rw [ite_eq_right]
        intro h
        exact ht (Fin.ext h)
      · simp
    · rw [ite_eq_right hc]
      refine Finset.sum_eq_zero fun t _ => ?_
      split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; simp_all [Fin.ext_iff]; omega)

/-- `J_k(λ) = λI + J_k(0)`. -/
private theorem jordanBlock_eq_smul_one_add {R : Type*} [CommRing R] (k : ℕ) (μ : R) :
    jordanBlock k μ = μ • (1 : Matrix (Fin k) (Fin k) R) + jordanBlock k 0 := by
  ext i j
  simp only [jordanBlock_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  split_ifs <;> simp_all

/-- `J_k(0)ʲ = 0` for `j ≥ k`. -/
private theorem jordanBlock_zero_pow_eq_zero {R : Type*} [CommRing R] (k j : ℕ) (hj : k ≤ j) :
    (jordanBlock k (0 : R)) ^ j = 0 := by
  rw [jordanBlock_zero_pow]
  ext r c
  simp only [of_apply, Matrix.zero_apply]
  rw [ite_eq_right]
  have := c.isLt
  omega

/-- Entries of `∑_{l<k} aₗ J_k(0)ˡ`, the upper triangular Toeplitz matrix with `l`th
superdiagonal `aₗ`. -/
private theorem sum_smul_jordanBlock_zero_pow_apply {R : Type*} [CommRing R] (k : ℕ) (a : ℕ → R)
    (i j : Fin k) :
    (∑ l ∈ Finset.range k, a l • (jordanBlock k (0 : R)) ^ l) i j =
      if i ≤ j then a ((j : ℕ) - i) else 0 := by
  rw [Matrix.sum_apply]
  simp only [jordanBlock_zero_pow, Matrix.smul_apply, of_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  split_ifs with hij
  · rw [Finset.sum_eq_single ((j : ℕ) - i)]
    · rw [ite_eq_left]
      rw [Fin.le_iff_val_le_val] at hij
      omega
    · intro l _ hl
      rw [ite_eq_right]
      omega
    · intro h
      exfalso
      exact h (Finset.mem_range.mpr (by omega))
  · refine Finset.sum_eq_zero fun l _ => ?_
    rw [ite_eq_right]
    rw [Fin.le_iff_val_le_val] at hij
    omega

/-- Binomial expansion `J_k(λ)ʲ = ∑_{l<k} C(j,l) λ^{j-l} J_k(0)ˡ`. -/
private theorem jordanBlock_pow_eq_sum {R : Type*} [CommRing R] (k : ℕ) (μ : R) (j : ℕ) :
    (jordanBlock k μ) ^ j = ∑ l ∈ Finset.range k,
      ((j.choose l : R) * μ ^ (j - l)) • (jordanBlock k (0 : R)) ^ l := by
  set N := jordanBlock k (0 : R)
  have hc : Commute N (μ • (1 : Matrix (Fin k) (Fin k) R)) :=
    (Commute.one_right N).smul_right μ
  rw [jordanBlock_eq_smul_one_add, add_comm, hc.add_pow]
  set F : ℕ → Matrix (Fin k) (Fin k) R := fun l => ((j.choose l : R) * μ ^ (j - l)) • N ^ l
  have hF : ∀ l, N ^ l * (μ • (1 : Matrix (Fin k) (Fin k) R)) ^ (j - l) *
      ((j.choose l : ℕ) : Matrix (Fin k) (Fin k) R) =
      F l := by
    intro l
    rw [smul_pow, one_pow, mul_smul_comm, mul_one, ← Nat.cast_comm, ← nsmul_eq_mul,
      ← Nat.cast_smul_eq_nsmul R, smul_smul]
  have hz : ∀ l, (j < l ∨ k ≤ l) → F l = 0 := by
    rintro l (hl | hl)
    · simp [F, Nat.choose_eq_zero_of_lt hl]
    · simp [F, N, jordanBlock_zero_pow_eq_zero k l hl]
  rw [Finset.sum_congr rfl fun l _ => hF l,
    Finset.sum_subset (Finset.range_subset_range.mpr (le_max_left (j + 1) k)) fun l _ hl =>
      hz l (Or.inl (by simp at hl; omega))]
  exact (Finset.sum_subset (Finset.range_subset_range.mpr (le_max_right (j + 1) k))
    fun l _ hl => hz l (Or.inr (by simpa using hl))).symm

/-- The powers of a Jordan block: `(J_k(μ)ᵐ)ᵢⱼ = C(m, j - i) μ^{m - (j - i)}` for `i ≤ j`, and
`0` below the diagonal. -/
@[blueprint "lem:pow-jordanBlock-apply"
  (title := "Powers of a Jordan block")
  (latexEnv := "lemma")
  (statement := /-- For every $m \in \mathbb{N}$ the power $J_k(\mu)^m$ of a Jordan block
    (\cref{def:jordanBlock}) is upper triangular, with entries
    \[
      \bigl(J_k(\mu)^m\bigr)_{ij} = \binom{m}{j - i} \mu^{m - (j - i)}, \qquad i \le j .
    \] -/)
  (proof := /-- Write $J_k(\mu) = \mu I + J_k(0)$; the two terms commute, and $J_k(0)^l$ is the
    shift with ones on the $l$-th superdiagonal, zero for $l \ge k$. The binomial theorem gives
    $J_k(\mu)^m = \sum_{l < k} \binom{m}{l}\mu^{m-l} J_k(0)^l$, whose $(i, j)$ entry is the term
    $l = j - i$. -/)]
theorem pow_jordanBlock_apply [CommRing R] (k : ℕ) (μ : R) (m : ℕ) (i j : Fin k) :
    (jordanBlock k μ ^ m) i j =
      if i ≤ j then ((m.choose ((j : ℕ) - i) : ℕ) : R) * μ ^ (m - ((j : ℕ) - i)) else 0 := by
  rw [jordanBlock_pow_eq_sum, sum_smul_jordanBlock_zero_pow_apply]

open scoped Matrix.Norms.Operator in
/-- The exponential of a Jordan block: `e^{t J_k(μ)} = e^{tμ} [tʲ⁻ⁱ / (j - i)!]_{i ≤ j}`. -/
@[blueprint "lem:exp-jordanBlock"
  (title := "Exponential of a Jordan block")
  (latexEnv := "lemma")
  (statement := /-- For $\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$, $\mu, t \in \mathbb{K}$ and
    a Jordan block $J_k(\mu)$ (\cref{def:jordanBlock}),
    \[
      e^{t J_k(\mu)} = e^{t\mu}\, T, \qquad
      T_{ij} = \frac{t^{j-i}}{(j-i)!} \text{ for } i \le j, \quad T_{ij} = 0 \text{ for } i > j .
    \] -/)
  (proof := /-- Split $t J_k(\mu) = t\mu I + t J_k(0)$; the two terms commute, so the exponential
    is $e^{t\mu} e^{t J_k(0)}$. Since $J_k(0)^l = 0$ for $l \ge k$, the exponential series of
    $t J_k(0)$ is the finite sum $\sum_{l < k} \frac{t^l}{l!} J_k(0)^l$, whose $(i, j)$ entry is
    $\frac{t^{j-i}}{(j-i)!}$ for $i \le j$. -/)]
theorem exp_jordanBlock {𝕂 : Type*} [RCLike 𝕂] (k : ℕ) (μ t : 𝕂) :
    NormedSpace.exp (t • jordanBlock k μ) = NormedSpace.exp (t * μ) •
      Matrix.of fun i j : Fin k =>
        if i ≤ j then t ^ ((j : ℕ) - i) / (((j : ℕ) - i).factorial : 𝕂) else 0 := by
  set N := jordanBlock k (0 : 𝕂)
  have hsplit : t • jordanBlock k μ = (t * μ) • (1 : Matrix (Fin k) (Fin k) 𝕂) + t • N := by
    rw [jordanBlock_eq_smul_one_add, smul_add, smul_smul]
  have hcomm : Commute ((t * μ) • (1 : Matrix (Fin k) (Fin k) 𝕂)) (t • N) :=
    ((Commute.one_left N).smul_left _).smul_right _
  have h1 : NormedSpace.exp ((t * μ) • (1 : Matrix (Fin k) (Fin k) 𝕂)) =
      NormedSpace.exp (t * μ) • (1 : Matrix (Fin k) (Fin k) 𝕂) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one]
    exact (NormedSpace.algebraMap_exp_comm (𝔸 := Matrix (Fin k) (Fin k) 𝕂) (t * μ)).symm
  have h2 : NormedSpace.exp (t • N) = ∑ l ∈ Finset.range k,
      ((l.factorial : 𝕂)⁻¹ * t ^ l) • N ^ l := by
    rw [NormedSpace.exp_eq_tsum 𝕂]
    dsimp only
    rw [tsum_eq_sum (s := Finset.range k)]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_pow, smul_smul]
    · intro l hl
      rw [smul_pow, jordanBlock_zero_pow_eq_zero k l (by simpa using hl), smul_zero,
        smul_zero]
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, h1, h2, smul_one_mul]
  congr 1
  ext i j
  rw [sum_smul_jordanBlock_zero_pow_apply, of_apply]
  split_ifs
  · rw [div_eq_mul_inv, mul_comm]
  · rfl

end JordanBlock

/-! ### Semisimple eigenvalues -/

section Semisimple

variable {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [Field 𝕜]

/-- An eigenvalue `μ` of `A` is **semisimple** when its geometric multiplicity (the dimension of
the eigenspace) equals its algebraic multiplicity (its multiplicity as a root of the
characteristic polynomial). It is true, as `0 = 0`, when `μ` is not an eigenvalue. -/
@[blueprint "def:isSemisimpleEigenvalue"
  (title := "Semisimple eigenvalue")
  (statement := /-- An eigenvalue $\mu$ of a square matrix $A$ is \emph{semisimple}, or
    \emph{nondefective}, if its geometric multiplicity $\dim \ker(A - \mu I)$ equals its
    algebraic multiplicity, the multiplicity of $\mu$ as a root of the characteristic polynomial
    of $A$; otherwise it is \emph{defective}. The condition holds trivially, as $0 = 0$, when
    $\mu$ is not an eigenvalue. -/)]
def IsSemisimpleEigenvalue (A : Matrix n n 𝕜) (μ : 𝕜) : Prop :=
  Module.finrank 𝕜 (Module.End.eigenspace A.mulVecLin μ) = A.charpoly.rootMultiplicity μ

/-- An eigenvalue is semisimple exactly when its generalized eigenspace is its eigenspace. -/
@[blueprint "lem:isSemisimpleEigenvalue-iff-maxGenEigenspace"
  (title := "Semisimple means no generalized eigenvectors")
  (latexEnv := "lemma")
  (statement := /-- An eigenvalue $\mu$ of $A$ is semisimple (\cref{def:isSemisimpleEigenvalue})
    if and only if its generalized eigenspace
    $\bigcup_{j} \ker (A - \mu I)^j$ equals its eigenspace $\ker(A - \mu I)$. -/)
  (proof := /-- The dimension of the generalized eigenspace is the algebraic multiplicity, and the
    eigenspace is contained in it; two nested subspaces of equal finite dimension are equal. -/)]
theorem isSemisimpleEigenvalue_iff_maxGenEigenspace (A : Matrix n n 𝕜) (μ : 𝕜) :
    IsSemisimpleEigenvalue A μ ↔
      Module.End.maxGenEigenspace A.mulVecLin μ = Module.End.eigenspace A.mulVecLin μ := by
  have h1 : A.charpoly.rootMultiplicity μ =
      Module.finrank 𝕜 (Module.End.maxGenEigenspace A.mulVecLin μ) := by
    rw [LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_mulVecLin]
  have hle : Module.End.eigenspace A.mulVecLin μ ≤ Module.End.maxGenEigenspace A.mulVecLin μ :=
    Module.End.eigenspace_le_maxGenEigenspace
  rw [IsSemisimpleEigenvalue, h1]
  exact ⟨fun h => (Submodule.eq_of_le_of_finrank_eq hle h).symm, fun h => by rw [h]⟩

/-- Semisimplicity is invariant under `A ↦ cA + dI`, `c ≠ 0`, which maps the eigenvalue `μ` to
`cμ + d`. -/
@[blueprint "lem:isSemisimpleEigenvalue-smul-add-smul-one-iff"
  (title := "Semisimplicity under scaling and shifting")
  (latexEnv := "lemma")
  (statement := /-- For a square matrix $A$, scalars $c \neq 0$, $d$ and $\mu$, the scalar
    $c\mu + d$ is a semisimple eigenvalue of $cA + dI$ (\cref{def:isSemisimpleEigenvalue}) if and
    only if $\mu$ is a semisimple eigenvalue of $A$. -/)
  (proof := /-- $(cA + dI) - (c\mu + d) I = c (A - \mu I)$, so for every $j$ the kernels of
    $\bigl((cA + dI) - (c\mu + d)I\bigr)^j = c^j (A - \mu I)^j$ and of $(A - \mu I)^j$ coincide.
    Hence the two eigenspaces ($j = 1$) and the two generalized eigenspaces ($j = n$) coincide;
    conclude with \cref{lem:isSemisimpleEigenvalue-iff-maxGenEigenspace}. -/)]
theorem isSemisimpleEigenvalue_smul_add_smul_one_iff (A : Matrix n n 𝕜) {c : 𝕜} (hc : c ≠ 0)
    (d μ : 𝕜) :
    IsSemisimpleEigenvalue (c • A + d • 1) (c * μ + d) ↔ IsSemisimpleEigenvalue A μ := by
  have hsub : (c • A + d • 1).mulVecLin - (c * μ + d) • 1 = c • (A.mulVecLin - μ • 1) := by
    rw [← Matrix.toLin'_apply', ← Matrix.toLin'_apply', map_add, map_smul, map_smul,
      Matrix.toLin'_one, ← Module.End.one_eq_id, smul_sub, add_smul, mul_smul]
    abel
  have hker : ∀ j : ℕ, LinearMap.ker (((c • A + d • 1).mulVecLin - (c * μ + d) • 1) ^ j) =
      LinearMap.ker ((A.mulVecLin - μ • 1) ^ j) := fun j => by
    rw [hsub, smul_pow, LinearMap.ker_smul _ _ (pow_ne_zero j hc)]
  rw [isSemisimpleEigenvalue_iff_maxGenEigenspace, isSemisimpleEigenvalue_iff_maxGenEigenspace,
    Module.End.maxGenEigenspace_eq_genEigenspace_finrank,
    Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.End.genEigenspace_nat,
    Module.End.genEigenspace_nat, Module.End.eigenspace_def, Module.End.eigenspace_def,
    hker, ← pow_one ((c • A + d • 1).mulVecLin - (c * μ + d) • 1), hker, pow_one]

end Semisimple

/-! ### Proof of the Jordan form

The steps below are ported from the `LinearSystems` library and work on `Fin d`. -/

namespace JordanFormProof

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The list `x₁, …, x_k` (indexed `0, …, k-1`) is a Jordan chain of length `k ≥ 1` for `μ`:
`x₁ ≠ 0`, `(A - μI)x₁ = 0` and `(A - μI)x_j = x_{j-1}` for `j = 2, …, k`. -/
private def IsJordanChain {K : Type*} [CommRing K] (A : Matrix (Fin n) (Fin n) K) (μ : K) {k : ℕ}
    (x : Fin k → Fin n → K) : Prop :=
  0 < k ∧
  (∀ i : Fin k, (i : ℕ) = 0 → x i ≠ 0 ∧ (A - μ • (1 : Matrix (Fin n) (Fin n) K)) *ᵥ x i = 0) ∧
  ∀ i j : Fin k, (j : ℕ) = (i : ℕ) + 1 → (A - μ • (1 : Matrix (Fin n) (Fin n) K)) *ᵥ x j = x i

/-- Along a chain `N x₀ = 0`, `N x_{j+1} = x_j`, one has `N^j x_j = x₀`. -/
private theorem pow_apply_chain_eq_head {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (N : V →ₗ[K] V) {k : ℕ} (x : Fin k → V)
    (hx : ∀ i j : Fin k, (j : ℕ) = (i : ℕ) + 1 → N (x j) = x i)
    (m : ℕ) (hm : m < k) : (N ^ m) (x ⟨m, hm⟩) = x ⟨0, by omega⟩ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp, hx ⟨m, by omega⟩ ⟨m + 1, hm⟩ rfl, ih]

/-- A chain `x₀ ≠ 0`, `N x₀ = 0`, `N x_{j+1} = x_j` is linearly independent. -/
private theorem linearIndependent_of_chain {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (N : V →ₗ[K] V) : ∀ {k : ℕ} (x : Fin k → V),
    (∀ i : Fin k, (i : ℕ) = 0 → x i ≠ 0 ∧ N (x i) = 0) →
    (∀ i j : Fin k, (j : ℕ) = (i : ℕ) + 1 → N (x j) = x i) → LinearIndependent K x := by
  intro k
  induction k with
  | zero => intro x _ _; exact linearIndependent_empty_type
  | succ k ih =>
    intro x h0 hs
    rw [← Fin.snoc_init_self x, linearIndependent_finSnoc]
    refine ⟨ih _ (fun i hi => h0 _ hi) (fun i j hij => hs _ _ hij), fun hmem => ?_⟩
    have hle : Submodule.span K (Set.range (Fin.init x)) ≤ LinearMap.ker (N ^ k) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change (N ^ k) (x ⟨i, by omega⟩) = 0
      have hpow : N ^ k = N ^ (k - (i + 1)) * N * N ^ (i : ℕ) := by
        rw [mul_assoc, ← pow_succ', ← pow_add]
        congr 1
        omega
      rw [hpow, mul_apply_eq_comp, mul_apply_eq_comp,
        pow_apply_chain_eq_head N x hs i (by omega), (h0 ⟨0, by omega⟩ rfl).2, map_zero]
    have h1 := hle hmem
    rw [LinearMap.mem_ker] at h1
    change (N ^ k) (x ⟨k, by omega⟩) = 0 at h1
    rw [pow_apply_chain_eq_head N x hs k (by omega)] at h1
    exact (h0 ⟨0, by omega⟩ rfl).1 h1

/-- A Jordan chain `x₁, …, x_k` is linearly independent, its span is `A`-invariant, and
`A[x₁ ⋯ x_k] = [x₁ ⋯ x_k] J_k(λ)`. -/
private theorem jordan_chain (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) {k : ℕ} (x : Fin k → Fin n → ℂ)
    (hx : IsJordanChain A μ x) :
    LinearIndependent ℂ x ∧
    (∀ y ∈ Submodule.span ℂ (Set.range x), A.mulVecLin y ∈ Submodule.span ℂ (Set.range x)) ∧
    A * Matrix.of (fun r j => x j r) = Matrix.of (fun r j => x j r) * jordanBlock k μ := by
  obtain ⟨-, h0, hs⟩ := hx
  have key : ∀ v : Fin n → ℂ,
      A *ᵥ v = μ • v + (A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ v := fun v => by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    abel
  refine ⟨linearIndependent_of_chain (A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin x
    (fun i hi => h0 i hi) (fun i j hij => hs i j hij), ?_, ?_⟩
  · have hgen : ∀ j, A *ᵥ x j ∈ Submodule.span ℂ (Set.range x) := by
      intro j
      have hN : (A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ x j ∈
          Submodule.span ℂ (Set.range x) := by
        by_cases hj : (j : ℕ) = 0
        · rw [(h0 j hj).2]
          exact zero_mem _
        · rw [hs ⟨j - 1, by omega⟩ j (by change (j : ℕ) = j - 1 + 1; omega)]
          exact Submodule.subset_span ⟨_, rfl⟩
      rw [key]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)) hN
    have hle : Submodule.span ℂ (Set.range x) ≤
        (Submodule.span ℂ (Set.range x)).comap A.mulVecLin :=
      Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hgen j)
    exact fun y hy => hle hy
  · ext r j
    have hsplit : ∀ l : Fin k, x l r * jordanBlock k μ l j =
        (if l = j then x l r * μ else 0) + (if (j : ℕ) = (l : ℕ) + 1 then x l r else 0) := by
      intro l
      rw [jordanBlock_apply]
      by_cases h1 : l = j
      · subst h1
        simp
      · by_cases h2 : (j : ℕ) = l + 1 <;> simp [h1, h2]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.of_apply, hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    change (A *ᵥ x j) r = _
    rw [key]
    by_cases hj : (j : ℕ) = 0
    · rw [(h0 j hj).2, Finset.sum_eq_zero (fun l _ => ite_eq_right (by omega))]
      simp [mul_comm]
    · rw [hs ⟨j - 1, by omega⟩ j (by change (j : ℕ) = j - 1 + 1; omega),
        Finset.sum_eq_single ⟨j - 1, by omega⟩
          (fun l _ hl => ite_eq_right (fun h => hl (Fin.ext (by simp; omega)))) (by simp),
        ite_eq_left (by change (j : ℕ) = j - 1 + 1; omega)]
      simp [mul_comm]

/-- Every invariant subspace `U` of a nilpotent `N` is spanned by chains `w, Nw, …, N^{k-1}w`
(`N^k w = 0`) whose total length is `dim U`. -/
private theorem exists_chains_span_of_nilpotent {K W : Type*} [Field K] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] (N : W →ₗ[K] W) (q : ℕ) (hN : N ^ q = 0) :
    ∀ (d : ℕ) (U : Submodule K W), Module.finrank K U = d → (∀ x ∈ U, N x ∈ U) →
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → W) (k : ι → ℕ),
      (∀ b, w b ∈ U ∧ 1 ≤ k b ∧ (N ^ k b) (w b) = 0) ∧
      Submodule.span K (Set.range fun c : (Σ b, Fin (k b)) => (N ^ (c.2 : ℕ)) (w c.1)) = U ∧
      ∑ b, k b = Module.finrank K U := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro U hd hU
  have hpowU : ∀ (e : ℕ) {x : W}, x ∈ U → (N ^ e) x ∈ U := fun e x hx => by
    rw [FunLike.coe_pow_eq_iterate]
    exact Set.MapsTo.iterate (f := N) (fun y hy => hU y hy) e hx
  by_cases hU0 : U = ⊥
  · subst hU0
    refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun b => b.elim, ?_, ?_⟩
    · rw [Set.range_eq_empty, Submodule.span_empty]
    · simp
  set U' := U.map N with hU'def
  have hU'le : U' ≤ U := Submodule.map_le_iff_le_comap.mpr (fun x hx => hU x hx)
  have hU'inv : ∀ x ∈ U', N x ∈ U' := fun x hx => Submodule.mem_map_of_mem (hU'le hx)
  have hlt : Module.finrank K U' < d := by
    rw [← hd]
    refine lt_of_le_of_ne (Submodule.finrank_mono hU'le) fun heq => hU0 ?_
    have hEq : U' = U := Submodule.eq_of_le_of_finrank_eq hU'le heq
    have hpow : ∀ j, U.map (N ^ j) = U := by
      intro j
      induction j with
      | zero => rw [pow_zero, Module.End.one_eq_id, Submodule.map_id]
      | succ j ihj => rw [pow_succ, Module.End.mul_eq_comp, Submodule.map_comp, ← hU'def, hEq, ihj]
    rw [← hpow q, hN, Submodule.map_zero]
  obtain ⟨ι', _, w', k', hw', hspan', hcard'⟩ := ih _ hlt U' rfl hU'inv
  have hli' : LinearIndependent K fun c : (Σ b, Fin (k' b)) => (N ^ (c.2 : ℕ)) (w' c.1) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hspan', Fintype.card_sigma]
    simpa using hcard'
  have hv : ∀ b, ∃ v, v ∈ U ∧ N v = w' b := fun b => Submodule.mem_map.mp (hw' b).1
  choose v hvU hvN using hv
  set g : ι' → W := fun b => (N ^ (k' b - 1)) (w' b) with hg
  have hgli : LinearIndependent K g :=
    hli'.comp (fun b => ⟨b, ⟨k' b - 1, by have := (hw' b).2.1; omega⟩⟩)
      (fun a b h => congrArg Sigma.fst h)
  set S := Submodule.span K (Set.range g) with hS
  set K0 := U ⊓ LinearMap.ker N with hK0
  have hSK0 : S ≤ K0 := by
    rw [hS, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    refine ⟨hpowU _ (hU'le (hw' b).1), ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hg]
    simp only
    rw [← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel (hw' b).2.1, (hw' b).2.2]
  obtain ⟨C', hC'⟩ := S.exists_isCompl
  set C := C' ⊓ K0 with hC
  have hSC : S ⊔ C = K0 := by
    rw [hC, ← sup_inf_assoc_of_le C' hSK0, hC'.sup_eq_top, top_inf_eq]
  have hSCbot : S ⊓ C = ⊥ :=
    eq_bot_iff.mpr (le_trans (inf_le_inf_left _ inf_le_left) hC'.inf_eq_bot.le)
  have hK0rank : Module.finrank K K0 = Fintype.card ι' + Module.finrank K C := by
    have := Submodule.finrank_sup_add_finrank_inf_eq S C
    rw [hSC, hSCbot, finrank_bot, add_zero, hS, finrank_span_eq_card hgli] at this
    exact this
  have hrn : Module.finrank K U' + Module.finrank K K0 = Module.finrank K U := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (N.domRestrict U)
    rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h1
    rw [← h1, hK0, ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  let z : Fin (Module.finrank K C) → W := fun i => (Module.finBasis K C i : W)
  have hzspan : Submodule.span K (Set.range z) = C := by
    have h1 : Set.range z = C.subtype '' Set.range (Module.finBasis K C) := by
      rw [← Set.range_comp]; rfl
    rw [h1, Submodule.span_image, (Module.finBasis K C).span_eq, Submodule.map_subtype_top]
  have hzK0 : ∀ i, z i ∈ K0 := fun i => (Module.finBasis K C i).2.2
  let w : ι' ⊕ Fin (Module.finrank K C) → W := Sum.elim v z
  let k : ι' ⊕ Fin (Module.finrank K C) → ℕ := Sum.elim (fun b => k' b + 1) fun _ => 1
  have hwU : ∀ b, w b ∈ U := by
    rintro (b | i)
    · exact hvU b
    · exact (hzK0 i).1
  refine ⟨ι' ⊕ Fin (Module.finrank K C), inferInstance, w, k, ?_, ?_, ?_⟩
  · rintro (b | i)
    · refine ⟨hvU b, Nat.le_add_left 1 _, ?_⟩
      change (N ^ (k' b + 1)) (v b) = 0
      rw [pow_succ, mul_apply_eq_comp, hvN, (hw' b).2.2]
    · refine ⟨(hzK0 i).1, le_rfl, ?_⟩
      change (N ^ 1) (z i) = 0
      rw [pow_one]
      exact (hzK0 i).2
  · set T := Submodule.span K
      (Set.range fun c : (Σ b, Fin (k b)) => (N ^ (c.2 : ℕ)) (w c.1)) with hT
    have hTU : T ≤ U := by
      rw [hT, Submodule.span_le]
      rintro _ ⟨c, rfl⟩
      exact hpowU _ (hwU c.1)
    refine le_antisymm hTU fun x hx => ?_
    have hold : U' ≤ T.map N := by
      rw [← hspan', Submodule.span_le]
      rintro _ ⟨⟨b, e⟩, rfl⟩
      refine ⟨(N ^ (e : ℕ)) (v b), Submodule.subset_span
        ⟨⟨Sum.inl b, (⟨e, Nat.lt_succ_of_lt e.2⟩ : Fin (k' b + 1))⟩, rfl⟩, ?_⟩
      simp only
      rw [← mul_apply_eq_comp, ← pow_succ', pow_succ, mul_apply_eq_comp, hvN]
    obtain ⟨y, hy, hNy⟩ := hold (Submodule.mem_map_of_mem hx)
    have hK0T : K0 ≤ T := by
      rw [← hSC]
      refine sup_le ?_ ?_
      · rw [hS, Submodule.span_le]
        rintro _ ⟨b, rfl⟩
        refine Submodule.subset_span
          ⟨⟨Sum.inl b, (⟨k' b, Nat.lt_succ_self _⟩ : Fin (k' b + 1))⟩, ?_⟩
        change (N ^ k' b) (v b) = (N ^ (k' b - 1)) (w' b)
        rw [← hvN, ← mul_apply_eq_comp, ← pow_succ, Nat.sub_add_cancel (hw' b).2.1]
      · rw [← hzspan, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        refine Submodule.subset_span ⟨⟨Sum.inr i, (0 : Fin 1)⟩, ?_⟩
        change (N ^ 0) (z i) = z i
        rw [pow_zero, one_apply_eq_self]
    have hxy : x - y ∈ K0 := ⟨U.sub_mem hx (hTU hy), by simp [LinearMap.mem_ker, hNy]⟩
    simpa using T.add_mem (hK0T hxy) hy
  · rw [Fintype.sum_sum_type]
    simp only [k, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_add_distrib, hcard', ← hrn, hK0rank]
    simp
    omega

/-- A nilpotent `N` on a finite-dimensional space has chains `N^{k-1}w, …, Nw, w`, with
`Nᵏw = 0` and `N^{k-1}w ≠ 0`, that together are linearly independent and span the space. -/
private theorem exists_chains_basis_of_isNilpotent {K W : Type*} [Field K] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] (N : W →ₗ[K] W) (hN : IsNilpotent N) :
    ∃ (p : ℕ) (w : Fin p → W) (k : Fin p → ℕ),
      (∀ b, 1 ≤ k b ∧ (N ^ k b) (w b) = 0 ∧ (N ^ (k b - 1)) (w b) ≠ 0) ∧
      LinearIndependent K (fun c : (Σ b, Fin (k b)) => (N ^ (k c.1 - 1 - c.2)) (w c.1)) ∧
      Submodule.span K
        (Set.range fun c : (Σ b, Fin (k b)) => (N ^ (k c.1 - 1 - c.2)) (w c.1)) = ⊤ := by
  obtain ⟨q, hq⟩ := hN
  obtain ⟨ι, _, w, k, hw, hspan, hcard⟩ :=
    exists_chains_span_of_nilpotent N q hq _ ⊤ rfl (fun _ _ => Submodule.mem_top)
  have hli : LinearIndependent K fun c : (Σ b, Fin (k b)) => (N ^ (c.2 : ℕ)) (w c.1) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hspan, Fintype.card_sigma]
    simpa using hcard
  let e := Fintype.equivFin ι
  let σ : (Σ b : Fin (Fintype.card ι), Fin (k (e.symm b))) ≃ Σ b : ι, Fin (k b) :=
    (Equiv.sigmaCongrRight fun b => Fin.revPerm).trans
      (Equiv.sigmaCongrLeft (β := fun b => Fin (k b)) e.symm)
  have hfam : (fun c : (Σ b : Fin (Fintype.card ι), Fin (k (e.symm b))) =>
      (N ^ (k (e.symm c.1) - 1 - c.2)) (w (e.symm c.1))) =
      (fun c : (Σ b, Fin (k b)) => (N ^ (c.2 : ℕ)) (w c.1)) ∘ σ := by
    funext c
    change (N ^ (k (e.symm c.1) - 1 - c.2)) (w (e.symm c.1)) =
      (N ^ ((Fin.rev c.2 : Fin _) : ℕ)) (w (e.symm c.1))
    rw [Fin.val_rev]
    congr 2
    omega
  refine ⟨Fintype.card ι, fun b => w (e.symm b), fun b => k (e.symm b), fun b => ?_, ?_, ?_⟩
  · refine ⟨(hw (e.symm b)).2.1, (hw (e.symm b)).2.2, ?_⟩
    have h1 := (hw (e.symm b)).2.1
    exact hli.ne_zero ⟨e.symm b, ⟨k (e.symm b) - 1, by omega⟩⟩
  · rw [hfam]
    exact hli.comp σ σ.injective
  · rw [hfam, σ.surjective.range_comp, hspan]

/-- **Jordan form of a nilpotent map.** A nilpotent endomorphism `N` of a finite-dimensional
vector space, over any field, has a basis in which its matrix is the Jordan matrix
`diag(J_{k 0}(0), …, J_{k (p-1)}(0))`, every block of positive size. -/
@[blueprint "thm:nilpotent-chain-basis"
  (title := "Jordan form of a nilpotent map")
  (statement := /-- Let $N$ be a nilpotent linear map of a finite-dimensional vector space $W$
    over a field $K$. There are sizes $k_0, \dots, k_{p-1} \ge 1$ and a basis of $W$ in which the
    matrix of $N$ is the Jordan matrix
    $\operatorname{diag}\bigl(J_{k_0}(0), \dots, J_{k_{p-1}}(0)\bigr)$
    (\cref{def:jordanMatrix}); equivalently, the basis is made of chains
    $N^{k_b - 1} w_b, \dots, N w_b, w_b$ with $N^{k_b} w_b = 0$. -/)
  (proof := /-- Induction on the dimension of an $N$-invariant subspace $U$. If $U \neq 0$, its
    image $N(U)$ is invariant and strictly smaller, since $N$ is nilpotent; by induction $N(U)$ is
    spanned by chains $w'_b, N w'_b, \dots, N^{k'_b - 1} w'_b$ of total length $\dim N(U)$. Pick
    $v_b \in U$ with $N v_b = w'_b$ and extend each chain by $v_b$. The last vectors
    $N^{k'_b - 1} w'_b$ are linearly independent and lie in $U \cap \ker N$; complete them by
    vectors $z_i$ to a basis of $U \cap \ker N$, each $z_i$ a chain of length one. The new chains
    span $U$, and their total length is $\dim N(U) + \dim (U \cap \ker N) = \dim U$ by
    rank--nullity, so they form a basis. Ordered as $N^{k_b - 1} w_b, \dots, w_b$, each chain
    vector is mapped by $N$ to the previous one and the first to $0$: the matrix of $N$ on the
    chain is $J_{k_b}(0)$. -/)]
theorem _root_.Module.End.nilpotent_chain_basis {K W : Type*} [Field K] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] (N : W →ₗ[K] W) (hN : IsNilpotent N) :
    ∃ (p : ℕ) (k : Fin p → ℕ) (B : Module.Basis (Σ b, Fin (k b)) K W),
      (∀ b, 0 < k b) ∧ LinearMap.toMatrix B B N = jordanMatrix 0 k (Equiv.refl _) := by
  classical
  obtain ⟨p, w, k, hk, hli, hsp⟩ := exists_chains_basis_of_isNilpotent N hN
  let B := Module.Basis.mk hli hsp.ge
  have hNB : ∀ c : (Σ b, Fin (k b)), N (B c) =
      if (c.2 : ℕ) = 0 then 0 else B ⟨c.1, ⟨c.2 - 1, by have := c.2.isLt; omega⟩⟩ := by
    rintro ⟨b, j⟩
    simp only [B, Module.Basis.mk_apply]
    rw [← mul_apply_eq_comp, ← pow_succ']
    split_ifs with hj
    · rw [show k b - 1 - j + 1 = k b by omega, (hk b).2.1]
    · congr 2
      omega
  refine ⟨p, k, B, fun b => (hk b).1, ?_⟩
  ext ⟨b', j'⟩ ⟨b, j⟩
  rw [LinearMap.toMatrix_apply, hNB]
  simp only [jordanMatrix_apply, Equiv.refl_symm, Equiv.refl_apply]
  by_cases hb : b' = b
  · subst hb
    rw [Matrix.blockDiagonal'_apply_eq]
    simp only [jordanBlock_apply, Pi.zero_apply]
    split_ifs <;>
      simp_all [Module.Basis.repr_self, Finsupp.single_apply, Fin.ext_iff] <;> omega
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hb]
    split_ifs
    · simp
    · rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne]
      exact fun h => hb (congrArg Sigma.fst h)

/-- A sum over `Fin K` of a function supported where the index equals the natural number `i`. -/
private theorem sum_ite_val_eq_dite {K : ℕ} (i : ℕ) (f : Fin K → ℂ) :
    ∑ t : Fin K, (if (t : ℕ) = i then f t else 0) = if h : i < K then f ⟨i, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro t _ ht
      rw [ite_eq_right]
      exact fun h' => ht (Fin.ext h')
    · simp
  · refine Finset.sum_eq_zero fun t _ => ?_
    rw [ite_eq_right]
    omega

/-- A matrix `S = EF` factoring through `κ` with `GSH = 1` (on `κ`) has rank `card κ`. -/
private theorem rank_eq_card_of_eq_mul_of_mul_mul_eq_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (S : Matrix ι ι ℂ) (E : Matrix ι κ ℂ) (F : Matrix κ ι ℂ) (G : Matrix κ ι ℂ)
    (H : Matrix ι κ ℂ) (hEF : S = E * F) (hGH : G * S * H = 1) : S.rank = Fintype.card κ := by
  apply le_antisymm
  · rw [hEF]
    exact (rank_mul_le_left E F).trans (rank_le_card_width E)
  · calc Fintype.card κ = (1 : Matrix κ κ ℂ).rank := rank_one.symm
      _ = (G * S * H).rank := by rw [hGH]
      _ ≤ (G * S).rank := rank_mul_le_left _ _
      _ ≤ S.rank := rank_mul_le_right _ _

/-- `J_K(a)^j` factors as in `rank_eq_card_of_eq_mul_of_mul_mul_eq_one` through `Fin r`,
`r = K - j` if `a = 0` and `r = K` otherwise. -/
private theorem exists_factor_jordanBlock_pow (K j : ℕ) (a : ℂ) :
    ∃ (E : Matrix (Fin K) (Fin (if a = 0 then K - j else K)) ℂ)
      (F : Matrix (Fin (if a = 0 then K - j else K)) (Fin K) ℂ)
      (G : Matrix (Fin (if a = 0 then K - j else K)) (Fin K) ℂ)
      (H : Matrix (Fin K) (Fin (if a = 0 then K - j else K)) ℂ),
      jordanBlock K a ^ j = E * F ∧ G * jordanBlock K a ^ j * H = 1 := by
  by_cases ha : a = 0
  · rw [ite_eq_left ha]
    subst ha
    rw [jordanBlock_zero_pow]
    refine ⟨Matrix.of fun r t => if (r : ℕ) = t then 1 else 0,
      Matrix.of fun t c => if (c : ℕ) = t + j then 1 else 0,
      Matrix.of fun t r => if (r : ℕ) = t then 1 else 0,
      Matrix.of fun c t => if (c : ℕ) = t + j then 1 else 0, ?_, ?_⟩
    · ext r c
      rw [Matrix.mul_apply]
      simp only [of_apply, ite_mul, one_mul, zero_mul]
      have : ∀ t : Fin (K - j), (if (r : ℕ) = t then
          (if (c : ℕ) = t + j then (1 : ℂ) else 0) else 0) =
          if (t : ℕ) = r then (if (c : ℕ) = r + j then 1 else 0) else 0 := by
        intro t
        split_ifs <;> first | rfl | (exfalso; omega)
      rw [Finset.sum_congr rfl fun t _ => this t, sum_ite_val_eq_dite]
      split_ifs <;> first | rfl | omega
    · ext t t'
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_apply, of_apply, ite_mul, one_mul, zero_mul]
      have h1 : ∀ c : Fin K, (∑ r : Fin K, if (r : ℕ) = t then
          (if (c : ℕ) = r + j then (1 : ℂ) else 0) else 0) =
          if (c : ℕ) = t + j then 1 else 0 := by
        intro c
        rw [sum_ite_val_eq_dite, dite_eq_left (by omega)]
      simp only [h1, ite_mul, one_mul, zero_mul]
      rw [sum_ite_val_eq_dite, Matrix.one_apply]
      split_ifs <;> simp_all [Fin.ext_iff]
      omega
  · rw [ite_eq_right ha]
    have hdet : IsUnit (jordanBlock K a ^ j).det := by
      rw [det_pow, det_of_isUpperTriangular]
      · simp [ha]
      · intro r c hrc
        rw [jordanBlock_apply]
        rw [ite_eq_right (by rintro rfl; exact lt_irrefl _ hrc), ite_eq_right (by
          intro h; have : (r : ℕ) < c := by omega
          exact absurd hrc (not_lt.2 (Fin.le_iff_val_le_val.2 this.le)))]
    refine ⟨jordanBlock K a ^ j, 1, (jordanBlock K a ^ j)⁻¹, 1, (mul_one _).symm, ?_⟩
    rw [mul_one, nonsing_inv_mul _ hdet]

/-- `J_K(a) - cI = J_K(a - c)`. -/
private theorem jordanBlock_sub_smul_one (K : ℕ) (a c : ℂ) :
    jordanBlock K a - c • (1 : Matrix (Fin K) (Fin K) ℂ) = jordanBlock K (a - c) := by
  ext r t
  simp only [jordanBlock_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  split_ifs <;> simp_all

/-- `(J - cI)^j` is the block diagonal matrix of the `J_{k b}(μ b - c)^j`, reindexed. -/
private theorem jordanMatrix_sub_smul_one_pow {q : ℕ} (μ : Fin q → ℂ) (k : Fin q → ℕ)
    (e : (Σ b, Fin (k b)) ≃ ι) (c : ℂ) (j : ℕ) :
    (jordanMatrix μ k e - c • (1 : Matrix ι ι ℂ)) ^ j =
      Matrix.reindex e e (Matrix.blockDiagonal' fun b => jordanBlock (k b) (μ b - c) ^ j) := by
  have e1 : jordanMatrix μ k e - c • (1 : Matrix ι ι ℂ) =
      reindexAlgEquiv ℂ ℂ e (Matrix.blockDiagonal' fun b => jordanBlock (k b) (μ b - c)) := by
    simp_rw [← jordanBlock_sub_smul_one]
    have : (fun b => jordanBlock (k b) (μ b) - c • (1 : Matrix (Fin (k b)) (Fin (k b)) ℂ)) =
        (fun b => jordanBlock (k b) (μ b)) - c • 1 := rfl
    rw [this, blockDiagonal'_sub, blockDiagonal'_smul, blockDiagonal'_one, map_sub, map_smul,
      map_one]
    rfl
  rw [e1, ← map_pow, ← blockDiagonal'_pow]
  rfl

/-- Rank of a block diagonal matrix whose blocks factor through `Fin (r b)` as in
`rank_eq_card_of_eq_mul_of_mul_mul_eq_one`. -/
private theorem rank_blockDiagonal'_of_factor {q : ℕ} (k r : Fin q → ℕ)
    (S : ∀ b, Matrix (Fin (k b)) (Fin (k b)) ℂ)
    (hS : ∀ b, ∃ (E : Matrix (Fin (k b)) (Fin (r b)) ℂ) (F : Matrix (Fin (r b)) (Fin (k b)) ℂ)
      (G : Matrix (Fin (r b)) (Fin (k b)) ℂ) (H : Matrix (Fin (k b)) (Fin (r b)) ℂ),
      S b = E * F ∧ G * S b * H = 1) :
    (Matrix.blockDiagonal' S).rank = ∑ b, r b := by
  choose E F G H hEF hGH using hS
  rw [rank_eq_card_of_eq_mul_of_mul_mul_eq_one (Matrix.blockDiagonal' S) (Matrix.blockDiagonal' E)
    (Matrix.blockDiagonal' F) (Matrix.blockDiagonal' G) (Matrix.blockDiagonal' H)]
  · simp
  · rw [← blockDiagonal'_mul]
    exact congrArg _ (funext hEF)
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext hGH)

/-- `rank (J - cI)^j = ∑_b r_b`, where a block with eigenvalue `c` of size `k_b` contributes
`k_b - j` and any other block contributes `k_b`. -/
private theorem rank_jordanMatrix_sub_smul_one_pow {q : ℕ} (μ : Fin q → ℂ) (k : Fin q → ℕ)
    (e : (Σ b, Fin (k b)) ≃ ι) (c : ℂ) (j : ℕ) :
    ((jordanMatrix μ k e - c • (1 : Matrix ι ι ℂ)) ^ j).rank =
      ∑ b, if μ b = c then k b - j else k b := by
  rw [jordanMatrix_sub_smul_one_pow, rank_reindex,
    rank_blockDiagonal'_of_factor k (fun b => if μ b - c = 0 then k b - j else k b)]
  · simp [sub_eq_zero]
  · exact fun b => exists_factor_jordanBlock_pow (k b) j (μ b - c)

/-- For `j ≥ 1`, the number of blocks of `J` with eigenvalue `c` and size `≥ j` plus
`rank (J - cI)^j` is `rank (J - cI)^{j-1}`. -/
private theorem card_jordanBlocks_add_rank_pow {q : ℕ} (μ : Fin q → ℂ) (k : Fin q → ℕ)
    (e : (Σ b, Fin (k b)) ≃ ι) (c : ℂ) (j : ℕ) (hj : 1 ≤ j) :
    (Finset.univ.filter fun b => μ b = c ∧ j ≤ k b).card +
        ((jordanMatrix μ k e - c • (1 : Matrix ι ι ℂ)) ^ j).rank =
      ((jordanMatrix μ k e - c • (1 : Matrix ι ι ℂ)) ^ (j - 1)).rank := by
  rw [rank_jordanMatrix_sub_smul_one_pow, rank_jordanMatrix_sub_smul_one_pow, Finset.card_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp_all <;> omega

/-- Similarity preserves `rank (· - cI)^j`. -/
private theorem rank_sub_smul_one_pow_of_conj (A M J : Matrix ι ι ℂ) (hM : IsUnit M.det)
    (hJ : M⁻¹ * A * M = J) (c : ℂ) (j : ℕ) :
    ((J - c • (1 : Matrix ι ι ℂ)) ^ j).rank =
      ((A - c • (1 : Matrix ι ι ℂ)) ^ j).rank := by
  have hconj : ∀ i : ℕ, (J - c • (1 : Matrix ι ι ℂ)) ^ i =
      M⁻¹ * (A - c • (1 : Matrix ι ι ℂ)) ^ i * M := by
    intro i
    induction i with
    | zero => simp [nonsing_inv_mul _ hM]
    | succ i ih =>
      rw [pow_succ, ih, pow_succ, ← hJ]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hM]
  rw [hconj, rank_mul_eq_left_of_isUnit_det _ _ hM,
    rank_mul_eq_right_of_isUnit_det _ _ (isUnit_nonsing_inv_det _ hM)]

/-- Blocks with eigenvalue `c` and size exactly `m`, plus those of size `≥ m + 1`, are those of
size `≥ m`. -/
private theorem card_blocks_eq_add_card_ge_succ {q : ℕ} (μ : Fin q → ℂ) (k : Fin q → ℕ) (c : ℂ)
    (m : ℕ) :
    (Finset.univ.filter fun b => (c, m) = (μ b, k b)).card +
        (Finset.univ.filter fun b => μ b = c ∧ m + 1 ≤ k b).card =
      (Finset.univ.filter fun b => μ b = c ∧ m ≤ k b).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hc : μ b = c
  · simp only [hc, Prod.mk.injEq, true_and]
    split_ifs <;> omega
  · simp [hc, Ne.symm hc]

/-- A nilpotent restriction `N` of `A - μI` to a submodule gives Jordan chains
`N^{K-1}w, …, Nw, w`. -/
private theorem isJordanChain_of_nilpotent_restrict (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ)
    (W : Submodule ℂ (Fin n → ℂ)) (N : W →ₗ[ℂ] W)
    (hN : ∀ y : W, ((N y : W) : Fin n → ℂ) = (A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ y)
    (w : W) (K : ℕ) (hK : 1 ≤ K) (h0 : (N ^ K) w = 0) (h1 : (N ^ (K - 1)) w ≠ 0) :
    IsJordanChain A μ (fun j : Fin K => (((N ^ (K - 1 - j)) w : W) : Fin n → ℂ)) := by
  have step : ∀ m : ℕ, (A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ (((N ^ m) w : W) : Fin n → ℂ) =
      (((N ^ (m + 1)) w : W) : Fin n → ℂ) := by
    intro m
    rw [← hN, pow_succ', mul_apply_eq_comp]
  refine ⟨by omega, fun j hj => ⟨?_, ?_⟩, fun j j' hj => ?_⟩
  · simp only [hj, Nat.sub_zero, ne_eq, Submodule.coe_eq_zero]
    exact h1
  · rw [step, hj, Nat.sub_zero, Nat.sub_add_cancel hK, h0]
    rfl
  · rw [step]
    congr 3
    have := j'.2
    omega

/-- Jordan chains `X b` of lengths `k b` (eigenvalues `μ b`) whose vectors span `ℂⁿ`
(`∑ k b = n`) are the columns of an invertible `M` with `M⁻¹AM = jordanMatrix μ k h`. -/
private theorem exists_jordanMatrix_conj_of_chains (A : Matrix (Fin n) (Fin n) ℂ) {q : ℕ}
    (μ : Fin q → ℂ) (k : Fin q → ℕ) (h : ∑ b, k b = n) (X : Fin q → ℕ → Fin n → ℂ)
    (hX : ∀ b, IsJordanChain A (μ b) (fun j : Fin (k b) => X b j))
    (hspan : ⊤ ≤ Submodule.span ℂ (Set.range fun y : (Σ b, Fin (k b)) => X y.1 y.2)) :
    ∃ M : Matrix (Fin n) (Fin n) ℂ, IsUnit M.det ∧
      M⁻¹ * A * M = jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h)) := by
  let e : (Σ b, Fin (k b)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr h)
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun r c => X (e.symm c).1 (e.symm c).2 r
  have hMe : ∀ y r, M r (e y) = X y.1 y.2 r := by
    intro y r
    simp only [M, of_apply]
    rw [Equiv.symm_apply_apply]
  have hli : LinearIndependent ℂ M.col := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · have : M.col = (fun y : (Σ b, Fin (k b)) => X y.1 y.2) ∘ e.symm := rfl
      rw [this, EquivLike.range_comp]
      exact hspan
    · simp
  have hdet : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det M).1 (linearIndependent_col_iff_isUnit.1 hli)
  have hAM : A * M = M * jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h)) := by
    ext r c
    obtain ⟨⟨b, j⟩, rfl⟩ := e.surjective c
    have hc := congrFun (congrFun (jordan_chain A (μ b) _ (hX b)).2.2 r) j
    simp only [Matrix.mul_apply, of_apply] at hc
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [hMe]
    rw [hc, ← e.sum_comp]
    simp only [hMe]
    rw [Fintype.sum_sigma, Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun j' _ => ?_
      simp [e, blockDiagonal'_apply]
    · intro b' _ hb'
      refine Finset.sum_eq_zero fun j' _ => ?_
      simp [e, blockDiagonal'_apply, hb']
    · simp
  refine ⟨M, hdet, ?_⟩
  rw [Matrix.mul_assoc, hAM, ← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Let `λ₁, …, λ_s` be the distinct eigenvalues of `A`. There is an invertible `M` whose columns
are Jordan chains of `A`, so that `M⁻¹AM` is a Jordan matrix with blocks of positive size. -/
private theorem jordan_form_fin (A : Matrix (Fin n) (Fin n) ℂ) {s : ℕ} (lam : Fin s → ℂ)
    (hlam : Function.Injective lam) (hσ : Set.range lam = spectrum ℂ A) :
    ∃ (q : ℕ) (μ : Fin q → ℂ) (k : Fin q → ℕ) (h : ∑ b, k b = n)
      (M : Matrix (Fin n) (Fin n) ℂ), (∀ b, 0 < k b) ∧ IsUnit M.det ∧
      M⁻¹ * A * M = jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h)) := by
  classical
  set f : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' A with hf
  -- the generalized eigenspaces `G i` are independent and span `ℂⁿ`
  let G : Fin s → Submodule ℂ (Fin n → ℂ) := fun i => f.maxGenEigenspace (lam i)
  have hind : iSupIndep G := f.independent_maxGenEigenspace.comp hlam
  have htop : ⨆ i, G i = ⊤ := by
    rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top f]
    refine iSup_le fun μ => ?_
    by_cases hμ : μ ∈ spectrum ℂ A
    · rw [← hσ] at hμ
      obtain ⟨i, rfl⟩ := hμ
      exact le_iSup G i
    · have h0 : f.maxGenEigenspace μ = ⊥ := by
        by_contra h
        rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.finrank_fin_fun] at h
        apply hμ
        rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
        exact Module.End.hasEigenvalue_of_hasGenEigenvalue (k := n) h
      rw [h0]
      exact bot_le
  -- the nilpotent parts `N i = (A - λᵢI)|_{Gᵢ}`
  have hmaps : ∀ i, Set.MapsTo (f - algebraMap ℂ (Module.End ℂ (Fin n → ℂ)) (lam i)) (G i)
      (G i) := fun i => Module.End.mapsTo_maxGenEigenspace_of_comm
    (Algebra.mul_sub_algebraMap_commutes f (lam i)) (lam i)
  let N : ∀ i, G i →ₗ[ℂ] G i := fun i =>
    (f - algebraMap ℂ (Module.End ℂ (Fin n → ℂ)) (lam i)).restrict (hmaps i)
  have hN : ∀ i (y : G i), ((N i y : G i) : Fin n → ℂ) =
      (A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ y := fun i y => by
    change (f - algebraMap ℂ (Module.End ℂ (Fin n → ℂ)) (lam i)) (y : Fin n → ℂ) = _
    simp [f, sub_mulVec, smul_mulVec]
  have hcb := fun i => exists_chains_basis_of_isNilpotent (N i)
    (f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap (lam i))
  choose p w kk hprop hli hsp using hcb
  -- dimension count: the chains of all the `G i` form a basis of `ℂⁿ`
  have htot : ∑ i, ∑ t, kk i t = n := by
    have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop
    have := Module.finrank_eq_card_basis
      (hint.collectedBasis fun i => Module.Basis.mk (hli i) (hsp i).ge)
    simp only [Module.finrank_fin_fun, Fintype.card_sigma, Fintype.card_fin] at this
    exact this.symm
  -- the blocks
  let σ : (Σ i, Fin (p i)) ≃ Fin (∑ i, p i) := finSigmaFinEquiv
  let ev : Fin (∑ i, p i) → Fin s := fun b => (σ.symm b).1
  let kb : Fin (∑ i, p i) → ℕ := fun b => kk (σ.symm b).1 (σ.symm b).2
  have h : ∑ b, kb b = n := by
    rw [← htot]
    exact (σ.symm.sum_comp (fun x : (Σ i, Fin (p i)) => kk x.1 x.2)).trans
      (Fintype.sum_sigma _)
  let V : (Σ i, Fin (p i)) → ℕ → Fin n → ℂ := fun x j =>
    (((N x.1 ^ (kk x.1 x.2 - 1 - j)) (w x.1 x.2) : G x.1) : Fin n → ℂ)
  have hchain : ∀ b, IsJordanChain A (lam (ev b)) (fun j : Fin (kb b) => V (σ.symm b) j) :=
    fun b => isJordanChain_of_nilpotent_restrict A _ _ (N (σ.symm b).1) (hN _) _ _
      (hprop _ _).1 (hprop _ _).2.1 (hprop _ _).2.2
  have hspan : ⊤ ≤ Submodule.span ℂ
      (Set.range fun y : (Σ b, Fin (kb b)) => V (σ.symm y.1) y.2) := by
    rw [← htop]
    refine iSup_le fun i => ?_
    rw [← Submodule.map_subtype_top (G i), ← hsp i, Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨⟨t, j⟩, rfl⟩, rfl⟩
    have hkb : kb (σ ⟨i, t⟩) = kk i t := by
      simp only [kb]
      rw [Equiv.symm_apply_apply]
    refine ⟨⟨σ ⟨i, t⟩, ⟨j, by rw [hkb]; exact j.2⟩⟩, ?_⟩
    simp only [V]
    rw [Equiv.symm_apply_apply]
    rfl
  obtain ⟨M, hdet, hJ⟩ :=
    exists_jordanMatrix_conj_of_chains A (fun b => lam (ev b)) kb h (fun b j => V (σ.symm b) j)
        hchain hspan
  exact ⟨∑ i, p i, fun b => lam (ev b), kb, h, M, fun b => (hprop _ _).1, hdet, hJ⟩

end JordanFormProof

/-! ### The Jordan normal form -/

section JordanForm

variable {n : Type*} [Fintype n] [DecidableEq n]

open JordanFormProof in
/-- **Jordan normal form.** Every complex square matrix is similar to a Jordan matrix:
`T A T⁻¹ = diag(J_{k 0}(μ 0), …, J_{k (q-1)}(μ (q-1)))` for an invertible `T`, with every block
of positive size. -/
@[blueprint "thm:jordan-form"
  (title := "Jordan normal form")
  (statement := /-- For every $A \in \mathbb{C}^{n \times n}$ there are scalars
    $\mu_0, \dots, \mu_{q-1}$, sizes $k_0, \dots, k_{q-1} \ge 1$ and an invertible
    $T \in \mathbb{C}^{n \times n}$ with
    \[
      T A T^{-1} = \operatorname{diag}\bigl(J_{k_0}(\mu_0), \dots, J_{k_{q-1}}(\mu_{q-1})\bigr),
    \]
    a Jordan matrix (\cref{def:jordanMatrix}). -/)
  (proof := /-- Let $\lambda_1, \dots, \lambda_s$ be the distinct eigenvalues. The space
    $\mathbb{C}^n$ is the direct sum of the generalized eigenspaces
    $G_i = \ker (A - \lambda_i I)^n$, each invariant under $A$. On $G_i$ the map
    $N_i = A - \lambda_i I$ is nilpotent, so $G_i$ has a basis of chains
    $N_i^{k-1} w, \dots, N_i w, w$ with $N_i^k w = 0$ (\cref{thm:nilpotent-chain-basis}). Each
    chain is a Jordan
    chain of $A$ for $\lambda_i$; the chains of all the $G_i$ together form a basis of
    $\mathbb{C}^n$. The matrix $M$ whose columns are these vectors is invertible and
    $AM = MJ$, so $T = M^{-1}$ works. -/)]
theorem jordan_form (A : Matrix n n ℂ) :
    ∃ (q : ℕ) (μ : Fin q → ℂ) (k : Fin q → ℕ) (e : (Σ b, Fin (k b)) ≃ n) (T : GL n ℂ),
      (∀ b, 0 < k b) ∧
        (T : Matrix n n ℂ) * A * (↑T⁻¹ : Matrix n n ℂ) = jordanMatrix μ k e := by
  classical
  set σ : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  set A' : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ := Matrix.reindex σ σ A
  set S := (Matrix.finite_spectrum A').toFinset
  obtain ⟨q, μ, k, h, M, hk, hM, hJ⟩ :=
    jordan_form_fin A' (fun i => (S.equivFin.symm i : ℂ))
      (fun i j hij => S.equivFin.symm.injective (Subtype.ext hij))
      (by
        ext z
        constructor
        · rintro ⟨i, rfl⟩
          exact (Set.Finite.mem_toFinset _).1 (S.equivFin.symm i).2
        · intro hz
          exact ⟨S.equivFin ⟨z, (Set.Finite.mem_toFinset _).2 hz⟩, by simp⟩)
  have hdet : IsUnit (Matrix.reindex σ.symm σ.symm M⁻¹).det := by
    rw [Matrix.det_reindex_self]
    exact isUnit_nonsing_inv_det M hM
  refine ⟨q, μ, k, (finSigmaFinEquiv.trans (finCongr h)).trans σ.symm,
    ((Matrix.isUnit_iff_isUnit_det _).2 hdet).unit, hk, ?_⟩
  · rw [Matrix.coe_units_inv, IsUnit.unit_spec]
    have hinv : (Matrix.reindex σ.symm σ.symm M⁻¹)⁻¹ = Matrix.reindex σ.symm σ.symm M := by
      rw [Matrix.reindex_apply, Matrix.inv_submatrix_equiv, Matrix.nonsing_inv_nonsing_inv _ hM]
      rfl
    have hA : A = Matrix.reindex σ.symm σ.symm A' := by simp [A']
    rw [hinv, hA, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hJ]
    ext i j
    simp

open JordanFormProof in
/-- **Uniqueness of the Jordan form.** Two Jordan forms of the same matrix, with blocks of
positive size, have the same multiset of (eigenvalue, block size) pairs: the Jordan matrix is
unique up to the order of its blocks. -/
@[blueprint "thm:jordan-form-unique"
  (title := "Uniqueness of the Jordan form")
  (statement := /-- If $T A T^{-1}$ and $T' A T'^{-1}$ are Jordan matrices
    (\cref{def:jordanMatrix}) with blocks $J_{k_b}(\mu_b)$ and $J_{k'_b}(\mu'_b)$ of positive
    size, then the multisets $\{(\mu_b, k_b)\}$ and $\{(\mu'_b, k'_b)\}$ coincide. -/)
  (proof := /-- For a Jordan matrix $J$, an eigenvalue $c$ and $j \ge 1$, the number of blocks
    with eigenvalue $c$ and size at least $j$ equals
    $\operatorname{rank} (J - cI)^{j-1} - \operatorname{rank} (J - cI)^j$: a block
    $J_k(\mu)$ with $\mu \neq c$ contributes rank $k$ to every power, and $J_k(c) - cI$ is the
    shift, whose $j$-th power has rank $k - j$. Similarity does not change these ranks, so both
    Jordan forms have the same number of blocks with eigenvalue $c$ and size at least $j$, for
    every $c$ and $j$, hence the same number of size exactly $m$. -/)]
theorem jordan_form_unique {A : Matrix n n ℂ} {T T' : GL n ℂ} {q q' : ℕ}
    {μ : Fin q → ℂ} {μ' : Fin q' → ℂ}
    {k : Fin q → ℕ} {k' : Fin q' → ℕ} {e : (Σ b, Fin (k b)) ≃ n} {e' : (Σ b, Fin (k' b)) ≃ n}
    (hk : ∀ b, 0 < k b) (hk' : ∀ b, 0 < k' b)
    (hJ : (T : Matrix n n ℂ) * A * (↑T⁻¹ : Matrix n n ℂ) = jordanMatrix μ k e)
    (hJ' : (T' : Matrix n n ℂ) * A * (↑T'⁻¹ : Matrix n n ℂ) = jordanMatrix μ' k' e') :
    Multiset.map (fun b => (μ b, k b)) Finset.univ.val =
      Multiset.map (fun b => (μ' b, k' b)) Finset.univ.val := by
  have hT : IsUnit (T : Matrix n n ℂ).det := (Matrix.isUnit_iff_isUnit_det _).1 T.isUnit
  have hT' : IsUnit (T' : Matrix n n ℂ).det := (Matrix.isUnit_iff_isUnit_det _).1 T'.isUnit
  rw [Matrix.coe_units_inv] at hJ hJ'
  have hM := isUnit_nonsing_inv_det _ hT
  have hM' := isUnit_nonsing_inv_det _ hT'
  replace hJ : (T : Matrix n n ℂ)⁻¹⁻¹ * A * (T : Matrix n n ℂ)⁻¹ = jordanMatrix μ k e := by
    rwa [Matrix.nonsing_inv_nonsing_inv _ hT]
  replace hJ' : (T' : Matrix n n ℂ)⁻¹⁻¹ * A * (T' : Matrix n n ℂ)⁻¹ = jordanMatrix μ' k' e' := by
    rwa [Matrix.nonsing_inv_nonsing_inv _ hT']
  have hcnt : ∀ (c : ℂ) (j : ℕ), 1 ≤ j →
      (Finset.univ.filter fun b => μ b = c ∧ j ≤ k b).card =
        (Finset.univ.filter fun b => μ' b = c ∧ j ≤ k' b).card := by
    intro c j hj
    have h1 := card_jordanBlocks_add_rank_pow μ k e c j hj
    have h2 := card_jordanBlocks_add_rank_pow μ' k' e' c j hj
    rw [rank_sub_smul_one_pow_of_conj A _ _ hM hJ, rank_sub_smul_one_pow_of_conj A _ _ hM hJ]
      at h1
    rw [rank_sub_smul_one_pow_of_conj A _ _ hM' hJ', rank_sub_smul_one_pow_of_conj A _ _ hM' hJ']
      at h2
    omega
  ext ⟨c, m⟩
  simp only [Multiset.count_map, ← Finset.filter_val, Finset.card_val]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Finset.card_eq_zero.2, Finset.card_eq_zero.2]
    · exact Finset.filter_eq_empty_iff.2 fun b _ hb => (hk' b).ne (congrArg Prod.snd hb)
    · exact Finset.filter_eq_empty_iff.2 fun b _ hb => (hk b).ne (congrArg Prod.snd hb)
  · have e1 := card_blocks_eq_add_card_ge_succ μ k c m
    have e2 := card_blocks_eq_add_card_ge_succ μ' k' c m
    rw [hcnt c m hm, hcnt c (m + 1) (by omega)] at e1
    omega

end JordanForm

/-! ### The real Jordan form -/

section RealJordanForm

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The **real Jordan block** of size `2k` for the conjugate pair `a ± ib`: the `2 × 2` blocks
`[a b; -b a]` on the block diagonal and the `2 × 2` identity on the block superdiagonal. -/
@[blueprint "def:realJordanBlock"
  (title := "Real Jordan block")
  (statement := /-- For $a, b \in \mathbb{R}$ and $k \in \mathbb{N}$, the \emph{real Jordan block}
    of the pair $a \pm \mathrm{i} b$ is the $2k \times 2k$ real matrix made of $2 \times 2$ blocks,
    with $\left[\begin{smallmatrix} a & b \\ -b & a \end{smallmatrix}\right]$ in the $k$ diagonal
    block positions, the identity $I_2$ in the block positions $(i, i + 1)$, and $0$ elsewhere. -/)]
def realJordanBlock (k : ℕ) (a b : ℝ) : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℝ :=
  Matrix.of fun p r =>
    if p.1 = r.1 then !![a, b; -b, a] p.2 r.2
    else if (r.1 : ℕ) = (p.1 : ℕ) + 1 then (1 : Matrix (Fin 2) (Fin 2) ℝ) p.2 r.2 else 0

/-- The entries of the real Jordan block: the `2 × 2` block `[a b; -b a]` on the block diagonal,
`I₂` on the block superdiagonal, `0` elsewhere. -/
theorem realJordanBlock_apply (k : ℕ) (a b : ℝ) (p r : Fin k × Fin 2) :
    realJordanBlock k a b p r =
      if p.1 = r.1 then !![a, b; -b, a] p.2 r.2
      else if (r.1 : ℕ) = (p.1 : ℕ) + 1 then (1 : Matrix (Fin 2) (Fin 2) ℝ) p.2 r.2 else 0 :=
  rfl

/-- The **real Jordan matrix**: the block diagonal matrix of the Jordan blocks `J_{k i}(ν i)` of
the real eigenvalues `ν i`, followed by the real Jordan blocks of the pairs `a i ± i b i`, laid
out on `n` by the equivalence `e`. -/
@[blueprint "def:realJordanMatrix"
  (title := "Real Jordan matrix")
  (statement := /-- Given real numbers $\nu_i$ with sizes $k_i$ ($i < p$) and pairs
    $a_i \pm \mathrm{i} b_i$ with sizes $m_i$ ($i < q$), the \emph{real Jordan matrix} is the
    block diagonal real matrix
    \[
      \operatorname{diag}\bigl(J_{k_0}(\nu_0), \dots, J_{k_{p-1}}(\nu_{p-1}),
        C_{m_0}(a_0, b_0), \dots, C_{m_{q-1}}(a_{q-1}, b_{q-1})\bigr)
    \]
    of Jordan blocks (\cref{def:jordanBlock}) and real Jordan blocks
    $C_m(a, b)$ (\cref{def:realJordanBlock}), its rows and columns labelled by a finite index set
    through a bijection. -/)]
def realJordanMatrix {p q : ℕ} (ν : Fin p → ℝ) (k : Fin p → ℕ) (a b : Fin q → ℝ)
    (m : Fin q → ℕ) (e : (Σ i, Fin (k i)) ⊕ (Σ i, Fin (m i) × Fin 2) ≃ n) : Matrix n n ℝ :=
  Matrix.reindex e e
    (Matrix.fromBlocks (Matrix.blockDiagonal' fun i => jordanBlock (k i) (ν i)) 0 0
      (Matrix.blockDiagonal' fun i => realJordanBlock (m i) (a i) (b i)))

omit [Fintype n] [DecidableEq n] in
/-- The entries of the real Jordan matrix are those of its block matrix, read through `e`. -/
@[simp]
theorem realJordanMatrix_apply {p q : ℕ} (ν : Fin p → ℝ) (k : Fin p → ℕ) (a b : Fin q → ℝ)
    (m : Fin q → ℕ) (e : (Σ i, Fin (k i)) ⊕ (Σ i, Fin (m i) × Fin 2) ≃ n) (s t : n) :
    realJordanMatrix ν k a b m e s t =
      Matrix.fromBlocks (Matrix.blockDiagonal' fun i => jordanBlock (k i) (ν i)) 0 0
        (Matrix.blockDiagonal' fun i => realJordanBlock (m i) (a i) (b i)) (e.symm s) (e.symm t) :=
  rfl

/-- The columns of the real Jordan matrix, in its own labelling: on a block `J_k(ν)`,
`J e_j = ν e_j + e_{j-1}` (`e_{-1} = 0`). -/
private theorem realJordanMatrix_mulVec_single_inl {p q : ℕ} (ν : Fin p → ℝ) (k : Fin p → ℕ)
    (a b : Fin q → ℝ) (m : Fin q → ℕ) (i : Fin p) (j : Fin (k i)) :
    realJordanMatrix ν k a b m (Equiv.refl _) *ᵥ Pi.single (Sum.inl ⟨i, j⟩) 1 =
      ν i • Pi.single (Sum.inl ⟨i, j⟩) 1 + if (j : ℕ) = 0 then 0 else
        Pi.single (Sum.inl ⟨i, ⟨j - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩⟩) 1 := by
  ext t
  rw [mulVec_single_one]
  rcases t with ⟨i', j'⟩ | ⟨i', j', l'⟩
  · by_cases hi : i' = i
    · subst hi
      simp only [realJordanMatrix_apply, jordanBlock_apply, Equiv.refl_symm, Equiv.refl_apply,
        col_apply, fromBlocks_apply₁₁, blockDiagonal'_apply_eq, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      split_ifs <;> simp_all [Pi.single_apply, Fin.ext_iff] <;> omega
    · simp [blockDiagonal'_apply_ne _ _ _ hi]
      split_ifs <;> simp [hi]
  · simp
    split_ifs <;> simp

/-- The columns of the real Jordan matrix on a block `C_m(a, b)`, first vector of each pair:
`J e_{j,1} = a e_{j,1} - b e_{j,2} + e_{j-1,1}`. -/
private theorem realJordanMatrix_mulVec_single_inr_zero {p q : ℕ} (ν : Fin p → ℝ)
    (k : Fin p → ℕ) (a b : Fin q → ℝ) (m : Fin q → ℕ) (i : Fin q) (j : Fin (m i)) :
    realJordanMatrix ν k a b m (Equiv.refl _) *ᵥ Pi.single (Sum.inr ⟨i, (j, 0)⟩) 1 =
      a i • Pi.single (Sum.inr ⟨i, (j, 0)⟩) 1 - b i • Pi.single (Sum.inr ⟨i, (j, 1)⟩) 1 +
        if (j : ℕ) = 0 then 0 else
          Pi.single (Sum.inr ⟨i, (⟨j - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩, 0)⟩) 1 := by
  ext t
  rw [mulVec_single_one]
  rcases t with ⟨i', j'⟩ | ⟨i', j', l'⟩
  · simp
    split_ifs <;> simp
  · by_cases hi : i' = i
    · subst hi
      simp only [realJordanMatrix_apply, realJordanBlock_apply, Equiv.refl_symm,
        Equiv.refl_apply, col_apply, fromBlocks_apply₂₂, blockDiagonal'_apply_eq, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      revert l'
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
        split_ifs <;> simp_all [Pi.single_apply, Fin.ext_iff] <;> omega
    · simp [blockDiagonal'_apply_ne _ _ _ hi]
      split_ifs <;> simp [hi]

/-- The columns of the real Jordan matrix on a block `C_m(a, b)`, second vector of each pair:
`J e_{j,2} = b e_{j,1} + a e_{j,2} + e_{j-1,2}`. -/
private theorem realJordanMatrix_mulVec_single_inr_one {p q : ℕ} (ν : Fin p → ℝ)
    (k : Fin p → ℕ) (a b : Fin q → ℝ) (m : Fin q → ℕ) (i : Fin q) (j : Fin (m i)) :
    realJordanMatrix ν k a b m (Equiv.refl _) *ᵥ Pi.single (Sum.inr ⟨i, (j, 1)⟩) 1 =
      b i • Pi.single (Sum.inr ⟨i, (j, 0)⟩) 1 + a i • Pi.single (Sum.inr ⟨i, (j, 1)⟩) 1 +
        if (j : ℕ) = 0 then 0 else
          Pi.single (Sum.inr ⟨i, (⟨j - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩, 1)⟩) 1 := by
  ext t
  rw [mulVec_single_one]
  rcases t with ⟨i', j'⟩ | ⟨i', j', l'⟩
  · simp
    split_ifs <;> simp
  · by_cases hi : i' = i
    · subst hi
      simp only [realJordanMatrix_apply, realJordanBlock_apply, Equiv.refl_symm,
        Equiv.refl_apply, col_apply, fromBlocks_apply₂₂, blockDiagonal'_apply_eq, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      revert l'
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
        split_ifs <;> simp_all [Pi.single_apply, Fin.ext_iff] <;> omega
    · simp [blockDiagonal'_apply_ne _ _ _ hi]
      split_ifs <;> simp [hi]

/-- `T A T⁻¹` is the real Jordan matrix exactly when the columns of `T⁻¹`, labelled through
`e`, satisfy `A P = P J`, `J` the real Jordan matrix in its own labelling. -/
private theorem conj_eq_realJordanMatrix_iff {A : Matrix n n ℝ} {T : GL n ℝ} {p q : ℕ}
    {ν : Fin p → ℝ} {k : Fin p → ℕ} {a b : Fin q → ℝ} {m : Fin q → ℕ}
    {e : (Σ i, Fin (k i)) ⊕ (Σ i, Fin (m i) × Fin 2) ≃ n} :
    (T : Matrix n n ℝ) * A * (↑T⁻¹ : Matrix n n ℝ) = realJordanMatrix ν k a b m e ↔
      A * (↑T⁻¹ : Matrix n n ℝ).submatrix id e =
        (↑T⁻¹ : Matrix n n ℝ).submatrix id e * realJordanMatrix ν k a b m (Equiv.refl _) := by
  have hJ : (realJordanMatrix ν k a b m e).submatrix e e =
      realJordanMatrix ν k a b m (Equiv.refl _) := by
    ext s t
    simp
  calc _ ↔ A * (↑T⁻¹ : Matrix n n ℝ) = ↑T⁻¹ * realJordanMatrix ν k a b m e := by
        constructor
        · intro h
          rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
            Units.val_one, Matrix.one_mul]
        · intro h
          rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel,
            Units.val_one, Matrix.one_mul]
    _ ↔ (A * (↑T⁻¹ : Matrix n n ℝ)).submatrix id e =
          ((↑T⁻¹ : Matrix n n ℝ) * realJordanMatrix ν k a b m e).submatrix id e := by
        constructor
        · intro h
          rw [h]
        · intro h
          simpa using congrArg (fun M => M.submatrix id e.symm) h
    _ ↔ _ := by
        rw [submatrix_mul _ _ id id e Function.bijective_id, submatrix_mul _ _ id e e e.bijective,
          submatrix_id_id, hJ]

/-- Membership in a generalized eigenspace of a matrix: `(M - μI)^j x = 0` for some `j`. -/
private theorem mem_maxGenEigenspace_iff_mulVec {K : Type*} [Field K] (M : Matrix n n K) (μ : K)
    (x : n → K) :
    x ∈ Module.End.maxGenEigenspace M.mulVecLin μ ↔ ∃ j : ℕ, (M - μ • 1) ^ j *ᵥ x = 0 := by
  have h : M.mulVecLin - μ • 1 = Matrix.toLin' (M - μ • 1) :=
    LinearMap.ext fun x => by simp
  simp only [Module.End.mem_maxGenEigenspace, h, ← Matrix.toLin'_pow, Matrix.toLin'_apply]

/-- A generalized eigenspace of a matrix at a scalar outside its spectrum is zero. -/
private theorem maxGenEigenspace_eq_bot {K : Type*} [Field K] (M : Matrix n n K) {μ : K}
    (hμ : μ ∉ spectrum K M) : Module.End.maxGenEigenspace M.mulVecLin μ = ⊥ := by
  by_contra h
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank] at h
  apply hμ
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  exact Module.End.hasEigenvalue_of_hasGenEigenvalue h

omit [DecidableEq n] in
/-- A real matrix maps a real vector, seen in `ℂⁿ`, to the real vector `M y`. -/
private theorem complexify_mulVec_ofReal (M : Matrix n n ℝ) (y : n → ℝ) :
    M.complexify *ᵥ (fun r => (y r : ℂ)) = fun r => ((M *ᵥ y) r : ℂ) := by
  funext r
  simp [mulVec, dotProduct]

omit [DecidableEq n] in
/-- For a real `ν`, the real and imaginary parts of a complex generalized eigenvector of `A` for
`ν` are real generalized eigenvectors for `ν`. -/
private theorem re_im_mem_maxGenEigenspace (A : Matrix n n ℝ) {ν : ℝ} {z : n → ℂ}
    (hz : z ∈ Module.End.maxGenEigenspace A.complexify.mulVecLin (ν : ℂ)) :
    (fun r => (z r).re) ∈ Module.End.maxGenEigenspace A.mulVecLin ν ∧
      (fun r => (z r).im) ∈ Module.End.maxGenEigenspace A.mulVecLin ν := by
  classical
  rw [mem_maxGenEigenspace_iff_mulVec] at hz ⊢
  rw [mem_maxGenEigenspace_iff_mulVec]
  obtain ⟨j, hj⟩ := hz
  have h : ((A - ν • 1) ^ j).complexify = (A.complexify - (ν : ℂ) • 1) ^ j := by simp
  refine ⟨⟨j, ?_⟩, ⟨j, ?_⟩⟩
  · rw [complexify_mulVec_re, h, hj]
    rfl
  · rw [complexify_mulVec_im, h, hj]
    rfl

omit [DecidableEq n] in
/-- The conjugate of a generalized eigenvector of a real matrix for `μ` is a generalized
eigenvector for `μ̄`. -/
private theorem star_mem_maxGenEigenspace (A : Matrix n n ℝ) {μ : ℂ} {z : n → ℂ}
    (hz : z ∈ Module.End.maxGenEigenspace A.complexify.mulVecLin μ) :
    star z ∈ Module.End.maxGenEigenspace A.complexify.mulVecLin (star μ) := by
  classical
  rw [mem_maxGenEigenspace_iff_mulVec] at hz ⊢
  obtain ⟨j, hj⟩ := hz
  have h1 : ∀ w : n → ℂ, (A.complexify - star μ • 1) *ᵥ star w =
      star ((A.complexify - μ • 1) *ᵥ w) := fun w => by
    simp [sub_mulVec, smul_mulVec, complexify_mulVec_star, star_sub, star_smul]
  have h : ∀ i : ℕ, (A.complexify - star μ • 1) ^ i *ᵥ star z =
      star ((A.complexify - μ • 1) ^ i *ᵥ z) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', pow_succ', ← mulVec_mulVec, ← mulVec_mulVec, ih, h1]
  exact ⟨j, by rw [h, hj, star_zero]⟩

omit [Fintype n] [DecidableEq n] in
/-- Conjugation preserves linear independence over `ℂ`. -/
private theorem linearIndependent_star {ι : Type*} {x : ι → n → ℂ}
    (hx : LinearIndependent ℂ x) : LinearIndependent ℂ fun i => star (x i) := by
  rw [linearIndependent_iff'] at hx ⊢
  intro t g hg i hi
  have h := hx t (fun i => star (g i)) (by
    simpa [star_sum, star_smul] using congrArg star hg) i hi
  simpa using h

omit [DecidableEq n] in
/-- For a real `ν`, the real generalized eigenspace of `A` for `ν` has at most the dimension of
the complex one. -/
private theorem finrank_maxGenEigenspace_le_complexify (A : Matrix n n ℝ) (ν : ℝ) :
    Module.finrank ℝ (Module.End.maxGenEigenspace A.mulVecLin ν) ≤
      Module.finrank ℂ (Module.End.maxGenEigenspace A.complexify.mulVecLin (ν : ℂ)) := by
  classical
  set R := Module.End.maxGenEigenspace A.mulVecLin ν
  set G := Module.End.maxGenEigenspace A.complexify.mulVecLin (ν : ℂ)
  have hmem : ∀ y ∈ R, (fun r => (y r : ℂ)) ∈ G := by
    intro y hy
    rw [mem_maxGenEigenspace_iff_mulVec] at hy ⊢
    obtain ⟨j, hj⟩ := hy
    refine ⟨j, ?_⟩
    have h : ((A - ν • 1) ^ j).complexify = (A.complexify - (ν : ℂ) • 1) ^ j := by simp
    rw [← h, complexify_mulVec_ofReal, hj]
    funext r
    simp
  have hli : LinearIndependent ℂ fun i => (⟨fun r => ((Module.finBasis ℝ R i : n → ℝ) r : ℂ),
      hmem _ (Module.finBasis ℝ R i).2⟩ : G) :=
    -- real vectors independent over `ℝ` stay independent over `ℂ`
    LinearIndependent.of_comp G.subtype (by
      simpa [Function.comp_def] using (linearIndependent_algebraMap_comp_iff (S := ℂ)).2
        ((Module.finBasis ℝ R).linearIndependent.map' R.subtype R.ker_subtype))
  simpa using hli.fintype_card_le_finrank

omit [DecidableEq n] in
/-- The generalized eigenspaces of a real matrix for `μ` and `μ̄` have the same dimension; here,
one inequality. -/
private theorem finrank_maxGenEigenspace_le_star (A : Matrix n n ℝ) (μ : ℂ) :
    Module.finrank ℂ (Module.End.maxGenEigenspace A.complexify.mulVecLin μ) ≤
      Module.finrank ℂ (Module.End.maxGenEigenspace A.complexify.mulVecLin (star μ)) := by
  classical
  set G := Module.End.maxGenEigenspace A.complexify.mulVecLin μ
  set G' := Module.End.maxGenEigenspace A.complexify.mulVecLin (star μ)
  have hli : LinearIndependent ℂ fun i => (⟨star (Module.finBasis ℂ G i : n → ℂ),
      star_mem_maxGenEigenspace A (Module.finBasis ℂ G i).2⟩ : G') :=
    LinearIndependent.of_comp G'.subtype
      (linearIndependent_star ((Module.finBasis ℂ G).linearIndependent.map' G.subtype
        G.ker_subtype))
  simpa using hli.fintype_card_le_finrank

/-- The dimensions of independent subspaces add up to at most the dimension of the space: their
bases together are independent. -/
private theorem sum_finrank_le_of_iSupIndep {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Fintype ι] {W : ι → Submodule K V}
    (hW : iSupIndep W) : ∑ i, Module.finrank K (W i) ≤ Module.finrank K V := by
  have hli : LinearIndependent K fun c : (Σ i, Fin (Module.finrank K (W i))) =>
      (Module.finBasis K (W c.1) c.2 : V) := by
    refine linearIndependent_iUnion_finite (f := fun i j => (Module.finBasis K (W i) j : V))
      (fun i => (Module.finBasis K (W i)).linearIndependent.map' (W i).subtype
        (W i).ker_subtype) fun i t _ hit => (hW.disjoint_biSup hit).mono ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact (Module.finBasis K (W i) j).2
    · refine iSup₂_mono fun j _ => ?_
      rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      exact (Module.finBasis K (W j) l).2
  simpa using hli.fintype_card_le_finrank

/-- Along a chain `N^{K-1} w, …, N w, w` of a restriction `N` of `M - μI`, with `N^K w = 0`,
`M` maps the `j`-th vector to `μ` times it plus the `(j-1)`-th, and the first to `μ` times it. -/
private theorem mulVec_chain {K : Type*} [Field K] {M : Matrix n n K} {μ : K}
    {W : Submodule K (n → K)} {N : W →ₗ[K] W} (hN : ∀ y : W, ((N y : W) : n → K) = (M - μ • 1) *ᵥ y)
    {w : W} {k : ℕ} (h0 : (N ^ k) w = 0) (j : ℕ) (hj : j < k) :
    M *ᵥ ((N ^ (k - 1 - j)) w : n → K) = μ • ((N ^ (k - 1 - j)) w : n → K) +
      if j = 0 then 0 else ((N ^ (k - 1 - (j - 1))) w : n → K) := by
  have key : M *ᵥ ((N ^ (k - 1 - j)) w : n → K) =
      μ • ((N ^ (k - 1 - j)) w : n → K) + ((N ^ (k - 1 - j + 1)) w : n → K) := by
    rw [pow_succ', mul_apply_eq_comp, hN, sub_mulVec, smul_mulVec, one_mulVec]
    abel
  rw [key]
  split_ifs with h
  · subst h
    rw [show k - 1 - 0 + 1 = k by omega, h0]
    simp
  · congr 4
    omega

/-- **Real Jordan form.** Every real square matrix is similar, through a real invertible `T`, to
a real Jordan matrix: Jordan blocks for the real eigenvalues and real Jordan blocks for the
conjugate pairs `a ± ib`, `b > 0`, every block of positive size. -/
@[blueprint "thm:real-jordan-form"
  (title := "Real Jordan form")
  (statement := /-- For every $A \in \mathbb{R}^{n \times n}$ there are real numbers $\nu_i$ with
    sizes $k_i \ge 1$, pairs $a_i \pm \mathrm{i} b_i$ with $b_i > 0$ and sizes $m_i \ge 1$, and an
    invertible
    $T \in \mathbb{R}^{n \times n}$ such that $T A T^{-1}$ is the real Jordan matrix
    (\cref{def:realJordanMatrix}) with these blocks. -/)
  (proof := /-- Real eigenvalues. For a real eigenvalue $\nu$ the real generalized eigenspace
    $R_\nu = \ker_{\mathbb{R}} (A - \nu I)^n \subseteq \mathbb{R}^n$ is invariant and
    $A - \nu I$ is nilpotent on it, so it has a real basis of chains
    $N^{k-1} w, \dots, N w, w$ (\cref{thm:nilpotent-chain-basis}, over $\mathbb{R}$); on each
    chain $A$ acts by $J_k(\nu)$. Since $(A - \nu I)^n$ is real, a real vector of $R_\nu$ lies in
    the complex generalized eigenspace $G_\nu = \ker_{\mathbb{C}} (A - \nu I)^n$, and the real and
    imaginary parts of a vector of $G_\nu$ lie in $R_\nu$. Real vectors independent over
    $\mathbb{R}$ stay independent over $\mathbb{C}$, so $\dim_{\mathbb{R}} R_\nu \le
    \dim_{\mathbb{C}} G_\nu$.
    Pairs. For $\lambda = a + \mathrm{i} b$ with $b > 0$, take a basis of Jordan chains
    $x_1, \dots, x_m$ of $A$ in the complex generalized eigenspace $G_\lambda$
    (\cref{thm:nilpotent-chain-basis}, over $\mathbb{C}$). Writing
    $x_j = u_j + \mathrm{i} v_j$, the identity $A x_j = \lambda x_j + x_{j-1}$ splits into real and
    imaginary parts $A u_j = a u_j - b v_j + u_{j-1}$, $A v_j = b u_j + a v_j + v_{j-1}$, so on
    the real span of the vectors $u_j, v_j$ (in this order within each pair) $A$ acts by
    $C_m(a, b)$. Since $A$ is real, conjugation maps $G_\lambda$ into $G_{\bar\lambda}$ and keeps
    vectors independent, so $\dim G_\lambda \le \dim G_{\bar\lambda}$.
    Assembly. The collected real vectors span $\mathbb{C}^n$ over $\mathbb{C}$: $\mathbb{C}^n$ is
    the sum of the generalized eigenspaces; $G_\nu$, $\nu$ real, is spanned by the real chains
    (take real and imaginary parts), $G_\lambda$, $\operatorname{Im} \lambda > 0$, by the
    $x_j = u_j + \mathrm{i} v_j$, and $G_{\bar\lambda}$ is the conjugate of $G_\lambda$, while the
    complex span of real vectors is closed under conjugation. Their number is
    $\sum_\nu \dim_{\mathbb{R}} R_\nu + 2 \sum_\lambda \dim G_\lambda \le \sum_\nu \dim G_\nu
    + \sum_\lambda (\dim G_\lambda + \dim G_{\bar\lambda}) \le n$, since the generalized
    eigenspaces of distinct eigenvalues are independent. So they are $n$ vectors spanning
    $\mathbb{C}^n$, hence independent over $\mathbb{C}$, hence over $\mathbb{R}$: a basis of
    $\mathbb{R}^n$. Chains of length zero do not occur, so every block has positive size.
    With $M$ the matrix of these columns, $AM = MJ$, so $T = M^{-1}$ works. -/)]
theorem real_jordan_form (A : Matrix n n ℝ) :
    ∃ (p q : ℕ) (ν : Fin p → ℝ) (k : Fin p → ℕ) (a b : Fin q → ℝ) (m : Fin q → ℕ)
      (e : (Σ i, Fin (k i)) ⊕ (Σ i, Fin (m i) × Fin 2) ≃ n) (T : GL n ℝ)
      (_ : ∀ i, 0 < k i) (_ : ∀ i, 0 < m i) (_ : ∀ i, 0 < b i),
      (T : Matrix n n ℝ) * A * (↑T⁻¹ : Matrix n n ℝ) = realJordanMatrix ν k a b m e := by
  classical
  set f : Module.End ℝ (n → ℝ) := A.mulVecLin
  set fc : Module.End ℂ (n → ℂ) := A.complexify.mulVecLin
  -- the real eigenvalues `rs l`, and the eigenvalues `ps l` with positive imaginary part
  obtain ⟨r, rs, hrs⟩ := (Matrix.finite_spectrum A).fin_embedding
  obtain ⟨c, ps, hps⟩ := ((Matrix.finite_spectrum A.complexify).subset
    (Set.sep_subset _ fun μ : ℂ => 0 < μ.im)).fin_embedding
  have hps_im : ∀ l, 0 < (ps l).im := fun l => by
    have h := Set.mem_range_self (f := ps) l
    rw [hps] at h
    exact h.2
  -- Real eigenvalues: chains `N^{k-1} w, …, w` of `N = A - νI` on `ker_ℝ (A - νI)^n`
  have hmapsR : ∀ l, Set.MapsTo (f - algebraMap ℝ (Module.End ℝ (n → ℝ)) (rs l))
      (f.maxGenEigenspace (rs l)) (f.maxGenEigenspace (rs l)) := fun l =>
    Module.End.mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes f (rs l)) _
  let NR : ∀ l, f.maxGenEigenspace (rs l) →ₗ[ℝ] f.maxGenEigenspace (rs l) := fun l =>
    (f - algebraMap ℝ (Module.End ℝ (n → ℝ)) (rs l)).restrict (hmapsR l)
  have hNR : ∀ l (y : f.maxGenEigenspace (rs l)),
      ((NR l y : f.maxGenEigenspace (rs l)) : n → ℝ) = (A - rs l • 1) *ᵥ y := fun l y => by
    change (f - algebraMap ℝ (Module.End ℝ (n → ℝ)) (rs l)) (y : n → ℝ) = _
    simp [f, sub_mulVec, smul_mulVec]
  choose pR wR kR hR hliR hspR using fun l => JordanFormProof.exists_chains_basis_of_isNilpotent
    (NR l) (f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap (rs l))
  -- Pairs: chains of `A - λI` on the complex generalized eigenspace of `λ = ps l`
  have hmapsC : ∀ l, Set.MapsTo (fc - algebraMap ℂ (Module.End ℂ (n → ℂ)) (ps l))
      (fc.maxGenEigenspace (ps l)) (fc.maxGenEigenspace (ps l)) := fun l =>
    Module.End.mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes fc (ps l)) _
  let NC : ∀ l, fc.maxGenEigenspace (ps l) →ₗ[ℂ] fc.maxGenEigenspace (ps l) := fun l =>
    (fc - algebraMap ℂ (Module.End ℂ (n → ℂ)) (ps l)).restrict (hmapsC l)
  have hNC : ∀ l (y : fc.maxGenEigenspace (ps l)),
      ((NC l y : fc.maxGenEigenspace (ps l)) : n → ℂ) = (A.complexify - ps l • 1) *ᵥ y :=
    fun l y => by
      change (fc - algebraMap ℂ (Module.End ℂ (n → ℂ)) (ps l)) (y : n → ℂ) = _
      simp [fc, sub_mulVec, smul_mulVec]
  choose pC wC kC hC hliC hspC using fun l => JordanFormProof.exists_chains_basis_of_isNilpotent
    (NC l) (fc.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap (ps l))
  -- the chain vectors: `yR x j` real, `xC x j` complex, `j = 0, …, k - 1`
  let yR : (Σ l, Fin (pR l)) → ℕ → n → ℝ := fun x j =>
    (((NR x.1 ^ (kR x.1 x.2 - 1 - j)) (wR x.1 x.2) : f.maxGenEigenspace (rs x.1)) : n → ℝ)
  let xC : (Σ l, Fin (pC l)) → ℕ → n → ℂ := fun x j =>
    (((NC x.1 ^ (kC x.1 x.2 - 1 - j)) (wC x.1 x.2) : fc.maxGenEigenspace (ps x.1)) : n → ℂ)
  -- the blocks: one per chain
  let σR : (Σ l, Fin (pR l)) ≃ Fin (∑ l, pR l) := finSigmaFinEquiv
  let σC : (Σ l, Fin (pC l)) ≃ Fin (∑ l, pC l) := finSigmaFinEquiv
  let ν : Fin (∑ l, pR l) → ℝ := fun i => rs (σR.symm i).1
  let k : Fin (∑ l, pR l) → ℕ := fun i => kR (σR.symm i).1 (σR.symm i).2
  let a : Fin (∑ l, pC l) → ℝ := fun i => (ps (σC.symm i).1).re
  let b : Fin (∑ l, pC l) → ℝ := fun i => (ps (σC.symm i).1).im
  let m : Fin (∑ l, pC l) → ℕ := fun i => kC (σC.symm i).1 (σC.symm i).2
  -- the real vectors: the real chains, and the real and imaginary parts of the complex chains
  let Y : (Σ i, Fin (k i)) ⊕ (Σ i, Fin (m i) × Fin 2) → n → ℝ :=
    Sum.elim (fun s => yR (σR.symm s.1) s.2) fun s r =>
      if s.2.2 = 0 then (xC (σC.symm s.1) s.2.1 r).re else (xC (σC.symm s.1) s.2.1 r).im
  -- the chain relations: `A` acts on the vectors `Y` as the real Jordan matrix on the standard
  -- basis
  have hyR : ∀ i (j : Fin (k i)), A *ᵥ Y (Sum.inl ⟨i, j⟩) = ν i • Y (Sum.inl ⟨i, j⟩) +
      if (j : ℕ) = 0 then 0 else
        Y (Sum.inl ⟨i, ⟨j - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩⟩) := fun i j =>
    mulVec_chain (hNR _) (hR _ _).2.1 j j.isLt
  have hxC : ∀ x j, j < kC x.1 x.2 →
      A.complexify *ᵥ xC x j = ps x.1 • xC x j + if j = 0 then 0 else xC x (j - 1) :=
    fun x j hj => mulVec_chain (hNC _) (hC _ _).2.1 j hj
  have hY₀ : ∀ i (j : Fin (m i)), Y (Sum.inr ⟨i, (j, 0)⟩) = fun r => (xC (σC.symm i) j r).re :=
    fun i j => by simp [Y]
  have hY₁ : ∀ i (j : Fin (m i)), Y (Sum.inr ⟨i, (j, 1)⟩) = fun r => (xC (σC.symm i) j r).im :=
    fun i j => by simp [Y]
  have hyu : ∀ i (j : Fin (m i)), A *ᵥ Y (Sum.inr ⟨i, (j, 0)⟩) =
      a i • Y (Sum.inr ⟨i, (j, 0)⟩) - b i • Y (Sum.inr ⟨i, (j, 1)⟩) +
        if (j : ℕ) = 0 then 0 else
          Y (Sum.inr ⟨i, (⟨j - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩, 0)⟩) := fun i j => by
    rw [hY₀, hY₀, hY₁, complexify_mulVec_re, hxC _ _ j.isLt]
    funext r
    split_ifs <;> simp [Complex.mul_re, a, b]
  have hyv : ∀ i (j : Fin (m i)), A *ᵥ Y (Sum.inr ⟨i, (j, 1)⟩) =
      b i • Y (Sum.inr ⟨i, (j, 0)⟩) + a i • Y (Sum.inr ⟨i, (j, 1)⟩) +
        if (j : ℕ) = 0 then 0 else
          Y (Sum.inr ⟨i, (⟨j - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩, 1)⟩) := fun i j => by
    rw [hY₀, hY₁, hY₁, complexify_mulVec_im, hxC _ _ j.isLt]
    funext r
    split_ifs <;> simp [Complex.mul_im, a, b] <;> ring
  -- so the matrix `P` with columns `Y` satisfies `A P = P J`
  let P : Matrix n ((Σ i, Fin (k i)) ⊕ (Σ i, Fin (m i) × Fin 2)) ℝ := Matrix.of fun r s => Y s r
  have hPs : ∀ s, P *ᵥ Pi.single s 1 = Y s := fun s => by
    funext r
    simp [P]
  have hAP : A * P = P * realJordanMatrix ν k a b m (Equiv.refl _) := by
    ext r s
    have h : A *ᵥ (P *ᵥ Pi.single s 1) =
        P *ᵥ (realJordanMatrix ν k a b m (Equiv.refl _) *ᵥ Pi.single s 1) := by
      rcases s with ⟨i, j⟩ | ⟨i, j, l⟩
      · rw [realJordanMatrix_mulVec_single_inl, hPs, hyR]
        split_ifs <;> simp [mulVec_add, mulVec_smul, hPs]
      · revert l
        refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · rw [realJordanMatrix_mulVec_single_inr_zero, hPs, hyu]
          split_ifs <;> simp [mulVec_add, mulVec_sub, mulVec_smul, hPs]
        · rw [realJordanMatrix_mulVec_single_inr_one, hPs, hyv]
          split_ifs <;> simp [mulVec_add, mulVec_smul, hPs]
    rw [mulVec_mulVec, mulVec_mulVec, mulVec_single_one, mulVec_single_one] at h
    exact congrFun h r
  -- Assembly, spanning: the vectors `Y`, seen in `ℂⁿ`, span every generalized eigenspace
  set V := Submodule.span ℂ (Set.range fun s r => (Y s r : ℂ))
  have hYV : ∀ s, (fun r => (Y s r : ℂ)) ∈ V := fun s => Submodule.subset_span ⟨s, rfl⟩
  have hstar : ∀ w ∈ V, star w ∈ V := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, rfl⟩ := hx
      convert hYV s using 1
      funext r
      simp
    | zero => simp
    | add x y _ _ hx hy => simpa using V.add_mem hx hy
    | smul z x _ hx => simpa using V.smul_mem (star z) hx
  have hreal : ∀ y ∈ Submodule.span ℝ (Set.range Y), (fun r => (y r : ℂ)) ∈ V := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, rfl⟩ := hx
      exact hYV s
    | zero => convert V.zero_mem using 1
    | add x y _ _ hx hy =>
      convert V.add_mem hx hy using 1
      funext r
      simp
    | smul z x _ hx =>
      convert V.smul_mem (z : ℂ) hx using 1
      funext r
      simp
  have hreim : ∀ z : n → ℂ, (fun r => ((z r).re : ℂ)) ∈ V → (fun r => ((z r).im : ℂ)) ∈ V →
      z ∈ V := fun z h₁ h₂ => by
    convert V.add_mem h₁ (V.smul_mem Complex.I h₂) using 1
    funext r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm]
    exact (Complex.re_add_im _).symm
  have hpos : ∀ μ : ℂ, 0 < μ.im → fc.maxGenEigenspace μ ≤ V := by
    intro μ hμ
    by_cases hσ : μ ∈ spectrum ℂ A.complexify
    · obtain ⟨l, rfl⟩ : μ ∈ Set.range ps := by
        rw [hps]
        exact ⟨hσ, hμ⟩
      rw [← Submodule.map_subtype_top (fc.maxGenEigenspace (ps l)), ← hspC l, Submodule.map_span,
        Submodule.span_le]
      rintro _ ⟨_, ⟨⟨t, j⟩, rfl⟩, rfl⟩
      have hm : m (σC ⟨l, t⟩) = kC l t := by
        simp only [m]
        rw [Equiv.symm_apply_apply]
      have hx : xC ⟨l, t⟩ j = xC (σC.symm (σC ⟨l, t⟩)) j := by rw [Equiv.symm_apply_apply]
      refine hreim (xC ⟨l, t⟩ j) ?_ ?_
      · convert hYV (Sum.inr ⟨σC ⟨l, t⟩, (⟨j, by rw [hm]; exact j.isLt⟩, 0)⟩) using 1
        rw [hY₀, hx]
      · convert hYV (Sum.inr ⟨σC ⟨l, t⟩, (⟨j, by rw [hm]; exact j.isLt⟩, 1)⟩) using 1
        rw [hY₁, hx]
    · rw [maxGenEigenspace_eq_bot _ hσ]
      exact bot_le
  have hspan : ⊤ ≤ V := by
    rw [← Module.End.iSup_maxGenEigenspace_eq_top fc]
    refine iSup_le fun μ => ?_
    rcases lt_trichotomy μ.im 0 with hμ | hμ | hμ
    · -- the conjugate of a pair
      intro z hz
      simpa using hstar _ (hpos (star μ) (by simpa using hμ) (star_mem_maxGenEigenspace A hz))
    · -- a real eigenvalue
      intro z hz
      rw [show μ = (μ.re : ℂ) from Complex.ext rfl (by simp [hμ])] at hz
      have hR : f.maxGenEigenspace μ.re ≤ Submodule.span ℝ (Set.range Y) := by
        by_cases hσ : μ.re ∈ spectrum ℝ A
        · obtain ⟨l, hl⟩ : μ.re ∈ Set.range rs := by
            rw [hrs]
            exact hσ
          rw [← hl, ← Submodule.map_subtype_top (f.maxGenEigenspace (rs l)), ← hspR l,
            Submodule.map_span, Submodule.span_le]
          rintro _ ⟨_, ⟨⟨t, j⟩, rfl⟩, rfl⟩
          have hk : k (σR ⟨l, t⟩) = kR l t := by
            simp only [k]
            rw [Equiv.symm_apply_apply]
          refine Submodule.subset_span ⟨Sum.inl ⟨σR ⟨l, t⟩, ⟨j, by rw [hk]; exact j.isLt⟩⟩, ?_⟩
          change yR (σR.symm (σR ⟨l, t⟩)) j = yR ⟨l, t⟩ j
          rw [Equiv.symm_apply_apply]
        · rw [maxGenEigenspace_eq_bot _ hσ]
          exact bot_le
      obtain ⟨hre, him⟩ := re_im_mem_maxGenEigenspace A hz
      exact hreim z (hreal _ (hR hre)) (hreal _ (hR him))
    · exact hpos μ hμ
  -- Assembly, count: there are at most `n` vectors `Y`, since the generalized eigenspaces of the
  -- real eigenvalues, of the pairs and of their conjugates are independent
  have hcard_le : Fintype.card ((Σ i, Fin (k i)) ⊕ (Σ i, Fin (m i) × Fin 2)) ≤
      Fintype.card n := by
    let g : Fin r ⊕ (Fin c ⊕ Fin c) → ℂ :=
      Sum.elim (fun l => (rs l : ℂ)) (Sum.elim (fun l => ps l) fun l => star (ps l))
    have hg : Function.Injective g := by
      rintro (l | l | l) (l' | l' | l') h <;>
        have him := congrArg Complex.im h <;>
        simp only [g, Sum.elim_inl, Sum.elim_inr, Complex.ofReal_im, Complex.star_def,
          Complex.conj_im] at h him
      · rw [rs.injective (Complex.ofReal_injective h)]
      · linarith [hps_im l']
      · linarith [hps_im l']
      · linarith [hps_im l]
      · rw [ps.injective h]
      · linarith [hps_im l, hps_im l']
      · linarith [hps_im l]
      · linarith [hps_im l, hps_im l']
      · rw [ps.injective (star_injective h)]
    have hsum : ∑ l, Module.finrank ℂ (fc.maxGenEigenspace (rs l : ℂ)) +
        (∑ l, Module.finrank ℂ (fc.maxGenEigenspace (ps l)) +
          ∑ l, Module.finrank ℂ (fc.maxGenEigenspace (star (ps l)))) ≤ Fintype.card n := by
      have h := sum_finrank_le_of_iSupIndep (fc.independent_maxGenEigenspace.comp hg)
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Module.finrank_fintype_fun_eq_card] at h
      exact h
    have hR' : ∀ l, ∑ t, kR l t ≤ Module.finrank ℂ (fc.maxGenEigenspace (rs l)) := fun l => by
      have h := Module.finrank_eq_card_basis (Module.Basis.mk (hliR l) (hspR l).ge)
      simp only [Fintype.card_sigma, Fintype.card_fin] at h
      rw [← h]
      exact finrank_maxGenEigenspace_le_complexify A (rs l)
    have hC' : ∀ l, ∑ t, kC l t = Module.finrank ℂ (fc.maxGenEigenspace (ps l)) := fun l => by
      have h := Module.finrank_eq_card_basis (Module.Basis.mk (hliC l) (hspC l).ge)
      simp only [Fintype.card_sigma, Fintype.card_fin] at h
      exact h.symm
    have hk : ∑ i, k i = ∑ l, ∑ t, kR l t :=
      (σR.symm.sum_comp fun x => kR x.1 x.2).trans (Fintype.sum_sigma _)
    have hm : ∑ i, m i = ∑ l, ∑ t, kC l t :=
      (σC.symm.sum_comp fun x => kC x.1 x.2).trans (Fintype.sum_sigma _)
    have h1 : ∑ l, ∑ t, kR l t ≤ ∑ l, Module.finrank ℂ (fc.maxGenEigenspace (rs l : ℂ)) :=
      Finset.sum_le_sum fun l _ => hR' l
    have h2 : ∑ l, ∑ t, kC l t ≤ ∑ l, Module.finrank ℂ (fc.maxGenEigenspace (star (ps l))) :=
      Finset.sum_le_sum fun l _ => (hC' l).trans_le (finrank_maxGenEigenspace_le_star A (ps l))
    have h3 : ∑ l, ∑ t, kC l t = ∑ l, Module.finrank ℂ (fc.maxGenEigenspace (ps l)) :=
      Finset.sum_congr rfl fun l _ => hC' l
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
      ← Finset.sum_mul, hk, hm]
    omega
  -- so the vectors `Y` are a basis of `ℂⁿ`, hence of `ℝⁿ`
  have hcard : Fintype.card ((Σ i, Fin (k i)) ⊕ (Σ i, Fin (m i) × Fin 2)) = Fintype.card n := by
    refine le_antisymm hcard_le ?_
    have h : Module.finrank ℂ V ≤ _ := finrank_range_le_card (R := ℂ) fun s r => (Y s r : ℂ)
    rwa [top_unique hspan, finrank_top, Module.finrank_fintype_fun_eq_card] at h
  have hliC : LinearIndependent ℂ fun s r => (Y s r : ℂ) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan (by simp [hcard])
  have hli : LinearIndependent ℝ Y := by
    rw [Fintype.linearIndependent_iff] at hliC ⊢
    intro g hg s
    exact_mod_cast hliC (fun s => (g s : ℂ)) (by
      funext r
      simpa using congrArg (fun y : n → ℝ => (y r : ℂ)) hg) s
  let bY := basisOfLinearIndependentOfCardEqFinrank' Y hli (by simp [hcard])
  have hP : P = (Pi.basisFun ℝ n).toMatrix bY := by
    ext r s
    simp [P, bY, Module.Basis.toMatrix_apply]
  have hQP : bY.toMatrix (Pi.basisFun ℝ n) * P = 1 := by
    rw [hP]
    exact Module.Basis.toMatrix_mul_toMatrix_flip _ _
  have hPQ : P * bY.toMatrix (Pi.basisFun ℝ n) = 1 := by
    rw [hP]
    exact Module.Basis.toMatrix_mul_toMatrix_flip _ _
  -- `T = M⁻¹`, `M` the matrix of the columns `Y` labelled through `e`
  let e := Fintype.equivOfCardEq hcard
  let T : GL n ℝ := ⟨(bY.toMatrix (Pi.basisFun ℝ n)).submatrix e.symm id, P.submatrix id e.symm,
    by rw [← submatrix_mul _ _ _ id _ Function.bijective_id, hQP, submatrix_one_equiv],
    by rw [submatrix_mul_equiv, hPQ, submatrix_id_id]⟩
  have hT : (↑T⁻¹ : Matrix n n ℝ).submatrix id e = P := by
    ext r s
    simp [T]
  refine ⟨_, _, ν, k, a, b, m, e, T, fun i => (hR _ _).1, fun i => (hC _ _).1, fun i => hps_im _,
    ?_⟩
  rw [conj_eq_realJordanMatrix_iff, hT]
  exact hAP

/-- If `T A T⁻¹` is the real Jordan matrix, the columns of `T⁻¹`, labelled through `e`, are
nonzero and satisfy `A P = P J`. -/
private theorem exists_columns_of_eq_realJordanMatrix {A : Matrix n n ℝ} {T : GL n ℝ}
    {p q : ℕ} {ν : Fin p → ℝ} {k : Fin p → ℕ} {a b : Fin q → ℝ} {m : Fin q → ℕ}
    {e : (Σ i, Fin (k i)) ⊕ (Σ i, Fin (m i) × Fin 2) ≃ n}
    (hJ : (T : Matrix n n ℝ) * A * (↑T⁻¹ : Matrix n n ℝ) = realJordanMatrix ν k a b m e) :
    ∃ P : Matrix n ((Σ i, Fin (k i)) ⊕ (Σ i, Fin (m i) × Fin 2)) ℝ,
      (∀ s, P *ᵥ Pi.single s 1 ≠ 0) ∧
        ∀ v, A *ᵥ (P *ᵥ v) = P *ᵥ (realJordanMatrix ν k a b m (Equiv.refl _) *ᵥ v) := by
  refine ⟨(↑T⁻¹ : Matrix n n ℝ).submatrix id e, fun s hs => ?_, fun v => ?_⟩
  · have h1 : (T : Matrix n n ℝ).submatrix e id * (↑T⁻¹ : Matrix n n ℝ).submatrix id e = 1 := by
      rw [← submatrix_mul _ _ e id e Function.bijective_id, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, submatrix_one_equiv]
    have h2 := congrArg ((T : Matrix n n ℝ).submatrix e id *ᵥ ·) hs
    simp only [mulVec_mulVec, h1, one_mulVec, mulVec_zero] at h2
    simpa using congrFun h2 s
  · rw [mulVec_mulVec, conj_eq_realJordanMatrix_iff.1 hJ, ← mulVec_mulVec]

omit [DecidableEq n] in
/-- A real matrix acts on `u + iv` through its action on `u` and on `v`. -/
private theorem complexify_mulVec_mk (A : Matrix n n ℝ) (u v : n → ℝ) :
    A.complexify *ᵥ (fun r => (⟨u r, v r⟩ : ℂ)) = fun r => ⟨(A *ᵥ u) r, (A *ᵥ v) r⟩ := by
  funext r
  apply Complex.ext
  · simpa using (congrFun (complexify_mulVec_re A fun r => ⟨u r, v r⟩) r).symm
  · simpa using (congrFun (complexify_mulVec_im A fun r => ⟨u r, v r⟩) r).symm

/-- At a semisimple eigenvalue `ξ` there is no Jordan chain of length two: `A w₀ = ξ w₀` and
`A w₁ = ξ w₁ + w₀` force `w₀ = 0`. -/
private theorem eq_zero_of_isSemisimpleEigenvalue {A : Matrix n n ℂ} {ξ : ℂ}
    (hξ : IsSemisimpleEigenvalue A ξ) {w₀ w₁ : n → ℂ} (h₀ : A *ᵥ w₀ = ξ • w₀)
    (h₁ : A *ᵥ w₁ = ξ • w₁ + w₀) : w₀ = 0 := by
  rw [isSemisimpleEigenvalue_iff_maxGenEigenspace] at hξ
  have hw₁ : w₁ ∈ Module.End.maxGenEigenspace A.mulVecLin ξ := by
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨2, ?_⟩
    simp [pow_two, h₁, h₀]
  rw [hξ, Module.End.mem_eigenspace_iff, mulVecLin_apply, h₁] at hw₁
  simpa using hw₁

/-- Every block eigenvalue of a real Jordan form of `A` is an eigenvalue of `A`. -/
@[blueprint "lem:mem-spectrum-of-eq-realJordanMatrix"
  (title := "Real block eigenvalues are eigenvalues")
  (latexEnv := "lemma")
  (statement := /-- If $T A T^{-1}$ is a real Jordan matrix (\cref{def:realJordanMatrix}), $T$
    real invertible, then every real block eigenvalue $\nu_i$ with $k_i \ge 1$ and every
    $a_i + \mathrm{i} b_i$ with $m_i \ge 1$ is an eigenvalue of $A$. -/)
  (proof := /-- Similar matrices have the same spectrum. The first standard basis vector of a
    block $J_k(\nu)$ is an eigenvector for $\nu$. For a block $C_m(a, b)$, the complex vector
    $e_1 + \mathrm{i} e_2$ supported on its first $2 \times 2$ position is an eigenvector of the
    complexified real Jordan matrix for $a + \mathrm{i} b$, since
    $\left[\begin{smallmatrix} a & b \\ -b & a \end{smallmatrix}\right]
    \left[\begin{smallmatrix} 1 \\ \mathrm{i} \end{smallmatrix}\right]
    = (a + \mathrm{i} b) \left[\begin{smallmatrix} 1 \\ \mathrm{i} \end{smallmatrix}\right]$.
    -/)]
theorem mem_spectrum_of_eq_realJordanMatrix {A : Matrix n n ℝ} {T : GL n ℝ} {p q : ℕ}
    {ν : Fin p → ℝ}
    {k : Fin p → ℕ} {a b : Fin q → ℝ} {m : Fin q → ℕ}
    {e : (Σ i, Fin (k i)) ⊕ (Σ i, Fin (m i) × Fin 2) ≃ n}
    (hJ : (T : Matrix n n ℝ) * A * (↑T⁻¹ : Matrix n n ℝ) =
      realJordanMatrix ν k a b m e) :
    (∀ i, 0 < k i → (ν i : ℂ) ∈ spectrum ℂ A.complexify) ∧
      ∀ i, 0 < m i → (a i : ℂ) + b i * Complex.I ∈ spectrum ℂ A.complexify := by
  obtain ⟨P, hP, hAP⟩ := exists_columns_of_eq_realJordanMatrix hJ
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · -- the first column `y` of the block `J_k(ν)` is a real eigenvector
    set y := P *ᵥ Pi.single (Sum.inl ⟨i, ⟨0, hi⟩⟩) 1
    have hy : A *ᵥ y = ν i • y := by
      rw [hAP, realJordanMatrix_mulVec_single_inl]
      simp [mulVec_smul, y]
    have hy₀ : y ≠ 0 := hP _
    rw [mem_spectrum_iff_exists_eigenpair]
    refine ⟨fun r => ⟨y r, 0⟩, fun h => hy₀ (funext fun r => ?_), ?_⟩
    · simpa using congrArg Complex.re (congrFun h r)
    · rw [complexify_mulVec_mk, hy, show (fun _ : n => (0 : ℝ)) = 0 from rfl, mulVec_zero]
      funext r
      apply Complex.ext <;> simp
  · -- the first pair `u, v` of the block `C_m(a, b)` gives the eigenvector `u + iv`
    set u := P *ᵥ Pi.single (Sum.inr ⟨i, (⟨0, hi⟩, 0)⟩) 1
    set v := P *ᵥ Pi.single (Sum.inr ⟨i, (⟨0, hi⟩, 1)⟩) 1
    have hu : A *ᵥ u = a i • u - b i • v := by
      rw [hAP, realJordanMatrix_mulVec_single_inr_zero]
      simp [mulVec_sub, mulVec_smul, u, v]
    have hv : A *ᵥ v = b i • u + a i • v := by
      rw [hAP, realJordanMatrix_mulVec_single_inr_one]
      simp [mulVec_add, mulVec_smul, u, v]
    have hu₀ : u ≠ 0 := hP _
    rw [mem_spectrum_iff_exists_eigenpair]
    refine ⟨fun r => ⟨u r, v r⟩, fun h => hu₀ (funext fun r => ?_), ?_⟩
    · simpa using congrArg Complex.re (congrFun h r)
    · rw [complexify_mulVec_mk, hu, hv]
      funext r
      apply Complex.ext
      · simp
      · simp
        ring

/-- The real Jordan blocks of a semisimple eigenvalue have size one: `1 × 1` for a real
eigenvalue, `2 × 2` for a conjugate pair. -/
@[blueprint "lem:size-le-one-of-eq-realJordanMatrix"
  (title := "Semisimple eigenvalues have the smallest real Jordan blocks")
  (latexEnv := "lemma")
  (statement := /-- If $T A T^{-1}$ is a real Jordan matrix (\cref{def:realJordanMatrix}), $T$
    real invertible, and $\lambda$ is a semisimple eigenvalue of $A$
    (\cref{def:isSemisimpleEigenvalue}, over $\mathbb{C}$), then every block $J_{k_i}(\nu_i)$
    with $\nu_i = \lambda$ has $k_i \le 1$ and every block $C_{m_i}(a_i, b_i)$ with
    $a_i + \mathrm{i} b_i = \lambda$ has $m_i \le 1$. -/)
  (proof := /-- At a semisimple eigenvalue $\lambda$ the matrix $A$ has no Jordan chain of
    length two: if $A w_0 = \lambda w_0$ and $A w_1 = \lambda w_1 + w_0$, then $w_1$ lies in the
    generalized eigenspace, which is the eigenspace
    (\cref{lem:isSemisimpleEigenvalue-iff-maxGenEigenspace}), so $A w_1 = \lambda w_1$ and
    $w_0 = 0$. Let $P$ be the columns of $T^{-1}$, so that $AP = PJ$ with $J$ the real Jordan
    matrix; they are nonzero. A block $J_k(\lambda)$ with $k \ge 2$ gives such a chain with
    $w_0 \neq 0$: its first two columns $y_0, y_1$ of $P$ satisfy $A y_0 = \lambda y_0$ and
    $A y_1 = \lambda y_1 + y_0$. So does a block $C_m(a, b)$ with $a + \mathrm{i} b = \lambda$
    and $m \ge 2$: the columns of $C_m(a, b)$ give $A u_j = a u_j - b v_j + u_{j-1}$ and
    $A v_j = b u_j + a v_j + v_{j-1}$ for its columns $u_j, v_j$ of $P$ ($u_{-1} = v_{-1} = 0$),
    so $w_j = u_j + \mathrm{i} v_j$ satisfies $A w_0 = \lambda w_0$ and
    $A w_1 = \lambda w_1 + w_0$. -/)]
theorem size_le_one_of_eq_realJordanMatrix {A : Matrix n n ℝ} {T : GL n ℝ} {p q : ℕ}
    {ν : Fin p → ℝ}
    {k : Fin p → ℕ} {a b : Fin q → ℝ} {m : Fin q → ℕ}
    {e : (Σ i, Fin (k i)) ⊕ (Σ i, Fin (m i) × Fin 2) ≃ n}
    (hJ : (T : Matrix n n ℝ) * A * (↑T⁻¹ : Matrix n n ℝ) =
      realJordanMatrix ν k a b m e)
    {ξ : ℂ} (hξ : IsSemisimpleEigenvalue A.complexify ξ) :
    (∀ i, (ν i : ℂ) = ξ → k i ≤ 1) ∧ ∀ i, (a i : ℂ) + b i * Complex.I = ξ → m i ≤ 1 := by
  obtain ⟨P, hP, hAP⟩ := exists_columns_of_eq_realJordanMatrix hJ
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · -- the first two columns `y₀, y₁` of a block `J_k(ξ)`, `k ≥ 2`, form a chain of length two
    by_contra hk
    set y₀ := P *ᵥ Pi.single (Sum.inl ⟨i, ⟨0, by omega⟩⟩) 1
    set y₁ := P *ᵥ Pi.single (Sum.inl ⟨i, ⟨1, by omega⟩⟩) 1
    have h₀ : A *ᵥ y₀ = ν i • y₀ := by
      rw [hAP, realJordanMatrix_mulVec_single_inl]
      simp [mulVec_smul, y₀]
    have h₁ : A *ᵥ y₁ = ν i • y₁ + y₀ := by
      rw [hAP, realJordanMatrix_mulVec_single_inl]
      simp [mulVec_add, mulVec_smul, y₀, y₁]
    refine (show y₀ ≠ 0 from hP _) (funext fun r => ?_)
    have h := eq_zero_of_isSemisimpleEigenvalue hξ (w₀ := fun r => ⟨y₀ r, 0⟩)
      (w₁ := fun r => ⟨y₁ r, 0⟩) ?_ ?_
    · simpa using congrArg Complex.re (congrFun h r)
    · rw [complexify_mulVec_mk, h₀, show (fun _ : n => (0 : ℝ)) = 0 from rfl, mulVec_zero, ← hi]
      funext r
      apply Complex.ext <;> simp
    · rw [complexify_mulVec_mk, h₁, show (fun _ : n => (0 : ℝ)) = 0 from rfl, mulVec_zero,
        ← hi]
      funext r
      apply Complex.ext <;> simp
  · -- the first two pairs of a block `C_m(a, b)`, `m ≥ 2`, give a chain of length two
    by_contra hm
    set u₀ := P *ᵥ Pi.single (Sum.inr ⟨i, (⟨0, by omega⟩, 0)⟩) 1
    set v₀ := P *ᵥ Pi.single (Sum.inr ⟨i, (⟨0, by omega⟩, 1)⟩) 1
    set u₁ := P *ᵥ Pi.single (Sum.inr ⟨i, (⟨1, by omega⟩, 0)⟩) 1
    set v₁ := P *ᵥ Pi.single (Sum.inr ⟨i, (⟨1, by omega⟩, 1)⟩) 1
    have hu₀ : A *ᵥ u₀ = a i • u₀ - b i • v₀ := by
      rw [hAP, realJordanMatrix_mulVec_single_inr_zero]
      simp [mulVec_sub, mulVec_smul, u₀, v₀]
    have hv₀ : A *ᵥ v₀ = b i • u₀ + a i • v₀ := by
      rw [hAP, realJordanMatrix_mulVec_single_inr_one]
      simp [mulVec_add, mulVec_smul, u₀, v₀]
    have hu₁ : A *ᵥ u₁ = a i • u₁ - b i • v₁ + u₀ := by
      rw [hAP, realJordanMatrix_mulVec_single_inr_zero]
      simp [mulVec_add, mulVec_sub, mulVec_smul, u₀, u₁, v₁]
    have hv₁ : A *ᵥ v₁ = b i • u₁ + a i • v₁ + v₀ := by
      rw [hAP, realJordanMatrix_mulVec_single_inr_one]
      simp [mulVec_add, mulVec_smul, v₀, u₁, v₁]
    refine (show u₀ ≠ 0 from hP _) (funext fun r => ?_)
    have h := eq_zero_of_isSemisimpleEigenvalue hξ (w₀ := fun r => ⟨u₀ r, v₀ r⟩)
      (w₁ := fun r => ⟨u₁ r, v₁ r⟩) ?_ ?_
    · simpa using congrArg Complex.re (congrFun h r)
    · rw [complexify_mulVec_mk, hu₀, hv₀, ← hi]
      funext r
      apply Complex.ext
      · simp
      · simp
        ring
    · rw [complexify_mulVec_mk, hu₁, hv₁, ← hi]
      funext r
      apply Complex.ext
      · simp
      · simp
        ring

end RealJordanForm

/-! ### Bounded exponentials and bounded powers

Ported from the `LinearSystems` library (`Stability/LTI.lean`), stated on the matrix alone. -/

section Growth

open scoped Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `((M - μ I)ᵏ)` as an endomorphism applied to `w` is the matrix power applied to `w`. -/
private lemma pow_sub_smul_apply (M : Matrix n n ℂ) (μ : ℂ) (k : ℕ) (w : n → ℂ) :
    ((M.mulVecLin - μ • (1 : Module.End ℂ (n → ℂ))) ^ k) w = (M - μ • 1) ^ k *ᵥ w := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, pow_succ, ← mulVec_mulVec]
    simp [sub_mulVec, smul_mulVec]

/-- A defective eigenvalue `μ` has a vector `w` with `(M - μI)²w = 0` and `(M - μI)w ≠ 0`. -/
private lemma exists_defective_vec (M : Matrix n n ℂ) (μ : ℂ)
    (h : ¬ IsSemisimpleEigenvalue M μ) :
    ∃ w : n → ℂ, (M - μ • 1) ^ 2 *ᵥ w = 0 ∧ (M - μ • 1) *ᵥ w ≠ 0 := by
  classical
  rw [isSemisimpleEigenvalue_iff_maxGenEigenspace] at h
  have hlt : Module.End.eigenspace M.mulVecLin μ < Module.End.maxGenEigenspace M.mulVecLin μ :=
    lt_of_le_of_ne Module.End.eigenspace_le_maxGenEigenspace (Ne.symm h)
  obtain ⟨v, hv, hve⟩ := IsConcreteLE.exists_of_lt hlt
  rw [Module.End.mem_maxGenEigenspace] at hv
  have hex : ∃ k, (M - μ • 1) ^ k *ᵥ v = 0 := by
    obtain ⟨k, hk⟩ := hv; exact ⟨k, by rwa [pow_sub_smul_apply] at hk⟩
  set m := Nat.find hex
  have hm : (M - μ • 1) ^ m *ᵥ v = 0 := Nat.find_spec hex
  have hmin : ∀ j < m, (M - μ • 1) ^ j *ᵥ v ≠ 0 := fun j hj => Nat.find_min hex hj
  have hv1 : (M - μ • 1) ^ 1 *ᵥ v ≠ 0 := by
    rw [pow_one]; intro h0; apply hve
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
    rwa [sub_mulVec, sub_eq_zero, smul_mulVec, one_mulVec] at h0
  have hm2 : 2 ≤ m := by
    by_contra hlt2
    apply hv1
    rw [show 1 = (1 - m) + m by omega, pow_add, ← mulVec_mulVec, hm, mulVec_zero]
  refine ⟨(M - μ • 1) ^ (m - 2) *ᵥ v, ?_, ?_⟩
  · rw [mulVec_mulVec, ← pow_add, show 2 + (m - 2) = m by omega, hm]
  · rw [mulVec_mulVec, ← pow_succ', show m - 2 + 1 = m - 1 by omega]
    exact hmin _ (by omega)

/-- A property of vectors that holds at `0`, is closed under addition and holds on every
generalized eigenvector `(M - μI)ᵏw = 0`, `μ ∈ σ(M)`, holds for every vector. -/
private lemma forall_of_genEigenvector (M : Matrix n n ℂ) (p : (n → ℂ) → Prop)
    (h0 : p 0) (hadd : ∀ x y, p x → p y → p (x + y))
    (hgen : ∀ μ ∈ spectrum ℂ M, ∀ (k : ℕ) (w : n → ℂ), (M - μ • 1) ^ k *ᵥ w = 0 → p w)
    (v : n → ℂ) : p v := by
  have htop := Module.End.iSup_maxGenEigenspace_eq_top M.mulVecLin
  have hv : v ∈ ⨆ μ, Module.End.maxGenEigenspace M.mulVecLin μ := by
    rw [htop]; trivial
  refine Submodule.iSup_induction _ (motive := p) hv ?_ h0 hadd
  intro μ w hw
  by_cases hw0 : w = 0
  · rw [hw0]; exact h0
  rw [Module.End.mem_maxGenEigenspace] at hw
  obtain ⟨k, hk⟩ := hw
  have hμ : μ ∈ spectrum ℂ M := by
    rw [← Matrix.spectrum_toLin', Matrix.toLin'_apply',
      ← Module.End.hasEigenvalue_iff_mem_spectrum]
    exact Module.End.hasEigenvalue_of_hasGenEigenvalue (k := k)
      ((Submodule.ne_bot_iff _).2 ⟨w, Module.End.mem_genEigenspace_nat.2 (LinearMap.mem_ker.2 hk),
        hw0⟩)
  rw [pow_sub_smul_apply] at hk
  exact hgen μ hμ k w hk

/-- Along a generalized eigenvector, `(M - μI)ᵏv = 0`, the exponential is a finite sum,
`e^{tM}v = e^{tμ} ∑_{i<k} tⁱ/i! (M - μI)ⁱ v`. -/
private lemma exp_smul_mulVec_of_pow_mulVec_eq_zero (M : Matrix n n ℂ) (μ : ℂ) (k : ℕ)
    (v : n → ℂ) (hv : (M - μ • 1) ^ k *ᵥ v = 0) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • M) *ᵥ v = Complex.exp ((t : ℂ) * μ) •
      ∑ i ∈ Finset.range k, ((i.factorial : ℂ)⁻¹ * (t : ℂ) ^ i) • ((M - μ • 1) ^ i *ᵥ v) := by
  set N := M - μ • (1 : Matrix n n ℂ) with hN
  let L : Matrix n n ℂ →L[ℂ] (n → ℂ) := LinearMap.toContinuousLinearMap
    { toFun := fun X => X *ᵥ v
      map_add' := fun X Y => add_mulVec X Y v
      map_smul' := fun c X => smul_mulVec c X v }
  have hfin : NormedSpace.exp ((t : ℂ) • N) *ᵥ v =
      ∑ i ∈ Finset.range k, ((i.factorial : ℂ)⁻¹ * (t : ℂ) ^ i) • (N ^ i *ᵥ v) := by
    have hs := L.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • N))
    have hz : ∀ i ∉ Finset.range k,
        L (((i.factorial : ℂ)⁻¹) • ((t : ℂ) • N) ^ i) = 0 := by
      intro i hi
      simp only [Finset.mem_range, not_lt] at hi
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
      change (((k + j).factorial : ℂ)⁻¹ • ((t : ℂ) • N) ^ (k + j)) *ᵥ v = 0
      rw [smul_pow, smul_smul, smul_mulVec, pow_add, add_comm k j, pow_add, ← mulVec_mulVec, hv,
        mulVec_zero, smul_zero]
    have := hs.unique (hasSum_sum_of_ne_finset_zero hz)
    change L _ = _
    erw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (((i.factorial : ℂ)⁻¹) • ((t : ℂ) • N) ^ i) *ᵥ v = _
    rw [smul_pow, smul_smul, smul_mulVec]
  have h1 : (t : ℂ) • M = ((t : ℂ) * μ) • (1 : Matrix n n ℂ) + (t : ℂ) • N := by
    rw [hN, smul_sub, mul_smul]; abel
  have hc : Commute (((t : ℂ) * μ) • (1 : Matrix n n ℂ)) ((t : ℂ) • N) :=
    ((Commute.one_left N).smul_left _).smul_right _
  have he : NormedSpace.exp (((t : ℂ) * μ) • (1 : Matrix n n ℂ)) =
      Complex.exp ((t : ℂ) * μ) • (1 : Matrix n n ℂ) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
      Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.algebraMap_exp_comm _).symm
  have hsplit : NormedSpace.exp ((t : ℂ) • M) =
      Complex.exp ((t : ℂ) * μ) • NormedSpace.exp ((t : ℂ) • N) :=
    calc NormedSpace.exp ((t : ℂ) • M)
        = NormedSpace.exp (((t : ℂ) * μ) • (1 : Matrix n n ℂ) + (t : ℂ) • N) := by
          rw [h1]
      _ = NormedSpace.exp (((t : ℂ) * μ) • (1 : Matrix n n ℂ)) *
            NormedSpace.exp ((t : ℂ) • N) := NormedSpace.exp_add_of_commute hc
      _ = _ := by erw [he]; rw [smul_mul_assoc, one_mul]
  rw [hsplit, smul_mulVec, hfin]

/-- Along a generalized eigenvector whose eigenvalue has `Re μ < 0`, `‖e^{tM}v‖` decays
exponentially. -/
private lemma exists_exp_decay_of_genEigenvector (M : Matrix n n ℂ) (μ : ℂ) (hμ : μ.re < 0) (k : ℕ)
    (v : n → ℂ) (hv : (M - μ • 1) ^ k *ᵥ v = 0) :
    ∃ C β : ℝ, 0 < β ∧ ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp ((t : ℂ) • M) *ᵥ v‖ ≤ C * Real.exp (-β * t) := by
  set N := M - μ • (1 : Matrix n n ℂ) with hN
  set β := -μ.re / 2 with hβ
  have hβpos : 0 < β := by rw [hβ]; linarith
  refine ⟨∑ i ∈ Finset.range k, ‖N ^ i *ᵥ v‖ / β ^ i, β, hβpos, fun t ht => ?_⟩
  rw [exp_smul_mulVec_of_pow_mulVec_eq_zero M μ k v hv t, norm_smul, Complex.norm_exp]
  have hre : ((t : ℂ) * μ).re = t * μ.re := by simp
  rw [hre]
  have hterm : ∀ i ∈ Finset.range k,
      ‖((i.factorial : ℂ)⁻¹ * (t : ℂ) ^ i) • (N ^ i *ᵥ v)‖ ≤
        Real.exp (β * t) * (‖N ^ i *ᵥ v‖ / β ^ i) := by
    intro i _
    rw [norm_smul, norm_mul, norm_inv, norm_pow, Complex.norm_real, Complex.norm_natCast,
      Real.norm_of_nonneg ht]
    have hfac := Real.pow_div_factorial_le_exp _ (mul_nonneg hβpos.le ht) i
    have hpos : 0 < β ^ i := pow_pos hβpos i
    have : (i.factorial : ℝ)⁻¹ * t ^ i = (β * t) ^ i / i.factorial / β ^ i := by
      rw [mul_pow]; field_simp
    rw [this]
    calc (β * t) ^ i / i.factorial / β ^ i * ‖N ^ i *ᵥ v‖
        ≤ Real.exp (β * t) / β ^ i * ‖N ^ i *ᵥ v‖ :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hfac hpos.le) (norm_nonneg _)
      _ = _ := by ring
  calc Real.exp (t * μ.re) * ‖∑ i ∈ Finset.range k,
        ((i.factorial : ℂ)⁻¹ * (t : ℂ) ^ i) • (N ^ i *ᵥ v)‖
      ≤ Real.exp (t * μ.re) * ∑ i ∈ Finset.range k, Real.exp (β * t) * (‖N ^ i *ᵥ v‖ / β ^ i) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm))
          (Real.exp_pos _).le
    _ = (∑ i ∈ Finset.range k, ‖N ^ i *ᵥ v‖ / β ^ i) * Real.exp (-β * t) := by
        rw [← Finset.mul_sum, ← mul_assoc, ← Real.exp_add, mul_comm]
        congr 2
        rw [hβ]; ring

omit [DecidableEq n] in
/-- An entrywise bound on a real matrix `F` bounds every component of `F_ℂ w` by
`B ∑ⱼ |wⱼ|`. -/
private lemma norm_complexify_mulVec_apply_le (F : Matrix n n ℝ) (B : ℝ)
    (hB : ∀ i j, |F i j| ≤ B) (w : n → ℂ) (i : n) :
    ‖(F.complexify *ᵥ w) i‖ ≤ B * ∑ j, ‖w j‖ := by
  simp only [mulVec, dotProduct, complexify_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hB i j) (norm_nonneg _)

/-- An entry of a real matrix is a component of its complexification applied to a standard
basis vector. -/
private lemma abs_apply_eq_norm_complexify_mulVec_single (F : Matrix n n ℝ) (i j : n) :
    |F i j| = ‖(F.complexify *ᵥ Pi.single j 1) i‖ := by
  simp [mulVec, dotProduct, Pi.single_apply]

/-- **Bounded matrix exponential.** `e^{tA}` is bounded on `t ≥ 0` if and only if every
eigenvalue of `A` has `Re λ ≤ 0` and every eigenvalue with `Re λ = 0` is semisimple. -/
@[blueprint "thm:exists-bound-exp-smul-iff"
  (title := "Bounded matrix exponential")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$ the entries of $e^{tA}$ are bounded on
    $t \ge 0$ if and only if every eigenvalue $\lambda$ of $A$ satisfies
    $\operatorname{Re}\lambda \le 0$ and every eigenvalue with $\operatorname{Re}\lambda = 0$ is
    semisimple (\cref{def:isSemisimpleEigenvalue}). -/)
  (proof := /-- Necessity. An eigenvector $w$ for $\lambda$ gives $e^{tA}w = e^{t\lambda}w$, of
    modulus $e^{t \operatorname{Re}\lambda}|w|$, unbounded if $\operatorname{Re}\lambda > 0$. If
    $\operatorname{Re}\lambda = 0$ and $\lambda$ is defective, there is $w$ with
    $(A - \lambda I)^2 w = 0 \neq u = (A - \lambda I) w$; then
    $e^{tA}w = e^{t\lambda}(w + t u)$, whose modulus grows like $t |u|$.
    Sufficiency. $\mathbb{C}^n$ is the sum of the generalized eigenspaces, so it suffices to bound
    $e^{tA}v$ for $v$ with $(A - \lambda I)^k v = 0$. If $\operatorname{Re}\lambda < 0$,
    $e^{tA}v = e^{t\lambda}\sum_{i < k} \frac{t^i}{i!}(A - \lambda I)^i v$ decays exponentially.
    If $\operatorname{Re}\lambda = 0$, semisimplicity makes $v$ an eigenvector
    (\cref{lem:isSemisimpleEigenvalue-iff-maxGenEigenspace}) and $|e^{tA}v| = |v|$. The columns
    $e^{tA}e_j$ are therefore bounded. -/)]
theorem exists_bound_exp_smul_iff (A : Matrix n n ℝ) :
    (∃ B : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ i j, |NormedSpace.exp (t • A) i j| ≤ B) ↔
      (∀ μ ∈ spectrum ℂ A.complexify, μ.re ≤ 0) ∧
        ∀ μ ∈ spectrum ℂ A.complexify, μ.re = 0 → IsSemisimpleEigenvalue A.complexify μ := by
  constructor
  · rintro ⟨B, hB⟩
    have hbd : ∀ (w : n → ℂ) (i : n) (t : ℝ), 0 ≤ t →
        ‖(NormedSpace.exp ((t : ℂ) • A.complexify) *ᵥ w) i‖ ≤ B * ∑ j, ‖w j‖ := by
      intro w i t ht
      rw [← complexify_smul, ← complexification_exp]
      exact norm_complexify_mulVec_apply_le _ B (hB t ht) w i
    refine ⟨fun lam hlam => ?_, fun lam hlam hre => ?_⟩
    · by_contra hpos
      replace hpos := not_le.1 hpos
      obtain ⟨w, hw0, hw⟩ := (mem_spectrum_iff_exists_eigenpair _ lam).1 hlam
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hw0
      have htend : Tendsto (fun t : ℝ => Real.exp (t * lam.re) * ‖w i‖) atTop atTop :=
        (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const hpos)).atTop_mul_const
          (norm_pos_iff.2 hi)
      obtain ⟨t, ht⟩ := ((htend.eventually_gt_atTop (B * ∑ j, ‖w j‖)).and
        (eventually_ge_atTop 0)).exists
      have := hbd w i t ht.2
      rw [exp_mulVec_of_mulVec_eq_smul _ ((t : ℂ) * lam) w (by rw [smul_mulVec, hw, smul_smul]),
        ← Complex.exp_eq_exp_ℂ, Pi.smul_apply, smul_eq_mul, norm_mul,
        Complex.norm_exp] at this
      have hre : ((t : ℂ) * lam).re = t * lam.re := by simp
      rw [hre] at this
      linarith [ht.1]
    · by_contra hss
      obtain ⟨w, hw2, hw1⟩ := exists_defective_vec A.complexify lam hss
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hw1
      set u := (A.complexify - lam • 1) *ᵥ w
      have hexp : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • A.complexify) *ᵥ w =
          Complex.exp (t * lam) • (w + (t : ℂ) • u) := by
        intro t
        rw [exp_smul_mulVec_of_pow_mulVec_eq_zero _ lam 2 w hw2 t]
        simp [Finset.sum_range_succ, u]
      have hlow : ∀ t : ℝ, 0 ≤ t → t * ‖u i‖ - ‖w i‖ ≤ B * ∑ j, ‖w j‖ := by
        intro t ht
        have := hbd w i t ht
        rw [hexp, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_exp] at this
        have hre' : ((t : ℂ) * lam).re = 0 := by simp [hre]
        rw [hre', Real.exp_zero, one_mul] at this
        have h2 : ‖(t : ℂ) • u i‖ ≤ ‖(w + (t : ℂ) • u) i‖ + ‖w i‖ := by
          calc ‖(t : ℂ) • u i‖ = ‖(w + (t : ℂ) • u) i - w i‖ := by simp
            _ ≤ _ := norm_sub_le _ _
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht] at h2
        linarith
      have hu : 0 < ‖u i‖ := norm_pos_iff.2 hi
      set c := |B * ∑ j, ‖w j‖| + ‖w i‖ + 1
      have hc : 0 ≤ c / ‖u i‖ := by positivity
      have := hlow _ hc
      rw [div_mul_cancel₀ _ hu.ne'] at this
      linarith [le_abs_self (B * ∑ j, ‖w j‖)]
  · rintro ⟨hle, hss⟩
    have hbv : ∀ v : n → ℂ, ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
        ‖NormedSpace.exp ((t : ℂ) • A.complexify) *ᵥ v‖ ≤ C := by
      refine forall_of_genEigenvector A.complexify (fun v => ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
        ‖NormedSpace.exp ((t : ℂ) • A.complexify) *ᵥ v‖ ≤ C) ⟨0, fun t _ => by simp⟩ ?_ ?_
      · rintro x y ⟨C₁, h₁⟩ ⟨C₂, h₂⟩
        exact ⟨C₁ + C₂, fun t ht => by
          rw [mulVec_add]; exact (norm_add_le _ _).trans (add_le_add (h₁ t ht) (h₂ t ht))⟩
      · intro μ hspec k w hk
        rcases (hle μ hspec).lt_or_eq with hneg | hzero
        · obtain ⟨C, β, hβ, hC⟩ := exists_exp_decay_of_genEigenvector _ μ hneg k w hk
          refine ⟨|C|, fun t ht => (hC t ht).trans ?_⟩
          calc C * Real.exp (-β * t) ≤ |C| * Real.exp (-β * t) :=
                mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
            _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left
                (Real.exp_le_one_iff.2 (by nlinarith)) (abs_nonneg C)
            _ = |C| := mul_one _
        · have hw : w ∈ Module.End.maxGenEigenspace A.complexify.mulVecLin μ := by
            rw [Module.End.mem_maxGenEigenspace]
            exact ⟨k, by rw [pow_sub_smul_apply]; exact hk⟩
          have he : w ∈ Module.End.eigenspace A.complexify.mulVecLin μ := by
            rw [← (isSemisimpleEigenvalue_iff_maxGenEigenspace _ μ).1 (hss μ hspec hzero)]
            exact hw
          rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at he
          refine ⟨‖w‖, fun t _ => ?_⟩
          rw [exp_mulVec_of_mulVec_eq_smul _ ((t : ℂ) * μ) w (by rw [smul_mulVec, he, smul_smul]),
            ← Complex.exp_eq_exp_ℂ, norm_smul, Complex.norm_exp]
          have : ((t : ℂ) * μ).re = 0 := by simp [hzero]
          rw [this, Real.exp_zero, one_mul]
    choose C hC using fun j : n => hbv (Pi.single j 1)
    refine ⟨∑ j, |C j|, fun t ht i j => ?_⟩
    rw [abs_apply_eq_norm_complexify_mulVec_single, complexification_exp, complexify_smul]
    exact (norm_le_pi_norm _ i).trans ((hC j t ht).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j))))

/-- Along `w` with `(M - μI)²w = 0`, `M^{t+1}w = μ^{t+1}w + (t+1)μᵗ(M - μI)w`. -/
private lemma pow_succ_mulVec_of_sq_mulVec_eq_zero (M : Matrix n n ℂ) (μ : ℂ)
    (w : n → ℂ) (hw2 : (M - μ • 1) ^ 2 *ᵥ w = 0) (t : ℕ) :
    M ^ (t + 1) *ᵥ w = μ ^ (t + 1) • w + (((t + 1 : ℕ) : ℂ) * μ ^ t) • ((M - μ • 1) *ᵥ w) := by
  set u := (M - μ • 1) *ᵥ w with hu
  have hMw : M *ᵥ w = μ • w + u := by
    rw [hu, sub_mulVec, smul_mulVec, one_mulVec]; abel
  have hMu : M *ᵥ u = μ • u := by
    have h0 : (M - μ • 1) *ᵥ u = 0 := by rw [hu, mulVec_mulVec, ← pow_two, hw2]
    rwa [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at h0
  induction t with
  | zero => simp [hMw]
  | succ t ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_add, mulVec_smul, mulVec_smul, hMw, hMu]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring

/-- Along a generalized eigenvector with `|μ| < 1`, the orbit `Mᵗw` is bounded. -/
private lemma exists_bound_pow_mulVec_of_genEigen (M : Matrix n n ℂ) (μ : ℂ) (hμ : ‖μ‖ < 1)
    (k : ℕ) (w : n → ℂ) (hk : (M - μ • 1) ^ k *ᵥ w = 0) :
    ∃ C : ℝ, ∀ t : ℕ, ‖M ^ t *ᵥ w‖ ≤ C := by
  induction k generalizing w with
  | zero => exact ⟨0, fun t => by simp_all⟩
  | succ k ih =>
    set u := (M - μ • 1) *ᵥ w with hu
    obtain ⟨B, hB⟩ := ih u (by rw [hu, mulVec_mulVec, ← pow_succ]; exact hk)
    have hMw : M *ᵥ w = μ • w + u := by
      rw [hu, sub_mulVec, smul_mulVec, one_mulVec]; abel
    have h1 : 0 < 1 - ‖μ‖ := by linarith
    refine ⟨max ‖w‖ (B / (1 - ‖μ‖)), fun t => ?_⟩
    induction t with
    | zero => simp
    | succ t iht =>
      have hstep : M ^ (t + 1) *ᵥ w = μ • (M ^ t *ᵥ w) + M ^ t *ᵥ u := by
        rw [pow_succ, ← mulVec_mulVec, hMw, mulVec_add, mulVec_smul]
      rw [hstep]
      have hCB : B ≤ (1 - ‖μ‖) * max ‖w‖ (B / (1 - ‖μ‖)) := by
        have := le_max_right ‖w‖ (B / (1 - ‖μ‖))
        rw [div_le_iff₀ h1] at this; linarith
      calc ‖μ • (M ^ t *ᵥ w) + M ^ t *ᵥ u‖ ≤ ‖μ‖ * ‖M ^ t *ᵥ w‖ + B :=
            (norm_add_le _ _).trans (add_le_add (norm_smul_le _ _) (hB t))
        _ ≤ ‖μ‖ * max ‖w‖ (B / (1 - ‖μ‖)) + B :=
            by gcongr
        _ ≤ max ‖w‖ (B / (1 - ‖μ‖)) := by linarith

/-- If every eigenvalue has `|μ| < 1`, or `|μ| ≤ 1` and is semisimple, every orbit `Mᵗv` is
bounded. -/
private lemma exists_bound_pow_mulVec (M : Matrix n n ℂ)
    (h : ∀ μ ∈ spectrum ℂ M, ‖μ‖ < 1 ∨ (‖μ‖ ≤ 1 ∧ IsSemisimpleEigenvalue M μ))
    (v : n → ℂ) : ∃ C : ℝ, ∀ t : ℕ, ‖M ^ t *ᵥ v‖ ≤ C := by
  refine forall_of_genEigenvector M (fun v => ∃ C : ℝ, ∀ t : ℕ, ‖M ^ t *ᵥ v‖ ≤ C)
    ⟨0, fun t => by simp⟩ ?_ ?_ v
  · rintro x y ⟨C₁, h₁⟩ ⟨C₂, h₂⟩
    exact ⟨C₁ + C₂, fun t => by
      rw [mulVec_add]; exact (norm_add_le _ _).trans (add_le_add (h₁ t) (h₂ t))⟩
  · intro μ hμ k w hk
    rcases h μ hμ with hlt | ⟨hle, hss⟩
    · exact exists_bound_pow_mulVec_of_genEigen M μ hlt k w hk
    · have hw : w ∈ Module.End.maxGenEigenspace M.mulVecLin μ := by
        rw [Module.End.mem_maxGenEigenspace]; exact ⟨k, by rw [pow_sub_smul_apply]; exact hk⟩
      have he : w ∈ Module.End.eigenspace M.mulVecLin μ := by
        rw [← (isSemisimpleEigenvalue_iff_maxGenEigenspace _ μ).1 hss]; exact hw
      rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at he
      refine ⟨‖w‖, fun t => ?_⟩
      rw [pow_mulVec_of_mulVec_eq_smul he t, norm_smul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hle)

/-- **Bounded matrix powers.** The powers `Aᵏ` are bounded if and only if every eigenvalue of `A`
has `|λ| ≤ 1` and every eigenvalue with `|λ| = 1` is semisimple. -/
@[blueprint "thm:exists-bound-pow-iff"
  (title := "Bounded matrix powers")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$ the entries of the powers $A^k$,
    $k \in \mathbb{N}$, are bounded if and only if every eigenvalue $\lambda$ of $A$ satisfies
    $|\lambda| \le 1$ and every eigenvalue with $|\lambda| = 1$ is semisimple
    (\cref{def:isSemisimpleEigenvalue}). -/)
  (proof := /-- Necessity. An eigenvector $w$ for $\lambda$ gives $A^k w = \lambda^k w$, unbounded
    if $|\lambda| > 1$. If $|\lambda| = 1$ and $\lambda$ is defective, there is $w$ with
    $(A - \lambda I)^2 w = 0 \neq u = (A - \lambda I)w$; then
    $A^{k+1} w = \lambda^{k+1} w + (k+1)\lambda^k u$, whose modulus grows like $(k+1)|u|$.
    Sufficiency. It suffices to bound $A^k v$ for $v$ with $(A - \lambda I)^j v = 0$, since
    $\mathbb{C}^n$ is the sum of the generalized eigenspaces. If $|\lambda| < 1$, induction on
    $j$: with $u = (A - \lambda I)v$ bounded by $B$ along the orbit,
    $|A^{k+1}v| \le |\lambda| |A^k v| + B$ stays below $\max\{|v|, B/(1 - |\lambda|)\}$. If
    $|\lambda| = 1$, semisimplicity makes $v$ an eigenvector and $|A^k v| = |v|$. -/)]
theorem exists_bound_pow_iff (A : Matrix n n ℝ) :
    (∃ B : ℝ, ∀ k : ℕ, ∀ i j, |(A ^ k) i j| ≤ B) ↔
      (∀ μ ∈ spectrum ℂ A.complexify, ‖μ‖ ≤ 1) ∧
        ∀ μ ∈ spectrum ℂ A.complexify, ‖μ‖ = 1 → IsSemisimpleEigenvalue A.complexify μ := by
  constructor
  · rintro ⟨B, hB⟩
    have hbd : ∀ (t : ℕ) (w : n → ℂ) (i : n),
        ‖(A.complexify ^ t *ᵥ w) i‖ ≤ B * ∑ j, ‖w j‖ := by
      intro t w i
      rw [← complexify_pow]
      exact norm_complexify_mulVec_apply_le _ B (hB t) w i
    refine ⟨fun lam hlam => ?_, fun lam hlam hre => ?_⟩
    · by_contra hgt
      replace hgt := not_le.1 hgt
      obtain ⟨w, hw0, hw⟩ := (mem_spectrum_iff_exists_eigenpair _ lam).1 hlam
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hw0
      have htend : Tendsto (fun t : ℕ => ‖lam‖ ^ t * ‖w i‖) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt hgt).atTop_mul_const (norm_pos_iff.2 hi)
      obtain ⟨t, ht⟩ := (htend.eventually_gt_atTop (B * ∑ j, ‖w j‖)).exists
      have := hbd t w i
      rw [pow_mulVec_of_mulVec_eq_smul hw t, Pi.smul_apply, smul_eq_mul, norm_mul,
        norm_pow] at this
      linarith
    · by_contra hss
      obtain ⟨w, hw2, hw1⟩ := exists_defective_vec A.complexify lam hss
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hw1
      set u := (A.complexify - lam • 1) *ᵥ w
      have hlow : ∀ t : ℕ, ((t : ℝ) + 1) * ‖u i‖ - ‖w i‖ ≤ B * ∑ j, ‖w j‖ := by
        intro t
        have := hbd (t + 1) w i
        rw [pow_succ_mulVec_of_sq_mulVec_eq_zero _ lam w hw2 t] at this
        set v := lam ^ (t + 1) • w + (((t + 1 : ℕ) : ℂ) * lam ^ t) • u with hv
        have h2 : ‖(((t + 1 : ℕ) : ℂ) * lam ^ t) • u i‖ ≤ ‖v i‖ + ‖lam ^ (t + 1) • w i‖ := by
          calc ‖(((t + 1 : ℕ) : ℂ) * lam ^ t) • u i‖ = ‖v i - lam ^ (t + 1) • w i‖ := by
                simp [hv]
            _ ≤ _ := norm_sub_le _ _
        rw [norm_smul, norm_mul, norm_pow, hre, one_pow, mul_one, norm_smul, norm_pow, hre,
          one_pow, one_mul, Complex.norm_natCast] at h2
        push_cast at h2 this
        exact (sub_le_iff_le_add.2 h2).trans (by simpa [u] using this)
      have hu : 0 < ‖u i‖ := norm_pos_iff.2 hi
      obtain ⟨t, ht⟩ := exists_nat_gt ((|B * ∑ j, ‖w j‖| + ‖w i‖ + 1) / ‖u i‖)
      have := hlow t
      rw [div_lt_iff₀ hu] at ht
      nlinarith [le_abs_self (B * ∑ j, ‖w j‖)]
  · rintro ⟨hle, hss⟩
    have hb := exists_bound_pow_mulVec A.complexify fun μ hμ => by
      rcases (hle μ hμ).lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.le, hss μ hμ h⟩
    choose C hC using fun j : n => hb (Pi.single j 1)
    refine ⟨∑ j, |C j|, fun t i j => ?_⟩
    rw [abs_apply_eq_norm_complexify_mulVec_single, complexify_pow]
    exact (norm_le_pi_norm _ i).trans ((hC j t).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j))))

end Growth

end Matrix
