/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import ControlLib.MatrixAlgebra.Metzler
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.Combinatorics.Quiver.ConnectedComponent
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank
public import ControlLib.MatrixAlgebra.Exponential
public import ControlLib.LinearSystems.Stability.DefsStability
import ControlLib.LinearSystems.Stability.Continuous.Hurwitz
import ControlLib.MatrixAlgebra.HermitianEigen
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Laplacian matrices

The consensus space `span {𝟙}` and the projection `Πₙ = Iₙ - (1/n) 𝟙 𝟙ᵀ` onto its perpendicular
complement: `Πₙ` is idempotent, positive semidefinite and its own square root, and fixes matrices
with zero column sums.  Laplacian matrices: `-L` Metzler with zero row sums, the Laplacian of a
weight matrix and its relation to Mathlib's `SimpleGraph.lapMatrix`, the adjacency digraph of a
Laplacian and its globally reachable nodes.  The results: a maximum principle, the kernel
`span {𝟙}` and the range `vᗮ` of a Laplacian with a globally reachable node, the quadratic form
of a weight-balanced Laplacian, and the algebraic connectivity, also as the optimal value of a
linear matrix inequality in `Πₙ`.

Further results: weight-balanced digraphs and zero row sums, the spectrum and rank of a Laplacian
and the sinks of its condensation digraph, the algebraic connectivity as the second smallest
eigenvalue and its monotonicity, the matrix exponential of a Laplacian, and consensus for
Laplacians with a globally reachable node.
-/

@[expose] public section

open Matrix Filter Topology

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### The consensus space and the projection `Πₙ` -/

/-- The consensus space `span {𝟙}`. -/
@[blueprint "def:laplacian-consensusSpace"
  (title := "Consensus space")
  (statement := /-- The \emph{consensus space} is the subspace
    $\operatorname{span}\{\mathbb{1}_n\} \subseteq \mathbb{R}^n$. -/)]
def consensusSpace (ι : Type*) : Submodule ℝ (ι → ℝ) :=
  ℝ ∙ (1 : ι → ℝ)

omit [Fintype ι] [DecidableEq ι] in
/-- Membership in the consensus space `span {𝟙}`. -/
@[blueprint "lem:laplacian-mem-consensusSpace-iff"
  (title := "Membership in the consensus space")
  (latexEnv := "lemma")
  (statement := /-- A vector $v \in \mathbb{R}^n$ lies in the consensus space
    (\cref{def:laplacian-consensusSpace}) if and only if $v = a \mathbb{1}_n$ for some
    $a \in \mathbb{R}$. -/)
  (proof := /-- The span of one vector consists of its multiples. -/)]
theorem mem_consensusSpace_iff
    (v : ι → ℝ) :
    v ∈ consensusSpace ι ↔ ∃ a : ℝ, a • (1 : ι → ℝ) = v :=
  Submodule.mem_span_singleton

omit [DecidableEq ι] in
/-- With more than one node, the consensus space is a proper subspace. -/
@[blueprint "lem:laplacian-consensusSpace-ne-top"
  (title := "The consensus space is proper")
  (latexEnv := "lemma")
  (statement := /-- If $n \ge 2$, the consensus space (\cref{def:laplacian-consensusSpace}) is a
    proper subspace of $\mathbb{R}^n$. -/)
  (proof := /-- For $i_0 \neq j_0$, the basis vector $e_{i_0}$ is not a multiple of
    $\mathbb{1}_n$. -/)]
theorem consensusSpace_ne_top
    (hn : 1 < Fintype.card ι) :
    consensusSpace ι ≠ ⊤ := by
  obtain ⟨i₀, j₀, hij₀⟩ := Fintype.exists_pair_of_one_lt_card hn
  classical
  intro hK
  have hmem : Pi.single i₀ (1 : ℝ) ∈ consensusSpace ι := hK ▸ Submodule.mem_top
  obtain ⟨a, ha⟩ := (mem_consensusSpace_iff _).1 hmem
  have e1 := congrFun ha i₀
  have e2 := congrFun ha j₀
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Pi.single_eq_same] at e1
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
    Pi.single_eq_of_ne hij₀.symm] at e2
  rw [e2] at e1
  exact zero_ne_one e1

namespace Matrix

/-- The projection `Πₙ = Iₙ - (1/n) 𝟙 𝟙ᵀ` onto `span {𝟙}ᗮ`. -/
@[blueprint "def:laplacian-consensusProj"
  (title := "Projection onto the disagreement space")
  (statement := /-- The matrix $\Pi_n = I_n - \frac{1}{n} \mathbb{1}_n \mathbb{1}_n^\top$, the
    orthogonal projection onto $\operatorname{span}\{\mathbb{1}_n\}^\perp$. -/)]
noncomputable def consensusProj (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℝ :=
  1 - ((Fintype.card ι : ℝ)⁻¹) • Matrix.of (fun _ _ ↦ (1 : ℝ))

/-- The entries of `Πₙ = Iₙ - (1/n) 𝟙 𝟙ᵀ`. -/
@[blueprint "lem:laplacian-consensusProj-apply"
  (title := "Entries of the projection")
  (latexEnv := "lemma")
  (statement := /-- The entries of $\Pi_n$ (\cref{def:laplacian-consensusProj}) are
    $(\Pi_n)_{ij} = \delta_{ij} - \frac{1}{n}$. -/)
  (proof := /-- Immediate from the definition. -/)]
theorem consensusProj_apply (i j : ι) :
    consensusProj ι i j = (if i = j then 1 else 0) - (Fintype.card ι : ℝ)⁻¹ := by
  simp [consensusProj, Matrix.one_apply]

/-- `Πₙ x = x - ((1/n) Σᵢ xᵢ) 𝟙`. -/
@[blueprint "lem:laplacian-consensusProj-mulVec"
  (title := "Action of the projection")
  (latexEnv := "lemma")
  (statement := /-- For $x \in \mathbb{R}^n$,
    $\Pi_n x = x - \bigl(\frac{1}{n} \sum_{i} x_i\bigr) \mathbb{1}_n$
    (\cref{def:laplacian-consensusProj}). -/)
  (proof := /-- Expand $\Pi_n x$ entrywise. -/)]
theorem consensusProj_mulVec (x : ι → ℝ) :
    consensusProj ι *ᵥ x = x - ((Fintype.card ι : ℝ)⁻¹ * ∑ i, x i) • (1 : ι → ℝ) := by
  rw [consensusProj, sub_mulVec, one_mulVec, smul_mulVec]
  ext i
  simp [mulVec, dotProduct]

/-- The entries of `Πₙ x` sum to `0`. -/
@[blueprint "lem:laplacian-sum-consensusProj-mulVec"
  (title := "The projection has zero average")
  (latexEnv := "lemma")
  (statement := /-- For $n \ge 1$ and $x \in \mathbb{R}^n$, $\mathbb{1}_n^\top \Pi_n x = 0$
    (\cref{def:laplacian-consensusProj}). -/)
  (proof := /-- By \cref{lem:laplacian-consensusProj-mulVec}, the sum of the entries of
    $\Pi_n x$ is $\sum_i x_i - n \cdot \frac{1}{n} \sum_i x_i = 0$. -/)]
theorem sum_consensusProj_mulVec [Nonempty ι] (x : ι → ℝ) :
    ∑ i, (consensusProj ι *ᵥ x) i = 0 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [consensusProj_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul, sub_self]

/-- `Πₙ` is symmetric. -/
@[blueprint "lem:laplacian-consensusProj-transpose"
  (title := "The projection is symmetric")
  (latexEnv := "lemma")
  (statement := /-- $\Pi_n^\top = \Pi_n$ (\cref{def:laplacian-consensusProj}). -/)
  (proof := /-- Both $I_n$ and $\mathbb{1}_n \mathbb{1}_n^\top$ are symmetric. -/)]
theorem consensusProj_transpose :
    (consensusProj ι)ᵀ = consensusProj ι := by
  rw [consensusProj, transpose_sub, transpose_one, transpose_smul]
  ext i j
  simp

/-- `Πₙ` is idempotent. -/
@[blueprint "lem:laplacian-consensusProj-mul-self"
  (title := "The projection is idempotent")
  (latexEnv := "lemma")
  (statement := /-- $\Pi_n \Pi_n = \Pi_n$ (\cref{def:laplacian-consensusProj}). -/)
  (proof := /-- For $n \ge 1$, the vector $\Pi_n x$ has zero sum
    (\cref{lem:laplacian-sum-consensusProj-mulVec}), so $\Pi_n \Pi_n x = \Pi_n x$
    (\cref{lem:laplacian-consensusProj-mulVec}). For $n = 0$ both sides are the empty
    matrix. -/)]
theorem consensusProj_mul_self :
    consensusProj ι * consensusProj ι = consensusProj ι := by
  cases isEmpty_or_nonempty ι
  · ext i
    exact isEmptyElim i
  refine ext_iff_mulVec.2 fun x ↦ ?_
  rw [← mulVec_mulVec, consensusProj_mulVec (consensusProj ι *ᵥ x), sum_consensusProj_mulVec,
    mul_zero, zero_smul, sub_zero]

/-- The matrix `Πₙ = Iₙ - (1/n) 𝟙 𝟙ᵀ` is positive semidefinite.

Reference: Bullo, *Contraction Theory for Dynamical Systems*
(ed. 2), Section 11.2, the consensus example. -/
@[blueprint "ctds:sec:vector-subspaces:consensus:posSemidef"
  (title := "The consensus projection is positive semidefinite")
  (latexEnv := "lemma")
  (statement := /-- For $n \ge 1$, the matrix $\Pi_n = I_n - \frac{1}{n} \mathbb{1}_n
    \mathbb{1}_n^\top$ (\cref{def:laplacian-consensusProj}) is positive semidefinite.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Section~11.2. -/)
  (proof := /-- $\Pi_n$ is symmetric, and it is idempotent because $\Pi_n x$ has zero sum
    (\cref{lem:laplacian-sum-consensusProj-mulVec}).  Hence
    $\Pi_n = \Pi_n^\top \Pi_n \succeq 0$. -/)]
theorem posSemidef_consensusProj
    [Nonempty ι] :
    (consensusProj ι).PosSemidef := by
  have hidem : (consensusProj ι)ᵀ * consensusProj ι = consensusProj ι := by
    rw [consensusProj_transpose]
    refine ext_iff_mulVec.2 fun x ↦ ?_
    rw [← mulVec_mulVec, consensusProj_mulVec (consensusProj ι *ᵥ x), sum_consensusProj_mulVec,
      mul_zero, zero_smul, sub_zero]
  simpa [hidem] using posSemidef_conjTranspose_mul_self (consensusProj ι)

open scoped MatrixOrder in
/-- `Πₙ` is its own square root. -/
@[blueprint "lem:laplacian-sqrt-consensusProj"
  (title := "The square root of the consensus projection")
  (latexEnv := "lemma")
  (statement := /-- For $n \ge 1$, the positive semidefinite square root of $\Pi_n$
    (\cref{def:laplacian-consensusProj}) is $\Pi_n^{1/2} = \Pi_n$. -/)
  (proof := /-- $\Pi_n$ is positive semidefinite
    (\cref{ctds:sec:vector-subspaces:consensus:posSemidef}) and $\Pi_n \Pi_n = \Pi_n$
    (\cref{lem:laplacian-consensusProj-mul-self}), so $\Pi_n$ is the unique positive
    semidefinite square root of itself. -/)]
theorem sqrt_consensusProj [Nonempty ι] :
    CFC.sqrt (consensusProj ι) = consensusProj ι :=
  CFC.sqrt_unique consensusProj_mul_self (nonneg_iff_posSemidef.2 posSemidef_consensusProj)

/-- `Πₙ M = M` when the columns of `M` sum to `0`. -/
@[blueprint "lem:laplacian-consensusProj-mul-of-vecMul"
  (title := "The consensus projection fixes matrices with zero column sums")
  (latexEnv := "lemma")
  (statement := /-- For $M \in \mathbb{R}^{n \times n}$ with $\mathbb{1}_n^\top M = 0$,
    $\Pi_n M = M$. -/)
  (proof := /-- $\Pi_n = I_n - \frac{1}{n} \mathbb{1}_n \mathbb{1}_n^\top$ and
    $\mathbb{1}_n \mathbb{1}_n^\top M = 0$. -/)]
theorem consensusProj_mul_of_vecMul {M : Matrix ι ι ℝ} (h : 1 ᵥ* M = 0) :
    consensusProj ι * M = M := by
  have hJ : (of fun _ _ ↦ (1 : ℝ)) * M = 0 := by
    ext i j
    simpa [Matrix.mul_apply, vecMul, dotProduct] using congrFun h j
  rw [consensusProj, sub_mul, one_mul, Matrix.smul_mul, hJ, smul_zero, sub_zero]

/-- `Πₙ A = A - (1/n) 𝟙 𝟙ᵀ` when the columns of `A` sum to `1`. -/
@[blueprint "lem:laplacian-consensusProj-mul-of-vecMul-one"
  (title := "The consensus projection times a column-stochastic matrix")
  (latexEnv := "lemma")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$ with
    $\mathbb{1}_n^\top A = \mathbb{1}_n^\top$,
    $\Pi_n A = A - \frac{1}{n} \mathbb{1}_n \mathbb{1}_n^\top$. -/)
  (proof := /-- $\Pi_n = I_n - \frac{1}{n} \mathbb{1}_n \mathbb{1}_n^\top$ and
    $\mathbb{1}_n \mathbb{1}_n^\top A = \mathbb{1}_n \mathbb{1}_n^\top$. -/)]
theorem consensusProj_mul_of_vecMul_one {A : Matrix ι ι ℝ} (h : 1 ᵥ* A = 1) :
    consensusProj ι * A = A - (Fintype.card ι : ℝ)⁻¹ • of fun _ _ ↦ (1 : ℝ) := by
  have hJ : (of fun _ _ ↦ (1 : ℝ)) * A = of fun _ _ ↦ (1 : ℝ) := by
    ext i j
    simpa [Matrix.mul_apply, vecMul, dotProduct] using congrFun h j
  rw [consensusProj, sub_mul, one_mul, Matrix.smul_mul, hJ]

/-- `A Πₙ = A - (1/n) 𝟙 𝟙ᵀ` when the rows of `A` sum to `1`. -/
@[blueprint "lem:laplacian-mul-consensusProj-of-mulVec-one"
  (title := "A row-stochastic matrix times the consensus projection")
  (latexEnv := "lemma")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$ with $A \mathbb{1}_n = \mathbb{1}_n$,
    $A \Pi_n = A - \frac{1}{n} \mathbb{1}_n \mathbb{1}_n^\top$. -/)
  (proof := /-- $\Pi_n = I_n - \frac{1}{n} \mathbb{1}_n \mathbb{1}_n^\top$ and
    $A \mathbb{1}_n \mathbb{1}_n^\top = \mathbb{1}_n \mathbb{1}_n^\top$. -/)]
theorem mul_consensusProj_of_mulVec_one {A : Matrix ι ι ℝ} (h : A *ᵥ 1 = 1) :
    A * consensusProj ι = A - (Fintype.card ι : ℝ)⁻¹ • of fun _ _ ↦ (1 : ℝ) := by
  have hJ : A * (of fun _ _ ↦ (1 : ℝ)) = of fun _ _ ↦ (1 : ℝ) := by
    ext i j
    simpa [Matrix.mul_apply, mulVec, dotProduct] using congrFun h i
  rw [consensusProj, mul_sub, mul_one, Matrix.mul_smul, hJ]

/-- `Mᵀ Πₙ = Mᵀ` when the columns of `M` sum to `0`. -/
@[blueprint "lem:laplacian-transpose-mul-consensusProj-of-vecMul"
  (title := "The transpose of a matrix with zero column sums")
  (latexEnv := "lemma")
  (statement := /-- For $M \in \mathbb{R}^{n \times n}$ with $\mathbb{1}_n^\top M = 0$,
    $M^\top \Pi_n = M^\top$. -/)
  (proof := /-- Transpose \cref{lem:laplacian-consensusProj-mul-of-vecMul}, using
    $\Pi_n^\top = \Pi_n$. -/)]
theorem transpose_mul_consensusProj_of_vecMul {M : Matrix ι ι ℝ} (h : 1 ᵥ* M = 0) :
    Mᵀ * consensusProj ι = Mᵀ := by
  calc Mᵀ * consensusProj ι = Mᵀ * (consensusProj ι)ᵀ := by rw [consensusProj_transpose]
    _ = (consensusProj ι * M)ᵀ := (transpose_mul _ _).symm
    _ = Mᵀ := by rw [consensusProj_mul_of_vecMul h]

/-! ### Laplacian matrices -/

/-! #### Definitions -/

/-- `L` is a Laplacian matrix: `-L` is Metzler (nonpositive off-diagonal entries of `L`) and
`L 𝟙 = 0`. -/
@[blueprint "def:laplacian-isLaplacian"
  (title := "Laplacian matrix")
  (statement := /-- A matrix $L \in \mathbb{R}^{n \times n}$ is a \emph{Laplacian matrix} if
    $-L$ is Metzler, that is, $\ell_{ij} \le 0$ for $i \neq j$, and $L \mathbb{1}_n = 0$. -/)]
def IsLaplacian (L : Matrix ι ι ℝ) : Prop :=
  (-L).IsMetzler ∧ L *ᵥ 1 = 0

/-- The Laplacian of the weights `a`: `L = diag(A 𝟙) - A` with zero diagonal weights.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Definition A.10. -/
@[blueprint "ctds:sec:Laplacian-matrices:digraph-laplacian"
  (title := "Laplacian of a weight matrix")
  (statement := /-- The \emph{Laplacian} of a matrix of weights $A = (a_{ij})$ is
    $L(A) = \operatorname{diag}(A \mathbb{1}_n) - A$ computed with the diagonal of $A$ set to
    zero: $\ell_{ii} = \sum_{k \neq i} a_{ik}$ and $\ell_{ij} = -a_{ij}$ for $i \neq j$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Definition~A.10. -/)]
noncomputable def laplacianOf (a : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if i = j then ∑ k ∈ Finset.univ.erase i, a i k else -a i j

/-- The adjacency matrix `-L` off the diagonal, `0` on the diagonal, of a Laplacian `L`. -/
@[blueprint "def:laplacian-adjOf"
  (title := "Adjacency matrix of a Laplacian")
  (statement := /-- The \emph{adjacency matrix} of $L \in \mathbb{R}^{n \times n}$ is the matrix
    $A(L)$ with $a_{ii} = 0$ and $a_{ij} = -\ell_{ij}$ for $i \neq j$. -/)]
def adjOf (L : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else -L i j

/-- The digraph of `L` has a globally reachable node `k`: a directed path from every node to `k`
in the digraph of the adjacency matrix (Mathlib's `Matrix.toQuiver`, with an edge `i ⟶ j` when
`a_ij > 0`). -/
@[blueprint "def:laplacian-hasGloballyReachableNode"
  (title := "Globally reachable node")
  (statement := /-- The digraph of $L \in \mathbb{R}^{n \times n}$ has a \emph{globally reachable
    node} if there is a node $k$ such that every node $i$ has a directed path to $k$ in the
    digraph with an edge $i \to j$ whenever $a_{ij} > 0$, where $A$ is the adjacency matrix of
    $L$ (\cref{def:laplacian-adjOf}). -/)]
def HasGloballyReachableNode (L : Matrix ι ι ℝ) : Prop :=
  ∃ k, ∀ i, Nonempty (@Quiver.Path ι (adjOf L).toQuiver i k)

/-- The weights `A` are weight-balanced: out-degrees equal in-degrees, `D_out = D_in`, that is,
`A 𝟙 = Aᵀ 𝟙`. -/
@[blueprint "def:laplacian-isWeightBalanced"
  (title := "Weight-balanced digraph")
  (statement := /-- A weighted digraph with adjacency matrix $A$ is \emph{weight-balanced} if
    $D_{\mathrm{out}} = D_{\mathrm{in}}$, that is, $A \mathbb{1}_n = A^\top \mathbb{1}_n$. -/)]
def IsWeightBalanced (A : Matrix ι ι ℝ) : Prop :=
  A *ᵥ 1 = Aᵀ *ᵥ 1

/-- The sinks of the condensation digraph of `L`: the strongly connected components of the
digraph of the adjacency matrix of `L` that no edge leaves. -/
@[blueprint "def:laplacian-sinkComponents"
  (title := "Sinks of the condensation digraph")
  (statement := /-- A strongly connected component $C$ of the digraph of the adjacency matrix of
    $L$ (\cref{def:laplacian-adjOf}) is a \emph{sink} of the condensation digraph if every
    node reachable from a node of $C$ lies in $C$. -/)]
def sinkComponents (L : Matrix ι ι ℝ) :
    Set (@Quiver.StronglyConnectedComponent ι (adjOf L).toQuiver) :=
  {c | ∀ i j : ι, @Quiver.StronglyConnectedComponent.mk ι (adjOf L).toQuiver i = c →
    Nonempty (@Quiver.Path ι (adjOf L).toQuiver i j) →
    @Quiver.StronglyConnectedComponent.mk ι (adjOf L).toQuiver j = c}

omit [DecidableEq κ] in
/-- The rows of a Laplacian sum to zero.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma A.11. -/
@[blueprint "ctds:lemma:zero-row-sums"
  (title := "Zero row sums")
  (latexEnv := "lemma")
  (statement := /-- For every weight matrix $A$, $L(A) \mathbb{1}_n = 0$
    (\cref{ctds:sec:Laplacian-matrices:digraph-laplacian}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~A.11. -/)
  (proof := /-- The diagonal entry $\sum_{k \neq i} a_{ik}$ cancels the off-diagonal entries
    $-a_{ij}$ of row $i$. -/)]
theorem sum_laplacianOf_apply (a : Matrix ι ι ℝ) (i : ι) : ∑ j, laplacianOf a i j = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hL : ∀ j ∈ Finset.univ.erase i, laplacianOf a i j = -a i j :=
    fun j hj => by simp [laplacianOf, (Finset.ne_of_mem_erase hj).symm]
  rw [Finset.sum_congr rfl hL]
  simp [laplacianOf]

omit [DecidableEq κ] in
/-- For symmetric weights the Laplacian is symmetric. -/
@[blueprint "lem:laplacian-laplacianOf-symm"
  (title := "Symmetric weights give a symmetric Laplacian")
  (latexEnv := "lemma")
  (statement := /-- If $A = A^\top$, then $L(A)$ is symmetric
    (\cref{ctds:sec:Laplacian-matrices:digraph-laplacian}). -/)
  (proof := /-- The off-diagonal entries are $-a_{jk} = -a_{kj}$. -/)]
theorem laplacianOf_symm {a : Matrix ι ι ℝ} (ha : a.IsSymm) (j k : ι) :
    laplacianOf a j k = laplacianOf a k j := by
  by_cases h : j = k
  · rw [h]
  · simp only [laplacianOf, of_apply, h, Ne.symm h, ↓reduceIte, ha.apply j k]

omit [DecidableEq κ] in
/-- For symmetric weights the columns of the Laplacian sum to zero. -/
@[blueprint "lem:laplacian-sum-laplacianOf-apply-left"
  (title := "Columns of a symmetric Laplacian sum to zero")
  (latexEnv := "lemma")
  (statement := /-- If $A = A^\top$, then $\mathbb{1}_n^\top L(A) = 0$
    (\cref{ctds:sec:Laplacian-matrices:digraph-laplacian}). -/)
  (proof := /-- Combine \cref{lem:laplacian-laplacianOf-symm} and
    \cref{ctds:lemma:zero-row-sums}. -/)]
theorem sum_laplacianOf_apply_left {a : Matrix ι ι ℝ} (ha : a.IsSymm) (k : ι) :
    ∑ j, laplacianOf a j k = 0 := by
  rw [Finset.sum_congr rfl fun j _ => laplacianOf_symm ha j k, sum_laplacianOf_apply]

omit [DecidableEq κ] in
/-- The Laplacian acts by differences: `(L x)ᵢ = Σⱼ a_ij (xᵢ - xⱼ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (A.2). -/
@[blueprint "ctds:eq:Laplacian-action"
  (title := "The Laplacian acts by differences")
  (latexEnv := "lemma")
  (statement := /-- For every weight matrix $A$ and $x \in \mathbb{R}^n$,
    $(L(A) x)_i = \sum_{j} a_{ij} (x_i - x_j)$
    (\cref{ctds:sec:Laplacian-matrices:digraph-laplacian}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), equation~(A.2). -/)
  (proof := /-- Split off the diagonal term of row $i$.  The diagonal weight $a_{ii}$ contributes
    $a_{ii}(x_i - x_i) = 0$. -/)]
theorem laplacianOf_mulVec_apply (a : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    (laplacianOf a *ᵥ x) i = ∑ j, a i j * (x i - x j) := by
  rw [mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.sum_erase Finset.univ (f := fun j ↦ a i j * (x i - x j)) (a := i) (by simp)]
  have hL : ∀ j ∈ Finset.univ.erase i, laplacianOf a i j * x j = -a i j * x j :=
    fun j hj => by simp [laplacianOf, (Finset.ne_of_mem_erase hj).symm]
  rw [Finset.sum_congr rfl hL]
  simp only [laplacianOf, of_apply, ↓reduceIte, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq κ] in
/-- The Laplacian of the adjacency matrix of a simple graph is Mathlib's graph Laplacian
`SimpleGraph.lapMatrix`. -/
@[blueprint "lem:laplacian-laplacianOf-adjMatrix"
  (title := "Laplacian of a simple graph")
  (latexEnv := "lemma")
  (statement := /-- For a simple graph $G$ with adjacency matrix $A_G$ and degree matrix
    $D_G$, $L(A_G) = D_G - A_G$ (\cref{ctds:sec:Laplacian-matrices:digraph-laplacian}). -/)
  (proof := /-- The diagonal of $A_G$ is zero, so $\sum_{k \neq i} (A_G)_{ik}$ is the degree of
    node $i$. -/)]
theorem laplacianOf_adjMatrix (G : SimpleGraph ι) [DecidableRel G.Adj] :
    laplacianOf (G.adjMatrix ℝ) = G.lapMatrix ℝ := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · rw [laplacianOf, of_apply, Finset.sum_erase _ (by simp)]
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.degree,
      SimpleGraph.neighborFinset_eq_filter]
  · simp [laplacianOf, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hij]

omit [DecidableEq ι] [DecidableEq κ] in
/-- A matrix is a Laplacian if and only if its rows sum to zero, its diagonal is nonnegative and
its off-diagonal entries are nonpositive.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section A.5. -/
@[blueprint "ctds:sec:Laplacian-matrices:laplacian-matrix"
  (title := "Laplacian matrices by their entries")
  (latexEnv := "lemma")
  (statement := /-- $L \in \mathbb{R}^{n \times n}$ is a Laplacian matrix
    (\cref{def:laplacian-isLaplacian}) if and only if its row sums are zero, its diagonal
    entries are nonnegative, and its off-diagonal entries are nonpositive.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Section~A.5. -/)
  (proof := /-- A diagonal entry is minus the sum of the nonpositive off-diagonal entries of its
    row. -/)]
theorem isLaplacian_iff (L : Matrix ι ι ℝ) :
    IsLaplacian L ↔
      (∀ i, ∑ j, L i j = 0) ∧ (∀ i, 0 ≤ L i i) ∧ ∀ i j, i ≠ j → L i j ≤ 0 := by
  classical
  have hrow : L *ᵥ 1 = 0 ↔ ∀ i, ∑ j, L i j = 0 := by
    simp only [funext_iff, mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply]
  have hoff : (-L).IsMetzler ↔ ∀ i j, i ≠ j → L i j ≤ 0 := by
    simp only [IsMetzler, Matrix.neg_apply, Left.nonneg_neg_iff]
  rw [IsLaplacian, hrow, hoff]
  constructor
  · rintro ⟨hoff, hrow⟩
    refine ⟨hrow, fun i ↦ ?_, hoff⟩
    have h := hrow i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
    have : ∑ j ∈ Finset.univ.erase i, L i j ≤ 0 :=
      Finset.sum_nonpos fun j hj ↦ hoff i j (Finset.ne_of_mem_erase hj).symm
    linarith
  · rintro ⟨hrow, -, hoff⟩
    exact ⟨hoff, hrow⟩

omit [DecidableEq κ] in
/-- The Laplacian of nonnegative weights is a Laplacian matrix. -/
@[blueprint "lem:laplacian-isLaplacian-laplacianOf"
  (title := "The Laplacian of a digraph is a Laplacian matrix")
  (latexEnv := "lemma")
  (statement := /-- If $a_{ij} \ge 0$ for $i \neq j$, then $L(A)$
    (\cref{ctds:sec:Laplacian-matrices:digraph-laplacian}) is a Laplacian matrix
    (\cref{def:laplacian-isLaplacian}). -/)
  (proof := /-- The off-diagonal entries are $-a_{ij} \le 0$ and the rows sum to zero by
    \cref{ctds:lemma:zero-row-sums}. -/)]
theorem isLaplacian_laplacianOf {a : Matrix ι ι ℝ} (ha : ∀ i j, i ≠ j → 0 ≤ a i j) :
    IsLaplacian (laplacianOf a) := by
  refine ⟨fun i j hij ↦ ?_, funext fun i ↦ ?_⟩
  · simpa [laplacianOf, hij] using ha i j hij
  · simp only [mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply]
    exact sum_laplacianOf_apply a i

omit [DecidableEq κ] in
/-- A matrix with zero row sums is the Laplacian of its adjacency matrix. -/
@[blueprint "lem:laplacian-laplacianOf-adjOf"
  (title := "A Laplacian is the Laplacian of its digraph")
  (latexEnv := "lemma")
  (statement := /-- If $L \mathbb{1}_n = 0$, then $L = L(A(L))$, where $A(L)$ is the
    adjacency matrix of $L$ (\cref{def:laplacian-adjOf},
    \cref{ctds:sec:Laplacian-matrices:digraph-laplacian}). -/)
  (proof := /-- The off-diagonal entries agree by definition.  The diagonal entry of row $i$ is
    $-\sum_{j \neq i} \ell_{ij}$ because the row sums to zero. -/)]
theorem laplacianOf_adjOf {L : Matrix ι ι ℝ} (hL : L *ᵥ 1 = 0) :
    laplacianOf (adjOf L) = L := by
  ext i j
  by_cases hij : i = j
  · subst hij
    have h := congrFun hL i
    simp only [mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] at h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
    have hs : ∑ k ∈ Finset.univ.erase i, adjOf L i k =
        -∑ k ∈ Finset.univ.erase i, L i k := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k hk ↦ by
        simp [adjOf, (Finset.ne_of_mem_erase hk).symm]
    simp only [laplacianOf, of_apply, ↓reduceIte, hs]
    linarith
  · simp [laplacianOf, adjOf, hij]

omit [DecidableEq κ] in
/-- A digraph is weight-balanced if and only if the columns of its Laplacian sum to zero.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma A.11. -/
@[blueprint "ctds:lemma:zero-row-sums:weight-balanced"
  (title := "Zero column sums and weight balance")
  (latexEnv := "lemma")
  (statement := /-- A weighted digraph with adjacency matrix $A$ is weight-balanced
    (\cref{def:laplacian-isWeightBalanced}) if and only if
    $\mathbb{1}_n^\top L(A) = 0$ (\cref{ctds:sec:Laplacian-matrices:digraph-laplacian}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~A.11. -/)
  (proof := /-- Column $j$ of $L(A)$ sums to $\sum_{k \neq j} a_{jk} - \sum_{i \neq j} a_{ij}$,
    the out-degree minus the in-degree of node $j$. -/)]
theorem isWeightBalanced_iff_vecMul_laplacianOf (a : Matrix ι ι ℝ) :
    IsWeightBalanced a ↔ 1 ᵥ* laplacianOf a = 0 := by
  -- column `k` of `L` sums to the out-weight minus the in-weight of node `k`
  have key : ∀ k, (1 ᵥ* laplacianOf a) k = (a *ᵥ 1) k - (aᵀ *ᵥ 1) k := by
    intro k
    have hoff : ∑ j ∈ Finset.univ.erase k, laplacianOf a j k =
        -∑ j ∈ Finset.univ.erase k, a j k := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j hj ↦ by
        simp [laplacianOf, Finset.ne_of_mem_erase hj]
    simp only [vecMul, dotProduct, Pi.one_apply, one_mul, mulVec, mul_one, transpose_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hoff]
    simp only [laplacianOf, of_apply, ↓reduceIte, Finset.sum_erase_eq_sub (Finset.mem_univ k)]
    ring
  rw [IsWeightBalanced]
  constructor
  · intro h
    funext k
    rw [key, h, sub_self, Pi.zero_apply]
  · intro h
    funext k
    have hk := congrFun h k
    rw [key, Pi.zero_apply] at hk
    exact sub_eq_zero.1 hk

/-! #### Maximum principle -/

omit [Fintype ι] [DecidableEq ι] in
/-- A property preserved along every edge of the digraph of `A` is preserved along its paths. -/
private theorem prop_of_path_toQuiver
    {A : Matrix ι ι ℝ} {P : ι → Prop}
    (h : ∀ a b, P a → 0 < A a b → P b)
    {i j : ι}
    (p : @Quiver.Path ι (toQuiver A) i j)
    (hi : P i) :
    P j := by
  induction p with
  | nil => exact hi
  | cons _ e ih => exact h _ _ ih e.down

omit [DecidableEq ι] in
/-- Row `i` of `L u` for a Laplacian: `(L u)ᵢ = Σⱼ (-Lᵢⱼ) (uᵢ - uⱼ)`. -/
@[blueprint "lem:laplacian-mulVec-apply-eq-sum"
  (title := "A Laplacian acts by differences")
  (latexEnv := "lemma")
  (statement := /-- For a Laplacian matrix $L$ (\cref{def:laplacian-isLaplacian}), every
    $u \in \mathbb{R}^n$ and every node $i$, $(L u)_i = \sum_j (-\ell_{ij}) (u_i - u_j)$. -/)
  (proof := /-- Subtract $u_i \sum_j \ell_{ij} = 0$ from $(L u)_i = \sum_j \ell_{ij} u_j$. -/)]
theorem IsLaplacian.mulVec_apply_eq_sum
    {L : Matrix ι ι ℝ} (hL : IsLaplacian L) (u : ι → ℝ) (i : ι) :
    (L *ᵥ u) i = ∑ j, -L i j * (u i - u j) := by
  have hrow : ∑ j, L i j = 0 := by simpa [mulVec, dotProduct] using congrFun hL.2 i
  have e : ∀ j, -L i j * (u i - u j) = L i j * u j - u i * L i j := fun j ↦ by ring
  rw [Finset.sum_congr rfl fun j _ ↦ e j, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow,
    mul_zero, sub_zero]
  rfl

omit [DecidableEq ι] in
/-- For a Laplacian `L`, at a maximizer `i` of `u`, `(L u)ᵢ ≥ 0`. -/
@[blueprint "lem:laplacian-mulVec-apply-nonneg-of-max"
  (title := "A Laplacian at a maximizer")
  (latexEnv := "lemma")
  (statement := /-- Let $L$ be a Laplacian matrix (\cref{def:laplacian-isLaplacian}).  If
    $u_j \le u_i$ for every node $j$, then $(L u)_i \ge 0$. -/)
  (proof := /-- By \cref{lem:laplacian-mulVec-apply-eq-sum}, $(L u)_i$ is a sum of the
    nonnegative terms $(-\ell_{ij})(u_i - u_j)$. -/)]
theorem IsLaplacian.mulVec_apply_nonneg_of_max
    {L : Matrix ι ι ℝ} (hL : IsLaplacian L) {u : ι → ℝ} {i : ι} (hi : ∀ j, u j ≤ u i) :
    0 ≤ (L *ᵥ u) i := by
  rw [hL.mulVec_apply_eq_sum]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  by_cases hij : i = j
  · simp [hij]
  · exact mul_nonneg (by simpa using hL.1 i j hij) (by linarith [hi j])

omit [DecidableEq ι] in
/-- For a Laplacian `L`, if `L u = c 𝟙`, then `c = 0`. -/
@[blueprint "lem:laplacian-eq-zero-of-mulVec-eq-smul-one"
  (title := "No Laplacian image is a nonzero consensus vector")
  (latexEnv := "lemma")
  (statement := /-- Let $L$ be a Laplacian matrix (\cref{def:laplacian-isLaplacian}) with
    $n \ge 1$.  If $L u = c \mathbb{1}_n$ for some $u \in \mathbb{R}^n$ and $c \in \mathbb{R}$,
    then $c = 0$. -/)
  (proof := /-- At a maximizer of $u$ the entry of $L u$ is nonnegative, and at a minimizer it
    is nonpositive (\cref{lem:laplacian-mulVec-apply-nonneg-of-max}). -/)]
theorem IsLaplacian.eq_zero_of_mulVec_eq_smul_one [Nonempty ι]
    {L : Matrix ι ι ℝ} (hL : IsLaplacian L) {u : ι → ℝ} {c : ℝ}
    (hu : L *ᵥ u = c • (1 : ι → ℝ)) :
    c = 0 := by
  obtain ⟨m, hm⟩ := Finite.exists_max u
  obtain ⟨m', hm'⟩ := Finite.exists_max (-u)
  have h1 := hL.mulVec_apply_nonneg_of_max hm
  have h2 := hL.mulVec_apply_nonneg_of_max hm'
  rw [mulVec_neg, hu] at h2
  rw [hu] at h1
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Pi.neg_apply,
    Left.nonneg_neg_iff] at h1 h2
  linarith

/-- Maximum principle along paths: if `L z = 0` and `m` maximizes `z`, then `z` equals `z m` at
every node reachable from `m`. -/
@[blueprint "lem:laplacian-apply-eq-of-path-of-max"
  (title := "Maximum principle along paths")
  (latexEnv := "lemma")
  (statement := /-- Let $L$ be a Laplacian matrix (\cref{def:laplacian-isLaplacian}), let
    $L z = 0$, and let $m$ maximize $z$.  Then $z_y = z_m$ for every node $y$ reachable from
    $m$ in the digraph of the adjacency matrix of $L$ (\cref{def:laplacian-adjOf}). -/)
  (proof := /-- Row $a$ of $L z = 0$ reads $\sum_j (-\ell_{aj}) (z_a - z_j) = 0$
    (\cref{lem:laplacian-mulVec-apply-eq-sum}), with nonnegative terms at a maximizer $a$.
    So every out-neighbor of a maximizer is a maximizer.  Induct along the path. -/)]
theorem IsLaplacian.apply_eq_of_path_of_max
    {L : Matrix ι ι ℝ} (hL : IsLaplacian L) {z : ι → ℝ} (hz : L *ᵥ z = 0)
    {m : ι} (hm : ∀ i, z i ≤ z m) {y : ι} (p : @Quiver.Path ι (adjOf L).toQuiver m y) :
    z y = z m := by
  refine prop_of_path_toQuiver (P := fun a ↦ z a = z m) (fun a b ha hab ↦ ?_) p rfl
  have hne : a ≠ b := by
    rintro rfl
    simp [adjOf] at hab
  have hpos : 0 < -L a b := by simpa [adjOf, hne] using hab
  have hterm : ∀ j, 0 ≤ -L a j * (z a - z j) := fun j ↦ by
    by_cases haj : a = j
    · simp [haj]
    · exact mul_nonneg (by simpa using hL.1 a j haj) (by rw [ha]; linarith [hm j])
  have hsum : ∑ j, -L a j * (z a - z j) = 0 := by
    rw [← hL.mulVec_apply_eq_sum, hz, Pi.zero_apply]
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm j).1 hsum b (Finset.mem_univ _)
  have h1 := (mul_eq_zero.1 h0).resolve_left hpos.ne'
  linarith

/-- Maximum principle: if `L z = 0` for a Laplacian `L` and `k` is reachable from every node,
then `z` attains its maximum at `k`. -/
@[blueprint "lem:laplacian-maximum-principle"
  (title := "Maximum principle for Laplacians")
  (latexEnv := "lemma")
  (statement := /-- Let $L$ be a Laplacian matrix (\cref{def:laplacian-isLaplacian}) and let $k$
    be a node reachable from every node in the digraph of its adjacency matrix
    (\cref{def:laplacian-adjOf}).  If $L z = 0$, then $z_i \le z_k$ for every node $i$. -/)
  (proof := /-- Row $a$ of $L z = 0$ reads $\sum_j a_{aj} (z_a - z_j) = 0$ with nonnegative
    terms at a maximizer $a$ of $z$, so every out-neighbor of a maximizer is a maximizer.
    Following a path from a maximizer to $k$ shows that $k$ is a maximizer. -/)]
theorem le_apply_of_mulVec_eq_zero_of_reachable
    {L : Matrix ι ι ℝ}
    (hL : IsLaplacian L)
    {k : ι}
    (hk : ∀ i, Nonempty (@Quiver.Path ι (adjOf L).toQuiver i k))
    {z : ι → ℝ}
    (hz : L *ᵥ z = 0)
    (i : ι) :
    z i ≤ z k := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨m, hm⟩ := Finite.exists_max z
  obtain ⟨p⟩ := hk m
  rw [hL.apply_eq_of_path_of_max hz hm p]
  exact hm i

/-! #### Kernel and range -/

/-- If the digraph of a Laplacian `L` has a globally reachable node, then `ker L = span {𝟙}`. -/
@[blueprint "lem:laplacian-kernel"
  (title := "Kernel of a Laplacian")
  (latexEnv := "lemma")
  (statement := /-- Let $L$ be a Laplacian matrix (\cref{def:laplacian-isLaplacian}) whose
    digraph has a globally reachable node (\cref{def:laplacian-hasGloballyReachableNode}).  If
    $L z = 0$, then $z = c \mathbb{1}_n$ for some $c \in \mathbb{R}$, that is,
    $\ker L = \operatorname{span}\{\mathbb{1}_n\}$. -/)
  (proof := /-- Apply the maximum principle (\cref{lem:laplacian-maximum-principle}) to $z$ and
    to $-z$: both attain their maximum at the globally reachable node $k$, so $z = z_k
    \mathbb{1}_n$. -/)]
theorem exists_eq_smul_one_of_mulVec_eq_zero
    {L : Matrix ι ι ℝ}
    (hL : IsLaplacian L)
    (hgr : HasGloballyReachableNode L)
    {z : ι → ℝ}
    (hz : L *ᵥ z = 0) :
    ∃ c : ℝ, z = c • (1 : ι → ℝ) := by
  obtain ⟨k, hk⟩ := hgr
  refine ⟨z k, funext fun i ↦ ?_⟩
  have h1 := le_apply_of_mulVec_eq_zero_of_reachable hL hk hz i
  have h2 := le_apply_of_mulVec_eq_zero_of_reachable hL hk (z := -z)
    (by rw [mulVec_neg, hz, neg_zero]) i
  simp only [Pi.neg_apply, neg_le_neg_iff] at h2
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  linarith

/-- If the digraph of a Laplacian `L` has a globally reachable node and `vᵀ L = 0` with
`vᵀ 𝟙 = 1`, then every `u ⊥ v` lies in the range of `L`. -/
@[blueprint "lem:laplacian-range"
  (title := "Range of a Laplacian")
  (latexEnv := "lemma")
  (statement := /-- Let $L$ be a Laplacian matrix (\cref{def:laplacian-isLaplacian}) whose
    digraph has a globally reachable node (\cref{def:laplacian-hasGloballyReachableNode}), and
    let $v^\top L = 0$ with $v^\top \mathbb{1}_n = 1$.  For every $u$ with $v^\top u = 0$ there
    is $z$ with $L z = u$, that is, $\operatorname{image} L = v^\perp$. -/)
  (proof := /-- The range of $L$ lies in $v^\perp$ because $v^\top L = 0$.  By
    \cref{lem:laplacian-kernel} the kernel of $L$ has dimension one, so the range has
    dimension $n - 1$, the dimension of $v^\perp$. -/)]
theorem exists_mulVec_eq_of_dotProduct_eq_zero
    {L : Matrix ι ι ℝ}
    (hL : IsLaplacian L)
    (hgr : HasGloballyReachableNode L)
    {v u : ι → ℝ}
    (hv : v ᵥ* L = 0)
    (hv1 : ∑ i, v i = 1)
    (hu : v ⬝ᵥ u = 0) :
    ∃ z, L *ᵥ z = u := by
  have hne : Nonempty ι := by
    rcases isEmpty_or_nonempty ι with h | h
    · simp at hv1
    · exact h
  set f := L.mulVecLin with hf
  set g : (ι → ℝ) →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ v with hg
  have hker : LinearMap.ker f = ℝ ∙ (1 : ι → ℝ) := by
    ext z
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro hz
      obtain ⟨c, hc⟩ := exists_eq_smul_one_of_mulVec_eq_zero hL hgr hz
      exact ⟨c, hc.symm⟩
    · rintro ⟨c, rfl⟩
      rw [mulVec_smul, hL.2, smul_zero]
  have hle : LinearMap.range f ≤ LinearMap.ker g := by
    rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker, hf, hg, mulVecLin_apply, dotProductBilin_apply_apply,
      dotProduct_mulVec, hv, zero_dotProduct]
  have hgsurj : LinearMap.range g = ⊤ := by
    refine LinearMap.range_eq_top.2 fun r ↦ ⟨r • 1, ?_⟩
    rw [hg, dotProductBilin_apply_apply, dotProduct_smul, dotProduct_one, hv1, smul_eq_mul,
      mul_one]
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 := LinearMap.finrank_range_add_finrank_ker g
  rw [hker, finrank_span_singleton one_ne_zero] at h1
  rw [hgsurj, finrank_top, Module.finrank_self] at h2
  have heq : LinearMap.range f = LinearMap.ker g :=
    Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have hu' : u ∈ LinearMap.range f := heq ▸ LinearMap.mem_ker.2 hu
  obtain ⟨z, hz⟩ := hu'
  exact ⟨z, hz⟩

/-- If the digraph of a Laplacian `L` has a globally reachable node, then the equilibria of the
Laplacian flow `ẋ = -L x` are the consensus vectors `α 𝟙`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section A.6. -/
@[blueprint "ctds:sec:Laplacian-flow:equilibria"
  (title := "Equilibria of the Laplacian flow")
  (latexEnv := "lemma")
  (statement := /-- Let $L$ be a Laplacian matrix (\cref{def:laplacian-isLaplacian}) whose
    digraph has a globally reachable node (\cref{def:laplacian-hasGloballyReachableNode}).  The
    set of equilibria of the Laplacian flow $\dot x = -L x$ is the consensus space
    $\{\alpha \mathbb{1}_n : \alpha \in \mathbb{R}\}$ (\cref{def:laplacian-consensusSpace}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Section~A.6. -/)
  (proof := /-- By \cref{lem:laplacian-kernel}, $L x = 0$ implies $x \in
    \operatorname{span}\{\mathbb{1}_n\}$.  Conversely, $L \mathbb{1}_n = 0$. -/)]
theorem IsLaplacian.setOf_neg_mulVec_eq_zero
    {L : Matrix ι ι ℝ}
    (hL : IsLaplacian L)
    (hgr : HasGloballyReachableNode L) :
    {x : ι → ℝ | -L *ᵥ x = 0} = (consensusSpace ι : Set (ι → ℝ)) := by
  ext x
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_consensusSpace_iff, neg_mulVec,
    neg_eq_zero]
  constructor
  · intro hx
    obtain ⟨c, rfl⟩ := exists_eq_smul_one_of_mulVec_eq_zero hL hgr hx
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    rw [mulVec_smul, hL.2, smul_zero]

/-! #### Spectrum and rank -/

/-- The diagonal entry of a Laplacian is the sum of the absolute values of the off-diagonal
entries of its row. -/
@[blueprint "lem:laplacian-sum-erase-abs-eq"
  (title := "Diagonal entries of a Laplacian")
  (latexEnv := "lemma")
  (statement := /-- For a Laplacian matrix $L$ (\cref{def:laplacian-isLaplacian}) and every
    node $k$, $\sum_{j \neq k} |\ell_{kj}| = \ell_{kk}$. -/)
  (proof := /-- The off-diagonal entries are nonpositive and row $k$ sums to zero. -/)]
theorem IsLaplacian.sum_erase_abs_eq {L : Matrix ι ι ℝ} (hL : IsLaplacian L) (k : ι) :
    ∑ j ∈ Finset.univ.erase k, |L k j| = L k k := by
  have hrow : ∑ j, L k j = 0 := by simpa [mulVec, dotProduct] using congrFun hL.2 k
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hrow
  have habs : ∀ j ∈ Finset.univ.erase k, |L k j| = -L k j := fun j hj ↦
    abs_of_nonpos (by simpa using hL.1 k j (Finset.ne_of_mem_erase hj).symm)
  rw [Finset.sum_congr rfl habs, Finset.sum_neg_distrib]
  linarith

/-- Every nonzero eigenvalue of a Laplacian has positive real part.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.12 (i). -/
@[blueprint "ctds:thm:spectrum-rank-Laplacian:i"
  (title := "Spectrum of a Laplacian")
  (statement := /-- Let $L$ be a Laplacian matrix (\cref{def:laplacian-isLaplacian}).  Every
    eigenvalue $\nu \in \mathbb{C}$ of $L$ with $\nu \neq 0$ satisfies $\Re(\nu) > 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~A.12~(i). -/)
  (proof := /-- By the Gershgorin disks theorem, every eigenvalue lies in a disk centered at
    $\ell_{ii} \ge 0$ with radius $\sum_{j \neq i} |\ell_{ij}| = \ell_{ii}$
    (\cref{lem:laplacian-sum-erase-abs-eq}).  Such a disk meets the imaginary axis only
    at $0$. -/)]
theorem IsLaplacian.re_pos_of_mem_spectrum
    {L : Matrix ι ι ℝ}
    (hL : IsLaplacian L)
    {ν : ℂ}
    (hν : ν ∈ spectrum ℂ L.complexify)
    (hν0 : ν ≠ 0) :
    0 < ν.re := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hν
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hν
  -- Gershgorin: `|ν - ℓₖₖ| ≤ Σ_{j ≠ k} |ℓₖⱼ| = ℓₖₖ`.
  have hsum : ∑ j ∈ Finset.univ.erase k, ‖L.complexify k j‖ = L k k := by
    simp only [complexify_apply, Complex.norm_real, Real.norm_eq_abs]
    exact hL.sum_erase_abs_eq k
  rw [Metric.mem_closedBall, hsum, complexify_apply, Complex.dist_eq] at hk
  have hr : 0 ≤ L k k := (norm_nonneg _).trans hk
  have hsq : (ν.re - L k k) ^ 2 + ν.im ^ 2 ≤ L k k ^ 2 := by
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hk 2
    rwa [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero, ← sq, ← sq] at h2
  have hpos : 0 < ν.re ^ 2 + ν.im ^ 2 := by
    have := Complex.normSq_pos.2 hν0
    rwa [Complex.normSq_apply, ← sq, ← sq] at this
  by_contra! hre
  nlinarith [mul_nonneg hr (neg_nonneg.2 hre)]

/-- A sink component is closed: for `i` in a sink component `c` and `j` outside `c`, `Lᵢⱼ = 0`. -/
@[blueprint "lem:laplacian-apply-eq-zero-of-mem-sinkComponents"
  (title := "No edge leaves a sink")
  (latexEnv := "lemma")
  (statement := /-- Let $L$ be a Laplacian matrix (\cref{def:laplacian-isLaplacian}) and $C$ a
    sink of the condensation digraph (\cref{def:laplacian-sinkComponents}).  If $i \in C$ and
    $j \notin C$, then $\ell_{ij} = 0$. -/)
  (proof := /-- Otherwise $\ell_{ij} < 0$ gives an edge from $i$ to $j$ in the digraph of the
    adjacency matrix, and $j$ would lie in $C$. -/)]
theorem IsLaplacian.apply_eq_zero_of_mem_sinkComponents
    {L : Matrix ι ι ℝ} (hL : IsLaplacian L)
    {c : @Quiver.StronglyConnectedComponent ι (adjOf L).toQuiver} (hc : c ∈ sinkComponents L)
    {i j : ι} (hi : @Quiver.StronglyConnectedComponent.mk ι (adjOf L).toQuiver i = c)
    (hj : @Quiver.StronglyConnectedComponent.mk ι (adjOf L).toQuiver j ≠ c) :
    L i j = 0 := by
  classical
  have hij : i ≠ j := by
    rintro rfl
    exact hj hi
  by_contra h
  have hpos : 0 < adjOf L i j := by
    have h0 : 0 ≤ -L i j := by simpa using hL.1 i j hij
    simp only [adjOf, of_apply, hij, ↓reduceIte]
    exact lt_of_le_of_ne h0 (by simpa [eq_comm] using h)
  exact hj (hc i j hi ⟨@Quiver.Hom.toPath ι (adjOf L).toQuiver i j ⟨hpos⟩⟩)

omit [Fintype ι] in
/-- From every node a sink component of the condensation digraph is reachable. -/
@[blueprint "lem:laplacian-exists-path-mem-sinkComponents"
  (title := "Every node reaches a sink")
  (latexEnv := "lemma")
  (statement := /-- For every $L \in \mathbb{R}^{n \times n}$ and every node $i$, there is a
    node $j$ reachable from $i$ in the digraph of the adjacency matrix of $L$
    (\cref{def:laplacian-adjOf}) whose strongly connected component is a sink of the
    condensation digraph (\cref{def:laplacian-sinkComponents}). -/)
  (proof := /-- Among the nodes reachable from $i$, pick $j$ whose set of reachable nodes has
    minimal cardinality.  Every node $y$ reachable from $j$ has the same reachable set, so $y$
    reaches $j$ back and lies in the component of $j$. -/)]
theorem exists_path_mem_sinkComponents [Finite ι] (L : Matrix ι ι ℝ) (i : ι) :
    ∃ j, Nonempty (@Quiver.Path ι (adjOf L).toQuiver i j) ∧
      @Quiver.StronglyConnectedComponent.mk ι (adjOf L).toQuiver j ∈ sinkComponents L := by
  classical
  cases nonempty_fintype ι
  let _ : Quiver ι := (adjOf L).toQuiver
  let R : ι → Finset ι := fun x ↦ Finset.univ.filter fun y ↦ Nonempty (Quiver.Path x y)
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (R i) (fun x ↦ (R x).card)
    ⟨i, by simpa [R] using ⟨Quiver.Path.nil⟩⟩
  have hij : Nonempty (Quiver.Path i j) := by simpa [R] using hj
  refine ⟨j, hij, fun x y hx ⟨p⟩ ↦ ?_⟩
  obtain ⟨-, ⟨q⟩⟩ := Quiver.exists_path_of_stronglyConnectedComponent_eq hx
  have hjy : Nonempty (Quiver.Path j y) := ⟨q.comp p⟩
  have hsub : R y ⊆ R j := fun z hz ↦ by
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact ⟨hjy.some.comp hz.some⟩
  have hy : y ∈ R i := by
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hij.some.comp hjy.some⟩
  have heq : R y = R j := Finset.eq_of_subset_of_card_le hsub (hmin y hy)
  have hyj : Nonempty (Quiver.Path y j) := by
    have : j ∈ R y := by
      rw [heq]
      simpa [R] using ⟨Quiver.Path.nil⟩
    simpa [R] using this
  rw [← hx]
  exact Quiver.stronglyConnectedComponent_eq_of_path ⟨hyj.some.comp q⟩ ⟨p⟩

/-- A vector in the kernel of a Laplacian that vanishes at one node of every sink component is
nonpositive. -/
private theorem IsLaplacian.apply_nonpos_of_mulVec_eq_zero
    {L : Matrix ι ι ℝ} (hL : IsLaplacian L) {z : ι → ℝ} (hz : L *ᵥ z = 0)
    (h0 : ∀ c ∈ sinkComponents L, z (Quot.out c) = 0) (i : ι) :
    z i ≤ 0 := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨m, hm⟩ := Finite.exists_max z
  obtain ⟨j, ⟨p⟩, hj⟩ := exists_path_mem_sinkComponents L m
  have hout : @Quiver.StronglyConnectedComponent.mk ι (adjOf L).toQuiver
      (Quot.out (@Quiver.StronglyConnectedComponent.mk ι (adjOf L).toQuiver j)) =
      @Quiver.StronglyConnectedComponent.mk ι (adjOf L).toQuiver j := Quot.out_eq _
  let _ : Quiver ι := (adjOf L).toQuiver
  obtain ⟨-, ⟨q⟩⟩ := Quiver.exists_path_of_stronglyConnectedComponent_eq hout
  have := hL.apply_eq_of_path_of_max hz hm (p.comp q)
  rw [h0 _ hj] at this
  linarith [hm i]

/-- The kernel of a Laplacian has dimension at most the number of sinks of the condensation
digraph: a kernel vector is determined by its values at one node of each sink component. -/
private theorem IsLaplacian.finrank_ker_le
    {L : Matrix ι ι ℝ} (hL : IsLaplacian L) :
    Module.finrank ℝ (LinearMap.ker L.mulVecLin) ≤ (sinkComponents L).ncard := by
  classical
  have : Finite (@Quiver.StronglyConnectedComponent ι (adjOf L).toQuiver) := Quotient.finite _
  let _ : Fintype (sinkComponents L) := Fintype.ofFinite _
  let E : (ι → ℝ) →ₗ[ℝ] (sinkComponents L → ℝ) :=
    LinearMap.pi fun c ↦ LinearMap.proj (Quot.out c.1)
  have hinj : Function.Injective (E.domRestrict (LinearMap.ker L.mulVecLin)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨z, hz⟩ hEz
    have hz' : L *ᵥ z = 0 := by simpa using hz
    have h0 : ∀ c ∈ sinkComponents L, z (Quot.out c) = 0 := fun c hc ↦ by
      simpa [E] using congrFun hEz ⟨c, hc⟩
    have h0' : ∀ c ∈ sinkComponents L, (-z) (Quot.out c) = 0 := fun c hc ↦ by
      simp [h0 c hc]
    have hneg : L *ᵥ (-z) = 0 := by rw [mulVec_neg, hz', neg_zero]
    ext i
    have h1 := hL.apply_nonpos_of_mulVec_eq_zero hz' h0 i
    have h2 := hL.apply_nonpos_of_mulVec_eq_zero hneg h0' i
    simp only [Pi.neg_apply, Left.neg_nonpos_iff] at h2
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply]
    linarith
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq] at this

/-- Every sink component `c` of the condensation digraph of a Laplacian `L` carries a nonzero
left null vector of `L` supported on `c`. -/
@[blueprint "lem:laplacian-exists-vecMul-eq-zero-of-mem-sinkComponents"
  (title := "Left null vectors supported on a sink")
  (latexEnv := "lemma")
  (statement := /-- Let $L$ be a Laplacian matrix (\cref{def:laplacian-isLaplacian}) and $C$ a
    sink of the condensation digraph (\cref{def:laplacian-sinkComponents}).  There is a nonzero
    $w \in \mathbb{R}^n$ with $w^\top L = 0$ and $w_i = 0$ for every $i \notin C$. -/)
  (proof := /-- No edge leaves $C$
    (\cref{lem:laplacian-apply-eq-zero-of-mem-sinkComponents}), so the rows of the diagonal
    block of $C$ sum to zero and the block is singular.  Extend a nonzero left null vector of
    the block by zero. -/)]
theorem IsLaplacian.exists_vecMul_eq_zero_of_mem_sinkComponents
    {L : Matrix ι ι ℝ} (hL : IsLaplacian L)
    {c : @Quiver.StronglyConnectedComponent ι (adjOf L).toQuiver} (hc : c ∈ sinkComponents L) :
    ∃ w : ι → ℝ, w ≠ 0 ∧ w ᵥ* L = 0 ∧
      ∀ i, w i ≠ 0 → @Quiver.StronglyConnectedComponent.mk ι (adjOf L).toQuiver i = c := by
  classical
  let mk := @Quiver.StronglyConnectedComponent.mk ι (adjOf L).toQuiver
  let S := {i // mk i = c}
  let B : Matrix S S ℝ := L.submatrix Subtype.val Subtype.val
  have : Nonempty S := ⟨⟨Quot.out c, Quot.out_eq c⟩⟩
  have hB : B *ᵥ 1 = 0 := funext fun x ↦ by
    have hrow : ∑ j, L x.1 j = 0 := by simpa [mulVec, dotProduct] using congrFun hL.2 x.1
    have h2 : ∑ j : {j // ¬ mk j = c}, L x.1 j = 0 := Finset.sum_eq_zero fun j _ ↦
      hL.apply_eq_zero_of_mem_sinkComponents hc x.2 j.2
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j ↦ mk j = c) (L x.1), h2, add_zero] at hrow
    simpa [B, mulVec, dotProduct] using hrow
  have hdet : B.det = 0 := exists_mulVec_eq_zero_iff.1 ⟨1, one_ne_zero, hB⟩
  obtain ⟨v, hv0, hv⟩ := exists_vecMul_eq_zero_iff.2 hdet
  refine ⟨fun i ↦ if h : mk i = c then v ⟨i, h⟩ else 0, ?_, ?_, fun i hi ↦ ?_⟩
  · obtain ⟨x, hx⟩ := Function.ne_iff.1 hv0
    exact Function.ne_iff.2 ⟨x.1, by simpa [x.2] using hx⟩
  · funext j
    simp only [vecMul, dotProduct, Pi.zero_apply]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i ↦ mk i = c)]
    have hz : ∑ i : {i // ¬ mk i = c},
        (if h : mk i.1 = c then v ⟨i.1, h⟩ else 0) * L i.1 j = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [i.2]
    rw [hz, add_zero, Finset.sum_congr rfl fun (x : S) _ ↦
      show (if h : mk x.1 = c then v ⟨x.1, h⟩ else 0) * L x.1 j = v x * L x.1 j by
        simp only [x.2, ↓reduceDIte, Subtype.coe_eta]]
    by_cases hj : mk j = c
    · simpa [B, vecMul, dotProduct] using congrFun hv ⟨j, hj⟩
    · exact Finset.sum_eq_zero fun x _ ↦ by
        rw [hL.apply_eq_zero_of_mem_sinkComponents hc x.2 hj, mul_zero]
  · by_contra h
    exact hi (by simp only [show ¬ mk i = c from h, ↓reduceDIte])

/-- The kernel of a Laplacian has dimension at least the number of sinks of the condensation
digraph: the left null vectors of the sink components have disjoint supports, and `L` and `Lᵀ`
have kernels of equal dimension. -/
private theorem IsLaplacian.ncard_le_finrank_ker
    {L : Matrix ι ι ℝ} (hL : IsLaplacian L) :
    (sinkComponents L).ncard ≤ Module.finrank ℝ (LinearMap.ker L.mulVecLin) := by
  classical
  have : Finite (@Quiver.StronglyConnectedComponent ι (adjOf L).toQuiver) := Quotient.finite _
  let _ : Fintype (sinkComponents L) := Fintype.ofFinite _
  choose w hw0 hwL hws using fun c : sinkComponents L ↦
    hL.exists_vecMul_eq_zero_of_mem_sinkComponents c.2
  have hli : LinearIndependent ℝ w := by
    rw [linearIndependent_iff']
    intro s g hsum c hc
    obtain ⟨x, hx⟩ := Function.ne_iff.1 (hw0 c)
    have hsx := congrFun hsum x
    rw [Finset.sum_apply, Finset.sum_eq_single c] at hsx
    · simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hsx
      exact hsx.resolve_right hx
    · intro b _ hbc
      have hb : w b x = 0 := by
        by_contra hb
        exact hbc (Subtype.ext ((hws b x hb).symm.trans (hws c x hx)))
      simp [hb]
    · exact fun h ↦ (h hc).elim
  have hspan : Submodule.span ℝ (Set.range w) ≤ LinearMap.ker Lᵀ.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    simp [hwL c]
  have hT := Submodule.finrank_mono hspan
  rw [finrank_span_eq_card hli, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hT
  have h1 := L.mulVecLin.finrank_range_add_finrank_ker
  have h2 := Lᵀ.mulVecLin.finrank_range_add_finrank_ker
  have h3 := rank_transpose L
  simp only [rank] at h3
  omega

/-- The kernel of a Laplacian has dimension `d`, the number of sinks of the condensation
digraph. -/
@[blueprint "lem:laplacian-finrank-ker"
  (title := "Dimension of the kernel of a Laplacian")
  (latexEnv := "lemma")
  (statement := /-- For a Laplacian $L$ (\cref{def:laplacian-isLaplacian}),
    $\dim\ker L = d$, the number of sinks of the condensation digraph
    (\cref{def:laplacian-sinkComponents}). -/)
  (proof := /-- A kernel vector is determined by its values at one node of each sink, by the
    maximum principle along paths (\cref{lem:laplacian-maximum-principle}).  Conversely each
    sink block is a singular Laplacian, and its left null vectors, extended by zero, are $d$
    independent left null vectors of $L$. -/)]
theorem IsLaplacian.finrank_ker_eq
    {L : Matrix ι ι ℝ} (hL : IsLaplacian L) :
    Module.finrank ℝ (LinearMap.ker L.mulVecLin) = (sinkComponents L).ncard :=
  le_antisymm hL.finrank_ker_le hL.ncard_le_finrank_ker

/-- The rank of a Laplacian is `n - d`, where `d` is the number of sinks of the condensation
digraph.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.12 (ii). -/
@[blueprint "ctds:thm:spectrum-rank-Laplacian:ii"
  (title := "Rank of a Laplacian")
  (statement := /-- Let $L$ be a Laplacian matrix (\cref{def:laplacian-isLaplacian}).  Then
    $\operatorname{rank}(L) = n - d$, where $d$ is the number of sinks of the condensation
    digraph (\cref{def:laplacian-sinkComponents}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Theorem~A.12~(ii). -/)
  (proof := /-- By rank-nullity and \cref{lem:laplacian-finrank-ker},
    $\operatorname{rank}(L) = n - \dim\ker L = n - d$. -/)]
theorem IsLaplacian.rank_eq
    {L : Matrix ι ι ℝ}
    (hL : IsLaplacian L) :
    L.rank = Fintype.card ι - (sinkComponents L).ncard := by
  have h := L.mulVecLin.finrank_range_add_finrank_ker
  rw [hL.finrank_ker_eq, Module.finrank_fintype_fun_eq_card] at h
  rw [rank]
  omega

omit [Fintype ι] in
/-- The condensation digraph of a nonempty finite digraph has at least one sink.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.12 (ii). -/
@[blueprint "ctds:thm:spectrum-rank-Laplacian:ii-sinks"
  (title := "The condensation digraph has a sink")
  (statement := /-- For $n \ge 1$ and every $L \in \mathbb{R}^{n \times n}$, the condensation
    digraph of the digraph of $L$ has $d \ge 1$ sinks (\cref{def:laplacian-sinkComponents}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Theorem~A.12~(ii). -/)
  (proof := /-- Pick a node $j$ reachable from a given node $i$ whose set of reachable nodes
    has minimal cardinality.  Every node reachable from $j$ reaches $j$ back, so the component
    of $j$ is a sink. -/)]
theorem one_le_ncard_sinkComponents [Finite ι] [Nonempty ι] (L : Matrix ι ι ℝ) :
    1 ≤ (sinkComponents L).ncard := by
  have : Finite (@Quiver.StronglyConnectedComponent ι (adjOf L).toQuiver) := Quotient.finite _
  obtain ⟨j, -, hj⟩ := exists_path_mem_sinkComponents L (Classical.arbitrary ι)
  exact (Set.ncard_pos (Set.toFinite _)).2 ⟨_, hj⟩

/-- With a globally reachable node, every generalized eigenvector of `σ L` for `0`, `σ ≠ 0`, is
an eigenvector: if `(σ L)ᵏ u = 0`, then `σ L u = 0`. -/
@[blueprint "lem:laplacian-mulVec-eq-zero-of-pow-apply-eq-zero"
  (title := "The zero eigenvalue of a Laplacian is semisimple")
  (latexEnv := "lemma")
  (statement := /-- Let $L$ be a Laplacian matrix (\cref{def:laplacian-isLaplacian}) whose
    digraph has a globally reachable node (\cref{def:laplacian-hasGloballyReachableNode}), and
    let $\sigma \neq 0$.  If $(\sigma L)^k u = 0$ for some $k \in \mathbb{N}$, then
    $\sigma L u = 0$. -/)
  (proof := /-- Induct on $k$.  If $(\sigma L)^k (\sigma L u) = 0$, then $L (\sigma L u) = 0$,
    so $\sigma L u = c \mathbb{1}_n$ by \cref{lem:laplacian-kernel}, and $c = 0$ by
    \cref{lem:laplacian-eq-zero-of-mulVec-eq-smul-one}. -/)]
theorem IsLaplacian.mulVec_eq_zero_of_pow_apply_eq_zero
    {L : Matrix ι ι ℝ} (hL : IsLaplacian L) (hgr : HasGloballyReachableNode L)
    {σ : ℝ} (hσ : σ ≠ 0) (k : ℕ) (u : ι → ℝ)
    (hu : ((toLin' (σ • L)) ^ k) u = 0) :
    (σ • L) *ᵥ u = 0 := by
  have : Nonempty ι := ⟨hgr.choose⟩
  induction k generalizing u with
  | zero => simp_all
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp] at hu
    have h1 := ih _ hu
    rw [toLin'_apply, smul_mulVec, smul_eq_zero_iff_right hσ] at h1
    obtain ⟨c, hc⟩ := exists_eq_smul_one_of_mulVec_eq_zero hL hgr h1
    have hLu : L *ᵥ u = (σ⁻¹ * c) • (1 : ι → ℝ) := by
      rw [mul_smul, ← hc, smul_mulVec, smul_smul, inv_mul_cancel₀ hσ, one_smul]
    have hc0 : c = 0 := by
      simpa [hσ] using hL.eq_zero_of_mulVec_eq_smul_one hLu
    rw [hc, hc0, zero_smul]

/-- With a globally reachable node, `0` is a simple root of the characteristic polynomial of
`σ L` for every `σ ≠ 0`. -/
@[blueprint "lem:laplacian-charpoly-smul-rootMultiplicity-zero"
  (title := "The zero eigenvalue of a scaled Laplacian is simple")
  (latexEnv := "lemma")
  (statement := /-- Let $L$ be a Laplacian matrix (\cref{def:laplacian-isLaplacian}) whose
    digraph has a globally reachable node (\cref{def:laplacian-hasGloballyReachableNode}), and
    let $\sigma \neq 0$.  Then $0$ is a simple root of the characteristic polynomial of
    $\sigma L$. -/)
  (proof := /-- By \cref{lem:laplacian-mulVec-eq-zero-of-pow-apply-eq-zero} and
    \cref{lem:laplacian-kernel}, the generalized eigenspace of $\sigma L$ for $0$ is
    $\operatorname{span}\{\mathbb{1}_n\}$.  Its dimension is the multiplicity of $0$ as a root
    of the characteristic polynomial. -/)]
theorem IsLaplacian.charpoly_smul_rootMultiplicity_zero
    {L : Matrix ι ι ℝ} (hL : IsLaplacian L) (hgr : HasGloballyReachableNode L)
    {σ : ℝ} (hσ : σ ≠ 0) :
    (σ • L).charpoly.rootMultiplicity 0 = 1 := by
  have hmax : Module.End.maxGenEigenspace (toLin' (σ • L)) 0 =
      Submodule.span ℝ {(1 : ι → ℝ)} := by
    refine le_antisymm (fun u hu ↦ ?_) ?_
    · obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hu
      rw [zero_smul, sub_zero] at hk
      have h := hL.mulVec_eq_zero_of_pow_apply_eq_zero hgr hσ k u hk
      rw [smul_mulVec, smul_eq_zero_iff_right hσ] at h
      obtain ⟨c, rfl⟩ := exists_eq_smul_one_of_mulVec_eq_zero hL hgr h
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
      apply Module.End.eigenspace_le_maxGenEigenspace
      rw [Module.End.mem_eigenspace_iff, toLin'_apply, zero_smul, smul_mulVec, hL.2, smul_zero]
  obtain ⟨r, -⟩ := hgr
  rw [← charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_eq, hmax,
    finrank_span_singleton fun h ↦ one_ne_zero (congrFun h r)]

/-- For a Laplacian, the following are equivalent: the digraph has a globally reachable node,
`rank L = n - 1`, and `0` is a simple eigenvalue.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.12 (iii)-(v). -/
@[blueprint "ctds:thm:spectrum-rank-Laplacian:iii-v"
  (title := "Globally reachable nodes and the rank of a Laplacian")
  (statement := /-- Let $L$ be a Laplacian matrix (\cref{def:laplacian-isLaplacian}) with
    $n \ge 1$.  The following are equivalent:
    (iii) the digraph contains a globally reachable node
    (\cref{def:laplacian-hasGloballyReachableNode});
    (iv) $\operatorname{rank}(L) = n - 1$; and
    (v) the eigenvalue $0$ of $L$ is simple (algebraic multiplicity one).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Theorem~A.12~(iii)--(v). -/)
  (proof := /-- (iii) $\implies$ (v): with a globally reachable node, every generalized
    eigenvector for $0$ is an eigenvector, since $L u \in \ker L =
    \operatorname{span}\{\mathbb{1}_n\}$ (\cref{lem:laplacian-kernel}) and $L u = c
    \mathbb{1}_n$ forces $c = 0$ by the maximum principle.  Hence the generalized eigenspace of
    $0$ is $\operatorname{span}\{\mathbb{1}_n\}$.  (v) $\implies$ (iv): $\ker L$ lies in the
    generalized eigenspace of $0$, which has dimension one, and contains $\mathbb{1}_n$.
    (iv) $\implies$ (iii): by \cref{lem:laplacian-finrank-ker} the condensation digraph has
    exactly one sink, and every node reaches it. -/)]
theorem IsLaplacian.tfae_hasGloballyReachableNode
    [Nonempty ι]
    {L : Matrix ι ι ℝ}
    (hL : IsLaplacian L) :
    List.TFAE [HasGloballyReachableNode L, L.rank = Fintype.card ι - 1,
      L.charpoly.rootMultiplicity 0 = 1] := by
  have hnull := L.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hnull
  have hcard := Fintype.card_pos (α := ι)
  tfae_have 1 → 3 := fun hgr ↦ by
    simpa using hL.charpoly_smul_rootMultiplicity_zero hgr (σ := 1) one_ne_zero
  tfae_have 3 → 2 := fun h ↦ by
    have hle : Module.finrank ℝ (LinearMap.ker L.mulVecLin) ≤ 1 := by
      rw [← h, ← charpoly_mulVecLin, ← LinearMap.finrank_maxGenEigenspace_eq,
        ← Module.End.eigenspace_zero]
      exact Submodule.finrank_mono Module.End.eigenspace_le_maxGenEigenspace
    have hne : LinearMap.ker L.mulVecLin ≠ ⊥ := fun hbot ↦ by
      have h1 : (1 : ι → ℝ) ∈ LinearMap.ker L.mulVecLin := by simp [hL.2]
      rw [hbot, Submodule.mem_bot] at h1
      exact one_ne_zero (congrFun h1 (Classical.arbitrary ι))
    have hpos := Submodule.finrank_eq_zero.not.2 hne
    rw [rank]
    omega
  tfae_have 2 → 1 := fun h ↦ by
    rw [rank] at h
    have h1 : (sinkComponents L).ncard = 1 := by rw [← hL.finrank_ker_eq]; omega
    obtain ⟨c, hc⟩ := Set.ncard_eq_one.1 h1
    refine ⟨Quot.out c, fun i ↦ ?_⟩
    obtain ⟨j, ⟨p⟩, hj⟩ := exists_path_mem_sinkComponents L i
    rw [hc, Set.mem_singleton_iff] at hj
    have hout : @Quiver.StronglyConnectedComponent.mk ι (adjOf L).toQuiver (Quot.out c) =
        @Quiver.StronglyConnectedComponent.mk ι (adjOf L).toQuiver j :=
      (Quot.out_eq c).trans hj.symm
    let _ : Quiver ι := (adjOf L).toQuiver
    obtain ⟨-, ⟨q⟩⟩ := Quiver.exists_path_of_stronglyConnectedComponent_eq hout
    exact ⟨p.comp q⟩
  tfae_finish

/-! #### Quadratic form -/

omit [DecidableEq ι] in
/-- For a weight-balanced Laplacian, `2 vᵀ L v = Σᵢⱼ a_ij (vᵢ - vⱼ)²` with `a_ij = -L_ij`. -/
@[blueprint "lem:laplacian-quadratic-form"
  (title := "Quadratic form of a weight-balanced Laplacian")
  (latexEnv := "lemma")
  (statement := /-- If $L \mathbb{1}_n = 0$ and $\mathbb{1}_n^\top L = 0$, then for every
    $v \in \mathbb{R}^n$
    \[ \sum_{i,j} -\ell_{ij} (v_i - v_j)^2 = 2\, v^\top L v. \] -/)
  (proof := /-- Expand the squares.  The terms in $v_i^2$ and $v_j^2$ vanish because the rows
    and the columns of $L$ sum to zero. -/)]
theorem sum_mul_sq_sub_eq_two_mul_dotProduct
    {L : Matrix ι ι ℝ}
    (hL : L *ᵥ 1 = 0)
    (h1 : 1 ᵥ* L = 0)
    (v : ι → ℝ) :
    ∑ i, ∑ j, -L i j * (v i - v j) ^ 2 = 2 * (v ⬝ᵥ (L *ᵥ v)) := by
  have hrow : ∀ i, ∑ j, L i j = 0 := fun i ↦ by
    simpa [mulVec, dotProduct] using congrFun hL i
  have hcol : ∀ j, ∑ i, L i j = 0 := fun j ↦ by
    simpa [vecMul, dotProduct] using congrFun h1 j
  have e : ∀ i j, -L i j * (v i - v j) ^ 2 =
      2 * (v i * (L i j * v j)) - L i j * v i ^ 2 - L i j * v j ^ 2 := fun i j ↦ by ring
  have e1 : ∑ i, ∑ j, L i j * v i ^ 2 = 0 := by
    simp [← Finset.sum_mul, hrow]
  have e2 : ∑ i, ∑ j, L i j * v j ^ 2 = 0 := by
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, hcol]
  simp only [e, Finset.sum_sub_distrib, e1, e2, sub_zero, ← Finset.mul_sum]
  simp [dotProduct, mulVec]

omit [DecidableEq κ] in
/-- The quadratic form of a symmetric Laplacian: `xᵀ L x = ½ Σᵢⱼ a_ij (xᵢ - xⱼ)²`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (A.3). -/
@[blueprint "ctds:eq:Laplacian-quadratic-form"
  (title := "Quadratic form of a symmetric Laplacian")
  (latexEnv := "lemma")
  (statement := /-- If $A = A^\top$, then for every $x \in \mathbb{R}^n$
    \[ x^\top L(A) x = \frac{1}{2} \sum_{i,j} a_{ij} (x_i - x_j)^2 \]
    (\cref{ctds:sec:Laplacian-matrices:digraph-laplacian}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), equation~(A.3). -/)
  (proof := /-- Apply \cref{lem:laplacian-quadratic-form}: the rows of $L(A)$ sum to zero by
    \cref{ctds:lemma:zero-row-sums}, its columns by symmetry, and $-\ell_{ij} = a_{ij}$ for
    $i \neq j$. -/)]
theorem dotProduct_laplacianOf_mulVec {a : Matrix ι ι ℝ} (ha : a.IsSymm) (x : ι → ℝ) :
    x ⬝ᵥ (laplacianOf a *ᵥ x) = (∑ i, ∑ j, a i j * (x i - x j) ^ 2) / 2 := by
  have hrow : laplacianOf a *ᵥ 1 = 0 := funext fun i ↦ by
    simpa only [mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] using
      sum_laplacianOf_apply a i
  have hcol : 1 ᵥ* laplacianOf a = 0 := funext fun k ↦ by
    simpa only [vecMul, dotProduct, Pi.one_apply, one_mul, Pi.zero_apply] using
      sum_laplacianOf_apply_left ha k
  have h := sum_mul_sq_sub_eq_two_mul_dotProduct hrow hcol x
  -- off the diagonal `-L_ij = a_ij`, and on the diagonal both terms vanish
  have hterm : ∀ i j, -laplacianOf a i j * (x i - x j) ^ 2 = a i j * (x i - x j) ^ 2 := by
    intro i j
    by_cases hij : i = j
    · simp [hij]
    · simp [laplacianOf, hij]
  simp only [hterm] at h
  linarith

omit [DecidableEq ι] in
/-- The columns of a symmetric `L` with `L 𝟙 = 0` sum to `0`. -/
@[blueprint "lem:laplacian-vecMul-one-eq-zero-of-isSymm"
  (title := "Zero column sums of a symmetric matrix")
  (latexEnv := "lemma")
  (statement := /-- If $L \in \mathbb{R}^{n \times n}$ is symmetric and $L \mathbb{1}_n = 0$,
    then $\mathbb{1}_n^\top L = 0$. -/)
  (proof := /-- $\mathbb{1}_n^\top L = (L^\top \mathbb{1}_n)^\top = (L \mathbb{1}_n)^\top$. -/)]
theorem vecMul_one_eq_zero_of_isSymm {L : Matrix ι ι ℝ} (hS : L.IsSymm)
    (hL : L *ᵥ 1 = 0) :
    1 ᵥ* L = 0 := by
  rw [← mulVec_transpose, hS.eq, hL]

omit [DecidableEq ι] in
/-- The terms `-ℓᵢⱼ (vᵢ - vⱼ)²` of the quadratic form of a Laplacian are nonnegative. -/
@[blueprint "lem:laplacian-neg-mul-sq-nonneg"
  (title := "Terms of the Laplacian quadratic form")
  (latexEnv := "lemma")
  (statement := /-- For a Laplacian matrix $L$ (\cref{def:laplacian-isLaplacian}), every
    $v \in \mathbb{R}^n$ and all nodes $i, j$, $-\ell_{ij} (v_i - v_j)^2 \ge 0$. -/)
  (proof := /-- The term vanishes for $i = j$, and $-\ell_{ij} \ge 0$ for $i \neq j$. -/)]
theorem IsLaplacian.neg_mul_sq_nonneg {L : Matrix ι ι ℝ} (hL : IsLaplacian L)
    (v : ι → ℝ) (i j : ι) :
    0 ≤ -L i j * (v i - v j) ^ 2 := by
  by_cases hij : i = j
  · simp [hij]
  · exact mul_nonneg (by simpa using hL.1 i j hij) (sq_nonneg _)

omit [DecidableEq ι] in
/-- A weight-balanced Laplacian is positive semidefinite: `0 ≤ vᵀ L v`. -/
@[blueprint "lem:laplacian-dotProduct-mulVec-nonneg"
  (title := "A weight-balanced Laplacian is positive semidefinite")
  (latexEnv := "lemma")
  (statement := /-- Let $L$ be a Laplacian matrix (\cref{def:laplacian-isLaplacian}) with
    $\mathbb{1}_n^\top L = 0$.  Then $v^\top L v \ge 0$ for every $v \in \mathbb{R}^n$. -/)
  (proof := /-- By \cref{lem:laplacian-quadratic-form}, $2 v^\top L v$ is a sum of the
    nonnegative terms of \cref{lem:laplacian-neg-mul-sq-nonneg}. -/)]
theorem IsLaplacian.dotProduct_mulVec_nonneg {L : Matrix ι ι ℝ} (hL : IsLaplacian L)
    (h1 : 1 ᵥ* L = 0) (v : ι → ℝ) :
    0 ≤ v ⬝ᵥ (L *ᵥ v) := by
  have h := sum_mul_sq_sub_eq_two_mul_dotProduct hL.2 h1 v
  have h0 : 0 ≤ ∑ i, ∑ j, -L i j * (v i - v j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hL.neg_mul_sq_nonneg v i j
  linarith

/-- A zero of the quadratic form of a weight-balanced Laplacian is constant along the edges of
its digraph. -/
@[blueprint "lem:laplacian-apply-eq-of-dotProduct-mulVec-eq-zero"
  (title := "Zeros of the Laplacian quadratic form")
  (latexEnv := "lemma")
  (statement := /-- Let $L$ be a Laplacian matrix (\cref{def:laplacian-isLaplacian}) with
    $\mathbb{1}_n^\top L = 0$, and let $v^\top L v = 0$.  If $a_{ij} > 0$ in the adjacency
    matrix of $L$ (\cref{def:laplacian-adjOf}), then $v_i = v_j$. -/)
  (proof := /-- By \cref{lem:laplacian-quadratic-form}, the nonnegative terms
    $-\ell_{kl} (v_k - v_l)^2$ sum to zero, so each vanishes, and $-\ell_{ij} = a_{ij} > 0$. -/)]
theorem IsLaplacian.apply_eq_of_dotProduct_mulVec_eq_zero {L : Matrix ι ι ℝ}
    (hL : IsLaplacian L) (h1 : 1 ᵥ* L = 0) {v : ι → ℝ} (hv : v ⬝ᵥ (L *ᵥ v) = 0) {i j : ι}
    (hij : 0 < adjOf L i j) :
    v i = v j := by
  have h := sum_mul_sq_sub_eq_two_mul_dotProduct hL.2 h1 v
  rw [hv, mul_zero] at h
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    hL.neg_mul_sq_nonneg v i j).1 h i (Finset.mem_univ i)
  have hk := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hL.neg_mul_sq_nonneg v i j).1 h0 j
    (Finset.mem_univ j)
  have hne : i ≠ j := fun h ↦ by subst h; simp [adjOf] at hij
  have hL0 : 0 < -L i j := by simpa [adjOf, hne] using hij
  exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 hk).resolve_left hL0.ne'))

/-- For an irreducible weight-balanced Laplacian, `vᵀ L v > 0` for every nonzero `v ⊥ 𝟙`. -/
@[blueprint "lem:laplacian-quadratic-form-pos"
  (title := "Positivity of the Laplacian quadratic form")
  (latexEnv := "lemma")
  (statement := /-- Let $L$ be a Laplacian matrix (\cref{def:laplacian-isLaplacian}) with
    $\mathbb{1}_n^\top L = 0$ and irreducible adjacency matrix (\cref{def:laplacian-adjOf}).
    Then $v^\top L v > 0$ for every nonzero $v$ with $\mathbb{1}_n^\top v = 0$. -/)
  (proof := /-- By \cref{lem:laplacian-quadratic-form}, $2 v^\top L v$ is a sum of nonnegative
    terms $a_{ij} (v_i - v_j)^2$.  If it vanishes, $v$ is constant along every edge, hence
    constant by irreducibility, hence zero because its entries sum to zero. -/)]
theorem dotProduct_laplacian_pos
    {L : Matrix ι ι ℝ}
    (hL : IsLaplacian L)
    (h1 : 1 ᵥ* L = 0)
    (hirr : (adjOf L).IsIrreducible)
    {v : ι → ℝ}
    (hv : ∑ i, v i = 0)
    (hv0 : v ≠ 0) :
    0 < v ⬝ᵥ (L *ᵥ v) := by
  refine (hL.dotProduct_mulVec_nonneg h1 v).lt_of_ne fun h0 ↦ ?_
  have hedge : ∀ i j, 0 < adjOf L i j → v i = v j := fun i j hij ↦
    hL.apply_eq_of_dotProduct_mulVec_eq_zero h1 h0.symm hij
  obtain ⟨i₀⟩ : Nonempty ι := by
    by_contra hι
    exact hv0 (funext fun i ↦ (hι ⟨i⟩).elim)
  have : Nonempty ι := ⟨i₀⟩
  have hconst : ∀ i, v i = v i₀ := fun i ↦ by
    obtain ⟨p, -⟩ := hirr.connected i i₀
    exact prop_of_path_toQuiver (P := fun a ↦ v i = v a)
      (fun a b ha hab ↦ ha.trans (hedge a b hab)) p rfl
  have hz : v i₀ = 0 := by
    simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hv
    exact (mul_eq_zero.1 hv).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  exact hv0 (funext fun i ↦ by rw [hconst, hz, Pi.zero_apply])

/-! #### Algebraic connectivity -/

/-- The algebraic connectivity `λ₂(L)` of a symmetric Laplacian, in its variational form
`min {vᵀ L v : v ⊥ 𝟙, vᵀ v = 1}`. -/
@[blueprint "def:laplacian-algebraicConnectivity"
  (title := "Algebraic connectivity")
  (statement := /-- The \emph{algebraic connectivity} of $L \in \mathbb{R}^{n \times n}$ is
    \[ \lambda_2(L) = \inf \{ v^\top L v : \mathbb{1}_n^\top v = 0,\ v^\top v = 1 \}, \]
    the second smallest eigenvalue of $L$ when $L$ is a symmetric Laplacian. -/)]
noncomputable def algebraicConnectivity (L : Matrix ι ι ℝ) : ℝ :=
  sInf ((fun v ↦ v ⬝ᵥ (L *ᵥ v)) '' {v | v ⬝ᵥ 1 = 0 ∧ v ⬝ᵥ v = 1})

omit [DecidableEq ι] in
/-- A quadratic form `vᵀ L v` is at least `λ₂(L)` times `vᵀ v` on `𝟙ᗮ`. -/
@[blueprint "lem:laplacian-algebraicConnectivity-mul-le"
  (title := "Variational bound by the algebraic connectivity")
  (latexEnv := "lemma")
  (statement := /-- For every $L \in \mathbb{R}^{n \times n}$ and every $v$ with
    $\mathbb{1}_n^\top v = 0$, $\lambda_2(L)\, v^\top v \le v^\top L v$
    (\cref{def:laplacian-algebraicConnectivity}). -/)
  (proof := /-- For $v \neq 0$, the unit vector $v / \|v\|_2$ is in the set defining
    $\lambda_2(L)$, which is bounded below by $-\sum_{i,j} |\ell_{ij}|$. -/)]
theorem algebraicConnectivity_mul_le (L : Matrix ι ι ℝ) {v : ι → ℝ} (hv : ∑ i, v i = 0) :
    algebraicConnectivity L * (v ⬝ᵥ v) ≤ v ⬝ᵥ (L *ᵥ v) := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  have hs : 0 < v ⬝ᵥ v :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))
      (Ne.symm (dotProduct_self_eq_zero.not.2 hv0))
  set r := (Real.sqrt (v ⬝ᵥ v))⁻¹ with hr
  have hr2 : r ^ 2 * (v ⬝ᵥ v) = 1 := by
    rw [hr, inv_pow, Real.sq_sqrt hs.le, inv_mul_cancel₀ hs.ne']
  -- the unit vector `r v` lies in the set defining `λ₂(L)`
  have hmem : r • v ∈ {u : ι → ℝ | u ⬝ᵥ 1 = 0 ∧ u ⬝ᵥ u = 1} := by
    refine ⟨?_, ?_⟩
    · rw [smul_dotProduct, dotProduct_one, hv, smul_zero]
    · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, hr2]
  -- the set is bounded below by `-Σᵢⱼ |Lᵢⱼ|`
  have hbdd : BddBelow ((fun u ↦ u ⬝ᵥ (L *ᵥ u)) '' {u : ι → ℝ | u ⬝ᵥ 1 = 0 ∧ u ⬝ᵥ u = 1}) := by
    refine ⟨-∑ i, ∑ j, |L i j|, ?_⟩
    rintro _ ⟨u, ⟨-, hu⟩, rfl⟩
    have hui : ∀ i, |u i| ≤ 1 := fun i => by
      have : u i * u i ≤ u ⬝ᵥ u :=
        Finset.single_le_sum (f := fun k => u k * u k) (fun k _ => mul_self_nonneg (u k))
          (Finset.mem_univ i)
      rw [hu] at this
      exact abs_le_one_iff_mul_self_le_one.2 this
    simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have h1 : |u i * (L i j * u j)| ≤ |L i j| := by
      rw [abs_mul, abs_mul]
      calc |u i| * (|L i j| * |u j|) ≤ 1 * (|L i j| * 1) := by
            gcongr
            · exact hui i
            · exact hui j
        _ = |L i j| := by ring
    exact neg_le_of_abs_le h1
  have hle := csInf_le hbdd ⟨_, hmem, rfl⟩
  change algebraicConnectivity L ≤ r • v ⬝ᵥ (L *ᵥ (r • v)) at hle
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← sq] at hle
  calc algebraicConnectivity L * (v ⬝ᵥ v) ≤ r ^ 2 * (v ⬝ᵥ (L *ᵥ v)) * (v ⬝ᵥ v) := by gcongr
    _ = v ⬝ᵥ (L *ᵥ v) := by rw [mul_comm (r ^ 2), mul_assoc, hr2, mul_one]

omit [DecidableEq ι] in
/-- With at most one node, no unit vector is perpendicular to `𝟙`. -/
private theorem setOf_unit_perp_one_eq_empty (hn : Fintype.card ι ≤ 1) :
    {v : ι → ℝ | v ⬝ᵥ 1 = 0 ∧ v ⬝ᵥ v = 1} = ∅ := by
  have := Fintype.card_le_one_iff_subsingleton.1 hn
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro h1 h2
  have hv : v = 0 := funext fun i ↦ by
    simpa [dotProduct, Fintype.sum_subsingleton _ i] using h1
  simp [hv] at h2

omit [DecidableEq ι] in
/-- For `n ≥ 2`, the infimum defining `λ₂(L)` is attained (for every `L`).

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma A.14 (i). -/
@[blueprint "ctds:lemma:alg-conn:i-min"
  (title := "The variational problem for the algebraic connectivity is attained")
  (latexEnv := "lemma")
  (statement := /-- For $n \ge 2$ and every $L \in \mathbb{R}^{n \times n}$, the infimum
    defining $\lambda_2(L)$ (\cref{def:laplacian-algebraicConnectivity}) is a minimum:
    \[ \lambda_2(L) = \min_{x \in \mathbb{R}^n,\ \|x\|_2 = 1,\ x \perp \mathbb{1}_n} x^\top L x. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~A.14~(i). -/)
  (proof := /-- The unit sphere of $\mathbb{1}_n^\perp$ is compact and nonempty for $n \ge 2$,
    and $x \mapsto x^\top L x$ is continuous. -/)]
theorem isLeast_algebraicConnectivity
    (hn : 1 < Fintype.card ι)
    (L : Matrix ι ι ℝ) :
    IsLeast ((fun v ↦ v ⬝ᵥ (L *ᵥ v)) '' {v | v ⬝ᵥ 1 = 0 ∧ v ⬝ᵥ v = 1})
      (algebraicConnectivity L) := by
  classical
  have hc1 : Continuous fun v : ι → ℝ ↦ v ⬝ᵥ 1 := by fun_prop
  have hc2 : Continuous fun v : ι → ℝ ↦ v ⬝ᵥ v := by fun_prop
  have hf : Continuous fun v : ι → ℝ ↦ v ⬝ᵥ (L *ᵥ v) := by fun_prop
  -- the unit sphere of `𝟙ᗮ` is compact and nonempty
  have hclosed : IsClosed {v : ι → ℝ | v ⬝ᵥ 1 = 0 ∧ v ⬝ᵥ v = 1} :=
    (isClosed_eq hc1 continuous_const).inter (isClosed_eq hc2 continuous_const)
  have hbdd : Bornology.IsBounded {v : ι → ℝ | v ⬝ᵥ 1 = 0 ∧ v ⬝ᵥ v = 1} := by
    refine (Metric.isBounded_closedBall (x := (0 : ι → ℝ)) (r := 1)).subset fun v hv ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hi : v i * v i ≤ v ⬝ᵥ v :=
      Finset.single_le_sum (f := fun j ↦ v j * v j) (fun j _ ↦ mul_self_nonneg (v j))
        (Finset.mem_univ i)
    rw [hv.2, ← sq] at hi
    rw [Real.norm_eq_abs]
    exact (sq_le_one_iff_abs_le_one _).1 hi
  have hne : {v : ι → ℝ | v ⬝ᵥ 1 = 0 ∧ v ⬝ᵥ v = 1}.Nonempty := by
    obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card hn
    refine ⟨(Real.sqrt 2)⁻¹ • (Pi.single i 1 - Pi.single j 1), ?_, ?_⟩
    · simp [smul_dotProduct, sub_dotProduct]
    · simp only [smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub,
        single_dotProduct, Pi.single_apply, hij, hij.symm, ↓reduceIte, smul_eq_mul]
      ring_nf
      rw [inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
  obtain ⟨v₀, hv₀, hmin⟩ :=
    (Metric.isCompact_of_isClosed_isBounded hclosed hbdd).exists_isMinOn hne hf.continuousOn
  have hleast : IsLeast ((fun v ↦ v ⬝ᵥ (L *ᵥ v)) '' {v | v ⬝ᵥ 1 = 0 ∧ v ⬝ᵥ v = 1})
      (v₀ ⬝ᵥ (L *ᵥ v₀)) :=
    ⟨Set.mem_image_of_mem _ hv₀, by rintro _ ⟨v, hv, rfl⟩; exact hmin hv⟩
  have hlam : algebraicConnectivity L = v₀ ⬝ᵥ (L *ᵥ v₀) := hleast.csInf_eq
  rw [hlam]
  exact hleast

open scoped MatrixOrder in
/-- The LMI `-Q ⪯ b Πₙ`, for symmetric `Q` with `Q 𝟙 = 0`, holds iff `-b ‖v‖² ≤ vᵀ Q v` for
every `v ⊥ 𝟙`. -/
@[blueprint "lem:laplacian-neg-le-smul-consensusProj-iff"
  (title := "A linear matrix inequality in the consensus projection")
  (latexEnv := "lemma")
  (statement := /-- Let $Q \in \mathbb{R}^{n \times n}$, $n \ge 1$, be symmetric with
    $Q \mathbb{1}_n = 0$, and let $b \in \mathbb{R}$. Then $-Q \preceq b\, \Pi_n$ if and only if
    $-b\, v^\top v \le v^\top Q v$ for every $v$ with $v^\top \mathbb{1}_n = 0$. -/)
  (proof := /-- Every $x$ satisfies $x^\top \Pi_n x = \|\Pi_n x\|_2^2$ and
    $x^\top Q x = (\Pi_n x)^\top Q (\Pi_n x)$, with $\Pi_n x \perp \mathbb{1}_n$. On
    $\mathbb{1}_n^\perp$, $\Pi_n v = v$. -/)]
theorem neg_le_smul_consensusProj_iff [Nonempty ι] {Q : Matrix ι ι ℝ} (hQ : Qᵀ = Q)
    (hQ1 : Q *ᵥ 1 = 0) (b : ℝ) :
    -Q ≤ b • consensusProj ι ↔
      ∀ v : ι → ℝ, v ⬝ᵥ 1 = 0 → -b * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Q *ᵥ v) := by
  have hPt := consensusProj_transpose (ι := ι)
  have hPP := consensusProj_mul_self (ι := ι)
  have hfix : ∀ v : ι → ℝ, v ⬝ᵥ 1 = 0 → consensusProj ι *ᵥ v = v := fun v hv ↦ by
    rw [consensusProj_mulVec, ← dotProduct_one, hv, mul_zero, zero_smul, sub_zero]
  have hherm : (b • consensusProj ι + Q).IsHermitian := by
    simp only [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_add,
      transpose_smul, hPt, hQ]
  -- `xᵀ Πₙ x = ‖Πₙ x‖²` and `xᵀ Q x = (Πₙ x)ᵀ Q (Πₙ x)`
  have hP2 : ∀ x : ι → ℝ, x ⬝ᵥ (consensusProj ι *ᵥ x) =
      (consensusProj ι *ᵥ x) ⬝ᵥ (consensusProj ι *ᵥ x) := fun x ↦ by
    calc x ⬝ᵥ (consensusProj ι *ᵥ x)
        = x ⬝ᵥ (consensusProj ι *ᵥ (consensusProj ι *ᵥ x)) := by rw [mulVec_mulVec, hPP]
      _ = _ := by rw [dotProduct_mulVec, ← mulVec_transpose, hPt]
  have h1Q : ∀ x : ι → ℝ, (1 : ι → ℝ) ⬝ᵥ (Q *ᵥ x) = 0 := fun x ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, hQ, hQ1, zero_dotProduct]
  have hQ2 : ∀ x : ι → ℝ, x ⬝ᵥ (Q *ᵥ x) =
      (consensusProj ι *ᵥ x) ⬝ᵥ (Q *ᵥ (consensusProj ι *ᵥ x)) := fun x ↦ by
    rw [consensusProj_mulVec, mulVec_sub, mulVec_smul, hQ1, smul_zero, sub_zero,
      sub_dotProduct, smul_dotProduct, h1Q, smul_zero, sub_zero]
  have hP1 : ∀ x : ι → ℝ, (consensusProj ι *ᵥ x) ⬝ᵥ 1 = 0 := fun x ↦ by
    rw [dotProduct_one]
    exact sum_consensusProj_mulVec x
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  simp only [sub_neg_eq_add, hherm, true_and, star_trivial, add_mulVec, smul_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  refine ⟨fun h v hv ↦ ?_, fun h x ↦ ?_⟩
  · have := h v
    rw [hfix v hv] at this
    linarith
  · have := h _ (hP1 x)
    rw [hP2 x, hQ2 x]
    linarith

open scoped MatrixOrder in
/-- `-λ₂(Q)` is the least `b` with `-Q ⪯ b Πₙ`, for symmetric `Q` with `Q 𝟙 = 0`. -/
@[blueprint "lem:laplacian-isLeast-neg-le-smul-consensusProj"
  (title := "The algebraic connectivity as the optimal value of a linear matrix inequality")
  (latexEnv := "lemma")
  (statement := /-- Let $Q \in \mathbb{R}^{n \times n}$, $n \ge 2$, be symmetric with
    $Q \mathbb{1}_n = 0$. Then $-\lambda_2(Q)$ (\cref{def:laplacian-algebraicConnectivity}) is
    the least $b \in \mathbb{R}$ with $-Q \preceq b\, \Pi_n$. -/)
  (proof := /-- By \cref{lem:laplacian-neg-le-smul-consensusProj-iff}, $b$ is feasible if
    and only if $-b \le v^\top Q v$ for all unit vectors $v \perp \mathbb{1}_n$. The least value
    of this quadratic form is $\lambda_2(Q)$, and it is attained
    (\cref{ctds:lemma:alg-conn:i-min}). -/)]
theorem isLeast_neg_le_smul_consensusProj (hn : 1 < Fintype.card ι)
    {Q : Matrix ι ι ℝ} (hQ : Qᵀ = Q) (hQ1 : Q *ᵥ 1 = 0) :
    IsLeast {b | -Q ≤ b • consensusProj ι} (-algebraicConnectivity Q) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  refine ⟨(neg_le_smul_consensusProj_iff hQ hQ1 _).2 fun v hv ↦ ?_, fun b hb ↦ ?_⟩
  · rw [neg_neg]
    exact algebraicConnectivity_mul_le Q (by rwa [← dotProduct_one])
  · obtain ⟨v, ⟨hv1, hvv⟩, hv⟩ := (isLeast_algebraicConnectivity hn Q).1
    have h := (neg_le_smul_consensusProj_iff hQ hQ1 b).1 hb v hv1
    rw [hvv, mul_one] at h
    simp only at hv
    linarith

/-- For a symmetric Laplacian, `λ₂(L)` is the second smallest eigenvalue (Courant-Fischer).

Reference: Bullo, *Contraction Theory for Dynamical Systems*
(ed. 2), Definition A.13 and Lemma A.14 (i). -/
@[blueprint "ctds:lemma:alg-conn:i"
  (title := "The algebraic connectivity is the second smallest eigenvalue")
  (latexEnv := "lemma")
  (statement := /-- Let $L$ be a symmetric Laplacian matrix (\cref{def:laplacian-isLaplacian})
    with $n \ge 2$ and eigenvalues $0 = \lambda_1 \le \lambda_2 \le \dots \le \lambda_n$.  Then
    $\lambda_2$ equals the algebraic connectivity (\cref{def:laplacian-algebraicConnectivity}):
    \[ \lambda_2 = \min_{x \in \mathbb{R}^n,\ \|x\|_2 = 1,\ x \perp \mathbb{1}_n} x^\top L x. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Definition~A.13 and Lemma~A.14~(i). -/)
  (proof := /-- Let $b_1, b_2$ be orthonormal eigenvectors of the two smallest eigenvalues
    $\lambda_1 \le \lambda_2$.  A nonzero combination of $b_1$ and $b_2$ is orthogonal to
    $\mathbb{1}_n$, and its quadratic form is at most $\lambda_2$ times its squared norm, so
    $\lambda_2(L) \le \lambda_2$ by \cref{lem:laplacian-algebraicConnectivity-mul-le}.
    Conversely, let $v$ attain $\lambda_2(L)$ (\cref{ctds:lemma:alg-conn:i-min}).  If
    $\lambda_2 \le 0$, then $\lambda_2 \le v^\top L v$ because $L$ is positive semidefinite by
    \cref{lem:laplacian-quadratic-form}.  If $\lambda_2 > 0$, every eigenvalue $\lambda_i$ with
    $i \neq 1$ is positive and $L \mathbb{1}_n = 0$, so $b_1^\top v = 0$
    (\cref{lem:isHermitian-eigenvectorBasis-dotProduct-eq-zero}).  Then
    $v^\top L v = \sum_{i \neq 1} \lambda_i (b_i^\top v)^2 \ge \lambda_2$
    (\cref{lem:isHermitian-dotProduct-mulVec-eq-sum}). -/)]
theorem IsLaplacian.algebraicConnectivity_eq_eigenvalues₀
    {L : Matrix ι ι ℝ}
    (hL : IsLaplacian L)
    (hS : L.IsHermitian)
    (hn : 1 < Fintype.card ι) :
    algebraicConnectivity L = hS.eigenvalues₀ ⟨Fintype.card ι - 2, by omega⟩ := by
  have hSy : L.IsSymm := hS.isSymm
  have hL0 : L *ᵥ 1 = (0 : ℝ) • 1 := by rw [hL.2, zero_smul]
  -- `i₁, i₂` index the smallest and second smallest eigenvalues, `μ = λ_{i₂}`
  set e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hev : ∀ i, hS.eigenvalues i = hS.eigenvalues₀ (e.symm i) := fun _ ↦ rfl
  set k₁ : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, by omega⟩
  set k₂ : Fin (Fintype.card ι) := ⟨Fintype.card ι - 2, by omega⟩
  set μ := hS.eigenvalues₀ k₂
  have hi₁₂ : e k₁ ≠ e k₂ := fun h ↦ by
    have := congrArg Fin.val (e.injective h)
    simp only [k₁, k₂] at this
    omega
  have hμ₁ : hS.eigenvalues (e k₁) ≤ μ := by
    rw [hev, e.symm_apply_apply]
    exact hS.eigenvalues₀_antitone (Fin.mk_le_mk.2 (by omega))
  have hμ₂ : hS.eigenvalues (e k₂) = μ := by rw [hev, e.symm_apply_apply]
  have hge : ∀ i, i ≠ e k₁ → μ ≤ hS.eigenvalues i := fun i hi ↦ by
    rw [hev]
    refine hS.eigenvalues₀_antitone (Fin.le_iff_val_le_val.2 ?_)
    have h1 := (e.symm i).isLt
    have h2 : (e.symm i).val ≠ Fintype.card ι - 1 := fun h ↦
      hi (by rw [← e.apply_symm_apply i, show e.symm i = k₁ from Fin.ext h])
    simp only [k₂]
    omega
  refine le_antisymm ?_ ?_
  · -- a nonzero `v ⊥ 𝟙` in the span of `b_{i₁}, b_{i₂}` has `vᵀ L v ≤ μ ‖v‖²`
    obtain ⟨v, hv1, hvv, hvL⟩ : ∃ v : ι → ℝ, v ⬝ᵥ 1 = 0 ∧ 0 < v ⬝ᵥ v ∧
        v ⬝ᵥ (L *ᵥ v) ≤ μ * (v ⬝ᵥ v) := by
      have h11 : ⇑(hS.eigenvectorBasis (e k₁)) ⬝ᵥ ⇑(hS.eigenvectorBasis (e k₁)) = 1 := by
        simpa using hS.eigenvectorBasis_dotProduct (e k₁) (e k₁)
      have h22 : ⇑(hS.eigenvectorBasis (e k₂)) ⬝ᵥ ⇑(hS.eigenvectorBasis (e k₂)) = 1 := by
        simpa using hS.eigenvectorBasis_dotProduct (e k₂) (e k₂)
      have h12 : ⇑(hS.eigenvectorBasis (e k₁)) ⬝ᵥ ⇑(hS.eigenvectorBasis (e k₂)) = 0 := by
        simpa [hi₁₂] using hS.eigenvectorBasis_dotProduct (e k₁) (e k₂)
      have h21 : ⇑(hS.eigenvectorBasis (e k₂)) ⬝ᵥ ⇑(hS.eigenvectorBasis (e k₁)) = 0 := by
        rw [dotProduct_comm, h12]
      have hL1 := hS.mulVec_eigenvectorBasis (e k₁)
      have hL2 := hS.mulVec_eigenvectorBasis (e k₂)
      rw [hμ₂] at hL2
      by_cases h0 : ⇑(hS.eigenvectorBasis (e k₁)) ⬝ᵥ 1 = 0
      · refine ⟨_, h0, by rw [h11]; exact one_pos, ?_⟩
        rw [hL1, dotProduct_smul, smul_eq_mul, h11, mul_one, mul_one]
        exact hμ₁
      · refine ⟨(⇑(hS.eigenvectorBasis (e k₂)) ⬝ᵥ 1) • ⇑(hS.eigenvectorBasis (e k₁)) -
          (⇑(hS.eigenvectorBasis (e k₁)) ⬝ᵥ 1) • ⇑(hS.eigenvectorBasis (e k₂)), ?_, ?_, ?_⟩
        · rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
          ring
        · simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
            smul_eq_mul, h11, h22, h12, h21]
          nlinarith [sq_nonneg (⇑(hS.eigenvectorBasis (e k₂)) ⬝ᵥ 1), sq_pos_of_ne_zero h0]
        · simp only [mulVec_sub, mulVec_smul, hL1, hL2, sub_dotProduct, dotProduct_sub,
            smul_dotProduct, dotProduct_smul, smul_eq_mul, h11, h22, h12, h21]
          nlinarith [mul_le_mul_of_nonneg_left hμ₁
            (sq_nonneg (⇑(hS.eigenvectorBasis (e k₂)) ⬝ᵥ 1))]
    have h := algebraicConnectivity_mul_le L (v := v) (by rwa [← dotProduct_one])
    exact le_of_mul_le_mul_right (h.trans hvL) hvv
  · -- `μ ≤ vᵀ L v` at a minimizer `v`
    obtain ⟨v, ⟨hv1, hvv⟩, hv⟩ := (isLeast_algebraicConnectivity hn L).1
    simp only at hv
    rw [← hv]
    rcases le_or_gt μ 0 with hμ | hμ
    · exact hμ.trans (hL.dotProduct_mulVec_nonneg (vecMul_one_eq_zero_of_isSymm hSy hL.2) v)
    · -- `λᵢ > 0` off `i₁`, so `b_{i₁} ⊥ v`
      have hb := hS.eigenvectorBasis_dotProduct_eq_zero hL0
        (fun i hi ↦ (hμ.trans_le (hge i hi)).ne') hv1
      calc μ = μ * (v ⬝ᵥ v) := by rw [hvv, mul_one]
        _ = ∑ i, μ * (⇑(hS.eigenvectorBasis i) ⬝ᵥ v) ^ 2 := by
          rw [hS.dotProduct_eq_sum_eigenvectorBasis v v, Finset.mul_sum]
          simp only [sq]
        _ ≤ ∑ i, hS.eigenvalues i * (⇑(hS.eigenvectorBasis i) ⬝ᵥ v) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases hi : i = e k₁
          · rw [hi, hb]
            simp
          · exact mul_le_mul_of_nonneg_right (hge i hi) (sq_nonneg _)
        _ = v ⬝ᵥ (L *ᵥ v) := (hS.dotProduct_mulVec_eq_sum v).symm

/-- A function constant along the edges of the digraph of a Laplacian is in its kernel. -/
@[blueprint "lem:laplacian-mulVec-eq-zero-of-apply-eq"
  (title := "Vectors constant along edges are in the kernel")
  (latexEnv := "lemma")
  (statement := /-- Let $L$ be a Laplacian matrix (\cref{def:laplacian-isLaplacian}) and let
    $v_i = v_j$ whenever $a_{ij} > 0$ in the adjacency matrix of $L$
    (\cref{def:laplacian-adjOf}).  Then $L v = 0$. -/)
  (proof := /-- In row $i$, $\ell_{ij} v_j = \ell_{ij} v_i$ for every $j$, and the row sums to
    zero. -/)]
theorem IsLaplacian.mulVec_eq_zero_of_apply_eq {L : Matrix ι ι ℝ} (hL : IsLaplacian L)
    {v : ι → ℝ} (hv : ∀ i j, 0 < adjOf L i j → v i = v j) :
    L *ᵥ v = 0 := by
  ext i
  have h : ∀ j, L i j * v j = L i j * v i := fun j ↦ by
    by_cases hij : i = j
    · rw [hij]
    rcases (show L i j ≤ 0 by simpa using hL.1 i j hij).lt_or_eq with hlt | heq
    · rw [hv i j (by simpa [adjOf, hij] using hlt)]
    · rw [heq, zero_mul, zero_mul]
  have h1 := congrFun hL.2 i
  simp only [mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] at h1 ⊢
  rw [Finset.sum_congr rfl fun j _ ↦ h j, ← Finset.sum_mul, h1, zero_mul]

omit [Fintype ι] in
/-- The adjacency matrix of a symmetric matrix is symmetric. -/
@[blueprint "lem:laplacian-adjOf-comm"
  (title := "Adjacency matrix of a symmetric matrix")
  (latexEnv := "lemma")
  (statement := /-- If $L \in \mathbb{R}^{n \times n}$ is symmetric, then its adjacency matrix
    (\cref{def:laplacian-adjOf}) is symmetric: $a_{ij} = a_{ji}$ for all $i, j$. -/)
  (proof := /-- Off the diagonal, $a_{ij} = -\ell_{ij} = -\ell_{ji} = a_{ji}$. -/)]
theorem adjOf_comm {L : Matrix ι ι ℝ} (hS : L.IsSymm) (i j : ι) :
    adjOf L i j = adjOf L j i := by
  by_cases h : i = j
  · rw [h]
  · simp [adjOf, h, Ne.symm h, hS.apply i j]

/-- A symmetric Laplacian has positive algebraic connectivity if and only if its digraph is
connected.

Reference: Bullo, *Contraction Theory for Dynamical Systems*
(ed. 2), Section A.5, item (i) after Definition A.13. -/
@[blueprint "ctds:fact:Laplacian-rank:connected"
  (title := "Connectivity and the algebraic connectivity")
  (latexEnv := "lemma")
  (statement := /-- Let $L$ be a symmetric Laplacian matrix (\cref{def:laplacian-isLaplacian})
    with $n \ge 2$.  Its digraph is connected if and only if $\lambda_2(L) > 0$
    (\cref{def:laplacian-algebraicConnectivity}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Section~A.5. -/)
  (proof := /-- Let $v$ attain $\lambda_2(L)$ (\cref{ctds:lemma:alg-conn:i-min}), so
    $\lambda_2(L) = v^\top L v \ge 0$ by \cref{lem:laplacian-quadratic-form}.  If the digraph
    is connected and $v^\top L v = 0$, then $v$ is constant along every edge by
    \cref{lem:laplacian-quadratic-form}, hence constant, which contradicts
    $v \perp \mathbb{1}_n$ and $\|v\|_2 = 1$.  If node $j$ is not reachable from node $i$, the
    indicator vector $x$ of the nodes reachable from $i$ is constant along every edge, because
    the digraph is symmetric, so $L x = 0$.  Its projection $\Pi_n x$ onto
    $\mathbb{1}_n^\perp$ is nonzero with $L \Pi_n x = 0$, and
    \cref{lem:laplacian-algebraicConnectivity-mul-le} gives $\lambda_2(L) \le 0$. -/)]
theorem IsLaplacian.isStronglyConnected_iff_algebraicConnectivity_pos
    {L : Matrix ι ι ℝ}
    (hL : IsLaplacian L)
    (hS : L.IsSymm)
    (hn : 1 < Fintype.card ι) :
    @Quiver.IsStronglyConnected ι (adjOf L).toQuiver ↔ 0 < algebraicConnectivity L := by
  have h1 := vecMul_one_eq_zero_of_isSymm hS hL.2
  obtain ⟨v₀, ⟨hv1, hvv⟩, hv⟩ := (isLeast_algebraicConnectivity hn L).1
  simp only at hv
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  constructor
  · -- on a connected digraph, a zero of the quadratic form is constant, hence `0` on `𝟙ᗮ`
    intro hconn
    refine (hv ▸ hL.dotProduct_mulVec_nonneg h1 v₀).lt_of_ne fun h0 ↦ ?_
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hv₀ : v₀ = v₀ i₀ • 1 := funext fun j ↦ by
      simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      exact prop_of_path_toQuiver (P := fun a ↦ v₀ j = v₀ a)
        (fun a b ha hab ↦ ha.trans
          (hL.apply_eq_of_dotProduct_mulVec_eq_zero h1 (hv.trans h0.symm) hab))
        (hconn j i₀).some rfl
    have hn0 : (1 : ι → ℝ) ⬝ᵥ 1 ≠ 0 := by simp [dotProduct_one, Fintype.card_ne_zero]
    rw [hv₀, smul_dotProduct, smul_eq_mul] at hv1
    rw [hv₀, (mul_eq_zero.1 hv1).resolve_right hn0, zero_smul, zero_dotProduct] at hvv
    exact zero_ne_one hvv
  · -- otherwise the indicator of the nodes reachable from `i`, projected on `𝟙ᗮ`, is a nonzero
    -- zero of the quadratic form
    intro hpos i j
    by_contra hij
    classical
    let x : ι → ℝ := fun k ↦ if Nonempty (@Quiver.Path ι (adjOf L).toQuiver i k) then 1 else 0
    have hx : ∀ k l, 0 < adjOf L k l → x k = x l := fun k l hkl ↦ by
      have hlk : 0 < adjOf L l k := adjOf_comm hS k l ▸ hkl
      have hiff : Nonempty (@Quiver.Path ι (adjOf L).toQuiver i k) ↔
          Nonempty (@Quiver.Path ι (adjOf L).toQuiver i l) :=
        ⟨fun ⟨p⟩ ↦ ⟨@Quiver.Path.cons ι (adjOf L).toQuiver _ _ _ p ⟨hkl⟩⟩,
          fun ⟨p⟩ ↦ ⟨@Quiver.Path.cons ι (adjOf L).toQuiver _ _ _ p ⟨hlk⟩⟩⟩
      simp only [x, hiff]
    have hLx := hL.mulVec_eq_zero_of_apply_eq hx
    have hy1 := sum_consensusProj_mulVec x
    have hLy : L *ᵥ (consensusProj ι *ᵥ x) = 0 := by
      rw [consensusProj_mulVec, mulVec_sub, mulVec_smul, hLx, hL.2, smul_zero, sub_zero]
    have hy0 : consensusProj ι *ᵥ x ≠ 0 := fun h ↦ by
      rw [consensusProj_mulVec, sub_eq_zero] at h
      have hii : Nonempty (@Quiver.Path ι (adjOf L).toQuiver i i) :=
        ⟨@Quiver.Path.nil ι (adjOf L).toQuiver i⟩
      have hxi : x i = 1 := by simp [x, hii]
      have hxj : x j = 0 := by simp [x, hij]
      have h1 := congrFun h i
      have h2 := congrFun h j
      simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at h1 h2
      linarith
    have hyy : 0 < (consensusProj ι *ᵥ x) ⬝ᵥ (consensusProj ι *ᵥ x) :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
        (Ne.symm (dotProduct_self_eq_zero.not.2 hy0))
    have h := algebraicConnectivity_mul_le L hy1
    rw [hLy, dotProduct_zero] at h
    exact absurd h (not_le.2 (mul_pos hpos hyy))

/-- For a symmetric Laplacian, the multiplicity of the eigenvalue `0` is the number of connected
components of the digraph.

Reference: Bullo, *Contraction Theory for Dynamical Systems*
(ed. 2), Section A.5, item (ii) after Definition A.13. -/
@[blueprint "ctds:fact:Laplacian-rank:components"
  (title := "Multiplicity of the zero eigenvalue")
  (latexEnv := "lemma")
  (statement := /-- Let $L$ be a symmetric Laplacian matrix (\cref{def:laplacian-isLaplacian}).
    The algebraic multiplicity of $0$ as an eigenvalue of $L$ equals the number of connected
    components of its digraph.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Section~A.5. -/)
  (proof := /-- The algebraic multiplicity of $0$ is the number of zero eigenvalues
    (\cref{lem:isHermitian-rootMultiplicity-charpoly-eq-card}), which is
    $n - \operatorname{rank}(L) = \dim \ker L$ for symmetric $L$.  A vector lies in $\ker L$
    if and only if it is constant along every edge, by \cref{lem:laplacian-quadratic-form} in
    one direction and the zero row sums in the other.  Since the digraph is symmetric, these
    are the vectors constant on each connected component, a space whose dimension is the number
    of components. -/)]
theorem IsLaplacian.charpoly_rootMultiplicity_zero_eq_card
    {L : Matrix ι ι ℝ}
    (hL : IsLaplacian L)
    (hS : L.IsSymm) :
    L.charpoly.rootMultiplicity 0 =
      Nat.card (@Quiver.StronglyConnectedComponent ι (adjOf L).toQuiver) := by
  have hH : L.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hS.eq]
  have hc := vecMul_one_eq_zero_of_isSymm hS hL.2
  -- the algebraic multiplicity of `0` is the dimension of the kernel
  have h1 := hH.rootMultiplicity_charpoly_eq_card 0
  have h2 := hH.rank_eq_card_non_zero_eigs
  rw [Fintype.card_subtype] at h2
  have h3 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i ↦ (0 : ℝ) = hH.eigenvalues i)
  have h4 : (Finset.univ.filter fun i ↦ ¬(0 : ℝ) = hH.eigenvalues i) =
      Finset.univ.filter fun i ↦ hH.eigenvalues i ≠ 0 :=
    Finset.filter_congr fun i _ ↦ by rw [ne_comm]
  rw [h4, Finset.card_univ] at h3
  have h5 := L.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at h5
  -- the kernel is the space of functions constant on the components
  let mk := @Quiver.StronglyConnectedComponent.mk ι (adjOf L).toQuiver
  have hker : LinearMap.ker L.mulVecLin = LinearMap.range (LinearMap.funLeft ℝ ℝ mk) := by
    ext x
    simp only [LinearMap.mem_ker, mulVecLin_apply, LinearMap.mem_range]
    constructor
    · intro hx
      have hxe : ∀ k l, 0 < adjOf L k l → x k = x l := fun k l hkl ↦
        hL.apply_eq_of_dotProduct_mulVec_eq_zero hc (by rw [hx, dotProduct_zero]) hkl
      exact ⟨Quot.lift x fun a b hab ↦ prop_of_path_toQuiver (P := fun c ↦ x a = x c)
        (fun c d hc hcd ↦ hc.trans (hxe c d hcd)) hab.1.some rfl, rfl⟩
    · rintro ⟨y, rfl⟩
      refine hL.mulVec_eq_zero_of_apply_eq fun k l hkl ↦ ?_
      simp only [LinearMap.funLeft_apply]
      refine congrArg y ((@Quiver.StronglyConnectedComponent.eq ι (adjOf L).toQuiver k l).2
        ⟨⟨(@Quiver.Hom.toPath ι (adjOf L).toQuiver k l ⟨hkl⟩)⟩,
          ⟨(@Quiver.Hom.toPath ι (adjOf L).toQuiver l k ⟨adjOf_comm hS k l ▸ hkl⟩)⟩⟩)
  have hinj : Function.Injective (LinearMap.funLeft ℝ ℝ mk) :=
    LinearMap.funLeft_injective_of_surjective ℝ ℝ mk fun c ↦ Quot.exists_rep c
  have : Finite (@Quiver.StronglyConnectedComponent ι (adjOf L).toQuiver) := Quotient.finite _
  let _ := Fintype.ofFinite (@Quiver.StronglyConnectedComponent ι (adjOf L).toQuiver)
  have h6 : Module.finrank ℝ (LinearMap.ker L.mulVecLin) =
      Fintype.card (@Quiver.StronglyConnectedComponent ι (adjOf L).toQuiver) := by
    rw [hker, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]
  rw [h1, Nat.card_eq_fintype_card, ← h6]
  simp only [rank] at h2
  omega

/-- The algebraic connectivity is monotone in symmetric weights.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma A.14 (ii). -/
@[blueprint "ctds:lemma:alg-conn:ii"
  (title := "Monotonicity of the algebraic connectivity")
  (latexEnv := "lemma")
  (statement := /-- Let $A$ and $A'$ be symmetric weight matrices with $A \le A'$ entrywise.
    Then $\lambda_2(L(A)) \le \lambda_2(L(A'))$
    (\cref{ctds:sec:Laplacian-matrices:digraph-laplacian},
    \cref{def:laplacian-algebraicConnectivity}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~A.14~(ii). -/)
  (proof := /-- By \cref{ctds:eq:Laplacian-quadratic-form}, $x^\top L(A) x \le x^\top L(A') x$
    for every $x$.  Take the infimum over unit vectors orthogonal to $\mathbb{1}_n$. -/)]
theorem algebraicConnectivity_laplacianOf_mono
    {a a' : Matrix ι ι ℝ}
    (ha : a.IsSymm)
    (ha' : a'.IsSymm)
    (h : ∀ i j, a i j ≤ a' i j) :
    algebraicConnectivity (laplacianOf a) ≤ algebraicConnectivity (laplacianOf a') := by
  rcases le_or_gt (Fintype.card ι) 1 with hn | hn
  · simp only [algebraicConnectivity, setOf_unit_perp_one_eq_empty hn, Set.image_empty,
      le_refl]
  -- `λ₂(L(a'))` is attained at some `v`, where `vᵀ L(a) v ≤ vᵀ L(a') v`
  obtain ⟨⟨v, hv, hlam'⟩, -⟩ := isLeast_algebraicConnectivity hn (laplacianOf a')
  have hlam := (isLeast_algebraicConnectivity hn (laplacianOf a)).2 ⟨v, hv, rfl⟩
  have hq : v ⬝ᵥ (laplacianOf a *ᵥ v) ≤ v ⬝ᵥ (laplacianOf a' *ᵥ v) := by
    rw [dotProduct_laplacianOf_mulVec ha, dotProduct_laplacianOf_mulVec ha']
    gcongr with i _ j _
    exact h i j
  rw [← hlam']
  exact hlam.trans hq

omit [DecidableEq ι] [DecidableEq κ] in
/-- The coupling term of a diffusive network: if `Σᵢ wᵢ = 0`, then
`λ₂ Σᵢ ‖wᵢ‖² ≤ Σᵢ Σⱼ ℓᵢⱼ wᵢᵀ wⱼ`. -/
@[blueprint "lem:laplacian-algebraicConnectivity-mul-sum-le"
  (title := "Algebraic connectivity bound for stacked vectors")
  (latexEnv := "lemma")
  (statement := /-- For every $L \in \mathbb{R}^{n \times n}$ and $w_1, \dots, w_n \in
    \mathbb{R}^d$ with $\sum_i w_i = 0$,
    \[ \lambda_2(L) \sum_i \|w_i\|_2^2 \le \sum_{i,j} \ell_{ij}\, w_i^\top w_j \]
    (\cref{def:laplacian-algebraicConnectivity}). -/)
  (proof := /-- Apply \cref{lem:laplacian-algebraicConnectivity-mul-le} to each coordinate
    vector $(w_{1b}, \dots, w_{nb})$ and sum over $b$. -/)]
theorem algebraicConnectivity_mul_sum_le (L : Matrix ι ι ℝ) {w : ι → κ → ℝ}
    (hW : ∀ b, ∑ i, w i b = 0) :
    algebraicConnectivity L * ∑ i, w i ⬝ᵥ w i ≤ ∑ i, ∑ j, L i j * (w i ⬝ᵥ w j) := by
  have h2 : ∑ i, ∑ j, L i j * (w i ⬝ᵥ w j) =
      ∑ b, (fun i ↦ w i b) ⬝ᵥ (L *ᵥ fun i ↦ w i b) := by
    have hi : ∀ i, ∑ j, L i j * (w i ⬝ᵥ w j) = ∑ b, w i b * ∑ j, L i j * w j b := fun i => by
      simp only [dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [Finset.sum_congr rfl fun i _ => hi i]
    simp only [dotProduct, mulVec]
    exact Finset.sum_comm
  have h3 : ∑ b, algebraicConnectivity L * ((fun i ↦ w i b) ⬝ᵥ fun i ↦ w i b) ≤
      ∑ b, (fun i ↦ w i b) ⬝ᵥ (L *ᵥ fun i ↦ w i b) :=
    Finset.sum_le_sum fun b _ => algebraicConnectivity_mul_le L (hW b)
  have h4 : ∑ b, ((fun i ↦ w i b) ⬝ᵥ fun i ↦ w i b) = ∑ i, w i ⬝ᵥ w i := by
    simp only [dotProduct]
    exact Finset.sum_comm
  rw [← Finset.mul_sum, h4] at h3
  rw [h2]
  exact h3

/-! ### The Laplacian flow -/

/-! #### The matrix exponential of a Laplacian -/

/-- Shifting by a multiple of the identity: `e^{A} = e^{A + γ I} e^{-γ}`, entrywise. -/
@[blueprint "lem:laplacian-exp-apply-eq-exp-add-smul-one"
  (title := "Shifting the exponential by a multiple of the identity")
  (latexEnv := "lemma")
  (statement := /-- For every $A \in \mathbb{R}^{n \times n}$, $\gamma \in \mathbb{R}$ and all
    $i, j$, $\exp(A)_{ij} = \exp(A + \gamma I_n)_{ij}\, e^{-\gamma}$. -/)
  (proof := /-- $A = (A + \gamma I_n) - \gamma I_n$, the two terms commute, and
    $\exp(-\gamma I_n) = e^{-\gamma} I_n$. -/)]
theorem exp_apply_eq_exp_add_smul_one (A : Matrix ι ι ℝ) (γ : ℝ) (i j : ι) :
    NormedSpace.exp A i j = NormedSpace.exp (A + γ • 1) i j * Real.exp (-γ) := by
  have hsplit : A = (A + γ • 1) + algebraMap ℝ (Matrix ι ι ℝ) (-γ) := by
    rw [Algebra.algebraMap_eq_smul_one]
    module
  conv_lhs => rw [hsplit]
  rw [Matrix.exp_add_of_commute _ _ (Algebra.commute_algebraMap_right _ _),
    algebraMap_eq_diagonal, exp_diagonal, mul_diagonal, Pi.coe_exp, Pi.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, ← Real.exp_eq_exp_ℝ]

open scoped Matrix.Norms.Frobenius in
/-- For a nonnegative matrix `M`, `e^{M}` dominates each term `Mᵏ / k!` of its series. -/
@[blueprint "lem:laplacian-pow-apply-div-le-exp-apply"
  (title := "The exponential of a nonnegative matrix dominates its series terms")
  (latexEnv := "lemma")
  (statement := /-- If $M \in \mathbb{R}^{n \times n}$ is entrywise nonnegative, then
    $(M^k)_{ij} / k! \le \exp(M)_{ij}$ for every $k \in \mathbb{N}$ and all $i, j$. -/)
  (proof := /-- Every term of the series $\exp(M) = \sum_k M^k / k!$ is entrywise
    nonnegative. -/)]
theorem pow_apply_div_le_exp_apply {M : Matrix ι ι ℝ} (hM : M.IsNonnegative) (k : ℕ)
    (i j : ι) :
    (k.factorial : ℝ)⁻¹ * (M ^ k) i j ≤ NormedSpace.exp M i j := by
  have hsum := Pi.hasSum.mp (Pi.hasSum.mp (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M) i) j
  exact le_hasSum hsum k fun n _ ↦ mul_nonneg (by positivity) (pow_apply_nonneg hM n i j)

/-- `ℓ I - L` is nonnegative for a Laplacian `L` when `ℓ` bounds its diagonal. -/
@[blueprint "lem:laplacian-isNonnegative-neg-add-smul-one"
  (title := "Shifted Laplacians are nonnegative")
  (latexEnv := "lemma")
  (statement := /-- Let $L$ be a Laplacian matrix (\cref{def:laplacian-isLaplacian}) and
    $\ell \ge \ell_{ii}$ for all $i$.  Then $\ell I_n - L$ is entrywise nonnegative. -/)
  (proof := /-- The diagonal entries are $\ell - \ell_{ii} \ge 0$, and the off-diagonal entries
    are $-\ell_{ij} \ge 0$. -/)]
theorem IsLaplacian.isNonnegative_neg_add_smul_one {L : Matrix ι ι ℝ}
    (hL : IsLaplacian L) {ℓ : ℝ} (hℓ : ∀ i, L i i ≤ ℓ) : (-L + ℓ • 1).IsNonnegative := by
  intro i j
  rcases eq_or_ne i j with rfl | hij
  · simpa using hℓ i
  · simpa [hij] using hL.1 i j hij

/-- `exp(-L) ≥ e^{-ℓ} I` entrywise for a Laplacian `L` with diagonal entries at most `ℓ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.15 (i). -/
@[blueprint "ctds:thm:matrix-exponential-Laplacian:i:lower-bound"
  (title := "Lower bound on the exponential of a Laplacian")
  (statement := /-- Let $L$ be a Laplacian matrix (\cref{def:laplacian-isLaplacian}) and
    $\ell \ge \ell_{ii}$ for all $i$ (for example $\ell = \ell_{\max}$).  Then
    $\exp(-L) \ge e^{-\ell} I_n$ entrywise.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~A.15~(i). -/)
  (proof := /-- $\exp(-L) = e^{-\ell} \exp(\ell I_n - L)$, and $\ell I_n - L$ is nonnegative, so
    its exponential is at least $I_n$ entrywise. -/)]
theorem IsLaplacian.exp_mul_one_apply_le_exp_neg_apply
    {L : Matrix ι ι ℝ}
    (hL : IsLaplacian L)
    {ℓ : ℝ}
    (hℓ : ∀ i, L i i ≤ ℓ)
    (i j : ι) :
    Real.exp (-ℓ) * (1 : Matrix ι ι ℝ) i j ≤ NormedSpace.exp (-L) i j := by
  have hM := hL.isNonnegative_neg_add_smul_one hℓ
  rw [exp_apply_eq_exp_add_smul_one (-L) ℓ, mul_comm]
  have h0 := pow_apply_div_le_exp_apply hM 0 i j
  rw [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, pow_zero] at h0
  exact mul_le_mul_of_nonneg_right h0 (Real.exp_pos _).le

/-- `exp(-L) ≥ 0` entrywise for a Laplacian `L`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.15 (i). -/
@[blueprint "ctds:thm:matrix-exponential-Laplacian:i:nonneg"
  (title := "The exponential of a Laplacian is nonnegative")
  (statement := /-- Let $L$ be a Laplacian matrix (\cref{def:laplacian-isLaplacian}).  Then
    $\exp(-L) \ge 0$ entrywise.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~A.15~(i). -/)
  (proof := /-- $-L$ is Metzler, so its exponential is nonnegative. -/)]
theorem IsLaplacian.exp_neg_apply_nonneg
    {L : Matrix ι ι ℝ}
    (hL : IsLaplacian L)
    (i j : ι) :
    0 ≤ NormedSpace.exp (-L) i j := by
  simpa only [one_smul] using hL.1.isNonnegative_exp_smul zero_le_one i j

/-- `exp(-L) 𝟙 = 𝟙` when the rows of `L` sum to zero.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.15 (ii). -/
@[blueprint "ctds:thm:matrix-exponential-Laplacian:ii"
  (title := "Row sums of the exponential of a Laplacian")
  (statement := /-- If $L \mathbb{1}_n = 0$ (in particular, for a Laplacian matrix,
    \cref{ctds:lemma:zero-row-sums}), then $\exp(-L) \mathbb{1}_n = \mathbb{1}_n$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Theorem~A.15~(ii). -/)
  (proof := /-- $\mathbb{1}_n$ is an eigenvector of $-L$ with eigenvalue $0$, hence of
    $\exp(-L)$ with eigenvalue $e^0 = 1$. -/)]
theorem exp_neg_mulVec_one
    {L : Matrix ι ι ℝ}
    (hL : L *ᵥ 1 = 0) :
    NormedSpace.exp (-L) *ᵥ 1 = 1 := by
  have h : -L *ᵥ (1 : ι → ℝ) = (0 : ℝ) • 1 := by rw [neg_mulVec, hL, neg_zero, zero_smul]
  rw [exp_mulVec_of_mulVec_eq_smul (-L) 0 1 h, NormedSpace.exp_zero, one_smul]

/-- `𝟙ᵀ exp(-L) = 𝟙ᵀ` when the columns of `L` sum to zero (weight-balanced digraph).

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.15 (iii). -/
@[blueprint "ctds:thm:matrix-exponential-Laplacian:iii"
  (title := "Column sums of the exponential of a weight-balanced Laplacian")
  (statement := /-- If $\mathbb{1}_n^\top L = 0$ (a weight-balanced digraph,
    \cref{ctds:lemma:zero-row-sums:weight-balanced}), then
    $\mathbb{1}_n^\top \exp(-L) = \mathbb{1}_n^\top$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Theorem~A.15~(iii). -/)
  (proof := /-- Apply \cref{ctds:thm:matrix-exponential-Laplacian:ii} to $L^\top$, since
    $\exp(-L)^\top = \exp(-L^\top)$. -/)]
theorem one_vecMul_exp_neg
    {L : Matrix ι ι ℝ}
    (h1 : 1 ᵥ* L = 0) :
    1 ᵥ* NormedSpace.exp (-L) = 1 := by
  have hT : Lᵀ *ᵥ (1 : ι → ℝ) = 0 := by rw [mulVec_transpose, h1]
  rw [← mulVec_transpose, ← Matrix.exp_transpose, transpose_neg, exp_neg_mulVec_one hT]

/-- Along a directed path of length `k` in the digraph of `A(L)`, the entry of `(ℓ I - L)ᵏ` is
positive when `ℓ I - L` is nonnegative. -/
@[blueprint "lem:laplacian-pow-apply-pos-of-path"
  (title := "Paths give positive entries of powers")
  (latexEnv := "lemma")
  (statement := /-- Let $L \in \mathbb{R}^{n \times n}$ and $\ell \in \mathbb{R}$ with
    $\ell I_n - L$ entrywise nonnegative.  If there is a directed path of length $k$ from $i$
    to $j$ in the digraph of the adjacency matrix of $L$ (\cref{def:laplacian-adjOf}), then
    $((\ell I_n - L)^k)_{ij} > 0$. -/)
  (proof := /-- Induct along the path.  Each edge $b \to c$ has $(\ell I_n - L)_{bc} =
    a_{bc} > 0$, and the other terms of the matrix product are nonnegative. -/)]
theorem IsLaplacian.pow_apply_pos_of_path {L : Matrix ι ι ℝ} {ℓ : ℝ}
    (hM : (-L + ℓ • 1).IsNonnegative) {i j : ι} (p : @Quiver.Path ι (adjOf L).toQuiver i j) :
    0 < ((-L + ℓ • 1) ^ @Quiver.Path.length _ (adjOf L).toQuiver _ _ p) i j := by
  induction p with
  | nil => simp
  | @cons b c p e ih =>
    have hbc : b ≠ c := fun h ↦ by simpa [adjOf, h] using e.down
    have he : 0 < (-L + ℓ • 1) b c := by simpa [adjOf, hbc] using e.down
    rw [@Quiver.Path.length_cons _ (adjOf L).toQuiver, pow_succ, Matrix.mul_apply]
    exact (mul_pos ih he).trans_le (Finset.single_le_sum
      (fun l _ ↦ mul_nonneg (pow_apply_nonneg hM _ i l) (hM l c)) (Finset.mem_univ b))

/-- If node `j` is globally reachable, the `j`-th column of `exp(-L)` is positive.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.15 (iv). -/
@[blueprint "ctds:thm:matrix-exponential-Laplacian:iv"
  (title := "Positive columns of the exponential of a Laplacian")
  (statement := /-- Let $L$ be a Laplacian matrix (\cref{def:laplacian-isLaplacian}) whose
    $j$-th node is reachable from every node in the digraph of its adjacency matrix
    (\cref{def:laplacian-adjOf}).  Then $\exp(-L) e_j > 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Theorem~A.15~(iv). -/)
  (proof := /-- With $\ell \ge \ell_{\max}$, the series
    $\exp(-L) = e^{-\ell} \sum_k (\ell I_n - L)^k / k!$ has nonnegative terms.  A directed path
    of length $k$ from $i$ to $j$ in the digraph of $A(L)$ gives
    $(\ell I_n - L)^k_{ij} > 0$. -/)]
theorem IsLaplacian.exp_neg_pos_of_reachable
    {L : Matrix ι ι ℝ}
    (hL : IsLaplacian L)
    {j : ι}
    (hj : ∀ i, Nonempty (@Quiver.Path ι (adjOf L).toQuiver i j))
    (i : ι) :
    0 < NormedSpace.exp (-L) i j := by
  set ℓ := ∑ k, L k k
  have hℓ : ∀ k, L k k ≤ ℓ := fun k ↦
    Finset.single_le_sum (f := fun m ↦ L m m)
      (fun m _ ↦ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans_eq (hL.sum_erase_abs_eq m))
      (Finset.mem_univ k)
  have hM := hL.isNonnegative_neg_add_smul_one hℓ
  obtain ⟨p⟩ := hj i
  rw [exp_apply_eq_exp_add_smul_one (-L) ℓ]
  have hle := pow_apply_div_le_exp_apply hM (@Quiver.Path.length _ (adjOf L).toQuiver _ _ p) i j
  exact mul_pos ((mul_pos (by positivity) (pow_apply_pos_of_path hM p)).trans_le hle)
    (Real.exp_pos _)

/-- If the digraph of `L` is strongly connected, `exp(-L)` is positive.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.15 (v). -/
@[blueprint "ctds:thm:matrix-exponential-Laplacian:v"
  (title := "The exponential of an irreducible Laplacian is positive")
  (statement := /-- Let $L$ be a Laplacian matrix (\cref{def:laplacian-isLaplacian}) whose
    digraph is strongly connected.  Then $\exp(-L) > 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~A.15~(v). -/)
  (proof := /-- Every node is globally reachable.  Apply
    \cref{ctds:thm:matrix-exponential-Laplacian:iv} to each column. -/)]
theorem IsLaplacian.exp_neg_pos
    {L : Matrix ι ι ℝ}
    (hL : IsLaplacian L)
    (hsc : @Quiver.IsStronglyConnected ι (adjOf L).toQuiver)
    (i j : ι) :
    0 < NormedSpace.exp (-L) i j :=
  hL.exp_neg_pos_of_reachable (fun k ↦ hsc k j) i

/-! #### Consensus for digraphs with a globally reachable node -/

/-- With a globally reachable node, `0` is a simple eigenvalue of `-L`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.16 (i). -/
@[blueprint "ctds:thm:Laplacian+globally-reachable:i-simple"
  (title := "The zero eigenvalue of a Laplacian is simple")
  (statement := /-- Let $L$ be a Laplacian matrix (\cref{def:laplacian-isLaplacian}) whose
    digraph has a globally reachable node (\cref{def:laplacian-hasGloballyReachableNode}).
    The eigenvalue $0$ of $-L$ is simple.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~A.16~(i). -/)
  (proof := /-- As in the proof of \cref{ctds:thm:spectrum-rank-Laplacian:iii-v}, the
    generalized eigenspace of $-L$ for $0$ is $\operatorname{span}\{\mathbb{1}_n\}$. -/)]
theorem IsLaplacian.charpoly_neg_rootMultiplicity_zero
    {L : Matrix ι ι ℝ}
    (hL : IsLaplacian L)
    (hgr : HasGloballyReachableNode L) :
    (-L).charpoly.rootMultiplicity 0 = 1 := by
  simpa using hL.charpoly_smul_rootMultiplicity_zero hgr (σ := -1) (by norm_num)

/-- The nonzero eigenvalues of `-L` have negative real part.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.16 (i). -/
@[blueprint "ctds:thm:Laplacian+globally-reachable:i"
  (title := "The nonzero eigenvalues of minus a Laplacian")
  (statement := /-- Let $L$ be a Laplacian matrix (\cref{def:laplacian-isLaplacian}).  Every
    eigenvalue $\nu \neq 0$ of $-L$ satisfies $\Re(\nu) < 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~A.16~(i). -/)
  (proof := /-- Apply \cref{ctds:thm:spectrum-rank-Laplacian:i} to $-\nu$. -/)]
theorem IsLaplacian.re_neg_of_mem_spectrum_neg
    {L : Matrix ι ι ℝ}
    (hL : IsLaplacian L)
    {ν : ℂ}
    (hν : ν ∈ spectrum ℂ (-L).complexify)
    (hν0 : ν ≠ 0) :
    ν.re < 0 := by
  rw [complexify_neg, ← spectrum.neg_eq, Set.mem_neg] at hν
  have h := hL.re_pos_of_mem_spectrum hν (neg_ne_zero.2 hν0)
  rw [Complex.neg_re] at h
  linarith

/-- With a globally reachable node, `L + 𝟙 𝟙ᵀ` is invertible. -/
@[blueprint "lem:laplacian-isUnit-add-vecMulVec-one"
  (title := "A rank-one correction of a Laplacian is invertible")
  (latexEnv := "lemma")
  (statement := /-- Let $L$ be a Laplacian matrix (\cref{def:laplacian-isLaplacian}) whose
    digraph has a globally reachable node (\cref{def:laplacian-hasGloballyReachableNode}).
    Then $L + \mathbb{1}_n \mathbb{1}_n^\top$ is invertible. -/)
  (proof := /-- If $(L + \mathbb{1}_n \mathbb{1}_n^\top) u = 0$, then $L u$ is a multiple of
    $\mathbb{1}_n$, hence zero (\cref{lem:laplacian-eq-zero-of-mulVec-eq-smul-one}).  So
    $u \in \operatorname{span}\{\mathbb{1}_n\}$ (\cref{lem:laplacian-kernel}) and
    $\mathbb{1}_n^\top u = 0$ forces $u = 0$. -/)]
theorem IsLaplacian.isUnit_add_vecMulVec_one {L : Matrix ι ι ℝ} (hL : IsLaplacian L)
    (hgr : HasGloballyReachableNode L) : IsUnit (L + vecMulVec 1 1) := by
  obtain ⟨k, -⟩ := id hgr
  have : Nonempty ι := ⟨k⟩
  refine (mulVec_injective_iff_isUnit).1 fun z z' hzz ↦ ?_
  rw [← sub_eq_zero]
  set u := z - z'
  have hu : (L + vecMulVec 1 1) *ᵥ u = 0 := by
    simp only [u, mulVec_sub, hzz, sub_self]
  rw [add_mulVec, vecMulVec_mulVec, op_smul_eq_smul, one_dotProduct, add_eq_zero_iff_eq_neg,
    ← neg_smul] at hu
  have hc := hL.eq_zero_of_mulVec_eq_smul_one hu
  rw [neg_eq_zero] at hc
  rw [hc, neg_zero, zero_smul] at hu
  obtain ⟨c, hcu⟩ := exists_eq_smul_one_of_mulVec_eq_zero hL hgr hu
  have hc0 : c = 0 := by
    have hsum := hc
    rw [hcu] at hsum
    simpa [Finset.card_univ, Fintype.card_ne_zero] using hsum
  rw [hcu, hc0, zero_smul]

/-- With a globally reachable node, there is a unique left null vector `w` of `L` with
`𝟙ᵀ w = 1`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.16 (ii). -/
@[blueprint "ctds:thm:Laplacian+globally-reachable:ii-w"
  (title := "The normalized left null vector of a Laplacian")
  (statement := /-- Let $L$ be a Laplacian matrix (\cref{def:laplacian-isLaplacian}) whose
    digraph has a globally reachable node (\cref{def:laplacian-hasGloballyReachableNode}).
    There is a unique $w \in \mathbb{R}^n$ with $w^\top L = 0$ and $\mathbb{1}_n^\top w = 1$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Theorem~A.16~(ii). -/)
  (proof := /-- The matrix $L + \mathbb{1}_n \mathbb{1}_n^\top$ is invertible.  If
    $(L + \mathbb{1}_n \mathbb{1}_n^\top) u = 0$, then $L u$ is a multiple of $\mathbb{1}_n$,
    hence zero by the maximum principle, so $u \in \operatorname{span}\{\mathbb{1}_n\}$
    (\cref{lem:laplacian-kernel}) and $\mathbb{1}_n^\top u = 0$ forces $u = 0$.  The solution
    $w$ of $w^\top (L + \mathbb{1}_n \mathbb{1}_n^\top) = \mathbb{1}_n^\top$ satisfies
    $\mathbb{1}_n^\top w = 1$ (multiply on the right by $\mathbb{1}_n$, using
    $L \mathbb{1}_n = 0$) and then $w^\top L = 0$.  Every $w$ with the two properties solves
    the same equation. -/)]
theorem IsLaplacian.existsUnique_left_null_vector
    {L : Matrix ι ι ℝ}
    (hL : IsLaplacian L)
    (hgr : HasGloballyReachableNode L) :
    ∃! w : ι → ℝ, w ᵥ* L = 0 ∧ ∑ i, w i = 1 := by
  obtain ⟨k, -⟩ := id hgr
  have : Nonempty ι := ⟨k⟩
  have hU := (isUnit_transpose _).2 (hL.isUnit_add_vecMulVec_one hgr)
  -- `w ↦ wᵀ (L + 𝟙 𝟙ᵀ) = wᵀ L + (Σᵢ wᵢ) 𝟙ᵀ` is a bijection
  have hΦ : ∀ w : ι → ℝ, (L + vecMulVec 1 1)ᵀ *ᵥ w = w ᵥ* L + (∑ i, w i) • 1 := fun w ↦ by
    rw [mulVec_transpose, vecMul_add, vecMul_vecMulVec, dotProduct_one]
  obtain ⟨w, hw⟩ := (mulVec_surjective_iff_isUnit).2 hU 1
  rw [hΦ] at hw
  -- pairing with `𝟙`: `(wᵀ L) 𝟙 = wᵀ (L 𝟙) = 0`, so `(Σᵢ wᵢ) n = n`
  have hsum : ∑ i, w i = 1 := by
    have h1 : (w ᵥ* L + (∑ i, w i) • 1) ⬝ᵥ 1 = (1 : ι → ℝ) ⬝ᵥ 1 := by rw [hw]
    rw [add_dotProduct, ← dotProduct_mulVec, hL.2, dotProduct_zero, zero_add, smul_dotProduct,
      smul_eq_mul] at h1
    have hn : (1 : ι → ℝ) ⬝ᵥ 1 ≠ 0 := by simp [dotProduct, Fintype.card_ne_zero]
    exact (mul_eq_right₀ hn).1 h1
  refine ⟨w, ⟨?_, hsum⟩, fun w' hw' ↦ (mulVec_injective_iff_isUnit).2 hU ?_⟩
  · rwa [hsum, one_smul, add_eq_right] at hw
  · rw [hΦ, hΦ, hw'.1, hw'.2, hw, zero_add, one_smul]

/-- For a left null vector `w` of `L` with `𝟙ᵀ w = 1`, the matrix `-L - 𝟙 wᵀ` is Hurwitz. -/
@[blueprint "lem:laplacian-isHurwitz-neg-sub-vecMulVec"
  (title := "A rank-one correction of minus a Laplacian is Hurwitz")
  (latexEnv := "lemma")
  (statement := /-- Let $L$ be a Laplacian matrix (\cref{def:laplacian-isLaplacian}) whose
    digraph has a globally reachable node (\cref{def:laplacian-hasGloballyReachableNode}), and
    let $w^\top L = 0$ with $\mathbb{1}_n^\top w = 1$.  Then $-L - \mathbb{1}_n w^\top$ is
    Hurwitz. -/)
  (proof := /-- Let $(-L - \mathbb{1}_n w^\top) v = \mu v$ with $v \neq 0$.  Pairing with $w$
    gives $\mu\, w^\top v = -w^\top v$.  If $w^\top v \neq 0$, then $\mu = -1$.  Otherwise
    $-L v = \mu v$.  For $\mu = 0$, $v$ is a multiple of $\mathbb{1}_n$
    (\cref{lem:laplacian-kernel}) and $w^\top v = 0$ forces $v = 0$.  For $\mu \neq 0$,
    $\Re(\mu) < 0$ by \cref{ctds:thm:Laplacian+globally-reachable:i}. -/)]
theorem IsLaplacian.isHurwitz_neg_sub_vecMulVec {L : Matrix ι ι ℝ} (hL : IsLaplacian L)
    (hgr : HasGloballyReachableNode L) {w : ι → ℝ} (hw : w ᵥ* L = 0) (hw1 : ∑ i, w i = 1) :
    LinearSystems.IsHurwitz (-L - vecMulVec 1 w) := by
  intro μ v hv hBv
  set wc : ι → ℂ := fun i ↦ (w i : ℂ)
  have hP : (vecMulVec (1 : ι → ℝ) w).complexify *ᵥ v = (wc ⬝ᵥ v) • (1 : ι → ℂ) := by
    ext i
    simp [vecMulVec, mulVec, dotProduct, wc]
  have hwL : wc ᵥ* L.complexify = 0 := by
    ext j
    have h := congrFun hw j
    simp only [vecMul, dotProduct, Pi.zero_apply] at h
    simp only [vecMul, dotProduct, complexify_apply, Pi.zero_apply, wc]
    exact_mod_cast h
  have hw1c : wc ⬝ᵥ (1 : ι → ℂ) = 1 := by
    simp only [dotProduct, Pi.one_apply, mul_one, wc]
    exact_mod_cast hw1
  have hsplit : (-L - vecMulVec 1 w).complexify *ᵥ v =
      -(L.complexify *ᵥ v) - (wc ⬝ᵥ v) • (1 : ι → ℂ) := by
    rw [complexify_sub, complexify_neg, sub_mulVec, neg_mulVec, hP]
  -- pairing with `w`: `μ (wᵀ v) = -(wᵀ v)`
  have hdot : μ * (wc ⬝ᵥ v) = -(wc ⬝ᵥ v) := by
    have h := congrArg (wc ⬝ᵥ ·) hBv
    simp only [hsplit, dotProduct_sub, dotProduct_neg, dotProduct_mulVec, hwL, zero_dotProduct,
      neg_zero, dotProduct_smul, hw1c, smul_eq_mul, mul_one, zero_sub] at h
    rw [← h]
  by_cases hwv : wc ⬝ᵥ v = 0
  · have hLv : (-L).complexify *ᵥ v = μ • v := by
      rw [← hBv, hsplit, hwv, zero_smul, sub_zero, complexify_neg, neg_mulVec]
    rcases eq_or_ne μ 0 with rfl | hμ
    · -- `L v = 0` forces `v ∈ span {𝟙}`, and then `wᵀ v = 0` forces `v = 0`
      exfalso
      have hL0 : L.complexify *ᵥ v = 0 := by
        rw [zero_smul, complexify_neg, neg_mulVec, neg_eq_zero] at hLv
        exact hLv
      have hre : L *ᵥ (fun i ↦ (v i).re) = 0 := by
        rw [complexify_mulVec_re, hL0]
        rfl
      have him : L *ᵥ (fun i ↦ (v i).im) = 0 := by
        rw [complexify_mulVec_im, hL0]
        rfl
      obtain ⟨a, ha⟩ := exists_eq_smul_one_of_mulVec_eq_zero hL hgr hre
      obtain ⟨b, hb⟩ := exists_eq_smul_one_of_mulVec_eq_zero hL hgr him
      have hvc : v = fun _ ↦ (⟨a, b⟩ : ℂ) := by
        ext i : 1
        apply Complex.ext
        · simpa using congrFun ha i
        · simpa using congrFun hb i
      have hc : (⟨a, b⟩ : ℂ) = 0 := by
        rw [hvc] at hwv
        simpa [dotProduct, ← Finset.sum_mul, wc, ← Complex.ofReal_sum, hw1] using hwv
      exact hv (by rw [hvc, hc]; rfl)
    · exact hL.re_neg_of_mem_spectrum_neg ((mem_spectrum_iff_exists_eigenpair _ _).2
        ⟨v, hv, hLv⟩) hμ
  · have hμ : μ = -1 := by
      have h := hdot
      rw [← neg_one_mul] at h
      exact mul_right_cancel₀ hwv h
    simp [hμ]

/-- The flow of the Laplacian splits along `span {𝟙} ⊕ wᗮ`:
`e^{-L t} x = (wᵀ x) 𝟙 + e^{(-L - 𝟙 wᵀ) t} (x - (wᵀ x) 𝟙)`. -/
@[blueprint "lem:laplacian-exp-neg-smul-mulVec-eq"
  (title := "Splitting the Laplacian flow")
  (latexEnv := "lemma")
  (statement := /-- Let $L$ be a Laplacian matrix (\cref{def:laplacian-isLaplacian}) and let
    $w^\top L = 0$ with $\mathbb{1}_n^\top w = 1$.  For every $t \in \mathbb{R}$ and
    $x \in \mathbb{R}^n$,
    \[ \exp(-L t) x = (w^\top x) \mathbb{1}_n
      + \exp((-L - \mathbb{1}_n w^\top) t) (x - (w^\top x) \mathbb{1}_n). \] -/)
  (proof := /-- $L \mathbb{1}_n w^\top = 0 = \mathbb{1}_n w^\top L$, so $-L$ and
    $\mathbb{1}_n w^\top$ commute and the exponential of the sum factors.  The factor
    $\exp(-\mathbb{1}_n w^\top t)$ fixes $x - (w^\top x) \mathbb{1}_n \in w^\perp$, and
    $\exp(-L t)$ fixes $\mathbb{1}_n$. -/)]
theorem IsLaplacian.exp_neg_smul_mulVec_eq {L : Matrix ι ι ℝ} (hL : IsLaplacian L)
    {w : ι → ℝ} (hw : w ᵥ* L = 0) (hw1 : ∑ i, w i = 1) (t : ℝ) (x : ι → ℝ) :
    NormedSpace.exp (t • -L) *ᵥ x = (w ⬝ᵥ x) • 1 +
      NormedSpace.exp (t • (-L - vecMulVec 1 w)) *ᵥ (x - (w ⬝ᵥ x) • 1) := by
  set P : Matrix ι ι ℝ := vecMulVec 1 w
  set y := x - (w ⬝ᵥ x) • (1 : ι → ℝ)
  have hcomm : Commute (t • -L) (t • -P) := by
    refine ((?_ : Commute (-L) (-P)).smul_left t).smul_right t
    simp only [Commute, SemiconjBy, neg_mul_neg, mul_vecMulVec, vecMulVec_mul, hL.2, hw,
      zero_vecMulVec, vecMulVec_zero, P]
  have hwy : w ⬝ᵥ y = 0 := by
    simp only [y, dotProduct_sub, dotProduct_smul, dotProduct_one, hw1, smul_eq_mul, mul_one,
      sub_self]
  have hPy : NormedSpace.exp (t • -P) *ᵥ y = y := by
    have h : (t • -P) *ᵥ y = (0 : ℝ) • y := by
      rw [smul_mulVec, neg_mulVec, vecMulVec_mulVec, op_smul_eq_smul, hwy, zero_smul, neg_zero,
        smul_zero, zero_smul]
    rw [exp_mulVec_of_mulVec_eq_smul _ _ _ h, NormedSpace.exp_zero, one_smul]
  have h1 : NormedSpace.exp (t • -L) *ᵥ (1 : ι → ℝ) = 1 := by
    have h : (t • -L) *ᵥ (1 : ι → ℝ) = (0 : ℝ) • 1 := by
      rw [smul_mulVec, neg_mulVec, hL.2, neg_zero, smul_zero, zero_smul]
    rw [exp_mulVec_of_mulVec_eq_smul _ _ _ h, NormedSpace.exp_zero, one_smul]
  have hsum : t • (-L - P) = t • -L + t • -P := by
    rw [sub_eq_add_neg, smul_add]
  rw [hsum, Matrix.exp_add_of_commute _ _ hcomm, ← mulVec_mulVec, hPy]
  conv_lhs => rw [← sub_add_cancel x ((w ⬝ᵥ x) • 1)]
  rw [mulVec_add, mulVec_smul, h1, add_comm]

/-- With a globally reachable node, `exp(-L t) → 𝟙 wᵀ` as `t → ∞`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.16 (ii). -/
@[blueprint "ctds:thm:Laplacian+globally-reachable:ii"
  (title := "Limit of the exponential of a Laplacian")
  (statement := /-- Let $L$ be a Laplacian matrix (\cref{def:laplacian-isLaplacian}) whose
    digraph has a globally reachable node (\cref{def:laplacian-hasGloballyReachableNode}), and
    let $w^\top L = 0$ with $\mathbb{1}_n^\top w = 1$.  Then
    $\lim_{t \to +\infty} \exp(-L t) = \mathbb{1}_n w^\top$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Theorem~A.16~(ii). -/)
  (proof := /-- The matrix $-L - \mathbb{1}_n w^\top$ is Hurwitz.  It maps $\mathbb{1}_n$ to
    $-\mathbb{1}_n$ and agrees with $-L$ on the invariant hyperplane $w^\perp$, where $-L$ has
    no zero eigenvalue (\cref{lem:laplacian-kernel}) and its nonzero eigenvalues have negative
    real part (\cref{ctds:thm:Laplacian+globally-reachable:i}).  Since $-L$ and
    $\mathbb{1}_n w^\top$ commute,
    $\exp(-L t) x = (w^\top x) \mathbb{1}_n
      + \exp((-L - \mathbb{1}_n w^\top) t)(x - (w^\top x) \mathbb{1}_n)$,
    and the second term tends to zero. -/)]
theorem IsLaplacian.tendsto_exp_neg_smul
    {L : Matrix ι ι ℝ}
    (hL : IsLaplacian L)
    (hgr : HasGloballyReachableNode L)
    {w : ι → ℝ}
    (hw : w ᵥ* L = 0)
    (hw1 : ∑ i, w i = 1) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • -L)) atTop (𝓝 (vecMulVec 1 w)) := by
  have hB := (LinearSystems.isHurwitz_iff_tendsto_exp _).1
    (hL.isHurwitz_neg_sub_vecMulVec hgr hw hw1)
  refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
  set e : ι → ℝ := Pi.single j 1
  have hy : Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • (-L - vecMulVec 1 w)) *ᵥ
      (e - (w ⬝ᵥ e) • 1)) atTop (𝓝 0) := by
    have hc : Continuous fun M : Matrix ι ι ℝ ↦ M *ᵥ (e - (w ⬝ᵥ e) • 1) :=
      continuous_id.matrix_mulVec continuous_const
    have h0 := (hc.tendsto 0).comp hB
    simpa only [Function.comp_def, id, zero_mulVec] using h0
  have hentry : ∀ t : ℝ, NormedSpace.exp (t • -L) i j = w ⬝ᵥ e +
      (NormedSpace.exp (t • (-L - vecMulVec 1 w)) *ᵥ (e - (w ⬝ᵥ e) • 1)) i := fun t ↦ by
    have h := congrFun (hL.exp_neg_smul_mulVec_eq hw hw1 t e) i
    simpa [e, mulVec_single_one] using h
  simp only [hentry]
  simpa [e, vecMulVec] using tendsto_const_nhds.add (tendsto_pi_nhds.1 hy i)

/-- A normalized left null vector of a Laplacian with a globally reachable node is
nonnegative.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.16 (iii). -/
@[blueprint "ctds:thm:Laplacian+globally-reachable:iii:nonneg"
  (title := "The left null vector of a Laplacian is nonnegative")
  (statement := /-- Let $L$ be a Laplacian matrix (\cref{def:laplacian-isLaplacian}) whose
    digraph has a globally reachable node (\cref{def:laplacian-hasGloballyReachableNode}), and
    let $w^\top L = 0$ with $\mathbb{1}_n^\top w = 1$.  Then $w_i \ge 0$ for every node $i$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Theorem~A.16~(iii). -/)
  (proof := /-- $\mathbb{1}_n w^\top$ is the limit of the matrices $\exp(-L t)$
    (\cref{ctds:thm:Laplacian+globally-reachable:ii}), which are nonnegative for $t \ge 0$
    (\cref{ctds:thm:matrix-exponential-Laplacian:i:nonneg}). -/)]
theorem IsLaplacian.left_null_vector_nonneg {L : Matrix ι ι ℝ} (hL : IsLaplacian L)
    (hgr : HasGloballyReachableNode L) {w : ι → ℝ} (hw : w ᵥ* L = 0) (hw1 : ∑ i, w i = 1)
    (i : ι) : 0 ≤ w i := by
  obtain ⟨k, -⟩ := id hgr
  have h := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hL.tendsto_exp_neg_smul hgr hw hw1) k) i
  have hle : 0 ≤ vecMulVec 1 w k i := by
    refine ge_of_tendsto h ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hL.1.isNonnegative_exp_smul ht k i
  simpa only [vecMulVec_apply, Pi.one_apply, one_mul] using hle

/-- A left null vector of `L` is a left fixed vector of `e^{-L}`. -/
@[blueprint "lem:laplacian-vecMul-exp-neg-eq"
  (title := "Left null vectors are fixed by the exponential")
  (latexEnv := "lemma")
  (statement := /-- For every $L \in \mathbb{R}^{n \times n}$, if $w^\top L = 0$, then
    $w^\top \exp(-L) = w^\top$. -/)
  (proof := /-- $w$ is an eigenvector of $-L^\top$ with eigenvalue $0$, hence of
    $\exp(-L)^\top = \exp(-L^\top)$ with eigenvalue $e^0 = 1$. -/)]
theorem vecMul_exp_neg_eq {L : Matrix ι ι ℝ} {w : ι → ℝ} (hw : w ᵥ* L = 0) :
    w ᵥ* NormedSpace.exp (-L) = w := by
  have h : (-L)ᵀ *ᵥ w = (0 : ℝ) • w := by
    rw [mulVec_transpose, vecMul_neg, hw, neg_zero, zero_smul]
  rw [← mulVec_transpose, ← Matrix.exp_transpose, exp_mulVec_of_mulVec_eq_smul _ _ _ h,
    NormedSpace.exp_zero, one_smul]

/-- For a Laplacian `L` with a globally reachable node, if `wᵀ L = 0` with `w ≥ 0` and `w_i > 0`,
then every node reaches `i`. -/
@[blueprint "lem:laplacian-reachable-of-left-null-vector-pos"
  (title := "Positive entries of a left null vector are globally reachable")
  (latexEnv := "lemma")
  (statement := /-- Let $L$ be a Laplacian matrix (\cref{def:laplacian-isLaplacian}) whose
    digraph has a globally reachable node (\cref{def:laplacian-hasGloballyReachableNode}), and
    let $w^\top L = 0$ with $w \ge 0$.  If $w_i > 0$, then node $i$ is reachable from every
    node. -/)
  (proof := /-- Let $U$ be the set of nodes of positive weight that reach $i$, with indicator
    vector $\chi$.  Pairing $w^\top L = 0$ with $\chi$ gives
    $\sum_l w_l \sum_m a_{lm} (\chi_l - \chi_m) = 0$ with nonnegative terms, so no edge leaves
    $U$.  The globally reachable node is reached from $i$, hence lies in $U$, hence
    reaches $i$. -/)]
theorem IsLaplacian.reachable_of_left_null_vector_pos {L : Matrix ι ι ℝ}
    (hL : IsLaplacian L) (hgr : HasGloballyReachableNode L) {w : ι → ℝ} (hw : w ᵥ* L = 0)
    (hw0 : ∀ i, 0 ≤ w i) {i : ι} (hi : 0 < w i) (j : ι) :
    Nonempty (@Quiver.Path ι (adjOf L).toQuiver j i) := by
  classical
  let := (adjOf L).toQuiver
  set U : Set ι := {l | 0 < w l ∧ Nonempty (Quiver.Path l i)} with hU
  set χ : ι → ℝ := fun l ↦ if l ∈ U then 1 else 0 with hχ
  have ha0 : ∀ l m, 0 ≤ adjOf L l m := fun l m ↦ by
    simp only [adjOf, of_apply]
    split_ifs with h
    exacts [le_rfl, hL.1 l m h]
  have hsum : ∑ l, w l * ∑ m, adjOf L l m * (χ l - χ m) = 0 := by
    have h := dotProduct_mulVec w L χ
    rw [hw, zero_dotProduct] at h
    rw [← h, dotProduct]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← laplacianOf_mulVec_apply, laplacianOf_adjOf hL.2]
  have hnnU : ∀ l ∈ U, ∀ m ∈ Finset.univ, 0 ≤ adjOf L l m * (χ l - χ m) := fun l hl m _ ↦ by
    refine mul_nonneg (ha0 l m) ?_
    simp only [hχ, hl, ↓reduceIte]
    split_ifs <;> norm_num
  have hterm : ∀ l ∈ Finset.univ, 0 ≤ w l * ∑ m, adjOf L l m * (χ l - χ m) := by
    intro l _
    by_cases hl : l ∈ U
    · exact mul_nonneg (hw0 l) (Finset.sum_nonneg (hnnU l hl))
    rcases (hw0 l).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
    -- `l` does not reach `i`, so it has no edge into `U`
    have hlT : ¬ Nonempty (Quiver.Path l i) := fun h ↦ hl ⟨hpos, h⟩
    refine mul_nonneg (hw0 l) (le_of_eq (Finset.sum_eq_zero fun m _ ↦ ?_).symm)
    simp only [hχ, hl, ↓reduceIte, zero_sub]
    split_ifs with hm
    · have hlm : adjOf L l m = 0 := le_antisymm (not_lt.1 fun he ↦
        hlT ⟨(Quiver.Hom.toPath (⟨he⟩ : l ⟶ m)).comp hm.2.some⟩) (ha0 l m)
      rw [hlm, zero_mul]
    · rw [neg_zero, mul_zero]
  have hclosed : ∀ l m, l ∈ U → 0 < adjOf L l m → m ∈ U := by
    intro l m hl hlm
    by_contra hm
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 hsum l (Finset.mem_univ l)
    have hs := (mul_eq_zero.1 h0).resolve_left hl.1.ne'
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (hnnU l hl)).1 hs m (Finset.mem_univ m)
    simp only [hχ, hl, hm, ↓reduceIte, sub_zero, mul_one] at h1
    exact hlm.ne' h1
  obtain ⟨k, hk⟩ := hgr
  have hkU : k ∈ U := prop_of_path_toQuiver (P := (· ∈ U)) hclosed (hk i).some ⟨hi, ⟨.nil⟩⟩
  exact ⟨(hk j).some.comp hkU.2.some⟩

/-- The left null vector is positive exactly at the globally reachable nodes.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.16 (iii). -/
@[blueprint "ctds:thm:Laplacian+globally-reachable:iii:pos-iff"
  (title := "Support of the left null vector of a Laplacian")
  (statement := /-- Let $L$, $w$ be as in \cref{ctds:thm:Laplacian+globally-reachable:ii}.
    Then $w_i > 0$ if and only if node $i$ is globally reachable.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Theorem~A.16~(iii). -/)
  (proof := /-- The vector $w$ is nonnegative
    (\cref{ctds:thm:Laplacian+globally-reachable:iii:nonneg}).  If $i$ is globally
    reachable, column $i$ of $\exp(-L)$ is positive
    (\cref{ctds:thm:matrix-exponential-Laplacian:iv}), and $w^\top = w^\top \exp(-L)$ gives
    $w_i > 0$.  Conversely, if $w_i > 0$, pairing $w^\top L = 0$ with the indicator vector of
    the set of nodes of positive weight that reach $i$ shows that no edge leaves this set.
    The set contains the globally reachable node, which therefore reaches $i$. -/)]
theorem IsLaplacian.left_null_vector_pos_iff
    {L : Matrix ι ι ℝ}
    (hL : IsLaplacian L)
    (hgr : HasGloballyReachableNode L)
    {w : ι → ℝ}
    (hw : w ᵥ* L = 0)
    (hw1 : ∑ i, w i = 1)
    (i : ι) :
    0 < w i ↔ ∀ j, Nonempty (@Quiver.Path ι (adjOf L).toQuiver j i) := by
  have hw0 := hL.left_null_vector_nonneg hgr hw hw1
  refine ⟨fun hi ↦ hL.reachable_of_left_null_vector_pos hgr hw hw0 hi, fun hi ↦ ?_⟩
  -- some `w_j` is positive, and `w_i = Σ_l w_l (e^{-L})_{li} ≥ w_j (e^{-L})_{ji} > 0`
  obtain ⟨j, hj⟩ : ∃ j, 0 < w j := by
    by_contra! h
    have h0 : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (h i) (hw0 i)
    rw [hw1] at h0
    exact one_ne_zero h0
  have hwi : w i = ∑ l, w l * NormedSpace.exp (-L) l i := by
    have h := congrFun (vecMul_exp_neg_eq hw) i
    simp only [vecMul, dotProduct] at h
    exact h.symm
  rw [hwi]
  calc 0 < w j * NormedSpace.exp (-L) j i := mul_pos hj (hL.exp_neg_pos_of_reachable hi j)
    _ ≤ ∑ l, w l * NormedSpace.exp (-L) l i :=
      Finset.single_le_sum (f := fun l ↦ w l * NormedSpace.exp (-L) l i)
        (fun l _ ↦ mul_nonneg (hw0 l) (hL.exp_neg_apply_nonneg l i)) (Finset.mem_univ j)

/-- The curve `t ↦ e^{tA} v` solves `ẋ = A x`. -/
@[blueprint "lem:laplacian-hasDerivAt-exp-smul-mulVec"
  (title := "Derivative of the matrix exponential applied to a vector")
  (latexEnv := "lemma")
  (statement := /-- For every $A \in \mathbb{R}^{n \times n}$, $v \in \mathbb{R}^n$ and
    $t \in \mathbb{R}$, the curve $s \mapsto \exp(s A) v$ has derivative
    $A \exp(t A) v$ at $t$. -/)
  (proof := /-- The derivative of $s \mapsto \exp(s A)$ is $A \exp(s A)$.  Apply it entrywise
    to $v$. -/)]
theorem hasDerivAt_exp_smul_mulVec (A : Matrix ι ι ℝ) (v : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) *ᵥ v)
      (A *ᵥ (NormedSpace.exp (t • A) *ᵥ v)) t := by
  have h : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A)) (A * NormedSpace.exp (t • A)) t := by
    -- any norm on matrices will do: the derivative does not depend on it
    open scoped Matrix.Norms.Operator in
    exact hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t
  rw [mulVec_mulVec]
  refine hasDerivAt_pi.2 fun i ↦ ?_
  simp only [mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_pi.1 (hasDerivAt_pi.1 h i) k).mul_const (v k)

/-- With a globally reachable node, the Laplacian flow reaches consensus at `wᵀ x(0)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.16 (iv). -/
@[blueprint "ctds:thm:Laplacian+globally-reachable:iv"
  (title := "Consensus for the Laplacian flow")
  (statement := /-- Let $L$, $w$ be as in \cref{ctds:thm:Laplacian+globally-reachable:ii}.
    Every solution of $\dot x(t) = -L x(t)$ satisfies
    $\lim_{t \to +\infty} x(t) = (w^\top x(0)) \mathbb{1}_n$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Theorem~A.16~(iv). -/)
  (proof := /-- By uniqueness of solutions of the linear differential equation,
    $x(t) = \exp(-L t) x(0)$.  Apply \cref{ctds:thm:Laplacian+globally-reachable:ii}. -/)]
theorem IsLaplacian.tendsto_of_hasDerivAt
    {L : Matrix ι ι ℝ}
    (hL : IsLaplacian L)
    (hgr : HasGloballyReachableNode L)
    {w : ι → ℝ}
    (hw : w ᵥ* L = 0)
    (hw1 : ∑ i, w i = 1)
    {x : ℝ → ι → ℝ}
    (hx : ∀ t, HasDerivAt x (-L *ᵥ x t) t) :
    Tendsto x atTop (𝓝 ((w ⬝ᵥ x 0) • (1 : ι → ℝ))) := by
  -- `x(t) = e^{-L t} x(0)` by uniqueness of solutions of the linear ODE
  obtain ⟨K, hK⟩ : ∃ K, LipschitzWith K fun y ↦ -L *ᵥ y :=
    ⟨_, (LinearMap.toContinuousLinearMap (-L).mulVecLin).lipschitzWith⟩
  have hxe : x = fun t ↦ NormedSpace.exp (t • -L) *ᵥ x 0 := by
    refine ODE_solution_unique_univ (v := fun _ y ↦ -L *ᵥ y) (s := fun _ ↦ Set.univ) (t₀ := 0)
      (fun _ ↦ hK.lipschitzOnWith) (fun t ↦ ⟨hx t, trivial⟩)
      (fun t ↦ ⟨hasDerivAt_exp_smul_mulVec (-L) (x 0) t, trivial⟩) ?_
    rw [zero_smul, NormedSpace.exp_zero, one_mulVec]
  have hc : Continuous fun M : Matrix ι ι ℝ ↦ M *ᵥ x 0 :=
    continuous_id.matrix_mulVec continuous_const
  have h := (hc.tendsto _).comp (hL.tendsto_exp_neg_smul hgr hw hw1)
  rw [Function.comp_def, vecMulVec_mulVec, op_smul_eq_smul] at h
  exact h.congr fun t ↦ (congrFun hxe t).symm

/-- For a weight-balanced digraph, `𝟙ᵀ L = 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.16 (v). -/
@[blueprint "ctds:thm:Laplacian+globally-reachable:v:one-vecMul"
  (title := "Weight-balanced Laplacians have zero column sums")
  (statement := /-- Let $L$ be a Laplacian matrix (\cref{def:laplacian-isLaplacian}) whose
    digraph is weight-balanced (\cref{def:laplacian-isWeightBalanced}).  Then
    $\mathbb{1}_n^\top L = 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~A.16~(v). -/)
  (proof := /-- $L$ is the Laplacian of its adjacency matrix.  Apply
    \cref{ctds:lemma:zero-row-sums:weight-balanced}. -/)]
theorem IsLaplacian.one_vecMul_eq_zero_of_isWeightBalanced
    {L : Matrix ι ι ℝ}
    (hL : IsLaplacian L)
    (hwb : IsWeightBalanced (adjOf L)) :
    1 ᵥ* L = 0 := by
  rw [← laplacianOf_adjOf hL.2]
  exact (isWeightBalanced_iff_vecMul_laplacianOf _).1 hwb

/-- For a weight-balanced digraph with a globally reachable node, every normalized left null
vector of `L` is `𝟙 / n`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.16 (v). -/
@[blueprint "ctds:thm:Laplacian+globally-reachable:v:w-uniform"
  (title := "The left null vector of a weight-balanced Laplacian is uniform")
  (statement := /-- Let $L$ be a Laplacian matrix (\cref{def:laplacian-isLaplacian}) whose
    digraph has a globally reachable node (\cref{def:laplacian-hasGloballyReachableNode}) and
    is weight-balanced (\cref{def:laplacian-isWeightBalanced}).  Then the vector $w$ of
    \cref{ctds:thm:Laplacian+globally-reachable:ii} is $\frac{1}{n} \mathbb{1}_n$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~A.16~(v). -/)
  (proof := /-- $\mathbb{1}_n^\top L = 0$
    (\cref{ctds:thm:Laplacian+globally-reachable:v:one-vecMul}), so
    $\frac{1}{n} \mathbb{1}_n$ is a normalized left null vector.  Apply uniqueness
    (\cref{ctds:thm:Laplacian+globally-reachable:ii-w}). -/)]
theorem IsLaplacian.left_null_vector_eq_of_isWeightBalanced
    {L : Matrix ι ι ℝ}
    (hL : IsLaplacian L)
    (hgr : HasGloballyReachableNode L)
    (hwb : IsWeightBalanced (adjOf L))
    {w : ι → ℝ}
    (hw : w ᵥ* L = 0)
    (hw1 : ∑ i, w i = 1) :
    w = (Fintype.card ι : ℝ)⁻¹ • 1 := by
  obtain ⟨k, -⟩ := id hgr
  have : Nonempty ι := ⟨k⟩
  refine (hL.existsUnique_left_null_vector hgr).unique ⟨hw, hw1⟩ ⟨?_, ?_⟩
  · rw [smul_vecMul, hL.one_vecMul_eq_zero_of_isWeightBalanced hwb, smul_zero]
  · simp [Fintype.card_ne_zero]

/-- For a weight-balanced digraph with a globally reachable node, the digraph is strongly
connected.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.16 (v). -/
@[blueprint "ctds:thm:Laplacian+globally-reachable:v:strongly-connected"
  (title := "Weight-balanced digraphs with a globally reachable node are strongly connected")
  (statement := /-- Let $L$ be a Laplacian matrix (\cref{def:laplacian-isLaplacian}) whose
    digraph has a globally reachable node (\cref{def:laplacian-hasGloballyReachableNode}) and
    is weight-balanced (\cref{def:laplacian-isWeightBalanced}).  Then the digraph is strongly
    connected.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~A.16~(v). -/)
  (proof := /-- The vector $\frac{1}{n} \mathbb{1}_n$ is a normalized left null vector
    (\cref{ctds:thm:Laplacian+globally-reachable:v:one-vecMul}) with positive entries, so every
    node is globally reachable (\cref{ctds:thm:Laplacian+globally-reachable:iii:pos-iff}). -/)]
theorem IsLaplacian.isStronglyConnected_of_isWeightBalanced
    {L : Matrix ι ι ℝ}
    (hL : IsLaplacian L)
    (hgr : HasGloballyReachableNode L)
    (hwb : IsWeightBalanced (adjOf L)) :
    @Quiver.IsStronglyConnected ι (adjOf L).toQuiver := by
  obtain ⟨k, -⟩ := id hgr
  have : Nonempty ι := ⟨k⟩
  have hu : ((Fintype.card ι : ℝ)⁻¹ • 1 : ι → ℝ) ᵥ* L = 0 := by
    rw [smul_vecMul, hL.one_vecMul_eq_zero_of_isWeightBalanced hwb, smul_zero]
  have hu1 : ∑ i, ((Fintype.card ι : ℝ)⁻¹ • 1 : ι → ℝ) i = 1 := by
    simp [Fintype.card_ne_zero]
  intro i j
  -- every entry of `𝟙 / n` is positive, so every node is reached from every node
  refine (hL.left_null_vector_pos_iff hgr hu hu1 j).1 ?_ i
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  exact inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)

/-- For a weight-balanced digraph with a globally reachable node, the Laplacian flow reaches
average consensus.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.16 (v). -/
@[blueprint "ctds:thm:Laplacian+globally-reachable:v:average-consensus"
  (title := "Average consensus for weight-balanced digraphs")
  (statement := /-- Let $L$ be a Laplacian matrix (\cref{def:laplacian-isLaplacian}) whose
    digraph has a globally reachable node (\cref{def:laplacian-hasGloballyReachableNode}) and
    is weight-balanced (\cref{def:laplacian-isWeightBalanced}).  Then every solution of
    $\dot x(t) = -L x(t)$ satisfies
    $\lim_{t \to +\infty} x(t) = \frac{\mathbb{1}_n^\top x(0)}{n} \mathbb{1}_n$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~A.16~(v). -/)
  (proof := /-- $\frac{1}{n} \mathbb{1}_n$ is a normalized left null vector
    (\cref{ctds:thm:Laplacian+globally-reachable:v:one-vecMul}), and
    \cref{ctds:thm:Laplacian+globally-reachable:iv} gives the limit. -/)]
theorem IsLaplacian.tendsto_average_of_isWeightBalanced
    {L : Matrix ι ι ℝ}
    (hL : IsLaplacian L)
    (hgr : HasGloballyReachableNode L)
    (hwb : IsWeightBalanced (adjOf L))
    {x : ℝ → ι → ℝ}
    (hx : ∀ t, HasDerivAt x (-L *ᵥ x t) t) :
    Tendsto x atTop (𝓝 (((Fintype.card ι : ℝ)⁻¹ * ∑ i, x 0 i) • (1 : ι → ℝ))) := by
  obtain ⟨k, -⟩ := id hgr
  have : Nonempty ι := ⟨k⟩
  have hu : ((Fintype.card ι : ℝ)⁻¹ • 1 : ι → ℝ) ᵥ* L = 0 := by
    rw [smul_vecMul, hL.one_vecMul_eq_zero_of_isWeightBalanced hwb, smul_zero]
  have hu1 : ∑ i, ((Fintype.card ι : ℝ)⁻¹ • 1 : ι → ℝ) i = 1 := by
    simp [Fintype.card_ne_zero]
  have h := hL.tendsto_of_hasDerivAt hgr hu hu1 hx
  rwa [smul_dotProduct, one_dotProduct, smul_eq_mul] at h

end Matrix

