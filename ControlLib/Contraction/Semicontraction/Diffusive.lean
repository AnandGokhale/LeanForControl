/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import ControlLib.Contraction.Norms.RegularPairing
public import ControlLib.Contraction.Semicontraction.Defs
public import ControlLib.MatrixAlgebra.Laplacian
public import ControlLib.MatrixAlgebra.Spectrum
public import ControlLib.Systems.Continuous
import ControlLib.Contraction.Norms.NormDesign.NormalForms
import ControlLib.Contraction.Norms.OneSidedLipschitz
import ControlLib.Contraction.Systems.ContractionBound
import ControlLib.Contraction.Semicontraction.PartialContraction
import ControlLib.Contraction.Semicontraction.Seminorms
import ControlLib.Contraction.Semicontraction.InducedSeminorm
import ControlLib.Contraction.Semicontraction.Duality
import ControlLib.MatrixAlgebra.Kronecker
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Order.CompletePartialOrder

/-!
# Diffusively-coupled systems

Networks of `n` systems on `ℝᵈ` coupled through the Laplacian `L` of the weights `aᵢⱼ`:
the disagreement modes of identical linear systems, and nonlinear networks in the weighted
disagreement seminorm `‖(Πₙ ⊗ Q) x‖₂` (semicontraction, practical synchronization, identical
systems, blended dynamics), with the linear threshold `α(𝒜) < λ₂(L)` for identical linear
nodes.

A network state is a function `ι × κ → ℝ`, with `node x i : κ → ℝ` the state of node `i`. The
Kronecker products are Mathlib's `Matrix.kroneckerMap`.
-/

@[expose] public section

open Matrix Set Filter Topology VectorNorm
open scoped MatrixOrder

namespace Semicontraction

variable {ι κ κ₁ κ₂ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]

/-- The disagreement modes: if `L` is symmetric and `L v = λ v`, then
`z = (vᵀ ⊗ I_d) x` satisfies `(vᵀ ⊗ I_d)((Iₙ ⊗ 𝒜 - L ⊗ I_d) x) = (𝒜 - λ I_d) z`.  Applied to
a trajectory of `ẋ = (Iₙ ⊗ 𝒜 - L ⊗ I_d) x`, this is `ż = (𝒜 - λ I_d) z`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (11.47). -/
@[blueprint "ctds:eq:diffusive-modes"
  (title := "Disagreement modes of identical linear systems")
  (statement := /-- Let $L \in \mathbb{R}^{n \times n}$ be symmetric,
    $\mathcal{A} \in \mathbb{R}^{d \times d}$, and $L v = \lambda v$.  For every
    $x \in \mathbb{R}^{nd}$, the mode $z = (v^\top \otimes I_d) x$ satisfies
    \[ (v^\top \otimes I_d)\bigl((I_n \otimes \mathcal{A} - L \otimes I_d) x\bigr)
      = (\mathcal{A} - \lambda I_d) z, \]
    so that along the network $\dot x = (I_n \otimes \mathcal{A} - L \otimes I_d) x$ each mode
    obeys $\dot z = (\mathcal{A} - \lambda I_d) z$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), equation~(11.47). -/)
  (proof := /-- The term $I_n \otimes \mathcal{A}$ commutes with $v^\top \otimes I_d$, and
    $v^\top L = \lambda v^\top$ by the symmetry of $L$. -/)]
theorem diffusive_modes
    {L : Matrix ι ι ℝ} {𝒜 : Matrix κ κ ℝ} {v : ι → ℝ} {lam : ℝ}
    (hsym : L.IsSymm)
    (hv : L *ᵥ v = lam • v)
    (x : ι × κ → ℝ) :
    (fun a ↦ ∑ i, v i * ((kroneckerMap (· * ·) (1 : Matrix ι ι ℝ) 𝒜 -
        kroneckerMap (· * ·) L (1 : Matrix κ κ ℝ)) *ᵥ x) (i, a)) =
      (𝒜 - lam • 1) *ᵥ (fun a ↦ ∑ i, v i * x (i, a)) := by
  -- `vᵀ L = λ vᵀ`
  have hvL : v ᵥ* L = lam • v := by rw [← hsym.eq, vecMul_transpose, hv]
  have hL : ∀ j, ∑ i, v i * L i j = lam * v j := fun j => congrFun hvL j
  funext a
  rw [sub_mulVec, sub_mulVec]
  simp only [Pi.sub_apply, kronecker_one_left_mulVec_apply, kronecker_one_right_mulVec_apply,
    mul_sub, Finset.sum_sub_distrib, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
  congr 1
  · simp only [mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ← hL j, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq κ] in
/-- `(Πₙ ⊗ Q) y`, node by node: `Q yᵢ - (1/n) Q Σⱼ yⱼ`. -/
@[blueprint "lem:semicontraction-kronecker-consensusProj-mulVec-apply"
  (title := "Weighted consensus projection, entrywise")
  (latexEnv := "lemma")
  (statement := /-- For $Q \in \mathbb{R}^{d \times d}$ and $y \in \mathbb{R}^{n d}$, the entry
    $(i, a)$ of $(\Pi_n \otimes Q) y$ is entry $a$ of $Q y_i - \frac1n Q \sum_j y_j$, with
    $\Pi_n = I_n - \frac1n \mathbb{1}_n \mathbb{1}_n^\top$. -/)
  (proof := /-- Insert the entries of $\Pi_n$ in
    \cref{lem:kronecker-mulVec-apply} and exchange the two sums. -/)]
theorem kronecker_consensusProj_mulVec_apply (Q : Matrix κ κ ℝ) (y : ι × κ → ℝ) (i : ι)
    (a : κ) :
    (kroneckerMap (· * ·) (consensusProj ι) Q *ᵥ y) (i, a) =
      (Q *ᵥ node y i) a - (Fintype.card ι : ℝ)⁻¹ * (Q *ᵥ ∑ j, node y j) a := by
  simp only [kronecker_mulVec_apply, consensusProj_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  simp only [mulVec, dotProduct, node, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

omit [DecidableEq κ] in
/-- The weighted disagreement seminorm is the Euclidean norm of `(Πₙ ⊗ Q) y`. -/
@[blueprint "lem:semicontraction-wDisagreement-apply"
  (title := "Weighted disagreement seminorm as a Euclidean norm")
  (latexEnv := "lemma")
  (statement := /-- For $Q \in \mathbb{R}^{d \times d}$ and $y \in \mathbb{R}^{nd}$, the
    weighted disagreement seminorm is $\|(\Pi_n \otimes Q) y\|_2$, with
    $\Pi_n = I_n - \frac1n \mathbb{1}_n \mathbb{1}_n^\top$. -/)
  (proof := /-- This is the definition. -/)]
theorem wDisagreement_apply (Q : Matrix κ κ ℝ) (y : ι × κ → ℝ) :
    wDisagreement Q y = lpNorm ℝ 2 (kroneckerMap (· * ·) (consensusProj ι) Q *ᵥ y) :=
  rfl

omit [DecidableEq κ] in
/-- The squared weighted disagreement seminorm is the squared Euclidean norm of `(Πₙ ⊗ Q) y`. -/
@[blueprint "lem:semicontraction-wDisagreement-sq"
  (title := "Squared weighted disagreement seminorm")
  (latexEnv := "lemma")
  (statement := /-- For $Q \in \mathbb{R}^{d \times d}$ and $y \in \mathbb{R}^{n d}$, the square
    of the weighted disagreement seminorm is
    $\bigl((\Pi_n \otimes Q) y\bigr)^\top (\Pi_n \otimes Q) y$. -/)
  (proof := /-- \cref{lem:semicontraction-wDisagreement-apply} and $\|v\|_2^2 = v^\top v$. -/)]
theorem wDisagreement_sq (Q : Matrix κ κ ℝ) (y : ι × κ → ℝ) :
    wDisagreement Q y ^ 2 =
      (kroneckerMap (· * ·) (consensusProj ι) Q *ᵥ y) ⬝ᵥ
        (kroneckerMap (· * ·) (consensusProj ι) Q *ᵥ y) := by
  rw [wDisagreement_apply, lpNorm_two_sq]
  simp [dotProduct, sq]

/-- Node `i` of the network Jacobian applied to `x`: `Jᵢ xᵢ - Σⱼ ℓᵢⱼ xⱼ`. -/
@[blueprint "lem:semicontraction-node-diffusiveJac-mulVec"
  (title := "Network Jacobian, node by node")
  (latexEnv := "lemma")
  (statement := /-- Let $L$ be the Laplacian of the weights $a_{ij}$
    (\cref{ctds:sec:Laplacian-matrices:digraph-laplacian}) and $J_i(t, \cdot)$ the node
    Jacobians.  At the network state $X$, node $i$ of
    $\bigl(\operatorname{blkdiag}(J_1, \dots, J_n) - L \otimes I_d\bigr) x$
    is $J_i(t, X_i)\, x_i - \sum_j \ell_{ij} x_j$. -/)
  (proof := /-- Expand the block-diagonal and Kronecker products entrywise. -/)]
theorem node_diffusiveJac_mulVec (a : Matrix ι ι ℝ) (J : ι → ℝ → (κ → ℝ) → Matrix κ κ ℝ)
    (t : ℝ) (X x : ι × κ → ℝ) (i : ι) :
    node (diffusiveJac a J t X *ᵥ x) i =
      J i t (node X i) *ᵥ node x i - ∑ j, laplacianOf a i j • node x j := by
  funext b
  simp only [diffusiveJac, sub_mulVec, node, Pi.sub_apply, kronecker_one_right_mulVec_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  simp [mulVec, dotProduct, Fintype.sum_prod_type, node]

omit [DecidableEq κ] in
/-- For a network state with zero node sum, `((Πₙ ⊗ Q) x)ᵀ (Πₙ ⊗ Q) y = Σᵢ (Q xᵢ)ᵀ Q yᵢ`. -/
@[blueprint "lem:semicontraction-kronecker-consensusProj-dotProduct"
  (title := "Weighted disagreement pairing on zero-sum states")
  (latexEnv := "lemma")
  (statement := /-- For $Q \in \mathbb{R}^{d \times d}$ and $x, y \in \mathbb{R}^{n d}$ with
    $\sum_i x_i = 0$,
    \[ \bigl((\Pi_n \otimes Q) x\bigr)^\top (\Pi_n \otimes Q) y
      = \sum_i (Q x_i)^\top Q y_i. \] -/)
  (proof := /-- Node $i$ of $(\Pi_n \otimes Q) x$ is $Q x_i$
    (\cref{lem:semicontraction-kronecker-consensusProj-mulVec-apply}), and the averaged part of
    $(\Pi_n \otimes Q) y$ pairs to zero with $\sum_i Q x_i = 0$. -/)]
theorem kronecker_consensusProj_dotProduct {Q : Matrix κ κ ℝ} {x : ι × κ → ℝ}
    (hx : ∑ j, node x j = 0) (y : ι × κ → ℝ) :
    (kroneckerMap (· * ·) (consensusProj ι) Q *ᵥ x) ⬝ᵥ
        (kroneckerMap (· * ·) (consensusProj ι) Q *ᵥ y) =
      ∑ i, (Q *ᵥ node x i) ⬝ᵥ (Q *ᵥ node y i) := by
  have hw : ∀ a, ∑ i, (Q *ᵥ node x i) a = 0 := fun a => by
    rw [← Finset.sum_apply, ← mulVec_sum, hx, mulVec_zero, Pi.zero_apply]
  simp only [dotProduct, Fintype.sum_prod_type, kronecker_consensusProj_mulVec_apply, hx,
    mulVec_zero, Pi.zero_apply, mul_zero, sub_zero, mul_sub, Finset.sum_sub_distrib]
  rw [sub_eq_self, Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← Finset.sum_mul, hw, zero_mul]

/-- If the node Jacobians satisfy `μ_{2,Q}(Jᵢ(t, x)) ≤ λ₂(L) - c`, then on `{x : Σᵢ xᵢ = 0}` the
network Jacobian `M` satisfies `((Πₙ ⊗ Q) x)ᵀ (Πₙ ⊗ Q) M x ≤ -c ‖(Πₙ ⊗ Q) x‖₂²`. -/
@[blueprint "lem:semicontraction-diffusiveJac-dotProduct-le"
  (title := "Disagreement estimate for the network Jacobian")
  (latexEnv := "lemma")
  (statement := /-- Let $a \in \mathbb{R}^{n \times n}$ with Laplacian $L$
    (\cref{ctds:sec:Laplacian-matrices:digraph-laplacian}) and algebraic connectivity $\lambda_2(L)$
    (\cref{def:laplacian-algebraicConnectivity}), $Q \in \mathbb{R}^{d \times d}$ invertible,
    $c \in \mathbb{R}$, and node Jacobians with $\mu_{2,Q}(J_i(t, x)) \le \lambda_2(L) - c$ for
    all $i, t, x$.  For every network state $X$, the network Jacobian
    $M = \operatorname{blkdiag}(J_1, \dots, J_n) - L \otimes I_d$ at $(t, X)$ satisfies
    \[ \bigl((\Pi_n \otimes Q) x\bigr)^\top (\Pi_n \otimes Q) M x
      \le -c\, \|(\Pi_n \otimes Q) x\|_2^2 \]
    for every $x \in \mathbb{R}^{n d}$ with $\sum_i x_i = 0$. -/)
  (proof := /-- By \cref{lem:semicontraction-kronecker-consensusProj-dotProduct} both sides are
    sums over the nodes of $w_i = Q x_i$.  Each node term is at most
    $(\lambda_2(L) - c) \|w_i\|_2^2$, since $\|Q \cdot\|_2$ is the weighted Euclidean norm
    with weight $Q^\top Q$, in which $\mu_{2,Q}(J) \le \beta$ means
    $z^\top Q^\top Q J z \le \beta\, z^\top Q^\top Q z$ for all $z$, and the coupling term
    $\sum_{i, j} \ell_{ij} w_i^\top w_j$ is at least $\lambda_2(L) \sum_i \|w_i\|_2^2$ because
    $\sum_i w_i = 0$. -/)]
theorem diffusiveJac_dotProduct_le [Nonempty κ] {a : Matrix ι ι ℝ} {Q : Matrix κ κ ℝ}
    {J : ι → ℝ → (κ → ℝ) → Matrix κ κ ℝ} {c : ℝ} (hQ : IsUnit Q)
    (hcond : ∀ i t x, ((lpNorm ℝ 2).weighted hQ).logNorm (J i t x) ≤
      algebraicConnectivity (laplacianOf a) - c)
    (t : ℝ) (X : ι × κ → ℝ) {x : ι × κ → ℝ} (hx : ∑ j, node x j = 0) :
    (kroneckerMap (· * ·) (consensusProj ι) Q *ᵥ x) ⬝ᵥ
        (kroneckerMap (· * ·) (consensusProj ι) Q *ᵥ (diffusiveJac a J t X *ᵥ x)) ≤
      -c * ((kroneckerMap (· * ·) (consensusProj ι) Q *ᵥ x) ⬝ᵥ
        (kroneckerMap (· * ·) (consensusProj ι) Q *ᵥ x)) := by
  set L := laplacianOf a
  set w : ι → κ → ℝ := fun i ↦ Q *ᵥ node x i with hw_def
  rw [kronecker_consensusProj_dotProduct hx, kronecker_consensusProj_dotProduct hx]
  simp only [node_diffusiveJac_mulVec, mulVec_sub, mulVec_sum, mulVec_smul, dotProduct_sub,
    dotProduct_sum, dotProduct_smul, smul_eq_mul, Finset.sum_sub_distrib]
  -- the node terms
  have h1 : ∑ i, w i ⬝ᵥ (Q *ᵥ (J i t (node X i) *ᵥ node x i)) ≤
      ∑ i, (algebraicConnectivity L - c) * (w i ⬝ᵥ w i) :=
    Finset.sum_le_sum fun i _ => by
      have h := hcond i t (node X i)
      rw [weighted_lpNorm_two_eq_weightedEuclidean hQ, logNorm_weightedEuclidean_le_iff] at h
      have h' : (Q *ᵥ node x i) ⬝ᵥ (Q *ᵥ (J i t (node X i) *ᵥ node x i)) ≤
          (algebraicConnectivity L - c) * ((Q *ᵥ node x i) ⬝ᵥ (Q *ᵥ node x i)) := by
        simpa [conjTranspose_eq_transpose_of_trivial, ← mulVec_mulVec, dotProduct_mulVec,
          vecMul_transpose] using h (node x i)
      exact h'
  -- the coupling term, coordinate by coordinate
  have hW : ∀ b, ∑ i, w i b = 0 := fun b => by
    rw [← Finset.sum_apply, hw_def, ← mulVec_sum, hx, mulVec_zero, Pi.zero_apply]
  have h3 := algebraicConnectivity_mul_sum_le L hW
  rw [← Finset.mul_sum] at h1
  change ∑ i, w i ⬝ᵥ (Q *ᵥ (J i t (node X i) *ᵥ node x i)) -
      ∑ i, ∑ j, L i j * (w i ⬝ᵥ w j) ≤ -c * ∑ i, w i ⬝ᵥ w i
  linarith

omit [DecidableEq κ] in
/-- Vectors perpendicular to the kernel of the weighted disagreement seminorm have zero node sum. -/
@[blueprint "lem:semicontraction-sum-node-eq-zero-of-mem-perp"
  (title := "Orthogonal complement of the disagreement kernel")
  (latexEnv := "lemma")
  (statement := /-- If $n \ge 1$ and $x \in \mathbb{R}^{n d}$ is orthogonal to the kernel of the
    weighted disagreement seminorm $y \mapsto \|(\Pi_n \otimes Q) y\|_2$, then
    $\sum_i x_i = 0$. -/)
  (proof := /-- For each coordinate $b$, the state whose every node equals $\mathbf{e}_b$ lies in
    the kernel, and its inner product with $x$ is entry $b$ of $\sum_i x_i$. -/)]
theorem sum_node_eq_zero_of_mem_perp [Nonempty ι] {Q : Matrix κ κ ℝ} {x : ι × κ → ℝ}
    (hx : x ∈ perp (kernel (wDisagreement (ι := ι) Q))) :
    ∑ j, node x j = 0 := by
  classical
  funext b
  set e : ι × κ → ℝ := fun q ↦ if q.2 = b then 1 else 0
  have he : e ∈ kernel (wDisagreement (ι := ι) Q) := by
    change wDisagreement Q e = 0
    rw [wDisagreement_apply]
    convert map_zero (lpNorm ℝ 2 : VectorNorm ℝ (ι × κ → ℝ))
    funext q
    have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have hnode : ∀ j, node e j = fun a ↦ if a = b then 1 else 0 := fun j => rfl
    have hsum : ∑ j, node e j = (Fintype.card ι : ℝ) • node e q.1 := by
      simp only [hnode, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_smul_eq_nsmul]
    rw [kronecker_consensusProj_mulVec_apply, hsum, mulVec_smul, Pi.smul_apply, smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hn, one_mul, sub_self, Pi.zero_apply]
  have := hx e he
  simpa [dotProduct, Fintype.sum_prod_type, e, node, Finset.sum_apply] using this

/-- The weighted disagreement seminorm is nonzero when `n ≥ 2`, `d ≥ 1` and `Q` is invertible. -/
@[blueprint "lem:semicontraction-wDisagreement-ne-zero"
  (title := "The weighted disagreement seminorm is nonzero")
  (latexEnv := "lemma")
  (statement := /-- If $n \ge 2$, $d \ge 1$ and $Q \in \mathbb{R}^{d \times d}$ is invertible,
    then the weighted disagreement seminorm $x \mapsto \|(\Pi_n \otimes Q) x\|_2$ is not
    identically zero. -/)
  (proof := /-- Evaluate it at the state that equals $\mathbf{e}_1$ at one node and $0$ at the
    others: node $i_0$ of $(\Pi_n \otimes Q) x$ is $(1 - 1/n) Q \mathbf{e}_1 \neq 0$. -/)]
theorem wDisagreement_ne_zero [Nonempty κ] {Q : Matrix κ κ ℝ} (hQ : IsUnit Q)
    (hn : 1 < Fintype.card ι) :
    wDisagreement (ι := ι) Q ≠ 0 := by
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨a₀⟩ : Nonempty κ := inferInstance
  set z : κ → ℝ := Pi.single a₀ 1
  have hz : Q *ᵥ z ≠ 0 := fun h => by
    have := mulVec_injective_iff_isUnit.2 hQ (h.trans (mulVec_zero Q).symm)
    simpa [z] using congrFun this a₀
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hz
  set x : ι × κ → ℝ := fun q ↦ if q.1 = i₀ then z q.2 else 0
  have hnode : ∀ i, node x i = if i = i₀ then z else 0 := fun i => by
    funext a; by_cases h : i = i₀ <;> simp [node, x, h]
  have hsum : ∑ j, node x j = z := by simp [hnode]
  have hKx : (kroneckerMap (· * ·) (consensusProj ι) Q *ᵥ x) (i₀, b) =
      (1 - (Fintype.card ι : ℝ)⁻¹) * (Q *ᵥ z) b := by
    rw [kronecker_consensusProj_mulVec_apply, hsum, hnode]
    simp only [↓reduceIte]
    ring
  have hn' : (1 - (Fintype.card ι : ℝ)⁻¹) ≠ 0 := by
    have : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hn
    have : (Fintype.card ι : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ this
    linarith
  intro h0
  have hx0 : wDisagreement (ι := ι) Q x = 0 := by rw [h0]; rfl
  have hsq := wDisagreement_sq (ι := ι) Q x
  rw [hx0, sq, mul_zero, eq_comm, dotProduct_self_eq_zero] at hsq
  have := congrFun hsq (i₀, b)
  rw [hKx, Pi.zero_apply] at this
  exact mul_ne_zero hn' hb this

/-- Semicontraction of a diffusively-coupled network: if `n ≥ 2`, `Q` is invertible and the node
Jacobians satisfy `μ_{2,Q}(Jᵢ(t, x)) ≤ λ₂(L) - c`, then the network Jacobian
`blkdiag(J₁, …, Jₙ) - L ⊗ I_d` is strongly infinitesimally semicontracting with rate `c` in the
weighted disagreement seminorm `‖(Πₙ ⊗ Q) x‖₂`.

Here `L` is the Laplacian of arbitrary real weights `a`, `c` is any real number, and `λ₂(L)` is
`algebraicConnectivity L`, the minimum of `vᵀ L v` over unit vectors `v ⊥ 𝟙`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 11.24(i). -/
@[blueprint "ctds:thm:diffusive:semicontracting"
  (title := "Diffusively-coupled systems: semicontraction")
  (statement := /-- Let $n \ge 2$, $d \ge 1$, $a \in \mathbb{R}^{n \times n}$ with Laplacian $L$
    (\cref{ctds:sec:Laplacian-matrices:digraph-laplacian}) and algebraic connectivity $\lambda_2(L)$
    (\cref{def:laplacian-algebraicConnectivity}), $Q \in \mathbb{R}^{d \times d}$ invertible,
    $c \in \mathbb{R}$, and node Jacobians $J_i(t, x)$ with
    \[ \mu_{2,Q}\bigl(J_i(t, x)\bigr) \le \lambda_2(L) - c \quad
      \text{for all } i, t, x. \]
    Then the network Jacobian $\operatorname{blkdiag}(J_1, \dots, J_n) - L \otimes I_d$ is
    strongly infinitesimally semicontracting with rate $c$ in the weighted disagreement
    seminorm $x \mapsto \|(\Pi_n \otimes Q) x\|_2$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~11.24(i). -/)
  (proof := /-- On vectors $x$ with $\sum_i x_i = 0$, which contain the complement of the
    kernel, the log-norm bound on each block and $\delta^\top (L \otimes I_d) \delta \ge
    \lambda_2(L) \|\delta\|_2^2$ for $\delta = (I_n \otimes Q) x$ give
    $((\Pi_n \otimes Q) x)^\top (\Pi_n \otimes Q) M x \le -c \|(\Pi_n \otimes Q) x\|_2^2$.
    Expanding $\|(\Pi_n \otimes Q)(I + h M) x\|_2^2$ then bounds the induced seminorm of
    $I + h M$ by $1 - h c + O(h^2)$, and the log seminorm by $-c$. -/)]
theorem diffusive_semicontracting
    [Nonempty κ]
    {a : Matrix ι ι ℝ} {Q : Matrix κ κ ℝ} {J : ι → ℝ → (κ → ℝ) → Matrix κ κ ℝ} {c : ℝ}
    (hn : 1 < Fintype.card ι)
    (hQ : IsUnit Q)
    (hcond : ∀ i t x, ((lpNorm ℝ 2).weighted hQ).logNorm (J i t x) ≤
      algebraicConnectivity (laplacianOf a) - c) :
    IsSemicontracting (wDisagreement Q) (diffusiveJac a J) c := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  intro t X
  set M := diffusiveJac a J t X
  set p := wDisagreement (ι := ι) Q
  set K := kroneckerMap (· * ·) (consensusProj ι) Q
  have hp : p ≠ 0 := wDisagreement_ne_zero hQ hn
  set C := inducedSeminorm p M
  have hC : 0 ≤ C := inducedSeminorm_nonneg p M
  -- one forward difference quotient
  have hstep : ∀ h : ℝ, 0 < h → h * |c| ≤ 1 → logSeminorm p M ≤ -c + h * C ^ 2 / 2 := by
    intro h hh hhc
    have hhc' : h * c ≤ 1 := (mul_le_mul_of_nonneg_left (le_abs_self c) hh.le).trans hhc
    set b := 1 - h * c + h ^ 2 * C ^ 2 / 2 with hb_def
    have hb : 0 ≤ b := by positivity
    have hI : inducedSeminorm p (1 + h • M) ≤ b := by
      refine inducedSeminorm_le p _ hb fun x hx => ?_
      have hx0 := sum_node_eq_zero_of_mem_perp hx
      have hE : (K *ᵥ x) ⬝ᵥ (K *ᵥ (M *ᵥ x)) ≤ -c * ((K *ᵥ x) ⬝ᵥ (K *ᵥ x)) :=
        diffusiveJac_dotProduct_le hQ hcond t X hx0
      have hR : p (M *ᵥ x) ≤ C * p x := le_inducedSeminorm p M hx
      have hP0 := apply_nonneg p x
      have hR0 := apply_nonneg p (M *ᵥ x)
      have hPh := apply_nonneg p ((1 + h • M) *ᵥ x)
      have hsq0 := wDisagreement_sq (ι := ι) Q x
      have hsq1 := wDisagreement_sq (ι := ι) Q (M *ᵥ x)
      have hsq2 := wDisagreement_sq (ι := ι) Q ((1 + h • M) *ᵥ x)
      have hexp : (K *ᵥ ((1 + h • M) *ᵥ x)) ⬝ᵥ (K *ᵥ ((1 + h • M) *ᵥ x)) =
          (K *ᵥ x) ⬝ᵥ (K *ᵥ x) + 2 * h * ((K *ᵥ x) ⬝ᵥ (K *ᵥ (M *ᵥ x))) +
            h ^ 2 * ((K *ᵥ (M *ᵥ x)) ⬝ᵥ (K *ᵥ (M *ᵥ x))) := by
        rw [add_mulVec, one_mulVec, smul_mulVec, mulVec_add, mulVec_smul]
        simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          dotProduct_comm (K *ᵥ (M *ᵥ x)) (K *ᵥ x)]
        ring
      change p ((1 + h • M) *ᵥ x) ^ 2 = _ at hsq2
      change p x ^ 2 = _ at hsq0
      change p (M *ᵥ x) ^ 2 = _ at hsq1
      have hsqle : p ((1 + h • M) *ᵥ x) ^ 2 ≤ (b * p x) ^ 2 := by
        rw [hsq2, hexp, ← hsq0, ← hsq1]
        rw [← hsq0] at hE
        have hR2 : p (M *ᵥ x) ^ 2 ≤ C ^ 2 * p x ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ hR0 hR 2
        have e1 := mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ 2 * h)
        have e2 := mul_le_mul_of_nonneg_left hR2 (sq_nonneg h)
        have e3 := mul_nonneg (sq_nonneg (h * c - h ^ 2 * C ^ 2 / 2)) (sq_nonneg (p x))
        rw [hb_def]
        nlinarith [e1, e2, e3]
      exact (pow_le_pow_iff_left₀ hPh (mul_nonneg hb hP0) two_ne_zero).1 hsqle
    have hdiv := logSeminorm_le_div hp M hh
    calc logSeminorm p M ≤ (inducedSeminorm p (1 + h • M) - 1) / h := hdiv
      _ ≤ (b - 1) / h := by gcongr
      _ = -c + h * C ^ 2 / 2 := by field_simp; ring
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set h := min (1 / (|c| + 1)) (2 * ε / (C ^ 2 + 1))
  have hc1 : 0 < |c| + 1 := by positivity
  have hh : 0 < h := lt_min (by positivity) (by positivity)
  have hhc : h * |c| ≤ 1 := by
    calc h * |c| ≤ 1 / (|c| + 1) * |c| := by gcongr; exact min_le_left _ _
      _ ≤ 1 := by rw [div_mul_eq_mul_div, one_mul, div_le_one hc1]; linarith
  have hε' : h * C ^ 2 / 2 ≤ ε := by
    have : h ≤ 2 * ε / (C ^ 2 + 1) := min_le_right _ _
    calc h * C ^ 2 / 2 ≤ 2 * ε / (C ^ 2 + 1) * C ^ 2 / 2 := by gcongr
      _ = ε * (C ^ 2 / (C ^ 2 + 1)) := by ring
      _ ≤ ε * 1 := by
          gcongr; rw [div_le_one (by positivity)]; linarith
      _ = ε := mul_one ε
  linarith [hstep h hh hhc]

omit [DecidableEq ι] [DecidableEq κ] in
/-- A dot product of network states is the sum of the node dot products. -/
@[blueprint "lem:semicontraction-dotProduct-eq-sum-node"
  (title := "Dot product of network states, node by node")
  (latexEnv := "lemma")
  (statement := /-- For $u, v \in \mathbb{R}^{n d}$, $u^\top v = \sum_i u_i^\top v_i$. -/)
  (proof := /-- Split the sum over the index pairs $(i, a)$. -/)]
theorem dotProduct_eq_sum_node (u v : ι × κ → ℝ) :
    u ⬝ᵥ v = ∑ i, node u i ⬝ᵥ node v i := by
  simp [dotProduct, Fintype.sum_prod_type, node]

omit [DecidableEq κ] in
/-- Node `i` of `(Πₙ ⊗ Q) y` is `Q (yᵢ - ȳ)`. -/
@[blueprint "lem:semicontraction-node-kronecker-consensusProj-mulVec"
  (title := "Weighted consensus projection, node by node")
  (latexEnv := "lemma")
  (statement := /-- For $Q \in \mathbb{R}^{d \times d}$ and $y \in \mathbb{R}^{n d}$, node $i$
    of $(\Pi_n \otimes Q) y$ is $Q (y_i - \bar y)$, with $\bar y = \frac1n \sum_j y_j$. -/)
  (proof := /-- \cref{lem:semicontraction-kronecker-consensusProj-mulVec-apply} and the
    linearity of $Q$. -/)]
theorem node_kronecker_consensusProj_mulVec (Q : Matrix κ κ ℝ) (y : ι × κ → ℝ) (i : ι) :
    node (kroneckerMap (· * ·) (consensusProj ι) Q *ᵥ y) i =
      Q *ᵥ (node y i - (Fintype.card ι : ℝ)⁻¹ • ∑ j, node y j) := by
  funext a
  rw [mulVec_sub, mulVec_smul]
  exact kronecker_consensusProj_mulVec_apply Q y i a

/-- The network vector field is the node dynamics minus `(L ⊗ I_d) x`. -/
@[blueprint "lem:semicontraction-diffusiveField-eq"
  (title := "Network vector field in Kronecker form")
  (latexEnv := "lemma")
  (statement := /-- With $L$ the Laplacian of the weights $a_{ij}$
    (\cref{ctds:sec:Laplacian-matrices:digraph-laplacian}), the network vector field
    $\dot x_i = F_i(t, x_i) - \sum_j a_{ij} (x_i - x_j)$ is
    $F(t, x) - (L \otimes I_d) x$, where $F(t, x)$ stacks the node fields
    $F_i(t, x_i)$. -/)
  (proof := /-- Row $i$ of $L x$ is $\sum_j a_{ij} (x_i - x_j)$, coordinate by coordinate. -/)]
theorem diffusiveField_eq (a : Matrix ι ι ℝ) (F : ι → ℝ → (κ → ℝ) → κ → ℝ) (t : ℝ)
    (X : ι × κ → ℝ) :
    diffusiveField a F t X = (fun q ↦ F q.1 t (node X q.1) q.2) -
      kroneckerMap (· * ·) (laplacianOf a) (1 : Matrix κ κ ℝ) *ᵥ X := by
  funext ⟨i, b⟩
  simp only [diffusiveField, Pi.sub_apply, kronecker_one_right_mulVec_apply]
  congr 1
  exact (laplacianOf_mulVec_apply a (fun j ↦ X (j, b)) i).symm

omit [Fintype κ] [DecidableEq κ] in
/-- Node `i` of the network vector field is `Fᵢ(t, xᵢ) - Σⱼ ℓᵢⱼ xⱼ`. -/
@[blueprint "lem:semicontraction-node-diffusiveField"
  (title := "Network vector field, node by node")
  (latexEnv := "lemma")
  (statement := /-- With $L = (\ell_{ij})$ the Laplacian of the weights $a_{ij}$
    (\cref{ctds:sec:Laplacian-matrices:digraph-laplacian}), node $i$ of the network vector field
    $\dot x_i = F_i(t, x_i) - \sum_j a_{ij} (x_i - x_j)$ is
    $F_i(t, x_i) - \sum_j \ell_{ij} x_j$. -/)
  (proof := /-- Row $i$ of $L x$ is $\sum_j a_{ij} (x_i - x_j)$, coordinate by coordinate. -/)]
theorem node_diffusiveField (a : Matrix ι ι ℝ) (F : ι → ℝ → (κ → ℝ) → κ → ℝ) (t : ℝ)
    (X : ι × κ → ℝ) (i : ι) :
    node (diffusiveField a F t X) i = F i t (node X i) - ∑ j, laplacianOf a i j • node X j := by
  funext b
  simp only [node, diffusiveField, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  exact (laplacianOf_mulVec_apply a (fun j ↦ X (j, b)) i).symm

/-- If the node Jacobians satisfy `μ_{2,Q}(Jᵢ(t, x)) ≤ λ₂(L) - c`, then along the network vector
field `f`, `((Πₙ ⊗ Q) x)ᵀ (Πₙ ⊗ Q) f(t, x) ≤ -c ‖(Πₙ ⊗ Q) x‖₂² + h(t, x̄) ‖(Πₙ ⊗ Q) x‖₂`, with
`x̄ = (1/n) Σⱼ xⱼ` the average of the nodes. -/
@[blueprint "lem:semicontraction-diffusiveField-pairing-le"
  (title := "Disagreement estimate along the network vector field")
  (latexEnv := "lemma")
  (statement := /-- Let $a \in \mathbb{R}^{n \times n}$ with Laplacian $L$
    (\cref{ctds:sec:Laplacian-matrices:digraph-laplacian}) and algebraic connectivity $\lambda_2(L)$
    (\cref{def:laplacian-algebraicConnectivity}), $Q \in \mathbb{R}^{d \times d}$ invertible,
    and node fields $F_i$ with Jacobians $J_i$ such that
    $\mu_{2,Q}(J_i(t, x)) \le \lambda_2(L) - c$ for all $i, t, x$.  Then the network vector
    field $f(t, x)$ with nodes $F_i(t, x_i) - \sum_j a_{ij} (x_i - x_j)$ satisfies
    \[ \bigl((\Pi_n \otimes Q) x\bigr)^\top (\Pi_n \otimes Q) f(t, x)
      \le -c\, \|(\Pi_n \otimes Q) x\|_2^2 + h(t, \bar x)\, \|(\Pi_n \otimes Q) x\|_2 \]
    for all $t$ and $x$, where $\bar x = \frac1n \sum_j x_j$ and $h$ is the heterogeneity
    (\cref{ctds:eq:heterogeneity}). -/)
  (proof := /-- With $\delta_i = Q (x_i - \bar x)$, split
    $F_i(t, x_i) - F_{\mathrm{avg}}(t, \bar x)$ into $F_i(t, x_i) - F_i(t, \bar x)$ and
    $F_i(t, \bar x) - F_{\mathrm{avg}}(t, \bar x)$.  The first terms contribute at most
    $(\lambda_2(L) - c) \|\delta\|_2^2$
    (\cref{lem:vectorNorm-dotProduct-sub-le-of-logNorm-weighted-le}), the second at most
    $h(t, \bar x) \|\delta\|_2$ by the Cauchy--Schwarz inequality, the averaged terms vanish since
    $\sum_i \delta_i = 0$, and the coupling contributes at most
    $-\lambda_2(L) \|\delta\|_2^2$. -/)]
theorem diffusiveField_pairing_le [Nonempty ι] [Nonempty κ] {a : Matrix ι ι ℝ}
    {Q : Matrix κ κ ℝ} {F : ι → ℝ → (κ → ℝ) → κ → ℝ} {J : ι → ℝ → (κ → ℝ) → Matrix κ κ ℝ}
    {c : ℝ} (hQ : IsUnit Q) (hF : ∀ i t x, HasJacobianAt (F i t) (J i t x) x)
    (hcond : ∀ i t x, ((lpNorm ℝ 2).weighted hQ).logNorm (J i t x) ≤
      algebraicConnectivity (laplacianOf a) - c)
    (t : ℝ) (X : ι × κ → ℝ) :
    (kroneckerMap (· * ·) (consensusProj ι) Q *ᵥ X) ⬝ᵥ
        (kroneckerMap (· * ·) (consensusProj ι) Q *ᵥ diffusiveField a F t X) ≤
      -c * ((kroneckerMap (· * ·) (consensusProj ι) Q *ᵥ X) ⬝ᵥ
        (kroneckerMap (· * ·) (consensusProj ι) Q *ᵥ X)) +
      heterogeneity Q F t ((Fintype.card ι : ℝ)⁻¹ • ∑ j, node X j) *
        √((kroneckerMap (· * ·) (consensusProj ι) Q *ᵥ X) ⬝ᵥ
        (kroneckerMap (· * ·) (consensusProj ι) Q *ᵥ X)) := by
  set L := laplacianOf a
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : n ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set xbar : κ → ℝ := n⁻¹ • ∑ j, node X j
  set Fbar : κ → ℝ := n⁻¹ • ∑ j, F j t xbar
  set favg : κ → ℝ := n⁻¹ • ∑ j, node (diffusiveField a F t X) j
  set z : ι → κ → ℝ := fun i ↦ node X i - xbar with hz_def
  set w : ι → κ → ℝ := fun i ↦ Q *ᵥ z i with hw_def
  have hz : ∑ i, z i = 0 := by
    simp only [hz_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℝ, show xbar = n⁻¹ • ∑ j, node X j from rfl, smul_smul,
      mul_inv_cancel₀ hn, one_smul, sub_self]
  have hW : ∀ b, ∑ i, w i b = 0 := fun b => by
    rw [← Finset.sum_apply, hw_def, ← mulVec_sum, hz, mulVec_zero, Pi.zero_apply]
  have hzero : ∀ v : κ → ℝ, ∑ i, w i ⬝ᵥ v = 0 := fun v => by
    simp only [dotProduct]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, hW]
  have hLx : ∀ i, ∑ j, L i j • node X j = ∑ j, L i j • z j := by
    intro i
    simp only [hz_def, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, L,
      sum_laplacianOf_apply, zero_smul, sub_zero]
  have hnf : ∀ i, node (diffusiveField a F t X) i = (F i t (node X i) - F i t xbar) +
      (F i t xbar - Fbar) + Fbar - ∑ j, L i j • z j := by
    intro i
    rw [node_diffusiveField, hLx]
    abel
  have hterm : ∀ i, w i ⬝ᵥ (Q *ᵥ (node (diffusiveField a F t X) i - favg)) =
      w i ⬝ᵥ (Q *ᵥ (F i t (node X i) - F i t xbar)) + w i ⬝ᵥ (Q *ᵥ (F i t xbar - Fbar)) +
        w i ⬝ᵥ (Q *ᵥ Fbar) - w i ⬝ᵥ (Q *ᵥ favg) - ∑ j, L i j * (w i ⬝ᵥ w j) := by
    intro i
    rw [hnf i]
    simp only [mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub, mulVec_sum, mulVec_smul,
      dotProduct_sum, dotProduct_smul, smul_eq_mul, hw_def]
    ring
  have hA : ∀ i, w i ⬝ᵥ (Q *ᵥ (F i t (node X i) - F i t xbar)) ≤
      (algebraicConnectivity L - c) * (w i ⬝ᵥ w i) := fun i =>
    dotProduct_sub_le_of_logNorm_weighted_le hQ (hF i t) (hcond i t) (node X i) xbar
  have hB : ∑ i, w i ⬝ᵥ (Q *ᵥ (F i t xbar - Fbar)) ≤
      √(∑ i, w i ⬝ᵥ w i) * heterogeneity Q F t xbar := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (ι × κ))
      (fun q ↦ w q.1 q.2) (fun q ↦ (Q *ᵥ (F q.1 t xbar - Fbar)) q.2)
    have e1 : ∑ i, w i ⬝ᵥ (Q *ᵥ (F i t xbar - Fbar)) =
        ∑ q : ι × κ, w q.1 q.2 * (Q *ᵥ (F q.1 t xbar - Fbar)) q.2 := by
      simp only [dotProduct, Fintype.sum_prod_type]
    have e2 : ∑ q : ι × κ, w q.1 q.2 ^ 2 = ∑ i, w i ⬝ᵥ w i := by
      simp only [dotProduct, Fintype.sum_prod_type, sq]
    have e3 : ∑ q : ι × κ, ((Q *ᵥ (F q.1 t xbar - Fbar)) q.2) ^ 2 =
        heterogeneity Q F t xbar ^ 2 := by
      rw [heterogeneity, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [lpNorm_two_sq]
      simp [Fbar]
      rfl
    rw [e1]
    refine hcs.trans ?_
    rw [e2, e3, Real.sqrt_sq (show 0 ≤ heterogeneity Q F t xbar from Real.sqrt_nonneg _)]
  have hC : algebraicConnectivity L * ∑ i, w i ⬝ᵥ w i ≤ ∑ i, ∑ j, L i j * (w i ⬝ᵥ w j) :=
    algebraicConnectivity_mul_sum_le L hW
  have hAs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hA i
  rw [← Finset.mul_sum] at hAs
  rw [dotProduct_eq_sum_node, dotProduct_eq_sum_node (kroneckerMap _ _ _ *ᵥ X)]
  simp only [node_kronecker_consensusProj_mulVec]
  change ∑ i, w i ⬝ᵥ (Q *ᵥ (node (diffusiveField a F t X) i - favg)) ≤
    -c * ∑ i, w i ⬝ᵥ w i + heterogeneity Q F t xbar * √(∑ i, w i ⬝ᵥ w i)
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hzero, add_zero, sub_zero]
  linarith

/-- Almost everywhere on `(0, T)`, at every time where `t ↦ ‖x(t)‖` has a derivative `d` along a
trajectory of the network, `‖x‖ d ≤ -c ‖x‖² + h(t, x̄) ‖x‖` in the weighted disagreement
seminorm. -/
private theorem ae_wDisagreement_mul_le [Nonempty ι] [Nonempty κ]
    {a : Matrix ι ι ℝ} {Q : Matrix κ κ ℝ}
    {F : ι → ℝ → (κ → ℝ) → κ → ℝ} {J : ι → ℝ → (κ → ℝ) → Matrix κ κ ℝ} {c : ℝ}
    (hQ : IsUnit Q)
    (hF : ∀ i t x, HasJacobianAt (F i t) (J i t x) x)
    (hcond : ∀ i t x, ((lpNorm ℝ 2).weighted hQ).logNorm (J i t x) ≤
      algebraicConnectivity (laplacianOf a) - c)
    {X : ℝ → ι × κ → ℝ} {T : ℝ}
    (hX : (ode (diffusiveField a F)).IsTrajectoryOn (fun _ ↦ ()) X (Icc 0 T)) :
    ∀ᵐ s, s ∈ Ioo 0 T → ∀ d, HasDerivAt (fun r ↦ wDisagreement Q (X r)) d s →
      wDisagreement Q (X s) * d ≤ -c * wDisagreement Q (X s) ^ 2 +
        heterogeneity Q F s ((Fintype.card ι : ℝ)⁻¹ • ∑ j, node (X s) j) *
          wDisagreement Q (X s) := by
  set K := kroneckerMap (· * ·) (consensusProj ι) Q
  set p := wDisagreement (ι := ι) Q
  have hsq : ∀ s, p (X s) ^ 2 = (K *ᵥ X s) ⬝ᵥ (K *ᵥ X s) := fun s => wDisagreement_sq Q (X s)
  filter_upwards [hX.ae_hasDerivAt] with s hXs hs d hd
  have hXs' : HasDerivAt X (diffusiveField a F s (X s)) s :=
    hXs (by rw [interior_Icc]; exact hs)
  have hy : HasDerivAt (fun r ↦ K *ᵥ X r) (K *ᵥ diffusiveField a F s (X s)) s :=
    K.toCLM.hasFDerivAt.comp_hasDerivAt s hXs'
  have hg : HasDerivAt (fun r ↦ p (X r) ^ 2)
      (2 * ((K *ᵥ X s) ⬝ᵥ (K *ᵥ diffusiveField a F s (X s)))) s := by
    rw [show (fun r ↦ p (X r) ^ 2) = fun r ↦ ∑ q, (K *ᵥ X r) q * (K *ᵥ X r) q from
      funext fun r => (hsq r).trans rfl]
    have hq := fun q => hasDerivAt_pi.1 hy q
    convert HasDerivAt.fun_sum (u := Finset.univ) fun q _ => (hq q).mul (hq q) using 1
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  have heq := (hd.pow 2).unique hg
  have hpair := diffusiveField_pairing_le hQ hF hcond s (X s)
  rw [← hsq s, Real.sqrt_sq (apply_nonneg _ _)] at hpair
  change p (X s) * d ≤ -c * p (X s) ^ 2 +
    heterogeneity Q F s ((Fintype.card ι : ℝ)⁻¹ • ∑ j, node (X s) j) * p (X s)
  norm_num at heq
  nlinarith

/-- Dini inequality for the disagreement of a diffusively-coupled network: if `n ≥ 2`, `Q` is
invertible, the node fields are continuous and the node Jacobians satisfy
`μ_{2,Q}(Jᵢ(t, x)) ≤ λ₂(L) - c`, then every trajectory of the network on `[0, T]` satisfies
`D⁺ ‖x(t)‖ ≤ -c ‖x(t)‖ + h(t, x̄(t))` for `0 ≤ t < T`, in the weighted disagreement seminorm
`‖(Πₙ ⊗ Q) x‖₂`, with `x̄ = (1/n) Σⱼ xⱼ` the average of the nodes and `h` the heterogeneity.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (11.55). -/
@[blueprint "ctds:eq:diffusive-inequality"
  (title := "Diffusively-coupled systems: the disagreement inequality")
  (statement := /-- Let $n \ge 2$, $d \ge 1$, $a \in \mathbb{R}^{n \times n}$ with Laplacian $L$
    (\cref{ctds:sec:Laplacian-matrices:digraph-laplacian}), $Q \in \mathbb{R}^{d \times d}$
    invertible, and continuous node fields $F_i$ with Jacobians $J_i$ such that
    $\mu_{2,Q}(J_i(t, x)) \le \lambda_2(L) - c$ for all $i, t, x$
    (\cref{def:laplacian-algebraicConnectivity}).  Then every trajectory $x$ of the network
    $\dot x_i = F_i(t, x_i) - \sum_j a_{ij} (x_i - x_j)$ on $[0, T]$ satisfies, for
    $0 \le t < T$,
    \[ D^{+} \|(\Pi_n \otimes Q) x(t)\|_2 \le -c\, \|(\Pi_n \otimes Q) x(t)\|_2
      + h\bigl(t, \bar x(t)\bigr), \]
    where $\bar x = \frac1n \sum_j x_j$ and $h$ is the heterogeneity
    (\cref{ctds:eq:heterogeneity}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), equation~(11.55). -/)
  (proof := /-- The node fields are continuous, so the trajectory is locally Lipschitz and so is
    $m(t) = \|(\Pi_n \otimes Q) x(t)\|_2$.  At almost every $t$, $m$ is differentiable and
    $m \dot m = \delta^\top \dot \delta \le -c\, m^2 + h(t, \bar x)\, m$
    (\cref{lem:semicontraction-diffusiveField-pairing-le}), with $\delta = (\Pi_n \otimes Q) x$.
    The function $t \mapsto h(t, \bar x(t))$ is continuous and nonnegative, and the
    quadratic-to-linear Promotion Lemma (\cref{ctds:lemma:promotion:ii}) gives the Dini
    inequality at every $t \in [0, T)$. -/)]
theorem diffusive_diniDerivRight_le
    [Nonempty κ]
    {a : Matrix ι ι ℝ} {Q : Matrix κ κ ℝ}
    {F : ι → ℝ → (κ → ℝ) → κ → ℝ} {J : ι → ℝ → (κ → ℝ) → Matrix κ κ ℝ} {c : ℝ}
    (hn : 1 < Fintype.card ι)
    (hQ : IsUnit Q)
    (hF : ∀ i t x, HasJacobianAt (F i t) (J i t x) x)
    (hFc : ∀ i, Continuous (Function.uncurry (F i)))
    (hcond : ∀ i t x, ((lpNorm ℝ 2).weighted hQ).logNorm (J i t x) ≤
      algebraicConnectivity (laplacianOf a) - c)
    {X : ℝ → ι × κ → ℝ} {T : ℝ}
    (hX : (ode (diffusiveField a F)).IsTrajectoryOn (fun _ ↦ ()) X (Icc 0 T)) :
    ∀ t ∈ Ico 0 T, D⁺ (fun τ ↦ wDisagreement Q (X τ)) t ≤
      ((-c * wDisagreement Q (X t) +
        heterogeneity Q F t ((Fintype.card ι : ℝ)⁻¹ • ∑ j, node (X t) j) : ℝ) : EReal) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2.le
  set p := wDisagreement (ι := ι) Q
  set xbar : ℝ → κ → ℝ := fun τ ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ j, node (X τ) j
  -- continuity of the field and of the heterogeneity along the trajectory
  have hXc : ContinuousOn X (Icc 0 T) := hX.continuousOn ordConnected_Icc
  have hnode : ∀ j, ContinuousOn (fun τ ↦ node (X τ) j) (Icc 0 T) := fun j =>
    continuousOn_pi.2 fun b => (continuous_apply (j, b)).comp_continuousOn hXc
  have hFX : ∀ i {g : ℝ → κ → ℝ}, ContinuousOn g (Icc 0 T) →
      ContinuousOn (fun τ ↦ F i τ (g τ)) (Icc 0 T) := fun i _ hg =>
    (hFc i).comp_continuousOn (continuousOn_id.prodMk hg)
  have hfield : ContinuousOn (fun τ ↦ diffusiveField a F τ (X τ)) (Icc 0 T) := by
    refine continuousOn_pi.2 fun q => ?_
    exact ((continuous_apply q.2).comp_continuousOn (hFX q.1 (hnode q.1))).sub
      (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul
        (((continuous_apply q).comp_continuousOn hXc).sub
          ((continuous_apply (j, q.2)).comp_continuousOn hXc)))
  have hxbar : ContinuousOn xbar (Icc 0 T) :=
    (continuousOn_finsetSum _ fun j _ => hnode j).fun_const_smul _
  have hb : ContinuousOn (fun τ ↦ heterogeneity Q F τ (xbar τ)) (Icc 0 T) := by
    refine Real.continuous_sqrt.comp_continuousOn (continuousOn_finsetSum _ fun i _ => ?_)
    refine ((seminorm_continuous (lpNorm ℝ 2 : VectorNorm ℝ (κ → ℝ)).toSeminorm).comp_continuousOn
      (Q.toCLM.continuous.comp_continuousOn ((hFX i hxbar).sub
        ((continuousOn_finsetSum _ fun j _ => hFX j hxbar).fun_const_smul _)))).pow 2
  -- `t ↦ ‖x(t)‖` is locally Lipschitz, the trajectory and the seminorm being so
  obtain ⟨C, hC0, hC⟩ := seminorm_le_mul_norm p
  have hLip : LipschitzWith ⟨C, hC0⟩ p := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, dist_eq_norm]
    exact (abs_sub_map_le_sub p x y).trans (hC _)
  have hXL := hX.locallyLipschitzOn ordConnected_Icc hfield
  have hmL : LocallyLipschitzOn (Ico 0 T) fun τ ↦ p (X τ) := fun τ hτ => by
    obtain ⟨K, U, hU, hK⟩ := (hXL.mono Ico_subset_Icc_self) hτ
    exact ⟨⟨C, hC0⟩ * K, U, hU, hLip.comp_lipschitzOnWith hK⟩
  have hv : AbsolutelyContinuousOnInterval (fun s ↦ p (X s)) 0 T :=
    hLip.comp_absolutelyContinuousOnInterval
      (hX.absolutelyContinuousOnInterval (by rw [uIcc_of_le hT]))
  refine LocallyLipschitzOn.diniDerivRight_le_of_ae_mul_diniDerivRight_le (a := fun _ ↦ -c)
    (b := fun τ ↦ heterogeneity Q F τ (xbar τ)) hmL (fun _ _ => apply_nonneg _ _)
    continuousOn_const (hb.mono Ico_subset_Icc_self) (fun _ _ => Real.sqrt_nonneg _) ?_ t ht
  filter_upwards [ae_wDisagreement_mul_le hQ hF hcond hX, hv.ae_differentiableAt,
    MeasureTheory.Measure.ae_ne MeasureTheory.volume 0] with s hs hvs hs0 hsI
  have hsI' : s ∈ Ioo 0 T := ⟨lt_of_le_of_ne hsI.1 (Ne.symm hs0), hsI.2⟩
  have hd := (hvs (Icc_subset_uIcc (Ioo_subset_Icc_self hsI'))).hasDerivAt
  rw [diniDerivRight_of_hasDerivWithinAt hd.hasDerivWithinAt, ← EReal.coe_mul,
    EReal.coe_le_coe_iff]
  exact hs hsI' _ hd

/-- Practical synchronization of a diffusively-coupled network: if `n ≥ 2`, `Q` is invertible,
`c > 0`, the node Jacobians satisfy `μ_{2,Q}(Jᵢ(t, x)) ≤ λ₂(L) - c` and the heterogeneity
satisfies `h(t, u) ≤ h_max`, then every trajectory of the network on `[0, T]` satisfies
`‖x(t)‖ ≤ e^{-ct} ‖x(0)‖ + (1 - e^{-ct}) h_max / c` in the weighted disagreement seminorm
`‖(Πₙ ⊗ Q) x‖₂`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 11.24(ii). -/
@[blueprint "ctds:thm:diffusive:synchronization"
  (title := "Diffusively-coupled systems: practical synchronization")
  (statement := /-- Let $n \ge 2$, $d \ge 1$, $a \in \mathbb{R}^{n \times n}$ with Laplacian $L$
    (\cref{ctds:sec:Laplacian-matrices:digraph-laplacian}), $Q \in \mathbb{R}^{d \times d}$
    invertible, $c > 0$, and node fields $F_i$ with Jacobians $J_i$ such that
    $\mu_{2,Q}(J_i(t, x)) \le \lambda_2(L) - c$ for all $i, t, x$
    (\cref{def:laplacian-algebraicConnectivity}).  If the heterogeneity satisfies
    $h(t, u) \le h_{\max}$ for all $t, u$, then every trajectory $x$ of the network
    $\dot x_i = F_i(t, x_i) - \sum_j a_{ij} (x_i - x_j)$ on $[0, T]$ satisfies, for
    $t \in [0, T]$,
    \[ \|(\Pi_n \otimes Q) x(t)\|_2 \le e^{-ct} \|(\Pi_n \otimes Q) x(0)\|_2
      + \frac{1 - e^{-ct}}{c}\, h_{\max}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Theorem~11.24(ii). -/)
  (proof := /-- With $\delta_i = Q(x_i - \bar x)$, the log-norm bound, the Cauchy--Schwarz
    inequality and $\delta^\top (L \otimes I_d) \delta \ge \lambda_2(L) \|\delta\|_2^2$ give
    $\delta^\top \dot\delta \le -c \|\delta\|_2^2 + h_{\max} \|\delta\|_2$
    (\cref{lem:semicontraction-diffusiveField-pairing-le} and $h \le h_{\max}$).  Hence the
    absolutely continuous function $t \mapsto \|\delta(t)\|_2$ satisfies
    $\frac{d}{dt}\|\delta\|_2 \le -c \|\delta\|_2 + h_{\max}$ almost everywhere, and
    Gr\"onwall's inequality gives the bound. -/)]
theorem diffusive_practicalSync
    [Nonempty κ]
    {a : Matrix ι ι ℝ} {Q : Matrix κ κ ℝ}
    {F : ι → ℝ → (κ → ℝ) → κ → ℝ} {J : ι → ℝ → (κ → ℝ) → Matrix κ κ ℝ} {c hmax : ℝ}
    (hn : 1 < Fintype.card ι)
    (hQ : IsUnit Q)
    (hc : 0 < c)
    (hF : ∀ i t x, HasJacobianAt (F i t) (J i t x) x)
    (hcond : ∀ i t x, ((lpNorm ℝ 2).weighted hQ).logNorm (J i t x) ≤
      algebraicConnectivity (laplacianOf a) - c)
    (hh : ∀ t u, heterogeneity Q F t u ≤ hmax)
    {X : ℝ → ι × κ → ℝ} {T : ℝ}
    (hX : (ode (diffusiveField a F)).IsTrajectoryOn (fun _ ↦ ()) X (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, wDisagreement Q (X t) ≤
      Real.exp (-c * t) * wDisagreement Q (X 0) + (1 - Real.exp (-c * t)) / c * hmax := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  set p := wDisagreement (ι := ι) Q
  have hmax0 : 0 ≤ hmax := (Real.sqrt_nonneg _).trans (hh 0 0)
  -- `t ↦ ‖x(t)‖` is absolutely continuous, the seminorm being Lipschitz
  obtain ⟨C, hC0, hC⟩ := seminorm_le_mul_norm p
  have hLip : LipschitzWith ⟨C, hC0⟩ p := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, dist_eq_norm]
    exact (abs_sub_map_le_sub p x y).trans (hC _)
  have hXac : AbsolutelyContinuousOnInterval X 0 T :=
    hX.absolutelyContinuousOnInterval (by rw [uIcc_of_le hT])
  have hv : AbsolutelyContinuousOnInterval (fun s ↦ p (X s)) 0 T :=
    hLip.comp_absolutelyContinuousOnInterval hXac
  -- almost everywhere, `D‖x‖ ≤ -c ‖x‖ + h_max`
  have hderiv : ∀ᵐ s, s ∈ Ioo 0 T → deriv (fun s ↦ p (X s)) s ≤ -c * p (X s) + hmax := by
    filter_upwards [ae_wDisagreement_mul_le hQ hF hcond hX, hv.ae_differentiableAt]
      with s hs' hvs hs
    have hd := (hvs (Icc_subset_uIcc (Ioo_subset_Icc_self hs))).hasDerivAt
    have hpair : p (X s) * deriv (fun s ↦ p (X s)) s ≤ -c * p (X s) ^ 2 +
        heterogeneity Q F s ((Fintype.card ι : ℝ)⁻¹ • ∑ j, node (X s) j) * p (X s) :=
      hs' hs _ hd
    have hhet := hh s ((Fintype.card ι : ℝ)⁻¹ • ∑ j, node (X s) j)
    rcases (apply_nonneg p (X s)).eq_or_lt with h0 | hpos
    · have hmin : IsLocalMin (fun r ↦ p (X r)) s :=
        Filter.Eventually.of_forall fun r => by
          change p (X s) ≤ p (X r)
          rw [← h0]
          exact apply_nonneg _ _
      rw [hmin.hasDerivAt_eq_zero hd, ← h0]
      linarith
    · refine le_of_mul_le_mul_left ?_ hpos
      nlinarith
  have key := hv.le_gronwallBound_of_deriv_le hderiv t ht
  rw [gronwallBound_of_K_ne_0 (neg_ne_zero.2 hc.ne'), sub_zero] at key
  have e : hmax / -c * (Real.exp (-c * t) - 1) = (1 - Real.exp (-c * t)) / c * hmax := by
    field_simp
    ring
  change p (X t) ≤ Real.exp (-c * t) * p (X 0) + (1 - Real.exp (-c * t)) / c * hmax
  linarith

/-- The network vector field has the Jacobian `blkdiag(J₁, …, Jₙ) - L ⊗ I_d`. -/
@[blueprint "lem:semicontraction-hasJacobianAt-diffusiveField"
  (title := "Jacobian of the network vector field")
  (latexEnv := "lemma")
  (statement := /-- If each node field $F_i(t, \cdot)$ has the Jacobian $J_i(t, x)$ at every $x$,
    then the network vector field $\dot x_i = F_i(t, x_i) - \sum_j a_{ij} (x_i - x_j)$ has the
    Jacobian
    $\operatorname{blkdiag}\bigl(J_1(t, x_1), \dots, J_n(t, x_n)\bigr) - L \otimes I_d$ at $x$,
    with $L$ the Laplacian of the weights
    (\cref{ctds:sec:Laplacian-matrices:digraph-laplacian}). -/)
  (proof := /-- Write the field as $F(t, x) - (L \otimes I_d) x$
    (\cref{lem:semicontraction-diffusiveField-eq}) and differentiate the stacked node fields
    node by node. -/)]
theorem hasJacobianAt_diffusiveField {a : Matrix ι ι ℝ} {F : ι → ℝ → (κ → ℝ) → κ → ℝ}
    {J : ι → ℝ → (κ → ℝ) → Matrix κ κ ℝ} (hF : ∀ i t x, HasJacobianAt (F i t) (J i t x) x)
    (t : ℝ) (X : ι × κ → ℝ) :
    HasJacobianAt (diffusiveField a F t) (diffusiveJac a J t X) X := by
  set Lk := kroneckerMap (· * ·) (laplacianOf a) (1 : Matrix κ κ ℝ)
  set Jb : Matrix (ι × κ) (ι × κ) ℝ :=
    Matrix.of fun q r ↦ if q.1 = r.1 then J q.1 t (node X q.1) q.2 r.2 else 0
  have hG : HasFDerivAt (fun Y : ι × κ → ℝ ↦ fun q : ι × κ ↦ F q.1 t (node Y q.1) q.2)
      Jb.toCLM X := by
    refine hasFDerivAt_pi'' fun q => ?_
    set nd : (ι × κ → ℝ) →L[ℝ] (κ → ℝ) :=
      ContinuousLinearMap.pi fun b ↦ ContinuousLinearMap.proj (q.1, b)
    have h1 : HasFDerivAt (fun Y : ι × κ → ℝ ↦ node Y q.1) nd X := nd.hasFDerivAt
    have h2 := (hasFDerivAt_apply q.2 (F q.1 t (node X q.1))).comp X
      ((hF q.1 t (node X q.1)).comp X h1)
    refine h2.congr_fderiv ?_
    ext v
    simp [Jb, nd, mulVec, dotProduct, Fintype.sum_prod_type]
  have hfun : diffusiveField a F t = fun Y ↦ (fun q ↦ F q.1 t (node Y q.1) q.2) - Lk *ᵥ Y :=
    funext (diffusiveField_eq a F t)
  rw [hfun]
  refine (hG.sub Lk.toCLM.hasFDerivAt).congr_fderiv ?_
  ext v
  simp [diffusiveJac, Jb, Lk, sub_mulVec]

omit [Fintype κ] in
/-- The network Jacobian is jointly continuous when every node Jacobian is. -/
@[blueprint "lem:semicontraction-continuous-diffusiveJac"
  (title := "Continuity of the network Jacobian")
  (latexEnv := "lemma")
  (statement := /-- If each node Jacobian $(t, x) \mapsto J_i(t, x)$ is continuous, then so is
    $(t, x) \mapsto \operatorname{blkdiag}\bigl(J_1(t, x_1), \dots, J_n(t, x_n)\bigr)
    - L \otimes I_d$. -/)
  (proof := /-- Each entry is either $0$, a constant, or an entry of some $J_i$ composed with
    the continuous map $(t, x) \mapsto (t, x_i)$. -/)]
theorem continuous_diffusiveJac {a : Matrix ι ι ℝ} {J : ι → ℝ → (κ → ℝ) → Matrix κ κ ℝ}
    (hJ : ∀ i, Continuous (fun z : ℝ × (κ → ℝ) ↦ J i z.1 z.2)) :
    Continuous (fun z : ℝ × (ι × κ → ℝ) ↦ diffusiveJac a J z.1 z.2) := by
  unfold diffusiveJac
  refine Continuous.sub ?_ continuous_const
  refine continuous_pi fun q => continuous_pi fun r => ?_
  change Continuous fun z : ℝ × (ι × κ → ℝ) ↦
    if q.1 = r.1 then J q.1 z.1 (node z.2 q.1) q.2 r.2 else 0
  split_ifs
  · have hnode : Continuous fun z : ℝ × (ι × κ → ℝ) ↦ node z.2 q.1 :=
      continuous_pi fun b => (continuous_apply (q.1, b)).comp continuous_snd
    exact (continuous_apply r.2).comp ((continuous_apply q.2).comp
      ((hJ q.1).comp (continuous_fst.prodMk hnode)))
  · exact continuous_const

/-- The kernel of the weighted disagreement seminorm is the consensus space: all node blocks
equal. -/
@[blueprint "lem:semicontraction-mem-kernel-wDisagreement-iff"
  (title := "Kernel of the weighted disagreement seminorm")
  (latexEnv := "lemma")
  (statement := /-- If $Q \in \mathbb{R}^{d \times d}$ is invertible, then
    $\|(\Pi_n \otimes Q) y\|_2 = 0$ if and only if $y_1 = \dots = y_n$: the kernel of the
    weighted disagreement seminorm is the consensus space
    $\mathcal{K}_d = \operatorname{span}\{\mathbb{1}_n \otimes u : u \in \mathbb{R}^d\}$. -/)
  (proof := /-- Node $i$ of $(\Pi_n \otimes Q) y$ is $Q (y_i - \bar y)$, which vanishes for
    every $i$ if and only if every $y_i$ equals the average $\bar y$. -/)]
theorem mem_kernel_wDisagreement_iff [Nonempty ι] {Q : Matrix κ κ ℝ} (hQ : IsUnit Q)
    {y : ι × κ → ℝ} :
    y ∈ kernel (wDisagreement (ι := ι) Q) ↔ ∀ i j, node y i = node y j := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [mem_kernel_iff]
  constructor
  · intro h0 i j
    have hsq := wDisagreement_sq (ι := ι) Q y
    rw [h0, sq, mul_zero, eq_comm, dotProduct_self_eq_zero] at hsq
    have hi : ∀ i, node y i = (Fintype.card ι : ℝ)⁻¹ • ∑ j, node y j := fun i => by
      have h0i : Q *ᵥ (node y i - (Fintype.card ι : ℝ)⁻¹ • ∑ j, node y j) = Q *ᵥ 0 := by
        rw [← node_kronecker_consensusProj_mulVec, hsq, mulVec_zero]
        rfl
      exact sub_eq_zero.1 (mulVec_injective_iff_isUnit.2 hQ h0i)
    rw [hi i, hi j]
  · intro h
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hS : ∑ j, node y j = (Fintype.card ι : ℝ) • node y i₀ := by
      rw [Finset.sum_congr rfl fun j _ => h j i₀, Finset.sum_const, Finset.card_univ,
        Nat.cast_smul_eq_nsmul]
    rw [wDisagreement_apply]
    convert map_zero (lpNorm ℝ 2 : VectorNorm ℝ (ι × κ → ℝ))
    funext ⟨i, a⟩
    rw [kronecker_consensusProj_mulVec_apply, hS, h i i₀, mulVec_smul, Pi.smul_apply,
      smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn, one_mul, sub_self, Pi.zero_apply]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- Identical diffusively-coupled systems: if `F₁ = ⋯ = Fₙ = F₀`, the network field maps
consensus states, with all node blocks equal, to consensus states.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 11.24(iii). -/
@[blueprint "ctds:thm:diffusive:kernel:invariant"
  (title := "Diffusively-coupled systems: invariance of the consensus space")
  (statement := /-- Let $a \in \mathbb{R}^{n \times n}$ and let the node fields be identical,
    $F_1 = \dots = F_n = F_0$. Then the network field
    $\dot x_i = F_0(t, x_i) - \sum_j a_{ij} (x_i - x_j)$ maps the consensus space
    $\mathcal{K}_d$ into itself: if $x_1 = \dots = x_n$, then all node blocks of the field at
    $x$ are equal.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Theorem~11.24(iii). -/)
  (proof := /-- On $\mathcal{K}_d$ every difference $x_i - x_j$ vanishes, so the coupling vanishes
    and node $i$ of the field is $F_0(t, x_i)$, the same for every $i$. -/)]
theorem diffusive_identical_invariant
    (a : Matrix ι ι ℝ) (F₀ : ℝ → (κ → ℝ) → κ → ℝ) (t : ℝ)
    {X : ι × κ → ℝ}
    (hX : ∀ i j, node X i = node X j)
    (i j : ι) :
    node (diffusiveField a (fun _ ↦ F₀) t X) i = node (diffusiveField a (fun _ ↦ F₀) t X) j := by
  have hnode : ∀ i, node (diffusiveField a (fun _ ↦ F₀) t X) i = F₀ t (node X i) := by
    intro i
    funext b
    have hzero : ∀ k, X (i, b) - X (k, b) = 0 := fun k => sub_eq_zero.2 (congrFun (hX i k) b)
    simp [node, diffusiveField, hzero]
  rw [hnode, hnode, hX i j]

/-- Identical diffusively-coupled systems: if `F₁ = ⋯ = Fₙ = F₀`, `n ≥ 2`, `Q` is invertible and
`μ_{2,Q}(J₀(t, x)) ≤ λ₂(L) - c`, then every trajectory of the network on `[0, T]` satisfies
`‖x(t)‖ ≤ e^{-ct} ‖x(0)‖` in the weighted disagreement seminorm `‖(Πₙ ⊗ Q) x‖₂`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 11.24(iii). -/
@[blueprint "ctds:thm:diffusive:kernel:bound"
  (title := "Diffusively-coupled systems: synchronization of identical systems")
  (statement := /-- Let $n \ge 2$, $d \ge 1$, $a \in \mathbb{R}^{n \times n}$ with Laplacian $L$
    (\cref{ctds:sec:Laplacian-matrices:digraph-laplacian}), $Q \in \mathbb{R}^{d \times d}$
    invertible, $c \in \mathbb{R}$, and identical node fields $F_1 = \dots = F_n = F_0$ with
    Jacobian $J_0$
    such that $\mu_{2,Q}(J_0(t, x)) \le \lambda_2(L) - c$ for all $t, x$
    (\cref{def:laplacian-algebraicConnectivity}).  Then every trajectory $x$ of the network
    $\dot x_i = F_0(t, x_i) - \sum_j a_{ij} (x_i - x_j)$ on $[0, T]$ satisfies, for
    $t \in [0, T]$,
    \[ \|(\Pi_n \otimes Q) x(t)\|_2 \le e^{-ct} \|(\Pi_n \otimes Q) x(0)\|_2. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Theorem~11.24(iii). -/)
  (proof := /-- The consensus space $\mathcal{K}_d$ is invariant
    (\cref{ctds:thm:diffusive:kernel:invariant}) and it is the kernel of the seminorm
    (\cref{lem:semicontraction-mem-kernel-wDisagreement-iff}).  The network is
    semicontracting (\cref{ctds:thm:diffusive:semicontracting}), and the partial contraction
    theorem (\cref{ctds:thm:partialcontraction}) gives the bound. -/)]
theorem diffusive_identical_bound
    [Nonempty κ]
    {a : Matrix ι ι ℝ} {Q : Matrix κ κ ℝ}
    {F₀ : ℝ → (κ → ℝ) → κ → ℝ} {J₀ : ℝ → (κ → ℝ) → Matrix κ κ ℝ} {c : ℝ}
    (hn : 1 < Fintype.card ι)
    (hQ : IsUnit Q)
    (hF : ∀ t x, HasJacobianAt (F₀ t) (J₀ t x) x)
    (hcond : ∀ t x, ((lpNorm ℝ 2).weighted hQ).logNorm (J₀ t x) ≤
      algebraicConnectivity (laplacianOf a) - c)
    {X : ℝ → ι × κ → ℝ} {T : ℝ}
    (hX : (ode (diffusiveField a fun _ ↦ F₀)).IsTrajectoryOn (fun _ ↦ ()) X (Icc 0 T))
    {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    wDisagreement Q (X t) ≤ Real.exp (-c * t) * wDisagreement Q (X 0) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have haff : ∀ t, ∀ w ∈ kernel (wDisagreement (ι := ι) Q),
      (ode (diffusiveField a fun _ ↦ F₀)).vectorField (fun _ ↦ ()) t (0 + w) ∈
        kernel (wDisagreement (ι := ι) Q) := by
    intro t w hw
    change diffusiveField a (fun _ ↦ F₀) t (0 + w) ∈ kernel (wDisagreement (ι := ι) Q)
    rw [zero_add]
    rw [mem_kernel_wDisagreement_iff hQ] at hw ⊢
    exact diffusive_identical_invariant a F₀ t hw
  have h := partialContraction (s := ode (diffusiveField a fun _ ↦ F₀)) (u := fun _ ↦ ())
    (wDisagreement_ne_zero hQ hn)
    (fun t x ↦ hasJacobianAt_diffusiveField (a := a) (fun _ ↦ hF) t x)
    (diffusive_semicontracting hn hQ fun _ ↦ hcond) (Submodule.zero_mem _) haff hX t ht
  simpa using h

/-- If the node Jacobians satisfy `μ_{2,Q}(Jᵢ(t, x)) ≤ β`, then at every time the network vector
field is one-sided Lipschitz with constant at most `β + Σᵢⱼ |ℓᵢⱼ|` in the norm
`‖(I_n ⊗ Q) ·‖₂`, with `L = (ℓᵢⱼ)` the Laplacian of the weights. -/
@[blueprint "lem:semicontraction-oneSidedLipschitz-diffusiveField-le"
  (title := "One-sided Lipschitz bound of the network vector field")
  (latexEnv := "lemma")
  (statement := /-- Let $a \in \mathbb{R}^{n \times n}$ with Laplacian $L = (\ell_{ij})$
    (\cref{ctds:sec:Laplacian-matrices:digraph-laplacian}), $Q \in \mathbb{R}^{d \times d}$
    invertible, and node fields $F_i$ with Jacobians $J_i$ such that
    $\mu_{2,Q}(J_i(t, x)) \le \beta$ for all $i, t, x$.  Then, at every time $t$, the network
    vector field $f(t, x)$ with nodes $F_i(t, x_i) - \sum_j a_{ij} (x_i - x_j)$ satisfies
    $\operatorname{osL}(f(t, \cdot)) \le \beta + \sum_{i, j} |\ell_{ij}|$ in the norm
    $\|(I_n \otimes Q) \cdot\|_2$ (\cref{def:vectorNorm-oneSidedLipschitz}). -/)
  (proof := /-- In the weighted Euclidean form
    (\cref{thm:vectorNorm-weighted-lpNorm-two-eq-weightedEuclidean},
    \cref{thm:oneSidedLipschitz-weightedEuclidean-le-iff}), with $w_i = Q (x_i - y_i)$, the
    claim is $\sum_i w_i^\top Q (f_i(t, x) - f_i(t, y)) \le
    (\beta + \sum_{i, j} |\ell_{ij}|) \|w\|_2^2$.  Node $i$ of $f(t, x) - f(t, y)$ is
    $F_i(t, x_i) - F_i(t, y_i) - \sum_j \ell_{ij} (x_j - y_j)$
    (\cref{lem:semicontraction-node-diffusiveField}).  The node terms contribute at most
    $\beta \|w\|_2^2$ (\cref{lem:vectorNorm-dotProduct-sub-le-of-logNorm-weighted-le}).
    Each coupling term $\ell_{ij} w_i^\top w_j$ is at most $|\ell_{ij}| \|w\|_2^2$ in absolute
    value, since $2 |w_i^\top w_j| \le \|w_i\|_2^2 + \|w_j\|_2^2$. -/)]
theorem oneSidedLipschitz_diffusiveField_le {a : Matrix ι ι ℝ} {Q : Matrix κ κ ℝ}
    {F : ι → ℝ → (κ → ℝ) → κ → ℝ} {J : ι → ℝ → (κ → ℝ) → Matrix κ κ ℝ} {β : ℝ}
    (hQ : IsUnit Q)
    (hF : ∀ i t x, HasJacobianAt (F i t) (J i t x) x)
    (hβ : ∀ i t x, ((lpNorm ℝ 2).weighted hQ).logNorm (J i t x) ≤ β)
    (t : ℝ) :
    ((lpNorm ℝ 2).weighted (Matrix.IsUnit.kronecker (isUnit_one (M := Matrix ι ι ℝ)) hQ)
      ).oneSidedLipschitz univ (diffusiveField a F t) ≤
      ((β + ∑ i, ∑ j, |laplacianOf a i j| : ℝ) : EReal) := by
  rw [weighted_lpNorm_two_eq_weightedEuclidean, oneSidedLipschitz_weightedEuclidean_le_iff]
  intro X _ Y _
  rw [conjTranspose_eq_transpose_of_trivial, ← mulVec_mulVec, dotProduct_mulVec (_ - _),
    dotProduct_mulVec (X - Y), vecMul_transpose, vecMul_transpose]
  set R := kroneckerMap (· * ·) (1 : Matrix ι ι ℝ) Q
  -- node `i` of `R v` is `Q vᵢ`
  have hR : ∀ v : ι × κ → ℝ, ∀ i, node (R *ᵥ v) i = Q *ᵥ node v i := fun v i => by
    funext b
    rw [node_apply, kronecker_one_left_mulVec_apply]
    rfl
  set w : ι → κ → ℝ := fun i ↦ Q *ᵥ (node X i - node Y i) with hw
  set S := ∑ k, w k ⬝ᵥ w k
  have hS : ∀ k, 0 ≤ w k ⬝ᵥ w k := fun k => by
    simpa [dotProduct, sq] using
      Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) => sq_nonneg (w k b)
  have hSk : ∀ k, w k ⬝ᵥ w k ≤ S := fun k =>
    Finset.single_le_sum (fun k _ => hS k) (Finset.mem_univ k)
  -- each coupling product is at most `S` in absolute value
  have hww : ∀ i j, |w i ⬝ᵥ w j| ≤ S := fun i j => by
    have h1 : 0 ≤ (w i + w j) ⬝ᵥ (w i + w j) := by
      simpa [dotProduct, sq] using Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) =>
        sq_nonneg (w i b + w j b)
    have h2 : 0 ≤ (w i - w j) ⬝ᵥ (w i - w j) := by
      simpa [dotProduct, sq] using Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) =>
        sq_nonneg (w i b - w j b)
    simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
      dotProduct_comm (w j) (w i)] at h1 h2
    rw [abs_le]
    constructor <;> linarith [hSk i, hSk j]
  have hnode : ∀ i, node (R *ᵥ (diffusiveField a F t X - diffusiveField a F t Y)) i =
      Q *ᵥ (F i t (node X i) - F i t (node Y i)) - ∑ j, laplacianOf a i j • w j := fun i => by
    rw [hR, show node (diffusiveField a F t X - diffusiveField a F t Y) i =
      node (diffusiveField a F t X) i - node (diffusiveField a F t Y) i from rfl,
      node_diffusiveField, node_diffusiveField]
    simp only [hw, mulVec_sub, mulVec_sum, mulVec_smul, smul_sub, Finset.sum_sub_distrib]
    abel
  -- the node terms are at most `β ‖wᵢ‖²`, the coupling terms at most `Σⱼ |ℓᵢⱼ| S`
  have hA : ∀ i, (Q *ᵥ (F i t (node X i) - F i t (node Y i))) ⬝ᵥ w i ≤ β * (w i ⬝ᵥ w i) :=
    fun i => by
      rcases isEmpty_or_nonempty κ with _ | _
      · simp [dotProduct]
      rw [dotProduct_comm]
      exact dotProduct_sub_le_of_logNorm_weighted_le hQ (hF i t) (hβ i t) _ _
  have hB : ∀ i, -((∑ j, laplacianOf a i j • w j) ⬝ᵥ w i) ≤ ∑ j, |laplacianOf a i j| * S :=
    fun i => by
      rw [sum_dotProduct, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [smul_dotProduct, smul_eq_mul, dotProduct_comm]
      exact (neg_le_abs _).trans ((abs_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left (hww i j) (abs_nonneg _)))
  rw [dotProduct_eq_sum_node, dotProduct_eq_sum_node (R *ᵥ (X - Y))]
  have hXY : ∀ i, node (R *ᵥ (X - Y)) i = w i := fun i => by rw [hR]; rfl
  simp only [hnode, hXY, sub_dotProduct]
  calc ∑ i, ((Q *ᵥ (F i t (node X i) - F i t (node Y i))) ⬝ᵥ w i -
        (∑ j, laplacianOf a i j • w j) ⬝ᵥ w i)
      ≤ ∑ i, (β * (w i ⬝ᵥ w i) + ∑ j, |laplacianOf a i j| * S) :=
        Finset.sum_le_sum fun i _ => by linarith [hA i, hB i]
    _ = (β + ∑ i, ∑ j, |laplacianOf a i j|) * S := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_mul, Finset.sum_mul]
        simp only [Finset.sum_mul]
        rfl

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- If each node field `(t, x) ↦ Fᵢ(t, x)` is continuous, so is the network vector field
`(t, x) ↦ f(t, x)`. -/
@[blueprint "lem:semicontraction-continuous-diffusiveField"
  (title := "Continuity of the network vector field")
  (latexEnv := "lemma")
  (statement := /-- If each node field $(t, x) \mapsto F_i(t, x)$ is continuous on
    $\mathbb{R} \times \mathbb{R}^d$, then the network vector field $(t, x) \mapsto f(t, x)$ with
    nodes $F_i(t, x_i) - \sum_j a_{ij} (x_i - x_j)$ is continuous on
    $\mathbb{R} \times \mathbb{R}^{n d}$. -/)
  (proof := /-- Each entry is a continuous node field evaluated at a coordinate projection, minus
    a finite sum of continuous terms. -/)]
theorem continuous_diffusiveField {a : Matrix ι ι ℝ} {F : ι → ℝ → (κ → ℝ) → κ → ℝ}
    (hFc : ∀ i, Continuous (Function.uncurry (F i))) :
    Continuous (Function.uncurry (diffusiveField a F)) := by
  have hnode : ∀ i, Continuous fun p : ℝ × (ι × κ → ℝ) ↦ node p.2 i := fun i =>
    continuous_pi fun b => (continuous_apply (i, b)).comp continuous_snd
  refine continuous_pi fun q => ?_
  exact ((continuous_apply q.2).comp ((hFc q.1).comp (continuous_fst.prodMk (hnode q.1)))).sub
    (continuous_finsetSum _ fun j _ => continuous_const.mul
      (((continuous_apply q).comp continuous_snd).sub
        ((continuous_apply (j, q.2)).comp continuous_snd)))

/-- Forward completeness of a diffusively-coupled network: if `Q` is invertible, the node fields
are continuous and the node Jacobians satisfy `μ_{2,Q}(Jᵢ(t, x)) ≤ λ₂(L) - c`, then for every
`t₀ ≥ 0` every trajectory of the network on `[t₀, t₁]` extends to a trajectory on `[t₀, ∞)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 11.24. -/
@[blueprint "ctds:thm:diffusive:forward-complete"
  (title := "Diffusively-coupled systems: forward completeness")
  (statement := /-- Let $a \in \mathbb{R}^{n \times n}$ with Laplacian $L$
    (\cref{ctds:sec:Laplacian-matrices:digraph-laplacian}), $Q \in \mathbb{R}^{d \times d}$
    invertible, $c \in \mathbb{R}$, and continuous node fields $F_i$ with Jacobians $J_i$ such
    that $\mu_{2,Q}(J_i(t, x)) \le \lambda_2(L) - c$ for all $i, t, x$
    (\cref{def:laplacian-algebraicConnectivity}).  Then, for every $t_0 \ge 0$, the network
    $\dot x_i = F_i(t, x_i) - \sum_j a_{ij} (x_i - x_j)$ is forward complete from
    $\mathbb{R}^{n d}$ at time $t_0$ (\cref{def:continuousSystem-isForwardCompleteOn}): every
    trajectory on $[t_0, t_1]$ extends to a trajectory on $[t_0, \infty)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Theorem~11.24. -/)
  (proof := /-- The network vector field is continuous
    (\cref{lem:semicontraction-continuous-diffusiveField}) and, at every time, one-sided
    Lipschitz with the constant $\lambda_2(L) - c + \sum_{i, j} |\ell_{ij}|$ in the norm
    $\|(I_n \otimes Q) \cdot\|_2$ (\cref{lem:semicontraction-oneSidedLipschitz-diffusiveField-le}).
    A constant bound is continuous, and
    \cref{lem:continuousSystem-isForwardCompleteOn-univ-of-vectorNorm-oneSidedLipschitz-le} gives
    forward completeness. -/)]
theorem diffusive_forwardComplete
    {a : Matrix ι ι ℝ} {Q : Matrix κ κ ℝ}
    {F : ι → ℝ → (κ → ℝ) → κ → ℝ} {J : ι → ℝ → (κ → ℝ) → Matrix κ κ ℝ} {c : ℝ}
    (hQ : IsUnit Q)
    (hF : ∀ i t x, HasJacobianAt (F i t) (J i t x) x)
    (hFc : ∀ i, Continuous (Function.uncurry (F i)))
    (hcond : ∀ i t x, ((lpNorm ℝ 2).weighted hQ).logNorm (J i t x) ≤
      algebraicConnectivity (laplacianOf a) - c)
    {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) :
    (ode (diffusiveField a F)).IsForwardCompleteOn (fun _ ↦ ()) t₀ univ :=
  -- the network field is continuous and one-sided Lipschitz in `‖(I_n ⊗ Q) ·‖₂`
  ContinuousSystem.isForwardCompleteOn_univ_of_vectorNorm_oneSidedLipschitz_le
    (s := ode (diffusiveField a F)) (continuous_diffusiveField hFc).continuousOn
    continuousOn_const (fun t _ => oneSidedLipschitz_diffusiveField_le hQ hF hcond t) ht₀

/-- Solutions of a diffusively-coupled network for all forward time: if `Q` is invertible, the
node fields are continuous and the node Jacobians satisfy `μ_{2,Q}(Jᵢ(t, x)) ≤ λ₂(L) - c`, then
from every state `X₀` at every time `t₀ ≥ 0` the network has a trajectory on `[t₀, ∞)`. -/
@[blueprint "lem:semicontraction-diffusive-exists-isTrajectoryOn-Ici"
  (title := "Diffusively-coupled systems: solutions for all forward time")
  (latexEnv := "lemma")
  (statement := /-- Let $a \in \mathbb{R}^{n \times n}$ with Laplacian $L$
    (\cref{ctds:sec:Laplacian-matrices:digraph-laplacian}), $Q \in \mathbb{R}^{d \times d}$
    invertible, $c \in \mathbb{R}$, and continuous node fields $F_i$ with Jacobians $J_i$ such
    that $\mu_{2,Q}(J_i(t, x)) \le \lambda_2(L) - c$ for all $i, t, x$
    (\cref{def:laplacian-algebraicConnectivity}).  For every $t_0 \ge 0$ and
    $x_0 \in \mathbb{R}^{n d}$ the network $\dot x_i = F_i(t, x_i) - \sum_j a_{ij} (x_i - x_j)$
    has a trajectory $x$ on $[t_0, \infty)$ (\cref{def:continuousSystem-isTrajectoryOn}) with
    $x(t_0) = x_0$. -/)
  (proof := /-- The network is forward complete from $\mathbb{R}^{n d}$ at time $t_0$
    (\cref{ctds:thm:diffusive:forward-complete}), and
    \cref{lem:continuousSystem-isForwardCompleteOn-exists-isTrajectoryOn} gives the
    trajectory. -/)]
theorem diffusive_exists_isTrajectoryOn_Ici
    {a : Matrix ι ι ℝ} {Q : Matrix κ κ ℝ}
    {F : ι → ℝ → (κ → ℝ) → κ → ℝ} {J : ι → ℝ → (κ → ℝ) → Matrix κ κ ℝ} {c : ℝ}
    (hQ : IsUnit Q)
    (hF : ∀ i t x, HasJacobianAt (F i t) (J i t x) x)
    (hFc : ∀ i, Continuous (Function.uncurry (F i)))
    (hcond : ∀ i t x, ((lpNorm ℝ 2).weighted hQ).logNorm (J i t x) ≤
      algebraicConnectivity (laplacianOf a) - c)
    {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀)
    (X₀ : ι × κ → ℝ) :
    ∃ X : ℝ → ι × κ → ℝ,
      (ode (diffusiveField a F)).IsTrajectoryOn (fun _ ↦ ()) X (Ici t₀) ∧ X t₀ = X₀ :=
  (diffusive_forwardComplete hQ hF hFc hcond ht₀).exists_isTrajectoryOn (mem_univ X₀)

/-- The disagreement inequality for all forward time: if `n ≥ 2`, `Q` is invertible, the node
fields are continuous and the node Jacobians satisfy `μ_{2,Q}(Jᵢ(t, x)) ≤ λ₂(L) - c`, then every
trajectory of the network on `[0, ∞)` satisfies `D⁺ ‖x(t)‖ ≤ -c ‖x(t)‖ + h(t, x̄(t))` for every
`t ≥ 0`, in the weighted disagreement seminorm `‖(Πₙ ⊗ Q) x‖₂`. -/
@[blueprint "lem:semicontraction-diffusive-diniDerivRight-le-Ici"
  (title := "Diffusively-coupled systems: the disagreement inequality for all forward time")
  (latexEnv := "lemma")
  (statement := /-- With the hypotheses of \cref{ctds:eq:diffusive-inequality}, every trajectory
    $x$ of the network on $[0, \infty)$ satisfies, for every $t \ge 0$,
    \[ D^{+} \|(\Pi_n \otimes Q) x(t)\|_2 \le -c\, \|(\Pi_n \otimes Q) x(t)\|_2
      + h\bigl(t, \bar x(t)\bigr). \] -/)
  (proof := /-- \Cref{ctds:eq:diffusive-inequality} for the restriction of $x$ to
    $[0, t + 1]$. -/)]
theorem diffusive_diniDerivRight_le_Ici
    [Nonempty κ]
    {a : Matrix ι ι ℝ} {Q : Matrix κ κ ℝ}
    {F : ι → ℝ → (κ → ℝ) → κ → ℝ} {J : ι → ℝ → (κ → ℝ) → Matrix κ κ ℝ} {c : ℝ}
    (hn : 1 < Fintype.card ι)
    (hQ : IsUnit Q)
    (hF : ∀ i t x, HasJacobianAt (F i t) (J i t x) x)
    (hFc : ∀ i, Continuous (Function.uncurry (F i)))
    (hcond : ∀ i t x, ((lpNorm ℝ 2).weighted hQ).logNorm (J i t x) ≤
      algebraicConnectivity (laplacianOf a) - c)
    {X : ℝ → ι × κ → ℝ}
    (hX : (ode (diffusiveField a F)).IsTrajectoryOn (fun _ ↦ ()) X (Ici 0))
    {t : ℝ}
    (ht : 0 ≤ t) :
    D⁺ (fun τ ↦ wDisagreement Q (X τ)) t ≤
      ((-c * wDisagreement Q (X t) +
        heterogeneity Q F t ((Fintype.card ι : ℝ)⁻¹ • ∑ j, node (X t) j) : ℝ) : EReal) :=
  diffusive_diniDerivRight_le hn hQ hF hFc hcond (hX.mono Icc_subset_Ici_self) t
    ⟨ht, lt_add_one t⟩

/-- Practical synchronization for all forward time: under the hypotheses of
`diffusive_practicalSync`, every trajectory of the network on `[0, ∞)` satisfies
`‖x(t)‖ ≤ e^{-ct} ‖x(0)‖ + (1 - e^{-ct}) h_max / c` for every `t ≥ 0`, in the weighted
disagreement seminorm `‖(Πₙ ⊗ Q) x‖₂`. -/
@[blueprint "lem:semicontraction-diffusive-practicalSync-Ici"
  (title := "Diffusively-coupled systems: practical synchronization for all forward time")
  (latexEnv := "lemma")
  (statement := /-- With the hypotheses of \cref{ctds:thm:diffusive:synchronization}, every
    trajectory $x$ of the network on $[0, \infty)$ satisfies, for every $t \ge 0$,
    \[ \|(\Pi_n \otimes Q) x(t)\|_2 \le e^{-ct} \|(\Pi_n \otimes Q) x(0)\|_2
      + \frac{1 - e^{-ct}}{c}\, h_{\max}. \] -/)
  (proof := /-- \Cref{ctds:thm:diffusive:synchronization} for the restriction of $x$ to
    $[0, t]$. -/)]
theorem diffusive_practicalSync_Ici
    [Nonempty κ]
    {a : Matrix ι ι ℝ} {Q : Matrix κ κ ℝ}
    {F : ι → ℝ → (κ → ℝ) → κ → ℝ} {J : ι → ℝ → (κ → ℝ) → Matrix κ κ ℝ} {c hmax : ℝ}
    (hn : 1 < Fintype.card ι)
    (hQ : IsUnit Q)
    (hc : 0 < c)
    (hF : ∀ i t x, HasJacobianAt (F i t) (J i t x) x)
    (hcond : ∀ i t x, ((lpNorm ℝ 2).weighted hQ).logNorm (J i t x) ≤
      algebraicConnectivity (laplacianOf a) - c)
    (hh : ∀ t u, heterogeneity Q F t u ≤ hmax)
    {X : ℝ → ι × κ → ℝ}
    (hX : (ode (diffusiveField a F)).IsTrajectoryOn (fun _ ↦ ()) X (Ici 0))
    {t : ℝ}
    (ht : 0 ≤ t) :
    wDisagreement Q (X t) ≤
      Real.exp (-c * t) * wDisagreement Q (X 0) + (1 - Real.exp (-c * t)) / c * hmax :=
  diffusive_practicalSync hn hQ hc hF hcond hh (hX.mono Icc_subset_Ici_self) t ⟨ht, le_rfl⟩

/-- Synchronization of identical systems for all forward time: under the hypotheses of
`diffusive_identical_bound`, every trajectory of the network on `[0, ∞)` satisfies
`‖x(t)‖ ≤ e^{-ct} ‖x(0)‖` for every `t ≥ 0`, in the weighted disagreement seminorm
`‖(Πₙ ⊗ Q) x‖₂`. -/
@[blueprint "lem:semicontraction-diffusive-identical-bound-Ici"
  (title := "Diffusively-coupled systems: identical systems for all forward time")
  (latexEnv := "lemma")
  (statement := /-- With the hypotheses of \cref{ctds:thm:diffusive:kernel:bound}, every
    trajectory $x$ of the network on $[0, \infty)$ satisfies, for every $t \ge 0$,
    \[ \|(\Pi_n \otimes Q) x(t)\|_2 \le e^{-ct} \|(\Pi_n \otimes Q) x(0)\|_2. \] -/)
  (proof := /-- \Cref{ctds:thm:diffusive:kernel:bound} for the restriction of $x$ to
    $[0, t]$. -/)]
theorem diffusive_identical_bound_Ici
    [Nonempty κ]
    {a : Matrix ι ι ℝ} {Q : Matrix κ κ ℝ}
    {F₀ : ℝ → (κ → ℝ) → κ → ℝ} {J₀ : ℝ → (κ → ℝ) → Matrix κ κ ℝ} {c : ℝ}
    (hn : 1 < Fintype.card ι)
    (hQ : IsUnit Q)
    (hF : ∀ t x, HasJacobianAt (F₀ t) (J₀ t x) x)
    (hcond : ∀ t x, ((lpNorm ℝ 2).weighted hQ).logNorm (J₀ t x) ≤
      algebraicConnectivity (laplacianOf a) - c)
    {X : ℝ → ι × κ → ℝ}
    (hX : (ode (diffusiveField a fun _ ↦ F₀)).IsTrajectoryOn (fun _ ↦ ()) X (Ici 0))
    {t : ℝ}
    (ht : 0 ≤ t) :
    wDisagreement Q (X t) ≤ Real.exp (-c * t) * wDisagreement Q (X 0) :=
  diffusive_identical_bound hn hQ hF hcond (hX.mono Icc_subset_Ici_self) ⟨ht, le_rfl⟩

/-- Uniqueness of the trajectories of a diffusively-coupled network for all forward time: if `Q`
is invertible and the node Jacobians satisfy `μ_{2,Q}(Jᵢ(t, x)) ≤ λ₂(L) - c`, two trajectories
of the network on `[t₀, ∞)`, `t₀ ≥ 0`, that agree at `t₀` agree on `[t₀, ∞)`. -/
@[blueprint "lem:semicontraction-diffusive-eqOn-Ici"
  (title := "Diffusively-coupled systems: uniqueness for all forward time")
  (latexEnv := "lemma")
  (statement := /-- Let $a \in \mathbb{R}^{n \times n}$ with Laplacian $L$
    (\cref{ctds:sec:Laplacian-matrices:digraph-laplacian}), $Q \in \mathbb{R}^{d \times d}$
    invertible, $c \in \mathbb{R}$, and node fields $F_i$ with Jacobians $J_i$ such that
    $\mu_{2,Q}(J_i(t, x)) \le \lambda_2(L) - c$ for all $i, t, x$
    (\cref{def:laplacian-algebraicConnectivity}).  If $t_0 \ge 0$ and $x, y$ are trajectories
    of the network $\dot x_i = F_i(t, x_i) - \sum_j a_{ij} (x_i - x_j)$ on $[t_0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}) with $x(t_0) = y(t_0)$, then $x = y$ on
    $[t_0, \infty)$. -/)
  (proof := /-- At every time the network vector field is one-sided Lipschitz with the constant
    $\lambda_2(L) - c + \sum_{i, j} |\ell_{ij}|$ in the norm $\|(I_n \otimes Q) \cdot\|_2$
    (\cref{lem:semicontraction-oneSidedLipschitz-diffusiveField-le}).  A constant bound is
    continuous, and
    \cref{lem:continuousSystem-isTrajectoryOn-eqOn-Ici-of-vectorNorm-oneSidedLipschitz-le} gives
    $x = y$. -/)]
theorem diffusive_eqOn_Ici
    {a : Matrix ι ι ℝ} {Q : Matrix κ κ ℝ}
    {F : ι → ℝ → (κ → ℝ) → κ → ℝ} {J : ι → ℝ → (κ → ℝ) → Matrix κ κ ℝ} {c : ℝ}
    (hQ : IsUnit Q)
    (hF : ∀ i t x, HasJacobianAt (F i t) (J i t x) x)
    (hcond : ∀ i t x, ((lpNorm ℝ 2).weighted hQ).logNorm (J i t x) ≤
      algebraicConnectivity (laplacianOf a) - c)
    {t₀ : ℝ} {X Y : ℝ → ι × κ → ℝ}
    (ht₀ : 0 ≤ t₀)
    (hX : (ode (diffusiveField a F)).IsTrajectoryOn (fun _ ↦ ()) X (Ici t₀))
    (hY : (ode (diffusiveField a F)).IsTrajectoryOn (fun _ ↦ ()) Y (Ici t₀))
    (h₀ : X t₀ = Y t₀) :
    EqOn X Y (Ici t₀) :=
  -- the network field is one-sided Lipschitz in `‖(I_n ⊗ Q) ·‖₂`, with a constant bound
  ContinuousSystem.IsTrajectoryOn.eqOn_Ici_of_vectorNorm_oneSidedLipschitz_le
    (s := ode (diffusiveField a F)) continuousOn_const
    (fun t _ => oneSidedLipschitz_diffusiveField_le hQ hF hcond t) ht₀ hX hY h₀

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- For symmetric weights the coupling cancels in the sum of the node fields. -/
@[blueprint "lem:semicontraction-sum-node-diffusiveField"
  (title := "The coupling cancels in the average")
  (latexEnv := "lemma")
  (statement := /-- If the weights are symmetric, $a_{ij} = a_{ji}$, then the node components of
    the network vector field satisfy
    $\sum_i \bigl(F_i(t, x_i) - \sum_j a_{ij} (x_i - x_j)\bigr) = \sum_i F_i(t, x_i)$. -/)
  (proof := /-- The columns of the Laplacian of symmetric weights sum to zero. -/)]
theorem sum_node_diffusiveField {a : Matrix ι ι ℝ} (ha : a.IsSymm)
    (F : ι → ℝ → (κ → ℝ) → κ → ℝ) (t : ℝ) (X : ι × κ → ℝ) :
    ∑ j, node (diffusiveField a F t X) j = ∑ j, F j t (node X j) := by
  classical
  simp only [node_diffusiveField, Finset.sum_sub_distrib, sub_eq_self]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← Finset.sum_smul, sum_laplacianOf_apply_left ha, zero_smul]

/-- The weighted distance of a node from the average is at most the disagreement. -/
@[blueprint "lem:semicontraction-weighted-node-sub-avg-le"
  (title := "Distance of a node from the average")
  (latexEnv := "lemma")
  (statement := /-- If $Q \in \mathbb{R}^{d \times d}$ is invertible, then
    $\|x_i - \bar x\|_{2,Q} \le \|(\Pi_n \otimes Q) x\|_2$ for every node $i$, where
    $\bar x = \frac1n \sum_j x_j$. -/)
  (proof := /-- The right side squared is
    $\sum_j \|Q (x_j - \bar x)\|_2^2$, which contains the term $j = i$. -/)]
theorem weighted_node_sub_avg_le {Q : Matrix κ κ ℝ} (hQ : IsUnit Q)
    (X : ι × κ → ℝ) (i : ι) :
    (lpNorm ℝ 2).weighted hQ (node X i - (Fintype.card ι : ℝ)⁻¹ • ∑ j, node X j) ≤
      wDisagreement Q X := by
  rw [weighted_apply, ← node_kronecker_consensusProj_mulVec]
  refine (pow_le_pow_iff_left₀ (apply_nonneg _ _) (apply_nonneg _ _) two_ne_zero).1 ?_
  rw [lpNorm_two_sq_eq_dotProduct_self, wDisagreement_sq, dotProduct_eq_sum_node]
  exact Finset.single_le_sum (f := fun j ↦ node (kroneckerMap (· * ·) (consensusProj ι) Q *ᵥ X) j
    ⬝ᵥ node (kroneckerMap (· * ·) (consensusProj ι) Q *ᵥ X) j)
    (fun j _ => dotProduct_self_star_nonneg _) (Finset.mem_univ i)

/-- The weighted distances of the nodes from the average sum to at most `√n` times the
disagreement. -/
@[blueprint "lem:semicontraction-sum-weighted-node-sub-avg-le"
  (title := "Total distance of the nodes from the average")
  (latexEnv := "lemma")
  (statement := /-- If $Q \in \mathbb{R}^{d \times d}$ is invertible, then
    $\sum_i \|x_i - \bar x\|_{2,Q} \le \sqrt n\, \|(\Pi_n \otimes Q) x\|_2$, where
    $\bar x = \frac1n \sum_j x_j$. -/)
  (proof := /-- Apply the Cauchy--Schwarz inequality against the all-ones vector, and use
    $\sum_i \|Q (x_i - \bar x)\|_2^2 = \|(\Pi_n \otimes Q) x\|_2^2$
    (\cref{lem:semicontraction-node-kronecker-consensusProj-mulVec}). -/)]
theorem sum_weighted_node_sub_avg_le {Q : Matrix κ κ ℝ} (hQ : IsUnit Q)
    (X : ι × κ → ℝ) :
    ∑ i, (lpNorm ℝ 2).weighted hQ (node X i - (Fintype.card ι : ℝ)⁻¹ • ∑ j, node X j) ≤
      √(Fintype.card ι : ℝ) * wDisagreement Q X := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : ι ↦ (1 : ℝ))
    fun i ↦ (lpNorm ℝ 2).weighted hQ (node X i - (Fintype.card ι : ℝ)⁻¹ • ∑ j, node X j)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  rw [← Real.sqrt_sq (apply_nonneg (wDisagreement (ι := ι) Q) X), wDisagreement_sq,
    dotProduct_eq_sum_node]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => le_of_eq ?_)
  rw [weighted_apply, ← node_kronecker_consensusProj_mulVec, lpNorm_two_sq_eq_dotProduct_self]

/-- Blended dynamics of a diffusively-coupled network: let `n ≥ 2`, the weights be symmetric, `Q`
be invertible, `c > 0` and `μ_{2,Q}(Jᵢ(t, x)) ≤ λ₂(L) - c`.  If `h(t, u) ≤ h_max`, each
`Fᵢ(t, ·)` is `ℓ`-Lipschitz and the Jacobian of `F_avg = (1/n) Σᵢ Fᵢ` satisfies
`μ_{2,Q} ≤ -c_avg` with `c_avg > 0`, both in `‖Q ·‖₂`, then for every trajectory `x` of the
network and `y` of the blended dynamics on `[0, ∞)` and every node `i`,
`limsup ‖xᵢ(t) - y(t)‖_{2,Q} ≤ (1 + ℓ / (√n c_avg)) h_max / c`, stated as: for every `ε > 0`
the bound plus `ε` holds after some time.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 11.24(iv). -/
@[blueprint "ctds:thm:diffusive:blended"
  (title := "Diffusively-coupled systems: blended dynamics")
  (statement := /-- Let $n \ge 2$, $d \ge 1$, symmetric $a \in \mathbb{R}^{n \times n}$ with
    Laplacian $L$ (\cref{ctds:sec:Laplacian-matrices:digraph-laplacian}),
    $Q \in \mathbb{R}^{d \times d}$ invertible, $c > 0$, $c_{\mathrm{avg}} > 0$, and node fields
    $F_i$ with Jacobians $J_i$ such that
    $\mu_{2,Q}(J_i(t, x)) \le \lambda_2(L) - c$ for all $i, t, x$
    (\cref{def:laplacian-algebraicConnectivity}).  Assume $h(t, u) \le h_{\max}$,
    $\|F_i(t, u) - F_i(t, w)\|_{2,Q} \le \ell \|u - w\|_{2,Q}$, and
    $\mu_{2,Q}\bigl(\frac1n \sum_i J_i(t, u)\bigr) \le -c_{\mathrm{avg}}$ for all
    $i, t, u, w$.  Then every trajectory $x$ of the network
    $\dot x_i = F_i(t, x_i) - \sum_j a_{ij} (x_i - x_j)$ and every trajectory $y$ of the
    blended dynamics $\dot y = F_{\mathrm{avg}}(t, y)$ on $[0, \infty)$ satisfy, for every
    node $i$,
    \[ \limsup_{t \to \infty} \|x_i(t) - y(t)\|_{2,Q} \le
      \Bigl(1 + \frac{\ell}{\sqrt n\, c_{\mathrm{avg}}}\Bigr) \frac{h_{\max}}{c}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Theorem~11.24(iv). -/)
  (proof := /-- The coupling cancels in the average
    (\cref{lem:semicontraction-sum-node-diffusiveField}), so
    $\dot{\bar x} = F_{\mathrm{avg}}(t, \bar x) + w$ with
    $\|w\|_{2,Q} \le \frac{\ell}{\sqrt n} \|(\Pi_n \otimes Q) x\|_2$ by the Cauchy--Schwarz
    inequality (\cref{lem:semicontraction-sum-weighted-node-sub-avg-le}).  Practical
    synchronization (\cref{ctds:thm:diffusive:synchronization}) bounds the disagreement by
    $h_{\max}/c + \varepsilon$ after a finite time, and Gr\"onwall's inequality for
    $\|\bar x - y\|_{2,Q}$ from that time on, with the triangle inequality and
    \cref{lem:semicontraction-weighted-node-sub-avg-le}, gives the bound. -/)]
theorem diffusive_blended
    [Nonempty κ]
    {a : Matrix ι ι ℝ} {Q : Matrix κ κ ℝ}
    {F : ι → ℝ → (κ → ℝ) → κ → ℝ} {J : ι → ℝ → (κ → ℝ) → Matrix κ κ ℝ}
    {c hmax ℓ cavg : ℝ}
    (hn : 1 < Fintype.card ι)
    (ha : a.IsSymm)
    (hQ : IsUnit Q)
    (hc : 0 < c)
    (hcavg : 0 < cavg)
    (hF : ∀ i t x, HasJacobianAt (F i t) (J i t x) x)
    (hcond : ∀ i t x, ((lpNorm ℝ 2).weighted hQ).logNorm (J i t x) ≤
      algebraicConnectivity (laplacianOf a) - c)
    (hh : ∀ t u, heterogeneity Q F t u ≤ hmax)
    (hLip : ∀ i t u w, (lpNorm ℝ 2).weighted hQ (F i t u - F i t w) ≤
      ℓ * (lpNorm ℝ 2).weighted hQ (u - w))
    (havg : ∀ t u, ((lpNorm ℝ 2).weighted hQ).logNorm
      ((Fintype.card ι : ℝ)⁻¹ • ∑ i, J i t u) ≤ -cavg)
    {X : ℝ → ι × κ → ℝ} {y : ℝ → κ → ℝ}
    (hX : (ode (diffusiveField a F)).IsTrajectoryOn (fun _ ↦ ()) X (Ici 0))
    (hy : (ode fun t u ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ i, F i t u).IsTrajectoryOn (fun _ ↦ ()) y
      (Ici 0))
    (i : ι) :
    ∀ ε > 0, ∃ T, ∀ t ≥ T, (lpNorm ℝ 2).weighted hQ (node (X t) i - y t) ≤
      (1 + ℓ / (Real.sqrt (Fintype.card ι) * cavg)) * hmax / c + ε := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  have hn0 : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  have hsn : 0 < √n := Real.sqrt_pos.2 hn0
  set N := (lpNorm ℝ 2).weighted hQ
  set D : ℝ → ℝ := fun t ↦ wDisagreement Q (X t) with hD_def
  set xbar : ℝ → κ → ℝ := fun t ↦ n⁻¹ • ∑ j, node (X t) j with hxbar_def
  set v : ℝ → ℝ := fun t ↦ N (xbar t - y t) with hv_def
  have hmax0 : 0 ≤ hmax := (Real.sqrt_nonneg _).trans (hh 0 0)
  have hD0 : ∀ t, 0 ≤ D t := fun t => apply_nonneg _ _
  -- `ℓ ≥ 0`, since `‖Q u‖ > 0` for `u ≠ 0`
  have hℓ : 0 ≤ ℓ := by
    obtain ⟨a0⟩ := ‹Nonempty κ›
    have hu : (Pi.single a0 1 : κ → ℝ) ≠ 0 := fun h => by simpa using congrFun h a0
    have hNu : 0 < N (Pi.single a0 1) :=
      lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm fun h => hu (eq_zero_of_map_eq_zero N h))
    have h := (apply_nonneg N (F i 0 (Pi.single a0 1) - F i 0 0)).trans (hLip i 0 _ 0)
    rw [sub_zero] at h
    exact le_of_mul_le_mul_right (by simpa using h) hNu
  -- the disagreement decays to `h_max / c` by `diffusive_practicalSync`
  have hD : ∀ t, 0 ≤ t → D t ≤ Real.exp (-c * t) * D 0 + hmax / c := by
    intro t ht
    have h := diffusive_practicalSync hn hQ hc hF hcond hh
      (hX.mono Icc_subset_Ici_self) t ⟨ht, le_rfl⟩
    have : (1 - Real.exp (-c * t)) / c * hmax ≤ hmax / c := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc]
      nlinarith [Real.exp_pos (-c * t)]
    linarith
  -- the triangle inequality through the average
  have htri : ∀ t, N (node (X t) i - y t) ≤ D t + v t := by
    intro t
    have h := map_add_le_add N (node (X t) i - xbar t) (xbar t - y t)
    rw [sub_add_sub_cancel] at h
    have h2 : N (node (X t) i - xbar t) ≤ D t := weighted_node_sub_avg_le hQ (X t) i
    have h3 : N (xbar t - y t) = v t := rfl
    linarith
  -- absolute continuity of `v`
  set Pbar : (ι × κ → ℝ) →L[ℝ] (κ → ℝ) :=
    n⁻¹ • ∑ j, ContinuousLinearMap.pi fun b ↦ ContinuousLinearMap.proj (j, b)
  have hP : ∀ Y, Pbar Y = n⁻¹ • ∑ j, node Y j := fun Y => by
    ext b
    simp [Pbar, node]
  obtain ⟨C, hC0, hC⟩ := seminorm_le_mul_norm N.toSeminorm
  have hNLip : LipschitzWith ⟨C, hC0⟩ fun u : κ → ℝ ↦ N u :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, dist_eq_norm]
      exact (abs_sub_map_le_sub N.toSeminorm x y).trans (hC _)
  have hvac : ∀ s t, 0 ≤ s → s ≤ t → AbsolutelyContinuousOnInterval v s t := by
    intro s t hs hst
    have hI : uIcc s t ⊆ Ici 0 := by
      rw [uIcc_of_le hst]
      exact fun r hr => hs.trans hr.1
    have hxb : AbsolutelyContinuousOnInterval xbar s t := by
      have h := Pbar.lipschitzWith.comp_absolutelyContinuousOnInterval
        (hX.absolutelyContinuousOnInterval hI)
      rwa [show ⇑Pbar ∘ X = xbar from funext fun r => hP (X r)] at h
    exact hNLip.comp_absolutelyContinuousOnInterval
      (hxb.sub (hy.absolutelyContinuousOnInterval hI))
  -- almost everywhere, `D v ≤ -c_avg v + ℓ / √n D`
  have hderiv : ∀ s t, 0 ≤ s → s ≤ t →
      ∀ᵐ r, r ∈ Ioo s t → deriv v r ≤ -cavg * v r + ℓ / √n * D r := by
    intro s t hs hst
    filter_upwards [hX.ae_hasDerivAt, hy.ae_hasDerivAt, (hvac s t hs hst).ae_differentiableAt]
      with r hXr hyr hvr hr
    have hr0 : r ∈ interior (Ici (0 : ℝ)) := by
      rw [interior_Ici]
      exact hs.trans_lt hr.1
    have hXr' : HasDerivAt X (diffusiveField a F r (X r)) r := hXr hr0
    have hyr' : HasDerivAt y (n⁻¹ • ∑ j, F j r (y r)) r := hyr hr0
    have hxbr : HasDerivAt xbar (n⁻¹ • ∑ j, F j r (node (X r) j)) r := by
      have h := Pbar.hasFDerivAt.comp_hasDerivAt r hXr'
      rwa [show ⇑Pbar ∘ X = xbar from funext fun r => hP (X r), hP,
        sum_node_diffusiveField ha] at h
    set e : ℝ → κ → ℝ := fun r ↦ Q *ᵥ (xbar r - y r) with he_def
    set de : κ → ℝ := Q *ᵥ (n⁻¹ • ∑ j, F j r (node (X r) j) - n⁻¹ • ∑ j, F j r (y r))
    have he : HasDerivAt e de r := Q.toCLM.hasFDerivAt.comp_hasDerivAt r (hxbr.sub hyr')
    have hvN : ∀ r, v r = lpNorm ℝ 2 (e r) := fun r => weighted_apply (lpNorm ℝ 2) hQ (xbar r - y r)
    have hsq : ∀ r, v r ^ 2 = e r ⬝ᵥ e r := fun r => by
      rw [hvN]
      exact lpNorm_two_sq_eq_dotProduct_self _
    have hd := (hvr (Icc_subset_uIcc (Ioo_subset_Icc_self hr))).hasDerivAt
    have hg : HasDerivAt (fun r ↦ v r ^ 2) (2 * (e r ⬝ᵥ de)) r := by
      rw [show (fun r ↦ v r ^ 2) = fun r ↦ ∑ q, e r q * e r q from
        funext fun r => (hsq r).trans rfl]
      have hq := fun q => hasDerivAt_pi.1 he q
      convert HasDerivAt.fun_sum (u := Finset.univ) fun q _ => (hq q).mul (hq q) using 1
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    have heq := (hd.pow 2).unique hg
    norm_num at heq
    -- the pairing estimate
    set wv : κ → ℝ := n⁻¹ • ∑ j, (F j r (node (X r) j) - F j r (xbar r))
    have hsplit : de = Q *ᵥ ((n⁻¹ • ∑ j, F j r (xbar r)) - n⁻¹ • ∑ j, F j r (y r)) +
        Q *ᵥ wv := by
      -- unfold `de`
      change Q *ᵥ (n⁻¹ • ∑ j, F j r (node (X r) j) - n⁻¹ • ∑ j, F j r (y r)) = _
      rw [← mulVec_add]
      congr 1
      simp only [wv, Finset.sum_sub_distrib, smul_sub]
      abel
    have h1 : e r ⬝ᵥ (Q *ᵥ ((n⁻¹ • ∑ j, F j r (xbar r)) - n⁻¹ • ∑ j, F j r (y r))) ≤
        -cavg * (e r ⬝ᵥ e r) :=
      dotProduct_sub_le_of_logNorm_weighted_le hQ
        (fun u ↦ (HasJacobianAt.sum fun j _ ↦ hF j r u).const_smul n⁻¹) (havg r) (xbar r) (y r)
    have hwv : N wv ≤ ℓ / √n * D r := by
      have hs1 : N wv ≤ n⁻¹ * ∑ j, N (F j r (node (X r) j) - F j r (xbar r)) := by
        rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn0)]
        exact mul_le_mul_of_nonneg_left (Finset.le_sum_of_subadditive _ (map_zero N).le
          (map_add_le_add N) _ _) (inv_pos.2 hn0).le
      have hs2 : ∑ j, N (F j r (node (X r) j) - F j r (xbar r)) ≤ ℓ * (√n * D r) := by
        refine (Finset.sum_le_sum fun j _ => hLip j r _ _).trans ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_weighted_node_sub_avg_le hQ (X r)) hℓ
      have hnn : n⁻¹ * (ℓ * (√n * D r)) = ℓ / √n * D r := by
        rw [div_mul_eq_mul_div, eq_div_iff hsn.ne',
          show n⁻¹ * (ℓ * (√n * D r)) * √n = n⁻¹ * (√n * √n) * (ℓ * D r) by ring,
          Real.mul_self_sqrt hn0.le, inv_mul_cancel₀ hn0.ne', one_mul]
      calc N wv ≤ n⁻¹ * ∑ j, N (F j r (node (X r) j) - F j r (xbar r)) := hs1
        _ ≤ n⁻¹ * (ℓ * (√n * D r)) := mul_le_mul_of_nonneg_left hs2 (inv_pos.2 hn0).le
        _ = ℓ / √n * D r := hnn
    have h2 : e r ⬝ᵥ (Q *ᵥ wv) ≤ v r * (ℓ / √n * D r) := by
      have h := (le_abs_self _).trans
        (abs_dotProduct_le_lpNorm_mul (p := 2) (q := 2) inferInstance (e r) (Q *ᵥ wv))
      rw [← hvN r, ← weighted_apply (lpNorm ℝ 2) hQ wv] at h
      exact h.trans (mul_le_mul_of_nonneg_left hwv (show 0 ≤ v r from apply_nonneg N _))
    have hpair : e r ⬝ᵥ de ≤ -cavg * v r ^ 2 + v r * (ℓ / √n * D r) := by
      rw [hsplit, dotProduct_add, hsq]
      linarith
    have hfor : 0 ≤ ℓ / √n * D r := mul_nonneg (div_nonneg hℓ hsn.le) (hD0 r)
    rcases (apply_nonneg N (xbar r - y r)).eq_or_lt with h0 | hpos
    · have hmin : IsLocalMin v r :=
        Filter.Eventually.of_forall fun q => by
          change N (xbar r - y r) ≤ N (xbar q - y q)
          rw [← h0]
          exact apply_nonneg _ _
      rw [hmin.hasDerivAt_eq_zero hd]
      change (0 : ℝ) ≤ -cavg * N (xbar r - y r) + ℓ / √n * D r
      rw [← h0]
      linarith
    · refine le_of_mul_le_mul_left ?_ hpos
      change N (xbar r - y r) * deriv v r ≤
        N (xbar r - y r) * (-cavg * N (xbar r - y r) + ℓ / √n * D r)
      change 2 * N (xbar r - y r) * deriv v r = 2 * (e r ⬝ᵥ de) at heq
      change e r ⬝ᵥ de ≤ -cavg * N (xbar r - y r) ^ 2 +
        N (xbar r - y r) * (ℓ / √n * D r) at hpair
      nlinarith
  -- choose the margins
  intro ε hε
  set B := ℓ / (√n * cavg)
  have hB : 0 ≤ B := div_nonneg hℓ (mul_pos hsn hcavg).le
  set δ := ε / (B + 2)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hδε : (B + 2) * δ = ε := by
    simp only [δ]
    field_simp
  have hexp : ∀ k > 0, Tendsto (fun t : ℝ ↦ Real.exp (-k * t)) atTop (𝓝 0) := fun k hk =>
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hk))
  obtain ⟨T₁', hT₁'⟩ := eventually_atTop.1 (((hexp c hc).mul_const (D 0)).eventually
    (ge_mem_nhds (by simpa using hδ)))
  set T₁ := max T₁' 0
  have hT₁0 : 0 ≤ T₁ := le_max_right _ _
  have hDT : ∀ s ≥ T₁, D s ≤ hmax / c + δ := fun s hs => by
    have := hT₁' s ((le_max_left _ _).trans hs)
    have := hD s (hT₁0.trans hs)
    linarith
  obtain ⟨T₂', hT₂'⟩ := eventually_atTop.1
    ((((hexp cavg hcavg).const_mul (Real.exp (cavg * T₁))).const_mul (v T₁)).eventually
      (ge_mem_nhds (by simpa using hδ)))
  refine ⟨max T₂' T₁, fun t ht => ?_⟩
  have htT₁ : T₁ ≤ t := (le_max_right _ _).trans ht
  -- Grönwall on `[T₁, t]` with the forcing `ℓ / √n (h_max / c + δ)`
  set β := ℓ / √n * (hmax / c + δ)
  have hβ : 0 ≤ β := mul_nonneg (div_nonneg hℓ hsn.le) (by positivity)
  have hder' : ∀ᵐ r, r ∈ Ioo T₁ t → deriv v r ≤ -cavg * v r + β := by
    filter_upwards [hderiv T₁ t hT₁0 htT₁] with r hr hrI
    exact (hr hrI).trans (by
      have := mul_le_mul_of_nonneg_left (hDT r hrI.1.le) (div_nonneg hℓ hsn.le)
      linarith)
  have key := (hvac T₁ t hT₁0 htT₁).le_gronwallBound_of_deriv_le hder' t ⟨htT₁, le_rfl⟩
  rw [gronwallBound_of_K_ne_0 (neg_ne_zero.2 hcavg.ne')] at key
  have hE : Real.exp (-cavg * (t - T₁)) = Real.exp (cavg * T₁) * Real.exp (-cavg * t) := by
    rw [← Real.exp_add]
    ring_nf
  have h3 : v T₁ * Real.exp (-cavg * (t - T₁)) ≤ δ := by
    rw [hE]
    exact hT₂' t ((le_max_left _ _).trans ht)
  have h4 : β / -cavg * (Real.exp (-cavg * (t - T₁)) - 1) ≤ β / cavg := by
    rw [div_neg, neg_mul, ← mul_neg, neg_sub, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hcavg]
    nlinarith [Real.exp_pos (-cavg * (t - T₁))]
  have h5 : β / cavg = B * (hmax / c + δ) := by
    simp only [β, B]
    field_simp
  have := htri t
  have := hDT t htT₁
  have hfin : (1 + B) * hmax / c + ε = hmax / c + δ + (δ + B * (hmax / c + δ)) := by
    rw [← hδε]
    ring
  rw [hfin]
  linarith

/-- Linear threshold for identical linear nodes: for node dynamics `𝒜` and any real `λ₂`, some
invertible `Q` and `c > 0` satisfy `μ_{2,Q}(𝒜) ≤ λ₂ - c` if and only if `α(𝒜) < λ₂`.  With
`λ₂ = λ₂(L)`, the left side is the hypothesis of `diffusive_semicontracting` for the node
Jacobian `𝒜`.

Reference: Bullo, *Contraction Theory for Dynamical Systems*
(ed. 2), Remark 11.25(iii) and the paragraph after equation (11.49). -/
@[blueprint "ctds:thm:diffusive:linear-threshold"
  (title := "Linear threshold for diffusively-coupled identical systems")
  (statement := /-- For $\mathcal{A} \in \mathbb{R}^{d \times d}$, $d \ge 1$, and
    $\lambda_2 \in \mathbb{R}$, there exist an invertible $Q \in \mathbb{R}^{d \times d}$ and
    $c > 0$ with $\mu_{2,Q}(\mathcal{A}) \le \lambda_2 - c$ if and only if
    $\alpha(\mathcal{A}) < \lambda_2$.  With $\lambda_2 = \lambda_2(L)$, the hypothesis of
    \cref{ctds:thm:diffusive:semicontracting} can be met for the node dynamics
    $\mathcal{A} x$ exactly when $\alpha(\mathcal{A}) < \lambda_2(L)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Remark~11.25(iii) and the paragraph after equation~(11.49). -/)
  (proof := /-- The spectral abscissa is at most every log norm.  Conversely, a weighted
    Euclidean norm $\|P^{1/2} \cdot\|_2$ has log norm of $\mathcal{A}$ within
    $(\lambda_2 - \alpha(\mathcal{A}))/2$ of $\alpha(\mathcal{A})$.  Take $Q = P^{1/2}$ and
    $c = (\lambda_2 - \alpha(\mathcal{A}))/2$. -/)]
theorem linearThreshold
    {𝒜 : Matrix κ κ ℝ} {lam2 : ℝ} :
    (∃ (Q : Matrix κ κ ℝ) (hQ : IsUnit Q), ∃ c > (0 : ℝ),
      ((lpNorm ℝ 2).weighted hQ).logNorm 𝒜 ≤ lam2 - c) ↔ 𝒜.spectralAbscissa < lam2 := by
  constructor
  · rintro ⟨Q, hQ, c, hc, h⟩
    linarith [spectralAbscissa_le_logNorm ((lpNorm ℝ 2).weighted hQ) 𝒜]
  · intro h
    obtain ⟨P, hP, -, hPε⟩ :=
      exists_isLogEpsilonOptimal_weightedEuclidean 𝒜 (half_pos (sub_pos.2 h))
    rw [weightedEuclidean_eq_weighted_sqrt] at hPε
    exact ⟨CFC.sqrt P, (CFC.isUnit_sqrt_iff P hP.posSemidef.nonneg).2 hP.isUnit, _,
      half_pos (sub_pos.2 h), by linarith⟩

end Semicontraction
