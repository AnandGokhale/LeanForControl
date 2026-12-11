/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import ControlLib.Contraction.Semicontraction.Defs
public import ControlLib.MatrixAlgebra.Laplacian
public import ControlLib.Systems.Continuous
import ControlLib.Contraction.Norms.LogNorm
import ControlLib.Contraction.Norms.WeightedNorm
import ControlLib.Contraction.Semicontraction.Diffusive
import ControlLib.MatrixAlgebra.Kronecker

/-!
# Results on the modal disagreement seminorm

For identical linear systems `ẋᵢ = 𝒜 xᵢ - Σⱼ aᵢⱼ (xᵢ - xⱼ)` on an undirected graph, the
disagreement modes `z_k = (v_kᵀ ⊗ I_d) x` along orthonormal eigenvectors `v_k ⊥ 𝟙` of the
Laplacian `L` define the modal disagreement seminorm `(Σ_k ‖Q z_k‖_p²)^{1/2}`, which is defined in
`Semicontraction/Defs.lean`. This file proves:

* the kernel of the perpendicular coordinates `Vqᵀ` of an orthonormal split is the image of `Vp`;
* the kernel of the modal disagreement seminorm is the consensus space;
* the eigenvalue of a disagreement mode is at least the algebraic connectivity `λ₂(L)`;
* along the network, the modal disagreement seminorm decays at the rate `μ_{p,Q}(𝒜) - λ₂(L)`.

The eigenvectors `v_k` are the columns of `Vq` in an orthonormal split `[Vp Vq]` whose first block
spans the consensus space `span {𝟙}`.
-/

@[expose] public section

open Matrix Set Filter Topology VectorNorm
open scoped MatrixOrder

namespace Semicontraction

variable {ι κ κ₁ κ₂ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]

/-- For an orthonormal split `[Vp Vq]`, `Vqᵀ w = 0` if and only if `w ∈ image Vp`. -/
@[blueprint "lem:semicontraction-orthSplit-transpose-mulVec-eq-zero-iff"
  (title := "Kernel of the perpendicular coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $V_p \in \mathbb{R}^{n \times k_1}$ and
    $V_q \in \mathbb{R}^{n \times k_2}$ be such that $[V_p\ V_q]$ is orthonormal
    (\cref{def:semicontraction-isOrthSplit}). For $w \in \mathbb{R}^n$,
    $V_q^\top w = \mathbb{0}_{k_2}$ if and only if $w$ lies in the image of $V_p$. -/)
  (proof := /-- If $V_q^\top w = \mathbb{0}_{k_2}$, then
    $w = V_p V_p^\top w + V_q V_q^\top w = V_p V_p^\top w$. Conversely, $V_q^\top V_p = 0$. -/)]
theorem orthSplit_transpose_mulVec_eq_zero_iff
    {Vp : Matrix ι κ₁ ℝ} {Vq : Matrix ι κ₂ ℝ}
    (hV : IsOrthSplit Vp Vq)
    (w : ι → ℝ) :
    Vqᵀ *ᵥ w = 0 ↔ w ∈ LinearMap.range Vp.mulVecLin := by
  obtain ⟨-, -, hpq, hsum⟩ := hV
  have hqp : Vqᵀ * Vp = 0 := by
    rw [← transpose_transpose (Vqᵀ * Vp), transpose_mul, transpose_transpose, hpq, transpose_zero]
  constructor
  · intro h
    refine ⟨Vpᵀ *ᵥ w, ?_⟩
    rw [mulVecLin_apply]
    calc Vp *ᵥ (Vpᵀ *ᵥ w) = Vp *ᵥ (Vpᵀ *ᵥ w) + Vq *ᵥ (Vqᵀ *ᵥ w) := by
          rw [h, mulVec_zero, add_zero]
      _ = w := by rw [mulVec_mulVec, mulVec_mulVec, ← add_mulVec, hsum, one_mulVec]
  · rintro ⟨z, rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, hqp, zero_mulVec]

/-- The kernel of the modal disagreement seminorm is the consensus space: all node blocks equal.

Reference: Bullo, *Contraction Theory for Dynamical Systems*
(ed. 2), the sentence after equation (11.48). -/
@[blueprint "ctds:eq:modal-disagreement:kernel"
  (title := "Kernel of the modal disagreement seminorm")
  (statement := /-- Let $V_p \in \mathbb{R}^{n \times k_1}$ and
    $V_q \in \mathbb{R}^{n \times k_2}$ be such that $[V_p\ V_q]$ is orthonormal
    (\cref{def:semicontraction-isOrthSplit}) and the image of $V_p$ is the consensus space
    $\operatorname{span}\{\mathbb{1}_n\}$ (\cref{def:laplacian-consensusSpace}), let
    $p \in [1, \infty]$ and let $Q \in \mathbb{R}^{d \times d}$ be invertible. Then the kernel
    (\cref{ctds:sec:seminorms:kernel}) of the modal disagreement seminorm with modes along the
    columns of $V_q$ (\cref{ctds:eq:modal-disagreement}) is the consensus space
    $\mathcal{K}_d = \operatorname{span}\{\mathbb{1}_n \otimes u : u \in \mathbb{R}^d\}$:
    $\|y\|_{L,p,Q} = 0$ if and only if $y_1 = \dots = y_n$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), the sentence after equation~(11.48). -/)
  (proof := /-- The seminorm vanishes if and only if every mode $Q z_k$ vanishes, that is,
    $V_q^\top y^{(a)} = \mathbb{0}$ for every coordinate column
    $y^{(a)} = (y_{(1, a)}, \dots, y_{(n, a)})$, since $Q$ is invertible. By
    \cref{lem:semicontraction-orthSplit-transpose-mulVec-eq-zero-iff} this holds if and only if
    every $y^{(a)}$ is a multiple of $\mathbb{1}_n$, that is, $y_1 = \dots = y_n$. -/)]
theorem mem_kernel_modalDisagreement_iff
    {Vp : Matrix ι κ₁ ℝ} {Vq : Matrix ι κ₂ ℝ}
    (hV : IsOrthSplit Vp Vq)
    (hK : LinearMap.range Vp.mulVecLin = consensusSpace ι)
    {p : ENNReal} [Fact (1 ≤ p)] {Q : Matrix κ κ ℝ}
    (hQ : IsUnit Q)
    {y : ι × κ → ℝ} :
    y ∈ kernel (modalDisagreement Vq p Q) ↔ ∀ i j, node y i = node y j := by
  -- the seminorm vanishes iff every coordinate column lies in the consensus space
  have hmode : y ∈ kernel (modalDisagreement Vq p Q) ↔
      ∀ b, (fun i ↦ y (i, b)) ∈ consensusSpace ι := by
    rw [mem_kernel_iff]
    change lpNorm ℝ 2 _ = 0 ↔ _
    rw [map_eq_zero_iff_eq_zero, funext_iff]
    simp only [Pi.zero_apply, map_eq_zero_iff_eq_zero]
    refine ⟨fun h b ↦ ?_, fun h k ↦ ?_⟩
    · rw [← hK, ← orthSplit_transpose_mulVec_eq_zero_iff hV]
      funext k
      have hk := congrFun (mulVec_injective_iff_isUnit.2 hQ ((h k).trans (mulVec_zero Q).symm)) b
      simpa [mulVec, dotProduct] using hk
    · rw [← mulVec_zero Q]
      congr 1
      funext b
      have hb := congrFun ((orthSplit_transpose_mulVec_eq_zero_iff hV _).2 (hK ▸ h b)) k
      simpa [mulVec, dotProduct] using hb
  rw [hmode]
  refine ⟨fun h i j ↦ funext fun b ↦ ?_, fun h b ↦ ?_⟩
  · obtain ⟨c, hc⟩ := (mem_consensusSpace_iff _).1 (h b)
    have hi := congrFun hc i
    have hj := congrFun hc j
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hi hj
    rw [node_apply, node_apply, ← hi, ← hj]
  · rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
    · exact (mem_consensusSpace_iff _).2 ⟨0, funext fun i ↦ hι.elim i⟩
    · refine (mem_consensusSpace_iff _).2 ⟨y (i₀, b), funext fun i ↦ ?_⟩
      have hi := congrFun (h i i₀) b
      simp only [node_apply] at hi
      simp [hi]

/-- If `[Vp Vq]` is an orthonormal split with `image Vp = span {𝟙}` and a column `v` of `Vq`
satisfies `L v = λ v`, then `λ₂(L) ≤ λ`. -/
@[blueprint "lem:semicontraction-algebraicConnectivity-le-of-orthSplit"
  (title := "Eigenvalues of the disagreement modes are at least the algebraic connectivity")
  (latexEnv := "lemma")
  (statement := /-- Let $V_p \in \mathbb{R}^{n \times k_1}$ and
    $V_q \in \mathbb{R}^{n \times k_2}$ be such that $[V_p\ V_q]$ is orthonormal
    (\cref{def:semicontraction-isOrthSplit}) and the image of $V_p$ is
    $\operatorname{span}\{\mathbb{1}_n\}$ (\cref{def:laplacian-consensusSpace}). If column $v$ of
    $V_q$ satisfies $L v = \lambda v$ for $L \in \mathbb{R}^{n \times n}$, then
    $\lambda_2(L) \le \lambda$ (\cref{def:laplacian-algebraicConnectivity}). -/)
  (proof := /-- The column $v$ is a unit vector, and it is perpendicular to
    $\mathbb{1}_n = V_p c$ because $V_p^\top V_q = 0$. Hence
    $\lambda_2(L) \le v^\top L v = \lambda$
    (\cref{lem:laplacian-algebraicConnectivity-mul-le}). -/)]
theorem algebraicConnectivity_le_of_orthSplit
    {Vp : Matrix ι κ₁ ℝ} {Vq : Matrix ι κ₂ ℝ}
    (hV : IsOrthSplit Vp Vq)
    (hK : LinearMap.range Vp.mulVecLin = consensusSpace ι)
    {L : Matrix ι ι ℝ} {lam : ℝ} {k : κ₂}
    (hL : L *ᵥ (fun i ↦ Vq i k) = lam • fun i ↦ Vq i k) :
    algebraicConnectivity L ≤ lam := by
  obtain ⟨-, hqq, hpq, -⟩ := hV
  set v : ι → ℝ := fun i ↦ Vq i k with hv_def
  have hvv : v ⬝ᵥ v = 1 := by
    have h : (Vqᵀ * Vq) k k = 1 := by rw [hqq, one_apply_eq]
    rw [Matrix.mul_apply] at h
    simpa [dotProduct, v] using h
  obtain ⟨c, hc⟩ : (1 : ι → ℝ) ∈ LinearMap.range Vp.mulVecLin :=
    hK ▸ Submodule.mem_span_singleton_self _
  have hsum : ∑ i, v i = 0 := by
    have hpv : Vpᵀ *ᵥ v = 0 := by
      funext j
      have h : (Vpᵀ * Vq) j k = 0 := by rw [hpq, Matrix.zero_apply]
      rw [Matrix.mul_apply] at h
      simpa [mulVec, dotProduct, v] using h
    have h1 : (1 : ι → ℝ) ⬝ᵥ v = 0 := by
      rw [← hc, mulVecLin_apply, dotProduct_comm, ← dotProduct_transpose_mulVec, hpv,
        dotProduct_zero]
    simpa [dotProduct] using h1
  have h := algebraicConnectivity_mul_le L hsum
  rw [hL, dotProduct_smul, hvv, smul_eq_mul, mul_one, mul_one] at h
  exact h

/-- Identical linear systems on an undirected graph: along every trajectory of
`ẋᵢ = 𝒜 xᵢ - Σⱼ aᵢⱼ (xᵢ - xⱼ)` on `[0, T]`, the modal disagreement seminorm satisfies
`‖x(t)‖_{L,p,Q} ≤ e^{(μ_{p,Q}(𝒜) - λ₂(L)) t} ‖x(0)‖_{L,p,Q}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (11.49). -/
@[blueprint "ctds:eq:linear-sync-bound"
  (title := "Synchronization bound for identical linear systems")
  (statement := /-- Let $a \in \mathbb{R}^{n \times n}$ be symmetric with
    Laplacian $L$ (\cref{ctds:sec:Laplacian-matrices:digraph-laplacian}) and algebraic
    connectivity $\lambda_2(L)$ (\cref{def:laplacian-algebraicConnectivity}), and let
    $\mathcal{A} \in \mathbb{R}^{d \times d}$. Let $V_p \in \mathbb{R}^{n \times k_1}$ and
    $V_q \in \mathbb{R}^{n \times k_2}$ be such that $[V_p\ V_q]$ is orthonormal
    (\cref{def:semicontraction-isOrthSplit}), the image of $V_p$ is
    $\operatorname{span}\{\mathbb{1}_n\}$ (\cref{def:laplacian-consensusSpace}), and every
    column $v_k$ of $V_q$ satisfies $L v_k = \lambda_k v_k$. Let $p \in [1, \infty]$ and let
    $Q \in \mathbb{R}^{d \times d}$ be invertible. Then every trajectory $x$ on $[0, T]$
    (\cref{def:continuousSystem-isTrajectoryOn}) of the network
    $\dot x_i = \mathcal{A} x_i - \sum_j a_{ij} (x_i - x_j)$ (\cref{ctds:eq:diffusive})
    satisfies, for $t \in [0, T]$,
    \[ \|x(t)\|_{L,p,Q} \le e^{(\mu_{p,Q}(\mathcal{A}) - \lambda_2(L)) t}
      \|x(0)\|_{L,p,Q} \]
    (\cref{ctds:eq:modal-disagreement}, \cref{def:vectorNorm-logNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), equation~(11.49). -/)
  (proof := /-- For $d = 0$ both sides vanish. For $d \ge 1$, the network field is
    $(I_n \otimes \mathcal{A} - L \otimes I_d) x$
    (\cref{lem:semicontraction-diffusiveField-eq}), so each mode
    $z_k = (v_k^\top \otimes I_d) x$ satisfies $\dot z_k = (\mathcal{A} - \lambda_k I_d) z_k$
    (\cref{ctds:eq:diffusive-modes}). Coppel's inequality along a curve
    (\cref{lem:norm-le-exp-mul-of-hasDerivWithinAt-of-logNorm-le}) in $\mathbb{R}^d$ carrying
    $\|\cdot\|_{p,Q}$ (\cref{def:withVectorNorm}) and the
    translation property $\mu_{p,Q}(\mathcal{A} - \lambda_k I_d) = \mu_{p,Q}(\mathcal{A}) -
    \lambda_k$ (\cref{lem:vectorNorm-logNorm-add-smul-one}) give
    $\|z_k(t)\|_{p,Q} \le e^{(\mu_{p,Q}(\mathcal{A}) - \lambda_2(L)) t} \|z_k(0)\|_{p,Q}$, since
    $\lambda_2(L) \le \lambda_k$
    (\cref{lem:semicontraction-algebraicConnectivity-le-of-orthSplit}). The Euclidean norm is
    monotonic (\cref{ctds:sec:properties-norms:weighted-lpNorm-diagonal-monotone} with
    $\eta = \mathbb{1}$), so the bound passes to the Euclidean norm of the mode norms. -/)]
theorem diffusive_linear_sync_bound
    {a : Matrix ι ι ℝ}
    (ha : a.IsSymm)
    {Vp : Matrix ι κ₁ ℝ} {Vq : Matrix ι κ₂ ℝ}
    (hV : IsOrthSplit Vp Vq)
    (hK : LinearMap.range Vp.mulVecLin = consensusSpace ι)
    {lam : κ₂ → ℝ}
    (hL : ∀ k, laplacianOf a *ᵥ (fun i ↦ Vq i k) = lam k • fun i ↦ Vq i k)
    {p : ENNReal} [Fact (1 ≤ p)] {Q : Matrix κ κ ℝ}
    (hQ : IsUnit Q)
    {𝒜 : Matrix κ κ ℝ}
    {X : ℝ → ι × κ → ℝ} {T : ℝ}
    (hX : (ode (diffusiveField a fun _ _ ↦ (𝒜 *ᵥ ·))).IsTrajectoryOn (fun _ ↦ ()) X (Icc 0 T))
    {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    modalDisagreement Vq p Q (X t) ≤
      Real.exp ((((lpNorm ℝ p).weighted hQ).logNorm 𝒜 - algebraicConnectivity (laplacianOf a)) *
        t) * modalDisagreement Vq p Q (X 0) := by
  -- with `d = 0` both sides vanish
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have h0 : ∀ x, modalDisagreement Vq p Q x = 0 := fun x ↦ by
      simp [modalDisagreement_apply, Subsingleton.elim (_ : κ → ℝ) 0]
    rw [h0, h0, mul_zero]
  set N := (lpNorm ℝ p).weighted hQ
  set M := kroneckerMap (· * ·) (1 : Matrix ι ι ℝ) 𝒜 -
    kroneckerMap (· * ·) (laplacianOf a) (1 : Matrix κ κ ℝ) with hM
  have hsym : (laplacianOf a).IsSymm := Matrix.IsSymm.ext fun i j ↦ laplacianOf_symm ha j i
  -- the network field is `M x`
  have hfield : ∀ s Y, diffusiveField a (fun _ _ ↦ (𝒜 *ᵥ ·)) s Y = M *ᵥ Y := fun s Y ↦ by
    rw [diffusiveField_eq, hM, sub_mulVec]
    congr 1
    funext q
    rw [kronecker_one_left_mulVec_apply]
    rfl
  have hX' : ∀ s ∈ Icc 0 T, HasDerivWithinAt X (M *ᵥ X s) (Icc 0 T) s := by
    have hF : Continuous (Function.uncurry
        ((ode (diffusiveField a fun _ _ ↦ (𝒜 *ᵥ ·))).vectorField (fun _ ↦ ()))) := by
      change Continuous fun z : ℝ × (ι × κ → ℝ) ↦ diffusiveField a (fun _ _ ↦ (𝒜 *ᵥ ·)) z.1 z.2
      simp only [hfield]
      exact continuous_const.matrix_mulVec continuous_snd
    have hc := (ContinuousSystem.isTrajectoryOn_iff_isIntegralCurveOn_of_continuous hF
      ordConnected_Icc).1 hX
    intro s hs
    have hd := hc s hs
    rwa [show (ode (diffusiveField a fun _ _ ↦ (𝒜 *ᵥ ·))).vectorField (fun _ ↦ ()) s (X s) =
      M *ᵥ X s from hfield s (X s)] at hd
  -- each mode obeys `ż = (𝒜 - λₖ I) z`, and Coppel's inequality bounds it
  have hmode : ∀ k, N (fun b ↦ ∑ i, Vq i k * X t (i, b)) ≤
      Real.exp ((N.logNorm 𝒜 - algebraicConnectivity (laplacianOf a)) * t) *
        N (fun b ↦ ∑ i, Vq i k * X 0 (i, b)) := fun k ↦ by
    have hz : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun s b ↦ ∑ i, Vq i k * X s (i, b))
        ((𝒜 - lam k • 1) *ᵥ fun b ↦ ∑ i, Vq i k * X s (i, b)) (Icc 0 T) s := by
      intro s hs
      rw [← diffusive_modes hsym (hL k)]
      refine hasDerivWithinAt_pi.2 fun b ↦ ?_
      exact HasDerivWithinAt.fun_sum fun i _ ↦
        ((hasDerivWithinAt_pi.1 (hX' s hs)) (i, b)).const_mul (Vq i k)
    -- Coppel's inequality for the mode, read in `ℝᵈ` carrying the norm `N`
    set e := WithVectorNorm.continuousLinearEquiv N
    set J := N.toContinuousLinearMap (𝒜 - lam k • 1)
    have hv : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ e fun b ↦ ∑ i, Vq i k * X s (i, b))
        (J (e fun b ↦ ∑ i, Vq i k * X s (i, b))) (Icc 0 T) s := fun s hs ↦
      (e : (κ → ℝ) →L[ℝ] WithVectorNorm N).hasFDerivAt.comp_hasDerivWithinAt s (hz s hs)
    have hJv : ContinuousOn (fun s ↦ J (e fun b ↦ ∑ i, Vq i k * X s (i, b))) (Icc 0 T) :=
      J.continuous.comp_continuousOn (e.continuous.comp_continuousOn fun s hs ↦
        (hz s hs).continuousWithinAt)
    have hlam := algebraicConnectivity_le_of_orthSplit hV hK (hL k)
    have hJ : ∀ s ∈ Ico (0 : ℝ) T,
        _root_.logNorm J ≤ -(algebraicConnectivity (laplacianOf a) - N.logNorm 𝒜) := by
      intro s _
      change N.logNorm (𝒜 - lam k • 1) ≤ _
      rw [sub_eq_add_neg, ← neg_smul, VectorNorm.logNorm_add_smul_one]
      linarith
    have h1 := norm_le_exp_mul_of_hasDerivWithinAt_of_logNorm_le hv hJv hJ t ht
    rw [sub_zero, neg_sub] at h1
    exact h1
  -- the Euclidean norm of the mode norms is monotone
  change lpNorm ℝ 2 _ ≤ _ * lpNorm ℝ 2 _
  rw [← abs_of_pos (Real.exp_pos _), ← Real.norm_eq_abs, ← map_smul_eq_mul]
  have hN : (lpNorm ℝ 2 : VectorNorm ℝ (κ₂ → ℝ)).IsMonotone := by
    simpa [IsMonotone] using
      isMonotone_weighted_lpNorm_diagonal 2 (𝕜 := ℝ) (η := (1 : κ₂ → ℝ)) (by simp)
  refine hN _ _ fun k ↦ ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (apply_nonneg _ _), Pi.smul_apply,
    smul_eq_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (apply_nonneg _ _)]
  exact hmode k

end Semicontraction
