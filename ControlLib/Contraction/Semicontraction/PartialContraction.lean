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
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import ControlLib.Contraction.Norms.OneSidedLipschitz
import ControlLib.Contraction.Semicontraction.InducedSeminorm
import ControlLib.Contraction.Semicontraction.Seminorms
import Mathlib.Order.CompletePartialOrder

/-!
# Semicontracting and partially contracting systems

Infinitesimal invariance of the kernel of a seminorm and the cascade form it gives, perpendicular
contraction of semicontracting systems, the perpendicular-parallel example, and partially
contracting systems.
-/

@[expose] public section

open Matrix Set Filter Topology VectorNorm
open scoped MatrixOrder

namespace Semicontraction

variable {ι κ κ₁ κ₂ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]

variable {U Y : Type*}

/-- Along the line `s ↦ x + s w`, a map with Jacobian `J` has derivative `J(x + s w) w`. -/
@[blueprint "lem:semicontraction-hasDerivAt-line-of-hasJacobianAt"
  (title := "Derivative along a line")
  (latexEnv := "lemma")
  (statement := /-- If $G : \mathbb{R}^n \to \mathbb{R}^n$ has Jacobian $J_G(y)$ at every
    $y \in \mathbb{R}^n$, then for all $x, w \in \mathbb{R}^n$ the map
    $s \mapsto G(x + s w)$ has derivative $J_G(x + s w)\, w$ at every $s \in \mathbb{R}$. -/)
  (proof := /-- The chain rule, with the line $s \mapsto x + s w$ of derivative $w$. -/)]
theorem hasDerivAt_line_of_hasJacobianAt
    {G : (ι → ℝ) → ι → ℝ} {JG : (ι → ℝ) → Matrix ι ι ℝ}
    (hG : ∀ y, HasJacobianAt G (JG y) y)
    (x w : ι → ℝ)
    (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ G (x + s • w)) (JG (x + s • w) *ᵥ w) s := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • w) w s := by
    simpa using ((hasDerivAt_id s).smul_const w).const_add x
  simpa [Function.comp_def] using (hG (x + s • w)).comp_hasDerivAt s hline

omit [DecidableEq ι] in
/-- A vector annihilated by the orthogonal projection onto `Kᗮ` lies in `K`. -/
@[blueprint "lem:semicontraction-mem-of-perpProj-mulVec-eq-zero"
  (title := "Vectors annihilated by the perpendicular projection")
  (latexEnv := "lemma")
  (statement := /-- Let $\Pi_\perp$ be the orthogonal projection onto $\mathcal{K}^\perp$
    (\cref{def:semicontraction-isPerpProj}). If $z \in \mathbb{R}^n$ satisfies
    $\Pi_\perp z = \mathbb{0}_n$, then $z \in \mathcal{K}$. -/)
  (proof := /-- By definition $z - \Pi_\perp z \in \mathcal{K}$, and $\Pi_\perp z = \mathbb{0}_n$.
    -/)]
theorem mem_of_perpProj_mulVec_eq_zero
    {K : Submodule ℝ (ι → ℝ)} {Pr : Matrix ι ι ℝ}
    (hPr : IsPerpProj K Pr)
    {z : ι → ℝ}
    (hz : Pr *ᵥ z = 0) :
    z ∈ K := by
  simpa [hz] using (hPr z).2

/-- Two forms of infinitesimal invariance are equivalent:
`J(t, x) K ⊆ K` for all `t, x` if and only if `F(t, x + K) - F(t, x) ⊆ K` for all `t, x`.

Reference: Bullo, *Contraction Theory for Dynamical Systems*
(ed. 2), Lemma 11.11, equation (11.21). -/
@[blueprint "ctds:eq:inf-invariance"
  (title := "Two forms of infinitesimal invariance")
  (statement := /-- Let $F : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^n$ have Jacobian
    $J(t, x)$ at every $(t, x)$ with respect to $x$, and let $\mathcal{K}$ be a subspace of
    $\mathbb{R}^n$. Then $J(t, x) \mathcal{K} \subseteq \mathcal{K}$ for all $t, x$ if and only if
    $F(t, x + \mathcal{K}) - F(t, x) \subseteq \mathcal{K}$ for all $t, x$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.11, equation~(11.21). -/)
  (proof := /-- With $\Pi_\perp$ the orthogonal projection onto $\mathcal{K}^\perp$, the map
    $s \mapsto \Pi_\perp F(t, x + s w)$ has derivative $\Pi_\perp J(t, x + s w) w$
    (\cref{lem:semicontraction-hasDerivAt-line-of-hasJacobianAt}). For $w \in \mathcal{K}$, this
    derivative vanishes identically if and only if the map is constant. -/)]
theorem infInvariance_iff
    {K : Submodule ℝ (ι → ℝ)} {F : ℝ → (ι → ℝ) → ι → ℝ} {J : ℝ → (ι → ℝ) → Matrix ι ι ℝ}
    (hF : ∀ t x, HasJacobianAt (F t) (J t x) x) :
    (∀ t x, ∀ w ∈ K, J t x *ᵥ w ∈ K) ↔ ∀ t x, ∀ w ∈ K, F t (x + w) - F t x ∈ K := by
  obtain ⟨Pr, hPr⟩ := exists_isPerpProj K
  -- along a line, `Π⊥ F` has derivative `Π⊥ J w`
  have hderiv : ∀ t x w s, HasDerivAt (fun s : ℝ ↦ Pr *ᵥ F t (x + s • w))
      (Pr *ᵥ (J t (x + s • w) *ᵥ w)) s := fun t x w s ↦ by
    simpa [Function.comp_def] using Pr.toCLM.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_line_of_hasJacobianAt (hF t) x w s)
  constructor
  · -- `Π⊥ F(x + s w)` has zero derivative, so it is constant in `s`
    intro hJ t x w hw
    apply mem_of_perpProj_mulVec_eq_zero hPr
    have hconst := is_const_of_deriv_eq_zero (f := fun s : ℝ ↦ Pr *ᵥ F t (x + s • w))
      (fun s ↦ (hderiv t x w s).differentiableAt)
      (fun s ↦ by rw [(hderiv t x w s).deriv]; exact hPr.mulVec_eq.2 _ (hJ t _ w hw)) 1 0
    simpa [mulVec_sub, sub_eq_zero] using hconst
  · -- `Π⊥ F(x + s w)` is constant in `s`, so its derivative `Π⊥ J w` at `0` vanishes
    intro hK t x w hw
    apply mem_of_perpProj_mulVec_eq_zero hPr
    have hφ : (fun s : ℝ ↦ Pr *ᵥ F t (x + s • w)) = fun _ ↦ Pr *ᵥ F t x := by
      funext s
      have := hPr.mulVec_eq.2 _ (hK t x (s • w) (K.smul_mem s hw))
      rwa [mulVec_sub, sub_eq_zero] at this
    have h0 := hderiv t x w 0
    rw [hφ] at h0
    simpa using h0.unique (hasDerivAt_const 0 _)

/-- Infinitesimal invariance of `K` is equivalent to the cascade form, in which the perpendicular
dynamics `ẋ⊥ = Π⊥ F(t, x⊥)` do not depend on `x∥`:
`Π⊥ F(t, x) = Π⊥ F(t, Π⊥ x)` for all `t, x`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.11. -/
@[blueprint "ctds:lemma:inf-invariance+cascade"
  (title := "Infinitesimal invariance and the cascade form")
  (statement := /-- Let $F : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^n$ have Jacobian
    $J(t, x)$ at every $(t, x)$ with respect to $x$, let $\mathcal{K}$ be a subspace of
    $\mathbb{R}^n$ and let $\Pi_\perp$ be the orthogonal projection onto $\mathcal{K}^\perp$
    (\cref{def:semicontraction-isPerpProj}). Then $J(t, x) \mathcal{K} \subseteq \mathcal{K}$
    for all $t, x$ if and only if $\Pi_\perp F(t, x) = \Pi_\perp F(t, \Pi_\perp x)$ for all
    $t, x$, that is, the perpendicular dynamics do not depend on the parallel component.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~11.11. -/)
  (proof := /-- By \cref{ctds:eq:inf-invariance}, invariance means
    $F(t, x + w) - F(t, x) \in \mathcal{K}$ for $w \in \mathcal{K}$. Take $w = x - \Pi_\perp x$
    for one direction. For the other, apply the cascade identity at $x + w$ and at $x$, and use
    $\Pi_\perp w = 0$. -/)]
theorem infInvariance_iff_cascade
    {K : Submodule ℝ (ι → ℝ)} {Pr : Matrix ι ι ℝ}
    {F : ℝ → (ι → ℝ) → ι → ℝ} {J : ℝ → (ι → ℝ) → Matrix ι ι ℝ}
    (hPr : IsPerpProj K Pr)
    (hF : ∀ t x, HasJacobianAt (F t) (J t x) x) :
    (∀ t x, ∀ w ∈ K, J t x *ᵥ w ∈ K) ↔ ∀ t x, Pr *ᵥ F t x = Pr *ᵥ F t (Pr *ᵥ x) := by
  rw [infInvariance_iff hF]
  constructor
  · intro hK t x
    have hx : Pr *ᵥ x + (x - Pr *ᵥ x) = x := by abel
    have h := hPr.mulVec_eq.2 _ (hK t (Pr *ᵥ x) (x - Pr *ᵥ x) (hPr x).2)
    rwa [hx, mulVec_sub, sub_eq_zero] at h
  · intro hc t x w hw
    apply mem_of_perpProj_mulVec_eq_zero hPr
    rw [mulVec_sub, hc t (x + w), hc t x, mulVec_add, hPr.mulVec_eq.2 w hw, add_zero, sub_self]

/-- Perpendicular contractivity: for every seminorm `p` and every matrix-valued `J`, if
`μ(J(t, x)) ≤ -c` for all `t, x`, then `μ(Π⊥ J(t, y)) ≤ -c` at every `y ∈ Kᗮ`, where `K` is the
kernel of `p`. When `J` is the Jacobian of a vector field, `Π⊥ J` is the Jacobian of the
perpendicular vector field.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 11.12(i). -/
@[blueprint "ctds:thm:perpcontraction:contracting"
  (title := "Perpendicular contractivity")
  (statement := /-- Let $p$ be a seminorm on $\mathbb{R}^n$ with kernel $\mathcal{K}$, let
    $\Pi_\perp$ be the orthogonal projection onto $\mathcal{K}^\perp$
    (\cref{def:semicontraction-isPerpProj}) and let
    $J : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^{n \times n}$ satisfy
    $\mu_p(J(t, x)) \le -c$ for all $t, x$ (\cref{ctds:def:semicontracting}). Then
    $\mu_p(\Pi_\perp J(t, y)) \le -c$ for all $t \in \mathbb{R}$ and $y \in \mathcal{K}^\perp$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Theorem~11.12 (i). -/)
  (proof := /-- A short corollary of \cref{ctds:eq:induced-matrix-log-seminorm:projection}:
    $\mu_p(\Pi_\perp J(t, y)) = \mu_p(J(t, y)) \le -c$. -/)]
theorem perpContraction_contracting
    {p : Seminorm ℝ (ι → ℝ)} {Pr : Matrix ι ι ℝ}
    {J : ℝ → (ι → ℝ) → Matrix ι ι ℝ} {c : ℝ}
    (hPr : IsPerpProj (kernel p) Pr)
    (hsc : IsSemicontracting p J c) :
    ∀ t, ∀ y ∈ perp (kernel p), logSeminorm p (Pr * J t y) ≤ -c := by
  intro t y _
  rw [logSeminorm_proj hPr (J t y)]
  exact hsc t y

/-- **Contraction on `Kᗮ`**: if the perpendicular field `Π⊥ G` has log seminorm at most `-c` at
every point of `Kᗮ`, two absolutely continuous curves in `Kᗮ` that follow `Π⊥ G` almost everywhere
approach each other at rate `c` in `p`. On `Kᗮ` the seminorm `p` is a norm, and the claim is
ControlLib's contraction bound in that norm. -/
@[blueprint "lem:semicontraction-seminorm-sub-le-exp-of-perpField"
  (title := "Contraction of a perpendicular vector field")
  (latexEnv := "lemma")
  (statement := /-- Let $p \neq 0$ be a seminorm on $\mathbb{R}^n$ with kernel $\mathcal{K}$, let
    $\Pi_\perp$ be the orthogonal projection onto $\mathcal{K}^\perp$
    (\cref{def:semicontraction-isPerpProj}), and let
    $G : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^n$ have Jacobian $J_G(t, y)$ at every
    $(t, y)$ with respect to $y$, with $\mu_p(\Pi_\perp J_G(t, y)) \le -c$ for all $t$ and all
    $y \in \mathcal{K}^\perp$ (\cref{ctds:def:induced-norm:log-seminorm}). Let $a, b$ be absolutely
    continuous on $[t_0, t_1]$, with values in $\mathcal{K}^\perp$, and satisfy
    $\dot a(t) = \Pi_\perp G(t, a(t))$ and $\dot b(t) = \Pi_\perp G(t, b(t))$ for almost every
    $t \in (t_0, t_1)$. Then, for every $t \in [t_0, t_1]$,
    \[ p(a(t) - b(t)) \le e^{-c (t - t_0)} p(a(t_0) - b(t_0)). \] -/)
  (proof := /-- On $\mathcal{K}^\perp$ the seminorm $p$ is a norm
    (\cref{ctds:lemma:seminorm-norm:restriction}). On this normed space the field
    $z \mapsto \Pi_\perp G(t, z)$ has derivative $\Pi_\perp J_G(t, z)$, whose log norm equals
    $\mu_p(\Pi_\perp J_G(t, z)) \le -c$, so it is one-sided Lipschitz with constant $-c$
    (\cref{thm:oneSidedLipschitz-eq-iSup-logNorm}). The contraction bound
    \cref{thm:norm-sub-le-exp-integral-of-oneSidedLipschitz} gives the claim. -/)]
theorem seminorm_sub_le_exp_of_perpField
    {p : Seminorm ℝ (ι → ℝ)} {Pr : Matrix ι ι ℝ}
    {G : ℝ → (ι → ℝ) → ι → ℝ} {JG : ℝ → (ι → ℝ) → Matrix ι ι ℝ} {c : ℝ}
    (hp : p ≠ 0)
    (hPr : IsPerpProj (kernel p) Pr)
    (hG : ∀ t y, HasJacobianAt (G t) (JG t y) y)
    (hμ : ∀ t, ∀ y ∈ perp (kernel p), logSeminorm p (Pr * JG t y) ≤ -c)
    {a b : ℝ → ι → ℝ} {t₀ t₁ : ℝ}
    (ha : AbsolutelyContinuousOnInterval a t₀ t₁)
    (ha' : ∀ᵐ t, t ∈ Ioo t₀ t₁ → HasDerivAt a (Pr *ᵥ G t (a t)) t)
    (hb : AbsolutelyContinuousOnInterval b t₀ t₁)
    (hb' : ∀ᵐ t, t ∈ Ioo t₀ t₁ → HasDerivAt b (Pr *ᵥ G t (b t)) t)
    (haK : ∀ t, a t ∈ perp (kernel p))
    (hbK : ∀ t, b t ∈ perp (kernel p)) :
    ∀ t ∈ Icc t₀ t₁, p (a t - b t) ≤ Real.exp (-c * (t - t₀)) * p (a t₀ - b t₀) := by
  have hfix : ∀ v ∈ perp (kernel p), Pr *ᵥ v = v := hPr.mulVec_eq.1
  -- `Kᗮ` carrying the norm `p`
  let N : VectorNorm ℝ (perp (kernel p)) :=
    { toSeminorm := p.comp (perp (kernel p)).subtype
      eq_zero_of_map_eq_zero' := fun z hz ↦ Subtype.ext (eq_zero_of_mem_perp_kernel p z.2 hz) }
  -- the projection `L v = Π⊥ v` onto it, and the inclusion `ιE` back into `ℝⁿ`
  let L : (ι → ℝ) →L[ℝ] WithVectorNorm N := LinearMap.toContinuousLinearMap
    ((WithVectorNorm.equiv N).toLinearMap ∘ₗ
      Pr.mulVecLin.codRestrict (perp (kernel p)) fun v ↦ (hPr v).1)
  let ιE : WithVectorNorm N →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap
    ((perp (kernel p)).subtype ∘ₗ (WithVectorNorm.equiv N).symm.toLinearMap)
  have hιL : ∀ v, ιE (L v) = Pr *ᵥ v := fun v ↦ rfl
  have hLι : ∀ z, L (ιE z) = z := fun z ↦
    WithVectorNorm.ext (Subtype.ext (hfix _ z.vec.2))
  have hLPr : ∀ v, L (Pr *ᵥ v) = L v := fun v ↦
    WithVectorNorm.ext (Subtype.ext (hfix _ (hPr v).1))
  have hιK : ∀ z, ιE z ∈ perp (kernel p) := fun z ↦ z.vec.2
  have hnorm : ∀ z, ‖z‖ = p (ιE z) := fun z ↦ rfl
  -- `Kᗮ` is nontrivial since `p ≠ 0`
  obtain ⟨v₀, hv₀⟩ : ∃ v, p v ≠ 0 := by
    by_contra h
    exact hp (Seminorm.ext fun v ↦ by simpa using not_exists_not.mp h v)
  have : Nontrivial (WithVectorNorm N) := ⟨⟨L v₀, 0, fun h ↦ hv₀ (by
    have h' := congrArg (fun z ↦ ‖z‖) h
    simp only [hnorm, hιL, map_zero] at h'
    rwa [apply_mulVec_of_isPerpProj hPr] at h')⟩⟩
  -- the field on `Kᗮ` and its derivative
  let V : ℝ → WithVectorNorm N → WithVectorNorm N := fun t z ↦ L (G t (ιE z))
  let D : ℝ → WithVectorNorm N → WithVectorNorm N →L[ℝ] WithVectorNorm N :=
    fun t z ↦ L.comp ((JG t (ιE z)).toCLM.comp ιE)
  have hV : ∀ t z, HasFDerivAt (V t) (D t z) z := fun t z ↦
    L.hasFDerivAt.comp z ((hG t (ιE z)).comp z ιE.hasFDerivAt)
  -- the induced norm of `I + h D` on `Kᗮ` is the induced seminorm of `I + h Π⊥ J`
  have hop : ∀ t z (h : ℝ), ‖(1 : WithVectorNorm N →L[ℝ] WithVectorNorm N) + h • D t z‖ =
      inducedSeminorm p (1 + h • (Pr * JG t (ιE z))) := by
    intro t z h
    have happ : ∀ w, ιE (((1 : WithVectorNorm N →L[ℝ] WithVectorNorm N) + h • D t z) w) =
        (1 + h • (Pr * JG t (ιE z))) *ᵥ ιE w := by
      intro w
      simp [D, hιL, add_mulVec, smul_mulVec, mulVec_mulVec]
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (inducedSeminorm_nonneg p _) fun w ↦ ?_
      rw [hnorm, hnorm, happ]
      exact le_inducedSeminorm p _ (hιK w)
    · refine inducedSeminorm_le p _ (norm_nonneg _) fun v hv ↦ ?_
      have h' := ((1 : WithVectorNorm N →L[ℝ] WithVectorNorm N) + h • D t z).le_opNorm (L v)
      rwa [hnorm, hnorm, happ, hιL, hfix v hv] at h'
  -- so the log norm of `D` is the log seminorm of `Π⊥ J`, at most `-c`
  have hμE : ∀ t z, _root_.logNorm (D t z) ≤ -c := by
    intro t z
    have heq : _root_.logNorm (D t z) = logSeminorm p (Pr * JG t (ιE z)) := by
      simp only [_root_.logNorm, logSeminorm, hop]
    rw [heq]
    exact hμ t _ (hιK z)
  -- the projected curves follow `V` almost everywhere
  have hcurve : ∀ {z : ℝ → ι → ℝ}, (∀ t, z t ∈ perp (kernel p)) →
      (∀ᵐ t, t ∈ Ioo t₀ t₁ → HasDerivAt z (Pr *ᵥ G t (z t)) t) →
      ∀ᵐ t, t ∈ Ioo t₀ t₁ → HasDerivAt (fun t ↦ L (z t)) (V t (L (z t))) t := by
    intro z hzK hz'
    filter_upwards [hz'] with t ht hmem
    have h := L.hasFDerivAt.comp_hasDerivAt t (ht hmem)
    rw [hLPr] at h
    have hVz : V t (L (z t)) = L (G t (z t)) := by simp only [V, hιL, hfix _ (hzK t)]
    rw [hVz]
    exact h
  have key := norm_sub_le_exp_integral_of_oneSidedLipschitz (C := univ) (v := V)
    (b := fun _ ↦ -c) intervalIntegrable_const
    (.of_forall fun t _ ↦ (oneSidedLipschitz_le_iff_logNorm_le isOpen_univ convex_univ
      (fun z _ ↦ hV t z) (-c)).2 fun z _ ↦ hμE t z)
    (L.lipschitzWith.comp_absolutelyContinuousOnInterval ha) (hcurve haK ha')
    (L.lipschitzWith.comp_absolutelyContinuousOnInterval hb) (hcurve hbK hb')
    (.of_forall fun _ _ ↦ mem_univ _) (.of_forall fun _ _ ↦ mem_univ _)
  intro t ht
  have h := key t ht
  simp only [Function.comp_apply] at h
  rw [← map_sub, ← map_sub, hnorm, hnorm, hιL, hιL, hfix _ (sub_mem (haK t) (hbK t)),
    hfix _ (sub_mem (haK t₀) (hbK t₀)), intervalIntegral.integral_const, smul_eq_mul,
    mul_comm (t - t₀)] at h
  exact h

/-- Incremental seminorm bound: for a nonzero seminorm `p`, under semicontraction and
infinitesimal invariance of the kernel, any two trajectories on `[t₀, t₁]` satisfy
`p (x t - y t) ≤ e^{-c(t - t₀)} p (x t₀ - y t₀)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 11.12(ii). -/
@[blueprint "ctds:thm:perpcontraction:trajectories"
  (title := "Incremental seminorm bound for semicontracting systems")
  (statement := /-- Let $p \neq 0$ be a seminorm on $\mathbb{R}^n$ with kernel $\mathcal{K}$,
    and let the vector field $F$ of a system with input $u$ have Jacobian $J(t, x)$ at every
    $(t, x)$. Assume $\mu_p(J(t, x)) \le -c$ for all $t, x$
    (\cref{ctds:def:semicontracting}) and
    $J(t, x) \mathcal{K} \subseteq \mathcal{K}$ for all $t, x$. Then any two trajectories $x, y$
    on $[t_0, t_1]$ satisfy
    \[ p(x(t) - y(t)) \le e^{-c (t - t_0)} p(x(t_0) - y(t_0)) \qquad
      \text{for all } t_0 \le t \le t_1. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Theorem~11.12 (ii). -/)
  (proof := /-- By the cascade form (\cref{ctds:lemma:inf-invariance+cascade}), $\Pi_\perp x$ and
    $\Pi_\perp y$ follow the perpendicular field $\Pi_\perp F$. On $\mathcal{K}^\perp$ the
    seminorm $p$ is a norm, and the log norm bound of \cref{ctds:thm:perpcontraction:contracting}
    gives the contraction bound in that norm
    (\cref{lem:semicontraction-seminorm-sub-le-exp-of-perpField}). Finally
    $p(x - y) = p(\Pi_\perp (x - y))$. -/)]
theorem perpContraction_trajectories
    {s : ContinuousSystem (ι → ℝ) U Y} {u : ℝ → U}
    {p : Seminorm ℝ (ι → ℝ)}
    {J : ℝ → (ι → ℝ) → Matrix ι ι ℝ} {c : ℝ}
    (hp : p ≠ 0)
    (hF : ∀ t x, HasJacobianAt (s.vectorField u t) (J t x) x)
    (hsc : IsSemicontracting p J c)
    (hinv : ∀ t x, ∀ w ∈ kernel p, J t x *ᵥ w ∈ kernel p)
    {x y : ℝ → ι → ℝ} {t₀ t₁ : ℝ}
    (hx : s.IsTrajectoryOn u x (Icc t₀ t₁))
    (hy : s.IsTrajectoryOn u y (Icc t₀ t₁)) :
    ∀ t ∈ Icc t₀ t₁, p (x t - y t) ≤ Real.exp (-c * (t - t₀)) * p (x t₀ - y t₀) := by
  intro t ht
  obtain ⟨Pr, hPr⟩ := exists_isPerpProj (kernel p)
  have hI : uIcc t₀ t₁ ⊆ Icc t₀ t₁ := (uIcc_of_le (ht.1.trans ht.2)).subset
  have hcas := (infInvariance_iff_cascade hPr hF).1 hinv
  -- `Π⊥ x` is absolutely continuous and follows the perpendicular field `Π⊥ F`
  have hproj : ∀ {z : ℝ → ι → ℝ}, s.IsTrajectoryOn u z (Icc t₀ t₁) →
      AbsolutelyContinuousOnInterval (fun t ↦ Pr *ᵥ z t) t₀ t₁ ∧
      ∀ᵐ r, r ∈ Ioo t₀ t₁ →
        HasDerivAt (fun t ↦ Pr *ᵥ z t) (Pr *ᵥ s.vectorField u r (Pr *ᵥ z r)) r := by
    intro z hz
    refine ⟨Pr.toCLM.lipschitzWith.comp_absolutelyContinuousOnInterval
      (hz.absolutelyContinuousOnInterval hI), ?_⟩
    filter_upwards [hz.ae_hasDerivAt] with r hr hmem
    rw [← hcas]
    exact Pr.toCLM.hasFDerivAt.comp_hasDerivAt r (hr (by rwa [interior_Icc]))
  have hmain := seminorm_sub_le_exp_of_perpField hp hPr hF
    (fun t y hy ↦ perpContraction_contracting hPr hsc t y hy)
    (hproj hx).1 (hproj hx).2 (hproj hy).1 (hproj hy).2 (fun t ↦ (hPr _).1) (fun t ↦ (hPr _).1)
    t ht
  simpa only [← mulVec_sub, apply_mulVec_of_isPerpProj hPr] using hmain

/-- Partially contracting systems: for a nonzero seminorm `p`, under semicontraction and
an invariant affine subspace `x* + K` with `x* ∈ Kᗮ`, that is, `F(t, x* + K) ⊆ K`, every
trajectory on `[t₀, t₁]` satisfies `p (x t - x*) ≤ e^{-c(t - t₀)} p (x t₀ - x*)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 11.14. -/
@[blueprint "ctds:thm:partialcontraction"
  (title := "Partially contracting systems")
  (statement := /-- Let $p \neq 0$ be a seminorm on $\mathbb{R}^n$ with kernel $\mathcal{K}$,
    and let the vector field $F$ of a system with input $u$ have Jacobian $J(t, x)$ at every
    $(t, x)$. Assume $\mu_p(J(t, x)) \le -c$ for all $t, x$
    (\cref{ctds:def:semicontracting}) and that, for some
    $x^* \in \mathcal{K}^\perp$, $F(t, x^* + w) \in \mathcal{K}$ for all $t$ and
    $w \in \mathcal{K}$. Then every trajectory $x$ on $[t_0, t_1]$ satisfies
    \[ p(x(t) - x^*) \le e^{-c (t - t_0)} p(x(t_0) - x^*) \qquad
      \text{for all } t_0 \le t \le t_1. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Theorem~11.14. -/)
  (proof := /-- The virtual field $G(t, y) = F(t, y + (x(t) - \Pi_\perp x(t)))$ has Jacobian
    $J$ shifted, so $\Pi_\perp G$ satisfies the bound of
    \cref{ctds:eq:induced-matrix-log-seminorm:projection}. Both $\Pi_\perp x$ and the constant
    $x^*$ follow $\Pi_\perp G$, by the invariance of $x^* + \mathcal{K}$, and the contraction
    bound on $\mathcal{K}^\perp$
    (\cref{lem:semicontraction-seminorm-sub-le-exp-of-perpField}) applies to them as in
    \cref{ctds:thm:perpcontraction:trajectories}. -/)]
theorem partialContraction
    {s : ContinuousSystem (ι → ℝ) U Y} {u : ℝ → U}
    {p : Seminorm ℝ (ι → ℝ)}
    {J : ℝ → (ι → ℝ) → Matrix ι ι ℝ} {c : ℝ}
    (hp : p ≠ 0)
    (hF : ∀ t x, HasJacobianAt (s.vectorField u t) (J t x) x)
    (hsc : IsSemicontracting p J c)
    {xs : ι → ℝ}
    (hxs : xs ∈ perp (kernel p))
    (haff : ∀ t, ∀ w ∈ kernel p, s.vectorField u t (xs + w) ∈ kernel p)
    {x : ℝ → ι → ℝ} {t₀ t₁ : ℝ}
    (hx : s.IsTrajectoryOn u x (Icc t₀ t₁)) :
    ∀ t ∈ Icc t₀ t₁, p (x t - xs) ≤ Real.exp (-c * (t - t₀)) * p (x t₀ - xs) := by
  intro t ht
  obtain ⟨Pr, hPr⟩ := exists_isPerpProj (kernel p)
  have hI : uIcc t₀ t₁ ⊆ Icc t₀ t₁ := (uIcc_of_le (ht.1.trans ht.2)).subset
  -- the virtual field `G(r, y) = F(r, y + Π∥ x(r))` and its Jacobian
  let G : ℝ → (ι → ℝ) → ι → ℝ := fun r y ↦ s.vectorField u r (y + (x r - Pr *ᵥ x r))
  let JG : ℝ → (ι → ℝ) → Matrix ι ι ℝ := fun r y ↦ J r (y + (x r - Pr *ᵥ x r))
  have hG : ∀ r y, HasJacobianAt (G r) (JG r y) y := by
    intro r y
    have hshift : HasFDerivAt (fun y : ι → ℝ ↦ y + (x r - Pr *ᵥ x r))
        (ContinuousLinearMap.id ℝ (ι → ℝ)) y := (hasFDerivAt_id y).add_const _
    exact (HasFDerivAt.comp y (hF r (y + (x r - Pr *ᵥ x r))) hshift).congr_fderiv
      (ContinuousLinearMap.comp_id _)
  have hμ : ∀ r, ∀ y ∈ perp (kernel p), logSeminorm p (Pr * JG r y) ≤ -c := fun r y _ ↦ by
    rw [logSeminorm_proj hPr _]
    exact hsc r _
  -- `Π⊥ x` follows the virtual field
  have hxa : ∀ᵐ r, r ∈ Ioo t₀ t₁ →
      HasDerivAt (fun t ↦ Pr *ᵥ x t) (Pr *ᵥ G r (Pr *ᵥ x r)) r := by
    filter_upwards [hx.ae_hasDerivAt] with r hr hmem
    have hxr : Pr *ᵥ x r + (x r - Pr *ᵥ x r) = x r := by abel
    simp only [G, hxr]
    exact Pr.toCLM.hasFDerivAt.comp_hasDerivAt r (hr (by rwa [interior_Icc]))
  -- `x*` is an equilibrium of the virtual field
  have hxsb : ∀ᵐ r, r ∈ Ioo t₀ t₁ → HasDerivAt (fun _ ↦ xs) (Pr *ᵥ G r xs) r :=
    .of_forall fun r _ ↦ by
      rw [show Pr *ᵥ G r xs = 0 from hPr.mulVec_eq.2 _ (haff r _ (hPr (x r)).2)]
      exact hasDerivAt_const r xs
  have hxac : AbsolutelyContinuousOnInterval (fun t ↦ Pr *ᵥ x t) t₀ t₁ :=
    Pr.toCLM.lipschitzWith.comp_absolutelyContinuousOnInterval
      (hx.absolutelyContinuousOnInterval hI)
  have hmain := seminorm_sub_le_exp_of_perpField hp hPr hG hμ hxac hxa
    (LipschitzWith.const (α := ℝ) xs).lipschitzOnWith.absolutelyContinuousOnInterval hxsb
    (fun _ ↦ (hPr _).1) (fun _ ↦ hxs) t ht
  have hsub : ∀ r, Pr *ᵥ x r - xs = Pr *ᵥ (x r - xs) := fun r ↦ by
    rw [mulVec_sub, hPr.mulVec_eq.1 xs hxs]
  rwa [hsub, hsub, apply_mulVec_of_isPerpProj hPr, apply_mulVec_of_isPerpProj hPr] at hmain

/-- The difference seminorm is `|x₁ - x₂|`. -/
@[blueprint "lem:semicontraction-diffSeminorm-apply"
  (title := "Value of the difference seminorm")
  (latexEnv := "lemma")
  (statement := /-- For $v \in \mathbb{R}^2$, the difference seminorm
    (\cref{ctds:exa:perpendicular+parallel:seminorm}) is $|v_1 - v_2|$. -/)
  (proof := /-- Unfold the definition. -/)]
theorem diffSeminorm_apply
    (v : Fin 2 → ℝ) :
    diffSeminorm v = |v 0 - v 1| := by
  simp [diffSeminorm, Real.norm_eq_abs]

/-- If `M` maps `(s, -s)` to a vector whose entries differ by `k · 2 s`, then the induced
difference seminorm of `M` is `|k|`. -/
private theorem inducedSeminorm_diffSeminorm
    {M : Matrix (Fin 2) (Fin 2) ℝ} {k : ℝ}
    (hM : ∀ s : ℝ, (M *ᵥ ![s, -s]) 0 - (M *ᵥ ![s, -s]) 1 = k * (2 * s)) :
    inducedSeminorm diffSeminorm M = |k| := by
  -- the perpendicular complement of the kernel is the line `x₂ = -x₁`
  have hperp : ∀ v ∈ perp (kernel diffSeminorm), v = ![v 0, -v 0] := by
    intro v hv
    have h1 : (1 : Fin 2 → ℝ) ∈ kernel diffSeminorm := by
      simp [mem_kernel_iff, diffSeminorm_apply]
    have h := hv 1 h1
    simp only [dotProduct, Fin.sum_univ_two, Pi.one_apply, mul_one] at h
    ext i
    fin_cases i
    · simp
    · simp
      linarith
  have hscale : ∀ v ∈ perp (kernel diffSeminorm),
      diffSeminorm (M *ᵥ v) = |k| * diffSeminorm v := by
    intro v hv
    rw [hperp v hv, diffSeminorm_apply, diffSeminorm_apply, hM, abs_mul]
    congr 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  apply le_antisymm
  · exact inducedSeminorm_le _ _ (abs_nonneg k) fun v hv ↦ (hscale v hv).le
  · have hv₀ : ![(1 : ℝ), -1] ∈ perp (kernel diffSeminorm) := by
      intro w hw
      have hw' : diffSeminorm w = 0 := hw
      rw [diffSeminorm_apply, abs_eq_zero, sub_eq_zero] at hw'
      simp [dotProduct, Fin.sum_univ_two, hw']
    have h := le_inducedSeminorm diffSeminorm M hv₀
    rw [hscale _ hv₀, diffSeminorm_apply] at h
    norm_num at h
    linarith

/-- Perpendicular and parallel dynamics, first Jacobian: for `a ∈ ℝ`, the matrix
`!![a - 1, 1; a + 1, -1]` has log seminorm `-2` for the difference seminorm.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 11.13. -/
@[blueprint "ctds:exa:perpendicular+parallel:first-log-seminorm"
  (title := "Perpendicular and parallel dynamics: log seminorm of the first Jacobian")
  (statement := /-- For $a \in \mathbb{R}$, with the difference seminorm $p(x) = |x_1 - x_2|$
    (\cref{ctds:exa:perpendicular+parallel:seminorm}),
    \[ \mu_p\Bigl(\begin{bmatrix} a - 1 & 1 \\ a + 1 & -1 \end{bmatrix}\Bigr) = -2. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Example~11.13. -/)
  (proof := /-- On $\mathcal{K}^\perp = \{(s, -s)\}$ the matrix $M$ multiplies the difference
    $2s$ by $-2$, so $\|I_2 + h M\|_p = |1 - 2 h|$, whose right derivative at $0$ is
    $-2$ (\cref{lem:derivWithin-abs-one-add-mul}). -/)]
theorem perpendicularParallel_logSeminorm_first
    (a : ℝ) :
    logSeminorm diffSeminorm !![a - 1, 1; a + 1, -1] = -2 := by
  have h : ∀ h : ℝ, inducedSeminorm diffSeminorm (1 + h • !![a - 1, 1; a + 1, -1]) =
      |1 + h * -2| := fun h ↦ inducedSeminorm_diffSeminorm fun s ↦ by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  simp only [logSeminorm, h]
  exact derivWithin_abs_one_add_mul _

/-- Perpendicular and parallel dynamics, second Jacobian: for `a, b ∈ ℝ`, the matrix
`!![a - 1, 1; 1, b - 1]` has log seminorm `(a + b)/2 - 2` for the difference seminorm.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 11.13. -/
@[blueprint "ctds:exa:perpendicular+parallel:second-log-seminorm"
  (title := "Perpendicular and parallel dynamics: log seminorm of the second Jacobian")
  (statement := /-- For $a, b \in \mathbb{R}$, with the difference seminorm
    $p(x) = |x_1 - x_2|$ (\cref{ctds:exa:perpendicular+parallel:seminorm}),
    \[ \mu_p\Bigl(\begin{bmatrix} a - 1 & 1 \\ 1 & b - 1 \end{bmatrix}\Bigr)
      = \frac{a + b}{2} - 2. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Example~11.13. -/)
  (proof := /-- On $\mathcal{K}^\perp = \{(s, -s)\}$ the matrix $M$ multiplies the difference
    $2s$ by $k = (a + b)/2 - 2$, so $\|I_2 + h M\|_p = |1 + h k|$, whose right derivative at $0$
    is $k$ (\cref{lem:derivWithin-abs-one-add-mul}). -/)]
theorem perpendicularParallel_logSeminorm_second
    (a b : ℝ) :
    logSeminorm diffSeminorm !![a - 1, 1; 1, b - 1] = (a + b) / 2 - 2 := by
  have h : ∀ h : ℝ, inducedSeminorm diffSeminorm (1 + h • !![a - 1, 1; 1, b - 1]) =
      |1 + h * ((a + b) / 2 - 2)| := fun h ↦ inducedSeminorm_diffSeminorm fun s ↦ by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  simp only [logSeminorm, h]
  exact derivWithin_abs_one_add_mul _

/-- Perpendicular and parallel dynamics, first Jacobian: for `a ∈ ℝ`, the matrix
`!![a - 1, 1; a + 1, -1]` maps `𝟙` to `a 𝟙`, so the consensus space is invariant.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 11.13. -/
@[blueprint "ctds:exa:perpendicular+parallel:first-invariant"
  (title := "Perpendicular and parallel dynamics: the first Jacobian keeps the consensus space")
  (statement := /-- For $a \in \mathbb{R}$,
    \[ \begin{bmatrix} a - 1 & 1 \\ a + 1 & -1 \end{bmatrix} \mathbb{1}_2 = a \mathbb{1}_2. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Example~11.13. -/)
  (proof := /-- Direct computation. -/)]
theorem perpendicularParallel_mulVec_one_first
    (a : ℝ) :
    !![a - 1, 1; a + 1, -1] *ᵥ (1 : Fin 2 → ℝ) = a • (1 : Fin 2 → ℝ) := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Perpendicular and parallel dynamics, second Jacobian: for `a ≠ b`, the matrix
`!![a - 1, 1; 1, b - 1]` maps `𝟙` outside the consensus space.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 11.13. -/
@[blueprint "ctds:exa:perpendicular+parallel:second-not-invariant"
  (title := "Perpendicular and parallel dynamics: the second Jacobian leaves the consensus space")
  (statement := /-- For $a, b \in \mathbb{R}$ with $a \neq b$, the vector
    \[ \begin{bmatrix} a - 1 & 1 \\ 1 & b - 1 \end{bmatrix} \mathbb{1}_2 \]
    is not in the consensus space (\cref{def:laplacian-consensusSpace}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Example~11.13. -/)
  (proof := /-- The vector is $(a, b)$, and its entries differ. -/)]
theorem perpendicularParallel_mulVec_one_not_mem_second
    {a b : ℝ}
    (hab : a ≠ b) :
    !![a - 1, 1; 1, b - 1] *ᵥ (1 : Fin 2 → ℝ) ∉ consensusSpace (Fin 2) := by
  intro hmem
  rw [consensusSpace, Submodule.mem_span_singleton] at hmem
  obtain ⟨r, hr⟩ := hmem
  have h0 := congrFun hr 0
  have h1 := congrFun hr 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  exact hab (by linarith)

end Semicontraction
