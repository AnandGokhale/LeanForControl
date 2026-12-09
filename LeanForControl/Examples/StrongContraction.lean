/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import LeanForControl.Contraction.Systems.Defs
public import LeanForControl.Examples.Lipschitz
public import LeanForControl.Stability.Continuous.Defs
public import LeanForControl.Stability.Continuous.ISS
public import LeanForControl.Stability.Discrete.Defs
public import LeanForControl.Stability.Discrete.ISS
import LeanForControl.Contraction.Properties.Entrainment
import LeanForControl.Contraction.Properties.Equilibrium
import LeanForControl.Contraction.Properties.IncrementalISS
import LeanForControl.Contraction.Properties.Robustness
import LeanForControl.Contraction.Properties.Tracking

/-!
# Examples: strongly contracting systems

Worked examples on strongly contracting vector fields that the rest of the library does not use:
the constants of the commensurability bounds `c ‖x - x⋆‖ ≤ ‖F(x)‖ ≤ Lip(F) ‖x - x⋆‖` are sharp,
attained by `F(x) = -c x`; and a vector field whose Jacobian has log norm at most `-c < 0`
everywhere has a globally exponentially stable equilibrium, a sufficient strengthening of the
Markus–Yamabe conjecture.  The estimate between nominal and perturbed trajectories is attained by
a scalar affine perturbation; and a linear field `A x` with `μ(A) < -k` perturbed by `G` with
`μ(DG) ≤ k` on a convex neighbourhood of `0` is strongly contracting on the balls about `0` inside
it, which are forward invariant.

The five families of examples (scalar, affine, the regularized saddle-point flow, the two-neuron
Hopfield network, the biochemical network) revisited under inputs and perturbations: the rates and
factors give incremental bounds, unique globally exponentially stable equilibria and fixed points,
and entrainment to periodic inputs.  For the scalar and affine families the gain and tracking
bounds are attained (constant and ramp inputs; `‖A⁻¹‖ ≤ 1 / (-μ(A))` and
`‖(I - T)⁻¹‖ ≤ 1 / (1 - ‖T‖)`, with equality for multiples of the identity); for the nonlinear
families the rate of the perturbed system, `c - b_G`, is attained by scaling perturbations, while
skew perturbations leave it unchanged.
-/

@[expose] public section

open Set
open scoped LogNorm Lipschitz

/-! ## Sharpness of the commensurability bounds -/

-- The constants of the commensurability bounds are sharp: `F(x) = -c x` on `ℝ` is strongly
-- contracting with rate exactly `c`, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 5.2.
example {c : ℝ} :
    osL (fun x : ℝ => -c * x) = ((-c : ℝ) : EReal) := by
  -- `x ↦ -c x` is the linear map `-c • 1`, whose log norm is `-c`
  have h := oneSidedLipschitz_affine ((-c) • (1 : ℝ →L[ℝ] ℝ)) 0
  rw [logNorm_smul_one] at h
  simpa using h

-- ... its minimal Lipschitz constant is `c`, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 5.2.
example {c : ℝ} (hc : 0 ≤ c) :
    Lip (fun x : ℝ => -c * x) = ENNReal.ofReal c := by
  -- `x ↦ -c x` is the linear map `-c • id`, of norm `c`
  simpa [norm_smul, abs_of_nonneg hc] using
    lipschitzConstant_affine ((-c) • ContinuousLinearMap.id ℝ ℝ) 0

-- ... and `c ‖x - 0‖ = ‖F(x)‖ = Lip(F) ‖x - 0‖`: equality throughout.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 5.2.
example {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    c * ‖x - 0‖ = ‖-c * x‖ := by
  simp [abs_of_nonneg hc]

/-! ## A strengthening of the Markus–Yamabe conjecture -/

-- If `F(0) = 0` and `μ(DF(x)) ≤ -c < 0` at every `x`, the origin is globally exponentially
-- stable.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 5.4.
example {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E]
    {s : ContinuousSystem E Unit Y} {F : E → E} {DF : E → E →L[ℝ] E} {c : ℝ}
    (hF : ∀ t x, s.F t x () = F x)
    (hDF : ∀ x, HasFDerivAt F (DF x) x)
    (hμ : ∀ x, μ (DF x) ≤ -c)
    (hc : 0 < c)
    (h0 : F 0 = 0) :
    s.GloballyExponentiallyStable 0 := by
  -- the Jacobian bound gives `osL(F) ≤ -c` on the whole space
  have hosL : osL F on univ ≤ ((-c : ℝ) : EReal) :=
    (oneSidedLipschitz_le_iff_logNorm_le isOpen_univ convex_univ (fun x _ => hDF x) (-c)).2
      fun x _ => hμ x
  exact ContinuousSystem.globallyExponentiallyStableOn_of_oneSidedLipschitz_le hF hosL hc
    (fun _ _ _ _ _ _ _ => mem_univ _) (mem_univ 0) h0

/-! ## Sharpness of the nominal-versus-perturbed estimate -/

-- The estimate between nominal and perturbed trajectories cannot be improved.  On `ℝ`, take the
-- nominal field `F(t, x) = -c x`, the perturbation `G(t, x) = ε₀ + ε₁ x` with `ε₀ ≥ 0` and
-- `0 ≤ ε₁ < c`, the nominal trajectory `x̂ ≡ 0` and `x(0) = x₀ ≥ 0`.  The perturbed solution is
-- `x(t) = e^{-(c - ε₁) t} x₀ + ε₀ / (c - ε₁) (1 - e^{-(c - ε₁) t})`, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 5.11 (iii).
example {Y : Type*} {s : ContinuousSystem ℝ Unit Y} {c ε₀ ε₁ x₀ : ℝ}
    (hs : ∀ t x, s.F t x () = -c * x + (ε₀ + ε₁ * x)) (hε₁c : ε₁ < c) :
    s.IsTrajectoryOn (fun _ => ())
      (fun t => Real.exp (-(c - ε₁) * t) * x₀ + ε₀ / (c - ε₁) * (1 - Real.exp (-(c - ε₁) * t)))
      (Ici 0) := by
  -- the perturbed field is `-(c - ε₁) x + ε₀`, continuous in `x`, so a classical solution is a
  -- trajectory
  have hv : ∀ t z, s.vectorField (fun _ => ()) t z = -(c - ε₁) * z + ε₀ := fun t z => by
    rw [ContinuousSystem.vectorField_apply, hs]
    ring
  refine (ContinuousSystem.isTrajectoryOn_iff_isIntegralCurveOn ordConnected_Ici
    (by simp only [hv]; fun_prop)).2 fun t _ => ?_
  -- differentiate the closed form: its derivative is `-(c - ε₁) x(t) + ε₀`
  have h1 : HasDerivAt (fun t => -(c - ε₁) * t) (-(c - ε₁)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(c - ε₁))
  rw [hv]
  convert ((h1.exp.mul_const x₀).add ((h1.exp.const_sub 1).const_mul
    (ε₀ / (c - ε₁)))).hasDerivWithinAt using 1
  field_simp [(sub_pos.2 hε₁c).ne']
  ring

-- ... it is nonnegative, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 5.11 (iii).
example {c ε₀ ε₁ x₀ t : ℝ} (hε₀ : 0 ≤ ε₀) (hε₁c : ε₁ < c) (hx₀ : 0 ≤ x₀) (ht : 0 ≤ t) :
    0 ≤ Real.exp (-(c - ε₁) * t) * x₀ + ε₀ / (c - ε₁) * (1 - Real.exp (-(c - ε₁) * t)) := by
  -- `e^{-(c - ε₁) t} ≤ 1` for `t ≥ 0`, so both terms are nonnegative
  have he : Real.exp (-(c - ε₁) * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  exact add_nonneg (mul_nonneg (Real.exp_pos _).le hx₀)
    (mul_nonneg (div_nonneg hε₀ (sub_pos.2 hε₁c).le) (sub_nonneg.2 he))

-- ... so the bound `‖G(t, x(t))‖ ≤ ε₀ + ε₁ ‖x(t) - x̂(t)‖` holds with equality, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 5.11 (iii).
example {c ε₀ ε₁ x₀ t : ℝ} (hε₀ : 0 ≤ ε₀) (hε₁ : 0 ≤ ε₁) (hε₁c : ε₁ < c) (hx₀ : 0 ≤ x₀)
    (ht : 0 ≤ t) :
    let x := Real.exp (-(c - ε₁) * t) * x₀ + ε₀ / (c - ε₁) * (1 - Real.exp (-(c - ε₁) * t))
    ‖ε₀ + ε₁ * x‖ = ε₀ + ε₁ * ‖x - 0‖ := by
  intro x
  -- `x(t) ≥ 0` (`e^{-(c - ε₁) t} ≤ 1`, so both terms are nonnegative), so both sides are
  -- `ε₀ + ε₁ x(t)`
  have he : Real.exp (-(c - ε₁) * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hx : 0 ≤ x := add_nonneg (mul_nonneg (Real.exp_pos _).le hx₀)
    (mul_nonneg (div_nonneg hε₀ (sub_pos.2 hε₁c).le) (sub_nonneg.2 he))
  rw [sub_zero, Real.norm_of_nonneg hx, Real.norm_of_nonneg (add_nonneg hε₀ (mul_nonneg hε₁ hx))]

-- ... and so does the estimate
-- `‖x(t) - x̂(t)‖ ≤ e^{-(c - ε₁) t} ‖x(0) - x̂(0)‖ + ε₀ / (c - ε₁) (1 - e^{-(c - ε₁) t})`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 5.11 (iii).
example {c ε₀ ε₁ x₀ t : ℝ} (hε₀ : 0 ≤ ε₀) (hε₁c : ε₁ < c) (hx₀ : 0 ≤ x₀) (ht : 0 ≤ t) :
    ‖Real.exp (-(c - ε₁) * t) * x₀ + ε₀ / (c - ε₁) * (1 - Real.exp (-(c - ε₁) * t)) - 0‖ =
      Real.exp (-(c - ε₁) * t) * ‖x₀ - 0‖ + ε₀ / (c - ε₁) * (1 - Real.exp (-(c - ε₁) * t)) := by
  -- `x(t) ≥ 0` (`e^{-(c - ε₁) t} ≤ 1`, so both terms are nonnegative) and `x₀ ≥ 0`, so both
  -- norms are the values themselves
  have he : Real.exp (-(c - ε₁) * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hx : 0 ≤ Real.exp (-(c - ε₁) * t) * x₀ + ε₀ / (c - ε₁) * (1 - Real.exp (-(c - ε₁) * t)) :=
    add_nonneg (mul_nonneg (Real.exp_pos _).le hx₀)
      (mul_nonneg (div_nonneg hε₀ (sub_pos.2 hε₁c).le) (sub_nonneg.2 he))
  rw [sub_zero, sub_zero, Real.norm_of_nonneg hx, Real.norm_of_nonneg hx₀]

/-! ## Local contractivity for systems with disturbances -/

-- Consider `ẋ = A x + G(x)` with `G` continuously differentiable, `G(0) = 0`, and a convex
-- neighbourhood `C` of `0` with `μ(A) < -k < 0` and `μ(DG(x)) ≤ k` on `C`.  Every closed ball
-- about `0` inside `C` is forward invariant, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.12.
example {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] {s : ContinuousSystem E Unit Y} {A : E →L[ℝ] E} {G : E → E}
    {DG : E → E →L[ℝ] E} {C : Set E} {k r : ℝ}
    (hs : ∀ t x, s.F t x () = A x + G x)
    (hG : ∀ x, HasFDerivAt G (DG x) x)
    (hDG : Continuous DG)
    (hG0 : G 0 = 0)
    (hA : μ A < -k)
    (hμG : ∀ x ∈ C, μ (DG x) ≤ k)
    (hr : Metric.closedBall 0 r ⊆ C) :
    s.IsForwardInvariant (fun _ => ()) (Metric.closedBall 0 r) := by
  -- the field is `A + G`
  have hv : ∀ t, s.vectorField (fun _ => ()) t = fun z => A z + G z := fun t => funext (hs t)
  -- its Jacobian is `A + DG(x)`, and subadditivity of the log norm gives
  -- `μ(A + DG(x)) ≤ μ(A) + k < 0` on `C`
  have hμ : ∀ z ∈ C, μ (A + DG z) ≤ μ A + k := fun z hz =>
    (logNorm_add_le _ _).trans (add_le_add_right (hμG z hz) _)
  -- `μ(A + DG(·))` is continuous and below `(μ(A) + k) / 2` on the compact ball, so also on a
  -- thickening `D` of it, an open convex set on which the field is strongly contracting
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall (0 : E) r).exists_thickening_subset_open
    (isOpen_lt (continuous_logNorm.comp (continuous_const.add hDG)) continuous_const)
    (fun z hz => (hμ z (hr hz)).trans_lt (by linarith) :
      Metric.closedBall 0 r ⊆ {z | μ (A + DG z) < (μ A + k) / 2})
  have hD : s.IsInfinitesimallyContractingOn (fun _ => ())
      (Metric.thickening δ (Metric.closedBall 0 r)) (-((μ A + k) / 2)) :=
    ContinuousSystem.IsInfinitesimallyContractingOn.of_logNorm (DF := fun _ z => A + DG z)
      Metric.isOpen_thickening ((convex_closedBall 0 r).thickening δ)
      (.of_forall fun t z _ => by rw [hv t]; exact A.hasFDerivAt.add (hG z))
      (.of_forall fun t z hz => by rw [neg_neg]; exact (hδU hz).le)
  -- the ball is closed and lies in the open set `D`, so it suffices that trajectories staying in
  -- `D` remain in the ball
  refine ContinuousSystem.IsForwardInvariantWithin.isForwardInvariant Metric.isOpen_thickening
    Metric.isClosed_closedBall (Metric.self_subset_thickening hδ _)
    fun t₀ t₁ y hy hy₀ hyD t ht => ?_
  rcases eq_or_lt_of_le ht.1 with rfl | ht₀
  · exact hy₀
  -- in `D` the trajectory approaches the equilibrium `0` (contraction bound), so its norm does
  -- not grow
  have h0 : s.IsTrajectoryOn (fun _ => ()) (fun _ => (0 : E)) (Icc t₀ t₁) :=
    ContinuousSystem.isTrajectoryOn_const fun t => by rw [hv t]; simp [hG0]
  have h0D : (0 : E) ∈ Metric.thickening δ (Metric.closedBall 0 r) :=
    Metric.self_subset_thickening hδ _
      (Metric.mem_closedBall_self ((norm_nonneg _).trans (mem_closedBall_zero_iff.1 hy₀)))
  rw [mem_closedBall_zero_iff]
  calc ‖y t‖ ≤ Real.exp (-(-((μ A + k) / 2)) * (t - t₀)) * ‖y t₀‖ := by
        simpa only [sub_zero] using
          hD.isContractingOn t₀ t₁ (ht₀.trans_le ht.2) y _ hy h0 hyD (fun _ _ => h0D) t ht
    _ ≤ ‖y t₀‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by nlinarith [ht₀, hA]))
    _ ≤ r := mem_closedBall_zero_iff.1 hy₀

-- ... the vector field restricted to it is strongly infinitesimally contracting with rate
-- `-μ(A) - k > 0`, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.12.
example {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] {s : ContinuousSystem E Unit Y} {A : E →L[ℝ] E} {G : E → E}
    {DG : E → E →L[ℝ] E} {C : Set E} {k r : ℝ}
    (hs : ∀ t x, s.F t x () = A x + G x)
    (hG : ∀ x, HasFDerivAt G (DG x) x)
    (hDG : Continuous DG)
    (hμG : ∀ x ∈ C, μ (DG x) ≤ k)
    (hr : Metric.closedBall 0 r ⊆ C) :
    s.IsInfinitesimallyContractingOn (fun _ => ()) (Metric.closedBall 0 r) (-μ A - k) := by
  -- on the convex ball the Jacobian bound `μ(A + DG(x)) ≤ μ(A) + k` becomes the one-sided
  -- Lipschitz bound `osL(A + G) ≤ μ(A) + k = -(-μ(A) - k)`
  have hosL : osL (fun z => A z + G z) on (Metric.closedBall 0 r) ≤
      ((-(-μ A - k) : ℝ) : EReal) := by
    rw [show -(-μ A - k) = μ A + k by ring]
    rcases lt_or_ge 0 r with hr0 | hr0
    · -- the ball has nonempty interior: the Jacobian test, and subadditivity of the log norm
      rw [← RegularPairing.ofNorm_oneSidedLipschitz,
        RegularPairing.oneSidedLipschitz_eq_iSup_logNorm (F := fun z => A z + G z) _
          (convex_closedBall 0 r)
          ⟨0, by rw [interior_closedBall _ hr0.ne']; exact Metric.mem_ball_self hr0⟩
          (fun z _ => A.hasFDerivAt.add (hG z))
          (continuous_const.add hDG).continuousOn]
      exact iSup₂_le fun z hz => EReal.coe_le_coe_iff.2
        ((logNorm_add_le _ _).trans (add_le_add_right (hμG z (hr hz)) _))
    · -- a ball of radius `r ≤ 0` has at most one point
      exact oneSidedLipschitz_le_of_forall fun x hx y hy hxy =>
        absurd (Metric.subsingleton_closedBall 0 hr0 hx hy) hxy
  -- the field is `A + G` at every time
  refine .of_forall fun t => ?_
  rw [show s.vectorField (fun _ => ()) t = fun z => A z + G z from funext (hs t)]
  exact hosL

-- ... the origin is the unique equilibrium in the ball, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.12.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] {A : E →L[ℝ] E} {G : E → E} {DG : E → E →L[ℝ] E} {C : Set E} {k r : ℝ}
    (hG : ∀ x, HasFDerivAt G (DG x) x)
    (hDG : Continuous DG)
    (hG0 : G 0 = 0)
    (hA : μ A < -k)
    (hμG : ∀ x ∈ C, μ (DG x) ≤ k)
    (hr : Metric.closedBall 0 r ⊆ C) :
    ∀ x ∈ Metric.closedBall 0 r, A x + G x = 0 → x = 0 := by
  -- on the convex ball the Jacobian bound `μ(A + DG(x)) ≤ μ(A) + k` becomes the one-sided
  -- Lipschitz bound `osL(A + G) ≤ μ(A) + k = -(-μ(A) - k)`
  have hosL : osL (fun z => A z + G z) on (Metric.closedBall 0 r) ≤
      ((-(-μ A - k) : ℝ) : EReal) := by
    rw [show -(-μ A - k) = μ A + k by ring]
    rcases lt_or_ge 0 r with hr0 | hr0
    · -- the ball has nonempty interior: the Jacobian test, and subadditivity of the log norm
      rw [← RegularPairing.ofNorm_oneSidedLipschitz,
        RegularPairing.oneSidedLipschitz_eq_iSup_logNorm (F := fun z => A z + G z) _
          (convex_closedBall 0 r)
          ⟨0, by rw [interior_closedBall _ hr0.ne']; exact Metric.mem_ball_self hr0⟩
          (fun z _ => A.hasFDerivAt.add (hG z))
          (continuous_const.add hDG).continuousOn]
      exact iSup₂_le fun z hz => EReal.coe_le_coe_iff.2
        ((logNorm_add_le _ _).trans (add_le_add_right (hμG z (hr hz)) _))
    · -- a ball of radius `r ≤ 0` has at most one point
      exact oneSidedLipschitz_le_of_forall fun x hx y hy hxy =>
        absurd (Metric.subsingleton_closedBall 0 hr0 hx hy) hxy
  intro x hx hx0
  -- the lower bound property at `x` and the equilibrium `0`, with rate `-μ(A) - k > 0`:
  -- `(-μ(A) - k) ‖x - 0‖ ≤ ‖A x + G x‖ = 0`
  have h : (-μ A - k) * ‖x - 0‖ ≤ ‖A x + G x‖ :=
    mul_norm_sub_le_norm_apply_of_oneSidedLipschitz_le hosL
      (Metric.mem_closedBall_self ((norm_nonneg _).trans (mem_closedBall_zero_iff.1 hx)))
      (by simp [hG0]) hx
  rw [hx0, norm_zero, sub_zero] at h
  exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h (by linarith [hA]))

-- ... the solutions starting in the ball exist for all `t ≥ 0`, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.12.
example {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] {s : ContinuousSystem E Unit Y} {A : E →L[ℝ] E} {G : E → E}
    {DG : E → E →L[ℝ] E} {C : Set E} {k r : ℝ}
    (hs : ∀ t x, s.F t x () = A x + G x)
    (hG : ∀ x, HasFDerivAt G (DG x) x)
    (hDG : Continuous DG)
    (hG0 : G 0 = 0)
    (hA : μ A < -k)
    (hμG : ∀ x ∈ C, μ (DG x) ≤ k)
    (hr : Metric.closedBall 0 r ⊆ C) :
    s.IsForwardCompleteOn (fun _ => ()) 0 (Metric.closedBall 0 r) := by
  -- the field is `A + G`
  have hv : ∀ t, s.vectorField (fun _ => ()) t = fun z => A z + G z := fun t => funext (hs t)
  -- the closed ball is forward invariant
  have hinv : s.IsForwardInvariant (fun _ => ()) (Metric.closedBall 0 r) := by
    -- its Jacobian is `A + DG(x)`, and subadditivity of the log norm gives
    -- `μ(A + DG(x)) ≤ μ(A) + k < 0` on `C`
    have hμ : ∀ z ∈ C, μ (A + DG z) ≤ μ A + k := fun z hz =>
      (logNorm_add_le _ _).trans (add_le_add_right (hμG z hz) _)
    -- `μ(A + DG(·))` is continuous and below `(μ(A) + k) / 2` on the compact ball, so also on a
    -- thickening `D` of it, an open convex set on which the field is strongly contracting
    obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall (0 : E) r).exists_thickening_subset_open
      (isOpen_lt (continuous_logNorm.comp (continuous_const.add hDG)) continuous_const)
      (fun z hz => (hμ z (hr hz)).trans_lt (by linarith) :
        Metric.closedBall 0 r ⊆ {z | μ (A + DG z) < (μ A + k) / 2})
    have hD : s.IsInfinitesimallyContractingOn (fun _ => ())
        (Metric.thickening δ (Metric.closedBall 0 r)) (-((μ A + k) / 2)) :=
      ContinuousSystem.IsInfinitesimallyContractingOn.of_logNorm (DF := fun _ z => A + DG z)
        Metric.isOpen_thickening ((convex_closedBall 0 r).thickening δ)
        (.of_forall fun t z _ => by rw [hv t]; exact A.hasFDerivAt.add (hG z))
        (.of_forall fun t z hz => by rw [neg_neg]; exact (hδU hz).le)
    -- the ball is closed and lies in the open set `D`, so it suffices that trajectories staying in
    -- `D` remain in the ball
    refine ContinuousSystem.IsForwardInvariantWithin.isForwardInvariant Metric.isOpen_thickening
      Metric.isClosed_closedBall (Metric.self_subset_thickening hδ _)
      fun t₀ t₁ y hy hy₀ hyD t ht => ?_
    rcases eq_or_lt_of_le ht.1 with rfl | ht₀
    · exact hy₀
    -- in `D` the trajectory approaches the equilibrium `0` (contraction bound), so its norm does
    -- not grow
    have h0 : s.IsTrajectoryOn (fun _ => ()) (fun _ => (0 : E)) (Icc t₀ t₁) :=
      ContinuousSystem.isTrajectoryOn_const fun t => by rw [hv t]; simp [hG0]
    have h0D : (0 : E) ∈ Metric.thickening δ (Metric.closedBall 0 r) :=
      Metric.self_subset_thickening hδ _
        (Metric.mem_closedBall_self ((norm_nonneg _).trans (mem_closedBall_zero_iff.1 hy₀)))
    rw [mem_closedBall_zero_iff]
    calc ‖y t‖ ≤ Real.exp (-(-((μ A + k) / 2)) * (t - t₀)) * ‖y t₀‖ := by
          simpa only [sub_zero] using
            hD.isContractingOn t₀ t₁ (ht₀.trans_le ht.2) y _ hy h0 hyD (fun _ _ => h0D) t ht
      _ ≤ ‖y t₀‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by nlinarith [ht₀, hA]))
      _ ≤ r := mem_closedBall_zero_iff.1 hy₀
  -- the field `A + G` is continuous, and trajectories from the ball stay in the compact ball
  have hGc : Continuous G := Differentiable.continuous fun z => (hG z).differentiableAt
  refine ContinuousSystem.isForwardCompleteOn_of_forall_mapsTo_isCompact ?_ fun x₀ hx₀ _ =>
    ⟨_, isCompact_closedBall 0 r, fun t₁ _ x hx hx0 => hinv 0 t₁ x hx (hx0 ▸ hx₀)⟩
  refine Continuous.continuousOn ?_
  simp only [Function.uncurry_def, hv]
  fun_prop

-- ... and satisfy `‖x(t)‖ ≤ e^{-(-μ(A) - k) t} ‖x(0)‖`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.12.
example {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] {s : ContinuousSystem E Unit Y} {A : E →L[ℝ] E} {G : E → E}
    {DG : E → E →L[ℝ] E} {C : Set E} {k r t₁ : ℝ} {x : ℝ → E}
    (hs : ∀ t x, s.F t x () = A x + G x)
    (hG : ∀ x, HasFDerivAt G (DG x) x)
    (hDG : Continuous DG)
    (hG0 : G 0 = 0)
    (hA : μ A < -k)
    (hμG : ∀ x ∈ C, μ (DG x) ≤ k)
    (hr : Metric.closedBall 0 r ⊆ C)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Icc 0 t₁))
    (hx₀ : x 0 ∈ Metric.closedBall 0 r) :
    ∀ t ∈ Icc 0 t₁, ‖x t‖ ≤ Real.exp (-(-μ A - k) * t) * ‖x 0‖ := by
  -- the field is `A + G`
  have hv : ∀ t, s.vectorField (fun _ => ()) t = fun z => A z + G z := fun t => funext (hs t)
  -- the closed ball is forward invariant
  have hinv : s.IsForwardInvariant (fun _ => ()) (Metric.closedBall 0 r) := by
    -- its Jacobian is `A + DG(x)`, and subadditivity of the log norm gives
    -- `μ(A + DG(x)) ≤ μ(A) + k < 0` on `C`
    have hμ : ∀ z ∈ C, μ (A + DG z) ≤ μ A + k := fun z hz =>
      (logNorm_add_le _ _).trans (add_le_add_right (hμG z hz) _)
    -- `μ(A + DG(·))` is continuous and below `(μ(A) + k) / 2` on the compact ball, so also on a
    -- thickening `D` of it, an open convex set on which the field is strongly contracting
    obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall (0 : E) r).exists_thickening_subset_open
      (isOpen_lt (continuous_logNorm.comp (continuous_const.add hDG)) continuous_const)
      (fun z hz => (hμ z (hr hz)).trans_lt (by linarith) :
        Metric.closedBall 0 r ⊆ {z | μ (A + DG z) < (μ A + k) / 2})
    have hD : s.IsInfinitesimallyContractingOn (fun _ => ())
        (Metric.thickening δ (Metric.closedBall 0 r)) (-((μ A + k) / 2)) :=
      ContinuousSystem.IsInfinitesimallyContractingOn.of_logNorm (DF := fun _ z => A + DG z)
        Metric.isOpen_thickening ((convex_closedBall 0 r).thickening δ)
        (.of_forall fun t z _ => by rw [hv t]; exact A.hasFDerivAt.add (hG z))
        (.of_forall fun t z hz => by rw [neg_neg]; exact (hδU hz).le)
    -- the ball is closed and lies in the open set `D`, so it suffices that trajectories staying in
    -- `D` remain in the ball
    refine ContinuousSystem.IsForwardInvariantWithin.isForwardInvariant Metric.isOpen_thickening
      Metric.isClosed_closedBall (Metric.self_subset_thickening hδ _)
      fun t₀ t₁ y hy hy₀ hyD t ht => ?_
    rcases eq_or_lt_of_le ht.1 with rfl | ht₀
    · exact hy₀
    -- in `D` the trajectory approaches the equilibrium `0` (contraction bound), so its norm does
    -- not grow
    have h0 : s.IsTrajectoryOn (fun _ => ()) (fun _ => (0 : E)) (Icc t₀ t₁) :=
      ContinuousSystem.isTrajectoryOn_const fun t => by rw [hv t]; simp [hG0]
    have h0D : (0 : E) ∈ Metric.thickening δ (Metric.closedBall 0 r) :=
      Metric.self_subset_thickening hδ _
        (Metric.mem_closedBall_self ((norm_nonneg _).trans (mem_closedBall_zero_iff.1 hy₀)))
    rw [mem_closedBall_zero_iff]
    calc ‖y t‖ ≤ Real.exp (-(-((μ A + k) / 2)) * (t - t₀)) * ‖y t₀‖ := by
          simpa only [sub_zero] using
            hD.isContractingOn t₀ t₁ (ht₀.trans_le ht.2) y _ hy h0 hyD (fun _ _ => h0D) t ht
      _ ≤ ‖y t₀‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by nlinarith [ht₀, hA]))
      _ ≤ r := mem_closedBall_zero_iff.1 hy₀
  -- on the convex ball the Jacobian bound `μ(A + DG(x)) ≤ μ(A) + k` becomes the one-sided
  -- Lipschitz bound `osL(A + G) ≤ μ(A) + k = -(-μ(A) - k)`
  have hosL : osL (fun z => A z + G z) on (Metric.closedBall 0 r) ≤
      ((-(-μ A - k) : ℝ) : EReal) := by
    rw [show -(-μ A - k) = μ A + k by ring]
    rcases lt_or_ge 0 r with hr0 | hr0
    · -- the ball has nonempty interior: the Jacobian test, and subadditivity of the log norm
      rw [← RegularPairing.ofNorm_oneSidedLipschitz,
        RegularPairing.oneSidedLipschitz_eq_iSup_logNorm (F := fun z => A z + G z) _
          (convex_closedBall 0 r)
          ⟨0, by rw [interior_closedBall _ hr0.ne']; exact Metric.mem_ball_self hr0⟩
          (fun z _ => A.hasFDerivAt.add (hG z))
          (continuous_const.add hDG).continuousOn]
      exact iSup₂_le fun z hz => EReal.coe_le_coe_iff.2
        ((logNorm_add_le _ _).trans (add_le_add_right (hμG z (hr hz)) _))
    · -- a ball of radius `r ≤ 0` has at most one point
      exact oneSidedLipschitz_le_of_forall fun x hx y hy hxy =>
        absurd (Metric.subsingleton_closedBall 0 hr0 hx hy) hxy
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp
  -- the trajectory stays in the ball, where the field is contracting with rate `-μ(A) - k`
  -- towards the equilibrium `0`: the contraction bound
  have hcontr : s.IsInfinitesimallyContractingOn (fun _ => ()) (Metric.closedBall 0 r)
      (-μ A - k) := .of_forall fun t => by rw [hv t]; exact hosL
  have h0 : s.IsTrajectoryOn (fun _ => ()) (fun _ => (0 : E)) (Icc 0 t₁) :=
    ContinuousSystem.isTrajectoryOn_const fun t => by rw [hv t]; simp [hG0]
  have h0r : (0 : E) ∈ Metric.closedBall 0 r :=
    Metric.mem_closedBall_self ((norm_nonneg _).trans (mem_closedBall_zero_iff.1 hx₀))
  simpa using hcontr.isContractingOn 0 t₁ (ht0.trans_le ht.2) x _ hx h0 (hinv 0 t₁ x hx hx₀)
    (fun _ _ => h0r) t ht

/-! ## The scalar family under inputs -/

section ScalarFamily

open Filter Topology
open scoped NNReal

-- Under an input, `ẋ = -a x - b x³ + u(t)` with `b ≥ 0` is infinitesimally contracting with rate
-- `a`, for every `b` and every input, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.25.
example {a b : ℝ} (hb : 0 ≤ b) {Y : Type*} {s : ContinuousSystem ℝ ℝ Y}
    (hF : ∀ t x v, s.F t x v = -a * x - b * x ^ 3 + v)
    (u : ℝ → ℝ) :
    s.IsInfinitesimallyContractingOn u univ a := by
  -- the input cancels from increments; `osL(-a x - b x³) = -a` (equation (4.45))
  refine Filter.Eventually.of_forall fun t => le_of_eq ?_
  rw [show s.vectorField u t = fun x => -a * x - b * x ^ 3 + u t from funext fun x => hF t x _,
    oneSidedLipschitz_add_const, ← RegularPairing.ofNorm_oneSidedLipschitz,
    RegularPairing.oneSidedLipschitz_neg_mul_sub_mul_cube hb]

-- ... and `x(k + 1) = q x(k) / (1 + b |x(k)|) + u(k)` is contracting with factor `q`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.25.
example {q : ℝ≥0} {b : ℝ} (hb : 0 ≤ b) {Y : Type*} {s : DiscreteSystem ℝ ℝ Y}
    (hF : ∀ k x v, s.F k x v = q * x / (1 + b * |x|) + v)
    (u : ℕ → ℝ) :
    s.IsContractingOn u univ q := by
  -- the input cancels from increments; `Lip(q x / (1 + b |x|)) = q` (equation (4.46))
  intro k
  rw [show s.vectorField u k = fun x => q * x / (1 + b * |x|) + u k from funext fun x => hF k x _,
    lipschitzConstant_add_const, lipschitzConstant_mul_div_one_add_mul_abs q hb]

-- Two solutions driven by the same input satisfy `|x(t) - y(t)| ≤ e^{-a t} |x(0) - y(0)|`, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.25.
example {a b : ℝ} (hb : 0 ≤ b) {Y : Type*} {s : ContinuousSystem ℝ ℝ Y}
    (hF : ∀ t x v, s.F t x v = -a * x - b * x ^ 3 + v)
    {u : ℝ → ℝ} {x y : ℝ → ℝ} {t₁ : ℝ}
    (hx : s.IsTrajectoryOn u x (Icc 0 t₁))
    (hy : s.IsTrajectoryOn u y (Icc 0 t₁)) :
    ∀ t ∈ Icc 0 t₁, |x t - y t| ≤ Real.exp (-a * t) * |x 0 - y 0| := by
  -- the system is infinitesimally contracting with rate `a`: the input cancels from increments,
  -- and `osL(-a x - b x³) = -a` (equation (4.45))
  have hs : s.IsInfinitesimallyContractingOn u univ a := by
    refine Filter.Eventually.of_forall fun t => le_of_eq ?_
    rw [show s.vectorField u t = fun x => -a * x - b * x ^ 3 + u t from funext fun x => hF t x _,
      oneSidedLipschitz_add_const, ← RegularPairing.ofNorm_oneSidedLipschitz,
      RegularPairing.oneSidedLipschitz_neg_mul_sub_mul_cube hb]
  intro t ht
  rcases (ht.1.trans ht.2).lt_or_eq with h0 | h0
  · -- the contraction bound on `[0, t₁]`
    simpa using hs.isContractingOn 0 t₁ h0 x y hx hy (fun _ _ => trivial) (fun _ _ => trivial) t ht
  · -- `t₁ = 0`: the window is `{0}`
    obtain rfl : t = 0 := le_antisymm (h0 ▸ ht.2) ht.1
    simp

-- ... and `|x(k) - y(k)| ≤ q^k |x(0) - y(0)|`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.25.
example {q : ℝ≥0} {b : ℝ} (hb : 0 ≤ b) {Y : Type*} {s : DiscreteSystem ℝ ℝ Y}
    (hF : ∀ k x v, s.F k x v = q * x / (1 + b * |x|) + v)
    {u : ℕ → ℝ} {x y : ℕ → ℝ}
    (hx : s.IsTrajectory u x)
    (hy : s.IsTrajectory u y)
    (k : ℕ) :
    |x k - y k| ≤ q ^ k * |x 0 - y 0| := by
  -- every next-state map is `q`-Lipschitz (equation (4.46)), the input cancelling from increments
  have hg : LipschitzWith q fun x : ℝ => q * x / (1 + b * |x|) :=
    lipschitzOnWith_univ.1
      (lipschitzConstant_le_iff.1 (lipschitzConstant_mul_div_one_add_mul_abs q hb).le)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hx k, hy k, DiscreteSystem.vectorField_apply, DiscreteSystem.vectorField_apply, hF, hF,
      add_sub_add_right_eq_sub, pow_succ', mul_assoc]
    calc |q * x k / (1 + b * |x k|) - q * y k / (1 + b * |y k|)| ≤ q * |x k - y k| := by
          simpa only [Real.dist_eq] using hg.dist_le_mul (x k) (y k)
      _ ≤ q * (q ^ k * |x 0 - y 0|) := mul_le_mul_of_nonneg_left ih q.2

-- For a constant input `ū` and `a > 0`, the equilibrium is unique, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.25.
example {a b ū : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∃! xstar : ℝ, -a * xstar - b * xstar ^ 3 + ū = 0 := by
  -- Theorem 5.1 (ii) on the whole line
  refine existsUnique_eq_zero_of_oneSidedLipschitz_le (F := fun x : ℝ => -a * x - b * x ^ 3 + ū)
    (by fun_prop) (le_of_eq ?_) ha
  rw [oneSidedLipschitz_add_const, ← RegularPairing.ofNorm_oneSidedLipschitz,
    RegularPairing.oneSidedLipschitz_neg_mul_sub_mul_cube hb]

-- ... and globally exponentially stable; ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.25.
example {a b ū xstar : ℝ} (ha : 0 < a) (hb : 0 ≤ b) {Y : Type*} {s : ContinuousSystem ℝ Unit Y}
    (hF : ∀ t x, s.F t x () = -a * x - b * x ^ 3 + ū)
    (hxstar : -a * xstar - b * xstar ^ 3 + ū = 0) :
    s.GloballyExponentiallyStable xstar := by
  -- Theorem 5.1 (ii) on the whole line, with `osL = -a` (equation (4.45))
  refine ContinuousSystem.globallyExponentiallyStableOn_of_oneSidedLipschitz_le
    (F := fun x => -a * x - b * x ^ 3 + ū) hF (le_of_eq ?_) ha (fun _ _ _ _ _ _ _ => trivial)
    trivial hxstar
  rw [oneSidedLipschitz_add_const, ← RegularPairing.ofNorm_oneSidedLipschitz,
    RegularPairing.oneSidedLipschitz_neg_mul_sub_mul_cube hb]

-- ... for `q < 1` the fixed point is unique, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.25.
example {q : ℝ≥0} {b ū : ℝ} (hq : q < 1) (hb : 0 ≤ b) :
    ∃! xstar : ℝ, q * xstar / (1 + b * |xstar|) + ū = xstar := by
  -- Banach's theorem (Theorem 1.8)
  have hT : ContractingWith q fun x : ℝ => q * x / (1 + b * |x|) + ū := by
    -- the input cancels from increments; `Lip(q x / (1 + b |x|)) = q` (equation (4.46))
    refine ⟨hq, lipschitzOnWith_univ.1 (lipschitzConstant_le_iff.1 (le_of_eq ?_))⟩
    rw [lipschitzConstant_add_const, lipschitzConstant_mul_div_one_add_mul_abs q hb]
  exact hT.banach_existsUniqueFixedPt

-- ... and globally exponentially (geometrically) stable.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.25.
example {q : ℝ≥0} {b ū xstar : ℝ} (hq : q < 1) (hb : 0 ≤ b) {Y : Type*}
    {s : DiscreteSystem ℝ Unit Y}
    (hF : ∀ k x, s.F k x () = q * x / (1 + b * |x|) + ū)
    (hxstar : q * xstar / (1 + b * |xstar|) + ū = xstar) :
    s.GloballyExponentiallyStable xstar := by
  -- the next-state map is `q`-Lipschitz (equation (4.46)), with `q < 1`
  refine DiscreteSystem.globallyExponentiallyStableOn_of_lipschitzOnWith
    (T := fun x => q * x / (1 + b * |x|) + ū) hF (lipschitzConstant_le_iff.1 (le_of_eq ?_)) hq
    (mapsTo_univ _ _) trivial hxstar
  rw [lipschitzConstant_add_const, lipschitzConstant_mul_div_one_add_mul_abs q hb]

-- The bounds are sharp: for `b = 0` they hold with equality, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.25.
example {a : ℝ} {Y : Type*} {s : ContinuousSystem ℝ ℝ Y}
    (hF : ∀ t x v, s.F t x v = -a * x + v)
    {u : ℝ → ℝ} {x y : ℝ → ℝ} {t₁ : ℝ}
    (hx : s.IsTrajectoryOn u x (Icc 0 t₁))
    (hy : s.IsTrajectoryOn u y (Icc 0 t₁)) :
    ∀ t ∈ Icc 0 t₁, |x t - y t| = Real.exp (-a * t) * |x 0 - y 0| := by
  -- `y(t) + e^{-a t} (x(0) - y(0))` is a solution from `x(0)`, so it is `x` by uniqueness
  have hs : s.IsInfinitesimallyContractingOn u univ a :=
    ContinuousSystem.IsInfinitesimallyContractingOn.of_affine (-a • 1 : ℝ →L[ℝ] ℝ) u
      (fun t x => by simp [hF]) (logNorm_smul_one (-a)).le
  have hz : s.IsTrajectoryOn u (fun τ => y τ + Real.exp (-a * τ) * (x 0 - y 0)) (Icc 0 t₁) := by
    -- the field is affine in the state: along `y + w` it is the field along `y` plus `-a w`, and
    -- `w(τ) = e^{-a τ} (x(0) - y(0))` is the integral of `-a w`
    intro c e hce hsub
    obtain ⟨hint, heq⟩ := hy c e hce hsub
    have hexp (τ : ℝ) : HasDerivAt (fun τ => Real.exp (-a * τ) * (x 0 - y 0))
        (-a * (Real.exp (-a * τ) * (x 0 - y 0))) τ := by
      convert (((hasDerivAt_id' τ).const_mul (-a)).exp.mul_const (x 0 - y 0)) using 1
      ring
    have hint' : IntervalIntegrable (fun τ => -a * (Real.exp (-a * τ) * (x 0 - y 0)))
        MeasureTheory.volume c e := by
      apply Continuous.intervalIntegrable
      fun_prop
    have hfun : (fun τ => s.vectorField u τ (y τ + Real.exp (-a * τ) * (x 0 - y 0))) =
        fun τ => s.vectorField u τ (y τ) + -a * (Real.exp (-a * τ) * (x 0 - y 0)) := by
      funext τ
      simp only [ContinuousSystem.vectorField_apply, hF]
      ring
    rw [hfun, intervalIntegral.integral_add hint hint', ← heq,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hexp τ) hint']
    exact ⟨hint.add hint', by ring⟩
  intro t ht
  rw [hs.eqOn hx hz (fun _ _ => trivial) (fun _ _ => trivial) (by simp) ht, add_sub_cancel_left,
    abs_mul, abs_of_pos (Real.exp_pos _)]

-- ... in both time domains.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.25.
example {q : ℝ≥0} {Y : Type*} {s : DiscreteSystem ℝ ℝ Y}
    (hF : ∀ k x v, s.F k x v = q * x + v)
    {u : ℕ → ℝ} {x y : ℕ → ℝ}
    (hx : s.IsTrajectory u x)
    (hy : s.IsTrajectory u y)
    (k : ℕ) :
    |x k - y k| = q ^ k * |x 0 - y 0| := by
  -- the increment is multiplied by `q` at each step
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hx k, hy k, DiscreteSystem.vectorField_apply, DiscreteSystem.vectorField_apply, hF, hF,
      add_sub_add_right_eq_sub, ← mul_sub, abs_mul, NNReal.abs_eq, ih]
    ring

-- The cubic term explains why the bounds do not depend on `b`: `x ↦ -b x³` has one-sided
-- Lipschitz constant `sup_x (-3 b x²) = 0`, so it is a perturbation with `b_G = 0` in
-- Theorem 5.10 (i).
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.25.
example {b : ℝ} (hb : 0 ≤ b) :
    osL (fun x : ℝ => -b * x ^ 3) = 0 := by
  -- equation (4.45) at `a = 0`
  rw [show (fun x : ℝ => -b * x ^ 3) = fun x => -0 * x - b * x ^ 3 from funext fun x => by ring,
    ← RegularPairing.ofNorm_oneSidedLipschitz,
    RegularPairing.oneSidedLipschitz_neg_mul_sub_mul_cube hb]
  simp

-- With the input measured in the state norm (`ℓ = 1`), the system is exponentially incrementally
-- input-to-state stable with gain `1 / a`, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.25.
example {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) {Y : Type*} {s : ContinuousSystem ℝ ℝ Y}
    (hF : ∀ t x v, s.F t x v = -a * x - b * x ^ 3 + v) :
    s.ExponentiallyIncrementallyInputToStateStableWith univ 1 a (1 / a) := by
  -- Corollary 5.8 (ii) with `c = a`, `ℓ = 1`
  have hosL : ∀ t ≥ (0 : ℝ), ∀ v ∈ (univ : Set ℝ),
      osL (fun z => s.F t z v) ≤ ((-a : ℝ) : EReal) := by
    -- the input cancels from increments; `osL(-a x - b x³) = -a` (equation (4.45))
    intro t _ v _
    simp only [hF]
    rw [oneSidedLipschitz_add_const, ← RegularPairing.ofNorm_oneSidedLipschitz,
      RegularPairing.oneSidedLipschitz_neg_mul_sub_mul_cube hb]
  -- the input enters additively: `F(t, z, ·)` is an isometry
  have hℓ : ∀ t ≥ (0 : ℝ), ∀ z, LipschitzOnWith 1 (fun v => s.F t z v) (univ : Set ℝ) := by
    intro t _ z
    simp only [hF]
    exact (isometry_add_left _).lipschitzWith.lipschitzOnWith
  simpa using
    ContinuousSystem.exponentiallyIncrementallyInputToStateStableWith_of_oneSidedLipschitz hosL
      hℓ ha

-- ... and with gain `1 / (1 - q)` in discrete time.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.25.
example {q : ℝ≥0} {b : ℝ} (hq : q < 1) (hb : 0 ≤ b) {Y : Type*} {s : DiscreteSystem ℝ ℝ Y}
    (hF : ∀ k x v, s.F k x v = q * x / (1 + b * |x|) + v) :
    s.ExponentiallyIncrementallyInputToStateStableWith univ 1 q (1 / (1 - q)) := by
  -- Corollary 5.21 (ii) with `ρ = q`, `ℓ = 1`
  have hρ : ∀ k, ∀ v ∈ (univ : Set ℝ), LipschitzWith q (fun z => s.F k z v) := by
    -- the input cancels from increments; `Lip(q x / (1 + b |x|)) = q` (equation (4.46))
    intro k v _
    simp only [hF]
    refine lipschitzOnWith_univ.1 (lipschitzConstant_le_iff.1 (le_of_eq ?_))
    rw [lipschitzConstant_add_const, lipschitzConstant_mul_div_one_add_mul_abs q hb]
  -- the input enters additively: `F(k, z, ·)` is an isometry
  have hℓ : ∀ k z, LipschitzOnWith 1 (fun v => s.F k z v) (univ : Set ℝ) := by
    intro k z
    simp only [hF]
    exact (isometry_add_left _).lipschitzWith.lipschitzOnWith
  simpa [NNReal.coe_sub hq.le] using
    DiscreteSystem.exponentiallyIncrementallyInputToStateStableWith_of_lipschitzWith hρ hℓ hq

-- The gains are attained for `b = 0`: the equilibrium under a constant input `ū` is `ū / a`, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.25.
example {a ū : ℝ} (ha : 0 < a) {Y : Type*} {s : ContinuousSystem ℝ ℝ Y}
    (hF : ∀ t x v, s.F t x v = -a * x + v) :
    s.IsTrajectory (fun _ => ū) (fun _ => ū / a) := by
  -- `-a (ū / a) + ū = 0`
  exact ContinuousSystem.isTrajectoryOn_const fun t => by
    simp only [ContinuousSystem.vectorField_apply, hF]
    field_simp
    ring

-- ... so the equilibria under `ux` and `uy` are at distance exactly `1 / a` times the input
-- difference; ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.25.
example {a : ℝ} (ha : 0 < a) (ux uy : ℝ) :
    |ux / a - uy / a| = 1 / a * |ux - uy| := by
  rw [← sub_div, abs_div, abs_of_pos ha]
  ring

-- ... in discrete time, for `b = 0` and also for `q = 0`, the fixed point under `ū` is
-- `ū / (1 - q)`, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.25.
example {q : ℝ≥0} {b ū : ℝ} (hq : q < 1) (hbq : b = 0 ∨ q = 0) {Y : Type*}
    {s : DiscreteSystem ℝ ℝ Y}
    (hF : ∀ k x v, s.F k x v = q * x / (1 + b * |x|) + v) :
    s.IsTrajectory (fun _ => ū) (fun _ => ū / (1 - q)) := by
  -- for `b = 0` and for `q = 0` the next-state map is `x ↦ q x + ū`
  have h1 : (1 - q : ℝ) ≠ 0 := (sub_pos.2 (by exact_mod_cast hq)).ne'
  intro k
  simp only [DiscreteSystem.vectorField_apply, hF]
  rcases hbq with rfl | rfl
  · simp only [zero_mul, add_zero, div_one]
    field_simp
    ring
  · simp

-- ... and the fixed points under `ux` and `uy` are at distance exactly `1 / (1 - q)` times the
-- input difference.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.25.
example {q : ℝ≥0} (hq : q < 1) (ux uy : ℝ) :
    |ux / (1 - q) - uy / (1 - q)| = 1 / (1 - q) * |ux - uy| := by
  have hq' : (q : ℝ) < 1 := by exact_mod_cast hq
  rw [← sub_div, abs_div, abs_of_pos (sub_pos.2 hq')]
  ring

-- For the ramp `u(t) = v t` and `b = 0`, the tracking error `x(t) - u(t) / a` converges to
-- `-v / a²`, of absolute value the asymptotic tracking bound `|v| / a²` of Theorem 5.13 (ii)
-- with `ℓ = 1`; ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.25.
example {a v : ℝ} (ha : 0 < a) {Y : Type*} {s : ContinuousSystem ℝ ℝ Y}
    (hF : ∀ t x v, s.F t x v = -a * x + v)
    {x : ℝ → ℝ}
    (hx : s.IsTrajectoryOn (fun t => v * t) x (Ici 0)) :
    Tendsto (fun t => x t - v * t / a) atTop (𝓝 (-v / a ^ 2)) := by
  -- `v t / a - v / a²` is a solution, which every solution approaches
  have hs : s.IsInfinitesimallyContractingOn (fun t => v * t) univ a :=
    ContinuousSystem.IsInfinitesimallyContractingOn.of_affine (-a • 1 : ℝ →L[ℝ] ℝ) (fun t => v * t)
      (fun t x => by simp [hF]) (logNorm_smul_one (-a)).le
  have hz : s.IsTrajectoryOn (fun t => v * t) (fun t => v * t / a - v / a ^ 2) (Ici 0) := by
    refine ContinuousSystem.isTrajectoryOn_of_isIntegralCurveOn (fun t _ => ?_) fun c e _ _ => ?_
    · refine ((((hasDerivAt_id' t).const_mul v).div_const a).sub_const
        (v / a ^ 2)).hasDerivWithinAt.congr_deriv ?_
      simp only [ContinuousSystem.vectorField_apply, hF]
      field_simp
      ring
    · simp only [ContinuousSystem.vectorField_apply, hF]
      exact (by fun_prop : Continuous fun τ => -a * (v * τ / a - v / a ^ 2) + v * τ)
        |>.intervalIntegrable c e
  have hb (t : ℝ) (ht : 0 ≤ t) : ‖x t - v * t / a - -v / a ^ 2‖ ≤
      Real.exp (-a * t) * ‖x 0 - (v * 0 / a - v / a ^ 2)‖ := by
    have h := hs.isContractingOn 0 (t + 1) (by linarith) x _ (hx.mono Icc_subset_Ici_self)
      (hz.mono Icc_subset_Ici_self) (fun _ _ => trivial) (fun _ _ => trivial) t ⟨ht, by linarith⟩
    rw [sub_zero] at h
    calc ‖x t - v * t / a - -v / a ^ 2‖ = ‖x t - (v * t / a - v / a ^ 2)‖ := by
          congr 1
          ring
      _ ≤ _ := h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _)
    ((eventually_ge_atTop 0).mono hb) ?_
  generalize ‖x 0 - (v * 0 / a - v / a ^ 2)‖ = C
  simpa using (Real.tendsto_exp_comp_nhds_zero.2
    (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 ha))).mul_const C

-- ... for the ramp `u(k) = v k`, with `b = 0` or `q = 0`, the tracking error
-- `x(k) - u(k) / (1 - q)` converges to `-v / (1 - q)²`, of absolute value the asymptotic tracking
-- bound of Theorem 5.24 (ii); ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.25.
example {q : ℝ≥0} {b v : ℝ} (hq : q < 1) (hbq : b = 0 ∨ q = 0) {Y : Type*}
    {s : DiscreteSystem ℝ ℝ Y}
    (hF : ∀ k x v, s.F k x v = q * x / (1 + b * |x|) + v)
    {x : ℕ → ℝ}
    (hx : s.IsTrajectory (fun k => v * k) x) :
    Tendsto (fun k : ℕ => x k - v * k / (1 - q)) atTop (𝓝 (-v / (1 - q) ^ 2)) := by
  -- `v k / (1 - q) - v / (1 - q)²` is a solution, which every solution approaches
  have hq' : (q : ℝ) < 1 := by exact_mod_cast hq
  have h1 : (1 - q : ℝ) ≠ 0 := (sub_pos.2 hq').ne'
  -- for `b = 0` and for `q = 0` the next-state map is `x ↦ q x + v`
  have hF' : ∀ k z w, s.F k z w = q * z + w := by
    intro k z w
    rw [hF]
    rcases hbq with rfl | rfl <;> simp
  -- the distance to the solution is multiplied by `q` at each step
  have he (k : ℕ) : x k - (v * k / (1 - q) - v / (1 - q) ^ 2) =
      (q : ℝ) ^ k * (x 0 - (0 - v / (1 - q) ^ 2)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hx k, DiscreteSystem.vectorField_apply, hF', show (q : ℝ) ^ (k + 1) *
        (x 0 - (0 - v / (1 - q) ^ 2)) = q * (q ^ k * (x 0 - (0 - v / (1 - q) ^ 2))) by ring, ← ih]
      push_cast
      field_simp
      ring
  have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one q.coe_nonneg hq').mul_const
    (x 0 - (0 - v / (1 - q) ^ 2))).add_const (-v / (1 - q) ^ 2)
  rw [zero_mul, zero_add] at hlim
  exact hlim.congr fun k => by linear_combination -he k

-- ... for `b > 0` the same constants certify the same bounds (conservative ones, see the two
-- limits below): along the ramp, `limsup |x(t) - x⋆(v t)| ≤ |v| / a²` for the equilibrium map
-- `x⋆`, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.25.
example {a b v : ℝ} (ha : 0 < a) (hb : 0 ≤ b) {Y : Type*} {s : ContinuousSystem ℝ ℝ Y}
    (hF : ∀ t x v, s.F t x v = -a * x - b * x ^ 3 + v)
    {xstar : ℝ → ℝ}
    (hxstar : ∀ w, -a * xstar w - b * xstar w ^ 3 + w = 0)
    {x : ℝ → ℝ}
    (hx : s.IsTrajectoryOn (fun t => v * t) x (Ici 0)) :
    limsup (fun t => |x t - xstar (v * t)|) atTop ≤ |v| / a ^ 2 := by
  -- Theorem 5.13 (ii) with `L⋆ = 1 / a` from Theorem 5.13 (i)
  have hosL : ∀ w ∈ (univ : Set ℝ),
      osL (fun z => -a * z - b * z ^ 3 + w) ≤ ((-a : ℝ) : EReal) := by
    -- the input cancels from increments; `osL(-a x - b x³) = -a` (equation (4.45))
    intro w _
    rw [oneSidedLipschitz_add_const, ← RegularPairing.ofNorm_oneSidedLipschitz,
      RegularPairing.oneSidedLipschitz_neg_mul_sub_mul_cube hb]
  lift a to ℝ≥0 using ha.le
  have hc : 0 < a := NNReal.coe_pos.1 ha
  -- Theorem 5.13 (i): the equilibrium map is `1 / a`-Lipschitz
  have hLstar := lipschitzOnWith_equilibrium_of_oneSidedLipschitz_le
    (F := fun z w => -a * z - b * z ^ 3 + w) (c := a) (ℓ := 1) hosL hc
    (fun z => (isometry_add_left _).lipschitzWith.lipschitzOnWith) (fun w _ => hxstar w)
  have h := hx.limsup_norm_sub_equilibrium_le (F := fun z w => -a * z - b * z ^ 3 + w)
    (u' := fun _ => v) hF
    (by fun_prop : Continuous fun p : ℝ × ℝ => -a * p.1 - b * p.1 ^ 3 + p.2).continuousOn hosL hc
    (fun w _ => hxstar w) hLstar
    (fun t _ => by simpa using ((hasDerivAt_id t).const_mul v).hasDerivWithinAt)
    continuousOn_const (mapsTo_univ _ _) isBoundedUnder_const
  simp only [limsup_const, Real.norm_eq_abs, NNReal.coe_div, NNReal.coe_one] at h
  exact h.trans_eq (by ring)

-- ... and `limsup |x(k) - x⋆(v k)| ≤ |v| / (1 - q)²` for the fixed-point map `x⋆`, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.25.
example {q : ℝ≥0} {b v : ℝ} (hq : q < 1) (hb : 0 ≤ b) {Y : Type*} {s : DiscreteSystem ℝ ℝ Y}
    (hF : ∀ k x v, s.F k x v = q * x / (1 + b * |x|) + v)
    {xstar : ℝ → ℝ}
    (hxstar : ∀ w, q * xstar w / (1 + b * |xstar w|) + w = xstar w)
    {x : ℕ → ℝ}
    (hx : s.IsTrajectory (fun k => v * k) x) :
    limsup (fun k : ℕ => |x k - xstar (v * k)|) atTop ≤ |v| / (1 - q) ^ 2 := by
  -- Theorem 5.24 (ii) with `L⋆ = 1 / (1 - q)` from Theorem 5.24 (i)
  have hT : ∀ w, LipschitzWith q fun z : ℝ => q * z / (1 + b * |z|) + w := by
    -- the input cancels from increments; `Lip(q x / (1 + b |x|)) = q` (equation (4.46))
    intro w
    refine lipschitzOnWith_univ.1 (lipschitzConstant_le_iff.1 (le_of_eq ?_))
    rw [lipschitzConstant_add_const, lipschitzConstant_mul_div_one_add_mul_abs q hb]
  -- Theorem 5.24 (i): the fixed-point map is `1 / (1 - q)`-Lipschitz (Theorem 1.11 (ii))
  have hLstar : LipschitzWith (1 / (1 - q)) xstar :=
    parametrized_contraction_lipschitzWith (T := fun p : ℝ × ℝ => q * p.1 / (1 + b * |p.1|) + p.2)
      (fun w => ⟨hq, hT w⟩) hxstar
      (fun z => (isometry_add_left (q * z / (1 + b * |z|) : ℝ)).lipschitzWith)
  have hΔ (k : ℕ) : dist (v * ((k + 1 : ℕ) : ℝ)) (v * (k : ℝ)) = |v| := by
    rw [Real.dist_eq, Nat.cast_succ, mul_add, mul_one, add_sub_cancel_left]
  have h := DiscreteSystem.IsTrajectory.limsup_dist_fixedPoint_le
    (T := fun z w => q * z / (1 + b * |z|) + w) (𝒰 := univ) hF (fun w _ => hT w) hq
    (fun w _ => hxstar w) hLstar.lipschitzOnWith (fun _ => trivial)
    (by simp only [hΔ]; exact isBoundedUnder_const) hx
  simp only [hΔ, limsup_const] at h
  simp only [Real.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_sub hq.le] at h
  refine h.trans_eq ?_
  rw [div_div, ← pow_two, one_div_mul_eq_div]

-- ... and for `b > 0` these bounds are conservative: along the ramp the tracking error tends to
-- `0`, since the equilibrium map flattens (`x⋆'(w) = 1 / (a + 3 b x⋆(w)²) → 0`), ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.25.
example {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) {Y : Type*} {s : ContinuousSystem ℝ ℝ Y}
    (hF : ∀ t x v, s.F t x v = -a * x - b * x ^ 3 + v)
    {xstar : ℝ → ℝ}
    (hxstar : ∀ w, -a * xstar w - b * xstar w ^ 3 + w = 0)
    {x : ℝ → ℝ}
    (hx : s.IsTrajectoryOn (fun t => v * t) x (Ici 0)) :
    Tendsto (fun t => x t - xstar (v * t)) atTop (𝓝 0) := by
  -- where `|x⋆| ≥ m`, the equilibrium map is `1 / (a + b m²)`-Lipschitz, and `|x⋆(w)| ≥ m` once
  -- `|w| ≥ m (a + b m²)`: along the ramp, from some time on, Theorem 5.13 (ii) holds with
  -- `L⋆ = 1 / (a + b m²)`, as small as wanted
  lift a to ℝ≥0 using ha.le
  have hosL (w : ℝ) : osL (fun z => -a * z - b * z ^ 3 + w) ≤ ((-a : ℝ) : EReal) := by
    -- the input cancels from increments; `osL(-a x - b x³) = -a` (equation (4.45))
    rw [oneSidedLipschitz_add_const, ← RegularPairing.ofNorm_oneSidedLipschitz,
      RegularPairing.oneSidedLipschitz_neg_mul_sub_mul_cube hb.le]
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- `m ≥ 0` with `|v| / (a (a + b m²)) < ε / 2`, and the time `T` from which `|v t| ≥ m (a + b m²)`
  obtain ⟨m, hmε, hm0⟩ := ((((tendsto_atTop_add_const_left _ (a : ℝ)
    ((tendsto_pow_atTop two_ne_zero).const_mul_atTop hb)).const_mul_atTop ha).const_div_atTop
    |v|).eventually (gt_mem_nhds (half_pos hε))).and (eventually_ge_atTop 0) |>.exists
  have hpos : 0 < (a : ℝ) + b * m ^ 2 :=
    add_pos_of_pos_of_nonneg ha (mul_nonneg hb.le (sq_nonneg m))
  set T := m * (a + b * m ^ 2) / |v| with hT
  have hT0 : 0 ≤ T := div_nonneg (mul_nonneg hm0 hpos.le) (abs_nonneg v)
  have hmem (t : ℝ) (ht : T ≤ t) (hv : v ≠ 0) : m ≤ |xstar (v * t)| := by
    -- otherwise `|v t| = |x⋆| (a + b x⋆²) < m (a + b m²) ≤ |v| T ≤ |v t|`
    have h := hxstar (v * t)
    have hvt : m * (a + b * m ^ 2) ≤ |v * t| := by
      rw [abs_mul, abs_of_nonneg (hT0.trans ht)]
      calc m * (a + b * m ^ 2) = |v| * T := by
            have hv' : |v| ≠ 0 := abs_ne_zero.2 hv
            rw [hT]
            field_simp
        _ ≤ |v| * t := mul_le_mul_of_nonneg_left ht (abs_nonneg v)
    generalize xstar (v * t) = X at h ⊢
    by_contra hlt
    rw [not_le] at hlt
    have hX2 : X ^ 2 < m ^ 2 := by nlinarith [abs_nonneg X, sq_abs X]
    have hw : |v * t| = |X| * (a + b * X ^ 2) := by
      rw [show v * t = X * (a + b * X ^ 2) by linear_combination h, abs_mul,
        abs_of_pos (add_pos_of_pos_of_nonneg ha (mul_nonneg hb.le (sq_nonneg X)))]
    nlinarith [mul_pos ha (sub_pos.2 hlt), mul_nonneg hb.le (mul_nonneg hm0 (sub_nonneg.2 hX2.le)),
      mul_nonneg hb.le (mul_nonneg (sq_nonneg X) (sub_nonneg.2 hlt.le))]
  -- on the ramp beyond `T`, the equilibrium map is `1 / (a + b m²)`-Lipschitz
  have hLip : LipschitzOnWith (Real.toNNReal (a + b * m ^ 2)⁻¹) xstar
      ((fun t => v * t) '' Ici T) := by
    refine LipschitzOnWith.of_dist_le_mul fun w hw w' hw' => ?_
    obtain ⟨t, ht, rfl⟩ := hw
    obtain ⟨t', ht', rfl⟩ := hw'
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hX := hmem t ht hv
    have hX' := hmem t' ht' hv
    have h := hxstar (v * t)
    have h' := hxstar (v * t')
    rw [Real.coe_toNNReal _ (inv_nonneg.2 hpos.le), Real.dist_eq, Real.dist_eq, inv_mul_eq_div,
      le_div_iff₀ hpos]
    generalize xstar (v * t) = X at hX h ⊢
    generalize xstar (v * t') = X' at hX' h' ⊢
    have hQ : m ^ 2 ≤ X ^ 2 + X * X' + X' ^ 2 := by
      nlinarith [sq_nonneg (X + X'), sq_abs X, sq_abs X', abs_nonneg X, abs_nonneg X']
    rw [show v * t - v * t' = (X - X') * (a + b * (X ^ 2 + X * X' + X' ^ 2)) by
      linear_combination h - h', abs_mul,
      abs_of_nonneg (add_nonneg ha.le (mul_nonneg hb.le ((sq_nonneg m).trans hQ)))]
    exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hQ hb.le])
      (abs_nonneg _)
  -- Theorem 5.13 (ii) along the shifted trajectory `x(· + T)`
  have hy := hx.comp_add_of_mapsTo (J := Ici 0) (fun t t' => by funext z w; rw [hF, hF]) T
    fun t ht => mem_Ici.2 (add_nonneg ht hT0)
  have hbound := hy.norm_sub_equilibrium_le_exp_integral (F := fun z w => -a * z - b * z ^ 3 + w)
    (c := a) (u' := fun _ => v) hF
    (by fun_prop : Continuous fun p : ℝ × ℝ => -a * p.1 - b * p.1 ^ 3 + p.2).continuousOn
    (fun w _ => hosL w) (fun w _ => hxstar w) hLip
    (fun t _ => by simpa using (((hasDerivAt_id' t).add_const T).const_mul v).hasDerivWithinAt)
    continuousOn_const fun t ht => ⟨t + T, le_add_of_nonneg_left ht, rfl⟩
  have hbound' (t : ℝ) (ht : 0 ≤ t) : ‖x (t + T) - xstar (v * (t + T))‖ ≤
      Real.exp (-a * t) * ‖x T - xstar (v * T)‖ + (a + b * m ^ 2)⁻¹ * (‖v‖ / a) := by
    have h := hbound t ht
    have hi := integral_exp_mul_le_div (b := fun _ => ‖v‖) (neg_lt_zero.2 ha) ht
      continuousOn_const (fun _ _ => le_rfl) (norm_nonneg v)
    rw [Real.coe_toNNReal _ (inv_nonneg.2 hpos.le)] at h
    simp only [zero_add, neg_neg] at h hi
    linarith [mul_le_mul_of_nonneg_left hi (inv_nonneg.2 hpos.le)]
  generalize ‖x T - xstar (v * T)‖ = C at hbound'
  -- the transient `e^{-a t} C` is eventually below `ε / 2`
  obtain ⟨S, hS⟩ := eventually_atTop.1 ((((Real.tendsto_exp_comp_nhds_zero.2
    (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 ha))).mul_const C).eventually
    (gt_mem_nhds (by rw [zero_mul]; exact half_pos hε))).and (eventually_ge_atTop 0))
  refine eventually_atTop.2 ⟨S + T, fun t ht => ?_⟩
  obtain ⟨hS1, hS2⟩ := hS (t - T) (by linarith)
  simp only [id] at hS1
  have h := hbound' (t - T) hS2
  rw [sub_add_cancel] at h
  have hL : (a + b * m ^ 2)⁻¹ * (‖v‖ / a) < ε / 2 := by
    rw [Real.norm_eq_abs, inv_mul_eq_div, div_div]
    exact hmε
  rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
  linarith

-- ... and in discrete time it tends to `-v` (`x⋆(w + v) - x⋆(w) → v`), so `|v| < |v| / (1 - q)²`
-- for `v ≠ 0` and `q > 0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.25.
example {q : ℝ≥0} {b v : ℝ} (hq : q < 1) (hb : 0 < b) {Y : Type*} {s : DiscreteSystem ℝ ℝ Y}
    (hF : ∀ k x v, s.F k x v = q * x / (1 + b * |x|) + v)
    {xstar : ℝ → ℝ}
    (hxstar : ∀ w, q * xstar w / (1 + b * |xstar w|) + w = xstar w)
    {x : ℕ → ℝ}
    (hx : s.IsTrajectory (fun k => v * k) x) :
    Tendsto (fun k : ℕ => x k - xstar (v * k)) atTop (𝓝 (-v)) := by
  -- `x(k + 1) - x⋆(v (k + 1)) = g(x(k)) - g(x⋆(v (k + 1))) - v` for `g(z) = q z / (1 + b |z|)`;
  -- `g` is bounded by `q / b`, so both arguments tend to `± ∞` with the sign of `v`, where `g`
  -- tends to `± q / b`; for `v = 0` they tend to the fixed point `x⋆(0)`
  have hq' : (q : ℝ) < 1 := by exact_mod_cast hq
  have hg (z : ℝ) : |(q : ℝ) * z / (1 + b * |z|)| ≤ q / b := by
    rw [abs_div, abs_mul, NNReal.abs_eq, abs_of_pos (by positivity : 0 < 1 + b * |z|),
      div_le_div_iff₀ (by positivity) hb]
    nlinarith [q.coe_nonneg]
  have hgtop : Tendsto (fun z : ℝ => q * z / (1 + b * |z|)) atTop (𝓝 (q / b)) := by
    -- `g(z) = q / b - (q / b) / (1 + b z)` for `z ≥ 0`
    have h := (tendsto_const_nhds (x := (q / b : ℝ))).sub ((tendsto_atTop_add_const_left _ 1
      (tendsto_id.const_mul_atTop hb)).const_div_atTop ((q : ℝ) / b))
    rw [sub_zero] at h
    refine h.congr' ((eventually_ge_atTop 0).mono fun z hz => ?_)
    have h1 : 1 + b * z ≠ 0 := by positivity
    have hb' := hb.ne'
    simp only [id, abs_of_nonneg hz]
    field_simp
    ring
  have hgbot : Tendsto (fun z : ℝ => q * z / (1 + b * |z|)) atBot (𝓝 (-(q / b))) := by
    -- `g` is odd
    refine (hgtop.comp tendsto_neg_atBot_atTop).neg.congr fun z => ?_
    simp only [Function.comp, abs_neg]
    ring
  have hstep (k : ℕ) : x (k + 1) - xstar (v * ↑(k + 1)) = q * x k / (1 + b * |x k|) -
      q * xstar (v * ↑(k + 1)) / (1 + b * |xstar (v * ↑(k + 1))|) - v := by
    have h := hxstar (v * ↑(k + 1))
    rw [hx k, DiscreteSystem.vectorField_apply, hF]
    push_cast at h ⊢
    linear_combination h
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [hstep]
  suffices Tendsto (fun k : ℕ => q * x k / (1 + b * |x k|) -
      q * xstar (v * ↑(k + 1)) / (1 + b * |xstar (v * ↑(k + 1))|)) atTop (𝓝 0) by
    simpa using this.sub_const v
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · -- `v < 0`: both arguments tend to `-∞`
    have hxk : Tendsto x atTop atBot := by
      rw [← tendsto_add_atTop_iff_nat 1]
      refine tendsto_atBot_mono (fun k => ?_) (tendsto_atBot_add_const_left _ ((q : ℝ) / b)
        (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg hv))
      rw [hx k, DiscreteSystem.vectorField_apply, hF]
      linarith [(abs_le.1 (hg (x k))).2]
    have hxs : Tendsto (fun k : ℕ => xstar (v * ↑(k + 1))) atTop atBot := by
      refine tendsto_atBot_mono (fun k => ?_) (tendsto_atBot_add_const_left _ ((q : ℝ) / b)
        (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg hv))
      have h := hxstar (v * ↑(k + 1))
      have h' := (abs_le.1 (hg (xstar (v * ↑(k + 1))))).2
      push_cast at h h' ⊢
      rw [mul_add, mul_one] at h h' ⊢
      linarith
    simpa using (hgbot.comp hxk).sub (hgbot.comp hxs)
  · -- `v = 0`: the iterates converge to the fixed point `x⋆(0)` (Banach's theorem)
    have hLip : LipschitzWith q fun z : ℝ => q * z / (1 + b * |z|) :=
      lipschitzOnWith_univ.1
        (lipschitzConstant_le_iff.1 (lipschitzConstant_mul_div_one_add_mul_abs q hb.le).le)
    have h0 := hxstar 0
    rw [add_zero] at h0
    have hk (k : ℕ) : ‖x k - xstar 0‖ ≤ q ^ k * ‖x 0 - xstar 0‖ := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [hx k, DiscreteSystem.vectorField_apply, hF, zero_mul, add_zero, pow_succ', mul_assoc]
        calc ‖q * x k / (1 + b * |x k|) - xstar 0‖ =
            ‖q * x k / (1 + b * |x k|) - q * xstar 0 / (1 + b * |xstar 0|)‖ := by rw [h0]
          _ ≤ q * ‖x k - xstar 0‖ := by
            simpa only [dist_eq_norm] using hLip.dist_le_mul (x k) (xstar 0)
          _ ≤ q * (q ^ k * ‖x 0 - xstar 0‖) := mul_le_mul_of_nonneg_left ih q.coe_nonneg
    have hxk : Tendsto x atTop (𝓝 (xstar 0)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) hk ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one q.coe_nonneg hq').mul_const
        ‖x 0 - xstar 0‖
    simpa using ((hLip.continuous.tendsto _).comp hxk).sub_const
      (q * xstar 0 / (1 + b * |xstar 0|))
  · -- `v > 0`: both arguments tend to `+∞`
    have hxk : Tendsto x atTop atTop := by
      rw [← tendsto_add_atTop_iff_nat 1]
      refine tendsto_atTop_mono (fun k => ?_) (tendsto_atTop_add_const_left _ (-((q : ℝ) / b))
        (tendsto_natCast_atTop_atTop.const_mul_atTop hv))
      rw [hx k, DiscreteSystem.vectorField_apply, hF]
      linarith [(abs_le.1 (hg (x k))).1]
    have hxs : Tendsto (fun k : ℕ => xstar (v * ↑(k + 1))) atTop atTop := by
      refine tendsto_atTop_mono (fun k => ?_) (tendsto_atTop_add_const_left _ (-((q : ℝ) / b))
        (tendsto_natCast_atTop_atTop.const_mul_atTop hv))
      have h := hxstar (v * ↑(k + 1))
      have h' := (abs_le.1 (hg (xstar (v * ↑(k + 1))))).1
      push_cast at h h' ⊢
      rw [mul_add, mul_one] at h h' ⊢
      linarith
    simpa using (hgtop.comp hxk).sub (hgtop.comp hxs)

end ScalarFamily

/-! ## The affine family under inputs -/

section AffineFamily

open Filter Topology
open scoped NNReal

-- For `ẋ = A x + d` with `μ(A) ≤ -c < 0`: for every `d`, `x⋆ = -A⁻¹ d` is an equilibrium (`A` is
-- invertible: LFC `VectorNorm.isUnit_of_logNorm_neg`), ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.26.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : E →L[ℝ] E} {c : ℝ} (d : E)
    (hA : μ A ≤ -c)
    (hc : 0 < c) :
    A (-A.inverse d) + d = 0 := by
  -- `A` is invertible, since `μ(A) ≤ -c < 0`
  obtain ⟨A, rfl⟩ := isInvertible_of_logNorm_neg (hA.trans_lt (neg_neg_of_pos hc))
  simp

-- ... and every trajectory satisfies `‖x(t) - x⋆‖ ≤ e^{-c t} ‖x(0) - x⋆‖`; ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.26.
example {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : ContinuousSystem E Unit Y} {A : E →L[ℝ] E} {c : ℝ} {d xstar : E} {x : ℝ → E} {t₁ : ℝ}
    (hF : ∀ t x, s.F t x () = A x + d)
    (hA : μ A ≤ -c)
    (hc : 0 < c)
    (hxstar : xstar = -A.inverse d)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Icc 0 t₁)) :
    ∀ t ∈ Icc 0 t₁, ‖x t - xstar‖ ≤ Real.exp (-c * t) * ‖x 0 - xstar‖ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · intro t _
    rw [Subsingleton.elim (x t) xstar, sub_self, norm_zero]
    positivity
  -- `A` is invertible, since `μ(A) ≤ -c < 0`
  obtain ⟨A, rfl⟩ := isInvertible_of_logNorm_neg (hA.trans_lt (neg_neg_of_pos hc))
  -- the system is contracting with rate `c`, and `x⋆` is a constant trajectory
  have hs := (ContinuousSystem.IsInfinitesimallyContractingOn.of_affine (u := fun _ => ())
    (A : E →L[ℝ] E) (fun _ => d) (fun t z => hF t z) hA).isContractingOn
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht₀
  · simp
  simpa using hs 0 t ht₀ x (fun _ => xstar) (hx.mono (Icc_subset_Icc_right ht.2))
    (ContinuousSystem.isTrajectoryOn_const fun _ => by simp [hF, hxstar])
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) t ⟨ht.1, le_rfl⟩

-- ... for `x(k + 1) = T x(k) + e` with `‖T‖ ≤ ρ < 1`: for every `e`, `x⋆⋆ = (I - T)⁻¹ e` is a
-- fixed point (`I - T` is invertible: Mathlib `isUnit_one_sub_of_norm_lt_one`), ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.26.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : E →L[ℝ] E} {ρ : ℝ≥0} (e : E)
    (hT : ‖T‖ ≤ ρ)
    (hρ : ρ < 1) :
    T ((1 - T).inverse e) + e = (1 - T).inverse e := by
  -- `I - T` is invertible, since `‖T‖ ≤ ρ < 1`
  have hinv : (1 - T).IsInvertible :=
    ⟨.ofUnit (isUnit_one_sub_of_norm_lt_one (hT.trans_lt (by exact_mod_cast hρ))).unit, rfl⟩
  -- `(I - T) x⋆⋆ = e`, rearranged
  exact eq_sub_iff_add_eq'.1 (hinv.self_apply_inverse e).symm

-- ... and every iterate satisfies `‖x(k) - x⋆⋆‖ ≤ ρ^k ‖x(0) - x⋆⋆‖`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.26.
example {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {s : DiscreteSystem E Unit Y} {T : E →L[ℝ] E} {ρ : ℝ≥0} {e xstar : E} {x : ℕ → E}
    (hF : ∀ k x, s.F k x () = T x + e)
    (hT : ‖T‖ ≤ ρ)
    (hρ : ρ < 1)
    (hxstar : xstar = (1 - T).inverse e)
    (hx : s.IsTrajectory (fun _ => ()) x)
    (k : ℕ) :
    ‖x k - xstar‖ ≤ ρ ^ k * ‖x 0 - xstar‖ := by
  -- `I - T` is invertible, since `‖T‖ ≤ ρ < 1`
  have hinv : (1 - T).IsInvertible :=
    ⟨.ofUnit (isUnit_one_sub_of_norm_lt_one (hT.trans_lt (by exact_mod_cast hρ))).unit, rfl⟩
  -- `x⋆⋆` is a fixed point: `(I - T) x⋆⋆ = e`
  have hfix : T xstar + e = xstar := by
    rw [hxstar]
    exact eq_sub_iff_add_eq'.1 (hinv.self_apply_inverse e).symm
  -- the convolution bound for `x` and the constant trajectory `x⋆⋆`, under the same input
  simpa [dist_eq_norm] using hx.dist_le_pow_sum_input (𝒰 := univ) (ℓ := 0) (uy := fun _ => ())
    (y := fun _ => xstar)
    (fun _ v _ => by
      simpa [hF] using (T.lipschitzWith.weaken (by exact_mod_cast hT)).add (LipschitzWith.const e))
    (fun _ _ => LipschitzOnWith.of_dist_le_mul fun _ _ _ _ => by simp [hF])
    (fun _ => mem_univ _) (fun _ => mem_univ _) (fun _ => by simp [hF, hfix]) k

-- Property #5 read backwards: with the input measured in the state norm (`ℓ = 1`), the
-- fixed-point map `e ↦ (I - T)⁻¹ e` is `1 / (1 - ‖T‖)`-Lipschitz (Theorem 5.24 (i)), that is,
-- `‖(I - T)⁻¹‖ ≤ 1 / (1 - ‖T‖)`; its continuous-time twin `‖A⁻¹‖ ≤ 1 / (-μ(A))` is Lemma 3.3
-- (LN6), ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.26,
-- equation (5.33).
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : E →L[ℝ] E}
    (hT : ‖T‖ < 1) :
    ‖(1 - T).inverse‖ ≤ 1 / (1 - ‖T‖) := by
  have hT' : ‖T‖₊ < 1 := by exact_mod_cast hT
  -- `I - T` is invertible, since `‖T‖ < 1`
  have hinv : (1 - T).IsInvertible := ⟨.ofUnit (isUnit_one_sub_of_norm_lt_one hT).unit, rfl⟩
  -- the fixed-point map `e ↦ (I - T)⁻¹ e` of the parametrized contraction `(x, e) ↦ T x + e` is
  -- `1 / (1 - ‖T‖)`-Lipschitz
  have hlip := parametrized_contraction_lipschitzWith (T := fun p : E × E => T p.1 + p.2)
    (ℓₓ := ‖T‖₊) (ℓᵤ := 1) (xstar := (1 - T).inverse)
    (fun u => ⟨hT', by simpa using T.lipschitzWith.add (LipschitzWith.const u)⟩)
    (fun e => eq_sub_iff_add_eq'.1 (hinv.self_apply_inverse e).symm)
    (fun _ => LipschitzWith.of_dist_le_mul fun _ _ => by simp)
  have h := ContinuousLinearMap.opNorm_le_of_lipschitzWith hlip
  rwa [NNReal.coe_div, NNReal.coe_sub hT'.le, NNReal.coe_one, coe_nnNorm] at h

-- ... with equality for `A = -c I`, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.26.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] {c : ℝ}
    (hc : 0 < c) :
    ‖(-c • (1 : E →L[ℝ] E)).inverse‖ = 1 / -μ (-c • (1 : E →L[ℝ] E)) := by
  rw [logNorm_smul_one, ContinuousLinearMap.inverse_eq (g := (-c)⁻¹ • 1)
    (by ext; simp [smul_smul, hc.ne']) (by ext; simp [smul_smul, hc.ne']), norm_smul, norm_one,
    mul_one, norm_inv, Real.norm_eq_abs, abs_neg, abs_of_pos hc, neg_neg, one_div]

-- ... and for `T = ρ I`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.26.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ)
    (hρ : ρ < 1) :
    ‖(1 - ρ • (1 : E →L[ℝ] E)).inverse‖ = 1 / (1 - ‖ρ • (1 : E →L[ℝ] E)‖) := by
  have hρ' : 1 - ρ ≠ 0 := (sub_pos.2 hρ).ne'
  rw [show (1 : E →L[ℝ] E) - ρ • 1 = (1 - ρ) • 1 by rw [sub_smul, one_smul],
    ContinuousLinearMap.inverse_eq (g := (1 - ρ)⁻¹ • 1) (by ext; simp [hρ']) (by ext; simp [hρ']),
    norm_smul, norm_smul, norm_one, mul_one, mul_one, norm_inv, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (sub_pos.2 hρ), abs_of_nonneg hρ₀, one_div]

-- Ramp inputs show that the tracking bounds cannot be improved.  For `d(t) = t v`,
-- `-A⁻¹ v t - A⁻² v` is a solution, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.26.
example {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : ContinuousSystem E E Y} {A : E →L[ℝ] E} {c : ℝ} (v : E)
    (hF : ∀ t x w, s.F t x w = A x + w)
    (hA : μ A ≤ -c)
    (hc : 0 < c) :
    s.IsTrajectory (fun t => t • v) (fun t => -(t • A.inverse v) - A.inverse (A.inverse v)) := by
  -- `A` is invertible, since `μ(A) ≤ -c < 0`
  obtain ⟨A, rfl⟩ := isInvertible_of_logNorm_neg (hA.trans_lt (neg_neg_of_pos hc))
  simp only [ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe]
  intro a b _ _
  -- along the ramp solution the field is the constant `-A⁻¹ v`
  have hfield (τ : ℝ) :
      s.vectorField (fun t => t • v) τ (-(τ • A.symm v) - A.symm (A.symm v)) = -A.symm v := by
    simp only [ContinuousSystem.vectorField_apply, hF, map_sub, map_neg, map_smul,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
    abel
  simp only [hfield, intervalIntegral.integral_const]
  exact ⟨intervalIntegrable_const, by module⟩

-- ... which every other solution approaches, so the tracking error `x(t) - x⋆(d(t))` tends to
-- `-A⁻² v`, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.26.
example {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : ContinuousSystem E E Y} {A : E →L[ℝ] E} {c : ℝ} {v : E} {xstar : E → E} {x : ℝ → E}
    (hF : ∀ t x w, s.F t x w = A x + w)
    (hA : μ A ≤ -c)
    (hc : 0 < c)
    (hxstar : ∀ d, xstar d = -A.inverse d)
    (hx : s.IsTrajectoryOn (fun t => t • v) x (Ici 0)) :
    Tendsto (fun t => x t - xstar (t • v)) atTop (𝓝 (-A.inverse (A.inverse v))) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact tendsto_const_nhds.congr fun _ => Subsingleton.elim _ _
  -- `A` is invertible, since `μ(A) ≤ -c < 0`
  obtain ⟨A, rfl⟩ := isInvertible_of_logNorm_neg (hA.trans_lt (neg_neg_of_pos hc))
  simp only [hxstar, ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe]
  -- the ramp solution `p(t) = -A⁻¹ v t - A⁻² v`
  set p : ℝ → E := fun t => -(t • A.symm v) - A.symm (A.symm v) with hp_def
  have hp : s.IsTrajectory (fun t => t • v) p := by
    intro a b _ _
    -- along the ramp solution the field is the constant `-A⁻¹ v`
    have hfield (τ : ℝ) :
        s.vectorField (fun t => t • v) τ (-(τ • A.symm v) - A.symm (A.symm v)) = -A.symm v := by
      simp only [ContinuousSystem.vectorField_apply, hF, map_sub, map_neg, map_smul,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
      abel
    simp only [hp_def, hfield, intervalIntegral.integral_const]
    exact ⟨intervalIntegrable_const, by module⟩
  -- `x` approaches `p` with rate `c`: the system is contracting
  have hs := (ContinuousSystem.IsInfinitesimallyContractingOn.of_affine (u := fun t => t • v)
    (A : E →L[ℝ] E) (fun t => t • v) (fun t z => hF t z _) hA).isContractingOn
  have hxp : Tendsto (fun t => x t - p t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t => Real.exp (-c * t) * ‖x 0 - p 0‖)
      ((eventually_gt_atTop 0).mono fun t ht => ?_) (by
        simpa using (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc))).mul_const ‖x 0 - p 0‖)
    simpa using hs 0 t ht x p (hx.mono Icc_subset_Ici_self)
      (ContinuousSystem.IsTrajectoryOn.mono hp (subset_univ _))
      (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) t ⟨ht.le, le_rfl⟩
  -- the tracking error is `x(t) - p(t) - A⁻² v`
  convert hxp.add_const (-A.symm (A.symm v)) using 1
  · funext t
    simp only [hp_def, map_smul]
    module
  · rw [zero_add]

-- ... of norm at most `‖A⁻¹‖² ‖v‖ ≤ ‖v‖ / c²`, the asymptotic tracking bound of
-- Theorem 5.13 (ii) with `ℓ = 1` and `ḋ = v`; ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.26.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : E →L[ℝ] E} {c : ℝ} (v : E)
    (hA : μ A ≤ -c)
    (hc : 0 < c) :
    ‖A.inverse (A.inverse v)‖ ≤ ‖v‖ / c ^ 2 := by
  -- `A` is invertible, since `μ(A) ≤ -c < 0`
  have hμ : μ A < 0 := hA.trans_lt (neg_neg_of_pos hc)
  obtain ⟨A, rfl⟩ := isInvertible_of_logNorm_neg hμ
  rw [ContinuousLinearMap.inverse_equiv]
  -- `‖A⁻¹‖ ≤ 1 / (-μ(A)) ≤ 1 / c`
  have hAinv : ‖(A.symm : E →L[ℝ] E)‖ ≤ 1 / c := by
    refine (opNorm_symm_le_of_logNorm_neg A hμ).trans ?_
    rw [neg_div, ← div_neg]
    exact one_div_le_one_div_of_le hc (by linarith)
  calc ‖(A.symm : E →L[ℝ] E) ((A.symm : E →L[ℝ] E) v)‖
      ≤ 1 / c * (1 / c * ‖v‖) :=
        (ContinuousLinearMap.le_of_opNorm_le _ hAinv _).trans
          (by gcongr; exact ContinuousLinearMap.le_of_opNorm_le _ hAinv _)
    _ = ‖v‖ / c ^ 2 := by field_simp

-- ... for `e(k) = k v`, `(I - T)⁻¹ v k - (I - T)⁻² v` is a solution, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.26.
example {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {s : DiscreteSystem E E Y} {T : E →L[ℝ] E} {ρ : ℝ≥0} (v : E)
    (hF : ∀ k x w, s.F k x w = T x + w)
    (hT : ‖T‖ ≤ ρ)
    (hρ : ρ < 1) :
    s.IsTrajectory (fun k => (k : ℝ) • v)
      (fun k => (k : ℝ) • (1 - T).inverse v - (1 - T).inverse ((1 - T).inverse v)) := by
  -- `I - T` is invertible, since `‖T‖ ≤ ρ < 1`
  have hinv : (1 - T).IsInvertible :=
    ⟨.ofUnit (isUnit_one_sub_of_norm_lt_one (hT.trans_lt (by exact_mod_cast hρ))).unit, rfl⟩
  set w := (1 - T).inverse v
  set z := (1 - T).inverse w
  -- `(I - T) w = v` and `(I - T) z = w`, rearranged
  have hw : T w = w - v := eq_sub_of_add_eq (eq_sub_iff_add_eq'.1 (hinv.self_apply_inverse v).symm)
  have hz : T z = z - w := eq_sub_of_add_eq (eq_sub_iff_add_eq'.1 (hinv.self_apply_inverse w).symm)
  intro k
  simp only [DiscreteSystem.vectorField_apply, hF, map_sub, map_smul, hw, hz, Nat.cast_succ]
  module

-- ... which every other solution approaches, so the tracking error `x(k) - x⋆⋆(e(k))` tends to
-- `-(I - T)⁻² v`, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.26.
example {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {s : DiscreteSystem E E Y} {T : E →L[ℝ] E} {ρ : ℝ≥0} {v : E} {xstar : E → E} {x : ℕ → E}
    (hF : ∀ k x w, s.F k x w = T x + w)
    (hT : ‖T‖ ≤ ρ)
    (hρ : ρ < 1)
    (hxstar : ∀ e, xstar e = (1 - T).inverse e)
    (hx : s.IsTrajectory (fun k => (k : ℝ) • v) x) :
    Tendsto (fun k : ℕ => x k - xstar ((k : ℝ) • v)) atTop
      (𝓝 (-(1 - T).inverse ((1 - T).inverse v))) := by
  -- `I - T` is invertible, since `‖T‖ ≤ ρ < 1`
  have hinv : (1 - T).IsInvertible :=
    ⟨.ofUnit (isUnit_one_sub_of_norm_lt_one (hT.trans_lt (by exact_mod_cast hρ))).unit, rfl⟩
  simp only [hxstar]
  set w := (1 - T).inverse v with hw_def
  set z := (1 - T).inverse w
  -- `(I - T) w = v` and `(I - T) z = w`, rearranged
  have hw : T w = w - v := eq_sub_of_add_eq (eq_sub_iff_add_eq'.1 (hinv.self_apply_inverse v).symm)
  have hz : T z = z - w := eq_sub_of_add_eq (eq_sub_iff_add_eq'.1 (hinv.self_apply_inverse w).symm)
  -- the ramp solution `p(k) = w k - z`
  have hp : s.IsTrajectory (fun k => (k : ℝ) • v) (fun k => (k : ℝ) • w - z) := by
    intro k
    simp only [DiscreteSystem.vectorField_apply, hF, map_sub, map_smul, hw, hz, Nat.cast_succ]
    module
  -- `x` approaches `p` with factor `ρ`: the convolution bound under the same input
  have hxp : Tendsto (fun k => x k - ((k : ℝ) • w - z)) atTop (𝓝 0) := by
    have h (k : ℕ) := hx.dist_le_pow_sum_input (𝒰 := univ) (ℓ := 1)
      (fun _ u _ => by
        simpa [hF] using
          (T.lipschitzWith.weaken (by exact_mod_cast hT)).add (LipschitzWith.const u))
      (fun _ _ => (LipschitzWith.of_dist_le_mul fun _ _ => by simp [hF]).lipschitzOnWith)
      (fun _ => mem_univ _) (fun _ => mem_univ _) hp k
    simp only [dist_self, mul_zero, Finset.sum_const_zero, add_zero] at h
    refine squeeze_zero_norm (fun k => (dist_eq_norm _ _).symm.le.trans (h k)) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ρ.coe_nonneg
      (by exact_mod_cast hρ : (ρ : ℝ) < 1)).mul_const _
  -- the tracking error is `x(k) - p(k) - z`
  convert hxp.add_const (-z) using 1
  · funext k
    simp only [map_smul, ← hw_def]
    module
  · rw [zero_add]

-- ... of norm at most `‖(I - T)⁻¹‖² ‖v‖ ≤ ‖v‖ / (1 - ρ)²`, the asymptotic tracking bound of
-- Theorem 5.24 (ii) with `Δe = v`; ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.26.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : E →L[ℝ] E} {ρ : ℝ≥0} (v : E)
    (hT : ‖T‖ ≤ ρ)
    (hρ : ρ < 1) :
    ‖(1 - T).inverse ((1 - T).inverse v)‖ ≤ ‖v‖ / (1 - ρ) ^ 2 := by
  have hρ' : (ρ : ℝ) < 1 := by exact_mod_cast hρ
  -- `I - T` is invertible, since `‖T‖ ≤ ρ < 1`
  have hinv : (1 - T).IsInvertible :=
    ⟨.ofUnit (isUnit_one_sub_of_norm_lt_one (hT.trans_lt hρ')).unit, rfl⟩
  -- the fixed-point map `e ↦ (I - T)⁻¹ e` of the parametrized contraction `(x, e) ↦ T x + e` is
  -- `1 / (1 - ρ)`-Lipschitz
  have hlip := parametrized_contraction_lipschitzWith (T := fun p : E × E => T p.1 + p.2)
    (ℓₓ := ρ) (ℓᵤ := 1) (xstar := (1 - T).inverse)
    (fun u => ⟨hρ, by
      simpa using (T.lipschitzWith.weaken (by exact_mod_cast hT)).add (LipschitzWith.const u)⟩)
    (fun e => eq_sub_iff_add_eq'.1 (hinv.self_apply_inverse e).symm)
    (fun _ => LipschitzWith.of_dist_le_mul fun _ _ => by simp)
  have h := ContinuousLinearMap.opNorm_le_of_lipschitzWith hlip
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_sub hρ.le, NNReal.coe_one] at h
  calc ‖(1 - T).inverse ((1 - T).inverse v)‖
      ≤ 1 / (1 - ρ) * (1 / (1 - ρ) * ‖v‖) :=
        (ContinuousLinearMap.le_of_opNorm_le _ h _).trans (by
          have : 0 < 1 - (ρ : ℝ) := sub_pos.2 hρ'
          gcongr
          exact ContinuousLinearMap.le_of_opNorm_le _ h _)
    _ = ‖v‖ / (1 - ρ) ^ 2 := by
      have : 1 - (ρ : ℝ) ≠ 0 := (sub_pos.2 hρ').ne'
      field_simp

-- ... and for `A = -c I` the limit has exactly the norm `‖v‖ / c²`, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.26.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ} (v : E)
    (hc : 0 < c) :
    ‖(-c • (1 : E →L[ℝ] E)).inverse ((-c • (1 : E →L[ℝ] E)).inverse v)‖ = ‖v‖ / c ^ 2 := by
  rw [ContinuousLinearMap.inverse_eq (g := (-c)⁻¹ • 1) (by ext; simp [smul_smul, hc.ne'])
    (by ext; simp [smul_smul, hc.ne'])]
  simp only [smul_apply, one_apply_eq_self, norm_smul, norm_inv,
    Real.norm_eq_abs, abs_neg, abs_of_pos hc]
  field_simp

-- ... and for `T = ρ I` exactly the norm `‖v‖ / (1 - ρ)²`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.26.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ρ : ℝ} (v : E)
    (hρ : ρ < 1) :
    ‖(1 - ρ • (1 : E →L[ℝ] E)).inverse ((1 - ρ • (1 : E →L[ℝ] E)).inverse v)‖ =
      ‖v‖ / (1 - ρ) ^ 2 := by
  have hρ' : 1 - ρ ≠ 0 := (sub_pos.2 hρ).ne'
  rw [show (1 : E →L[ℝ] E) - ρ • 1 = (1 - ρ) • 1 by rw [sub_smul, one_smul],
    ContinuousLinearMap.inverse_eq (g := (1 - ρ)⁻¹ • 1) (by ext; simp [hρ']) (by ext; simp [hρ'])]
  simp only [smul_apply, one_apply_eq_self, norm_smul, norm_inv,
    Real.norm_eq_abs, abs_of_pos (sub_pos.2 hρ)]
  field_simp

end AffineFamily

/-! ## The saddle-point flow under perturbations -/

section SaddleFamily

open Matrix VectorNorm

-- For `a > 0` and `b ≥ 0`, since `osL₂(F) = -a` (equation (4.54)), the origin is the unique zero
-- of the descent–ascent field `F(x, y) = (-a x - b tanh x - κ y, κ x - a y - b tanh y)`, the
-- unique saddle point, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.27.
example {a b κ : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (z : Fin 2 → ℝ) :
    ![-a * z 0 - b * Real.tanh (z 0) - κ * z 1, κ * z 0 - a * z 1 - b * Real.tanh (z 1)] = 0 ↔
      z = 0 := by
  refine ⟨fun hz => ?_, fun hz => by subst hz; ext i; fin_cases i <;> simp⟩
  -- `osL₂(F) = -a` (equation (4.54)), so the continuous field `F` has exactly one zero, and
  -- `F(0) = 0`
  have hosL := RegularPairing.oneSidedLipschitzVec_descentAscent a κ hb
    (RegularPairing.ofNorm (WithVectorNorm (lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ))))
  rw [RegularPairing.oneSidedLipschitzVec, RegularPairing.ofNorm_oneSidedLipschitz,
    image_withVectorNorm_of_univ] at hosL
  have htanh : Continuous Real.tanh :=
    continuous_iff_continuousAt.2 fun x => (Real.hasDerivAt_tanh x).continuousAt
  have hf : Continuous fun z : Fin 2 → ℝ =>
      ![-a * z 0 - b * Real.tanh (z 0) - κ * z 1, κ * z 0 - a * z 1 - b * Real.tanh (z 1)] :=
    by fun_prop
  let e := WithVectorNorm.continuousLinearEquiv (lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ))
  obtain ⟨zstar, -, huniq⟩ := existsUnique_eq_zero_of_oneSidedLipschitz_le
    (e.continuous.comp (hf.comp e.symm.continuous)) hosL.le ha
  have h0 := huniq 0 (WithVectorNorm.ext (by ext i; fin_cases i <;> simp [e]))
  exact congrArg WithVectorNorm.vec ((huniq _ (WithVectorNorm.ext hz)).trans h0.symm)

-- ... and every trajectory satisfies `‖z(t)‖₂ ≤ e^{-a t} ‖z(0)‖₂`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.27.
example {a b κ : ℝ} (hb : 0 ≤ b) {Y : Type*}
    {s : ContinuousSystem (WithVectorNorm (lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ))) Unit Y}
    (hF : ∀ t z, (s.F t z ()).vec =
      ![-a * z.vec 0 - b * Real.tanh (z.vec 0) - κ * z.vec 1,
        κ * z.vec 0 - a * z.vec 1 - b * Real.tanh (z.vec 1)])
    {z : ℝ → WithVectorNorm (lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ))} {t₁ : ℝ}
    (hz : s.IsTrajectoryOn (fun _ => ()) z (Icc 0 t₁)) :
    ∀ t ∈ Icc 0 t₁, ‖z t‖ ≤ Real.exp (-a * t) * ‖z 0‖ := by
  -- `osL₂(F) = -a` (equation (4.54)): the flow is infinitesimally contracting with rate `a`
  have hs : s.IsInfinitesimallyContractingOn (fun _ => ()) univ a := by
    rw [← image_withVectorNorm_of_univ,
      ContinuousSystem.isInfinitesimallyContractingOn_iff_vectorNorm
        (f := fun z _ => ![-a * z 0 - b * Real.tanh (z 0) - κ * z 1,
          κ * z 0 - a * z 1 - b * Real.tanh (z 1)]) fun t z _ => hF t z]
    refine Filter.Eventually.of_forall fun _ => ?_
    rw [← RegularPairing.ofNorm_oneSidedLipschitzVec]
    exact (RegularPairing.oneSidedLipschitzVec_descentAscent a κ hb _).le
  -- the origin is an equilibrium, a constant trajectory
  have h0 : s.IsTrajectoryOn (fun _ => ()) (fun _ => 0) (Icc 0 t₁) :=
    ContinuousSystem.isTrajectoryOn_const fun t => WithVectorNorm.ext (by
      rw [ContinuousSystem.vectorField_apply, hF]
      ext i
      fin_cases i <;> simp)
  intro t ht
  rcases (ht.1.trans ht.2).lt_or_eq with ht₁ | ht₁
  · simpa using hs.isContractingOn 0 t₁ ht₁ z (fun _ => 0) hz h0 (fun _ _ => mem_univ _)
      (fun _ _ => mem_univ _) t ht
  · obtain rfl : t = 0 := le_antisymm (ht.2.trans ht₁.ge) ht.1
    simp

-- A change `Δκ` of the coupling adds `G(z) = Δκ (-y, x)`, for which
-- `(G(z) - G(z̄))ᵀ (z - z̄) = 0`, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.27.
example (Δκ : ℝ) (z zbar : Fin 2 → ℝ) :
    (![-Δκ * z 1, Δκ * z 0] - ![-Δκ * zbar 1, Δκ * zbar 0]) ⬝ᵥ (z - zbar) = 0 := by
  simp [dotProduct, Fin.sum_univ_two]
  ring

-- ... so that `osL₂(G) = 0`, for every regular pairing of the Euclidean norm, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.27.
example (Δκ : ℝ)
    (p : RegularPairing (WithVectorNorm (lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ)))) :
    p.oneSidedLipschitzVec univ (fun z => ![-Δκ * z 1, Δκ * z 0]) = 0 := by
  -- the Jacobian test: `G` is linear, with the skew-symmetric matrix `A = [[0, -Δκ], [Δκ, 0]]`,
  -- whose Euclidean log norm is `0` since `vᵀ A v = 0`
  set A : Matrix (Fin 2) (Fin 2) ℝ := !![0, -Δκ; Δκ, 0]
  have hJ (z : Fin 2 → ℝ) (_ : z ∈ univ) :
      HasJacobianAt (fun z => ![-Δκ * z 1, Δκ * z 0]) A z := by
    have hG : (fun z : Fin 2 → ℝ => ![-Δκ * z 1, Δκ * z 0]) = A.toCLM := by
      funext z
      ext i
      fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
    rw [HasJacobianAt, hG]
    exact A.toCLM.hasFDerivAt
  rw [p.oneSidedLipschitzVec_eq_iSup_logNorm convex_univ (by simp) hJ continuousOn_const,
    biSup_const univ_nonempty, EReal.coe_eq_zero]
  refine le_antisymm ((logNorm_euclidean_le_iff A 0).2 fun v => ?_) ?_
  · rw [show v ⬝ᵥ (A *ᵥ v) = 0 by simp [A, mulVec, dotProduct, Fin.sum_univ_two]; ring, zero_mul]
  · -- at the basis vector `e₀`, `μ₂(A) ≥ e₀ᵀ A e₀ = 0`
    refine le_of_forall_ge fun c hc => ?_
    simpa [A, dotProduct, mulVec, Fin.sum_univ_two] using
      (logNorm_euclidean_le_iff _ c).1 hc ![1, 0]

-- ... and Theorem 5.10 (i) gives the rate `a` for every `Δκ`: the rotation does not change the
-- rate.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.27.
example {a b κ : ℝ} (Δκ : ℝ) (hb : 0 ≤ b) {Y : Type*}
    {s : ContinuousSystem (WithVectorNorm (lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ))) Unit Y}
    (hF : ∀ t z, (s.F t z ()).vec =
      ![-a * z.vec 0 - b * Real.tanh (z.vec 0) - κ * z.vec 1,
        κ * z.vec 0 - a * z.vec 1 - b * Real.tanh (z.vec 1)] +
      ![-Δκ * z.vec 1, Δκ * z.vec 0]) :
    s.IsInfinitesimallyContractingOn (fun _ => ()) univ a := by
  -- Theorem 5.10 (i) with `b_G = 0`
  -- the nominal system is the descent–ascent flow, of rate `a` by equation (4.54)
  let s₀ : ContinuousSystem (WithVectorNorm (lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ))) Unit Y :=
    ⟨fun _ z _ => WithVectorNorm.of _
      ![-a * z.vec 0 - b * Real.tanh (z.vec 0) - κ * z.vec 1,
        κ * z.vec 0 - a * z.vec 1 - b * Real.tanh (z.vec 1)], s.h⟩
  have hs₀ : s₀.IsInfinitesimallyContractingOn (fun _ => ()) univ a := by
    rw [← image_withVectorNorm_of_univ,
      ContinuousSystem.isInfinitesimallyContractingOn_iff_vectorNorm
        (f := fun z _ => ![-a * z 0 - b * Real.tanh (z 0) - κ * z 1,
          κ * z 0 - a * z 1 - b * Real.tanh (z 1)]) fun _ _ _ => rfl]
    refine Filter.Eventually.of_forall fun _ => ?_
    rw [← RegularPairing.ofNorm_oneSidedLipschitzVec]
    exact (RegularPairing.oneSidedLipschitzVec_descentAscent a κ hb _).le
  -- the rotation `G` has `osL₂(G) = 0`: `(G(z) - G(z̄))ᵀ (z - z̄) = 0`
  have hG : osL (fun z : WithVectorNorm (lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ)) =>
      WithVectorNorm.of _ ![-Δκ * z.vec 1, Δκ * z.vec 0]) on univ ≤ ((0 : ℝ) : EReal) := by
    rw [← image_withVectorNorm_of_univ (lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ))]
    change (lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ)).oneSidedLipschitz univ
      (fun z => ![-Δκ * z 1, Δκ * z 0]) ≤ _
    rw [← weightedEuclidean_one, oneSidedLipschitz_weightedEuclidean_le_iff]
    intro z _ zbar _
    simp [dotProduct, Fin.sum_univ_two]
    linarith
  have h := hs₀.of_perturbation (s' := s) (u := fun _ => ())
    (G := fun _ z => WithVectorNorm.of _ ![-Δκ * z.vec 1, Δκ * z.vec 0])
    (fun t z => WithVectorNorm.ext (by
      rw [WithVectorNorm.vec_add, ContinuousSystem.vectorField_apply,
        ContinuousSystem.vectorField_apply]
      exact hF t z)) fun _ => hG
  rwa [sub_zero] at h

-- The perturbation `G(z) = δ z` has `osL₂(G) = δ`, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.27.
example (δ : ℝ)
    (p : RegularPairing (WithVectorNorm (lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ)))) :
    p.oneSidedLipschitzVec univ (fun z => δ • z) = δ := by
  -- `δ z` is the linear map `δ I`, whose log norm is `δ`
  rw [RegularPairing.oneSidedLipschitzVec, image_withVectorNorm_of_univ]
  have h := p.oneSidedLipschitz_affine (δ • 1) 0
  simp only [add_zero, logNorm_smul_one] at h
  exact h

-- ... the matrix `DF(z) + δ I` has symmetric part `-(a - δ) I₂ - b diag(sech² x, sech² y)`, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.27.
example (a b κ δ : ℝ) (z : Fin 2 → ℝ) :
    let J : Matrix (Fin 2) (Fin 2) ℝ :=
      !![-a - b * (1 - Real.tanh (z 0) ^ 2), -κ; κ, -a - b * (1 - Real.tanh (z 1) ^ 2)] + δ • 1
    (1 / 2 : ℝ) • (J + Jᵀ) =
      -(a - δ) • 1 - b • diagonal ![1 - Real.tanh (z 0) ^ 2, 1 - Real.tanh (z 1) ^ 2] := by
  intro J
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J] <;> ring

-- ... so that the perturbed rate is exactly `a - δ`: the bound `c - b_G` of Theorem 5.10 (i) is
-- attained.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.27.
example (a κ δ : ℝ) {b : ℝ} (hb : 0 ≤ b)
    (p : RegularPairing (WithVectorNorm (lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ)))) :
    p.oneSidedLipschitzVec univ
        (fun z => ![-a * z 0 - b * Real.tanh (z 0) - κ * z 1,
          κ * z 0 - a * z 1 - b * Real.tanh (z 1)] + δ • z) =
      ((-(a - δ) : ℝ) : EReal) := by
  -- the perturbed field is the descent–ascent field with `a - δ` in place of `a`; equation (4.54)
  have h : (fun z : Fin 2 → ℝ => ![-a * z 0 - b * Real.tanh (z 0) - κ * z 1,
      κ * z 0 - a * z 1 - b * Real.tanh (z 1)] + δ • z) =
      fun z => ![-(a - δ) * z 0 - b * Real.tanh (z 0) - κ * z 1,
        κ * z 0 - (a - δ) * z 1 - b * Real.tanh (z 1)] := by
    funext z
    ext i
    fin_cases i <;> simp <;> ring
  rw [h]
  exact RegularPairing.oneSidedLipschitzVec_descentAscent (a - δ) κ hb p

-- The perturbed field `F(z) + δ z` has Jacobian `DF(z) + δ I`, the matrix whose symmetric part is
-- computed above.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.27.
example (a b κ δ : ℝ) (z : Fin 2 → ℝ) :
    HasJacobianAt
      (fun z => ![-a * z 0 - b * Real.tanh (z 0) - κ * z 1,
        κ * z 0 - a * z 1 - b * Real.tanh (z 1)] + δ • z)
      (!![-a - b * (1 - Real.tanh (z 0) ^ 2), -κ; κ, -a - b * (1 - Real.tanh (z 1) ^ 2)] +
        δ • 1) z := by
  -- the Jacobian of the descent–ascent field plus that of `δ • id`
  refine ((hasJacobianAt_descentAscent a b κ z).add ((hasFDerivAt_id z).const_smul δ)).congr_fderiv
    (ContinuousLinearMap.ext fun v => ?_)
  simp [add_mulVec, smul_mulVec]

end SaddleFamily

/-! ## The two-neuron Hopfield network under stimuli and synaptic errors -/

section HopfieldFamily

open Matrix VectorNorm Filter Topology

-- For `a b < 1`, in the weighted norm `‖·‖_{∞,[η]⁻¹}` with `η = (√a, √b)` the rate is
-- `c = 1 - √(a b)` (equation (4.59)): two trajectories driven by the same stimulus satisfy
-- `‖x(t) - y(t)‖ ≤ e^{-(1 - √(a b)) t} ‖x(0) - y(0)‖`, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.28.
example {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) (hη_eq : η = ![√a, √b])
    {Y : Type*} {s : ContinuousSystem (WithVectorNorm (weightedLinfty hη)) (Fin 2 → ℝ) Y}
    (hF : ∀ t x v, (s.F t x v).vec = twoNeuronHopfield a b Real.tanh x.vec v)
    {u : ℝ → Fin 2 → ℝ} {x y : ℝ → WithVectorNorm (weightedLinfty hη)} {t₁ : ℝ}
    (hx : s.IsTrajectoryOn u x (Icc 0 t₁))
    (hy : s.IsTrajectoryOn u y (Icc 0 t₁)) :
    ∀ t ∈ Icc 0 t₁, ‖x t - y t‖ ≤ Real.exp (-(1 - √(a * b)) * t) * ‖x 0 - y 0‖ := by
  subst hη_eq
  -- so the network is infinitesimally contracting with rate `1 - √(a b)`, for every stimulus
  have hs : s.IsInfinitesimallyContractingOn u univ (1 - √(a * b)) := by
    rw [← image_withVectorNorm_of_univ,
      ContinuousSystem.isInfinitesimallyContractingOn_iff_vectorNorm hF]
    refine .of_forall fun t => ?_
    rw [← RegularPairing.ofNorm_oneSidedLipschitzVec,
      RegularPairing.oneSidedLipschitzVec_twoNeuronHopfield_tanh ha hb hη, EReal.coe_le_coe_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, max_hopfield_terms_at_sqrt_weight ha hb]
    linarith
  -- the contraction bound on `[0, t₁]`; at `t = 0` it is an equality
  intro t ht
  obtain rfl | ht₀ := ht.1.eq_or_lt
  · simp
  simpa only [sub_zero] using hs.isContractingOn 0 t₁ (ht₀.trans_le ht.2) x y hx hy
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) t ht

-- ... a constant stimulus `ū` has a unique equilibrium, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.28.
example {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b < 1) (ū : Fin 2 → ℝ) :
    ∃! xstar : Fin 2 → ℝ, twoNeuronHopfield a b Real.tanh xstar ū = 0 := by
  -- in the weighted norm with `η = (√a, √b)` the field has `osL = -1 + √(a b)`
  -- (equation (4.59)), ...
  have hη : ∀ i, 0 < (![√a, √b] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> simp [ha, hb]
  have hosL := RegularPairing.oneSidedLipschitzVec_twoNeuronHopfield_tanh ha hb hη
    (RegularPairing.ofNorm _) ū
  rw [RegularPairing.oneSidedLipschitzVec, image_withVectorNorm_of_univ,
    RegularPairing.ofNorm_oneSidedLipschitz] at hosL
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    max_hopfield_terms_at_sqrt_weight ha hb] at hosL
  -- ... and the rate `c = 1 - √(a b)` is positive since `a b < 1`
  have hc : 0 < 1 - √(a * b) := sub_pos.2 ((Real.sqrt_lt' one_pos).2 (by simpa using hab))
  -- the field is continuous
  have hF : Continuous fun z : WithVectorNorm (weightedLinfty hη) =>
      WithVectorNorm.of (weightedLinfty hη) (twoNeuronHopfield a b Real.tanh z.vec ū) := by
    have htanh : Continuous Real.tanh :=
      continuous_iff_continuousAt.2 fun x => (Real.hasDerivAt_tanh x).continuousAt
    have hof : Continuous (WithVectorNorm.of (weightedLinfty hη)) :=
      (WithVectorNorm.continuousLinearEquiv _).continuous
    have hvec : Continuous fun z : WithVectorNorm (weightedLinfty hη) => z.vec :=
      (WithVectorNorm.continuousLinearEquiv _).symm.continuous
    unfold twoNeuronHopfield
    fun_prop
  -- a strongly contracting field has a unique equilibrium (Theorem 5.1 (ii)), read back in
  -- coordinates
  obtain ⟨z, hz, huniq⟩ := existsUnique_eq_zero_of_oneSidedLipschitz_le (c := 1 - √(a * b)) hF
    (hosL.trans_le (EReal.coe_le_coe_iff.2 (by linarith))) hc
  refine ⟨z.vec, congrArg WithVectorNorm.vec hz, fun y hy => ?_⟩
  exact congrArg WithVectorNorm.vec (huniq (WithVectorNorm.of (weightedLinfty hη) y) (by simp [hy]))

-- ... which is globally exponentially stable; ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.28.
example {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b < 1)
    {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) (hη_eq : η = ![√a, √b])
    {ū xstar : Fin 2 → ℝ} {Y : Type*}
    {s : ContinuousSystem (WithVectorNorm (weightedLinfty hη)) Unit Y}
    (hF : ∀ t x, (s.F t x ()).vec = twoNeuronHopfield a b Real.tanh x.vec ū)
    (hxstar : twoNeuronHopfield a b Real.tanh xstar ū = 0) :
    s.GloballyExponentiallyStable (WithVectorNorm.of (weightedLinfty hη) xstar) := by
  subst hη_eq
  -- `osL = -1 + √(a b)` at `η = (√a, √b)` (equation (4.59)), ...
  have hosL := RegularPairing.oneSidedLipschitzVec_twoNeuronHopfield_tanh ha hb hη
    (RegularPairing.ofNorm _) ū
  rw [RegularPairing.oneSidedLipschitzVec, image_withVectorNorm_of_univ,
    RegularPairing.ofNorm_oneSidedLipschitz] at hosL
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    max_hopfield_terms_at_sqrt_weight ha hb] at hosL
  -- ... and the rate `c = 1 - √(a b)` is positive since `a b < 1`
  have hc : 0 < 1 - √(a * b) := sub_pos.2 ((Real.sqrt_lt' one_pos).2 (by simpa using hab))
  -- `x⋆` is an equilibrium of the strongly contracting field: Theorem 5.1 (ii)
  exact ContinuousSystem.globallyExponentiallyStableOn_of_oneSidedLipschitz_le
    (F := fun x => WithVectorNorm.of (weightedLinfty hη) (twoNeuronHopfield a b Real.tanh x.vec ū))
    (c := 1 - √(a * b)) (fun t x => WithVectorNorm.ext (hF t x))
    (hosL.trans_le (EReal.coe_le_coe_iff.2 (by linarith))) hc
    (fun _ _ _ _ _ _ _ => mem_univ _) (mem_univ _) (by simp [hxstar])

-- ... a continuous `T`-periodic stimulus entrains the network to a `T`-periodic activity
-- pattern, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.28.
example {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b < 1)
    {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) (hη_eq : η = ![√a, √b])
    {Y : Type*} {s : ContinuousSystem (WithVectorNorm (weightedLinfty hη)) (Fin 2 → ℝ) Y}
    (hF : ∀ t x v, (s.F t x v).vec = twoNeuronHopfield a b Real.tanh x.vec v)
    {u : ℝ → Fin 2 → ℝ} {T : ℝ}
    (hu : Continuous u)
    (hT : 0 < T)
    (hu_per : ∀ t, u (t + T) = u t) :
    ∃ xstar : ℝ → WithVectorNorm (weightedLinfty hη), s.IsTrajectoryOn u xstar (Ici 0) ∧
      ∀ t ≥ 0, xstar (t + T) = xstar t := by
  subst hη_eq
  -- at every time, `osL = -1 + √(a b) = -c` at `η = (√a, √b)` (equation (4.59))
  have hv (t : ℝ) : s.vectorField u t = fun x =>
      WithVectorNorm.of (weightedLinfty hη) (twoNeuronHopfield a b Real.tanh x.vec (u t)) :=
    funext fun x => WithVectorNorm.ext (hF t x (u t))
  have hosL (t : ℝ) : osL (s.vectorField u t) ≤ ((-(1 - √(a * b)) : ℝ) : EReal) := by
    have h := RegularPairing.oneSidedLipschitzVec_twoNeuronHopfield_tanh ha hb hη
      (RegularPairing.ofNorm _) (u t)
    rw [RegularPairing.oneSidedLipschitzVec, image_withVectorNorm_of_univ,
      RegularPairing.ofNorm_oneSidedLipschitz] at h
    rw [hv, h, EReal.coe_le_coe_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, max_hopfield_terms_at_sqrt_weight ha hb]
    linarith
  -- so the network is infinitesimally contracting with rate `c = 1 - √(a b)`, positive since
  -- `a b < 1`
  have hs : s.IsInfinitesimallyContractingOn u univ (1 - √(a * b)) := .of_forall hosL
  have hc : 0 < 1 - √(a * b) := sub_pos.2 ((Real.sqrt_lt' one_pos).2 (by simpa using hab))
  -- the field is continuous, so solutions exist on `[t₀, ∞)` (Theorem 4.10 (iii)) and agree
  -- with every solution segment from the same point (Theorem 4.10 (ii))
  have htanh : Continuous Real.tanh :=
    continuous_iff_continuousAt.2 fun x => (Real.hasDerivAt_tanh x).continuousAt
  have hof : Continuous (WithVectorNorm.of (weightedLinfty hη)) :=
    (WithVectorNorm.continuousLinearEquiv _).continuous
  have hvec : Continuous fun z : WithVectorNorm (weightedLinfty hη) => z.vec :=
    (WithVectorNorm.continuousLinearEquiv _).symm.continuous
  have hFc : Continuous (Function.uncurry (s.vectorField u)) := by
    rw [funext hv]
    exact hof.comp (f := fun p : ℝ × WithVectorNorm (weightedLinfty hη) =>
      twoNeuronHopfield a b Real.tanh p.2.vec (u p.1)) (by unfold twoNeuronHopfield; fun_prop)
  have hcomplete : ∀ t₀ ≥ 0, s.IsForwardCompleteOn u t₀ univ := by
    intro t₀ ht₀ t₁ x _ hx _
    obtain ⟨y, hy, hy₀⟩ := ContinuousSystem.exists_isTrajectoryOn_Ici_of_oneSidedLipschitz_le
      hFc.continuousOn continuousOn_const (fun t _ => hosL t) ht₀ (x t₀)
    exact ⟨y, hy, ContinuousSystem.IsTrajectoryOn.eqOn_of_oneSidedLipschitz_le
      (p := RegularPairing.ofNorm _) continuousOn_const (fun r _ => hosL r)
      (hy.mono Icc_subset_Ici_self) hx hy₀⟩
  -- Theorem 5.6 on the whole space, which is closed and forward invariant; the field is
  -- `T`-periodic since the stimulus is
  obtain ⟨xstar, hxstar, hper⟩ := hs.exists_periodic_isTrajectoryOn isClosed_univ univ_nonempty
    (fun _ _ _ _ _ _ _ => mem_univ _) hcomplete hc hT fun t _ x _ => by simp only [hv, hu_per]
  exact ⟨fun t => xstar t, hxstar, fun t ht => congrArg Subtype.val (hper t ht)⟩

-- ... the only one, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.28.
example {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b < 1)
    {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) (hη_eq : η = ![√a, √b])
    {Y : Type*} {s : ContinuousSystem (WithVectorNorm (weightedLinfty hη)) (Fin 2 → ℝ) Y}
    (hF : ∀ t x v, (s.F t x v).vec = twoNeuronHopfield a b Real.tanh x.vec v)
    {u : ℝ → Fin 2 → ℝ} {T : ℝ} {x y : ℝ → WithVectorNorm (weightedLinfty hη)}
    (hT : 0 < T)
    (hx : s.IsTrajectoryOn u x (Ici 0))
    (hx_per : ∀ t ≥ 0, x (t + T) = x t)
    (hy : s.IsTrajectoryOn u y (Ici 0))
    (hy_per : ∀ t ≥ 0, y (t + T) = y t) :
    EqOn x y (Ici 0) := by
  subst hη_eq
  -- the network is infinitesimally contracting with rate `c = 1 - √(a b)` (equation (4.59)), ...
  have hs : s.IsInfinitesimallyContractingOn u univ (1 - √(a * b)) := by
    rw [← image_withVectorNorm_of_univ,
      ContinuousSystem.isInfinitesimallyContractingOn_iff_vectorNorm hF]
    refine .of_forall fun t => ?_
    rw [← RegularPairing.ofNorm_oneSidedLipschitzVec,
      RegularPairing.oneSidedLipschitzVec_twoNeuronHopfield_tanh ha hb hη, EReal.coe_le_coe_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, max_hopfield_terms_at_sqrt_weight ha hb]
    linarith
  -- ... positive since `a b < 1`
  have hc : 0 < 1 - √(a * b) := sub_pos.2 ((Real.sqrt_lt' one_pos).2 (by simpa using hab))
  -- Theorem 5.6: two `T`-periodic trajectories coincide
  have h := hs.eqOn_of_periodic (x := fun t => ⟨x t, mem_univ _⟩)
    (y := fun t => ⟨y t, mem_univ _⟩) hc
    hT hx (fun t ht => Subtype.ext (hx_per t ht)) hy (fun t ht => Subtype.ext (hy_per t ht))
  exact fun t ht => congrArg Subtype.val (h ht)

-- ... approached with rate `c` from every initial state: a contracting network keeps no memory
-- of its initial condition.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.28.
example {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) (hη_eq : η = ![√a, √b])
    {Y : Type*} {s : ContinuousSystem (WithVectorNorm (weightedLinfty hη)) (Fin 2 → ℝ) Y}
    (hF : ∀ t x v, (s.F t x v).vec = twoNeuronHopfield a b Real.tanh x.vec v)
    {u : ℝ → Fin 2 → ℝ} {xstar : ℝ → WithVectorNorm (weightedLinfty hη)}
    (hu : Continuous u)
    (hxstar : s.IsTrajectoryOn u xstar (Ici 0))
    (x₀ : WithVectorNorm (weightedLinfty hη)) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖s.stateTransitionMap u t 0 x₀ - xstar t‖ ≤
      Real.exp (-(1 - √(a * b)) * t) * ‖x₀ - xstar 0‖ := by
  subst hη_eq
  -- at every time, `osL = -1 + √(a b) = -c` at `η = (√a, √b)` (equation (4.59))
  have hv (t : ℝ) : s.vectorField u t = fun x =>
      WithVectorNorm.of (weightedLinfty hη) (twoNeuronHopfield a b Real.tanh x.vec (u t)) :=
    funext fun x => WithVectorNorm.ext (hF t x (u t))
  have hosL (t : ℝ) : osL (s.vectorField u t) ≤ ((-(1 - √(a * b)) : ℝ) : EReal) := by
    have h := RegularPairing.oneSidedLipschitzVec_twoNeuronHopfield_tanh ha hb hη
      (RegularPairing.ofNorm _) (u t)
    rw [RegularPairing.oneSidedLipschitzVec, image_withVectorNorm_of_univ,
      RegularPairing.ofNorm_oneSidedLipschitz] at h
    rw [hv, h, EReal.coe_le_coe_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, max_hopfield_terms_at_sqrt_weight ha hb]
    linarith
  -- so the network is infinitesimally contracting with rate `c`
  have hs : s.IsInfinitesimallyContractingOn u univ (1 - √(a * b)) := .of_forall hosL
  -- the field is continuous, so the solution from `x₀` exists on `[0, ∞)` (Theorem 4.10 (iii))
  have htanh : Continuous Real.tanh :=
    continuous_iff_continuousAt.2 fun x => (Real.hasDerivAt_tanh x).continuousAt
  have hof : Continuous (WithVectorNorm.of (weightedLinfty hη)) :=
    (WithVectorNorm.continuousLinearEquiv _).continuous
  have hvec : Continuous fun z : WithVectorNorm (weightedLinfty hη) => z.vec :=
    (WithVectorNorm.continuousLinearEquiv _).symm.continuous
  have hFc : Continuous (Function.uncurry (s.vectorField u)) := by
    rw [funext hv]
    exact hof.comp (f := fun p : ℝ × WithVectorNorm (weightedLinfty hη) =>
      twoNeuronHopfield a b Real.tanh p.2.vec (u p.1)) (by unfold twoNeuronHopfield; fun_prop)
  obtain ⟨y, hy, hy₀⟩ := ContinuousSystem.exists_isTrajectoryOn_Ici_of_oneSidedLipschitz_le
    hFc.continuousOn continuousOn_const (fun t _ => hosL t) le_rfl x₀
  -- Theorem 5.6: every solution approaches the trajectory `x⋆` with rate `c`
  simpa only [sub_zero] using hs.norm_stateTransitionMap_sub_le_of_isTrajectoryOn
    (fun _ _ _ _ _ _ _ => mem_univ _) hxstar (mapsTo_univ _ _) (mem_univ x₀) le_rfl
    ⟨ht, y, hy₀, hy.mono Icc_subset_Ici_self⟩

-- In the asymmetric case `a = 2`, `b = 1/8` the rate is `1/2`, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.28.
example {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) (hη_eq : η = ![√2, √(1 / 8)])
    {Y : Type*} {s : ContinuousSystem (WithVectorNorm (weightedLinfty hη)) (Fin 2 → ℝ) Y}
    (hF : ∀ t x v, (s.F t x v).vec = twoNeuronHopfield 2 (1 / 8) Real.tanh x.vec v)
    (u : ℝ → Fin 2 → ℝ) :
    s.IsInfinitesimallyContractingOn u univ (1 / 2) := by
  subst hη_eq
  -- at `η = (√2, √(1/8))` both terms `a η₂ / η₁` and `b η₁ / η₂` are `√(2 · 1/8) = 1/2`
  have hterms : max (2 * (√(1 / 8) / √2)) (1 / 8 * (√2 / √(1 / 8))) = 1 / 2 := by
    rw [max_hopfield_terms_at_sqrt_weight (by norm_num) (by norm_num),
      show (2 : ℝ) * (1 / 8) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  -- so at every time `osL = -1 + 1/2 = -1/2` (equation (4.59))
  rw [← image_withVectorNorm_of_univ,
    ContinuousSystem.isInfinitesimallyContractingOn_iff_vectorNorm hF]
  refine .of_forall fun t => ?_
  rw [← RegularPairing.ofNorm_oneSidedLipschitzVec,
    RegularPairing.oneSidedLipschitzVec_twoNeuronHopfield_tanh (by norm_num) (by norm_num) hη,
    EReal.coe_le_coe_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hterms]
  norm_num

-- ... with the stimulus measured in the same weighted norm, the gain of Property #3 is `2`, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.28.
example {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) (hη_eq : η = ![√2, √(1 / 8)])
    {Y : Type*}
    {s : ContinuousSystem (WithVectorNorm (weightedLinfty hη))
      (WithVectorNorm (weightedLinfty hη)) Y}
    (hF : ∀ t x v, (s.F t x v).vec = twoNeuronHopfield 2 (1 / 8) Real.tanh x.vec v.vec) :
    s.ExponentiallyIncrementallyInputToStateStableWith univ 1 (1 / 2) 2 := by
  subst hη_eq
  -- at `η = (√2, √(1/8))` both terms `a η₂ / η₁` and `b η₁ / η₂` are `√(2 · 1/8) = 1/2`
  have hterms : max (2 * (√(1 / 8) / √2)) (1 / 8 * (√2 / √(1 / 8))) = 1 / 2 := by
    rw [max_hopfield_terms_at_sqrt_weight (by norm_num) (by norm_num),
      show (2 : ℝ) * (1 / 8) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  -- `osL(f(·, v)) = -1/2` at `η = (√2, √(1/8))`, for every stimulus value `v`
  have hosL : ∀ t ≥ (0 : ℝ), ∀ v ∈ (univ : Set (WithVectorNorm (weightedLinfty hη))),
      osL (fun z => s.F t z v) ≤ ((-(1 / 2) : ℝ) : EReal) := by
    intro t _ v _
    have h := RegularPairing.oneSidedLipschitzVec_twoNeuronHopfield_tanh
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 8) hη (RegularPairing.ofNorm _) v.vec
    rw [RegularPairing.oneSidedLipschitzVec, image_withVectorNorm_of_univ,
      RegularPairing.ofNorm_oneSidedLipschitz] at h
    rw [show (fun z => s.F t z v) = fun z => WithVectorNorm.of (weightedLinfty hη)
      (twoNeuronHopfield 2 (1 / 8) Real.tanh z.vec v.vec) from
        funext fun z => WithVectorNorm.ext (hF t z v), h, EReal.coe_le_coe_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hterms]
    norm_num
  -- the stimulus enters additively, so `f(x, ·)` is `1`-Lipschitz in the same norm
  have hℓ : ∀ t ≥ (0 : ℝ), ∀ z, LipschitzOnWith 1 (fun v => s.F t z v) univ := by
    intro t _ z
    refine LipschitzOnWith.of_dist_le_mul fun v _ w _ => ?_
    rw [dist_eq_norm, dist_eq_norm, show s.F t z v - s.F t z w = v - w from
      WithVectorNorm.ext (by
        rw [WithVectorNorm.vec_sub, WithVectorNorm.vec_sub, hF, hF]
        unfold twoNeuronHopfield
        abel)]
    simp
  -- Corollary 5.8 (ii) with `c = 1/2`, `ℓ = 1`: the gain is `ℓ / c = 2`
  convert ContinuousSystem.exponentiallyIncrementallyInputToStateStableWith_of_oneSidedLipschitz
    hosL hℓ (by norm_num) using 1
  norm_num

-- ... and the tracking constant of Property #5 is `4`: for the equilibrium map `x⋆` and a
-- continuously differentiable stimulus `u` with bounded derivative,
-- `limsup ‖x(t) - x⋆(u(t))‖ ≤ 4 limsup ‖u̇(t)‖`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.28.
example {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) (hη_eq : η = ![√2, √(1 / 8)])
    {Y : Type*}
    {s : ContinuousSystem (WithVectorNorm (weightedLinfty hη))
      (WithVectorNorm (weightedLinfty hη)) Y}
    (hF : ∀ t x v, (s.F t x v).vec = twoNeuronHopfield 2 (1 / 8) Real.tanh x.vec v.vec)
    {xstar : WithVectorNorm (weightedLinfty hη) → WithVectorNorm (weightedLinfty hη)}
    (hxstar : ∀ v, twoNeuronHopfield 2 (1 / 8) Real.tanh (xstar v).vec v.vec = 0)
    {u u' : ℝ → WithVectorNorm (weightedLinfty hη)} {x : ℝ → WithVectorNorm (weightedLinfty hη)}
    (hu : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (u' t) (Ici 0) t)
    (hu' : ContinuousOn u' (Ici 0))
    (hu'_bdd : IsBoundedUnder (· ≤ ·) atTop (fun t => ‖u' t‖))
    (hx : s.IsTrajectoryOn u x (Ici 0)) :
    limsup (fun t => ‖x t - xstar (u t)‖) atTop ≤ 4 * limsup (fun t => ‖u' t‖) atTop := by
  subst hη_eq
  -- at `η = (√2, √(1/8))` both terms `a η₂ / η₁` and `b η₁ / η₂` are `√(2 · 1/8) = 1/2`
  have hterms : max (2 * (√(1 / 8) / √2)) (1 / 8 * (√2 / √(1 / 8))) = 1 / 2 := by
    rw [max_hopfield_terms_at_sqrt_weight (by norm_num) (by norm_num),
      show (2 : ℝ) * (1 / 8) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  -- the field is time invariant: `F(t, x, v) = f(x, v)`
  have hF0 : ∀ t z v, s.F t z v = s.F 0 z v := fun t z v =>
    WithVectorNorm.ext (by rw [hF, hF])
  have hf : s.F 0 = fun z v => WithVectorNorm.of (weightedLinfty hη)
      (twoNeuronHopfield 2 (1 / 8) Real.tanh z.vec v.vec) :=
    funext₂ fun z v => WithVectorNorm.ext (hF 0 z v)
  -- `osL(f(·, v)) = -1/2` at `η = (√2, √(1/8))`, for every stimulus value `v`
  have hosL : ∀ v ∈ (univ : Set (WithVectorNorm (weightedLinfty hη))),
      osL (fun z => s.F 0 z v) ≤ ((-((1 / 2 : NNReal) : ℝ) : ℝ) : EReal) := by
    intro v _
    have h := RegularPairing.oneSidedLipschitzVec_twoNeuronHopfield_tanh
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 8) hη (RegularPairing.ofNorm _) v.vec
    rw [RegularPairing.oneSidedLipschitzVec, image_withVectorNorm_of_univ,
      RegularPairing.ofNorm_oneSidedLipschitz] at h
    rw [hf, h, EReal.coe_le_coe_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hterms]
    norm_num [NNReal.coe_div]
  -- the stimulus enters additively, so `f(x, ·)` is `1`-Lipschitz in the same norm
  have hℓ : ∀ z, LipschitzOnWith 1 (s.F 0 z) univ := fun z =>
    LipschitzOnWith.of_dist_le_mul fun v _ w _ => by
      rw [dist_eq_norm, dist_eq_norm, show s.F 0 z v - s.F 0 z w = v - w from
        WithVectorNorm.ext (by
          rw [WithVectorNorm.vec_sub, WithVectorNorm.vec_sub, hF, hF]
          unfold twoNeuronHopfield
          abel)]
      simp
  -- `f` is continuous, and `x⋆(v)` is an equilibrium of `f(·, v)` for every stimulus value `v`
  have hFc : ContinuousOn (Function.uncurry (s.F 0)) (univ ×ˢ univ) := by
    have htanh : Continuous Real.tanh :=
      continuous_iff_continuousAt.2 fun x => (Real.hasDerivAt_tanh x).continuousAt
    have hof : Continuous (WithVectorNorm.of (weightedLinfty hη)) :=
      (WithVectorNorm.continuousLinearEquiv _).continuous
    have hvec : Continuous fun z : WithVectorNorm (weightedLinfty hη) => z.vec :=
      (WithVectorNorm.continuousLinearEquiv _).symm.continuous
    rw [hf]
    exact (hof.comp (f := fun p : WithVectorNorm (weightedLinfty hη) ×
      WithVectorNorm (weightedLinfty hη) => twoNeuronHopfield 2 (1 / 8) Real.tanh p.1.vec p.2.vec)
      (by unfold twoNeuronHopfield; fun_prop)).continuousOn
  have hxstar' : ∀ v ∈ (univ : Set (WithVectorNorm (weightedLinfty hη))),
      s.F 0 (xstar v) v = 0 := fun v _ => WithVectorNorm.ext ((hF 0 (xstar v) v).trans (hxstar v))
  -- Theorem 5.13 (i): `x⋆` is `ℓ / c = 2`-Lipschitz; Theorem 5.13 (ii): the factor is `2 / c = 4`
  have hc : (0 : NNReal) < 1 / 2 := by norm_num
  refine (hx.limsup_norm_sub_equilibrium_le hF0 hFc hosL hc hxstar'
    (lipschitzOnWith_equilibrium_of_oneSidedLipschitz_le hosL hc hℓ hxstar') hu hu'
    (mapsTo_univ _ _) hu'_bdd).trans_eq ?_
  norm_num [NNReal.coe_div]

-- A perturbation `ΔA` of the synaptic matrix adds `G(x) = ΔA Φ(x)`, whose Jacobian is
-- `ΔA diag(d₁(x₁), d₂(x₂))`, `dᵢ = 1 - tanh² ∈ (0, 1]`, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.28.
example (ΔA : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    HasJacobianAt (fun x => ΔA *ᵥ fun i => Real.tanh (x i))
      (ΔA * diagonal fun i => 1 - Real.tanh (x i) ^ 2) x := by
  -- `Φ` acts entrywise, so its derivative at `x` is `diag(d(x))`; then the chain rule
  have hΦ : HasFDerivAt (fun x i => Real.tanh (x i))
      (diagonal fun i => 1 - Real.tanh (x i) ^ 2).toCLM x := by
    rw [hasFDerivAt_pi']
    intro i
    refine ((Real.hasDerivAt_tanh (x i)).comp_hasFDerivAt x
      (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ => ℝ) i x)).congr_fderiv ?_
    ext v
    simp [mulVec_diagonal]
  refine (ΔA.toCLM.hasFDerivAt.comp x hΦ).congr_fderiv ?_
  ext v i
  simp [mulVec_mulVec]

-- ... so, a diagonal matrix having weighted ℓ∞ norm its largest entry in absolute value, the log
-- norm of this Jacobian is at most `‖ΔA‖_{∞,[η]⁻¹}`, for every weight `η` and every regular
-- pairing, so `osL(G) ≤ b_G = ‖ΔA‖_{∞,[η]⁻¹}`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.28.
example {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) (ΔA : Matrix (Fin 2) (Fin 2) ℝ)
    (p : RegularPairing (WithVectorNorm (weightedLinfty hη))) :
    p.oneSidedLipschitzVec univ (fun x => ΔA *ᵥ fun i => Real.tanh (x i)) ≤
      (weightedLinfty hη).opNorm ΔA := by
  -- the Jacobian of `x ↦ ΔA Φ(x)` is `ΔA diag(d(x))`, `dᵢ = 1 - tanh² xᵢ`, ...
  have hJ (x : Fin 2 → ℝ) : HasJacobianAt (fun x => ΔA *ᵥ fun i => Real.tanh (x i))
      (ΔA * diagonal fun i => 1 - Real.tanh (x i) ^ 2) x := by
    have hΦ : HasFDerivAt (fun x i => Real.tanh (x i))
        (diagonal fun i => 1 - Real.tanh (x i) ^ 2).toCLM x := by
      rw [hasFDerivAt_pi']
      intro i
      refine ((Real.hasDerivAt_tanh (x i)).comp_hasFDerivAt x
        (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ => ℝ) i x)).congr_fderiv ?_
      ext v
      simp [mulVec_diagonal]
    refine (ΔA.toCLM.hasFDerivAt.comp x hΦ).congr_fderiv ?_
    ext v i
    simp [mulVec_mulVec]
  -- ... continuous in `x`, since `tanh` is
  have htanh : Continuous Real.tanh :=
    continuous_iff_continuousAt.2 fun x => (Real.hasDerivAt_tanh x).continuousAt
  -- so `osL(G)` is the supremum of the log norms of the Jacobians
  rw [p.oneSidedLipschitzVec_eq_iSup_logNorm convex_univ (by simp) (fun x _ => hJ x)
    (by fun_prop)]
  refine iSup₂_le fun x _ => EReal.coe_le_coe_iff.2 ?_
  -- `μ ≤ ‖·‖`, the norm is submultiplicative, and `diag(d(x))` has norm `maxᵢ |dᵢ(xᵢ)| ≤ 1`
  calc (weightedLinfty hη).logNorm (ΔA * diagonal fun i => 1 - Real.tanh (x i) ^ 2)
      ≤ (weightedLinfty hη).opNorm (ΔA * diagonal fun i => 1 - Real.tanh (x i) ^ 2) :=
        _root_.logNorm_le_norm _
    _ ≤ (weightedLinfty hη).opNorm ΔA *
        (weightedLinfty hη).opNorm (diagonal fun i => 1 - Real.tanh (x i) ^ 2) :=
        (weightedLinfty hη).opNorm_mul_le _ _
    _ ≤ (weightedLinfty hη).opNorm ΔA * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ ((weightedLinfty hη).opNorm_nonneg _)
        rw [opNorm_linfty_diagonal hη]
        refine Finset.sup'_le _ _ fun i _ => ?_
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ hji => by
          rw [diagonal_apply_ne _ hji.symm, abs_zero, mul_zero]]
        simp only [diagonal_apply_eq, div_self (hη i).ne', one_mul]
        rw [abs_le]
        constructor <;> nlinarith [Real.tanh_sq_lt_one (x i), sq_nonneg (Real.tanh (x i))]
    _ = (weightedLinfty hη).opNorm ΔA := mul_one _

-- ... and Theorem 5.10 (i) gives the rate `c - b_G`, a strong rate whenever `b_G < c`, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.28.
example {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) (hη_eq : η = ![√a, √b])
    (ΔA : Matrix (Fin 2) (Fin 2) ℝ)
    {Y : Type*} {s : ContinuousSystem (WithVectorNorm (weightedLinfty hη)) (Fin 2 → ℝ) Y}
    (hF : ∀ t x v, (s.F t x v).vec =
      twoNeuronHopfield a b Real.tanh x.vec v + ΔA *ᵥ fun i => Real.tanh (x.vec i))
    (u : ℝ → Fin 2 → ℝ) :
    s.IsInfinitesimallyContractingOn u univ (1 - √(a * b) - (weightedLinfty hη).opNorm ΔA) := by
  subst hη_eq
  -- the nominal network `ẋ = -x + A Φ(x) + u` has rate `c = 1 - √(a b)` (equation (4.59))
  let s₀ : ContinuousSystem (WithVectorNorm (weightedLinfty hη)) (Fin 2 → ℝ) Y :=
    ⟨fun _ x v => WithVectorNorm.of (weightedLinfty hη) (twoNeuronHopfield a b Real.tanh x.vec v),
      s.h⟩
  have hs₀ : s₀.IsInfinitesimallyContractingOn u univ (1 - √(a * b)) := by
    rw [← image_withVectorNorm_of_univ,
      ContinuousSystem.isInfinitesimallyContractingOn_iff_vectorNorm
        (f := fun x v => twoNeuronHopfield a b Real.tanh x v) fun _ _ _ => rfl]
    refine .of_forall fun t => ?_
    rw [← RegularPairing.ofNorm_oneSidedLipschitzVec,
      RegularPairing.oneSidedLipschitzVec_twoNeuronHopfield_tanh ha hb hη, EReal.coe_le_coe_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, max_hopfield_terms_at_sqrt_weight ha hb]
    linarith
  -- the error adds `G(x) = ΔA Φ(x)`, with `osL(G) ≤ b_G = ‖ΔA‖_{∞,[η]⁻¹}`: Theorem 5.10 (i)
  refine hs₀.of_perturbation (s := s₀) (s' := s)
    (G := fun _ x => WithVectorNorm.of (weightedLinfty hη) (ΔA *ᵥ fun i => Real.tanh (x.vec i)))
    (fun t x => WithVectorNorm.ext (hF t x (u t))) fun _ => ?_
  -- the Jacobian of `G` is `ΔA diag(d(x))`, `dᵢ = 1 - tanh² xᵢ`, ...
  have hJ (x : Fin 2 → ℝ) : HasJacobianAt (fun x => ΔA *ᵥ fun i => Real.tanh (x i))
      (ΔA * diagonal fun i => 1 - Real.tanh (x i) ^ 2) x := by
    have hΦ : HasFDerivAt (fun x i => Real.tanh (x i))
        (diagonal fun i => 1 - Real.tanh (x i) ^ 2).toCLM x := by
      rw [hasFDerivAt_pi']
      intro i
      refine ((Real.hasDerivAt_tanh (x i)).comp_hasFDerivAt x
        (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ => ℝ) i x)).congr_fderiv ?_
      ext v
      simp [mulVec_diagonal]
    refine (ΔA.toCLM.hasFDerivAt.comp x hΦ).congr_fderiv ?_
    ext v i
    simp [mulVec_mulVec]
  -- ... continuous in `x`, since `tanh` is
  have htanh : Continuous Real.tanh :=
    continuous_iff_continuousAt.2 fun x => (Real.hasDerivAt_tanh x).continuousAt
  -- so `osL(G)` is the supremum of the log norms of the Jacobians
  have hG := RegularPairing.oneSidedLipschitzVec_eq_iSup_logNorm
    (RegularPairing.ofNorm (WithVectorNorm (weightedLinfty hη)))
    (F := fun x => ΔA *ᵥ fun i => Real.tanh (x i)) convex_univ (by simp) (fun x _ => hJ x)
    (by fun_prop)
  rw [RegularPairing.oneSidedLipschitzVec, image_withVectorNorm_of_univ,
    RegularPairing.ofNorm_oneSidedLipschitz] at hG
  refine hG.le.trans (iSup₂_le fun x _ => EReal.coe_le_coe_iff.2 ?_)
  -- `μ ≤ ‖·‖`, the norm is submultiplicative, and `diag(d(x))` has norm `maxᵢ |dᵢ(xᵢ)| ≤ 1`
  calc (weightedLinfty hη).logNorm (ΔA * diagonal fun i => 1 - Real.tanh (x i) ^ 2)
      ≤ (weightedLinfty hη).opNorm (ΔA * diagonal fun i => 1 - Real.tanh (x i) ^ 2) :=
        _root_.logNorm_le_norm _
    _ ≤ (weightedLinfty hη).opNorm ΔA *
        (weightedLinfty hη).opNorm (diagonal fun i => 1 - Real.tanh (x i) ^ 2) :=
        (weightedLinfty hη).opNorm_mul_le _ _
    _ ≤ (weightedLinfty hη).opNorm ΔA * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ ((weightedLinfty hη).opNorm_nonneg _)
        rw [opNorm_linfty_diagonal hη]
        refine Finset.sup'_le _ _ fun i _ => ?_
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ hji => by
          rw [diagonal_apply_ne _ hji.symm, abs_zero, mul_zero]]
        simp only [diagonal_apply_eq, div_self (hη i).ne', one_mul]
        rw [abs_le]
        constructor <;> nlinarith [Real.tanh_sq_lt_one (x i), sq_nonneg (Real.tanh (x i))]
    _ = (weightedLinfty hη).opNorm ΔA := mul_one _

-- ... attained by the symmetric error `ΔA = ε I₂`: the Jacobian at the origin has log norm
-- `-1 + ε + √(a b)`, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.28.
example {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) (hη_eq : η = ![√a, √b]) :
    (weightedLinfty hη).logNorm (twoNeuronHopfieldJacobian a b 1 + ε • 1) =
      -1 + ε + √(a * b) := by
  subst hη_eq
  -- at `η = (√a, √b)` both terms `a η₂ / η₁` and `b η₁ / η₂` are `√(a b)`
  have h₁ : a * (√b / √a) = √(a * b) := by
    rw [Real.sqrt_mul ha.le]
    field_simp
    rw [Real.sq_sqrt ha.le]
  have h₂ : b * (√a / √b) = √(a * b) := by
    rw [Real.sqrt_mul ha.le]
    field_simp
    rw [Real.sq_sqrt hb.le]
  -- `μ(J + ε I₂) = μ(J) + ε`, and `μ(-I₂ + A) = -1 + max {a η₂ / η₁, b η₁ / η₂} = -1 + √(a b)`
  rw [VectorNorm.logNorm_add_smul_one, logNorm_weightedLinfty_twoNeuronHopfieldJacobian ha.le
    hb.le (d := 1) (fun _ => by norm_num) hη]
  simp only [Pi.one_apply, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, h₁, h₂, max_self]
  ring

-- ... and the perturbed one-sided Lipschitz constant is exactly `-(c - ε)`; ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.28.
example {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hε : 0 ≤ ε)
    {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) (hη_eq : η = ![√a, √b])
    (p : RegularPairing (WithVectorNorm (weightedLinfty hη)))
    (u : Fin 2 → ℝ) :
    p.oneSidedLipschitzVec univ
        (fun x => twoNeuronHopfield a b Real.tanh x u + ε • fun i => Real.tanh (x i)) =
      ((-(1 - √(a * b) - ε) : ℝ) : EReal) := by
  subst hη_eq
  -- at `η = (√a, √b)` both terms `a η₂ / η₁` and `b η₁ / η₂` are `√(a b)`
  have h₁ : a * (√b / √a) = √(a * b) := by
    rw [Real.sqrt_mul ha.le]
    field_simp
    rw [Real.sq_sqrt ha.le]
  have h₂ : b * (√a / √b) = √(a * b) := by
    rw [Real.sqrt_mul ha.le]
    field_simp
    rw [Real.sq_sqrt hb.le]
  -- the field has Jacobian `-I₂ + A diag(d(x)) + ε diag(d(x))`, `dᵢ = 1 - tanh² xᵢ ∈ (0, 1]`, ...
  have hJ (x : Fin 2 → ℝ) : HasJacobianAt
      (fun x => twoNeuronHopfield a b Real.tanh x u + ε • fun i => Real.tanh (x i))
      (twoNeuronHopfieldJacobian a b (fun i => 1 - Real.tanh (x i) ^ 2) +
        ε • diagonal fun i => 1 - Real.tanh (x i) ^ 2) x := by
    have hΦ : HasFDerivAt (fun x i => Real.tanh (x i))
        (diagonal fun i => 1 - Real.tanh (x i) ^ 2).toCLM x := by
      rw [hasFDerivAt_pi']
      intro i
      refine ((Real.hasDerivAt_tanh (x i)).comp_hasFDerivAt x
        (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ => ℝ) i x)).congr_fderiv ?_
      ext v
      simp [mulVec_diagonal]
    refine (HasFDerivAt.add (hasJacobianAt_twoNeuronHopfield_tanh a b u x)
      (hΦ.const_smul ε)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [add_mulVec, smul_mulVec]
  -- ... continuous in `x`, since `tanh` is
  have htanh : Continuous Real.tanh :=
    continuous_iff_continuousAt.2 fun x => (Real.hasDerivAt_tanh x).continuousAt
  -- so `osL` is the supremum of the log norms of the Jacobians
  rw [p.oneSidedLipschitzVec_eq_iSup_logNorm convex_univ (by simp) (fun x _ => hJ x)
    (by simp only [twoNeuronHopfieldJacobian_eq]; fun_prop)]
  refine le_antisymm (iSup₂_le fun x _ => ?_) (le_iSup₂_of_le 0 (mem_univ _) (le_of_eq ?_))
  · -- each row term is at most `-1 + ε + √(a b)`, since `0 ≤ dᵢ ≤ 1` and `ε ≥ 0`
    have hd (i : Fin 2) : 0 ≤ 1 - Real.tanh (x i) ^ 2 := sub_nonneg.2 (Real.tanh_sq_lt_one _).le
    have e₁ : a * (1 - Real.tanh (x 1) ^ 2) * √b / √a =
        (1 - Real.tanh (x 1) ^ 2) * √(a * b) := by
      rw [← h₁]
      ring
    have e₂ : b * (1 - Real.tanh (x 0) ^ 2) * √a / √b =
        (1 - Real.tanh (x 0) ^ 2) * √(a * b) := by
      rw [← h₂]
      ring
    rw [logNorm_linfty_diagonal hη, EReal.coe_le_coe_iff, Finset.sup'_le_iff]
    refine Fin.forall_fin_two.2 ⟨fun _ => ?_, fun _ => ?_⟩
    · simp [Fin.univ_succ, twoNeuronHopfieldJacobian_eq, abs_of_pos ha, abs_of_nonneg (hd 1)]
      nlinarith [mul_nonneg hε (sq_nonneg (Real.tanh (x 0))),
        mul_nonneg (sq_nonneg (Real.tanh (x 1))) (Real.sqrt_nonneg (a * b))]
    · simp [Fin.univ_succ, twoNeuronHopfieldJacobian_eq, abs_of_pos hb, abs_of_nonneg (hd 0)]
      nlinarith [mul_nonneg hε (sq_nonneg (Real.tanh (x 1))),
        mul_nonneg (sq_nonneg (Real.tanh (x 0))) (Real.sqrt_nonneg (a * b))]
  · -- at the origin `d = 1`, where the log norm is `-1 + ε + √(a b)`
    have h₁' : a * √b / √a = √(a * b) := by rw [mul_div_assoc, h₁]
    have h₂' : b * √a / √b = √(a * b) := by rw [mul_div_assoc, h₂]
    rw [logNorm_linfty_diagonal hη, EReal.coe_eq_coe_iff]
    simp [Fin.univ_succ, twoNeuronHopfieldJacobian_eq, abs_of_pos ha, abs_of_pos hb, h₁', h₂']
    ring

-- ... if the entries of `A` are known only up to `δ`, as after quantization, then
-- `‖ΔA‖_{∞,[η]⁻¹} ≤ δ (1 + max {√(a/b), √(b/a)})`, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.28.
example {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b)
    {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) (hη_eq : η = ![√a, √b])
    {ΔA : Matrix (Fin 2) (Fin 2) ℝ}
    (hΔA : ∀ i j, |ΔA i j| ≤ δ) :
    (weightedLinfty hη).opNorm ΔA ≤ δ * (1 + max √(a / b) √(b / a)) := by
  subst hη_eq
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hΔA 0 0)
  -- row `i` is `∑ⱼ (ηⱼ / ηᵢ) |ΔAᵢⱼ|`: `|ΔA₁₁| + √(b/a) |ΔA₁₂|` and `√(a/b) |ΔA₂₁| + |ΔA₂₂|`
  rw [opNorm_linfty_diagonal hη, Finset.sup'_le_iff]
  refine Fin.forall_fin_two.2 ⟨fun _ => ?_, fun _ => ?_⟩
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [div_self (Real.sqrt_pos.2 ha).ne', ← Real.sqrt_div' _ ha.le]
    nlinarith [hΔA 0 0, mul_le_mul_of_nonneg_left (hΔA 0 1) (Real.sqrt_nonneg (b / a)),
      mul_le_mul_of_nonneg_left (le_max_right √(a / b) √(b / a)) hδ]
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [div_self (Real.sqrt_pos.2 hb).ne', ← Real.sqrt_div' _ hb.le]
    nlinarith [hΔA 1 1, mul_le_mul_of_nonneg_left (hΔA 1 0) (Real.sqrt_nonneg (a / b)),
      mul_le_mul_of_nonneg_left (le_max_left √(a / b) √(b / a)) hδ]

-- ... which is `5 δ` in the asymmetric case.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.28.
example {δ : ℝ} {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) (hη_eq : η = ![√2, √(1 / 8)])
    {ΔA : Matrix (Fin 2) (Fin 2) ℝ}
    (hΔA : ∀ i j, |ΔA i j| ≤ δ) :
    (weightedLinfty hη).opNorm ΔA ≤ 5 * δ := by
  subst hη_eq
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hΔA 0 0)
  -- `√(1/8) / √2 = 1/4` and `√2 / √(1/8) = 4`: the rows are `|ΔA₁₁| + |ΔA₁₂| / 4` and
  -- `4 |ΔA₂₁| + |ΔA₂₂|`
  have h₁ : √(1 / 8) / √2 = 1 / 4 := by
    rw [← Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2),
      show (1 : ℝ) / 8 / 2 = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h₂ : √2 / √(1 / 8) = 4 := by
    rw [← Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 1 / 8),
      show (2 : ℝ) / (1 / 8) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [opNorm_linfty_diagonal hη, Finset.sup'_le_iff]
  refine Fin.forall_fin_two.2 ⟨fun _ => ?_, fun _ => ?_⟩
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h₁,
      div_self (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne']
    linarith [hΔA 0 0, hΔA 0 1]
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h₂,
      div_self (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 1 / 8)).ne']
    linarith [hΔA 1 0, hΔA 1 1]

end HopfieldFamily

/-! ## The biochemical network under signals and rate errors -/

section BiochemicalFamily

open Matrix VectorNorm

-- On `V = [0, ∞) × [0, yₘₐₓ]`, for a constant signal `ū ≥ 0` the point
-- `x⋆ = ū / k₀`, `y⋆ = k₂ yₘₐₓ x⋆ / (k₁ + k₂ x⋆)` lies in `V` and is an equilibrium, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.29.
example {k₀ k₁ k₂ yₘₐₓ ū : ℝ} (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hyₘₐₓ : 0 < yₘₐₓ)
    (hū : 0 ≤ ū) {zstar : Fin 2 → ℝ}
    (hzstar : zstar = ![ū / k₀, k₂ * yₘₐₓ * (ū / k₀) / (k₁ + k₂ * (ū / k₀))]) :
    zstar ∈ univ.pi ![Ici 0, Icc 0 yₘₐₓ] ∧
      ![-k₀ * zstar 0 + k₁ * zstar 1 - k₂ * (yₘₐₓ - zstar 1) * zstar 0 + ū,
        -k₁ * zstar 1 + k₂ * (yₘₐₓ - zstar 1) * zstar 0] = 0 := by
  subst hzstar
  -- `x⋆ = ū / k₀ ≥ 0`, `k₀ x⋆ = ū` and `y⋆ (k₁ + k₂ x⋆) = k₂ yₘₐₓ x⋆`
  have hx : 0 ≤ ū / k₀ := div_nonneg hū hk₀.le
  have hd : 0 < k₁ + k₂ * (ū / k₀) := add_pos_of_pos_of_nonneg hk₁ (mul_nonneg hk₂.le hx)
  have hkx : k₀ * (ū / k₀) = ū := mul_div_cancel₀ ū hk₀.ne'
  have hy : k₂ * yₘₐₓ * (ū / k₀) / (k₁ + k₂ * (ū / k₀)) * (k₁ + k₂ * (ū / k₀)) =
      k₂ * yₘₐₓ * (ū / k₀) := div_mul_cancel₀ _ hd.ne'
  refine ⟨fun i _ => ?_, ?_⟩
  · fin_cases i
    · exact hx
    · exact ⟨div_nonneg (by positivity) hd.le,
        (div_le_iff₀ hd).2 (by nlinarith [mul_pos hk₁ hyₘₐₓ])⟩
  · ext i
    fin_cases i
    · simp
      linear_combination hy - hkx
    · simp
      linear_combination -hy

-- ... the only one in `V`, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.29.
example {k₀ k₁ k₂ yₘₐₓ ū : ℝ} (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    {zstar : Fin 2 → ℝ}
    (hzstar : zstar = ![ū / k₀, k₂ * yₘₐₓ * (ū / k₀) / (k₁ + k₂ * (ū / k₀))])
    {z : Fin 2 → ℝ}
    (hz : z ∈ univ.pi ![Ici 0, Icc 0 yₘₐₓ])
    (hFz : ![-k₀ * z 0 + k₁ * z 1 - k₂ * (yₘₐₓ - z 1) * z 0 + ū,
      -k₁ * z 1 + k₂ * (yₘₐₓ - z 1) * z 0] = 0) :
    z = zstar := by
  -- adding the two equations gives `k₀ x = ū`; the second one, `y (k₁ + k₂ x) = k₂ yₘₐₓ x`
  have h0 : -k₀ * z 0 + k₁ * z 1 - k₂ * (yₘₐₓ - z 1) * z 0 + ū = 0 := congrFun hFz 0
  have h1 : -k₁ * z 1 + k₂ * (yₘₐₓ - z 1) * z 0 = 0 := congrFun hFz 1
  have hx : z 0 = ū / k₀ := by
    rw [eq_div_iff hk₀.ne']
    linear_combination -h0 - h1
  have hd : 0 < k₁ + k₂ * z 0 :=
    add_pos_of_pos_of_nonneg hk₁ (mul_nonneg hk₂.le (hz 0 (mem_univ _)))
  subst hzstar
  ext i
  fin_cases i
  · exact hx
  · change z 1 = k₂ * yₘₐₓ * (ū / k₀) / (k₁ + k₂ * (ū / k₀))
    rw [← hx, eq_div_iff hd.ne']
    linear_combination -h1

-- ... and, in the weighted norm `‖·‖_{1,[(1, q)]}` with `1 < q < 1 + k₀ / (k₂ yₘₐₓ)` and the rate
-- `c_q = min {k₀ - k₂ yₘₐₓ (q - 1), k₁ (1 - 1/q)}`, every solution from `V` satisfies
-- `‖z(t) - z⋆‖ ≤ e^{-c_q t} ‖z(0) - z⋆‖`; ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.29.
example {k₀ k₁ k₂ yₘₐₓ ū : ℝ} (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hyₘₐₓ : 0 < yₘₐₓ)
    (hū : 0 ≤ ū)
    {q : ℝ} (hq : 1 < q)
    {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) (hη_eq : η = ![1, q])
    {c : ℝ} (hc : c = min (k₀ - k₂ * yₘₐₓ * (q - 1)) (k₁ * (1 - 1 / q)))
    {zstar : Fin 2 → ℝ}
    (hzstar : zstar = ![ū / k₀, k₂ * yₘₐₓ * (ū / k₀) / (k₁ + k₂ * (ū / k₀))])
    {Y : Type*} {s : ContinuousSystem (WithVectorNorm (weightedL1 hη)) Unit Y}
    (hF : ∀ t z, (s.F t z ()).vec =
      ![-k₀ * z.vec 0 + k₁ * z.vec 1 - k₂ * (yₘₐₓ - z.vec 1) * z.vec 0 + ū,
        -k₁ * z.vec 1 + k₂ * (yₘₐₓ - z.vec 1) * z.vec 0])
    {z : ℝ → WithVectorNorm (weightedL1 hη)} {t₁ : ℝ}
    (hz : s.IsTrajectoryOn (fun _ => ()) z (Icc 0 t₁))
    (hz₀ : z 0 ∈ WithVectorNorm.of (weightedL1 hη) '' univ.pi ![Ici 0, Icc 0 yₘₐₓ]) :
    ∀ t ∈ Icc 0 t₁, ‖z t - WithVectorNorm.of (weightedL1 hη) zstar‖ ≤
      Real.exp (-c * t) * ‖z 0 - WithVectorNorm.of (weightedL1 hη) zstar‖ := by
  -- `z⋆` lies in `V` and is an equilibrium
  have hzV : zstar ∈ univ.pi ![Ici 0, Icc 0 yₘₐₓ] ∧
      ![-k₀ * zstar 0 + k₁ * zstar 1 - k₂ * (yₘₐₓ - zstar 1) * zstar 0 + ū,
        -k₁ * zstar 1 + k₂ * (yₘₐₓ - zstar 1) * zstar 0] = 0 := by
    subst hzstar
    -- `x⋆ = ū / k₀ ≥ 0`, `k₀ x⋆ = ū` and `y⋆ (k₁ + k₂ x⋆) = k₂ yₘₐₓ x⋆`
    have hx : 0 ≤ ū / k₀ := div_nonneg hū hk₀.le
    have hd : 0 < k₁ + k₂ * (ū / k₀) := add_pos_of_pos_of_nonneg hk₁ (mul_nonneg hk₂.le hx)
    have hkx : k₀ * (ū / k₀) = ū := mul_div_cancel₀ ū hk₀.ne'
    have hy : k₂ * yₘₐₓ * (ū / k₀) / (k₁ + k₂ * (ū / k₀)) * (k₁ + k₂ * (ū / k₀)) =
        k₂ * yₘₐₓ * (ū / k₀) := div_mul_cancel₀ _ hd.ne'
    refine ⟨fun i _ => ?_, ?_⟩
    · fin_cases i
      · exact hx
      · exact ⟨div_nonneg (by positivity) hd.le,
          (div_le_iff₀ hd).2 (by nlinarith [mul_pos hk₁ hyₘₐₓ])⟩
    · ext i
      fin_cases i
      · simp
        linear_combination hy - hkx
      · simp
        linear_combination -hy
  -- the rate `c_q` on `V`: equation (4.63), whatever the input
  have hs : s.IsInfinitesimallyContractingOn (fun _ => ())
      (WithVectorNorm.of (weightedL1 hη) '' univ.pi ![Ici 0, Icc 0 yₘₐₓ]) c := by
    rw [ContinuousSystem.isInfinitesimallyContractingOn_iff_vectorNorm
      (f := fun z _ => ![-k₀ * z 0 + k₁ * z 1 - k₂ * (yₘₐₓ - z 1) * z 0 + ū,
        -k₁ * z 1 + k₂ * (yₘₐₓ - z 1) * z 0]) fun t z _ => hF t z]
    refine Filter.Eventually.of_forall fun t => ?_
    rw [← RegularPairing.ofNorm_oneSidedLipschitzVec,
      RegularPairing.oneSidedLipschitzVec_weightedL1_biochemical hk₁ hk₂ hyₘₐₓ hq.le hη hη_eq _
        ū, EReal.coe_le_coe_iff, hc]
    exact max_le (by linarith [min_le_left (k₀ - k₂ * yₘₐₓ * (q - 1)) (k₁ * (1 - 1 / q))])
      (by linarith [min_le_right (k₀ - k₂ * yₘₐₓ * (q - 1)) (k₁ * (1 - 1 / q))])
  -- in coordinates `s` is the network on `ℝ²`, for which `V` is forward invariant
  let s₀ : ContinuousSystem (Fin 2 → ℝ) Unit Unit :=
    ⟨fun _ z _ => ![-k₀ * z 0 + k₁ * z 1 - k₂ * (yₘₐₓ - z 1) * z 0 + ū,
      -k₁ * z 1 + k₂ * (yₘₐₓ - z 1) * z 0], fun _ _ _ => ()⟩
  have hinv : s.IsForwardInvariant (fun _ => ())
      (WithVectorNorm.of (weightedL1 hη) '' univ.pi ![Ici 0, Icc 0 yₘₐₓ]) :=
    (ContinuousSystem.isForwardInvariant_iff_vectorNorm (s₀ := s₀) fun t z _ => hF t z).2
      (isForwardInvariant_biochemical hk₀.le hk₁.le hk₂.le hyₘₐₓ.le (w := fun _ => ū)
        (fun _ => hū) fun _ _ => rfl)
  -- compare with the constant trajectory at `z⋆`
  have h0 : s.IsTrajectoryOn (fun _ => ()) (fun _ => WithVectorNorm.of (weightedL1 hη) zstar)
      (Icc 0 t₁) :=
    ContinuousSystem.isTrajectoryOn_const fun t => WithVectorNorm.ext (by
      rw [ContinuousSystem.vectorField_apply, hF]
      exact hzV.2)
  intro t ht
  rcases (ht.1.trans ht.2).lt_or_eq with ht₁ | ht₁
  · simpa using hs.isContractingOn 0 t₁ ht₁ z _ hz h0 (fun τ hτ => hinv 0 t₁ z hz hz₀ τ hτ)
      (fun _ _ => ⟨zstar, hzV.1, rfl⟩) t ht
  · obtain rfl : t = 0 := le_antisymm (ht.2.trans ht₁.ge) ht.1
    simp

-- ... the same estimate compares any two solutions from `V` driven by a common nonnegative
-- signal, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.29.
example {k₀ k₁ k₂ yₘₐₓ : ℝ} (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hyₘₐₓ : 0 < yₘₐₓ)
    {q : ℝ} (hq : 1 < q) (hq' : q < 1 + k₀ / (k₂ * yₘₐₓ))
    {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) (hη_eq : η = ![1, q])
    {c : ℝ} (hc : c = min (k₀ - k₂ * yₘₐₓ * (q - 1)) (k₁ * (1 - 1 / q)))
    {Y : Type*} {s : ContinuousSystem (WithVectorNorm (weightedL1 hη)) ℝ Y}
    (hF : ∀ t z v, (s.F t z v).vec =
      ![-k₀ * z.vec 0 + k₁ * z.vec 1 - k₂ * (yₘₐₓ - z.vec 1) * z.vec 0 + v,
        -k₁ * z.vec 1 + k₂ * (yₘₐₓ - z.vec 1) * z.vec 0])
    {u : ℝ → ℝ} {z w : ℝ → WithVectorNorm (weightedL1 hη)} {t₁ : ℝ}
    (hu : ∀ t, 0 ≤ u t)
    (hz : s.IsTrajectoryOn u z (Icc 0 t₁))
    (hw : s.IsTrajectoryOn u w (Icc 0 t₁))
    (hz₀ : z 0 ∈ WithVectorNorm.of (weightedL1 hη) '' univ.pi ![Ici 0, Icc 0 yₘₐₓ])
    (hw₀ : w 0 ∈ WithVectorNorm.of (weightedL1 hη) '' univ.pi ![Ici 0, Icc 0 yₘₐₓ]) :
    ∀ t ∈ Icc 0 t₁, ‖z t - w t‖ ≤ Real.exp (-c * t) * ‖z 0 - w 0‖ := by
  -- the rate `c_q` on `V`, whatever the input (Example 4.24 (iii))
  have hs :=
    (isInfinitesimallyContractingOn_biochemical hk₁ hk₂ hyₘₐₓ hq hq' hη hη_eq hc hF u).2
  -- in coordinates `s` is the network on `ℝ²`, for which `V` is forward invariant
  let s₀ : ContinuousSystem (Fin 2 → ℝ) ℝ Unit :=
    ⟨fun _ z v => ![-k₀ * z 0 + k₁ * z 1 - k₂ * (yₘₐₓ - z 1) * z 0 + v,
      -k₁ * z 1 + k₂ * (yₘₐₓ - z 1) * z 0], fun _ _ _ => ()⟩
  have hinv : s.IsForwardInvariant u
      (WithVectorNorm.of (weightedL1 hη) '' univ.pi ![Ici 0, Icc 0 yₘₐₓ]) :=
    (ContinuousSystem.isForwardInvariant_iff_vectorNorm (s₀ := s₀) hF).2
      (isForwardInvariant_biochemical hk₀.le hk₁.le hk₂.le hyₘₐₓ.le hu fun _ _ => rfl)
  intro t ht
  rcases (ht.1.trans ht.2).lt_or_eq with ht₁ | ht₁
  · simpa using hs.isContractingOn 0 t₁ ht₁ z w hz hw (fun τ hτ => hinv 0 t₁ z hz hz₀ τ hτ)
      (fun τ hτ => hinv 0 t₁ w hw hw₀ τ hτ) t ht
  · obtain rfl : t = 0 := le_antisymm (ht.2.trans ht₁.ge) ht.1
    simp

-- ... a continuous nonnegative `T`-periodic signal yields a `T`-periodic pair of concentrations
-- in `V` (Theorem 5.6: `V` is closed and forward invariant, solutions from it are forward
-- complete, the rate `c_q` is uniform on `V` and the vector field is `T`-periodic), ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.29.
example {k₀ k₁ k₂ yₘₐₓ : ℝ} (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hyₘₐₓ : 0 < yₘₐₓ)
    {q : ℝ} (hq : 1 < q) (hq' : q < 1 + k₀ / (k₂ * yₘₐₓ))
    {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) (hη_eq : η = ![1, q])
    {Y : Type*} {s : ContinuousSystem (WithVectorNorm (weightedL1 hη)) ℝ Y}
    (hF : ∀ t z v, (s.F t z v).vec =
      ![-k₀ * z.vec 0 + k₁ * z.vec 1 - k₂ * (yₘₐₓ - z.vec 1) * z.vec 0 + v,
        -k₁ * z.vec 1 + k₂ * (yₘₐₓ - z.vec 1) * z.vec 0])
    {u : ℝ → ℝ} {T : ℝ}
    (hu : ∀ t, 0 ≤ u t)
    (hu_cont : Continuous u)
    (hT : 0 < T)
    (hu_per : ∀ t, u (t + T) = u t) :
    ∃ zstar : ℝ → WithVectorNorm (weightedL1 hη),
      (∀ t ≥ 0, zstar t ∈ WithVectorNorm.of (weightedL1 hη) '' univ.pi ![Ici 0, Icc 0 yₘₐₓ]) ∧
      s.IsTrajectoryOn u zstar (Ici 0) ∧ ∀ t ≥ 0, zstar (t + T) = zstar t := by
  -- Theorem 5.6 on `V`, with the rate `c_q > 0` (Example 4.24 (iii)), whatever the input
  obtain ⟨c, hc⟩ : ∃ c, c = min (k₀ - k₂ * yₘₐₓ * (q - 1)) (k₁ * (1 - 1 / q)) := ⟨_, rfl⟩
  obtain ⟨hc0, hs⟩ :=
    isInfinitesimallyContractingOn_biochemical hk₁ hk₂ hyₘₐₓ hq hq' hη hη_eq hc hF u
  -- in coordinates `s` is the network on `ℝ²`, for which `V` is forward invariant
  let s₀ : ContinuousSystem (Fin 2 → ℝ) ℝ Unit :=
    ⟨fun _ z v => ![-k₀ * z 0 + k₁ * z 1 - k₂ * (yₘₐₓ - z 1) * z 0 + v,
      -k₁ * z 1 + k₂ * (yₘₐₓ - z 1) * z 0], fun _ _ _ => ()⟩
  have hinv : s.IsForwardInvariant u
      (WithVectorNorm.of (weightedL1 hη) '' univ.pi ![Ici 0, Icc 0 yₘₐₓ]) :=
    (ContinuousSystem.isForwardInvariant_iff_vectorNorm (s₀ := s₀) hF).2
      (isForwardInvariant_biochemical hk₀.le hk₁.le hk₂.le hyₘₐₓ.le hu fun _ _ => rfl)
  -- and from which its solutions are forward complete
  have hcomplete (t₀ : ℝ) : s.IsForwardCompleteOn u t₀
      (WithVectorNorm.of (weightedL1 hη) '' univ.pi ![Ici 0, Icc 0 yₘₐₓ]) :=
    (ContinuousSystem.isForwardCompleteOn_iff_vectorNorm (s₀ := s₀) hF).2
      (isForwardCompleteOn_biochemical hk₀.le hk₁.le hk₂.le hyₘₐₓ.le hu hu_cont
        (fun _ _ => rfl) t₀)
  -- `V` is closed and nonempty, and the field is `T`-periodic
  have hclosed : IsClosed (WithVectorNorm.of (weightedL1 hη) '' univ.pi ![Ici 0, Icc 0 yₘₐₓ]) :=
    (WithVectorNorm.continuousLinearEquiv _).toHomeomorph.isClosedMap _
      (isClosed_set_pi fun i _ => by fin_cases i <;> simp [isClosed_Ici, isClosed_Icc])
  have hne : (WithVectorNorm.of (weightedL1 hη) '' univ.pi ![Ici 0, Icc 0 yₘₐₓ]).Nonempty :=
    ⟨_, 0, fun i _ => by fin_cases i <;> simp [hyₘₐₓ.le], rfl⟩
  have hper : ∀ t ≥ 0, ∀ x ∈ (WithVectorNorm.of (weightedL1 hη) '' univ.pi ![Ici 0, Icc 0 yₘₐₓ]),
      s.vectorField u (t + T) x = s.vectorField u t x := fun t _ x _ =>
    WithVectorNorm.ext (by
      rw [ContinuousSystem.vectorField_apply, ContinuousSystem.vectorField_apply, hF, hF, hu_per])
  obtain ⟨zstar, hzstar, hzper⟩ := hs.exists_periodic_isTrajectoryOn hclosed hne hinv
    (fun t₀ _ => hcomplete t₀) hc0 hT hper
  exact ⟨fun t => zstar t, fun t _ => (zstar t).2, hzstar,
    fun t ht => congrArg Subtype.val (hzper t ht)⟩

-- ... the only one in `V`, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.29.
example {k₀ k₁ k₂ yₘₐₓ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hyₘₐₓ : 0 < yₘₐₓ)
    {q : ℝ} (hq : 1 < q) (hq' : q < 1 + k₀ / (k₂ * yₘₐₓ))
    {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) (hη_eq : η = ![1, q])
    {Y : Type*} {s : ContinuousSystem (WithVectorNorm (weightedL1 hη)) ℝ Y}
    (hF : ∀ t z v, (s.F t z v).vec =
      ![-k₀ * z.vec 0 + k₁ * z.vec 1 - k₂ * (yₘₐₓ - z.vec 1) * z.vec 0 + v,
        -k₁ * z.vec 1 + k₂ * (yₘₐₓ - z.vec 1) * z.vec 0])
    {u : ℝ → ℝ} {T : ℝ} {z w : ℝ → WithVectorNorm (weightedL1 hη)}
    (hT : 0 < T)
    (hz : s.IsTrajectoryOn u z (Ici 0))
    (hzV : ∀ t ≥ 0, z t ∈ WithVectorNorm.of (weightedL1 hη) '' univ.pi ![Ici 0, Icc 0 yₘₐₓ])
    (hz_per : ∀ t ≥ 0, z (t + T) = z t)
    (hw : s.IsTrajectoryOn u w (Ici 0))
    (hwV : ∀ t ≥ 0, w t ∈ WithVectorNorm.of (weightedL1 hη) '' univ.pi ![Ici 0, Icc 0 yₘₐₓ])
    (hw_per : ∀ t ≥ 0, w (t + T) = w t) :
    EqOn z w (Ici 0) := by
  -- Theorem 5.6 on `V`, with the rate `c_q > 0` (Example 4.24 (iii)), whatever the input
  obtain ⟨c, hc⟩ : ∃ c, c = min (k₀ - k₂ * yₘₐₓ * (q - 1)) (k₁ * (1 - 1 / q)) := ⟨_, rfl⟩
  obtain ⟨hc0, hs⟩ :=
    isInfinitesimallyContractingOn_biochemical hk₁ hk₂ hyₘₐₓ hq hq' hη hη_eq hc hF u
  -- `z` and `w` as maps into `V`, equal to them on `[0, ∞)`
  let x : ℝ → (WithVectorNorm.of (weightedL1 hη) '' univ.pi ![Ici 0, Icc 0 yₘₐₓ]) := fun t =>
    ⟨z (max t 0), hzV _ (le_max_right _ _)⟩
  let y : ℝ → (WithVectorNorm.of (weightedL1 hη) '' univ.pi ![Ici 0, Icc 0 yₘₐₓ]) := fun t =>
    ⟨w (max t 0), hwV _ (le_max_right _ _)⟩
  have hxz : EqOn (fun t => (x t : WithVectorNorm (weightedL1 hη))) z (Ici 0) := fun t ht =>
    congrArg z (max_eq_left ht)
  have hyw : EqOn (fun t => (y t : WithVectorNorm (weightedL1 hη))) w (Ici 0) := fun t ht =>
    congrArg w (max_eq_left ht)
  have h := hs.eqOn_of_periodic hc0 hT (hz.congr hxz.symm)
    (fun t ht => Subtype.ext (show z (max (t + T) 0) = z (max t 0) by
      rw [max_eq_left (by linarith), max_eq_left ht]
      exact hz_per t ht))
    (hw.congr hyw.symm)
    (fun t ht => Subtype.ext (show w (max (t + T) 0) = w (max t 0) by
      rw [max_eq_left (by linarith), max_eq_left ht]
      exact hw_per t ht))
  intro t ht
  rw [← hxz ht, ← hyw ht]
  exact congrArg Subtype.val (h ht)

-- ... approached with rate `c_q` from every initial condition in `V`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.29.
example {k₀ k₁ k₂ yₘₐₓ : ℝ} (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hyₘₐₓ : 0 < yₘₐₓ)
    {q : ℝ} (hq : 1 < q) (hq' : q < 1 + k₀ / (k₂ * yₘₐₓ))
    {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) (hη_eq : η = ![1, q])
    {c : ℝ} (hc : c = min (k₀ - k₂ * yₘₐₓ * (q - 1)) (k₁ * (1 - 1 / q)))
    {Y : Type*} {s : ContinuousSystem (WithVectorNorm (weightedL1 hη)) ℝ Y}
    (hF : ∀ t z v, (s.F t z v).vec =
      ![-k₀ * z.vec 0 + k₁ * z.vec 1 - k₂ * (yₘₐₓ - z.vec 1) * z.vec 0 + v,
        -k₁ * z.vec 1 + k₂ * (yₘₐₓ - z.vec 1) * z.vec 0])
    {u : ℝ → ℝ} {zstar : ℝ → WithVectorNorm (weightedL1 hη)}
    (hu : ∀ t, 0 ≤ u t)
    (hu_cont : Continuous u)
    (hzstar : s.IsTrajectoryOn u zstar (Ici 0))
    (hzstarV : ∀ t ≥ 0,
      zstar t ∈ WithVectorNorm.of (weightedL1 hη) '' univ.pi ![Ici 0, Icc 0 yₘₐₓ])
    {z₀ : WithVectorNorm (weightedL1 hη)}
    (hz₀ : z₀ ∈ WithVectorNorm.of (weightedL1 hη) '' univ.pi ![Ici 0, Icc 0 yₘₐₓ])
    {t : ℝ}
    (ht : 0 ≤ t) :
    ‖s.stateTransitionMap u t 0 z₀ - zstar t‖ ≤ Real.exp (-c * t) * ‖z₀ - zstar 0‖ := by
  -- the rate `c_q` on `V`, whatever the input (Example 4.24 (iii))
  have hs :=
    (isInfinitesimallyContractingOn_biochemical hk₁ hk₂ hyₘₐₓ hq hq' hη hη_eq hc hF u).2
  -- in coordinates `s` is the network on `ℝ²`, for which `V` is forward invariant
  let s₀ : ContinuousSystem (Fin 2 → ℝ) ℝ Unit :=
    ⟨fun _ z v => ![-k₀ * z 0 + k₁ * z 1 - k₂ * (yₘₐₓ - z 1) * z 0 + v,
      -k₁ * z 1 + k₂ * (yₘₐₓ - z 1) * z 0], fun _ _ _ => ()⟩
  have hinv : s.IsForwardInvariant u
      (WithVectorNorm.of (weightedL1 hη) '' univ.pi ![Ici 0, Icc 0 yₘₐₓ]) :=
    (ContinuousSystem.isForwardInvariant_iff_vectorNorm (s₀ := s₀) hF).2
      (isForwardInvariant_biochemical hk₀.le hk₁.le hk₂.le hyₘₐₓ.le hu fun _ _ => rfl)
  -- and from which its solutions are forward complete
  have hcomplete (t₀ : ℝ) : s.IsForwardCompleteOn u t₀
      (WithVectorNorm.of (weightedL1 hη) '' univ.pi ![Ici 0, Icc 0 yₘₐₓ]) :=
    (ContinuousSystem.isForwardCompleteOn_iff_vectorNorm (s₀ := s₀) hF).2
      (isForwardCompleteOn_biochemical hk₀.le hk₁.le hk₂.le hyₘₐₓ.le hu hu_cont
        (fun _ _ => rfl) t₀)
  -- `t` is in the existence interval: the trivial segment at `z₀` extends to `[0, ∞)`
  obtain ⟨y, hy, hy₀⟩ := hcomplete 0 0 (fun _ => z₀) le_rfl
    (ContinuousSystem.isTrajectoryOn_of_subsingleton (subsingleton_Icc_of_ge le_rfl)) hz₀
  have htmem : t ∈ s.existenceInterval u 0 z₀ :=
    ⟨ht, y, hy₀ ⟨le_rfl, le_rfl⟩, hy.mono Icc_subset_Ici_self⟩
  simpa using
    hs.norm_stateTransitionMap_sub_le_of_isTrajectoryOn hinv hzstar hzstarV hz₀ le_rfl htmem

-- An error `δ ≥ 0` in the binding rate `k₂` adds `G(x, y) = δ (yₘₐₓ - y) x (-1, 1)`, whose weighted
-- column sums are `δ (q - 1)(yₘₐₓ - y)` and `-δ x (1 - 1/q)`, so that
-- `b_G = osL_{1,[(1, q)]}(G) = δ (q - 1) yₘₐₓ` on `V`, for every regular pairing, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.29.
example {yₘₐₓ δ : ℝ} (hyₘₐₓ : 0 < yₘₐₓ) (hδ : 0 ≤ δ)
    {q : ℝ} (hq : 1 ≤ q)
    {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) (hη_eq : η = ![1, q])
    (p : RegularPairing (WithVectorNorm (weightedL1 hη))) :
    p.oneSidedLipschitzVec (univ.pi ![Ici 0, Icc 0 yₘₐₓ])
        (fun z => ![-(δ * (yₘₐₓ - z 1) * z 0), δ * (yₘₐₓ - z 1) * z 0]) =
      ((δ * (q - 1) * yₘₐₓ : ℝ) : EReal) := by
  subst hη_eq
  set V : Set (Fin 2 → ℝ) := univ.pi ![Ici 0, Icc 0 yₘₐₓ]
  set J : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun z =>
    !![-(δ * (yₘₐₓ - z 1)), δ * z 0; δ * (yₘₐₓ - z 1), -(δ * z 0)]
  -- `G` is the biochemical field with `k₀ = k₁ = 0` and `k₂ = δ`, of continuous Jacobian `J`, and
  -- `V` is convex with nonempty interior
  have hJ (z : Fin 2 → ℝ) (_ : z ∈ V) :
      HasJacobianAt (fun z => ![-(δ * (yₘₐₓ - z 1) * z 0), δ * (yₘₐₓ - z 1) * z 0]) (J z) z := by
    convert hasJacobianAt_biochemical 0 0 δ yₘₐₓ 0 z using 1
    · funext z
      ext i
      fin_cases i <;> simp
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [J]
  have hVc : Convex ℝ V := convex_pi fun i _ => by
    fin_cases i
    exacts [convex_Ici 0, convex_Icc 0 yₘₐₓ]
  have hVi : (interior V).Nonempty := ⟨![1, yₘₐₓ / 2], by
    rw [interior_pi_set finite_univ]
    intro i _
    fin_cases i
    · simp
    · change yₘₐₓ / 2 ∈ interior (Icc 0 yₘₐₓ)
      rw [interior_Icc]
      exact ⟨half_pos hyₘₐₓ, half_lt_self hyₘₐₓ⟩⟩
  rw [p.oneSidedLipschitzVec_eq_iSup_logNorm hVc hVi hJ (by fun_prop)]
  -- the weighted column sums of `J(x, y)` are `δ (q - 1)(yₘₐₓ - y)` and `-δ x (1 - 1/q)`
  have hcol (z : Fin 2 → ℝ) (hz : z ∈ V) : (weightedL1 hη).logNorm (J z) =
      max ((q - 1) * (δ * (yₘₐₓ - z 1))) (-(1 - 1 / q) * (δ * z 0)) := by
    have hx : 0 ≤ z 0 := hz 0 (mem_univ _)
    have hy : z 1 ≤ yₘₐₓ := (hz 1 (mem_univ _)).2
    rw [logNorm_l1_diagonal hη]
    simp [Fin.univ_succ, J, abs_of_nonneg (mul_nonneg hδ (sub_nonneg.2 hy)),
      abs_of_nonneg (mul_nonneg hδ hx)]
    field_simp
    ring_nf
  have hq' : 0 ≤ 1 - 1 / q := sub_nonneg.2 ((div_le_one (zero_lt_one.trans_le hq)).2 hq)
  have h0V : (0 : Fin 2 → ℝ) ∈ V := by
    intro i _
    fin_cases i <;> simp [hyₘₐₓ.le]
  -- the column sums are at most `δ (q - 1) yₘₐₓ` and `0` on `V`, and the first one is
  -- `δ (q - 1) yₘₐₓ` at `0`
  refine le_antisymm (iSup₂_le fun z hz => ?_) (le_iSup₂_of_le 0 h0V ?_)
  · have hx : 0 ≤ z 0 := hz 0 (mem_univ _)
    have hy : 0 ≤ z 1 := (hz 1 (mem_univ _)).1
    rw [hcol z hz, EReal.coe_le_coe_iff]
    exact max_le (by nlinarith [mul_nonneg (sub_nonneg.2 hq) (mul_nonneg hδ hy)])
      (by nlinarith [mul_nonneg hq' (mul_nonneg hδ hx),
        mul_nonneg (mul_nonneg hδ (sub_nonneg.2 hq)) hyₘₐₓ.le])
  · rw [hcol 0 h0V, EReal.coe_le_coe_iff]
    exact le_max_of_le_left (le_of_eq (by simp only [Pi.zero_apply]; ring))

-- ... and, by the subadditivity of the one-sided Lipschitz constant (Theorem 5.10 (i)), the rate
-- is at least `c_q - δ (q - 1) yₘₐₓ > 0` for `δ < c_q / ((q - 1) yₘₐₓ)`; ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.29.
example {k₀ k₁ k₂ yₘₐₓ δ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hyₘₐₓ : 0 < yₘₐₓ)
    {q : ℝ} (hq : 1 < q) (hq' : q < 1 + k₀ / (k₂ * yₘₐₓ))
    {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) (hη_eq : η = ![1, q])
    {c : ℝ} (hc : c = min (k₀ - k₂ * yₘₐₓ * (q - 1)) (k₁ * (1 - 1 / q)))
    (hδ₀ : 0 ≤ δ) (hδ : δ < c / ((q - 1) * yₘₐₓ))
    {Y : Type*} {s : ContinuousSystem (WithVectorNorm (weightedL1 hη)) ℝ Y}
    (hF : ∀ t z v, (s.F t z v).vec =
      ![-k₀ * z.vec 0 + k₁ * z.vec 1 - (k₂ + δ) * (yₘₐₓ - z.vec 1) * z.vec 0 + v,
        -k₁ * z.vec 1 + (k₂ + δ) * (yₘₐₓ - z.vec 1) * z.vec 0])
    (u : ℝ → ℝ) :
    0 < c - δ * (q - 1) * yₘₐₓ ∧
      s.IsInfinitesimallyContractingOn u
        (WithVectorNorm.of (weightedL1 hη) '' univ.pi ![Ici 0, Icc 0 yₘₐₓ])
        (c - δ * (q - 1) * yₘₐₓ) := by
  -- the new rate is positive: `δ (q - 1) yₘₐₓ < c_q`
  refine ⟨by
    have := (lt_div_iff₀ (mul_pos (sub_pos.2 hq) hyₘₐₓ)).1 hδ
    linarith, ?_⟩
  -- Theorem 5.10 (i): the network with `k₂` is the nominal system, of rate `c_q` on `V`
  -- (equation (4.63)), and the error adds `G`, with `b_G = δ (q - 1) yₘₐₓ` on `V`
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ContinuousSystem (WithVectorNorm (weightedL1 hη)) ℝ Y,
      ∀ t z v, (s₀.F t z v).vec =
        ![-k₀ * z.vec 0 + k₁ * z.vec 1 - k₂ * (yₘₐₓ - z.vec 1) * z.vec 0 + v,
          -k₁ * z.vec 1 + k₂ * (yₘₐₓ - z.vec 1) * z.vec 0] :=
    ⟨⟨fun _ z v => WithVectorNorm.of _
      ![-k₀ * z.vec 0 + k₁ * z.vec 1 - k₂ * (yₘₐₓ - z.vec 1) * z.vec 0 + v,
        -k₁ * z.vec 1 + k₂ * (yₘₐₓ - z.vec 1) * z.vec 0], s.h⟩, fun _ _ _ => rfl⟩
  -- the rate `c_q` on `V`, whatever the input (Example 4.24 (iii))
  have hs :=
    (isInfinitesimallyContractingOn_biochemical hk₁ hk₂ hyₘₐₓ hq hq' hη hη_eq hc hs₀ u).2
  have hG : osL (fun z : WithVectorNorm (weightedL1 hη) => WithVectorNorm.of _
        ![-(δ * (yₘₐₓ - z.vec 1) * z.vec 0), δ * (yₘₐₓ - z.vec 1) * z.vec 0])
        on (WithVectorNorm.of (weightedL1 hη) '' univ.pi ![Ici 0, Icc 0 yₘₐₓ]) ≤
        ((δ * (q - 1) * yₘₐₓ : ℝ) : EReal) := by
    change (RegularPairing.ofNorm _).oneSidedLipschitzVec (univ.pi ![Ici 0, Icc 0 yₘₐₓ])
      (fun z => ![-(δ * (yₘₐₓ - z 1) * z 0), δ * (yₘₐₓ - z 1) * z 0]) ≤ _
    subst hη_eq
    set V : Set (Fin 2 → ℝ) := univ.pi ![Ici 0, Icc 0 yₘₐₓ]
    set J : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun z =>
      !![-(δ * (yₘₐₓ - z 1)), δ * z 0; δ * (yₘₐₓ - z 1), -(δ * z 0)]
    -- `G` is the biochemical field with `k₀ = k₁ = 0` and `k₂ = δ`, of continuous Jacobian `J`, and
    -- `V` is convex with nonempty interior
    have hJ (z : Fin 2 → ℝ) (_ : z ∈ V) :
        HasJacobianAt (fun z => ![-(δ * (yₘₐₓ - z 1) * z 0), δ * (yₘₐₓ - z 1) * z 0]) (J z) z := by
      convert hasJacobianAt_biochemical 0 0 δ yₘₐₓ 0 z using 1
      · funext z
        ext i
        fin_cases i <;> simp
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [J]
    have hVc : Convex ℝ V := convex_pi fun i _ => by
      fin_cases i
      exacts [convex_Ici 0, convex_Icc 0 yₘₐₓ]
    have hVi : (interior V).Nonempty := ⟨![1, yₘₐₓ / 2], by
      rw [interior_pi_set finite_univ]
      intro i _
      fin_cases i
      · simp
      · change yₘₐₓ / 2 ∈ interior (Icc 0 yₘₐₓ)
        rw [interior_Icc]
        exact ⟨half_pos hyₘₐₓ, half_lt_self hyₘₐₓ⟩⟩
    rw [(RegularPairing.ofNorm _).oneSidedLipschitzVec_eq_iSup_logNorm hVc hVi hJ (by fun_prop)]
    -- the weighted column sums of `J(x, y)` are `δ (q - 1)(yₘₐₓ - y)` and `-δ x (1 - 1/q)`
    have hcol (z : Fin 2 → ℝ) (hz : z ∈ V) : (weightedL1 hη).logNorm (J z) =
        max ((q - 1) * (δ * (yₘₐₓ - z 1))) (-(1 - 1 / q) * (δ * z 0)) := by
      have hx : 0 ≤ z 0 := hz 0 (mem_univ _)
      have hy : z 1 ≤ yₘₐₓ := (hz 1 (mem_univ _)).2
      rw [logNorm_l1_diagonal hη]
      simp [Fin.univ_succ, J, abs_of_nonneg (mul_nonneg hδ₀ (sub_nonneg.2 hy)),
        abs_of_nonneg (mul_nonneg hδ₀ hx)]
      field_simp
      ring_nf
    have hq₁ : 0 ≤ 1 - 1 / q := sub_nonneg.2 ((div_le_one (zero_lt_one.trans hq)).2 hq.le)
    -- the column sums are at most `δ (q - 1) yₘₐₓ` and `0` on `V`
    exact iSup₂_le fun z hz => by
      have hx : 0 ≤ z 0 := hz 0 (mem_univ _)
      have hy : 0 ≤ z 1 := (hz 1 (mem_univ _)).1
      rw [hcol z hz, EReal.coe_le_coe_iff]
      exact max_le (by nlinarith [mul_nonneg (sub_nonneg.2 hq.le) (mul_nonneg hδ₀ hy)])
        (by nlinarith [mul_nonneg hq₁ (mul_nonneg hδ₀ hx),
          mul_nonneg (mul_nonneg hδ₀ (sub_nonneg.2 hq.le)) hyₘₐₓ.le])
  exact hs.of_perturbation (s' := s) (u := u)
    (G := fun _ z => WithVectorNorm.of _
      ![-(δ * (yₘₐₓ - z.vec 1) * z.vec 0), δ * (yₘₐₓ - z.vec 1) * z.vec 0])
    (fun t z => WithVectorNorm.ext (by
      rw [WithVectorNorm.vec_add, ContinuousSystem.vectorField_apply,
        ContinuousSystem.vectorField_apply, hF, hs₀]
      ext i
      fin_cases i <;> simp <;> ring)) fun _ => hG

-- ... this is the exact new rate when the degradation term is the smaller of the two terms in
-- `c_q`, ...
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.29.
example {k₀ k₁ k₂ yₘₐₓ δ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hyₘₐₓ : 0 < yₘₐₓ) (hδ : 0 ≤ δ)
    {q : ℝ} (hq : 1 ≤ q)
    {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) (hη_eq : η = ![1, q])
    {c : ℝ} (hc : c = min (k₀ - k₂ * yₘₐₓ * (q - 1)) (k₁ * (1 - 1 / q)))
    (hdeg : k₀ - k₂ * yₘₐₓ * (q - 1) ≤ k₁ * (1 - 1 / q))
    (p : RegularPairing (WithVectorNorm (weightedL1 hη))) :
    p.oneSidedLipschitzVec (univ.pi ![Ici 0, Icc 0 yₘₐₓ])
        (fun z => ![-k₀ * z 0 + k₁ * z 1 - (k₂ + δ) * (yₘₐₓ - z 1) * z 0,
          -k₁ * z 1 + (k₂ + δ) * (yₘₐₓ - z 1) * z 0]) =
      ((-(c - δ * (q - 1) * yₘₐₓ) : ℝ) : EReal) := by
  -- equation (4.63) with `k₂ + δ` in place of `k₂`
  have h := RegularPairing.oneSidedLipschitzVec_weightedL1_biochemical (k₀ := k₀) hk₁
    (add_pos_of_pos_of_nonneg hk₂ hδ) hyₘₐₓ hq hη hη_eq p 0
  simp only [add_zero] at h
  rw [h]
  congr 1
  rw [hc, min_eq_left hdeg, max_eq_left (by
    nlinarith [mul_nonneg (mul_nonneg hδ hyₘₐₓ.le) (sub_nonneg.2 hq)])]
  ring

-- ... while the rate stays `c_q` when the binding term remains the smaller one after the
-- perturbation, `δ (q - 1) yₘₐₓ ≤ k₀ - k₂ yₘₐₓ (q - 1) - k₁ (1 - 1/q)`: the bound is attained in
-- one regime and conservative in the other.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 5.29.
example {k₀ k₁ k₂ yₘₐₓ δ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hyₘₐₓ : 0 < yₘₐₓ) (hδ : 0 ≤ δ)
    {q : ℝ} (hq : 1 ≤ q)
    {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) (hη_eq : η = ![1, q])
    {c : ℝ} (hc : c = min (k₀ - k₂ * yₘₐₓ * (q - 1)) (k₁ * (1 - 1 / q)))
    (hbind : δ * (q - 1) * yₘₐₓ ≤ k₀ - k₂ * yₘₐₓ * (q - 1) - k₁ * (1 - 1 / q))
    (p : RegularPairing (WithVectorNorm (weightedL1 hη))) :
    p.oneSidedLipschitzVec (univ.pi ![Ici 0, Icc 0 yₘₐₓ])
        (fun z => ![-k₀ * z 0 + k₁ * z 1 - (k₂ + δ) * (yₘₐₓ - z 1) * z 0,
          -k₁ * z 1 + (k₂ + δ) * (yₘₐₓ - z 1) * z 0]) =
      ((-c : ℝ) : EReal) := by
  -- equation (4.63) with `k₂ + δ` in place of `k₂`
  have h := RegularPairing.oneSidedLipschitzVec_weightedL1_biochemical (k₀ := k₀) hk₁
    (add_pos_of_pos_of_nonneg hk₂ hδ) hyₘₐₓ hq hη hη_eq p 0
  simp only [add_zero] at h
  rw [h]
  congr 1
  rw [hc, min_eq_right (by nlinarith [mul_nonneg (mul_nonneg hδ (sub_nonneg.2 hq)) hyₘₐₓ.le]),
    max_eq_right (by linarith)]
  ring

end BiochemicalFamily
