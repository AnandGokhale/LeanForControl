/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import LeanForControl.Stability.Continuous.LyapunovFunctions
public import LeanForControl.ODEs.PicardLindelof
public import LeanForControl.Analysis.Continuity
public import Mathlib.Analysis.Calculus.MeanValue
public import LeanForControl.Comparison.Massera
public import LeanForControl.Comparison.ClassKL
public import LeanForControl.Analysis.FrechetDerivative
public import LeanForControl.Analysis.Norm
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Architect

/-!
# `Stability.Continuous.Converse` — converse Lyapunov theorems

Exponential stability has a quadratic Lyapunov function: from the exponential estimate of the
trajectories, `V(t, x) = ∫_t^{t+δ} ‖φ(τ; t, x) - x_eq‖² dτ` is sandwiched between multiples of
`‖x - x_eq‖²`, decreases along trajectories at a quadratic rate, and has gradient of size
`O(‖x - x_eq‖)`.  The gradient bound is what makes `V` robust: it is how a perturbation of the
vector field, such as an input, enters `V̇`.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), converse Lyapunov theorems for exponential and
uniform asymptotic stability.

## Main results

* `exists_quadraticLyapunov_of_exponentialEstimate` — Khalil's converse theorem for exponential
  stability, on a ball: an exponential Lyapunov function with exponent `2`
  (`IsExponentialLyapunovFunction`) and a gradient bound.
* `exists_quadraticLyapunov_of_globallyExponentiallyStable` — its global case: an exponential
  Lyapunov function with exponent `2` (`IsExponentialLyapunovFunction`) and a gradient bound.
* `exists_lyapunov_of_KLBounded` — Khalil's converse theorem for uniform asymptotic stability: a
  class `KL` estimate gives a strict uniform Lyapunov function with a class `K` gradient bound,
  `V(t, x) = ∫_0^∞ G(‖φ(t + σ; t, x) - x_eq‖²) dσ` with `G` from Massera's lemma.

## Differences from Khalil

* The equilibrium is a general `x_eq`; Khalil places it at the origin.
* A `ContinuousSystem` is defined for all times, and the hypotheses (equilibrium, `C¹`,
  Lipschitz) are asked for every `t ∈ ℝ` rather than `t ≥ 0`: differentiability of `V` at
  `t = 0` involves solutions from slightly negative initial times.
* Khalil's bounded Jacobian is replaced by the Lipschitz bound it is used for; for `C¹` `f` the
  two are equivalent.
* The local theorem cuts the field off outside a ball (a smooth bump `χ`, `f̃ = χ f`) and runs
  the global construction for `f̃`; solutions from `D₀` never see the cut.
* The constants are cruder than Khalil's: `c₁ = δe^{-2Lδ}`, `c₂ = δk²`, `c₄ = 2kδe^{Lδ}`.
* The exponential estimate is assumed, as everywhere in this library, on trajectory segments
  starting in `D₀`.
* Khalil's rate `λ` is written `γ`, as in `LocallyExponentiallyStable`.
* Trajectories are Carathéodory solutions (`IsTrajectoryOn`); for the `C¹` fields here they are
  classical, which the computation of `V̇` uses.  `V` is shown differentiable and locally
  Lipschitz in `(t, x)`, as the Lyapunov structures require, not continuously differentiable.
* Khalil's last clause, that `V` can be taken independent of `t` for a time-invariant system, is
  not stated yet.
-/

@[expose] public section

open Set Metric Filter
open scoped Interval NNReal

/-! ## Sensitivity of solutions to the initial state

For `ż = g(z)` with `g` of class `C¹`, the solution at time `s` is differentiable in its initial
state, with derivative the solution `Φ(s)` of the variational equation `Φ̇ = Dg(γ(s)) Φ`,
`Φ(0) = I`, along the base solution `γ` (Khalil, *Nonlinear Systems* (3rd ed.), sensitivity
equations).
Below it is applied to the time-augmented system `ż = (1, f(z))`, which gives differentiability
in the initial time and state together.

All estimates are confined to the unit tube around `γ` on `[0, T]`, a compact set on which `Dg` is
bounded and uniformly continuous; a solution starting close enough to `γ` cannot leave it, by
Gronwall's inequality at the first time it would. -/

section Sensitivity

open Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Local Lipschitz bound in the initial state.**  Near a solution `γ` of `ż = g(z)` on `[0, T]`,
with `g` of class `C¹`, two solutions separate at most exponentially:
`dist (β s) (β' s) ≤ dist (β 0) (β' 0) e^{K s}` whenever both start within `ρ` of `γ(0)`. -/
private theorem IsIntegralCurveOn.exists_dist_le_of_contDiff {g : E → E} (hg : ContDiff ℝ 1 g)
    {γ : ℝ → E} {T : ℝ} (hγ : IsIntegralCurveOn γ (fun _ => g) (Icc 0 T)) :
    ∃ K : ℝ≥0, ∃ ρ > 0, ∀ β β' : ℝ → E, IsIntegralCurveOn β (fun _ => g) (Icc 0 T) →
      IsIntegralCurveOn β' (fun _ => g) (Icc 0 T) → dist (β 0) (γ 0) < ρ →
        dist (β' 0) (γ 0) < ρ →
          ∀ s ∈ Icc 0 T, dist (β s) (β' s) ≤ dist (β 0) (β' 0) * Real.exp (K * s) := by
  -- Step 1. `g` is `K`-Lipschitz on the unit balls around the base solution.
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hγ.continuousOn).cthickening
    (r := 1) |>.exists_bound_of_continuousOn (hg.continuous_fderiv one_ne_zero).continuousOn
  set K : ℝ≥0 := M.toNNReal
  have hlip : ∀ t ∈ Icc 0 T, LipschitzOnWith K g (closedBall (γ t) 1) := fun t ht =>
    (convex_closedBall _ _).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun u _ => hg.differentiable one_ne_zero u) fun u hu => by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (hM u (closedBall_subset_cthickening (mem_image_of_mem γ ht) 1 hu)).trans
          (Real.le_coe_toNNReal M)
  -- Step 2. Gronwall's inequality for two solutions that stay in those balls up to time `τ`.
  have h_gronwall : ∀ τ ∈ Icc 0 T, ∀ β β' : ℝ → E,
      IsIntegralCurveOn β (fun _ => g) (Icc 0 T) → IsIntegralCurveOn β' (fun _ => g) (Icc 0 T) →
      (∀ u ∈ Ico 0 τ, β u ∈ closedBall (γ u) 1) → (∀ u ∈ Ico 0 τ, β' u ∈ closedBall (γ u) 1) →
        ∀ s ∈ Icc 0 τ, dist (β s) (β' s) ≤ dist (β 0) (β' 0) * Real.exp (K * s) := by
    intro τ hτ β β' hβ hβ' hβ_in hβ'_in s hs
    have hβτ := hβ.mono (Icc_subset_Icc_right hτ.2)
    have hβ'τ := hβ'.mono (Icc_subset_Icc_right hτ.2)
    simpa using dist_le_of_trajectories_ODE_of_mem (v := fun _ => g)
      (s := fun u => closedBall (γ u) 1) (fun u hu => hlip u ⟨hu.1, hu.2.le.trans hτ.2⟩)
      hβτ.continuousOn (hasDerivWithinAt_Ici_of_isIntegralCurveOn hβτ) hβ_in
      hβ'τ.continuousOn (hasDerivWithinAt_Ici_of_isIntegralCurveOn hβ'τ) hβ'_in le_rfl s hs
  -- Step 3. Trapping: a solution starting within `ρ` of `γ(0)` stays within `1` of `γ`.
  set ρ := (Real.exp (K * T))⁻¹ / 2
  have hρ : 0 < ρ := by positivity
  have h_trap : ∀ β : ℝ → E, IsIntegralCurveOn β (fun _ => g) (Icc 0 T) → dist (β 0) (γ 0) < ρ →
      ∀ s ∈ Icc 0 T, dist (β s) (γ s) < 1 := by
    intro β hβ hβ0 s hs
    have hρ_half : ρ * Real.exp (K * T) = 1 / 2 := by
      have h_ne : Real.exp (K * T) ≠ 0 := (Real.exp_pos _).ne'
      simp only [ρ]
      field_simp
    by_contra h_out
    obtain ⟨τ, hτ, hτ_eq, h_before⟩ := exists_first_sphere_hit (x_eq := (0 : E))
      (φ := fun u => β u - γ u) (hβ.continuousOn.sub hγ.continuousOn)
      (by
        rw [sub_zero, ← dist_eq_norm]
        calc dist (β 0) (γ 0) < ρ := hβ0
          _ ≤ ρ * Real.exp (K * T) := le_mul_of_one_le_right hρ.le
              (Real.one_le_exp (mul_nonneg K.coe_nonneg (hs.1.trans hs.2)))
          _ < 1 := by rw [hρ_half]; norm_num)
      hs (by rw [sub_zero, ← dist_eq_norm]; exact not_lt.mp h_out)
    have h_dist := h_gronwall τ hτ β γ hβ hγ
      (fun u hu => by
        rw [mem_closedBall, dist_eq_norm]
        simpa using h_before u (Ico_subset_Icc_self hu))
      (fun u _ => mem_closedBall_self zero_le_one) τ ⟨hτ.1, le_rfl⟩
    have h_one : dist (β τ) (γ τ) = 1 := by simpa [dist_eq_norm] using hτ_eq
    have h_half : dist (β 0) (γ 0) * Real.exp (K * τ) < 1 :=
      calc dist (β 0) (γ 0) * Real.exp (K * τ)
          < ρ * Real.exp (K * τ) := mul_lt_mul_of_pos_right hβ0 (Real.exp_pos _)
        _ ≤ ρ * Real.exp (K * T) := by
            gcongr
            exact hτ.2
        _ = 1 / 2 := hρ_half
        _ < 1 := by norm_num
    linarith
  -- Step 4. Two solutions starting within `ρ` both stay in the tube, so Step 2 applies on `[0, T]`.
  refine ⟨K, ρ, hρ, fun β β' hβ hβ' hβ0 hβ'0 s hs => ?_⟩
  exact h_gronwall T ⟨hs.1.trans hs.2, le_rfl⟩ β β' hβ hβ'
    (fun u hu => mem_closedBall.mpr (h_trap β hβ hβ0 u (Ico_subset_Icc_self hu)).le)
    (fun u hu => mem_closedBall.mpr (h_trap β' hβ' hβ'0 u (Ico_subset_Icc_self hu)).le) s hs

/-- **The variational equation has a solution.**  Along a solution `γ` of `ż = g(z)` on `[0, T]`,
the linear equation `Φ̇ = Dg(γ(s)) Φ` for an operator `Φ(s) : E →L[ℝ] E` has a solution with
`Φ(0) = I`. -/
private theorem IsIntegralCurveOn.exists_variational {g : E → E} (hg : ContDiff ℝ 1 g) {γ : ℝ → E}
    {T : ℝ} (hT : 0 ≤ T) (hγ : IsIntegralCurveOn γ (fun _ => g) (Icc 0 T)) :
    ∃ Φ : ℝ → E →L[ℝ] E, Φ 0 = ContinuousLinearMap.id ℝ E ∧
      IsIntegralCurveOn Φ (fun s X => (fderiv ℝ g (γ s)).comp X) (Icc 0 T) := by
  -- The coefficient `Dg(γ(s))`, frozen outside `[0, T]`: continuous and bounded on `ℝ`.
  set A : ℝ → E →L[ℝ] E := fun s => fderiv ℝ g (γ (projIcc 0 T hT s))
  have hA : Continuous A := (hg.continuous_fderiv one_ne_zero).comp
    (hγ.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s => (projIcc 0 T hT s).2)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hA.continuousOn
  have h_lip : ∀ s, LipschitzWith M.toNNReal (fun X : E →L[ℝ] E => (A s).comp X) := fun s =>
    LipschitzWith.of_dist_le_mul fun X Y => by
      rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub]
      calc ‖(A s).comp (X - Y)‖
          ≤ ‖A s‖ * ‖X - Y‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ M.toNNReal * ‖X - Y‖ := by
            gcongr
            -- `‖A s‖ = ‖A(π s)‖ ≤ M`, `π` the projection onto `[0, T]`
            exact ((show A (projIcc 0 T hT s) = A s by simp only [A, projIcc_val]) ▸
              hM (projIcc 0 T hT s) (projIcc 0 T hT s).2).trans (Real.le_coe_toNNReal M)
  obtain ⟨Φ, hΦ0, hΦ⟩ := exists_isIntegralCurveOn_Icc
    (show Continuous (Function.uncurry fun s (X : E →L[ℝ] E) => (A s).comp X) from
      (hA.comp continuous_fst).clm_comp continuous_snd) h_lip 0 T (ContinuousLinearMap.id ℝ E)
  refine ⟨Φ, hΦ0, fun s hs => ?_⟩
  change HasDerivWithinAt Φ ((fderiv ℝ g (γ s)).comp (Φ s)) (Icc 0 T) s
  rw [(show fderiv ℝ g (γ s) = A s by simp only [A, projIcc_of_mem hT hs])]
  exact hΦ s hs

/-- **The linearization predicts the displacement.**  With `Φ` the variational solution along `γ`,
every solution `β` starting close enough to `γ(0)` satisfies
`‖β(s) - γ(s) - Φ(s)(β(0) - γ(0))‖ ≤ ε ‖β(0) - γ(0)‖` for all `s ∈ [0, T]`. -/
private theorem IsIntegralCurveOn.exists_norm_sub_sub_variational_le {g : E → E}
    (hg : ContDiff ℝ 1 g) {γ : ℝ → E} {T : ℝ} (hγ : IsIntegralCurveOn γ (fun _ => g) (Icc 0 T))
    {Φ : ℝ → E →L[ℝ] E} (hΦ0 : Φ 0 = ContinuousLinearMap.id ℝ E)
    (hΦ : IsIntegralCurveOn Φ (fun s X => (fderiv ℝ g (γ s)).comp X) (Icc 0 T))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ β : ℝ → E, IsIntegralCurveOn β (fun _ => g) (Icc 0 T) → ‖β 0 - γ 0‖ < ρ →
      ∀ s ∈ Icc 0 T, ‖β s - γ s - Φ s (β 0 - γ 0)‖ ≤ ε * ‖β 0 - γ 0‖ := by
  -- Step 1. Constants: the separation rate `K`, a bound `K'` on `Dg` along `γ`, and the
  -- Gronwall factor `G`.
  obtain ⟨K, ρ₀, hρ₀, h_sep⟩ := hγ.exists_dist_le_of_contDiff hg
  have hγC : IsCompact (γ '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hγ.continuousOn
  obtain ⟨K', hK'⟩ := hγC.exists_bound_of_continuousOn
    (hg.continuous_fderiv one_ne_zero).continuousOn
  set K'' := max K' 0
  set G := max (gronwallBound 0 K'' 1 T) 0
  set E₀ := Real.exp (K * T)
  have hE₀ : 0 < E₀ := Real.exp_pos _
  -- Step 2. The Taylor tolerance `η`, with `η E₀ G < ε`, and its radius `r`.
  set η := ε / (E₀ * G + 1)
  obtain ⟨r, hr, h_taylor⟩ :=
    hg.exists_uniform_linearization_error_bound hγC (show 0 < η from div_pos hε (by positivity))
  refine ⟨min ρ₀ (r / E₀), lt_min hρ₀ (div_pos hr hE₀), fun β hβ hβ0 s hs => ?_⟩
  have hT : 0 ≤ T := hs.1.trans hs.2
  set h := β 0 - γ 0
  -- Step 3. `β` stays within `‖h‖ E₀ < r` of `γ`.
  have h_near : ∀ u ∈ Icc 0 T, ‖β u - γ u‖ ≤ ‖h‖ * E₀ := fun u hu => by
    have h_d := h_sep β γ hβ hγ (by rw [dist_eq_norm]; exact hβ0.trans_le (min_le_left _ _))
      (by simpa using hρ₀) u hu
    rw [dist_eq_norm, dist_eq_norm] at h_d
    calc ‖β u - γ u‖ ≤ ‖h‖ * Real.exp (K * u) := h_d
      _ ≤ ‖h‖ * E₀ := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 K.coe_nonneg)) (norm_nonneg _)
  -- Step 4. The error `e = β - γ - Φ h` and its right derivative.
  set e : ℝ → E := fun u => β u - γ u - Φ u h
  have he' : ∀ u ∈ Ico 0 T, HasDerivWithinAt e
      (g (β u) - g (γ u) - fderiv ℝ g (γ u) (Φ u h)) (Ici u) u := by
    intro u hu
    have hN : Icc 0 T ∈ 𝓝[≥] u := Icc_mem_nhdsGE_of_mem hu
    have hu' : u ∈ Icc 0 T := Ico_subset_Icc_self hu
    simpa [e, Pi.sub_def] using (((hβ u hu').mono_of_mem_nhdsWithin hN).sub
      ((hγ u hu').mono_of_mem_nhdsWithin hN)).sub
        (((hΦ u hu').mono_of_mem_nhdsWithin hN).clm_apply (hasDerivWithinAt_const u _ h))
  -- Step 5. That derivative is `Dg(γ) e` plus a Taylor remainder.
  have h_bound : ∀ u ∈ Ico 0 T, ‖g (β u) - g (γ u) - fderiv ℝ g (γ u) (Φ u h)‖ ≤
      K'' * ‖e u‖ + η * (‖h‖ * E₀) := by
    intro u hu
    have hu' : u ∈ Icc 0 T := Ico_subset_Icc_self hu
    have hγu : γ u ∈ γ '' Icc 0 T := mem_image_of_mem γ hu'
    calc ‖g (β u) - g (γ u) - fderiv ℝ g (γ u) (Φ u h)‖
        = ‖fderiv ℝ g (γ u) (e u) +
            (g (β u) - g (γ u) - fderiv ℝ g (γ u) (β u - γ u))‖ := by
          congr 1
          simp only [e, map_sub]
          abel
      _ ≤ ‖fderiv ℝ g (γ u) (e u)‖ +
            ‖g (β u) - g (γ u) - fderiv ℝ g (γ u) (β u - γ u)‖ := norm_add_le _ _
      _ ≤ K'' * ‖e u‖ + η * ‖β u - γ u‖ := by
          gcongr
          · exact (ContinuousLinearMap.le_opNorm _ _).trans
              (by gcongr; exact (hK' _ hγu).trans (le_max_left _ _))
          · exact h_taylor (γ u) hγu (β u)
              ((h_near u hu').trans_lt ((lt_div_iff₀ hE₀).mp (hβ0.trans_le (min_le_right _ _))))
      _ ≤ K'' * ‖e u‖ + η * (‖h‖ * E₀) := by
          gcongr
          exact h_near u hu'
  -- Step 6. Gronwall's inequality, from `e(0) = 0`.
  calc ‖β s - γ s - Φ s h‖
      = ‖e s‖ := rfl
    _ ≤ gronwallBound 0 K'' (η * (‖h‖ * E₀)) (s - 0) :=
        norm_le_gronwallBound_of_norm_deriv_right_le
          ((hβ.continuousOn.sub hγ.continuousOn).sub (hΦ.continuousOn.clm_apply continuousOn_const))
          he' (by simp [h, hΦ0]) h_bound s hs
    _ = η * (‖h‖ * E₀) * gronwallBound 0 K'' 1 s := by
        -- from a zero initial value, the Gronwall bound is linear in the forcing term
        rw [sub_zero]; unfold gronwallBound; split_ifs <;> ring
    _ ≤ η * (‖h‖ * E₀) * G := by
        gcongr
        exact (gronwallBound_mono le_rfl zero_le_one (le_max_right _ _) hs.2).trans
          (le_max_left _ _)
    _ = ε * ‖h‖ * (E₀ * G / (E₀ * G + 1)) := by
        simp only [η]
        field_simp
    _ ≤ ε * ‖h‖ * 1 := by
        gcongr
        exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right zero_le_one)
    _ = ε * ‖h‖ := mul_one _

/-- **Differentiability in the initial state.**  Let `Ψ z` be a solution of `ż = g(z)` on
`[0, T]` starting at `z`, for every `z`.  Then for `s ∈ [0, T]`, `z ↦ Ψ z s` is differentiable at
`z₀`, with derivative the variational solution `Φ(s)` along `Ψ z₀`. -/
private theorem hasFDerivAt_of_isIntegralCurveOn {g : E → E} (hg : ContDiff ℝ 1 g) {T : ℝ}
    {Ψ : E → ℝ → E} (hΨ : ∀ z, IsIntegralCurveOn (Ψ z) (fun _ => g) (Icc 0 T))
    (hΨ0 : ∀ z, Ψ z 0 = z) {z₀ : E} {Φ : ℝ → E →L[ℝ] E}
    (hΦ0 : Φ 0 = ContinuousLinearMap.id ℝ E)
    (hΦ : IsIntegralCurveOn Φ (fun s X => (fderiv ℝ g (Ψ z₀ s)).comp X) (Icc 0 T))
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    HasFDerivAt (fun z => Ψ z s) (Φ s) z₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_bound fun ε hε => ?_
  obtain ⟨ρ, hρ, h_rem⟩ := (hΨ z₀).exists_norm_sub_sub_variational_le hg hΦ0 hΦ hε
  filter_upwards [ball_mem_nhds (0 : E) hρ] with k hk
  have h := h_rem (Ψ (z₀ + k)) (hΨ _) (by simpa [hΨ0] using hk) s hs
  rwa [hΨ0, hΨ0, add_sub_cancel_left] at h

end Sensitivity

namespace ContinuousSystem

variable {Y : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-! ## Ingredients -/

omit [FiniteDimensional ℝ E] in
/-- The solutions of an unforced system, indexed by their initial time and state:
`flow s (t, x) τ = φ(τ; t, x)`, the state transition map. -/
private noncomputable def flow [CompleteSpace E] (s : ContinuousSystem E Unit Y) (p : ℝ × E)
    (τ : ℝ) : E :=
  s.stateTransitionMap (fun _ => ()) τ p.1 p.2

omit [FiniteDimensional ℝ E] in
/-- For a forward complete system with unique solutions, `flow s p` starts at `p.2` and is a
trajectory on `[p.1, ∞)`. -/
private lemma flow_spec [CompleteSpace E] {s : ContinuousSystem E Unit Y}
    (hfc : s.IsForwardComplete fun _ => ()) (hu : s.HasUniqueSolutions fun _ => ()) :
    (∀ p, flow s p p.1 = p.2) ∧ ∀ p, s.IsTrajectoryOn (fun _ => ()) (flow s p) (Ici p.1) :=
  ⟨fun p => stateTransitionMap_self p.1 p.2,
    fun p => isTrajectoryOn_stateTransitionMap_Ici hfc hu p.1 p.2⟩

omit [FiniteDimensional ℝ E] in
/-- The squared distance to `x_eq` along a solution is integrable over a window `[0, δ]`. -/
private lemma intervalIntegrable_norm_sq_flow [CompleteSpace E] {s : ContinuousSystem E Unit Y}
    (hfc : s.IsForwardComplete fun _ => ()) (hu : s.HasUniqueSolutions fun _ => ())
    {δ : ℝ} (hδ : 0 ≤ δ) (x_eq : E) (z : ℝ × E) :
    IntervalIntegrable (fun σ => ‖flow s z (z.1 + σ) - x_eq‖ ^ 2) MeasureTheory.volume 0 δ := by
  have hc : ContinuousOn (flow s z) (Ici z.1) :=
    ((flow_spec hfc hu).2 z).continuousOn ordConnected_Ici
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hδ]
  fun_prop (disch := intro σ hσ; simp only [mem_Ici]; linarith [hσ.1])

omit [FiniteDimensional ℝ E] in
/-- **Appending time to the state.**  If `φ (t, x)` solves `ẋ = f(t, x)` from `x` at time `t`,
then `σ ↦ (t + σ, φ (t, x) (t + σ))` solves the autonomous system `ż = (1, f(z))` from `(t, x)`. -/
private lemma isIntegralCurveOn_timeAugmented {f : ℝ → E → E} {φ : ℝ × E → ℝ → E}
    (hφ : ∀ p, IsIntegralCurveOn (φ p) f (Ici p.1)) (z : ℝ × E) (δ : ℝ) :
    IsIntegralCurveOn (fun σ => (z.1 + σ, φ z (z.1 + σ)))
      (fun _ w => ((1 : ℝ), f w.1 w.2)) (Icc 0 δ) := fun σ hσ => by
  have hshift : HasDerivWithinAt (fun σ => z.1 + σ) 1 (Icc 0 δ) σ :=
    (hasDerivWithinAt_id σ _).const_add z.1
  have hφσ := (hφ z (z.1 + σ) (by simpa using hσ.1)).scomp σ hshift
    fun u hu => by simpa using hu.1
  exact hshift.prodMk (by simpa [Function.comp_def] using hφσ)

/-- **Solutions are differentiable and locally Lipschitz in their initial time and state.**  On
`[0, δ]`, `z ↦ (z.1 + σ, φ z (z.1 + σ))` has derivative `Φ σ` at `z₀`, with `Φ` continuous in
`σ`: the variational solution of the time-augmented system (Khalil, sensitivity equations).
Near `z₀` these maps are `e^{Kδ}`-Lipschitz (Gronwall). -/
private lemma exists_hasFDerivAt_flow {f : ℝ → E → E}
    (hf : ContDiff ℝ 1 (fun p : ℝ × E => f p.1 p.2)) {φ : ℝ × E → ℝ → E}
    (hφ0 : ∀ p, φ p p.1 = p.2) (hφ : ∀ p, IsIntegralCurveOn (φ p) f (Ici p.1))
    {δ : ℝ} (hδ : 0 ≤ δ) (z₀ : ℝ × E) :
    (∃ Φ : ℝ → (ℝ × E) →L[ℝ] (ℝ × E), ContinuousOn Φ (Icc 0 δ) ∧ ∀ σ ∈ Icc 0 δ,
      HasFDerivAt (fun z : ℝ × E => (z.1 + σ, φ z (z.1 + σ))) (Φ σ) z₀) ∧
    ∃ K : ℝ≥0, ∃ ρ > 0, ∀ z ∈ ball z₀ ρ, ∀ z' ∈ ball z₀ ρ, ∀ σ ∈ Icc 0 δ,
      ‖(z.1 + σ, φ z (z.1 + σ)) - (z'.1 + σ, φ z' (z'.1 + σ))‖ ≤ dist z z' * Real.exp (K * δ) := by
  set g : ℝ × E → ℝ × E := fun z => (1, f z.1 z.2)
  have hg : ContDiff ℝ 1 g := contDiff_const.prodMk hf
  have hΨ0 : ∀ z : ℝ × E, (z.1 + 0, φ z (z.1 + 0)) = z := fun z => by simp [hφ0]
  have hΨ := fun z => isIntegralCurveOn_timeAugmented hφ z δ
  obtain ⟨Φ, hΦ0, hΦ⟩ := (hΨ z₀).exists_variational hg hδ
  refine ⟨⟨Φ, hΦ.continuousOn, fun σ hσ =>
    hasFDerivAt_of_isIntegralCurveOn hg hΨ hΨ0 hΦ0 hΦ hσ⟩, ?_⟩
  obtain ⟨K, ρ, hρ, h_sep⟩ := (hΨ z₀).exists_dist_le_of_contDiff hg
  refine ⟨K, ρ, hρ, fun z hz z' hz' σ hσ => ?_⟩
  have h := h_sep _ _ (hΨ z) (hΨ z') (by simpa [hφ0] using hz) (by simpa [hφ0] using hz') σ hσ
  beta_reduce at h
  rw [hΨ0, hΨ0, dist_eq_norm] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hσ.2 K.coe_nonneg)) dist_nonneg)

/-- **The squared distance along solutions is locally Lipschitz in the initial time and state**,
uniformly over a window: with `φ (t, x)` the solution of `ẋ = f(t, x)` from `x` at time `t` and
`f` of class `C¹`, near `z₀` every `z ↦ ‖φ z (z.1 + σ) - x_eq‖²`, `σ ∈ [0, δ]`, is `C`-Lipschitz.
Solutions from near `z₀` separate at most like `e^{Kδ}` (Gronwall) and so stay bounded. -/
private lemma exists_lipschitzOnWith_norm_sq_flow {s : ContinuousSystem E Unit Y}
    (hf : ContDiff ℝ 1 (Function.uncurry (s.vectorField fun _ => ())))
    (hfc : s.IsForwardComplete fun _ => ()) (hu : s.HasUniqueSolutions fun _ => ())
    {δ : ℝ} (hδ : 0 ≤ δ) (x_eq : E) (z₀ : ℝ × E) :
    ∃ ρ > 0, ∃ C : ℝ≥0, ∀ σ ∈ Icc 0 δ,
      LipschitzOnWith C (fun z : ℝ × E => ‖flow s z (z.1 + σ) - x_eq‖ ^ 2) (ball z₀ ρ) := by
  have hφ := fun p : ℝ × E => isIntegralCurveOn_stateTransitionMap_Ici hf.continuous hfc hu p.1 p.2
  -- With time appended to the state, `Ψ z σ = (z.1 + σ, φ z (z.1 + σ))` is `e^{Kδ}`-Lipschitz
  -- near `z₀`.
  set Ψ : ℝ × E → ℝ → ℝ × E := fun z σ => (z.1 + σ, flow s z (z.1 + σ))
  obtain ⟨-, K, ρ, hρ, h_sep'⟩ :=
    exists_hasFDerivAt_flow (f := fun t x => s.F t x ()) hf (flow_spec hfc hu).1 hφ hδ z₀
  -- The integrand is bounded by `R` near `z₀`.
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_snd.comp_continuousOn (isIntegralCurveOn_timeAugmented hφ z₀ δ).continuousOn).sub
      continuousOn_const)
  set R := B + ρ * Real.exp (K * δ)
  set C := 2 * R * Real.exp (K * δ)
  have h_R : ∀ z ∈ ball z₀ ρ, ∀ σ ∈ Icc 0 δ, ‖(Ψ z σ).2 - x_eq‖ ≤ R := fun z hz σ hσ =>
    calc ‖(Ψ z σ).2 - x_eq‖
        ≤ ‖(Ψ z σ).2 - (Ψ z₀ σ).2‖ + ‖(Ψ z₀ σ).2 - x_eq‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖Ψ z σ - Ψ z₀ σ‖ + B := add_le_add (norm_snd_le (Ψ z σ - Ψ z₀ σ)) (hB σ hσ)
      _ ≤ dist z z₀ * Real.exp (K * δ) + B :=
          add_le_add (h_sep' z hz z₀ (mem_ball_self hρ) σ hσ) le_rfl
      _ ≤ ρ * Real.exp (K * δ) + B :=
          add_le_add (mul_le_mul_of_nonneg_right (mem_ball.mp hz).le (Real.exp_pos _).le) le_rfl
      _ = R := add_comm _ _
  refine ⟨ρ, hρ, Real.nnabs C, fun σ hσ => LipschitzOnWith.of_dist_le_mul fun z hz z' hz' => ?_⟩
  set a := (Ψ z σ).2 - x_eq
  set b := (Ψ z' σ).2 - x_eq
  have hab : ‖a - b‖ ≤ dist z z' * Real.exp (K * δ) :=
    calc ‖a - b‖ = ‖(Ψ z σ - Ψ z' σ).2‖ := by simp [a, b]
      _ ≤ ‖Ψ z σ - Ψ z' σ‖ := norm_snd_le _
      _ ≤ dist z z' * Real.exp (K * δ) := h_sep' z hz z' hz' σ hσ
  have hR0 : 0 ≤ R := (norm_nonneg a).trans (h_R z hz σ hσ)
  calc dist (‖a‖ ^ 2) (‖b‖ ^ 2)
      = |‖a‖ ^ 2 - ‖b‖ ^ 2| := Real.dist_eq _ _
    _ ≤ (‖a‖ + ‖b‖) * ‖a - b‖ := abs_norm_sq_sub_norm_sq_le a b
    _ ≤ (R + R) * ‖a - b‖ := by
        gcongr
        exacts [h_R z hz σ hσ, h_R z' hz' σ hσ]
    _ ≤ (R + R) * (dist z z' * Real.exp (K * δ)) :=
        mul_le_mul_of_nonneg_left hab (by linarith)
    _ = Real.nnabs C * dist z z' := by
        rw [Real.coe_nnabs, abs_of_nonneg (by positivity)]
        ring

/-- **The integral of the squared distance along solutions is differentiable** in the initial time
and state.  With `φ (t, x)` the solution of `ẋ = f(t, x)` from `x` at time `t`, the map
`(t, x) ↦ ∫₀^δ ‖φ (t, x) (t + σ) - x_eq‖² dσ` is differentiable, provided `f` is `C¹`.

Appending time to the state turns the solutions into those of the autonomous `C¹` system
`ż = (1, f(z))`, differentiable in the initial state (Khalil, sensitivity equations) and
locally Lipschitz in it (Gronwall); differentiate under the
integral sign. -/
private lemma differentiableAt_integral_norm_sq {s : ContinuousSystem E Unit Y}
    (hf : ContDiff ℝ 1 (Function.uncurry (s.vectorField fun _ => ())))
    (hfc : s.IsForwardComplete fun _ => ()) (hu : s.HasUniqueSolutions fun _ => ())
    {δ : ℝ} (hδ : 0 < δ) (x_eq : E) (z₀ : ℝ × E) :
    DifferentiableAt ℝ
      (fun z : ℝ × E => ∫ σ in (0 : ℝ)..δ, ‖flow s z (z.1 + σ) - x_eq‖ ^ 2) z₀ := by
  have hφ := fun p : ℝ × E => isIntegralCurveOn_stateTransitionMap_Ici hf.continuous hfc hu p.1 p.2
  -- Step 1. With time appended to the state, `Ψ z σ = (z.1 + σ, φ z (z.1 + σ))` is
  -- differentiable at `z₀` with derivative `Φ σ`.
  set Ψ : ℝ × E → ℝ → ℝ × E := fun z σ => (z.1 + σ, flow s z (z.1 + σ))
  obtain ⟨⟨Φ, hΦ_cont, h_flow⟩, -⟩ :=
    exists_hasFDerivAt_flow (f := fun t x => s.F t x ()) hf (flow_spec hfc hu).1 hφ hδ.le z₀
  have hΨ_cont : ∀ z, ContinuousOn (Ψ z) (Icc 0 δ) := fun z =>
    (isIntegralCurveOn_timeAugmented hφ z δ).continuousOn
  -- Step 2. Each integrand is differentiable at `z₀`, through the flow derivative `Φ`.
  set F : ℝ × E → ℝ → ℝ := fun z σ => ‖(Ψ z σ).2 - x_eq‖ ^ 2
  set F' : ℝ → (ℝ × E) →L[ℝ] ℝ := fun σ =>
    2 • (innerSL ℝ ((Ψ z₀ σ).2 - x_eq)).comp ((ContinuousLinearMap.snd ℝ ℝ E).comp (Φ σ))
  have hF' : ∀ σ ∈ Icc 0 δ, HasFDerivAt (fun z => F z σ) (F' σ) z₀ := fun σ hσ => by
    have h_snd : HasFDerivAt (fun z => (Ψ z σ).2 - x_eq)
        ((ContinuousLinearMap.snd ℝ ℝ E).comp (Φ σ)) z₀ :=
      (hasFDerivAt_snd.comp z₀ (h_flow σ hσ)).sub_const x_eq
    exact h_snd.norm_sq
  -- Step 3. A uniform Lipschitz bound in `z` near `z₀`.
  obtain ⟨ρ, hρ, C, h_lip⟩ := exists_lipschitzOnWith_norm_sq_flow hf hfc hu hδ.le x_eq z₀
  -- Step 4. Differentiate under the integral sign.
  have hIoc : Ι (0 : ℝ) δ ⊆ Icc 0 δ := by
    rw [uIoc_of_le hδ.le]
    exact Ioc_subset_Icc_self
  have hF_cont : ∀ z, ContinuousOn (F z) (Icc 0 δ) := fun z =>
    ((continuous_snd.comp_continuousOn (hΨ_cont z)).sub continuousOn_const).norm.pow 2
  have hF'_cont : ContinuousOn F' (Icc 0 δ) :=
    (((innerSL ℝ).continuous.comp_continuousOn
      ((continuous_snd.comp_continuousOn (hΨ_cont z₀)).sub continuousOn_const)).clm_comp
        (continuousOn_const.clm_comp hΦ_cont)).const_smul _
  exact (intervalIntegral.hasFDerivAt_integral_of_dominated_loc_of_lip (μ := MeasureTheory.volume)
    (bound := fun _ => C) (ball_mem_nhds z₀ hρ)
    (Eventually.of_forall fun z => (hF_cont z).mono hIoc |>.aestronglyMeasurable measurableSet_uIoc)
    ((hF_cont z₀).intervalIntegrable_of_Icc hδ.le)
    ((hF'_cont.mono hIoc).aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall fun σ hσ => by rw [Real.nnabs_coe]; exact h_lip σ (hIoc hσ))
    intervalIntegrable_const
    (Eventually.of_forall fun σ hσ => hF' σ (hIoc hσ))).2.differentiableAt

/-- **The integral of the squared distance along solutions is locally Lipschitz** in the initial
time and state, provided `f` is `C¹`: the integrands are, uniformly over the window. -/
private lemma locallyLipschitz_integral_norm_sq {s : ContinuousSystem E Unit Y}
    (hf : ContDiff ℝ 1 (Function.uncurry (s.vectorField fun _ => ())))
    (hfc : s.IsForwardComplete fun _ => ()) (hu : s.HasUniqueSolutions fun _ => ())
    {δ : ℝ} (hδ : 0 ≤ δ) (x_eq : E) :
    LocallyLipschitz (fun z : ℝ × E => ∫ σ in (0 : ℝ)..δ, ‖flow s z (z.1 + σ) - x_eq‖ ^ 2) := by
  intro z₀
  obtain ⟨ρ, hρ, C, h_lip⟩ := exists_lipschitzOnWith_norm_sq_flow hf hfc hu hδ x_eq z₀
  exact ⟨_, ball z₀ ρ, ball_mem_nhds z₀ hρ,
    intervalIntegral.lipschitzOnWith_integral_of_norm_sub_le hδ
      (fun z _ => intervalIntegrable_norm_sq_flow hfc hu hδ x_eq z)
      (intervalIntegrable_const (c := (C : ℝ)))
      (MeasureTheory.ae_of_all _ fun σ hσ z hz z' hz' => by
        rw [uIoc_of_le hδ] at hσ
        rw [← dist_eq_norm]
        exact (h_lip σ (Ioc_subset_Icc_self hσ)).dist_le_mul z hz z' hz')⟩

omit [FiniteDimensional ℝ E] in
/-- **The derivative of an integral along the solutions, finite horizon.**  For a forward
complete system with unique solutions and a continuous field, `g` continuous and `δ ≥ 0`, if
`V(t, x) = ∫₀^δ g(φ(t + σ; t, x)) dσ` is differentiable at `(t, x)`, then
`V̇(t, x) = g(φ(t + δ; t, x)) - g(x)`: along the solution, by the semigroup property, `V` integrates
`g` over a window that slides with time, so only its ends contribute. -/
@[blueprint "thm:continuousSystem-lieDerivative-integral-stateTransitionMap"
  (title := "Derivative along the system of an integral along its solutions")
  (statement := /-- Let $\dot x = f(t, x)$ be forward complete
    (\cref{def:continuousSystem-isForwardComplete}) with unique solutions
    (\cref{def:continuousSystem-hasUniqueSolutions}) and $f$ continuous, with state transition
    map $\varphi$ (\cref{def:continuousSystem-stateTransitionMap}).  Let $g$ be continuous and
    $\delta \ge 0$.  If
    \[
      V(t, x) = \int_0^\delta g(\varphi(t + \sigma; t, x))\,d\sigma
    \]
    is differentiable at $(t, x)$, its derivative along the system
    (\cref{def:continuousSystem-lieDerivative}) there is
    \[
      \dot V(t, x) = g(\varphi(t + \delta; t, x)) - g(x).
    \] -/)
  (proof := /-- Write $\phi(\tau) = \varphi(\tau; t, x)$.  By the semigroup property
    (\cref{lem:continuousSystem-stateTransitionMap-semigroup}), for $\tau \ge t$,
    $V(\tau, \phi(\tau)) = \int_{\tau - t}^{\tau - t + \delta} g(\phi(t + \sigma))\,d\sigma$,
    which by the fundamental theorem of calculus has right derivative
    $g(\phi(t + \delta)) - g(x)$ at $\tau = t$.  Since $\phi$ is a classical solution
    (\cref{lem:continuousSystem-isIntegralCurveOn-stateTransitionMap-Ici}), that right
    derivative is $\dot V(t, x)$
    (\cref{lem:isIntegralCurveOn-lieDerivative-eq-of-hasDerivWithinAt}). -/)]
theorem lieDerivative_integral_stateTransitionMap [CompleteSpace E]
    {s : ContinuousSystem E Unit Y} (hF : Continuous (Function.uncurry (s.vectorField fun _ => ())))
    (hfc : s.IsForwardComplete fun _ => ()) (hu : s.HasUniqueSolutions fun _ => ())
    {g : E → ℝ} (hg : Continuous g) {δ : ℝ} (hδ : 0 ≤ δ) {t : ℝ} {x : E}
    (h_diff : DifferentiableAt ℝ (Function.uncurry fun t x =>
      ∫ σ in (0 : ℝ)..δ, g (s.stateTransitionMap (fun _ => ()) (t + σ) t x)) (t, x)) :
    s.lieDerivative
        (fun t x => ∫ σ in (0 : ℝ)..δ, g (s.stateTransitionMap (fun _ => ()) (t + σ) t x)) t x () =
      g (s.stateTransitionMap (fun _ => ()) (t + δ) t x) - g x := by
  change s.lieDerivative (fun t x => ∫ σ in (0 : ℝ)..δ, g (flow s (t, x) (t + σ))) t x () =
    g (flow s (t, x) (t + δ)) - g x
  have hφ : IsIntegralCurveOn (flow s (t, x)) (fun t x => s.F t x ()) (Ici t) :=
    isIntegralCurveOn_stateTransitionMap_Ici hF hfc hu t x
  set V : ℝ → E → ℝ := fun t x => ∫ σ in (0 : ℝ)..δ, g (flow s (t, x) (t + σ))
  have hφ0' : flow s (t, x) t = x := stateTransitionMap_self t x
  -- Step 1. Along the solution, `V(τ, φ(τ)) = ∫_{τ-t}^{τ-t+δ} w`, with `w(σ) = g(φ(t + σ))`
  -- extended continuously to `σ < 0`.
  set w : ℝ → ℝ := fun σ => g (flow s (t, x) (t + max σ 0))
  have hw : Continuous w := hg.comp (hφ.continuousOn.comp_continuous
    (continuous_const.add (continuous_id.max continuous_const)) fun σ => by simp)
  have h_along : ∀ τ ∈ Ici t, V τ (flow s (t, x) τ) =
      (∫ σ in (0 : ℝ)..(τ - t) + δ, w σ) - ∫ σ in (0 : ℝ)..τ - t, w σ := by
    intro τ hτ
    have hτ' : t ≤ τ := hτ
    have h_semigroup : ∀ r, τ ≤ r → flow s (τ, flow s (t, x) τ) r = flow s (t, x) r := fun r hr =>
      stateTransitionMap_semigroup hu hτ' hr
        (by rw [existenceInterval_eq_Ici hfc]; exact hτ'.trans hr)
    calc V τ (flow s (t, x) τ)
        = ∫ σ in (0 : ℝ)..δ, g (flow s (τ, flow s (t, x) τ) (τ + σ)) := rfl
      _ = ∫ σ in (0 : ℝ)..δ, w (σ + (τ - t)) := by
          refine intervalIntegral.integral_congr fun σ hσ => ?_
          rw [uIcc_of_le hδ] at hσ
          simp only [w, max_eq_left (show 0 ≤ σ + (τ - t) by linarith [hσ.1])]
          rw [h_semigroup (τ + σ) (by linarith [hσ.1])]
          ring_nf
      _ = ∫ σ in τ - t..δ + (τ - t), w σ := by
          rw [intervalIntegral.integral_comp_add_right, zero_add]
      _ = (∫ σ in (0 : ℝ)..(τ - t) + δ, w σ) - ∫ σ in (0 : ℝ)..τ - t, w σ := by
          rw [add_comm δ, intervalIntegral.integral_interval_sub_left
            (hw.intervalIntegrable _ _) (hw.intervalIntegrable _ _)]
  -- Step 2. By the fundamental theorem of calculus, that has derivative `w(δ) - w(0)` at `t`.
  have h_W : HasDerivAt (fun τ => (∫ σ in (0 : ℝ)..(τ - t) + δ, w σ) - ∫ σ in (0 : ℝ)..τ - t, w σ)
      (w δ - w 0) t := by
    have h₂ : HasDerivAt (fun τ => ∫ σ in (0 : ℝ)..τ - t, w σ) (w 0) t := by
      simpa using hw.hasDerivAt_integral_comp (hasDerivAt_const t 0) ((hasDerivAt_id t).sub_const t)
    have h₁ : HasDerivAt (fun τ => ∫ σ in (0 : ℝ)..(τ - t) + δ, w σ) (w δ) t := by
      simpa using hw.hasDerivAt_integral_comp (hasDerivAt_const t 0)
        (((hasDerivAt_id t).sub_const t).add_const δ)
    exact h₁.sub h₂
  have h_W' : HasDerivWithinAt (fun τ => V τ (flow s (t, x) τ)) (w δ - w 0) (Ici t) t :=
    h_W.hasDerivWithinAt.congr (fun τ hτ => h_along τ hτ) (h_along t self_mem_Ici)
  -- Step 3. That right derivative is the Lie derivative.
  have h_lie := hφ.lieDerivative_eq_of_hasDerivWithinAt (V := V)
    (by rw [hφ0']; exact h_diff) h_W'
  rw [hφ0'] at h_lie
  rw [lieDerivative_def, h_lie]
  simp [w, hφ0', max_eq_left hδ]

omit [FiniteDimensional ℝ E] in
/-- **The gradient of `V` is `O(‖x - x_eq‖)`.**  Near `x`, `V(t, ·)` is Lipschitz with constant
`2kδe^{Lδ}(‖x - x_eq‖ + r)`: solutions from `y` and `y'` separate at most like `e^{Lσ}‖y - y'‖`
and stay within `k‖y - x_eq‖` of `x_eq`.  Letting `r → 0` bounds the derivative. -/
private lemma norm_fderiv_integral_norm_sq_le [CompleteSpace E] {s : ContinuousSystem E Unit Y}
    {L : ℝ≥0}
    (h_lip : ∀ τ, LipschitzWith L (fun x => s.F τ x ()))
    (hfc : s.IsForwardComplete fun _ => ()) (hu : s.HasUniqueSolutions fun _ => ())
    {δ : ℝ} (hδ : 0 < δ) {x_eq : E} {k : ℝ} (hk : 0 < k) {t : ℝ} {U : Set E} (hU : IsOpen U)
    (h_upper : ∀ y ∈ U, ∀ τ : ℝ, t ≤ τ → ‖flow s (t, y) τ - x_eq‖ ≤ k * ‖y - x_eq‖)
    {x : E} (hx : x ∈ U) :
    ‖fderiv ℝ (fun y => ∫ σ in (0 : ℝ)..δ, ‖flow s (t, y) (t + σ) - x_eq‖ ^ 2) x‖ ≤
      2 * (k * δ * Real.exp (L * δ)) * ‖x - x_eq‖ := by
  set A := k * δ * Real.exp (L * δ)
  have hA : 0 < A := by positivity
  obtain ⟨r_U, hr_U, h_ball_U⟩ := Metric.isOpen_iff.mp hU x hx
  -- Solutions from `y` and `y'` separate at most like `e^{Lσ}`.
  have h_sep : ∀ y y' : E, ∀ σ ∈ Icc 0 δ,
      ‖flow s (t, y) (t + σ) - flow s (t, y') (t + σ)‖ ≤ ‖y - y'‖ * Real.exp (L * δ) := by
    intro y y' σ hσ
    have h := dist_stateTransitionMap_le hfc h_lip (le_add_of_nonneg_right (a := t) hσ.1) y y'
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hσ.2 L.coe_nonneg)) (norm_nonneg _))
  -- On a ball of radius `r` inside `U`, `V(t, ·)` is `2A(‖x - x_eq‖ + r)`-Lipschitz.
  have h_ball : ∀ r > 0, r ≤ r_U →
      ‖fderiv ℝ (fun y => ∫ σ in (0 : ℝ)..δ, ‖flow s (t, y) (t + σ) - x_eq‖ ^ 2) x‖
        ≤ 2 * A * (‖x - x_eq‖ + r) := by
    intro r hr hr_le
    have hU_ball : ∀ z ∈ ball x r, z ∈ U := fun z hz => h_ball_U (ball_subset_ball hr_le hz)
    have hR : 0 ≤ ‖x - x_eq‖ + r := by positivity
    have h_near : ∀ z ∈ ball x r, ‖z - x_eq‖ ≤ ‖x - x_eq‖ + r := fun z hz =>
      calc ‖z - x_eq‖ ≤ ‖z - x‖ + ‖x - x_eq‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ‖x - x_eq‖ + r := by linarith [(mem_ball_iff_norm.mp hz).le]
    refine (norm_fderiv_le_of_lipschitzOn ℝ (ball_mem_nhds x hr)
      (intervalIntegral.lipschitzOnWith_integral_of_norm_sub_le
        (F := fun y σ => ‖flow s (t, y) (t + σ) - x_eq‖ ^ 2) hδ.le
        (fun y _ => intervalIntegrable_norm_sq_flow hfc hu hδ.le x_eq (t, y))
        (intervalIntegrable_const (c := 2 * k * (‖x - x_eq‖ + r) * Real.exp (L * δ)))
        (MeasureTheory.ae_of_all _ fun σ hσ y hy y' hy' => ?_))).trans_eq ?_
    · -- The integrand changes by at most `2k(‖x - x_eq‖ + r) e^{Lδ} ‖y - y'‖`.
      rw [uIoc_of_le hδ.le] at hσ
      set a := flow s (t, y) (t + σ) - x_eq
      set b := flow s (t, y') (t + σ) - x_eq
      have ha : ‖a‖ ≤ k * (‖x - x_eq‖ + r) :=
        (h_upper y (hU_ball y hy) _ (by linarith [hσ.1])).trans (by gcongr; exact h_near y hy)
      have hb : ‖b‖ ≤ k * (‖x - x_eq‖ + r) :=
        (h_upper y' (hU_ball y' hy') _ (by linarith [hσ.1])).trans
          (by gcongr; exact h_near y' hy')
      have hab : ‖a - b‖ ≤ ‖y - y'‖ * Real.exp (L * δ) := by
        simpa [a, b] using h_sep y y' σ (Ioc_subset_Icc_self hσ)
      calc ‖‖a‖ ^ 2 - ‖b‖ ^ 2‖
          ≤ (‖a‖ + ‖b‖) * ‖a - b‖ := abs_norm_sq_sub_norm_sq_le a b
        _ ≤ (k * (‖x - x_eq‖ + r) + k * (‖x - x_eq‖ + r)) * ‖a - b‖ := by gcongr
        _ ≤ (k * (‖x - x_eq‖ + r) + k * (‖x - x_eq‖ + r)) *
              (‖y - y'‖ * Real.exp (L * δ)) := by gcongr
        _ = 2 * k * (‖x - x_eq‖ + r) * Real.exp (L * δ) * dist y y' := by
            rw [dist_eq_norm]
            ring
    · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        Real.coe_toNNReal _ (by positivity)]
      ring
  -- Let `r → 0`.
  refine le_of_forall_pos_le_add fun ε hε => ?_
  calc ‖fderiv ℝ (fun y => ∫ σ in (0 : ℝ)..δ, ‖flow s (t, y) (t + σ) - x_eq‖ ^ 2) x‖
      ≤ 2 * A * (‖x - x_eq‖ + min (ε / (2 * A)) r_U) :=
        h_ball _ (lt_min (by positivity) hr_U) (min_le_right _ _)
    _ ≤ 2 * A * (‖x - x_eq‖ + ε / (2 * A)) := by gcongr; exact min_le_left _ _
    _ = 2 * A * ‖x - x_eq‖ + ε := by field_simp

/-- **The construction**, for a globally Lipschitz `C¹` field: if solutions starting in an open
set `U` at times `t ≥ 0` obey the exponential estimate, then
`V(t, x) = ∫₀^δ ‖φ(t + σ; t, x) - x_eq‖² dσ`, with `δ = ln(2k² + 1)/(2γ)`, is differentiable and
locally Lipschitz everywhere and is a quadratic Lyapunov function on `U` with gradient
`O(‖x - x_eq‖)`.  Both converse theorems are this lemma: the global one with `U = E`, the local one
for a cut-off field. -/
private lemma exists_quadraticLyapunov_of_estimateOn {s : ContinuousSystem E Unit Y}
    (hf : ContDiff ℝ 1 (Function.uncurry (s.vectorField fun _ => ()))) {L : ℝ≥0}
    (hf_lip : ∀ t, LipschitzWith L (fun x => s.F t x ())) {x_eq : E}
    (h_eq : ∀ t, s.F t x_eq () = 0) {U : Set E} (hU : IsOpen U) {k γ : ℝ} (hk : 0 < k)
    (hγ : 0 < γ)
    (h_exp : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ U, ∀ τ, t ≤ τ →
      ‖flow s (t, x) τ - x_eq‖ ≤ k * ‖x - x_eq‖ * Real.exp (-γ * (τ - t))) :
    ∃ V : ℝ → E → ℝ, (∀ t x, DifferentiableAt ℝ (Function.uncurry V) (t, x)) ∧
      LocallyLipschitz (Function.uncurry V) ∧
      ∃ c₁ > 0, ∃ c₂ > 0, ∃ c₄ > 0, ∀ t : ℝ, 0 ≤ t → ∀ x ∈ U,
        c₁ * ‖x - x_eq‖ ^ 2 ≤ V t x ∧ V t x ≤ c₂ * ‖x - x_eq‖ ^ 2 ∧
        s.lieDerivative V t x () ≤ -(1 / 2 * ‖x - x_eq‖ ^ 2) ∧
        ‖fderiv ℝ (V t) x‖ ≤ c₄ * ‖x - x_eq‖ := by
  -- Step 1. Solutions from every initial time and state: the state transition map.
  have hfc : s.IsForwardComplete fun _ => () := isForwardComplete_of_lipschitz hf.continuous hf_lip
  have hu : s.HasUniqueSolutions fun _ => () := hasUniqueSolutions_of_lipschitz hf_lip
  obtain ⟨hφ0, hφ⟩ := flow_spec hfc hu
  -- Step 2. The exponential estimate bounds the solutions from `U`.
  have h_upper' : ∀ t, 0 ≤ t → ∀ x ∈ U, ∀ τ, t ≤ τ → ‖flow s (t, x) τ - x_eq‖ ≤ k * ‖x - x_eq‖ :=
    fun t ht x hx τ hτ => (h_exp t ht x hx τ hτ).trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by nlinarith)))
  -- Step 3. The horizon `δ`, chosen so that `k² e^{-2γδ} ≤ 1/2`.
  set δ := Real.log (2 * k ^ 2 + 1) / (2 * γ)
  have hδ : 0 < δ := div_pos (Real.log_pos (by nlinarith)) (by positivity)
  have h_decay : k ^ 2 * Real.exp (-(2 * γ) * δ) ≤ 1 / 2 := by
    have h_exp_δ : Real.exp (-(2 * γ) * δ) = (2 * k ^ 2 + 1)⁻¹ := by
      rw [show -(2 * γ) * δ = -Real.log (2 * k ^ 2 + 1) by simp only [δ]; field_simp,
        Real.exp_neg, Real.exp_log (by positivity)]
    rw [h_exp_δ, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  -- Step 4. `V(t, x) = ∫₀^δ ‖φ(t + σ; t, x) - x_eq‖² dσ`.
  set V : ℝ → E → ℝ := fun t x => ∫ σ in (0 : ℝ)..δ, ‖flow s (t, x) (t + σ) - x_eq‖ ^ 2
  refine ⟨V, fun t x => differentiableAt_integral_norm_sq hf hfc hu hδ x_eq (t, x),
    locallyLipschitz_integral_norm_sq hf hfc hu hδ.le x_eq, δ * Real.exp (-(2 * L) * δ),
    by positivity, δ * k ^ 2, by positivity, 2 * (k * δ * Real.exp (L * δ)), by positivity,
    fun t ht x hx => ⟨?_, ?_, ?_, ?_⟩⟩
  · -- The lower bound: solutions decay no faster than `e^{-Lσ}`.
    calc δ * Real.exp (-(2 * L) * δ) * ‖x - x_eq‖ ^ 2
        = ∫ σ in (0 : ℝ)..δ, ‖x - x_eq‖ ^ 2 * Real.exp (-(2 * L) * δ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
      _ ≤ V t x := intervalIntegral.integral_mono_on hδ.le intervalIntegrable_const
          (intervalIntegrable_norm_sq_flow hfc hu hδ.le x_eq (t, x)) fun σ hσ =>
          calc ‖x - x_eq‖ ^ 2 * Real.exp (-(2 * L) * δ)
              ≤ ‖x - x_eq‖ ^ 2 * Real.exp (-(2 * L) * (t + σ - t)) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
                  rw [show t + σ - t = σ by ring]
                  nlinarith [mul_nonneg L.coe_nonneg (sub_nonneg.mpr hσ.2)])) (by positivity)
            _ ≤ ‖flow s (t, x) (t + σ) - x_eq‖ ^ 2 := by
                have h := (IsTrajectoryOn.norm_exp_bounds (s := s) (u := fun _ => ()) (t := t + σ)
                  (x_c := x_eq) ((hφ (t, x)).mono Icc_subset_Ici_self)
                  (Filter.Eventually.of_forall fun r _ => by
                    simpa [h_eq r, dist_eq_norm] using
                      (hf_lip r).dist_le_mul (flow s (t, x) r) x_eq)
                  ⟨by linarith [hσ.1], le_rfl⟩).1
                rw [show flow s (t, x) t = x from hφ0 (t, x), neg_mul] at h
                calc ‖x - x_eq‖ ^ 2 * Real.exp (-(2 * L) * (t + σ - t))
                    = (‖x - x_eq‖ * Real.exp (-(L * (t + σ - t)))) ^ 2 := by
                      rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
                  _ ≤ _ := pow_le_pow_left₀ (by positivity) h 2
  · -- The upper bound: solutions stay within `k‖x - x_eq‖` of `x_eq`.
    calc V t x
        ≤ ∫ σ in (0 : ℝ)..δ, k ^ 2 * ‖x - x_eq‖ ^ 2 :=
          intervalIntegral.integral_mono_on hδ.le
          (intervalIntegrable_norm_sq_flow hfc hu hδ.le x_eq (t, x)) intervalIntegrable_const
          fun σ hσ =>
          calc ‖flow s (t, x) (t + σ) - x_eq‖ ^ 2
              ≤ (k * ‖x - x_eq‖) ^ 2 := by
                gcongr
                exact h_upper' t ht x hx _ (by linarith [hσ.1])
            _ = k ^ 2 * ‖x - x_eq‖ ^ 2 := by ring
      _ = δ * k ^ 2 * ‖x - x_eq‖ ^ 2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
  · -- The decrease: `V̇ = ‖φ(t + δ) - x_eq‖² - ‖x - x_eq‖² ≤ (k² e^{-2γδ} - 1) ‖x - x_eq‖²`.
    rw [show s.lieDerivative V t x () = ‖flow s (t, x) (t + δ) - x_eq‖ ^ 2 - ‖x - x_eq‖ ^ 2 from
      lieDerivative_integral_stateTransitionMap hf.continuous hfc hu (g := fun y => ‖y - x_eq‖ ^ 2)
        (by fun_prop) hδ.le (differentiableAt_integral_norm_sq hf hfc hu hδ x_eq (t, x))]
    calc ‖flow s (t, x) (t + δ) - x_eq‖ ^ 2 - ‖x - x_eq‖ ^ 2
        ≤ (k * ‖x - x_eq‖ * Real.exp (-γ * (t + δ - t))) ^ 2 - ‖x - x_eq‖ ^ 2 := by
          gcongr
          exact h_exp t ht x hx _ (by linarith)
      _ = k ^ 2 * Real.exp (-(2 * γ) * δ) * ‖x - x_eq‖ ^ 2 - ‖x - x_eq‖ ^ 2 := by
          rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
          ring_nf
      _ ≤ 1 / 2 * ‖x - x_eq‖ ^ 2 - ‖x - x_eq‖ ^ 2 := by gcongr
      _ = -(1 / 2 * ‖x - x_eq‖ ^ 2) := by ring
  · -- The gradient bound.
    exact norm_fderiv_integral_norm_sq_le hf_lip hfc hu hδ hk hU (h_upper' t ht) hx

/-- **The cut-off field.**  If `f` is `C¹` and `L`-Lipschitz on the ball `D` of radius `r`, with
`f(t, x_eq) = 0`, then for `ρ₁ < r` there is a `C¹` field `fχ`, globally Lipschitz in `x`
uniformly in `t` and bounded by `L r`, vanishing at `x_eq` and equal to `f` on the closed ball of
radius `ρ₁`: `fχ = χ f` with `χ` a smooth bump equal to `1` on that ball. -/
private lemma exists_cutoff {s : ContinuousSystem E Unit Y} {x_eq : E} {r ρ₁ : ℝ} {L : ℝ≥0}
    (hρ₁ : 0 < ρ₁) (hρ₁r : ρ₁ < r) (h_eq : ∀ t : ℝ, s.F t x_eq () = 0)
    (hf : ContDiffOn ℝ 1 (Function.uncurry (s.vectorField fun _ => ())) (univ ×ˢ ball x_eq r))
    (hL : ∀ t : ℝ, LipschitzOnWith L (fun x => s.F t x ()) (ball x_eq r)) :
    ∃ fχ : ℝ → E → E, ContDiff ℝ 1 (fun p : ℝ × E => fχ p.1 p.2) ∧
      (∃ L' : ℝ≥0, ∀ t, LipschitzWith L' (fχ t)) ∧ (∀ t y, ‖fχ t y‖ ≤ L * r) ∧
      (∀ t, fχ t x_eq = 0) ∧ ∀ t, ∀ y ∈ closedBall x_eq ρ₁, fχ t y = s.F t y () := by
  have hr : 0 < r := hρ₁.trans hρ₁r
  -- A smooth cutoff `χ`, equal to `1` on the `ρ₁`-ball and `0` outside the `ρ₂`-ball.
  set ρ₂ := (ρ₁ + r) / 2
  have hρ₂ : ρ₂ < r := by simp only [ρ₂]; linarith
  let χ : ContDiffBump x_eq := ⟨ρ₁, ρ₂, hρ₁, by simp only [ρ₂]; linarith⟩
  obtain ⟨M, hM⟩ := ContDiff.lipschitzWith_of_hasCompactSupport χ.hasCompactSupport
    (χ.contDiff (n := 1)) one_ne_zero
  have hχ_zero : ∀ y ∉ ball x_eq r, χ y = 0 := fun y hy =>
    χ.zero_of_le_dist (hρ₂.le.trans (not_lt.mp (by rwa [mem_ball] at hy)))
  have h_bound : ∀ t, ∀ y ∈ ball x_eq r, ‖s.F t y ()‖ ≤ L * r := fun t y hy =>
    calc ‖s.F t y ()‖
        = dist (s.F t y ()) (s.F t x_eq ()) := by rw [h_eq t, dist_zero_right]
      _ ≤ L * dist y x_eq := (hL t).dist_le_mul y hy x_eq (mem_ball_self hr)
      _ ≤ L * r := by gcongr; exact (mem_ball.mp hy).le
  set fχ : ℝ → E → E := fun t y => χ y • s.F t y ()
  refine ⟨fχ, ?_, ⟨L + M * (L * r.toNNReal), fun t => ?_⟩, fun t y => ?_,
    fun t => by simp [fχ, h_eq t], fun t y hy => by simp [fχ, χ.one_of_mem_closedBall hy]⟩
  · refine contDiff_iff_contDiffAt.mpr fun p => ?_
    by_cases hp : p.2 ∈ ball x_eq r
    · exact ((χ.contDiff.comp contDiff_snd).contDiffAt).smul
        (hf.contDiffAt (prod_mem_nhds univ_mem (isOpen_ball.mem_nhds hp)))
    · -- Outside the `ρ₂`-ball the cut-off field vanishes identically.
      refine contDiffAt_const (c := (0 : E)).congr_of_eventuallyEq ?_
      have h_far : ρ₂ < dist p.2 x_eq := hρ₂.trans_le (not_lt.mp (by rwa [mem_ball] at hp))
      filter_upwards [(isOpen_lt continuous_const
        ((continuous_snd.dist continuous_const))).mem_nhds h_far] with q hq
      simp [fχ, χ.zero_of_le_dist hq.le]
  · exact lipschitzWith_smul_of_lipschitzOnWith hM
      (fun y => by rw [abs_of_nonneg χ.nonneg]; exact χ.le_one) hχ_zero (hL t)
      fun y hy => (h_bound t y hy).trans_eq (by rw [NNReal.coe_mul, Real.coe_toNNReal _ hr.le])
  · by_cases hy : y ∈ ball x_eq r
    · calc ‖fχ t y‖
          = |χ y| * ‖s.F t y ()‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * (L * r) := by
            gcongr
            · rw [abs_of_nonneg χ.nonneg]; exact χ.le_one
            · exact h_bound t y hy
        _ = L * r := one_mul _
    · simp only [fχ, hχ_zero y hy, zero_smul, norm_zero]
      positivity

omit [FiniteDimensional ℝ E] in
/-- **Solutions of the cut-off field obey the estimate.**  Let `fχ = f` on the closed ball of
radius `ρ₁`, and let trajectories of `f` from `D₀ = B(x_eq, r₀)` at times `t₀ ≥ 0` obey an
estimate `‖x(t) - x_eq‖ ≤ B(x(t₀), t₀, t)` that stays below `ρ₁`.  Then a trajectory of `fχ` from
`D₀` never reaches the `ρ₁`-sphere: up to the first time it would, it is a trajectory of `f`, so
the estimate keeps it inside.  It therefore obeys the estimate for all time. -/
private lemma estimate_of_cutoff [CompleteSpace E] {s : ContinuousSystem E Unit Y} {x_eq : E}
    {ρ₁ r₀ : ℝ} {Y' : Type*} {sχ : ContinuousSystem E Unit Y'}
    (h_agree : ∀ t, ∀ y ∈ closedBall x_eq ρ₁, sχ.F t y () = s.F t y ())
    {B : E → ℝ → ℝ → ℝ} (hB : ∀ x ∈ ball x_eq r₀, ∀ t τ, t ≤ τ → B x t τ < ρ₁)
    (h_est : ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ (t₁ : ℝ) (x : ℝ → E),
      s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ t₁) → ‖x t₀ - x_eq‖ < r₀ →
        ∀ t ∈ Icc t₀ t₁, ‖x t - x_eq‖ ≤ B (x t₀) t₀ t) :
    ∀ t : ℝ, 0 ≤ t → ∀ x ∈ ball x_eq r₀, ∀ y : ℝ → E, y t = x →
      sχ.IsTrajectoryOn (fun _ => ()) y (Ici t) → ∀ τ, t ≤ τ → ‖y τ - x_eq‖ ≤ B x t τ := by
  intro t ht x hx y hy0 hy τ hτ
  have hx' : ‖x - x_eq‖ < r₀ := mem_ball_iff_norm.mp hx
  -- On a stretch inside the `ρ₁`-ball, `y` is a trajectory of `f`.
  have h_bound : ∀ σ, (∀ u ∈ Icc t σ, ‖y u - x_eq‖ ≤ ρ₁) → t ≤ σ →
      ‖y σ - x_eq‖ ≤ B x t σ := fun σ h_in hσ => by
    have h := h_est t ht σ y
      ((hy.mono Icc_subset_Ici_self).congr_vectorField fun u hu =>
        h_agree u (y u) (mem_closedBall_iff_norm.mpr (h_in u hu)))
      (by rw [hy0]; exact hx') σ ⟨hσ, le_rfl⟩
    rwa [hy0] at h
  -- The initial state is inside: the estimate on the one-point segment.
  have h_start : ‖y t - x_eq‖ < ρ₁ := by
    have h := h_est t ht t (fun _ => x)
      (isTrajectoryOn_of_subsingleton (subsingleton_Icc_of_ge le_rfl)) hx' t ⟨le_rfl, le_rfl⟩
    rw [hy0]
    exact h.trans_lt (hB x hx t t le_rfl)
  -- `y` never reaches the `ρ₁`-sphere.
  have h_inside : ∀ σ ∈ Icc t τ, ‖y σ - x_eq‖ < ρ₁ := by
    intro σ hσ
    by_contra h_out
    obtain ⟨σ', hσ', hσ'_eq, h_before⟩ := exists_first_sphere_hit
      ((hy.continuousOn ordConnected_Ici).mono Icc_subset_Ici_self) h_start hσ (not_lt.mp h_out)
    linarith [h_bound σ' h_before hσ'.1, hB x hx t σ' hσ'.1]
  exact h_bound τ (fun u hu => (h_inside u hu).le) hτ

/-- **Converse Lyapunov theorem for exponential stability.**  Let `x_eq` be an equilibrium of
`ẋ = f(t, x)`, with `f` continuously differentiable and `f(t, ·)` Lipschitz on the ball `D` of
radius `r`, uniformly in `t`.  If trajectories starting in the ball `D₀` of radius `r₀ < r / k`
obey `‖x(t) - x_eq‖ ≤ k ‖x(t₀) - x_eq‖ e^{-γ(t - t₀)}`, there is an exponential Lyapunov
function with exponent `2` on `D₀` whose gradient is `O(‖x - x_eq‖)` there.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), converse Lyapunov theorem for exponential
stability. -/
@[blueprint "thm:continuousSystem-exists-quadraticLyapunov-of-exponentialEstimate"
  (title := "Converse Lyapunov theorem for exponential stability")
  (statement := /-- Let $x_{\mathrm{eq}}$ be an equilibrium of $\dot x = f(t, x)$ on
    $\mathbb{R}^n$, $f(t, x_{\mathrm{eq}}) = 0$ for all $t$, with $f$ continuously
    differentiable on $\mathbb{R} \times D$, $D = \{x : \|x - x_{\mathrm{eq}}\| < r\}$, and
    $f(t, \cdot)$ $L$-Lipschitz on $D$ for all $t$ (for $C^1$ $f$, equivalently
    $\|\partial f / \partial x\| \le L$ there).  Let
    $k, \gamma, r_0 > 0$ with $r_0 < r / k$, $D_0 = \{x : \|x - x_{\mathrm{eq}}\| < r_0\}$, and
    suppose every trajectory on a segment $[t_0, t_1]$, $t_0 \ge 0$, with
    $x(t_0) \in D_0$ satisfies
    \[
      \|x(t) - x_{\mathrm{eq}}\| \le k\,\|x(t_0) - x_{\mathrm{eq}}\|\,e^{-\gamma (t - t_0)}
      \qquad \forall\, t \in [t_0, t_1].
    \]
    Then there is an exponential Lyapunov function $V$ with exponent $2$ on $D_0$
    (\cref{def:continuousSystem-isExponentialLyapunovFunction}), that is, with
    \[
      c_1 \|x - x_{\mathrm{eq}}\|^2 \le V(t, x) \le c_2 \|x - x_{\mathrm{eq}}\|^2, \qquad
      \frac{\partial V}{\partial t} + \frac{\partial V}{\partial x} f(t, x)
        \le -c_3 \|x - x_{\mathrm{eq}}\|^2
    \]
    for $t \ge 0$ and $x \in D_0$, and $c_4 > 0$ with
    $\|\partial V / \partial x\| \le c_4 \|x - x_{\mathrm{eq}}\|$ there.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), converse Lyapunov theorem for
    exponential stability.  Differences:
    \begin{itemize} \item $f$ is $C^1$ and Lipschitz for all $t \in \mathbb{R}$, not only
    $t \ge 0$: differentiability of $V$ at $t = 0$ involves solutions from negative initial
    times. \item The Lipschitz bound replaces Khalil's equivalent Jacobian bound. \item The
    estimate is assumed on (Carath\'eodory) trajectory segments. \item $V$ is differentiable and
    locally Lipschitz rather than $C^1$. \end{itemize} -/)
  (proof := /-- Cut the field off outside the ball: with $\chi$ a smooth bump equal to $1$ on the
    ball of radius $\rho_1$, $k r_0 < \rho_1 < r$, and vanishing near the sphere of radius $r$,
    $\tilde f = \chi f$ is $C^1$ and globally Lipschitz in $x$, uniformly in $t$, and agrees
    with $f$ on the $\rho_1$-ball.  A solution of $\tilde f$ from $D_0$ never reaches the
    $\rho_1$-sphere: up to the first time it would, it is a solution of $f$, so Khalil's
    estimate keeps it within $k r_0 < \rho_1$.  It is therefore a solution of $f$, and obeys the
    estimate for all time.  The construction of
    \cref{thm:continuousSystem-exists-quadraticLyapunov-of-globallyExponentiallyStable}, run for
    $\tilde f$ from $D_0$, gives $V$; on $D_0$, where $\tilde f = f$, its derivative along
    $\tilde f$ is its derivative along $f$. -/)]
theorem exists_quadraticLyapunov_of_exponentialEstimate {s : ContinuousSystem E Unit Y}
    {x_eq : E} {r k γ r₀ : ℝ}
    (h_eq : ∀ t : ℝ, s.F t x_eq () = 0)
    (hf : ContDiffOn ℝ 1 (Function.uncurry (s.vectorField fun _ => ())) (univ ×ˢ ball x_eq r))
    (h_lip : ∃ L : ℝ≥0, ∀ t : ℝ, LipschitzOnWith L (fun x => s.F t x ()) (ball x_eq r))
    (hk : 0 < k) (hγ : 0 < γ) (hr₀ : 0 < r₀) (hr₀r : r₀ < r / k)
    (h_exp : ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ (t₁ : ℝ) (x : ℝ → E),
      s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ t₁) → ‖x t₀ - x_eq‖ < r₀ →
        ∀ t ∈ Icc t₀ t₁, ‖x t - x_eq‖ ≤ k * ‖x t₀ - x_eq‖ * Real.exp (-γ * (t - t₀))) :
    ∃ V : ℝ → E → ℝ, s.IsExponentialLyapunovFunction V x_eq (ball x_eq r₀) 2 ∧
      ∃ c₄ > 0, ∀ t : ℝ, 0 ≤ t → ∀ x ∈ ball x_eq r₀, ‖fderiv ℝ (V t) x‖ ≤ c₄ * ‖x - x_eq‖ := by
  obtain ⟨L, hL⟩ := h_lip
  have hkr₀ : k * r₀ < r := by rw [lt_div_iff₀ hk] at hr₀r; linarith
  -- Step 1. The cut-off field `fχ`, equal to `f` on the ball of radius `ρ₁ ∈ (k r₀, r)`.
  set ρ₁ := (k * r₀ + r) / 2 with hρ₁_def
  have hρ₁ : k * r₀ < ρ₁ := by rw [hρ₁_def]; linarith
  obtain ⟨fχ, hfχ, ⟨L', hfχ_lip⟩, -, hfχ_eq, h_agree⟩ := exists_cutoff (ρ₁ := ρ₁)
    ((by positivity : 0 < k * r₀).trans hρ₁) (by rw [hρ₁_def]; linarith) h_eq hf hL
  -- Step 2. Starting in `D₀`, the estimate stays below `k r₀ < ρ₁`, so solutions of `fχ` obey it.
  set sχ : ContinuousSystem E Unit Unit := autonomous fχ fun _ _ => ()
  have h_exp' := estimate_of_cutoff (sχ := sχ) h_agree
    (B := fun x t τ => k * ‖x - x_eq‖ * Real.exp (-γ * (τ - t)))
    (fun x hx t τ hτ =>
      calc k * ‖x - x_eq‖ * Real.exp (-γ * (τ - t))
          ≤ k * ‖x - x_eq‖ := mul_le_of_le_one_right (by positivity)
            (Real.exp_le_one_iff.mpr (by nlinarith))
        _ < k * r₀ := mul_lt_mul_of_pos_left (mem_ball_iff_norm.mp hx) hk
        _ < ρ₁ := hρ₁) h_exp
  -- `D₀` lies inside the `ρ₁`-ball: the estimate on a one-point segment.
  have h_small : ∀ x ∈ ball x_eq r₀, ‖x - x_eq‖ < ρ₁ := fun x hx => by
    have h := h_exp 0 le_rfl 0 (fun _ => x)
      (isTrajectoryOn_of_subsingleton (subsingleton_Icc_of_ge le_rfl))
      (mem_ball_iff_norm.mp hx) 0 ⟨le_rfl, le_rfl⟩
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at h
    calc ‖x - x_eq‖ ≤ k * ‖x - x_eq‖ := h
      _ < k * r₀ := mul_lt_mul_of_pos_left (mem_ball_iff_norm.mp hx) hk
      _ < ρ₁ := hρ₁
  -- Step 3. The construction for the cut-off system; on `D₀` its `V̇` is that of `f`.
  obtain ⟨-, hφχ⟩ := flow_spec (s := sχ)
    (isForwardComplete_of_lipschitz hfχ.continuous hfχ_lip)
    (hasUniqueSolutions_of_lipschitz hfχ_lip)
  obtain ⟨V, hV_diff, hV_lip, c₁, hc₁, c₂, hc₂, c₄, hc₄, hV⟩ :=
    exists_quadraticLyapunov_of_estimateOn (s := sχ) hfχ hfχ_lip hfχ_eq isOpen_ball hk hγ
      fun t ht x hx τ hτ => h_exp' t ht x hx _ (stateTransitionMap_self t x) (hφχ (t, x)) τ hτ
  refine ⟨V, ⟨mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x_eq hr₀), fun t _ x _ => hV_diff t x,
    hV_lip.locallyLipschitzOn, two_pos, c₁, hc₁, c₂, hc₂, 1 / 2, by norm_num,
    fun t ht x hx => ?_⟩, c₄, hc₄, fun t ht x hx => (hV t ht x hx).2.2.2⟩
  obtain ⟨h_lower, h_upper, h_lie, -⟩ := hV t ht x hx
  rw [Real.rpow_two]
  refine ⟨h_lower, h_upper, ?_⟩
  change fderiv ℝ (Function.uncurry V) (t, x) (1, s.F t x ()) ≤ _
  rw [← h_agree t x (mem_closedBall_iff_norm.mpr (h_small x hx).le)]
  exact h_lie

/-- **Converse Lyapunov theorem for global exponential stability**: if `f` is continuously
differentiable and `f(t, ·)` is `L`-Lipschitz on `E` for every `t`, and `x_eq` is globally
exponentially stable, there is an exponential Lyapunov function with exponent `2` on all of `E`
whose gradient is `O(‖x - x_eq‖)`.

The function is Khalil's `V(t, x) = ∫_t^{t+δ} ‖φ(τ; t, x) - x_eq‖² dτ`, written as
`∫₀^δ ‖φ(t + σ; t, x) - x_eq‖² dσ` so that the limits do not move.  Khalil asks for a bounded
Jacobian; the proof only uses `L` as a Lipschitz constant, so that is the hypothesis here (for `C¹`
`f` the two are equivalent).  It is asked for every `t ∈ ℝ`, not only `t ≥ 0`: differentiability of
`V` at `t = 0` involves solutions from slightly negative initial times.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), converse Lyapunov theorem for exponential
stability, global case. -/
@[blueprint "thm:continuousSystem-exists-quadraticLyapunov-of-globallyExponentiallyStable"
  (title := "Converse Lyapunov theorem for global exponential stability")
  (statement := /-- Let $x_{\mathrm{eq}}$ be an equilibrium of $\dot x = f(t, x)$ on
    $\mathbb{R}^n$, with $f$ continuously differentiable on $\mathbb{R} \times \mathbb{R}^n$ and
    $f(t, \cdot)$ $L$-Lipschitz for every $t \in \mathbb{R}$ (for $C^1$ $f$, equivalently
    $\|\partial f / \partial x\| \le L$).  If
    $x_{\mathrm{eq}}$ is globally exponentially stable
    (\cref{def:continuousSystem-globallyExponentiallyStable}), there is an exponential Lyapunov
    function $V$ with exponent $2$ on $\mathbb{R}^n$
    (\cref{def:continuousSystem-isExponentialLyapunovFunction}) and $c_4 > 0$ with
    $\|\partial V / \partial x\| \le c_4 \|x - x_{\mathrm{eq}}\|$ for all $t \ge 0$ and
    $x \in \mathbb{R}^n$.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), converse Lyapunov theorem for
    exponential stability, global case.
    Differences: \begin{itemize} \item The Lipschitz bound replaces Khalil's equivalent Jacobian
    bound, and is asked for all $t \in \mathbb{R}$: differentiability of $V$ at $t = 0$ involves
    solutions from negative initial times.
    \item The constants are $c_1 = \delta e^{-2L\delta}$, $c_2 = \delta k^2$ and
    $c_4 = 2k\delta e^{L\delta}$, cruder than Khalil's. \end{itemize} -/)
  (proof := /-- Solutions $\phi(\tau; t, x)$ exist from every $(t, x)$, since $f$ is globally
    Lipschitz in $x$.  Let $V(t, x) = \int_0^\delta \|\phi(t + \sigma; t, x) -
    x_{\mathrm{eq}}\|^2\,d\sigma$ with $\delta = \ln(2k^2 + 1)/(2\gamma)$.  The exponential
    estimate and the lower bound $\|\phi(\tau) - x_{\mathrm{eq}}\|^2 \ge e^{-2L(\tau - t)}
    \|x - x_{\mathrm{eq}}\|^2$ sandwich $V$.  $V$ is differentiable: appending time to the state,
    solutions are differentiable in their initial data, with derivative the solution of the
    variational equation (Khalil, sensitivity equations), and locally Lipschitz in it, so the
    integral can be differentiated under the integral sign.  Along a solution, uniqueness gives
    $V = \int_h^{h+\delta}\|\phi(t + \sigma) - x_{\mathrm{eq}}\|^2 d\sigma$, so
    $\dot V = \|\phi(t + \delta) - x_{\mathrm{eq}}\|^2 - \|x - x_{\mathrm{eq}}\|^2 \le
    (k^2 e^{-2\gamma\delta} - 1)\|x - x_{\mathrm{eq}}\|^2 \le -\tfrac12\|x - x_{\mathrm{eq}}\|^2$.
    Finally, solutions from nearby states separate at most like $e^{L\sigma}$, which makes
    $V(t, \cdot)$ locally Lipschitz with constant $\approx 2k\delta e^{L\delta}
    \|x - x_{\mathrm{eq}}\|$; the same separation bound in $(t, x)$ makes $V$ locally Lipschitz
    in $(t, x)$. -/)]
theorem exists_quadraticLyapunov_of_globallyExponentiallyStable
    {s : ContinuousSystem E Unit Y} {x_eq : E}
    (h_eq : ∀ t : ℝ, s.F t x_eq () = 0)
    (hf : ContDiff ℝ 1 (Function.uncurry (s.vectorField fun _ => ())))
    (h_lip : ∃ L : ℝ≥0, ∀ t : ℝ, LipschitzWith L (fun x => s.F t x ()))
    (h_ges : s.GloballyExponentiallyStable x_eq) :
    ∃ V : ℝ → E → ℝ, s.IsExponentialLyapunovFunction V x_eq univ 2 ∧
      ∃ c₄ > 0, ∀ t : ℝ, 0 ≤ t → ∀ x : E, ‖fderiv ℝ (V t) x‖ ≤ c₄ * ‖x - x_eq‖ := by
  obtain ⟨L, hf_lip⟩ := h_lip
  obtain ⟨k, hk, γ, hγ, h_exp⟩ := h_ges
  obtain ⟨-, hφ⟩ := flow_spec (s := s) (isForwardComplete_of_lipschitz hf.continuous hf_lip)
    (hasUniqueSolutions_of_lipschitz hf_lip)
  obtain ⟨V, hV_diff, hV_lip, c₁, hc₁, c₂, hc₂, c₄, hc₄, hV⟩ :=
    exists_quadraticLyapunov_of_estimateOn hf hf_lip h_eq isOpen_univ hk hγ
      fun t ht x _ τ hτ => by
        have h := h_exp t ht τ (flow s (t, x)) ((hφ (t, x)).mono Icc_subset_Ici_self) trivial
          τ ⟨hτ, le_rfl⟩
        rwa [show flow s (t, x) t = x from stateTransitionMap_self t x] at h
  refine ⟨V, ⟨univ_mem, fun t _ x _ => hV_diff t x, hV_lip.locallyLipschitzOn, two_pos, c₁, hc₁,
    c₂, hc₂, 1 / 2, by norm_num, fun t ht x hx => ?_⟩, c₄, hc₄,
    fun t ht x => (hV t ht x (mem_univ x)).2.2.2⟩
  obtain ⟨h_lower, h_upper, h_lie, -⟩ := hV t ht x hx
  rw [Real.rpow_two]
  exact ⟨h_lower, h_upper, h_lie⟩

/-! ## Uniform asymptotic stability -/

open MeasureTheory

/-- **The rate fed to Massera's lemma.**  `ĝ(σ) = β(r₀, max(σ - 1, 0)) + r₀ e^{1 - σ}`: it
dominates `β(ρ, σ')` for `ρ ≤ r₀` and `σ' ≥ max(σ - 1, 0)` (solutions started up to one time unit
early), it is at least `r₀` for `σ ≤ 1`, and it is positive, continuous and strictly decreasing
to `0`. -/
private noncomputable def klRate {a : ℝ} (β : ClassKL a) (r₀ σ : ℝ) : ℝ :=
  β.toFun r₀ (max (σ - 1) 0) + r₀ * Real.exp (1 - σ)

private lemma klRate_spec {a r₀ : ℝ} (β : ClassKL a) (hr₀ : 0 < r₀) (hr₀a : r₀ < a) :
    (∀ σ, 0 < klRate β r₀ σ) ∧ Continuous (klRate β r₀) ∧ StrictAnti (klRate β r₀) ∧
      Tendsto (klRate β r₀) atTop (nhds 0) ∧
      (∀ ρ ∈ Icc 0 r₀, ∀ σ σ', 0 ≤ σ' → max (σ - 1) 0 ≤ σ' → β.toFun ρ σ' ≤ klRate β r₀ σ) ∧
      ∀ σ, σ ≤ 1 → r₀ ≤ klRate β r₀ σ := by
  have hr₀_mem : r₀ ∈ Ico 0 a := ⟨hr₀.le, hr₀a⟩
  have hβ_nonneg : ∀ σ, 0 ≤ β.toFun r₀ (max (σ - 1) 0) := fun σ =>
    β.nonneg r₀ hr₀_mem _ (le_max_right _ _)
  refine ⟨fun σ => add_pos_of_nonneg_of_pos (hβ_nonneg σ) (by positivity), ?_, ?_, ?_, ?_, ?_⟩
  · exact (β.continuous.comp_continuous (continuous_const.prodMk
      ((continuous_id.sub continuous_const).max continuous_const))
        fun σ => ⟨hr₀_mem, mem_Ici.2 (le_max_right _ _)⟩).add
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.sub continuous_id)))
  · intro σ₁ σ₂ h
    have h_β : β.toFun r₀ (max (σ₂ - 1) 0) ≤ β.toFun r₀ (max (σ₁ - 1) 0) :=
      β.anti_s_mono hr₀_mem (mem_Ici.2 (le_max_right _ _)) (mem_Ici.2 (le_max_right _ _))
        (max_le_max (by linarith) le_rfl)
    have h_exp : r₀ * Real.exp (1 - σ₂) < r₀ * Real.exp (1 - σ₁) :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) hr₀
    exact add_lt_add_of_le_of_lt h_β h_exp
  · have h_β : Tendsto (fun σ => β.toFun r₀ (max (σ - 1) 0)) atTop (nhds 0) :=
      (β.tendsto_zero_s hr₀_mem).comp (tendsto_atTop_mono (fun σ => le_max_left _ _)
        (tendsto_atTop_add_const_right _ (-1) tendsto_id))
    have h_exp : Tendsto (fun σ => r₀ * Real.exp (1 - σ)) atTop (nhds 0) := by
      have h := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (r₀ * Real.exp 1))
      rw [mul_zero] at h
      refine h.congr fun σ => ?_
      rw [mul_assoc, ← Real.exp_add, sub_eq_add_neg]
    have h := h_β.add h_exp
    rw [add_zero] at h
    exact h
  · intro ρ hρ σ σ' hσ' h
    have hρ_mem : ρ ∈ Ico 0 a := ⟨hρ.1, hρ.2.trans_lt hr₀a⟩
    calc β.toFun ρ σ'
        ≤ β.toFun r₀ σ' := β.mono_r hρ_mem hr₀_mem hσ' hρ.2
      _ ≤ β.toFun r₀ (max (σ - 1) 0) := β.anti_s_mono hr₀_mem (mem_Ici.2 (le_max_right _ _)) hσ' h
      _ ≤ klRate β r₀ σ := le_add_of_nonneg_right (by positivity)
  · intro σ hσ
    calc r₀
        ≤ r₀ * Real.exp (1 - σ) := le_mul_of_one_le_right hr₀.le (Real.one_le_exp (by linarith))
      _ ≤ klRate β r₀ σ := le_add_of_nonneg_left (hβ_nonneg σ)

omit [FiniteDimensional ℝ E] in
/-- **Solutions from near `(t₀, x₀)` obey the rate `ĝ`**, for `t₀ ≥ 0` and `x₀ ∈ D₀`: on a small
ball around `(t₀, x₀)` every solution satisfies `‖φ(z.1 + σ) - x_eq‖ ≤ ĝ(σ)`.  From a nonnegative
initial time this is the class `KL` estimate; from a slightly negative one, the solution reaches
time `0` still inside `D₀` and obeys the estimate from there. -/
private lemma norm_flow_le_klRate [CompleteSpace E] {s : ContinuousSystem E Unit Y} {B : ℝ}
    (hf_bdd : ∀ t y, ‖s.F t y ()‖ ≤ B)
    (hfc : s.IsForwardComplete fun _ => ())
    (hu : s.HasUniqueSolutions fun _ => ()) {x_eq : E} {a r₀ : ℝ} (β : ClassKL a)
    (hr₀ : 0 < r₀) (hr₀a : r₀ < a)
    (h_KL : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ ball x_eq r₀, ∀ y : ℝ → E, y t = x →
      s.IsTrajectoryOn (fun _ => ()) y (Ici t) → ∀ τ, t ≤ τ →
        ‖y τ - x_eq‖ ≤ β.toFun ‖x - x_eq‖ (τ - t))
    {z₀ : ℝ × E} (ht₀ : 0 ≤ z₀.1) (hx₀ : z₀.2 ∈ ball x_eq r₀) :
    ∃ ε > 0, ∀ z ∈ ball z₀ ε, ∀ σ, 0 ≤ σ → ‖flow s z (z.1 + σ) - x_eq‖ ≤ klRate β r₀ σ := by
  obtain ⟨hφ0, hφ⟩ := flow_spec hfc hu
  obtain ⟨-, -, -, -, h_rate, h_rate_one⟩ := klRate_spec β hr₀ hr₀a
  have hB : 0 ≤ B := (norm_nonneg _).trans (hf_bdd 0 0)
  set ρ := ‖z₀.2 - x_eq‖
  have hρ : ρ < r₀ := mem_ball_iff_norm.mp hx₀
  set ε := min 1 ((r₀ - ρ) / (B + 2))
  have hε : 0 < ε := lt_min one_pos (div_pos (by linarith) (by linarith))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε_room : ρ + (B + 1) * ε < r₀ := by
    have h : ε * (B + 2) ≤ r₀ - ρ := (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
    nlinarith
  refine ⟨ε, hε, fun z hz σ hσ => ?_⟩
  have hz' : dist z.1 z₀.1 < ε ∧ dist z.2 z₀.2 < ε := by
    rw [mem_ball, Prod.dist_eq] at hz; exact max_lt_iff.1 hz
  have ht : z₀.1 - ε < z.1 := by have := hz'.1; rw [Real.dist_eq, abs_lt] at this; linarith
  have hx : ‖z.2 - x_eq‖ < ρ + ε :=
    calc ‖z.2 - x_eq‖
        ≤ ‖z.2 - z₀.2‖ + ρ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε + ρ := by rw [← dist_eq_norm]; linarith [hz'.2]
      _ = ρ + ε := add_comm _ _
  have hx_r₀ : ‖z.2 - x_eq‖ < r₀ := by nlinarith
  have h_speed := fun {τ : ℝ} (h : z.1 ≤ τ) =>
    (hφ z).norm_sub_le h (fun _ hτ => hτ.1) fun _ _ => hf_bdd _ _
  rcases le_or_gt 0 z.1 with hz1 | hz1
  · -- From a nonnegative initial time: the estimate itself.
    have h := h_KL z.1 hz1 z.2 (mem_ball_iff_norm.mpr hx_r₀) (flow s z) (hφ0 z) (hφ z) (z.1 + σ)
      (by linarith)
    rw [add_sub_cancel_left] at h
    exact h.trans (h_rate _ ⟨norm_nonneg _, hx_r₀.le⟩ σ σ hσ (max_le (by linarith) hσ))
  · -- From a negative initial time `z.1 > -ε`: at time `0` the solution is still in `D₀`.
    have hz1' : -ε < z.1 := by linarith
    have h_y₀ : ‖flow s z 0 - x_eq‖ < r₀ :=
      calc ‖flow s z 0 - x_eq‖
          ≤ ‖flow s z 0 - flow s z z.1‖ + ‖z.2 - x_eq‖ := by
            rw [← hφ0 z]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ B * ε + ‖z.2 - x_eq‖ := by
            gcongr
            refine (h_speed hz1.le).trans ?_
            gcongr
            linarith
        _ < r₀ := by nlinarith
    rcases le_or_gt 0 (z.1 + σ) with hτ | hτ
    · have h := h_KL 0 le_rfl (flow s z 0) (mem_ball_iff_norm.mpr h_y₀) (flow s z) rfl
        ((hφ z).mono (Ici_subset_Ici.2 hz1.le)) (z.1 + σ) hτ
      rw [sub_zero] at h
      exact h.trans (h_rate _ ⟨norm_nonneg _, h_y₀.le⟩ σ _ hτ (max_le (by linarith) hτ))
    · -- Before time `0`, within one time unit: the solution has barely moved.
      have hσ1 : σ ≤ 1 := by linarith
      calc ‖flow s z (z.1 + σ) - x_eq‖
          ≤ ‖flow s z (z.1 + σ) - flow s z z.1‖ + ‖z.2 - x_eq‖ := by
            rw [← hφ0 z]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ B * ε + ‖z.2 - x_eq‖ := by
            gcongr
            refine (h_speed (by linarith)).trans ?_
            gcongr
            linarith
        _ ≤ r₀ := by nlinarith
        _ ≤ klRate β r₀ σ := h_rate_one σ hσ1

/-- **`G(β(ρ, ·)²)` is integrable** for `ρ ≤ r₀`, dominated by `G(ĝ²)`. -/
private lemma integrableOn_comp_classKL {a r₀ : ℝ} (β : ClassKL a) (hr₀ : 0 < r₀)
    (hr₀a : r₀ < a) {G : ClassKInfty}
    (hGg_int : IntegrableOn (fun σ => G (klRate β r₀ σ ^ 2)) (Ioi 0)) {ρ : ℝ}
    (hρ : ρ ∈ Icc 0 r₀) :
    IntegrableOn (fun σ => G (β.toFun ρ σ ^ 2)) (Ioi 0) := by
  obtain ⟨-, -, -, -, hĝ_ge, -⟩ := klRate_spec β hr₀ hr₀a
  have hρ_mem : ρ ∈ Ico 0 a := ⟨hρ.1, hρ.2.trans_lt hr₀a⟩
  have hβ_cont : ContinuousOn (fun σ => β.toFun ρ σ) (Ici 0) :=
    β.continuous.comp (continuousOn_const.prodMk continuousOn_id) fun σ hσ => ⟨hρ_mem, hσ⟩
  refine Integrable.mono' hGg_int
    (((G.continuous.comp (hβ_cont.pow 2) fun σ _ => mem_Ici.2 (sq_nonneg _)).mono
      Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun σ hσ => ?_)
  have hσ' : 0 ≤ σ := le_of_lt hσ
  rw [Real.norm_of_nonneg (G.maps_to (mem_Ici.2 (sq_nonneg _)))]
  exact G.mono (sq_nonneg _) (pow_le_pow_left₀ (β.nonneg ρ hρ_mem σ hσ')
    (hĝ_ge ρ hρ σ σ hσ' (max_le (by linarith) hσ')) 2)

omit [FiniteDimensional ℝ E] in
/-- **`G(‖φ(t + σ; t, x) - x_eq‖²)` is integrable** for `t ≥ 0` and `x ∈ D₀`, dominated by
`G(β(‖x - x_eq‖, σ)²)` through the class `KL` estimate. -/
private lemma integrableOn_comp_flow [CompleteSpace E] {s : ContinuousSystem E Unit Y}
    (hfc : s.IsForwardComplete fun _ => ())
    (hu : s.HasUniqueSolutions fun _ => ()) {x_eq : E}
    {a r₀ : ℝ} (β : ClassKL a) (hr₀ : 0 < r₀) (hr₀a : r₀ < a)
    (h_KL : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ ball x_eq r₀, ∀ y : ℝ → E, y t = x →
      s.IsTrajectoryOn (fun _ => ()) y (Ici t) → ∀ τ, t ≤ τ →
        ‖y τ - x_eq‖ ≤ β.toFun ‖x - x_eq‖ (τ - t))
    {G : ClassKInfty} (hGg_int : IntegrableOn (fun σ => G (klRate β r₀ σ ^ 2)) (Ioi 0))
    {t : ℝ} (ht : 0 ≤ t) {x : E} (hx : x ∈ ball x_eq r₀) :
    IntegrableOn (fun σ => G (‖flow s (t, x) (t + σ) - x_eq‖ ^ 2)) (Ioi 0) := by
  obtain ⟨hφ0, hφ⟩ := flow_spec hfc hu
  have h_cont : ContinuousOn (fun σ => G (‖flow s (t, x) (t + σ) - x_eq‖ ^ 2)) (Ioi 0) :=
    G.continuous.comp (((((hφ (t, x)).continuousOn ordConnected_Ici).comp
      (continuousOn_const.add continuousOn_id) fun σ hσ =>
        mem_Ici.2 (le_add_of_nonneg_right (le_of_lt hσ))).sub continuousOn_const).norm.pow 2)
      fun σ _ => mem_Ici.2 (sq_nonneg _)
  refine Integrable.mono' (integrableOn_comp_classKL β hr₀ hr₀a hGg_int
      ⟨norm_nonneg _, (mem_ball_iff_norm.mp hx).le⟩)
    (h_cont.aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun σ hσ => ?_)
  have h := h_KL t ht x hx (flow s (t, x)) (hφ0 (t, x)) (hφ (t, x)) (t + σ)
    (by linarith [mem_Ioi.1 hσ])
  rw [add_sub_cancel_left] at h
  rw [Real.norm_of_nonneg (G.maps_to (mem_Ici.2 (sq_nonneg _)))]
  exact G.mono (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) h 2)

/-- **The gradient rate** `A(ρ, σ) = 2 G'(β(ρ, σ)²) β(ρ, σ) e^{Lσ}`: by the chain rule, the
state derivative of `G(‖φ(t + σ; t, x) - x_eq‖²)` is at most `A(‖x - x_eq‖, σ)`. -/
private noncomputable def gradRate {a : ℝ} (β : ClassKL a) (G' : ClassKInfty) (L : ℝ≥0)
    (ρ σ : ℝ) : ℝ :=
  2 * G' (β.toFun ρ σ ^ 2) * β.toFun ρ σ * Real.exp (L * σ)

/-- For `ρ ≤ r₀`, the gradient rate is nonnegative, dominated by `2ĝ(0) G'(ĝ²) e^{Lσ}`,
continuous, and integrable. -/
private lemma gradRate_spec {a r₀ : ℝ} (β : ClassKL a) (hr₀ : 0 < r₀) (hr₀a : r₀ < a)
    {G' : ClassKInfty} {L : ℝ≥0}
    (hG'g_int : IntegrableOn (fun σ => G' (klRate β r₀ σ ^ 2) * Real.exp (L * σ)) (Ioi 0))
    {ρ : ℝ} (hρ : ρ ∈ Icc 0 r₀) :
    (∀ σ, 0 ≤ σ → 0 ≤ gradRate β G' L ρ σ ∧
      gradRate β G' L ρ σ ≤ 2 * klRate β r₀ 0 * (G' (klRate β r₀ σ ^ 2) * Real.exp (L * σ))) ∧
    ContinuousOn (gradRate β G' L ρ) (Ici 0) ∧ IntegrableOn (gradRate β G' L ρ) (Ioi 0) := by
  obtain ⟨-, -, hĝ_anti, -, hĝ_ge, -⟩ := klRate_spec β hr₀ hr₀a
  have hρ_mem : ρ ∈ Ico 0 a := ⟨hρ.1, hρ.2.trans_lt hr₀a⟩
  have hG'_nonneg : ∀ r, 0 ≤ r → 0 ≤ G' r := fun r hr => G'.maps_to hr
  have hβ_cont : ContinuousOn (fun σ => β.toFun ρ σ) (Ici 0) :=
    β.continuous.comp (continuousOn_const.prodMk continuousOn_id) fun σ hσ => ⟨hρ_mem, hσ⟩
  have h_nonneg : ∀ σ, 0 ≤ σ → 0 ≤ gradRate β G' L ρ σ := fun σ hσ =>
    mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (hG'_nonneg _ (sq_nonneg _)))
      (β.nonneg ρ hρ_mem σ hσ)) (Real.exp_pos _).le
  have h_le : ∀ σ, 0 ≤ σ → gradRate β G' L ρ σ ≤
      2 * klRate β r₀ 0 * (G' (klRate β r₀ σ ^ 2) * Real.exp (L * σ)) := fun σ hσ => by
    have hβ_nonneg := β.nonneg ρ hρ_mem σ hσ
    have hβ : β.toFun ρ σ ≤ klRate β r₀ σ := hĝ_ge ρ hρ σ σ hσ (max_le (by linarith) hσ)
    have hG'β := G'.mono (sq_nonneg _) (pow_le_pow_left₀ hβ_nonneg hβ 2)
    calc gradRate β G' L ρ σ
        ≤ 2 * G' (klRate β r₀ σ ^ 2) * klRate β r₀ 0 * Real.exp (L * σ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hG'β two_pos.le)
            (hβ.trans (hĝ_anti.antitone hσ)) hβ_nonneg
              (mul_nonneg two_pos.le (hG'_nonneg _ (sq_nonneg _)))) (Real.exp_pos _).le
      _ = 2 * klRate β r₀ 0 * (G' (klRate β r₀ σ ^ 2) * Real.exp (L * σ)) := by ring
  have h_cont : ContinuousOn (gradRate β G' L ρ) (Ici 0) :=
    ((continuousOn_const.mul (G'.continuous.comp (hβ_cont.pow 2)
      fun σ _ => mem_Ici.2 (sq_nonneg _))).mul hβ_cont).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  refine ⟨fun σ hσ => ⟨h_nonneg σ hσ, h_le σ hσ⟩, h_cont, ?_⟩
  exact Integrable.mono' (hG'g_int.const_mul (2 * klRate β r₀ 0))
    ((h_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun σ hσ => by
      rw [Real.norm_of_nonneg (h_nonneg σ (le_of_lt hσ))]
      exact h_le σ (le_of_lt hσ))

/-- **The gradient bound is class `K`**: `α₄(ρ) = ∫_0^∞ A(ρ, σ) dσ + ρ` is a class `K` function
on `[0, r₀]` dominating `∫_0^∞ A(ρ, σ) dσ`. -/
private lemma exists_classK_ge_integral_gradRate {a r₀ : ℝ} (β : ClassKL a) (hr₀ : 0 < r₀)
    (hr₀a : r₀ < a) {G' : ClassKInfty} {L : ℝ≥0}
    (hG'g_int : IntegrableOn (fun σ => G' (klRate β r₀ σ ^ 2) * Real.exp (L * σ)) (Ioi 0)) :
    ∃ b₄ : ℝ, ∃ α₄ : ClassK r₀ b₄, ∀ ρ ∈ Icc 0 r₀,
      ∫ σ in Ioi 0, gradRate β G' L ρ σ ≤ α₄.toFun ρ := by
  have hIcc_Ico : ∀ ρ ∈ Icc 0 r₀, ρ ∈ Ico 0 a := fun ρ hρ => ⟨hρ.1, hρ.2.trans_lt hr₀a⟩
  have h_spec := fun ρ (hρ : ρ ∈ Icc 0 r₀) => gradRate_spec β hr₀ hr₀a hG'g_int hρ
  have h_mono : ∀ ρ ∈ Icc 0 r₀, ∀ ρ' ∈ Icc 0 r₀, ρ ≤ ρ' → ∀ σ, 0 ≤ σ →
      gradRate β G' L ρ σ ≤ gradRate β G' L ρ' σ := by
    intro ρ hρ ρ' hρ' h σ hσ
    have hβ_nonneg := β.nonneg ρ (hIcc_Ico ρ hρ) σ hσ
    have hβρ := β.mono_r (hIcc_Ico ρ hρ) (hIcc_Ico ρ' hρ') hσ h
    have hG'ρ := G'.mono (sq_nonneg _) (pow_le_pow_left₀ hβ_nonneg hβρ 2)
    exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hG'ρ two_pos.le)
      hβρ hβ_nonneg (mul_nonneg two_pos.le (G'.maps_to (mem_Ici.2 (sq_nonneg _)))))
        (Real.exp_pos _).le
  set α₄f : ℝ → ℝ := fun ρ => (∫ σ in Ioi 0, gradRate β G' L ρ σ) + ρ
  have hα₄_zero : α₄f 0 = 0 := by
    simp only [α₄f, add_zero]
    exact setIntegral_eq_zero_of_forall_eq_zero fun σ hσ => by
      simp [gradRate, β.map_zero_r (le_of_lt hσ)]
  have hα₄_cont : ContinuousOn α₄f (Icc 0 r₀) :=
    (continuousOn_of_dominated
      (bound := fun σ => 2 * klRate β r₀ 0 * (G' (klRate β r₀ σ ^ 2) * Real.exp (L * σ)))
      (fun ρ hρ => (((h_spec ρ hρ).2.1).mono Ioi_subset_Ici_self).aestronglyMeasurable
        measurableSet_Ioi)
      (fun ρ hρ => ae_restrict_of_forall_mem measurableSet_Ioi fun σ hσ => by
        rw [Real.norm_of_nonneg ((h_spec ρ hρ).1 σ (le_of_lt hσ)).1]
        exact ((h_spec ρ hρ).1 σ (le_of_lt hσ)).2) (hG'g_int.const_mul _)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun σ hσ => by
        have hβr : ContinuousOn (fun ρ => β.toFun ρ σ) (Icc 0 r₀) :=
          (β.continuous_r (le_of_lt hσ)).mono fun ρ hρ => hIcc_Ico ρ hρ
        exact ((continuousOn_const.mul (G'.continuous.comp (hβr.pow 2)
          fun ρ _ => mem_Ici.2 (sq_nonneg _))).mul hβr).mul continuousOn_const)).add
      continuousOn_id
  have hα₄_mono : StrictMonoOn α₄f (Icc 0 r₀) := fun ρ hρ ρ' hρ' h =>
    add_lt_add_of_le_of_lt (setIntegral_mono_on (h_spec ρ hρ).2.2 (h_spec ρ' hρ').2.2
      measurableSet_Ioi fun σ hσ => h_mono ρ hρ ρ' hρ' h.le σ (le_of_lt hσ)) h
  have hα₄_pos : 0 < α₄f r₀ := add_pos_of_nonneg_of_pos
    (setIntegral_nonneg measurableSet_Ioi fun σ hσ =>
      ((h_spec r₀ ⟨hr₀.le, le_rfl⟩).1 σ (le_of_lt hσ)).1) hr₀
  exact ⟨_, ClassK.ofStrictMono hr₀ hα₄_pos α₄f hα₄_zero rfl hα₄_cont hα₄_mono,
    fun ρ hρ => le_add_of_nonneg_right hρ.1⟩

omit [FiniteDimensional ℝ E] in
/-- **Near `(t₀, x₀)` the integrands are Lipschitz with an integrable constant**, for `t₀ ≥ 0` and
`x₀ ∈ D₀`: solutions from near `(t₀, x₀)` obey the rate `ĝ` (`norm_flow_le_klRate`) and separate
at most like `(2B + 1) e^{Lσ}` (`norm_stateTransitionMap_sub_le`), so by the mean value theorem
`z ↦ G(‖φ(z.1 + σ; z) - x_eq‖²)` is Lipschitz there with constant
`2ĝ(0)(2B + 1) G'(ĝ(σ)²) e^{Lσ}`, integrable by Massera's lemma. -/
private lemma exists_lipschitzOnWith_comp_flow [CompleteSpace E] {s : ContinuousSystem E Unit Y}
    {L : ℝ≥0} (hf_lip : ∀ t, LipschitzWith L (fun x => s.F t x ())) {B : ℝ}
    (hf_bdd : ∀ t y, ‖s.F t y ()‖ ≤ B) (hfc : s.IsForwardComplete fun _ => ()) {x_eq : E}
    {a r₀ : ℝ} (β : ClassKL a) (hr₀ : 0 < r₀) (hr₀a : r₀ < a)
    (h_KL : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ ball x_eq r₀, ∀ y : ℝ → E, y t = x →
      s.IsTrajectoryOn (fun _ => ()) y (Ici t) → ∀ τ, t ≤ τ →
        ‖y τ - x_eq‖ ≤ β.toFun ‖x - x_eq‖ (τ - t))
    {G G' : ClassKInfty} (hG : ∀ r, 0 ≤ r → HasDerivAt G (G' r) r) {z₀ : ℝ × E}
    (ht₀ : 0 ≤ z₀.1) (hx₀ : z₀.2 ∈ ball x_eq r₀) :
    ∃ ε > 0, ∀ σ ∈ Ioi (0 : ℝ), LipschitzOnWith
      (Real.nnabs (2 * klRate β r₀ 0 * (2 * B + 1) * (G' (klRate β r₀ σ ^ 2) * Real.exp (L * σ))))
      (fun z : ℝ × E => G (‖flow s z (z.1 + σ) - x_eq‖ ^ 2)) (ball z₀ ε) := by
  let ĝ := klRate β r₀
  obtain ⟨hĝ_pos, -, hĝ_anti, -, -, -⟩ := klRate_spec β hr₀ hr₀a
  have hĝ_le : ∀ σ, 0 ≤ σ → ĝ σ ≤ ĝ 0 := fun σ hσ => hĝ_anti.antitone hσ
  have hG'_nonneg : ∀ r, 0 ≤ r → 0 ≤ G' r := fun r hr => G'.maps_to hr
  have hB : 0 ≤ B := (norm_nonneg _).trans (hf_bdd 0 0)
  obtain ⟨ε, hε, h_near⟩ := norm_flow_le_klRate hf_bdd hfc (hasUniqueSolutions_of_lipschitz hf_lip)
    β hr₀ hr₀a h_KL ht₀ hx₀
  refine ⟨ε, hε, fun σ hσ => ?_⟩
  have hσ' : 0 ≤ σ := le_of_lt hσ
  refine LipschitzOnWith.of_dist_le_mul fun z hz z' hz' => ?_
  let p := flow s z (z.1 + σ) - x_eq
  let q := flow s z' (z'.1 + σ) - x_eq
  have hp : ‖p‖ ≤ ĝ σ := h_near z hz σ hσ'
  have hq : ‖q‖ ≤ ĝ σ := h_near z' hz' σ hσ'
  have hpq : ‖p - q‖ ≤ (2 * B + 1) * Real.exp (L * σ) * dist z z' := by
    rw [sub_sub_sub_cancel_right]
    exact norm_stateTransitionMap_sub_le hfc hf_lip hf_bdd z z' hσ'
  rw [Real.coe_nnabs, abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (hĝ_pos 0).le)
    (by linarith)) (mul_nonneg (hG'_nonneg _ (sq_nonneg _)) (Real.exp_pos _).le)), Real.dist_eq]
  calc |G (‖p‖ ^ 2) - G (‖q‖ ^ 2)|
      ≤ G' (ĝ σ ^ 2) * |‖p‖ ^ 2 - ‖q‖ ^ 2| := by
        -- The mean value bound: on `[0, ĝ(σ)²]`, `G' ≤ G'(ĝ(σ)²)`.
        simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := G.toFun) (f' := G'.toFun) (s := Icc 0 (ĝ σ ^ 2))
          (fun r hr => (hG r hr.1).hasDerivWithinAt)
          (fun r hr => by
            rw [Real.norm_eq_abs, abs_of_nonneg (G'.maps_to hr.1)]
            exact G'.mono hr.1 hr.2)
          (convex_Icc 0 _) ⟨sq_nonneg ‖q‖, pow_le_pow_left₀ (norm_nonneg _) hq 2⟩
          ⟨sq_nonneg ‖p‖, pow_le_pow_left₀ (norm_nonneg _) hp 2⟩
    _ ≤ G' (ĝ σ ^ 2) * ((‖p‖ + ‖q‖) * ‖p - q‖) :=
        mul_le_mul_of_nonneg_left (abs_norm_sq_sub_norm_sq_le p q)
          (hG'_nonneg _ (sq_nonneg _))
    _ ≤ G' (ĝ σ ^ 2) * ((ĝ 0 + ĝ 0) * ((2 * B + 1) * Real.exp (L * σ) * dist z z')) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (add_le_add (hp.trans (hĝ_le σ hσ'))
          (hq.trans (hĝ_le σ hσ'))) hpq (norm_nonneg _)
            (add_nonneg (hĝ_pos 0).le (hĝ_pos 0).le)) (hG'_nonneg _ (sq_nonneg _))
    _ = 2 * ĝ 0 * (2 * B + 1) * (G' (ĝ σ ^ 2) * Real.exp (L * σ)) * dist z z' := by ring

/-- **Differentiation under the integral sign.**  At `t ≥ 0` and `x ∈ D₀`,
`(t, x) ↦ ∫_0^∞ G(‖φ(t + σ; t, x) - x_eq‖²) dσ` has a derivative whose state part is at most
`∫_0^∞ A(‖x - x_eq‖, σ) dσ` (`gradRate`).  Near `(t, x)`, solutions obey the rate `ĝ`
(`norm_flow_le_klRate`) and separate at most like `(2B + 1) e^{Lσ}`
(`norm_stateTransitionMap_sub_le`),
so the integrands are Lipschitz with the constant `2ĝ(0)(2B + 1) G'(ĝ²) e^{Lσ}`, integrable by
Massera's lemma.  In the state alone they separate like `e^{Lσ}`
(`dist_stateTransitionMap_le`). -/
private lemma hasFDerivAt_integral_comp_flow {s : ContinuousSystem E Unit Y}
    (hf : ContDiff ℝ 1 (Function.uncurry (s.vectorField fun _ => ()))) {L : ℝ≥0}
    (hf_lip : ∀ t, LipschitzWith L (fun x => s.F t x ())) {B : ℝ} (hf_bdd : ∀ t y, ‖s.F t y ()‖ ≤ B)
    (hfc : s.IsForwardComplete fun _ => ())
    (hu : s.HasUniqueSolutions fun _ => ()) {x_eq : E} {a r₀ : ℝ} (β : ClassKL a)
    (hr₀ : 0 < r₀) (hr₀a : r₀ < a)
    (h_KL : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ ball x_eq r₀, ∀ y : ℝ → E, y t = x →
      s.IsTrajectoryOn (fun _ => ()) y (Ici t) → ∀ τ, t ≤ τ →
        ‖y τ - x_eq‖ ≤ β.toFun ‖x - x_eq‖ (τ - t))
    {G G' : ClassKInfty} (hG : ∀ r, 0 ≤ r → HasDerivAt G (G' r) r)
    (hGg_int : IntegrableOn (fun σ => G (klRate β r₀ σ ^ 2)) (Ioi 0))
    (hG'g_int : IntegrableOn (fun σ => G' (klRate β r₀ σ ^ 2) * Real.exp (L * σ)) (Ioi 0))
    {t : ℝ} (ht : 0 ≤ t) {x : E} (hx : x ∈ ball x_eq r₀) :
    ∃ V' : (ℝ × E) →L[ℝ] ℝ, HasFDerivAt (Function.uncurry fun t x =>
        ∫ σ in Ioi 0, G (‖flow s (t, x) (t + σ) - x_eq‖ ^ 2)) V' (t, x) ∧
      ‖V'.comp (ContinuousLinearMap.inr ℝ ℝ E)‖ ≤
        ∫ σ in Ioi 0, gradRate β G' L ‖x - x_eq‖ σ := by
  obtain ⟨hφ0, hφ⟩ := flow_spec hfc hu
  have hφc := fun p : ℝ × E => isIntegralCurveOn_stateTransitionMap_Ici hf.continuous hfc hu p.1 p.2
  let ĝ := klRate β r₀
  have hG'_nonneg : ∀ r, 0 ≤ r → 0 ≤ G' r := fun r hr => G'.maps_to hr
  -- The derivative of `y ↦ G(‖y - x_eq‖²)`, by the chain rule:
  -- `D(y) = G'(‖y - x_eq‖²) • 2⟪y - x_eq, ·⟫`.
  let D : E → E →L[ℝ] ℝ := fun y => G' (‖y - x_eq‖ ^ 2) • 2 • innerSL ℝ (y - x_eq)
  have hD : ∀ y, HasFDerivAt (fun y => G (‖y - x_eq‖ ^ 2)) (D y) y := fun y =>
    ((hG _ (sq_nonneg _)).comp_hasFDerivAt y
      ((hasFDerivAt_id y).sub_const x_eq).norm_sq).congr_fderiv (by simp [D])
  have hD_cont : Continuous D :=
    (G'.continuous.comp_continuous ((continuous_id.sub continuous_const).norm.pow 2)
      fun y => mem_Ici.2 (sq_nonneg _)).smul
      (((innerSL ℝ).continuous.comp (continuous_id.sub continuous_const)).const_smul 2)
  have hD_norm : ∀ y, ‖D y‖ = 2 * G' (‖y - x_eq‖ ^ 2) * ‖y - x_eq‖ := fun y => by
    rw [norm_smul, RCLike.norm_nsmul ℝ, innerSL_apply_norm,
      Real.norm_of_nonneg (hG'_nonneg _ (sq_nonneg _)), nsmul_eq_mul]
    push_cast
    ring
  -- The integrand `F(z, σ) = G(‖φ(z.1 + σ; z) - x_eq‖²)`.
  let u : ℝ × E → ℝ → E := fun z σ => flow s z (z.1 + σ)
  let F : ℝ × E → ℝ → ℝ := fun z σ => G (‖u z σ - x_eq‖ ^ 2)
  have hu_cont : ∀ z, ContinuousOn (u z) (Ici 0) := fun z =>
    ((hφ z).continuousOn ordConnected_Ici).comp (continuousOn_const.add continuousOn_id)
      fun σ hσ => mem_Ici.2 (le_add_of_nonneg_right hσ)
  have hF_meas : ∀ z, AEStronglyMeasurable (F z) (volume.restrict (Ioi 0)) := fun z =>
    ((G.continuous.comp (((hu_cont z).sub continuousOn_const).norm.pow 2)
      fun σ _ => mem_Ici.2 (sq_nonneg _)).mono Ioi_subset_Ici_self).aestronglyMeasurable
        measurableSet_Ioi
  -- Each integrand is differentiable in the initial data, with derivative continuous in `σ`.
  have h_u_diff : ∀ z₀ σ, 0 ≤ σ →
      HasFDerivAt (fun z => u z σ) (fderiv ℝ (fun z => u z σ) z₀) z₀ := fun z₀ σ hσ => by
    obtain ⟨⟨Φ, -, hΦ⟩, -⟩ := exists_hasFDerivAt_flow (f := fun t x => s.F t x ()) hf hφ0 hφc hσ z₀
    exact (hasFDerivAt_snd.comp z₀ (hΦ σ ⟨hσ, le_rfl⟩)).differentiableAt.hasFDerivAt
  let F' : ℝ × E → ℝ → (ℝ × E) →L[ℝ] ℝ := fun z₀ σ =>
    (D (u z₀ σ)).comp (fderiv ℝ (fun z => u z σ) z₀)
  have hF_deriv : ∀ z₀ σ, 0 ≤ σ → HasFDerivAt (fun z => F z σ) (F' z₀ σ) z₀ :=
    fun z₀ σ hσ => HasFDerivAt.comp (g := fun y => G (‖y - x_eq‖ ^ 2)) z₀ (hD (u z₀ σ))
      (h_u_diff z₀ σ hσ)
  have hDu_cont : ∀ z₀, ContinuousOn (fun σ => fderiv ℝ (fun z => u z σ) z₀) (Ioi 0) := by
    intro z₀ σ₀ hσ₀
    obtain ⟨⟨Φ, hΦ_cont, hΦ⟩, -⟩ :=
      exists_hasFDerivAt_flow (f := fun t x => s.F t x ()) hf hφ0 hφc (δ := σ₀ + 1)
        (by linarith [mem_Ioi.1 hσ₀]) z₀
    have h_at : ContinuousAt (fun σ => (ContinuousLinearMap.snd ℝ ℝ E).comp (Φ σ)) σ₀ :=
      (continuousOn_const.clm_comp hΦ_cont).continuousAt (Icc_mem_nhds hσ₀ (lt_add_one σ₀))
    refine (h_at.congr ?_).continuousWithinAt
    filter_upwards [Ioo_mem_nhds (mem_Ioi.1 hσ₀) (lt_add_one σ₀)] with σ hσ
    exact ((hasFDerivAt_snd.comp z₀ (hΦ σ ⟨hσ.1.le, hσ.2.le⟩)).fderiv).symm
  have hF'_cont : ∀ z₀, ContinuousOn (F' z₀) (Ioi 0) := fun z₀ =>
    (hD_cont.comp_continuousOn ((hu_cont z₀).mono Ioi_subset_Ici_self)).clm_comp (hDu_cont z₀)
  -- Near `(t, x)`, the integrands are Lipschitz with an integrable constant: Massera's bound.
  let bound : ℝ → ℝ := fun σ => 2 * ĝ 0 * (2 * B + 1) * (G' (ĝ σ ^ 2) * Real.exp (L * σ))
  obtain ⟨ε, hε, h_lip⟩ := exists_lipschitzOnWith_comp_flow hf_lip hf_bdd hfc β hr₀ hr₀a h_KL hG
    (z₀ := (t, x)) ht hx
  obtain ⟨hF'_int, h_deriv⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip
    (μ := volume.restrict (Ioi 0)) (F := F) (F' := F' (t, x)) (x₀ := (t, x)) (bound := bound)
    (ball_mem_nhds (t, x) hε) (Eventually.of_forall hF_meas)
    (integrableOn_comp_flow hfc hu β hr₀ hr₀a h_KL hGg_int ht hx)
    ((hF'_cont (t, x)).aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi h_lip) (hG'g_int.const_mul _)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun σ hσ => hF_deriv (t, x) σ (le_of_lt hσ))
  refine ⟨_, h_deriv, ?_⟩
  -- The state part: restriction to state directions, as a continuous linear map.
  let Rc : ((ℝ × E) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (ℝ × E) ℝ).flip (ContinuousLinearMap.inr ℝ ℝ E)
  have hRc : ∀ T, Rc T = T.comp (ContinuousLinearMap.inr ℝ ℝ E) := fun T => rfl
  have h_pt : ∀ σ ∈ Ioi (0 : ℝ), ‖Rc (F' (t, x) σ)‖ ≤ gradRate β G' L ‖x - x_eq‖ σ := by
    intro σ hσ
    have hσ' : 0 ≤ σ := le_of_lt hσ
    -- `y ↦ φ(t + σ; t, y)` is `e^{Lσ}`-Lipschitz (Gronwall).
    have h_lipx : LipschitzWith (Real.toNNReal (Real.exp (L * σ))) (fun y => u (t, y) σ) :=
      LipschitzWith.of_dist_le_mul fun y y' => by
        rw [Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm]
        have h := dist_stateTransitionMap_le hfc hf_lip (le_add_of_nonneg_right (a := t) hσ') y y'
        rwa [add_sub_cancel_left] at h
    have h_comp : Rc (F' (t, x) σ) =
        (D (u (t, x) σ)).comp (fderiv ℝ (fun y => u (t, y) σ) x) := by
      rw [hRc]
      simp only [F', ContinuousLinearMap.comp_assoc]
      congr 1
      exact (fderiv_eq_fderiv_uncurry_comp_inr (V := fun t' y => u (t', y) σ)
        (h_u_diff (t, x) σ hσ').differentiableAt).symm
    have hu : ‖u (t, x) σ - x_eq‖ ≤ β.toFun ‖x - x_eq‖ σ := by
      have h := h_KL t ht x hx (flow s (t, x)) (hφ0 (t, x)) (hφ (t, x)) (t + σ) (by linarith)
      rwa [add_sub_cancel_left] at h
    have hG'u := G'.mono (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hu 2)
    rw [h_comp]
    calc ‖(D (u (t, x) σ)).comp (fderiv ℝ (fun y => u (t, y) σ) x)‖
        ≤ ‖D (u (t, x) σ)‖ * ‖fderiv ℝ (fun y => u (t, y) σ) x‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (2 * G' (‖u (t, x) σ - x_eq‖ ^ 2) * ‖u (t, x) σ - x_eq‖) * Real.exp (L * σ) := by
          refine mul_le_mul (hD_norm _).le ?_ (norm_nonneg _)
            (mul_nonneg (mul_nonneg two_pos.le (hG'_nonneg _ (sq_nonneg _))) (norm_nonneg _))
          have h := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) h_lipx
          rwa [Real.coe_toNNReal _ (Real.exp_pos _).le] at h
      _ ≤ gradRate β G' L ‖x - x_eq‖ σ :=
          mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hG'u two_pos.le)
            hu (norm_nonneg _) (mul_nonneg two_pos.le (hG'_nonneg _ (sq_nonneg _))))
              (Real.exp_pos _).le
  calc ‖(∫ σ in Ioi 0, F' (t, x) σ).comp (ContinuousLinearMap.inr ℝ ℝ E)‖
      = ‖∫ σ in Ioi 0, Rc (F' (t, x) σ)‖ := by rw [Rc.integral_comp_comm hF'_int, hRc]
    _ ≤ ∫ σ in Ioi 0, gradRate β G' L ‖x - x_eq‖ σ := norm_integral_le_of_norm_le
        (gradRate_spec β hr₀ hr₀a hG'g_int
          ⟨norm_nonneg _, (mem_ball_iff_norm.mp hx).le⟩).2.2
        (ae_restrict_of_forall_mem measurableSet_Ioi h_pt)

omit [FiniteDimensional ℝ E] in
/-- **The integral along solutions is locally Lipschitz** on `[0, ∞) × D₀`: near each point the
integrands `G(‖φ(z.1 + σ; z) - x_eq‖²)` are Lipschitz in `z` with an integrable constant
(`exists_lipschitzOnWith_comp_flow`), and integrable, so their integral is Lipschitz there. -/
private lemma locallyLipschitzOn_integral_comp_flow [CompleteSpace E]
    {s : ContinuousSystem E Unit Y} {L : ℝ≥0} (hf_lip : ∀ t, LipschitzWith L (fun x => s.F t x ()))
    {B : ℝ} (hf_bdd : ∀ t y, ‖s.F t y ()‖ ≤ B) (hfc : s.IsForwardComplete fun _ => ())
    {x_eq : E} {a r₀ : ℝ} (β : ClassKL a) (hr₀ : 0 < r₀) (hr₀a : r₀ < a)
    (h_KL : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ ball x_eq r₀, ∀ y : ℝ → E, y t = x →
      s.IsTrajectoryOn (fun _ => ()) y (Ici t) → ∀ τ, t ≤ τ →
        ‖y τ - x_eq‖ ≤ β.toFun ‖x - x_eq‖ (τ - t))
    {G G' : ClassKInfty} (hG : ∀ r, 0 ≤ r → HasDerivAt G (G' r) r)
    (hGg_int : IntegrableOn (fun σ => G (klRate β r₀ σ ^ 2)) (Ioi 0))
    (hG'g_int : IntegrableOn (fun σ => G' (klRate β r₀ σ ^ 2) * Real.exp (L * σ)) (Ioi 0)) :
    LocallyLipschitzOn (Ici 0 ×ˢ ball x_eq r₀)
      (fun z : ℝ × E => ∫ σ in Ioi 0, G (‖flow s z (z.1 + σ) - x_eq‖ ^ 2)) := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  have hu := hasUniqueSolutions_of_lipschitz hf_lip
  obtain ⟨ε, hε, h_lip⟩ := exists_lipschitzOnWith_comp_flow hf_lip hf_bdd hfc β hr₀ hr₀a h_KL hG
    (z₀ := (t, x)) ht hx
  set bound : ℝ → ℝ := fun σ =>
    2 * klRate β r₀ 0 * (2 * B + 1) * (G' (klRate β r₀ σ ^ 2) * Real.exp (L * σ))
  have hbound_int : IntegrableOn (fun σ => |bound σ|) (Ioi 0) := (hG'g_int.const_mul _).abs
  set F : ℝ × E → ℝ → ℝ := fun z σ => G (‖flow s z (z.1 + σ) - x_eq‖ ^ 2)
  have hF_dist : ∀ σ ∈ Ioi (0 : ℝ), ∀ z ∈ ball (t, x) ε, ∀ z' ∈ ball (t, x) ε,
      ‖F z σ - F z' σ‖ ≤ |bound σ| * dist z z' := fun σ hσ z hz z' hz' => by
    rw [← dist_eq_norm, ← Real.coe_nnabs]
    exact (h_lip σ hσ).dist_le_mul z hz z' hz'
  -- Each integrand near `(t, x)` is integrable, within `ε |bound|` of the one at `(t, x)`.
  have h_int : ∀ z ∈ ball (t, x) ε, IntegrableOn (F z) (Ioi 0) := fun z hz => by
    have hu_cont : ContinuousOn (fun σ => flow s z (z.1 + σ)) (Ioi 0) :=
      (((flow_spec hfc hu).2 z).continuousOn ordConnected_Ici).comp
        (continuousOn_const.add continuousOn_id)
          fun σ hσ => mem_Ici.2 (le_add_of_nonneg_right (le_of_lt hσ))
    refine integrable_of_norm_sub_le
      ((G.continuous.comp ((hu_cont.sub continuousOn_const).norm.pow 2)
        fun σ _ => mem_Ici.2 (sq_nonneg _)).aestronglyMeasurable measurableSet_Ioi)
      (integrableOn_comp_flow hfc hu β hr₀ hr₀a h_KL hGg_int ht hx) (hbound_int.mul_const ε)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun σ hσ =>
        (hF_dist σ hσ _ (mem_ball_self hε) z hz).trans (mul_le_mul_of_nonneg_left
          (by rw [dist_comm]; exact (mem_ball.mp hz).le) (abs_nonneg _)))
  exact ⟨_, ball (t, x) ε, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hε),
    lipschitzOnWith_integral_of_norm_sub_le h_int hbound_int
      (ae_restrict_of_forall_mem measurableSet_Ioi hF_dist)⟩

omit [FiniteDimensional ℝ E] in
/-- **`V` is bounded below** by `G(e^{-2L} ‖x - x_eq‖²)`: solutions decay no faster than
`e^{-Lσ}` (`IsTrajectoryOn.norm_exp_bounds`), and `V` is at least its integral over
`(0, 1]`. -/
private lemma le_integral_comp_flow [CompleteSpace E] {s : ContinuousSystem E Unit Y} {L : ℝ≥0}
    (hf_lip : ∀ t, LipschitzWith L (fun x => s.F t x ())) {x_eq : E} (h_eq : ∀ t, s.F t x_eq () = 0)
    (hfc : s.IsForwardComplete fun _ => ())
    (hu : s.HasUniqueSolutions fun _ => ()) {G : ClassKInfty} {t : ℝ} {x : E}
    (hF_int : IntegrableOn (fun σ => G (‖flow s (t, x) (t + σ) - x_eq‖ ^ 2)) (Ioi 0)) :
    G (Real.exp (-(2 * L)) * ‖x - x_eq‖ ^ 2) ≤
      ∫ σ in Ioi 0, G (‖flow s (t, x) (t + σ) - x_eq‖ ^ 2) := by
  obtain ⟨hφ0, hφ⟩ := flow_spec hfc hu
  have h_pt : ∀ σ ∈ Ioc (0 : ℝ) 1,
      G (Real.exp (-(2 * L)) * ‖x - x_eq‖ ^ 2) ≤ G (‖flow s (t, x) (t + σ) - x_eq‖ ^ 2) :=
    fun σ hσ => by
      have h := (IsTrajectoryOn.norm_exp_bounds (s := s) (u := fun _ => ()) (t := t + σ)
        (x_c := x_eq) ((hφ (t, x)).mono Icc_subset_Ici_self)
        (Filter.Eventually.of_forall fun r _ => by
          simpa [h_eq r, dist_eq_norm] using
            (hf_lip r).dist_le_mul (flow s (t, x) r) x_eq)
        ⟨by linarith [hσ.1], le_rfl⟩).1
      rw [show flow s (t, x) t = x from hφ0 (t, x), add_sub_cancel_left, neg_mul] at h
      refine G.mono (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) ?_
      calc Real.exp (-(2 * L)) * ‖x - x_eq‖ ^ 2
          ≤ ‖x - x_eq‖ ^ 2 * Real.exp (-(2 * L) * σ) := by
            rw [mul_comm]
            gcongr
            nlinarith [L.coe_nonneg, hσ.2]
        _ = (‖x - x_eq‖ * Real.exp (-(L * σ))) ^ 2 := by
            rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
        _ ≤ ‖flow s (t, x) (t + σ) - x_eq‖ ^ 2 := pow_le_pow_left₀ (by positivity) h 2
  calc G (Real.exp (-(2 * L)) * ‖x - x_eq‖ ^ 2)
      = ∫ _σ in Ioc (0 : ℝ) 1, G (Real.exp (-(2 * L)) * ‖x - x_eq‖ ^ 2) := by simp
    _ ≤ ∫ σ in Ioc (0 : ℝ) 1, G (‖flow s (t, x) (t + σ) - x_eq‖ ^ 2) :=
        setIntegral_mono_on (continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (hF_int.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc h_pt
    _ ≤ ∫ σ in Ioi 0, G (‖flow s (t, x) (t + σ) - x_eq‖ ^ 2) := setIntegral_mono_set hF_int
        (ae_restrict_of_forall_mem measurableSet_Ioi fun σ _ => G.maps_to (mem_Ici.2 (sq_nonneg _)))
        (ae_of_all _ Ioc_subset_Ioi_self)

omit [FiniteDimensional ℝ E] in
/-- **The derivative of an integral along the solutions, infinite horizon.**  For a forward
complete system with unique solutions and a continuous field, and `g` continuous, if
`V(t, x) = ∫₀^∞ g(φ(t + σ; t, x)) dσ` converges and is differentiable at `(t, x)`, then
`V̇(t, x) = -g(x)`: along the solution, by the semigroup property, `V` integrates `g` from a lower
limit that moves with time. -/
@[blueprint "thm:continuousSystem-lieDerivative-integral-Ioi-stateTransitionMap"
  (title := "Derivative along the system of an infinite-horizon integral along its solutions")
  (statement := /-- Let $\dot x = f(t, x)$ be forward complete
    (\cref{def:continuousSystem-isForwardComplete}) with unique solutions
    (\cref{def:continuousSystem-hasUniqueSolutions}) and $f$ continuous, with state transition
    map $\varphi$ (\cref{def:continuousSystem-stateTransitionMap}), and let $g$ be continuous.
    If $\sigma \mapsto g(\varphi(t + \sigma; t, x))$ is integrable on $(0, \infty)$ and
    \[
      V(t, x) = \int_0^\infty g(\varphi(t + \sigma; t, x))\,d\sigma
    \]
    is differentiable at $(t, x)$, its derivative along the system
    (\cref{def:continuousSystem-lieDerivative}) there is $\dot V(t, x) = -g(x)$. -/)
  (proof := /-- Write $\phi(\tau) = \varphi(\tau; t, x)$.  By the semigroup property
    (\cref{lem:continuousSystem-stateTransitionMap-semigroup}), for $\tau \ge t$,
    $V(\tau, \phi(\tau)) = \int_{\tau - t}^\infty g(\phi(t + \sigma))\,d\sigma
    = V(t, x) - \int_t^\tau g(\phi(\sigma))\,d\sigma$.  Since $\phi$ is a classical solution
    (\cref{lem:continuousSystem-isIntegralCurveOn-stateTransitionMap-Ici}), $\dot V(t, x)$ is
    the integrand at $\sigma = t$, $-g(x)$
    (\cref{lem:isIntegralCurveOn-lieDerivative-eq-of-eq-add-integral}). -/)]
theorem lieDerivative_integral_Ioi_stateTransitionMap [CompleteSpace E]
    {s : ContinuousSystem E Unit Y} (hF : Continuous (Function.uncurry (s.vectorField fun _ => ())))
    (hfc : s.IsForwardComplete fun _ => ()) (hu : s.HasUniqueSolutions fun _ => ())
    {g : E → ℝ} (hg : Continuous g) {t : ℝ} {x : E}
    (h_int : IntegrableOn (fun σ => g (s.stateTransitionMap (fun _ => ()) (t + σ) t x)) (Ioi 0))
    (h_diff : DifferentiableAt ℝ (Function.uncurry fun t x =>
      ∫ σ in Ioi 0, g (s.stateTransitionMap (fun _ => ()) (t + σ) t x)) (t, x)) :
    s.lieDerivative
        (fun t x => ∫ σ in Ioi 0, g (s.stateTransitionMap (fun _ => ()) (t + σ) t x)) t x () =
      -g x := by
  change s.lieDerivative (fun t x => ∫ σ in Ioi 0, g (flow s (t, x) (t + σ))) t x () = -g x
  have hφ : IsIntegralCurveOn (flow s (t, x)) (fun t x => s.F t x ()) (Ici t) :=
    isIntegralCurveOn_stateTransitionMap_Ici hF hfc hu t x
  set V : ℝ → E → ℝ := fun t x => ∫ σ in Ioi 0, g (flow s (t, x) (t + σ))
  have hy0 : flow s (t, x) t = x := stateTransitionMap_self t x
  set w : ℝ → ℝ := fun σ => g (flow s (t, x) (t + max σ 0))
  have hw : Continuous w := hg.comp (hφ.continuousOn.comp_continuous
    (continuous_const.add (continuous_id.max continuous_const))
      fun σ => mem_Ici.2 (le_add_of_nonneg_right (le_max_right _ _)))
  have hw_int : IntegrableOn w (Ioi 0) :=
    h_int.congr_fun (fun σ hσ => by
      change g (flow s (t, x) (t + σ)) = g (flow s (t, x) (t + max σ 0))
      rw [max_eq_left (le_of_lt hσ)]) measurableSet_Ioi
  have h_along : ∀ τ ∈ Ici t,
      V τ (flow s (t, x) τ) = (∫ s in Ioi 0, w s) - ∫ s in (0 : ℝ)..τ - t, w s := by
    intro τ hτ
    have hτ' : t ≤ τ := hτ
    have h_semigroup : ∀ r, τ ≤ r → flow s (τ, flow s (t, x) τ) r = flow s (t, x) r := fun r hr =>
      stateTransitionMap_semigroup hu hτ' hr
        (by rw [existenceInterval_eq_Ici hfc]; exact hτ'.trans hr)
    calc V τ (flow s (t, x) τ)
        = ∫ σ in Ioi 0, w (σ + (τ - t)) := setIntegral_congr_fun measurableSet_Ioi
          fun σ hσ => by
            have h1 : t + max (σ + (τ - t)) 0 = τ + σ := by
              rw [max_eq_left (by linarith [mem_Ioi.1 hσ])]; ring
            change g (flow s (τ, flow s (t, x) τ) (τ + σ)) =
              g (flow s (t, x) (t + max (σ + (τ - t)) 0))
            rw [h1, h_semigroup (τ + σ) (le_add_of_nonneg_right (le_of_lt hσ))]
      _ = ∫ s in Ioi (τ - t), w s := by simpa using setIntegral_Ioi_comp_add_right w 0 (τ - t)
      _ = (∫ s in Ioi 0, w s) - ∫ s in (0 : ℝ)..τ - t, w s := by
          rw [← intervalIntegral.integral_Ioi_sub_Ioi hw_int (sub_nonneg.2 hτ'),
            sub_sub_cancel]
  have h := hφ.lieDerivative_eq_of_eq_add_integral (V := V) (by rw [hy0]; exact h_diff)
    (ψ := fun σ => -w (σ - t)) (by fun_prop) fun τ hτ => by
      rw [h_along τ hτ, intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_right,
        sub_self, sub_eq_add_neg]
  rw [hy0] at h
  rw [lieDerivative_def, h]
  simp [w, hy0]

/-- **The construction for uniform asymptotic stability**, for a `C¹` field, globally Lipschitz in
`x` uniformly in `t` and bounded, whose solutions from `D₀ = B(x_eq, r₀)` at times `t ≥ 0` obey a
class `KL` estimate.  With `G` from Massera's lemma,
`V(t, x) = ∫_0^∞ G(‖φ(t + σ; t, x) - x_eq‖²) dσ` is differentiable and locally Lipschitz on
`[0, ∞) × D₀`, vanishes at
`x_eq`, is sandwiched between positive definite functions, decreases at the rate
`G(‖x - x_eq‖²)`, and has gradient bounded by a class `K` function of `‖x - x_eq‖`. -/
private lemma exists_lyapunov_of_KLBoundedOn {s : ContinuousSystem E Unit Y}
    (hf : ContDiff ℝ 1 (Function.uncurry (s.vectorField fun _ => ()))) {L : ℝ≥0}
    (hf_lip : ∀ t, LipschitzWith L (fun x => s.F t x ())) {B : ℝ} (hf_bdd : ∀ t y, ‖s.F t y ()‖ ≤ B)
    {x_eq : E} (h_eq : ∀ t, s.F t x_eq () = 0) {a r₀ : ℝ} (β : ClassKL a) (hr₀ : 0 < r₀)
    (hr₀a : r₀ < a)
    (h_KL : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ ball x_eq r₀, ∀ y : ℝ → E, y t = x →
      s.IsTrajectoryOn (fun _ => ()) y (Ici t) → ∀ τ, t ≤ τ →
        ‖y τ - x_eq‖ ≤ β.toFun ‖x - x_eq‖ (τ - t)) :
    ∃ V : ℝ → E → ℝ,
      (∀ t : ℝ, 0 ≤ t → ∀ x ∈ ball x_eq r₀, DifferentiableAt ℝ (Function.uncurry V) (t, x)) ∧
      LocallyLipschitzOn (Ici 0 ×ˢ ball x_eq r₀) (Function.uncurry V) ∧
      (∀ t : ℝ, 0 ≤ t → V t x_eq = 0) ∧
      ∃ W₁ W₂ W₃ : E → ℝ, IsPositiveDefiniteOn W₁ x_eq (ball x_eq r₀) ∧
        IsPositiveDefiniteOn W₂ x_eq (ball x_eq r₀) ∧
        IsPositiveDefiniteOn W₃ x_eq (ball x_eq r₀) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ x ∈ ball x_eq r₀, W₁ x ≤ V t x ∧ V t x ≤ W₂ x ∧
          s.lieDerivative V t x () ≤ -W₃ x) ∧
        ∃ b₄ : ℝ, ∃ α₄ : ClassK r₀ b₄, ∀ t : ℝ, 0 ≤ t → ∀ x ∈ ball x_eq r₀,
          ‖fderiv ℝ (V t) x‖ ≤ α₄.toFun ‖x - x_eq‖ := by
  have hball_mem : ∀ x ∈ ball x_eq r₀, ‖x - x_eq‖ ∈ Icc 0 r₀ := fun x hx =>
    ⟨norm_nonneg _, (mem_ball_iff_norm.mp hx).le⟩
  have hIcc_Ico : ∀ ρ ∈ Icc 0 r₀, ρ ∈ Ico 0 a := fun ρ hρ => ⟨hρ.1, hρ.2.trans_lt hr₀a⟩
  -- Step 1. Solutions from every initial time and state: the state transition map.
  have hfc : s.IsForwardComplete fun _ => () := isForwardComplete_of_lipschitz hf.continuous hf_lip
  have hu : s.HasUniqueSolutions fun _ => () := hasUniqueSolutions_of_lipschitz hf_lip
  obtain ⟨hφ0, hφ⟩ := flow_spec hfc hu
  -- Step 2. Massera's lemma for `g = ĝ²` and `h(s) = e^{Ls}`.
  set ĝ := klRate β r₀
  obtain ⟨hĝ_pos, hĝ_cont, hĝ_anti, hĝ_lim, hĝ_ge, -⟩ := klRate_spec β hr₀ hr₀a
  obtain ⟨G, G', hG, k₁, -, k₂, -, hMassera⟩ := ClassKInfty.massera
    (g := fun σ => ĝ σ ^ 2) (h := fun σ => Real.exp (L * σ))
    (fun σ _ => pow_pos (hĝ_pos σ) 2) (hĝ_cont.pow 2).continuousOn
    (fun σ₁ _ σ₂ _ h => pow_lt_pow_left₀ (hĝ_anti h) (hĝ_pos σ₂).le two_ne_zero)
    (by simpa using hĝ_lim.pow 2) (fun σ _ => Real.exp_pos _)
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    (fun σ₁ _ σ₂ _ h => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h L.coe_nonneg))
  obtain ⟨hGg_int, -, hG'g_int, -⟩ := hMassera (fun σ => ĝ σ ^ 2) (hĝ_cont.pow 2).continuousOn
    fun σ _ => ⟨sq_nonneg _, le_rfl⟩
  -- Step 3. `V(t, x) = ∫_0^∞ G(‖φ(t + σ; t, x) - x_eq‖²) dσ`, finite on `[0, ∞) × D₀`.
  set V : ℝ → E → ℝ := fun t x => ∫ σ in Ioi 0, G (‖flow s (t, x) (t + σ) - x_eq‖ ^ 2)
  have hF_int : ∀ t, 0 ≤ t → ∀ x ∈ ball x_eq r₀,
      IntegrableOn (fun σ => G (‖flow s (t, x) (t + σ) - x_eq‖ ^ 2)) (Ioi 0) := fun t ht x hx =>
    integrableOn_comp_flow hfc hu β hr₀ hr₀a h_KL hGg_int ht hx
  -- Step 4. `V` is differentiable on `[0, ∞) × D₀`, with the gradient bound
  -- `‖∂V/∂x‖ ≤ ∫_0^∞ A(‖x - x_eq‖, σ) dσ ≤ α₄(‖x - x_eq‖)`.
  have hV_deriv := fun t (ht : 0 ≤ t) x (hx : x ∈ ball x_eq r₀) =>
    hasFDerivAt_integral_comp_flow hf hf_lip hf_bdd hfc hu β hr₀ hr₀a h_KL hG hGg_int
      hG'g_int ht hx
  have hV_diff : ∀ t, 0 ≤ t → ∀ x ∈ ball x_eq r₀,
      DifferentiableAt ℝ (Function.uncurry V) (t, x) := fun t ht x hx =>
    (hV_deriv t ht x hx).choose_spec.1.differentiableAt
  obtain ⟨b₄, α₄, hα₄⟩ := exists_classK_ge_integral_gradRate β hr₀ hr₀a hG'g_int
  have h_grad : ∀ t, 0 ≤ t → ∀ x ∈ ball x_eq r₀, ‖fderiv ℝ (V t) x‖ ≤ α₄.toFun ‖x - x_eq‖ := by
    intro t ht x hx
    obtain ⟨V', hV', hV'_le⟩ := hV_deriv t ht x hx
    rw [fderiv_eq_fderiv_uncurry_comp_inr (V := V) hV'.differentiableAt,
      (hV' : HasFDerivAt (Function.uncurry V) V' (t, x)).fderiv]
    exact hV'_le.trans (hα₄ _ (hball_mem x hx))
  -- Step 5. `V(t, x_eq) = 0`: the solution from `x_eq` stays there.
  have hV_zero : ∀ t, 0 ≤ t → V t x_eq = 0 := fun t _ => by
    refine setIntegral_eq_zero_of_forall_eq_zero fun σ hσ => ?_
    change G (‖flow s (t, x_eq) (t + σ) - x_eq‖ ^ 2) = 0
    rw [show flow s (t, x_eq) (t + σ) = x_eq from stateTransitionMap_of_equilibrium hu h_eq
      (le_add_of_nonneg_right (le_of_lt hσ))]
    simp [G.map_zero]
  -- Step 6. The bounds: below, solutions decay no faster than `e^{-Lσ}`; above, the class `KL`
  -- estimate.
  set W₁ : E → ℝ := fun x => G (Real.exp (-(2 * L)) * ‖x - x_eq‖ ^ 2)
  have h_lower : ∀ t, 0 ≤ t → ∀ x ∈ ball x_eq r₀, W₁ x ≤ V t x := fun t ht x hx =>
    le_integral_comp_flow hf_lip h_eq hfc hu (hF_int t ht x hx)
  set W₂ : E → ℝ := fun x => ∫ σ in Ioi 0, G (β.toFun ‖x - x_eq‖ σ ^ 2)
  have hGβ_le : ∀ ρ ∈ Icc 0 r₀, ∀ σ, 0 ≤ σ → G (β.toFun ρ σ ^ 2) ≤ G (ĝ σ ^ 2) :=
    fun ρ hρ σ hσ => G.mono (sq_nonneg _) (pow_le_pow_left₀ (β.nonneg ρ (hIcc_Ico ρ hρ) σ hσ)
      (hĝ_ge ρ hρ σ σ hσ (max_le (by linarith) hσ)) 2)
  have h_upper : ∀ t, 0 ≤ t → ∀ x ∈ ball x_eq r₀, V t x ≤ W₂ x := fun t ht x hx =>
    setIntegral_mono_on (hF_int t ht x hx)
      (integrableOn_comp_classKL β hr₀ hr₀a hGg_int (hball_mem x hx)) measurableSet_Ioi
      fun σ hσ => by
        have h := h_KL t ht x hx (flow s (t, x)) (hφ0 (t, x)) (hφ (t, x)) (t + σ)
          (by linarith [mem_Ioi.1 hσ])
        rw [add_sub_cancel_left] at h
        exact G.mono (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) h 2)
  have hW₁ : IsPositiveDefiniteOn W₁ x_eq (ball x_eq r₀) :=
    G.isPositiveDefiniteOn.comp (isPositiveDefiniteOn_mul_norm_sub_sq (Real.exp_pos _) x_eq _)
  have hW₂ : IsPositiveDefiniteOn W₂ x_eq (ball x_eq r₀) := by
    refine ⟨continuousOn_of_dominated (bound := fun σ => G (ĝ σ ^ 2))
      (fun x hx => (integrableOn_comp_classKL β hr₀ hr₀a hGg_int
        (hball_mem x hx)).aestronglyMeasurable)
      (fun x hx => ae_restrict_of_forall_mem measurableSet_Ioi fun σ hσ => by
        rw [Real.norm_of_nonneg (G.maps_to (mem_Ici.2 (sq_nonneg _)))]
        exact hGβ_le _ (hball_mem x hx) σ (le_of_lt hσ)) hGg_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun σ hσ =>
        G.continuous.comp ((((β.continuous_r (le_of_lt hσ)).comp
          (continuous_id.sub continuous_const).norm.continuousOn fun x hx =>
            ⟨norm_nonneg _, (mem_ball_iff_norm.mp hx).trans hr₀a⟩)).pow 2)
          fun x _ => mem_Ici.2 (sq_nonneg _)), ?_, fun x hx hne => ?_⟩
    · exact setIntegral_eq_zero_of_forall_eq_zero fun σ hσ => by
        simp [β.map_zero_r (le_of_lt hσ), G.map_zero]
    · exact (hW₁.2.2 x hx hne).trans_le ((h_lower 0 le_rfl x hx).trans (h_upper 0 le_rfl x hx))
  -- Step 7. Along solutions, `V̇ = -G(‖x - x_eq‖²)`.
  have h_lie : ∀ t, 0 ≤ t → ∀ x ∈ ball x_eq r₀,
      s.lieDerivative V t x () = -G (‖x - x_eq‖ ^ 2) := fun t ht x hx =>
    lieDerivative_integral_Ioi_stateTransitionMap hf.continuous hfc hu
      (g := fun y => G (‖y - x_eq‖ ^ 2))
      (G.continuous.comp_continuous (by fun_prop) fun y => mem_Ici.2 (sq_nonneg _))
      (hF_int t ht x hx) (hV_diff t ht x hx)
  exact ⟨V, hV_diff,
    locallyLipschitzOn_integral_comp_flow hf_lip hf_bdd hfc β hr₀ hr₀a h_KL hG hGg_int hG'g_int,
    hV_zero, W₁, W₂, fun x => G (‖x - x_eq‖ ^ 2), hW₁, hW₂,
    by simpa only [one_mul, Function.comp_def] using
      G.isPositiveDefiniteOn.comp (isPositiveDefiniteOn_mul_norm_sub_sq one_pos x_eq _),
    fun t ht x hx => ⟨h_lower t ht x hx, h_upper t ht x hx, (h_lie t ht x hx).le⟩, _, α₄,
    h_grad⟩

/-- **Converse Lyapunov theorem for uniform asymptotic stability.**  Let `x_eq` be an
equilibrium of `ẋ = f(t, x)` with `f` continuously differentiable and Lipschitz on the ball
`D = B(x_eq, r)`, uniformly in `t`, and let the trajectories from `D₀ = B(x_eq, r₀)` satisfy the
class `KL` estimate `‖x(t) - x_eq‖ ≤ β(‖x(t₀) - x_eq‖, t - t₀)`, with `β(r₀, 0) < r`.  Then
there is a strict uniform Lyapunov function `V` on `D₀` (`IsStrictUniformLyapunovFunction`) and
a class `K` function `α₄` on `[0, r₀)` with `‖∂V/∂x(t, x)‖ ≤ α₄(‖x - x_eq‖)`.

The function is `V(t, x) = ∫_0^∞ G(‖φ(t + σ; t, x) - x_eq‖²) dσ`, with `G` from Massera's lemma
(`ClassKInfty.massera`).  Its bounds `G(e^{-2L}‖x - x_eq‖²) ≤ V ≤ ∫_0^∞ G(β(‖x - x_eq‖, σ)²) dσ`
and `V̇ = -G(‖x - x_eq‖²)` are recorded as the positive definite bounds of the structure, from
which `IsPositiveDefiniteOn.exists_classK_bounds` recovers class `K` bounds.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), converse Lyapunov theorem for uniform asymptotic
stability.  Differences:
- The integrand is `G(‖φ - x_eq‖²)` rather than `G(‖φ - x_eq‖)`: the square is smooth at the
  equilibrium, so no separate argument is needed there.
- Massera's lemma is applied to `ĝ(σ)² = (β(r₀, max(σ - 1, 0)) + r₀ e^{1 - σ})²` rather than to
  `β(r₀, σ)`: it is strictly decreasing, and it also dominates solutions started up to one time
  unit before `t = 0`, which differentiability at `t = 0` involves.
- `V` is differentiable and locally Lipschitz rather than continuously differentiable, as in the
  Lyapunov structures.
- The sandwich and decrease bounds are positive definite functions (the Lyapunov structure)
  rather than class `K` functions of `‖x‖`.
- The bounds hold on the open ball `D₀`, where Khalil writes `‖x‖ ≤ r₀`.
- The hypotheses are asked for every `t ∈ ℝ`, as in
  `exists_quadraticLyapunov_of_exponentialEstimate`.
- The autonomous clause (`V` independent of `t`) is not stated yet. -/
@[blueprint "thm:continuousSystem-exists-lyapunov-of-KLBounded"
  (title := "Converse Lyapunov theorem for uniform asymptotic stability")
  (statement := /-- Let $x_{\mathrm{eq}}$ be an equilibrium of $\dot x = f(t, x)$ on
    $\mathbb{R}^n$, with $f$ continuously differentiable on $\mathbb{R} \times D$,
    $D = \{x : \|x - x_{\mathrm{eq}}\| < r\}$, and $f(t, \cdot)$ Lipschitz on $D$ uniformly in
    $t$.  Let $\beta$ be class $\mathcal{KL}$ (\cref{def:isClassKL}) and $r_0 > 0$ with
    $\beta(r_0, 0) < r$, and let every trajectory starting at $t_0 \ge 0$ in
    $D_0 = \{x : \|x - x_{\mathrm{eq}}\| < r_0\}$ satisfy
    $\|x(t) - x_{\mathrm{eq}}\| \le \beta(\|x(t_0) - x_{\mathrm{eq}}\|, t - t_0)$.  Then there is
    a strict uniform Lyapunov function $V$ on $D_0$
    (\cref{def:continuousSystem-isStrictUniformLyapunovFunction}) and a class $\mathcal{K}$
    function $\alpha_4$ on $[0, r_0)$ (\cref{def:isClassK}) with
    \[
      \Bigl\|\frac{\partial V}{\partial x}(t, x)\Bigr\| \le \alpha_4(\|x - x_{\mathrm{eq}}\|).
    \]

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), converse Lyapunov theorem for
    uniform asymptotic stability.  Differences: the bounds on $V$ and $\dot V$ are positive
    definite functions rather than class $\mathcal{K}$ functions of $\|x\|$ (equivalent on
    compact sub-balls, \cref{thm:lyapunov-class-K-bounds}); $V$ is differentiable and locally
    Lipschitz rather than $C^1$; the bounds hold on the open ball $D_0$; the hypotheses are
    asked for all $t \in \mathbb{R}$; the autonomous clause is not stated. -/)
  (proof := /-- Cut the field off outside a ball of radius between $\beta(r_0, 0)$ and $r$, as in
    \cref{thm:continuousSystem-exists-quadraticLyapunov-of-exponentialEstimate}: solutions from
    $D_0$ never see the cut, so they obey the estimate for all time.  Let
    \[
      V(t, x) = \int_0^\infty G(\|\varphi(t + \sigma; t, x) - x_{\mathrm{eq}}\|^2)\,d\sigma,
    \]
    with $G$ from Massera's lemma (\cref{lem:classKInfty-massera}) for
    $g = \hat g^2$, $\hat g(\sigma) = \beta(r_0, \max(\sigma - 1, 0)) + r_0 e^{1 - \sigma}$,
    and $h(\sigma) = e^{L\sigma}$.  Solutions from near $(t, x)$ obey $\hat g$ and separate at
    most like $e^{L\sigma}$, so the integrand is Lipschitz in $(t, x)$ with constant
    $\propto G'(\hat g^2) e^{L\sigma}$, integrable by Massera's lemma; differentiate under the
    integral sign, and integrate the Lipschitz bound to see that $V$ is locally Lipschitz.  The
    growth bound
    $\|\varphi - x_{\mathrm{eq}}\|^2 \ge e^{-2L\sigma}\|x - x_{\mathrm{eq}}\|^2$ gives
    $V \ge G(e^{-2L}\|x - x_{\mathrm{eq}}\|^2)$; the estimate gives
    $V \le \int_0^\infty G(\beta(\|x - x_{\mathrm{eq}}\|, \sigma)^2)\,d\sigma$; along the
    solution $V = \int_{\tau - t}^\infty G(\cdots)$, so
    $\dot V = -G(\|x - x_{\mathrm{eq}}\|^2)$
    (\cref{lem:isIntegralCurveOn-lieDerivative-eq-of-hasDerivWithinAt}); and Gronwall bounds the
    gradient by
    $\alpha_4(\rho) = \int_0^\infty 2G'(\beta(\rho, \sigma)^2)\beta(\rho, \sigma)e^{L\sigma}
    \,d\sigma + \rho$. -/)]
theorem exists_lyapunov_of_KLBounded {s : ContinuousSystem E Unit Y} {x_eq : E}
    {r r₀ a : ℝ} (h_eq : ∀ t : ℝ, s.F t x_eq () = 0)
    (hf : ContDiffOn ℝ 1 (Function.uncurry (s.vectorField fun _ => ())) (univ ×ˢ ball x_eq r))
    (h_lip : ∃ L : ℝ≥0, ∀ t : ℝ, LipschitzOnWith L (fun x => s.F t x ()) (ball x_eq r))
    (β : ClassKL a) (hr₀ : 0 < r₀) (hr₀a : r₀ < a) (hβr : β.toFun r₀ 0 < r)
    (h_KL : ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ (t₁ : ℝ) (x : ℝ → E),
      s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ t₁) → ‖x t₀ - x_eq‖ < r₀ →
        ∀ t ∈ Icc t₀ t₁, ‖x t - x_eq‖ ≤ β.toFun ‖x t₀ - x_eq‖ (t - t₀)) :
    ∃ V : ℝ → E → ℝ, s.IsStrictUniformLyapunovFunction V x_eq (ball x_eq r₀) ∧
      ∃ b₄ : ℝ, ∃ α₄ : ClassK r₀ b₄,
        ∀ t : ℝ, 0 ≤ t → ∀ x ∈ ball x_eq r₀, ‖fderiv ℝ (V t) x‖ ≤ α₄.toFun ‖x - x_eq‖ := by
  obtain ⟨L, hL⟩ := h_lip
  have hr₀_mem : r₀ ∈ Ico 0 a := ⟨hr₀.le, hr₀a⟩
  have hβ_nn : 0 ≤ β.toFun r₀ 0 := β.nonneg r₀ hr₀_mem 0 le_rfl
  -- Step 1. The cut-off field `fχ`, equal to `f` on the ball of radius `ρ₁ ∈ (β(r₀, 0), r)`.
  set ρ₁ := (β.toFun r₀ 0 + r) / 2 with hρ₁_def
  have hβρ₁ : β.toFun r₀ 0 < ρ₁ := by rw [hρ₁_def]; linarith
  obtain ⟨fχ, hfχ, ⟨L', hfχ_lip⟩, hfχ_bdd, hfχ_eq, h_agree⟩ := exists_cutoff (ρ₁ := ρ₁)
    (hβ_nn.trans_lt hβρ₁) (by rw [hρ₁_def]; linarith) h_eq hf hL
  -- Step 2. From `D₀` the estimate stays below `β(r₀, 0) < ρ₁`, so solutions of `fχ` obey it.
  have hE : ∀ x ∈ ball x_eq r₀, ∀ t τ, t ≤ τ → β.toFun ‖x - x_eq‖ (τ - t) < ρ₁ := by
    intro x hx t τ hτ
    have hx_mem : ‖x - x_eq‖ ∈ Ico 0 a :=
      ⟨norm_nonneg _, (mem_ball_iff_norm.mp hx).trans hr₀a⟩
    calc β.toFun ‖x - x_eq‖ (τ - t)
        ≤ β.toFun ‖x - x_eq‖ 0 := β.anti_s_mono hx_mem (mem_Ici.2 le_rfl)
          (mem_Ici.2 (sub_nonneg.2 hτ)) (sub_nonneg.2 hτ)
      _ < β.toFun r₀ 0 := β.strict_mono_r 0 le_rfl hx_mem hr₀_mem (mem_ball_iff_norm.mp hx)
      _ < ρ₁ := hβρ₁
  have h_KL' := estimate_of_cutoff (sχ := autonomous fχ fun _ _ => ()) h_agree
    (B := fun x t τ => β.toFun ‖x - x_eq‖ (τ - t)) hE h_KL
  have h_small : ∀ x ∈ ball x_eq r₀, ‖x - x_eq‖ < ρ₁ := fun x hx => by
    have h := h_KL 0 le_rfl 0 (fun _ => x)
      (isTrajectoryOn_of_subsingleton (subsingleton_Icc_of_ge le_rfl))
      (mem_ball_iff_norm.mp hx) 0 ⟨le_rfl, le_rfl⟩
    exact h.trans_lt (hE x hx 0 0 le_rfl)
  -- Step 3. The construction for the cut-off system; on `D₀` its `V̇` is that of `f`.
  obtain ⟨V, hV_diff, hV_lip, hV_zero, W₁, W₂, W₃, hW₁, hW₂, hW₃, hV, b₄, α₄, h_grad⟩ :=
    exists_lyapunov_of_KLBoundedOn (s := autonomous fχ fun _ _ => ()) hfχ hfχ_lip hfχ_bdd hfχ_eq
      β hr₀ hr₀a h_KL'
  have h_lie : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ ball x_eq r₀, s.lieDerivative V t x () ≤ -W₃ x := by
    intro t ht x hx
    change fderiv ℝ (Function.uncurry V) (t, x) (1, s.F t x ()) ≤ _
    rw [← h_agree t x (mem_closedBall_iff_norm.mpr (h_small x hx).le)]
    exact (hV t ht x hx).2.2
  exact ⟨V, ⟨⟨⟨mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x_eq hr₀), hV_diff, hV_lip, hV_zero,
    ⟨W₁, hW₁, fun t ht x hx => (hV t ht x hx).1⟩,
    fun t ht x hx => (h_lie t ht x hx).trans (neg_nonpos.2 (hW₃.nonneg hx))⟩,
    ⟨W₂, hW₂, fun t ht x hx => (hV t ht x hx).2.1⟩⟩, ⟨W₃, hW₃, h_lie⟩⟩, b₄, α₄, h_grad⟩

end ContinuousSystem
