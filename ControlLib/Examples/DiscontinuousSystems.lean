/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import ControlLib.Systems.DifferentialInclusion
import Mathlib.Analysis.Calculus.Darboux

/-!
# Examples: solutions of discontinuous differential equations

Scalar differential equations `ẋ = X(x)` whose vector field is discontinuous or not Lipschitz,
read as differential inclusions `ẋ ∈ {X(x)}` (`DifferentialInclusion.ofVectorField`).  A
*classical* solution has a derivative equal to `X(x(t))` at every time; a Carathéodory solution
(`DifferentialInclusion.IsSolutionOn`) only at almost every time.

* A field that jumps from `1` to `-1` across `0` has no solution of either kind starting at `0`.
* The field `-sign(x)` is discontinuous at `0`, yet has a classical solution from every state.
* The continuous field `√|x|` has two different classical solutions starting at `0`.
* A field equal to `1` for `x > 0`, to `1/2` at `0` and to `-1` for `x < 0` has two Carathéodory
  solutions starting at `0`, `t ↦ t` and `t ↦ -t`, and no classical one: by Darboux's theorem a
  derivative cannot jump from `1/2` to `1`.
* The field equal to `1` at rational points and to `-1` elsewhere is discontinuous everywhere, yet
  its Filippov map is `{-1}` (`filippovMap`) and its Filippov solutions from `x₀` are exactly
  `t ↦ x₀ - t`.
* The generalized gradient of `|y|` at `0` is `[-1, 1]` (`clarkeGradient`), and `-|y|` is not
  regular at `0` (`IsClarkeRegularAt`).
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory DifferentialInclusion

/-! ## A field with no solution from the discontinuity -/

-- The field equal to `-1` for `x > 0` and to `1` for `x ≤ 0` has no solution on `[0, T]`,
-- `T > 0`, starting at `0`, not even in the sense of Carathéodory: while `x ≤ 0` the velocity is
-- `1`, so `x` cannot stay at `0`, and while `x > 0` the velocity is `-1`, so `x` cannot become
-- positive.  In particular it has no classical solution from `0`.
-- Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
-- Example 5.
example {T : ℝ} (hT : 0 < T) {x : ℝ → ℝ} (hx0 : x 0 = 0) :
    ¬ (ofVectorField fun y : ℝ => if 0 < y then (-1 : ℝ) else 1).IsSolutionOn x (Icc 0 T) := by
  intro h
  have hcont := h.continuousOn ordConnected_Icc
  obtain ⟨v, hvF, hv⟩ := h
  -- on a segment where the field is a constant `c` along `x`, `x` moves with speed `c`
  have hseg : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∀ c : ℝ,
      (∀ τ ∈ Ioc s t, (if 0 < x τ then (-1 : ℝ) else 1) = c) → x t = x s + (t - s) * c := by
    intro s t hs hst htT c hc
    have hJ : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs htT
    have hae : ∀ᵐ τ, τ ∈ uIoc s t → v τ = c := by
      filter_upwards [hvF] with τ hτ hτst
      rw [uIoc_of_le hst] at hτst
      rw [← hc τ hτst]
      exact hτ (hJ (Ioc_subset_Icc_self hτst))
    have h_eq := (hv s t hst hJ).2
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const,
      smul_eq_mul] at h_eq
    linarith
  -- `x ≤ 0` on `[0, T]`: after the last time `x` is nonpositive, it moves with speed `-1`
  have hle : ∀ t ∈ Icc 0 T, x t ≤ 0 := by
    intro t₁ ht₁
    by_contra hpos
    replace hpos := not_le.1 hpos
    have hclosed : IsClosed (Icc 0 t₁ ∩ x ⁻¹' Iic 0) :=
      (hcont.mono (Icc_subset_Icc_right ht₁.2)).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_Iic
    obtain ⟨s, ⟨hs, hxs⟩, hsmax⟩ := (isCompact_Icc.of_isClosed_subset hclosed
      inter_subset_left).exists_isGreatest ⟨0, ⟨⟨le_rfl, ht₁.1⟩, by simp [hx0]⟩⟩
    have := hseg s t₁ hs.1 hs.2 ht₁.2 (-1) fun τ hτ => by
      have hτpos : 0 < x τ := by
        by_contra hτ'
        exact absurd (hsmax ⟨⟨hs.1.trans hτ.1.le, hτ.2⟩, not_lt.1 hτ'⟩) (not_le.2 hτ.1)
      simp [hτpos]
    simp only [mem_preimage, mem_Iic] at hxs
    linarith [hs.2]
  -- then the velocity is `1` on `(0, T]`, and `x T = T > 0`
  have := hseg 0 T le_rfl hT.le le_rfl 1 fun τ hτ => by
    simp [not_lt.2 (hle τ (Ioc_subset_Icc_self hτ))]
  linarith [hle T ⟨hT.le, le_rfl⟩]

/-! ## A discontinuous field with classical solutions -/

-- The field `-sign(x)` is discontinuous at `0`, yet it has a classical solution from every
-- state: `t ↦ x₀ - t` on `[0, x₀)` from `x₀ > 0`, `t ↦ x₀ + t` on `[0, -x₀)` from `x₀ < 0`, and
-- the constant `0` from `0`.
-- Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
-- Example 6.
example {x₀ : ℝ} :
    ∀ t ∈ Ico 0 x₀, HasDerivAt (fun t => x₀ - t) (-Real.sign (x₀ - t)) t := by
  intro t ht
  rw [Real.sign_of_pos (sub_pos.2 ht.2)]
  simpa using (hasDerivAt_id t).const_sub x₀

example {x₀ : ℝ} :
    ∀ t ∈ Ico 0 (-x₀), HasDerivAt (fun t => x₀ + t) (-Real.sign (x₀ + t)) t := by
  intro t ht
  rw [Real.sign_of_neg (by linarith [ht.2])]
  simpa using (hasDerivAt_id t).const_add x₀

example : ∀ t : ℝ, HasDerivAt (fun _ : ℝ => (0 : ℝ)) (-Real.sign 0) t := by
  intro t
  simpa using hasDerivAt_const t (0 : ℝ)

/-! ## A continuous field with two solutions from the same state -/

-- The field `√|x|` is continuous but not Lipschitz at `0`, and solutions from `0` are not unique:
-- besides the constant `0`, `t ↦ t² / 4` is a classical solution on `[0, ∞)`, and both are
-- solutions of the inclusion `ẋ ∈ {√|x|}` on `[0, ∞)`.
-- Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
-- Example 7.
example : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun t : ℝ => t ^ 2 / 4) (√|t ^ 2 / 4|) t := by
  intro t ht
  have h : √|t ^ 2 / 4| = t / 2 := by
    rw [abs_of_nonneg (by positivity), show t ^ 2 / 4 = (t / 2) ^ 2 by ring,
      Real.sqrt_sq (by linarith [mem_Ici.1 ht])]
  rw [h]
  convert (hasDerivAt_pow 2 t).div_const 4 using 1
  ring

example : (ofVectorField fun y : ℝ => √|y|).IsSolutionOn (fun _ => 0) (Ici 0) ∧
    (ofVectorField fun y : ℝ => √|y|).IsSolutionOn (fun t => t ^ 2 / 4) (Ici 0) := by
  refine ⟨isSolutionOn_const (by simp [IsEquilibrium]) _, fun t => t / 2, ?_, fun a b hab _ => ?_⟩
  · refine ae_of_all _ fun t ht => ?_
    simp only [ofVectorField_F, mem_singleton_iff]
    rw [abs_of_nonneg (by positivity), show t ^ 2 / 4 = (t / 2) ^ 2 by ring,
      Real.sqrt_sq (by linarith [mem_Ici.1 ht])]
  · refine ⟨(continuous_id.div_const 2).intervalIntegrable _ _, ?_⟩
    rw [intervalIntegral.integral_div, integral_id]
    ring

/-! ## Carathéodory solutions without a classical solution -/

-- The field equal to `1` for `x > 0`, to `1/2` at `0` and to `-1` for `x < 0` has two
-- Carathéodory solutions starting at `0`, `t ↦ t` and `t ↦ -t`: each satisfies the equation at
-- every time except `t = 0`.  It has no classical solution on `[0, T]` from `0`, even one whose
-- derivative is not continuous: such a solution would become positive, so its derivative would
-- jump from `1/2` to `1`, which Darboux's theorem forbids.
-- Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
-- Example 9.
example :
    (ofVectorField fun y : ℝ => if 0 < y then (1 : ℝ) else if y = 0 then 1 / 2 else -1).IsSolutionOn
      (fun t => t) (Ici 0) ∧
    (ofVectorField fun y : ℝ => if 0 < y then (1 : ℝ) else if y = 0 then 1 / 2 else -1).IsSolutionOn
      (fun t => -t) (Ici 0) := by
  refine ⟨⟨fun _ => 1, ?_, fun a b _ _ => ⟨intervalIntegrable_const, by simp⟩⟩,
    ⟨fun _ => -1, ?_, fun a b _ _ => ⟨intervalIntegrable_const, by simp; ring⟩⟩⟩
  · filter_upwards [Measure.ae_ne volume 0] with t ht0 ht
    have : 0 < t := lt_of_le_of_ne (mem_Ici.1 ht) (Ne.symm ht0)
    simp [this]
  · filter_upwards [Measure.ae_ne volume 0] with t ht0 ht
    have : 0 < t := lt_of_le_of_ne (mem_Ici.1 ht) (Ne.symm ht0)
    simp [this.ne', not_lt.2 (neg_nonpos.2 this.le)]

example {T : ℝ} (hT : 0 < T) {x : ℝ → ℝ} (hx0 : x 0 = 0) :
    ¬ ∀ t ∈ Icc 0 T, HasDerivWithinAt x
      ((fun y : ℝ => if 0 < y then (1 : ℝ) else if y = 0 then 1 / 2 else -1) (x t))
      (Icc 0 T) t := by
  intro hd
  set X : ℝ → ℝ := fun y => if 0 < y then (1 : ℝ) else if y = 0 then 1 / 2 else -1 with hX
  -- `x` is positive at some `t ∈ (0, T]`, since its derivative at `0` is `1/2`
  have h0 : X (x 0) = 1 / 2 := by simp [hX, hx0]
  have hslope := hasDerivWithinAt_iff_tendsto_slope.1 (hd 0 ⟨le_rfl, hT.le⟩)
  rw [h0] at hslope
  have hne : (𝓝[Icc 0 T \ {0}] (0 : ℝ)).NeBot := by
    rw [Icc_sdiff_left]
    exact left_nhdsWithin_Ioc_neBot hT
  have hev : ∀ᶠ s in 𝓝[Icc 0 T \ {0}] (0 : ℝ), 0 < slope x 0 s ∧ s ∈ Icc 0 T \ {0} :=
    (hslope.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and self_mem_nhdsWithin
  obtain ⟨t, hst, ⟨ht0, htT⟩, htne⟩ := hev.exists
  have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htne)
  have hxt : 0 < x t := by
    rw [slope_def_field, hx0, sub_zero, sub_zero] at hst
    exact (div_pos_iff_of_pos_right htpos).1 hst
  -- Darboux: the derivative takes the value `3/4` between `0` and `t`, which `X` never does
  obtain ⟨c, -, hc⟩ := exists_hasDerivWithinAt_eq_of_gt_of_lt ht0
    (fun s hs => (hd s ⟨hs.1, hs.2.trans htT⟩).mono (Icc_subset_Icc_right htT))
    (m := 3 / 4) (by rw [h0]; norm_num) (by simp [hX, hxt]; norm_num)
  simp only [hX] at hc
  split_ifs at hc <;> norm_num at hc

/-! ## A field discontinuous everywhere with unique Filippov solutions -/

-- The field equal to `1` at rational points and to `-1` elsewhere is discontinuous everywhere.
-- The rationals form a null set, so its Filippov map is `{-1}` at every point, and its Filippov
-- solutions from `x₀` are exactly `t ↦ x₀ - t`.
-- Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
-- Example 12.
open Classical in
example (x : ℝ) :
    filippovMap (fun y : ℝ => if y ∈ range ((↑) : ℚ → ℝ) then (1 : ℝ) else -1) x = {-1} := by
  rw [filippovMap_congr_ae (Y := fun _ => (-1 : ℝ)), filippovMap_const]
  filter_upwards [compl_mem_ae_iff.2 ((countable_range ((↑) : ℚ → ℝ)).measure_zero volume)]
    with y hy
  simp [show y ∉ range ((↑) : ℚ → ℝ) from hy]

open Classical in
example (x₀ : ℝ) {x : ℝ → ℝ} (hx0 : x 0 = x₀) :
    (filippov fun y : ℝ => if y ∈ range ((↑) : ℚ → ℝ) then (1 : ℝ) else -1).IsSolutionOn x
      (Ici 0) ↔ ∀ t, 0 ≤ t → x t = x₀ - t := by
  have hF : (filippov fun y : ℝ => if y ∈ range ((↑) : ℚ → ℝ) then (1 : ℝ) else -1) =
      ofVectorField fun _ => -1 := by
    refine DifferentialInclusion.ext (funext fun y => ?_)
    simp only [filippov_F, ofVectorField_F]
    rw [filippovMap_congr_ae (Y := fun _ => (-1 : ℝ)), filippovMap_const]
    filter_upwards [compl_mem_ae_iff.2 ((countable_range ((↑) : ℚ → ℝ)).measure_zero volume)]
      with y hy
    simp [show y ∉ range ((↑) : ℚ → ℝ) from hy]
  rw [hF]
  constructor
  · rintro ⟨v, hv, hint⟩ t ht
    have h := (hint 0 t ht Icc_subset_Ici_self).2
    have hconst : ∫ s in (0 : ℝ)..t, v s = ∫ _ in (0 : ℝ)..t, (-1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hv] with s hs hsI
      rw [uIoc_of_le ht] at hsI
      exact hs (mem_Ici.2 hsI.1.le)
    rw [hconst, intervalIntegral.integral_const, smul_eq_mul, hx0] at h
    linarith
  · intro h
    refine ⟨fun _ => -1, Eventually.of_forall fun _ _ => rfl,
      fun a b hab hI => ⟨intervalIntegrable_const, ?_⟩⟩
    rw [h b (hI ⟨hab, le_rfl⟩), h a (hI ⟨le_rfl, hab⟩), intervalIntegral.integral_const,
      smul_eq_mul]
    ring

/-! ## Generalized gradients and regularity -/

-- The generalized gradient of the absolute value at `0` is the segment `[-1, 1]`: its generalized
-- directional derivative at `0` is `v ↦ |v|`, and `ζ v ≤ |v|` for every `v` exactly when
-- `|ζ| ≤ 1`.
-- Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
-- Example 13.
example : clarkeGradient (fun y : ℝ => |y|) 0 = Icc (-1) 1 := by
  have hL : LipschitzOnWith 1 (fun y : ℝ => |y|) univ :=
    (LipschitzWith.of_dist_le_mul fun a b => by
      simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub a b).lipschitzOnWith
  have hdd : ∀ v : ℝ, clarkeDirDeriv (fun y : ℝ => |y|) 0 v = |v| := by
    intro v
    refine le_antisymm ?_ ?_
    · simpa [Real.norm_eq_abs] using
        (le_abs_self _).trans (abs_clarkeDirDeriv_le univ_mem hL v)
    · refine le_clarkeDirDeriv_of_tendsto univ_mem hL tendsto_const_nhds tendsto_id ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh' : 0 < h := hh
      simp [abs_mul, abs_of_pos hh', hh'.ne']
  ext ζ
  simp only [mem_clarkeGradient_iff, hdd, Real.inner_apply, mem_Icc]
  constructor
  · intro h
    have h1 := h 1
    have h2 := h (-1)
    norm_num at h1 h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩ v
    rcases le_total 0 v with hv | hv
    · rw [abs_of_nonneg hv]
      nlinarith
    · rw [abs_of_nonpos hv]
      nlinarith

-- The function `y ↦ -|y|` is not regular at `0`: its right derivative at `0` in the direction `1`
-- is `-1`, while its generalized directional derivative there is at least `1`, as the quotients
-- based at `y = -h` show.
-- Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
-- Example 15.
example : ¬ IsClarkeRegularAt (fun y : ℝ => -|y|) 0 := by
  intro hreg
  have hL : LipschitzOnWith 1 (fun y : ℝ => -|y|) univ :=
    (LipschitzWith.of_dist_le_mul fun a b => by
      simpa [Real.dist_eq, abs_sub_comm] using abs_abs_sub_abs_le_abs_sub b a).lipschitzOnWith
  have hlim : Tendsto (fun h : ℝ => (-|0 + h • (1 : ℝ)| - -|(0 : ℝ)|) / h) (𝓝[>] 0)
      (𝓝 (-1)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : 0 < h := hh
    simp [abs_of_pos hh', hh'.ne']
  have heq := tendsto_nhds_unique (hreg 1) hlim
  have hge : (1 : ℝ) ≤ clarkeDirDeriv (fun y : ℝ => -|y|) 0 1 := by
    have hy : Tendsto (fun h : ℝ => -h) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_id (x := 𝓝[>] (0 : ℝ))).mono_right nhdsWithin_le_nhds).neg
    refine le_clarkeDirDeriv_of_tendsto univ_mem hL hy tendsto_id ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : 0 < h := hh
    simp [abs_of_pos hh', hh'.ne']
  linarith
