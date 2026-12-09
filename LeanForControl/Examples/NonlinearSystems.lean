/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import LeanForControl.Stability.Continuous.Defs
public import LeanForControl.Stability.Continuous.LyapunovTheorems
public import LeanForControl.Stability.Continuous.Linearization
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import LeanForControl.MatrixAlgebra.Metzler

/-!
# Examples: equilibria, invariance and stability of nonlinear systems

Worked examples on time-invariant systems `ẋ = f(x)` that the rest of the library does not use:
a planar rotation, whose invariant circle carries no equilibrium; a scalar system that is globally
asymptotically and locally exponentially stable but not globally exponentially stable; local
asymptotic stability from a Hurwitz linearization; the logistic equation; `ẋ = -x` with a norm
as a nonsmooth Lyapunov function; and monotone and positive systems: a monotone system with an
equilibrium at `0` is positive, and the affine system `ẋ = Mx + b` is monotone exactly when `M`
is Metzler, positive when also `b ≥ 0`.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped ContinuousSystem Matrix

/-! ## A rotation of the plane -/

-- The rotation `ẋ = (-x₂, x₁)` of the plane leaves the unit circle invariant and has no
-- equilibrium on it: the convexity of `C` in the Halpern–Bergman theorem (`halpern_bergman`)
-- cannot be dropped.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remarks 2.5(i).
example {s : ContinuousSystem (EuclideanSpace ℝ (Fin 2)) Unit Unit}
    (hF : ∀ t x, s.F t x () = !₂[-x 1, x 0]) :
    s.IsForwardInvariant (fun _ => ()) (sphere 0 1) ∧
      ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, !₂[-x 1, x 0] ≠ 0 := by
  refine ⟨fun t₀ t₁ x hx hx₀ t ht => ?_, fun x hx h => ?_⟩
  · -- `‖x‖²` has derivative `2⟪x, (-x₂, x₁)⟫ = 0` along the rotation, so neither it nor its
    -- negative increases along `x`: it stays equal to `‖x(t₀)‖² = 1`
    have hV := contDiff_norm_sq ℝ (E := EuclideanSpace ℝ (Fin 2)) (n := 1)
    have hV_rot : ∀ τ y, fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) => ‖z‖ ^ 2) y
        (s.vectorField (fun _ => ()) τ y) = 0 := by
      intro τ y
      rw [ContinuousSystem.vectorField_apply, hF, (hasStrictFDerivAt_norm_sq y).hasFDerivAt.fderiv]
      simp [PiLp.inner_apply, Fin.sum_univ_two]
      ring
    have h_le := hx.antitoneOn_of_fderiv_nonpos hV.locallyLipschitz.locallyLipschitzOn
      (fun τ _ => mem_univ (x τ)) (.of_forall fun τ _ => hV.differentiable one_ne_zero (x τ))
      (.of_forall fun τ _ => (hV_rot τ (x τ)).le) ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
    have h_ge := hx.antitoneOn_of_fderiv_nonpos hV.neg.locallyLipschitz.locallyLipschitzOn
      (fun τ _ => mem_univ (x τ)) (.of_forall fun τ _ => hV.neg.differentiable one_ne_zero (x τ))
      (.of_forall fun τ _ => by rw [fderiv_fun_neg, neg_apply, hV_rot, neg_zero])
      ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
    rw [mem_sphere_zero_iff_norm] at hx₀ ⊢
    rw [← hx₀, ← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero]
    exact le_antisymm h_le (neg_le_neg_iff.1 h_ge)
  · -- `(-x₂, x₁) = 0` forces `x = 0`, which is not on the unit circle
    have h0 : x 1 = 0 ∧ x 0 = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => (v 0, v 1)) h
    have : x = 0 := by
      ext i; fin_cases i <;> simp [h0.1, h0.2]
    simp [this] at hx

/-! ## Global asymptotic and local exponential stability without global exponential stability

The scalar system `ẋ = -x/(1 + x²)` has the proper Lyapunov function `V(x) = x²/2`, with
`V̇ = -x²/(1 + x²)`, so the origin is globally asymptotically stable; near the origin
`d|x|/dt ≤ -|x|/2`, so it is locally exponentially stable; but the decay slows down for large
`|x|`, so it is not globally exponentially stable. -/

-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remarks 2.8(iii).
example {s : ContinuousSystem ℝ Unit Unit} (hF : ∀ t x, s.F t x () = -x / (1 + x ^ 2)) :
    s.GloballyAsymptoticallyStable 0 := by
  -- `V(x) = x²/2` is a proper global Lyapunov function: `V̇ = -x²/(1 + x²) < 0` off the origin
  have hV : ContDiff ℝ 1 fun x : ℝ => x ^ 2 / 2 := by fun_prop
  refine ContinuousSystem.globallyAsymptoticallyStable_of_lyapunov hF ?_ hV
    ⟨hV.continuous.continuousOn, by simp, fun x _ hx => by positivity⟩ (fun x hx => ?_) ?_
  · exact (show ContDiff ℝ 1 fun x : ℝ => -x / (1 + x ^ 2) from
      contDiff_id.neg.div (by fun_prop) fun x => by positivity).locallyLipschitz
  · rw [((hasDerivAt_pow 2 x).div_const 2).hasFDerivAt.fderiv]
    calc _ = -(x ^ 2 / (1 + x ^ 2)) := by simp; ring
      _ < 0 := neg_neg_of_pos (by positivity)
  · rw [hasCompactSublevelsOn_univ_iff_tendsto_cobounded hV.continuous]
    refine (((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop).atTop_div_const
      two_pos).congr fun x => ?_
    simp [Real.norm_eq_abs, sq_abs]

-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remarks 2.8(iii).
example {s : ContinuousSystem ℝ Unit Unit} (hF : ∀ t x, s.F t x () = -x / (1 + x ^ 2)) :
    s.LocallyExponentiallyStable 0 := by
  -- on `|x| < 1`, `d|x|/dt ≤ -|x|/2`; squared, `V(x) = x²` decreases at rate
  -- `V̇ = -2x²/(1 + x²) ≤ -x²`: an exponential Lyapunov function with exponent `2`
  refine ContinuousSystem.IsExponentialLyapunovFunction.locallyExponentiallyStable
    (V := fun _ x => x ^ 2) (D := ball 0 1) (a := 2)
    (.of_timeInvariant_of_contDiffAt (by simpa using ball_mem_nhds (0 : ℝ) one_pos)
      (fun x _ => by fun_prop) two_pos ⟨1, one_pos, 1, one_pos, 1, one_pos, fun t _ x hx => ?_⟩)
  rw [Real.rpow_two, sub_zero, Real.norm_eq_abs, sq_abs, hF, fderiv_eq_smul_deriv,
    (hasDerivAt_pow 2 x).deriv, smul_eq_mul]
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at hx
  refine ⟨(one_mul _).le, (one_mul _).ge, ?_⟩
  calc _ = -(2 * x ^ 2 / (1 + x ^ 2)) := by simp; ring
    _ ≤ -(1 * x ^ 2) := by
      rw [neg_le_neg_iff, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg x, (sq_lt_one_iff_abs_lt_one x).2 hx]

-- With `y = x²`, `ẏ = -2y/(1 + y) ≥ -2`, so `|x(x(0)²/4)| ≥ |x(0)|/√2`, which no bound
-- `|x(t)| ≤ k|x(0)|e^{-λt}` allows for large `|x(0)|`.  Departure: the proof compares with
-- `|x(0)|/2` instead of `|x(0)|/√2`, to avoid square roots.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remarks 2.8(iii).
example {s : ContinuousSystem ℝ Unit Unit} (hF : ∀ t x, s.F t x () = -x / (1 + x ^ 2)) :
    ¬ s.GloballyExponentiallyStable 0 := by
  rintro ⟨k, hk, γ, hγ, hest⟩
  -- `|x|` does not increase along trajectories: `d(x²)/dt = -2x²/(1 + x²) ≤ 0`
  have hdec : ∀ (t₁ : ℝ) (x : ℝ → ℝ), s.IsTrajectoryOn (fun _ => ()) x (Icc 0 t₁) →
      ∀ t ∈ Icc 0 t₁, x t ^ 2 ≤ x 0 ^ 2 := by
    intro t₁ x hx t ht
    refine hx.antitoneOn_of_fderiv_nonpos (V := fun z => z ^ 2)
      (show ContDiff ℝ 1 fun z : ℝ => z ^ 2 by fun_prop).locallyLipschitz.locallyLipschitzOn
      (fun τ _ => mem_univ (x τ)) (.of_forall fun τ _ => by fun_prop)
      (.of_forall fun τ _ => ?_) ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
    rw [ContinuousSystem.vectorField_apply, hF, fderiv_eq_smul_deriv, (hasDerivAt_pow 2 _).deriv,
      smul_eq_mul]
    calc _ = -(2 * x τ ^ 2 / (1 + x τ ^ 2)) := by simp; ring
      _ ≤ 0 := neg_nonpos.2 (by positivity)
  -- a large initial state `x₀ > 0` with `k e^{-γ x₀²/4} < 1/2`
  have hlim : Tendsto (fun x₀ : ℝ => k * Real.exp (-γ * (x₀ ^ 2 / 4))) atTop (𝓝 0) := by
    simpa [neg_mul] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (((tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num : (0 : ℝ) < 4)).const_mul_atTop
        hγ)).const_mul k
  obtain ⟨x₀, hsmall, hx₀⟩ :=
    ((hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (eventually_gt_atTop 0)).exists
  -- the trajectory from `x₀` stays in `[-x₀, x₀]`, so it exists for all forward time
  obtain ⟨y, hy, hy₀⟩ : ∃ y : ℝ → ℝ, s.IsTrajectoryOn (fun _ => ()) y (Ici 0) ∧ y 0 = x₀ := by
    have hf : ContDiff ℝ 1 fun x : ℝ => -x / (1 + x ^ 2) :=
      contDiff_id.neg.div (by fun_prop) fun x => by positivity
    obtain ⟨y, hy, hyx⟩ := ContinuousSystem.isForwardCompleteOn_of_mapsTo_isCompact hF
      isOpen_univ hf.locallyLipschitz.locallyLipschitzOn (isCompact_closedBall 0 x₀)
      (subset_univ _) (singleton_subset_iff.2 (by simp [abs_of_pos hx₀]))
      (fun t₁ x hx hx0 _ t ht => by
        rw [mem_singleton_iff] at hx0
        simpa [hx0, abs_of_pos hx₀] using sq_le_sq.1 (hdec t₁ x hx t ht))
      0 (fun _ => x₀) le_rfl (ContinuousSystem.isTrajectoryOn_of_subsingleton
        (subsingleton_Icc_of_ge le_rfl)) rfl
    exact ⟨y, hy, hyx ⟨le_rfl, le_rfl⟩⟩
  -- with `T = x₀²/4`: `y² = x²` decreases at rate at most `2`, so `y(T)² ≥ x₀² - 2T = x₀²/2`
  have hT : (0 : ℝ) ≤ x₀ ^ 2 / 4 := by positivity
  have hlow := (hy.mono Icc_subset_Ici_self).sub_le_integral_of_fderiv_le hT
    (V := fun z => -z ^ 2)
    (show ContDiff ℝ 1 fun z : ℝ => -z ^ 2 by fun_prop).locallyLipschitz.locallyLipschitzOn
    (fun τ _ => mem_univ _) (.of_forall fun τ _ => by fun_prop) intervalIntegrable_const
    (h := fun _ => 2) (.of_forall fun τ _ => by
      rw [ContinuousSystem.vectorField_apply, hF, fderiv_eq_smul_deriv, smul_eq_mul]
      calc _ = 2 * (y τ ^ 2 / (1 + y τ ^ 2)) := by simp; ring
        _ ≤ 2 := mul_le_of_le_one_right zero_le_two ((div_le_one (by positivity)).2 (by linarith)))
  simp only [intervalIntegral.integral_const, smul_eq_mul, hy₀] at hlow
  -- but the exponential estimate gives `|y(T)| ≤ k x₀ e^{-γT} < x₀/2`
  have hup : |y (x₀ ^ 2 / 4)| < x₀ / 2 := by
    have := hest 0 le_rfl _ y (hy.mono Icc_subset_Ici_self) (mem_univ _) _ ⟨hT, le_rfl⟩
    simp only [sub_zero, Real.norm_eq_abs, hy₀, abs_of_pos hx₀] at this
    calc _ ≤ x₀ * (k * Real.exp (-γ * (x₀ ^ 2 / 4))) := by linarith
      _ < x₀ * (1 / 2) := by gcongr
      _ = x₀ / 2 := by ring
  -- so `y(T)² < x₀²/4`, against `y(T)² ≥ x₀²/2`
  nlinarith [sq_abs (y (x₀ ^ 2 / 4)), pow_lt_pow_left₀ hup (abs_nonneg _) two_ne_zero]

/-! ## Stability via linearization

If the Jacobian `A` of a `C¹` field at an equilibrium `x⋆` is Hurwitz, `x⋆` is locally
exponentially stable (`hurwitz_linearization_locally_exponentially_stable`) and locally
asymptotically stable.  The second claim does not follow from the first alone: local exponential
stability gives local asymptotic stability only with forward completeness
(`LocallyExponentiallyStableOn.locallyAsymptoticallyStableOn`), and a `C¹` field need not be
forward complete. -/

-- With `AᵀP + PA = -Q`, the quadratic `V(x) = (x - x⋆)ᵀ P (x - x⋆)` has
-- `L_F V(x) ≤ -(λ_min(Q)/2) ‖x - x⋆‖²` near `x⋆`, so the Lyapunov Stability Criteria apply.
-- Departure: the proof below uses the exponential estimate of the linearization theorem
-- instead; it keeps solutions from near `x⋆` in a compact ball, where they exist for all
-- forward time.  (The quadratic decay step is private in `Linearization.lean`.)
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 2.9.
example {n : ℕ} {s : ContinuousSystem (EuclideanSpace ℝ (Fin n)) Unit Unit}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ∀ t x, s.F t x () = f x)
    (hf : ContDiff ℝ 1 f)
    {xstar : EuclideanSpace ℝ (Fin n)}
    (heq : f xstar = 0)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hJac : fderiv ℝ f xstar = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A)
    (hA : LinearSystems.IsHurwitz A) :
    s.LocallyAsymptoticallyStable xstar := by
  -- `x⋆` is locally exponentially stable: `‖x(t) - x⋆‖ ≤ k ‖x(t₀) - x⋆‖ e^{-γ(t - t₀)}` from the
  -- ball of radius `c`
  have hles := hurwitz_linearization_locally_exponentially_stable hF A hf heq hJac hA
  obtain ⟨c, hc, k, hk, γ, hγ, hest⟩ := id hles
  refine ⟨hles.uniformlyStable.stable, fun t₀ ht₀ => ⟨c, hc, ?_, fun x hx _ hx₀ => ?_⟩⟩
  · -- the estimate keeps solutions from the ball of radius `c` in the compact ball of radius
    -- `(k + 1) c`, so they exist for all forward time
    refine ContinuousSystem.isForwardCompleteOn_of_mapsTo_isCompact hF isOpen_univ
      hf.locallyLipschitz.locallyLipschitzOn (isCompact_closedBall xstar ((k + 1) * c))
      (subset_univ _) (fun y hy => ?_) fun t₁ x hx hx₀ _ t ht => ?_
    · exact (mem_ball.1 hy.1).le.trans (by nlinarith)
    · have h₀ : ‖x t₀ - xstar‖ < c := by simpa [dist_eq_norm] using hx₀.1
      rw [mem_closedBall, dist_eq_norm]
      calc ‖x t - xstar‖ ≤ k * ‖x t₀ - xstar‖ * Real.exp (-γ * (t - t₀)) :=
            hest t₀ ht₀ t₁ x hx (mem_univ _) h₀ t ht
        _ ≤ k * c * 1 := by
            gcongr
            exact Real.exp_le_one_iff.2 (by nlinarith [ht.1])
        _ ≤ (k + 1) * c := by nlinarith
  · -- and they converge to `x⋆`, squeezed by the exponential estimate
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun t => norm_nonneg _)
      ((eventually_ge_atTop t₀).mono fun t ht =>
        hest t₀ ht₀ t x (hx.mono Icc_subset_Ici_self) (mem_univ _) hx₀ t ⟨ht, le_rfl⟩) ?_
    simpa [neg_mul, sub_eq_add_neg] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_atTop_add_const_right atTop (-t₀) tendsto_id).const_mul_atTop hγ)).const_mul
        (k * ‖x t₀ - xstar‖)

/-! ## The logistic equation

`ẋ = r x (1 - x/κ)` with `r, κ > 0`.  The positive half-line is forward invariant, and the
logarithmic-linear function `V(x) = x - κ - κ log(x/κ)` is positive definite about `κ` and proper
on it, with Lie derivative `-(r/κ)(x - κ)²`.  So the carrying capacity `κ` is globally
asymptotically stable relative to the positive half-line
(`globallyAsymptoticallyStableOn_of_lyapunov`, with `C = D = Ioi 0`; invariance relative to
`Ioi 0` holds trivially). -/

-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 2.12.
example {r κ : ℝ} {s : ContinuousSystem ℝ Unit Unit}
    (hF : ∀ t x, s.F t x () = r * x * (1 - x / κ)) :
    s.IsForwardInvariant (fun _ => ()) (Ioi 0) := by
  have hfield : s.vectorField (fun _ => ()) = fun _ y => r * y * (1 - y / κ) :=
    funext fun t => funext (hF t)
  intro t₀ t₁ x hx hx₀ t ht
  rw [mem_Ioi] at hx₀ ⊢
  by_contra! hxt
  -- a solution from `x(t₀) > 0` with `x(t) ≤ 0` reaches the equilibrium `0` at some `τ ∈ [t₀, t]`
  have hcont : ContinuousOn x (Icc t₀ t₁) := hx.continuousOn ordConnected_Icc
  obtain ⟨τ, hτ, hxτ⟩ := intermediate_value_Icc' ht.1 (hcont.mono (Icc_subset_Icc_right ht.2))
    ⟨hxt, hx₀.le⟩
  have hτt₁ : Icc t₀ τ ⊆ Icc t₀ t₁ := Icc_subset_Icc_right (hτ.2.trans ht.2)
  -- by uniqueness backward from `τ`, `x` coincides on `[t₀, τ]` with the equilibrium solution
  -- `0`: the field is Lipschitz on the compact set `{0} ∪ x([t₀, τ])`
  obtain ⟨K, hK⟩ := (by fun_prop : ContDiff ℝ 1 fun y : ℝ => r * y * (1 - y / κ))
    |>.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      ((isCompact_Icc.image_of_continuousOn (hcont.mono hτt₁)).insert 0)
  have hx0 : EqOn x 0 (Icc t₀ τ) := ODE_solution_unique_of_mem_Icc_left (fun _ _ => hK)
    (hcont.mono hτt₁) (fun u hu => ?_)
    (fun u hu => subset_insert _ _ ⟨u, Ioc_subset_Icc_self hu, rfl⟩)
    continuousOn_const (fun u _ => by convert hasDerivWithinAt_const u (Iic u) (0 : ℝ); simp)
    (fun _ _ => mem_insert _ _) hxτ
  · exact hx₀.ne' (hx0 (left_mem_Icc.2 hτ.1))
  · -- on `(t₀, τ]`, `x` solves `ẋ = r x (1 - x/κ)` from the left
    have hu₁ : u ∈ Icc t₀ t₁ := hτt₁ (Ioc_subset_Icc_self hu)
    have hcurve := (ContinuousSystem.isTrajectoryOn_iff_isIntegralCurveOn_of_continuous
      (by rw [hfield]; fun_prop) ordConnected_Icc).1 hx u hu₁
    simpa only [hfield] using hcurve.mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsLE hu.1) (Icc_subset_Icc_right hu₁.2))

-- The logarithmic-linear function `V_κ(x) = x - κ - κ log(x/κ)` is `C¹` on the positive
-- half-line, positive definite about `κ` and proper there, and its Lie derivative along the
-- logistic field is `-(r/κ)(x - κ)²`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 2.12.
example {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ) {V : ℝ → ℝ}
    (hV : ∀ x, V x = x - κ - κ * Real.log (x / κ)) :
    ContDiffOn ℝ 1 V (Ioi 0) ∧ IsPositiveDefiniteOn V κ (Ioi 0) ∧
      HasCompactSublevelsOn V (Ioi 0) ∧
      ∀ x ∈ Ioi (0 : ℝ), fderiv ℝ V x (r * x * (1 - x / κ)) = -(r / κ) * (x - κ) ^ 2 := by
  obtain rfl : V = fun x => x - κ - κ * Real.log (x / κ) := funext hV
  have hC1 : ContDiffOn ℝ 1 (fun x => x - κ - κ * Real.log (x / κ)) (Ioi 0) := by
    intro x hx
    have hlog : ContDiffAt ℝ 1 Real.log (x / κ) := Real.contDiffAt_log.2 (div_pos hx hκ).ne'
    exact (contDiffAt_id.sub contDiffAt_const |>.sub
      (contDiffAt_const.mul (hlog.comp x (contDiffAt_id.div_const κ)))).contDiffWithinAt
  refine ⟨hC1, ⟨hC1.continuousOn, by simp, fun x hx hne => ?_⟩, fun b => ?_, fun x hx => ?_⟩
  · -- `log y < y - 1` for `y ≠ 1`, at `y = x/κ`
    have hlog := Real.log_lt_sub_one_of_pos (div_pos hx hκ)
      (by rwa [ne_eq, div_eq_one_iff_eq hκ.ne'])
    have := mul_lt_mul_of_pos_left hlog hκ
    rw [mul_sub, mul_div_cancel₀ x hκ.ne', mul_one] at this
    linarith
  · -- `V > b` near `0` and near `∞`, so the sublevel set is a closed subset of some `[a, c]`
    set a := κ * Real.exp (-(b / κ) - 2)
    set c := 2 * (b + κ * Real.log 2)
    have ha : 0 < a := by positivity
    have hS : {x ∈ Ioi 0 | x - κ - κ * Real.log (x / κ) ≤ b} =
        Icc a c ∩ (fun x => x - κ - κ * Real.log (x / κ)) ⁻¹' Iic b := by
      ext x
      refine ⟨fun ⟨hx, hVx⟩ => ⟨⟨?_, ?_⟩, hVx⟩, fun ⟨hx, hVx⟩ => ⟨ha.trans_le hx.1, hVx⟩⟩
      · -- below `a`, `V x > -κ - κ log(a/κ) = b + κ`
        by_contra! hxa
        have hlog : Real.log (x / κ) < Real.log (a / κ) :=
          Real.log_lt_log (div_pos hx hκ) (div_lt_div_of_pos_right hxa hκ)
        have hlog_a : Real.log (a / κ) = -(b / κ) - 2 := by
          rw [mul_div_cancel_left₀ _ hκ.ne', Real.log_exp]
        have := mul_lt_mul_of_pos_left hlog hκ
        rw [hlog_a, mul_sub, mul_neg, mul_div_cancel₀ b hκ.ne'] at this
        linarith [mem_Ioi.1 hx]
      · -- `log y ≤ y/2 - 1 + log 2`, so `V x ≥ x/2 - κ log 2`
        by_contra! hxc
        have hlog : Real.log (x / κ) ≤ x / (2 * κ) - 1 + Real.log 2 := by
          have h2 := Real.log_le_sub_one_of_pos (div_pos (div_pos hx hκ) two_pos)
          rw [Real.log_div (div_pos hx hκ).ne' two_ne_zero] at h2
          rw [show x / (2 * κ) = x / κ / 2 by ring]
          linarith
        have := mul_le_mul_of_nonneg_left hlog hκ.le
        have hκx : κ * (x / (2 * κ)) = x / 2 := by field_simp
        rw [mul_add, mul_sub, hκx, mul_one] at this
        linarith
    rw [hS]
    exact isCompact_Icc.of_isClosed_subset
      (ContinuousOn.preimage_isClosed_of_isClosed
        (hC1.continuousOn.mono fun x (hx : x ∈ Icc a c) => ha.trans_le hx.1)
        isClosed_Icc isClosed_Iic) inter_subset_left
  · -- `V` has derivative `1 - κ/x`, so `L_f V(x) = (1 - κ/x) r x (1 - x/κ) = -(r/κ)(x - κ)²`
    have hderiv : HasDerivAt (fun x => x - κ - κ * Real.log (x / κ)) (1 - κ / x) x := by
      have hlog := (((hasDerivAt_id' x).div_const κ).log (div_pos hx hκ).ne').const_mul κ
      convert ((hasDerivAt_id' x).sub_const κ).sub hlog using 1
      field_simp
    rw [hderiv.hasFDerivAt.fderiv]
    have hx0 : x ≠ 0 := (mem_Ioi.1 hx).ne'
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    field_simp
    ring

-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 2.12.
example {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ) {s : ContinuousSystem ℝ Unit Unit}
    (hF : ∀ t x, s.F t x () = r * x * (1 - x / κ)) :
    s.GloballyAsymptoticallyStableOn (Ioi 0) κ := by
  -- the logarithmic-linear function `V_κ(x) = x - κ - κ log(x/κ)` is `C¹`, positive definite
  -- about `κ` and proper on `(0, ∞)`, with Lie derivative `-(r/κ)(x - κ)²`
  obtain ⟨hC1, hpos, hproper, hLie⟩ :
      ContDiffOn ℝ 1 (fun x => x - κ - κ * Real.log (x / κ)) (Ioi 0) ∧
      IsPositiveDefiniteOn (fun x => x - κ - κ * Real.log (x / κ)) κ (Ioi 0) ∧
      HasCompactSublevelsOn (fun x => x - κ - κ * Real.log (x / κ)) (Ioi 0) ∧
      ∀ x ∈ Ioi (0 : ℝ), fderiv ℝ (fun x => x - κ - κ * Real.log (x / κ)) x
        (r * x * (1 - x / κ)) = -(r / κ) * (x - κ) ^ 2 := by
    have hC1 : ContDiffOn ℝ 1 (fun x => x - κ - κ * Real.log (x / κ)) (Ioi 0) := by
      intro x hx
      have hlog : ContDiffAt ℝ 1 Real.log (x / κ) := Real.contDiffAt_log.2 (div_pos hx hκ).ne'
      exact (contDiffAt_id.sub contDiffAt_const |>.sub
        (contDiffAt_const.mul (hlog.comp x (contDiffAt_id.div_const κ)))).contDiffWithinAt
    refine ⟨hC1, ⟨hC1.continuousOn, by simp, fun x hx hne => ?_⟩, fun b => ?_, fun x hx => ?_⟩
    · -- `log y < y - 1` for `y ≠ 1`, at `y = x/κ`
      have hlog := Real.log_lt_sub_one_of_pos (div_pos hx hκ)
        (by rwa [ne_eq, div_eq_one_iff_eq hκ.ne'])
      have := mul_lt_mul_of_pos_left hlog hκ
      rw [mul_sub, mul_div_cancel₀ x hκ.ne', mul_one] at this
      linarith
    · -- `V > b` near `0` and near `∞`, so the sublevel set is a closed subset of some `[a, c]`
      set a := κ * Real.exp (-(b / κ) - 2)
      set c := 2 * (b + κ * Real.log 2)
      have ha : 0 < a := by positivity
      have hS : {x ∈ Ioi 0 | x - κ - κ * Real.log (x / κ) ≤ b} =
          Icc a c ∩ (fun x => x - κ - κ * Real.log (x / κ)) ⁻¹' Iic b := by
        ext x
        refine ⟨fun ⟨hx, hVx⟩ => ⟨⟨?_, ?_⟩, hVx⟩, fun ⟨hx, hVx⟩ => ⟨ha.trans_le hx.1, hVx⟩⟩
        · -- below `a`, `V x > -κ - κ log(a/κ) = b + κ`
          by_contra! hxa
          have hlog : Real.log (x / κ) < Real.log (a / κ) :=
            Real.log_lt_log (div_pos hx hκ) (div_lt_div_of_pos_right hxa hκ)
          have hlog_a : Real.log (a / κ) = -(b / κ) - 2 := by
            rw [mul_div_cancel_left₀ _ hκ.ne', Real.log_exp]
          have := mul_lt_mul_of_pos_left hlog hκ
          rw [hlog_a, mul_sub, mul_neg, mul_div_cancel₀ b hκ.ne'] at this
          linarith [mem_Ioi.1 hx]
        · -- `log y ≤ y/2 - 1 + log 2`, so `V x ≥ x/2 - κ log 2`
          by_contra! hxc
          have hlog : Real.log (x / κ) ≤ x / (2 * κ) - 1 + Real.log 2 := by
            have h2 := Real.log_le_sub_one_of_pos (div_pos (div_pos hx hκ) two_pos)
            rw [Real.log_div (div_pos hx hκ).ne' two_ne_zero] at h2
            rw [show x / (2 * κ) = x / κ / 2 by ring]
            linarith
          have := mul_le_mul_of_nonneg_left hlog hκ.le
          have hκx : κ * (x / (2 * κ)) = x / 2 := by field_simp
          rw [mul_add, mul_sub, hκx, mul_one] at this
          linarith
      rw [hS]
      exact isCompact_Icc.of_isClosed_subset
        (ContinuousOn.preimage_isClosed_of_isClosed
          (hC1.continuousOn.mono fun x (hx : x ∈ Icc a c) => ha.trans_le hx.1)
          isClosed_Icc isClosed_Iic) inter_subset_left
    · -- `V` has derivative `1 - κ/x`, so `L_f V(x) = (1 - κ/x) r x (1 - x/κ) = -(r/κ)(x - κ)²`
      have hderiv : HasDerivAt (fun x => x - κ - κ * Real.log (x / κ)) (1 - κ / x) x := by
        have hlog := (((hasDerivAt_id' x).div_const κ).log (div_pos hx hκ).ne').const_mul κ
        convert ((hasDerivAt_id' x).sub_const κ).sub hlog using 1
        field_simp
      rw [hderiv.hasFDerivAt.fderiv]
      have hx0 : x ≠ 0 := (mem_Ioi.1 hx).ne'
      simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      field_simp
      ring
  -- the Lyapunov criteria relative to `C = D = (0, ∞)`, which is trivially forward invariant
  -- relative to itself
  refine ContinuousSystem.globallyAsymptoticallyStableOn_of_lyapunov hF isOpen_Ioi
    (by fun_prop : ContDiff ℝ 1 fun x => r * x * (1 - x / κ)).locallyLipschitz.locallyLipschitzOn
    subset_rfl (fun _ _ _ _ _ hxD => hxD) hκ hC1 hpos (fun x hx hne => ?_) hproper
  rw [hLie x hx, neg_mul]
  exact neg_neg_of_pos (mul_pos (div_pos hr hκ) (sq_pos_of_ne_zero (sub_ne_zero.2 hne)))

/-! ## A norm as a nonsmooth Lyapunov function

For `ẋ = -x` the flow is `φ_h x = e^{-h} x`, so for any norm `D⁺[s] ‖·‖ = -‖·‖`.  The norm is
positive definite and proper, and no norm is differentiable at the origin, so the origin is
globally asymptotically stable by the Dini criterion
(`globallyAsymptoticallyStableOn_of_diniDerivAlong_neg`) and not directly by the `C¹` one. -/

-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 2.15.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : ContinuousSystem E Unit Unit} (hF : ∀ t x, s.F t x () = -x) (x : E) :
    D⁺[s] (fun y => ‖y‖) x = ((-‖x‖ : ℝ) : EReal) := by
  have hfield : ∀ t, s.vectorField (fun _ => ()) t = fun y => -y := fun t => funext (hF t)
  -- the flow is `φ_h x = e^{-h} x`: `h ↦ e^{-h} x` is a trajectory, and solutions are unique
  have hflow : ∀ h ≥ 0, φ[s]_h x = Real.exp (-h) • x := by
    intro h hh
    have hu : s.HasUniqueSolutions (fun _ => ()) :=
      ContinuousSystem.hasUniqueSolutions_of_lipschitz (K := 1) fun t => by
        rw [hfield]
        exact LipschitzWith.id.neg
    have hγ : s.IsTrajectoryOn (fun _ => ()) (fun t => Real.exp (-t) • x) (Icc 0 h) := by
      refine (ContinuousSystem.isTrajectoryOn_iff_isIntegralCurveOn_of_continuous
        (by simp only [Function.uncurry_def, hfield]; fun_prop) ordConnected_Icc).2
        fun t _ => ?_
      simpa [hF] using
        (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).smul_const x).hasDerivWithinAt
    simpa using (ContinuousSystem.eq_stateTransitionMap hu hγ h ⟨hh, le_rfl⟩).symm
  -- so `h ↦ ‖φ_h x‖ = e^{-h} ‖x‖` on `[0, ∞)`, with right derivative `-‖x‖` at `0`
  refine diniDerivRight_of_hasDerivWithinAt ?_
  have hderiv : HasDerivAt (fun h => Real.exp (-h) * ‖x‖) (-‖x‖) 0 := by
    simpa using ((Real.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_neg 0)).mul_const ‖x‖
  refine hderiv.hasDerivWithinAt.congr_of_mem (fun h hh => ?_) (mem_Ici.2 le_rfl)
  simp [hflow h hh, norm_smul, Real.abs_exp]

-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 2.15.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : ContinuousSystem E Unit Unit} (hF : ∀ t x, s.F t x () = -x) :
    s.GloballyAsymptoticallyStable 0 := by
  have hfield : ∀ t, s.vectorField (fun _ => ()) t = fun y => -y := fun t => funext (hF t)
  -- `D⁺[s] ‖·‖ = -‖·‖`, by the flow `φ_h x = e^{-h} x` (the previous example)
  have hdini : ∀ x, D⁺[s] (fun y => ‖y‖) x = ((-‖x‖ : ℝ) : EReal) := by
    intro x
    have hflow : ∀ h ≥ 0, φ[s]_h x = Real.exp (-h) • x := by
      intro h hh
      have hu : s.HasUniqueSolutions (fun _ => ()) :=
        ContinuousSystem.hasUniqueSolutions_of_lipschitz (K := 1) fun t => by
          rw [hfield]
          exact LipschitzWith.id.neg
      have hγ : s.IsTrajectoryOn (fun _ => ()) (fun t => Real.exp (-t) • x) (Icc 0 h) := by
        refine (ContinuousSystem.isTrajectoryOn_iff_isIntegralCurveOn_of_continuous
          (by simp only [Function.uncurry_def, hfield]; fun_prop) ordConnected_Icc).2
          fun t _ => ?_
        simpa [hF] using
          (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).smul_const x).hasDerivWithinAt
      simpa using (ContinuousSystem.eq_stateTransitionMap hu hγ h ⟨hh, le_rfl⟩).symm
    refine diniDerivRight_of_hasDerivWithinAt ?_
    have hderiv : HasDerivAt (fun h => Real.exp (-h) * ‖x‖) (-‖x‖) 0 := by
      simpa using ((Real.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_neg 0)).mul_const ‖x‖
    refine hderiv.hasDerivWithinAt.congr_of_mem (fun h hh => ?_) (mem_Ici.2 le_rfl)
    simp [hflow h hh, norm_smul, Real.abs_exp]
  -- the norm is positive definite and proper, and `D⁺[s] ‖·‖ < 0` away from `0`: the Dini
  -- criterion with `C = D = E`
  refine ContinuousSystem.globallyAsymptoticallyStableOn_of_diniDerivAlong_neg hF isOpen_univ
    LipschitzWith.id.neg.locallyLipschitz.locallyLipschitzOn (subset_univ _)
    (fun _ _ x _ _ _ t _ => mem_univ (x t)) (mem_univ 0)
    ⟨continuous_norm.continuousOn, norm_zero, fun x _ hx => norm_pos_iff.2 hx⟩
    (fun b => by simpa [closedBall] using isCompact_closedBall (0 : E) b) fun x _ hx => ?_
  rw [hdini]
  exact_mod_cast neg_lt_zero.2 (norm_pos_iff.2 hx)

/-! ## Monotone and positive systems

A monotone system with an equilibrium at the origin is positive, by the orthant criterion for
monotone systems (`isForwardInvariant_Ici_iff_of_monotone` at `a = 0`).  For the affine system
`ẋ = Mx + b`, the Jacobian is `M` everywhere, so the Kamke–Müller conditions (`kamke_muller`)
make it monotone exactly when `M` is Metzler; by the orthant criterion (Nagumo) it is positive
exactly when moreover `b ≥ 0`. -/

-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 2.7, the note
-- after Lemma 2.24.
example {n : Type*} [Fintype n] [DecidableEq n] {s : ContinuousSystem (n → ℝ) Unit Unit}
    {f : (n → ℝ) → n → ℝ} (hF : ∀ t x, s.F t x () = f x) (hf : ContDiff ℝ 1 f)
    (hfc : s.IsForwardCompleteOn (fun _ => ()) 0 univ)
    (hmono : ∀ t ≥ 0, Monotone (fun x => φ[s]_t x)) (h0 : f 0 = 0) :
    s.IsForwardInvariant (fun _ => ()) (Ici 0) := by
  -- the orthant criterion for monotone systems at `a = 0`: `f(0) = 0 ≥ 0`
  exact (ContinuousSystem.isForwardInvariant_Ici_iff_of_monotone hF hf hfc hmono 0).2 h0.ge

-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 2.7, the note
-- after Lemma 2.24.
example {n : Type*} [Fintype n] [DecidableEq n] {s : ContinuousSystem (n → ℝ) Unit Unit}
    (M : Matrix n n ℝ) (b : n → ℝ) (hF : ∀ t x, s.F t x () = M *ᵥ x + b) :
    (∀ t ≥ 0, Monotone (fun x => φ[s]_t x)) ↔ M.IsMetzler := by
  -- the field `x ↦ Mx + b` is globally Lipschitz, so the system is forward complete
  have hfield : ∀ t, s.vectorField (fun _ => ()) t = fun x => M *ᵥ x + b :=
    fun t => funext (hF t)
  have hfc : s.IsForwardComplete (fun _ => ()) :=
    ContinuousSystem.isForwardComplete_of_lipschitz (K := ‖M.toCLM‖₊)
      (by simp only [Function.uncurry_def, hfield]; fun_prop)
      (fun t => by
        rw [hfield]
        exact (M.toCLM.lipschitzWith.add (LipschitzWith.const b)).weaken (by simp))
  -- Kamke–Müller on `X = ℝⁿ`, where the Jacobian is `M` everywhere: the flow is monotone iff
  -- `M` is Metzler
  have hkm := ContinuousSystem.kamke_muller hF (I := fun _ => univ)
    (fun _ => ordConnected_univ) (fun _ => by simp) (J := fun _ => M)
    (fun x _ => (M.toCLM.hasFDerivAt.add_const b).congr_fderiv rfl) continuousOn_const
    (by rw [pi_univ]; exact fun t₀ t₁ x _ _ t _ => mem_univ (x t)) (by rw [pi_univ]; exact hfc 0)
  simpa [monotoneOn_univ] using (hkm.out 1 3 :)

-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 2.7, the note
-- after Lemma 2.24.
example {n : Type*} [Fintype n] [DecidableEq n] {s : ContinuousSystem (n → ℝ) Unit Unit}
    (M : Matrix n n ℝ) (b : n → ℝ) (hF : ∀ t x, s.F t x () = M *ᵥ x + b) :
    s.IsForwardInvariant (fun _ => ()) (Ici 0) ↔ M.IsMetzler ∧ 0 ≤ b := by
  -- Nagumo's criterion for the orthant: `(Mx + b)ᵢ ≥ 0` wherever `x ≥ 0` and `xᵢ = 0`
  rw [ContinuousSystem.isForwardInvariant_Ici_iff hF
    (M.toCLM.lipschitzWith.add (LipschitzWith.const b)).locallyLipschitz 0]
  refine ⟨fun h => ?_, fun ⟨hM, hb⟩ x hx i hi => ?_⟩
  · -- at `x = 0` the condition reads `bᵢ ≥ 0`
    have hb : 0 ≤ b := fun i => by simpa using h 0 (mem_Ici.2 le_rfl) i rfl
    refine ⟨fun i j hij => ?_, hb⟩
    -- at `x = c eⱼ`, `c ≥ 0`, it reads `c Mᵢⱼ + bᵢ ≥ 0`, which fails for large `c` if `Mᵢⱼ < 0`
    by_contra! hneg
    set c := (b i + 1) / -M i j
    have hc : 0 ≤ c := div_nonneg (by linarith [show 0 ≤ b i from hb i]) (by linarith)
    have hMc : M i j * c = -(b i + 1) := by
      simp only [c]
      field_simp [hneg.ne]
    have := h (Pi.single j c) (Pi.single_nonneg.2 hc) i (by simp [hij])
    simp [Matrix.mulVec_single] at this
    linarith
  · -- `(Mx)ᵢ = ∑_{j ≠ i} Mᵢⱼ xⱼ ≥ 0`, as `xᵢ = 0`, and `bᵢ ≥ 0`
    have hMx : 0 ≤ (M *ᵥ x) i := Finset.sum_nonneg fun j _ => by
      rcases eq_or_ne i j with rfl | hij
      · simp [hi]
      · exact mul_nonneg (hM i j hij) (hx j)
    simpa using add_nonneg hMx (hb i)
