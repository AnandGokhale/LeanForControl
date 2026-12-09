/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import LeanForControl.Analysis.LambertW
public import LeanForControl.Comparison.SaturatedDecay
public import LeanForControl.Contraction.Nonexpansive.Monotonicity
public import LeanForControl.Contraction.Norms.Polyhedral
public import LeanForControl.LinearSystems.Stability.DefsStability
public import LeanForControl.ODEs.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Architect

import LeanForControl.ODEs.ComparisonLemma

/-!
# Convergence to equilibria of nonexpansive systems

When do the trajectories of a nonexpansive system converge to an equilibrium?

## Continuous time

In a polyhedral norm, a bounded real-analytic curve cannot move at a constant positive speed:

* `VectorNorm.deriv_eq_zero_of_comap_lpNorm_top_deriv_eq` — a bounded curve, real analytic on
  `(0, ∞)`, whose velocity has constant polyhedral max norm `‖W ẏ(t)‖∞`, is constant;
* `ContinuousSystem.IsTrajectoryOn.eq_equilibrium_of_norm_apply_eq` — for a real-analytic
  field and a polyhedral norm, a bounded trajectory on `[0, ∞)` along which `‖F(x(t))‖` is
  constant is constant, at an equilibrium.

Local asymptotic stability spreads to all of `C`:

* `ContinuousSystem.IsInfinitesimallyContractingOn.radial_comparison` — the radial comparison:
  for a system infinitesimally nonexpansive on `C`, the error `‖x(t') - x⋆‖` exceeds the error
  of a trajectory from the radial point `x⋆ + (R / ‖x(t) - x⋆‖)(x(t) - x⋆)` by at most
  `‖x(t) - x⋆‖ - R`.

For a time-invariant system `ẋ = F(x)` with `osL(F) ≤ 0` on a convex forward invariant set `C`,
solutions from `C` forward complete, and an equilibrium `x⋆ ∈ C` locally asymptotically stable
relative to `C`:

* `ContinuousSystem.globallyAsymptoticallyStableOn_of_locallyAsymptoticallyStableOn` — `x⋆` is
  globally asymptotically stable relative to `C`.

Consequences of global asymptotic stability relative to `C`, stated with only the hypotheses
they use:

* `ContinuousSystem.equilibria_eq_singleton_of_globallyAsymptoticallyStableOn` — `x⋆` is the
  only equilibrium in `C`;
* `ContinuousSystem.isWeakLyapunovFunctionOn_norm_apply_of_globallyAsymptoticallyStableOn`,
  `ContinuousSystem.IsTrajectoryOn.tendsto_norm_apply_of_globallyAsymptoticallyStableOn` — the
  speed `‖F(x)‖` is a weak Lyapunov function for `x⋆` and tends to zero along every trajectory
  from `C`.  The error `‖x - x⋆‖` is a weak Lyapunov function for every equilibrium
  (`ContinuousSystem.isWeakLyapunovFunctionOn_norm_sub_of_oneSidedLipschitz_nonpos`), and it
  tends to zero by global asymptotic stability.

A local exponential estimate `‖y(t) - x⋆‖ ≤ κ e^{-ct} ‖y(0) - x⋆‖`, along the trajectories
starting in `C` within `δ` of `x⋆`, spreads to a linear–exponential bound on all of `C`:

* `effective_decay_threshold_le` — the effective decay threshold
  `δ_ϑ = δ (1 - ϑ) / log(κ/ϑ)` is at most `δ`;
* `ContinuousSystem.IsTrajectoryOn.norm_sub_le_linearExponentialDecay_of_norm_sub_le_mul_exp_mul`
  — every trajectory from `C` satisfies `‖x(t) - x⋆‖ ≤ led((t - t_κ)₊; ‖x(0) - x⋆‖, δ_ϑ, c)`,
  with `t_κ = log κ / c`;
* `ContinuousSystem.globallyAsymptoticallyStableOn_of_norm_sub_le_mul_exp_mul` — `x⋆` is
  globally asymptotically stable relative to `C`, so the consequences above apply.

Without overshoot (`κ = 1`):

* `ContinuousSystem.IsTrajectoryOn.diniDerivRight_norm_sub_le_of_norm_sub_le_exp_mul` — the
  error decays at the saturated rate, `D⁺‖x(t) - x⋆‖ ≤ -c sat_δ(‖x(t) - x⋆‖)`;
* `ContinuousSystem.IsTrajectoryOn.norm_sub_le_linearExponentialDecay_of_norm_sub_le_exp_mul` —
  `‖x(t) - x⋆‖ ≤ led(t; ‖x(0) - x⋆‖, δ, c)`.

The local exponential estimate from a local norm, and from the Jacobian at `x⋆`:

* `VectorNorm.one_le_mul_of_norm_le_mul` — the overshoot factor `κ_glb κ_loc` of two equivalent
  norms is at least `1`;
* `ContinuousSystem.IsTrajectoryOn.norm_sub_le_min_one_mul_exp_mul_of_isContractingOn`,
  `ContinuousSystem.norm_sub_le_mul_exp_mul_of_isContractingOn` — nonexpansive on `C` in the
  norm of `E` and contracting with rate `c` near `x⋆` in a norm `N` gives the local estimate with
  overshoot factor `κ = κ_glb κ_loc`;
* `optimal_comparison_factor_mem_Ioo`, `effective_decay_threshold_lt_optimal`,
  `effective_decay_threshold_optimal_eq` — for `κ > 1`, `δ_ϑ` is largest at
  `ϑ⋆(κ) = -1 / W₋₁(-1/(eκ))`, where it equals `δ ϑ⋆(κ)`; the limits as `κ → 1⁺`
  (`tendsto_optimal_comparison_factor`, `tendsto_overshoot_delay`,
  `tendsto_effective_decay_threshold_optimal`) and the case `κ = 1`
  (`strictMonoOn_effective_decay_threshold_no_overshoot`,
  `tendsto_effective_decay_threshold_no_overshoot`);
* `exists_oneSidedLipschitz_ball_le_of_logNorm_fderiv_neg` — a negative log norm `μ(DF(x⋆)) < 0`
  persists on a ball about `x⋆`;
* `ContinuousSystem.exists_norm_sub_le_mul_exp_mul_of_isHurwitz` — a Hurwitz Jacobian at `x⋆`
  gives the local estimate;
* `ContinuousSystem.norm_sub_le_exp_mul_of_oneSidedLipschitz_le` — strong contraction near `x⋆`
  in the norm of `E` gives it with `κ = 1`; then the error decreases strictly off `x⋆`,
  `ContinuousSystem.IsTrajectoryOn.diniDerivRight_norm_sub_neg_of_norm_sub_le_exp_mul`, and the
  speed decays exponentially near `x⋆`,
  `ContinuousSystem.IsTrajectoryOn.norm_apply_le_exp_mul_of_oneSidedLipschitz_le_of_norm_sub_le`.

## Discrete time

* `DiscreteSystem.IsContractingOn.radial_comparison` — the radial comparison for a system
  nonexpansive on `C`.

For a time-invariant system `x⁺ = T(x)` with `T` nonexpansive on a convex set `C` that it maps
into itself, and a fixed point `x⋆ ∈ C` locally asymptotically stable relative to `C`:

* `globallyAsymptoticallyStableOn_of_locallyAsymptoticallyStableOn_of_lipschitzOnWith` —
  `x⋆` is globally asymptotically stable relative to `C`;
* `DiscreteSystem.fixedPoints_eq_singleton_of_globallyAsymptoticallyStableOn` — `x⋆` is the only
  fixed point in `C`;
* `DiscreteSystem.isWeakLyapunovFunctionOn_norm_apply_sub_of_globallyAsymptoticallyStableOn`,
  `DiscreteSystem.IsTrajectoryOn.tendsto_norm_apply_sub_of_globallyAsymptoticallyStableOn` — the
  residual `‖T(x) - x‖` is a weak Lyapunov function for `x⋆` and tends to zero along every
  trajectory from `C`.  The error `‖x - x⋆‖` is a weak Lyapunov function for every fixed point
  (`DiscreteSystem.isWeakLyapunovFunctionOn_norm_sub_of_lipschitzOnWith`), and it tends to zero
  by global asymptotic stability.
-/

@[expose] public section

open Set

/-! ## Continuous time -/

namespace VectorNorm

variable {n : Type*} [Fintype n]

/-- **Bounded analytic curves with velocity of constant polyhedral max norm are constant**: for
`W ∈ ℝ^{m×n}` with full column rank, if `y` is bounded and real analytic on `(0, ∞)` and
`‖W ẏ(t)‖∞` is constant there, then `ẏ ≡ 0` on `(0, ∞)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.2 (ii). -/
@[blueprint "ctds:ex:analytic-velocity-polyhedral:ii"
  (title := "Analytic curves with velocity of constant polyhedral norm")
  (statement := /-- Let $W \in \mathbb{R}^{m \times n}$ have full column rank and let
    $\|x\|_W = \|W x\|_\infty$ be its polyhedral max norm (\cref{def:vectorNorm-comap}).  If
    $y : (0, \infty) \to \mathbb{R}^n$ is bounded and real analytic and
    $t \mapsto \|\dot y(t)\|_W$ is constant, then $\dot y \equiv \mathbf{0}_n$, that is, $y$ is
    constant.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.2~(ii). -/)
  (proof := /-- Let $v \ge 0$ be the constant value of $\|\dot y(t)\|_W$ and suppose $v > 0$.  For
    each $w$ in the finite set $\mathcal{W} = \{\pm w_1, \dots, \pm w_m\}$ of rows of $W$ and
    $-W$, the function $q_w(t) = w^\top \dot y(t) - v$ is real analytic on $(0, \infty)$.  By
    \cref{ctds:ex:analytic-velocity-polyhedral:i}, at each $t > 0$ the maximum of
    $w^\top \dot y(t)$ over $w \in \mathcal{W}$ is $v$, so every $t > 0$ is a zero of some
    $q_w$.  Suppose that no $q_w$ vanishes identically on $(0, \infty)$.  By the identity theorem
    for real-analytic functions on the connected set $(0, \infty)$, the zeros of each $q_w$ do
    not accumulate at $1$: each $q_w$ is nonzero on a punctured neighborhood of $1$.  Since
    $\mathcal{W}$ is finite, all $q_w$ are nonzero on a common punctured neighborhood of $1$,
    and at a point $t > 0$ of it no $q_w$ vanishes: a contradiction.  So $q_w \equiv 0$ for some
    $w \in \mathcal{W}$.  Then $\frac{d}{dt} w^\top y(t) = v$ for $t > 0$, and by the mean value
    theorem $w^\top y(t) = w^\top y(1) + v (t - 1)$ for every $t > 1$, which is unbounded, while
    $y$ is bounded: a contradiction.  So $v = 0$, that is, $W \dot y(t) = \mathbf{0}$, and
    $\dot y(t) = \mathbf{0}_n$ since $W$ has full column rank. -/)]
theorem deriv_eq_zero_of_comap_lpNorm_top_deriv_eq {m : Type*} [Fintype m] {W : Matrix m n ℝ}
    (hW : Function.Injective W.mulVecLin)
    {y : ℝ → n → ℝ} {v : ℝ}
    (hy : AnalyticOnNhd ℝ y (Ioi 0))
    (hbdd : Bornology.IsBounded (y '' Ioi 0))
    (hv : ∀ t ∈ Ioi 0, (lpNorm ℝ ⊤).comap W.mulVecLin hW (deriv y t) = v) :
    ∀ t ∈ Ioi 0, deriv y t = 0 := by
  suffices hv0 : v = 0 from fun t ht => (map_eq_zero_iff_eq_zero _).1 ((hv t ht).trans hv0)
  have h1 : (1 : ℝ) ∈ Ioi 0 := mem_Ioi.2 one_pos
  by_contra hv0
  have hvpos : 0 < v := (hv 1 h1 ▸ apply_nonneg _ _).lt_of_ne' hv0
  have : Nonempty m := by
    have h1 : deriv y 1 ≠ 0 := fun h => hv0 (by rw [← hv 1 h1, h, map_zero])
    obtain ⟨i, -⟩ := Function.ne_iff.1 ((map_ne_zero_iff _ hW).2 h1)
    exact ⟨i⟩
  -- `w ↦ wᵀ x` as a continuous linear functional
  let L (w : n → ℝ) : (n → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ w)
  have hL (w x : n → ℝ) : L w x = w ⬝ᵥ x := rfl
  set 𝒲 := range W ∪ range (-W)
  -- some `qᵥ(t) = wᵀ ẏ(t) - v` vanishes identically on `(0, ∞)`
  obtain ⟨w, -, hw⟩ : ∃ w ∈ 𝒲, EqOn (fun t => w ⬝ᵥ deriv y t - v) 0 (Ioi 0) := by
    by_contra! h
    have hq (w : n → ℝ) : AnalyticOnNhd ℝ (fun t => w ⬝ᵥ deriv y t - v) (Ioi 0) :=
      ((L w).comp_analyticOnNhd hy.deriv).sub analyticOnNhd_const
    -- none of the finitely many `q_w` has zeros accumulating at `1`
    have hne : ∀ᶠ t in nhdsWithin (1 : ℝ) {1}ᶜ, t ∈ Ioi 0 ∧ ∀ w ∈ 𝒲, w ⬝ᵥ deriv y t - v ≠ 0 := by
      refine (eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds one_pos)).and
        (((finite_range W).union (finite_range _)).eventually_all.2 fun w hw => ?_)
      exact Filter.not_frequently.1 <| mt ((hq w).eqOn_zero_of_preconnected_of_frequently_eq_zero
        isPreconnected_Ioi h1) (h w hw)
    obtain ⟨t, ht, hqt⟩ := hne.exists
    obtain ⟨w, hw𝒲, hwt⟩ := (isGreatest_dotProduct_comap_lpNorm_top hW (deriv y t)).1
    exact hqt w hw𝒲 (sub_eq_zero.2 (hwt.trans (hv t ht)))
  -- then `wᵀ y(t) = wᵀ y(1) + v (t - 1)` grows without bound, while `y` is bounded
  obtain ⟨M, hM⟩ := ((L w).lipschitzWith.isBounded_image hbdd).bddAbove
  set t := 1 + (|M - w ⬝ᵥ y 1| + 1) / v
  have ht : 1 < t := lt_add_of_pos_right _ (by positivity)
  have hderiv (s : ℝ) (hs : s ∈ Ioi 0) : HasDerivAt (fun s => w ⬝ᵥ y s) v s := by
    have hws := hw hs
    simp only [Pi.zero_apply, sub_eq_zero] at hws
    have := (L w).hasFDerivAt.comp_hasDerivAt s ((hy s hs).differentiableAt.hasDerivAt)
    rw [hL, hws] at this
    exact this
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope (fun s => w ⬝ᵥ y s) (fun _ => v) ht
    (fun s hs => (hderiv s (one_pos.trans_le hs.1)).continuousAt.continuousWithinAt)
    (fun s hs => hderiv s (one_pos.trans hs.1))
  have hMt := hM ⟨y t, mem_image_of_mem _ (one_pos.trans ht), rfl⟩
  rw [eq_div_iff (sub_pos.2 ht).ne'] at hc
  simp only [hL, t, add_sub_cancel_left, mul_div_cancel₀ _ hv0] at hc hMt
  linarith [le_abs_self (M - w ⬝ᵥ y 1)]

end VectorNorm

namespace ContinuousSystem

variable {n Y : Type*} [Fintype n] {N : VectorNorm ℝ (n → ℝ)}
  {s : ContinuousSystem (WithVectorNorm N) Unit Y} {F : WithVectorNorm N → WithVectorNorm N}
  {C : Set (WithVectorNorm N)} {x : ℝ → WithVectorNorm N} {v : ℝ}

/-- **A bounded solution with velocity of constant polyhedral norm is an equilibrium**: for the
time-invariant system `ẋ = F(x)` on `ℝⁿ` with a polyhedral norm, `F` real analytic on a
neighborhood of `C`, a bounded trajectory on `[0, ∞)` with values in `C` along which `‖F(x(t))‖`
is constant is constant, and its value is an equilibrium.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.2 (iv). -/
@[blueprint "ctds:ex:analytic-velocity-polyhedral:iv"
  (title := "Bounded solutions with velocity of constant polyhedral norm are equilibria")
  (statement := /-- Let $\|\cdot\|$ be a polyhedral norm on $\mathbb{R}^n$
    (\cref{ctds:sec:properties-norms:polyhedral}) and consider the time-invariant system
    $\dot x = F(x)$, with $F$ real analytic at every point of $C \subseteq \mathbb{R}^n$, hence on
    an open neighborhood of $C$.  Let $x$ be a trajectory on $[0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}) that remains in $C$ and is bounded.  If
    $t \mapsto \|F(x(t))\|$ is constant on $[0, \infty)$, then $x$ is constant on $[0, \infty)$
    and $F(x(0)) = \mathbf{0}_n$: $x(0)$ is an equilibrium.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.2~(iv). -/)
  (proof := /-- By \cref{thm:continuousSystem-isTrajectoryOn-analyticOnNhd} on the open interval
    $(0, \infty)$, $x$ is real analytic there, and $\dot x(t) = F(x(t))$ for $t > 0$
    (\cref{thm:continuousSystem-isTrajectoryOn-iff-isIntegralCurveOn}; $F$ is continuous on a
    neighborhood of $C$).  By \cref{ctds:ex:polyhedral-norms:ii}, $\|\cdot\| = \|W \cdot\|_\infty$
    for some $W$ with full column rank, so $t \mapsto \|W \dot x(t)\|_\infty$ is constant on
    $(0, \infty)$.  Since $x$ is bounded and real analytic,
    \cref{ctds:ex:analytic-velocity-polyhedral:ii} gives $\dot x \equiv \mathbf{0}_n$ on
    $(0, \infty)$, so $x$ is constant on $(0, \infty)$ and, being continuous on $[0, \infty)$
    (\cref{lem:continuousSystem-isTrajectoryOn-continuousOn}), on $[0, \infty)$.  Finally
    $F(x(0)) = F(x(1)) = \dot x(1) = \mathbf{0}_n$. -/)]
theorem IsTrajectoryOn.eq_equilibrium_of_norm_apply_eq
    (hN : N.IsPolyhedral)
    (hF : ∀ t x, s.F t x () = F x)
    (hFC : AnalyticOnNhd ℝ F C)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hxC : MapsTo x (Ici 0) C)
    (hbdd : Bornology.IsBounded (x '' Ici 0))
    (hv : ∀ t ∈ Ici 0, ‖F (x t)‖ = v) :
    (∀ t ∈ Ici 0, x t = x 0) ∧ F (x 0) = 0 := by
  have hx' := hx.mono Ioi_subset_Ici_self
  have hxC' := hxC.mono_left Ioi_subset_Ici_self
  -- `ẋ(t) = F(x(t))` for `t > 0`
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt x (F (x t)) t := by
    have hcont : ContinuousOn (fun τ => s.vectorField (fun _ => ()) τ (x τ)) (Ioi 0) := by
      simp only [vectorField, hF]
      exact hFC.continuousOn.comp (hx'.continuousOn ordConnected_Ioi) hxC'
    intro t ht
    simpa [vectorField, hF] using
      (hx'.isIntegralCurveOn ordConnected_Ioi hcont t ht).hasDerivAt (isOpen_Ioi.mem_nhds ht)
  -- in coordinates, `y(t) = x(t)` is a bounded analytic curve with `‖W ẏ(t)‖∞ = v`
  obtain ⟨m, W, hW, hNW⟩ := hN.exists_eq_comap_lpNorm_top
  let e := ((WithVectorNorm.continuousLinearEquiv N).symm : WithVectorNorm N →L[ℝ] n → ℝ)
  have hdy (t : ℝ) (ht : t ∈ Ioi 0) : deriv (e ∘ x) t = e (F (x t)) :=
    (e.hasFDerivAt.comp_hasDerivAt t (hderiv t ht)).deriv
  have hy0 := VectorNorm.deriv_eq_zero_of_comap_lpNorm_top_deriv_eq hW (v := v)
    (e.comp_analyticOnNhd (hx'.analyticOnNhd hF hFC isOpen_Ioi hxC'))
    (by rw [image_comp]; exact e.lipschitzWith.isBounded_image (hbdd.subset (image_mono
      Ioi_subset_Ici_self)))
    (fun t ht => by rw [hdy t ht, ← hNW]; exact hv t (mem_Ici.2 (le_of_lt ht)))
  have hF0 (t : ℝ) (ht : t ∈ Ioi 0) : F (x t) = 0 :=
    (WithVectorNorm.continuousLinearEquiv N).symm.injective (by
      rw [map_zero]; exact (hdy t ht).symm.trans (hy0 t ht))
  -- so `x` is constant on `(0, ∞)`, and by continuity on `[0, ∞)`
  have hconst (t : ℝ) (ht : t ∈ Ioi 0) : x t = x 1 :=
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun τ hτ => (hderiv τ hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ => (hderiv τ hτ).deriv.trans (hF0 τ hτ)) ht (mem_Ioi.2 one_pos)
  have h0 : x 0 = x 1 :=
    tendsto_nhds_unique (((hx.continuousOn ordConnected_Ici) 0 self_mem_Ici).mono
      Ioi_subset_Ici_self)
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (hconst t ht).symm))
  refine ⟨fun t ht => ?_, by rw [h0]; exact hF0 1 (mem_Ioi.2 one_pos)⟩
  rcases (mem_Ici.1 ht).eq_or_lt with rfl | ht
  · rfl
  · rw [hconst t ht, h0]

end ContinuousSystem

namespace ContinuousSystem

section RadialComparison

variable {E U Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {s : ContinuousSystem E U Y} {u : ℝ → U} {C : Set E}

/-- The radial point `x⋆ + (R / ‖p - x⋆‖)(p - x⋆)`, for `R ≤ ‖p - x⋆‖`, lies on the segment from
`x⋆` to `p`, at distance at most `‖p - x⋆‖ - R` from `p`. -/
private lemma _root_.norm_sub_radialPoint_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p xstar : V} {R : ℝ} (hR : R ≤ ‖p - xstar‖) :
    ‖p - (xstar + (R / ‖p - xstar‖) • (p - xstar))‖ ≤ ‖p - xstar‖ - R := by
  -- `p - x̃ = (1 - R / ‖p - x⋆‖) (p - x⋆)`
  have h : p - (xstar + (R / ‖p - xstar‖) • (p - xstar)) =
      (1 - R / ‖p - xstar‖) • (p - xstar) := by
    rw [sub_smul, one_smul]
    abel
  rcases (norm_nonneg (p - xstar)).eq_or_lt with hd | hd
  · rw [h, norm_smul, ← hd, mul_zero]
    linarith
  · rw [h, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ((div_le_one hd).2 hR)), sub_mul,
      div_mul_cancel₀ _ hd.ne', one_mul]

/-- **Radial comparison**: for a system infinitesimally nonexpansive on `C`, let `x` and `y` be
trajectory segments on `[t, t']` with values in `C`, where `y` starts at the radial point
`y(t) = x⋆ + (R / ‖x(t) - x⋆‖)(x(t) - x⋆)` with `R ≤ ‖x(t) - x⋆‖`.  Then
`‖x(t') - x⋆‖ ≤ ‖x(t) - x⋆‖ - R + ‖y(t') - x⋆‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (6.17). -/
@[blueprint "ctds:eq:radial-comparison"
  (title := "Radial comparison")
  (statement := /-- Let the system be infinitesimally nonexpansive on $C$
    (\cref{def:continuousSystem-isInfinitesimallyContractingOn}, rate $0$), let
    $x^\star \in E$, $t \le t'$, and let $x$ and $y$ be trajectories on $[t, t']$
    (\cref{def:continuousSystem-isTrajectoryOn}) with values in $C$.  Write
    $d(\tau) = \|x(\tau) - x^\star\|$ and let $R \le d(t)$.  If $y$ starts at the radial point
    \[ y(t) = \widetilde{x} = x^\star + \frac{R}{d(t)} \bigl(x(t) - x^\star\bigr), \]
    then
    \[ d(t') \le d(t) - R + \|y(t') - x^\star\|. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(6.17). -/)
  (proof := /-- We show
    \[ d(t') \le \|x(t') - y(t')\| + \|y(t') - x^\star\| \le d(t) - R + \|y(t') - x^\star\|. \]
    The points $x^\star$, $\widetilde{x}$ and $x(t)$ are aligned:
    $x(t) - \widetilde{x} = (1 - R/d(t)) (x(t) - x^\star)$, and $1 - R/d(t) \ge 0$, so
    $\|x(t) - \widetilde{x}\| = d(t) - R$ when $d(t) > 0$; when $d(t) = 0$, then
    $\widetilde{x} = x^\star = x(t)$ and $R \le 0$, so $\|x(t) - \widetilde{x}\| = 0 \le d(t) - R$.
    The triangle inequality gives the first inequality, and \cref{ctds:thm:monotonicity:i}
    applied to $x$ and $y$ on $[t, t']$ gives
    $\|x(t') - y(t')\| \le \|x(t) - \widetilde{x}\| \le d(t) - R$. -/)]
theorem IsInfinitesimallyContractingOn.radial_comparison {x y : ℝ → E} {xstar : E}
    {t t' R : ℝ}
    (hs : s.IsInfinitesimallyContractingOn u C 0)
    (hx : s.IsTrajectoryOn u x (Icc t t'))
    (hy : s.IsTrajectoryOn u y (Icc t t'))
    (hxC : MapsTo x (Icc t t') C)
    (hyC : MapsTo y (Icc t t') C)
    (htt' : t ≤ t')
    (hR : R ≤ ‖x t - xstar‖)
    (hy₀ : y t = xstar + (R / ‖x t - xstar‖) • (x t - xstar)) :
    ‖x t' - xstar‖ ≤ ‖x t - xstar‖ - R + ‖y t' - xstar‖ := by
  calc ‖x t' - xstar‖ ≤ ‖x t' - y t'‖ + ‖y t' - xstar‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖x t - y t‖ + ‖y t' - xstar‖ := by
        gcongr
        exact hs.antitoneOn_norm_sub hx hy hxC hyC ⟨le_rfl, htt'⟩ ⟨htt', le_rfl⟩ htt'
    _ ≤ ‖x t - xstar‖ - R + ‖y t' - xstar‖ := by
        gcongr
        rw [hy₀]
        exact norm_sub_radialPoint_le hR

end RadialComparison

section LocalToGlobal

open Filter Topology
open scoped LogNorm

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {s : ContinuousSystem E Unit Y} {F : E → E} {C : Set E} {xstar : E}

/-- One round of the radial comparison: if every trajectory from `C` within `δ` of `x⋆` satisfies
`‖y(u) - x⋆‖ ≤ κ e^{-cu} ‖y(0) - x⋆‖`, then every trajectory `x` on `[0, ∞)` from `C` satisfies
`d(t + u) ≤ d(t) - m + κ e^{-cu} m`, with `d = ‖x - x⋆‖` and `m = min {d(t), δ}`: the local
estimate from time `t` if `d(t) ≤ δ`, the radial comparison with a trajectory from the radial
point at distance `δ` otherwise. -/
private lemma IsTrajectoryOn.norm_sub_add_le_of_norm_sub_le_mul_exp_mul {x : ℝ → E}
    {c δ κ t u : ℝ}
    (hF : ∀ t x, s.F t x () = F x)
    (hosL : osL F on C ≤ 0)
    (hC_conv : Convex ℝ C)
    (hC_inv : s.IsForwardInvariant (fun _ => ()) C)
    (hcomplete : s.IsForwardCompleteOn (fun _ => ()) 0 C)
    (hxstar : xstar ∈ C)
    (hδ : 0 < δ)
    (hloc : ∀ y : ℝ → E, s.IsTrajectoryOn (fun _ => ()) y (Ici 0) → y 0 ∈ C →
      ‖y 0 - xstar‖ ≤ δ →
      ∀ t ∈ Ici (0 : ℝ), ‖y t - xstar‖ ≤ κ * Real.exp (-c * t) * ‖y 0 - xstar‖)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hx₀ : x 0 ∈ C)
    (ht : 0 ≤ t)
    (hu : 0 ≤ u) :
    ‖x (t + u) - xstar‖ ≤ ‖x t - xstar‖ - min ‖x t - xstar‖ δ +
      κ * Real.exp (-c * u) * min ‖x t - xstar‖ δ := by
  have hFC : ∀ t₀, s.IsForwardCompleteOn (fun _ => ()) t₀ C := hcomplete.of_zero hF
  -- trajectories on `[t₀, ∞)` that start in `C` stay in `C`
  have hstay {t₀ : ℝ} {z : ℝ → E} (hz : s.IsTrajectoryOn (fun _ => ()) z (Ici t₀))
      (hz₀ : z t₀ ∈ C) : MapsTo z (Ici t₀) C := fun τ hτ =>
    hC_inv t₀ τ z (hz.mono Icc_subset_Ici_self) hz₀ τ ⟨hτ, le_rfl⟩
  -- the local estimate along a trajectory from time `t`, applied to its shift to time `0`
  have hlocal {z : ℝ → E} (hz : s.IsTrajectoryOn (fun _ => ()) z (Ici t)) (hzC : z t ∈ C)
      (hzδ : ‖z t - xstar‖ ≤ δ) :
      ‖z (u + t) - xstar‖ ≤ κ * Real.exp (-c * u) * ‖z t - xstar‖ := by
    simpa using hloc _ (hz.comp_add_of_mapsTo (fun _ _ => funext₂ fun _ _ => by rw [hF, hF]) t
      fun τ hτ => by simpa using hτ) (by simpa using hzC) (by simpa using hzδ) u hu
  have hxC := hstay hx hx₀
  rw [add_comm t u]
  rcases le_or_gt ‖x t - xstar‖ δ with hd | hd
  · -- near `x⋆`: the local estimate along `x` from time `t`
    rw [min_eq_left hd, sub_self, zero_add]
    exact hlocal (hx.mono (Ici_subset_Ici.2 ht)) (hxC ht) hd
  -- far from `x⋆`: the radial point `x̃` at distance `δ` lies in `C`
  rw [min_eq_right hd.le]
  have hd₀ : 0 < ‖x t - xstar‖ := hδ.trans hd
  have hpC : xstar + (δ / ‖x t - xstar‖) • (x t - xstar) ∈ C :=
    hC_conv.add_smul_sub_mem hxstar (hxC ht) ⟨by positivity, (div_le_one hd₀).2 hd.le⟩
  -- a trajectory `y` on `[t, ∞)` from `x̃`, which stays in `C`
  obtain ⟨y, hy, hyx⟩ := hFC t t (fun _ => xstar + (δ / ‖x t - xstar‖) • (x t - xstar)) le_rfl
    (isTrajectoryOn_of_subsingleton (subsingleton_Icc_of_ge le_rfl)) hpC
  have hy₀ : y t = xstar + (δ / ‖x t - xstar‖) • (x t - xstar) := hyx ⟨le_rfl, le_rfl⟩
  have hyC := hstay hy (hy₀ ▸ hpC)
  have hyδ : ‖y t - xstar‖ = δ := by
    rw [hy₀, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hd₀.ne']
  -- the radial comparison on `[t, u + t]`
  have hs : s.IsInfinitesimallyContractingOn (fun _ => ()) C 0 := .of_forall fun t => by
    rw [vectorField_eq_of_timeInvariant hF]
    simpa using hosL
  have hsub : Icc t (u + t) ⊆ Ici 0 := fun τ hτ => ht.trans hτ.1
  calc ‖x (u + t) - xstar‖ ≤ ‖x t - xstar‖ - δ + ‖y (u + t) - xstar‖ :=
        hs.radial_comparison (hx.mono hsub) (hy.mono Icc_subset_Ici_self) (hxC.mono_left hsub)
          (hyC.mono_left Icc_subset_Ici_self) (le_add_of_nonneg_left hu) hd.le hy₀
    _ ≤ ‖x t - xstar‖ - δ + κ * Real.exp (-c * u) * δ := by
        gcongr
        exact (hlocal hy (hyC self_mem_Ici) hyδ.le).trans_eq (by rw [hyδ])

/-- A trajectory of a time-invariant system on `[t₀, ∞)` converges if its time shift to
`[0, ∞)` does. -/
private lemma IsTrajectoryOn.tendsto_of_tendsto_comp_add {x : ℝ → E} {t₀ : ℝ} {l : Filter E}
    (hF : ∀ t x, s.F t x () = F x)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici t₀))
    (h : s.IsTrajectoryOn (fun _ => ()) (fun t => x (t + t₀)) (Ici 0) →
      Tendsto (fun t => x (t + t₀)) atTop l) :
    Tendsto x atTop l := by
  have hshift := h (hx.comp_add_of_mapsTo (fun _ _ => funext₂ fun _ _ => by rw [hF, hF]) t₀
    fun t ht => by simpa using ht)
  refine (hshift.comp (tendsto_atTop_add_const_right _ (-t₀) tendsto_id)).congr fun t => ?_
  simp

/-- **Local-to-global asymptotic stability**: for the time-invariant system `ẋ = F(x)`, with
`osL(F) ≤ 0` on a convex forward invariant set `C` and solutions from `C` forward complete, an
equilibrium `x⋆ ∈ C` that is locally asymptotically stable relative to `C` is globally
asymptotically stable relative to `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.7 (ii). -/
@[blueprint "ctds:thm:convergence:ii"
  (title := "Local-to-global asymptotic stability")
  (statement := /-- Consider the time-invariant system $\dot x = F(x)$, with
    $\operatorname{osL}(F) \le 0$ on $C$ (\cref{def:oneSidedLipschitz}), where $C$ is convex
    and forward invariant (\cref{def:continuousSystem-isForwardInvariant}) and solutions from $C$
    are forward complete from time $0$ (\cref{def:continuousSystem-isForwardCompleteOn}).  Let
    $x^\star \in C$ with $F(x^\star) = 0$.  If $x^\star$ is locally asymptotically stable
    relative to $C$ (\cref{def:continuousSystem-locallyAsymptoticallyStableOn}), then $x^\star$
    is globally asymptotically stable relative to $C$
    (\cref{def:continuousSystem-globallyAsymptoticallyStableOn}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.7 (ii). -/)
  (proof := /-- The equation does not depend on time, so time shifts of trajectories are
    trajectories (\cref{lem:continuousSystem-isTrajectoryOn-comp-add}).  \emph{Stability}
    relative to $C$ is \cref{ctds:thm:monotonicity:iii:stable}.  \emph{Forward completeness}
    from $C$ at an initial time $t_0 \ge 0$ follows from forward completeness at time $0$ by
    shifting time by $t_0$.  In particular, from every $p \in C$ and every initial time there is a
    trajectory on $[t_0, \infty)$: extend the trivial trajectory on $[t_0, t_0]$
    (\cref{lem:continuousSystem-isTrajectoryOn-of-subsingleton}); it stays in $C$ by forward
    invariance.

    \emph{Convergence.}  Local asymptotic stability at the initial time $0$ gives $c > 0$; let
    $R = c/2$.  By the time shift, every trajectory on $[t_1, \infty)$ starting in
    $W_R = C \cap \bar B(x^\star, R)$ converges to $x^\star$, for every $t_1$.  Let $x$ be a
    trajectory on $[t_0, \infty)$ with $x(t_0) \in C$; it stays in $C$.  Let $\bar d \ge 0$ be
    the infimum of the error $d(t) = \|x(t) - x^\star\|$ over $t \ge t_0$.  If $d(t_1) \le R$
    at some time $t_1$, then $x(t_1) \in W_R$, so $x(t) \to x^\star$.  Otherwise $d(t) > R$ for
    all $t \ge t_0$.  Fix such a $t$; the radial point
    $\widetilde{x} = x^\star + (R/d(t))(x(t) - x^\star)$ is a convex combination of $x^\star$
    and $x(t)$, so it lies in $W_R$.  Let $y$ be a trajectory on
    $[t, \infty)$ from $\widetilde{x}$; it stays in $C$ and converges to $x^\star$.  The radial
    comparison (\cref{ctds:eq:radial-comparison}) gives, for every $u \ge 0$,
    \[ d(t + u) \le d(t) - R + \|y(t + u) - x^\star\|. \]
    Since $d(t + u) \ge \bar d$, letting $u \to \infty$ gives $\bar d \le d(t) - R$, and taking
    the infimum over $t$ gives $\bar d \le \bar d - R$, a contradiction since $R > 0$. -/)]
theorem globallyAsymptoticallyStableOn_of_locallyAsymptoticallyStableOn
    (hF : ∀ t x, s.F t x () = F x)
    (hosL : osL F on C ≤ 0)
    (hC_conv : Convex ℝ C)
    (hC_inv : s.IsForwardInvariant (fun _ => ()) C)
    (hcomplete : s.IsForwardCompleteOn (fun _ => ()) 0 C)
    (hxstar : xstar ∈ C)
    (hFxstar : F xstar = 0)
    (hlas : s.LocallyAsymptoticallyStableOn C xstar) :
    s.GloballyAsymptoticallyStableOn C xstar := by
  have hs : s.IsInfinitesimallyContractingOn (fun _ => ()) C 0 := .of_forall fun t => by
    rw [vectorField_eq_of_timeInvariant hF]
    simpa using hosL
  have hFC : ∀ t₀, s.IsForwardCompleteOn (fun _ => ()) t₀ C := hcomplete.of_zero hF
  -- trajectories on `[t₀, ∞)` that start in `C` stay in `C`
  have hstay {t₀ : ℝ} {z : ℝ → E} (hz : s.IsTrajectoryOn (fun _ => ()) z (Ici t₀))
      (hz₀ : z t₀ ∈ C) : MapsTo z (Ici t₀) C := fun t ht =>
    hC_inv t₀ t z (hz.mono Icc_subset_Ici_self) hz₀ t ⟨ht, le_rfl⟩
  -- every trajectory starting in `C` within `R < c` of `x⋆`, at any time, converges to `x⋆`
  obtain ⟨c, hc, -, hconv⟩ := hlas.2 0 le_rfl
  obtain ⟨R, hR, hRc⟩ : ∃ R, 0 < R ∧ R < c := ⟨c / 2, half_pos hc, half_lt_self hc⟩
  have hattr (t₁ : ℝ) (z : ℝ → E) (hz : s.IsTrajectoryOn (fun _ => ()) z (Ici t₁))
      (hzC : z t₁ ∈ C) (hzR : ‖z t₁ - xstar‖ ≤ R) : Tendsto z atTop (𝓝 xstar) :=
    hz.tendsto_of_tendsto_comp_add hF fun hz' =>
      hconv _ hz' (by simpa using hzC) (by simpa using hzR.trans_lt hRc)
  refine ⟨stableOn_of_oneSidedLipschitz_nonpos hF hosL hC_inv hxstar hFxstar,
    fun t₀ _ => ⟨hFC t₀, fun x hx hx₀ => ?_⟩⟩
  have hxC := hstay hx hx₀
  -- the error `d(t) = ‖x(t) - x⋆‖` reaches `R`
  obtain ⟨t₁, ht₁, hxt₁⟩ : ∃ t₁ ∈ Ici t₀, ‖x t₁ - xstar‖ ≤ R := by
    by_contra! hfar
    -- `d̄`, the infimum of `d` on `[t₀, ∞)`, and a time `t` with `d(t) < d̄ + R / 2`
    have hbdd : BddBelow ((fun t => ‖x t - xstar‖) '' Ici t₀) :=
      ⟨0, by rintro _ ⟨t, -, rfl⟩; exact norm_nonneg _⟩
    obtain ⟨_, ⟨t, ht, rfl⟩, hdt⟩ := exists_lt_of_csInf_lt (nonempty_Ici.image _)
      (lt_add_of_pos_right (sInf ((fun t => ‖x t - xstar‖) '' Ici t₀)) (half_pos hR))
    have hd : 0 < ‖x t - xstar‖ := hR.trans (hfar t ht)
    -- the radial point `x̃` lies in `C`
    have hradC : xstar + (R / ‖x t - xstar‖) • (x t - xstar) ∈ C :=
      hC_conv.add_smul_sub_mem hxstar (hxC ht) ⟨by positivity, (div_le_one hd).2 (hfar t ht).le⟩
    -- the trajectory `y` from `x̃`, with `‖x̃ - x⋆‖ = R`, converges to `x⋆`
    obtain ⟨y, hy, hyx⟩ := hFC t t (fun _ => xstar + (R / ‖x t - xstar‖) • (x t - xstar)) le_rfl
      (isTrajectoryOn_of_subsingleton (subsingleton_Icc_of_ge le_rfl)) hradC
    have hy₀ : y t = xstar + (R / ‖x t - xstar‖) • (x t - xstar) := hyx ⟨le_rfl, le_rfl⟩
    have hyC := hstay hy (hy₀ ▸ hradC)
    have hylim := hattr t y hy (hyC self_mem_Ici) (by
      rw [hy₀, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hd.ne'])
    obtain ⟨u, hyu, htu⟩ :=
      ((hylim.eventually (Metric.ball_mem_nhds xstar (half_pos hR))).and
        (eventually_ge_atTop t)).exists
    rw [dist_eq_norm] at hyu
    -- the radial comparison on `[t, u]`, against `d̄ ≤ d(u)`
    have hsub : Icc t u ⊆ Ici t₀ := fun τ hτ => mem_Ici.2 ((mem_Ici.1 ht).trans hτ.1)
    have hcomp := hs.radial_comparison (hx.mono hsub) (hy.mono Icc_subset_Ici_self)
      (hxC.mono_left hsub) (hyC.mono_left Icc_subset_Ici_self) htu (hfar t ht).le hy₀
    have hdu := csInf_le hbdd ⟨u, (mem_Ici.1 ht).trans htu, rfl⟩
    simp only at hdu
    linarith
  exact hattr t₁ x (hx.mono (Ici_subset_Ici.2 ht₁)) (hxC ht₁) hxt₁

/-- **A globally asymptotically stable equilibrium is the only one**: for the time-invariant
system `ẋ = F(x)`, an equilibrium `x⋆ ∈ C` that is globally asymptotically stable relative to
`C` is the only equilibrium in `C`: `E_F = {z ∈ C | F z = 0} = {x⋆}`.  With
`ContinuousSystem.globallyAsymptoticallyStableOn_of_locallyAsymptoticallyStableOn`, this holds
for a locally asymptotically stable equilibrium when `osL(F) ≤ 0` on a convex forward invariant
set `C` from which solutions are forward complete.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.7 (ii). -/
@[blueprint "ctds:thm:convergence:ii:unique"
  (title := "A globally asymptotically stable equilibrium is the unique equilibrium")
  (statement := /-- Consider the time-invariant system $\dot x = F(x)$ and let $x^\star \in C$
    with $F(x^\star) = 0$.  If $x^\star$ is globally asymptotically stable relative to $C$
    (\cref{def:continuousSystem-globallyAsymptoticallyStableOn}), then $x^\star$ is the unique
    equilibrium in $C$: $E_F = \{z \in C : F(z) = 0\} = \{x^\star\}$.  By
    \cref{ctds:thm:convergence:ii}, this holds under the hypotheses there.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.7 (ii). -/)
  (proof := /-- $x^\star \in E_F$ by hypothesis.  Let $z \in E_F$.  The constant curve
    $t \mapsto z$ is a trajectory on $[0, \infty)$
    (\cref{lem:continuousSystem-isTrajectoryOn-const}) starting in $C$, so by global asymptotic
    stability it converges to $x^\star$; a constant curve converges only to its value, so
    $z = x^\star$.  That is, any other equilibrium would be a constant trajectory not converging
    to $x^\star$. -/)]
theorem equilibria_eq_singleton_of_globallyAsymptoticallyStableOn
    (hF : ∀ t x, s.F t x () = F x)
    (hxstar : xstar ∈ C)
    (hFxstar : F xstar = 0)
    (hgas : s.GloballyAsymptoticallyStableOn C xstar) :
    {z ∈ C | F z = 0} = {xstar} := by
  ext z
  refine ⟨fun ⟨hz, hFz⟩ => ?_, fun hz => by rw [mem_singleton_iff.1 hz]; exact ⟨hxstar, hFxstar⟩⟩
  -- the constant trajectory at the equilibrium `z` converges to `x⋆`
  have hconst : s.IsTrajectoryOn (fun _ => ()) (fun _ => z) (Ici 0) :=
    isTrajectoryOn_const fun t => by rw [vectorField_eq_of_timeInvariant hF, hFz]
  exact tendsto_const_nhds_iff.1 ((hgas.2 0 le_rfl).2 _ hconst hz)

/-- **The canonical speed Lyapunov function**: for the time-invariant system `ẋ = F(x)`, with
`F` continuous on `C` and `osL(F) ≤ 0` on `C`, if an equilibrium `x⋆ ∈ C` is globally
asymptotically stable relative to `C`, then the speed `‖F(x)‖` is a weak Lyapunov function for
`x⋆` within `C`.  With
`ContinuousSystem.globallyAsymptoticallyStableOn_of_locallyAsymptoticallyStableOn`, this holds
for a locally asymptotically stable equilibrium when `C` is moreover convex and forward
invariant with solutions from `C` forward complete.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.7 (ii). -/
@[blueprint "ctds:thm:convergence:ii:weak-lyapunov-speed"
  (title := "The canonical speed Lyapunov function")
  (statement := /-- Consider the time-invariant system $\dot x = F(x)$, with $F$ continuous on
    $C$ and $\operatorname{osL}(F) \le 0$ on $C$ (\cref{def:oneSidedLipschitz}), and let
    $x^\star \in C$ with $F(x^\star) = 0$.  If $x^\star$ is globally asymptotically stable
    relative to $C$ (\cref{def:continuousSystem-globallyAsymptoticallyStableOn}), then the speed
    function $V_F(x) = \|F(x)\|$, the canonical speed Lyapunov function, is a weak Lyapunov
    function for $x^\star$ within $C$
    (\cref{ctds:sec:weakly-contracting:intro:weak-lyapunov}).  By
    \cref{ctds:thm:convergence:ii}, this holds under the hypotheses there.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.7 (ii). -/)
  (proof := /-- $E_F = \{x^\star\}$ by \cref{ctds:thm:convergence:ii:unique}; then
    \cref{ctds:thm:monotonicity:ii:weak-lyapunov} applies. -/)]
theorem isWeakLyapunovFunctionOn_norm_apply_of_globallyAsymptoticallyStableOn
    (hF : ∀ t x, s.F t x () = F x)
    (hFc : ContinuousOn F C)
    (hosL : osL F on C ≤ 0)
    (hxstar : xstar ∈ C)
    (hFxstar : F xstar = 0)
    (hgas : s.GloballyAsymptoticallyStableOn C xstar) :
    s.IsWeakLyapunovFunctionOn (fun x => ‖F x‖) {xstar} C := by
  exact isWeakLyapunovFunctionOn_norm_apply_of_oneSidedLipschitz_nonpos hF hFc hosL
    (equilibria_eq_singleton_of_globallyAsymptoticallyStableOn hF hxstar hFxstar hgas)

/-- **The speed tends to zero**: for the time-invariant system `ẋ = F(x)`, with `F` continuous
at `x⋆` within a forward invariant set `C`, if an equilibrium `x⋆` is globally asymptotically
stable relative to `C`, then `‖F(x(t))‖ → 0` along every trajectory on `[t₀, ∞)` starting in
`C`.  With `ContinuousSystem.globallyAsymptoticallyStableOn_of_locallyAsymptoticallyStableOn`,
this holds for a locally asymptotically stable equilibrium `x⋆ ∈ C` when `osL(F) ≤ 0` on `C`,
`C` is convex and solutions from `C` are forward complete.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.7 (ii). -/
@[blueprint "ctds:thm:convergence:ii:tendsto-speed"
  (title := "The speed of a trajectory tends to zero")
  (statement := /-- Consider the time-invariant system $\dot x = F(x)$, with $C$ forward
    invariant (\cref{def:continuousSystem-isForwardInvariant}), and let $F(x^\star) = 0$ with
    $F$ continuous at $x^\star$ relative to $C$.  If $x^\star$ is globally asymptotically stable
    relative to $C$ (\cref{def:continuousSystem-globallyAsymptoticallyStableOn}), then every
    trajectory $x$ on $[t_0, \infty)$ (\cref{def:continuousSystem-isTrajectoryOn}) with
    $x(t_0) \in C$ satisfies $V_F(x(t)) = \|F(x(t))\| \to 0$ as $t \to \infty$.  By
    \cref{ctds:thm:convergence:ii}, this holds under the hypotheses there.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.7 (ii). -/)
  (proof := /-- Shifting time by $-t_0$ (\cref{lem:continuousSystem-isTrajectoryOn-comp-add})
    gives a trajectory on $[0, \infty)$ from $x(t_0) \in C$, which converges to $x^\star$ by
    global asymptotic stability; so $x(t) \to x^\star$.  The trajectory stays in $C$ by forward
    invariance, and $F$ is continuous at $x^\star$ relative to $C$, so
    $F(x(t)) \to F(x^\star) = 0$. -/)]
theorem IsTrajectoryOn.tendsto_norm_apply_of_globallyAsymptoticallyStableOn {x : ℝ → E}
    {t₀ : ℝ}
    (hF : ∀ t x, s.F t x () = F x)
    (hFc : ContinuousWithinAt F C xstar)
    (hC_inv : s.IsForwardInvariant (fun _ => ()) C)
    (hFxstar : F xstar = 0)
    (hgas : s.GloballyAsymptoticallyStableOn C xstar)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici t₀))
    (hx₀ : x t₀ ∈ C) :
    Tendsto (fun t => ‖F (x t)‖) atTop (𝓝 0) := by
  -- `x(t) → x⋆`, by global asymptotic stability at the initial time `0` after a time shift
  have hxlim : Tendsto x atTop (𝓝 xstar) :=
    hx.tendsto_of_tendsto_comp_add hF fun hx' => (hgas.2 0 le_rfl).2 _ hx' (by simpa using hx₀)
  -- `x` stays in `C`, where `F` is continuous at `x⋆`
  have hxC : ∀ᶠ t in atTop, x t ∈ C := (eventually_ge_atTop t₀).mono fun t ht =>
    hC_inv t₀ t x (hx.mono Icc_subset_Ici_self) hx₀ t ⟨ht, le_rfl⟩
  simpa [hFxstar] using (hFc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hxlim, hxC⟩)).norm

end LocalToGlobal

end ContinuousSystem

/-- **The effective decay threshold is at most the local radius**: for `δ ≥ 0`, `κ ≥ 1` and
`0 < ϑ ≤ 1`, the effective decay threshold `δ_ϑ = δ (1 - ϑ) / log(κ/ϑ)` is at most `δ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.7 (iii),
equation (6.13). -/
@[blueprint "ctds:eq:continuous-overshoot-constants"
  (title := "The effective decay threshold is at most the local radius")
  (latexEnv := "lemma")
  (statement := /-- Let $\delta \ge 0$, $\kappa \ge 1$ and $0 < \vartheta \le 1$.  The
    \emph{effective decay threshold}
    \[ \delta_\vartheta = \delta \, \frac{1 - \vartheta}{\log(\kappa/\vartheta)} \]
    satisfies $\delta_\vartheta \le \delta$ (for $\kappa = \vartheta = 1$ the quotient is read
    as $0$).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.7~(iii), equation~(6.13). -/)
  (proof := /-- Since $\kappa \ge 1$ and $\log y \ge 1 - 1/y$ for $y > 0$,
    \[ \log(\kappa/\vartheta) = \log \kappa + \log(1/\vartheta) \ge \log(1/\vartheta)
      \ge 1 - \vartheta \ge 0. \]
    If $\log(\kappa/\vartheta) > 0$, divide; otherwise $\vartheta = 1$ and the quotient is
    $0 \le \delta$. -/)]
theorem effective_decay_threshold_le {δ κ ϑ : ℝ}
    (hδ : 0 ≤ δ)
    (hκ : 1 ≤ κ)
    (hϑ₀ : 0 < ϑ)
    (hϑ₁ : ϑ ≤ 1) :
    δ * (1 - ϑ) / Real.log (κ / ϑ) ≤ δ := by
  -- `log(κ/ϑ) ≥ log(1/ϑ) ≥ 1 - ϑ`
  have hlog : 1 - ϑ ≤ Real.log (κ / ϑ) :=
    calc 1 - ϑ = 1 - (1 / ϑ)⁻¹ := by rw [one_div, inv_inv]
      _ ≤ Real.log (1 / ϑ) := Real.one_sub_inv_le_log_of_pos (by positivity)
      _ ≤ Real.log (κ / ϑ) := Real.log_le_log (by positivity) (by gcongr)
  rcases ((sub_nonneg.2 hϑ₁).trans hlog).eq_or_lt with h | h
  · rw [← h, div_zero]
    exact hδ
  · rw [div_le_iff₀ h]
    exact mul_le_mul_of_nonneg_left hlog hδ

namespace ContinuousSystem

section LinearExponential

open Filter Topology
open scoped LogNorm

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {s : ContinuousSystem E Unit Y} {F : E → E} {C : Set E} {xstar : E}

/-- **Local-to-global linear–exponential convergence**: for the time-invariant system
`ẋ = F(x)`, with `osL(F) ≤ 0` on a convex forward invariant set `C`, solutions from `C` forward
complete and an equilibrium `x⋆ ∈ C`, assume the local exponential estimate
`‖y(t) - x⋆‖ ≤ κ e^{-ct} ‖y(0) - x⋆‖` along every trajectory `y` on `[0, ∞)` starting in `C`
within `δ` of `x⋆`, with `c > 0`, `δ > 0`, `κ ≥ 1`.  For every `ϑ ∈ (0, 1)`, with
`t_κ = log κ / c` and `δ_ϑ = δ (1 - ϑ) / log(κ/ϑ)`, every trajectory `x` on `[0, ∞)` starting in
`C` satisfies `‖x(t) - x⋆‖ ≤ led((t - t_κ)₊; ‖x(0) - x⋆‖, δ_ϑ, c)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.7 (iii),
equation (6.14). -/
@[blueprint "ctds:thm:convergence:iii"
  (title := "Local-to-global linear--exponential convergence")
  (statement := /-- Consider the time-invariant system $\dot x = F(x)$, with
    $\operatorname{osL}(F) \le 0$ on $C$ (\cref{def:oneSidedLipschitz}), where $C$ is convex
    and forward invariant (\cref{def:continuousSystem-isForwardInvariant}) and solutions from $C$
    are forward complete from time $0$ (\cref{def:continuousSystem-isForwardCompleteOn}).  Let
    $x^\star \in C$ with $F(x^\star) = 0$.  Assume there are a local exponential rate $c > 0$, a
    local radius $\delta > 0$ and a local overshoot factor $\kappa \ge 1$ such that every
    trajectory $y$ on $[0, \infty)$ (\cref{def:continuousSystem-isTrajectoryOn}) with
    $y(0) \in C$ and $\|y(0) - x^\star\| \le \delta$ satisfies
    \[ \|y(t) - x^\star\| \le \kappa e^{-ct} \|y(0) - x^\star\|, \qquad t \ge 0. \]
    Given a comparison factor $\vartheta \in (0, 1)$, let
    \[ t_\kappa = \frac{\log \kappa}{c}, \qquad
      \delta_\vartheta = \delta \, \frac{1 - \vartheta}{\log(\kappa/\vartheta)}. \]
    Then every trajectory $x$ on $[0, \infty)$ with $x(0) \in C$ satisfies
    \[ \|x(t) - x^\star\| \le \operatorname{led}\bigl((t - t_\kappa)_{+}; \|x(0) - x^\star\|,
      \delta_\vartheta, c\bigr), \qquad t \ge 0, \]
    where $(s)_{+} = \max\{s, 0\}$ (\cref{ctds:def:linear-exponential-decay}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.7~(iii), equation~(6.14). -/)
  (proof := /-- Write $d(t) = \|x(t) - x^\star\|$, $d_0 = d(0)$ and
    $t_\vartheta = \log(\kappa/\vartheta)/c$, so that $\kappa e^{-c t_\vartheta} = \vartheta$,
    $c \delta_\vartheta t_\vartheta = (1 - \vartheta) \delta$ and $t_\kappa \le t_\vartheta$.  The
    trajectory stays in $C$ and $d$ is nonincreasing (\cref{ctds:thm:monotonicity:iii}).  Time
    shifts of trajectories are trajectories (\cref{lem:continuousSystem-isTrajectoryOn-comp-add}),
    and from every point of $C$ there is a trajectory on $[0, \infty)$, which stays in $C$:
    extend the trivial trajectory on $[0, 0]$
    (\cref{lem:continuousSystem-isTrajectoryOn-of-subsingleton}) by forward completeness.

    \emph{Step 1: one round.}  If $d(t) \le \delta$, the local estimate applied to the shift of
    $x$ by $t$, and monotonicity, give
    $d(t + u) \le \min\{1, \kappa e^{-cu}\} d(t)$ for $u \ge 0$.  If $d(t) > \delta$, the radial
    point $\widetilde{x} = x^\star + (\delta/d(t))(x(t) - x^\star)$ is a convex combination of
    $x^\star$ and $x(t)$, so it lies in $C$ at distance $\delta$ from $x^\star$.  A trajectory
    from $\widetilde{x}$ satisfies the local estimate, and the radial comparison
    (\cref{ctds:eq:radial-comparison}) on $[t, t + u]$, with that trajectory shifted to start at
    time $t$, gives
    \[ d(t + u) \le d(t) - \delta + \kappa \delta e^{-cu}, \qquad u \ge 0; \]
    in particular $d(t + t_\vartheta) \le d(t) - (1 - \vartheta) \delta$.

    \emph{Step 2: roundwise affine envelope.}  If $d_0 \le \delta$, Step 1 gives
    $d(t) \le \min\{d_0, \kappa d_0 e^{-ct}\} = d_0 e^{-c (t - t_\kappa)_{+}}$, which is at most
    the right-hand side by the exponential lower envelope
    (\cref{ctds:ex:linear-exponential-decay:iii:lower}).  Otherwise let
    \[ J = \Bigl\lceil \frac{d_0 - \delta}{(1 - \vartheta) \delta} \Bigr\rceil, \quad
      s_i = i t_\vartheta, \quad d_i = d(s_i), \quad a_i = d_0 - i (1 - \vartheta) \delta, \]
    so that $\vartheta \delta < a_J \le \delta$ and $a_i > \delta$ for $i < J$.  By induction
    with Step 1, $d_i \le a_i$ for $i \le J$ (if $d_i \le \delta$, then
    $d_{i+1} \le \vartheta d_i \le \vartheta \delta < a_J \le a_{i+1}$).  With
    $M(u) = \max\{0, 1 - \kappa e^{-cu}\}$, Step 1 gives
    $d(s_i + u) \le d_i - \min\{d_i, \delta\} M(u) \le a_i - \delta M(u)$ for $i < J$ and
    $0 \le u \le t_\vartheta$ (if $d_i \le \delta$, use $a_i > \delta$ and $0 \le M \le 1$).  The
    chord inequality $c \delta_\vartheta (u - t_\kappa) \le \delta M(u)$ for
    $0 \le u \le t_\vartheta$ is immediate for $u \le t_\kappa$; for $u \ge t_\kappa$, with
    $w = c(u - t_\kappa) \in [0, \log(1/\vartheta)]$, it reads
    $\frac{1 - \vartheta}{\log(\kappa/\vartheta)} w \le 1 - e^{-w}$, which follows from the
    concavity of $w \mapsto 1 - e^{-w}$ and $\log(\kappa/\vartheta) \ge \log(1/\vartheta)$.
    Hence
    \[ d(t) \le d_0 - c \delta_\vartheta (t - t_\kappa), \qquad
      0 \le t \le J t_\vartheta + t_\kappa, \]
    the last stretch $[J t_\vartheta, J t_\vartheta + t_\kappa]$ by monotonicity and
    $d_J \le a_J$.

    \emph{Step 3: the exponential tail.}  The right-hand side $r(t)$ equals $d_0$ up to time
    $t_\kappa$; then its linear branch agrees with the affine envelope, and its exponential
    branch lies above the continuation of that line since $e^{-s} \ge 1 - s$.  So $d \le r$ up to
    $t_J = J t_\vartheta + t_\kappa$.  For $t \ge t_J$, the local estimate from time
    $J t_\vartheta$ ($d_J \le \delta$) gives $d(t) \le z(t) = d_J e^{-c(t - t_J)}$.  Now
    $\dot z = -c z \le -c \operatorname{sat}_{\delta_\vartheta}(z)$
    (\cref{ctds:ex:linear-exponential-decay:i:saturation-nonneg}), while $r$ solves
    $\dot r = -c \operatorname{sat}_{\delta_\vartheta}(r)$
    (\cref{ctds:ex:linear-exponential-decay:i:solution}, shifted by $t_\kappa$), and
    $z(t_J) = d_J \le a_J \le r(t_J)$.  The nonlinear comparison lemma
    (\cref{ctds:ex:comparison-lemma:ii:half-line}) gives $z \le r$ on $[t_J, \infty)$. -/)]
theorem IsTrajectoryOn.norm_sub_le_linearExponentialDecay_of_norm_sub_le_mul_exp_mul
    {x : ℝ → E} {c δ κ ϑ : ℝ}
    (hF : ∀ t x, s.F t x () = F x)
    (hosL : osL F on C ≤ 0)
    (hC_conv : Convex ℝ C)
    (hC_inv : s.IsForwardInvariant (fun _ => ()) C)
    (hcomplete : s.IsForwardCompleteOn (fun _ => ()) 0 C)
    (hxstar : xstar ∈ C)
    (hFxstar : F xstar = 0)
    (hc : 0 < c)
    (hδ : 0 < δ)
    (hκ : 1 ≤ κ)
    (hloc : ∀ y : ℝ → E, s.IsTrajectoryOn (fun _ => ()) y (Ici 0) → y 0 ∈ C →
      ‖y 0 - xstar‖ ≤ δ →
      ∀ t ∈ Ici (0 : ℝ), ‖y t - xstar‖ ≤ κ * Real.exp (-c * t) * ‖y 0 - xstar‖)
    (hϑ : ϑ ∈ Ioo 0 1)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hx₀ : x 0 ∈ C) :
    ∀ t ∈ Ici (0 : ℝ), ‖x t - xstar‖ ≤ linearExponentialDecay (max (t - Real.log κ / c) 0)
      ‖x 0 - xstar‖ (δ * (1 - ϑ) / Real.log (κ / ϑ)) c := by
  sorry

/-- **Local exponential estimate implies global asymptotic stability**: under the hypotheses of
`ContinuousSystem.IsTrajectoryOn.norm_sub_le_linearExponentialDecay_of_norm_sub_le_mul_exp_mul`
(without `ϑ`), the equilibrium `x⋆` is globally asymptotically stable relative to `C`.  Hence the
conclusions drawn from global asymptotic stability hold:
`ContinuousSystem.equilibria_eq_singleton_of_globallyAsymptoticallyStableOn` (`x⋆` is the only
equilibrium in `C`),
`ContinuousSystem.isWeakLyapunovFunctionOn_norm_apply_of_globallyAsymptoticallyStableOn` and
`ContinuousSystem.IsTrajectoryOn.tendsto_norm_apply_of_globallyAsymptoticallyStableOn` (the speed
`‖F(x)‖` is a weak Lyapunov function and tends to zero); the error `‖x - x⋆‖` is a weak Lyapunov
function by `ContinuousSystem.isWeakLyapunovFunctionOn_norm_sub_of_oneSidedLipschitz_nonpos` and
tends to zero by global asymptotic stability.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.7 (iii). -/
@[blueprint "ctds:thm:convergence:iii:gas"
  (title := "A local exponential estimate gives global asymptotic stability")
  (statement := /-- Under the hypotheses of \cref{ctds:thm:convergence:iii} on the system, $C$,
    $x^\star$ and the local exponential estimate (no comparison factor), $x^\star$ is globally
    asymptotically stable relative to $C$
    (\cref{def:continuousSystem-globallyAsymptoticallyStableOn}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.7 (iii). -/)
  (proof := /-- \emph{Stability} relative to $C$ is \cref{ctds:thm:monotonicity:iii:stable}.
    \emph{Forward completeness} from $C$ at an initial time $t_0 \ge 0$ follows from forward
    completeness at time $0$ by shifting time by $t_0$
    (\cref{lem:continuousSystem-isTrajectoryOn-comp-add}).  \emph{Convergence.}  Let $x$ be a
    trajectory on $[t_0, \infty)$ with $x(t_0) \in C$; its shift by $t_0$ is a trajectory on
    $[0, \infty)$ starting in $C$.  By \cref{ctds:thm:convergence:iii} with
    $\vartheta = 1/2$ (so $\delta_{1/2} > 0$) and the exponential upper envelope
    (\cref{ctds:ex:linear-exponential-decay:iii:upper}),
    \[ \|x(t_0 + t) - x^\star\| \le
      \operatorname{led}\bigl((t - t_\kappa)_{+}; d_0, \delta_{1/2}, c\bigr)
      \le \gamma(d_0/\delta_{1/2}) \, d_0 \, e^{-c (t - t_\kappa)_{+}}, \]
    with $d_0 = \|x(t_0) - x^\star\|$, which tends to $0$ as $t \to \infty$.  So
    $x(t) \to x^\star$.  Consequently the conclusions
    of \cref{ctds:thm:convergence:ii} hold: $x^\star$ is the unique equilibrium in $C$
    (\cref{ctds:thm:convergence:ii:unique}); the error $V_{x^\star}$ and the speed $V_F$ are
    weak Lyapunov functions (\cref{ctds:thm:monotonicity:iii:weak-lyapunov-error}, and
    \cref{ctds:thm:convergence:ii:weak-lyapunov-speed} for $F$ continuous on $C$); and both tend
    to zero along every trajectory starting in $C$ (global asymptotic stability, and
    \cref{ctds:thm:convergence:ii:tendsto-speed} for $F$ continuous at $x^\star$ relative to
    $C$). -/)]
theorem globallyAsymptoticallyStableOn_of_norm_sub_le_mul_exp_mul {c δ κ : ℝ}
    (hF : ∀ t x, s.F t x () = F x)
    (hosL : osL F on C ≤ 0)
    (hC_conv : Convex ℝ C)
    (hC_inv : s.IsForwardInvariant (fun _ => ()) C)
    (hcomplete : s.IsForwardCompleteOn (fun _ => ()) 0 C)
    (hxstar : xstar ∈ C)
    (hFxstar : F xstar = 0)
    (hc : 0 < c)
    (hδ : 0 < δ)
    (hκ : 1 ≤ κ)
    (hloc : ∀ y : ℝ → E, s.IsTrajectoryOn (fun _ => ()) y (Ici 0) → y 0 ∈ C →
      ‖y 0 - xstar‖ ≤ δ →
      ∀ t ∈ Ici (0 : ℝ), ‖y t - xstar‖ ≤ κ * Real.exp (-c * t) * ‖y 0 - xstar‖) :
    s.GloballyAsymptoticallyStableOn C xstar := by
  sorry

/-- **Saturated decay of the error without overshoot**: for the time-invariant system
`ẋ = F(x)`, with `osL(F) ≤ 0` on a convex forward invariant set `C` containing `x⋆` and
solutions from `C` forward complete, assume the local exponential estimate without overshoot,
`‖y(t) - x⋆‖ ≤ e^{-ct} ‖y(0) - x⋆‖`, along every trajectory `y` on `[0, ∞)` starting in `C`
within `δ > 0` of `x⋆`.  Then every trajectory `x` on `[0, ∞)` starting in `C` satisfies
`D⁺‖x(t) - x⋆‖ ≤ -c sat_δ(‖x(t) - x⋆‖)` for `t ≥ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.7 (iii),
equation (6.15). -/
@[blueprint "ctds:eq:continuous-saturated-error"
  (title := "Saturated decay of the error without overshoot")
  (statement := /-- Consider the time-invariant system $\dot x = F(x)$, with
    $\operatorname{osL}(F) \le 0$ on $C$ (\cref{def:oneSidedLipschitz}), where $C$ is convex
    and forward invariant (\cref{def:continuousSystem-isForwardInvariant}) and solutions from $C$
    are forward complete from time $0$ (\cref{def:continuousSystem-isForwardCompleteOn}), and let
    $x^\star \in C$.  Assume there are $c$ and $\delta > 0$ such that every trajectory $y$ on
    $[0, \infty)$ (\cref{def:continuousSystem-isTrajectoryOn}) with $y(0) \in C$ and
    $\|y(0) - x^\star\| \le \delta$ satisfies the local exponential estimate with overshoot
    factor $\kappa = 1$,
    \[ \|y(t) - x^\star\| \le e^{-ct} \|y(0) - x^\star\|, \qquad t \ge 0. \]
    Then every trajectory $x$ on $[0, \infty)$ with $x(0) \in C$ satisfies
    \[ D^{+} \|x(t) - x^\star\| \le -c \operatorname{sat}_{\delta}\bigl(\|x(t) - x^\star\|\bigr),
      \qquad t \ge 0 \]
    (\cref{ctds:def:Dini-derivatives},
    \cref{ctds:ex:linear-exponential-decay:symmetric-saturation}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.7~(iii), equation~(6.15). -/)
  (proof := /-- Write $d(t) = \|x(t) - x^\star\|$; the trajectory stays in $C$, and
    $\operatorname{sat}_\delta(d) = \min\{d, \delta\}$
    (\cref{ctds:ex:linear-exponential-decay:i:saturation-nonneg}).  If $d(t) \le \delta$, the
    local estimate applied to the shift of $x$ by $t$
    (\cref{lem:continuousSystem-isTrajectoryOn-comp-add}) gives $d(t + u) \le e^{-cu} d(t)$ for
    $u \ge 0$, so $D^{+} d(t) \le -c \, d(t)$.  If $d(t) > \delta$, the radial point
    $\widetilde{x} = x^\star + (\delta/d(t))(x(t) - x^\star)$ is a convex combination of
    $x^\star$ and $x(t)$, so it lies in $C$ at distance $\delta$ from $x^\star$.  A trajectory
    $y$ on $[0, \infty)$ from $\widetilde{x}$ exists (extend the trivial trajectory on $[0, 0]$,
    \cref{lem:continuousSystem-isTrajectoryOn-of-subsingleton}, by forward completeness), stays
    in $C$ and satisfies $\|y(u) - x^\star\| \le e^{-cu} \delta$.  The radial comparison
    (\cref{ctds:eq:radial-comparison}) on $[t, t + u]$, with $y$ shifted to start at time $t$,
    gives
    \[ d(t + u) \le d(t) - \delta + \delta e^{-cu}, \qquad u \ge 0, \]
    so $D^{+} d(t) \le \lim_{u \to 0^{+}} \delta (e^{-cu} - 1)/u = -c \delta$. -/)]
theorem IsTrajectoryOn.diniDerivRight_norm_sub_le_of_norm_sub_le_exp_mul {x : ℝ → E} {c δ : ℝ}
    (hF : ∀ t x, s.F t x () = F x)
    (hosL : osL F on C ≤ 0)
    (hC_conv : Convex ℝ C)
    (hC_inv : s.IsForwardInvariant (fun _ => ()) C)
    (hcomplete : s.IsForwardCompleteOn (fun _ => ()) 0 C)
    (hxstar : xstar ∈ C)
    (hδ : 0 < δ)
    (hloc : ∀ y : ℝ → E, s.IsTrajectoryOn (fun _ => ()) y (Ici 0) → y 0 ∈ C →
      ‖y 0 - xstar‖ ≤ δ →
      ∀ t ∈ Ici (0 : ℝ), ‖y t - xstar‖ ≤ Real.exp (-c * t) * ‖y 0 - xstar‖)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hx₀ : x 0 ∈ C) :
    ∀ t ∈ Ici (0 : ℝ), D⁺ (fun τ => ‖x τ - xstar‖) t ≤
      (-c * symmetricSaturation δ ‖x t - xstar‖ : ℝ) := by
  intro t ht
  rw [symmetricSaturation_of_nonneg (norm_nonneg _)]
  set m := min ‖x t - xstar‖ δ
  -- one round from time `t`: `d(τ) ≤ d(t) - m + e^{-c(τ - t)} m` for `τ ≥ t`
  have hround (τ : ℝ) (hτ : t ≤ τ) :
      ‖x τ - xstar‖ ≤ ‖x t - xstar‖ - m + Real.exp (-c * (τ - t)) * m := by
    simpa using IsTrajectoryOn.norm_sub_add_le_of_norm_sub_le_mul_exp_mul (κ := 1) hF hosL
      hC_conv hC_inv hcomplete hxstar hδ (fun y hy hy₀ hyδ τ hτ => by
        simpa using hloc y hy hy₀ hyδ τ hτ) hx hx₀ ht (sub_nonneg.2 hτ)
  -- the comparison function has derivative `-c m` at `t`
  have hg : HasDerivAt (fun τ => ‖x t - xstar‖ - m + Real.exp (-c * (τ - t)) * m) (-c * m) t := by
    simpa using ((((hasDerivAt_id' t).sub_const t).const_mul (-c)).exp.mul_const m).const_add
      (‖x t - xstar‖ - m)
  calc D⁺ (fun τ => ‖x τ - xstar‖) t
      ≤ D⁺ (fun τ => ‖x t - xstar‖ - m + Real.exp (-c * (τ - t)) * m) t :=
        diniDerivRight_mono (by simp) (eventually_nhdsWithin_of_forall fun τ hτ =>
          hround τ (le_of_lt hτ))
    _ = (-c * m : ℝ) := hg.diniDeriv_eq.1

/-- **Linear–exponential convergence without overshoot**: under the hypotheses of
`ContinuousSystem.IsTrajectoryOn.diniDerivRight_norm_sub_le_of_norm_sub_le_exp_mul` with `c > 0`,
every trajectory `x` on `[0, ∞)` starting in `C` satisfies
`‖x(t) - x⋆‖ ≤ led(t; ‖x(0) - x⋆‖, δ, c)` for `t ≥ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.7 (iii),
equation (6.16). -/
@[blueprint "ctds:eq:continuous-linear-exponential"
  (title := "Linear--exponential convergence without overshoot")
  (statement := /-- Under the hypotheses of \cref{ctds:eq:continuous-saturated-error}, with
    $c > 0$, every trajectory $x$ on $[0, \infty)$ (\cref{def:continuousSystem-isTrajectoryOn})
    with $x(0) \in C$ satisfies
    \[ \|x(t) - x^\star\| \le \operatorname{led}\bigl(t; \|x(0) - x^\star\|, \delta, c\bigr),
      \qquad t \ge 0 \]
    (\cref{ctds:def:linear-exponential-decay}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.7~(iii), equation~(6.16). -/)
  (proof := /-- The error $d(t) = \|x(t) - x^\star\|$ is continuous on $[0, \infty)$
    (\cref{lem:continuousSystem-isTrajectoryOn-continuousOn}) and satisfies
    $D^{+} d(t) \le -c \operatorname{sat}_\delta(d(t))$ for $t \ge 0$
    (\cref{ctds:eq:continuous-saturated-error}).  The linear--exponential comparison
    (\cref{ctds:ex:linear-exponential-decay:i:comparison}) with $h_0 = d(0)$ and $h_1 = \delta$
    gives the bound. -/)]
theorem IsTrajectoryOn.norm_sub_le_linearExponentialDecay_of_norm_sub_le_exp_mul {x : ℝ → E}
    {c δ : ℝ}
    (hF : ∀ t x, s.F t x () = F x)
    (hosL : osL F on C ≤ 0)
    (hC_conv : Convex ℝ C)
    (hC_inv : s.IsForwardInvariant (fun _ => ()) C)
    (hcomplete : s.IsForwardCompleteOn (fun _ => ()) 0 C)
    (hxstar : xstar ∈ C)
    (hc : 0 < c)
    (hδ : 0 < δ)
    (hloc : ∀ y : ℝ → E, s.IsTrajectoryOn (fun _ => ()) y (Ici 0) → y 0 ∈ C →
      ‖y 0 - xstar‖ ≤ δ →
      ∀ t ∈ Ici (0 : ℝ), ‖y t - xstar‖ ≤ Real.exp (-c * t) * ‖y 0 - xstar‖)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hx₀ : x 0 ∈ C) :
    ∀ t ∈ Ici (0 : ℝ), ‖x t - xstar‖ ≤ linearExponentialDecay t ‖x 0 - xstar‖ δ c := by
  exact le_linearExponentialDecay_of_diniDerivRight_le (norm_nonneg _) hδ hc
    ((hx.continuousOn ordConnected_Ici).sub continuousOn_const).norm le_rfl
    (IsTrajectoryOn.diniDerivRight_norm_sub_le_of_norm_sub_le_exp_mul hF hosL hC_conv hC_inv
      hcomplete hxstar hδ hloc hx hx₀)

end LinearExponential

end ContinuousSystem

/-! ### The local exponential estimate from a local norm -/

namespace VectorNorm

/-- **The overshoot factor of two equivalent norms is at least one**: if a norm `N` on a nonzero
real normed space satisfies `‖z‖ ≤ κ_glb N(z)` and `N(z) ≤ κ_loc ‖z‖` for every `z`, then
`κ_glb κ_loc ≥ 1`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.4. -/
@[blueprint "ctds:ex:mixed-norms-linear-decay:overshoot-factor"
  (title := "The overshoot factor of two equivalent norms is at least one")
  (latexEnv := "lemma")
  (statement := /-- Let $E \ne \{0\}$ be a real normed space and $N$ a norm on $E$
    (\cref{def:vectorNorm}) with norm-equivalence coefficients $\kappa_{\mathrm{glb}}$,
    $\kappa_{\mathrm{loc}}$:
    \[ \|z\| \le \kappa_{\mathrm{glb}} N(z), \qquad N(z) \le \kappa_{\mathrm{loc}} \|z\|,
      \qquad z \in E. \]
    Then $\kappa = \kappa_{\mathrm{glb}} \kappa_{\mathrm{loc}} \ge 1$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.4. -/)
  (proof := /-- Pick $z \ne 0$, so $\|z\| > 0$ and $N(z) > 0$.  The first inequality gives
    $\kappa_{\mathrm{glb}} > 0$, and then
    $\|z\| \le \kappa_{\mathrm{glb}} N(z) \le \kappa_{\mathrm{glb}} \kappa_{\mathrm{loc}} \|z\|$;
    divide by $\|z\|$. -/)]
theorem one_le_mul_of_norm_le_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {N : VectorNorm ℝ E} {κglb κloc : ℝ}
    (hκglb : ∀ z, ‖z‖ ≤ κglb * N z)
    (hκloc : ∀ z, N z ≤ κloc * ‖z‖) :
    1 ≤ κglb * κloc := by
  sorry

end VectorNorm

namespace ContinuousSystem

section DistinctNorms

open Metric
open scoped LogNorm

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {s : ContinuousSystem E Unit Y} {F : E → E} {C : Set E} {xstar : E}

/-- **Local exponential estimate with overshoot from a local norm**: for the time-invariant
system `ẋ = F(x)`, with `osL(F) ≤ 0` on a forward invariant set `C` in the norm of `E` and an
equilibrium `x⋆ ∈ C`, assume the system is contracting with rate `c` on `C ∩ B̄(x⋆, δ)` in a
second norm `N`, where `‖z‖ ≤ κ_glb N(z)` and `N(z) ≤ κ_loc ‖z‖`.  Every trajectory `y` on
`[0, ∞)` starting in `C` within `δ` of `x⋆` satisfies
`‖y(t) - x⋆‖ ≤ min {1, κ_glb κ_loc e^{-ct}} ‖y(0) - x⋆‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.4 (i). -/
@[blueprint "ctds:ex:mixed-norms-linear-decay:i"
  (title := "Local exponential estimate with overshoot from a local norm")
  (statement := /-- Consider the time-invariant system $\dot x = F(x)$, with
    $\operatorname{osL}(F) \le 0$ on $C$ (\cref{def:oneSidedLipschitz}) in the norm
    $\|\cdot\|$ of the state space, where $C$ is forward invariant
    (\cref{def:continuousSystem-isForwardInvariant}), and let $x^\star \in C$ with
    $F(x^\star) = 0$.  Let $N$ be a second norm on the state space (\cref{def:vectorNorm}), with
    \[ \|z\| \le \kappa_{\mathrm{glb}} N(z), \qquad N(z) \le \kappa_{\mathrm{loc}} \|z\| \]
    for every $z$, and assume the system is contracting with rate $c$ on
    $C \cap \bar B(x^\star, \delta)$ in the distance $N(x - y)$
    (\cref{def:continuousSystem-isContractingOn}), the ball being in $\|\cdot\|$.  Then every
    trajectory $y$ on $[0, \infty)$ (\cref{def:continuousSystem-isTrajectoryOn}) with
    $y(0) \in C$ and $\|y(0) - x^\star\| \le \delta$ satisfies
    \[ \|y(t) - x^\star\| \le \min\{1, \kappa_{\mathrm{glb}} \kappa_{\mathrm{loc}} e^{-ct}\}
      \, \|y(0) - x^\star\|, \qquad t \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.4~(i). -/)
  (proof := /-- Write $d(t) = \|y(t) - x^\star\|$ and $\kappa = \kappa_{\mathrm{glb}}
    \kappa_{\mathrm{loc}}$.  The trajectory stays in $C$ by forward invariance, and $d$ is
    nonincreasing (\cref{ctds:thm:monotonicity:iii}), so $d(t) \le d(0) \le \delta$: the
    trajectory stays in $C \cap \bar B(x^\star, \delta)$, which also contains $x^\star$.  If
    the state space is $\{0\}$ there is nothing to prove; otherwise $\kappa \ge 1$
    (\cref{ctds:ex:mixed-norms-linear-decay:overshoot-factor}) and $\kappa_{\mathrm{glb}} > 0$,
    which settles $t = 0$.  For $t > 0$, the constant curve at $x^\star$ is a trajectory
    (\cref{lem:continuousSystem-isTrajectoryOn-const}) in the same set, and the contraction in
    $N$ on $[0, t]$ gives $N(y(t) - x^\star) \le e^{-ct} N(y(0) - x^\star)$.  Hence
    \[ d(t) \le \kappa_{\mathrm{glb}} N(y(t) - x^\star)
      \le \kappa_{\mathrm{glb}} e^{-ct} N(y(0) - x^\star) \le \kappa e^{-ct} d(0), \]
    and together with $d(t) \le d(0)$ this is the bound. -/)]
theorem IsTrajectoryOn.norm_sub_le_min_one_mul_exp_mul_of_isContractingOn {y : ℝ → E}
    {N : VectorNorm ℝ E} {c δ κglb κloc : ℝ}
    (hF : ∀ t x, s.F t x () = F x)
    (hosL : osL F on C ≤ 0)
    (hC_inv : s.IsForwardInvariant (fun _ => ()) C)
    (hxstar : xstar ∈ C)
    (hFxstar : F xstar = 0)
    (hloc : s.IsContractingOn (fun _ => ()) (C ∩ closedBall xstar δ) (fun x y => N (x - y)) c)
    (hκglb : ∀ z, ‖z‖ ≤ κglb * N z)
    (hκloc : ∀ z, N z ≤ κloc * ‖z‖)
    (hy : s.IsTrajectoryOn (fun _ => ()) y (Ici 0))
    (hy₀ : y 0 ∈ C)
    (hyδ : ‖y 0 - xstar‖ ≤ δ) :
    ∀ t ∈ Ici (0 : ℝ),
      ‖y t - xstar‖ ≤ min 1 (κglb * κloc * Real.exp (-c * t)) * ‖y 0 - xstar‖ := by
  sorry

/-- **Overshoot factor from distinct norms**: under the hypotheses of
`ContinuousSystem.IsTrajectoryOn.norm_sub_le_min_one_mul_exp_mul_of_isContractingOn` (global
nonexpansivity in the norm of `E`, contraction with rate `c` on `C ∩ B̄(x⋆, δ)` in a norm `N`,
`‖z‖ ≤ κ_glb N(z)`, `N(z) ≤ κ_loc ‖z‖`), the local exponential estimate holds in the norm of `E`
with overshoot factor `κ = κ_glb κ_loc`: every trajectory `y` on `[0, ∞)` starting in `C` within
`δ` of `x⋆` satisfies `‖y(t) - x⋆‖ ≤ κ e^{-ct} ‖y(0) - x⋆‖`.  This is the hypothesis `hloc` of
`ContinuousSystem.IsTrajectoryOn.norm_sub_le_linearExponentialDecay_of_norm_sub_le_mul_exp_mul`,
with `1 ≤ κ` from `VectorNorm.one_le_mul_of_norm_le_mul`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.8 (ii). -/
@[blueprint "ctds:rem:convergence:ii"
  (title := "Overshoot factor from distinct norms")
  (statement := /-- Under the hypotheses of \cref{ctds:ex:mixed-norms-linear-decay:i} (the
    system nonexpansive on $C$ in the norm $\|\cdot\|$ of the state space and contracting with
    rate $c$ on $C \cap \bar B(x^\star, \delta)$ in a norm $N$, with
    $\|z\| \le \kappa_{\mathrm{glb}} N(z)$ and $N(z) \le \kappa_{\mathrm{loc}} \|z\|$), every
    trajectory $y$ on $[0, \infty)$ (\cref{def:continuousSystem-isTrajectoryOn}) with
    $y(0) \in C$ and $\|y(0) - x^\star\| \le \delta$ satisfies the local exponential estimate
    \[ \|y(t) - x^\star\| \le \kappa e^{-ct} \|y(0) - x^\star\|, \qquad t \ge 0, \]
    in $\|\cdot\|$, with overshoot factor $\kappa = \kappa_{\mathrm{glb}} \kappa_{\mathrm{loc}}$
    ($\kappa \ge 1$ by \cref{ctds:ex:mixed-norms-linear-decay:overshoot-factor}).  This is the
    hypothesis of \cref{ctds:thm:convergence:iii}.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~6.8~(ii). -/)
  (proof := /-- By \cref{ctds:ex:mixed-norms-linear-decay:i}, since
    $\min\{1, \kappa e^{-ct}\} \le \kappa e^{-ct}$. -/)]
theorem norm_sub_le_mul_exp_mul_of_isContractingOn {N : VectorNorm ℝ E} {c δ κglb κloc : ℝ}
    (hF : ∀ t x, s.F t x () = F x)
    (hosL : osL F on C ≤ 0)
    (hC_inv : s.IsForwardInvariant (fun _ => ()) C)
    (hxstar : xstar ∈ C)
    (hFxstar : F xstar = 0)
    (hloc : s.IsContractingOn (fun _ => ()) (C ∩ closedBall xstar δ) (fun x y => N (x - y)) c)
    (hκglb : ∀ z, ‖z‖ ≤ κglb * N z)
    (hκloc : ∀ z, N z ≤ κloc * ‖z‖) :
    ∀ y : ℝ → E, s.IsTrajectoryOn (fun _ => ()) y (Ici 0) → y 0 ∈ C →
      ‖y 0 - xstar‖ ≤ δ →
      ∀ t ∈ Ici (0 : ℝ), ‖y t - xstar‖ ≤ κglb * κloc * Real.exp (-c * t) * ‖y 0 - xstar‖ := by
  sorry

end DistinctNorms

end ContinuousSystem

/-! ### The optimal comparison factor -/

section OptimalComparisonFactor

open Filter Topology

/-- **The optimal comparison factor lies in `(0, 1)`**: for `κ > 1`, the optimal comparison factor
`ϑ⋆(κ) = -1 / W₋₁(-1/(eκ))` lies in `(0, 1)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.4 (iii). -/
@[blueprint "ctds:ex:mixed-norms-linear-decay:iii:mem"
  (title := "The optimal comparison factor lies in the unit interval")
  (latexEnv := "lemma")
  (statement := /-- For $\kappa > 1$, the \emph{optimal comparison factor}
    \[ \vartheta^\star(\kappa) = \frac{-1}{W_{-1}\bigl(-1/(e \kappa)\bigr)}, \]
    with $W_{-1}$ the lower branch of the Lambert $W$ function (\cref{def:real-lambertWNegOne}),
    satisfies $0 < \vartheta^\star(\kappa) < 1$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.4~(iii). -/)
  (proof := /-- Since $\kappa > 1$, $y = -1/(e\kappa)$ lies in $(-1/e, 0)$, so
    $w = W_{-1}(y)$ satisfies $w e^{w} = y$ and $w \le -1$
    (\cref{lem:real-lambertWNegOne-mul-exp-self}, \cref{lem:real-lambertWNegOne-le-neg-one}).
    As $(-1) e^{-1} = -1/e \ne y$, $w \ne -1$, so $w < -1$ and
    $\vartheta^\star(\kappa) = -1/w \in (0, 1)$. -/)]
theorem optimal_comparison_factor_mem_Ioo {κ : ℝ}
    (hκ : 1 < κ) :
    -1 / Real.lambertWNegOne (-1 / (Real.exp 1 * κ)) ∈ Ioo 0 1 := by
  sorry

/-- **The optimal comparison factor maximizes the effective decay threshold**: for `δ > 0` and
`κ > 1`, the effective decay threshold `δ_ϑ = δ (1 - ϑ) / log(κ/ϑ)` has the unique maximizer
`ϑ⋆(κ) = -1 / W₋₁(-1/(eκ))` on `(0, 1)`: `δ_ϑ < δ_{ϑ⋆(κ)}` for every other `ϑ ∈ (0, 1)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.4 (iii). -/
@[blueprint "ctds:ex:mixed-norms-linear-decay:iii"
  (title := "The optimal comparison factor maximizes the effective decay threshold")
  (latexEnv := "lemma")
  (statement := /-- Let $\delta > 0$ and $\kappa > 1$.  The effective decay threshold
    $\delta_\vartheta = \delta (1 - \vartheta) / \log(\kappa/\vartheta)$
    (\cref{ctds:eq:continuous-overshoot-constants}) has, on $\vartheta \in (0, 1)$, the unique
    maximizer $\vartheta^\star(\kappa) = -1/W_{-1}\bigl(-1/(e \kappa)\bigr)$
    (\cref{ctds:ex:mixed-norms-linear-decay:iii:mem}):
    \[ \delta_\vartheta < \delta_{\vartheta^\star(\kappa)}, \qquad
      \vartheta \in (0, 1), \ \vartheta \ne \vartheta^\star(\kappa). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.4~(iii). -/)
  (proof := /-- On $(0, 1)$, $\log(\kappa/\vartheta) > 0$ and
    $f(\vartheta) = (1 - \vartheta)/\log(\kappa/\vartheta)$ has derivative
    $f'(\vartheta) = g(\vartheta)/\log^2(\kappa/\vartheta)$ with
    $g(\vartheta) = (1 - \vartheta)/\vartheta - \log(\kappa/\vartheta)$.  Since
    $g'(\vartheta) = (\vartheta - 1)/\vartheta^2 < 0$, $g$ is strictly decreasing.  At
    $\vartheta^\star = \vartheta^\star(\kappa)$, with $w = -1/\vartheta^\star$, the identity
    $w e^{w} = -1/(e\kappa)$ (\cref{lem:real-lambertWNegOne-mul-exp-self}) reads, after taking
    logarithms of $(-w) e^{w} = 1/(e \kappa)$,
    $\log(\kappa/\vartheta^\star) = (1 - \vartheta^\star)/\vartheta^\star$, that is,
    $g(\vartheta^\star) = 0$.  So $f$ is strictly increasing on $(0, \vartheta^\star]$ and
    strictly decreasing on $[\vartheta^\star, 1)$; multiply by $\delta > 0$. -/)]
theorem effective_decay_threshold_lt_optimal {δ κ ϑ : ℝ}
    (hδ : 0 < δ)
    (hκ : 1 < κ)
    (hϑ : ϑ ∈ Ioo 0 1)
    (hne : ϑ ≠ -1 / Real.lambertWNegOne (-1 / (Real.exp 1 * κ))) :
    δ * (1 - ϑ) / Real.log (κ / ϑ) <
      δ * (1 - -1 / Real.lambertWNegOne (-1 / (Real.exp 1 * κ))) /
        Real.log (κ / (-1 / Real.lambertWNegOne (-1 / (Real.exp 1 * κ)))) := by
  sorry

/-- **The optimal effective decay threshold**: for `κ > 1`, the effective decay threshold at the
optimal comparison factor `ϑ⋆(κ) = -1 / W₋₁(-1/(eκ))` is `δ_{ϑ⋆(κ)} = δ ϑ⋆(κ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.4 (iii). -/
@[blueprint "ctds:ex:mixed-norms-linear-decay:iii:value"
  (title := "The optimal effective decay threshold")
  (latexEnv := "lemma")
  (statement := /-- For $\kappa > 1$ and every $\delta$, the effective decay threshold
    (\cref{ctds:eq:continuous-overshoot-constants}) at the optimal comparison factor
    $\vartheta^\star(\kappa) = -1/W_{-1}\bigl(-1/(e \kappa)\bigr)$
    (\cref{ctds:ex:mixed-norms-linear-decay:iii:mem}) is
    \[ \delta_{\vartheta^\star(\kappa)} = \delta \, \vartheta^\star(\kappa). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.4~(iii). -/)
  (proof := /-- As in \cref{ctds:ex:mixed-norms-linear-decay:iii},
    $\log(\kappa/\vartheta^\star) = (1 - \vartheta^\star)/\vartheta^\star$ with
    $\vartheta^\star = \vartheta^\star(\kappa)$, and $1 - \vartheta^\star > 0$
    (\cref{ctds:ex:mixed-norms-linear-decay:iii:mem}); substitute. -/)]
theorem effective_decay_threshold_optimal_eq {δ κ : ℝ}
    (hκ : 1 < κ) :
    δ * (1 - -1 / Real.lambertWNegOne (-1 / (Real.exp 1 * κ))) /
        Real.log (κ / (-1 / Real.lambertWNegOne (-1 / (Real.exp 1 * κ)))) =
      δ * (-1 / Real.lambertWNegOne (-1 / (Real.exp 1 * κ))) := by
  sorry

/-- **The optimal comparison factor tends to one**: `ϑ⋆(κ) = -1 / W₋₁(-1/(eκ)) → 1` from below
as `κ → 1` from above.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.4 (iii). -/
@[blueprint "ctds:ex:mixed-norms-linear-decay:iii:tendsto-comparison-factor"
  (title := "The optimal comparison factor tends to one")
  (latexEnv := "lemma")
  (statement := /-- The optimal comparison factor
    $\vartheta^\star(\kappa) = -1/W_{-1}\bigl(-1/(e \kappa)\bigr)$
    (\cref{ctds:ex:mixed-norms-linear-decay:iii:mem}) satisfies $\vartheta^\star(\kappa) \to 1^-$
    as $\kappa \to 1^+$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.4~(iii). -/)
  (proof := /-- As $\kappa \to 1^+$, $-1/(e\kappa) \to -1/e$ from above, so
    $W_{-1}(-1/(e\kappa)) \to -1$ from below (\cref{lem:real-tendsto-lambertWNegOne-nhdsGT}).
    The map $w \mapsto -1/w$ is continuous at $-1$ with value $1$ and sends $(-\infty, -1)$
    into $(0, 1)$. -/)]
theorem tendsto_optimal_comparison_factor :
    Tendsto (fun κ => -1 / Real.lambertWNegOne (-1 / (Real.exp 1 * κ))) (𝓝[>] 1) (𝓝[<] 1) := by
  sorry

/-- **The overshoot delay tends to zero**: for `c > 0`, the overshoot delay `t_κ = log κ / c`
tends to `0` from above as `κ → 1` from above.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.4 (iii). -/
@[blueprint "ctds:ex:mixed-norms-linear-decay:iii:tendsto-overshoot-delay"
  (title := "The overshoot delay tends to zero")
  (latexEnv := "lemma")
  (statement := /-- For $c > 0$, the overshoot delay $t_\kappa = \log(\kappa)/c$
    (\cref{ctds:thm:convergence:iii}) satisfies $t_\kappa \to 0^+$ as $\kappa \to 1^+$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.4~(iii). -/)
  (proof := /-- $\log$ is continuous at $1$ with $\log 1 = 0$, and $\log \kappa > 0$ for
    $\kappa > 1$; divide by $c > 0$. -/)]
theorem tendsto_overshoot_delay {c : ℝ}
    (hc : 0 < c) :
    Tendsto (fun κ => Real.log κ / c) (𝓝[>] 1) (𝓝[>] 0) := by
  sorry

/-- **The optimal effective decay threshold tends to the local radius**: for `δ > 0`, the
effective decay threshold at the optimal comparison factor, `δ_{ϑ⋆(κ)}`, tends to `δ` from below
as `κ → 1` from above.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.4 (iii). -/
@[blueprint "ctds:ex:mixed-norms-linear-decay:iii:tendsto-threshold"
  (title := "The optimal effective decay threshold tends to the local radius")
  (latexEnv := "lemma")
  (statement := /-- For $\delta > 0$, the effective decay threshold
    (\cref{ctds:eq:continuous-overshoot-constants}) at the optimal comparison factor
    $\vartheta^\star(\kappa) = -1/W_{-1}\bigl(-1/(e \kappa)\bigr)$
    (\cref{ctds:ex:mixed-norms-linear-decay:iii:mem}) satisfies
    $\delta_{\vartheta^\star(\kappa)} \to \delta^-$ as $\kappa \to 1^+$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.4~(iii). -/)
  (proof := /-- For $\kappa > 1$, $\delta_{\vartheta^\star(\kappa)} = \delta
    \vartheta^\star(\kappa)$ (\cref{ctds:ex:mixed-norms-linear-decay:iii:value}), and
    $\vartheta^\star(\kappa) \to 1^-$
    (\cref{ctds:ex:mixed-norms-linear-decay:iii:tendsto-comparison-factor}); multiply by
    $\delta > 0$. -/)]
theorem tendsto_effective_decay_threshold_optimal {δ : ℝ}
    (hδ : 0 < δ) :
    Tendsto (fun κ => δ * (1 - -1 / Real.lambertWNegOne (-1 / (Real.exp 1 * κ))) /
        Real.log (κ / (-1 / Real.lambertWNegOne (-1 / (Real.exp 1 * κ))))) (𝓝[>] 1) (𝓝[<] δ) := by
  sorry

/-- **Without overshoot the effective decay threshold increases with the comparison factor**:
for `κ = 1` and `δ > 0`, `ϑ ↦ δ_ϑ = δ (1 - ϑ) / log(1/ϑ)` is strictly increasing on `(0, 1)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.4 (iii). -/
@[blueprint "ctds:ex:mixed-norms-linear-decay:iii:no-overshoot-monotone"
  (title := "Without overshoot the effective decay threshold increases")
  (latexEnv := "lemma")
  (statement := /-- For $\kappa = 1$ and $\delta > 0$, the effective decay threshold
    $\delta_\vartheta = \delta (1 - \vartheta)/\log(1/\vartheta)$
    (\cref{ctds:eq:continuous-overshoot-constants}) is strictly increasing in
    $\vartheta \in (0, 1)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.4~(iii). -/)
  (proof := /-- With $f(\vartheta) = (1 - \vartheta)/\log(1/\vartheta)$ and
    $g(\vartheta) = (1 - \vartheta)/\vartheta - \log(1/\vartheta)$ as in
    \cref{ctds:ex:mixed-norms-linear-decay:iii} at $\kappa = 1$,
    $f' = g/\log^2(1/\vartheta)$; $g$ is strictly decreasing with $g(1) = 0$, so $g > 0$ and
    $f' > 0$ on $(0, 1)$.  Multiply by $\delta > 0$. -/)]
theorem strictMonoOn_effective_decay_threshold_no_overshoot {δ : ℝ}
    (hδ : 0 < δ) :
    StrictMonoOn (fun ϑ => δ * (1 - ϑ) / Real.log (1 / ϑ)) (Ioo 0 1) := by
  sorry

/-- **Without overshoot the effective decay threshold tends to the local radius**: for `κ = 1`,
`δ_ϑ = δ (1 - ϑ) / log(1/ϑ) → δ` as `ϑ → 1` from below.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.4 (iii). -/
@[blueprint "ctds:ex:mixed-norms-linear-decay:iii:no-overshoot-limit"
  (title := "Without overshoot the effective decay threshold tends to the local radius")
  (latexEnv := "lemma")
  (statement := /-- For $\kappa = 1$, the effective decay threshold
    $\delta_\vartheta = \delta (1 - \vartheta)/\log(1/\vartheta)$
    (\cref{ctds:eq:continuous-overshoot-constants}) satisfies $\delta_\vartheta \to \delta$ as
    $\vartheta \to 1^-$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.4~(iii). -/)
  (proof := /-- $\log(1/\vartheta) = -\log \vartheta$, and
    $-\log(\vartheta)/(1 - \vartheta) \to 1$ as $\vartheta \to 1$, the derivative of $\log$ at
    $1$.  So $(1 - \vartheta)/\log(1/\vartheta) \to 1$. -/)]
theorem tendsto_effective_decay_threshold_no_overshoot (δ : ℝ) :
    Tendsto (fun ϑ => δ * (1 - ϑ) / Real.log (1 / ϑ)) (𝓝[<] 1) (𝓝 δ) := by
  sorry

end OptimalComparisonFactor

/-! ### The Jacobian test for the local exponential estimate -/

section LocalJacobian

open Metric
open scoped LogNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E} {xstar : E}

/-- **A negative log norm at a point persists nearby**: if `F` is continuously differentiable
near `x⋆` and `μ(DF(x⋆)) < 0`, then `osL(F) ≤ -c` on some open ball `B(x⋆, r)`, for some
`c > 0` and `r > 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.8 (iii). -/
@[blueprint "ctds:rem:convergence:iii:neighborhood"
  (title := "A negative log norm at a point persists nearby")
  (latexEnv := "lemma")
  (statement := /-- Let $F : E \to E$ be continuously differentiable near $x^\star$, with
    $\mu(DF(x^\star)) < 0$ (\cref{def:logNorm}).  Then there are $c > 0$ and $r > 0$ such that
    $\operatorname{osL}(F) \le -c$ on the open ball $B(x^\star, r)$
    (\cref{def:oneSidedLipschitz}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~6.8~(iii). -/)
  (proof := /-- Let $c = -\mu(DF(x^\star))/2 > 0$.  On a neighborhood of $x^\star$, $F$ is
    differentiable with derivative $DF$ continuous at $x^\star$.  Since
    $|\mu(A) - \mu(B)| \le \|A - B\|$ (\cref{lem:abs-logNorm-sub-logNorm-le}), there is $r > 0$
    such that $F$ is differentiable on $B(x^\star, r)$ and $\mu(DF(x)) \le -c$ there.  The ball
    is open and convex, so the Jacobian test (\cref{thm:oneSidedLipschitz-eq-iSup-logNorm})
    gives $\operatorname{osL}(F) \le -c$ on it. -/)]
theorem exists_oneSidedLipschitz_ball_le_of_logNorm_fderiv_neg
    (hF₁ : ContDiffAt ℝ 1 F xstar)
    (hμ : μ (fderiv ℝ F xstar) < 0) :
    ∃ c > 0, ∃ r > 0, osL F on (ball xstar r) ≤ ((-c : ℝ) : EReal) := by
  sorry

end LocalJacobian

namespace ContinuousSystem

section LocalJacobian

open Metric
open scoped LogNorm

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {s : ContinuousSystem E Unit Y} {F : E → E} {C : Set E} {xstar : E}

/-- **The Jacobian test for the local exponential estimate**: for the time-invariant system
`ẋ = F(x)` on a finite-dimensional real normed space, with `osL(F) ≤ 0` on a forward invariant
set `C` and an equilibrium `x⋆ ∈ C`, if `F` is continuously differentiable near `x⋆` and the
matrix of `DF(x⋆)` in a basis `b` is Hurwitz, then there are `c > 0`, `δ > 0` and `κ ≥ 1` such
that every trajectory `y` on `[0, ∞)` starting in `C` within `δ` of `x⋆` satisfies
`‖y(t) - x⋆‖ ≤ κ e^{-ct} ‖y(0) - x⋆‖`: the hypothesis `hloc` of
`ContinuousSystem.IsTrajectoryOn.norm_sub_le_linearExponentialDecay_of_norm_sub_le_mul_exp_mul`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.8 (iii). -/
@[blueprint "ctds:rem:convergence:iii"
  (title := "The Jacobian test for the local exponential estimate")
  (statement := /-- Consider the time-invariant system $\dot x = F(x)$ on a finite-dimensional
    real normed space $E$, with $\operatorname{osL}(F) \le 0$ on $C$
    (\cref{def:oneSidedLipschitz}), where $C$ is forward invariant
    (\cref{def:continuousSystem-isForwardInvariant}), and let $x^\star \in C$ with
    $F(x^\star) = 0$.  If $F$ is continuously differentiable near $x^\star$ and the matrix of
    $DF(x^\star)$ in a basis of $E$ is Hurwitz (\cref{def:stability-isHurwitz}), then there are
    $c > 0$, $\delta > 0$ and $\kappa \ge 1$ such that every trajectory $y$ on $[0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}) with $y(0) \in C$ and
    $\|y(0) - x^\star\| \le \delta$ satisfies
    \[ \|y(t) - x^\star\| \le \kappa e^{-ct} \|y(0) - x^\star\|, \qquad t \ge 0, \]
    the hypothesis of \cref{ctds:thm:convergence:iii}.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~6.8~(iii). -/)
  (proof := /-- If $E = \{0\}$ every estimate holds.  Otherwise let $A$ be the Hurwitz matrix of
    $DF(x^\star)$ in the basis $b$.  There is $P \succ 0$ with $\mu_{2,P^{1/2}}(A) < 0$
    (\cref{thm:isHurwitz-iff-exists-logNorm-weightedEuclidean-neg}).  The \emph{local norm}
    $N(x) = \|[x]_b\|_{2,P^{1/2}}$, the weighted Euclidean norm
    (\cref{def:vectorNorm-weightedEuclidean}) of the coordinates of $x$ in $b$, is a norm on $E$
    (\cref{def:vectorNorm-comap}); let $E_N$ be $E$ carrying $N$ (\cref{def:withVectorNorm}).
    The identity $E \to E_N$ is a linear homeomorphism
    (\cref{def:withVectorNorm-continuousLinearEquiv}), so read in $E_N$ the field $F$ is
    continuously differentiable near $x^\star$ with the same derivative, whose log norm in $N$
    is $\mu_{2,P^{1/2}}(A) < 0$: the coordinate map is an isometry from $E_N$ onto
    $\mathbb{R}^n$ with $\|\cdot\|_{2,P^{1/2}}$ and carries $DF(x^\star)$ to $A$.  By
    \cref{ctds:rem:convergence:iii:neighborhood} in $E_N$ there are $c > 0$ and $r > 0$ with
    $\operatorname{osL}(F) \le -c$ on the $N$-ball of radius $r$ about $x^\star$, so the
    system is contracting with rate $c$ on that ball in the distance $N(x - y)$
    (\cref{thm:continuousSystem-isContractingOn-of-oneSidedLipschitz-conj}).  In finite
    dimension $N$ and $\|\cdot\|$ are equivalent: $\|z\| \le \kappa_{\mathrm{glb}} N(z)$ and
    $N(z) \le \kappa_{\mathrm{loc}} \|z\|$ with $\kappa_{\mathrm{loc}} > 0$.  With
    $\delta = r / (2 \kappa_{\mathrm{loc}})$ the ball $\bar B(x^\star, \delta)$ in
    $\|\cdot\|$ lies in that $N$-ball, so the system is contracting with rate $c$ on
    $C \cap \bar B(x^\star, \delta)$ in $N$, and \cref{ctds:rem:convergence:ii} gives the
    estimate with $\kappa = \kappa_{\mathrm{glb}} \kappa_{\mathrm{loc}} \ge 1$
    (\cref{ctds:ex:mixed-norms-linear-decay:overshoot-factor}). -/)]
theorem exists_norm_sub_le_mul_exp_mul_of_isHurwitz [FiniteDimensional ℝ E]
    {n : Type*} [Fintype n] [DecidableEq n] (b : Module.Basis n ℝ E)
    (hF : ∀ t x, s.F t x () = F x)
    (hosL : osL F on C ≤ 0)
    (hC_inv : s.IsForwardInvariant (fun _ => ()) C)
    (hxstar : xstar ∈ C)
    (hFxstar : F xstar = 0)
    (hF₁ : ContDiffAt ℝ 1 F xstar)
    (hA : LinearSystems.IsHurwitz (LinearMap.toMatrix b b (fderiv ℝ F xstar))) :
    ∃ c > 0, ∃ δ > 0, ∃ κ ≥ 1, ∀ y : ℝ → E, s.IsTrajectoryOn (fun _ => ()) y (Ici 0) →
      y 0 ∈ C → ‖y 0 - xstar‖ ≤ δ →
      ∀ t ∈ Ici (0 : ℝ), ‖y t - xstar‖ ≤ κ * Real.exp (-c * t) * ‖y 0 - xstar‖ := by
  sorry

/-- **No overshoot when the local norm is the global norm**: for the time-invariant system
`ẋ = F(x)`, with `osL(F) ≤ 0` on a forward invariant set `C` and an equilibrium `x⋆ ∈ C`, if
`osL(F) ≤ -c` on `C ∩ B̄(x⋆, δ)` in the same norm, then every trajectory `y` on `[0, ∞)` starting
in `C` within `δ` of `x⋆` satisfies `‖y(t) - x⋆‖ ≤ e^{-ct} ‖y(0) - x⋆‖`, the local exponential
estimate with overshoot factor `κ = 1`: the hypothesis `hloc` of
`ContinuousSystem.IsTrajectoryOn.diniDerivRight_norm_sub_le_of_norm_sub_le_exp_mul` and
`ContinuousSystem.IsTrajectoryOn.norm_sub_le_linearExponentialDecay_of_norm_sub_le_exp_mul`.  A
negative log norm `μ(DF(x⋆)) < 0` gives such `c` and `δ` by
`exists_oneSidedLipschitz_ball_le_of_logNorm_fderiv_neg`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.8 (iii). -/
@[blueprint "ctds:rem:convergence:iii:no-overshoot"
  (title := "No overshoot when the local norm is the global norm")
  (statement := /-- Consider the time-invariant system $\dot x = F(x)$, with
    $\operatorname{osL}(F) \le 0$ on $C$ (\cref{def:oneSidedLipschitz}), where $C$ is forward
    invariant (\cref{def:continuousSystem-isForwardInvariant}), and let $x^\star \in C$ with
    $F(x^\star) = 0$.  If $\operatorname{osL}(F) \le -c$ on $C \cap \bar B(x^\star, \delta)$ in
    the same norm, then every trajectory $y$ on $[0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}) with $y(0) \in C$ and
    $\|y(0) - x^\star\| \le \delta$ satisfies the local exponential estimate with overshoot
    factor $\kappa = 1$,
    \[ \|y(t) - x^\star\| \le e^{-ct} \|y(0) - x^\star\|, \qquad t \ge 0, \]
    the hypothesis of \cref{ctds:eq:continuous-saturated-error} and
    \cref{ctds:eq:continuous-linear-exponential}.  By
    \cref{ctds:rem:convergence:iii:neighborhood}, such $c > 0$ and $\delta > 0$ exist when $F$
    is continuously differentiable near $x^\star$ with $\mu(DF(x^\star)) < 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~6.8~(iii). -/)
  (proof := /-- The system is infinitesimally contracting with rate $c$ on
    $C \cap \bar B(x^\star, \delta)$
    (\cref{def:continuousSystem-isInfinitesimallyContractingOn}), hence contracting with rate
    $c$ there in the distance $\|x - y\|$
    (\cref{thm:continuousSystem-isInfinitesimallyContractingOn-isContractingOn}).  Apply
    \cref{ctds:ex:mixed-norms-linear-decay:i} with $N$ the norm of the state space
    (\cref{def:vectorNorm-induced}) and $\kappa_{\mathrm{glb}} = \kappa_{\mathrm{loc}} = 1$;
    then $\min\{1, e^{-ct}\} \le e^{-ct}$. -/)]
theorem norm_sub_le_exp_mul_of_oneSidedLipschitz_le {c δ : ℝ}
    (hF : ∀ t x, s.F t x () = F x)
    (hosL : osL F on C ≤ 0)
    (hC_inv : s.IsForwardInvariant (fun _ => ()) C)
    (hxstar : xstar ∈ C)
    (hFxstar : F xstar = 0)
    (hosL_loc : osL F on (C ∩ closedBall xstar δ) ≤ ((-c : ℝ) : EReal)) :
    ∀ y : ℝ → E, s.IsTrajectoryOn (fun _ => ()) y (Ici 0) → y 0 ∈ C →
      ‖y 0 - xstar‖ ≤ δ →
      ∀ t ∈ Ici (0 : ℝ), ‖y t - xstar‖ ≤ Real.exp (-c * t) * ‖y 0 - xstar‖ := by
  sorry

/-- **The error is a global Lyapunov function without overshoot**: under the hypotheses of
`ContinuousSystem.IsTrajectoryOn.diniDerivRight_norm_sub_le_of_norm_sub_le_exp_mul` with `c > 0`,
along every trajectory `x` on `[0, ∞)` starting in `C` the error decreases strictly off `x⋆`:
`D⁺‖x(t) - x⋆‖ < 0` whenever `x(t) ≠ x⋆`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.8 (iii). -/
@[blueprint "ctds:rem:convergence:iii:lyapunov-error"
  (title := "The error is a global Lyapunov function without overshoot")
  (statement := /-- Under the hypotheses of \cref{ctds:eq:continuous-saturated-error}, with
    $c > 0$, every trajectory $x$ on $[0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}) with $x(0) \in C$ satisfies
    \[ D^{+} \|x(t) - x^\star\| < 0 \qquad \text{whenever } t \ge 0, \ x(t) \ne x^\star \]
    (\cref{ctds:def:Dini-derivatives}): the error function $V_{x^\star}(x) = \|x - x^\star\|$,
    positive definite about $x^\star$, decreases strictly along every trajectory in $C$ away
    from $x^\star$, the decrease condition of a global Lyapunov function in the upper Dini
    derivative form.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~6.8~(iii). -/)
  (proof := /-- Write $d(t) = \|x(t) - x^\star\|$.  By \cref{ctds:eq:continuous-saturated-error},
    $D^{+} d(t) \le -c \operatorname{sat}_\delta(d(t))$.  If $x(t) \ne x^\star$, then
    $d(t) > 0$ and $\operatorname{sat}_\delta(d(t)) = \min\{d(t), \delta\} > 0$
    (\cref{ctds:ex:linear-exponential-decay:i:saturation-nonneg}), so
    $-c \operatorname{sat}_\delta(d(t)) < 0$. -/)]
theorem IsTrajectoryOn.diniDerivRight_norm_sub_neg_of_norm_sub_le_exp_mul {x : ℝ → E} {c δ : ℝ}
    (hF : ∀ t x, s.F t x () = F x)
    (hosL : osL F on C ≤ 0)
    (hC_conv : Convex ℝ C)
    (hC_inv : s.IsForwardInvariant (fun _ => ()) C)
    (hcomplete : s.IsForwardCompleteOn (fun _ => ()) 0 C)
    (hxstar : xstar ∈ C)
    (hc : 0 < c)
    (hδ : 0 < δ)
    (hloc : ∀ y : ℝ → E, s.IsTrajectoryOn (fun _ => ()) y (Ici 0) → y 0 ∈ C →
      ‖y 0 - xstar‖ ≤ δ →
      ∀ t ∈ Ici (0 : ℝ), ‖y t - xstar‖ ≤ Real.exp (-c * t) * ‖y 0 - xstar‖)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hx₀ : x 0 ∈ C) :
    ∀ t ∈ Ici (0 : ℝ), x t ≠ xstar → D⁺ (fun τ => ‖x τ - xstar‖) t < 0 := by
  sorry

/-- **The speed is a local Lyapunov function without overshoot**: for the time-invariant system
`ẋ = F(x)`, with `osL(F) ≤ 0` on a forward invariant set `C` and an equilibrium `x⋆ ∈ C`, if `F`
is continuous on `C ∩ B̄(x⋆, δ)` and `osL(F) ≤ -c` there, then along every trajectory `x` on
`[0, ∞)` starting in `C` within `δ` of `x⋆` the speed decays exponentially:
`‖F(x(t))‖ ≤ e^{-c(t-σ)} ‖F(x(σ))‖` for `0 ≤ σ ≤ t`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.8 (iii). -/
@[blueprint "ctds:rem:convergence:iii:lyapunov-speed"
  (title := "The speed is a local Lyapunov function without overshoot")
  (statement := /-- Consider the time-invariant system $\dot x = F(x)$, with
    $\operatorname{osL}(F) \le 0$ on $C$ (\cref{def:oneSidedLipschitz}), where $C$ is forward
    invariant (\cref{def:continuousSystem-isForwardInvariant}), and let $x^\star \in C$ with
    $F(x^\star) = 0$.  If $F$ is continuous on $C \cap \bar B(x^\star, \delta)$ and
    $\operatorname{osL}(F) \le -c$ there, then every trajectory $x$ on $[0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}) with $x(0) \in C$ and
    $\|x(0) - x^\star\| \le \delta$ satisfies, for the speed function $V_F(x) = \|F(x)\|$,
    \[ V_F\bigl(x(t)\bigr) \le e^{-c(t - \sigma)} \, V_F\bigl(x(\sigma)\bigr),
      \qquad 0 \le \sigma \le t: \]
    the decrease condition of a local Lyapunov function.  For $c > 0$, $V_F$ is positive
    definite about $x^\star$ on $C \cap \bar B(x^\star, \delta)$: $F$ is injective there
    (\cref{ctds:eq:osLip:Lip-inv-prop:injective}), so
    \cref{ctds:thm:monotonicity:ii:positive-definite} applies.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~6.8~(iii). -/)
  (proof := /-- The trajectory stays in $C$ by forward invariance, and its error to $x^\star$
    is nonincreasing (\cref{ctds:thm:monotonicity:iii}), so it stays in
    $C \cap \bar B(x^\star, \delta)$.  Apply
    \cref{ctds:thm:main-contractivity-result:ii:speed-decay} on $[0, t]$ with that set. -/)]
theorem IsTrajectoryOn.norm_apply_le_exp_mul_of_oneSidedLipschitz_le_of_norm_sub_le
    {x : ℝ → E} {c δ : ℝ}
    (hF : ∀ t x, s.F t x () = F x)
    (hFc : ContinuousOn F (C ∩ closedBall xstar δ))
    (hosL : osL F on C ≤ 0)
    (hC_inv : s.IsForwardInvariant (fun _ => ()) C)
    (hxstar : xstar ∈ C)
    (hFxstar : F xstar = 0)
    (hosL_loc : osL F on (C ∩ closedBall xstar δ) ≤ ((-c : ℝ) : EReal))
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hx₀ : x 0 ∈ C)
    (hxδ : ‖x 0 - xstar‖ ≤ δ) :
    ∀ t ∈ Ici (0 : ℝ), ∀ σ ∈ Icc 0 t, ‖F (x t)‖ ≤ Real.exp (-c * (t - σ)) * ‖F (x σ)‖ := by
  sorry

end LocalJacobian

end ContinuousSystem

/-! ## Discrete time -/

namespace DiscreteSystem

section RadialComparison

variable {E U Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : DiscreteSystem E U Y}
  {u : ℕ → U} {C : Set E}

/-- **Radial comparison, discrete time**: for a system nonexpansive on `C` (contracting with
factor `1`), let `x` and `y` be trajectory segments on `[k, k']` with values in `C`, where `y`
starts at the radial point `y(k) = x⋆ + (R / ‖x(k) - x⋆‖)(x(k) - x⋆)` with `R ≤ ‖x(k) - x⋆‖`.
Then `‖x(k') - x⋆‖ ≤ ‖x(k) - x⋆‖ - R + ‖y(k') - x⋆‖`. -/
@[blueprint "lem:discreteSystem-isContractingOn-radial-comparison"
  (title := "Radial comparison, discrete time")
  (latexEnv := "lemma")
  (statement := /-- Let the discrete-time system be nonexpansive on $C$, that is, contracting
    with factor $1$ on $C$ (\cref{ctds:def:discrete-contractivity}), let $x^\star \in E$,
    $k \le k'$, and let $x$ and $y$ be trajectories on $[k, k']$, satisfying the recursion for
    $k \le j < k'$ (\cref{def:discreteSystem-isTrajectoryOn}), with values in $C$ for
    $k \le j \le k'$.  Write $d(j) = \|x(j) - x^\star\|$ and let $R \le d(k)$.  If $y$ starts at
    the radial point
    \[ y(k) = x^\star + \frac{R}{d(k)} \bigl(x(k) - x^\star\bigr), \]
    then
    \[ d(k') \le d(k) - R + \|y(k') - x^\star\|. \]
    This is the discrete-time counterpart of \cref{ctds:eq:radial-comparison}. -/)
  (proof := /-- We show
    \[ d(k') \le \|x(k') - y(k')\| + \|y(k') - x^\star\| \le d(k) - R + \|y(k') - x^\star\|. \]
    The points $x^\star$, $y(k)$ and $x(k)$ are aligned:
    $x(k) - y(k) = (1 - R/d(k)) (x(k) - x^\star)$, and $1 - R/d(k) \ge 0$, so
    $\|x(k) - y(k)\| = d(k) - R$ when $d(k) > 0$; when $d(k) = 0$, then $y(k) = x^\star = x(k)$
    and $R \le 0$, so $\|x(k) - y(k)\| = 0 \le d(k) - R$.  The triangle inequality gives the
    first inequality, and \cref{ctds:thm:discrete-monotonicity:i} applied to $x$ and $y$ on
    $[k, k']$ gives $\|x(k') - y(k')\| \le \|x(k) - y(k)\| \le d(k) - R$. -/)]
theorem IsContractingOn.radial_comparison {x y : ℕ → E} {xstar : E} {k k' : ℕ} {R : ℝ}
    (hs : s.IsContractingOn u C 1)
    (hx : s.IsTrajectoryOn u x (Ico k k'))
    (hy : s.IsTrajectoryOn u y (Ico k k'))
    (hxC : MapsTo x (Icc k k') C)
    (hyC : MapsTo y (Icc k k') C)
    (hkk' : k ≤ k')
    (hR : R ≤ ‖x k - xstar‖)
    (hy₀ : y k = xstar + (R / ‖x k - xstar‖) • (x k - xstar)) :
    ‖x k' - xstar‖ ≤ ‖x k - xstar‖ - R + ‖y k' - xstar‖ := by
  calc ‖x k' - xstar‖ ≤ ‖x k' - y k'‖ + ‖y k' - xstar‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖x k - y k‖ + ‖y k' - xstar‖ := by
        gcongr
        simpa only [dist_eq_norm] using
          hs.antitoneOn_dist hx hy hxC hyC ⟨le_rfl, hkk'⟩ ⟨hkk', le_rfl⟩ hkk'
    _ ≤ ‖x k - xstar‖ - R + ‖y k' - xstar‖ := by
        gcongr
        rw [hy₀]
        exact norm_sub_radialPoint_le hR

end RadialComparison

section LocalToGlobal

open Filter Function Topology

variable {E Y : Type*} [NormedAddCommGroup E] {s : DiscreteSystem E Unit Y} {T : E → E}
  {C : Set E} {xstar : E}

/-- **Local-to-global asymptotic stability, discrete time**: for the time-invariant system
`x⁺ = T(x)`, with `T` nonexpansive on a convex set `C` that it maps into itself, a fixed point
`x⋆ ∈ C` that is locally asymptotically stable relative to `C` is globally asymptotically stable
relative to `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.16 (i). -/
@[blueprint "ctds:thm:discrete-convergence:i"
  (title := "Local-to-global asymptotic stability, discrete time")
  (statement := /-- Consider the time-invariant system $x(k+1) = T(x(k))$, with $C$ convex,
    $T(C) \subseteq C$ and $T$ nonexpansive on $C$: $\|T(x) - T(y)\| \le \|x - y\|$ for
    $x, y \in C$.  Let $x^\star \in C$ with $T(x^\star) = x^\star$.  If $x^\star$ is locally
    asymptotically stable relative to $C$
    (\cref{def:discreteSystem-locallyAsymptoticallyStableOn}), then $x^\star$ is globally
    asymptotically stable relative to $C$
    (\cref{def:discreteSystem-globallyAsymptoticallyStableOn}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.16 (i). -/)
  (proof := /-- The next-state maps are all $T$, so the system is nonexpansive on $C$
    (\cref{ctds:def:discrete-contractivity}, \cref{lem:lipschitzConstant-le-iff}), and a
    trajectory on $[k_0, \infty)$ satisfies $x(k_0 + j) = T^{j}(x(k_0))$
    (\cref{lem:discreteSystem-isTrajectoryOn-eq-iterate}); conversely, for every $y \in E$ the
    iterates $j \mapsto T^{j}(y)$ form a trajectory on $[0, \infty)$ from $y$.  \emph{Stability}
    relative to $C$ is \cref{ctds:thm:discrete-monotonicity:iii:stable}.

    \emph{Convergence.}  Local asymptotic stability at the initial time $0$ gives $c > 0$; let
    $R = c/2$.  For $y \in W_R = C \cap \bar B(x^\star, R)$, the iterates $T^{j}(y)$ converge to
    $x^\star$; so every trajectory on $[k_1, \infty)$ starting in $W_R$ converges to $x^\star$,
    for every $k_1$.  Let $x$ be a trajectory on $[k_0, \infty)$ with $x(k_0) \in C$; it stays in
    $C$, since $T(C) \subseteq C$.  Let $\bar d \ge 0$ be the infimum of the error
    $d(k) = \|x(k) - x^\star\|$ over $k \ge k_0$.  If $d(k_1) \le R$ at some $k_1 \ge k_0$,
    then $x(k_1) \in W_R$, so $x(k) \to x^\star$.  Otherwise $d(k) > R$ for all $k \ge k_0$.
    Fix such a $k$ with $d(k) < \bar d + R/2$; the radial point
    $\widetilde{x} = x^\star + (R/d(k))(x(k) - x^\star)$ is a convex combination of $x^\star$ and
    $x(k)$, so it lies in $W_R$, and the iterates $y(j) = T^{j - k}(\widetilde{x})$ form a
    trajectory on $[k, \infty)$ in $C$ converging to $x^\star$.  Take $j \ge k$ with
    $\|y(j) - x^\star\| < R/2$.  The radial comparison
    (\cref{lem:discreteSystem-isContractingOn-radial-comparison}) on $[k, j]$ gives
    \[ \bar d \le d(j) \le d(k) - R + \|y(j) - x^\star\| < \bar d + R/2 - R + R/2 = \bar d, \]
    a contradiction. -/)]
theorem globallyAsymptoticallyStableOn_of_locallyAsymptoticallyStableOn_of_lipschitzOnWith
    [NormedSpace ℝ E]
    (hF : ∀ k x, s.F k x () = T x)
    (hT : LipschitzOnWith 1 T C)
    (hC_conv : Convex ℝ C)
    (hTC : MapsTo T C C)
    (hxstar : xstar ∈ C)
    (hfix : IsFixedPt T xstar)
    (hlas : s.LocallyAsymptoticallyStableOn C xstar) :
    s.GloballyAsymptoticallyStableOn C xstar := by
  have hF' : ∀ k x, s.vectorField (fun _ => ()) k x = T x := fun k x => hF k x
  -- the system is nonexpansive on `C`, its next-state maps all being `T`
  have hs : s.IsContractingOn (fun _ => ()) C 1 := fun k => by
    rw [show s.vectorField (fun _ => ()) k = T from funext (hF' k)]
    exact lipschitzConstant_le_iff.2 hT
  -- trajectories on `[k₀, ∞)` that start in `C` stay in `C`, since `T(C) ⊆ C`
  have hstay {k₀ : ℕ} {z : ℕ → E} (hz : s.IsTrajectoryOn (fun _ => ()) z (Ici k₀))
      (hz₀ : z k₀ ∈ C) : MapsTo z (Ici k₀) C := fun j (hj : k₀ ≤ j) => by
    induction j, hj using Nat.le_induction with
    | base => exact hz₀
    | succ j hj ih => rw [hz j hj, hF']; exact hTC ih
  -- every trajectory starting in `C` within `R < c` of `x⋆`, at any time, converges to `x⋆`
  obtain ⟨c, hc, hconv⟩ := hlas.2 0
  obtain ⟨R, hR, hRc⟩ : ∃ R, 0 < R ∧ R < c := ⟨c / 2, half_pos hc, half_lt_self hc⟩
  have hattr (k₁ : ℕ) (z : ℕ → E) (hz : s.IsTrajectoryOn (fun _ => ()) z (Ici k₁))
      (hzC : z k₁ ∈ C) (hzR : ‖z k₁ - xstar‖ ≤ R) : Tendsto z atTop (𝓝 xstar) := by
    -- `z(k₁ + j) = T^j(z(k₁))`, and the iterates from `z(k₁)` are a trajectory from time `0`
    have h := hconv (fun j => T^[j] (z k₁)) (by simpa using isTrajectoryOn_iterate hF' 0 (z k₁))
      (by simpa using hzC) (by simpa using hzR.trans_lt hRc)
    exact (tendsto_add_atTop_iff_nat k₁).1 (h.congr fun j => by rw [add_comm, hz.eq_iterate hF'])
  refine ⟨stableOn_of_lipschitzOnWith hF hT hTC hxstar hfix, fun k₀ x hx hx₀ => ?_⟩
  have hxC := hstay hx hx₀
  -- the error `d(k) = ‖x(k) - x⋆‖` reaches `R`
  obtain ⟨k₁, hk₁, hxk₁⟩ : ∃ k₁ ∈ Ici k₀, ‖x k₁ - xstar‖ ≤ R := by
    by_contra! hfar
    -- `d̄`, the infimum of `d` on `[k₀, ∞)`, and a time `k` with `d(k) < d̄ + R / 2`
    have hbdd : BddBelow ((fun k => ‖x k - xstar‖) '' Ici k₀) :=
      ⟨0, by rintro _ ⟨k, -, rfl⟩; exact norm_nonneg _⟩
    obtain ⟨_, ⟨k, hk, rfl⟩, hdk⟩ := exists_lt_of_csInf_lt (nonempty_Ici.image _)
      (lt_add_of_pos_right (sInf ((fun k => ‖x k - xstar‖) '' Ici k₀)) (half_pos hR))
    have hd : 0 < ‖x k - xstar‖ := hR.trans (hfar k hk)
    -- the radial point `x̃` lies in `C`
    set p := xstar + (R / ‖x k - xstar‖) • (x k - xstar) with hp
    have hpC : p ∈ C :=
      hC_conv.add_smul_sub_mem hxstar (hxC hk) ⟨by positivity, (div_le_one hd).2 (hfar k hk).le⟩
    -- the iterates `y(j) = T^{j - k}(x̃)` from `x̃`, with `‖x̃ - x⋆‖ = R`, converge to `x⋆`
    have hy := isTrajectoryOn_iterate hF' k p
    have hy₀ : T^[k - k] p = p := by simp
    have hyC := hstay hy (hy₀.symm ▸ hpC)
    have hylim := hattr k _ hy (hyC self_mem_Ici) (by
      rw [hy₀, hp, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hd.ne'])
    obtain ⟨j, hyj, hkj⟩ :=
      ((hylim.eventually (Metric.ball_mem_nhds xstar (half_pos hR))).and
        (eventually_ge_atTop k)).exists
    rw [dist_eq_norm] at hyj
    -- the radial comparison on `[k, j]`, against `d̄ ≤ d(j)`
    have hsub : Icc k j ⊆ Ici k₀ := fun i hi => mem_Ici.2 ((mem_Ici.1 hk).trans hi.1)
    have hcomp := hs.radial_comparison (fun i hi => hx i ((mem_Ici.1 hk).trans hi.1))
      (fun i hi => hy i hi.1) (hxC.mono_left hsub) (hyC.mono_left Icc_subset_Ici_self) hkj
      (hfar k hk).le hy₀
    have hdj := csInf_le hbdd ⟨j, (mem_Ici.1 hk).trans hkj, rfl⟩
    simp only at hdj
    linarith
  exact hattr k₁ x (fun k hk => hx k ((mem_Ici.1 hk₁).trans hk)) (hxC hk₁) hxk₁

/-- **A globally asymptotically stable fixed point is the only one**: for the time-invariant
system `x⁺ = T(x)`, a fixed point `x⋆ ∈ C` that is globally asymptotically stable relative to `C`
is the only fixed point in `C`: `E_T = {z ∈ C | T z = z} = {x⋆}`.  With
`DiscreteSystem.globallyAsymptoticallyStableOn_of_locallyAsymptoticallyStableOn_of_lipschitzOnWith`,
this holds for a locally asymptotically stable fixed point when `T` is nonexpansive on a convex
set `C` that it maps into itself.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.16 (i). -/
@[blueprint "ctds:thm:discrete-convergence:i:unique"
  (title := "A globally asymptotically stable fixed point is the unique fixed point")
  (statement := /-- Consider the time-invariant system $x(k+1) = T(x(k))$ and let
    $x^\star \in C$ with $T(x^\star) = x^\star$.  If $x^\star$ is globally asymptotically stable
    relative to $C$ (\cref{def:discreteSystem-globallyAsymptoticallyStableOn}), then $x^\star$
    is the unique fixed point in $C$: $E_T = \{z \in C : T(z) = z\} = \{x^\star\}$.  By
    \cref{ctds:thm:discrete-convergence:i}, this holds under the hypotheses there.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.16 (i). -/)
  (proof := /-- $x^\star \in E_T$ by hypothesis.  Let $z \in E_T$.  The constant sequence
    $k \mapsto z$ is a trajectory on $[0, \infty)$ (\cref{def:discreteSystem-isTrajectoryOn}),
    $z$ being a fixed point, starting in $C$, so by global asymptotic stability it converges to
    $x^\star$; a constant sequence converges only to its value, so $z = x^\star$.  That is, any
    other fixed point would be a constant trajectory not converging to $x^\star$. -/)]
theorem fixedPoints_eq_singleton_of_globallyAsymptoticallyStableOn
    (hF : ∀ k x, s.F k x () = T x)
    (hxstar : xstar ∈ C)
    (hfix : IsFixedPt T xstar)
    (hgas : s.GloballyAsymptoticallyStableOn C xstar) :
    {z ∈ C | IsFixedPt T z} = {xstar} := by
  ext z
  refine ⟨fun ⟨hz, hTz⟩ => ?_, fun hz => by rw [mem_singleton_iff.1 hz]; exact ⟨hxstar, hfix⟩⟩
  -- the constant trajectory at the fixed point `z` converges to `x⋆`
  have hconst : s.IsTrajectoryOn (fun _ => ()) (fun _ => z) (Ici 0) := fun k _ => by
    rw [vectorField_apply, hF, hTz.eq]
  exact tendsto_const_nhds_iff.1 ((hgas.2 0) _ hconst hz)

/-- **The canonical residual Lyapunov function**: for the time-invariant system `x⁺ = T(x)`,
with `T` nonexpansive on `C`, if a fixed point `x⋆ ∈ C` is globally asymptotically stable
relative to `C`, then the residual `‖T(x) - x‖` is a weak Lyapunov function for `x⋆` within `C`.
With
`DiscreteSystem.globallyAsymptoticallyStableOn_of_locallyAsymptoticallyStableOn_of_lipschitzOnWith`,
this holds for a locally asymptotically stable fixed point when `C` is moreover convex and mapped
into itself by `T`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.16 (i). -/
@[blueprint "ctds:thm:discrete-convergence:i:weak-lyapunov-residual"
  (title := "The canonical residual Lyapunov function")
  (statement := /-- Consider the time-invariant system $x(k+1) = T(x(k))$, with $T$ nonexpansive
    on $C$: $\|T(x) - T(y)\| \le \|x - y\|$ for $x, y \in C$.  Let $x^\star \in C$ with
    $T(x^\star) = x^\star$.  If $x^\star$ is globally asymptotically stable relative to $C$
    (\cref{def:discreteSystem-globallyAsymptoticallyStableOn}), then the residual
    $V_T(x) = \|T(x) - x\|$, the canonical residual Lyapunov function, is a weak Lyapunov
    function for $x^\star$ within $C$
    (\cref{ctds:sec:weakly-contracting:intro:weak-lyapunov:discrete}).  By
    \cref{ctds:thm:discrete-convergence:i}, this holds under the hypotheses there.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.16 (i). -/)
  (proof := /-- $E_T = \{x^\star\}$ by \cref{ctds:thm:discrete-convergence:i:unique}; then
    \cref{ctds:thm:discrete-monotonicity:ii:weak-lyapunov} applies. -/)]
theorem isWeakLyapunovFunctionOn_norm_apply_sub_of_globallyAsymptoticallyStableOn
    (hF : ∀ k x, s.F k x () = T x)
    (hT : LipschitzOnWith 1 T C)
    (hxstar : xstar ∈ C)
    (hfix : IsFixedPt T xstar)
    (hgas : s.GloballyAsymptoticallyStableOn C xstar) :
    s.IsWeakLyapunovFunctionOn (fun x => ‖T x - x‖) {xstar} C := by
  exact isWeakLyapunovFunctionOn_norm_apply_sub_of_lipschitzOnWith hF hT
    (fixedPoints_eq_singleton_of_globallyAsymptoticallyStableOn hF hxstar hfix hgas)

/-- **The residual tends to zero**: for the time-invariant system `x⁺ = T(x)`, if a fixed point
`x⋆` is globally asymptotically stable relative to `C`, then `‖T(x(k)) - x(k)‖ → 0` along every
trajectory on `[k₀, ∞)` starting in `C`.  Unlike continuous time, no continuity of `T` is needed:
`T(x(k)) - x(k)` is the increment `x(k+1) - x(k)` of a convergent sequence.  With
`DiscreteSystem.globallyAsymptoticallyStableOn_of_locallyAsymptoticallyStableOn_of_lipschitzOnWith`,
this holds for a locally asymptotically stable fixed point `x⋆ ∈ C` when `T` is nonexpansive on
a convex set `C` that it maps into itself.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.16 (i). -/
@[blueprint "ctds:thm:discrete-convergence:i:tendsto-residual"
  (title := "The residual along a trajectory tends to zero")
  (statement := /-- Consider the time-invariant system $x(k+1) = T(x(k))$.  If $x^\star$ is
    globally asymptotically stable relative to $C$
    (\cref{def:discreteSystem-globallyAsymptoticallyStableOn}), then every trajectory $x$ on
    $[k_0, \infty)$ (\cref{def:discreteSystem-isTrajectoryOn}) with $x(k_0) \in C$ satisfies
    $V_T(x(k)) = \|T(x(k)) - x(k)\| \to 0$ as $k \to \infty$.  By
    \cref{ctds:thm:discrete-convergence:i}, this holds under the hypotheses there.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.16 (i). -/)
  (proof := /-- By global asymptotic stability, $x(k) \to x^\star$.  For $k \ge k_0$,
    $T(x(k)) - x(k) = x(k+1) - x(k)$, and $x(k+1) - x(k) \to x^\star - x^\star = 0$; the norm is
    continuous. -/)]
theorem IsTrajectoryOn.tendsto_norm_apply_sub_of_globallyAsymptoticallyStableOn {x : ℕ → E}
    {k₀ : ℕ}
    (hF : ∀ k x, s.F k x () = T x)
    (hgas : s.GloballyAsymptoticallyStableOn C xstar)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici k₀))
    (hx₀ : x k₀ ∈ C) :
    Tendsto (fun k => ‖T (x k) - x k‖) atTop (𝓝 0) := by
  have hxlim : Tendsto x atTop (𝓝 xstar) := hgas.2 k₀ x hx hx₀
  -- `T(x(k)) - x(k) = x(k+1) - x(k)` for `k ≥ k₀`, the increment of a convergent sequence
  have h : Tendsto (fun k => ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
    simpa using ((hxlim.comp (tendsto_add_atTop_nat 1)).sub hxlim).norm
  refine h.congr' ((eventually_ge_atTop k₀).mono fun k hk => ?_)
  rw [hx k hk, vectorField_apply, hF]

end LocalToGlobal

end DiscreteSystem
