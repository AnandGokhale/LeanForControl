/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Analysis.SpecialFunctions.LambertW
public import ControlLib.Comparison.SaturatedDecay
public import ControlLib.Contraction.Nonexpansive.Monotonicity
public import ControlLib.Contraction.Norms.Polyhedral
public import ControlLib.LinearSystems.Stability.DefsStability
public import ControlLib.ODEs.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Architect

import ControlLib.ODEs.ComparisonLemma
import ControlLib.Contraction.Systems.ContractionBound
import ControlLib.Contraction.Properties.Equilibrium
import ControlLib.Analysis.OmegaLimit
import ControlLib.Stability.Continuous.LaSalle
import ControlLib.LinearSystems.Stability.Continuous.HurwitzLogNorm
import ControlLib.LinearSystems.Stability.Discrete.LyapunovEquation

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
  globally asymptotically stable relative to `C`, so the consequences above apply;
* in `ContinuousSystem`,
  `IsTrajectoryOn.vectorNorm_sub_le_linearExponentialDecay_of_vectorNorm_sub_le_mul_exp_mul` and
  `globallyAsymptoticallyStableOn_of_vectorNorm_sub_le_mul_exp_mul` — the same in a norm `N` on a
  finite-dimensional space, with `osL_N(F) ≤ 0` and the local estimate in `N`.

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

A local geometric estimate `‖y(j) - x⋆‖ ≤ κ qʲ ‖y(0) - x⋆‖`, along the trajectories starting in
`C` within `δ` of `x⋆`, spreads to a linear–geometric bound on all of `C`:

* `discrete_effective_decay_threshold_le` — with the round length `m_ϑ = min {j : κ qʲ ≤ ϑ}`,
  the effective decay threshold `δ_ϑ = δ (1 - ϑ) / ((1 - q) m_ϑ)` is at most `δ`;
* `DiscreteSystem.IsTrajectoryOn.norm_sub_le_linearGeometricDecay_of_norm_sub_le_mul_pow_mul` —
  every trajectory from `C` satisfies `‖x(k) - x⋆‖ ≤ lgd((k - m_κ)₊; ‖x(0) - x⋆‖, δ_ϑ, q)`, with
  `m_κ = min {j : κ qʲ ≤ 1}`;
* `DiscreteSystem.globallyAsymptoticallyStableOn_of_norm_sub_le_mul_pow_mul` — `x⋆` is globally
  asymptotically stable relative to `C`, so the consequences above apply.

Without overshoot (`κ = 1`):

* `DiscreteSystem.IsTrajectoryOn.norm_sub_succ_sub_norm_sub_le_of_norm_sub_le_pow_mul` — the
  error decreases at the saturated rate, `d(k+1) - d(k) ≤ -(1 - q) sat_δ(d(k))`;
* `DiscreteSystem.IsTrajectoryOn.norm_sub_le_linearGeometricDecay_of_norm_sub_le_pow_mul` —
  `‖x(k) - x⋆‖ ≤ lgd(k; ‖x(0) - x⋆‖, δ, q)`.

The local geometric estimate from a local norm, and from the Jacobian at `x⋆`:

* `DiscreteSystem.IsTrajectoryOn.norm_sub_le_min_one_mul_pow_mul_of_vectorNorm_sub_le`,
  `DiscreteSystem.norm_sub_le_mul_pow_mul_of_vectorNorm_sub_le` — nonexpansive on `C` in the norm
  of `E` and contractive with factor `q` near `x⋆` in a norm `N` gives the local estimate with
  overshoot factor `κ = κ_glb κ_loc`;
* `antitoneOn_linearGeometricDecay_threshold` — `lgd` is nonincreasing in the threshold;
  `exists_optimal_round_length`, `isGreatest_discrete_effective_decay_threshold`,
  `discrete_effective_decay_threshold_round_eq` — the largest `δ_ϑ` is found by an integer
  search, at `ϑ⋆ = κ q^{m⋆}`; without overshoot `m⋆ = 1`
  (`discrete_effective_decay_threshold_ratio_lt_one`);
* `DiscreteSystem.exists_norm_sub_le_mul_pow_mul_of_realSpectralRadius_lt_one` — a Jacobian with
  spectral radius `ρ(DT(x⋆)) < 1` gives the local estimate;
* `DiscreteSystem.norm_sub_le_pow_mul_of_lipschitzOnWith` — contractivity near `x⋆` in the norm
  of `E` gives it with `κ = 1`; then the error decreases strictly off `x⋆`,
  `DiscreteSystem.IsTrajectoryOn.norm_sub_succ_lt_of_norm_sub_le_pow_mul`, and the residual
  decays geometrically near `x⋆`,
  `DiscreteSystem.IsTrajectoryOn.norm_apply_sub_le_pow_mul_of_lipschitzOnWith`.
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

section AnalyticPolyhedral

open Filter Topology
open scoped LogNorm

/-- **Analytic–polyhedral convergence**: for the time-invariant system `ẋ = F(x)` on `ℝⁿ` with a
polyhedral norm, with `F` real analytic on a neighborhood of a closed forward invariant set `C`,
`osL(F) ≤ 0` on `C`, solutions from `C` forward complete and an equilibrium in `C`, every
trajectory on `[t₀, ∞)` starting in `C` converges to an equilibrium `x^∞ ∈ C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.7 (i). -/
@[blueprint "ctds:thm:convergence:i"
  (title := "Analytic--polyhedral convergence")
  (statement := /-- Let $\|\cdot\|$ be a polyhedral norm on $\mathbb{R}^n$
    (\cref{ctds:sec:properties-norms:polyhedral}) and consider the time-invariant system
    $\dot x = F(x)$, with $F$ real analytic at every point of $C \subseteq \mathbb{R}^n$, hence on
    an open neighborhood of $C$, and $\operatorname{osL}(F) \le 0$ on $C$
    (\cref{def:oneSidedLipschitz}).  Let $C$ be closed and forward invariant
    (\cref{def:continuousSystem-isForwardInvariant}), with solutions from $C$ forward complete
    from time $0$ (\cref{def:continuousSystem-isForwardCompleteOn}), and let the equilibrium set
    $E_F = \{z \in C : F(z) = \mathbf{0}_n\}$ be nonempty.  Then every trajectory $x$ on
    $[t_0, \infty)$ (\cref{def:continuousSystem-isTrajectoryOn}) with $x(t_0) \in C$ converges
    to an equilibrium $x^\infty \in E_F$.  That the distance $V_{E_F}(x) =
    \operatorname{dist}(x, E_F)$ is a weak Lyapunov function for $E_F$ within $C$ is
    \cref{ctds:thm:monotonicity:iii:weak-lyapunov-distance}.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.7 (i). -/)
  (proof := /-- The trajectory stays in $C$ by forward invariance, and it is bounded
    (\cref{ctds:thm:monotonicity:iii:bounded}, at a point of $E_F$).  Its $\omega$-limit set
    $\Omega$ (\cref{def:omegaLimitSet}) is therefore nonempty and compact
    (\cref{ctds:ex:omegalimit-weakly-contracting:i:nonempty},
    \cref{ctds:ex:omegalimit-weakly-contracting:i:compact}), contained in the closed set $C$
    (\cref{lem:omegaLimitSet-subset-of-eventually-mem}), and forward invariant
    (\cref{lem:continuousSystem-isForwardInvariant-omegaLimitSet}, with
    $\operatorname{osL}(F) \le 0$ on the closed forward invariant set $C$).

    $F$ is continuous on $C$, being analytic there, so the speed $\|F(x(t))\|$ is nonincreasing
    on $[t_0, \infty)$ (\cref{ctds:thm:monotonicity:ii}) and bounded below by $0$; it converges to
    some $v \ge 0$.  Each $q \in \Omega$ is a cluster point of $x$ and $z \mapsto \|F(z)\|$ is
    continuous at $q$, so $\|F(q)\| = v$ (\cref{lem:eq-of-tendsto-of-mem-omegaLimitSet}).

    Let $q \in \Omega$ and let $y$ be the trajectory on $[0, \infty)$ from $q$ (forward
    completeness: extend the trivial trajectory on $[0, 0]$).  By the forward invariance of
    $\Omega$, $y$ takes values in the compact set $\Omega \subseteq C$, so it is bounded and
    $\|F(y(t))\| = v$ for all $t \ge 0$.  By \cref{ctds:ex:analytic-velocity-polyhedral:iv},
    $q = y(0)$ is an equilibrium.  Hence $\Omega \subseteq E_F$.

    Finally pick $q \in \Omega \subseteq E_F$.  By \cref{ctds:thm:monotonicity:iii} at the
    equilibrium $q$, $t \mapsto \|x(t) - q\|$ is nonincreasing on $[t_0, \infty)$; since $q$ is
    an $\omega$-limit point it is frequently small, so it tends to $0$
    (\cref{lem:tendsto-infDist-of-antitoneOn}, with the set $\{q\}$).  So
    $x(t) \to x^\infty = q$. -/)]
theorem IsTrajectoryOn.exists_tendsto_equilibrium_of_isPolyhedral {t₀ : ℝ}
    (hN : N.IsPolyhedral)
    (hF : ∀ t x, s.F t x () = F x)
    (hFC : AnalyticOnNhd ℝ F C)
    (hosL : osL F on C ≤ 0)
    (hC : IsClosed C)
    (hC_inv : s.IsForwardInvariant (fun _ => ()) C)
    (hcomplete : s.IsForwardCompleteOn (fun _ => ()) 0 C)
    (hE : {z ∈ C | F z = 0}.Nonempty)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici t₀))
    (hx₀ : x t₀ ∈ C) :
    ∃ xinf ∈ {z ∈ C | F z = 0}, Tendsto x atTop (𝓝 xinf) := by
  -- the trajectory stays in `C`, and it is bounded, its `ω`-limit set `Ω` lying in `C`
  obtain ⟨xstar, hxstar, hFxstar⟩ := hE
  have hxC := hx.mapsTo_of_isForwardInvariant hC_inv hx₀
  have hbdd := hx.isBounded_image_of_oneSidedLipschitz_nonpos hF hosL hxstar hFxstar hxC
  have hΩC : omegaLimitSet x ⊆ C :=
    omegaLimitSet_subset_of_eventually_mem hC ((eventually_ge_atTop t₀).mono hxC)
  -- the speed `‖F(x(t))‖` is nonincreasing on `[t₀, ∞)`, so it converges, to some `v`
  have hanti : AntitoneOn (fun t => ‖F (x t)‖) (Ici t₀) := fun a ha b hb hab =>
    (hx.mono Icc_subset_Ici_self).antitoneOn_norm_apply_of_oneSidedLipschitz_nonpos (t₁ := b) hF
      hFC.continuousOn hosL (hxC.mono_left Icc_subset_Ici_self) ⟨ha, hab⟩
      ⟨(mem_Ici.1 ha).trans hab, le_rfl⟩ hab
  have hmono : Antitone fun t => ‖F (x (max t t₀))‖ := fun a b hab =>
    hanti (le_max_right a t₀) (le_max_right b t₀) (max_le_max_right t₀ hab)
  have hv : Tendsto (fun t => ‖F (x t)‖) atTop (𝓝 (⨅ t, ‖F (x (max t t₀))‖)) :=
    (tendsto_atTop_ciInf hmono ⟨0, forall_mem_range.2 fun _ => norm_nonneg _⟩).congr'
      ((eventually_ge_atTop t₀).mono fun t ht => by rw [max_eq_left ht])
  -- every `q ∈ Ω` is an equilibrium: the trajectory from `q` stays in `Ω`, at speed `v`
  have hΩE : omegaLimitSet x ⊆ {z ∈ C | F z = 0} := by
    intro q hq
    obtain ⟨y, hy, hy₀⟩ := hcomplete.exists_isTrajectoryOn (hΩC hq)
    have hyΩ : MapsTo y (Ici 0) (omegaLimitSet x) := fun t ht =>
      isForwardInvariant_omegaLimitSet hF (K := 0) (by simpa using hosL) hC hC_inv hx hx₀ 0 t y
        (hy.mono Icc_subset_Ici_self) (hy₀ ▸ hq) t ⟨ht, le_rfl⟩
    have h := hy.eq_equilibrium_of_norm_apply_eq hN hF hFC (hyΩ.mono_right hΩC)
      ((isCompact_omegaLimitSet_of_isBounded hbdd).isBounded.subset (image_subset_iff.2 hyΩ))
      fun t ht => eq_of_tendsto_of_mem_omegaLimitSet (g := fun z => ‖F z‖)
        (hFC _ (hΩC (hyΩ ht))).continuousAt.norm hv (hyΩ ht)
    exact ⟨hΩC hq, hy₀ ▸ h.2⟩
  -- pick `q ∈ Ω`: `‖x(t) - q‖` does not increase and is frequently small, so it tends to `0`
  obtain ⟨q, hq⟩ := nonempty_omegaLimitSet_of_isBounded hbdd
  refine ⟨q, hΩE hq, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  have h := tendsto_infDist_of_antitoneOn (S := {q}) (t₀ := t₀) (fun a ha b hb hab => by
    simpa [Metric.infDist_singleton, dist_eq_norm] using
      (hx.mono Icc_subset_Ici_self).antitoneOn_norm_sub_of_oneSidedLipschitz_nonpos (t₁ := b) hF
        hosL (hΩE hq).1 (hΩE hq).2 (hxC.mono_left Icc_subset_Ici_self) ⟨ha, hab⟩
        ⟨(mem_Ici.1 ha).trans hab, le_rfl⟩ hab) ⟨q, hq, rfl⟩
  simpa [Metric.infDist_singleton] using h

/-- **The distance to the equilibrium set tends to zero**: under the hypotheses of
`ContinuousSystem.IsTrajectoryOn.exists_tendsto_equilibrium_of_isPolyhedral`, the distance
`dist(x(t), E_F)` to the equilibrium set `E_F = {z ∈ C | F z = 0}` tends to zero along every
trajectory on `[t₀, ∞)` starting in `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.7 (i). -/
@[blueprint "ctds:thm:convergence:i:tendsto-distance"
  (title := "The distance to the equilibrium set tends to zero")
  (statement := /-- Under the hypotheses of \cref{ctds:thm:convergence:i}, every trajectory $x$ on
    $[t_0, \infty)$ (\cref{def:continuousSystem-isTrajectoryOn}) with $x(t_0) \in C$ satisfies
    $V_{E_F}(x(t)) = \operatorname{dist}(x(t), E_F) \to 0$ as $t \to \infty$, where
    $E_F = \{z \in C : F(z) = \mathbf{0}_n\}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.7 (i). -/)
  (proof := /-- By \cref{ctds:thm:convergence:i}, $x(t) \to x^\infty$ for some
    $x^\infty \in E_F$, so $V_{E_F}(x(t)) \le \|x(t) - x^\infty\| \to 0$. -/)]
theorem IsTrajectoryOn.tendsto_infDist_equilibria_of_isPolyhedral {t₀ : ℝ}
    (hN : N.IsPolyhedral)
    (hF : ∀ t x, s.F t x () = F x)
    (hFC : AnalyticOnNhd ℝ F C)
    (hosL : osL F on C ≤ 0)
    (hC : IsClosed C)
    (hC_inv : s.IsForwardInvariant (fun _ => ()) C)
    (hcomplete : s.IsForwardCompleteOn (fun _ => ()) 0 C)
    (hE : {z ∈ C | F z = 0}.Nonempty)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici t₀))
    (hx₀ : x t₀ ∈ C) :
    Tendsto (fun t => Metric.infDist (x t) {z ∈ C | F z = 0}) atTop (𝓝 0) := by
  obtain ⟨xinf, hxinf, hlim⟩ :=
    hx.exists_tendsto_equilibrium_of_isPolyhedral hN hF hFC hosL hC hC_inv hcomplete hE hx₀
  exact squeeze_zero (fun t => Metric.infDist_nonneg)
    (fun t => Metric.infDist_le_dist_of_mem hxinf) (tendsto_iff_dist_tendsto_zero.1 hlim)

end AnalyticPolyhedral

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

/-- The radial point `x⋆ + (R / ‖p - x⋆‖)(p - x⋆)`, for `R ≥ 0` and `p ≠ x⋆`, lies at distance
`R` from `x⋆`. -/
private lemma _root_.norm_radialPoint_sub {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p xstar : V} {R : ℝ} (hR : 0 ≤ R) (hp : 0 < ‖p - xstar‖) :
    ‖xstar + (R / ‖p - xstar‖) • (p - xstar) - xstar‖ = R := by
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ hp.ne']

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
  -- the local estimate along a trajectory from time `t`, applied to its shift to time `0`
  have hlocal {z : ℝ → E} (hz : s.IsTrajectoryOn (fun _ => ()) z (Ici t)) (hzC : z t ∈ C)
      (hzδ : ‖z t - xstar‖ ≤ δ) :
      ‖z (u + t) - xstar‖ ≤ κ * Real.exp (-c * u) * ‖z t - xstar‖ := by
    simpa using hloc _ (hz.comp_add_of_mapsTo (F_eq_of_timeInvariant hF) t
      fun τ hτ => by simpa using hτ) (by simpa using hzC) (by simpa using hzδ) u hu
  have hxC := hx.mapsTo_of_isForwardInvariant hC_inv hx₀
  rw [add_comm t u]
  rcases le_or_gt ‖x t - xstar‖ δ with hd | hd
  · -- near `x⋆`: the local estimate along `x` from time `t`
    rw [min_eq_left hd, sub_self, zero_add]
    exact hlocal (hx.mono (Ici_subset_Ici.2 ht)) (hxC ht) hd
  -- far from `x⋆`: the radial point `x̃` at distance `δ` lies in `C`
  rw [min_eq_right hd.le]
  have hd₀ : 0 < ‖x t - xstar‖ := hδ.trans hd
  set p := xstar + (δ / ‖x t - xstar‖) • (x t - xstar)
  have hpC : p ∈ C :=
    hC_conv.add_smul_sub_mem hxstar (hxC ht) ⟨by positivity, (div_le_one hd₀).2 hd.le⟩
  -- a trajectory `y` on `[t, ∞)` from `x̃`, which stays in `C`
  obtain ⟨y, hy, hy₀⟩ := (hcomplete.of_zero hF t).exists_isTrajectoryOn hpC
  have hyC := hy.mapsTo_of_isForwardInvariant hC_inv (hy₀ ▸ hpC)
  have hyδ : ‖y t - xstar‖ = δ := hy₀ ▸ norm_radialPoint_sub hδ.le hd₀
  -- the system is nonexpansive on `C`
  have hs : s.IsInfinitesimallyContractingOn (fun _ => ()) C 0 :=
    isInfinitesimallyContractingOn_of_oneSidedLipschitz_le hF (by simpa using hosL)
  -- the radial comparison on `[t, u + t]`
  have hsub : Icc t (u + t) ⊆ Ici 0 := fun τ hτ => ht.trans hτ.1
  calc ‖x (u + t) - xstar‖ ≤ ‖x t - xstar‖ - δ + ‖y (u + t) - xstar‖ :=
        hs.radial_comparison (hx.mono hsub) (hy.mono Icc_subset_Ici_self) (hxC.mono_left hsub)
          (hyC.mono_left Icc_subset_Ici_self) (le_add_of_nonneg_left hu) hd.le hy₀
    _ ≤ ‖x t - xstar‖ - δ + κ * Real.exp (-c * u) * δ := by
        gcongr
        exact (hlocal hy (hyC self_mem_Ici) hyδ.le).trans_eq (by rw [hyδ])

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
  -- the system is nonexpansive on `C`
  have hs : s.IsInfinitesimallyContractingOn (fun _ => ()) C 0 :=
    isInfinitesimallyContractingOn_of_oneSidedLipschitz_le hF (by simpa using hosL)
  -- every trajectory starting in `W_R = C ∩ B̄(x⋆, R)`, `R < c`, at any time, converges to `x⋆`
  obtain ⟨c, hc, -, hconv⟩ := hlas.2 0 le_rfl
  obtain ⟨R, hR, hRc⟩ : ∃ R, 0 < R ∧ R < c := ⟨c / 2, half_pos hc, half_lt_self hc⟩
  have hattr (t₁ : ℝ) (z : ℝ → E) (hz : s.IsTrajectoryOn (fun _ => ()) z (Ici t₁))
      (hzC : z t₁ ∈ C) (hzR : ‖z t₁ - xstar‖ ≤ R) : Tendsto z atTop (𝓝 xstar) :=
    -- the time shift `t ↦ z(t + t₁)` is a trajectory on `[0, ∞)` from `z(t₁)`
    (tendsto_add_atTop_iff t₁).1 (hconv _ (hz.comp_add_of_mapsTo (F_eq_of_timeInvariant hF) t₁
      fun t ht => by simpa using ht) (by simpa using hzC) (by simpa using hzR.trans_lt hRc))
  refine ⟨stableOn_of_oneSidedLipschitz_nonpos hF hosL hC_inv hxstar hFxstar,
    fun t₀ _ => ⟨hcomplete.of_zero hF t₀, fun x hx hx₀ => ?_⟩⟩
  have hxC := hx.mapsTo_of_isForwardInvariant hC_inv hx₀
  -- the error `d(t) = ‖x(t) - x⋆‖` reaches `R`
  obtain ⟨t₁, ht₁, hxt₁⟩ : ∃ t₁ ∈ Ici t₀, ‖x t₁ - xstar‖ ≤ R := by
    by_contra! hfar
    -- `d̄`, the infimum of `d` on `[t₀, ∞)`, and a time `t` with `d(t) < d̄ + R / 2`
    have hbdd : BddBelow ((fun t => ‖x t - xstar‖) '' Ici t₀) :=
      ⟨0, by rintro _ ⟨t, -, rfl⟩; exact norm_nonneg _⟩
    obtain ⟨_, ⟨t, ht, rfl⟩, hdt⟩ := exists_lt_of_csInf_lt (nonempty_Ici.image _)
      (lt_add_of_pos_right (sInf ((fun t => ‖x t - xstar‖) '' Ici t₀)) (half_pos hR))
    have hd : 0 < ‖x t - xstar‖ := hR.trans (hfar t ht)
    -- the radial point `x̃` lies in `W_R`
    set p := xstar + (R / ‖x t - xstar‖) • (x t - xstar)
    have hpC : p ∈ C :=
      hC_conv.add_smul_sub_mem hxstar (hxC ht) ⟨by positivity, (div_le_one hd).2 (hfar t ht).le⟩
    -- the trajectory `y` on `[t, ∞)` from `x̃` stays in `C` and converges to `x⋆`
    obtain ⟨y, hy, hy₀⟩ := (hcomplete.of_zero hF t).exists_isTrajectoryOn hpC
    have hyC := hy.mapsTo_of_isForwardInvariant hC_inv (hy₀ ▸ hpC)
    have hylim := hattr t y hy (hyC self_mem_Ici) (by
      rw [hy₀]; exact (norm_radialPoint_sub hR.le hd).le)
    -- a time `u ≥ t` with `‖y(u) - x⋆‖ < R / 2`
    obtain ⟨u, hyu, htu⟩ :=
      ((hylim.eventually (Metric.ball_mem_nhds xstar (half_pos hR))).and
        (eventually_ge_atTop t)).exists
    rw [dist_eq_norm] at hyu
    -- the radial comparison on `[t, u]`: `d̄ ≤ d(u) ≤ d(t) - R + ‖y(u) - x⋆‖ < d̄`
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
    (tendsto_add_atTop_iff t₀).1 ((hgas.2 0 le_rfl).2 _ (hx.comp_add_of_mapsTo
      (F_eq_of_timeInvariant hF) t₀ fun t ht => by simpa using ht) (by simpa using hx₀))
  -- `x` stays in `C`, where `F` is continuous at `x⋆`
  have hxC : ∀ᶠ t in atTop, x t ∈ C :=
    (eventually_ge_atTop t₀).mono fun _ ht => hx.mapsTo_of_isForwardInvariant hC_inv hx₀ ht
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

/-- **The local exponential estimate makes `x⋆` an equilibrium**: for the time-invariant system
`ẋ = F(x)` with solutions from `C` forward complete and `x⋆ ∈ C`, if every trajectory `y` on
`[0, ∞)` starting in `C` within `δ ≥ 0` of `x⋆` satisfies `‖y(t) - x⋆‖ ≤ κ e^{-ct} ‖y(0) - x⋆‖`,
then `F(x⋆) = 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.7 (iii). -/
@[blueprint "ctds:thm:convergence:iii:equilibrium"
  (title := "The local exponential estimate makes the point an equilibrium")
  (statement := /-- Consider the time-invariant system $\dot x = F(x)$ with solutions from $C$
    forward complete from time $0$ (\cref{def:continuousSystem-isForwardCompleteOn}), and let
    $x^\star \in C$ and $\delta \ge 0$.  If every trajectory $y$ on $[0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}) with $y(0) \in C$ and
    $\|y(0) - x^\star\| \le \delta$ satisfies
    $\|y(t) - x^\star\| \le \kappa e^{-ct} \|y(0) - x^\star\|$ for $t \ge 0$, then
    $F(x^\star) = \mathbf{0}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.7~(iii). -/)
  (proof := /-- By forward completeness there is a trajectory $y$ on $[0, \infty)$ with
    $y(0) = x^\star$.  The estimate gives $\|y(t) - x^\star\| \le \kappa e^{-ct} \cdot 0 = 0$, so
    $y \equiv x^\star$.  The integral equation of the trajectory then reads
    $x^\star = x^\star + \int_0^t F(x^\star) \, ds = x^\star + t F(x^\star)$ for $t \ge 0$; at
    $t = 1$, $F(x^\star) = \mathbf{0}$. -/)]
theorem apply_eq_zero_of_norm_sub_le_mul_exp_mul {c δ κ : ℝ}
    (hF : ∀ t x, s.F t x () = F x)
    (hcomplete : s.IsForwardCompleteOn (fun _ => ()) 0 C)
    (hxstar : xstar ∈ C)
    (hδ : 0 ≤ δ)
    (hloc : ∀ y : ℝ → E, s.IsTrajectoryOn (fun _ => ()) y (Ici 0) → y 0 ∈ C →
      ‖y 0 - xstar‖ ≤ δ →
      ∀ t ∈ Ici (0 : ℝ), ‖y t - xstar‖ ≤ κ * Real.exp (-c * t) * ‖y 0 - xstar‖) :
    F xstar = 0 := by
  -- the trajectory `y` on `[0, ∞)` from `x⋆`; the estimate pins it at `x⋆`
  obtain ⟨y, hy, hy₀⟩ := hcomplete.exists_isTrajectoryOn hxstar
  have hyc (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : y t = xstar := by
    have h := hloc y hy (hy₀ ▸ hxstar) (by rw [hy₀, sub_self, norm_zero]; exact hδ) t ht
    rw [hy₀, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h)
  -- the integral equation on `[0, 1]`: `0 = ∫₀¹ F(x⋆) = F(x⋆)`
  have h := (hy 0 1 zero_le_one Icc_subset_Ici_self).2
  rw [hyc 1 zero_le_one, hy₀, sub_self, intervalIntegral.integral_congr (g := fun _ => F xstar)
    fun τ hτ => by
      rw [vectorField_eq_of_timeInvariant hF, hyc τ (by simpa using hτ.1)]] at h
  simpa using h.symm

/-- **Local-to-global linear–exponential convergence**: for the time-invariant system
`ẋ = F(x)`, with `osL(F) ≤ 0` on a convex forward invariant set `C`, solutions from `C` forward
complete and `x⋆ ∈ C`, assume the local exponential estimate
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
    $x^\star \in C$.  Assume there are a local exponential rate $c > 0$, a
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
    in particular $d(t + t_\vartheta) \le d(t) - (1 - \vartheta) \delta$.  Moreover, for
    $d(t) > \delta$ and $0 \le u \le t_\vartheta$, the chord inequality
    \[ d(t + u) \le d(t) - c \delta_\vartheta (u - t_\kappa) \]
    holds.  For $u \le t_\kappa$ it follows from monotonicity.  For $u \ge t_\kappa$, write
    $\kappa e^{-cu} = e^{-w}$ with $w = c(u - t_\kappa) \in [0, \log(1/\vartheta)]$; the
    convexity of $w \mapsto e^{-w}$ gives $1 - e^{-w} \ge \frac{1 - \vartheta}{\log(1/\vartheta)} w
    \ge \frac{1 - \vartheta}{\log(\kappa/\vartheta)} w$, that is,
    $\delta (1 - \kappa e^{-cu}) \ge c \delta_\vartheta (u - t_\kappa)$.

    \emph{Step 2: the delayed affine envelope.}  Let
    $r(t) = \operatorname{led}((t - t_\kappa)_{+}; d_0, \delta_\vartheta, c)$ be the right-hand
    side.  The line $\ell(s) = d_0 - c \delta_\vartheta s$ has
    $\dot \ell = -c \delta_\vartheta \le -c \operatorname{sat}_{\delta_\vartheta}(\ell)$, so
    $\ell(s) \le \operatorname{led}(s; d_0, \delta_\vartheta, c)$ for $s \ge 0$
    (\cref{ctds:ex:linear-exponential-decay:i:comparison}).  Hence $d(t) \le r(t)$ whenever
    $d(t) \le d_0 - c \delta_\vartheta (t - t_\kappa)$: for $t \le t_\kappa$, $r(t) = d_0 \ge d(t)$
    by monotonicity.

    \emph{Step 3: the exponential tail.}  Let $\sigma \ge 0$ with $d(\sigma) \le \delta$ and
    $d(\sigma) \le d_0 - c \delta_\vartheta \sigma$; we show $d \le r$ on $[\sigma, \infty)$.  On
    $[\sigma, \sigma + t_\kappa]$, monotonicity gives
    $d(t) \le d(\sigma) \le d_0 - c \delta_\vartheta (t - t_\kappa)$.  For
    $t \ge \sigma + t_\kappa$, Step 1 from time $\sigma$ gives
    $d(t) \le \kappa e^{-c(t - \sigma)} d(\sigma) = z(t - t_\kappa)$, with
    $z(s) = d(\sigma) e^{-c(s - \sigma)}$.  Now
    $\dot z = -c z \le -c \operatorname{sat}_{\delta_\vartheta}(z)$
    (\cref{ctds:ex:linear-exponential-decay:i:saturation-nonneg}), while
    $\operatorname{led}(\cdot; d_0, \delta_\vartheta, c)$ solves
    $\dot r = -c \operatorname{sat}_{\delta_\vartheta}(r)$
    (\cref{ctds:ex:linear-exponential-decay:i:solution}), and $z(\sigma) = d(\sigma) \le
    \ell(\sigma) \le \operatorname{led}(\sigma; d_0, \delta_\vartheta, c)$.
    The nonlinear comparison lemma (\cref{ctds:ex:comparison-lemma:ii:half-line}) from time
    $\sigma$ gives $z(s) \le \operatorname{led}(s; d_0, \delta_\vartheta, c)$ for $s \ge \sigma$;
    at $s = t - t_\kappa$ this is $d(t) \le r(t)$.

    \emph{Step 4: rounds.}  By induction on $J \in \mathbb{N}$: if $\sigma \ge 0$,
    $d(\sigma) \le d_0 - c \delta_\vartheta \sigma$ and
    $d(\sigma) \le \delta + J (1 - \vartheta) \delta$, then $d \le r$ on $[\sigma, \infty)$.  If
    $d(\sigma) \le \delta$ (in particular if $J = 0$), this is Step 3.  Otherwise, on
    $[\sigma, \sigma + t_\vartheta]$ the chord inequality gives
    $d(t) \le d(\sigma) - c \delta_\vartheta (t - \sigma - t_\kappa)
    \le d_0 - c \delta_\vartheta (t - t_\kappa)$, and Step 2 gives $d(t) \le r(t)$; and
    $d(\sigma + t_\vartheta) \le d(\sigma) - (1 - \vartheta) \delta
    = d(\sigma) - c \delta_\vartheta t_\vartheta$ satisfies both assumptions at
    $\sigma + t_\vartheta$ with $J - 1$, so the induction hypothesis covers
    $[\sigma + t_\vartheta, \infty)$.  The claim at $\sigma = 0$, with the number of rounds
    $J = \lceil (d_0 - \delta)/((1 - \vartheta) \delta) \rceil$, is the bound. -/)]
theorem IsTrajectoryOn.norm_sub_le_linearExponentialDecay_of_norm_sub_le_mul_exp_mul
    {x : ℝ → E} {c δ κ ϑ : ℝ}
    (hF : ∀ t x, s.F t x () = F x)
    (hosL : osL F on C ≤ 0)
    (hC_conv : Convex ℝ C)
    (hC_inv : s.IsForwardInvariant (fun _ => ()) C)
    (hcomplete : s.IsForwardCompleteOn (fun _ => ()) 0 C)
    (hxstar : xstar ∈ C)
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
  have hFxstar := apply_eq_zero_of_norm_sub_le_mul_exp_mul hF hcomplete hxstar hδ.le hloc
  obtain ⟨hϑ₀, hϑ₁⟩ := hϑ
  -- the constants: `t_κ < t_ϑ`, `δ_ϑ > 0`, `c δ_ϑ t_ϑ = (1 - ϑ) δ` and `κ e^{-c t_ϑ} = ϑ`
  set d₀ := ‖x 0 - xstar‖
  set h := δ * (1 - ϑ) / Real.log (κ / ϑ)
  set tκ := Real.log κ / c
  set tϑ := Real.log (κ / ϑ) / c
  have hκ₀ : 0 < κ := zero_lt_one.trans_le hκ
  have hlog : Real.log κ < Real.log (κ / ϑ) :=
    Real.log_lt_log hκ₀ ((lt_div_iff₀ hϑ₀).2 (mul_lt_of_lt_one_right hκ₀ hϑ₁))
  have htκ : 0 ≤ tκ := div_nonneg (Real.log_nonneg hκ) hc.le
  have htκϑ : tκ < tϑ := div_lt_div_of_pos_right hlog hc
  have hh : 0 < h := div_pos (mul_pos hδ (sub_pos.2 hϑ₁)) ((Real.log_nonneg hκ).trans_lt hlog)
  -- `c δ_ϑ t_ϑ = (1 - ϑ) δ`
  have hchT : c * h * tϑ = (1 - ϑ) * δ := by
    simp only [h, tϑ]
    field_simp [((Real.log_nonneg hκ).trans_lt hlog).ne']
  -- `κ e^{-cu} = e^{-c(u - t_κ)}`, and `e^{-c(t_ϑ - t_κ)} = ϑ`
  have hexp (u : ℝ) : κ * Real.exp (-c * u) = Real.exp (-c * (u - tκ)) := by
    rw [show -c * (u - tκ) = Real.log κ + -c * u by simp only [tκ]; field_simp; ring,
      Real.exp_add, Real.exp_log hκ₀]
  have hexpϑ : Real.exp (-c * (tϑ - tκ)) = ϑ := by
    rw [← hexp, show -c * tϑ = -Real.log (κ / ϑ) by simp only [tϑ]; field_simp, Real.exp_neg,
      Real.exp_log (by positivity)]
    field_simp
  -- the trajectory stays in `C` and the error `d` is nonincreasing
  have hxC := hx.mapsTo_of_isForwardInvariant hC_inv hx₀
  have hanti : AntitoneOn (fun t => ‖x t - xstar‖) (Ici 0) := fun a ha b hb hab =>
    IsTrajectoryOn.antitoneOn_norm_sub_of_oneSidedLipschitz_nonpos hF hosL hxstar hFxstar
      (hx.mono fun τ hτ => mem_Ici.2 ((mem_Ici.1 ha).trans hτ.1))
      (hxC.mono_left fun τ hτ => mem_Ici.2 ((mem_Ici.1 ha).trans hτ.1))
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  -- Step 1: one round from a time `σ` with `d(σ) > δ`, the radial comparison
  have hfar {σ u : ℝ} (hσ : 0 ≤ σ) (hu : 0 ≤ u) (hσδ : δ < ‖x σ - xstar‖) :
      ‖x (σ + u) - xstar‖ ≤ ‖x σ - xstar‖ - δ + Real.exp (-c * (u - tκ)) * δ := by
    have := IsTrajectoryOn.norm_sub_add_le_of_norm_sub_le_mul_exp_mul hF hosL hC_conv hC_inv
      hcomplete hxstar hδ hloc hx hx₀ hσ hu
    rwa [min_eq_right hσδ.le, hexp] at this
  -- a full round: `d(σ + t_ϑ) ≤ d(σ) - (1 - ϑ) δ`
  have hdec {σ : ℝ} (hσ : 0 ≤ σ) (hσδ : δ < ‖x σ - xstar‖) :
      ‖x (σ + tϑ) - xstar‖ ≤ ‖x σ - xstar‖ - (1 - ϑ) * δ := by
    have := hfar hσ (htκ.trans htκϑ.le) hσδ
    rw [hexpϑ] at this
    linarith
  -- within a round: the chord inequality `c δ_ϑ (u - t_κ) ≤ δ (1 - e^{-c(u - t_κ)})`
  have hwithin {σ u : ℝ} (hσ : 0 ≤ σ) (hu : u ∈ Icc 0 tϑ) (hσδ : δ < ‖x σ - xstar‖) :
      ‖x (σ + u) - xstar‖ ≤ ‖x σ - xstar‖ - c * h * (u - tκ) := by
    rcases le_total u tκ with huκ | huκ
    · have : c * h * (u - tκ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 huκ)
      linarith [hanti hσ (mem_Ici.2 (add_nonneg hσ hu.1)) (le_add_of_nonneg_right hu.1)]
    -- convexity of `exp` between `0` and `-c (t_ϑ - t_κ)`, at `θ = (u - t_κ)/(t_ϑ - t_κ)`
    set θ := (u - tκ) / (tϑ - tκ)
    have hθ₀ : 0 ≤ θ := div_nonneg (sub_nonneg.2 huκ) (sub_pos.2 htκϑ).le
    have hθ₁ : θ ≤ 1 := (div_le_one (sub_pos.2 htκϑ)).2 (by linarith [hu.2])
    have hconv : Real.exp (-c * (u - tκ)) ≤ 1 - θ + θ * ϑ := by
      have := convexOn_exp.2 (mem_univ 0) (mem_univ (-c * (tϑ - tκ))) (sub_nonneg.2 hθ₁) hθ₀
        (sub_add_cancel 1 θ)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, hexpϑ] at this
      calc Real.exp (-c * (u - tκ)) = Real.exp (θ * (-c * (tϑ - tκ))) := by
            simp only [θ]
            field_simp [(sub_pos.2 htκϑ).ne']
        _ ≤ 1 - θ + θ * ϑ := this
    have hθu : c * h * (u - tκ) = θ * (c * h * (tϑ - tκ)) := by
      simp only [θ]
      field_simp [(sub_pos.2 htκϑ).ne']
    have hθT : θ * (c * h * (tϑ - tκ)) ≤ θ * ((1 - ϑ) * δ) := by
      rw [← hchT]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith) (mul_pos hc hh).le) hθ₀
    linarith [hfar hσ hu.1 hσδ, mul_le_mul_of_nonneg_right hconv hδ.le]
  -- Step 2: the delayed affine envelope.  The profile `led` lies above the line `d₀ - c δ_ϑ s`
  have hd₀ : 0 ≤ d₀ := norm_nonneg _
  have hled {τ : ℝ} (hτ : 0 ≤ τ) : d₀ - c * h * τ ≤ linearExponentialDecay τ d₀ h c := by
    refine le_linearExponentialDecay_of_diniDerivRight_le hd₀ hh hc
      (by fun_prop : Continuous fun s => d₀ - c * h * s).continuousOn (by simp)
      (fun s _ => ?_) τ hτ
    have hd : HasDerivAt (fun s => d₀ - c * h * s) (-c * h) s := by
      simpa using ((hasDerivAt_id' s).const_mul (c * h)).const_sub d₀
    have hsat : symmetricSaturation h (d₀ - c * h * s) ≤ h := by
      change (min (h : EReal) (max ((-h : ℝ) : EReal) ((d₀ - c * h * s : ℝ) : EReal))).toReal ≤ h
      rw [← EReal.coe_strictMono.monotone.map_max, ← EReal.coe_strictMono.monotone.map_min,
        EReal.toReal_coe]
      exact min_le_left _ _
    rw [hd.diniDeriv_eq.1]
    exact EReal.coe_le_coe_iff.2 (mul_le_mul_of_nonpos_left hsat (by linarith))
  -- so, below the delayed affine envelope, `d` is below the profile `r = led((· - t_κ)₊)`
  have haff {t : ℝ} (ht : 0 ≤ t) (hdt : ‖x t - xstar‖ ≤ d₀ - c * h * (t - tκ)) :
      ‖x t - xstar‖ ≤ linearExponentialDecay (max (t - tκ) 0) d₀ h c := by
    rcases le_total t tκ with htκt | htκt
    · rw [max_eq_right (sub_nonpos.2 htκt), linearExponentialDecay_zero]
      exact hanti self_mem_Ici (mem_Ici.2 ht) ht
    · rw [max_eq_left (sub_nonneg.2 htκt)]
      exact hdt.trans (hled (sub_nonneg.2 htκt))
  -- Step 3: the exponential tail from a time `σ` with `d(σ) ≤ δ`
  have htail {σ : ℝ} (hσ : 0 ≤ σ) (hσδ : ‖x σ - xstar‖ ≤ δ)
      (hσa : ‖x σ - xstar‖ ≤ d₀ - c * h * σ) (t : ℝ) (ht : σ ≤ t) :
      ‖x t - xstar‖ ≤ linearExponentialDecay (max (t - tκ) 0) d₀ h c := by
    rcases le_total t (σ + tκ) with htσ | htσ
    · refine haff (hσ.trans ht) ?_
      calc ‖x t - xstar‖ ≤ ‖x σ - xstar‖ := hanti (mem_Ici.2 hσ) (mem_Ici.2 (hσ.trans ht)) ht
        _ ≤ d₀ - c * h * σ := hσa
        _ ≤ d₀ - c * h * (t - tκ) :=
            sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) (mul_pos hc hh).le) d₀
    -- the local estimate from time `σ`, against the nonlinear comparison from `σ`
    have hlocal := IsTrajectoryOn.norm_sub_add_le_of_norm_sub_le_mul_exp_mul hF hosL hC_conv
      hC_inv hcomplete hxstar hδ hloc hx hx₀ hσ (sub_nonneg.2 ht)
    rw [min_eq_left hσδ, sub_self, zero_add, add_sub_cancel, hexp] at hlocal
    have hf : LipschitzWith (‖-c‖₊ * 1) fun r => -c * symmetricSaturation h r :=
      (lipschitzWith_smul (-c)).comp (lipschitzWith_symmetricSaturation h)
    have hr : IsIntegralCurveOn (fun t => linearExponentialDecay t d₀ h c)
        (fun _ r => -c * symmetricSaturation h r) (Ici 0) :=
      (ContinuousSystem.isTrajectoryOn_iff_isIntegralCurveOn_of_continuous
        (by exact hf.continuous.comp continuous_snd) ordConnected_Ici).1
        (isTrajectoryOn_linearExponentialDecay hd₀ hh hc)
    have hcomp := nonlinear_comparison_Ici (J := univ) (t₀ := σ)
      (x := fun s => ‖x σ - xstar‖ * Real.exp (-c * (s - σ)))
      (locallyLipschitzOn_univ.2 hf.locallyLipschitz) (by fun_prop) (mapsTo_univ _ _)
      (hr.mono (Ici_subset_Ici.2 hσ)) (mapsTo_univ _ _)
      (by simpa using hσa.trans (hled hσ)) (fun s _ => ?_) (t - tκ) (mem_Ici.2 (by linarith))
    · rw [max_eq_left (by linarith)]
      calc ‖x t - xstar‖ ≤ Real.exp (-c * (t - σ - tκ)) * ‖x σ - xstar‖ := hlocal
        _ = ‖x σ - xstar‖ * Real.exp (-c * (t - tκ - σ)) := by ring_nf
        _ ≤ linearExponentialDecay (t - tκ) d₀ h c := hcomp
    · have hd : HasDerivAt (fun s => ‖x σ - xstar‖ * Real.exp (-c * (s - σ)))
          (-c * (‖x σ - xstar‖ * Real.exp (-c * (s - σ)))) s :=
        ((((hasDerivAt_id' s).sub_const σ).const_mul (-c)).exp.const_mul _).congr_deriv
          (by ring)
      rw [hd.diniDeriv_eq.1,
        symmetricSaturation_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
      exact EReal.coe_le_coe_iff.2 (mul_le_mul_of_nonpos_left (min_le_left _ _) (by linarith))
  -- Step 4: induction on the number of rounds `J`, with `d(σ) ≤ δ + J (1 - ϑ) δ`
  have hrounds (J : ℕ) : ∀ σ, 0 ≤ σ → ‖x σ - xstar‖ ≤ d₀ - c * h * σ →
      ‖x σ - xstar‖ ≤ δ + J * ((1 - ϑ) * δ) → ∀ t, σ ≤ t →
      ‖x t - xstar‖ ≤ linearExponentialDecay (max (t - tκ) 0) d₀ h c := by
    induction J with
    | zero => exact fun σ hσ hσa hσJ => htail hσ (by simpa using hσJ) hσa
    | succ J ih =>
      intro σ hσ hσa hσJ t ht
      rcases le_or_gt ‖x σ - xstar‖ δ with hσδ | hσδ
      · exact htail hσ hσδ hσa t ht
      rcases le_total t (σ + tϑ) with htσ | htσ
      · -- within the round from `σ`: the delayed affine envelope
        refine haff (hσ.trans ht) ?_
        have := hwithin hσ ⟨sub_nonneg.2 ht, by linarith⟩ hσδ
        rw [add_sub_cancel] at this
        linarith
      · -- the next round, from `σ + t_ϑ`
        have := hdec hσ hσδ
        refine ih (σ + tϑ) (by linarith) (by linarith) ?_ t htσ
        push_cast at hσJ
        linarith
  intro t ht
  obtain ⟨J, hJ⟩ := exists_nat_ge ((d₀ - δ) / ((1 - ϑ) * δ))
  rw [div_le_iff₀ (mul_pos (sub_pos.2 hϑ₁) hδ)] at hJ
  exact hrounds J 0 le_rfl (by simp [d₀]) (by simp only [d₀] at hJ ⊢; linarith) t ht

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
  (proof := /-- $F(x^\star) = \mathbf{0}$ (\cref{ctds:thm:convergence:iii:equilibrium}).
    \emph{Stability} relative to $C$ is \cref{ctds:thm:monotonicity:iii:stable}.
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
    (hc : 0 < c)
    (hδ : 0 < δ)
    (hκ : 1 ≤ κ)
    (hloc : ∀ y : ℝ → E, s.IsTrajectoryOn (fun _ => ()) y (Ici 0) → y 0 ∈ C →
      ‖y 0 - xstar‖ ≤ δ →
      ∀ t ∈ Ici (0 : ℝ), ‖y t - xstar‖ ≤ κ * Real.exp (-c * t) * ‖y 0 - xstar‖) :
    s.GloballyAsymptoticallyStableOn C xstar := by
  have hFxstar := apply_eq_zero_of_norm_sub_le_mul_exp_mul hF hcomplete hxstar hδ.le hloc
  refine ⟨stableOn_of_oneSidedLipschitz_nonpos hF hosL hC_inv hxstar hFxstar,
    fun t₀ _ => ⟨hcomplete.of_zero hF t₀, fun x hx hx₀ => ?_⟩⟩
  -- the shift of `x` by `t₀` is a trajectory on `[0, ∞)` that starts in `C`
  refine (tendsto_add_atTop_iff t₀).1 ?_
  have hx' : s.IsTrajectoryOn (fun _ => ()) (fun t => x (t + t₀)) (Ici 0) :=
    hx.comp_add_of_mapsTo (F_eq_of_timeInvariant hF) t₀ fun t ht => by simpa using ht
  -- the threshold `δ_{1/2} > 0`
  have hh : 0 < δ * (1 - 1 / 2) / Real.log (κ / (1 / 2)) :=
    div_pos (by positivity) (Real.log_pos (by linarith [show κ / (1 / 2) = 2 * κ by ring]))
  -- the linear–exponential bound with `ϑ = 1/2`
  have hbound := IsTrajectoryOn.norm_sub_le_linearExponentialDecay_of_norm_sub_le_mul_exp_mul
    hF hosL hC_conv hC_inv hcomplete hxstar hc hδ hκ hloc (ϑ := 1 / 2)
    ⟨by norm_num, by norm_num⟩ hx' (by simpa using hx₀)
  -- the bound tends to `0`: it lies below the exponential upper envelope `γ d₀ e^{-c (t - t_κ)₊}`
  have htail : Tendsto (fun t => Real.exp (-c * max (t - Real.log κ / c) 0)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t => t - Real.log κ / c) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(Real.log κ / c))
        tendsto_id
    simpa using (tendsto_atTop_mono (fun t => le_max_left _ 0) hlin).const_mul_atTop hc
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ((eventually_ge_atTop 0).mono fun t ht => (hbound t ht).trans
      (linearExponentialDecay_le_exponentialEnvelopeFactor_mul hh hc (le_max_right _ _)))
    ?_
  simpa using htail.const_mul _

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

/-! #### In a norm `N` -/

section VectorNorm

variable [FiniteDimensional ℝ E] {N : VectorNorm ℝ E}

/-- **Local-to-global linear–exponential convergence in a norm `N`**: for the time-invariant
system `ẋ = F(x)` on a finite-dimensional space, with `osL_N(F) ≤ 0` on a convex forward
invariant set `C`, forward complete from `C`, and `x⋆ ∈ C`, assume every trajectory `y` on
`[0, ∞)` starting in `C` with `N(y(0) - x⋆) ≤ δ` satisfies
`N(y(t) - x⋆) ≤ κ e^{-ct} N(y(0) - x⋆)`, with `c > 0`, `δ > 0`, `κ ≥ 1`.  For every
`ϑ ∈ (0, 1)`, every trajectory `x` on `[0, ∞)` starting in `C` satisfies
`N(x(t) - x⋆) ≤ led((t - t_κ)₊; N(x(0) - x⋆), δ_ϑ, c)`, with `t_κ = log κ / c` and
`δ_ϑ = δ (1 - ϑ) / log(κ/ϑ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.7 (iii),
equation (6.14). -/
@[blueprint "ctds:thm:convergence:iii:vectorNorm"
  (title := "Local-to-global linear--exponential convergence in a norm")
  (statement := /-- Let $E$ be a finite-dimensional real normed space and $N$ a norm on $E$
    (\cref{def:vectorNorm}).  Consider the time-invariant system $\dot x = F(x)$, with
    $\operatorname{osL}_N(F) \le 0$ on $C$ (\cref{def:vectorNorm-oneSidedLipschitz}), where $C$
    is convex and forward invariant (\cref{def:continuousSystem-isForwardInvariant}) and
    solutions from $C$ are forward complete from time $0$
    (\cref{def:continuousSystem-isForwardCompleteOn}).  Let $x^\star \in C$, $c > 0$,
    $\delta > 0$ and $\kappa \ge 1$, and assume every trajectory $y$ on $[0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}) with $y(0) \in C$ and
    $N(y(0) - x^\star) \le \delta$ satisfies
    \[ N\bigl(y(t) - x^\star\bigr) \le \kappa e^{-ct} N\bigl(y(0) - x^\star\bigr),
      \qquad t \ge 0. \]
    Then for every $\vartheta \in (0, 1)$ every trajectory $x$ on $[0, \infty)$ with
    $x(0) \in C$ satisfies
    \[ N\bigl(x(t) - x^\star\bigr) \le \operatorname{led}\bigl((t - t_\kappa)_{+};
      N(x(0) - x^\star), \delta_\vartheta, c\bigr), \qquad t \ge 0, \]
    with $t_\kappa = \log \kappa / c$ and
    $\delta_\vartheta = \delta (1 - \vartheta)/\log(\kappa/\vartheta)$
    (\cref{ctds:def:linear-exponential-decay}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.7~(iii), equation~(6.14). -/)
  (proof := /-- Let $V$ be $E$ with the norm $N$ (\cref{def:withVectorNorm}) and
    $e : E \to V$ the identity, a continuous linear equivalence in finite dimension.  Let
    $s'$ be the time-invariant system on $V$ with field $F' = e \circ F \circ e^{-1}$
    (\cref{def:continuousSystem-timeInvariant}).  Trajectories correspond under $e$ in both
    directions (\cref{lem:continuousSystem-isTrajectoryOn-semiconj}, with $e$ and with
    $e^{-1}$), so $e(C)$ is forward invariant for $s'$, solutions of $s'$ from $e(C)$ are
    forward complete, and the local estimate holds for $s'$ in the norm of $V$, which is $N$.
    The set $e(C)$ is convex, and $\operatorname{osL}(F') \le 0$ on $e(C)$ is the hypothesis
    $\operatorname{osL}_N(F) \le 0$ on $C$ (\cref{def:vectorNorm-oneSidedLipschitz}).
    \Cref{ctds:thm:convergence:iii} for $s'$, $e(C)$, $e(x^\star)$ and the trajectory
    $e \circ x$ gives the bound, since $\|e(x(t)) - e(x^\star)\| = N(x(t) - x^\star)$. -/)]
theorem IsTrajectoryOn.vectorNorm_sub_le_linearExponentialDecay_of_vectorNorm_sub_le_mul_exp_mul
    {x : ℝ → E} {c δ κ ϑ : ℝ}
    (hF : ∀ t x, s.F t x () = F x)
    (hosL : N.oneSidedLipschitz C F ≤ 0)
    (hC_conv : Convex ℝ C)
    (hC_inv : s.IsForwardInvariant (fun _ => ()) C)
    (hcomplete : s.IsForwardCompleteOn (fun _ => ()) 0 C)
    (hxstar : xstar ∈ C)
    (hc : 0 < c)
    (hδ : 0 < δ)
    (hκ : 1 ≤ κ)
    (hloc : ∀ y : ℝ → E, s.IsTrajectoryOn (fun _ => ()) y (Ici 0) → y 0 ∈ C →
      N (y 0 - xstar) ≤ δ →
      ∀ t ∈ Ici (0 : ℝ), N (y t - xstar) ≤ κ * Real.exp (-c * t) * N (y 0 - xstar))
    (hϑ : ϑ ∈ Ioo 0 1)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hx₀ : x 0 ∈ C) :
    ∀ t ∈ Ici (0 : ℝ), N (x t - xstar) ≤ linearExponentialDecay (max (t - Real.log κ / c) 0)
      (N (x 0 - xstar)) (δ * (1 - ϑ) / Real.log (κ / ϑ)) c := by
  -- `s` read on `E` carrying `N`: the field `z ↦ F(z)` there, with the same trajectories
  let s' : ContinuousSystem (WithVectorNorm N) Unit Unit :=
    timeInvariant (fun z _ => WithVectorNorm.of N (F z.vec)) fun _ _ => ()
  have hF' : ∀ t z v, (s'.F t z v).vec = s.F t z.vec v := fun t z _ => (hF t z.vec).symm
  have hmem (z : WithVectorNorm N) : z ∈ WithVectorNorm.of N '' C ↔ z.vec ∈ C :=
    ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun h => ⟨z.vec, h, rfl⟩⟩
  exact IsTrajectoryOn.norm_sub_le_linearExponentialDecay_of_norm_sub_le_mul_exp_mul
    (F := fun z => WithVectorNorm.of N (F z.vec)) (fun _ _ => rfl) hosL
    (hC_conv.linear_image (WithVectorNorm.equiv N).toLinearMap)
    ((isForwardInvariant_withVectorNorm_iff hF').2 hC_inv)
    ((isForwardCompleteOn_withVectorNorm_iff hF').2 hcomplete) ⟨xstar, hxstar, rfl⟩ hc hδ hκ
    (fun y hy hy₀ hyδ => hloc _ ((isTrajectoryOn_withVectorNorm_iff hF').1 hy) ((hmem _).1 hy₀) hyδ)
    hϑ ((isTrajectoryOn_withVectorNorm_iff (x := fun t => WithVectorNorm.of N (x t)) hF').2 hx)
    ⟨x 0, hx₀, rfl⟩

/-- **A local exponential estimate in a norm `N` gives global asymptotic stability**: under the
hypotheses of
`IsTrajectoryOn.vectorNorm_sub_le_linearExponentialDecay_of_vectorNorm_sub_le_mul_exp_mul`
(without `ϑ`), the equilibrium `x⋆` is globally asymptotically stable relative to `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.7 (iii). -/
@[blueprint "ctds:thm:convergence:iii:gas:vectorNorm"
  (title := "A local exponential estimate in a norm gives global asymptotic stability")
  (statement := /-- Under the hypotheses of \cref{ctds:thm:convergence:iii:vectorNorm} on the
    system, $N$, $C$, $x^\star$ and the local exponential estimate in $N$ (no comparison factor),
    $x^\star$ is globally asymptotically stable relative to $C$
    (\cref{def:continuousSystem-globallyAsymptoticallyStableOn}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.7 (iii). -/)
  (proof := /-- With $V$, $e$ and $s'$ as in the proof of
    \cref{ctds:thm:convergence:iii:vectorNorm}, \cref{ctds:thm:convergence:iii:gas} makes
    $e(x^\star)$ globally asymptotically stable for $s'$ relative to $e(C)$.  Trajectories
    correspond under $e$ in both directions
    (\cref{lem:continuousSystem-isTrajectoryOn-semiconj}), and $e$ and $e^{-1}$ are continuous
    and map $x^\star$ and $e(x^\star)$ to each other, so stability, forward completeness and
    convergence to the equilibrium transfer back to $s$, $C$ and $x^\star$. -/)]
theorem globallyAsymptoticallyStableOn_of_vectorNorm_sub_le_mul_exp_mul {c δ κ : ℝ}
    (hF : ∀ t x, s.F t x () = F x)
    (hosL : N.oneSidedLipschitz C F ≤ 0)
    (hC_conv : Convex ℝ C)
    (hC_inv : s.IsForwardInvariant (fun _ => ()) C)
    (hcomplete : s.IsForwardCompleteOn (fun _ => ()) 0 C)
    (hxstar : xstar ∈ C)
    (hc : 0 < c)
    (hδ : 0 < δ)
    (hκ : 1 ≤ κ)
    (hloc : ∀ y : ℝ → E, s.IsTrajectoryOn (fun _ => ()) y (Ici 0) → y 0 ∈ C →
      N (y 0 - xstar) ≤ δ →
      ∀ t ∈ Ici (0 : ℝ), N (y t - xstar) ≤ κ * Real.exp (-c * t) * N (y 0 - xstar)) :
    s.GloballyAsymptoticallyStableOn C xstar := by
  -- `s` read on `E` carrying `N`: the field `z ↦ F(z)` there, with the same trajectories
  let s' : ContinuousSystem (WithVectorNorm N) Unit Unit :=
    timeInvariant (fun z _ => WithVectorNorm.of N (F z.vec)) fun _ _ => ()
  have hF' : ∀ t z v, (s'.F t z v).vec = s.F t z.vec v := fun t z _ => (hF t z.vec).symm
  have hmem (z : WithVectorNorm N) : z ∈ WithVectorNorm.of N '' C ↔ z.vec ∈ C :=
    ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun h => ⟨z.vec, h, rfl⟩⟩
  -- `of N x⋆` is globally asymptotically stable for `s'` relative to `of N '' C`
  obtain ⟨hstable, hconv⟩ := globallyAsymptoticallyStableOn_of_norm_sub_le_mul_exp_mul
    (F := fun z => WithVectorNorm.of N (F z.vec)) (fun _ _ => rfl) hosL
    (hC_conv.linear_image (WithVectorNorm.equiv N).toLinearMap)
    ((isForwardInvariant_withVectorNorm_iff hF').2 hC_inv)
    ((isForwardCompleteOn_withVectorNorm_iff hF').2 hcomplete) ⟨xstar, hxstar, rfl⟩ hc hδ hκ
    (fun y hy hy₀ hyδ => hloc _ ((isTrajectoryOn_withVectorNorm_iff hF').1 hy) ((hmem _).1 hy₀) hyδ)
  -- `N` and the norm of `E` are equivalent: `‖z‖ ≤ a N(z)` and `N(z) ≤ b ‖z‖`
  set e := WithVectorNorm.continuousLinearEquiv N
  set a := ‖(e.symm : WithVectorNorm N →L[ℝ] E)‖
  set b := ‖(e : E →L[ℝ] WithVectorNorm N)‖
  have ha (z : E) : ‖z‖ ≤ a * N z :=
    calc ‖z‖ = ‖(e.symm : WithVectorNorm N →L[ℝ] E) (e z)‖ := by simp
      _ ≤ _ := (e.symm : WithVectorNorm N →L[ℝ] E).le_opNorm (e z)
  have hb (z : E) : N z ≤ b * ‖z‖ := (e : E →L[ℝ] WithVectorNorm N).le_opNorm z
  have ha₀ : 0 < a + 1 := by positivity
  have hb₀ : 0 < b + 1 := by positivity
  refine ⟨fun ε hε t₀ ht₀ => ?_, fun t₀ ht₀ =>
    ⟨(isForwardCompleteOn_withVectorNorm_iff hF').1 (hconv t₀ ht₀).1, fun x hx hx₀ => ?_⟩⟩
  · -- stability: `ε / (a + 1)` for `s'` in `N`, and `δ = δ' / (b + 1)`
    obtain ⟨δ', hδ', h⟩ := hstable (ε / (a + 1)) (by positivity) t₀ ht₀
    refine ⟨δ' / (b + 1), by positivity, fun t₁ x hx hx₀ hxδ t ht => ?_⟩
    have hN := h t₁ (fun t => WithVectorNorm.of N (x t))
      ((isTrajectoryOn_withVectorNorm_iff (x := fun t => WithVectorNorm.of N (x t)) hF').2 hx)
      ⟨x t₀, hx₀, rfl⟩ (by
        change N (x t₀ - xstar) < δ'
        calc N (x t₀ - xstar) ≤ (b + 1) * ‖x t₀ - xstar‖ :=
              (hb _).trans (by gcongr; linarith)
          _ < (b + 1) * (δ' / (b + 1)) := by gcongr
          _ = δ' := mul_div_cancel₀ _ hb₀.ne') t ht
    change N (x t - xstar) < ε / (a + 1) at hN
    calc ‖x t - xstar‖ ≤ (a + 1) * N (x t - xstar) :=
          (ha _).trans (by gcongr; linarith)
      _ < (a + 1) * (ε / (a + 1)) := by gcongr
      _ = ε := mul_div_cancel₀ _ ha₀.ne'
  · -- convergence: read `x` on `E` carrying `N`, where it converges, and come back through `e⁻¹`
    have h := (hconv t₀ ht₀).2 (fun t => WithVectorNorm.of N (x t))
      ((isTrajectoryOn_withVectorNorm_iff (x := fun t => WithVectorNorm.of N (x t)) hF').2 hx)
      ⟨x t₀, hx₀, rfl⟩
    exact (e.symm.continuous.tendsto _).comp h

end VectorNorm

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
  obtain ⟨z, hz⟩ := exists_ne (0 : E)
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hglb : 0 < κglb := pos_of_mul_pos_left (hz'.trans_le (hκglb z)) (apply_nonneg N z)
  refine (le_mul_iff_one_le_left hz').1 ?_
  calc ‖z‖ ≤ κglb * N z := hκglb z
    _ ≤ κglb * (κloc * ‖z‖) := mul_le_mul_of_nonneg_left (hκloc z) hglb.le
    _ = κglb * κloc * ‖z‖ := by ring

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
    (hcontr : s.IsContractingOn (fun _ => ()) (C ∩ closedBall xstar δ) (fun x y => N (x - y)) c)
    (hκglb : ∀ z, ‖z‖ ≤ κglb * N z)
    (hκloc : ∀ z, N z ≤ κloc * ‖z‖)
    (hy : s.IsTrajectoryOn (fun _ => ()) y (Ici 0))
    (hy₀ : y 0 ∈ C)
    (hyδ : ‖y 0 - xstar‖ ≤ δ) :
    ∀ t ∈ Ici (0 : ℝ),
      ‖y t - xstar‖ ≤ min 1 (κglb * κloc * Real.exp (-c * t)) * ‖y 0 - xstar‖ := by
  intro t (ht : 0 ≤ t)
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [Subsingleton.elim (y t) xstar, Subsingleton.elim (y 0) xstar]
  -- the trajectory stays in `C`, and its error to `x⋆` does not increase
  have hyC : MapsTo y (Icc 0 t) C := fun τ hτ =>
    hC_inv 0 t y (hy.mono Icc_subset_Ici_self) hy₀ τ hτ
  have hdec (τ : ℝ) (hτ : τ ∈ Icc 0 t) : ‖y τ - xstar‖ ≤ ‖y 0 - xstar‖ :=
    IsTrajectoryOn.antitoneOn_norm_sub_of_oneSidedLipschitz_nonpos hF hosL hxstar hFxstar
      (hy.mono Icc_subset_Ici_self) hyC ⟨le_rfl, ht⟩ hτ hτ.1
  rw [min_mul_of_nonneg _ _ (norm_nonneg _), one_mul]
  refine le_min (hdec t ⟨ht, le_rfl⟩) ?_
  rcases ht.eq_or_lt with rfl | ht'
  · simpa using le_mul_of_one_le_left (norm_nonneg _)
      (VectorNorm.one_le_mul_of_norm_le_mul hκglb hκloc)
  have hglb : 0 ≤ κglb := by
    obtain ⟨z, hz⟩ := exists_ne (0 : E)
    nlinarith [hκglb z, norm_pos_iff.2 hz, apply_nonneg N z]
  -- contraction in `N` between `y` and the constant trajectory at `x⋆`, both in
  -- `C ∩ B̄(x⋆, δ)` on `[0, t]`
  have hN : N (y t - xstar) ≤ Real.exp (-c * (t - 0)) * N (y 0 - xstar) :=
    hcontr 0 t ht' y (fun _ => xstar) (hy.mono Icc_subset_Ici_self)
      (isTrajectoryOn_const fun r => by rw [vectorField_eq_of_timeInvariant hF, hFxstar])
      (fun τ hτ => ⟨hyC hτ, by rw [mem_closedBall, dist_eq_norm]; exact (hdec τ hτ).trans hyδ⟩)
      (fun _ _ => ⟨hxstar, mem_closedBall_self ((norm_nonneg _).trans hyδ)⟩) t ⟨ht'.le, le_rfl⟩
  rw [sub_zero] at hN
  calc ‖y t - xstar‖ ≤ κglb * N (y t - xstar) := hκglb _
    _ ≤ κglb * (Real.exp (-c * t) * (κloc * ‖y 0 - xstar‖)) := by
        gcongr
        exact hN.trans (by gcongr; exact hκloc _)
    _ = κglb * κloc * Real.exp (-c * t) * ‖y 0 - xstar‖ := by ring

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
    (hcontr : s.IsContractingOn (fun _ => ()) (C ∩ closedBall xstar δ) (fun x y => N (x - y)) c)
    (hκglb : ∀ z, ‖z‖ ≤ κglb * N z)
    (hκloc : ∀ z, N z ≤ κloc * ‖z‖) :
    ∀ y : ℝ → E, s.IsTrajectoryOn (fun _ => ()) y (Ici 0) → y 0 ∈ C →
      ‖y 0 - xstar‖ ≤ δ →
      ∀ t ∈ Ici (0 : ℝ), ‖y t - xstar‖ ≤ κglb * κloc * Real.exp (-c * t) * ‖y 0 - xstar‖ :=
  fun _ hy hy₀ hyδ t ht =>
    (IsTrajectoryOn.norm_sub_le_min_one_mul_exp_mul_of_isContractingOn hF hosL hC_inv hxstar
      hFxstar hcontr hκglb hκloc hy hy₀ hyδ t ht).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))

end DistinctNorms

end ContinuousSystem

/-! ### The optimal comparison factor -/

section OptimalComparisonFactor

open Filter Topology

/-- For `κ > 1`, the argument `-1/(eκ)` of `W₋₁` lies in `(-1/e, 0)`. -/
private lemma neg_one_div_exp_mem_Ioo {κ : ℝ} (hκ : 1 < κ) :
    -1 / (Real.exp 1 * κ) ∈ Ioo (-1 / Real.exp 1) 0 := by
  have he := Real.exp_pos 1
  refine ⟨?_, div_neg_of_neg_of_pos (by norm_num) (by positivity)⟩
  rw [neg_div, neg_div, neg_lt_neg_iff]
  exact one_div_lt_one_div_of_lt he (lt_mul_of_one_lt_right he hκ)

/-- Off the branch point, the lower branch lies strictly below `-1`: `W₋₁(y) < -1` for
`-1/e < y < 0`, since `W₋₁(y) = -1` would give `y = (-1) e⁻¹ = -1/e`. -/
private lemma lambertWNegOne_lt_neg_one {y : ℝ} (hy₁ : -1 / Real.exp 1 < y) (hy₂ : y < 0) :
    Real.lambertWNegOne y < -1 := by
  refine (Real.lambertWNegOne_le_neg_one hy₁.le hy₂).lt_of_ne fun h => hy₁.ne ?_
  rw [← Real.lambertWNegOne_mul_exp_self hy₁.le hy₂, h, Real.exp_neg, ← div_eq_mul_inv]

/-- At `ϑ⋆ = ϑ⋆(κ)`, `log(κ/ϑ⋆) = (1 - ϑ⋆)/ϑ⋆`. -/
private lemma log_div_optimal_comparison_factor {κ : ℝ} (hκ : 1 < κ) :
    Real.log (κ / (-1 / Real.lambertWNegOne (-1 / (Real.exp 1 * κ)))) =
      (1 - -1 / Real.lambertWNegOne (-1 / (Real.exp 1 * κ))) /
        (-1 / Real.lambertWNegOne (-1 / (Real.exp 1 * κ))) := by
  obtain ⟨hy₁, hy₂⟩ := neg_one_div_exp_mem_Ioo hκ
  have hwe := Real.lambertWNegOne_mul_exp_self hy₁.le hy₂
  have hw := lambertWNegOne_lt_neg_one hy₁ hy₂
  set w := Real.lambertWNegOne (-1 / (Real.exp 1 * κ))
  have hκ₀ : 0 < κ := zero_lt_one.trans hκ
  have hw₀ : w ≠ 0 := by linarith
  -- `κ/ϑ⋆ = κ (-w)` and `(1 - ϑ⋆)/ϑ⋆ = -1 - w`
  rw [show κ / (-1 / w) = κ * -w by field_simp, show (1 - -1 / w) / (-1 / w) = -1 - w by
    field_simp; ring]
  -- taking logarithms of `κ (-w) = e^{-1-w}`, a rearrangement of `w eʷ = -1/(eκ)`
  have h : κ * -w = Real.exp (-1 - w) := by
    rw [Real.exp_sub, Real.exp_neg, eq_div_iff (Real.exp_pos w).ne', mul_assoc, neg_mul, hwe]
    field_simp
  rw [h, Real.log_exp]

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
  -- `w = W₋₁(-1/(eκ)) < -1`, as `-1/(eκ) ∈ (-1/e, 0)`
  obtain ⟨hy₁, hy₂⟩ := neg_one_div_exp_mem_Ioo hκ
  have hw := lambertWNegOne_lt_neg_one hy₁ hy₂
  exact ⟨div_pos_of_neg_of_neg (by norm_num) (by linarith), (div_lt_one_of_neg (by linarith)).2 hw⟩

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
  (proof := /-- Write $\vartheta^\star = \vartheta^\star(\kappa) \in (0, 1)$
    (\cref{ctds:ex:mixed-norms-linear-decay:iii:mem}) and $w = -1/\vartheta^\star$.  Taking
    logarithms of $(-w) e^{w} = 1/(e\kappa)$ (\cref{lem:real-lambertWNegOne-mul-exp-self}) gives
    $\log(\kappa/\vartheta^\star) = (1 - \vartheta^\star)/\vartheta^\star$, so
    $\delta_{\vartheta^\star} = \delta \vartheta^\star$.  Let $\vartheta \in (0, 1)$,
    $\vartheta \ne \vartheta^\star$; then $\log(\kappa/\vartheta) > 0$.  With
    $u = \vartheta/\vartheta^\star \ne 1$, $\log u < u - 1$, so
    \[ \vartheta^\star \log(\kappa/\vartheta)
      = \vartheta^\star \log(\kappa/\vartheta^\star) - \vartheta^\star \log u
      > 1 - \vartheta^\star - (\vartheta - \vartheta^\star) = 1 - \vartheta. \]
    Hence $\delta_\vartheta = \delta (1 - \vartheta)/\log(\kappa/\vartheta) < \delta
    \vartheta^\star = \delta_{\vartheta^\star}$. -/)]
theorem effective_decay_threshold_lt_optimal {δ κ ϑ : ℝ}
    (hδ : 0 < δ)
    (hκ : 1 < κ)
    (hϑ : ϑ ∈ Ioo 0 1)
    (hne : ϑ ≠ -1 / Real.lambertWNegOne (-1 / (Real.exp 1 * κ))) :
    δ * (1 - ϑ) / Real.log (κ / ϑ) <
      δ * (1 - -1 / Real.lambertWNegOne (-1 / (Real.exp 1 * κ))) /
        Real.log (κ / (-1 / Real.lambertWNegOne (-1 / (Real.exp 1 * κ)))) := by
  set ϑs := -1 / Real.lambertWNegOne (-1 / (Real.exp 1 * κ))
  obtain ⟨hϑs₀, hϑs₁⟩ : ϑs ∈ Ioo 0 1 := optimal_comparison_factor_mem_Ioo hκ
  have hlog : Real.log (κ / ϑs) = (1 - ϑs) / ϑs := log_div_optimal_comparison_factor hκ
  -- `δ_{ϑ⋆} = δ ϑ⋆`, and `δ_ϑ < δ ϑ⋆` means `1 - ϑ < ϑ⋆ log(κ/ϑ)`
  rw [hlog, div_div_eq_mul_div, mul_right_comm, mul_div_cancel_right₀ _ (sub_pos.2 hϑs₁).ne',
    div_lt_iff₀ (Real.log_pos (by rw [lt_div_iff₀ hϑ.1]; linarith [hϑ.2])), mul_assoc]
  refine mul_lt_mul_of_pos_left ?_ hδ
  -- `log u < u - 1` at `u = ϑ/ϑ⋆ ≠ 1`
  have hu : Real.log (ϑ / ϑs) < ϑ / ϑs - 1 := Real.log_lt_sub_one_of_pos (div_pos hϑ.1 hϑs₀)
    (by rwa [ne_eq, div_eq_one_iff_eq hϑs₀.ne'])
  calc 1 - ϑ = ϑs * ((1 - ϑs) / ϑs) - ϑs * (ϑ / ϑs - 1) := by field_simp; ring
    _ < ϑs * Real.log (κ / ϑs) - ϑs * Real.log (ϑ / ϑs) := by
        rw [hlog]
        exact sub_lt_sub_left (mul_lt_mul_of_pos_left hu hϑs₀) _
    _ = ϑs * Real.log (κ / ϑ) := by
        rw [← mul_sub, ← Real.log_div (div_pos (by linarith) hϑs₀).ne' (div_pos hϑ.1 hϑs₀).ne',
          div_div_div_cancel_right₀ hϑs₀.ne']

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
  -- `log(κ/ϑ⋆) = (1 - ϑ⋆)/ϑ⋆`, and `1 - ϑ⋆ > 0`
  rw [log_div_optimal_comparison_factor hκ, div_div_eq_mul_div, mul_right_comm,
    mul_div_cancel_right₀ _ (sub_pos.2 (optimal_comparison_factor_mem_Ioo hκ).2).ne']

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
  -- `-1/(eκ) → -1/e` from above, so `W₋₁(-1/(eκ)) → -1` from below
  have hy : Tendsto (fun κ => -1 / (Real.exp 1 * κ)) (𝓝[>] 1) (𝓝[>] (-1 / Real.exp 1)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun κ hκ =>
      (neg_one_div_exp_mem_Ioo hκ).1⟩
    have hc : ContinuousAt (fun κ => -1 / (Real.exp 1 * κ)) 1 :=
      continuousAt_const.div (continuousAt_const.mul continuousAt_id)
        (mul_ne_zero (Real.exp_pos 1).ne' one_ne_zero)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hW := (Real.tendsto_lambertWNegOne_nhdsGT.comp hy).mono_right nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun κ hκ =>
    (optimal_comparison_factor_mem_Ioo hκ).2⟩
  have h := (tendsto_const_nhds (x := (-1 : ℝ))).div hW (by norm_num)
  rwa [neg_div_neg_eq, div_one] at h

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
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun κ hκ =>
    div_pos (Real.log_pos hκ) hc⟩
  simpa using ((Real.continuousAt_log one_ne_zero).div_const c).tendsto.mono_left
    nhdsWithin_le_nhds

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
  -- for `κ > 1` the threshold is `δ ϑ⋆(κ)`, and `ϑ⋆(κ) → 1⁻`
  have h := tendsto_nhdsWithin_iff.1 tendsto_optimal_comparison_factor
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun κ hκ => ?_⟩
  · refine (by simpa using h.1.const_mul δ : Tendsto _ _ (𝓝 δ)).congr'
      (eventually_nhdsWithin_of_forall fun κ hκ => (effective_decay_threshold_optimal_eq hκ).symm)
  · rw [mem_Iio, effective_decay_threshold_optimal_eq hκ]
    exact mul_lt_of_lt_one_right hδ (optimal_comparison_factor_mem_Ioo hκ).2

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
  (proof := /-- Let $0 < a < b < 1$, so $\log a < \log b < 0$.  The slopes of the strictly
    convex function $\exp$ towards $0$ increase:
    \[ \frac{1 - a}{0 - \log a} < \frac{1 - b}{0 - \log b}, \]
    that is, $f(a) < f(b)$ for $f(\vartheta) = (1 - \vartheta)/\log(1/\vartheta)$.  Multiply by
    $\delta > 0$. -/)]
theorem strictMonoOn_effective_decay_threshold_no_overshoot {δ : ℝ}
    (hδ : 0 < δ) :
    StrictMonoOn (fun ϑ => δ * (1 - ϑ) / Real.log (1 / ϑ)) (Ioo 0 1) := by
  intro a ha b hb hab
  -- slopes of the strictly convex `exp` towards `0`, from `log a < log b < 0`
  have h := strictConvexOn_exp.secant_strict_mono_aux3 (mem_univ (Real.log a)) (mem_univ 0)
    (Real.log_lt_log ha.1 hab) (Real.log_neg hb.1 hb.2)
  simp only [Real.exp_zero, Real.exp_log ha.1, Real.exp_log hb.1, zero_sub] at h
  simp only [one_div, Real.log_inv, mul_div_assoc]
  exact mul_lt_mul_of_pos_left h hδ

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
  -- the slope `log ϑ / (ϑ - 1)` of `log` at `1` tends to `log' 1 = 1`
  have h : Tendsto (fun ϑ => (slope Real.log 1 ϑ)⁻¹) (𝓝[<] 1) (𝓝 1) := by
    simpa using ((Real.hasDerivAt_log one_ne_zero).tendsto_slope.mono_left
      (nhdsLT_le_nhdsNE 1)).inv₀ (by norm_num)
  refine (by simpa using h.const_mul δ : Tendsto _ _ (𝓝 δ)).congr' ?_
  filter_upwards with ϑ
  rw [slope_def_field, Real.log_one, sub_zero, inv_div, one_div, Real.log_inv]
  ring

end OptimalComparisonFactor

/-! ### The Jacobian test for the local exponential estimate -/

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
    $N(z) \le \kappa_{\mathrm{loc}} \|z\|$ with $\kappa_{\mathrm{loc}} \ge 0$ (the operator
    norms of the identity and its inverse).  With
    $\delta = r / (2 (\kappa_{\mathrm{loc}} + 1))$ the ball $\bar B(x^\star, \delta)$ in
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
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨1, one_pos, 1, one_pos, 1, le_rfl, fun y _ _ _ t _ => by
      simp [Subsingleton.elim (y t) xstar, Subsingleton.elim (y 0) xstar]⟩
  have : Nonempty n := b.index_nonempty
  obtain ⟨P, hP, hμA⟩ := (Matrix.isHurwitz_iff_exists_logNorm_weightedEuclidean_neg _).1 hA
  -- the local norm `N(x) = ‖[x]_b‖_{2,P^{1/2}}`, and the identity `e` onto `E` carrying `N`
  let N := (VectorNorm.weightedEuclidean hP).comap b.equivFun.toLinearMap b.equivFun.injective
  let e := WithVectorNorm.continuousLinearEquiv N
  -- read in `E_N`, the derivative of `F` at `x⋆` has log norm `μ_{2,P^{1/2}}([DF(x⋆)]_b) < 0`:
  -- the coordinate map `L` is an isometry onto `ℝⁿ` carrying `N`, and it carries `DF(x⋆)` to the
  -- matrix
  let D : WithVectorNorm N →L[ℝ] WithVectorNorm N :=
    (e : E →L[ℝ] WithVectorNorm N) ∘L fderiv ℝ F xstar ∘L (e.symm : WithVectorNorm N →L[ℝ] E)
  have hμ : μ D < 0 := by
    let L := (WithVectorNorm.comapLinearIsometryEquiv (VectorNorm.weightedEuclidean hP)
      b.equivFun).toContinuousLinearEquiv
    have h : (VectorNorm.weightedEuclidean hP).toContinuousLinearMap
        (LinearMap.toMatrix b b (fderiv ℝ F xstar)) = L ∘L D ∘L L.symm := by
      ext x : 1
      apply WithVectorNorm.ext
      change (LinearMap.toMatrix b b (fderiv ℝ F xstar)).mulVec x.vec =
        b.equivFun (fderiv ℝ F xstar (b.equivFun.symm x.vec))
      have := LinearMap.toMatrix_mulVec_repr b b (fderiv ℝ F xstar : E →ₗ[ℝ] E)
        (b.equivFun.symm x.vec)
      rw [← b.equivFun_apply, LinearEquiv.apply_symm_apply, ← b.equivFun_apply] at this
      exact this
    rw [← logNorm_conj L (fun _ => rfl) D, ← h]
    exact hμA
  -- the field read in `E_N`: continuously differentiable near `x⋆`, with derivative `D`
  have hF₁' : ContDiffAt ℝ 1 F (e.symm (e xstar)) := by rwa [e.symm_apply_apply]
  have hG₁ : ContDiffAt ℝ 1 (fun z => e (F (e.symm z))) (e xstar) :=
    e.contDiff.contDiffAt.comp _ (hF₁'.comp _ e.symm.contDiff.contDiffAt)
  have hDG : fderiv ℝ (fun z => e (F (e.symm z))) (e xstar) = D := by
    have hDF : HasFDerivAt F (fderiv ℝ F xstar) (e.symm (e xstar)) := by
      rw [e.symm_apply_apply]
      exact (hF₁.differentiableAt one_ne_zero).hasFDerivAt
    exact (e.hasFDerivAt.comp _ (hDF.comp _ e.symm.hasFDerivAt)).fderiv
  obtain ⟨c, hc, r, hr, hosL_G⟩ :=
    exists_oneSidedLipschitz_ball_le_of_logNorm_fderiv_neg hG₁ (hDG ▸ hμ)
  -- `N` and the norm of `E` are equivalent
  have hκloc (z : E) : N z ≤ ‖(e : E →L[ℝ] WithVectorNorm N)‖ * ‖z‖ :=
    (e : E →L[ℝ] WithVectorNorm N).le_opNorm z
  have hκglb (z : E) : ‖z‖ ≤ ‖(e.symm : WithVectorNorm N →L[ℝ] E)‖ * N z :=
    calc ‖z‖ = ‖(e.symm : WithVectorNorm N →L[ℝ] E) (e z)‖ := by simp
      _ ≤ _ := (e.symm : WithVectorNorm N →L[ℝ] E).le_opNorm (e z)
  set κloc := ‖(e : E →L[ℝ] WithVectorNorm N)‖
  -- on `C ∩ B̄(x⋆, δ)`, `δ = r / (2 (κ_loc + 1))`, the system contracts with rate `c` in `N`
  have hδ : 0 < r / (2 * (κloc + 1)) := by positivity
  have hsub : e '' (C ∩ closedBall xstar (r / (2 * (κloc + 1)))) ⊆ ball (e xstar) r := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_ball, dist_eq_norm, ← map_sub]
    calc ‖e (x - xstar)‖ ≤ κloc * ‖x - xstar‖ := hκloc _
      _ ≤ κloc * (r / (2 * (κloc + 1))) := by
          gcongr
          exact mem_closedBall_iff_norm.1 hx.2
      _ < r := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg (e : E →L[ℝ] WithVectorNorm N)]
  have hmono :
      osL (fun z => e (F (e.symm z))) on (e '' (C ∩ closedBall xstar (r / (2 * (κloc + 1))))) ≤
        osL (fun z => e (F (e.symm z))) on (ball (e xstar) r) :=
    oneSidedLipschitz_le_of_forall fun z hz w hw hzw =>
      le_oneSidedLipschitz (F := fun z => e (F (e.symm z))) (hsub hz) (hsub hw) hzw
  have hcontr : s.IsContractingOn (fun _ => ()) (C ∩ closedBall xstar (r / (2 * (κloc + 1))))
      (fun x y => N (x - y)) c := by
    have hN : (fun x y => ‖e (x - y)‖) = fun x y => N (x - y) :=
      funext₂ fun x y => WithVectorNorm.norm_continuousLinearEquiv N (x - y)
    rw [← hN]
    refine IsContractingOn.of_oneSidedLipschitz_conj e (.of_forall fun t => ?_)
    rw [vectorField_eq_of_timeInvariant hF]
    exact hmono.trans hosL_G
  exact ⟨c, hc, _, hδ, _, VectorNorm.one_le_mul_of_norm_le_mul hκglb hκloc,
    norm_sub_le_mul_exp_mul_of_isContractingOn hF hosL hC_inv hxstar hFxstar hcontr hκglb
      hκloc⟩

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
  -- contraction in the norm of `E`, read as the norm `N` induced by the identity
  have hcontr : s.IsContractingOn (fun _ => ()) (C ∩ closedBall xstar δ)
      (fun x y => VectorNorm.induced (LinearEquiv.refl ℝ E) (x - y)) c :=
    IsInfinitesimallyContractingOn.isContractingOn
      (isInfinitesimallyContractingOn_of_oneSidedLipschitz_le hF hosL_loc)
  intro y hy hy₀ hyδ t ht
  refine (IsTrajectoryOn.norm_sub_le_min_one_mul_exp_mul_of_isContractingOn hF hosL hC_inv
    hxstar hFxstar hcontr (κglb := 1) (κloc := 1) (by simp) (by simp) hy hy₀ hyδ t ht).trans ?_
  simpa using mul_le_mul_of_nonneg_right (min_le_right 1 (Real.exp (-c * t)))
    (norm_nonneg (y 0 - xstar))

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
  intro t ht hne
  have h := IsTrajectoryOn.diniDerivRight_norm_sub_le_of_norm_sub_le_exp_mul hF hosL hC_conv
    hC_inv hcomplete hxstar hδ hloc hx hx₀ t ht
  rw [symmetricSaturation_of_nonneg (norm_nonneg _)] at h
  have hsat : 0 < min ‖x t - xstar‖ δ := lt_min (norm_pos_iff.2 (sub_ne_zero.2 hne)) hδ
  exact h.trans_lt (by exact_mod_cast mul_neg_of_neg_of_pos (neg_neg_of_pos hc) hsat)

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
    the decrease condition of a local Lyapunov function.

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
  intro t (ht : 0 ≤ t) σ hσ
  -- on `[0, t]` the trajectory stays in `C`, and within `δ` of `x⋆` since its error decreases
  have hxC : MapsTo x (Icc 0 t) C := fun τ hτ =>
    hC_inv 0 t x (hx.mono Icc_subset_Ici_self) hx₀ τ hτ
  have hdec := IsTrajectoryOn.antitoneOn_norm_sub_of_oneSidedLipschitz_nonpos hF hosL hxstar
    hFxstar (hx.mono Icc_subset_Ici_self) hxC
  exact IsTrajectoryOn.norm_apply_le_of_oneSidedLipschitz_le hF hFc hosL_loc
    (hx.mono Icc_subset_Ici_self) (fun τ hτ => ⟨hxC hτ, by
      rw [mem_closedBall, dist_eq_norm]
      exact (hdec ⟨le_rfl, ht⟩ hτ hτ.1).trans hxδ⟩) t ⟨ht, le_rfl⟩ σ hσ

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

/-- The local estimate `‖y(j) - x⋆‖ ≤ f(j) ‖y(0) - x⋆‖` makes `x⋆` a fixed point: along the iterates
of `x⋆`, at `j = 1`, it reads `‖T(x⋆) - x⋆‖ ≤ 0`. -/
private lemma isFixedPt_of_norm_sub_le_mul {f : ℕ → ℝ} {δ : ℝ}
    (hF : ∀ k x, s.F k x () = T x)
    (hxstar : xstar ∈ C)
    (hδ : 0 ≤ δ)
    (hloc : ∀ y : ℕ → E, s.IsTrajectoryOn (fun _ => ()) y (Ici 0) → y 0 ∈ C →
      ‖y 0 - xstar‖ ≤ δ → ∀ j : ℕ, ‖y j - xstar‖ ≤ f j * ‖y 0 - xstar‖) :
    IsFixedPt T xstar :=
  sub_eq_zero.1 (norm_le_zero_iff.1 (by
    simpa using hloc (fun j => T^[j] xstar)
      (by simpa using isTrajectoryOn_iterate (fun k x => hF k x) 0 xstar)
      (by simpa using hxstar) (by simpa using hδ) 1))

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
  -- the system is nonexpansive on `C`, its next-state maps all being `T`
  have hs : s.IsContractingOn (fun _ => ()) C 1 := isContractingOn_of_lipschitzOnWith hF hT
  -- every trajectory starting in `W_R = C ∩ B̄(x⋆, R)`, `R < c`, at any time, converges to `x⋆`
  obtain ⟨c, hc, hconv⟩ := hlas.2 0
  obtain ⟨R, hR, hRc⟩ : ∃ R, 0 < R ∧ R < c := ⟨c / 2, half_pos hc, half_lt_self hc⟩
  have hattr (k₁ : ℕ) (z : ℕ → E) (hz : s.IsTrajectoryOn (fun _ => ()) z (Ici k₁))
      (hzC : z k₁ ∈ C) (hzR : ‖z k₁ - xstar‖ ≤ R) : Tendsto z atTop (𝓝 xstar) := by
    -- `z(k₁ + j) = T^j(z(k₁))`, and the iterates from `z(k₁)` are a trajectory from time `0`
    have h := hconv (fun j => T^[j] (z k₁)) (by simpa using isTrajectoryOn_iterate hF 0 (z k₁))
      (by simpa using hzC) (by simpa using hzR.trans_lt hRc)
    exact (tendsto_add_atTop_iff_nat k₁).1 (h.congr fun j => by rw [add_comm, hz.eq_iterate hF])
  refine ⟨stableOn_of_lipschitzOnWith hF hT hTC hxstar hfix, fun k₀ x hx hx₀ => ?_⟩
  have hxC := hx.mapsTo_of_mapsTo_vectorField
    (fun k _ => vectorField_eq_of_timeInvariant hF k ▸ hTC) hx₀
  -- the error `d(k) = ‖x(k) - x⋆‖` reaches `R`
  obtain ⟨k₁, hk₁, hxk₁⟩ : ∃ k₁ ∈ Ici k₀, ‖x k₁ - xstar‖ ≤ R := by
    by_contra! hfar
    -- `d̄`, the infimum of `d` on `[k₀, ∞)`, and a time `k` with `d(k) < d̄ + R / 2`
    have hbdd : BddBelow ((fun k => ‖x k - xstar‖) '' Ici k₀) :=
      ⟨0, by rintro _ ⟨k, -, rfl⟩; exact norm_nonneg _⟩
    obtain ⟨_, ⟨k, hk, rfl⟩, hdk⟩ := exists_lt_of_csInf_lt (nonempty_Ici.image _)
      (lt_add_of_pos_right (sInf ((fun k => ‖x k - xstar‖) '' Ici k₀)) (half_pos hR))
    have hd : 0 < ‖x k - xstar‖ := hR.trans (hfar k hk)
    -- the radial point `x̃` lies in `W_R`
    set p := xstar + (R / ‖x k - xstar‖) • (x k - xstar)
    have hpC : p ∈ C :=
      hC_conv.add_smul_sub_mem hxstar (hxC hk) ⟨by positivity, (div_le_one hd).2 (hfar k hk).le⟩
    -- the iterates `y(j) = T^{j - k}(x̃)`, a trajectory on `[k, ∞)` from `x̃`, stay in `C` and
    -- converge to `x⋆`
    have hy := isTrajectoryOn_iterate hF k p
    have hy₀ : T^[k - k] p = p := by simp
    have hyC := hy.mapsTo_of_mapsTo_vectorField
      (fun k _ => vectorField_eq_of_timeInvariant hF k ▸ hTC) (hy₀.symm ▸ hpC)
    have hylim := hattr k _ hy (hyC self_mem_Ici) (by
      rw [hy₀]; exact (norm_radialPoint_sub hR.le hd).le)
    -- a time `j ≥ k` with `‖y(j) - x⋆‖ < R / 2`
    obtain ⟨j, hyj, hkj⟩ :=
      ((hylim.eventually (Metric.ball_mem_nhds xstar (half_pos hR))).and
        (eventually_ge_atTop k)).exists
    rw [dist_eq_norm] at hyj
    -- the radial comparison on `[k, j]`: `d̄ ≤ d(j) ≤ d(k) - R + ‖y(j) - x⋆‖ < d̄`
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

/-! ### Local-to-global linear–geometric convergence, discrete time -/

/-- **The discrete effective decay threshold is at most the local radius**: for `δ ≥ 0`, `κ ≥ 1`
and `q ≥ 0`, with the round length `m_ϑ = min {j ∈ ℕ : κ qʲ ≤ ϑ}`, the effective decay
threshold `δ_ϑ = δ (1 - ϑ) / ((1 - q) m_ϑ)` is at most `δ`, for every comparison factor `ϑ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.16 (ii),
equation (6.36). -/
@[blueprint "ctds:eq:discrete-overshoot-rounds"
  (title := "The discrete effective decay threshold is at most the local radius")
  (latexEnv := "lemma")
  (statement := /-- Let $\delta \ge 0$, $\kappa \ge 1$ and $q \ge 0$, with $q^0 = 1$ also
    for $q = 0$.  For a comparison factor $\vartheta$, the \emph{$\vartheta$-contraction round
    length} and the \emph{effective decay threshold}
    \[ m_\vartheta = \min\{j \in \mathbb{N} : \kappa q^{j} \le \vartheta\}, \qquad
      \delta_\vartheta = \delta \, \frac{1 - \vartheta}{(1 - q) \, m_\vartheta} \]
    satisfy $\delta_\vartheta \le \delta$ (the minimum of the empty set and a quotient by $0$ are
    read as $0$).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.16~(ii), equation~(6.36). -/)
  (proof := /-- If $m_\vartheta = 0$, then $\delta_\vartheta = 0 \le \delta$.  This is the case
    if $q \ge 1$: then $\kappa q^{j} \ge \kappa$ for every $j$, so either $0$ lies in the set or
    the set is empty.  Let $q < 1$.  If $\vartheta \ge 1$, then
    $\delta_\vartheta \le 0 \le \delta$.  Otherwise $m_\vartheta \ge 1$
    lies in the set, so $q^{m_\vartheta} \le \kappa q^{m_\vartheta} \le \vartheta$, and, as
    $0 \le q^{\ell} \le 1$,
    \[ 1 - \vartheta \le 1 - q^{m_\vartheta} = (1 - q) \sum_{\ell = 0}^{m_\vartheta - 1} q^{\ell}
      \le (1 - q) \, m_\vartheta. \]
    Divide by $(1 - q) m_\vartheta > 0$ and multiply by $\delta \ge 0$. -/)]
theorem discrete_effective_decay_threshold_le {δ κ q ϑ : ℝ}
    (hδ : 0 ≤ δ)
    (hκ : 1 ≤ κ)
    (hq₀ : 0 ≤ q) :
    δ * (1 - ϑ) / ((1 - q) * ((sInf {j : ℕ | κ * q ^ j ≤ ϑ} : ℕ) : ℝ)) ≤ δ := by
  set m := sInf {j : ℕ | κ * q ^ j ≤ ϑ}
  rcases Nat.eq_zero_or_pos m with hm | hm
  · rw [hm, Nat.cast_zero, mul_zero, div_zero]
    exact hδ
  -- `m ≥ 1` lies in the set, which forces `q < 1`
  have hmem : κ * q ^ m ≤ ϑ := Nat.sInf_mem (Nat.nonempty_of_pos_sInf hm)
  have hq₁ : q < 1 := by
    by_contra! hq
    have h0 : (0 : ℕ) ∈ {j : ℕ | κ * q ^ j ≤ ϑ} := by
      change κ * q ^ 0 ≤ ϑ
      rw [pow_zero, mul_one]
      exact (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hq)).trans hmem
    exact hm.ne' (Nat.eq_zero_of_le_zero (Nat.sInf_le h0))
  -- `1 - ϑ ≤ 1 - qᵐ ≤ (1 - q) m`, the last step by Bernoulli's inequality
  have hpow : 1 + (m : ℝ) * (q - 1) ≤ q ^ m := by
    simpa using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ q - 1) m
  have hqm : q ^ m ≤ κ * q ^ m := le_mul_of_one_le_left (pow_nonneg hq₀ m) hκ
  rw [div_le_iff₀ (mul_pos (sub_pos.2 hq₁) (Nat.cast_pos.2 hm))]
  exact mul_le_mul_of_nonneg_left (by linarith) hδ

namespace DiscreteSystem

section LinearGeometric

open Function

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : DiscreteSystem E Unit Y}
  {T : E → E} {C : Set E} {xstar : E}

/-- The `ϑ`-contraction round length `m_ϑ = min {j : κ qʲ ≤ ϑ}`, for `κ ≥ 1`, `q ∈ [0, 1)` and
`ϑ ∈ (0, 1)`, is positive and lies in its set: `κ q^{m_ϑ} ≤ ϑ`, as `κ qʲ → 0` and `κ q⁰ > ϑ`. -/
private lemma sInf_round_length_spec {κ q ϑ : ℝ}
    (hκ : 1 ≤ κ)
    (hq₁ : q < 1)
    (hϑ : ϑ ∈ Ioo 0 1) :
    0 < sInf {j : ℕ | κ * q ^ j ≤ ϑ} ∧ κ * q ^ sInf {j : ℕ | κ * q ^ j ≤ ϑ} ≤ ϑ := by
  have hκ₀ : 0 < κ := zero_lt_one.trans_le hκ
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hϑ.1 hκ₀) hq₁
  have hmem : κ * q ^ sInf {j : ℕ | κ * q ^ j ≤ ϑ} ≤ ϑ :=
    Nat.sInf_mem (s := {j : ℕ | κ * q ^ j ≤ ϑ}) ⟨n, by
      simpa [mul_comm] using ((lt_div_iff₀ hκ₀).1 hn).le⟩
  refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, hmem⟩
  rw [h0, pow_zero, mul_one] at hmem
  linarith [hϑ.2]

/-- One round of the radial comparison, discrete time: if every trajectory from `C` within `δ` of
`x⋆` satisfies `‖y(j) - x⋆‖ ≤ f(j) ‖y(0) - x⋆‖`, then every trajectory `x` on `[0, ∞)` from `C`
satisfies `d(k + j) ≤ d(k) - m + f(j) m`, with `d = ‖x - x⋆‖` and `m = min {d(k), δ}`: the local
estimate from time `k` if `d(k) ≤ δ`, the radial comparison with the iterates of the radial point
at distance `δ` otherwise. -/
private lemma IsTrajectoryOn.norm_sub_add_le_of_norm_sub_le_mul {x : ℕ → E} {f : ℕ → ℝ} {δ : ℝ}
    (hF : ∀ k x, s.F k x () = T x)
    (hT : LipschitzOnWith 1 T C)
    (hC_conv : Convex ℝ C)
    (hTC : MapsTo T C C)
    (hxstar : xstar ∈ C)
    (hδ : 0 < δ)
    (hloc : ∀ y : ℕ → E, s.IsTrajectoryOn (fun _ => ()) y (Ici 0) → y 0 ∈ C →
      ‖y 0 - xstar‖ ≤ δ → ∀ j : ℕ, ‖y j - xstar‖ ≤ f j * ‖y 0 - xstar‖)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hx₀ : x 0 ∈ C)
    (k j : ℕ) :
    ‖x (k + j) - xstar‖ ≤ ‖x k - xstar‖ - min ‖x k - xstar‖ δ + f j * min ‖x k - xstar‖ δ := by
  -- the local estimate along a trajectory from time `k`, as `z(k + j) = Tʲ(z(k))`
  have hlocal {z : ℕ → E} (hz : s.IsTrajectoryOn (fun _ => ()) z (Ici k)) (hzC : z k ∈ C)
      (hzδ : ‖z k - xstar‖ ≤ δ) : ‖z (k + j) - xstar‖ ≤ f j * ‖z k - xstar‖ := by
    rw [hz.eq_iterate hF]
    simpa using hloc (fun i => T^[i] (z k)) (by simpa using isTrajectoryOn_iterate hF 0 (z k))
      (by simpa using hzC) (by simpa using hzδ) j
  have hxC := hx.mapsTo_of_mapsTo_vectorField
    (fun k _ => vectorField_eq_of_timeInvariant hF k ▸ hTC) hx₀
  rcases le_or_gt ‖x k - xstar‖ δ with hd | hd
  · -- near `x⋆`: the local estimate along `x` from time `k`
    rw [min_eq_left hd, sub_self, zero_add]
    exact hlocal (fun i _ => hx i (Nat.zero_le i)) (hxC (Nat.zero_le k)) hd
  -- far from `x⋆`: the radial point `x̃` at distance `δ` lies in `C`
  rw [min_eq_right hd.le]
  have hd₀ : 0 < ‖x k - xstar‖ := hδ.trans hd
  set p := xstar + (δ / ‖x k - xstar‖) • (x k - xstar)
  have hpC : p ∈ C := hC_conv.add_smul_sub_mem hxstar (hxC (Nat.zero_le k))
    ⟨by positivity, (div_le_one hd₀).2 hd.le⟩
  have hpδ : ‖p - xstar‖ = δ := norm_radialPoint_sub hδ.le hd₀
  -- the iterates `y(i) = T^{i - k}(x̃)`, a trajectory on `[k, ∞)` in `C`
  have hy := isTrajectoryOn_iterate hF k p
  have hy₀ : T^[k - k] p = p := by simp
  have hyC := hy.mapsTo_of_mapsTo_vectorField
    (fun k _ => vectorField_eq_of_timeInvariant hF k ▸ hTC) (hy₀.symm ▸ hpC)
  -- the system is nonexpansive on `C`, its next-state maps all being `T`
  have hs : s.IsContractingOn (fun _ => ()) C 1 := isContractingOn_of_lipschitzOnWith hF hT
  -- the radial comparison on `[k, k + j]`
  have hsub : Icc k (k + j) ⊆ Ici 0 := fun i _ => Nat.zero_le i
  calc ‖x (k + j) - xstar‖ ≤ ‖x k - xstar‖ - δ + ‖T^[k + j - k] p - xstar‖ :=
        hs.radial_comparison (fun i _ => hx i (Nat.zero_le i)) (fun i hi => hy i hi.1)
          (hxC.mono_left hsub) (hyC.mono_left Icc_subset_Ici_self) (Nat.le_add_right k j) hd.le
          hy₀
    _ ≤ ‖x k - xstar‖ - δ + f j * δ := by
        gcongr
        exact (hlocal hy (hyC self_mem_Ici) (by rw [hy₀, hpδ])).trans_eq (by rw [hy₀, hpδ])

/-- **Local-to-global linear–geometric convergence**: for the time-invariant system `x⁺ = T(x)`,
with `T` nonexpansive on a convex set `C` that it maps into itself and `x⋆ ∈ C`, assume the local
geometric estimate `‖y(j) - x⋆‖ ≤ κ qʲ ‖y(0) - x⋆‖` along every trajectory `y` on `[0, ∞)`
starting in `C` within `δ` of `x⋆`, with `q ∈ [0, 1)`, `δ > 0`, `κ ≥ 1`.  For every
`ϑ ∈ (0, 1)`, with the overshoot delay `m_κ = min {j : κ qʲ ≤ 1}`, the round length
`m_ϑ = min {j : κ qʲ ≤ ϑ}` and `δ_ϑ = δ (1 - ϑ) / ((1 - q) m_ϑ)`, every trajectory `x` on
`[0, ∞)` starting in `C` satisfies `‖x(k) - x⋆‖ ≤ lgd((k - m_κ)₊; ‖x(0) - x⋆‖, δ_ϑ, q)`.  The
local estimate at `y(0) = x⋆` makes `x⋆` a fixed point.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.16 (ii),
equation (6.37). -/
@[blueprint "ctds:thm:discrete-convergence:ii"
  (title := "Local-to-global linear--geometric convergence")
  (statement := /-- Consider the time-invariant system $x(k+1) = T(x(k))$, with $C$ convex,
    $T(C) \subseteq C$ and $T$ nonexpansive on $C$: $\|T(x) - T(y)\| \le \|x - y\|$ for
    $x, y \in C$.  Let $x^\star \in C$.  Assume there are a local geometric factor
    $q \in [0, 1)$, a local radius $\delta > 0$ and a local overshoot factor $\kappa \ge 1$ such
    that every trajectory $y$ on $[0, \infty)$ (\cref{def:discreteSystem-isTrajectoryOn}) with
    $y(0) \in C$ and $\|y(0) - x^\star\| \le \delta$ satisfies
    \[ \|y(j) - x^\star\| \le \kappa q^{j} \|y(0) - x^\star\|, \qquad j \in \mathbb{N}, \]
    with $q^0 = 1$ also for $q = 0$.  Given a comparison factor $\vartheta \in (0, 1)$, let
    \[ m_\kappa = \min\{j \in \mathbb{N} : \kappa q^{j} \le 1\}, \qquad
      m_\vartheta = \min\{j \in \mathbb{N} : \kappa q^{j} \le \vartheta\}, \qquad
      \delta_\vartheta = \delta \, \frac{1 - \vartheta}{(1 - q) \, m_\vartheta}. \]
    Then every trajectory $x$ on $[0, \infty)$ with $x(0) \in C$ satisfies
    \[ \|x(k) - x^\star\| \le \operatorname{lgd}\bigl((k - m_\kappa)_{+}; \|x(0) - x^\star\|,
      \delta_\vartheta, q\bigr), \qquad k \in \mathbb{N}, \]
    where $(j)_{+} = \max\{j, 0\}$ (\cref{ctds:def:linear-geometric-decay}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.16~(ii), equation~(6.37). -/)
  (proof := /-- Write $d(k) = \|x(k) - x^\star\|$ and $d_0 = d(0)$.  The iterates
    $j \mapsto T^{j}(z)$ form a trajectory on $[0, \infty)$ from every $z$; at $z = x^\star$ the
    local estimate with $j = 1$ gives $T(x^\star) = x^\star$.  The trajectory $x$ stays in $C$,
    $d$ is nonincreasing (\cref{ctds:thm:discrete-monotonicity:iii}), and
    $x(k + j) = T^{j}(x(k))$ (\cref{lem:discreteSystem-isTrajectoryOn-eq-iterate}), so the local
    estimate applies from every time $k$ with $d(k) \le \delta$.

    \emph{Constants.}  As $\kappa q^{j} \to 0$, both minima exist: $\kappa q^{m_\kappa} \le 1$,
    $\kappa q^{m_\vartheta} \le \vartheta$, $m_\vartheta \ge 1$ (as $\kappa \ge 1 > \vartheta$),
    $m_\kappa \le m_\vartheta$, and $(1 - q) \, m_\vartheta \, \delta_\vartheta =
    (1 - \vartheta) \delta$, with $\delta_\vartheta > 0$.

    \emph{Step 1: one round.}  If $d(k) \le \delta$, then
    $d(k + j) \le \min\{1, \kappa q^{j}\} d(k)$.  If $d(k) > \delta$, the radial point
    $\widetilde{x} = x^\star + (\delta/d(k))(x(k) - x^\star)$ is a convex combination of
    $x^\star$ and $x(k)$, so it lies in $C$ at distance $\delta$ from $x^\star$; its iterates
    $y(i) = T^{i - k}(\widetilde{x})$ form a trajectory on $[k, \infty)$ in $C$ with
    $\|y(k + j) - x^\star\| \le \kappa q^{j} \delta$, and the radial comparison
    (\cref{lem:discreteSystem-isContractingOn-radial-comparison}) on $[k, k + j]$ gives
    \[ d(k + j) \le d(k) - \delta + \kappa q^{j} \delta, \qquad j \in \mathbb{N}; \]
    in particular $d(k + m_\vartheta) \le d(k) - (1 - \vartheta) \delta$.  Moreover, for
    $d(k) > \delta$ and $0 \le j \le m_\vartheta$, the chord inequality
    \[ d(k + j) \le d(k) - (1 - q) \delta_\vartheta (j - m_\kappa) \]
    holds.  For $j \le m_\kappa$ it follows from monotonicity.  For $j \ge m_\kappa$, with
    $\ell = j - m_\kappa$, it follows from $\kappa q^{m_\kappa} \le 1$ and
    $q^{m_\vartheta} \le \vartheta$:
    \[ 1 - \kappa q^{j} \ge 1 - q^{\ell}
      \ge \frac{\ell}{m_\vartheta} \bigl(1 - q^{m_\vartheta}\bigr)
      \ge \frac{\ell}{m_\vartheta} (1 - \vartheta), \]
    the middle inequality because the average of the first $\ell$ terms of the nonincreasing
    sequence $1, q, q^2, \dots$ is at least the average of its first $m_\vartheta$ terms; multiply
    by $\delta$ and use $(1 - q) m_\vartheta \delta_\vartheta = (1 - \vartheta) \delta$.

    \emph{Step 2: the delayed affine envelope.}  The recursion
    (\cref{ctds:ex:linear-geometric-decay:i:recursion}) gives, for
    $r = \operatorname{lgd}(\cdot; d_0, \delta_\vartheta, q)$, $r(i) \ge d_0 - i (1 - q)
    \delta_\vartheta$, since $r - (1 - q) \min\{r, \delta_\vartheta\} \ge r - (1 - q)
    \delta_\vartheta$.  Hence $d(k) \le r((k - m_\kappa)_{+})$ whenever
    $d(k) \le d_0 - (1 - q) \delta_\vartheta (k - m_\kappa)$: for $k \le m_\kappa$,
    $r(0) = d_0 \ge d(k)$ by monotonicity.

    \emph{Step 3: the geometric tail.}  Let $\sigma$ satisfy $d(\sigma) \le \delta$ and
    $d(\sigma) \le d_0 - (1 - q) \delta_\vartheta \sigma$; then
    $d(k) \le r((k - m_\kappa)_{+})$ for $k \ge \sigma$.  For $k \le \sigma + m_\kappa$,
    monotonicity gives $d(k) \le d(\sigma) \le d_0 - (1 - q) \delta_\vartheta (k - m_\kappa)$,
    and Step 2 applies.  For $k = \sigma + m_\kappa + i$, the local estimate from time $\sigma$
    and $\kappa q^{m_\kappa} \le 1$ give $d(k) \le z(i) = q^{i} d(\sigma)$.  Now
    $z(i + 1) - z(i) = -(1 - q) z(i) \le -(1 - q) \operatorname{sat}_{\delta_\vartheta}(z(i))$
    (\cref{ctds:ex:linear-exponential-decay:i:saturation-nonneg}), while
    $i \mapsto r(\sigma + i)$ solves the saturated recursion
    (\cref{ctds:ex:linear-geometric-decay:i:recursion}) from
    $r(\sigma) \ge d_0 - \sigma (1 - q) \delta_\vartheta \ge d(\sigma) = z(0)$.  The
    linear--geometric comparison (\cref{ctds:ex:linear-geometric-decay:i:comparison}), started
    there, gives $z(i) \le r(\sigma + i) = r(k - m_\kappa)$.

    \emph{Step 4: rounds.}  By induction on $J \in \mathbb{N}$: if
    $d(\sigma) \le d_0 - (1 - q) \delta_\vartheta \sigma$ and
    $d(\sigma) \le \delta + J (1 - \vartheta) \delta$, then $d(k) \le r((k - m_\kappa)_{+})$ for
    $k \ge \sigma$.  If $d(\sigma) \le \delta$ (in particular if $J = 0$), this is Step 3.
    Otherwise, for $\sigma \le k \le \sigma + m_\vartheta$ the chord inequality gives
    $d(k) \le d(\sigma) - (1 - q) \delta_\vartheta (k - \sigma - m_\kappa) \le
    d_0 - (1 - q) \delta_\vartheta (k - m_\kappa)$, and Step 2 applies; and
    $d(\sigma + m_\vartheta) \le d(\sigma) - (1 - \vartheta) \delta
    = d(\sigma) - (1 - q) \delta_\vartheta m_\vartheta$ satisfies both assumptions at
    $\sigma + m_\vartheta$ with $J - 1$, so the induction hypothesis covers
    $k \ge \sigma + m_\vartheta$.  The claim at $\sigma = 0$, with
    $J = \lceil (d_0 - \delta)/((1 - \vartheta) \delta) \rceil$, is the bound. -/)]
theorem IsTrajectoryOn.norm_sub_le_linearGeometricDecay_of_norm_sub_le_mul_pow_mul
    {x : ℕ → E} {q δ κ ϑ : ℝ}
    (hF : ∀ k x, s.F k x () = T x)
    (hT : LipschitzOnWith 1 T C)
    (hC_conv : Convex ℝ C)
    (hTC : MapsTo T C C)
    (hxstar : xstar ∈ C)
    (hq₀ : 0 ≤ q)
    (hq₁ : q < 1)
    (hδ : 0 < δ)
    (hκ : 1 ≤ κ)
    (hloc : ∀ y : ℕ → E, s.IsTrajectoryOn (fun _ => ()) y (Ici 0) → y 0 ∈ C →
      ‖y 0 - xstar‖ ≤ δ → ∀ j : ℕ, ‖y j - xstar‖ ≤ κ * q ^ j * ‖y 0 - xstar‖)
    (hϑ : ϑ ∈ Ioo 0 1)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hx₀ : x 0 ∈ C) :
    ∀ k : ℕ, ‖x k - xstar‖ ≤ linearGeometricDecay (k - sInf {j : ℕ | κ * q ^ j ≤ 1})
      ‖x 0 - xstar‖ (δ * (1 - ϑ) / ((1 - q) * ((sInf {j : ℕ | κ * q ^ j ≤ ϑ} : ℕ) : ℝ))) q := by
  have hfix := isFixedPt_of_norm_sub_le_mul hF hxstar hδ.le hloc
  obtain ⟨hϑ₀, hϑ₁⟩ := hϑ
  -- the constants: `κ q^{m_ϑ} ≤ ϑ`, `m_ϑ ≥ 1`, `κ q^{m_κ} ≤ 1`, `m_κ ≤ m_ϑ`, `δ_ϑ > 0` and
  -- `(1 - q) δ_ϑ m_ϑ = (1 - ϑ) δ`
  set d₀ := ‖x 0 - xstar‖
  set mκ := sInf {j : ℕ | κ * q ^ j ≤ 1}
  set mϑ := sInf {j : ℕ | κ * q ^ j ≤ ϑ}
  set h := δ * (1 - ϑ) / ((1 - q) * (mϑ : ℝ))
  obtain ⟨hmϑ₀, hmϑ⟩ := sInf_round_length_spec hκ hq₁ ⟨hϑ₀, hϑ₁⟩
  have hmκ : κ * q ^ mκ ≤ 1 := Nat.sInf_mem (s := {j : ℕ | κ * q ^ j ≤ 1}) ⟨mϑ, hmϑ.trans hϑ₁.le⟩
  have hκϑ : mκ ≤ mϑ := Nat.sInf_le (hmϑ.trans hϑ₁.le)
  have hqϑ : q ^ mϑ ≤ ϑ := (le_mul_of_one_le_left (pow_nonneg hq₀ _) hκ).trans hmϑ
  have hmϑR : (0 : ℝ) < mϑ := Nat.cast_pos.2 hmϑ₀
  have hh : 0 < h := div_pos (mul_pos hδ (sub_pos.2 hϑ₁)) (mul_pos (sub_pos.2 hq₁) hmϑR)
  have hround : (1 - q) * h * mϑ = (1 - ϑ) * δ := by
    simp only [h]
    field_simp [(sub_pos.2 hq₁).ne']
  have hζ : 0 ≤ (1 - q) * h := mul_nonneg (sub_pos.2 hq₁).le hh.le
  -- the trajectory stays in `C` and the error `d` is nonincreasing
  have hxC := hx.mapsTo_of_mapsTo_vectorField
    (fun k _ => vectorField_eq_of_timeInvariant hF k ▸ hTC) hx₀
  have hanti {a b : ℕ} (hab : a ≤ b) : ‖x b - xstar‖ ≤ ‖x a - xstar‖ :=
    IsTrajectoryOn.antitoneOn_norm_sub_of_lipschitzOnWith (k₀ := 0) (k₁ := b) hF hT hxstar hfix
      (fun i _ => hx i (Nat.zero_le i)) (hxC.mono_left fun i _ => Nat.zero_le i)
      ⟨Nat.zero_le a, hab⟩ ⟨Nat.zero_le b, le_rfl⟩ hab
  -- Step 1: one round from a time `σ` with `d(σ) > δ`, the radial comparison
  have hfar {σ j : ℕ} (hσδ : δ < ‖x σ - xstar‖) :
      ‖x (σ + j) - xstar‖ ≤ ‖x σ - xstar‖ - δ + κ * q ^ j * δ := by
    have := IsTrajectoryOn.norm_sub_add_le_of_norm_sub_le_mul (f := fun j => κ * q ^ j) hF hT
      hC_conv hTC hxstar hδ hloc hx hx₀ σ j
    rwa [min_eq_right hσδ.le] at this
  -- a full round: `d(σ + m_ϑ) ≤ d(σ) - (1 - ϑ) δ`
  have hdec {σ : ℕ} (hσδ : δ < ‖x σ - xstar‖) :
      ‖x (σ + mϑ) - xstar‖ ≤ ‖x σ - xstar‖ - (1 - ϑ) * δ := by
    linarith [hfar (j := mϑ) hσδ, mul_le_mul_of_nonneg_right hmϑ hδ.le]
  -- `ℓ (1 - qᵐ) ≤ m (1 - q^ℓ)` for `ℓ ≤ m`: the averages of `1, q, q², …` do not increase
  have hconc {ℓ m : ℕ} (hℓm : ℓ ≤ m) : (ℓ : ℝ) * (1 - q ^ m) ≤ m * (1 - q ^ ℓ) := by
    induction m, hℓm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hℓm ih =>
      -- `ℓ qᵐ (1 - q) ≤ (1 - q) (1 + q + ⋯ + q^{ℓ-1}) = 1 - q^ℓ`
      have hsum : (ℓ : ℝ) * q ^ m ≤ ∑ i ∈ Finset.range ℓ, q ^ i := by
        simpa using Finset.card_nsmul_le_sum (Finset.range ℓ) (q ^ ·) (q ^ m) fun i hi =>
          pow_le_pow_of_le_one hq₀ hq₁.le ((Finset.mem_range.1 hi).le.trans hℓm)
      have hgeom := geom_sum_mul_neg q ℓ
      push_cast
      rw [pow_succ]
      linarith [mul_le_mul_of_nonneg_right hsum (sub_pos.2 hq₁).le]
  -- within a round: the chord inequality `(1 - q) δ_ϑ (j - m_κ) ≤ δ (1 - κ qʲ)`
  have hwithin {σ j : ℕ} (hj : j ≤ mϑ) (hσδ : δ < ‖x σ - xstar‖) :
      ‖x (σ + j) - xstar‖ ≤ ‖x σ - xstar‖ - (1 - q) * h * ((j : ℝ) - mκ) := by
    rcases le_total j mκ with hjκ | hjκ
    · have : (1 - q) * h * ((j : ℝ) - mκ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hζ (sub_nonpos.2 (by exact_mod_cast hjκ))
      linarith [hanti (Nat.le_add_right σ j)]
    obtain ⟨ℓ, rfl⟩ := Nat.exists_eq_add_of_le hjκ
    -- `κ q^{m_κ + ℓ} ≤ q^ℓ` and `(1 - ϑ) ℓ ≤ m_ϑ (1 - q^ℓ)`
    have hκq : κ * q ^ (mκ + ℓ) ≤ q ^ ℓ := by
      rw [pow_add, ← mul_assoc]
      exact mul_le_of_le_one_left (pow_nonneg hq₀ ℓ) hmκ
    have hℓ : (1 - ϑ) * ℓ ≤ mϑ * (1 - q ^ ℓ) := by
      have := hconc (show ℓ ≤ mϑ by omega)
      nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]
    have hchord : (1 - q) * h * (((mκ + ℓ : ℕ) : ℝ) - mκ) ≤ δ * (1 - κ * q ^ (mκ + ℓ)) := by
      push_cast
      rw [add_sub_cancel_left, ← mul_le_mul_iff_of_pos_left hmϑR]
      calc (mϑ : ℝ) * ((1 - q) * h * ℓ) = (1 - q) * h * mϑ * ℓ := by ring
        _ = δ * ((1 - ϑ) * ℓ) := by rw [hround]; ring
        _ ≤ δ * (mϑ * (1 - q ^ ℓ)) := mul_le_mul_of_nonneg_left hℓ hδ.le
        _ ≤ mϑ * (δ * (1 - κ * q ^ (mκ + ℓ))) := by
            linarith [mul_le_mul_of_nonneg_left hκq (mul_nonneg hmϑR.le hδ.le)]
    linarith [hfar (j := mκ + ℓ) hσδ]
  -- Step 2: the delayed affine envelope.  The profile `lgd` lies above the line
  -- `d₀ - (1 - q) δ_ϑ i`
  have hd₀ : 0 ≤ d₀ := norm_nonneg _
  have hlgd (i : ℕ) : d₀ - (1 - q) * h * i ≤ linearGeometricDecay i d₀ h q := by
    induction i with
    | zero => rw [linearGeometricDecay_eq_iterate hd₀ hh hq₀ hq₁]; simp
    | succ i ih =>
      rw [linearGeometricDecay_eq_iterate hd₀ hh hq₀ hq₁, Function.iterate_succ_apply',
        ← linearGeometricDecay_eq_iterate hd₀ hh hq₀ hq₁,
        symmetricSaturation_of_nonneg (linearGeometricDecay_nonneg hd₀ hh hq₀ hq₁ i)]
      push_cast
      nlinarith [min_le_right (linearGeometricDecay i d₀ h q) h]
  -- so, below the delayed affine envelope, `d` is below the profile `r = lgd((· - m_κ)₊)`
  have haff {k : ℕ} (hk : ‖x k - xstar‖ ≤ d₀ - (1 - q) * h * ((k : ℝ) - mκ)) :
      ‖x k - xstar‖ ≤ linearGeometricDecay (k - mκ) d₀ h q := by
    rcases le_total k mκ with hkκ | hkκ
    · rw [Nat.sub_eq_zero_of_le hkκ, linearGeometricDecay_eq_iterate hd₀ hh hq₀ hq₁]
      exact hanti (Nat.zero_le k)
    · refine hk.trans ((le_of_eq ?_).trans (hlgd (k - mκ)))
      rw [Nat.cast_sub hkκ]
  -- Step 3: the geometric tail from a time `σ` with `d(σ) ≤ δ`
  have htail {σ : ℕ} (hσδ : ‖x σ - xstar‖ ≤ δ) (hσa : ‖x σ - xstar‖ ≤ d₀ - (1 - q) * h * σ)
      (k : ℕ) (hk : σ ≤ k) : ‖x k - xstar‖ ≤ linearGeometricDecay (k - mκ) d₀ h q := by
    rcases le_total k (σ + mκ) with hkσ | hkσ
    · refine haff ((hanti hk).trans (hσa.trans ?_))
      have : (k : ℝ) - mκ ≤ σ := by
        rw [sub_le_iff_le_add]; exact_mod_cast hkσ
      linarith [mul_le_mul_of_nonneg_left this hζ]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hkσ
    -- the local estimate from time `σ`: `d(σ + m_κ + i) ≤ qⁱ d(σ)`
    have hlocal := IsTrajectoryOn.norm_sub_add_le_of_norm_sub_le_mul (f := fun j => κ * q ^ j) hF
      hT hC_conv hTC hxstar hδ hloc hx hx₀ σ (mκ + i)
    rw [min_eq_left hσδ, sub_self, zero_add, pow_add, ← mul_assoc, ← add_assoc] at hlocal
    -- `i ↦ qⁱ d(σ)` against the saturated recursion started at `lgd(σ)`
    have hσr : 0 ≤ linearGeometricDecay σ d₀ h q := linearGeometricDecay_nonneg hd₀ hh hq₀ hq₁ σ
    have hcomp := le_linearGeometricDecay_of_sub_le (d := fun i => q ^ i * ‖x σ - xstar‖) hσr hh
      hq₀ hq₁ (by simpa using hσa.trans (hlgd σ)) (fun i => by
        rw [symmetricSaturation_of_nonneg (mul_nonneg (pow_nonneg hq₀ i) (norm_nonneg _)),
          pow_succ]
        nlinarith [min_le_left (q ^ i * ‖x σ - xstar‖) h, sub_pos.2 hq₁]) i
    rw [linearGeometricDecay_eq_iterate hσr hh hq₀ hq₁, linearGeometricDecay_eq_iterate hd₀ hh hq₀
      hq₁, ← Function.iterate_add_apply, ← linearGeometricDecay_eq_iterate hd₀ hh hq₀ hq₁] at hcomp
    rw [show σ + mκ + i - mκ = i + σ by omega]
    calc ‖x (σ + mκ + i) - xstar‖ ≤ κ * q ^ mκ * q ^ i * ‖x σ - xstar‖ := hlocal
      _ ≤ q ^ i * ‖x σ - xstar‖ := by
          rw [mul_assoc (κ * q ^ mκ)]
          exact mul_le_of_le_one_left (mul_nonneg (pow_nonneg hq₀ i) (norm_nonneg _)) hmκ
      _ ≤ linearGeometricDecay (i + σ) d₀ h q := hcomp
  -- Step 4: induction on the number of rounds `J`, with `d(σ) ≤ δ + J (1 - ϑ) δ`
  have hrounds (J : ℕ) : ∀ σ : ℕ, ‖x σ - xstar‖ ≤ d₀ - (1 - q) * h * σ →
      ‖x σ - xstar‖ ≤ δ + J * ((1 - ϑ) * δ) → ∀ k, σ ≤ k →
      ‖x k - xstar‖ ≤ linearGeometricDecay (k - mκ) d₀ h q := by
    induction J with
    | zero => exact fun σ hσa hσJ => htail (by simpa using hσJ) hσa
    | succ J ih =>
      intro σ hσa hσJ k hk
      rcases le_or_gt ‖x σ - xstar‖ δ with hσδ | hσδ
      · exact htail hσδ hσa k hk
      rcases le_total k (σ + mϑ) with hkσ | hkσ
      · -- within the round from `σ`: the delayed affine envelope
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
        refine haff ?_
        have := hwithin (j := j) (by omega) hσδ
        push_cast at this ⊢
        linarith
      · -- the next round, from `σ + m_ϑ`
        refine ih (σ + mϑ) ?_ ?_ k hkσ
        · push_cast
          linarith [hdec hσδ]
        · push_cast at hσJ
          linarith [hdec hσδ]
  intro k
  obtain ⟨J, hJ⟩ := exists_nat_ge ((d₀ - δ) / ((1 - ϑ) * δ))
  rw [div_le_iff₀ (mul_pos (sub_pos.2 hϑ₁) hδ)] at hJ
  exact hrounds J 0 (by simp [d₀]) (by simp only [d₀] at hJ ⊢; linarith) k (Nat.zero_le k)

/-- **Local geometric estimate implies global asymptotic stability**: under the hypotheses of
`DiscreteSystem.IsTrajectoryOn.norm_sub_le_linearGeometricDecay_of_norm_sub_le_mul_pow_mul`
(without `ϑ`), `x⋆` is globally asymptotically stable relative to `C`.  Hence the conclusions
drawn from global asymptotic stability hold:
`DiscreteSystem.fixedPoints_eq_singleton_of_globallyAsymptoticallyStableOn` (`x⋆` is the only
fixed point in `C`),
`DiscreteSystem.isWeakLyapunovFunctionOn_norm_apply_sub_of_globallyAsymptoticallyStableOn` and
`DiscreteSystem.IsTrajectoryOn.tendsto_norm_apply_sub_of_globallyAsymptoticallyStableOn` (the
residual `‖T(x) - x‖` is a weak Lyapunov function and tends to zero); the error `‖x - x⋆‖` is a
weak Lyapunov function by `DiscreteSystem.isWeakLyapunovFunctionOn_norm_sub_of_lipschitzOnWith`
and tends to zero by global asymptotic stability.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.16 (ii). -/
@[blueprint "ctds:thm:discrete-convergence:ii:gas"
  (title := "A local geometric estimate gives global asymptotic stability")
  (statement := /-- Under the hypotheses of \cref{ctds:thm:discrete-convergence:ii} on the
    system, $C$, $x^\star$ and the local geometric estimate (no comparison factor), $x^\star$ is
    globally asymptotically stable relative to $C$
    (\cref{def:discreteSystem-globallyAsymptoticallyStableOn}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.16~(ii). -/)
  (proof := /-- The local estimate at $y(0) = x^\star$ (the iterates of $x^\star$) gives
    $T(x^\star) = x^\star$.  \emph{Stability} relative to $C$ is
    \cref{ctds:thm:discrete-monotonicity:iii:stable}.  \emph{Convergence.}  Let $x$ be a
    trajectory on $[k_0, \infty)$ with $x(k_0) \in C$; its shift $j \mapsto x(k_0 + j)$ is the
    sequence of iterates of $x(k_0)$ (\cref{lem:discreteSystem-isTrajectoryOn-eq-iterate}), a
    trajectory on $[0, \infty)$ starting in $C$.  By \cref{ctds:thm:discrete-convergence:ii} with
    $\vartheta = 1/2$ (so $\delta_{1/2} > 0$),
    \[ \|x(k_0 + k) - x^\star\| \le
      \operatorname{lgd}\bigl((k - m_\kappa)_{+}; d_0, \delta_{1/2}, q\bigr), \]
    with $d_0 = \|x(k_0) - x^\star\|$.  The right-hand side tends to $0$: from the entry index $N$
    on, it is $q^{j - N}$ times its value at $N$, or $0$ if $q = 0$
    (\cref{ctds:def:linear-geometric-decay}), and $q < 1$.  So $x(k) \to x^\star$.  Consequently
    the conclusions of \cref{ctds:thm:discrete-convergence:i} hold: $x^\star$ is the unique fixed
    point in $C$ (\cref{ctds:thm:discrete-convergence:i:unique}); the error $V_{x^\star}$ and the
    residual $V_T$ are weak Lyapunov functions
    (\cref{ctds:thm:discrete-monotonicity:iii:weak-lyapunov-error},
    \cref{ctds:thm:discrete-convergence:i:weak-lyapunov-residual}); and both tend to zero along
    every trajectory starting in $C$ (global asymptotic stability, and
    \cref{ctds:thm:discrete-convergence:i:tendsto-residual}). -/)]
theorem globallyAsymptoticallyStableOn_of_norm_sub_le_mul_pow_mul {q δ κ : ℝ}
    (hF : ∀ k x, s.F k x () = T x)
    (hT : LipschitzOnWith 1 T C)
    (hC_conv : Convex ℝ C)
    (hTC : MapsTo T C C)
    (hxstar : xstar ∈ C)
    (hq₀ : 0 ≤ q)
    (hq₁ : q < 1)
    (hδ : 0 < δ)
    (hκ : 1 ≤ κ)
    (hloc : ∀ y : ℕ → E, s.IsTrajectoryOn (fun _ => ()) y (Ici 0) → y 0 ∈ C →
      ‖y 0 - xstar‖ ≤ δ → ∀ j : ℕ, ‖y j - xstar‖ ≤ κ * q ^ j * ‖y 0 - xstar‖) :
    s.GloballyAsymptoticallyStableOn C xstar := by
  have hfix := isFixedPt_of_norm_sub_le_mul hF hxstar hδ.le hloc
  refine ⟨stableOn_of_lipschitzOnWith hF hT hTC hxstar hfix, fun k₀ x hx hx₀ => ?_⟩
  -- the threshold `δ_{1/2} > 0`
  obtain ⟨hm₀, -⟩ := sInf_round_length_spec (ϑ := 1 / 2) hκ hq₁ ⟨by norm_num, by norm_num⟩
  set h := δ * (1 - 1 / 2) / ((1 - q) * ((sInf {j : ℕ | κ * q ^ j ≤ 1 / 2} : ℕ) : ℝ))
  have hh : 0 < h := div_pos (by positivity) (mul_pos (sub_pos.2 hq₁) (Nat.cast_pos.2 hm₀))
  -- the linear–geometric bound with `ϑ = 1/2` along the iterates of `x(k₀)`
  have hbound := IsTrajectoryOn.norm_sub_le_linearGeometricDecay_of_norm_sub_le_mul_pow_mul
    (x := fun j => T^[j] (x k₀)) hF hT hC_conv hTC hxstar hq₀ hq₁ hδ hκ hloc (ϑ := 1 / 2)
    ⟨by norm_num, by norm_num⟩ (by simpa using isTrajectoryOn_iterate hF 0 (x k₀))
    (by simpa using hx₀)
  -- the bound tends to `0`: `lgd(j; d₀, δ_{1/2}, q)` is geometric from the entry index on
  set d₀ := ‖x k₀ - xstar‖
  have hd₀ : 0 ≤ d₀ := norm_nonneg _
  have hlgd : Filter.Tendsto (fun j => linearGeometricDecay j d₀ h q) Filter.atTop (nhds 0) := by
    obtain ⟨N, A, hNA⟩ : ∃ N A, ∀ i, linearGeometricDecay (i + N) d₀ h q = A * q ^ i := by
      rcases le_or_gt d₀ h with hd | hd
      · exact ⟨0, d₀, linearGeometricDecay_of_le hh hq₀ hq₁ hd⟩
      refine ⟨linearGeometricDecay.entryIndex d₀ h q,
        linearGeometricDecay (linearGeometricDecay.entryIndex d₀ h q) d₀ h q, fun i => ?_⟩
      rw [linearGeometricDecay_eq_iterate hd₀ hh hq₀ hq₁, Function.iterate_add_apply,
        ← linearGeometricDecay_eq_iterate hd₀ hh hq₀ hq₁,
        ← linearGeometricDecay_eq_iterate (linearGeometricDecay_nonneg hd₀ hh hq₀ hq₁ _) hh hq₀
          hq₁, linearGeometricDecay_of_le hh hq₀ hq₁
          (linearGeometricDecay_entryIndex_mem_Ioc hh hq₁ hd).2]
    refine (Filter.tendsto_add_atTop_iff_nat N).1 ?_
    simpa [hNA] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁).const_mul A
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine (Filter.tendsto_add_atTop_iff_nat k₀).1
    (squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
      (hlgd.comp (Filter.tendsto_sub_atTop_nat (sInf {j : ℕ | κ * q ^ j ≤ 1}))))
  rw [add_comm, hx.eq_iterate hF]
  exact hbound j

/-- **Saturated decrease of the error without overshoot**: for the time-invariant system
`x⁺ = T(x)`, with `T` nonexpansive on a convex set `C` that it maps into itself and `x⋆ ∈ C`,
assume the local geometric estimate without overshoot, `‖y(j) - x⋆‖ ≤ qʲ ‖y(0) - x⋆‖`, along every
trajectory `y` on `[0, ∞)` starting in `C` within `δ > 0` of `x⋆`.  Then every trajectory `x` on
`[0, ∞)` starting in `C` satisfies
`‖x(k+1) - x⋆‖ - ‖x(k) - x⋆‖ ≤ -(1 - q) sat_δ(‖x(k) - x⋆‖)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.16 (ii),
equation (6.38). -/
@[blueprint "ctds:eq:discrete-linear-geometric-step"
  (title := "Saturated decrease of the error without overshoot")
  (statement := /-- Consider the time-invariant system $x(k+1) = T(x(k))$, with $C$ convex,
    $T(C) \subseteq C$ and $T$ nonexpansive on $C$, and let $x^\star \in C$.  Assume there are
    $q$ and $\delta > 0$ such that every trajectory $y$ on $[0, \infty)$
    (\cref{def:discreteSystem-isTrajectoryOn}) with $y(0) \in C$ and
    $\|y(0) - x^\star\| \le \delta$ satisfies the local geometric estimate with overshoot factor
    $\kappa = 1$,
    \[ \|y(j) - x^\star\| \le q^{j} \|y(0) - x^\star\|, \qquad j \in \mathbb{N}. \]
    Then every trajectory $x$ on $[0, \infty)$ with $x(0) \in C$ satisfies
    \[ \|x(k+1) - x^\star\| - \|x(k) - x^\star\| \le
      -(1 - q) \operatorname{sat}_{\delta}\bigl(\|x(k) - x^\star\|\bigr),
      \qquad k \in \mathbb{N} \]
    (\cref{ctds:ex:linear-exponential-decay:symmetric-saturation}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.16~(ii), equation~(6.38). -/)
  (proof := /-- Write $d(k) = \|x(k) - x^\star\|$; the trajectory stays in $C$, and
    $\operatorname{sat}_\delta(d) = \min\{d, \delta\}$
    (\cref{ctds:ex:linear-exponential-decay:i:saturation-nonneg}).  The shift
    $j \mapsto x(k + j)$ is the sequence of iterates of $x(k)$
    (\cref{lem:discreteSystem-isTrajectoryOn-eq-iterate}), a trajectory on $[0, \infty)$.  If
    $d(k) \le \delta$, the local estimate with $j = 1$ gives $d(k+1) \le q \, d(k)$.  If
    $d(k) > \delta$, the radial point $\widetilde{x} = x^\star + (\delta/d(k))(x(k) - x^\star)$
    is a convex combination of $x^\star$ and $x(k)$, so it lies in $C$ at distance $\delta$ from
    $x^\star$, and the local estimate with $j = 1$ gives
    $\|T(\widetilde{x}) - x^\star\| \le q \delta$.  The radial comparison
    (\cref{lem:discreteSystem-isContractingOn-radial-comparison}) on $[k, k + 1]$, against the
    iterates of $\widetilde{x}$ started at time $k$, gives
    \[ d(k + 1) \le d(k) - \delta + q \delta = d(k) - (1 - q) \delta. \] -/)]
theorem IsTrajectoryOn.norm_sub_succ_sub_norm_sub_le_of_norm_sub_le_pow_mul {x : ℕ → E}
    {q δ : ℝ}
    (hF : ∀ k x, s.F k x () = T x)
    (hT : LipschitzOnWith 1 T C)
    (hC_conv : Convex ℝ C)
    (hTC : MapsTo T C C)
    (hxstar : xstar ∈ C)
    (hδ : 0 < δ)
    (hloc : ∀ y : ℕ → E, s.IsTrajectoryOn (fun _ => ()) y (Ici 0) → y 0 ∈ C →
      ‖y 0 - xstar‖ ≤ δ → ∀ j : ℕ, ‖y j - xstar‖ ≤ q ^ j * ‖y 0 - xstar‖)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hx₀ : x 0 ∈ C) :
    ∀ k : ℕ, ‖x (k + 1) - xstar‖ - ‖x k - xstar‖ ≤
      -(1 - q) * symmetricSaturation δ ‖x k - xstar‖ := by
  intro k
  have h := IsTrajectoryOn.norm_sub_add_le_of_norm_sub_le_mul (f := fun j => q ^ j) hF hT hC_conv
    hTC hxstar hδ hloc hx hx₀ k 1
  rw [pow_one] at h
  rw [symmetricSaturation_of_nonneg (norm_nonneg _)]
  linarith

/-- **Linear–geometric convergence without overshoot**: under the hypotheses of
`DiscreteSystem.IsTrajectoryOn.norm_sub_succ_sub_norm_sub_le_of_norm_sub_le_pow_mul` with
`q ∈ [0, 1)`, every trajectory `x` on `[0, ∞)` starting in `C` satisfies
`‖x(k) - x⋆‖ ≤ lgd(k; ‖x(0) - x⋆‖, δ, q)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.16 (ii),
equation (6.39). -/
@[blueprint "ctds:eq:discrete-linear-geometric"
  (title := "Linear--geometric convergence without overshoot")
  (statement := /-- Under the hypotheses of \cref{ctds:eq:discrete-linear-geometric-step}, with
    $q \in [0, 1)$, every trajectory $x$ on $[0, \infty)$
    (\cref{def:discreteSystem-isTrajectoryOn}) with $x(0) \in C$ satisfies
    \[ \|x(k) - x^\star\| \le \operatorname{lgd}\bigl(k; \|x(0) - x^\star\|, \delta, q\bigr),
      \qquad k \in \mathbb{N} \]
    (\cref{ctds:def:linear-geometric-decay}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.16~(ii), equation~(6.39). -/)
  (proof := /-- The error $d(k) = \|x(k) - x^\star\|$ satisfies
    $d(k+1) - d(k) \le -(1 - q) \operatorname{sat}_\delta(d(k))$
    (\cref{ctds:eq:discrete-linear-geometric-step}).  The linear--geometric comparison
    (\cref{ctds:ex:linear-geometric-decay:i:comparison}) with $\ell_0 = d(0)$ and
    $\ell_1 = \delta$ gives the bound. -/)]
theorem IsTrajectoryOn.norm_sub_le_linearGeometricDecay_of_norm_sub_le_pow_mul {x : ℕ → E}
    {q δ : ℝ}
    (hF : ∀ k x, s.F k x () = T x)
    (hT : LipschitzOnWith 1 T C)
    (hC_conv : Convex ℝ C)
    (hTC : MapsTo T C C)
    (hxstar : xstar ∈ C)
    (hq₀ : 0 ≤ q)
    (hq₁ : q < 1)
    (hδ : 0 < δ)
    (hloc : ∀ y : ℕ → E, s.IsTrajectoryOn (fun _ => ()) y (Ici 0) → y 0 ∈ C →
      ‖y 0 - xstar‖ ≤ δ → ∀ j : ℕ, ‖y j - xstar‖ ≤ q ^ j * ‖y 0 - xstar‖)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hx₀ : x 0 ∈ C) :
    ∀ k : ℕ, ‖x k - xstar‖ ≤ linearGeometricDecay k ‖x 0 - xstar‖ δ q := by
  exact le_linearGeometricDecay_of_sub_le (d := fun k => ‖x k - xstar‖) (norm_nonneg _) hδ hq₀
    hq₁ le_rfl (IsTrajectoryOn.norm_sub_succ_sub_norm_sub_le_of_norm_sub_le_pow_mul hF hT hC_conv
      hTC hxstar hδ hloc hx hx₀)

end LinearGeometric

end DiscreteSystem

/-! ### The local geometric estimate from a local norm, discrete time -/

namespace DiscreteSystem

section DistinctNorms

open Metric Function

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : DiscreteSystem E Unit Y}
  {T : E → E} {C : Set E} {xstar : E}

/-- **Local geometric estimate with overshoot from a local norm**: for the time-invariant system
`x⁺ = T(x)`, with `T` nonexpansive on a set `C` that it maps into itself and a fixed point
`x⋆ ∈ C`, assume `T` is contractive with factor `q` on `C ∩ B̄(x⋆, δ)` in a second norm `N`,
`N(T(x) - T(z)) ≤ q N(x - z)`, where `‖z‖ ≤ κ_glb N(z)` and `N(z) ≤ κ_loc ‖z‖`.  Every trajectory
`y` on `[0, ∞)` starting in `C` within `δ` of `x⋆` satisfies
`‖y(j) - x⋆‖ ≤ min {1, κ_glb κ_loc qʲ} ‖y(0) - x⋆‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.6 (i). -/
@[blueprint "ctds:ex:mixed-norms-linear-geometric:i"
  (title := "Local geometric estimate with overshoot from a local norm")
  (statement := /-- Consider the time-invariant system $x(k+1) = T(x(k))$, with
    $T(C) \subseteq C$ and $T$ nonexpansive on $C$ in the norm $\|\cdot\|$ of the state space,
    and let $x^\star \in C$ with $T(x^\star) = x^\star$.  Let $N$ be a second norm on the state
    space (\cref{def:vectorNorm}), with
    \[ \|z\| \le \kappa_{\mathrm{glb}} N(z), \qquad N(z) \le \kappa_{\mathrm{loc}} \|z\| \]
    for every $z$, and assume $T$ is contractive with factor $q$ on
    $C \cap \bar B(x^\star, \delta)$ in $N$, the ball being in $\|\cdot\|$:
    \[ N\bigl(T(x) - T(z)\bigr) \le q \, N(x - z), \qquad
      x, z \in C \cap \bar B(x^\star, \delta). \]
    Then every trajectory $y$ on $[0, \infty)$ (\cref{def:discreteSystem-isTrajectoryOn}) with
    $y(0) \in C$ and $\|y(0) - x^\star\| \le \delta$ satisfies
    \[ \|y(j) - x^\star\| \le \min\{1, \kappa_{\mathrm{glb}} \kappa_{\mathrm{loc}} q^{j}\}
      \, \|y(0) - x^\star\|, \qquad j \in \mathbb{N}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.6~(i). -/)
  (proof := /-- Write $d(j) = \|y(j) - x^\star\|$.  The trajectory stays in $C$, since
    $T(C) \subseteq C$, and $d$ is nonincreasing (\cref{ctds:thm:discrete-monotonicity:iii}), so
    $d(j) \le d(0) \le \delta$: the trajectory stays in $C \cap \bar B(x^\star, \delta)$, which
    also contains $x^\star$.  As $y(j+1) - x^\star = T(y(j)) - T(x^\star)$, local contractivity
    gives $N(y(j+1) - x^\star) \le q \, N(y(j) - x^\star)$.  If $y(0) = x^\star$, both sides
    vanish.  Otherwise $N(y(0) - x^\star) > 0$, as $d(0) \le \kappa_{\mathrm{glb}} N(y(0) -
    x^\star)$, which forces $\kappa_{\mathrm{glb}} > 0$ and, by the step at $j = 0$, $q \ge 0$;
    by induction, $N(y(j) - x^\star) \le q^{j} N(y(0) - x^\star)$, and
    \[ d(j) \le \kappa_{\mathrm{glb}} N(y(j) - x^\star)
      \le \kappa_{\mathrm{glb}} q^{j} N(y(0) - x^\star)
      \le \kappa_{\mathrm{glb}} \kappa_{\mathrm{loc}} q^{j} d(0); \]
    together with $d(j) \le d(0)$ this is the bound. -/)]
theorem IsTrajectoryOn.norm_sub_le_min_one_mul_pow_mul_of_vectorNorm_sub_le {y : ℕ → E}
    {N : VectorNorm ℝ E} {q δ κglb κloc : ℝ}
    (hF : ∀ k x, s.F k x () = T x)
    (hT : LipschitzOnWith 1 T C)
    (hTC : MapsTo T C C)
    (hxstar : xstar ∈ C)
    (hfix : IsFixedPt T xstar)
    (hloc : ∀ x ∈ C ∩ closedBall xstar δ, ∀ z ∈ C ∩ closedBall xstar δ,
      N (T x - T z) ≤ q * N (x - z))
    (hκglb : ∀ z, ‖z‖ ≤ κglb * N z)
    (hκloc : ∀ z, N z ≤ κloc * ‖z‖)
    (hy : s.IsTrajectoryOn (fun _ => ()) y (Ici 0))
    (hy₀ : y 0 ∈ C)
    (hyδ : ‖y 0 - xstar‖ ≤ δ) :
    ∀ j : ℕ, ‖y j - xstar‖ ≤ min 1 (κglb * κloc * q ^ j) * ‖y 0 - xstar‖ := by
  have hyC := hy.mapsTo_of_mapsTo_vectorField
    (fun k _ => vectorField_eq_of_timeInvariant hF k ▸ hTC) hy₀
  -- the error is nonincreasing, so `y` stays in `C ∩ B̄(x⋆, δ)`
  have hanti (j : ℕ) : ‖y j - xstar‖ ≤ ‖y 0 - xstar‖ :=
    IsTrajectoryOn.antitoneOn_norm_sub_of_lipschitzOnWith (k₀ := 0) (k₁ := j) hF hT hxstar hfix
      (fun i _ => hy i (Nat.zero_le i)) (hyC.mono_left fun i _ => Nat.zero_le i)
      ⟨le_rfl, Nat.zero_le j⟩ ⟨Nat.zero_le j, le_rfl⟩ (Nat.zero_le j)
  -- one step contracts `N(y - x⋆)` by `q`, as `y(j + 1) - x⋆ = T(y(j)) - T(x⋆)`
  have hstep (j : ℕ) : N (y (j + 1) - xstar) ≤ q * N (y j - xstar) := by
    have := hloc (y j) ⟨hyC (Nat.zero_le j), by
      rw [mem_closedBall, dist_eq_norm]; exact (hanti j).trans hyδ⟩ xstar
      ⟨hxstar, mem_closedBall_self ((norm_nonneg _).trans hyδ)⟩
    rwa [hfix.eq, ← vectorField_eq_of_timeInvariant hF j, ← hy j (Nat.zero_le j)] at this
  intro j
  rcases eq_or_ne (y 0) xstar with h0 | h0
  · -- `y(0) = x⋆`: the error vanishes
    have : ‖y j - xstar‖ = 0 :=
      le_antisymm ((hanti j).trans_eq (by rw [h0, sub_self, norm_zero])) (norm_nonneg _)
    rw [this, h0, sub_self, norm_zero, mul_zero]
  -- `N(y(0) - x⋆) > 0`, hence `κ_glb > 0` and `q ≥ 0`
  have hd₀ : 0 < ‖y 0 - xstar‖ := norm_pos_iff.2 (sub_ne_zero.2 h0)
  have hN := apply_nonneg N (y 0 - xstar)
  have hglb := hκglb (y 0 - xstar)
  have hN₀ : 0 < N (y 0 - xstar) := lt_of_le_of_ne hN fun h => by
    rw [← h, mul_zero] at hglb; linarith
  have hκ : 0 < κglb := by nlinarith
  have hq : 0 ≤ q := by nlinarith [hstep 0, apply_nonneg N (y (0 + 1) - xstar)]
  have hgeom (j : ℕ) : N (y j - xstar) ≤ q ^ j * N (y 0 - xstar) := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc N (y (j + 1) - xstar) ≤ q * N (y j - xstar) := hstep j
        _ ≤ q * (q ^ j * N (y 0 - xstar)) := mul_le_mul_of_nonneg_left ih hq
        _ = q ^ (j + 1) * N (y 0 - xstar) := by ring
  rw [min_mul_of_nonneg _ _ hd₀.le, one_mul]
  refine le_min (hanti j) ?_
  calc ‖y j - xstar‖ ≤ κglb * N (y j - xstar) := hκglb _
    _ ≤ κglb * (q ^ j * N (y 0 - xstar)) := mul_le_mul_of_nonneg_left (hgeom j) hκ.le
    _ ≤ κglb * (q ^ j * (κloc * ‖y 0 - xstar‖)) := by
        gcongr
        exact hκloc _
    _ = κglb * κloc * q ^ j * ‖y 0 - xstar‖ := by ring

/-- **Overshoot factor from distinct norms, discrete time**: under the hypotheses of
`DiscreteSystem.IsTrajectoryOn.norm_sub_le_min_one_mul_pow_mul_of_vectorNorm_sub_le` (global
nonexpansivity in the norm of `E`, contractivity with factor `q` on `C ∩ B̄(x⋆, δ)` in a norm `N`,
`‖z‖ ≤ κ_glb N(z)`, `N(z) ≤ κ_loc ‖z‖`), the local geometric estimate holds in the norm of `E`
with overshoot factor `κ = κ_glb κ_loc`: every trajectory `y` on `[0, ∞)` starting in `C` within
`δ` of `x⋆` satisfies `‖y(j) - x⋆‖ ≤ κ qʲ ‖y(0) - x⋆‖`.  This is the hypothesis `hloc` of
`DiscreteSystem.IsTrajectoryOn.norm_sub_le_linearGeometricDecay_of_norm_sub_le_mul_pow_mul`,
with `1 ≤ κ` from `VectorNorm.one_le_mul_of_norm_le_mul`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.17 (ii). -/
@[blueprint "ctds:rem:discrete-convergence:ii"
  (title := "Overshoot factor from distinct norms, discrete time")
  (statement := /-- Under the hypotheses of \cref{ctds:ex:mixed-norms-linear-geometric:i} ($T$
    nonexpansive on $C$ in the norm $\|\cdot\|$ of the state space and contractive with factor
    $q$ on $C \cap \bar B(x^\star, \delta)$ in a norm $N$, with
    $\|z\| \le \kappa_{\mathrm{glb}} N(z)$ and $N(z) \le \kappa_{\mathrm{loc}} \|z\|$), every
    trajectory $y$ on $[0, \infty)$ (\cref{def:discreteSystem-isTrajectoryOn}) with
    $y(0) \in C$ and $\|y(0) - x^\star\| \le \delta$ satisfies the local geometric estimate
    \[ \|y(j) - x^\star\| \le \kappa q^{j} \|y(0) - x^\star\|, \qquad j \in \mathbb{N}, \]
    in $\|\cdot\|$, with overshoot factor $\kappa = \kappa_{\mathrm{glb}} \kappa_{\mathrm{loc}}$
    ($\kappa \ge 1$ by \cref{ctds:ex:mixed-norms-linear-decay:overshoot-factor}).  This is the
    hypothesis of \cref{ctds:thm:discrete-convergence:ii}.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~6.17~(ii). -/)
  (proof := /-- By \cref{ctds:ex:mixed-norms-linear-geometric:i}, since
    $\min\{1, \kappa q^{j}\} \le \kappa q^{j}$. -/)]
theorem norm_sub_le_mul_pow_mul_of_vectorNorm_sub_le {N : VectorNorm ℝ E} {q δ κglb κloc : ℝ}
    (hF : ∀ k x, s.F k x () = T x)
    (hT : LipschitzOnWith 1 T C)
    (hTC : MapsTo T C C)
    (hxstar : xstar ∈ C)
    (hfix : IsFixedPt T xstar)
    (hloc : ∀ x ∈ C ∩ closedBall xstar δ, ∀ z ∈ C ∩ closedBall xstar δ,
      N (T x - T z) ≤ q * N (x - z))
    (hκglb : ∀ z, ‖z‖ ≤ κglb * N z)
    (hκloc : ∀ z, N z ≤ κloc * ‖z‖) :
    ∀ y : ℕ → E, s.IsTrajectoryOn (fun _ => ()) y (Ici 0) → y 0 ∈ C →
      ‖y 0 - xstar‖ ≤ δ → ∀ j : ℕ, ‖y j - xstar‖ ≤ κglb * κloc * q ^ j * ‖y 0 - xstar‖ := by
  intro y hy hy₀ hyδ j
  calc ‖y j - xstar‖ ≤ min 1 (κglb * κloc * q ^ j) * ‖y 0 - xstar‖ :=
        IsTrajectoryOn.norm_sub_le_min_one_mul_pow_mul_of_vectorNorm_sub_le hF hT hTC hxstar hfix
          hloc hκglb hκloc hy hy₀ hyδ j
    _ ≤ κglb * κloc * q ^ j * ‖y 0 - xstar‖ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)

end DistinctNorms

end DiscreteSystem

/-! ### The optimal comparison factor, discrete time -/

section OptimalRoundLength

/-- **An optimal round length exists**: for `q ∈ [0, 1)`, the ratio `(1 - κ qᵐ) / (m (1 - q))`
attains its maximum over the integers `m ≥ 1` with `κ qᵐ < 1`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.6 (iii). -/
@[blueprint "ctds:ex:mixed-norms-linear-geometric:iii:exists"
  (title := "An optimal round length exists")
  (latexEnv := "lemma")
  (statement := /-- Let $q \in [0, 1)$ and $\kappa \in \mathbb{R}$.  The function
    \[ g(m) = \frac{1 - \kappa q^{m}}{m (1 - q)} \]
    attains its maximum on $S = \{m \in \mathbb{N} : m \ge 1, \ \kappa q^{m} < 1\}$: there is
    $m^\star \in S$ with $g(m) \le g(m^\star)$ for every $m \in S$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.6~(iii). -/)
  (proof := /-- Since $0 \le q < 1$, $\kappa q^{m} \to 0$, so $S$ contains some $m_0$, and
    $g(m_0) > 0$.  For $m \in S$, $0 < g(m) \le (1 + |\kappa|)/(m (1 - q))$, which is below
    $g(m_0)$ for all large $m$.  So the maximum of $g$ over the finite set of $m \in S$ below such
    a bound, which contains $m_0$, is the maximum over $S$. -/)]
theorem exists_optimal_round_length {κ q : ℝ}
    (hq₀ : 0 ≤ q)
    (hq₁ : q < 1) :
    ∃ mstar ∈ Ioi 0 ∩ {m : ℕ | κ * q ^ m < 1},
      IsMaxOn (fun m : ℕ => (1 - κ * q ^ m) / (m * (1 - q))) (Ioi 0 ∩ {m : ℕ | κ * q ^ m < 1})
        mstar := by
  classical
  set S := Ioi 0 ∩ {m : ℕ | κ * q ^ m < 1}
  set g := fun m : ℕ => (1 - κ * q ^ m) / (m * (1 - q))
  -- some `m₀ = n + 1` lies in `S`, as `qⁿ → 0`
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (|κ| + 1)) hq₁
  rw [lt_div_iff₀ (by positivity)] at hn
  have hqn := pow_nonneg hq₀ n
  have hm₀ : n + 1 ∈ S := by
    refine ⟨Nat.succ_pos n, ?_⟩
    change κ * q ^ (n + 1) < 1
    rw [pow_succ]
    nlinarith [mul_nonneg (sub_nonneg.2 (le_abs_self κ)) (mul_nonneg hqn hq₀),
      mul_nonneg (mul_nonneg (abs_nonneg κ) hqn) (sub_nonneg.2 hq₁.le)]
  have hg₀ : 0 < g (n + 1) := div_pos (sub_pos.2 hm₀.2)
    (mul_pos (Nat.cast_pos.2 (Nat.succ_pos n)) (sub_pos.2 hq₁))
  -- `g(m) ≤ (1 + |κ|)/(m (1 - q)) < g(m₀)` for `m ≥ M`: the maximum over `m < M + n + 2`
  obtain ⟨M, hM⟩ := exists_nat_gt ((1 + |κ|) / ((1 - q) * g (n + 1)))
  rw [div_lt_iff₀ (mul_pos (sub_pos.2 hq₁) hg₀)] at hM
  obtain ⟨mstar, hmem, hmax⟩ := Finset.exists_max_image
    ((Finset.range (M + n + 2)).filter (· ∈ S)) g
    ⟨n + 1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hm₀⟩⟩
  refine ⟨mstar, (Finset.mem_filter.1 hmem).2, isMaxOn_iff.2 fun m hm => ?_⟩
  by_cases hmM : m < M + n + 2
  · exact hmax m (Finset.mem_filter.2 ⟨Finset.mem_range.2 hmM, hm⟩)
  refine le_of_lt (lt_of_lt_of_le ?_
    (hmax (n + 1) (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hm₀⟩)))
  change (1 - κ * q ^ m) / (m * (1 - q)) < g (n + 1)
  rw [div_lt_iff₀ (mul_pos (Nat.cast_pos.2 hm.1) (sub_pos.2 hq₁))]
  have hMm : (M : ℝ) ≤ m := by exact_mod_cast (by omega : M ≤ m)
  nlinarith [neg_abs_le κ, pow_le_one₀ (n := m) hq₀ hq₁.le, pow_nonneg hq₀ m,
    mul_le_mul_of_nonneg_right hMm (mul_pos (sub_pos.2 hq₁) hg₀).le,
    mul_le_mul_of_nonneg_left (pow_le_one₀ (n := m) hq₀ hq₁.le) (abs_nonneg κ)]

/-- The round length of the comparison factor `κ qᵐ` is `m`, for `κ > 0` and `q ∈ (0, 1)`: as
`j ↦ κ qʲ` is strictly decreasing, `κ qʲ ≤ κ qᵐ` exactly when `j ≥ m`. -/
private lemma sInf_round_length_mul_pow {κ q : ℝ} {m : ℕ}
    (hκ : 0 < κ)
    (hq : q ∈ Ioo 0 1) :
    sInf {j : ℕ | κ * q ^ j ≤ κ * q ^ m} = m := by
  have hset : {j : ℕ | κ * q ^ j ≤ κ * q ^ m} = Ici m := by
    ext j
    change κ * q ^ j ≤ κ * q ^ m ↔ m ≤ j
    rw [mul_le_mul_iff_of_pos_left hκ, pow_le_pow_iff_right_of_lt_one₀ hq.1 hq.2]
  rw [hset, csInf_Ici]

/-- **The maximal discrete effective decay threshold**: for `δ ≥ 0`, `κ > 0` and `q ∈ (0, 1)`,
if `m⋆` maximizes `(1 - κ qᵐ) / (m (1 - q))` over the integers `m ≥ 1` with `κ qᵐ < 1`, then the
largest effective decay threshold `δ_ϑ = δ (1 - ϑ) / ((1 - q) m_ϑ)` over `ϑ ∈ (0, 1)` is
`δ (1 - κ q^{m⋆}) / (m⋆ (1 - q))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.6 (iii),
equation (6.87). -/
@[blueprint "ctds:ex:mixed-norms-linear-geometric:iii"
  (title := "The maximal discrete effective decay threshold")
  (latexEnv := "lemma")
  (statement := /-- Let $\delta \ge 0$, $\kappa > 0$ and $q \in (0, 1)$, and let $m^\star$
    maximize $g(m) = (1 - \kappa q^{m})/(m (1 - q))$ on
    $S = \{m \in \mathbb{N} : m \ge 1, \ \kappa q^{m} < 1\}$
    (\cref{ctds:ex:mixed-norms-linear-geometric:iii:exists}).  With the round length
    $m_\vartheta$ and the effective decay threshold $\delta_\vartheta$ of
    \cref{ctds:eq:discrete-overshoot-rounds},
    \[ \max_{\vartheta \in (0, 1)} \delta_\vartheta = \delta \, g(m^\star)
      = \delta \max_{m \in S} \frac{1 - \kappa q^{m}}{m (1 - q)}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.6~(iii), equation~(6.87). -/)
  (proof := /-- \emph{Attained.}  $\vartheta^\star = \kappa q^{m^\star}$ lies in $(0, 1)$ and
    $\delta_{\vartheta^\star} = \delta g(m^\star)$, since $j \mapsto \kappa q^{j}$ is strictly
    decreasing, so the round length of $\kappa q^{m^\star}$ is $m^\star$
    (as in \cref{ctds:ex:mixed-norms-linear-geometric:iii:value}).  \emph{Upper bound.}  Let
    $\vartheta \in (0, 1)$ and $m = m_\vartheta$.  If $m = 0$, $\delta_\vartheta = 0$.
    Otherwise $m$ lies in the set defining it, so $\kappa q^{m} \le \vartheta < 1$, $m \in S$,
    and, $\delta_\vartheta$ being for fixed $m$ decreasing in $\vartheta$,
    \[ \delta_\vartheta = \delta \, \frac{1 - \vartheta}{(1 - q) m}
      \le \delta \, \frac{1 - \kappa q^{m}}{m (1 - q)} = \delta g(m) \le \delta g(m^\star). \]
    -/)]
theorem isGreatest_discrete_effective_decay_threshold {δ κ q : ℝ} {mstar : ℕ}
    (hδ : 0 ≤ δ)
    (hκ : 0 < κ)
    (hq : q ∈ Ioo 0 1)
    (hmstar : mstar ∈ Ioi 0 ∩ {m : ℕ | κ * q ^ m < 1})
    (hmax : IsMaxOn (fun m : ℕ => (1 - κ * q ^ m) / (m * (1 - q)))
      (Ioi 0 ∩ {m : ℕ | κ * q ^ m < 1}) mstar) :
    IsGreatest ((fun ϑ => δ * (1 - ϑ) / ((1 - q) * ((sInf {j : ℕ | κ * q ^ j ≤ ϑ} : ℕ) : ℝ))) ''
      Ioo 0 1) (δ * ((1 - κ * q ^ mstar) / (mstar * (1 - q)))) := by
  obtain ⟨hq₀, hq₁⟩ := hq
  have hg : 0 ≤ (1 - κ * q ^ mstar) / (mstar * (1 - q)) :=
    div_nonneg (sub_pos.2 hmstar.2).le (mul_nonneg (Nat.cast_nonneg _) (sub_pos.2 hq₁).le)
  -- attained at `ϑ⋆ = κ q^{m⋆}`
  refine ⟨⟨κ * q ^ mstar, ⟨by positivity, hmstar.2⟩, ?_⟩, ?_⟩
  · dsimp only
    rw [sInf_round_length_mul_pow hκ ⟨hq₀, hq₁⟩, mul_div_assoc, mul_comm (1 - q)]
  -- an upper bound: `δ_ϑ ≤ δ g(m_ϑ) ≤ δ g(m⋆)`
  rintro _ ⟨ϑ, ⟨hϑ₀, hϑ₁⟩, rfl⟩
  dsimp only
  set m := sInf {j : ℕ | κ * q ^ j ≤ ϑ}
  rcases Nat.eq_zero_or_pos m with hm | hm
  · rw [hm, Nat.cast_zero, mul_zero, div_zero]
    exact mul_nonneg hδ hg
  have hmem : κ * q ^ m ≤ ϑ := Nat.sInf_mem (Nat.nonempty_of_pos_sInf hm)
  calc δ * (1 - ϑ) / ((1 - q) * m) = δ * ((1 - ϑ) / (m * (1 - q))) := by
        rw [mul_div_assoc, mul_comm (1 - q)]
    _ ≤ δ * ((1 - κ * q ^ m) / (m * (1 - q))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith)
          (mul_nonneg (Nat.cast_nonneg _) (sub_pos.2 hq₁).le)) hδ
    _ ≤ δ * ((1 - κ * q ^ mstar) / (mstar * (1 - q))) :=
        mul_le_mul_of_nonneg_left (isMaxOn_iff.1 hmax m ⟨hm, hmem.trans_lt hϑ₁⟩) hδ

/-- **The comparison factor `κ qᵐ` has round length `m`**: for `κ > 0` and `q ∈ (0, 1)`, the
effective decay threshold at `ϑ = κ qᵐ` is `δ (1 - κ qᵐ) / (m (1 - q))`.  With
`isGreatest_discrete_effective_decay_threshold`, `ϑ⋆ = κ q^{m⋆}` is an optimal comparison factor
for every maximizing integer `m⋆`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.6 (iii). -/
@[blueprint "ctds:ex:mixed-norms-linear-geometric:iii:value"
  (title := "The effective decay threshold at an optimal comparison factor")
  (latexEnv := "lemma")
  (statement := /-- Let $\kappa > 0$, $q \in (0, 1)$ and $m \in \mathbb{N}$.  The comparison
    factor $\vartheta = \kappa q^{m}$ has round length $m_\vartheta = m$, so its effective decay
    threshold (\cref{ctds:eq:discrete-overshoot-rounds}) is
    \[ \delta_{\kappa q^{m}} = \delta \, \frac{1 - \kappa q^{m}}{m (1 - q)} \]
    (both sides $0$ for $m = 0$).  With \cref{ctds:ex:mixed-norms-linear-geometric:iii}, for a
    maximizing integer $m^\star$ the comparison factor $\vartheta^\star = \kappa q^{m^\star}$ is
    optimal.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.6~(iii). -/)
  (proof := /-- Since $\kappa > 0$ and $0 < q < 1$, $j \mapsto \kappa q^{j}$ is strictly
    decreasing, so $\kappa q^{j} \le \kappa q^{m}$ exactly when $j \ge m$, and the least such
    $j$ is $m$.  Substitute. -/)]
theorem discrete_effective_decay_threshold_round_eq {δ κ q : ℝ} {m : ℕ}
    (hκ : 0 < κ)
    (hq : q ∈ Ioo 0 1) :
    δ * (1 - κ * q ^ m) / ((1 - q) * ((sInf {j : ℕ | κ * q ^ j ≤ κ * q ^ m} : ℕ) : ℝ)) =
      δ * ((1 - κ * q ^ m) / (m * (1 - q))) := by
  rw [sInf_round_length_mul_pow hκ hq, mul_div_assoc, mul_comm (1 - q)]

/-- **Without overshoot the optimal round length is one**: for `κ = 1` and `q ∈ [0, 1)`, the
ratio `(1 - qᵐ) / (m (1 - q))`, the average of `1, q, …, q^{m-1}`, is below its value `1` at
`m = 1` for every `m ≥ 2`.  So, for `q ∈ (0, 1)`, `m⋆ = 1` is the only maximizing integer,
`ϑ⋆ = q`, and `δ_{ϑ⋆} = δ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.6 (iii). -/
@[blueprint "ctds:ex:mixed-norms-linear-geometric:iii:no-overshoot"
  (title := "Without overshoot the optimal round length is one")
  (latexEnv := "lemma")
  (statement := /-- Let $\kappa = 1$ and $q \in [0, 1)$.  For every integer $m \ge 2$,
    \[ \frac{1 - q^{m}}{m (1 - q)} < 1, \]
    the value at $m = 1$.  So, for $q \in (0, 1)$, $m^\star = 1$ is the only maximizing integer in
    \cref{ctds:ex:mixed-norms-linear-geometric:iii}, $\vartheta^\star = q$, and
    $\delta_{\vartheta^\star} = \delta$ (\cref{ctds:ex:mixed-norms-linear-geometric:iii:value}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.6~(iii). -/)
  (proof := /-- $1 - q^{m} = (1 - q)(1 + q + \dots + q^{m-1})$, and $q^{\ell} < 1$ for
    $\ell \ge 1$, so $1 + q + \dots + q^{m-1} < m$ for $m \ge 2$; divide by
    $m (1 - q) > 0$. -/)]
theorem discrete_effective_decay_threshold_ratio_lt_one {q : ℝ} {m : ℕ}
    (hq₀ : 0 ≤ q)
    (hq₁ : q < 1)
    (hm : 1 < m) :
    (1 - q ^ m) / (m * (1 - q)) < 1 := by
  -- `1 + q + ⋯ + q^{m-1} < m`, as `qˡ ≤ 1` for every `ℓ` and `q¹ < 1`
  have hsum : ∑ i ∈ Finset.range m, q ^ i < ∑ i ∈ Finset.range m, (1 : ℝ) :=
    Finset.sum_lt_sum (fun i _ => pow_le_one₀ hq₀ hq₁.le)
      ⟨1, Finset.mem_range.2 hm, by simpa using hq₁⟩
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
  -- `1 - qᵐ = (1 - q)(1 + q + ⋯ + q^{m-1})`
  rw [div_lt_one (mul_pos (Nat.cast_pos.2 (by omega)) (sub_pos.2 hq₁)), ← geom_sum_mul_neg]
  exact mul_lt_mul_of_pos_right hsum (sub_pos.2 hq₁)

end OptimalRoundLength

/-! ### The Jacobian test for the local geometric estimate -/

namespace DiscreteSystem

section LocalJacobian

open Metric Function
open scoped NNReal

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : DiscreteSystem E Unit Y}
  {T : E → E} {C : Set E} {xstar : E}

/-- **The Jacobian test for the local geometric estimate**: for the time-invariant system
`x⁺ = T(x)` on a finite-dimensional real normed space and a fixed point `x⋆`, if `T` is
continuously differentiable near `x⋆` and the matrix of `DT(x⋆)` in a basis `b` has spectral
radius `ρ < 1`, then there are `q ∈ [0, 1)`, `δ > 0` and `κ ≥ 1` such that every trajectory `y`
on `[0, ∞)` starting within `δ` of `x⋆` satisfies `‖y(j) - x⋆‖ ≤ κ qʲ ‖y(0) - x⋆‖`: for every
set `C`, the hypothesis `hloc` of
`DiscreteSystem.IsTrajectoryOn.norm_sub_le_linearGeometricDecay_of_norm_sub_le_mul_pow_mul`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.17 (ii). -/
@[blueprint "ctds:rem:discrete-convergence:ii:jacobian"
  (title := "The Jacobian test for the local geometric estimate")
  (statement := /-- Consider the time-invariant system $x(k+1) = T(x(k))$ on a
    finite-dimensional real normed space $E$, and let $T(x^\star) = x^\star$.  If $T$ is
    continuously differentiable near $x^\star$ and the matrix of $DT(x^\star)$ in a basis of $E$
    has spectral radius $\rho(DT(x^\star)) < 1$ (\cref{ctds:sec:spectral:spectral-radius}), then
    there are $q \in [0, 1)$, $\delta > 0$ and $\kappa \ge 1$ such that every trajectory $y$ on
    $[0, \infty)$ (\cref{def:discreteSystem-isTrajectoryOn}) with
    $\|y(0) - x^\star\| \le \delta$ satisfies
    \[ \|y(j) - x^\star\| \le \kappa q^{j} \|y(0) - x^\star\|, \qquad j \in \mathbb{N}, \]
    the hypothesis of \cref{ctds:thm:discrete-convergence:ii} for every set $C$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~6.17~(ii). -/)
  (proof := /-- Let $A$ be the matrix of $DT(x^\star)$ in the basis $b$.  As $\rho(A) < 1$,
    $A$ is Schur (\cref{ctds:sec:spectral:isSchur-iff}), so there is $S \succ 0$ with
    $S - A^\top S A \succ 0$ (\cref{thm:isSchur-iff-exists-posDef-discreteLyapunovResidual}).
    In the weighted Euclidean norm $N_0(z) = \sqrt{z^\top S z}$
    (\cref{def:vectorNorm-weightedEuclidean}) the induced norm of $A$ is below $1$: it is the
    largest value of $\sqrt{z^\top A^\top S A z}$ over $z^\top S z = 1$
    (\cref{ctds:eq:norm2:quadratic}), and $z^\top A^\top S A z < z^\top S z$ for $z \ne 0$
    (on $\mathbb{R}^0$ it is $0$).  Let $\varphi(x) = [x]_b$ be the coordinates of $x$ in $b$,
    with values in $\mathbb{R}^n$ carrying $N_0$ (\cref{def:withVectorNorm}), a linear
    homeomorphism (\cref{def:withVectorNorm-continuousLinearEquiv}).  Read through $\varphi$,
    $G = \varphi \circ T \circ \varphi^{-1}$ fixes $\varphi(x^\star)$ and is strictly
    differentiable there, $T$ being continuously differentiable at $x^\star$, with derivative
    $\varphi \, DT(x^\star) \, \varphi^{-1} : u \mapsto A u$, of operator norm at most
    $\|A\|_{N_0} < 1$.  Fix $q$ strictly between that operator norm and $1$; strict
    differentiability gives $r > 0$ such that $G$ is $q$-Lipschitz on the ball of radius $r$
    about $\varphi(x^\star)$.  With $\delta = r / (2 (\|\varphi\| + 1))$, a trajectory with
    $\|y(0) - x^\star\| \le \delta$ has $N_0(\varphi(y(0)) - \varphi(x^\star)) < r$, and, as
    $\varphi(y(j+1)) = G(\varphi(y(j)))$, by induction
    \[ N_0\bigl(\varphi(y(j)) - \varphi(x^\star)\bigr)
      \le q^{j} N_0\bigl(\varphi(y(0)) - \varphi(x^\star)\bigr) < r. \]
    Hence $\|y(j) - x^\star\| \le \|\varphi^{-1}\| \, \|\varphi\| \, q^{j} \|y(0) - x^\star\|$,
    which is the estimate with $\kappa = \max\{1, \|\varphi^{-1}\| \, \|\varphi\|\}$. -/)]
theorem exists_norm_sub_le_mul_pow_mul_of_realSpectralRadius_lt_one [FiniteDimensional ℝ E]
    {n : Type*} [Fintype n] [DecidableEq n] (b : Module.Basis n ℝ E)
    (hF : ∀ k x, s.F k x () = T x)
    (hfix : IsFixedPt T xstar)
    (hT₁ : ContDiffAt ℝ 1 T xstar)
    (hρ : (LinearMap.toMatrix b b (fderiv ℝ T xstar)).realSpectralRadius < 1) :
    ∃ q ∈ Ico (0 : ℝ) 1, ∃ δ > 0, ∃ κ ≥ 1, ∀ y : ℕ → E,
      s.IsTrajectoryOn (fun _ => ()) y (Ici 0) → ‖y 0 - xstar‖ ≤ δ →
      ∀ j : ℕ, ‖y j - xstar‖ ≤ κ * q ^ j * ‖y 0 - xstar‖ := by
  set A := LinearMap.toMatrix b b (fderiv ℝ T xstar)
  -- a discrete Lyapunov certificate `S ≻ 0`, `S - Aᵀ S A ≻ 0`, as `A` is Schur
  obtain ⟨S, hS, hres⟩ := (LinearSystems.isSchur_iff_exists_posDef_discreteLyapunovResidual A).1
    ((Matrix.isSchur_iff_realSpectralRadius_lt_one A).2 hρ)
  set N₀ := VectorNorm.weightedEuclidean hS
  -- the induced norm of `A` in `N₀(z) = √(zᵀ S z)` is less than one
  have hA : N₀.opNorm A < 1 := by
    rcases isEmpty_or_nonempty n with hn | hn
    · rw [VectorNorm.opNorm_of_isEmpty]
      exact one_pos
    obtain ⟨⟨z, hz1, hzA⟩, -⟩ := Matrix.opNorm_weightedEuclidean_isGreatest_quadratic hS A
    have hz : z ≠ 0 := by
      rintro rfl
      simp at hz1
    have h := hres.dotProduct_mulVec_pos hz
    simp only [star_trivial, neg_sub, Matrix.sub_mulVec, dotProduct_sub] at h
    rw [← hzA, Real.sqrt_lt' one_pos]
    simp only [mem_ofPred_eq] at hz1
    linarith
  -- the coordinates `φ(x) = [x]_b`, read in `N₀`
  set φ : E ≃L[ℝ] WithVectorNorm N₀ :=
    b.equivFun.toContinuousLinearEquiv.trans (WithVectorNorm.continuousLinearEquiv N₀)
  have hφ (x : E) : φ x = WithVectorNorm.of N₀ (b.equivFun x) := rfl
  -- `G = φ ∘ T ∘ φ⁻¹` is strictly differentiable at `φ(x⋆)`, with derivative `A` read in `N₀`
  set D : WithVectorNorm N₀ →L[ℝ] WithVectorNorm N₀ :=
    (φ : E →L[ℝ] WithVectorNorm N₀).comp ((fderiv ℝ T xstar).comp
      (φ.symm : WithVectorNorm N₀ →L[ℝ] E))
  have hG : HasStrictFDerivAt (fun u => φ (T (φ.symm u))) D (φ xstar) := by
    have hT' : HasStrictFDerivAt T (fderiv ℝ T xstar) (φ.symm (φ xstar)) := by
      rw [φ.symm_apply_apply]
      exact hT₁.hasStrictFDerivAt (hT₁.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
    exact φ.hasStrictFDerivAt.comp _ (hT'.comp _ φ.symm.hasStrictFDerivAt)
  have hD : ‖D‖ ≤ N₀.opNorm A := by
    refine D.opNorm_le_bound (VectorNorm.opNorm_nonneg _ _) fun u => ?_
    -- `[DT(x⋆) (b-combination of u)]_b = A u`
    have hmat : b.equivFun (fderiv ℝ T xstar (b.equivFun.symm u.vec)) = A.mulVec u.vec := by
      conv_rhs => rw [← b.equivFun.apply_symm_apply u.vec]
      rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply,
        LinearMap.toMatrix_mulVec_repr]
      rfl
    change N₀ (b.equivFun (fderiv ℝ T xstar (b.equivFun.symm u.vec))) ≤ N₀.opNorm A * N₀ u.vec
    rw [hmat]
    exact N₀.le_opNorm A u.vec
  -- `G` is `q`-Lipschitz near `φ(x⋆)`, with `q = (‖D‖ + 1)/2 < 1`
  set q := (‖D‖ + 1) / 2 with hq
  have hq₀ : 0 ≤ q := by positivity
  have hq₁ : q < 1 := by linarith [hD, hA]
  obtain ⟨U, hU, hGU⟩ := hG.exists_lipschitzOnWith_of_nnNorm_lt ⟨q, hq₀⟩
    (by change ‖D‖ < q; linarith [hD, hA])
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  set cφ := ‖(φ : E →L[ℝ] WithVectorNorm N₀)‖
  set cφ' := ‖(φ.symm : WithVectorNorm N₀ →L[ℝ] E)‖
  refine ⟨q, ⟨hq₀, hq₁⟩, r / (2 * (cφ + 1)), by positivity, max 1 (cφ' * cφ), le_max_left _ _,
    fun y hy hyδ j => ?_⟩
  -- the error in `N₀`, `e(j) = ‖φ(y(j)) - φ(x⋆)‖`, starts below `r`
  have he₀ : ‖φ (y 0) - φ xstar‖ < r := by
    calc ‖φ (y 0) - φ xstar‖ = ‖(φ : E →L[ℝ] WithVectorNorm N₀) (y 0 - xstar)‖ := by
          rw [ContinuousLinearEquiv.coe_coe, map_sub]
      _ ≤ cφ * ‖y 0 - xstar‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ cφ * (r / (2 * (cφ + 1))) := by gcongr
      _ < r := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg (φ : E →L[ℝ] WithVectorNorm N₀)]
  -- `e(j) ≤ qʲ e(0)`, by induction: the trajectory stays in the ball, where `G` contracts
  have hgeom (j : ℕ) : ‖φ (y j) - φ xstar‖ ≤ q ^ j * ‖φ (y 0) - φ xstar‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hball (u) (hu : ‖u - φ xstar‖ < r) : u ∈ U :=
        hrU (by rw [Metric.mem_ball, dist_eq_norm]; exact hu)
      have hyj : ‖φ (y j) - φ xstar‖ < r := ih.trans_lt (lt_of_le_of_lt
        (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hq₀ hq₁.le)) he₀)
      have hstep := hGU.norm_sub_le (hball _ hyj) (hball (φ xstar) (by simpa using hr))
      simp only [φ.symm_apply_apply, hfix.eq] at hstep
      rw [hy j (Nat.zero_le j), vectorField_eq_of_timeInvariant hF, pow_succ]
      calc ‖φ (T (y j)) - φ xstar‖ ≤ q * ‖φ (y j) - φ xstar‖ := hstep
        _ ≤ q * (q ^ j * ‖φ (y 0) - φ xstar‖) := mul_le_mul_of_nonneg_left ih hq₀
        _ = q ^ j * q * ‖φ (y 0) - φ xstar‖ := by ring
  -- back to the norm of `E`
  calc ‖y j - xstar‖ = ‖(φ.symm : WithVectorNorm N₀ →L[ℝ] E) (φ (y j) - φ xstar)‖ := by
        rw [ContinuousLinearEquiv.coe_coe, map_sub, φ.symm_apply_apply, φ.symm_apply_apply]
    _ ≤ cφ' * (q ^ j * ‖φ (y 0) - φ xstar‖) :=
        (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hgeom j)
    _ ≤ cφ' * (q ^ j * (cφ * ‖y 0 - xstar‖)) := by
        gcongr
        rw [← map_sub, ← ContinuousLinearEquiv.coe_coe]
        exact ContinuousLinearMap.le_opNorm _ _
    _ = cφ' * cφ * q ^ j * ‖y 0 - xstar‖ := by ring
    _ ≤ max 1 (cφ' * cφ) * q ^ j * ‖y 0 - xstar‖ := by gcongr; exact le_max_right _ _

/-- **No overshoot when the local norm is the global norm, discrete time**: for the
time-invariant system `x⁺ = T(x)`, with `T` nonexpansive on a set `C` that it maps into itself
and a fixed point `x⋆ ∈ C`, if `T` is `q`-Lipschitz on `C ∩ B̄(x⋆, δ)` in the same norm, then every
trajectory `y` on `[0, ∞)` starting in `C` within `δ` of `x⋆` satisfies
`‖y(j) - x⋆‖ ≤ qʲ ‖y(0) - x⋆‖`, the local geometric estimate with overshoot factor `κ = 1`: the
hypothesis `hloc` of
`DiscreteSystem.IsTrajectoryOn.norm_sub_succ_sub_norm_sub_le_of_norm_sub_le_pow_mul` and
`DiscreteSystem.IsTrajectoryOn.norm_sub_le_linearGeometricDecay_of_norm_sub_le_pow_mul`.  If `T`
is continuously differentiable at `x⋆` with `‖DT(x⋆)‖ < 1`, Mathlib's
`ContDiffAt.exists_lipschitzOnWith_of_nnNorm_lt` gives such `q < 1` and `δ > 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.17 (ii). -/
@[blueprint "ctds:rem:discrete-convergence:ii:no-overshoot"
  (title := "No overshoot when the local norm is the global norm, discrete time")
  (statement := /-- Consider the time-invariant system $x(k+1) = T(x(k))$, with
    $T(C) \subseteq C$ and $T$ nonexpansive on $C$, and let $x^\star \in C$ with
    $T(x^\star) = x^\star$.  If $T$ is Lipschitz with constant $q$ on
    $C \cap \bar B(x^\star, \delta)$ in the same norm, then every trajectory $y$ on
    $[0, \infty)$ (\cref{def:discreteSystem-isTrajectoryOn}) with $y(0) \in C$ and
    $\|y(0) - x^\star\| \le \delta$ satisfies the local geometric estimate with overshoot factor
    $\kappa = 1$,
    \[ \|y(j) - x^\star\| \le q^{j} \|y(0) - x^\star\|, \qquad j \in \mathbb{N}, \]
    the hypothesis of \cref{ctds:eq:discrete-linear-geometric-step} and
    \cref{ctds:eq:discrete-linear-geometric}.  Such $q < 1$ and $\delta > 0$ exist when $T$ is
    continuously differentiable at $x^\star$ with $\|DT(x^\star)\| < 1$, by the mean value
    inequality.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~6.17~(ii). -/)
  (proof := /-- Apply \cref{ctds:ex:mixed-norms-linear-geometric:i} with $N$ the norm of the
    state space (\cref{def:vectorNorm-induced}) and
    $\kappa_{\mathrm{glb}} = \kappa_{\mathrm{loc}} = 1$; the Lipschitz bound is its local
    contractivity in $N$.  Then $\min\{1, q^{j}\} \le q^{j}$. -/)]
theorem norm_sub_le_pow_mul_of_lipschitzOnWith {q : ℝ≥0} {δ : ℝ}
    (hF : ∀ k x, s.F k x () = T x)
    (hT : LipschitzOnWith 1 T C)
    (hTC : MapsTo T C C)
    (hxstar : xstar ∈ C)
    (hfix : IsFixedPt T xstar)
    (hT_loc : LipschitzOnWith q T (C ∩ closedBall xstar δ)) :
    ∀ y : ℕ → E, s.IsTrajectoryOn (fun _ => ()) y (Ici 0) → y 0 ∈ C →
      ‖y 0 - xstar‖ ≤ δ → ∀ j : ℕ, ‖y j - xstar‖ ≤ (q : ℝ) ^ j * ‖y 0 - xstar‖ := by
  intro y hy hy₀ hyδ j
  -- the norm of `E` as the local norm, with `κ_glb = κ_loc = 1`
  calc ‖y j - xstar‖ ≤ min 1 (1 * 1 * (q : ℝ) ^ j) * ‖y 0 - xstar‖ :=
        IsTrajectoryOn.norm_sub_le_min_one_mul_pow_mul_of_vectorNorm_sub_le
          (N := VectorNorm.induced (LinearEquiv.refl ℝ E)) hF hT hTC hxstar hfix
          (fun x hx z hz => by simpa using hT_loc.norm_sub_le hx hz) (fun z => by simp)
          (fun z => by simp) hy hy₀ hyδ j
    _ ≤ (q : ℝ) ^ j * ‖y 0 - xstar‖ := by
        rw [one_mul, one_mul]
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)

/-- **The error is a global Lyapunov function without overshoot, discrete time**: under the
hypotheses of `DiscreteSystem.IsTrajectoryOn.norm_sub_succ_sub_norm_sub_le_of_norm_sub_le_pow_mul`
with `q < 1`, along every trajectory `x` on `[0, ∞)` starting in `C` the error decreases strictly
off `x⋆`: `‖x(k+1) - x⋆‖ < ‖x(k) - x⋆‖` whenever `x(k) ≠ x⋆`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.17 (ii). -/
@[blueprint "ctds:rem:discrete-convergence:ii:lyapunov-error"
  (title := "The error is a global Lyapunov function without overshoot, discrete time")
  (statement := /-- Under the hypotheses of \cref{ctds:eq:discrete-linear-geometric-step}, with
    $q < 1$, every trajectory $x$ on $[0, \infty)$ (\cref{def:discreteSystem-isTrajectoryOn})
    with $x(0) \in C$ satisfies
    \[ \|x(k+1) - x^\star\| < \|x(k) - x^\star\| \qquad \text{whenever } x(k) \ne x^\star: \]
    the error function $V_{x^\star}(x) = \|x - x^\star\|$, positive definite about $x^\star$,
    decreases strictly along every trajectory in $C$ away from $x^\star$, the decrease condition
    of a global Lyapunov function.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~6.17~(ii). -/)
  (proof := /-- Write $d(k) = \|x(k) - x^\star\|$.  By
    \cref{ctds:eq:discrete-linear-geometric-step},
    $d(k+1) - d(k) \le -(1 - q) \operatorname{sat}_\delta(d(k))$.  If $x(k) \ne x^\star$, then
    $d(k) > 0$ and $\operatorname{sat}_\delta(d(k)) = \min\{d(k), \delta\} > 0$
    (\cref{ctds:ex:linear-exponential-decay:i:saturation-nonneg}), so the right-hand side is
    negative. -/)]
theorem IsTrajectoryOn.norm_sub_succ_lt_of_norm_sub_le_pow_mul {x : ℕ → E} {q δ : ℝ}
    (hF : ∀ k x, s.F k x () = T x)
    (hT : LipschitzOnWith 1 T C)
    (hC_conv : Convex ℝ C)
    (hTC : MapsTo T C C)
    (hxstar : xstar ∈ C)
    (hq₁ : q < 1)
    (hδ : 0 < δ)
    (hloc : ∀ y : ℕ → E, s.IsTrajectoryOn (fun _ => ()) y (Ici 0) → y 0 ∈ C →
      ‖y 0 - xstar‖ ≤ δ → ∀ j : ℕ, ‖y j - xstar‖ ≤ q ^ j * ‖y 0 - xstar‖)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hx₀ : x 0 ∈ C) :
    ∀ k : ℕ, x k ≠ xstar → ‖x (k + 1) - xstar‖ < ‖x k - xstar‖ := by
  intro k hk
  have h := IsTrajectoryOn.norm_sub_succ_sub_norm_sub_le_of_norm_sub_le_pow_mul hF hT hC_conv hTC
    hxstar hδ hloc hx hx₀ k
  rw [symmetricSaturation_of_nonneg (norm_nonneg _)] at h
  -- `sat_δ(d(k)) = min {d(k), δ} > 0` off `x⋆`
  have hmin : 0 < min ‖x k - xstar‖ δ := lt_min (norm_pos_iff.2 (sub_ne_zero.2 hk)) hδ
  nlinarith [mul_pos (sub_pos.2 hq₁) hmin]

omit [NormedSpace ℝ E] in
/-- **The residual is a local Lyapunov function without overshoot**: for the time-invariant
system `x⁺ = T(x)`, with `T` nonexpansive on a set `C` that it maps into itself and a fixed point
`x⋆ ∈ C`, if `T` is `q`-Lipschitz on `C ∩ B̄(x⋆, δ)`, then along every trajectory `x` on `[0, ∞)`
starting in `C` within `δ` of `x⋆` the residual decays geometrically:
`‖T(x(k)) - x(k)‖ ≤ q^{k-σ} ‖T(x(σ)) - x(σ)‖` for `σ ≤ k`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.17 (ii). -/
@[blueprint "ctds:rem:discrete-convergence:ii:lyapunov-residual"
  (title := "The residual is a local Lyapunov function without overshoot")
  (statement := /-- Consider the time-invariant system $x(k+1) = T(x(k))$, with
    $T(C) \subseteq C$ and $T$ nonexpansive on $C$, and let $x^\star \in C$ with
    $T(x^\star) = x^\star$.  If $T$ is Lipschitz with constant $q$ on
    $C \cap \bar B(x^\star, \delta)$, then every trajectory $x$ on $[0, \infty)$
    (\cref{def:discreteSystem-isTrajectoryOn}) with $x(0) \in C$ and
    $\|x(0) - x^\star\| \le \delta$ satisfies, for the residual $V_T(x) = \|T(x) - x\|$,
    \[ V_T\bigl(x(k)\bigr) \le q^{k - \sigma} \, V_T\bigl(x(\sigma)\bigr),
      \qquad 0 \le \sigma \le k: \]
    the decrease condition of a local Lyapunov function.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~6.17~(ii). -/)
  (proof := /-- The trajectory stays in $C$, since $T(C) \subseteq C$, and its error to
    $x^\star$ is nonincreasing (\cref{ctds:thm:discrete-monotonicity:iii}), so it stays in
    $C \cap \bar B(x^\star, \delta)$.  For every $i$, $x(i+1) = T(x(i))$ and both points lie in
    that set, so
    \[ V_T\bigl(x(i+1)\bigr) = \|T(x(i+1)) - T(x(i))\| \le q \, \|x(i+1) - x(i)\|
      = q \, V_T\bigl(x(i)\bigr). \]
    Induct on $k - \sigma$. -/)]
theorem IsTrajectoryOn.norm_apply_sub_le_pow_mul_of_lipschitzOnWith {x : ℕ → E} {q : ℝ≥0}
    {δ : ℝ}
    (hF : ∀ k x, s.F k x () = T x)
    (hT : LipschitzOnWith 1 T C)
    (hTC : MapsTo T C C)
    (hxstar : xstar ∈ C)
    (hfix : IsFixedPt T xstar)
    (hT_loc : LipschitzOnWith q T (C ∩ closedBall xstar δ))
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hx₀ : x 0 ∈ C)
    (hxδ : ‖x 0 - xstar‖ ≤ δ) :
    ∀ k : ℕ, ∀ σ ≤ k, ‖T (x k) - x k‖ ≤ (q : ℝ) ^ (k - σ) * ‖T (x σ) - x σ‖ := by
  -- the trajectory stays in `C`, and in `B̄(x⋆, δ)` as its error is nonincreasing
  have hxC := hx.mapsTo_of_mapsTo_vectorField
    (fun k _ => vectorField_eq_of_timeInvariant hF k ▸ hTC) hx₀
  have hxB (i : ℕ) : x i ∈ C ∩ closedBall xstar δ := by
    refine ⟨hxC (Nat.zero_le i), ?_⟩
    rw [mem_closedBall, dist_eq_norm]
    exact (IsTrajectoryOn.antitoneOn_norm_sub_of_lipschitzOnWith (k₀ := 0) (k₁ := i) hF hT hxstar
      hfix (fun j _ => hx j (Nat.zero_le j)) (hxC.mono_left fun j _ => Nat.zero_le j)
      ⟨le_rfl, Nat.zero_le i⟩ ⟨Nat.zero_le i, le_rfl⟩ (Nat.zero_le i)).trans hxδ
  -- one step: `V_T(x(i+1)) = ‖T(x(i+1)) - T(x(i))‖ ≤ q ‖x(i+1) - x(i)‖ = q V_T(x(i))`
  have hstep (i : ℕ) : ‖T (x (i + 1)) - x (i + 1)‖ ≤ q * ‖T (x i) - x i‖ := by
    have hxi : x (i + 1) = T (x i) := (hx i (Nat.zero_le i)).trans (hF i (x i))
    calc ‖T (x (i + 1)) - x (i + 1)‖ = ‖T (x (i + 1)) - T (x i)‖ := by rw [← hxi]
      _ ≤ q * ‖x (i + 1) - x i‖ := hT_loc.norm_sub_le (hxB (i + 1)) (hxB i)
      _ = q * ‖T (x i) - x i‖ := by rw [hxi]
  intro k σ hσk
  induction k, hσk using Nat.le_induction with
  | base => simp
  | succ k hσk ih =>
    calc ‖T (x (k + 1)) - x (k + 1)‖ ≤ q * ‖T (x k) - x k‖ := hstep k
      _ ≤ q * ((q : ℝ) ^ (k - σ) * ‖T (x σ) - x σ‖) := mul_le_mul_of_nonneg_left ih q.2
      _ = (q : ℝ) ^ (k + 1 - σ) * ‖T (x σ) - x σ‖ := by
          rw [Nat.sub_add_comm hσk, pow_succ]
          ring

end LocalJacobian

end DiscreteSystem
