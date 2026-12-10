/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Contraction.Systems.Defs
public import ControlLib.Stability.Continuous.Defs
public import ControlLib.Stability.Continuous.LyapunovFunctions
public import ControlLib.Stability.Discrete.LyapunovTheorems
public import ControlLib.Analysis.PositiveDefinite
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Architect
import ControlLib.Contraction.Systems.ContractionBound
import ControlLib.Contraction.Properties.Equilibrium

/-!
# Monotonicity properties of nonexpansive systems

A system that is infinitesimally nonexpansive on a set `C` (infinitesimally contracting with
rate `0`, `osL(F) ≤ 0` on `C`) does not increase distances between its trajectories in `C`.  For
a time-invariant system `ẋ = F(x)` it follows that the speed `‖F(x)‖` and the distance to every
equilibrium do not increase either, so that every equilibrium is stable relative to `C`, and
that boundedness is shared by all trajectories in `C`.

## Continuous time

* `ContinuousSystem.IsInfinitesimallyContractingOn.antitoneOn_norm_sub` — for a system
  infinitesimally nonexpansive on `C`, the distance between two trajectory segments in `C` does
  not increase.

For a time-invariant system `ẋ = F(x)` with `osL(F) ≤ 0` on `C`:

* `ContinuousSystem.IsTrajectoryOn.antitoneOn_norm_apply_of_oneSidedLipschitz_nonpos` — the speed
  `‖F(x)‖` does not increase along trajectory segments in `C`, for `F` continuous on `C`;
  `isPositiveDefiniteOn_norm_apply_of_unique_zero`,
  `ContinuousSystem.isWeakLyapunovFunctionOn_norm_apply_of_oneSidedLipschitz_nonpos` — if `x⋆`
  is the only zero of `F` in `C`, the speed is positive definite about `x⋆` relative to `C` and a
  weak Lyapunov function for `x⋆`;
* `ContinuousSystem.IsTrajectoryOn.antitoneOn_norm_sub_of_oneSidedLipschitz_nonpos` — the error
  `‖x - x⋆‖` to an equilibrium `x⋆ ∈ C` does not increase along trajectory segments in `C`;
  `ContinuousSystem.IsTrajectoryOn.isBounded_image_of_oneSidedLipschitz_nonpos` — trajectories in
  `C` are bounded; `ContinuousSystem.stableOn_of_oneSidedLipschitz_nonpos` — `x⋆` is stable
  relative to a forward invariant `C`;
  `ContinuousSystem.isWeakLyapunovFunctionOn_norm_sub_of_oneSidedLipschitz_nonpos`,
  `ContinuousSystem.isWeakLyapunovFunctionOn_infDist_of_oneSidedLipschitz_nonpos` — the error and
  the distance to the equilibrium set are weak Lyapunov functions;
* `ContinuousSystem.IsTrajectoryOn.norm_le_of_oneSidedLipschitz_nonpos` — trajectories in `C`
  grow at most linearly, `‖x(t)‖ ≤ ‖x(t₀)‖ + (t - t₀) ‖F(x(t₀))‖`;
  `ContinuousSystem.IsInfinitesimallyContractingOn.not_isBounded_image` — for any system
  infinitesimally nonexpansive on `C`, if one trajectory in `C` on `[t₀, ∞)` is unbounded, so is
  every other.

## Discrete time

* `DiscreteSystem.IsContractingOn.antitoneOn_dist` — for a system nonexpansive on `C`
  (contracting with factor `1`), the distance between two trajectory segments in `C` does not
  increase.

For a time-invariant system `x⁺ = T(x)` with `T` nonexpansive on `C`:

* `DiscreteSystem.IsTrajectoryOn.antitoneOn_norm_apply_sub_of_lipschitzOnWith` — the residual
  `‖T(x) - x‖` does not increase along trajectory segments in `C`;
  `DiscreteSystem.isWeakLyapunovFunctionOn_norm_apply_sub_of_lipschitzOnWith` — if `x⋆` is the
  only fixed point of `T` in `C`, the residual is a weak Lyapunov function for `x⋆`;
* `DiscreteSystem.IsTrajectoryOn.antitoneOn_norm_sub_of_lipschitzOnWith` — the error `‖x - x⋆‖`
  to a fixed point `x⋆ ∈ C` does not increase along trajectory segments in `C`;
  `DiscreteSystem.IsTrajectoryOn.isBounded_image_of_lipschitzOnWith` — trajectories in `C` are
  bounded; `DiscreteSystem.stableOn_of_lipschitzOnWith` — `x⋆` is stable relative to `C`, for
  `T(C) ⊆ C`; `DiscreteSystem.isWeakLyapunovFunctionOn_norm_sub_of_lipschitzOnWith`,
  `DiscreteSystem.isWeakLyapunovFunctionOn_infDist_of_lipschitzOnWith` — the error and the
  distance to the fixed-point set are weak Lyapunov functions;
* `DiscreteSystem.IsTrajectoryOn.norm_le_of_lipschitzOnWith` — trajectories in `C` grow at most
  linearly, `‖x(k)‖ ≤ ‖x(k₀)‖ + (k - k₀) ‖T(x(k₀)) - x(k₀)‖`;
  `DiscreteSystem.IsContractingOn.not_isBounded_image` — for any system nonexpansive on `C`, if
  one trajectory in `C` on `[k₀, ∞)` is unbounded, so is every other.

Trajectory statements are stated along every trajectory segment with values in `C`; with `C`
forward invariant (in discrete time, `T(C) ⊆ C`), these are the trajectories starting in `C`.
-/

@[expose] public section

open Set Function Filter Topology Metric
open scoped LogNorm

/-! ## Continuous time -/

namespace ContinuousSystem

section Distance

variable {E U Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {s : ContinuousSystem E U Y} {u : ℝ → U} {C : Set E}

/-- **Distances between trajectories do not increase**: for a system infinitesimally
nonexpansive on `C`, the distance `‖x(t) - y(t)‖` between two trajectory segments with values in
`C` is nonincreasing.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.1 (i). -/
@[blueprint "ctds:thm:monotonicity:i"
  (title := "Monotonicity: distances between trajectories do not increase")
  (statement := /-- Let the system be infinitesimally nonexpansive on $C$, that is,
    infinitesimally contracting with rate $0$ on $C$
    (\cref{def:continuousSystem-isInfinitesimallyContractingOn}).  For trajectories $x$ and $y$
    on $[t_0, t_1]$ (\cref{def:continuousSystem-isTrajectoryOn}) with values in $C$,
    \[ \|x(t) - y(t)\| \le \|x(s) - y(s)\|, \qquad t_0 \le s \le t \le t_1. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.1 (i). -/)
  (proof := /-- For $s < t$, restrict both trajectories to $[s, t]$ and apply the contraction
    bound with $c = 0$
    (\cref{thm:continuousSystem-isInfinitesimallyContractingOn-isContractingOn}), the integral
    form of $D^{+}\|x(t) - y(t)\| \le 0$ (\cref{ctds:thm:main-equivalence:iii-iv}) with the
    Gr\"onwall--Bellman comparison lemma (\cref{ctds:ex:comparison-lemma:i}): at time $t$ it
    gives $\|x(t) - y(t)\| \le e^{0} \|x(s) - y(s)\|$.  For $s = t$ there is nothing to
    prove. -/)]
theorem IsInfinitesimallyContractingOn.antitoneOn_norm_sub {x y : ℝ → E} {t₀ t₁ : ℝ}
    (hs : s.IsInfinitesimallyContractingOn u C 0)
    (hx : s.IsTrajectoryOn u x (Icc t₀ t₁))
    (hy : s.IsTrajectoryOn u y (Icc t₀ t₁))
    (hxC : MapsTo x (Icc t₀ t₁) C)
    (hyC : MapsTo y (Icc t₀ t₁) C) :
    AntitoneOn (fun t => ‖x t - y t‖) (Icc t₀ t₁) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl | hab'
  · exact le_rfl
  have hsub : Icc a b ⊆ Icc t₀ t₁ := Icc_subset_Icc ha.1 hb.2
  -- the contraction bound with rate `0` on `[a, b]`
  simpa using hs.isContractingOn a b hab' x y (hx.mono hsub) (hy.mono hsub)
    (fun t ht => hxC (hsub ht)) (fun t ht => hyC (hsub ht)) b ⟨hab, le_rfl⟩

end Distance

section TimeInvariant

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {s : ContinuousSystem E Unit Y} {F : E → E} {C : Set E} {xstar : E}

/-- **The speed does not increase**: for the time-invariant system `ẋ = F(x)`, with `F`
continuous on `C` and `osL(F) ≤ 0` on `C`, the speed `‖F(x(t))‖` is nonincreasing along every
trajectory segment with values in `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.1 (ii). -/
@[blueprint "ctds:thm:monotonicity:ii"
  (title := "Monotonicity: the speed does not increase")
  (statement := /-- Consider the time-invariant system $\dot x = F(x)$, with $F$ continuous on
    $C$ and $\operatorname{osL}(F) \le 0$ on $C$ (\cref{def:oneSidedLipschitz}).  Every
    trajectory $x$ on $[t_0, t_1]$ (\cref{def:continuousSystem-isTrajectoryOn}) with values in
    $C$ satisfies, for the speed function $V_F(x) = \|F(x)\|$,
    \[ V_F\bigl(x(t)\bigr) \le V_F\bigl(x(s)\bigr), \qquad t_0 \le s \le t \le t_1. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.1 (ii). -/)
  (proof := /-- The speed decay estimate with rate $c = 0$
    (\cref{ctds:thm:main-contractivity-result:ii:speed-decay}) gives
    $\|F(x(t))\| \le e^{0} \|F(x(s))\|$.  That estimate is proved as here: apply
    \cref{ctds:thm:monotonicity:i} to the trajectory and its time shift by $h > 0$, divide by
    $h$ and let $h \to 0^{+}$, using that $x$ is a classical solution since $F$ is continuous
    on $C$. -/)]
theorem IsTrajectoryOn.antitoneOn_norm_apply_of_oneSidedLipschitz_nonpos {x : ℝ → E}
    {t₀ t₁ : ℝ}
    (hF : ∀ t x, s.F t x () = F x)
    (hFc : ContinuousOn F C)
    (hosL : osL F on C ≤ 0)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ t₁))
    (hxC : MapsTo x (Icc t₀ t₁) C) :
    AntitoneOn (fun t => ‖F (x t)‖) (Icc t₀ t₁) := by
  intro a ha b hb hab
  -- the speed decay estimate with rate `0`
  simpa using IsTrajectoryOn.norm_apply_le_of_oneSidedLipschitz_le (c := 0) hF hFc
    (by simpa using hosL) hx hxC b hb a ⟨ha.1, hab⟩

end TimeInvariant

end ContinuousSystem

section UniqueZero

variable {E : Type*} [NormedAddCommGroup E] {F : E → E} {C : Set E} {xstar : E}

/-- **The speed is positive definite about a unique equilibrium**: if `F` is continuous on `C`
and `x⋆` is its only zero in `C`, then `‖F(x)‖` is positive definite about `x⋆` relative to `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.1 (ii). -/
@[blueprint "ctds:thm:monotonicity:ii:positive-definite"
  (title := "The speed is positive definite about a unique equilibrium")
  (statement := /-- Let $F$ be continuous on $C$ with equilibrium set
    $E_F = \{z \in C : F(z) = 0\} = \{x^\star\}$.  Then the speed function
    $V_F(x) = \|F(x)\|$ is positive definite on $C$ about $x^\star$
    (\cref{def:isPositiveDefiniteOn}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.1 (ii). -/)
  (proof := /-- $V_F$ is continuous on $C$ as the norm of a continuous map, and its zero set in
    $C$ is $E_F$, since $\|F(z)\| = 0$ exactly when $F(z) = 0$.  So $V_F(x^\star) = 0$ and
    $V_F(x) > 0$ for $x \in C \setminus \{x^\star\}$. -/)]
theorem isPositiveDefiniteOn_norm_apply_of_unique_zero
    (hFc : ContinuousOn F C)
    (hzero : {z ∈ C | F z = 0} = {xstar}) :
    IsPositiveDefiniteOn (fun x => ‖F x‖) xstar C := by
  have hmem : xstar ∈ {z ∈ C | F z = 0} := hzero ▸ mem_singleton xstar
  refine ⟨continuous_norm.comp_continuousOn hFc, by simp [hmem.2],
    fun x hx hne => norm_pos_iff.2 fun h => hne ?_⟩
  have hxzero : x ∈ {z ∈ C | F z = 0} := ⟨hx, h⟩
  rwa [hzero] at hxzero

end UniqueZero

namespace ContinuousSystem

section TimeInvariant

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {s : ContinuousSystem E Unit Y} {F : E → E} {C : Set E} {xstar : E}

/-- **The speed is a weak Lyapunov function for a unique equilibrium**: for the time-invariant
system `ẋ = F(x)`, with `F` continuous on `C`, `osL(F) ≤ 0` on `C` and `x⋆` the only zero of `F`
in `C`, the speed `‖F(x)‖` is a weak Lyapunov function for `x⋆` within `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.1 (ii). -/
@[blueprint "ctds:thm:monotonicity:ii:weak-lyapunov"
  (title := "The speed is a weak Lyapunov function for a unique equilibrium")
  (statement := /-- Consider the time-invariant system $\dot x = F(x)$, with $F$ continuous on
    $C$, $\operatorname{osL}(F) \le 0$ on $C$ (\cref{def:oneSidedLipschitz}), and equilibrium set
    $E_F = \{z \in C : F(z) = 0\} = \{x^\star\}$.  Then the speed function $V_F(x) = \|F(x)\|$
    is a weak Lyapunov function for $x^\star$ within $C$
    (\cref{ctds:sec:weakly-contracting:intro:weak-lyapunov}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.1 (ii). -/)
  (proof := /-- $V_F$ is continuous on $C$ and nonnegative, being a norm; its zero set in $C$
    is $E_F = \{x^\star\}$ since $\|F(z)\| = 0$ exactly when $F(z) = 0$, and it is
    nonincreasing along every trajectory segment in $C$ by \cref{ctds:thm:monotonicity:ii}. -/)]
theorem isWeakLyapunovFunctionOn_norm_apply_of_oneSidedLipschitz_nonpos
    (hF : ∀ t x, s.F t x () = F x)
    (hFc : ContinuousOn F C)
    (hosL : osL F on C ≤ 0)
    (hzero : {z ∈ C | F z = 0} = {xstar}) :
    s.IsWeakLyapunovFunctionOn (fun x => ‖F x‖) {xstar} C := by
  refine ⟨continuous_norm.comp_continuousOn hFc, fun _ _ => norm_nonneg _,
    by simpa only [norm_eq_zero] using hzero, fun t₀ _ t₁ x hx hxC => ?_⟩
  exact IsTrajectoryOn.antitoneOn_norm_apply_of_oneSidedLipschitz_nonpos hF hFc hosL hx hxC

/-- **The error to an equilibrium does not increase**: for the time-invariant system
`ẋ = F(x)`, with `osL(F) ≤ 0` on `C` and an equilibrium `x⋆ ∈ C`, the error `‖x(t) - x⋆‖` is
nonincreasing along every trajectory segment with values in `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.1 (iii). -/
@[blueprint "ctds:thm:monotonicity:iii"
  (title := "The error to an equilibrium does not increase")
  (statement := /-- Consider the time-invariant system $\dot x = F(x)$, with
    $\operatorname{osL}(F) \le 0$ on $C$ (\cref{def:oneSidedLipschitz}), and let
    $x^\star \in C$ with $F(x^\star) = 0$.  Every trajectory $x$ on $[t_0, t_1]$
    (\cref{def:continuousSystem-isTrajectoryOn}) with values in $C$ satisfies, for the error
    function $V_{x^\star}(x) = \|x - x^\star\|$,
    \[ V_{x^\star}\bigl(x(t)\bigr) \le V_{x^\star}\bigl(x(s)\bigr),
      \qquad t_0 \le s \le t \le t_1. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.1 (iii). -/)
  (proof := /-- The constant curve $t \mapsto x^\star$ is a trajectory
    (\cref{lem:continuousSystem-isTrajectoryOn-const}) with values in $C$, and the system is
    infinitesimally nonexpansive on $C$.  Apply \cref{ctds:thm:monotonicity:i} to $x$ and this
    constant trajectory. -/)]
theorem IsTrajectoryOn.antitoneOn_norm_sub_of_oneSidedLipschitz_nonpos {x : ℝ → E} {t₀ t₁ : ℝ}
    (hF : ∀ t x, s.F t x () = F x)
    (hosL : osL F on C ≤ 0)
    (hxstar : xstar ∈ C)
    (hFxstar : F xstar = 0)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ t₁))
    (hxC : MapsTo x (Icc t₀ t₁) C) :
    AntitoneOn (fun t => ‖x t - xstar‖) (Icc t₀ t₁) := by
  -- the system is infinitesimally nonexpansive on `C`, its vector field being `F` at all times
  have hs : s.IsInfinitesimallyContractingOn (fun _ => ()) C 0 :=
    isInfinitesimallyContractingOn_of_oneSidedLipschitz_le hF (by simpa using hosL)
  -- `x` and the constant trajectory at `x⋆`
  exact hs.antitoneOn_norm_sub (y := fun _ => xstar) hx
    (isTrajectoryOn_const fun t => by rw [vectorField_eq_of_timeInvariant hF, hFxstar]) hxC
    fun _ _ => hxstar

/-- **Trajectories are bounded when there is an equilibrium**: for the time-invariant system
`ẋ = F(x)`, with `osL(F) ≤ 0` on `C` and an equilibrium `x⋆ ∈ C`, every trajectory on `[t₀, ∞)`
with values in `C` is bounded.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.1 (iii). -/
@[blueprint "ctds:thm:monotonicity:iii:bounded"
  (title := "Trajectories are bounded when there is an equilibrium")
  (statement := /-- Consider the time-invariant system $\dot x = F(x)$, with
    $\operatorname{osL}(F) \le 0$ on $C$ (\cref{def:oneSidedLipschitz}), and let
    $x^\star \in C$ with $F(x^\star) = 0$.  Every trajectory $x$ on $[t_0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}) with values in $C$ is bounded.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.1 (iii). -/)
  (proof := /-- By \cref{ctds:thm:monotonicity:iii} on $[t_0, t]$,
    $\|x(t) - x^\star\| \le \|x(t_0) - x^\star\|$ for every $t \ge t_0$, so $x$ stays in the
    closed ball of radius $\|x(t_0) - x^\star\|$ about $x^\star$. -/)]
theorem IsTrajectoryOn.isBounded_image_of_oneSidedLipschitz_nonpos {x : ℝ → E} {t₀ : ℝ}
    (hF : ∀ t x, s.F t x () = F x)
    (hosL : osL F on C ≤ 0)
    (hxstar : xstar ∈ C)
    (hFxstar : F xstar = 0)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici t₀))
    (hxC : MapsTo x (Ici t₀) C) :
    Bornology.IsBounded (x '' Ici t₀) := by
  refine (isBounded_closedBall (x := xstar) (r := ‖x t₀ - xstar‖)).subset ?_
  rintro _ ⟨t, ht, rfl⟩
  rw [mem_closedBall, dist_eq_norm]
  exact IsTrajectoryOn.antitoneOn_norm_sub_of_oneSidedLipschitz_nonpos (t₁ := t) hF hosL hxstar
    hFxstar (hx.mono Icc_subset_Ici_self) (hxC.mono_left Icc_subset_Ici_self) ⟨le_rfl, ht⟩
    ⟨ht, le_rfl⟩ ht

/-- **Every equilibrium is stable**: for the time-invariant system `ẋ = F(x)`, with `osL(F) ≤ 0`
on a forward invariant set `C` and an equilibrium `x⋆ ∈ C`, the equilibrium is stable relative to
`C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.1 (iii). -/
@[blueprint "ctds:thm:monotonicity:iii:stable"
  (title := "Every equilibrium of a nonexpansive system is stable")
  (statement := /-- Consider the time-invariant system $\dot x = F(x)$, with
    $\operatorname{osL}(F) \le 0$ on $C$ (\cref{def:oneSidedLipschitz}), with $C$ forward
    invariant (\cref{def:continuousSystem-isForwardInvariant}), and let $x^\star \in C$ with
    $F(x^\star) = 0$.  Then $x^\star$ is stable relative to $C$
    (\cref{def:continuousSystem-stableOn}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.1 (iii). -/)
  (proof := /-- Given $\varepsilon > 0$, take $\delta = \varepsilon$.  A trajectory on
    $[t_0, t_1]$ with $x(t_0) \in C$ stays in $C$ by forward invariance, so
    \cref{ctds:thm:monotonicity:iii} gives
    $\|x(t) - x^\star\| \le \|x(t_0) - x^\star\| < \varepsilon$ for $t \in [t_0, t_1]$. -/)]
theorem stableOn_of_oneSidedLipschitz_nonpos
    (hF : ∀ t x, s.F t x () = F x)
    (hosL : osL F on C ≤ 0)
    (hC : s.IsForwardInvariant (fun _ => ()) C)
    (hxstar : xstar ∈ C)
    (hFxstar : F xstar = 0) :
    s.StableOn C xstar := by
  intro ε hε t₀ _
  refine ⟨ε, hε, fun t₁ x hx hx₀ hxε t ht => ?_⟩
  -- `x` stays in `C`, so its error to `x⋆` does not increase
  exact (IsTrajectoryOn.antitoneOn_norm_sub_of_oneSidedLipschitz_nonpos hF hosL hxstar hFxstar hx
    (hC t₀ t₁ x hx hx₀) ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1).trans_lt hxε

/-- **The error is a weak Lyapunov function for an equilibrium**: for the time-invariant system
`ẋ = F(x)`, with `osL(F) ≤ 0` on `C` and an equilibrium `x⋆ ∈ C`, the error `‖x - x⋆‖` is a weak
Lyapunov function for `x⋆` within `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.1 (iii). -/
@[blueprint "ctds:thm:monotonicity:iii:weak-lyapunov-error"
  (title := "The error is a weak Lyapunov function for an equilibrium")
  (statement := /-- Consider the time-invariant system $\dot x = F(x)$, with
    $\operatorname{osL}(F) \le 0$ on $C$ (\cref{def:oneSidedLipschitz}), and let
    $x^\star \in C$ with $F(x^\star) = 0$.  Then the error function
    $V_{x^\star}(x) = \|x - x^\star\|$ is a weak Lyapunov function for $x^\star$ within $C$
    (\cref{ctds:sec:weakly-contracting:intro:weak-lyapunov}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.1 (iii). -/)
  (proof := /-- $V_{x^\star}$ is continuous and nonnegative, being a norm; its zero set in $C$
    is $\{x^\star\}$ since $x^\star \in C$, and it is nonincreasing along every trajectory
    segment in $C$ by \cref{ctds:thm:monotonicity:iii}. -/)]
theorem isWeakLyapunovFunctionOn_norm_sub_of_oneSidedLipschitz_nonpos
    (hF : ∀ t x, s.F t x () = F x)
    (hosL : osL F on C ≤ 0)
    (hxstar : xstar ∈ C)
    (hFxstar : F xstar = 0) :
    s.IsWeakLyapunovFunctionOn (fun x => ‖x - xstar‖) {xstar} C := by
  refine ⟨by fun_prop, fun _ _ => norm_nonneg _, ?_, fun t₀ _ t₁ x hx hxC =>
    IsTrajectoryOn.antitoneOn_norm_sub_of_oneSidedLipschitz_nonpos hF hosL hxstar hFxstar hx hxC⟩
  ext x
  simp only [mem_ofPred_eq, norm_sub_eq_zero_iff, mem_singleton_iff]
  exact ⟨And.right, fun h => ⟨h ▸ hxstar, h⟩⟩

/-- **The distance to the equilibrium set is a weak Lyapunov function for it**: for the
time-invariant system `ẋ = F(x)`, with `F` continuous on `C`, `osL(F) ≤ 0` on `C` and an
equilibrium `x⋆ ∈ C`, the distance to the equilibrium set `E_F = {z ∈ C | F z = 0}` is a weak
Lyapunov function for `E_F` within `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.1 (iii). -/
@[blueprint "ctds:thm:monotonicity:iii:weak-lyapunov-distance"
  (title := "The distance to the equilibrium set is a weak Lyapunov function")
  (statement := /-- Consider the time-invariant system $\dot x = F(x)$, with $F$ continuous on
    $C$ and $\operatorname{osL}(F) \le 0$ on $C$ (\cref{def:oneSidedLipschitz}), and let the
    equilibrium set $E_F = \{z \in C : F(z) = 0\}$ contain a point $x^\star$.  Then the distance
    function $V_{E_F}(x) = \operatorname{dist}(x, E_F)$ is a weak Lyapunov function for $E_F$
    within $C$ (\cref{ctds:sec:weakly-contracting:intro:weak-lyapunov}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.1 (iii). -/)
  (proof := /-- $V_{E_F}$ is $1$-Lipschitz, hence continuous, and nonnegative, being a
    distance.  Zero set: for $x \in C$, $\operatorname{dist}(x, E_F) = 0$ means, $E_F$ being
    nonempty, that $x$ is a limit of points $z_k \in E_F$; by continuity of $F$ on $C$,
    $F(x) = \lim F(z_k) = 0$, so $x \in E_F$.  Conversely $V_{E_F}$ vanishes on $E_F$.
    Decrease: for a trajectory segment $x$ in $C$, $s \le t$ and $z \in E_F$,
    \cref{ctds:thm:monotonicity:iii} at the equilibrium $z$ gives
    $\operatorname{dist}(x(t), E_F) \le \|x(t) - z\| \le \|x(s) - z\|$; take the infimum over
    $z \in E_F$. -/)]
theorem isWeakLyapunovFunctionOn_infDist_of_oneSidedLipschitz_nonpos
    (hF : ∀ t x, s.F t x () = F x)
    (hFc : ContinuousOn F C)
    (hosL : osL F on C ≤ 0)
    (hxstar : xstar ∈ C)
    (hFxstar : F xstar = 0) :
    s.IsWeakLyapunovFunctionOn (fun x => infDist x {z ∈ C | F z = 0}) {z ∈ C | F z = 0} C := by
  have hne : {z ∈ C | F z = 0}.Nonempty := ⟨xstar, hxstar, hFxstar⟩
  refine ⟨(continuous_infDist_pt _).continuousOn, fun _ _ => infDist_nonneg, ?_,
    fun t₀ _ t₁ x hx hxC a ha b hb hab => ?_⟩
  · -- a point of `C` at distance `0` from `E_F` is a limit of zeros of `F`, so a zero of `F`
    ext x
    simp only [mem_ofPred_eq, ← mem_closure_iff_infDist_zero hne]
    refine ⟨fun ⟨hx, hcl⟩ => ⟨hx, ?_⟩, fun hx => ⟨hx.1, subset_closure hx⟩⟩
    have hF0 : F x ∈ closure {0} :=
      ((hFc x hx).mono (sep_subset _ _)).mem_closure hcl fun z hz => hz.2
    rwa [closure_singleton, mem_singleton_iff] at hF0
  · -- the error to every equilibrium `z ∈ E_F` does not increase
    rw [le_infDist hne]
    intro z hz
    calc infDist (x b) {z ∈ C | F z = 0} ≤ dist (x b) z := infDist_le_dist_of_mem hz
      _ ≤ dist (x a) z := by
        simpa only [dist_eq_norm] using
          IsTrajectoryOn.antitoneOn_norm_sub_of_oneSidedLipschitz_nonpos hF hosL hz.1 hz.2 hx hxC
            ha hb hab

/-- **Trajectories grow at most linearly**: for the time-invariant system `ẋ = F(x)`, with `F`
continuous on `C` and `osL(F) ≤ 0` on `C`, every trajectory segment with values in `C`
satisfies `‖x(t)‖ ≤ ‖x(t₀)‖ + (t - t₀) ‖F(x(t₀))‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.1 (iv). -/
@[blueprint "ctds:thm:monotonicity:iv"
  (title := "Trajectories of a nonexpansive system grow at most linearly")
  (statement := /-- Consider the time-invariant system $\dot x = F(x)$, with $F$ continuous on
    $C$ and $\operatorname{osL}(F) \le 0$ on $C$ (\cref{def:oneSidedLipschitz}).  Every
    trajectory $x$ on $[t_0, t_1]$ (\cref{def:continuousSystem-isTrajectoryOn}) with values in
    $C$ satisfies
    \[ \|x(t)\| \le \|x(t_0)\| + (t - t_0) \, V_F\bigl(x(t_0)\bigr),
      \qquad t_0 \le t \le t_1, \]
    with the speed function $V_F(x) = \|F(x)\|$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.1 (iv). -/)
  (proof := /-- Since $x(t) - x(t_0) = \int_{t_0}^{t} F(x(\tau))\,\mathrm{d}\tau$, the speed
    bound $\|F(x(\tau))\| \le \|F(x(t_0))\|$ (\cref{ctds:thm:monotonicity:ii}) gives
    $\|x(t) - x(t_0)\| \le (t - t_0) \|F(x(t_0))\|$; this is the finite-length estimate with
    $c = 0$ (\cref{ctds:eq:finite-length-proof}).  The triangle inequality gives the bound. -/)]
theorem IsTrajectoryOn.norm_le_of_oneSidedLipschitz_nonpos {x : ℝ → E} {t₀ t₁ : ℝ}
    (hF : ∀ t x, s.F t x () = F x)
    (hFc : ContinuousOn F C)
    (hosL : osL F on C ≤ 0)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ t₁))
    (hxC : MapsTo x (Icc t₀ t₁) C) :
    ∀ t ∈ Icc t₀ t₁, ‖x t‖ ≤ ‖x t₀‖ + (t - t₀) * ‖F (x t₀)‖ := by
  intro t ht
  calc ‖x t‖ ≤ ‖x t₀‖ + ‖x t - x t₀‖ := norm_le_norm_add_norm_sub' _ _
    _ ≤ ‖x t₀‖ + (t - t₀) * ‖F (x t₀)‖ := by
      -- the finite-length estimate with rate `0`: `‖x(t) - x(t₀)‖ ≤ (t - t₀) ‖F(x(t₀))‖`
      gcongr
      simpa [mul_comm] using IsTrajectoryOn.norm_sub_le_integral_of_oneSidedLipschitz_le (c := 0)
        hF hFc (by simpa using hosL) hx hxC le_rfl ht.1 ht.2

end TimeInvariant

section Unboundedness

variable {E U Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {s : ContinuousSystem E U Y} {u : ℝ → U} {C : Set E}

/-- **Shared unboundedness**: for a system infinitesimally nonexpansive on `C`, if one trajectory
on `[t₀, ∞)` with values in `C` is unbounded, then so is every other.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.1 (iv). -/
@[blueprint "ctds:thm:monotonicity:iv:unbounded"
  (title := "Shared unboundedness of trajectories")
  (statement := /-- Let the system be infinitesimally nonexpansive on $C$
    (\cref{def:continuousSystem-isInfinitesimallyContractingOn}, rate $0$), and let $x$ and $y$
    be trajectories on $[t_0, \infty)$ (\cref{def:continuousSystem-isTrajectoryOn}) with values
    in $C$.  If $x$ is unbounded, then $y$ is unbounded.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.1 (iv). -/)
  (proof := /-- For $t \ge t_0$, the reverse triangle inequality and
    \cref{ctds:thm:monotonicity:i} on $[t_0, t]$ give
    \[ \|y(t)\| \ge \|x(t)\| - \|x(t) - y(t)\| \ge \|x(t)\| - \|x(t_0) - y(t_0)\|. \]
    If $y$ were bounded by $R$, then $x$ would be bounded by
    $R + \|x(t_0) - y(t_0)\|$. -/)]
theorem IsInfinitesimallyContractingOn.not_isBounded_image {x y : ℝ → E} {t₀ : ℝ}
    (hs : s.IsInfinitesimallyContractingOn u C 0)
    (hx : s.IsTrajectoryOn u x (Ici t₀))
    (hy : s.IsTrajectoryOn u y (Ici t₀))
    (hxC : MapsTo x (Ici t₀) C)
    (hyC : MapsTo y (Ici t₀) C)
    (hx_unbdd : ¬ Bornology.IsBounded (x '' Ici t₀)) :
    ¬ Bornology.IsBounded (y '' Ici t₀) := by
  intro hy_bdd
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hy_bdd
  refine hx_unbdd (isBounded_iff_forall_norm_le.2 ⟨R + ‖x t₀ - y t₀‖, ?_⟩)
  rintro _ ⟨t, ht, rfl⟩
  calc ‖x t‖ ≤ ‖y t‖ + ‖x t - y t‖ := norm_le_norm_add_norm_sub' _ _
    _ ≤ R + ‖x t₀ - y t₀‖ := add_le_add (hR _ ⟨t, ht, rfl⟩)
      (hs.antitoneOn_norm_sub (t₁ := t) (hx.mono Icc_subset_Ici_self)
        (hy.mono Icc_subset_Ici_self) (hxC.mono_left Icc_subset_Ici_self)
        (hyC.mono_left Icc_subset_Ici_self) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht)

end Unboundedness

section VectorNorm

variable {E U Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {N : VectorNorm ℝ E} {C : Set E}

/-- **Distances in a norm `N` between trajectories do not increase**: if, for almost every `t`,
the vector field has `osL ≤ 0` on `C` in the norm `N`, then `N(x(t) - y(t))` is nonincreasing
along two trajectory segments with values in `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.1 (i). -/
@[blueprint "ctds:thm:monotonicity:i:vectorNorm"
  (title := "Monotonicity in a norm: distances between trajectories do not increase")
  (statement := /-- Let $E$ be a finite-dimensional real normed space and $N$ a norm on $E$
    (\cref{def:vectorNorm}), and assume that for almost every $t$ the vector field satisfies
    $\operatorname{osL}_N\bigl(F(t, \cdot, u(t))\bigr) \le 0$ on $C$
    (\cref{def:vectorNorm-oneSidedLipschitz}).  For trajectories $x$ and $y$ on $[t_0, t_1]$
    (\cref{def:continuousSystem-isTrajectoryOn}) with values in $C$,
    \[ N\bigl(x(t) - y(t)\bigr) \le N\bigl(x(s) - y(s)\bigr),
      \qquad t_0 \le s \le t \le t_1. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.1 (i). -/)
  (proof := /-- For $s < t$, the contraction bound in $N$ with rate $0$
    (\cref{ctds:thm:main-contractivity-result:i:vectorNorm}) on $[s, t]$ gives
    $N(x(t) - y(t)) \le e^{0} N(x(s) - y(s))$.  For $s = t$ there is nothing to prove. -/)]
theorem antitoneOn_vectorNorm_sub_of_oneSidedLipschitz_nonpos
    {s : ContinuousSystem E U Y} {u : ℝ → U} {x y : ℝ → E} {t₀ t₁ : ℝ}
    (hN : ∀ᵐ t, N.oneSidedLipschitz C (s.vectorField u t) ≤ 0)
    (hx : s.IsTrajectoryOn u x (Icc t₀ t₁))
    (hy : s.IsTrajectoryOn u y (Icc t₀ t₁))
    (hxC : MapsTo x (Icc t₀ t₁) C)
    (hyC : MapsTo y (Icc t₀ t₁) C) :
    AntitoneOn (fun t => N (x t - y t)) (Icc t₀ t₁) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl | hab'
  · exact le_rfl
  have hsub : Icc a b ⊆ Icc t₀ t₁ := Icc_subset_Icc ha.1 hb.2
  -- the contraction bound in `N` with rate `0` on `[a, b]`
  simpa using IsContractingOn.of_vectorNorm_oneSidedLipschitz_le (c := 0)
    (by simpa using hN) a b hab' x y (hx.mono hsub) (hy.mono hsub) (fun t ht => hxC (hsub ht))
    (fun t ht => hyC (hsub ht)) b ⟨hab, le_rfl⟩

/-- **The error to an equilibrium in a norm `N` does not increase**: for the time-invariant
system `ẋ = F(x)`, with `osL(F) ≤ 0` on `C` in the norm `N` and an equilibrium `x⋆ ∈ C`, the
error `N(x(t) - x⋆)` is nonincreasing along every trajectory segment with values in `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.1 (iii). -/
@[blueprint "ctds:thm:monotonicity:iii:vectorNorm"
  (title := "Monotonicity in a norm: the error to an equilibrium does not increase")
  (statement := /-- Let $E$ be a finite-dimensional real normed space and $N$ a norm on $E$
    (\cref{def:vectorNorm}).  Consider the time-invariant system $\dot x = F(x)$, with
    $\operatorname{osL}_N(F) \le 0$ on $C$ (\cref{def:vectorNorm-oneSidedLipschitz}), and let
    $x^\star \in C$ with $F(x^\star) = 0$.  Every trajectory $x$ on $[t_0, t_1]$
    (\cref{def:continuousSystem-isTrajectoryOn}) with values in $C$ satisfies
    \[ N\bigl(x(t) - x^\star\bigr) \le N\bigl(x(s) - x^\star\bigr),
      \qquad t_0 \le s \le t \le t_1. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.1 (iii). -/)
  (proof := /-- The constant curve at $x^\star$ is a trajectory
    (\cref{lem:continuousSystem-isTrajectoryOn-const}) with values in $C$, and the vector field is
    $F$ at every time.  Apply \cref{ctds:thm:monotonicity:i:vectorNorm} to $x$ and this constant
    trajectory. -/)]
theorem IsTrajectoryOn.antitoneOn_vectorNorm_sub_of_oneSidedLipschitz_nonpos
    {s : ContinuousSystem E Unit Y} {F : E → E} {xstar : E} {x : ℝ → E} {t₀ t₁ : ℝ}
    (hF : ∀ t x, s.F t x () = F x)
    (hosL : N.oneSidedLipschitz C F ≤ 0)
    (hxstar : xstar ∈ C)
    (hFxstar : F xstar = 0)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ t₁))
    (hxC : MapsTo x (Icc t₀ t₁) C) :
    AntitoneOn (fun t => N (x t - xstar)) (Icc t₀ t₁) := by
  -- `x` and the constant trajectory at `x⋆`, the field being `F` at every time
  exact ContinuousSystem.antitoneOn_vectorNorm_sub_of_oneSidedLipschitz_nonpos
    (.of_forall fun t => by rwa [vectorField_eq_of_timeInvariant hF]) hx
    (isTrajectoryOn_const fun t => by rw [vectorField_eq_of_timeInvariant hF, hFxstar]) hxC
    fun _ _ => hxstar

end VectorNorm

end ContinuousSystem

/-! ## Discrete time -/

namespace DiscreteSystem

section Distance

variable {E U Y : Type*} [MetricSpace E] {s : DiscreteSystem E U Y} {u : ℕ → U} {C : Set E}

/-- **Distances between trajectories do not increase, discrete time**: for a system nonexpansive
on `C` (contracting with factor `1`), the distance `d(x(k), y(k))` between two trajectory segments
with values in `C` is nonincreasing.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.12 (i). -/
@[blueprint "ctds:thm:discrete-monotonicity:i"
  (title := "Monotonicity, discrete time: distances between trajectories do not increase")
  (statement := /-- Let the discrete-time system be nonexpansive on $C$, that is, contracting
    with factor $1$ on $C$ (\cref{ctds:def:discrete-contractivity}).  For trajectories $x$ and
    $y$ on $[k_0, k_1]$, satisfying the recursion for $k_0 \le k < k_1$
    (\cref{def:discreteSystem-isTrajectoryOn}), with values in $C$ for $k_0 \le k \le k_1$,
    \[ d\bigl(x(k), y(k)\bigr) \le d\bigl(x(j), y(j)\bigr), \qquad k_0 \le j \le k \le k_1. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.12 (i). -/)
  (proof := /-- Repeated nonexpansivity.  For $k_0 \le k < k_1$, the states $x(k)$ and $y(k)$
    lie in $C$, where the next-state map $F(k, \cdot, u(k))$ is $1$-Lipschitz
    (\cref{lem:lipschitzConstant-le-iff}), so
    \[ d\bigl(x(k+1), y(k+1)\bigr)
      = d\bigl(F(k, x(k), u(k)), F(k, y(k), u(k))\bigr) \le d\bigl(x(k), y(k)\bigr). \]
    A sequence on $[k_0, k_1]$ that does not increase from each index to the next is
    nonincreasing; induct on $k - j$.  For trajectories from a common initial time under a set
    $C$ that every next-state map sends into itself, this is the transition map estimate with
    factor $1$ (\cref{ctds:thm:discrete-main-contractivity:i}). -/)]
theorem IsContractingOn.antitoneOn_dist {x y : ℕ → E} {k₀ k₁ : ℕ}
    (hs : s.IsContractingOn u C 1)
    (hx : s.IsTrajectoryOn u x (Ico k₀ k₁))
    (hy : s.IsTrajectoryOn u y (Ico k₀ k₁))
    (hxC : MapsTo x (Icc k₀ k₁) C)
    (hyC : MapsTo y (Icc k₀ k₁) C) :
    AntitoneOn (fun k => dist (x k) (y k)) (Icc k₀ k₁) := by
  refine antitoneOn_of_add_one_le ordConnected_Icc fun k _ hk hk' => ?_
  -- one step of the recursion from `x(k), y(k) ∈ C`, where the next-state map is `1`-Lipschitz
  rw [hx k ⟨hk.1, hk'.2⟩, hy k ⟨hk.1, hk'.2⟩]
  simpa using (lipschitzConstant_le_iff.1 (hs k)).dist_le_mul _ (hxC hk) _ (hyC hk)

end Distance

section TimeInvariant

variable {E Y : Type*} [NormedAddCommGroup E] {s : DiscreteSystem E Unit Y} {T : E → E}
  {C : Set E} {xstar : E}

/-- **The residual does not increase**: for the time-invariant system `x⁺ = T(x)`, with `T`
nonexpansive on `C`, the residual `‖T(x(k)) - x(k)‖` is nonincreasing along every trajectory
segment with values in `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.12 (ii). -/
@[blueprint "ctds:thm:discrete-monotonicity:ii"
  (title := "Monotonicity, discrete time: the residual does not increase")
  (statement := /-- Consider the time-invariant system $x(k+1) = T(x(k))$, with $T$ nonexpansive
    on $C$: $\|T(x) - T(y)\| \le \|x - y\|$ for $x, y \in C$.  Every trajectory $x$ on
    $[k_0, k_1]$ (\cref{def:discreteSystem-isTrajectoryOn}) with values in $C$ satisfies, for the
    residual $V_T(x) = \|T(x) - x\|$,
    \[ V_T\bigl(x(k)\bigr) \le V_T\bigl(x(j)\bigr), \qquad k_0 \le j \le k \le k_1. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.12 (ii). -/)
  (proof := /-- For $k_0 \le j < k_1$, $x(j+1) = T(x(j))$ and both $x(j)$ and $x(j+1)$ lie in
    $C$, where $T$ is $1$-Lipschitz, so
    \[ V_T\bigl(x(j+1)\bigr) = \|T(x(j+1)) - T(x(j))\| \le \|x(j+1) - x(j)\|
      = V_T\bigl(x(j)\bigr). \]
    Then induct on $k - j$. -/)]
theorem IsTrajectoryOn.antitoneOn_norm_apply_sub_of_lipschitzOnWith {x : ℕ → E} {k₀ k₁ : ℕ}
    (hF : ∀ k x, s.F k x () = T x)
    (hT : LipschitzOnWith 1 T C)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ico k₀ k₁))
    (hxC : MapsTo x (Icc k₀ k₁) C) :
    AntitoneOn (fun k => ‖T (x k) - x k‖) (Icc k₀ k₁) := by
  refine antitoneOn_of_add_one_le ordConnected_Icc fun k _ hk hk' => ?_
  have hstep : x (k + 1) = T (x k) := by rw [hx k ⟨hk.1, hk'.2⟩, vectorField_apply, hF]
  calc ‖T (x (k + 1)) - x (k + 1)‖ = ‖T (x (k + 1)) - T (x k)‖ := by rw [← hstep]
    _ ≤ ‖x (k + 1) - x k‖ := by simpa using hT.norm_sub_le (hxC hk') (hxC hk)
    _ = ‖T (x k) - x k‖ := by rw [hstep]

/-- **The residual is a weak Lyapunov function for a unique fixed point**: for the time-invariant
system `x⁺ = T(x)`, with `T` nonexpansive on `C` and `x⋆` the only fixed point of `T` in `C`, the
residual `‖T(x) - x‖` is a weak Lyapunov function for `x⋆` within `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.12 (ii). -/
@[blueprint "ctds:thm:discrete-monotonicity:ii:weak-lyapunov"
  (title := "The residual is a weak Lyapunov function for a unique fixed point")
  (statement := /-- Consider the time-invariant system $x(k+1) = T(x(k))$, with $T$ nonexpansive
    on $C$ and fixed-point set $E_T = \{z \in C : T(z) = z\} = \{x^\star\}$.  Then the residual
    $V_T(x) = \|T(x) - x\|$ is a weak Lyapunov function for $x^\star$ within $C$
    (\cref{ctds:sec:weakly-contracting:intro:weak-lyapunov:discrete}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.12 (ii). -/)
  (proof := /-- $V_T$ is continuous on $C$, $T$ being Lipschitz there, and nonnegative, being a
    norm.  Its zero set in $C$ is $E_T = \{x^\star\}$, since $\|T(z) - z\| = 0$ exactly when
    $T(z) = z$.  It is nonincreasing along every trajectory segment in $C$ by
    \cref{ctds:thm:discrete-monotonicity:ii}. -/)]
theorem isWeakLyapunovFunctionOn_norm_apply_sub_of_lipschitzOnWith
    (hF : ∀ k x, s.F k x () = T x)
    (hT : LipschitzOnWith 1 T C)
    (hzero : {z ∈ C | IsFixedPt T z} = {xstar}) :
    s.IsWeakLyapunovFunctionOn (fun x => ‖T x - x‖) {xstar} C := by
  refine ⟨(hT.continuousOn.sub continuousOn_id).norm, fun _ _ => norm_nonneg _, ?_,
    fun k₀ k₁ x hx hxC => IsTrajectoryOn.antitoneOn_norm_apply_sub_of_lipschitzOnWith hF hT hx hxC⟩
  simpa only [norm_eq_zero, sub_eq_zero, IsFixedPt] using hzero

/-- **The error to a fixed point does not increase**: for the time-invariant system `x⁺ = T(x)`,
with `T` nonexpansive on `C` and a fixed point `x⋆ ∈ C`, the error `‖x(k) - x⋆‖` is nonincreasing
along every trajectory segment with values in `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.12 (iii). -/
@[blueprint "ctds:thm:discrete-monotonicity:iii"
  (title := "The error to a fixed point does not increase")
  (statement := /-- Consider the time-invariant system $x(k+1) = T(x(k))$, with $T$ nonexpansive
    on $C$, and let $x^\star \in C$ with $T(x^\star) = x^\star$.  Every trajectory $x$ on
    $[k_0, k_1]$ (\cref{def:discreteSystem-isTrajectoryOn}) with values in $C$ satisfies, for the
    error function $V_{x^\star}(x) = \|x - x^\star\|$,
    \[ V_{x^\star}\bigl(x(k)\bigr) \le V_{x^\star}\bigl(x(j)\bigr),
      \qquad k_0 \le j \le k \le k_1. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.12 (iii). -/)
  (proof := /-- The constant sequence $k \mapsto x^\star$ is a trajectory, $x^\star$ being a
    fixed point, with values in $C$.  Apply \cref{ctds:thm:discrete-monotonicity:i} to $x$ and
    this constant trajectory, the system being nonexpansive on $C$ since its next-state maps are
    all $T$. -/)]
theorem IsTrajectoryOn.antitoneOn_norm_sub_of_lipschitzOnWith {x : ℕ → E} {k₀ k₁ : ℕ}
    (hF : ∀ k x, s.F k x () = T x)
    (hT : LipschitzOnWith 1 T C)
    (hxstar : xstar ∈ C)
    (hfix : IsFixedPt T xstar)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ico k₀ k₁))
    (hxC : MapsTo x (Icc k₀ k₁) C) :
    AntitoneOn (fun k => ‖x k - xstar‖) (Icc k₀ k₁) := by
  -- the system is nonexpansive on `C`, its next-state maps all being `T`
  have hs : s.IsContractingOn (fun _ => ()) C 1 := isContractingOn_of_lipschitzOnWith hF hT
  -- `x` and the constant trajectory at `x⋆`
  simpa only [dist_eq_norm] using hs.antitoneOn_dist (y := fun _ => xstar) hx
    (fun k _ => by simp [hF, hfix.eq]) hxC fun _ _ => hxstar

/-- **Trajectories are bounded when there is a fixed point**: for the time-invariant system
`x⁺ = T(x)`, with `T` nonexpansive on `C` and a fixed point `x⋆ ∈ C`, every trajectory on
`[k₀, ∞)` with values in `C` is bounded.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.12 (iii). -/
@[blueprint "ctds:thm:discrete-monotonicity:iii:bounded"
  (title := "Trajectories are bounded when there is a fixed point")
  (statement := /-- Consider the time-invariant system $x(k+1) = T(x(k))$, with $T$ nonexpansive
    on $C$, and let $x^\star \in C$ with $T(x^\star) = x^\star$.  Every trajectory $x$ on
    $[k_0, \infty)$ (\cref{def:discreteSystem-isTrajectoryOn}) with values in $C$ is bounded.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.12 (iii). -/)
  (proof := /-- By \cref{ctds:thm:discrete-monotonicity:iii} on $[k_0, k]$,
    $\|x(k) - x^\star\| \le \|x(k_0) - x^\star\|$ for every $k \ge k_0$, so $x$ stays in the
    closed ball of radius $\|x(k_0) - x^\star\|$ about $x^\star$. -/)]
theorem IsTrajectoryOn.isBounded_image_of_lipschitzOnWith {x : ℕ → E} {k₀ : ℕ}
    (hF : ∀ k x, s.F k x () = T x)
    (hT : LipschitzOnWith 1 T C)
    (hxstar : xstar ∈ C)
    (hfix : IsFixedPt T xstar)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici k₀))
    (hxC : MapsTo x (Ici k₀) C) :
    Bornology.IsBounded (x '' Ici k₀) := by
  refine (isBounded_closedBall (x := xstar) (r := ‖x k₀ - xstar‖)).subset ?_
  rintro _ ⟨k, hk, rfl⟩
  rw [mem_closedBall, dist_eq_norm]
  exact IsTrajectoryOn.antitoneOn_norm_sub_of_lipschitzOnWith (k₁ := k) hF hT hxstar hfix
    (fun j hj => hx j (Ico_subset_Ici_self hj)) (hxC.mono_left Icc_subset_Ici_self) ⟨le_rfl, hk⟩
    ⟨hk, le_rfl⟩ hk

/-- **Every fixed point is stable**: for the time-invariant system `x⁺ = T(x)`, with `T`
nonexpansive on a set `C` that it maps into itself and a fixed point `x⋆ ∈ C`, the fixed point is
stable relative to `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.12 (iii). -/
@[blueprint "ctds:thm:discrete-monotonicity:iii:stable"
  (title := "Every fixed point of a nonexpansive map is stable")
  (statement := /-- Consider the time-invariant system $x(k+1) = T(x(k))$, with
    $T(C) \subseteq C$ and $T$ nonexpansive on $C$, and let $x^\star \in C$ with
    $T(x^\star) = x^\star$.  Then $x^\star$ is stable relative to $C$
    (\cref{def:discreteSystem-stableOn}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.12 (iii). -/)
  (proof := /-- Given $\varepsilon > 0$, take $\delta = \varepsilon$.  A trajectory on
    $[k_0, \infty)$ with $x(k_0) \in C$ stays in $C$, since $T(C) \subseteq C$, so
    \cref{ctds:thm:discrete-monotonicity:iii} on $[k_0, k]$ gives
    $\|x(k) - x^\star\| \le \|x(k_0) - x^\star\| < \varepsilon$ for every $k \ge k_0$. -/)]
theorem stableOn_of_lipschitzOnWith
    (hF : ∀ k x, s.F k x () = T x)
    (hT : LipschitzOnWith 1 T C)
    (hTC : MapsTo T C C)
    (hxstar : xstar ∈ C)
    (hfix : IsFixedPt T xstar) :
    s.StableOn C xstar := by
  intro ε hε k₀
  refine ⟨ε, hε, fun x hx hx₀ hxε k hk => ?_⟩
  -- `x` stays in `C`, since `T(C) ⊆ C`
  have hxC := hx.mapsTo_of_mapsTo_vectorField
    (fun k _ => vectorField_eq_of_timeInvariant hF k ▸ hTC) hx₀
  exact (IsTrajectoryOn.antitoneOn_norm_sub_of_lipschitzOnWith (k₁ := k) hF hT hxstar hfix
    (fun j hj => hx j (Ico_subset_Ici_self hj)) (hxC.mono_left Icc_subset_Ici_self) ⟨le_rfl, hk⟩
    ⟨hk, le_rfl⟩ hk).trans_lt hxε

/-- **The error is a weak Lyapunov function for a fixed point**: for the time-invariant system
`x⁺ = T(x)`, with `T` nonexpansive on `C` and a fixed point `x⋆ ∈ C`, the error `‖x - x⋆‖` is a
weak Lyapunov function for `x⋆` within `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.12 (iii). -/
@[blueprint "ctds:thm:discrete-monotonicity:iii:weak-lyapunov-error"
  (title := "The error is a weak Lyapunov function for a fixed point")
  (statement := /-- Consider the time-invariant system $x(k+1) = T(x(k))$, with $T$ nonexpansive
    on $C$, and let $x^\star \in C$ with $T(x^\star) = x^\star$.  Then the error function
    $V_{x^\star}(x) = \|x - x^\star\|$ is a weak Lyapunov function for $x^\star$ within $C$
    (\cref{ctds:sec:weakly-contracting:intro:weak-lyapunov:discrete}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.12 (iii). -/)
  (proof := /-- $V_{x^\star}$ is continuous and nonnegative, being a norm; its zero set in $C$
    is $\{x^\star\}$ since $x^\star \in C$, and it is nonincreasing along every trajectory
    segment in $C$ by \cref{ctds:thm:discrete-monotonicity:iii}. -/)]
theorem isWeakLyapunovFunctionOn_norm_sub_of_lipschitzOnWith
    (hF : ∀ k x, s.F k x () = T x)
    (hT : LipschitzOnWith 1 T C)
    (hxstar : xstar ∈ C)
    (hfix : IsFixedPt T xstar) :
    s.IsWeakLyapunovFunctionOn (fun x => ‖x - xstar‖) {xstar} C := by
  refine ⟨by fun_prop, fun _ _ => norm_nonneg _, ?_, fun k₀ k₁ x hx hxC =>
    IsTrajectoryOn.antitoneOn_norm_sub_of_lipschitzOnWith hF hT hxstar hfix hx hxC⟩
  ext x
  simp only [mem_ofPred_eq, norm_sub_eq_zero_iff, mem_singleton_iff]
  exact ⟨And.right, fun h => ⟨h ▸ hxstar, h⟩⟩

/-- **The distance to the fixed-point set is a weak Lyapunov function for it**: for the
time-invariant system `x⁺ = T(x)`, with `T` nonexpansive on `C` and a fixed point `x⋆ ∈ C`, the
distance to the fixed-point set `E_T = {z ∈ C | T z = z}` is a weak Lyapunov function for `E_T`
within `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.12 (iii). -/
@[blueprint "ctds:thm:discrete-monotonicity:iii:weak-lyapunov-distance"
  (title := "The distance to the fixed-point set is a weak Lyapunov function")
  (statement := /-- Consider the time-invariant system $x(k+1) = T(x(k))$, with $T$ nonexpansive
    on $C$, and let the fixed-point set $E_T = \{z \in C : T(z) = z\}$ contain a point
    $x^\star$.  Then the distance function $V_{E_T}(x) = \operatorname{dist}(x, E_T)$ is a weak
    Lyapunov function for $E_T$ within $C$
    (\cref{ctds:sec:weakly-contracting:intro:weak-lyapunov:discrete}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.12 (iii). -/)
  (proof := /-- $V_{E_T}$ is $1$-Lipschitz, hence continuous, and nonnegative, being a
    distance.  Zero set: for $x \in C$, $\operatorname{dist}(x, E_T) = 0$ means, $E_T$ being
    nonempty, that $x$ is a limit of points $z_k \in E_T$; by continuity of $T$ on $C$,
    $T(x) - x = \lim (T(z_k) - z_k) = 0$, so $x \in E_T$.
    Conversely $V_{E_T}$ vanishes on $E_T$.  Decrease: for a trajectory segment $x$ in $C$,
    $j \le k$ and $z \in E_T$, \cref{ctds:thm:discrete-monotonicity:iii} at the fixed point $z$
    gives $\operatorname{dist}(x(k), E_T) \le \|x(k) - z\| \le \|x(j) - z\|$; take the infimum
    over $z \in E_T$. -/)]
theorem isWeakLyapunovFunctionOn_infDist_of_lipschitzOnWith
    (hF : ∀ k x, s.F k x () = T x)
    (hT : LipschitzOnWith 1 T C)
    (hxstar : xstar ∈ C)
    (hfix : IsFixedPt T xstar) :
    s.IsWeakLyapunovFunctionOn (fun x => infDist x {z ∈ C | IsFixedPt T z})
      {z ∈ C | IsFixedPt T z} C := by
  have hne : {z ∈ C | IsFixedPt T z}.Nonempty := ⟨xstar, hxstar, hfix⟩
  refine ⟨(continuous_infDist_pt _).continuousOn, fun _ _ => infDist_nonneg, ?_,
    fun k₀ k₁ x hx hxC a ha b hb hab => ?_⟩
  · -- a point of `C` at distance `0` from `E_T` is a limit of fixed points of `T`, so a fixed
    -- point, `T` being Lipschitz, hence continuous, on `C`
    ext x
    simp only [mem_ofPred_eq, ← mem_closure_iff_infDist_zero hne]
    refine ⟨fun ⟨hx, hcl⟩ => ⟨hx, ?_⟩, fun hx => ⟨hx.1, subset_closure hx⟩⟩
    have hT0 : T x - x ∈ closure {0} :=
      (((hT.continuousOn.sub continuousOn_id) x hx).mono (sep_subset _ _)).mem_closure hcl
        fun z hz => sub_eq_zero.2 hz.2
    rwa [closure_singleton, mem_singleton_iff, sub_eq_zero] at hT0
  · -- the error to every fixed point `z ∈ E_T` does not increase
    rw [le_infDist hne]
    intro z hz
    calc infDist (x b) {z ∈ C | IsFixedPt T z} ≤ dist (x b) z := infDist_le_dist_of_mem hz
      _ ≤ dist (x a) z := by
        simpa only [dist_eq_norm] using
          IsTrajectoryOn.antitoneOn_norm_sub_of_lipschitzOnWith hF hT hz.1 hz.2 hx hxC ha hb hab

/-- **Trajectories grow at most linearly, discrete time**: for the time-invariant system
`x⁺ = T(x)`, with `T` nonexpansive on `C`, every trajectory segment with values in `C` satisfies
`‖x(k)‖ ≤ ‖x(k₀)‖ + (k - k₀) ‖T(x(k₀)) - x(k₀)‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.12 (iv). -/
@[blueprint "ctds:thm:discrete-monotonicity:iv"
  (title := "Trajectories of a nonexpansive map grow at most linearly")
  (statement := /-- Consider the time-invariant system $x(k+1) = T(x(k))$, with $T$ nonexpansive
    on $C$.  Every trajectory $x$ on $[k_0, k_1]$ (\cref{def:discreteSystem-isTrajectoryOn})
    with values in $C$ satisfies
    \[ \|x(k)\| \le \|x(k_0)\| + (k - k_0) \, V_T\bigl(x(k_0)\bigr),
      \qquad k_0 \le k \le k_1, \]
    with the residual $V_T(x) = \|T(x) - x\|$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.12 (iv). -/)
  (proof := /-- Since $x(k) - x(k_0) = \sum_{j=k_0}^{k-1} \bigl(T(x(j)) - x(j)\bigr)$, the
    residual bound $V_T(x(j)) \le V_T(x(k_0))$ (\cref{ctds:thm:discrete-monotonicity:ii}) gives
    $\|x(k) - x(k_0)\| \le \sum_{j=k_0}^{k-1} V_T(x(j)) \le (k - k_0) V_T(x(k_0))$.  The triangle
    inequality gives the bound. -/)]
theorem IsTrajectoryOn.norm_le_of_lipschitzOnWith {x : ℕ → E} {k₀ k₁ : ℕ}
    (hF : ∀ k x, s.F k x () = T x)
    (hT : LipschitzOnWith 1 T C)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ico k₀ k₁))
    (hxC : MapsTo x (Icc k₀ k₁) C) :
    ∀ k ∈ Icc k₀ k₁, ‖x k‖ ≤ ‖x k₀‖ + (k - k₀ : ℝ) * ‖T (x k₀) - x k₀‖ := by
  intro k hk
  -- `x(k) - x(k₀)` is the sum of the residuals `T(x(j)) - x(j)`, `k₀ ≤ j < k`
  calc ‖x k‖ ≤ ‖x k₀‖ + ‖x k - x k₀‖ := norm_le_norm_add_norm_sub' _ _
    _ = ‖x k₀‖ + ‖∑ j ∈ Finset.Ico k₀ k, (x (j + 1) - x j)‖ := by
      rw [Finset.sum_Ico_sub x hk.1]
    _ = ‖x k₀‖ + ‖∑ j ∈ Finset.Ico k₀ k, (T (x j) - x j)‖ := by
      congr 2
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      rw [hx j ⟨hj.1, hj.2.trans_le hk.2⟩, vectorField_apply, hF]
    _ ≤ ‖x k₀‖ + ∑ j ∈ Finset.Ico k₀ k, ‖T (x j) - x j‖ := by gcongr; exact norm_sum_le _ _
    _ ≤ ‖x k₀‖ + ∑ j ∈ Finset.Ico k₀ k, ‖T (x k₀) - x k₀‖ := by
      gcongr with j hj
      rw [Finset.mem_Ico] at hj
      exact IsTrajectoryOn.antitoneOn_norm_apply_sub_of_lipschitzOnWith hF hT hx hxC
        ⟨le_rfl, hk.1.trans hk.2⟩ ⟨hj.1, hj.2.le.trans hk.2⟩ hj.1
    _ = ‖x k₀‖ + (k - k₀ : ℝ) * ‖T (x k₀) - x k₀‖ := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hk.1]

end TimeInvariant

section Unboundedness

variable {E U Y : Type*} [MetricSpace E] {s : DiscreteSystem E U Y} {u : ℕ → U} {C : Set E}

/-- **Shared unboundedness, discrete time**: for a system nonexpansive on `C` (contracting with
factor `1`), if one trajectory on `[k₀, ∞)` with values in `C` is unbounded, then so is every
other.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.12 (iv). -/
@[blueprint "ctds:thm:discrete-monotonicity:iv:unbounded"
  (title := "Shared unboundedness of trajectories, discrete time")
  (statement := /-- Let the discrete-time system be nonexpansive on $C$
    (\cref{ctds:def:discrete-contractivity}, factor $1$), and let $x$ and $y$ be trajectories on
    $[k_0, \infty)$ (\cref{def:discreteSystem-isTrajectoryOn}) with values in $C$.  If $x$ is
    unbounded, then $y$ is unbounded.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.12 (iv). -/)
  (proof := /-- For $k \ge k_0$, the triangle inequality and
    \cref{ctds:thm:discrete-monotonicity:i} on $[k_0, k]$ give
    \[ d\bigl(x(k), y(k_0)\bigr) \le d\bigl(x(k), y(k)\bigr) + d\bigl(y(k), y(k_0)\bigr)
      \le d\bigl(x(k_0), y(k_0)\bigr) + d\bigl(y(k), y(k_0)\bigr). \]
    If $y$ stayed within distance $R$ of $y(k_0)$, then $x$ would stay within distance
    $d(x(k_0), y(k_0)) + R$ of $y(k_0)$. -/)]
theorem IsContractingOn.not_isBounded_image {x y : ℕ → E} {k₀ : ℕ}
    (hs : s.IsContractingOn u C 1)
    (hx : s.IsTrajectoryOn u x (Ici k₀))
    (hy : s.IsTrajectoryOn u y (Ici k₀))
    (hxC : MapsTo x (Ici k₀) C)
    (hyC : MapsTo y (Ici k₀) C)
    (hx_unbdd : ¬ Bornology.IsBounded (x '' Ici k₀)) :
    ¬ Bornology.IsBounded (y '' Ici k₀) := by
  intro hy_bdd
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall (y k₀)).1 hy_bdd
  refine hx_unbdd ((isBounded_iff_subset_closedBall (y k₀)).2 ⟨dist (x k₀) (y k₀) + R, ?_⟩)
  rintro _ ⟨k, hk, rfl⟩
  rw [mem_closedBall]
  calc dist (x k) (y k₀) ≤ dist (x k) (y k) + dist (y k) (y k₀) := dist_triangle _ _ _
    _ ≤ dist (x k₀) (y k₀) + R := add_le_add
      (hs.antitoneOn_dist (k₁ := k) (fun j hj => hx j (Ico_subset_Ici_self hj))
        (fun j hj => hy j (Ico_subset_Ici_self hj)) (hxC.mono_left Icc_subset_Ici_self)
        (hyC.mono_left Icc_subset_Ici_self) ⟨le_rfl, hk⟩ ⟨hk, le_rfl⟩ hk)
      (hR ⟨k, hk, rfl⟩)

end Unboundedness

end DiscreteSystem
