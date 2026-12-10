/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Contraction.Systems.Defs
public import ControlLib.Stability.Continuous.Defs
public import ControlLib.Stability.Discrete.Defs
public import ControlLib.Analysis.PositiveDefinite
public import ControlLib.Analysis.SublevelSet
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Architect
import ControlLib.Analysis.FixedPoint
import ControlLib.Contraction.Systems.ContractionBound

/-!
# Globally exponentially stable equilibria of contracting systems

A strongly contracting system has a unique equilibrium (a fixed point, in discrete time) on a
closed invariant set, globally exponentially stable relative to that set, with two canonical
Lyapunov functions: the distance to the equilibrium and the size of the vector field (the
residual, in discrete time).

## Continuous time

For a system infinitesimally contracting with rate `c` on a forward invariant set `C`:

* `ContinuousSystem.IsInfinitesimallyContractingOn.norm_stateTransitionMap_sub_le` — the flow
  map satisfies `‖φ(t; t₀, x₀) - φ(t; t₀, y₀)‖ ≤ e^{-c(t-t₀)} ‖x₀ - y₀‖`;
  `ContinuousSystem.IsInfinitesimallyContractingOn.contractingWith_stateTransitionMap` — for
  `c > 0` and `t > t₀` it is a contraction of `C` with factor `e^{-c(t-t₀)}`.

For a time-invariant system `ẋ = F(x)` with `osL(F) ≤ -c` on a forward invariant set `C`, `c > 0`:

* `ContinuousSystem.existsUnique_equilibrium_of_oneSidedLipschitz_le` — for `C` closed and
  nonempty, with solutions from `C` forward complete, `F` has exactly one zero `x⋆ ∈ C`;
  `existsUnique_eq_zero_of_oneSidedLipschitz_le` — on the whole of a finite-dimensional space
  these solutions exist, for `F` continuous;
* `ContinuousSystem.globallyExponentiallyStableOn_of_oneSidedLipschitz_le` — `x⋆` is globally
  exponentially stable relative to `C`;
* `ContinuousSystem.IsTrajectoryOn.norm_apply_le_of_oneSidedLipschitz_le` — the speed `‖F(x)‖`
  decays with rate `c` along trajectories in `C`, for `F` continuous on `C`;
  `isPositiveDefiniteOn_norm_apply_of_oneSidedLipschitz_le`,
  `hasCompactSublevelsOn_norm_apply_of_oneSidedLipschitz_le` — it is positive definite and
  proper relative to `C`;
* `mul_norm_sub_le_norm_apply_of_oneSidedLipschitz_le`,
  `norm_apply_le_lipschitzConstant_mul_norm_sub` — the error and the speed are commensurate,
  `c ‖x - x⋆‖ ≤ ‖F(x)‖ ≤ Lip(F) ‖x - x⋆‖`;
* `ContinuousSystem.IsTrajectoryOn.norm_sub_le_integral_of_oneSidedLipschitz_le` — trajectories
  in `C` have finite length.

In a norm `N : VectorNorm ℝ E` of a finite-dimensional `E`, with `osL ≤ -c` in `N`:
`ContinuousSystem.IsContractingOn.of_vectorNorm_oneSidedLipschitz_le` (contraction in
`N (x - y)`),
`ContinuousSystem.globallyExponentiallyStableWithRateOn_of_vectorNorm_oneSidedLipschitz_le` and
`existsUnique_eq_zero_of_vectorNorm_oneSidedLipschitz_le`.

## Discrete time

For a system contracting with factor `ρ` on a set `C` that its next-state maps send into itself:

* `DiscreteSystem.IsContractingOn.dist_trajectoryFrom_le` — the transition map satisfies
  `d(ψ_{k₀,k}(x₀), ψ_{k₀,k}(y₀)) ≤ ρ^{k-k₀} d(x₀, y₀)`;
  `DiscreteSystem.IsContractingOn.contractingWith_trajectoryFrom` — for `ρ < 1` and `k > k₀` it
  is a contraction of `C` with factor `ρ^{k-k₀}`.

For a time-invariant map `T`, `ρ`-Lipschitz on a set `C` that it sends into itself, with a fixed
point `x⋆ ∈ C` (which exists and is unique when `E` is complete and `C` is closed and nonempty,
by Banach's theorem):

* `DiscreteSystem.globallyExponentiallyStableOn_of_lipschitzOnWith` — `x⋆` is globally
  exponentially stable relative to `C`;
* `LipschitzOnWith.norm_apply_sub_lt`, `LipschitzOnWith.norm_apply_apply_sub_apply_lt` — both
  strictly decrease off `x⋆`, the decrease condition of Lyapunov's theorem;
* `LipschitzOnWith.one_sub_mul_norm_sub_le`, `LipschitzOnWith.norm_apply_sub_self_le` — the two
  are commensurate, `(1 - ρ) ‖x - x⋆‖ ≤ ‖T x - x‖ ≤ (1 + ρ) ‖x - x⋆‖`;
  `LipschitzOnWith.isPositiveDefiniteOn_norm_apply_sub`,
  `LipschitzOnWith.hasCompactSublevelsOn_norm_apply_sub` — so the residual is positive definite
  and proper relative to `C`;
* `LipschitzOnWith.summable_norm_iterate_succ_sub`, `LipschitzOnWith.tsum_norm_iterate_succ_sub_le`
  — orbits have finite length; `LipschitzOnWith.norm_iterate_sub_le_of_log_div_le` — an a-priori
  number of iterations reaching a tolerance; `LipschitzOnWith.apply_eq_of_lipschitzOnWith_zero`
  — at `ρ = 0` one iteration reaches `x⋆`.
-/

@[expose] public section

open Set Function Filter Topology Metric
open scoped NNReal LogNorm Lipschitz

/-! ## Continuous time -/

namespace ContinuousSystem

section TransitionMap

variable {E U Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {s : ContinuousSystem E U Y} {u : ℝ → U} {C : Set E} {c : ℝ}

/-- **The flow map of a contracting system**: if the system is infinitesimally contracting with
rate `c` on a forward invariant set `C`, then
`‖φ(t; t₀, x₀) - φ(t; t₀, y₀)‖ ≤ e^{-c(t-t₀)} ‖x₀ - y₀‖` for `x₀, y₀ ∈ C` and every time `t` up
to which the solutions from `x₀` and `y₀` exist.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.1 (i). -/
@[blueprint "ctds:thm:main-contractivity-result:i"
  (title := "From strong contraction to flow map contractivity")
  (statement := /-- Let $C$ be forward invariant (\cref{def:continuousSystem-isForwardInvariant})
    and let the system be infinitesimally contracting with rate $c$ on $C$
    (\cref{def:continuousSystem-isInfinitesimallyContractingOn}).  For $x_0, y_0 \in C$ and every
    $t$ in the existence intervals from $(t_0, x_0)$ and from $(t_0, y_0)$
    (\cref{def:continuousSystem-existenceInterval}), the state transition map
    (\cref{def:continuousSystem-stateTransitionMap}) satisfies
    \[ \bigl\|\varphi(t; t_0, x_0) - \varphi(t; t_0, y_0)\bigr\|
      \le e^{-c(t - t_0)} \, \|x_0 - y_0\|. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.1 (i). -/)
  (proof := /-- Since $t$ is in both existence intervals, $\varphi(t; t_0, x_0)$ and
    $\varphi(t; t_0, y_0)$ are the values at $t$ of trajectories on $[t_0, t]$ starting at $x_0$
    and at $y_0$ (\cref{def:continuousSystem-stateTransitionMap}), with values in $C$ by forward
    invariance; no uniqueness of solutions is needed.  The contraction bound
    (\cref{thm:continuousSystem-isInfinitesimallyContractingOn-isContractingOn}), the integral
    form of the differential inequality
    $D^{+}\|x(t) - y(t)\| \le -c \|x(t) - y(t)\|$ (\cref{ctds:thm:main-equivalence:iii-iv})
    combined with the Gr\"onwall--Bellman comparison lemma (\cref{ctds:ex:comparison-lemma:i}),
    applied to these two trajectories at time $t$ gives the estimate.  At $t = t_0$ it holds with
    equality, and for $t < t_0$ the existence interval is empty. -/)]
theorem IsInfinitesimallyContractingOn.norm_stateTransitionMap_sub_le {x₀ y₀ : E} {t₀ t : ℝ}
    (hs : s.IsInfinitesimallyContractingOn u C c)
    (hC : s.IsForwardInvariant u C)
    (hx₀ : x₀ ∈ C)
    (hy₀ : y₀ ∈ C)
    (htx : t ∈ s.existenceInterval u t₀ x₀)
    (hty : t ∈ s.existenceInterval u t₀ y₀) :
    ‖s.stateTransitionMap u t t₀ x₀ - s.stateTransitionMap u t t₀ y₀‖ ≤
      Real.exp (-c * (t - t₀)) * ‖x₀ - y₀‖ := by
  obtain ⟨x, hx₀', hx, hφx⟩ := exists_isTrajectoryOn_stateTransitionMap_eq htx
  obtain ⟨y, hy₀', hy, hφy⟩ := exists_isTrajectoryOn_stateTransitionMap_eq hty
  rw [hφx, hφy, ← hx₀', ← hy₀']
  rcases htx.1.eq_or_lt with rfl | ht
  · simp
  -- the contraction bound for the two trajectories, which stay in `C`
  exact hs.isContractingOn t₀ t ht x y hx hy (hC t₀ t x hx (hx₀' ▸ hx₀))
    (hC t₀ t y hy (hy₀' ▸ hy₀)) t ⟨ht.le, le_rfl⟩

/-- **The flow map is a contraction**: for `c > 0`, `t > t₀`, and solutions from every point of
the forward invariant set `C` existing up to `t`, the flow map `x₀ ↦ φ(t; t₀, x₀)`, restricted to
`C`, is a contraction of `C` with factor `e^{-c(t-t₀)}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.1 (i). -/
@[blueprint "ctds:thm:main-contractivity-result:i:contraction"
  (title := "The flow map of a strongly contracting system is a contraction")
  (statement := /-- Let $C$ be forward invariant (\cref{def:continuousSystem-isForwardInvariant})
    and let the system be strongly infinitesimally contracting with rate $c > 0$ on $C$
    (\cref{def:continuousSystem-isInfinitesimallyContractingOn}).  Let $t > t_0$ be such that
    the flow is defined on $C$ up to $t$: $t$ is in the existence interval from $(t_0, x_0)$
    (\cref{def:continuousSystem-existenceInterval}) for every $x_0 \in C$.  Then the flow map
    $x_0 \mapsto \varphi(t; t_0, x_0)$ (\cref{def:continuousSystem-stateTransitionMap}), as a map
    of the metric space $C$ into itself
    (\cref{lem:continuousSystem-isForwardInvariant-mapsTo-stateTransitionMap}), is a contraction
    with contraction factor $e^{-c(t - t_0)}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.1 (i). -/)
  (proof := /-- The estimate \cref{ctds:thm:main-contractivity-result:i} is the Lipschitz bound
    with constant $e^{-c(t - t_0)}$, and $e^{-c(t - t_0)} < 1$ since $c > 0$ and
    $t > t_0$. -/)]
theorem IsInfinitesimallyContractingOn.contractingWith_stateTransitionMap {t₀ t : ℝ}
    (hs : s.IsInfinitesimallyContractingOn u C c)
    (hc : 0 < c)
    (hC : s.IsForwardInvariant u C)
    (hdef : ∀ x₀ ∈ C, t ∈ s.existenceInterval u t₀ x₀)
    (ht : t₀ < t) :
    ContractingWith (Real.exp (-c * (t - t₀))).toNNReal
      ((hC.mapsTo_stateTransitionMap t t₀).restrict (s.stateTransitionMap u t t₀) C C) := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun x₀ y₀ => ?_⟩
  · -- `e^{-c(t - t₀)} < 1`
    rw [Real.toNNReal_lt_one, Real.exp_lt_one_iff]
    nlinarith
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm,
    dist_eq_norm]
  exact hs.norm_stateTransitionMap_sub_le hC x₀.2 y₀.2 (hdef x₀ x₀.2) (hdef y₀ y₀.2)

end TransitionMap

section TimeInvariant

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {s : ContinuousSystem E Unit Y} {F : E → E} {C : Set E} {c : ℝ} {xstar : E}

/-- **Unique equilibrium**: for the time-invariant system `ẋ = F(x)`, with `osL(F) ≤ -c` on `C`,
`c > 0`, `C` closed, nonempty and forward invariant, and solutions from `C` forward complete
from time `0`, the vector field has exactly one zero in `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.1 (ii). -/
@[blueprint "ctds:thm:main-contractivity-result:ii:equilibrium"
  (title := "A strongly contracting vector field has a unique equilibrium")
  (statement := /-- Consider the time-invariant system $\dot x = F(x)$, strongly infinitesimally
    contracting with rate $c > 0$ on $C$: $\operatorname{osL}(F) \le -c$ on $C$
    (\cref{def:oneSidedLipschitz}).  Let $C$ be closed, nonempty and forward invariant
    (\cref{def:continuousSystem-isForwardInvariant}), with solutions from $C$ forward complete
    from time $0$ (\cref{def:continuousSystem-isForwardCompleteOn}): from every $x_0 \in C$ the
    solution exists on $[0, \infty)$.  Then $F$ has a unique equilibrium $x^\star \in C$:
    $F(x^\star) = 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.1 (ii). -/)
  (proof := /-- The closed set $C$ is complete, and the unit-flow map
    $\phi(x) = \varphi(1; 0, x)$ is defined on all of $C$ by forward completeness (extend the
    trivial trajectory on $[0, 0]$), so it is a contraction
    of $C$ with factor $e^{-c}$ (\cref{ctds:thm:main-contractivity-result:i:contraction}).
    Banach's theorem (\cref{ctds:thm:BCT:i}) gives a unique fixed point $\bar x \in C$ of
    $\phi$.  For $\tau \ge 0$, the point $\varphi(\tau; 0, \bar x)$ is again a fixed point of
    $\phi$: the solution from $\bar x$ exists on $[0, \infty)$ and stays in $C$, by time
    invariance its shifts are solutions
    (\cref{lem:continuousSystem-isTrajectoryOn-comp-add-of-vectorField-eq}), and solutions are
    unique in $C$
    (\cref{thm:continuousSystem-isInfinitesimallyContractingOn-hasUniqueSolutionsOn}).  So the
    solution from $\varphi(\tau; 0, \bar x)$ is its shift by $\tau$, and its shift by $1$,
    which starts at $\phi(\bar x) = \bar x$, is the solution itself:
    $\phi(\varphi(\tau; 0, \bar x)) = \varphi(\tau + 1; 0, \bar x)
    = \varphi(\tau; 0, \bar x)$.  By uniqueness of the fixed
    point, the trajectory from $\bar x$ is constant, and the integral equation
    $0 = \bar x - \bar x = \int_0^b F(\bar x)\,\mathrm{d}\tau = b F(\bar x)$ gives
    $F(\bar x) = 0$.  If $p, q \in C$ are equilibria, their constant trajectories
    (\cref{lem:continuousSystem-isTrajectoryOn-const}) satisfy the contraction bound
    (\cref{thm:continuousSystem-isInfinitesimallyContractingOn-isContractingOn}):
    $\|p - q\| \le e^{-c} \|p - q\|$, so $p = q$. -/)]
theorem existsUnique_equilibrium_of_oneSidedLipschitz_le
    (hF : ∀ t x, s.F t x () = F x)
    (hosL : osL F on C ≤ ((-c : ℝ) : EReal))
    (hc : 0 < c)
    (hC_closed : IsClosed C)
    (hC_ne : C.Nonempty)
    (hC : s.IsForwardInvariant (fun _ => ()) C)
    (hcomplete : s.IsForwardCompleteOn (fun _ => ()) 0 C) :
    ∃! xstar ∈ C, F xstar = 0 := by
  have hfield := vectorField_eq_of_timeInvariant (s := s) (u := fun _ => ()) hF
  have hs : s.IsInfinitesimallyContractingOn (fun _ => ()) C c :=
    isInfinitesimallyContractingOn_of_oneSidedLipschitz_le hF hosL
  -- from every point of `C` the solution exists on `[0, ∞)`
  -- (`IsForwardCompleteOn.exists_isTrajectoryOn`), and stays in `C`
  have hyC : ∀ y, s.IsTrajectoryOn (fun _ => ()) y (Ici 0) → y 0 ∈ C → ∀ t ≥ 0, y t ∈ C :=
    fun y hy h0 => hy.mapsTo_of_isForwardInvariant hC h0
  -- such a solution is the flow
  have hφ : ∀ y, s.IsTrajectoryOn (fun _ => ()) y (Ici 0) → y 0 ∈ C → ∀ t ≥ 0,
      s.stateTransitionMap (fun _ => ()) t 0 (y 0) = y t := fun y hy h0 t ht =>
    (eq_stateTransitionMap_of_isForwardInvariant hs.hasUniqueSolutionsOn hC
      (hy.mono Icc_subset_Ici_self) h0 t ⟨ht, le_rfl⟩).symm
  -- time shifts of solutions on `[0, ∞)` are solutions on `[0, ∞)`
  have hshift : ∀ y, s.IsTrajectoryOn (fun _ => ()) y (Ici 0) → ∀ d ≥ (0 : ℝ),
      s.IsTrajectoryOn (fun _ => ()) (fun t => y (t + d)) (Ici 0) := fun y hy d hd =>
    (hy.comp_add_of_vectorField_eq (T := d) fun t => by rw [hfield, hfield]).mono fun t ht => by
      rw [mem_neg_vadd_set_iff, vadd_eq_add, mem_Ici]
      exact add_nonneg hd ht
  -- the unit-flow map is a contraction of the complete space `C`, with a unique fixed point
  have : CompleteSpace C := hC_closed.completeSpace_coe
  have : Nonempty C := hC_ne.to_subtype
  obtain ⟨xbar, hxbar, huniq⟩ := ContractingWith.banach_existsUniqueFixedPt
    (hs.contractingWith_stateTransitionMap hc hC (fun x₀ hx₀ => by
      obtain ⟨y, hy, hy0⟩ := hcomplete.exists_isTrajectoryOn hx₀
      exact ⟨zero_le_one, y, hy0, hy.mono Icc_subset_Ici_self⟩) zero_lt_one)
  obtain ⟨y, hy, hy0⟩ := hcomplete.exists_isTrajectoryOn xbar.2
  have hy0C : y 0 ∈ C := hy0 ▸ xbar.2
  -- the solution from `xbar` is `1`-periodic: shifted by `1` it starts at `φ(1; 0, xbar) = xbar`
  have hper : ∀ t ≥ 0, y (t + 1) = y t := fun t ht =>
    hs.hasUniqueSolutionsOn 0 t _ y ((hshift y hy 1 zero_le_one).mono Icc_subset_Ici_self)
      (hy.mono Icc_subset_Ici_self) (fun r hr => hyC y hy hy0C (r + 1) (by linarith [hr.1]))
      (fun r hr => hyC y hy hy0C r hr.1)
      (by rw [zero_add, ← hφ y hy hy0C 1 zero_le_one, hy0]; exact congrArg Subtype.val hxbar)
      ⟨ht, le_rfl⟩
  -- so each `y τ` is a fixed point of the unit-flow map, hence `xbar`
  have hconst : ∀ τ ≥ 0, y τ = xbar := fun τ hτ =>
    congrArg Subtype.val (huniq ⟨y τ, hyC y hy hy0C τ hτ⟩ (Subtype.ext (by
      have h1 := hφ _ (hshift y hy τ hτ) (by simpa using hyC y hy hy0C τ hτ) 1 zero_le_one
      simp only [zero_add] at h1
      change s.stateTransitionMap (fun _ => ()) 1 0 (y τ) = y τ
      rw [h1, add_comm 1 τ, hper τ hτ])))
  -- the constant solution satisfies `0 = xbar - xbar = ∫₀¹ F(xbar) = F(xbar)`
  have hFx : F xbar = 0 := by
    obtain ⟨-, h⟩ := hy 0 1 zero_le_one Icc_subset_Ici_self
    rw [intervalIntegral.integral_congr (g := fun _ => F xbar) fun τ hτ => by
      rw [uIcc_of_le zero_le_one] at hτ
      simp only [hfield, hconst τ hτ.1], hconst 1 zero_le_one, hconst 0 le_rfl, sub_self,
      intervalIntegral.integral_const] at h
    simpa using h.symm
  refine ⟨xbar, ⟨xbar.2, hFx⟩, fun p ⟨hp, hFp⟩ => ?_⟩
  -- two equilibria: the contraction bound for their constant solutions,
  -- `‖p - xbar‖ ≤ e^{-c} ‖p - xbar‖`
  have hb := hs.isContractingOn 0 1 zero_lt_one (fun _ => p) (fun _ => xbar)
    (isTrajectoryOn_const fun t => by rw [hfield, hFp])
    (isTrajectoryOn_const fun t => by rw [hfield, hFx])
    (fun _ _ => hp) (fun _ _ => xbar.2) 1 ⟨zero_le_one, le_rfl⟩
  have hlt : Real.exp (-c * (1 - 0)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  nlinarith [norm_nonneg (p - xbar)]

/-- **Global exponential stability of the equilibrium**: for the time-invariant system
`ẋ = F(x)`, with `osL(F) ≤ -c` on a forward invariant set `C`, `c > 0`, and an equilibrium
`x⋆ ∈ C`, the equilibrium is globally exponentially stable relative to `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.1 (ii). -/
@[blueprint "ctds:thm:main-contractivity-result:ii"
  (title := "From strong contraction to global exponential stability")
  (statement := /-- Consider the time-invariant system $\dot x = F(x)$, strongly infinitesimally
    contracting with rate $c > 0$ on $C$: $\operatorname{osL}(F) \le -c$ on $C$
    (\cref{def:oneSidedLipschitz}), with $C$ forward invariant
    (\cref{def:continuousSystem-isForwardInvariant}).  If $x^\star \in C$ is an equilibrium,
    $F(x^\star) = 0$, then $x^\star$ is globally exponentially stable relative to $C$
    (\cref{def:continuousSystem-globallyExponentiallyStableOn}).  Under the hypotheses of
    \cref{ctds:thm:main-contractivity-result:ii:equilibrium}, such an
    equilibrium exists and is unique.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.1 (ii). -/)
  (proof := /-- A trajectory on $[t_0, t_1]$ starting in $C$ stays in $C$, and so does the
    constant trajectory at $x^\star$ (\cref{lem:continuousSystem-isTrajectoryOn-const}).  The
    contraction bound (\cref{thm:continuousSystem-isInfinitesimallyContractingOn-isContractingOn})
    applied to the two gives, for every trajectory on $[t_0, t_1]$ with $x(t_0) \in C$,
    $\|x(t) - x^\star\| \le e^{-c(t - t_0)} \|x(t_0) - x^\star\|$: the exponential estimate
    with constant $1$ and rate $c$. -/)]
theorem globallyExponentiallyStableOn_of_oneSidedLipschitz_le
    (hF : ∀ t x, s.F t x () = F x)
    (hosL : osL F on C ≤ ((-c : ℝ) : EReal))
    (hc : 0 < c)
    (hC : s.IsForwardInvariant (fun _ => ()) C)
    (hxstar : xstar ∈ C)
    (hfix : F xstar = 0) :
    s.GloballyExponentiallyStableOn C xstar := by
  have hs : s.IsInfinitesimallyContractingOn (fun _ => ()) C c :=
    .of_forall fun t => vectorField_eq_of_timeInvariant hF t ▸ hosL
  refine ⟨1, one_pos, c, hc, fun t₀ _ t₁ x hx hx₀ t ht => ?_⟩
  rw [one_mul, mul_comm]
  rcases ht.1.eq_or_lt with rfl | ht'
  · simp
  -- the contraction bound for `x` and the constant solution at `x⋆`, both in `C`
  exact hs.isContractingOn t₀ t ht' x (fun _ => xstar) (hx.mono (Icc_subset_Icc_right ht.2))
    (isTrajectoryOn_const fun r => by rw [vectorField_eq_of_timeInvariant hF, hfix])
    (hC t₀ t x (hx.mono (Icc_subset_Icc_right ht.2)) hx₀) (fun _ _ => hxstar) t
    ⟨ht'.le, le_rfl⟩

/-- **The speed function decays exponentially**: for the time-invariant system `ẋ = F(x)`, with
`F` continuous on `C` and `osL(F) ≤ -c` on `C`, along every trajectory segment with values in `C`
the speed `‖F(x(t))‖` decays with rate `c`: `‖F(x(t))‖ ≤ e^{-c(t-σ)} ‖F(x(σ))‖` for `σ ≤ t`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.1 (ii). -/
@[blueprint "ctds:thm:main-contractivity-result:ii:speed-decay"
  (title := "The speed function decays exponentially")
  (statement := /-- Consider the time-invariant system $\dot x = F(x)$, with $F$ continuous on
    $C$ and $\operatorname{osL}(F) \le -c$ on $C$ (\cref{def:oneSidedLipschitz}).  Every
    trajectory $x$ on $[t_0, t_1]$ (\cref{def:continuousSystem-isTrajectoryOn}) with values in
    $C$ satisfies, for the speed function $V_F(x) = \|F(x)\|$,
    \[ V_F\bigl(x(t)\bigr) \le e^{-c(t - \sigma)} \, V_F\bigl(x(\sigma)\bigr),
      \qquad t_0 \le \sigma \le t \le t_1. \]
    This is the decrease condition of a global Lyapunov function in the trajectory form of
    \cref{thm:continuousSystem-globallyAsymptoticallyStableOn-of-exponential-decrease-complete}.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.1 (ii). -/)
  (proof := /-- Let $\sigma < t$ and $0 < h \le t - \sigma$.  By time invariance,
    $\tau \mapsto x(\tau + h)$ is a trajectory on $[\sigma, t - h]$
    (\cref{lem:continuousSystem-isTrajectoryOn-comp-add}) with values in $C$, and the contraction
    bound (\cref{thm:continuousSystem-isInfinitesimallyContractingOn-isContractingOn}) applied to
    it and to $x$ gives
    \[ \|x(t) - x(t - h)\| \le e^{-c(t - h - \sigma)} \, \|x(\sigma + h) - x(\sigma)\|. \]
    Since $F$ is continuous on $C$ and $x$ is continuous with values in $C$, $x$ is a classical
    solution on $[t_0, t_1]$
    (\cref{thm:continuousSystem-isTrajectoryOn-iff-isIntegralCurveOn-of-continuous}).  Divide by
    $h$ and let $h \to 0^{+}$: the left side tends to $\|F(x(t))\|$ (left derivative at $t$) and
    the right side to $e^{-c(t - \sigma)} \|F(x(\sigma))\|$ (right derivative at
    $\sigma$). -/)]
theorem IsTrajectoryOn.norm_apply_le_of_oneSidedLipschitz_le {x : ℝ → E} {t₀ t₁ : ℝ}
    (hF : ∀ t x, s.F t x () = F x)
    (hFc : ContinuousOn F C)
    (hosL : osL F on C ≤ ((-c : ℝ) : EReal))
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ t₁))
    (hxC : MapsTo x (Icc t₀ t₁) C) :
    ∀ t ∈ Icc t₀ t₁, ∀ σ ∈ Icc t₀ t, ‖F (x t)‖ ≤ Real.exp (-c * (t - σ)) * ‖F (x σ)‖ := by
  intro t ht σ hσ
  rcases hσ.2.eq_or_lt with rfl | hσt
  · simp
  have hvf : ∀ τ, s.vectorField (fun _ => ()) τ = F := fun τ => funext (hF τ)
  -- the system is infinitesimally contracting with rate `c` on `C`
  have hcontr := (show s.IsInfinitesimallyContractingOn (fun _ => ()) C c from
    Eventually.of_forall fun τ => by rw [hvf τ]; exact hosL).isContractingOn
  -- for `0 < h < t - σ`, the contraction bound for `τ ↦ x (τ + h)` and `x` on `[σ, t - h]`
  have hstep : ∀ h ∈ Ioo 0 (t - σ),
      ‖x t - x (t - h)‖ ≤ Real.exp (-c * (t - h - σ)) * ‖x (σ + h) - x σ‖ := by
    intro h hh
    have hsub : Icc σ (t - h) ⊆ Icc t₀ t₁ := Icc_subset_Icc hσ.1 (by linarith [hh.1, ht.2])
    have hmaps : MapsTo (· + h) (Icc σ (t - h)) (Icc t₀ t₁) := fun τ hτ =>
      show τ + h ∈ Icc t₀ t₁ from ⟨by linarith [hσ.1, hτ.1, hh.1], by linarith [hτ.2, ht.2]⟩
    have hshift : s.IsTrajectoryOn (fun _ => ()) (fun τ => x (τ + h)) (Icc σ (t - h)) :=
      hx.comp_add_of_mapsTo (fun τ τ' => funext fun z => funext fun _ =>
        (hF τ z).trans (hF τ' z).symm) h hmaps
    simpa only [sub_add_cancel] using hcontr σ (t - h) (by linarith [hh.2]) _ _ hshift
      (hx.mono hsub) (fun τ hτ => hxC (hmaps hτ)) (fun τ hτ => hxC (hsub hτ)) (t - h)
      ⟨by linarith [hh.2], le_rfl⟩
  -- `x` is a classical solution on `[t₀, t₁]`; its one-sided derivatives at `σ` and `t`
  have hderiv : IsIntegralCurveOn x (s.vectorField (fun _ => ())) (Icc t₀ t₁) :=
    hx.isIntegralCurveOn ordConnected_Icc (by
      simp only [hvf]
      exact hFc.comp (hx.continuousOn ordConnected_Icc) hxC)
  have hIoo : Ioo σ t ⊆ Icc t₀ t₁ := Ioo_subset_Icc_self.trans (Icc_subset_Icc hσ.1 ht.2)
  have hnhds : Ioo (0 : ℝ) (t - σ) ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT (by linarith)
  have hlim_t : Tendsto (fun h => ‖slope x t (t - h)‖) (𝓝[>] 0) (𝓝 ‖F (x t)‖) := by
    have hd := (hderiv t ht).mono hIoo
    rw [hvf] at hd
    refine ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 hd).norm.comp
      (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have hc : Tendsto (fun h : ℝ => t - h) (𝓝 0) (𝓝 (t - 0)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_zero] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [hnhds] with h hh
      exact ⟨by linarith [hh.2], by linarith [hh.1]⟩
  have hlim_σ : Tendsto (fun h => ‖slope x σ (σ + h)‖) (𝓝[>] 0) (𝓝 ‖F (x σ)‖) := by
    have hd := (hderiv σ ⟨hσ.1, hσ.2.trans ht.2⟩).mono hIoo
    rw [hvf] at hd
    refine ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 hd).norm.comp
      (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have hc : Tendsto (fun h : ℝ => σ + h) (𝓝 0) (𝓝 (σ + 0)) :=
        tendsto_const_nhds.add tendsto_id
      rw [add_zero] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [hnhds] with h hh
      exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  -- divide the step bound by `h` and let `h → 0⁺`
  refine le_of_tendsto_of_tendsto hlim_t
    (Tendsto.mul (f := fun h => Real.exp (-c * (t - h - σ))) ?_ hlim_σ) ?_
  · simpa only [sub_zero] using ((by fun_prop : Continuous fun h : ℝ =>
      Real.exp (-c * (t - h - σ))).tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [hnhds] with h hh
    rw [slope_def_module, slope_def_module, norm_smul, norm_smul, norm_sub_rev (x (t - h)),
      show t - h - t = -h by ring, show σ + h - σ = h by ring, norm_inv, norm_inv, norm_neg,
      Real.norm_of_nonneg hh.1.le, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hstep h hh) (inv_nonneg.2 hh.1.le)

/-- **Finite length**: for the time-invariant system `ẋ = F(x)`, with `F` continuous on `C` and
`osL(F) ≤ -c` on `C`, a trajectory segment with values in `C` moves between times `t ≤ t'` at
most `‖F(x(t₀))‖ ∫_t^{t'} e^{-c(τ - t₀)} dτ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 5.3 (2). -/
@[blueprint "ctds:eq:finite-length-proof"
  (title := "Trajectories of a strongly contracting system have finite length")
  (statement := /-- Consider the time-invariant system $\dot x = F(x)$, with $F$ continuous on
    $C$ and $\operatorname{osL}(F) \le -c$ on $C$ (\cref{def:oneSidedLipschitz}).  Every
    trajectory $x$ on $[t_0, t_1]$ (\cref{def:continuousSystem-isTrajectoryOn}) with values in
    $C$ satisfies
    \[ \|x(t') - x(t)\| \le \|F(x(t_0))\| \int_t^{t'} e^{-c(\tau - t_0)}\,\mathrm{d}\tau,
      \qquad t_0 \le t \le t' \le t_1. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~5.3 (2). -/)
  (proof := /-- $x(t') - x(t) = \int_t^{t'} F(x(\tau))\,\mathrm{d}\tau$
    (\cref{def:continuousSystem-isTrajectoryOn}); bound the norm of the integral by the integral
    of the norm and use the speed decay
    $\|F(x(\tau))\| \le e^{-c(\tau - t_0)} \|F(x(t_0))\|$
    (\cref{ctds:thm:main-contractivity-result:ii:speed-decay}). -/)]
theorem IsTrajectoryOn.norm_sub_le_integral_of_oneSidedLipschitz_le {x : ℝ → E} {t₀ t₁ t t' : ℝ}
    (hF : ∀ t x, s.F t x () = F x)
    (hFc : ContinuousOn F C)
    (hosL : osL F on C ≤ ((-c : ℝ) : EReal))
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ t₁))
    (hxC : MapsTo x (Icc t₀ t₁) C)
    (ht : t₀ ≤ t)
    (htt' : t ≤ t')
    (ht' : t' ≤ t₁) :
    ‖x t' - x t‖ ≤ ‖F (x t₀)‖ * ∫ τ in t..t', Real.exp (-c * (τ - t₀)) := by
  have hsub : Icc t t' ⊆ Icc t₀ t₁ := Icc_subset_Icc ht ht'
  obtain ⟨-, heq⟩ := hx t t' htt' hsub
  -- `x t' - x t = ∫_t^{t'} F(x τ) dτ`
  simp only [vectorField_apply, hF] at heq
  rw [heq, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le htt' (Eventually.of_forall fun τ hτ => ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  -- the speed decay from `t₀` to `τ`
  rw [mul_comm]
  exact IsTrajectoryOn.norm_apply_le_of_oneSidedLipschitz_le hF hFc hosL hx hxC τ
    (hsub (Ioc_subset_Icc_self hτ)) t₀ ⟨le_rfl, ht.trans hτ.1.le⟩

end TimeInvariant

end ContinuousSystem

section OneSidedLipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E} {C : Set E} {c : ℝ}
  {xstar : E}

/-- **Unique equilibrium on the whole space**: on a finite-dimensional space, a continuous
vector field `F` with `osL(F) ≤ -c`, `c > 0`, on the whole space has exactly one zero.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.1 (ii). -/
@[blueprint "ctds:thm:main-contractivity-result:ii:equilibrium:whole-space"
  (title := "A strongly contracting vector field on the whole space has a unique equilibrium")
  (statement := /-- Let $E$ be finite-dimensional and $F : E \to E$ continuous with
    $\operatorname{osL}(F) \le -c$ on $E$ (\cref{def:oneSidedLipschitz}) for some $c > 0$.  Then
    $F$ has a unique equilibrium $x^\star \in E$: $F(x^\star) = 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.1 (ii). -/)
  (proof := /-- Consider the time-invariant system $\dot x = F(x)$.  The whole space is closed,
    nonempty and forward invariant, and solutions are forward complete from time $0$: from every
    $x_0$ there is a trajectory on $[0, \infty)$ with $x(0) = x_0$
    (\cref{ctds:thm:osL-well-posedness:iii:exists}, with the constant bound $b = -c$), and every
    trajectory on a segment $[0, t_1]$ agrees with it there
    (\cref{ctds:thm:osL-well-posedness:ii:unique}).  Apply
    \cref{ctds:thm:main-contractivity-result:ii:equilibrium} with $C = E$. -/)]
theorem existsUnique_eq_zero_of_oneSidedLipschitz_le [FiniteDimensional ℝ E]
    (hF : Continuous F)
    (hosL : osL F ≤ ((-c : ℝ) : EReal))
    (hc : 0 < c) :
    ∃! xstar, F xstar = 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  -- the time-invariant system `ẋ = F(x)` on the whole space
  let s : ContinuousSystem E Unit Unit :=
    ContinuousSystem.timeInvariant (fun x _ => F x) fun _ _ => ()
  have hosL' : ∀ t, osL (s.vectorField (fun _ => ()) t) ≤ ((-c : ℝ) : EReal) := fun _ => hosL
  -- solutions from every point are forward complete: a trajectory on `[0, ∞)` from `x(0)`,
  -- which agrees with `x` on `[0, t₁]` by forward uniqueness, with the constant bound `-c`
  have hcomplete : s.IsForwardCompleteOn (fun _ => ()) 0 univ := by
    intro t₁ x ht₁ hx _
    obtain ⟨y, hy, hy₀⟩ := ContinuousSystem.exists_isTrajectoryOn_Ici_of_oneSidedLipschitz_le
      (s := s) (u := fun _ => ()) (b := fun _ => -c) (hF.comp continuous_snd).continuousOn
      continuousOn_const (fun t _ => hosL' t) le_rfl (x 0)
    exact ⟨y, hy, ContinuousSystem.IsTrajectoryOn.eqOn_of_oneSidedLipschitz_le
      (p := RegularPairing.ofNorm E) (b := fun _ => -c) continuousOn_const (fun r _ => hosL' r)
      (hy.mono Icc_subset_Ici_self) hx hy₀⟩
  simpa using ContinuousSystem.existsUnique_equilibrium_of_oneSidedLipschitz_le (s := s)
    (fun _ _ => rfl) hosL hc isClosed_univ univ_nonempty (fun _ _ _ _ _ _ _ => mem_univ _)
    hcomplete

/-- **The speed function is positive definite**: if `F` is continuous on `C`, `osL(F) ≤ -c` on
`C` with `c > 0`, and `x⋆ ∈ C` is a zero of `F`, then `x ↦ ‖F(x)‖` is positive definite on `C`
about `x⋆`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.1 (ii). -/
@[blueprint "ctds:thm:main-contractivity-result:ii:positive-definite"
  (title := "The speed function is positive definite")
  (latexEnv := "lemma")
  (statement := /-- Let $F$ be continuous on $C$ with $\operatorname{osL}(F) \le -c$ on $C$
    (\cref{def:oneSidedLipschitz}) for some $c > 0$, and let $x^\star \in C$ with
    $F(x^\star) = 0$.  The speed function $V_F(x) = \|F(x)\|$ is positive definite on $C$ about
    $x^\star$ (\cref{def:isPositiveDefiniteOn}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.1 (ii). -/)
  (proof := /-- $V_F$ is continuous on $C$ and $V_F(x^\star) = 0$.  Since
    $\operatorname{osL}(F) < 0$ on $C$, $F$ is injective on $C$
    (\cref{ctds:eq:osLip:Lip-inv-prop:injective}): $x^\star$ is its only zero in $C$, so
    $V_F(x) > 0$ for $x \in C \setminus \{x^\star\}$. -/)]
theorem isPositiveDefiniteOn_norm_apply_of_oneSidedLipschitz_le
    (hFc : ContinuousOn F C)
    (hosL : osL F on C ≤ ((-c : ℝ) : EReal))
    (hc : 0 < c)
    (hxstar : xstar ∈ C)
    (hfix : F xstar = 0) :
    IsPositiveDefiniteOn (fun x => ‖F x‖) xstar C := by
  refine ⟨hFc.norm, by simp [hfix], fun x hx hne => norm_pos_iff.2 fun h0 => hne ?_⟩
  -- `F` is injective on `C`, and `F x = 0 = F x⋆`
  exact (RegularPairing.ofNorm E).injOn_of_oneSidedLipschitz_neg
    (hosL.trans_lt (by exact_mod_cast neg_lt_zero.2 hc)) hx hxstar (h0.trans hfix.symm)

/-- **The lower bound property in real form**: if `osL(F) ≤ -c` on `C`, then
`c ‖x - y‖ ≤ ‖F x - F y‖` for `x, y ∈ C`. -/
@[blueprint "lem:mul-norm-sub-le-norm-sub-of-oneSidedLipschitz-le"
  (title := "The lower bound property in real form")
  (latexEnv := "lemma")
  (statement := /-- Let $\operatorname{osL}(F) \le -c$ on $C$ (\cref{def:oneSidedLipschitz}).
    Then $c \|x - y\| \le \|F(x) - F(y)\|$ for $x, y \in C$. -/)
  (proof := /-- The lower bound property (\cref{ctds:eq:osLip:lower-bound}) with
    $-\operatorname{osL}(F) \ge c$. -/)]
theorem mul_norm_sub_le_norm_sub_of_oneSidedLipschitz_le {x y : E}
    (hosL : osL F on C ≤ ((-c : ℝ) : EReal))
    (hx : x ∈ C)
    (hy : y ∈ C) :
    c * ‖x - y‖ ≤ ‖F x - F y‖ := by
  refine EReal.coe_le_coe_iff.1 ?_
  rw [EReal.coe_mul]
  -- `c ≤ -osL(F) ≤ max (-osL(F), -osL(-F))`
  refine le_trans (mul_le_mul_of_nonneg_right (le_sup_of_le_left ?_)
    (EReal.coe_nonneg.2 (norm_nonneg _)))
    ((RegularPairing.ofNorm E).oneSidedLipschitz_lower_bound (F := F) hx hy)
  exact EReal.le_neg.2 (by rw [← EReal.coe_neg]; exact hosL)

/-- **The speed bounds the error from above**: if `osL(F) ≤ -c` on `C` and `x⋆ ∈ C` is a zero of
`F`, then `c ‖x - x⋆‖ ≤ ‖F(x)‖` for `x ∈ C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.1 (iii). -/
@[blueprint "ctds:thm:main-contractivity-result:iii:lower"
  (title := "Commensurate canonical functions: lower bound")
  (latexEnv := "lemma")
  (statement := /-- Let $\operatorname{osL}(F) \le -c$ on $C$ (\cref{def:oneSidedLipschitz}) and
    let $x^\star \in C$ with $F(x^\star) = 0$.  Then
    \[ c \, V_{x^\star}(x) \le V_F(x), \qquad x \in C, \]
    with $V_{x^\star}(x) = \|x - x^\star\|$ and $V_F(x) = \|F(x)\|$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.1 (iii). -/)
  (proof := /-- The lower bound property (\cref{ctds:eq:osLip:lower-bound}) at $y = x^\star$:
    $\|F(x)\| = \|F(x) - F(x^\star)\| \ge -\operatorname{osL}(F) \|x - x^\star\|
    \ge c \|x - x^\star\|$. -/)]
theorem mul_norm_sub_le_norm_apply_of_oneSidedLipschitz_le {x : E}
    (hosL : osL F on C ≤ ((-c : ℝ) : EReal))
    (hxstar : xstar ∈ C)
    (hfix : F xstar = 0)
    (hx : x ∈ C) :
    c * ‖x - xstar‖ ≤ ‖F x‖ := by
  -- the lower bound property at `x` and `x⋆`, with `F(x⋆) = 0`
  simpa [hfix] using mul_norm_sub_le_norm_sub_of_oneSidedLipschitz_le hosL hx hxstar

omit [NormedSpace ℝ E] in
/-- **The error bounds the speed**: if `F` has a finite minimal Lipschitz constant on `C` and
`x⋆ ∈ C` is a zero of `F`, then `‖F(x)‖ ≤ Lip(F) ‖x - x⋆‖` for `x ∈ C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.1 (iii). -/
@[blueprint "ctds:thm:main-contractivity-result:iii:upper"
  (title := "Commensurate canonical functions: upper bound")
  (latexEnv := "lemma")
  (statement := /-- Let $\operatorname{Lip}(F) < +\infty$ on $C$ (\cref{def:lipschitzConstant})
    and let $x^\star \in C$ with $F(x^\star) = 0$.  Then
    \[ V_F(x) \le \operatorname{Lip}(F) \, V_{x^\star}(x), \qquad x \in C, \]
    with $V_{x^\star}(x) = \|x - x^\star\|$ and $V_F(x) = \|F(x)\|$.  When
    $\operatorname{Lip}(F) = +\infty$ the bound is vacuous.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.1 (iii). -/)
  (proof := /-- $V_F(x) = \|F(x) - F(x^\star)\| \le \operatorname{Lip}(F) \|x - x^\star\|$, the
    minimal Lipschitz constant being a Lipschitz constant when finite
    (\cref{lem:lipschitzOnWith-lipschitzConstant}). -/)]
theorem norm_apply_le_lipschitzConstant_mul_norm_sub {x : E}
    (hLip : Lip F on C ≠ ⊤)
    (hxstar : xstar ∈ C)
    (hfix : F xstar = 0)
    (hx : x ∈ C) :
    ‖F x‖ ≤ (Lip F on C).toReal * ‖x - xstar‖ := by
  simpa [hfix, ENNReal.coe_toNNReal_eq_toReal] using
    (lipschitzOnWith_lipschitzConstant hLip).norm_sub_le hx hxstar

/-- **The speed function is proper**: in a proper space, if `C` is closed, `F` is continuous on
`C` and `osL(F) ≤ -c` on `C` with `c > 0`, then `x ↦ ‖F(x)‖` has compact sublevel sets on `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.1 (iii). -/
@[blueprint "ctds:thm:main-contractivity-result:iii:proper"
  (title := "The speed function is proper")
  (latexEnv := "lemma")
  (statement := /-- Let $E$ be proper, $C \subseteq E$ closed, and $F$ continuous on $C$ with
    $\operatorname{osL}(F) \le -c$ on $C$ (\cref{def:oneSidedLipschitz}) for some $c > 0$.  The
    speed function $V_F(x) = \|F(x)\|$ is proper on $C$
    (\cref{ctds:sec:sets+functions:proper}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.1 (iii). -/)
  (proof := /-- The sublevel set $\{x \in C : V_F(x) \le b\}$ is closed, $V_F$ being continuous
    on the closed set $C$.  It is bounded: if $C$ is empty there is nothing to prove; otherwise fix
    $y \in C$, and the lower bound property (\cref{ctds:eq:osLip:lower-bound}) gives
    $c \|x - y\| \le \|F(x) - F(y)\| \le b + \|F(y)\|$ for $x$ in the sublevel set.  Closed and
    bounded sets of a proper space are compact. -/)]
theorem hasCompactSublevelsOn_norm_apply_of_oneSidedLipschitz_le [ProperSpace E]
    (hFc : ContinuousOn F C)
    (hosL : osL F on C ≤ ((-c : ℝ) : EReal))
    (hc : 0 < c)
    (hC : IsClosed C) :
    HasCompactSublevelsOn (fun x => ‖F x‖) C := by
  intro b
  rcases C.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simp
  refine Metric.isCompact_of_isClosed_isBounded
    (hFc.norm.preimage_isClosed_of_isClosed hC isClosed_Iic)
    ((Metric.isBounded_closedBall (x := y) (r := (b + ‖F y‖) / c)).subset fun x hx => ?_)
  rw [Metric.mem_closedBall, dist_eq_norm, le_div_iff₀ hc, mul_comm]
  -- the lower bound property at `x` and `y`: `c ‖x - y‖ ≤ ‖F x - F y‖ ≤ b + ‖F y‖`
  linarith [mul_norm_sub_le_norm_sub_of_oneSidedLipschitz_le hosL hx.1 hy,
    norm_sub_le (F x) (F y), hx.2]

end OneSidedLipschitz

/-! ## Continuous time, in a norm `N`

The results above, for a field one-sided Lipschitz in a norm `N : VectorNorm ℝ E` other than the
norm of the finite-dimensional state space: `N.oneSidedLipschitz C F` is `osL` of `F` read on `E`
carrying `N`.  The proofs read the system in the coordinates `WithVectorNorm.continuousLinearEquiv
N` (`ContinuousSystem.IsTrajectoryOn.semiconj`,
`ContinuousSystem.IsContractingOn.of_oneSidedLipschitz_conj`). -/

namespace ContinuousSystem

section VectorNorm

variable {E U Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {N : VectorNorm ℝ E} {C : Set E} {c : ℝ}

/-- **The contraction bound in a norm `N`**: if, for almost every `t`, the vector field has
`osL ≤ -c` on `C` in the norm `N`, then any two trajectories with values in `C` satisfy
`N(x(t) - y(t)) ≤ e^{-c(t - t₀)} N(x(t₀) - y(t₀))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.1 (i). -/
@[blueprint "ctds:thm:main-contractivity-result:i:vectorNorm"
  (title := "Contraction bound in a norm")
  (statement := /-- Let $E$ be a finite-dimensional real normed space, $N$ a norm on $E$
    (\cref{def:vectorNorm}), $C \subseteq E$ and $c \in \mathbb{R}$, and assume that for almost
    every $t$ the vector field satisfies $\operatorname{osL}_N\bigl(F(t, \cdot, u(t))\bigr) \le -c$
    on $C$ (\cref{def:vectorNorm-oneSidedLipschitz}).  Then the system is contracting with rate
    $c$ on $C$ in the distance $N(x - y)$ (\cref{def:continuousSystem-isContractingOn}): any two
    trajectories $x$, $y$ on $[t_0, t_1]$ with values in $C$ satisfy
    \[ N\bigl(x(t) - y(t)\bigr) \le e^{-c (t - t_0)} N\bigl(x(t_0) - y(t_0)\bigr),
      \qquad t \in [t_0, t_1]. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.1 (i). -/)
  (proof := /-- Let $e$ be the identity of $E$ onto $E$ carrying $N$
    (\cref{def:withVectorNorm-continuousLinearEquiv}), a linear homeomorphism since $E$ is
    finite-dimensional, with $\|e z\| = N(z)$.  The vector field in the coordinates $e$,
    $z \mapsto e\, F(t, e^{-1} z, u(t))$, has $\operatorname{osL} \le -c$ on $e(C)$: this is the
    hypothesis, by definition of $\operatorname{osL}_N$.  The contraction bound in a change of
    coordinates (\cref{thm:continuousSystem-isContractingOn-of-oneSidedLipschitz-conj}) gives
    contraction with rate $c$ on $C$ in $\|e(x - y)\| = N(x - y)$. -/)]
theorem IsContractingOn.of_vectorNorm_oneSidedLipschitz_le {s : ContinuousSystem E U Y}
    {u : ℝ → U}
    (hN : ∀ᵐ t, N.oneSidedLipschitz C (s.vectorField u t) ≤ ((-c : ℝ) : EReal)) :
    s.IsContractingOn u C (fun x y => N (x - y)) c := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  -- `‖e (x - y)‖ = N (x - y)`, and the field read through `e` is the field read in `N`
  exact IsContractingOn.of_oneSidedLipschitz_conj (WithVectorNorm.continuousLinearEquiv N) hN

/-- **Global exponential stability with rate `c`, from contraction in a norm `N`**: for the
time-invariant system `ẋ = F(x)` on a finite-dimensional space, with `osL(F) ≤ -c` on `C` in the
norm `N`, `C` forward invariant and an equilibrium `x⋆ ∈ C`, the equilibrium is globally
exponentially stable with rate `c` relative to `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.1 (ii). -/
@[blueprint "ctds:thm:main-contractivity-result:ii:vectorNorm"
  (title := "From contraction in a norm to global exponential stability")
  (statement := /-- Let $E$ be a finite-dimensional real normed space and $N$ a norm on $E$
    (\cref{def:vectorNorm}).  Consider the time-invariant system $\dot x = F(x)$ with
    $\operatorname{osL}_N(F) \le -c$ on $C$ (\cref{def:vectorNorm-oneSidedLipschitz}), $C$ forward
    invariant (\cref{def:continuousSystem-isForwardInvariant}), and an equilibrium
    $x^\star \in C$, $F(x^\star) = 0$.  Then $x^\star$ is globally exponentially stable with rate
    $c$ relative to $C$ (\cref{def:continuousSystem-globallyExponentiallyStableWithRateOn}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.1 (ii). -/)
  (proof := /-- The constant curve at $x^\star$ is a trajectory
    (\cref{lem:continuousSystem-isTrajectoryOn-const}) with values in $C$, and a trajectory
    starting in $C$ stays in $C$.  The contraction bound in $N$
    (\cref{ctds:thm:main-contractivity-result:i:vectorNorm}) applied to the two gives
    $N(x(t) - x^\star) \le e^{-c(t - t_0)} N(x(t_0) - x^\star)$.  In finite dimension there are
    $a, b > 0$ with $a \|z\| \le N(z) \le b \|z\|$, so
    $\|x(t) - x^\star\| \le (b / a) \|x(t_0) - x^\star\| e^{-c(t - t_0)}$: the estimate with
    constant $b / a$ and rate $c$. -/)]
theorem globallyExponentiallyStableWithRateOn_of_vectorNorm_oneSidedLipschitz_le
    {s : ContinuousSystem E Unit Y} {F : E → E} {xstar : E}
    (hF : ∀ t x, s.F t x () = F x)
    (hosL : N.oneSidedLipschitz C F ≤ ((-c : ℝ) : EReal))
    (hC : s.IsForwardInvariant (fun _ => ()) C)
    (hxstar : xstar ∈ C)
    (hfix : F xstar = 0) :
    s.GloballyExponentiallyStableWithRateOn C xstar c := by
  have hcontr : s.IsContractingOn (fun _ => ()) C (fun x y => N (x - y)) c :=
    IsContractingOn.of_vectorNorm_oneSidedLipschitz_le (.of_forall fun t => by
      rwa [vectorField_eq_of_timeInvariant hF])
  -- `N` and the norm of `E` are equivalent: `‖z‖ ≤ ‖e⁻¹‖ N(z)` and `N(z) ≤ ‖e‖ ‖z‖`
  set e := WithVectorNorm.continuousLinearEquiv N
  set k := max (‖(e.symm : WithVectorNorm N →L[ℝ] E)‖ * ‖(e : E →L[ℝ] WithVectorNorm N)‖) 1
  refine ⟨k, by positivity, fun t₀ _ t₁ x hx hx₀ t ht => ?_⟩
  rcases ht.1.eq_or_lt with rfl | ht₀
  · rw [sub_self, mul_zero, Real.exp_zero, mul_one]
    exact le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _)
  -- the contraction bound for `x` and the constant trajectory at `x⋆`
  have h := hcontr t₀ t₁ (ht₀.trans_le ht.2) x _ hx
    (isTrajectoryOn_const fun t => by rw [vectorField_eq_of_timeInvariant hF, hfix])
    (hC t₀ t₁ x hx hx₀) (fun _ _ => hxstar) t ht
  calc ‖x t - xstar‖
      = ‖e.symm (e (x t - xstar))‖ := by rw [e.symm_apply_apply]
    _ ≤ ‖(e.symm : WithVectorNorm N →L[ℝ] E)‖ * N (x t - xstar) :=
        (e.symm : WithVectorNorm N →L[ℝ] E).le_opNorm _
    _ ≤ ‖(e.symm : WithVectorNorm N →L[ℝ] E)‖ * (Real.exp (-c * (t - t₀)) *
          (‖(e : E →L[ℝ] WithVectorNorm N)‖ * ‖x t₀ - xstar‖)) := by
        gcongr
        exact h.trans (by gcongr; exact (e : E →L[ℝ] WithVectorNorm N).le_opNorm _)
    _ = ‖(e.symm : WithVectorNorm N →L[ℝ] E)‖ * ‖(e : E →L[ℝ] WithVectorNorm N)‖ *
          ‖x t₀ - xstar‖ * Real.exp (-c * (t - t₀)) := by ring
    _ ≤ k * ‖x t₀ - xstar‖ * Real.exp (-c * (t - t₀)) := by
        gcongr
        exact le_max_left _ _

end VectorNorm

end ContinuousSystem

section VectorNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : VectorNorm ℝ E} {F : E → E}
  {c : ℝ}

/-- **Unique equilibrium on the whole space, from contraction in a norm `N`**: on a
finite-dimensional space, a continuous vector field `F` with `osL(F) ≤ -c`, `c > 0`, on the whole
space in the norm `N` has exactly one zero.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.1 (ii). -/
@[blueprint "ctds:thm:main-contractivity-result:ii:equilibrium:whole-space:vectorNorm"
  (title := "A vector field strongly contracting in a norm has a unique equilibrium")
  (statement := /-- Let $E$ be a finite-dimensional real normed space, $N$ a norm on $E$
    (\cref{def:vectorNorm}), and $F : E \to E$ continuous with $\operatorname{osL}_N(F) \le -c$ on
    $E$ (\cref{def:vectorNorm-oneSidedLipschitz}) for some $c > 0$.  Then $F$ has a unique
    equilibrium $x^\star \in E$: $F(x^\star) = 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.1 (ii). -/)
  (proof := /-- Read $F$ on $E$ carrying $N$ (\cref{def:withVectorNorm}): the field
    $z \mapsto e\, F(e^{-1} z)$, with $e$ the identity onto it
    (\cref{def:withVectorNorm-continuousLinearEquiv}), is continuous, since $e$ is a linear
    homeomorphism, and has $\operatorname{osL} \le -c$ by definition of $\operatorname{osL}_N$.
    It has a unique zero (\cref{ctds:thm:main-contractivity-result:ii:equilibrium:whole-space}),
    and its zeros are the images under $e$ of the zeros of $F$. -/)]
theorem existsUnique_eq_zero_of_vectorNorm_oneSidedLipschitz_le [FiniteDimensional ℝ E]
    (hF : Continuous F)
    (hosL : N.oneSidedLipschitz Set.univ F ≤ ((-c : ℝ) : EReal))
    (hc : 0 < c) :
    ∃! xstar, F xstar = 0 := by
  -- `F` read on `E` carrying `N`: `G = e ∘ F ∘ e⁻¹`, continuous, with `osL(G) ≤ -c`
  set e := WithVectorNorm.continuousLinearEquiv N
  have hG : osL (fun z => e (F (e.symm z))) ≤ ((-c : ℝ) : EReal) := by
    rwa [VectorNorm.oneSidedLipschitz_univ] at hosL
  obtain ⟨zstar, hzstar, huniq⟩ := existsUnique_eq_zero_of_oneSidedLipschitz_le
    (e.continuous.comp (hF.comp e.symm.continuous)) hG hc
  -- the zeros of `G` are the images under `e` of the zeros of `F`
  refine ⟨e.symm zstar, e.map_eq_zero_iff.1 hzstar, fun x hx => e.injective ?_⟩
  rw [e.apply_symm_apply]
  exact huniq (e x) (by simp [hx])

end VectorNorm

/-! ## Discrete time -/

namespace DiscreteSystem

section TransitionMap

variable {E U Y : Type*} [MetricSpace E] {s : DiscreteSystem E U Y} {u : ℕ → U} {C : Set E}
  {ρ : ℝ≥0}

/-- **The transition map of a contracting system**: if the system is contracting with factor `ρ`
on `C` and its next-state maps send `C` into itself, then
`d(ψ_{k₀,k}(x₀), ψ_{k₀,k}(y₀)) ≤ ρ^{k-k₀} d(x₀, y₀)` for `x₀, y₀ ∈ C` and `k ≥ k₀`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.17 (i). -/
@[blueprint "ctds:thm:discrete-main-contractivity:i"
  (title := "From strong contraction to transition map contractivity")
  (statement := /-- Let $C$ be a set of states with $F(k, C, u(k)) \subseteq C$ for every
    $k \in \mathbb{N}$, and let the system be contracting with factor $\rho$ on $C$
    (\cref{ctds:def:discrete-contractivity}).  Then, for all $k \ge k_0 \ge 0$ and
    $x_0, y_0 \in C$, the transition map (\cref{def:discreteSystem-trajectoryFrom}) satisfies
    \[ d\bigl(\psi_{k_0,k}(x_0), \psi_{k_0,k}(y_0)\bigr) \le \rho^{\,k - k_0}\, d(x_0, y_0). \]
    At $k = k_0$ the transition map is the identity and the estimate holds with equality.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.17 (i). -/)
  (proof := /-- Equality at $k = k_0$ (\cref{lem:discreteSystem-trajectoryFrom-self}).  For
    $k > k_0$, $\psi_{k_0,k} = F(k - 1, \cdot, u(k - 1)) \circ \psi_{k_0,k-1}$, both
    $\psi_{k_0,k-1}(x_0)$ and $\psi_{k_0,k-1}(y_0)$ lie in $C$
    (\cref{lem:discreteSystem-mapsTo-trajectoryFrom}), and the Lipschitz bound of
    $F(k - 1, \cdot, u(k - 1))$ on $C$ (\cref{lem:lipschitzConstant-le-iff}) multiplies the
    distance by at most $\rho$; induct on $k$. -/)]
theorem IsContractingOn.dist_trajectoryFrom_le {x₀ y₀ : E} {k₀ k : ℕ}
    (hs : s.IsContractingOn u C ρ)
    (hC : ∀ k, MapsTo (s.vectorField u k) C C)
    (hx₀ : x₀ ∈ C)
    (hy₀ : y₀ ∈ C)
    (hk : k₀ ≤ k) :
    dist (s.trajectoryFrom u k₀ x₀ k) (s.trajectoryFrom u k₀ y₀ k) ≤
      ρ ^ (k - k₀) * dist x₀ y₀ := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    -- one more step applies `F(k, ·, u(k))`, `ρ`-Lipschitz on `C`, to two states of `C`
    rw [s.isTrajectoryOn_trajectoryFrom u k₀ x₀ k hk, s.isTrajectoryOn_trajectoryFrom u k₀ y₀ k hk,
      Nat.sub_add_comm hk, pow_succ']
    calc dist (s.vectorField u k (s.trajectoryFrom u k₀ x₀ k))
          (s.vectorField u k (s.trajectoryFrom u k₀ y₀ k))
        ≤ ρ * dist (s.trajectoryFrom u k₀ x₀ k) (s.trajectoryFrom u k₀ y₀ k) :=
          (lipschitzConstant_le_iff.1 (hs k)).dist_le_mul _ (mapsTo_trajectoryFrom hC k₀ k hx₀) _
            (mapsTo_trajectoryFrom hC k₀ k hy₀)
      _ ≤ ρ * (ρ ^ (k - k₀) * dist x₀ y₀) := by gcongr
      _ = ρ * ρ ^ (k - k₀) * dist x₀ y₀ := (mul_assoc _ _ _).symm

/-- **The transition map is a contraction**: for `ρ < 1` and `k > k₀`, the transition map
`ψ_{k₀,k}`, restricted to `C`, is a contraction of `C` with factor `ρ^{k-k₀}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.17 (i). -/
@[blueprint "ctds:thm:discrete-main-contractivity:i:contraction"
  (title := "The transition map of a strongly contracting system is a contraction")
  (statement := /-- Let $C$ be a set of states with $F(k, C, u(k)) \subseteq C$ for every
    $k \in \mathbb{N}$, and let the system be strongly contracting with factor $\rho < 1$ on $C$
    (\cref{ctds:def:discrete-contractivity}).  For every $k > k_0$, the transition map
    $\psi_{k_0,k}$ (\cref{def:discreteSystem-trajectoryFrom}), as a map of the metric space $C$
    into itself (\cref{lem:discreteSystem-mapsTo-trajectoryFrom}), is a contraction with
    contraction factor $\rho^{\,k - k_0}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.17 (i). -/)
  (proof := /-- The estimate \cref{ctds:thm:discrete-main-contractivity:i} is the Lipschitz
    bound with constant $\rho^{\,k - k_0}$, and $\rho^{\,k - k_0} < 1$ since $\rho < 1$ and
    $k - k_0 \ge 1$. -/)]
theorem IsContractingOn.contractingWith_trajectoryFrom {k₀ k : ℕ}
    (hs : s.IsContractingOn u C ρ)
    (hρ : ρ < 1)
    (hC : ∀ k, MapsTo (s.vectorField u k) C C)
    (hk : k₀ < k) :
    ContractingWith (ρ ^ (k - k₀))
      ((mapsTo_trajectoryFrom hC k₀ k).restrict (fun x₀ => s.trajectoryFrom u k₀ x₀ k) C C) := by
  refine ⟨pow_lt_one₀ zero_le hρ (by omega), LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, NNReal.coe_pow]
  exact hs.dist_trajectoryFrom_le hC x.2 y.2 hk.le

end TransitionMap

section TimeInvariant

variable {E Y : Type*} [NormedAddCommGroup E] {s : DiscreteSystem E Unit Y} {T : E → E}
  {C : Set E} {ρ : ℝ≥0} {xstar : E}

/-- **Global exponential stability of the fixed point**: for the time-invariant system
`x⁺ = T(x)`, with `T` `ρ`-Lipschitz on `C`, `ρ < 1`, `T(C) ⊆ C` and a fixed point `x⋆ ∈ C`, the
fixed point is globally exponentially stable relative to `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.17 (ii). -/
@[blueprint "ctds:thm:discrete-main-contractivity:ii"
  (title := "From strong contraction to global exponential stability, discrete time")
  (statement := /-- Consider the time-invariant system $x(k+1) = T(x(k))$, with
    $T(C) \subseteq C$ and $T$ strongly contracting with factor $\rho < 1$ on $C$, that is,
    $\|T(x) - T(y)\| \le \rho \|x - y\|$ for $x, y \in C$.  If $x^\star \in C$ is a fixed point
    of $T$, then $x^\star$ is globally exponentially stable relative to $C$
    (\cref{def:discreteSystem-globallyExponentiallyStableOn}).  When $E$ is complete and $C$ is
    closed and nonempty, such a fixed point exists and is unique (\cref{ctds:thm:BCT:i}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.17 (ii). -/)
  (proof := /-- The system is contracting with factor $\rho$ on $C$, its next-state maps all
    being $T$.  A trajectory from $x(k_0) \in C$ is $x(k) = \psi_{k_0,k}(x(k_0))$
    (\cref{lem:discreteSystem-isTrajectoryOn-eq-trajectoryFrom}), and so is the constant
    trajectory at $x^\star$: $\psi_{k_0,k}(x^\star) = x^\star$.
    \cref{ctds:thm:discrete-main-contractivity:i}, applied to these two trajectories, gives
    $\|x(k) - x^\star\| \le \rho^{\,k - k_0} \|x(k_0) - x^\star\|$: the geometric estimate with
    constant $1$ and factor $\rho$. -/)]
theorem globallyExponentiallyStableOn_of_lipschitzOnWith
    (hF : ∀ k x, s.F k x () = T x)
    (hT : LipschitzOnWith ρ T C)
    (hρ : ρ < 1)
    (hTC : MapsTo T C C)
    (hxstar : xstar ∈ C)
    (hfix : IsFixedPt T xstar) :
    s.GloballyExponentiallyStableOn C xstar := by
  have hfield : s.vectorField (fun _ => ()) = fun _ => T := funext₂ fun k x => hF k x
  have hC : ∀ k, MapsTo (s.vectorField (fun _ => ()) k) C C := fun _ => by rw [hfield]; exact hTC
  have hs : s.IsContractingOn (fun _ => ()) C ρ := fun _ => by
    rw [hfield]; exact lipschitzConstant_le_iff.2 hT
  refine ⟨1, one_pos, ρ, ρ.coe_nonneg, hρ, fun k₀ x hx hxk₀ k hk => ?_⟩
  -- the constant trajectory at the fixed point is the trajectory from `x⋆`
  have hconst : s.trajectoryFrom (fun _ => ()) k₀ xstar k = xstar :=
    (IsTrajectoryOn.eq_trajectoryFrom (x := fun _ => xstar)
      (fun _ _ => by rw [hfield]; exact hfix.symm) hk).symm
  have := hs.dist_trajectoryFrom_le hC hxk₀ hxstar hk
  rw [← hx.eq_trajectoryFrom hk, hconst, dist_eq_norm, dist_eq_norm] at this
  simpa [mul_comm] using this

end TimeInvariant

end DiscreteSystem

namespace LipschitzOnWith

variable {E : Type*} [NormedAddCommGroup E] {T : E → E} {C : Set E} {ρ : ℝ≥0} {xstar x x₀ : E}

/-- **The error function is a Lyapunov function**: for `ρ < 1`, the error `‖x - x⋆‖` strictly
decreases along `T` at every `x ∈ C` other than `x⋆`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.17 (ii). -/
@[blueprint "ctds:thm:discrete-main-contractivity:ii:error-lyapunov"
  (title := "The error function is a global Lyapunov function, discrete time")
  (latexEnv := "lemma")
  (statement := /-- Let $T(C) \subseteq C$, let $T$ be strongly contracting with factor
    $\rho < 1$ on $C$, and let $x^\star \in C$ be a fixed point of $T$.  The error function
    $V_{x^\star}(x) = \|x - x^\star\|$ has a globally negative-definite increment relative to $C$:
    \[ \Delta_T V_{x^\star}(x) = V_{x^\star}\bigl(T(x)\bigr) - V_{x^\star}(x) < 0,
      \qquad x \in C \setminus \{x^\star\}. \]
    Together with positive definiteness (\cref{lem:isPositiveDefiniteOn-norm-sub}) and, for
    closed $C$ in a proper space, properness relative to $C$, $V_{x^\star}$ is a global Lyapunov
    function relative to $C$ (\cref{thm:discreteSystem-globallyAsymptoticallyStableOn-of-lyapunov}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.17 (ii). -/)
  (proof := /-- $V_{x^\star}(T(x)) = \|T(x) - T(x^\star)\| \le \rho V_{x^\star}(x)
    < V_{x^\star}(x)$,
    since $V_{x^\star}(x) > 0$ for $x \ne x^\star$. -/)]
theorem norm_apply_sub_lt
    (hT : LipschitzOnWith ρ T C)
    (hρ : ρ < 1)
    (hxstar : xstar ∈ C)
    (hfix : IsFixedPt T xstar)
    (hx : x ∈ C)
    (hne : x ≠ xstar) :
    ‖T x - xstar‖ < ‖x - xstar‖ := by
  calc ‖T x - xstar‖ = dist (T x) (T xstar) := by rw [hfix.eq, dist_eq_norm]
    _ ≤ ρ * dist x xstar := hT.dist_le_mul x hx xstar hxstar
    _ < ‖x - xstar‖ := by
      rw [dist_eq_norm]; exact mul_lt_of_lt_one_left (norm_pos_iff.2 (sub_ne_zero.2 hne)) hρ

/-- **The residual is a Lyapunov function**: for `ρ < 1`, the residual `‖T(x) - x‖` strictly
decreases along `T` at every `x ∈ C` other than the fixed point `x⋆`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.17 (ii). -/
@[blueprint "ctds:thm:discrete-main-contractivity:ii:residual-lyapunov"
  (title := "The residual is a global Lyapunov function, discrete time")
  (latexEnv := "lemma")
  (statement := /-- Let $T(C) \subseteq C$, let $T$ be strongly contracting with factor
    $\rho < 1$ on $C$, and let $x^\star \in C$ be a fixed point of $T$.  The residual
    $V_T(x) = \|T(x) - x\|$ has a globally negative-definite increment relative to $C$:
    \[ \Delta_T V_T(x) = V_T\bigl(T(x)\bigr) - V_T(x) < 0,
      \qquad x \in C \setminus \{x^\star\}. \]
    Together with positive definiteness and properness relative to $C$
    (\cref{ctds:thm:discrete-main-contractivity:iii:positive-definite},
    \cref{ctds:thm:discrete-main-contractivity:iii:proper}), $V_T$ is a global Lyapunov function
    relative to $C$ (\cref{thm:discreteSystem-globallyAsymptoticallyStableOn-of-lyapunov}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.17 (ii). -/)
  (proof := /-- $V_T(T(x)) = \|T(T(x)) - T(x)\| \le \rho V_T(x)$, as $T(x) \in C$, and
    $V_T(x) > 0$ for $x \ne x^\star$: a fixed point $x \ne x^\star$ in $C$ would contradict the
    strict decrease of $V_{x^\star}$
    (\cref{ctds:thm:discrete-main-contractivity:ii:error-lyapunov}). -/)]
theorem norm_apply_apply_sub_apply_lt
    (hT : LipschitzOnWith ρ T C)
    (hρ : ρ < 1)
    (hTC : MapsTo T C C)
    (hxstar : xstar ∈ C)
    (hfix : IsFixedPt T xstar)
    (hx : x ∈ C)
    (hne : x ≠ xstar) :
    ‖T (T x) - T x‖ < ‖T x - x‖ := by
  calc ‖T (T x) - T x‖ = dist (T (T x)) (T x) := (dist_eq_norm _ _).symm
    _ ≤ ρ * dist (T x) x := hT.dist_le_mul (T x) (hTC hx) x hx
    _ < ‖T x - x‖ := by
      rw [dist_eq_norm]
      -- the residual is positive off the fixed point: `x` is not a fixed point
      refine mul_lt_of_lt_one_left (norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)) hρ
      have := norm_apply_sub_lt hT hρ hxstar hfix hx hne
      rw [h] at this
      exact lt_irrefl _ this

/-- **The residual bounds the error from above**: `(1 - ρ) ‖x - x⋆‖ ≤ ‖T(x) - x‖` for `x ∈ C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.17 (iii). -/
@[blueprint "ctds:thm:discrete-main-contractivity:iii:lower"
  (title := "Commensurate canonical functions: lower bound, discrete time")
  (latexEnv := "lemma")
  (statement := /-- Let $T$ be strongly contracting with factor $\rho$ on $C$ and let
    $x^\star \in C$ be a fixed point of $T$.  Then
    \[ (1 - \rho)\, V_{x^\star}(x) \le V_T(x), \qquad x \in C. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.17 (iii). -/)
  (proof := /-- $V_{x^\star}(x) \le \|x - T(x)\| + \|T(x) - T(x^\star)\|
    \le V_T(x) + \rho V_{x^\star}(x)$. -/)]
theorem one_sub_mul_norm_sub_le
    (hT : LipschitzOnWith ρ T C)
    (hxstar : xstar ∈ C)
    (hfix : IsFixedPt T xstar)
    (hx : x ∈ C) :
    (1 - ρ) * ‖x - xstar‖ ≤ ‖T x - x‖ := by
  have h := hT.dist_le_mul x hx xstar hxstar
  rw [hfix.eq, dist_eq_norm, dist_eq_norm] at h
  have := norm_sub_le_norm_sub_add_norm_sub x (T x) xstar
  rw [norm_sub_rev x (T x)] at this
  linarith

/-- **The error bounds the residual**: `‖T(x) - x‖ ≤ (1 + ρ) ‖x - x⋆‖` for `x ∈ C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.17 (iii). -/
@[blueprint "ctds:thm:discrete-main-contractivity:iii:upper"
  (title := "Commensurate canonical functions: upper bound, discrete time")
  (latexEnv := "lemma")
  (statement := /-- Let $T$ be strongly contracting with factor $\rho$ on $C$ and let
    $x^\star \in C$ be a fixed point of $T$.  Then
    \[ V_T(x) \le (1 + \rho)\, V_{x^\star}(x), \qquad x \in C. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.17 (iii). -/)
  (proof := /-- $V_T(x) \le \|T(x) - T(x^\star)\| + \|x^\star - x\|
    \le (1 + \rho) V_{x^\star}(x)$. -/)]
theorem norm_apply_sub_self_le
    (hT : LipschitzOnWith ρ T C)
    (hxstar : xstar ∈ C)
    (hfix : IsFixedPt T xstar)
    (hx : x ∈ C) :
    ‖T x - x‖ ≤ (1 + ρ) * ‖x - xstar‖ := by
  have h := hT.dist_le_mul x hx xstar hxstar
  rw [hfix.eq, dist_eq_norm, dist_eq_norm] at h
  have := norm_sub_le_norm_sub_add_norm_sub (T x) xstar x
  rw [norm_sub_rev xstar x] at this
  linarith

/-- **The residual is positive definite**: for `ρ < 1`, `x ↦ ‖T(x) - x‖` is positive definite on
`C` about the fixed point `x⋆`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.17 (iii). -/
@[blueprint "ctds:thm:discrete-main-contractivity:iii:positive-definite"
  (title := "The residual is positive definite, discrete time")
  (latexEnv := "lemma")
  (statement := /-- Let $T$ be strongly contracting with factor $\rho < 1$ on $C$ and let
    $x^\star \in C$ be a fixed point of $T$.  The residual $V_T(x) = \|T(x) - x\|$ is positive
    definite on $C$ about $x^\star$ (\cref{def:isPositiveDefiniteOn}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.17 (iii). -/)
  (proof := /-- $V_T$ is continuous on $C$, $T$ being Lipschitz there; $V_T(x^\star) = 0$; and
    $V_T(x) \ge (1 - \rho) \|x - x^\star\| > 0$ for $x \ne x^\star$
    (\cref{ctds:thm:discrete-main-contractivity:iii:lower}). -/)]
theorem isPositiveDefiniteOn_norm_apply_sub
    (hT : LipschitzOnWith ρ T C)
    (hρ : ρ < 1)
    (hxstar : xstar ∈ C)
    (hfix : IsFixedPt T xstar) :
    IsPositiveDefiniteOn (fun x => ‖T x - x‖) xstar C := by
  refine ⟨(hT.continuousOn.sub continuousOn_id).norm, by simp [hfix.eq], fun x hx hne => ?_⟩
  exact lt_of_lt_of_le
    (mul_pos (sub_pos.2 (by exact_mod_cast hρ)) (norm_pos_iff.2 (sub_ne_zero.2 hne)))
    (one_sub_mul_norm_sub_le hT hxstar hfix hx)

/-- **The residual is proper**: in a proper space, for `ρ < 1` and `C` closed with a fixed point
`x⋆ ∈ C`, `x ↦ ‖T(x) - x‖` has compact sublevel sets on `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.17 (iii). -/
@[blueprint "ctds:thm:discrete-main-contractivity:iii:proper"
  (title := "The residual is proper, discrete time")
  (latexEnv := "lemma")
  (statement := /-- Let $E$ be proper, $C \subseteq E$ closed, $T$ strongly contracting with
    factor $\rho < 1$ on $C$, and $x^\star \in C$ a fixed point of $T$.  The residual
    $V_T(x) = \|T(x) - x\|$ is proper on $C$ (\cref{ctds:sec:sets+functions:proper}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.17 (iii). -/)
  (proof := /-- The sublevel set $\{x \in C : V_T(x) \le b\}$ is closed, $V_T$ being continuous
    on the closed set $C$, and contained in the closed ball about $x^\star$ of radius
    $b/(1 - \rho)$ (\cref{ctds:thm:discrete-main-contractivity:iii:lower}); closed and bounded
    sets of a proper space are compact. -/)]
theorem hasCompactSublevelsOn_norm_apply_sub [ProperSpace E]
    (hT : LipschitzOnWith ρ T C)
    (hρ : ρ < 1)
    (hC : IsClosed C)
    (hxstar : xstar ∈ C)
    (hfix : IsFixedPt T xstar) :
    HasCompactSublevelsOn (fun x => ‖T x - x‖) C := by
  intro b
  have hρ' : (0 : ℝ) < 1 - ρ := sub_pos.2 (by exact_mod_cast hρ)
  refine Metric.isCompact_of_isClosed_isBounded
    (((hT.continuousOn.sub continuousOn_id).norm).preimage_isClosed_of_isClosed hC isClosed_Iic)
    ((Metric.isBounded_closedBall (x := xstar) (r := b / (1 - ρ))).subset fun x hx => ?_)
  rw [Metric.mem_closedBall, dist_eq_norm, le_div_iff₀ hρ', mul_comm]
  exact (one_sub_mul_norm_sub_le hT hxstar hfix hx.1).trans hx.2

/-- **Finite length**: for `ρ < 1`, the orbit of `x₀ ∈ C` has finite length,
`∑_j ‖T^{j+1}(x₀) - T^j(x₀)‖ < ∞`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 5.18 (i). -/
@[blueprint "ctds:rem:discrete-error-estimates:i:finite-length"
  (title := "Orbits of a strongly contracting map have finite length")
  (latexEnv := "lemma")
  (statement := /-- Let $T(C) \subseteq C$, let $T$ be strongly contracting with factor
    $\rho < 1$ on $C$, and let $x(k) = T^k(x_0)$ with $x_0 \in C$.  Then the orbit has finite
    length: $\sum_{j \ge 0} \|x(j+1) - x(j)\| < +\infty$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~5.18 (i). -/)
  (proof := /-- $\|x(j+1) - x(j)\| = V_T(x(j)) \le \rho^j V_T(x_0)$ (Mathlib's geometric
    bound for the iterates of a Lipschitz map, applied to $T$ restricted to $C$), a summable
    geometric sequence. -/)]
theorem summable_norm_iterate_succ_sub
    (hT : LipschitzOnWith ρ T C)
    (hρ : ρ < 1)
    (hTC : MapsTo T C C)
    (hx₀ : x₀ ∈ C) :
    Summable (fun j => ‖T^[j + 1] x₀ - T^[j] x₀‖) := by
  -- the residual decay, Mathlib's geometric bound for the Lipschitz map `T` restricted to `C`
  have hdecay (j : ℕ) : ‖T^[j + 1] x₀ - T^[j] x₀‖ ≤ ‖T x₀ - x₀‖ * ρ ^ j := by
    have := (hT.mapsToRestrict hTC).dist_iterate_succ_le_geometric ⟨x₀, hx₀⟩ j
    rwa [Subtype.dist_eq, Subtype.dist_eq, hTC.coe_iterate_restrict, hTC.coe_iterate_restrict,
      dist_comm, dist_eq_norm, dist_comm, dist_eq_norm] at this
  have hρ' : (ρ : ℝ) < 1 := by exact_mod_cast hρ
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdecay
    ((summable_geometric_of_lt_one ρ.coe_nonneg hρ').mul_left _)

/-- **Length of the tail of an orbit**: for `ρ < 1` and `x₀ ∈ C`,
`∑_{j ≥ k} ‖T^{j+1}(x₀) - T^j(x₀)‖ ≤ ρ^k / (1 - ρ) ‖T(x₀) - x₀‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 5.18 (i). -/
@[blueprint "ctds:rem:discrete-error-estimates:i"
  (title := "Length of the tail of an orbit of a strongly contracting map")
  (latexEnv := "lemma")
  (statement := /-- Let $T(C) \subseteq C$, let $T$ be strongly contracting with factor
    $\rho < 1$ on $C$, and let $x(k) = T^k(x_0)$ with $x_0 \in C$.  Then, for every
    $k \in \mathbb{N}$,
    \[ \sum_{j \ge k} \|x(j+1) - x(j)\| = \sum_{j \ge k} V_T\bigl(x(j)\bigr)
      \le \frac{\rho^k}{1 - \rho}\, V_T(x_0). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~5.18 (i). -/)
  (proof := /-- Sum the residual decay
    $V_T(x(j)) \le \rho^j V_T(x_0)$ (Mathlib, for $T$ restricted to $C$) over $j \ge k$, a geometric
    series with sum $\rho^k/(1 - \rho)$. -/)]
theorem tsum_norm_iterate_succ_sub_le
    (hT : LipschitzOnWith ρ T C)
    (hρ : ρ < 1)
    (hTC : MapsTo T C C)
    (hx₀ : x₀ ∈ C)
    (k : ℕ) :
    ∑' j, ‖T^[k + j + 1] x₀ - T^[k + j] x₀‖ ≤ ρ ^ k / (1 - ρ) * ‖T x₀ - x₀‖ := by
  -- the residual decay, Mathlib's geometric bound for the Lipschitz map `T` restricted to `C`
  have hdecay (j : ℕ) : ‖T^[j + 1] x₀ - T^[j] x₀‖ ≤ ‖T x₀ - x₀‖ * ρ ^ j := by
    have := (hT.mapsToRestrict hTC).dist_iterate_succ_le_geometric ⟨x₀, hx₀⟩ j
    rwa [Subtype.dist_eq, Subtype.dist_eq, hTC.coe_iterate_restrict, hTC.coe_iterate_restrict,
      dist_comm, dist_eq_norm, dist_comm, dist_eq_norm] at this
  have hρ' : (ρ : ℝ) < 1 := by exact_mod_cast hρ
  have hgeom := (summable_geometric_of_lt_one ρ.coe_nonneg hρ').mul_left (ρ ^ k * ‖T x₀ - x₀‖)
  calc ∑' j, ‖T^[k + j + 1] x₀ - T^[k + j] x₀‖
      ≤ ∑' j, ρ ^ k * ‖T x₀ - x₀‖ * ρ ^ j := by
        refine Summable.tsum_le_tsum (fun j => ?_)
          (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hgeom) hgeom <;>
        · rw [mul_comm _ ‖T x₀ - x₀‖, mul_assoc, ← pow_add]; exact hdecay (k + j)
    _ = ρ ^ k / (1 - ρ) * ‖T x₀ - x₀‖ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one ρ.coe_nonneg hρ']
        field_simp

/-- **An a-priori stopping criterion**: for `0 < ρ < 1` and a tolerance `ε > 0`, the error
`‖T^k(x₀) - x⋆‖` is at most `ε` as soon as
`k ≥ log (‖T(x₀) - x₀‖ / ((1 - ρ) ε)) / log (1 / ρ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 5.18 (ii). -/
@[blueprint "ctds:rem:discrete-error-estimates:ii"
  (title := "An a-priori stopping criterion for a strongly contracting map")
  (latexEnv := "lemma")
  (statement := /-- Let $T(C) \subseteq C$, let $T$ be strongly contracting with factor
    $\rho \in (0, 1)$ on $C$, let $x^\star \in C$ be a fixed point of $T$, and let
    $x(k) = T^k(x_0)$ with $x_0 \in C$.  Given a tolerance $\varepsilon > 0$, the estimate
    $V_{x^\star}(x(k)) \le \varepsilon$ holds for every
    \[ k \ge \frac{1}{\log(1/\rho)} \log \frac{V_T(x_0)}{(1 - \rho)\, \varepsilon}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~5.18 (ii). -/)
  (proof := /-- $T$ is a contraction of $C$ with factor $\rho$, so the a-priori bound of Banach's
    theorem (\cref{ctds:thm:BCT:iii:a-priori}) gives
    $V_{x^\star}(x(k)) \le \rho^k V_T(x_0)/(1 - \rho)$, which is at most $\varepsilon$ when
    $k \log(1/\rho) \ge \log(V_T(x_0)/((1 - \rho)\varepsilon))$.  If $V_T(x_0) = 0$, the bound
    is $0$ and every $k$ works. -/)]
theorem norm_iterate_sub_le_of_log_div_le {ε : ℝ} {k : ℕ}
    (hT : LipschitzOnWith ρ T C)
    (hρ₀ : 0 < ρ)
    (hρ : ρ < 1)
    (hTC : MapsTo T C C)
    (hxstar : xstar ∈ C)
    (hfix : IsFixedPt T xstar)
    (hx₀ : x₀ ∈ C)
    (hε : 0 < ε)
    (hk : Real.log (‖T x₀ - x₀‖ / ((1 - ρ) * ε)) / Real.log (1 / ρ) ≤ k) :
    ‖T^[k] x₀ - xstar‖ ≤ ε := by
  have hρ' : (0 : ℝ) < 1 - ρ := sub_pos.2 (by exact_mod_cast hρ)
  have hρ₀' : (0 : ℝ) < ρ := by exact_mod_cast hρ₀
  -- the a-priori bound of Banach's theorem for `T` restricted to `C`:
  -- `‖x(k) - x⋆‖ ≤ ρ^k / (1 - ρ) V_T(x₀)`
  have hapriori := ContractingWith.banach_apriori (T := hTC.restrict T C C)
    ⟨hρ, hT.mapsToRestrict hTC⟩ (xstar := ⟨xstar, hxstar⟩) (Subtype.ext hfix) ⟨x₀, hx₀⟩ k
  rw [Subtype.dist_eq, Subtype.dist_eq, hTC.coe_iterate_restrict, MapsTo.val_restrict_apply,
    dist_eq_norm, dist_comm, dist_eq_norm] at hapriori
  refine hapriori.trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hρ', mul_comm ε]
  rcases (norm_nonneg (T x₀ - x₀)).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; positivity
  -- `k log(1/ρ) ≥ log(V_T(x₀) / ((1 - ρ) ε))`, so `ρ^{-k} ≥ V_T(x₀) / ((1 - ρ) ε)`
  have hlog : 0 < Real.log (1 / ρ) :=
    Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨hρ₀', by exact_mod_cast hρ⟩)
  rw [div_le_iff₀ hlog, ← Real.log_pow,
    Real.log_le_log_iff (by positivity) (by positivity), div_le_iff₀ (by positivity),
    one_div, inv_pow] at hk
  calc (ρ : ℝ) ^ k * ‖T x₀ - x₀‖ ≤ (ρ : ℝ) ^ k * (((ρ : ℝ) ^ k)⁻¹ * ((1 - ρ) * ε)) := by gcongr
    _ = (1 - ρ) * ε := by field_simp

/-- **Contraction factor zero**: if `T` is `0`-Lipschitz on `C`, it is constant on `C`, and one
iteration from any `x₀ ∈ C` reaches the fixed point `x⋆ ∈ C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 5.18. -/
@[blueprint "ctds:rem:discrete-error-estimates:rho-zero"
  (title := "A map with contraction factor zero reaches its fixed point in one step")
  (latexEnv := "lemma")
  (statement := /-- If $T$ is strongly contracting with factor $\rho = 0$ on $C$ and
    $x^\star \in C$ is a fixed point of $T$, then $T$ is constant on $C$ and $x(1) = T(x_0)
    = x^\star$ for every $x_0 \in C$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~5.18. -/)
  (proof := /-- $\|T(x_0) - x^\star\| = \|T(x_0) - T(x^\star)\| \le 0 \cdot \|x_0 - x^\star\|$. -/)]
theorem apply_eq_of_lipschitzOnWith_zero
    (hT : LipschitzOnWith 0 T C)
    (hxstar : xstar ∈ C)
    (hfix : IsFixedPt T xstar)
    (hx₀ : x₀ ∈ C) :
    T x₀ = xstar := by
  have := hT.dist_le_mul x₀ hx₀ xstar hxstar
  rwa [hfix.eq, NNReal.coe_zero, zero_mul, dist_le_zero] at this

end LipschitzOnWith
