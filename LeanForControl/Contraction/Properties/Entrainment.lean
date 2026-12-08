/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import LeanForControl.Contraction.Systems.Defs
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Topology.MetricSpace.Contracting
public import Architect
import LeanForControl.Analysis.FixedPoint
import LeanForControl.Contraction.Systems.ContractionBound
import LeanForControl.Contraction.Properties.Equilibrium

/-!
# Entrainment of contracting systems to periodic forcing

A strongly contracting system driven periodically has exactly one periodic solution, and every
solution converges to it exponentially.

## Continuous time

For a system infinitesimally contracting with rate `c > 0` on a closed nonempty forward invariant
set `C`, with solutions from `C` forward complete from every `t₀ ≥ 0`, and vector field
`(t, x) ↦ F(t, x, u(t))` `T`-periodic in time on `C`:

* `ContinuousSystem.IsInfinitesimallyContractingOn.exists_periodic_isTrajectoryOn` — there is a
  `T`-periodic solution `x⋆ : [0, ∞) → C`;
  `ContinuousSystem.IsInfinitesimallyContractingOn.eqOn_of_periodic` — it is the only one;
* `IsInfinitesimallyContractingOn.norm_stateTransitionMap_sub_le_of_isTrajectoryOn` — every
  solution from `C` approaches it exponentially,
  `‖φ(t; t₀, x₀) - x⋆(t)‖ ≤ e^{-c(t-t₀)} ‖x₀ - x⋆(t₀)‖`.

## Discrete time

For a system contracting with factor `ρ < 1` on a closed nonempty set `C` that its next-state
maps send into itself, with next-state maps `T`-periodic in time on `C`:

* `DiscreteSystem.IsContractingOn.existsUnique_periodic_isTrajectory` — exactly one initial
  state `x̄ ∈ C` at time `0` starts a `T`-periodic solution `x⋆(k) = ψ_{0,k}(x̄)`;
* `DiscreteSystem.IsContractingOn.dist_trajectoryFrom_trajectoryFrom_le` — every solution from
  `C` approaches it geometrically, `d(ψ_{k₀,k}(x₀), x⋆(k)) ≤ ρ^{k-k₀} d(x₀, x⋆(k₀))`.
-/

@[expose] public section

open Set Function

open scoped NNReal

/-! ## Continuous time -/

namespace ContinuousSystem

variable {E U Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {s : ContinuousSystem E U Y} {u : ℝ → U} {C : Set E} {c : ℝ}

/-- **Entrainment to periodic forcing**: if `C` is closed, nonempty and forward invariant, with
solutions from `C` forward complete from every initial time `t₀ ≥ 0`, the system is
infinitesimally contracting with rate `c > 0` on `C`, and the vector field
`(t, x) ↦ F(t, x, u(t))` is `T`-periodic in time on `C`, then the system has a `T`-periodic
solution on `[0, ∞)` with values in `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.6. -/
@[blueprint "ctds:thm:periodic-entrainment"
  (title := "Contractivity implies entrainment to periodic forcing")
  (statement := /-- Given a period $T > 0$, assume that
    \begin{enumerate}
    \item[(A1)] $C$ is closed, nonempty and forward invariant
      (\cref{def:continuousSystem-isForwardInvariant}), and solutions from $C$ are forward
      complete from every initial time $t_0 \ge 0$
      (\cref{def:continuousSystem-isForwardCompleteOn});
    \item[(A2)] the system is strongly infinitesimally contracting with rate $c > 0$ on $C$
      (\cref{def:continuousSystem-isInfinitesimallyContractingOn}); and
    \item[(A3)] the vector field is $T$-periodic in time on $C$:
      $F(t + T, x, u(t + T)) = F(t, x, u(t))$ for all $t \ge 0$ and $x \in C$.
    \end{enumerate}
    Then there is a $T$-periodic solution $x^\star : [0, \infty) \to C$: a trajectory on
    $[0, \infty)$ (\cref{def:continuousSystem-isTrajectoryOn}) with values in $C$ and
    $x^\star(t + T) = x^\star(t)$ for every $t \ge 0$.  It is the only one
    (\cref{ctds:thm:periodic-entrainment:unique}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.6. -/)
  (proof := /-- Let $\Phi(x) = \varphi(T; 0, x)$ (\cref{def:continuousSystem-stateTransitionMap}),
    defined on all of $C$ by (A1), a map of $C$ into itself
    (\cref{lem:continuousSystem-isForwardInvariant-mapsTo-stateTransitionMap}) and a contraction
    with factor $e^{-cT} < 1$ (\cref{ctds:thm:main-contractivity-result:i:contraction}).  $C$ is
    closed in the complete space $E$, hence complete, and Banach's theorem (\cref{ctds:thm:BCT:i})
    gives a fixed point $\bar x \in C$ of $\Phi$.  Let $x^\star(t) = \varphi(t; 0, \bar x)$, a
    trajectory on $[0, \infty)$ with values in $C$
    (\cref{thm:continuousSystem-isInfinitesimallyContractingOn-hasUniqueSolutionsOn},
    \cref{lem:continuousSystem-isTrajectoryOn-stateTransitionMap-of-isForwardInvariant}).  By
    (A3), $t \mapsto x^\star(t + T)$ is again a trajectory on $[0, \infty)$
    (\cref{lem:continuousSystem-isTrajectoryOn-comp-add-of-vectorField-eq}, the field being
    evaluated only along $x^\star$, in $C$, at times $t \ge 0$), with value
    $x^\star(T) = \Phi(\bar x) = \bar x$ at time $0$; by uniqueness of solutions in $C$ it equals
    $x^\star$ (\cref{lem:continuousSystem-eq-stateTransitionMap-of-isForwardInvariant}), so
    $x^\star$ is $T$-periodic. -/)]
theorem IsInfinitesimallyContractingOn.exists_periodic_isTrajectoryOn {T : ℝ}
    (hC_closed : IsClosed C)
    (hC_ne : C.Nonempty)
    (hC : s.IsForwardInvariant u C)
    (hcomplete : ∀ t₀ ≥ 0, s.IsForwardCompleteOn u t₀ C)
    (hs : s.IsInfinitesimallyContractingOn u C c)
    (hc : 0 < c)
    (hT : 0 < T)
    (hper : ∀ t ≥ 0, ∀ x ∈ C, s.vectorField u (t + T) x = s.vectorField u t x) :
    ∃ xstar : ℝ → C, s.IsTrajectoryOn u (fun t => (xstar t : E)) (Ici 0) ∧
      ∀ t ≥ 0, xstar (t + T) = xstar t := by
  have := hC_closed.completeSpace_coe
  have := hC_ne.to_subtype
  have hu := hs.hasUniqueSolutionsOn
  -- solutions from `C` at time `0` exist on `[0, ∞)`
  have hmem : ∀ x₀ ∈ C, ∀ t ≥ 0, t ∈ s.existenceInterval u 0 x₀ := fun x₀ hx₀ t ht => by
    obtain ⟨y, hy, hyx⟩ := hcomplete 0 le_rfl 0 (fun _ => x₀) le_rfl
      (isTrajectoryOn_of_subsingleton (subsingleton_Icc_of_ge le_rfl)) hx₀
    exact ⟨ht, y, hyx ⟨le_rfl, le_rfl⟩, hy.mono Icc_subset_Ici_self⟩
  -- `Φ = φ(T; 0, ·)` is a contraction of the complete space `C`; Banach gives a fixed point `x̄`
  obtain ⟨xbar, hxbar, -⟩ := ContractingWith.banach_existsUniqueFixedPt
    (hs.contractingWith_stateTransitionMap hc hC (fun x₀ hx₀ => hmem x₀ hx₀ T hT.le) hT)
  have hxbar' : s.stateTransitionMap u T 0 xbar = xbar := congrArg Subtype.val hxbar
  -- `x⋆(t) = φ(t; 0, x̄)` is a trajectory on `[0, ∞)` with values in `C`
  have hx : s.IsTrajectoryOn u (fun t => s.stateTransitionMap u t 0 xbar) (Ici 0) :=
    (isTrajectoryOn_stateTransitionMap_of_isForwardInvariant hu hC xbar.2).mono
      fun t ht => hmem xbar xbar.2 t ht
  have hxC (t : ℝ) : s.stateTransitionMap u t 0 xbar ∈ C :=
    hC.mapsTo_stateTransitionMap t 0 xbar.2
  refine ⟨fun t => ⟨_, hxC t⟩, hx, fun t ht => Subtype.ext ?_⟩
  -- `t ↦ x⋆(t + T)` is a trajectory on `[0, ∞)`: by periodicity, the field along it at `τ ≥ 0` is
  -- the field along `x⋆` at `τ + T`
  have hshift : s.IsTrajectoryOn u (fun t => s.stateTransitionMap u (t + T) 0 xbar) (Ici 0) := by
    intro a b hab hab0
    beta_reduce
    have ha : 0 ≤ a := hab0 (left_mem_Icc.2 hab)
    obtain ⟨h_int, h_eq⟩ := hx (a + T) (b + T) (by linarith) fun τ hτ =>
      mem_Ici.2 (by linarith [hτ.1])
    have h_fun : EqOn (fun τ => s.vectorField u (τ + T) (s.stateTransitionMap u (τ + T) 0 xbar))
        (fun τ => s.vectorField u τ (s.stateTransitionMap u (τ + T) 0 xbar)) (uIcc a b) :=
      fun τ hτ => hper τ (by linarith [(uIcc_of_le hab ▸ hτ).1]) _ (hxC _)
    rw [← intervalIntegral.integral_congr h_fun, intervalIntegral.integral_comp_add_right
      (fun τ => s.vectorField u τ (s.stateTransitionMap u τ 0 xbar))]
    have h_int' : IntervalIntegrable
        (fun τ => s.vectorField u (τ + T) (s.stateTransitionMap u (τ + T) 0 xbar))
        MeasureTheory.volume a b := by
      simpa using h_int.comp_add_right T
    exact ⟨h_int'.congr fun τ hτ => h_fun (uIoc_subset_uIcc hτ), h_eq⟩
  -- it starts at `x⋆(T) = Φ(x̄) = x̄`, so it is `x⋆` by uniqueness of solutions in `C`
  simpa [hxbar'] using eq_stateTransitionMap_of_isForwardInvariant hu hC
    (hshift.mono Icc_subset_Ici_self) (hxC _) t ⟨ht, le_rfl⟩

/-- **Uniqueness of the periodic solution**: if the system is infinitesimally contracting with
rate `c > 0` on `C`, two `T`-periodic solutions on `[0, ∞)` with values in `C` agree there.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.6. -/
@[blueprint "ctds:thm:periodic-entrainment:unique"
  (title := "Uniqueness of the periodic solution")
  (statement := /-- Let the system be strongly infinitesimally contracting with rate $c > 0$ on
    $C$ (\cref{def:continuousSystem-isInfinitesimallyContractingOn}) and $T > 0$.  If
    $x, y : [0, \infty) \to C$ are trajectories on $[0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}) with $x(t + T) = x(t)$ and $y(t + T) = y(t)$ for
    every $t \ge 0$, then $x = y$ on $[0, \infty)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.6. -/)
  (proof := /-- By the contraction bound
    (\cref{thm:continuousSystem-isInfinitesimallyContractingOn-isContractingOn}) on $[0, t]$,
    $\|x(t) - y(t)\| \le e^{-ct} \|x(0) - y(0)\|$ for $t \ge 0$.  The function
    $t \mapsto \|x(t) - y(t)\|$ is $T$-periodic on $[0, \infty)$, so
    $\|x(t) - y(t)\| = \|x(t + kT) - y(t + kT)\| \le e^{-c(t + kT)} \|x(0) - y(0)\|$ for every
    $k \in \mathbb{N}$, which tends to $0$. -/)]
theorem IsInfinitesimallyContractingOn.eqOn_of_periodic {T : ℝ} {x y : ℝ → C}
    (hs : s.IsInfinitesimallyContractingOn u C c)
    (hc : 0 < c)
    (hT : 0 < T)
    (hx : s.IsTrajectoryOn u (fun t => (x t : E)) (Ici 0))
    (hxper : ∀ t ≥ 0, x (t + T) = x t)
    (hy : s.IsTrajectoryOn u (fun t => (y t : E)) (Ici 0))
    (hyper : ∀ t ≥ 0, y (t + T) = y t) :
    EqOn x y (Ici 0) := by
  intro t ht
  have ht : 0 ≤ t := ht
  -- a `T`-periodic map takes the same value at `t` and `t + n T`
  have hiter (z : ℝ → C) (hz : ∀ t ≥ 0, z (t + T) = z t) (n : ℕ) : z (t + n * T) = z t := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_one_mul, ← add_assoc, hz _ (add_nonneg ht (by positivity)), ih]
  -- the contraction bound from time `0` to time `t + (k + 1) T`
  have hbound (k : ℕ) : ‖(x t : E) - y t‖ ≤
      Real.exp (-c * (t + (k + 1) * T)) * ‖(x 0 : E) - y 0‖ := by
    have hτ : 0 < t + (k + 1) * T := by positivity
    have h := hs.isContractingOn 0 _ hτ (fun t => (x t : E)) (fun t => (y t : E))
      (hx.mono Icc_subset_Ici_self) (hy.mono Icc_subset_Ici_self) (fun t _ => (x t).2)
      (fun t _ => (y t).2) _ ⟨hτ.le, le_rfl⟩
    simp only [sub_zero] at h
    rwa [← Nat.cast_succ, hiter x hxper, hiter y hyper, Nat.cast_succ] at h
  -- the bound tends to `0` as `k → ∞`
  have hlim : Filter.Tendsto (fun k : ℕ => Real.exp (-c * (t + (k + 1) * T)) *
      ‖(x 0 : E) - y 0‖) Filter.atTop (nhds 0) := by
    have h := ((Filter.tendsto_atTop_add_const_left _ t
      ((Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const
        hT)).const_mul_atTop_of_neg (neg_lt_zero.2 hc))
    simpa using (Real.tendsto_exp_atBot.comp h).mul_const ‖(x 0 : E) - y 0‖
  exact Subtype.ext (sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' hlim hbound)))

/-- **Exponential convergence to the periodic solution**: if the system is infinitesimally
contracting with rate `c` on a forward invariant set `C`, then for every trajectory `x⋆` on
`[0, ∞)` with values in `C`, every `x₀ ∈ C` and `0 ≤ t₀ ≤ t` with `t` in the existence interval
from `(t₀, x₀)`, `‖φ(t; t₀, x₀) - x⋆(t)‖ ≤ e^{-c(t-t₀)} ‖x₀ - x⋆(t₀)‖`; in particular every
solution from `C` converges exponentially to the periodic solution of
`IsInfinitesimallyContractingOn.exists_periodic_isTrajectoryOn`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.6. -/
@[blueprint "ctds:thm:periodic-entrainment:bound"
  (title := "Exponential convergence to the periodic solution")
  (statement := /-- Let $C$ be forward invariant (\cref{def:continuousSystem-isForwardInvariant})
    and let the system be infinitesimally contracting with rate $c$ on $C$
    (\cref{def:continuousSystem-isInfinitesimallyContractingOn}).  Let $x^\star$ be a trajectory
    on $[0, \infty)$ (\cref{def:continuousSystem-isTrajectoryOn}) with values in $C$.  For every
    initial condition $x_0 \in C$ at time $t_0 \ge 0$ and every $t$ in the existence interval
    from $(t_0, x_0)$ (\cref{def:continuousSystem-existenceInterval}),
    \[ \bigl\|\varphi(t; t_0, x_0) - x^\star(t)\bigr\|
      \le e^{-c(t - t_0)} \, \bigl\|x_0 - x^\star(t_0)\bigr\| \]
    (\cref{def:continuousSystem-stateTransitionMap}).  Under the assumptions of
    \cref{ctds:thm:periodic-entrainment}, the existence interval is $[t_0, \infty)$, and every
    solution from $C$ converges exponentially to the $T$-periodic solution.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.6. -/)
  (proof := /-- Solutions are unique in $C$
    (\cref{thm:continuousSystem-isInfinitesimallyContractingOn-hasUniqueSolutionsOn}), so the
    restriction of $x^\star$ to $[t_0, t]$ is the solution from $x^\star(t_0) \in C$:
    $x^\star(t) = \varphi(t; t_0, x^\star(t_0))$
    (\cref{lem:continuousSystem-eq-stateTransitionMap-of-isForwardInvariant}), and $t$ is in the
    existence interval from $(t_0, x^\star(t_0))$.  Apply
    \cref{ctds:thm:main-contractivity-result:i} to the two solutions from time $t_0$. -/)]
theorem IsInfinitesimallyContractingOn.norm_stateTransitionMap_sub_le_of_isTrajectoryOn
    {xstar : ℝ → E} {x₀ : E} {t₀ t : ℝ}
    (hs : s.IsInfinitesimallyContractingOn u C c)
    (hC : s.IsForwardInvariant u C)
    (hxstar : s.IsTrajectoryOn u xstar (Ici 0))
    (hxstarC : MapsTo xstar (Ici 0) C)
    (hx₀ : x₀ ∈ C)
    (ht₀ : 0 ≤ t₀)
    (ht : t ∈ s.existenceInterval u t₀ x₀) :
    ‖s.stateTransitionMap u t t₀ x₀ - xstar t‖ ≤
      Real.exp (-c * (t - t₀)) * ‖x₀ - xstar t₀‖ := by
  have hu := hs.hasUniqueSolutionsOn
  have hxstar' : s.IsTrajectoryOn u xstar (Icc t₀ t) :=
    hxstar.mono (Icc_subset_Ici_iff ht.1 |>.2 ht₀)
  -- `x⋆` on `[t₀, t]` is the solution from `x⋆(t₀) ∈ C`
  rw [eq_stateTransitionMap_of_isForwardInvariant hu hC hxstar' (hxstarC ht₀) t ⟨ht.1, le_rfl⟩]
  exact hs.norm_stateTransitionMap_sub_le hC hx₀ (hxstarC ht₀) ht ⟨ht.1, xstar, rfl, hxstar'⟩

end ContinuousSystem

namespace DiscreteSystem

/-! ## Discrete time -/

variable {E U Y : Type*} [MetricSpace E] {s : DiscreteSystem E U Y} {u : ℕ → U} {C : Set E}
  {ρ : ℝ≥0}

/-- **Entrainment to periodic forcing**: in a complete space, if `C` is closed and nonempty, the
next-state maps send `C` into itself and are `T`-periodic in time on `C`, and the system is
contracting with factor `ρ < 1` on `C`, then the system has a unique `T`-periodic solution with
values in `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.19. -/
@[blueprint "ctds:thm:discrete-periodic-orbits"
  (title := "Discrete contractivity implies entrainment to periodic forcing")
  (statement := /-- Given a period $T \in \mathbb{N}$, $T \ge 1$, assume that
    \begin{enumerate}
    \item[(P1)] $C$ is a closed nonempty subset of the complete space $E$, and
      $F(k, C, u(k)) \subseteq C$ for every $k \in \mathbb{N}$;
    \item[(P2)] the system is strongly contracting with factor $\rho < 1$ on $C$
      (\cref{ctds:def:discrete-contractivity}); and
    \item[(P3)] the next-state maps are $T$-periodic on $C$:
      $F(k + T, x, u(k + T)) = F(k, x, u(k))$ for all $k \in \mathbb{N}$ and $x \in C$.
    \end{enumerate}
    Then there is exactly one $T$-periodic solution $x^\star : \mathbb{N} \to C$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.19. -/)
  (proof := /-- Let $\Phi = \psi_{0,T}$, a map of $C$ into itself
    (\cref{lem:discreteSystem-mapsTo-trajectoryFrom}).  By (P3),
    $\psi_{jT,(j+1)T} = \Phi$ for every $j$: the two compositions have the same factors in the
    same order.  By \cref{ctds:thm:discrete-main-contractivity:i:contraction}, $\Phi$ is a
    contraction of $C$ with factor $\rho^T < 1$, and $C$ is complete, being closed in the
    complete $E$; Banach's theorem (\cref{ctds:thm:BCT:i}) gives a unique fixed point
    $\bar{x} \in C$ of $\Phi$.  Let $x^\star(k) = \psi_{0,k}(\bar{x})$
    (\cref{def:discreteSystem-trajectoryFrom}), a trajectory with values in $C$
    (\cref{lem:discreteSystem-isTrajectoryOn-trajectoryFrom},
    \cref{lem:discreteSystem-mapsTo-trajectoryFrom}).  By (P3), $k \mapsto x^\star(k + T)$ is
    again a trajectory on $\mathbb{N}$, with value $\Phi(\bar{x}) = \bar{x}$ at time $0$, so it
    equals $x^\star$ (\cref{lem:discreteSystem-isTrajectoryOn-eq-trajectoryFrom}): $x^\star$ is
    $T$-periodic.  Conversely, a $T$-periodic solution $x$ with values in $C$ is the trajectory
    from $x(0)$ (\cref{lem:discreteSystem-isTrajectoryOn-eq-trajectoryFrom}), so
    $\Phi(x(0)) = x(T) = x(0)$, hence $x(0) = \bar{x}$ and $x = x^\star$. -/)]
theorem IsContractingOn.existsUnique_periodic_isTrajectory [CompleteSpace E] {T : ℕ}
    (hC_closed : IsClosed C)
    (hC_ne : C.Nonempty)
    (hC : ∀ k, MapsTo (s.vectorField u k) C C)
    (hs : s.IsContractingOn u C ρ)
    (hρ : ρ < 1)
    (hT : 0 < T)
    (hper : ∀ k, ∀ x ∈ C, s.vectorField u (k + T) x = s.vectorField u k x) :
    ∃! x : ℕ → C, s.IsTrajectory u (fun k => (x k : E)) ∧ Periodic x T := by
  have := hC_closed.completeSpace_coe
  have := hC_ne.to_subtype
  -- `Φ = ψ_{0,T}` is a contraction of the complete space `C`; Banach gives its fixed point `x̄`
  obtain ⟨xbar, hxbar, huniq⟩ := ContractingWith.banach_existsUniqueFixedPt
    (hs.contractingWith_trajectoryFrom hρ hC hT)
  have htraj (x₀ : E) : s.IsTrajectoryOn u (s.trajectoryFrom u 0 x₀) (Ici 0) :=
    s.isTrajectoryOn_trajectoryFrom u 0 x₀
  -- a solution from `C` at time `0` is `T`-periodic exactly when its initial state is a fixed
  -- point of `Φ`
  refine ⟨fun k => ⟨s.trajectoryFrom u 0 xbar k, mapsTo_trajectoryFrom hC 0 k xbar.2⟩,
    ⟨fun k => htraj xbar k (Nat.zero_le k), fun k => Subtype.ext ?_⟩, fun y ⟨hy, hyper⟩ => ?_⟩
  · -- `k ↦ x⋆(k + T)` is a trajectory with the value `Φ(x̄) = x̄` at time `0`
    have hshift : s.IsTrajectoryOn u (fun k => s.trajectoryFrom u 0 xbar (k + T)) (Ici 0) :=
      fun k _ => by
        change s.trajectoryFrom u 0 xbar (k + 1 + T) =
          s.vectorField u k (s.trajectoryFrom u 0 xbar (k + T))
        rw [show k + 1 + T = k + T + 1 by omega, htraj xbar (k + T) (Nat.zero_le _),
          hper k _ (mapsTo_trajectoryFrom hC 0 (k + T) xbar.2)]
    change s.trajectoryFrom u 0 xbar (k + T) = s.trajectoryFrom u 0 xbar k
    have := hshift.eq_trajectoryFrom (Nat.zero_le k)
    simp only [zero_add] at this
    rw [this]
    exact congrArg (fun x₀ => s.trajectoryFrom u 0 x₀ k) (congrArg Subtype.val hxbar)
  · -- a `T`-periodic solution is the trajectory from `y(0)`, a fixed point of `Φ`
    have hy_eq (k : ℕ) : (y k : E) = s.trajectoryFrom u 0 (y 0) k :=
      (hy.isTrajectoryOn (Ici 0)).eq_trajectoryFrom (Nat.zero_le k)
    have hfix : IsFixedPt ((mapsTo_trajectoryFrom hC 0 T).restrict
        (fun x₀ => s.trajectoryFrom u 0 x₀ T) C C) (y 0) :=
      Subtype.ext ((hy_eq T).symm.trans (by rw [← zero_add T, hyper 0]))
    funext k
    exact Subtype.ext ((hy_eq k).trans (by rw [huniq _ hfix]))

/-- **Geometric convergence to the periodic solution**: for `x₀, x̄ ∈ C` and `k ≥ k₀`,
`d(ψ_{k₀,k}(x₀), ψ_{0,k}(x̄)) ≤ ρ^{k-k₀} d(x₀, ψ_{0,k₀}(x̄))`; in particular every solution from
`C` converges geometrically to the periodic solution `x⋆(k) = ψ_{0,k}(x̄)` of
`IsContractingOn.existsUnique_periodic_isTrajectory`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.19. -/
@[blueprint "ctds:thm:discrete-periodic-orbits:bound"
  (title := "Geometric convergence to the periodic solution, discrete time")
  (statement := /-- Let $F(k, C, u(k)) \subseteq C$ for every $k$, and let the system be
    contracting with factor $\rho$ on $C$ (\cref{ctds:def:discrete-contractivity}).  For
    $\bar{x} \in C$, let $x^\star(k) = \psi_{0,k}(\bar{x})$
    (\cref{def:discreteSystem-trajectoryFrom}).  Then, for every initial condition $x_0 \in C$ at
    time $k_0 \in \mathbb{N}$ and all $k \ge k_0$,
    \[ d\bigl(\psi_{k_0,k}(x_0), x^\star(k)\bigr) \le \rho^{\,k - k_0}\,
      d\bigl(x_0, x^\star(k_0)\bigr). \]
    In particular, under the assumptions of \cref{ctds:thm:discrete-periodic-orbits}, every
    solution from $C$ converges geometrically to the unique $T$-periodic solution.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.19. -/)
  (proof := /-- By the composition property (\cref{ctds:eq:discrete-transition-map:composition}),
    $x^\star(k) = \psi_{k_0,k}(x^\star(k_0))$ for $k \ge k_0$, and $x^\star(k_0) \in C$
    (\cref{lem:discreteSystem-mapsTo-trajectoryFrom}); apply
    \cref{ctds:thm:discrete-main-contractivity:i} to the two solutions from time $k_0$. -/)]
theorem IsContractingOn.dist_trajectoryFrom_trajectoryFrom_le {xbar x₀ : E} {k₀ k : ℕ}
    (hs : s.IsContractingOn u C ρ)
    (hC : ∀ k, MapsTo (s.vectorField u k) C C)
    (hxbar : xbar ∈ C)
    (hx₀ : x₀ ∈ C)
    (hk : k₀ ≤ k) :
    dist (s.trajectoryFrom u k₀ x₀ k) (s.trajectoryFrom u 0 xbar k) ≤
      ρ ^ (k - k₀) * dist x₀ (s.trajectoryFrom u 0 xbar k₀) := by
  -- `x⋆(k) = ψ_{k₀,k}(x⋆(k₀))`, with `x⋆(k₀) ∈ C`
  rw [← s.trajectoryFrom_trajectoryFrom u xbar (Nat.zero_le k₀) hk]
  exact hs.dist_trajectoryFrom_le hC hx₀ (mapsTo_trajectoryFrom hC 0 k₀ hxbar) hk

end DiscreteSystem
