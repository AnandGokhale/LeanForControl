/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import LeanForControl.Systems.Discrete
public import Mathlib.Topology.MetricSpace.Defs
public import Architect

/-!
# `Stability.Discrete.ISS` — input-to-state stability of discrete-time systems

The discrete-time counterparts of the notions of `Stability.Continuous.ISS`.

## Main definitions

* `DiscreteSystem.ExponentiallyIncrementallyInputToStateStableWith` — any two trajectories under
  inputs with values in `𝒰` satisfy `d(x(k), y(k)) ≤ κ ρ^{k-k₀} d(x(k₀), y(k₀)) + g M` whenever
  `M` bounds `d(ux, uy)` on the steps `k₀, …, k - 1`.

## Conventions

* The decay is geometric, `κ ρ^{k-k₀}`; `ρ = e^{-c}` recovers the continuous-time form.
* States and inputs live in metric spaces; nothing uses a linear structure.
* As in `Stability.Discrete.Defs`, trajectories are quantified on rays `[k₀, ∞)`: the recursion
  defines a trajectory from every initial time and state for all later times.
-/

@[expose] public section

open Set

namespace DiscreteSystem

variable {E U Y : Type*} [MetricSpace E] [MetricSpace U]

/-- The system is **exponentially incrementally input-to-state stable** on the input set `𝒰`,
with overshoot `κ`, rate `ρ` and gain `g`: any two trajectories under inputs with values in `𝒰`
satisfy `d(x(k), y(k)) ≤ κ ρ^{k-k₀} d(x(k₀), y(k₀)) + g M` whenever `0 ≤ M` bounds
`d(ux(j), uy(j))` for `k₀ ≤ j < k`.

Reference: Angeli, *A Lyapunov approach to incremental stability properties*, IEEE Trans.
Automat. Control 47 (2002), the definition of incremental input-to-state stability, read in
discrete time with the bound `κ ρ^k r`, of class `KL` when `κ > 0` and `0 ≤ ρ < 1`, and the
linear gain `g M`. -/
@[blueprint "def:discreteSystem-exponentiallyIncrementallyInputToStateStableWith"
  (title := "Exponential incremental input-to-state stability, discrete time")
  (statement := /-- Let $\mathcal{U} \subseteq U$ and $\kappa, \rho, g \in \mathbb{R}$.  A
    discrete-time system with input is \emph{exponentially incrementally input-to-state stable
    on $\mathcal{U}$ with overshoot $\kappa$, rate $\rho$ and gain $g$} when any two trajectories
    $x$, $y$ (\cref{def:discreteSystem-isTrajectoryOn}) on $[k_0, \infty)$ under inputs $u_x$,
    $u_y$ with values in $\mathcal{U}$ on $[k_0, \infty)$ satisfy
    \[
      d\bigl(x(k), y(k)\bigr) \le \kappa \rho^{k - k_0} d\bigl(x(k_0), y(k_0)\bigr) + g M
      \qquad \forall\, k \ge k_0
    \]
    whenever $M \ge 0$ and $d\bigl(u_x(j), u_y(j)\bigr) \le M$ for all $k_0 \le j < k$.

    The counterpart of
    \cref{def:continuousSystem-exponentiallyIncrementallyInputToStateStableWith}.

    Reference: Angeli, \emph{A Lyapunov approach to incremental stability properties}, IEEE
    Trans.\ Automat.\ Control 47 (2002), the definition of incremental input-to-state stability,
    read in discrete time.  Differences:
    \begin{itemize} \item The bound is $\kappa \rho^{k} r$, of class $\mathcal{KL}$ when
    $\kappa > 0$ and $0 \le \rho < 1$, and the gain is linear, $g M$.
    \item Any bound $M \ge 0$ on the input difference replaces its maximum, which is
    equivalent; $M \ge 0$ is asked because for $k = k_0$ there is no step to bound.
    \end{itemize} -/)]
def ExponentiallyIncrementallyInputToStateStableWith (s : DiscreteSystem E U Y) (𝒰 : Set U)
    (κ ρ g : ℝ) : Prop :=
  ∀ (k₀ : ℕ) (ux uy : ℕ → U) (x y : ℕ → E),
    (∀ j ∈ Ici k₀, ux j ∈ 𝒰) → (∀ j ∈ Ici k₀, uy j ∈ 𝒰) →
    s.IsTrajectoryOn ux x (Ici k₀) → s.IsTrajectoryOn uy y (Ici k₀) →
      ∀ k ∈ Ici k₀, ∀ M : ℝ, 0 ≤ M → (∀ j ∈ Ico k₀ k, dist (ux j) (uy j) ≤ M) →
        dist (x k) (y k) ≤ κ * ρ ^ (k - k₀) * dist (x k₀) (y k₀) + g * M

end DiscreteSystem
