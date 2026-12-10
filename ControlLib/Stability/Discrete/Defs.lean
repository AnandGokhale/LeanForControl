/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Systems.Discrete
public import Mathlib.Analysis.SpecificLimits.Normed
public import Architect

/-!
# `Stability.Discrete.Defs` — stability of discrete-time systems

Stability notions for an equilibrium `x_eq` of an autonomous (input-free) discrete-time system
`x⁺ = f(k, x)`, as a `DiscreteSystem E Unit Y`.  A system with input is unforced first, by
`DiscreteSystem.zeroInput`.

These are the notions of `Stability.Continuous.Defs`, under the same names in the namespace
`DiscreteSystem`: one definition per notion, for time-varying systems, with the initial time `k₀`
explicit.  A time-invariant system is a special case.

Each notion `X` has a version `XOn` relative to a set `C` of allowed initial states, which adds the
hypothesis `x k₀ ∈ C` wherever trajectories are quantified.  `X` is the abbreviation `XOn univ`,
and each implication between the notions is also stated for the `…On` versions, with the same `C`.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), Definitions 4.4–4.6, read in discrete time;
Jungers and van de Wouw, *Discrete-time nonlinear control systems*, Encyclopedia of Systems and
Control Engineering (2026), Definitions 2 and 3, which state the time-invariant case.

## Which trajectories are quantified over

Every notion quantifies over trajectories on rays `[k₀, ∞)`.  In continuous time that would
silently exclude solutions escaping in finite time, which is why `Stability.Continuous.Defs` uses
segments for bounds and asks for forward completeness alongside limits.  In discrete time there is
nothing to exclude: the recursion defines a trajectory from every initial time and state for all
later times (`DiscreteSystem.exists_isTrajectoryOn`), and it is unique
(`DiscreteSystem.IsTrajectoryOn.eq`).  So the ray is the whole story, and no forward-completeness
condition appears.

## Conventions

* Inequalities are strict, as in `Stability.Continuous.Defs`; Jungers and van de Wouw use
  non-strict ones, which define the same notions.
* The exponential estimate is geometric, `‖x(k) - x_eq‖ ≤ C ‖x(k₀) - x_eq‖ ρ^{k-k₀}` with
  `0 ≤ ρ < 1`; `ρ = e^{-γ}` recovers the continuous-time form.
  `GloballyExponentiallyStableWithFactor` fixes the factor `ρ`.
* The equilibrium is a general `x_eq`; the references place it at the origin.
* The output space `Y` plays no role.
-/

@[expose] public section

open Set Filter Topology

namespace DiscreteSystem

variable {E Y : Type*} [NormedAddCommGroup E]

/-! ## Stability and instability -/

/-- The equilibrium `x_eq` is **stable relative to** a set `C` of initial states: for every
`ε > 0` and initial time `k₀` there is `δ > 0` such that every trajectory starting in `C` within
`δ` of `x_eq` at `k₀` stays within `ε` of it.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), Definition 4.4; Jungers and van de Wouw (2026),
Definition 2 (*stability*). -/
@[blueprint "def:discreteSystem-stableOn"
  (title := "Stability of a discrete-time system relative to a set")
  (statement := /-- Let $C \subseteq E$ be a set of initial states.  The equilibrium
    $x_{\mathrm{eq}}$ of an autonomous discrete-time system $x^{+} = f(k, x)$ is \emph{stable
    relative to $C$} when for every $\varepsilon > 0$ and $k_0 \in \mathbb{N}$ there is
    $\delta = \delta(\varepsilon, k_0) > 0$ such that every trajectory on $[k_0, \infty)$ with
    $x(k_0) \in C$ and $\|x(k_0) - x_{\mathrm{eq}}\| < \delta$ satisfies
    $\|x(k) - x_{\mathrm{eq}}\| < \varepsilon$ for all $k \ge k_0$.

    The counterpart of \cref{def:continuousSystem-stableOn}.  Trajectories on rays suffice: a
    discrete-time trajectory exists from every state for all later times
    (\cref{lem:discreteSystem-exists-isTrajectoryOn}).

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), Definition 4.4; Jungers and van de
    Wouw (2026), Definition 2. -/)]
def StableOn (s : DiscreteSystem E Unit Y) (C : Set E) (x_eq : E) : Prop :=
  ∀ ε > 0, ∀ k₀ : ℕ, ∃ δ > 0, ∀ x : ℕ → E,
    s.IsTrajectoryOn (fun _ => ()) x (Ici k₀) → x k₀ ∈ C → ‖x k₀ - x_eq‖ < δ →
      ∀ k ≥ k₀, ‖x k - x_eq‖ < ε

/-- The equilibrium `x_eq` is **stable**: stable relative to all of `E`. -/
@[blueprint "def:discreteSystem-stable"
  (title := "Stability of a discrete-time system")
  (statement := /-- The equilibrium $x_{\mathrm{eq}}$ is \emph{stable} when it is stable
    relative to all of $E$ (\cref{def:discreteSystem-stableOn}). -/)]
abbrev Stable (s : DiscreteSystem E Unit Y) (x_eq : E) : Prop :=
  s.StableOn univ x_eq

/-- The equilibrium `x_eq` is **unstable relative to** `C` when it is not stable relative to
`C`. -/
@[blueprint "def:discreteSystem-unstableOn"
  (title := "Instability of a discrete-time system relative to a set")
  (statement := /-- The equilibrium is \emph{unstable relative to} a set $C \subseteq E$ of
    initial states when it is not stable relative to $C$
    (\cref{def:discreteSystem-stableOn}). -/)]
def UnstableOn (s : DiscreteSystem E Unit Y) (C : Set E) (x_eq : E) : Prop :=
  ¬ s.StableOn C x_eq

/-- Instability relative to `C` is the negation of stability relative to `C`. -/
lemma unstableOn_iff_not_stableOn {s : DiscreteSystem E Unit Y} {C : Set E} {x_eq : E} :
    s.UnstableOn C x_eq ↔ ¬ s.StableOn C x_eq :=
  Iff.rfl

/-- The equilibrium `x_eq` is **unstable**: unstable relative to all of `E`, that is, not
stable. -/
@[blueprint "def:discreteSystem-unstable"
  (title := "Instability of a discrete-time system")
  (statement := /-- The equilibrium is \emph{unstable} when it is unstable relative to all of
    $E$ (\cref{def:discreteSystem-unstableOn}). -/)]
abbrev Unstable (s : DiscreteSystem E Unit Y) (x_eq : E) : Prop :=
  s.UnstableOn univ x_eq

/-- Instability is the negation of stability. -/
lemma unstable_iff_not_stable {s : DiscreteSystem E Unit Y} {x_eq : E} :
    s.Unstable x_eq ↔ ¬ s.Stable x_eq :=
  Iff.rfl

/-- The equilibrium `x_eq` is **uniformly stable relative to** `C`: `δ` in `StableOn` can be
chosen independently of the initial time, for initial states in `C`. -/
@[blueprint "def:discreteSystem-uniformlyStableOn"
  (title := "Uniform stability of a discrete-time system relative to a set")
  (statement := /-- The equilibrium is \emph{uniformly stable relative to} a set $C \subseteq E$
    of initial states when $\delta$ in \cref{def:discreteSystem-stableOn} can be chosen
    independently of $k_0$, for every trajectory with $x(k_0) \in C$. -/)]
def UniformlyStableOn (s : DiscreteSystem E Unit Y) (C : Set E) (x_eq : E) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ k₀ : ℕ, ∀ x : ℕ → E,
    s.IsTrajectoryOn (fun _ => ()) x (Ici k₀) → x k₀ ∈ C → ‖x k₀ - x_eq‖ < δ →
      ∀ k ≥ k₀, ‖x k - x_eq‖ < ε

/-- The equilibrium `x_eq` is **uniformly stable**: uniformly stable relative to all of `E`. -/
@[blueprint "def:discreteSystem-uniformlyStable"
  (title := "Uniform stability of a discrete-time system")
  (statement := /-- The equilibrium is \emph{uniformly stable} when it is uniformly stable
    relative to all of $E$ (\cref{def:discreteSystem-uniformlyStableOn}). -/)]
abbrev UniformlyStable (s : DiscreteSystem E Unit Y) (x_eq : E) : Prop :=
  s.UniformlyStableOn univ x_eq

/-- The equilibrium `x_eq` is **globally uniformly stable relative to** `C`: uniformly stable
relative to `C`, with a choice of `δ(ε)` that grows without bound, for initial states in `C`. -/
@[blueprint "def:discreteSystem-globallyUniformlyStableOn"
  (title := "Global uniform stability of a discrete-time system relative to a set")
  (statement := /-- The equilibrium is \emph{globally uniformly stable relative to} a set
    $C \subseteq E$ of initial states when it is uniformly stable relative to $C$
    (\cref{def:discreteSystem-uniformlyStableOn}) with a choice of $\delta(\varepsilon)$
    satisfying $\delta(\varepsilon) \to \infty$ as $\varepsilon \to \infty$. -/)]
def GloballyUniformlyStableOn (s : DiscreteSystem E Unit Y) (C : Set E) (x_eq : E) : Prop :=
  ∃ δ : ℝ → ℝ, (∀ ε > 0, 0 < δ ε) ∧ Tendsto δ atTop atTop ∧
    ∀ ε > 0, ∀ k₀ : ℕ, ∀ x : ℕ → E,
      s.IsTrajectoryOn (fun _ => ()) x (Ici k₀) → x k₀ ∈ C → ‖x k₀ - x_eq‖ < δ ε →
        ∀ k ≥ k₀, ‖x k - x_eq‖ < ε

/-- The equilibrium `x_eq` is **globally uniformly stable**: globally uniformly stable relative
to all of `E`. -/
@[blueprint "def:discreteSystem-globallyUniformlyStable"
  (title := "Global uniform stability of a discrete-time system")
  (statement := /-- The equilibrium is \emph{globally uniformly stable} when it is globally
    uniformly stable relative to all of $E$
    (\cref{def:discreteSystem-globallyUniformlyStableOn}). -/)]
abbrev GloballyUniformlyStable (s : DiscreteSystem E Unit Y) (x_eq : E) : Prop :=
  s.GloballyUniformlyStableOn univ x_eq

/-! ## Asymptotic stability -/

/-- The equilibrium `x_eq` is **locally asymptotically stable relative to** `C`: stable relative
to `C`, and for every initial time `k₀` there is `c > 0` such that trajectories starting in `C`
within `c` of `x_eq` converge to it.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), Definition 4.4; Jungers and van de Wouw (2026),
Definition 2 (*asymptotic stability*). -/
@[blueprint "def:discreteSystem-locallyAsymptoticallyStableOn"
  (title := "Local asymptotic stability of a discrete-time system relative to a set")
  (statement := /-- The equilibrium is \emph{locally asymptotically stable relative to} a set
    $C \subseteq E$ of initial states when it is stable relative to $C$
    (\cref{def:discreteSystem-stableOn}) and for every $k_0$ there is $c = c(k_0) > 0$ such
    that every trajectory on $[k_0, \infty)$ with $x(k_0) \in C$ and
    $\|x(k_0) - x_{\mathrm{eq}}\| < c$ satisfies $x(k) \to x_{\mathrm{eq}}$.  Unlike
    \cref{def:continuousSystem-locallyAsymptoticallyStableOn} no forward completeness is asked
    for: discrete-time trajectories always exist. -/)]
def LocallyAsymptoticallyStableOn (s : DiscreteSystem E Unit Y) (C : Set E) (x_eq : E) : Prop :=
  s.StableOn C x_eq ∧ ∀ k₀ : ℕ, ∃ c > 0, ∀ x : ℕ → E,
    s.IsTrajectoryOn (fun _ => ()) x (Ici k₀) → x k₀ ∈ C → ‖x k₀ - x_eq‖ < c →
      Tendsto x atTop (𝓝 x_eq)

/-- The equilibrium `x_eq` is **locally asymptotically stable**: locally asymptotically stable
relative to all of `E`. -/
@[blueprint "def:discreteSystem-locallyAsymptoticallyStable"
  (title := "Local asymptotic stability of a discrete-time system")
  (statement := /-- The equilibrium is \emph{locally asymptotically stable} when it is locally
    asymptotically stable relative to all of $E$
    (\cref{def:discreteSystem-locallyAsymptoticallyStableOn}). -/)]
abbrev LocallyAsymptoticallyStable (s : DiscreteSystem E Unit Y) (x_eq : E) : Prop :=
  s.LocallyAsymptoticallyStableOn univ x_eq

/-- The equilibrium `x_eq` is **globally asymptotically stable relative to** `C`: stable
relative to `C`, and every trajectory starting in `C` converges to it. -/
@[blueprint "def:discreteSystem-globallyAsymptoticallyStableOn"
  (title := "Global asymptotic stability of a discrete-time system relative to a set")
  (statement := /-- The equilibrium is \emph{globally asymptotically stable relative to} a set
    $C \subseteq E$ of initial states when it is stable relative to $C$
    (\cref{def:discreteSystem-stableOn}) and every trajectory on $[k_0, \infty)$ with
    $x(k_0) \in C$ satisfies $x(k) \to x_{\mathrm{eq}}$. -/)]
def GloballyAsymptoticallyStableOn (s : DiscreteSystem E Unit Y) (C : Set E) (x_eq : E) :
    Prop :=
  s.StableOn C x_eq ∧ ∀ k₀ : ℕ, ∀ x : ℕ → E,
    s.IsTrajectoryOn (fun _ => ()) x (Ici k₀) → x k₀ ∈ C → Tendsto x atTop (𝓝 x_eq)

/-- The equilibrium `x_eq` is **globally asymptotically stable**: globally asymptotically stable
relative to all of `E`. -/
@[blueprint "def:discreteSystem-globallyAsymptoticallyStable"
  (title := "Global asymptotic stability of a discrete-time system")
  (statement := /-- The equilibrium is \emph{globally asymptotically stable} when it is globally
    asymptotically stable relative to all of $E$
    (\cref{def:discreteSystem-globallyAsymptoticallyStableOn}). -/)]
abbrev GloballyAsymptoticallyStable (s : DiscreteSystem E Unit Y) (x_eq : E) : Prop :=
  s.GloballyAsymptoticallyStableOn univ x_eq

/-- Trajectories starting in `C` within `c` of `x_eq` are within any `η > 0` of it after a
number of steps `T(η)` that depends neither on the initial time nor on the trajectory. -/
@[blueprint "def:discreteSystem-hasUniformConvergenceTimeOn"
  (title := "Uniform convergence time relative to a set, discrete time")
  (statement := /-- Trajectories starting in a set $C \subseteq E$ within $c$ of
    $x_{\mathrm{eq}}$ have a \emph{uniform convergence time}: for every $\eta > 0$ there is
    $T = T(\eta) \in \mathbb{N}$ such that every trajectory on $[k_0, \infty)$ with
    $x(k_0) \in C$ and $\|x(k_0) - x_{\mathrm{eq}}\| < c$ satisfies
    $\|x(k) - x_{\mathrm{eq}}\| < \eta$ for $k \ge k_0 + T$. -/)]
def HasUniformConvergenceTimeOn (s : DiscreteSystem E Unit Y) (C : Set E) (x_eq : E) (c : ℝ) :
    Prop :=
  ∀ η > 0, ∃ T : ℕ, ∀ k₀ : ℕ, ∀ x : ℕ → E,
    s.IsTrajectoryOn (fun _ => ()) x (Ici k₀) → x k₀ ∈ C → ‖x k₀ - x_eq‖ < c →
      ∀ k ≥ k₀ + T, ‖x k - x_eq‖ < η

/-- Trajectories starting within `c` of `x_eq` have a **uniform convergence time**: relative to
all of `E`. -/
@[blueprint "def:discreteSystem-hasUniformConvergenceTime"
  (title := "Uniform convergence time, discrete time")
  (statement := /-- Trajectories starting within $c$ of $x_{\mathrm{eq}}$ have a \emph{uniform
    convergence time} when they have one relative to all of $E$
    (\cref{def:discreteSystem-hasUniformConvergenceTimeOn}). -/)]
abbrev HasUniformConvergenceTime (s : DiscreteSystem E Unit Y) (x_eq : E) (c : ℝ) : Prop :=
  s.HasUniformConvergenceTimeOn univ x_eq c

/-- The equilibrium `x_eq` is **uniformly asymptotically stable relative to** `C`: uniformly
stable relative to `C`, with a uniform convergence time from some ball around it, for initial
states in `C`. -/
@[blueprint "def:discreteSystem-uniformlyAsymptoticallyStableOn"
  (title := "Uniform asymptotic stability of a discrete-time system relative to a set")
  (statement := /-- The equilibrium is \emph{uniformly asymptotically stable relative to} a set
    $C \subseteq E$ of initial states when it is uniformly stable relative to $C$
    (\cref{def:discreteSystem-uniformlyStableOn}) and there is $c > 0$ from which convergence of
    trajectories starting in $C$ has a uniform convergence time
    (\cref{def:discreteSystem-hasUniformConvergenceTimeOn}). -/)]
def UniformlyAsymptoticallyStableOn (s : DiscreteSystem E Unit Y) (C : Set E) (x_eq : E) :
    Prop :=
  s.UniformlyStableOn C x_eq ∧ ∃ c > 0, s.HasUniformConvergenceTimeOn C x_eq c

/-- The equilibrium `x_eq` is **uniformly asymptotically stable**: uniformly asymptotically
stable relative to all of `E`. -/
@[blueprint "def:discreteSystem-uniformlyAsymptoticallyStable"
  (title := "Uniform asymptotic stability of a discrete-time system")
  (statement := /-- The equilibrium is \emph{uniformly asymptotically stable} when it is
    uniformly asymptotically stable relative to all of $E$
    (\cref{def:discreteSystem-uniformlyAsymptoticallyStableOn}). -/)]
abbrev UniformlyAsymptoticallyStable (s : DiscreteSystem E Unit Y) (x_eq : E) : Prop :=
  s.UniformlyAsymptoticallyStableOn univ x_eq

/-- The equilibrium `x_eq` is **globally uniformly asymptotically stable relative to** `C`:
globally uniformly stable relative to `C`, with a uniform convergence time from every ball
around it, for initial states in `C`. -/
@[blueprint "def:discreteSystem-globallyUniformlyAsymptoticallyStableOn"
  (title := "Global uniform asymptotic stability of a discrete-time system relative to a set")
  (statement := /-- The equilibrium is \emph{globally uniformly asymptotically stable relative
    to} a set $C \subseteq E$ of initial states when it is globally uniformly stable relative to
    $C$ (\cref{def:discreteSystem-globallyUniformlyStableOn}) and for every $c > 0$ the
    trajectories starting in $C$ within $c$ of $x_{\mathrm{eq}}$ have a uniform convergence time
    (\cref{def:discreteSystem-hasUniformConvergenceTimeOn}). -/)]
def GloballyUniformlyAsymptoticallyStableOn (s : DiscreteSystem E Unit Y) (C : Set E)
    (x_eq : E) : Prop :=
  s.GloballyUniformlyStableOn C x_eq ∧ ∀ c > 0, s.HasUniformConvergenceTimeOn C x_eq c

/-- The equilibrium `x_eq` is **globally uniformly asymptotically stable**: globally uniformly
asymptotically stable relative to all of `E`. -/
@[blueprint "def:discreteSystem-globallyUniformlyAsymptoticallyStable"
  (title := "Global uniform asymptotic stability of a discrete-time system")
  (statement := /-- The equilibrium is \emph{globally uniformly asymptotically stable} when it is
    globally uniformly asymptotically stable relative to all of $E$
    (\cref{def:discreteSystem-globallyUniformlyAsymptoticallyStableOn}). -/)]
abbrev GloballyUniformlyAsymptoticallyStable (s : DiscreteSystem E Unit Y) (x_eq : E) : Prop :=
  s.GloballyUniformlyAsymptoticallyStableOn univ x_eq

/-! ## Exponential stability -/

/-- The equilibrium `x_eq` is **locally exponentially stable relative to** `C` (geometrically
stable relative to `C`): there are `c, C₀ > 0` and `0 ≤ ρ < 1` such that every trajectory
starting in `C` within `c` of `x_eq` satisfies `‖x(k) - x_eq‖ ≤ C₀ ‖x(k₀) - x_eq‖ ρ^{k-k₀}`.
The constants do not depend on `k₀`.

Reference: Jungers and van de Wouw (2026), Definition 2 (*exponential stability or geometric
stability*), estimate (6). -/
@[blueprint "def:discreteSystem-locallyExponentiallyStableOn"
  (title := "Local exponential stability of a discrete-time system relative to a set")
  (statement := /-- The equilibrium is \emph{locally exponentially stable relative to} a set
    $C \subseteq E$ of initial states, or \emph{geometrically stable relative to $C$}, when there
    are $c, C_0 > 0$ and $0 \le \rho < 1$ such that every trajectory on $[k_0, \infty)$ with
    $x(k_0) \in C$ and $\|x(k_0) - x_{\mathrm{eq}}\| < c$ satisfies
    \[
      \|x(k) - x_{\mathrm{eq}}\| \le C_0\,\|x(k_0) - x_{\mathrm{eq}}\|\,\rho^{k - k_0}
      \qquad \forall\, k \ge k_0.
    \]
    The counterpart of \cref{def:continuousSystem-locallyExponentiallyStableOn}, with
    $\rho = e^{-\gamma}$.

    Reference: Jungers and van de Wouw (2026), Definition 2, estimate (6). -/)]
def LocallyExponentiallyStableOn (s : DiscreteSystem E Unit Y) (C : Set E) (x_eq : E) : Prop :=
  ∃ c > 0, ∃ C₀ > 0, ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ k₀ : ℕ, ∀ x : ℕ → E,
    s.IsTrajectoryOn (fun _ => ()) x (Ici k₀) → x k₀ ∈ C → ‖x k₀ - x_eq‖ < c →
      ∀ k ≥ k₀, ‖x k - x_eq‖ ≤ C₀ * ‖x k₀ - x_eq‖ * ρ ^ (k - k₀)

/-- The equilibrium `x_eq` is **locally exponentially stable** (geometrically stable): locally
exponentially stable relative to all of `E`. -/
@[blueprint "def:discreteSystem-locallyExponentiallyStable"
  (title := "Local exponential stability of a discrete-time system")
  (statement := /-- The equilibrium is \emph{locally exponentially stable} when it is locally
    exponentially stable relative to all of $E$
    (\cref{def:discreteSystem-locallyExponentiallyStableOn}). -/)]
abbrev LocallyExponentiallyStable (s : DiscreteSystem E Unit Y) (x_eq : E) : Prop :=
  s.LocallyExponentiallyStableOn univ x_eq

/-- The equilibrium `x_eq` is **globally exponentially stable relative to** `C`: the geometric
estimate holds for every initial state in `C`. -/
@[blueprint "def:discreteSystem-globallyExponentiallyStableOn"
  (title := "Global exponential stability of a discrete-time system relative to a set")
  (statement := /-- The equilibrium is \emph{globally exponentially stable relative to} a set
    $C \subseteq E$ of initial states when the estimate of
    \cref{def:discreteSystem-locallyExponentiallyStableOn} holds for every trajectory with
    $x(k_0) \in C$, with no radius $c$. -/)]
def GloballyExponentiallyStableOn (s : DiscreteSystem E Unit Y) (C : Set E) (x_eq : E) :
    Prop :=
  ∃ C₀ > 0, ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ k₀ : ℕ, ∀ x : ℕ → E,
    s.IsTrajectoryOn (fun _ => ()) x (Ici k₀) → x k₀ ∈ C →
      ∀ k ≥ k₀, ‖x k - x_eq‖ ≤ C₀ * ‖x k₀ - x_eq‖ * ρ ^ (k - k₀)

/-- The equilibrium `x_eq` is **globally exponentially stable**: globally exponentially stable
relative to all of `E`. -/
@[blueprint "def:discreteSystem-globallyExponentiallyStable"
  (title := "Global exponential stability of a discrete-time system")
  (statement := /-- The equilibrium is \emph{globally exponentially stable} when it is globally
    exponentially stable relative to all of $E$
    (\cref{def:discreteSystem-globallyExponentiallyStableOn}). -/)]
abbrev GloballyExponentiallyStable (s : DiscreteSystem E Unit Y) (x_eq : E) : Prop :=
  s.GloballyExponentiallyStableOn univ x_eq

/-- The equilibrium `x_eq` is **globally exponentially stable with factor** `ρ` **relative to** `C`:
there is `C₀ > 0` such that every trajectory starting in `C` satisfies
`‖x(k) - x_eq‖ ≤ C₀ ‖x(k₀) - x_eq‖ ρ^{k-k₀}`.  The factor is a parameter, not an existential:
`GloballyExponentiallyStableOn` is this for some `0 ≤ ρ < 1`
(`globallyExponentiallyStableOn_iff_exists_globallyExponentiallyStableWithFactorOn`). -/
@[blueprint "def:discreteSystem-globallyExponentiallyStableWithFactorOn"
  (title := "Discrete-time global exponential stability with a given factor, relative to a set")
  (statement := /-- Let $\rho \in \mathbb{R}$.  The equilibrium is \emph{globally exponentially
    stable with factor $\rho$ relative to} a set $C \subseteq E$ of initial states when there is
    $C_0 > 0$ such that every trajectory on $[k_0, \infty)$ with $x(k_0) \in C$ satisfies
    \[
      \|x(k) - x_{\mathrm{eq}}\| \le C_0\,\|x(k_0) - x_{\mathrm{eq}}\|\,\rho^{k - k_0}
      \qquad \forall\, k \ge k_0.
    \]
    Global exponential stability relative to $C$
    (\cref{def:discreteSystem-globallyExponentiallyStableOn}) is this property for some
    $0 \le \rho < 1$. -/)]
def GloballyExponentiallyStableWithFactorOn (s : DiscreteSystem E Unit Y) (C : Set E) (x_eq : E)
    (ρ : ℝ) : Prop :=
  ∃ C₀ > 0, ∀ k₀ : ℕ, ∀ x : ℕ → E,
    s.IsTrajectoryOn (fun _ => ()) x (Ici k₀) → x k₀ ∈ C →
      ∀ k ≥ k₀, ‖x k - x_eq‖ ≤ C₀ * ‖x k₀ - x_eq‖ * ρ ^ (k - k₀)

/-- The equilibrium `x_eq` is **globally exponentially stable with factor** `ρ`: relative to all of
`E`. -/
@[blueprint "def:discreteSystem-globallyExponentiallyStableWithFactor"
  (title := "Global exponential stability of a discrete-time system with a given factor")
  (statement := /-- The equilibrium is \emph{globally exponentially stable with factor $\rho$}
    when it is globally exponentially stable with factor $\rho$ relative to all of $E$
    (\cref{def:discreteSystem-globallyExponentiallyStableWithFactorOn}). -/)]
abbrev GloballyExponentiallyStableWithFactor (s : DiscreteSystem E Unit Y) (x_eq : E) (ρ : ℝ) :
    Prop :=
  s.GloballyExponentiallyStableWithFactorOn univ x_eq ρ

/-- **Global exponential stability is stability with some factor below one**: relative to `C`, the
equilibrium is globally exponentially stable iff it is so with some factor `0 ≤ ρ < 1`. -/
@[blueprint "lem:discreteSystem-globallyExponentiallyStableOn-iff-exists-withFactorOn"
  (title := "Global exponential stability is stability with some factor below one")
  (latexEnv := "lemma")
  (statement := /-- The equilibrium of a discrete-time system is globally exponentially stable
    relative to $C$ (\cref{def:discreteSystem-globallyExponentiallyStableOn}) if and only if it is
    globally exponentially stable with factor $\rho$ relative to $C$
    (\cref{def:discreteSystem-globallyExponentiallyStableWithFactorOn}) for some
    $0 \le \rho < 1$. -/)
  (proof := /-- Both say that there are $C_0 > 0$ and $0 \le \rho < 1$ with the same estimate;
    only the order of the existential quantifiers differs. -/)]
theorem globallyExponentiallyStableOn_iff_exists_globallyExponentiallyStableWithFactorOn
    {s : DiscreteSystem E Unit Y} {C : Set E} {x_eq : E} :
    s.GloballyExponentiallyStableOn C x_eq ↔
      ∃ ρ ∈ Ico (0 : ℝ) 1, s.GloballyExponentiallyStableWithFactorOn C x_eq ρ := by
  constructor
  · rintro ⟨C₀, hC₀, ρ, hρ₀, hρ₁, h⟩
    exact ⟨ρ, ⟨hρ₀, hρ₁⟩, C₀, hC₀, h⟩
  · rintro ⟨ρ, ⟨hρ₀, hρ₁⟩, C₀, hC₀, h⟩
    exact ⟨C₀, hC₀, ρ, hρ₀, hρ₁, h⟩

/-! ## Boundedness -/

/-- Trajectories starting in `C` are **uniformly bounded** around `x_c`: there is `c > 0` such
that for every `a < c` a bound `β(a)` holds for all trajectories starting in `C` within `a` of
`x_c`.  A property of the system rather than of an equilibrium: `x_c` need not be one.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), Definition 4.6, read in discrete time. -/
@[blueprint "def:discreteSystem-uniformlyBoundedOn"
  (title := "Uniform boundedness of a discrete-time system relative to a set")
  (statement := /-- Trajectories starting in a set $C \subseteq E$ are \emph{uniformly bounded}
    around $x_c$ when there is $c > 0$ such that for every $0 < a < c$ there is
    $\beta = \beta(a) > 0$ with
    \[
      \|x(k_0) - x_c\| \le a \;\Rightarrow\; \|x(k) - x_c\| \le \beta \qquad \forall\, k \ge k_0
    \]
    for every trajectory on $[k_0, \infty)$ with $x(k_0) \in C$.  The counterpart of
    \cref{def:continuousSystem-uniformlyBoundedOn}.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), Definition 4.6. -/)]
def UniformlyBoundedOn (s : DiscreteSystem E Unit Y) (C : Set E) (x_c : E) : Prop :=
  ∃ c > 0, ∀ a, 0 < a → a < c → ∃ β > 0, ∀ k₀ : ℕ, ∀ x : ℕ → E,
    s.IsTrajectoryOn (fun _ => ()) x (Ici k₀) → x k₀ ∈ C → ‖x k₀ - x_c‖ ≤ a →
      ∀ k ≥ k₀, ‖x k - x_c‖ ≤ β

/-- Trajectories are **uniformly bounded** around `x_c`: relative to all of `E`. -/
@[blueprint "def:discreteSystem-uniformlyBounded"
  (title := "Uniform boundedness of a discrete-time system")
  (statement := /-- Trajectories are \emph{uniformly bounded} around $x_c$ when the trajectories
    starting in all of $E$ are (\cref{def:discreteSystem-uniformlyBoundedOn}). -/)]
abbrev UniformlyBounded (s : DiscreteSystem E Unit Y) (x_c : E) : Prop :=
  s.UniformlyBoundedOn univ x_c

/-- Trajectories starting in `C` are **globally uniformly bounded** around `x_c`:
`UniformlyBoundedOn` for every initial radius `a`. -/
@[blueprint "def:discreteSystem-globallyUniformlyBoundedOn"
  (title := "Global uniform boundedness of a discrete-time system relative to a set")
  (statement := /-- Trajectories starting in a set $C \subseteq E$ are \emph{globally uniformly
    bounded} around $x_c$ when the bound of \cref{def:discreteSystem-uniformlyBoundedOn} holds
    for every $a > 0$, with no radius $c$. -/)]
def GloballyUniformlyBoundedOn (s : DiscreteSystem E Unit Y) (C : Set E) (x_c : E) : Prop :=
  ∀ a > 0, ∃ β > 0, ∀ k₀ : ℕ, ∀ x : ℕ → E,
    s.IsTrajectoryOn (fun _ => ()) x (Ici k₀) → x k₀ ∈ C → ‖x k₀ - x_c‖ ≤ a →
      ∀ k ≥ k₀, ‖x k - x_c‖ ≤ β

/-- Trajectories are **globally uniformly bounded** around `x_c`: relative to all of `E`. -/
@[blueprint "def:discreteSystem-globallyUniformlyBounded"
  (title := "Global uniform boundedness of a discrete-time system")
  (statement := /-- Trajectories are \emph{globally uniformly bounded} around $x_c$ when the
    trajectories starting in all of $E$ are
    (\cref{def:discreteSystem-globallyUniformlyBoundedOn}). -/)]
abbrev GloballyUniformlyBounded (s : DiscreteSystem E Unit Y) (x_c : E) : Prop :=
  s.GloballyUniformlyBoundedOn univ x_c


/-- Trajectories starting in `C` are **uniformly ultimately bounded** with ultimate bound `b`
around `x_c`: there is `c > 0` such that for every `a < c` a number of steps `T(a, b)` brings
every trajectory starting in `C` within `a` of `x_c` to within `b` of it.  A property of the
system rather than of an equilibrium: `x_c` need not be one.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), Definition 4.6; Jungers and van de Wouw (2026),
Definition 3, for a time-invariant system. -/
@[blueprint "def:discreteSystem-uniformlyUltimatelyBoundedOn"
  (title := "Uniform ultimate boundedness of a discrete-time system relative to a set")
  (statement := /-- Trajectories starting in a set $C \subseteq E$ are \emph{uniformly ultimately
    bounded} with ultimate bound $b$ around $x_c$ when there is $c > 0$ such that for every
    $0 < a < c$ there is $T = T(a, b) \in \mathbb{N}$ with
    \[
      \|x(k_0) - x_c\| \le a \;\Rightarrow\; \|x(k) - x_c\| \le b \qquad \forall\, k \ge k_0 + T
    \]
    for every trajectory on $[k_0, \infty)$ with $x(k_0) \in C$.  The point $x_c$ need not be an
    equilibrium.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), Definition 4.6; Jungers and van de
    Wouw (2026), Definition 3. -/)]
def UniformlyUltimatelyBoundedOn (s : DiscreteSystem E Unit Y) (C : Set E) (x_c : E) (b : ℝ) :
    Prop :=
  ∃ c > 0, ∀ a, 0 < a → a < c → ∃ T : ℕ, ∀ k₀ : ℕ, ∀ x : ℕ → E,
    s.IsTrajectoryOn (fun _ => ()) x (Ici k₀) → x k₀ ∈ C → ‖x k₀ - x_c‖ ≤ a →
      ∀ k ≥ k₀ + T, ‖x k - x_c‖ ≤ b

/-- Trajectories are **uniformly ultimately bounded** with ultimate bound `b` around `x_c`:
relative to all of `E`. -/
@[blueprint "def:discreteSystem-uniformlyUltimatelyBounded"
  (title := "Uniform ultimate boundedness of a discrete-time system")
  (statement := /-- Trajectories are \emph{uniformly ultimately bounded} with ultimate bound $b$
    around $x_c$ when the trajectories starting in all of $E$ are
    (\cref{def:discreteSystem-uniformlyUltimatelyBoundedOn}). -/)]
abbrev UniformlyUltimatelyBounded (s : DiscreteSystem E Unit Y) (x_c : E) (b : ℝ) : Prop :=
  s.UniformlyUltimatelyBoundedOn univ x_c b

/-- Trajectories starting in `C` are **globally uniformly ultimately bounded** with ultimate
bound `b` around `x_c`: `UniformlyUltimatelyBoundedOn` for every initial radius `a`. -/
@[blueprint "def:discreteSystem-globallyUniformlyUltimatelyBoundedOn"
  (title := "Global uniform ultimate boundedness of a discrete-time system relative to a set")
  (statement := /-- Trajectories starting in a set $C \subseteq E$ are \emph{globally uniformly
    ultimately bounded} with ultimate bound $b$ around $x_c$ when
    \cref{def:discreteSystem-uniformlyUltimatelyBoundedOn} holds for every $a > 0$, with no
    radius $c$. -/)]
def GloballyUniformlyUltimatelyBoundedOn (s : DiscreteSystem E Unit Y) (C : Set E) (x_c : E)
    (b : ℝ) : Prop :=
  ∀ a > 0, ∃ T : ℕ, ∀ k₀ : ℕ, ∀ x : ℕ → E,
    s.IsTrajectoryOn (fun _ => ()) x (Ici k₀) → x k₀ ∈ C → ‖x k₀ - x_c‖ ≤ a →
      ∀ k ≥ k₀ + T, ‖x k - x_c‖ ≤ b

/-- Trajectories are **globally uniformly ultimately bounded** with ultimate bound `b` around
`x_c`: relative to all of `E`. -/
@[blueprint "def:discreteSystem-globallyUniformlyUltimatelyBounded"
  (title := "Global uniform ultimate boundedness of a discrete-time system")
  (statement := /-- Trajectories are \emph{globally uniformly ultimately bounded} with ultimate
    bound $b$ around $x_c$ when the trajectories starting in all of $E$ are
    (\cref{def:discreteSystem-globallyUniformlyUltimatelyBoundedOn}). -/)]
abbrev GloballyUniformlyUltimatelyBounded (s : DiscreteSystem E Unit Y) (x_c : E) (b : ℝ) :
    Prop :=
  s.GloballyUniformlyUltimatelyBoundedOn univ x_c b

/-! ## Implications between the notions -/

variable {s : DiscreteSystem E Unit Y} {x_eq : E}

/-- **A stable equilibrium is a fixed point** of every step map: the trajectory from `x_eq` at
time `k` stays within every `ε` of `x_eq`, so its first step lands on `x_eq`. -/
@[blueprint "lem:discreteSystem-stable-isFixedPt"
  (title := "A stable equilibrium is a fixed point")
  (latexEnv := "lemma")
  (statement := /-- If $x_{\mathrm{eq}}$ is stable (\cref{def:discreteSystem-stable}), then
    $f(k, x_{\mathrm{eq}}) = x_{\mathrm{eq}}$ for every $k$. -/)
  (proof := /-- The trajectory from $x_{\mathrm{eq}}$ at time $k$ stays within every
    $\varepsilon > 0$ of $x_{\mathrm{eq}}$, so its value at $k + 1$, which is
    $f(k, x_{\mathrm{eq}})$, is at distance $0$. -/)]
lemma Stable.isFixedPt (h : s.Stable x_eq) (k : ℕ) : s.F k x_eq () = x_eq := by
  obtain ⟨x, hx, hx₀⟩ := s.exists_isTrajectoryOn (fun _ => ()) k x_eq
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨δ, hδ, h_bound⟩ := h ε hε k
  have h_near := h_bound x hx trivial (by simpa [hx₀] using hδ) (k + 1) (Nat.le_succ k)
  rw [hx k self_mem_Ici, hx₀] at h_near
  rw [dist_eq_norm]
  exact h_near.le

/-- **Instability relative to `C` from a fixed escape radius.**  If for every `δ > 0` some
trajectory starting in `C` within `δ` of `x_eq` reaches distance `ε`, then `x_eq` is unstable
relative to `C`. -/
@[blueprint "lem:discreteSystem-unstableOn-of-escape"
  (title := "Instability relative to a set from a fixed escape radius, discrete time")
  (latexEnv := "lemma")
  (statement := /-- Let $C \subseteq E$, and fix $\varepsilon > 0$ and $k_0$.  If for every
    $\delta > 0$ some trajectory on $[k_0, \infty)$ starts in $C$ within $\delta$ of
    $x_{\mathrm{eq}}$ and reaches distance at least $\varepsilon$ from it, then $x_{\mathrm{eq}}$
    is unstable relative to $C$ (\cref{def:discreteSystem-unstableOn}). -/)]
lemma unstableOn_of_escape {C : Set E} {ε : ℝ} (hε : 0 < ε) (k₀ : ℕ)
    (hescape : ∀ δ > 0, ∃ (x : ℕ → E) (k : ℕ),
      s.IsTrajectoryOn (fun _ => ()) x (Ici k₀) ∧ x k₀ ∈ C ∧ ‖x k₀ - x_eq‖ < δ ∧ k₀ ≤ k ∧
        ε ≤ ‖x k - x_eq‖) :
    s.UnstableOn C x_eq := by
  intro h
  obtain ⟨δ, hδ, h_bound⟩ := h ε hε k₀
  obtain ⟨x, k, hx, hxC, hx₀, hk, h_far⟩ := hescape δ hδ
  exact h_far.not_gt (h_bound x hx hxC hx₀ k hk)

/-- **Instability from a fixed escape radius.**  If for every `δ > 0` some trajectory starting
within `δ` of `x_eq` reaches distance `ε`, then `x_eq` is unstable. -/
@[blueprint "lem:discreteSystem-unstable-of-escape"
  (title := "Instability from a fixed escape radius, discrete time")
  (latexEnv := "lemma")
  (statement := /-- Fix $\varepsilon > 0$ and $k_0$.  If for every $\delta > 0$ some trajectory on
    $[k_0, \infty)$ starts within $\delta$ of $x_{\mathrm{eq}}$ and reaches distance at least
    $\varepsilon$ from it, then $x_{\mathrm{eq}}$ is unstable
    (\cref{def:discreteSystem-unstable}). -/)]
lemma unstable_of_escape {ε : ℝ} (hε : 0 < ε) (k₀ : ℕ)
    (hescape : ∀ δ > 0, ∃ (x : ℕ → E) (k : ℕ),
      s.IsTrajectoryOn (fun _ => ()) x (Ici k₀) ∧ ‖x k₀ - x_eq‖ < δ ∧ k₀ ≤ k ∧
        ε ≤ ‖x k - x_eq‖) :
    s.Unstable x_eq :=
  unstableOn_of_escape hε k₀ fun δ hδ => (hescape δ hδ).imp fun _ ⟨k, hx, h⟩ =>
    ⟨k, hx, trivial, h⟩

/-- Uniform stability relative to `C` implies stability relative to `C`. -/
@[blueprint "lem:discreteSystem-uniformlyStable-stableOn"
  (title := "Uniform stability implies stability relative to a set, discrete time")
  (latexEnv := "lemma")
  (statement := /-- An equilibrium that is uniformly stable relative to a set $C \subseteq E$
    (\cref{def:discreteSystem-uniformlyStableOn}) is stable relative to $C$
    (\cref{def:discreteSystem-stableOn}). -/)]
lemma UniformlyStableOn.stableOn {C : Set E} (h : s.UniformlyStableOn C x_eq) :
    s.StableOn C x_eq := fun ε hε k₀ => by
  obtain ⟨δ, hδ, h_bound⟩ := h ε hε
  exact ⟨δ, hδ, h_bound k₀⟩

/-- Uniform stability implies stability. -/
@[blueprint "lem:discreteSystem-uniformlyStable-stable"
  (title := "Uniform stability implies stability, discrete time")
  (latexEnv := "lemma")
  (statement := /-- A uniformly stable equilibrium (\cref{def:discreteSystem-uniformlyStable}) is
    stable (\cref{def:discreteSystem-stable}). -/)]
lemma UniformlyStable.stable (h : s.UniformlyStable x_eq) : s.Stable x_eq :=
  UniformlyStableOn.stableOn h

/-- Uniform stability relative to `S` gives uniform stability relative to `C` when `S` contains
the points of `C` near `x_eq`. -/
lemma UniformlyStableOn.mono_of_mem_nhdsWithin {C S : Set E} (h : s.UniformlyStableOn S x_eq)
    (hS : S ∈ 𝓝[C] x_eq) : s.UniformlyStableOn C x_eq := by
  obtain ⟨η, hη, hηS⟩ := Metric.mem_nhdsWithin_iff.mp hS
  intro ε hε
  obtain ⟨δ, hδ, h_bound⟩ := h ε hε
  refine ⟨min δ η, lt_min hδ hη, fun k₀ x hx hxC hx₀ =>
    h_bound k₀ x hx ?_ (hx₀.trans_le (min_le_left _ _))⟩
  exact hηS ⟨mem_ball_iff_norm.mpr (hx₀.trans_le (min_le_right _ _)), hxC⟩

/-- Global uniform stability relative to `C` implies uniform stability relative to `C`. -/
lemma GloballyUniformlyStableOn.uniformlyStableOn {C : Set E}
    (h : s.GloballyUniformlyStableOn C x_eq) : s.UniformlyStableOn C x_eq := fun ε hε => by
  obtain ⟨δ, hδ_pos, -, h_bound⟩ := h
  exact ⟨δ ε, hδ_pos ε hε, h_bound ε hε⟩

/-- Global uniform stability implies uniform stability. -/
lemma GloballyUniformlyStable.uniformlyStable (h : s.GloballyUniformlyStable x_eq) :
    s.UniformlyStable x_eq :=
  GloballyUniformlyStableOn.uniformlyStableOn h

/-- Local asymptotic stability relative to `C` implies stability relative to `C`. -/
lemma LocallyAsymptoticallyStableOn.stableOn {C : Set E}
    (h : s.LocallyAsymptoticallyStableOn C x_eq) : s.StableOn C x_eq :=
  h.1

/-- Local asymptotic stability implies stability. -/
lemma LocallyAsymptoticallyStable.stable (h : s.LocallyAsymptoticallyStable x_eq) :
    s.Stable x_eq :=
  LocallyAsymptoticallyStableOn.stableOn h

/-- Global asymptotic stability relative to `C` implies local asymptotic stability relative to
`C`. -/
@[blueprint "lem:discreteSystem-globallyAsymptoticallyStable-localOn"
  (title := "Global asymptotic stability implies local relative to a set, discrete time")
  (latexEnv := "lemma")
  (statement := /-- An equilibrium that is globally asymptotically stable relative to a set
    $C \subseteq E$ (\cref{def:discreteSystem-globallyAsymptoticallyStableOn}) is locally
    asymptotically stable relative to $C$
    (\cref{def:discreteSystem-locallyAsymptoticallyStableOn}). -/)]
lemma GloballyAsymptoticallyStableOn.locallyAsymptoticallyStableOn {C : Set E}
    (h : s.GloballyAsymptoticallyStableOn C x_eq) : s.LocallyAsymptoticallyStableOn C x_eq :=
  ⟨h.1, fun k₀ => ⟨1, one_pos, fun x hx hxC _ => h.2 k₀ x hx hxC⟩⟩

/-- Global asymptotic stability implies local asymptotic stability. -/
@[blueprint "lem:discreteSystem-globallyAsymptoticallyStable-local"
  (title := "Global asymptotic stability implies local, discrete time")
  (latexEnv := "lemma")
  (statement := /-- A globally asymptotically stable equilibrium
    (\cref{def:discreteSystem-globallyAsymptoticallyStable}) is locally asymptotically stable
    (\cref{def:discreteSystem-locallyAsymptoticallyStable}). -/)]
lemma GloballyAsymptoticallyStable.locallyAsymptoticallyStable
    (h : s.GloballyAsymptoticallyStable x_eq) : s.LocallyAsymptoticallyStable x_eq :=
  GloballyAsymptoticallyStableOn.locallyAsymptoticallyStableOn h

/-- A uniform convergence time relative to `C` gives convergence of every trajectory starting in
`C` within the ball. -/
lemma HasUniformConvergenceTimeOn.tendsto {C : Set E} {c : ℝ}
    (h : s.HasUniformConvergenceTimeOn C x_eq c) {k₀ : ℕ} {x : ℕ → E}
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici k₀)) (hxC : x k₀ ∈ C)
    (hx₀ : ‖x k₀ - x_eq‖ < c) : Tendsto x atTop (𝓝 x_eq) := by
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
  intro η hη
  obtain ⟨T, hT⟩ := h η hη
  exact ⟨k₀ + T, fun k hk => by simpa using hT k₀ x hx hxC hx₀ k hk⟩

/-- A uniform convergence time gives convergence of every trajectory starting in the ball. -/
lemma HasUniformConvergenceTime.tendsto {c : ℝ} (h : s.HasUniformConvergenceTime x_eq c)
    {k₀ : ℕ} {x : ℕ → E} (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici k₀))
    (hx₀ : ‖x k₀ - x_eq‖ < c) : Tendsto x atTop (𝓝 x_eq) :=
  HasUniformConvergenceTimeOn.tendsto h hx trivial hx₀

/-- Uniform asymptotic stability relative to `C` implies local asymptotic stability relative to
`C`. -/
@[blueprint "lem:discreteSystem-uniformlyAsymptoticallyStable-localOn"
  (title := "Uniform asymptotic stability implies local relative to a set, discrete time")
  (latexEnv := "lemma")
  (statement := /-- An equilibrium that is uniformly asymptotically stable relative to a set
    $C \subseteq E$ (\cref{def:discreteSystem-uniformlyAsymptoticallyStableOn}) is locally
    asymptotically stable relative to $C$
    (\cref{def:discreteSystem-locallyAsymptoticallyStableOn}). -/)]
lemma UniformlyAsymptoticallyStableOn.locallyAsymptoticallyStableOn {C : Set E}
    (h : s.UniformlyAsymptoticallyStableOn C x_eq) : s.LocallyAsymptoticallyStableOn C x_eq := by
  obtain ⟨h_us, c, hc, h_time⟩ := h
  exact ⟨h_us.stableOn, fun _ => ⟨c, hc, fun _ hx hxC hx₀ => h_time.tendsto hx hxC hx₀⟩⟩

/-- Uniform asymptotic stability implies local asymptotic stability.  Unlike continuous time no
forward completeness is needed. -/
@[blueprint "lem:discreteSystem-uniformlyAsymptoticallyStable-local"
  (title := "Uniform asymptotic stability implies local, discrete time")
  (latexEnv := "lemma")
  (statement := /-- A uniformly asymptotically stable equilibrium
    (\cref{def:discreteSystem-uniformlyAsymptoticallyStable}) is locally asymptotically stable
    (\cref{def:discreteSystem-locallyAsymptoticallyStable}).  Unlike
    \cref{lem:continuousSystem-uniformlyAsymptoticallyStable-local}, no forward completeness is
    needed. -/)]
lemma UniformlyAsymptoticallyStable.locallyAsymptoticallyStable
    (h : s.UniformlyAsymptoticallyStable x_eq) : s.LocallyAsymptoticallyStable x_eq :=
  UniformlyAsymptoticallyStableOn.locallyAsymptoticallyStableOn h

/-- Global uniform asymptotic stability relative to `C` implies uniform asymptotic stability
relative to `C`. -/
lemma GloballyUniformlyAsymptoticallyStableOn.uniformlyAsymptoticallyStableOn {C : Set E}
    (h : s.GloballyUniformlyAsymptoticallyStableOn C x_eq) :
    s.UniformlyAsymptoticallyStableOn C x_eq :=
  ⟨h.1.uniformlyStableOn, 1, one_pos, h.2 1 one_pos⟩

/-- Global uniform asymptotic stability implies uniform asymptotic stability. -/
lemma GloballyUniformlyAsymptoticallyStable.uniformlyAsymptoticallyStable
    (h : s.GloballyUniformlyAsymptoticallyStable x_eq) : s.UniformlyAsymptoticallyStable x_eq :=
  GloballyUniformlyAsymptoticallyStableOn.uniformlyAsymptoticallyStableOn h

/-- Global uniform asymptotic stability relative to `C` implies global asymptotic stability
relative to `C`. -/
@[blueprint "lem:discreteSystem-globallyUniformlyAsymptoticallyStable-globalOn"
  (title := "Global uniform asymptotic stability implies global relative to a set, discrete time")
  (latexEnv := "lemma")
  (statement := /-- An equilibrium that is globally uniformly asymptotically stable relative to a
    set $C \subseteq E$ (\cref{def:discreteSystem-globallyUniformlyAsymptoticallyStableOn}) is
    globally asymptotically stable relative to $C$
    (\cref{def:discreteSystem-globallyAsymptoticallyStableOn}). -/)]
lemma GloballyUniformlyAsymptoticallyStableOn.globallyAsymptoticallyStableOn {C : Set E}
    (h : s.GloballyUniformlyAsymptoticallyStableOn C x_eq) :
    s.GloballyAsymptoticallyStableOn C x_eq :=
  ⟨h.1.uniformlyStableOn.stableOn, fun k₀ x hx hxC =>
    (h.2 (‖x k₀ - x_eq‖ + 1) (by positivity)).tendsto hx hxC (lt_add_one _)⟩

/-- Global uniform asymptotic stability implies global asymptotic stability. -/
@[blueprint "lem:discreteSystem-globallyUniformlyAsymptoticallyStable-global"
  (title := "Global uniform asymptotic stability implies global, discrete time")
  (latexEnv := "lemma")
  (statement := /-- A globally uniformly asymptotically stable equilibrium
    (\cref{def:discreteSystem-globallyUniformlyAsymptoticallyStable}) is globally asymptotically
    stable (\cref{def:discreteSystem-globallyAsymptoticallyStable}). -/)]
lemma GloballyUniformlyAsymptoticallyStable.globallyAsymptoticallyStable
    (h : s.GloballyUniformlyAsymptoticallyStable x_eq) : s.GloballyAsymptoticallyStable x_eq :=
  GloballyUniformlyAsymptoticallyStableOn.globallyAsymptoticallyStableOn h

/-- A geometric estimate with constant `C` bounds every trajectory by `C` times its initial
distance, since `ρ^n ≤ 1`. -/
private lemma geom_bound_le {C ρ r : ℝ} (hC : 0 < C) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hr : 0 ≤ r)
    (n : ℕ) : C * r * ρ ^ n ≤ C * r :=
  mul_le_of_le_one_right (by positivity) (pow_le_one₀ hρ₀ hρ₁.le)

/-- Local exponential stability relative to `C` implies uniform stability relative to `C`: take
`δ = min c (ε / C₀)`. -/
@[blueprint "lem:discreteSystem-locallyExponentiallyStable-uniformlyStableOn"
  (title := "Exponential stability implies uniform stability relative to a set, discrete time")
  (latexEnv := "lemma")
  (statement := /-- An equilibrium that is locally exponentially stable relative to a set
    $C \subseteq E$ (\cref{def:discreteSystem-locallyExponentiallyStableOn}) is uniformly stable
    relative to $C$ (\cref{def:discreteSystem-uniformlyStableOn}). -/)
  (proof := /-- The estimate bounds the distance by $C_0$ times the initial distance, so
    $\delta = \min(c, \varepsilon / C_0)$ works for every $k_0$. -/)]
lemma LocallyExponentiallyStableOn.uniformlyStableOn {C : Set E}
    (h : s.LocallyExponentiallyStableOn C x_eq) : s.UniformlyStableOn C x_eq := by
  obtain ⟨c, hc, C₀, hC₀, ρ, hρ₀, hρ₁, h_est⟩ := h
  intro ε hε
  refine ⟨min c (ε / C₀), lt_min hc (div_pos hε hC₀), fun k₀ x hx hxC hx₀ k hk => ?_⟩
  have hx₀_ε : C₀ * ‖x k₀ - x_eq‖ < ε := by
    have := hx₀.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀' hC₀] at this
  calc ‖x k - x_eq‖ ≤ C₀ * ‖x k₀ - x_eq‖ * ρ ^ (k - k₀) :=
        h_est k₀ x hx hxC (hx₀.trans_le (min_le_left _ _)) k hk
    _ ≤ C₀ * ‖x k₀ - x_eq‖ := geom_bound_le hC₀ hρ₀ hρ₁ (norm_nonneg _) _
    _ < ε := hx₀_ε

/-- Local exponential stability implies uniform stability: take `δ = min c (ε / C)`. -/
@[blueprint "lem:discreteSystem-locallyExponentiallyStable-uniformlyStable"
  (title := "Exponential stability implies uniform stability, discrete time")
  (latexEnv := "lemma")
  (statement := /-- A locally exponentially stable equilibrium
    (\cref{def:discreteSystem-locallyExponentiallyStable}) is uniformly stable
    (\cref{def:discreteSystem-uniformlyStable}). -/)
  (proof := /-- The case $C = E$ of
    \cref{lem:discreteSystem-locallyExponentiallyStable-uniformlyStableOn}. -/)]
lemma LocallyExponentiallyStable.uniformlyStable (h : s.LocallyExponentiallyStable x_eq) :
    s.UniformlyStable x_eq :=
  LocallyExponentiallyStableOn.uniformlyStableOn h

/-- A geometric estimate from the points of `C` in the ball of radius `c` gives a uniform
convergence time relative to `C` from that ball: after `T` steps the distance is below
`C₀ c ρ^T`, which is below any `η > 0` for `T` large. -/
private lemma hasUniformConvergenceTimeOn_of_geom_estimate {C : Set E} {c C₀ ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (h_est : ∀ k₀ : ℕ, ∀ x : ℕ → E,
      s.IsTrajectoryOn (fun _ => ()) x (Ici k₀) → x k₀ ∈ C → ‖x k₀ - x_eq‖ < c →
        ∀ k ≥ k₀, ‖x k - x_eq‖ ≤ C₀ * ‖x k₀ - x_eq‖ * ρ ^ (k - k₀)) (hC₀ : 0 < C₀) :
    s.HasUniformConvergenceTimeOn C x_eq c := by
  intro η hη
  have h_decay : Tendsto (fun T : ℕ => C₀ * c * ρ ^ T) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁).const_mul (C₀ * c)
  obtain ⟨T, hT⟩ := (h_decay.eventually (gt_mem_nhds hη)).exists
  refine ⟨T, fun k₀ x hx hxC hx₀ k hk => ?_⟩
  calc ‖x k - x_eq‖ ≤ C₀ * ‖x k₀ - x_eq‖ * ρ ^ (k - k₀) := h_est k₀ x hx hxC hx₀ k (by omega)
    _ ≤ C₀ * c * ρ ^ T :=
        mul_le_mul (mul_le_mul_of_nonneg_left hx₀.le hC₀.le)
          (pow_le_pow_of_le_one hρ₀ hρ₁.le (by omega)) (by positivity)
          (mul_nonneg hC₀.le ((norm_nonneg _).trans hx₀.le))
    _ < η := hT

/-- A geometric estimate from the ball of radius `c` gives a uniform convergence time from that
ball: after `T` steps the distance is below `C c ρ^T`, which is below any `η > 0` for `T` large. -/
private lemma hasUniformConvergenceTime_of_geom_estimate {c C ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (h_est : ∀ k₀ : ℕ, ∀ x : ℕ → E,
      s.IsTrajectoryOn (fun _ => ()) x (Ici k₀) → ‖x k₀ - x_eq‖ < c →
        ∀ k ≥ k₀, ‖x k - x_eq‖ ≤ C * ‖x k₀ - x_eq‖ * ρ ^ (k - k₀)) (hC : 0 < C) :
    s.HasUniformConvergenceTime x_eq c :=
  hasUniformConvergenceTimeOn_of_geom_estimate hρ₀ hρ₁ (fun k₀ x hx _ => h_est k₀ x hx) hC

/-- Local exponential stability relative to `C` implies uniform asymptotic stability relative to
`C`. -/
@[blueprint "lem:discreteSystem-locallyExponentiallyStable-uniformlyAsymptoticallyStableOn"
  (title := "Exponential implies uniform asymptotic stability relative to a set, discrete time")
  (latexEnv := "lemma")
  (statement := /-- An equilibrium that is locally exponentially stable relative to a set
    $C \subseteq E$ (\cref{def:discreteSystem-locallyExponentiallyStableOn}) is uniformly
    asymptotically stable relative to $C$
    (\cref{def:discreteSystem-uniformlyAsymptoticallyStableOn}). -/)
  (proof := /-- Uniform stability relative to $C$ is
    \cref{lem:discreteSystem-locallyExponentiallyStable-uniformlyStableOn}.  From the ball of
    radius $c$ the distance after $T$ steps is below $C_0 c \rho^{T}$, which is below any
    $\eta > 0$ for $T$ large, independently of $k_0$. -/)]
lemma LocallyExponentiallyStableOn.uniformlyAsymptoticallyStableOn {C : Set E}
    (h : s.LocallyExponentiallyStableOn C x_eq) : s.UniformlyAsymptoticallyStableOn C x_eq := by
  refine ⟨h.uniformlyStableOn, ?_⟩
  obtain ⟨c, hc, C₀, hC₀, ρ, hρ₀, hρ₁, h_est⟩ := h
  exact ⟨c, hc, hasUniformConvergenceTimeOn_of_geom_estimate hρ₀ hρ₁ h_est hC₀⟩

/-- Local exponential stability implies uniform asymptotic stability. -/
@[blueprint "lem:discreteSystem-locallyExponentiallyStable-uniformlyAsymptoticallyStable"
  (title := "Exponential stability implies uniform asymptotic stability, discrete time")
  (latexEnv := "lemma")
  (statement := /-- A locally exponentially stable equilibrium
    (\cref{def:discreteSystem-locallyExponentiallyStable}) is uniformly asymptotically stable
    (\cref{def:discreteSystem-uniformlyAsymptoticallyStable}). -/)
  (proof := /-- The case $C = E$ of
    \cref{lem:discreteSystem-locallyExponentiallyStable-uniformlyAsymptoticallyStableOn}. -/)]
lemma LocallyExponentiallyStable.uniformlyAsymptoticallyStable
    (h : s.LocallyExponentiallyStable x_eq) : s.UniformlyAsymptoticallyStable x_eq :=
  LocallyExponentiallyStableOn.uniformlyAsymptoticallyStableOn h

/-- Local exponential stability relative to `C` implies local asymptotic stability relative to
`C`. -/
lemma LocallyExponentiallyStableOn.locallyAsymptoticallyStableOn {C : Set E}
    (h : s.LocallyExponentiallyStableOn C x_eq) : s.LocallyAsymptoticallyStableOn C x_eq :=
  h.uniformlyAsymptoticallyStableOn.locallyAsymptoticallyStableOn

/-- Local exponential stability implies local asymptotic stability. -/
lemma LocallyExponentiallyStable.locallyAsymptoticallyStable
    (h : s.LocallyExponentiallyStable x_eq) : s.LocallyAsymptoticallyStable x_eq :=
  LocallyExponentiallyStableOn.locallyAsymptoticallyStableOn h

/-- Global exponential stability relative to `C` implies local exponential stability relative to
`C`, with any radius. -/
@[blueprint "lem:discreteSystem-globallyExponentiallyStable-localOn"
  (title := "Global exponential stability implies local relative to a set, discrete time")
  (latexEnv := "lemma")
  (statement := /-- An equilibrium that is globally exponentially stable relative to a set
    $C \subseteq E$ (\cref{def:discreteSystem-globallyExponentiallyStableOn}) is locally
    exponentially stable relative to $C$
    (\cref{def:discreteSystem-locallyExponentiallyStableOn}). -/)]
lemma GloballyExponentiallyStableOn.locallyExponentiallyStableOn {C : Set E}
    (h : s.GloballyExponentiallyStableOn C x_eq) : s.LocallyExponentiallyStableOn C x_eq := by
  obtain ⟨C₀, hC₀, ρ, hρ₀, hρ₁, h_est⟩ := h
  exact ⟨1, one_pos, C₀, hC₀, ρ, hρ₀, hρ₁, fun k₀ x hx hxC _ => h_est k₀ x hx hxC⟩

/-- Global exponential stability implies local exponential stability, with any radius. -/
@[blueprint "lem:discreteSystem-globallyExponentiallyStable-local"
  (title := "Global exponential stability implies local, discrete time")
  (latexEnv := "lemma")
  (statement := /-- A globally exponentially stable equilibrium
    (\cref{def:discreteSystem-globallyExponentiallyStable}) is locally exponentially stable
    (\cref{def:discreteSystem-locallyExponentiallyStable}). -/)]
lemma GloballyExponentiallyStable.locallyExponentiallyStable
    (h : s.GloballyExponentiallyStable x_eq) : s.LocallyExponentiallyStable x_eq :=
  GloballyExponentiallyStableOn.locallyExponentiallyStableOn h

/-- Global exponential stability relative to `C` implies global uniform asymptotic stability
relative to `C`. -/
@[blueprint
  "lem:discreteSystem-globallyExponentiallyStable-globallyUniformlyAsymptoticallyStableOn"
  (title := "Global exponential stability implies global uniform relative to a set, discrete time")
  (latexEnv := "lemma")
  (statement := /-- An equilibrium that is globally exponentially stable relative to a set
    $C \subseteq E$ (\cref{def:discreteSystem-globallyExponentiallyStableOn}) is globally
    uniformly asymptotically stable relative to $C$
    (\cref{def:discreteSystem-globallyUniformlyAsymptoticallyStableOn}). -/)
  (proof := /-- $\delta(\varepsilon) = \varepsilon / C_0$ witnesses global uniform stability
    relative to $C$, and from every ball the estimate gives a uniform convergence time as in
    \cref{lem:discreteSystem-locallyExponentiallyStable-uniformlyAsymptoticallyStableOn}. -/)]
lemma GloballyExponentiallyStableOn.globallyUniformlyAsymptoticallyStableOn {C : Set E}
    (h : s.GloballyExponentiallyStableOn C x_eq) :
    s.GloballyUniformlyAsymptoticallyStableOn C x_eq := by
  obtain ⟨C₀, hC₀, ρ, hρ₀, hρ₁, h_est⟩ := h
  refine ⟨⟨fun ε => ε / C₀, fun ε hε => div_pos hε hC₀, tendsto_id.atTop_div_const hC₀,
    fun ε hε k₀ x hx hxC hx₀ k hk => ?_⟩, fun c _ => ?_⟩
  · have hx₀_ε : C₀ * ‖x k₀ - x_eq‖ < ε := by rwa [lt_div_iff₀' hC₀] at hx₀
    calc ‖x k - x_eq‖ ≤ C₀ * ‖x k₀ - x_eq‖ * ρ ^ (k - k₀) := h_est k₀ x hx hxC k hk
      _ ≤ C₀ * ‖x k₀ - x_eq‖ := geom_bound_le hC₀ hρ₀ hρ₁ (norm_nonneg _) _
      _ < ε := hx₀_ε
  · exact hasUniformConvergenceTimeOn_of_geom_estimate hρ₀ hρ₁
      (fun k₀ x hx hxC _ => h_est k₀ x hx hxC) hC₀

/-- Global exponential stability implies global uniform asymptotic stability. -/
@[blueprint "lem:discreteSystem-globallyExponentiallyStable-globallyUniformlyAsymptoticallyStable"
  (title := "Global exponential stability implies global uniform, discrete time")
  (latexEnv := "lemma")
  (statement := /-- A globally exponentially stable equilibrium
    (\cref{def:discreteSystem-globallyExponentiallyStable}) is globally uniformly asymptotically
    stable (\cref{def:discreteSystem-globallyUniformlyAsymptoticallyStable}). -/)
  (proof := /-- The case $C = E$ of
    \cref{lem:discreteSystem-globallyExponentiallyStable-globallyUniformlyAsymptoticallyStableOn}.
    -/)]
lemma GloballyExponentiallyStable.globallyUniformlyAsymptoticallyStable
    (h : s.GloballyExponentiallyStable x_eq) : s.GloballyUniformlyAsymptoticallyStable x_eq :=
  GloballyExponentiallyStableOn.globallyUniformlyAsymptoticallyStableOn h

end DiscreteSystem
