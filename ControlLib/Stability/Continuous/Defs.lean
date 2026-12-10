/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Systems.Continuous
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Architect

/-!
# `Stability.Continuous.Defs` — stability of continuous-time systems

Stability notions for an equilibrium `x_eq` of an autonomous (input-free) continuous-time system
`ẋ = f(t, x)`, as a `ContinuousSystem E Unit Y`.  A system with input is unforced first, by
`ContinuousSystem.zeroInput`; input–output notions such as input-to-state stability are separate
and not defined here.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), the definitions of stability, exponential
stability and boundedness for time-varying systems.

## One definition per notion

Each notion is defined once, for time-varying systems, with the initial time `t₀ ≥ 0` explicit.
A time-invariant system is a special case, not a separate definition; that its notions may be
read with `t₀ = 0` is a theorem about time-invariant systems.

* **Non-uniform** (constants may depend on `t₀`): `Stable`, `LocallyAsymptoticallyStable`,
  `GloballyAsymptoticallyStable`, and `Unstable`.
* **Uniform** (constants independent of `t₀`): `UniformlyStable`,
  `UniformlyAsymptoticallyStable`, `GloballyUniformlyStable`,
  `GloballyUniformlyAsymptoticallyStable`.
* **Exponential**, uniform as in Khalil's definition: `LocallyExponentiallyStable`,
  `GloballyExponentiallyStable`; `GloballyExponentiallyStableWithRate` fixes the rate, and
  `GloballyExponentiallyStable` is the existence of a positive one.

For time-invariant systems uniform and non-uniform notions coincide; for time-varying ones they
differ (`ẋ = -x / (1 + t)` is globally asymptotically but not uniformly asymptotically stable).

Each notion `X` has a version `XOn` relative to a set `C` of allowed initial states: it adds the
hypothesis `x t₀ ∈ C` wherever trajectories are quantified, and asks forward completeness only
from the states of `C`.  `X` is the abbreviation `XOn univ`, and each implication between the
notions is also stated for the `…On` versions, with the same `C`.

## Which trajectories are quantified over

Trajectories are Carathéodory solutions (`ContinuousSystem.IsTrajectoryOn`): the state equation
holds in integral form, the state space `E` is a Banach space, and no differentiability of `x` is
assumed.  This covers Khalil's solutions, where `f` is piecewise continuous in `t`.

* **Bounds** — stability, uniform convergence times, exponential estimates — quantify over
  trajectories on *segments* `[t₀, t₁]`.  A solution that escapes in finite time is then not
  silently excluded: its segments still have to satisfy the bound, so finite escape near the
  equilibrium counts against stability.
* **Limits** — the attractivity part of `LocallyAsymptoticallyStable` and
  `GloballyAsymptoticallyStable` — quantify over trajectories on *rays* `[t₀, ∞)`, since a limit
  needs the whole forward time axis.  Those notions also require forward completeness
  (`ContinuousSystem.IsForwardCompleteOn`) from the same initial states: otherwise a solution
  that escapes in finite time has no ray to converge on and would be silently left out.
* **Ultimate bounds** — `UniformlyUltimatelyBounded` and `GloballyUniformlyUltimatelyBounded` —
  quantify over rays and require forward completeness too.  They constrain only times after
  `t₀ + T`, so on segments a solution escaping before then would pass untested.  Khalil leaves
  this completeness implicit.

Uniqueness of solutions is never required: every notion quantifies over *every* solution, which
is the stronger reading when solutions are not unique.  Theorems that need uniqueness assume
`ContinuousSystem.HasUniqueSolutions`.

## Conventions

* Inequalities are strict, as in Khalil, except in the boundedness notions, which follow
  Khalil's non-strict definition.
* The equilibrium is a general `x_eq`; Khalil places it at the origin.  The boundedness notions
  are about a general point `x_c`, which need not be an equilibrium.
* The output space `Y` plays no role.
-/

@[expose] public section

open Set Filter Topology

namespace ContinuousSystem

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-! ## Stability and instability -/

/-- The equilibrium `x_eq` is **stable relative to** a set `C` of initial states: for every
`ε > 0` and initial time `t₀ ≥ 0` there is `δ > 0` such that every trajectory starting in `C`
within `δ` of `x_eq` at `t₀` stays within `ε` of it.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), stability definitions (*stable*). -/
@[blueprint "def:continuousSystem-stableOn"
  (title := "Stability relative to a set")
  (statement := /-- Let $C \subseteq E$ be a set of initial states.  The equilibrium
    $x_{\mathrm{eq}}$ of an autonomous continuous-time system $\dot x = f(t, x)$ is \emph{stable
    relative to $C$} when for every $\varepsilon > 0$ and $t_0 \ge 0$ there is
    $\delta = \delta(\varepsilon, t_0) > 0$ such that every trajectory on a segment $[t_0, t_1]$
    with $x(t_0) \in C$ and $\|x(t_0) - x_{\mathrm{eq}}\| < \delta$ satisfies
    $\|x(t) - x_{\mathrm{eq}}\| < \varepsilon$ for all $t \in [t_0, t_1]$.

    Here and in all stability notions, trajectories are Carath\'eodory solutions
    (\cref{def:continuousSystem-isTrajectoryOn}) in a Banach space $E$; they include Khalil's
    solutions, where $f$ is piecewise continuous in $t$.

    Quantifying over segments rather than over solutions on $[t_0, \infty)$ means a solution that
    escapes in finite time counts against stability instead of being silently excluded.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), stability definitions
    (\emph{stable}). -/)]
def StableOn (s : ContinuousSystem E Unit Y) (C : Set E) (x_eq : E) : Prop :=
  ∀ ε > 0, ∀ t₀ : ℝ, 0 ≤ t₀ → ∃ δ > 0, ∀ (t₁ : ℝ) (x : ℝ → E),
    s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ t₁) → x t₀ ∈ C → ‖x t₀ - x_eq‖ < δ →
      ∀ t ∈ Icc t₀ t₁, ‖x t - x_eq‖ < ε

/-- The equilibrium `x_eq` is **stable**: stable relative to all of `E`. -/
@[blueprint "def:continuousSystem-stable"
  (title := "Stability")
  (statement := /-- The equilibrium $x_{\mathrm{eq}}$ is \emph{stable} when it is stable
    relative to all of $E$ (\cref{def:continuousSystem-stableOn}). -/)]
abbrev Stable (s : ContinuousSystem E Unit Y) (x_eq : E) : Prop :=
  s.StableOn univ x_eq

/-- The equilibrium `x_eq` is **unstable relative to** `C` when it is not stable relative to `C`.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), stability definitions (*unstable*). -/
@[blueprint "def:continuousSystem-unstableOn"
  (title := "Instability relative to a set")
  (statement := /-- The equilibrium is \emph{unstable relative to} a set $C \subseteq E$ of
    initial states when it is not stable relative to $C$ (\cref{def:continuousSystem-stableOn}).

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), stability definitions. -/)]
def UnstableOn (s : ContinuousSystem E Unit Y) (C : Set E) (x_eq : E) : Prop :=
  ¬ s.StableOn C x_eq

/-- Instability relative to `C` is the negation of stability relative to `C`. -/
lemma unstableOn_iff_not_stableOn {s : ContinuousSystem E Unit Y} {C : Set E} {x_eq : E} :
    s.UnstableOn C x_eq ↔ ¬ s.StableOn C x_eq :=
  Iff.rfl

/-- The equilibrium `x_eq` is **unstable**: unstable relative to all of `E`, that is, not
stable. -/
@[blueprint "def:continuousSystem-unstable"
  (title := "Instability")
  (statement := /-- The equilibrium is \emph{unstable} when it is unstable relative to all of
    $E$ (\cref{def:continuousSystem-unstableOn}). -/)]
abbrev Unstable (s : ContinuousSystem E Unit Y) (x_eq : E) : Prop :=
  s.UnstableOn univ x_eq

/-- Instability is the negation of stability. -/
lemma unstable_iff_not_stable {s : ContinuousSystem E Unit Y} {x_eq : E} :
    s.Unstable x_eq ↔ ¬ s.Stable x_eq :=
  Iff.rfl

/-- The equilibrium `x_eq` is **uniformly stable relative to** `C`: `δ` in `StableOn` can be
chosen independently of the initial time, for initial states in `C`.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), stability definitions (*uniformly stable*). -/
@[blueprint "def:continuousSystem-uniformlyStableOn"
  (title := "Uniform stability relative to a set")
  (statement := /-- The equilibrium is \emph{uniformly stable relative to} a set $C \subseteq E$
    of initial states when $\delta$ in \cref{def:continuousSystem-stableOn} can be chosen
    independently of $t_0$: $\delta = \delta(\varepsilon)$, for every trajectory with
    $x(t_0) \in C$.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), stability definitions
    (\emph{uniformly stable}). -/)]
def UniformlyStableOn (s : ContinuousSystem E Unit Y) (C : Set E) (x_eq : E) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ (t₁ : ℝ) (x : ℝ → E),
    s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ t₁) → x t₀ ∈ C → ‖x t₀ - x_eq‖ < δ →
      ∀ t ∈ Icc t₀ t₁, ‖x t - x_eq‖ < ε

/-- The equilibrium `x_eq` is **uniformly stable**: uniformly stable relative to all of `E`. -/
@[blueprint "def:continuousSystem-uniformlyStable"
  (title := "Uniform stability")
  (statement := /-- The equilibrium is \emph{uniformly stable} when it is uniformly stable
    relative to all of $E$ (\cref{def:continuousSystem-uniformlyStableOn}). -/)]
abbrev UniformlyStable (s : ContinuousSystem E Unit Y) (x_eq : E) : Prop :=
  s.UniformlyStableOn univ x_eq

/-- The equilibrium `x_eq` is **globally uniformly stable relative to** `C`: uniformly stable
relative to `C`, with a choice of `δ(ε)` that grows without bound, for initial states in `C`.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), stability definitions (*globally uniformly
asymptotically stable*, its stability half). -/
@[blueprint "def:continuousSystem-globallyUniformlyStableOn"
  (title := "Global uniform stability relative to a set")
  (statement := /-- The equilibrium is \emph{globally uniformly stable relative to} a set
    $C \subseteq E$ of initial states when it is uniformly stable relative to $C$
    (\cref{def:continuousSystem-uniformlyStableOn}) with a choice of $\delta(\varepsilon)$
    satisfying $\delta(\varepsilon) \to \infty$ as $\varepsilon \to \infty$.  In particular every
    trajectory starting in $C$ is bounded, so none escapes in finite time.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), stability definitions. -/)]
def GloballyUniformlyStableOn (s : ContinuousSystem E Unit Y) (C : Set E) (x_eq : E) : Prop :=
  ∃ δ : ℝ → ℝ, (∀ ε > 0, 0 < δ ε) ∧ Tendsto δ atTop atTop ∧
    ∀ ε > 0, ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ (t₁ : ℝ) (x : ℝ → E),
      s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ t₁) → x t₀ ∈ C → ‖x t₀ - x_eq‖ < δ ε →
        ∀ t ∈ Icc t₀ t₁, ‖x t - x_eq‖ < ε

/-- The equilibrium `x_eq` is **globally uniformly stable**: globally uniformly stable relative
to all of `E`. -/
@[blueprint "def:continuousSystem-globallyUniformlyStable"
  (title := "Global uniform stability")
  (statement := /-- The equilibrium is \emph{globally uniformly stable} when it is globally
    uniformly stable relative to all of $E$
    (\cref{def:continuousSystem-globallyUniformlyStableOn}). -/)]
abbrev GloballyUniformlyStable (s : ContinuousSystem E Unit Y) (x_eq : E) : Prop :=
  s.GloballyUniformlyStableOn univ x_eq

/-! ## Asymptotic stability -/

/-- The equilibrium `x_eq` is **locally asymptotically stable relative to** `C`: stable relative
to `C`, and for every initial time `t₀ ≥ 0` there is `c > 0` such that solutions starting in `C`
within `c` of `x_eq` exist for all forward time and converge to it.  At `C = univ` this is
Khalil's *asymptotically stable*.

Forward completeness is part of the definition: without it, a solution that escapes in finite
time has no ray to converge on and would not be tested.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), stability definitions (*asymptotically
stable*). -/
@[blueprint "def:continuousSystem-locallyAsymptoticallyStableOn"
  (title := "Local asymptotic stability relative to a set")
  (statement := /-- The equilibrium is \emph{locally asymptotically stable relative to} a set
    $C \subseteq E$ of initial states when it is stable relative to $C$
    (\cref{def:continuousSystem-stableOn}) and for every $t_0 \ge 0$ there is $c = c(t_0) > 0$
    such that the system is forward complete from the points of $C$ in the ball of radius $c$
    about $x_{\mathrm{eq}}$ at $t_0$ (\cref{def:continuousSystem-isForwardCompleteOn}) and every
    trajectory on $[t_0, \infty)$ starting there satisfies $x(t) \to x_{\mathrm{eq}}$.  Forward
    completeness keeps solutions that escape in finite time from being silently excluded.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), stability definitions
    (\emph{asymptotically stable}). -/)]
def LocallyAsymptoticallyStableOn (s : ContinuousSystem E Unit Y) (C : Set E) (x_eq : E) :
    Prop :=
  s.StableOn C x_eq ∧ ∀ t₀ : ℝ, 0 ≤ t₀ → ∃ c > 0,
    s.IsForwardCompleteOn (fun _ => ()) t₀ (Metric.ball x_eq c ∩ C) ∧
    ∀ x : ℝ → E, s.IsTrajectoryOn (fun _ => ()) x (Ici t₀) → x t₀ ∈ C → ‖x t₀ - x_eq‖ < c →
      Tendsto x atTop (𝓝 x_eq)

/-- The equilibrium `x_eq` is **locally asymptotically stable**: locally asymptotically stable
relative to all of `E`.  This is Khalil's *asymptotically stable*. -/
@[blueprint "def:continuousSystem-locallyAsymptoticallyStable"
  (title := "Local asymptotic stability")
  (statement := /-- The equilibrium is \emph{locally asymptotically stable} when it is locally
    asymptotically stable relative to all of $E$
    (\cref{def:continuousSystem-locallyAsymptoticallyStableOn}). -/)]
abbrev LocallyAsymptoticallyStable (s : ContinuousSystem E Unit Y) (x_eq : E) : Prop :=
  s.LocallyAsymptoticallyStableOn univ x_eq

/-- The equilibrium `x_eq` is **globally asymptotically stable relative to** `C`: stable
relative to `C`, and every solution starting in `C` exists for all forward time and converges
to it.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), the section on autonomous systems
(*globally asymptotically stable*), in the time-varying setting of the stability definitions. -/
@[blueprint "def:continuousSystem-globallyAsymptoticallyStableOn"
  (title := "Global asymptotic stability relative to a set")
  (statement := /-- The equilibrium is \emph{globally asymptotically stable relative to} a set
    $C \subseteq E$ of initial states when it is stable relative to $C$
    (\cref{def:continuousSystem-stableOn}), the system is forward complete from every state of
    $C$ at every $t_0 \ge 0$ (\cref{def:continuousSystem-isForwardCompleteOn}), and every
    trajectory on $[t_0, \infty)$ with $x(t_0) \in C$ satisfies $x(t) \to x_{\mathrm{eq}}$.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), the section on autonomous
    systems. -/)]
def GloballyAsymptoticallyStableOn (s : ContinuousSystem E Unit Y) (C : Set E) (x_eq : E) :
    Prop :=
  s.StableOn C x_eq ∧ ∀ t₀ : ℝ, 0 ≤ t₀ → s.IsForwardCompleteOn (fun _ => ()) t₀ C ∧
    ∀ x : ℝ → E, s.IsTrajectoryOn (fun _ => ()) x (Ici t₀) → x t₀ ∈ C →
      Tendsto x atTop (𝓝 x_eq)

/-- The equilibrium `x_eq` is **globally asymptotically stable**: globally asymptotically stable
relative to all of `E`. -/
@[blueprint "def:continuousSystem-globallyAsymptoticallyStable"
  (title := "Global asymptotic stability")
  (statement := /-- The equilibrium is \emph{globally asymptotically stable} when it is globally
    asymptotically stable relative to all of $E$
    (\cref{def:continuousSystem-globallyAsymptoticallyStableOn}). -/)]
abbrev GloballyAsymptoticallyStable (s : ContinuousSystem E Unit Y) (x_eq : E) : Prop :=
  s.GloballyAsymptoticallyStableOn univ x_eq

/-- The **region of attraction** of `x_eq` relative to `C`: the initial states `x₀ ∈ C` from
which, at every initial time `t₀ ≥ 0`, the system is forward complete and every trajectory on
`[t₀, ∞)` converges to `x_eq`.  It is defined for any `x_eq`; it is of interest when `x_eq` is
locally asymptotically stable. -/
@[blueprint "def:continuousSystem-regionOfAttraction"
  (title := "Region of attraction")
  (statement := /-- The \emph{region of attraction} of $x_{\mathrm{eq}}$ relative to a set
    $C \subseteq E$ is the set of $x_0 \in C$ such that for every $t_0 \ge 0$ the system is
    forward complete from $x_0$ at $t_0$ (\cref{def:continuousSystem-isForwardCompleteOn}) and
    every trajectory on $[t_0, \infty)$ (\cref{def:continuousSystem-isTrajectoryOn}) with
    $x(t_0) = x_0$ satisfies $x(t) \to x_{\mathrm{eq}}$. -/)]
def regionOfAttraction (s : ContinuousSystem E Unit Y) (C : Set E) (x_eq : E) : Set E :=
  {x₀ ∈ C |
    ∀ t₀ : ℝ, 0 ≤ t₀ →
      s.IsForwardCompleteOn (fun _ => ()) t₀ {x₀} ∧
      ∀ x : ℝ → E, s.IsTrajectoryOn (fun _ => ()) x (Ici t₀) → x t₀ = x₀ →
        Tendsto x atTop (𝓝 x_eq)}

/-- Trajectories starting in `C` within `c` of `x_eq` are within any `η > 0` of it after a time
`T(η)` that depends neither on the initial time nor on the trajectory.  The convergence half of
the uniform asymptotic notions relative to `C`. -/
@[blueprint "def:continuousSystem-hasUniformConvergenceTimeOn"
  (title := "Uniform convergence time relative to a set")
  (statement := /-- Trajectories starting in a set $C \subseteq E$ within $c$ of
    $x_{\mathrm{eq}}$ have a \emph{uniform convergence time}: for every $\eta > 0$ there is
    $T = T(\eta) > 0$ such that every trajectory on a segment $[t_0, t_1]$, $t_0 \ge 0$, with
    $x(t_0) \in C$ and $\|x(t_0) - x_{\mathrm{eq}}\| < c$ satisfies
    $\|x(t) - x_{\mathrm{eq}}\| < \eta$ for $t \in [t_0 + T, t_1]$. -/)]
def HasUniformConvergenceTimeOn (s : ContinuousSystem E Unit Y) (C : Set E) (x_eq : E) (c : ℝ) :
    Prop :=
  ∀ η > 0, ∃ T > 0, ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ (t₁ : ℝ) (x : ℝ → E),
    s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ t₁) → x t₀ ∈ C → ‖x t₀ - x_eq‖ < c →
      ∀ t ∈ Icc (t₀ + T) t₁, ‖x t - x_eq‖ < η

/-- Trajectories starting within `c` of `x_eq` have a **uniform convergence time**: relative to
all of `E`. -/
@[blueprint "def:continuousSystem-hasUniformConvergenceTime"
  (title := "Uniform convergence time")
  (statement := /-- Trajectories starting within $c$ of $x_{\mathrm{eq}}$ have a \emph{uniform
    convergence time} when they have one relative to all of $E$
    (\cref{def:continuousSystem-hasUniformConvergenceTimeOn}). -/)]
abbrev HasUniformConvergenceTime (s : ContinuousSystem E Unit Y) (x_eq : E) (c : ℝ) : Prop :=
  s.HasUniformConvergenceTimeOn univ x_eq c

/-- The equilibrium `x_eq` is **uniformly asymptotically stable relative to** `C`: uniformly
stable relative to `C`, with a uniform convergence time from some ball around it, for initial
states in `C`.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), stability definitions (*uniformly asymptotically
stable*). -/
@[blueprint "def:continuousSystem-uniformlyAsymptoticallyStableOn"
  (title := "Uniform asymptotic stability relative to a set")
  (statement := /-- The equilibrium is \emph{uniformly asymptotically stable relative to} a set
    $C \subseteq E$ of initial states when it is uniformly stable relative to $C$
    (\cref{def:continuousSystem-uniformlyStableOn}) and there is $c > 0$ from which convergence
    of trajectories starting in $C$ has a uniform convergence time
    (\cref{def:continuousSystem-hasUniformConvergenceTimeOn}).

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), stability definitions
    (\emph{uniformly asymptotically stable}). -/)]
def UniformlyAsymptoticallyStableOn (s : ContinuousSystem E Unit Y) (C : Set E) (x_eq : E) :
    Prop :=
  s.UniformlyStableOn C x_eq ∧ ∃ c > 0, s.HasUniformConvergenceTimeOn C x_eq c

/-- The equilibrium `x_eq` is **uniformly asymptotically stable**: uniformly asymptotically
stable relative to all of `E`. -/
@[blueprint "def:continuousSystem-uniformlyAsymptoticallyStable"
  (title := "Uniform asymptotic stability")
  (statement := /-- The equilibrium is \emph{uniformly asymptotically stable} when it is
    uniformly asymptotically stable relative to all of $E$
    (\cref{def:continuousSystem-uniformlyAsymptoticallyStableOn}). -/)]
abbrev UniformlyAsymptoticallyStable (s : ContinuousSystem E Unit Y) (x_eq : E) : Prop :=
  s.UniformlyAsymptoticallyStableOn univ x_eq

/-- The equilibrium `x_eq` is **globally uniformly asymptotically stable relative to** `C`:
globally uniformly stable relative to `C`, with a uniform convergence time from every ball
around it, for initial states in `C`.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), stability definitions (*globally uniformly
asymptotically stable*). -/
@[blueprint "def:continuousSystem-globallyUniformlyAsymptoticallyStableOn"
  (title := "Global uniform asymptotic stability relative to a set")
  (statement := /-- The equilibrium is \emph{globally uniformly asymptotically stable relative
    to} a set $C \subseteq E$ of initial states when it is globally uniformly stable relative to
    $C$ (\cref{def:continuousSystem-globallyUniformlyStableOn}) and for every $c > 0$ the
    trajectories starting in $C$ within $c$ of $x_{\mathrm{eq}}$ have a uniform convergence time
    (\cref{def:continuousSystem-hasUniformConvergenceTimeOn}).

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), stability definitions. -/)]
def GloballyUniformlyAsymptoticallyStableOn (s : ContinuousSystem E Unit Y) (C : Set E)
    (x_eq : E) : Prop :=
  s.GloballyUniformlyStableOn C x_eq ∧ ∀ c > 0, s.HasUniformConvergenceTimeOn C x_eq c

/-- The equilibrium `x_eq` is **globally uniformly asymptotically stable**: globally uniformly
asymptotically stable relative to all of `E`. -/
@[blueprint "def:continuousSystem-globallyUniformlyAsymptoticallyStable"
  (title := "Global uniform asymptotic stability")
  (statement := /-- The equilibrium is \emph{globally uniformly asymptotically stable} when it is
    globally uniformly asymptotically stable relative to all of $E$
    (\cref{def:continuousSystem-globallyUniformlyAsymptoticallyStableOn}). -/)]
abbrev GloballyUniformlyAsymptoticallyStable (s : ContinuousSystem E Unit Y) (x_eq : E) : Prop :=
  s.GloballyUniformlyAsymptoticallyStableOn univ x_eq

/-! ## Exponential stability -/

/-- The equilibrium `x_eq` is **locally exponentially stable relative to** `C`: there are
`c, k, γ > 0` such that every trajectory starting in `C` within `c` of `x_eq` satisfies
`‖x(t) - x_eq‖ ≤ k ‖x(t₀) - x_eq‖ e^{-γ (t - t₀)}`.  The constants do not depend on `t₀`.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), definition of exponential stability. -/
@[blueprint "def:continuousSystem-locallyExponentiallyStableOn"
  (title := "Local exponential stability relative to a set")
  (statement := /-- The equilibrium is \emph{locally exponentially stable relative to} a set
    $C \subseteq E$ of initial states when there are $c, k, \gamma > 0$ such that every
    trajectory on a segment $[t_0, t_1]$, $t_0 \ge 0$, with $x(t_0) \in C$ and
    $\|x(t_0) - x_{\mathrm{eq}}\| < c$ satisfies
    \[
      \|x(t) - x_{\mathrm{eq}}\| \le k\,\|x(t_0) - x_{\mathrm{eq}}\|\,e^{-\gamma (t - t_0)}
      \qquad \forall\, t \in [t_0, t_1].
    \]
    The constants do not depend on $t_0$: exponential stability is uniform, as in the
    reference.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), definition of exponential stability. -/)]
def LocallyExponentiallyStableOn (s : ContinuousSystem E Unit Y) (C : Set E) (x_eq : E) : Prop :=
  ∃ c > 0, ∃ k > 0, ∃ γ > 0, ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ (t₁ : ℝ) (x : ℝ → E),
    s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ t₁) → x t₀ ∈ C → ‖x t₀ - x_eq‖ < c →
      ∀ t ∈ Icc t₀ t₁, ‖x t - x_eq‖ ≤ k * ‖x t₀ - x_eq‖ * Real.exp (-γ * (t - t₀))

/-- The equilibrium `x_eq` is **locally exponentially stable**: locally exponentially stable
relative to all of `E`. -/
@[blueprint "def:continuousSystem-locallyExponentiallyStable"
  (title := "Local exponential stability")
  (statement := /-- The equilibrium is \emph{locally exponentially stable} when it is locally
    exponentially stable relative to all of $E$
    (\cref{def:continuousSystem-locallyExponentiallyStableOn}). -/)]
abbrev LocallyExponentiallyStable (s : ContinuousSystem E Unit Y) (x_eq : E) : Prop :=
  s.LocallyExponentiallyStableOn univ x_eq

/-- The equilibrium `x_eq` is **globally exponentially stable relative to** `C`: the exponential
estimate holds for every initial state in `C`.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), definition of exponential stability. -/
@[blueprint "def:continuousSystem-globallyExponentiallyStableOn"
  (title := "Global exponential stability relative to a set")
  (statement := /-- The equilibrium is \emph{globally exponentially stable relative to} a set
    $C \subseteq E$ of initial states when the estimate of
    \cref{def:continuousSystem-locallyExponentiallyStableOn} holds for every trajectory with
    $x(t_0) \in C$, with no radius $c$.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), definition of exponential stability. -/)]
def GloballyExponentiallyStableOn (s : ContinuousSystem E Unit Y) (C : Set E) (x_eq : E) :
    Prop :=
  ∃ k > 0, ∃ γ > 0, ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ (t₁ : ℝ) (x : ℝ → E),
    s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ t₁) → x t₀ ∈ C →
      ∀ t ∈ Icc t₀ t₁, ‖x t - x_eq‖ ≤ k * ‖x t₀ - x_eq‖ * Real.exp (-γ * (t - t₀))

/-- The equilibrium `x_eq` is **globally exponentially stable**: globally exponentially stable
relative to all of `E`. -/
@[blueprint "def:continuousSystem-globallyExponentiallyStable"
  (title := "Global exponential stability")
  (statement := /-- The equilibrium is \emph{globally exponentially stable} when it is globally
    exponentially stable relative to all of $E$
    (\cref{def:continuousSystem-globallyExponentiallyStableOn}). -/)]
abbrev GloballyExponentiallyStable (s : ContinuousSystem E Unit Y) (x_eq : E) : Prop :=
  s.GloballyExponentiallyStableOn univ x_eq

/-- The equilibrium `x_eq` is **globally exponentially stable with rate** `c` **relative to** `C`:
there is `k > 0` such that every trajectory starting in `C` satisfies
`‖x(t) - x_eq‖ ≤ k ‖x(t₀) - x_eq‖ e^{-c (t - t₀)}`.  The rate is a parameter, not an existential:
`GloballyExponentiallyStableOn` is this for some `c > 0`
(`globallyExponentiallyStableOn_iff_exists_globallyExponentiallyStableWithRateOn`). -/
@[blueprint "def:continuousSystem-globallyExponentiallyStableWithRateOn"
  (title := "Global exponential stability with a given rate, relative to a set")
  (statement := /-- Let $c \in \mathbb{R}$.  The equilibrium is \emph{globally exponentially stable
    with rate $c$ relative to} a set $C \subseteq E$ of initial states when there is $k > 0$ such
    that every trajectory on a segment $[t_0, t_1]$, $t_0 \ge 0$, with $x(t_0) \in C$ satisfies
    \[
      \|x(t) - x_{\mathrm{eq}}\| \le k\,\|x(t_0) - x_{\mathrm{eq}}\|\,e^{-c (t - t_0)}
      \qquad \forall\, t \in [t_0, t_1].
    \]
    Global exponential stability relative to $C$
    (\cref{def:continuousSystem-globallyExponentiallyStableOn}) is this property for some
    $c > 0$. -/)]
def GloballyExponentiallyStableWithRateOn (s : ContinuousSystem E Unit Y) (C : Set E) (x_eq : E)
    (c : ℝ) : Prop :=
  ∃ k > 0, ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ (t₁ : ℝ) (x : ℝ → E),
    s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ t₁) → x t₀ ∈ C →
      ∀ t ∈ Icc t₀ t₁, ‖x t - x_eq‖ ≤ k * ‖x t₀ - x_eq‖ * Real.exp (-c * (t - t₀))

/-- The equilibrium `x_eq` is **globally exponentially stable with rate** `c`: relative to all of
`E`. -/
@[blueprint "def:continuousSystem-globallyExponentiallyStableWithRate"
  (title := "Global exponential stability with a given rate")
  (statement := /-- The equilibrium is \emph{globally exponentially stable with rate $c$} when it
    is globally exponentially stable with rate $c$ relative to all of $E$
    (\cref{def:continuousSystem-globallyExponentiallyStableWithRateOn}). -/)]
abbrev GloballyExponentiallyStableWithRate (s : ContinuousSystem E Unit Y) (x_eq : E) (c : ℝ) :
    Prop :=
  s.GloballyExponentiallyStableWithRateOn univ x_eq c

/-- **Global exponential stability is stability with some positive rate**: relative to `C`, the
equilibrium is globally exponentially stable iff it is so with some rate `c > 0`. -/
@[blueprint "lem:continuousSystem-globallyExponentiallyStableOn-iff-exists-withRateOn"
  (title := "Global exponential stability is stability with some positive rate")
  (latexEnv := "lemma")
  (statement := /-- The equilibrium is globally exponentially stable relative to $C$
    (\cref{def:continuousSystem-globallyExponentiallyStableOn}) if and only if it is globally
    exponentially stable with rate $c$ relative to $C$
    (\cref{def:continuousSystem-globallyExponentiallyStableWithRateOn}) for some $c > 0$. -/)
  (proof := /-- Both say that there are $k > 0$ and $c > 0$ with the same estimate; only the
    order of the two existential quantifiers differs. -/)]
theorem globallyExponentiallyStableOn_iff_exists_globallyExponentiallyStableWithRateOn
    {s : ContinuousSystem E Unit Y} {C : Set E} {x_eq : E} :
    s.GloballyExponentiallyStableOn C x_eq ↔
      ∃ c > 0, s.GloballyExponentiallyStableWithRateOn C x_eq c := by
  constructor
  · rintro ⟨k, hk, γ, hγ, h⟩
    exact ⟨γ, hγ, k, hk, h⟩
  · rintro ⟨c, hc, k, hk, h⟩
    exact ⟨k, hk, c, hc, h⟩

/-! ## Boundedness -/

/-- Trajectories starting in `C` are **uniformly bounded** around `x_c`: there is `c > 0` such
that for every `a < c` a bound `β(a)` holds for all trajectories starting in `C` within `a` of
`x_c`.  A property of the system rather than of an equilibrium: `x_c` need not be one.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), boundedness definitions (*uniformly bounded*). -/
@[blueprint "def:continuousSystem-uniformlyBoundedOn"
  (title := "Uniform boundedness relative to a set")
  (statement := /-- Trajectories starting in a set $C \subseteq E$ are \emph{uniformly bounded}
    around $x_c$ when there is $c > 0$ such that for every $0 < a < c$ there is
    $\beta = \beta(a) > 0$ with
    \[
      \|x(t_0) - x_c\| \le a \;\Rightarrow\;
      \|x(t) - x_c\| \le \beta \qquad \forall\, t \in [t_0, t_1]
    \]
    for every trajectory on a segment $[t_0, t_1]$, $t_0 \ge 0$, with $x(t_0) \in C$.  The point
    $x_c$ need not be an equilibrium.  The bound applies to every segment a solution exists on,
    so finite escape violates it.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), boundedness definitions. -/)]
def UniformlyBoundedOn (s : ContinuousSystem E Unit Y) (C : Set E) (x_c : E) : Prop :=
  ∃ c > 0, ∀ a, 0 < a → a < c → ∃ β > 0, ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ (t₁ : ℝ) (x : ℝ → E),
    s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ t₁) → x t₀ ∈ C → ‖x t₀ - x_c‖ ≤ a →
      ∀ t ∈ Icc t₀ t₁, ‖x t - x_c‖ ≤ β

/-- Trajectories are **uniformly bounded** around `x_c`: relative to all of `E`. -/
@[blueprint "def:continuousSystem-uniformlyBounded"
  (title := "Uniform boundedness")
  (statement := /-- Trajectories are \emph{uniformly bounded} around $x_c$ when the trajectories
    starting in all of $E$ are (\cref{def:continuousSystem-uniformlyBoundedOn}). -/)]
abbrev UniformlyBounded (s : ContinuousSystem E Unit Y) (x_c : E) : Prop :=
  s.UniformlyBoundedOn univ x_c

/-- Trajectories starting in `C` are **globally uniformly bounded** around `x_c`:
`UniformlyBoundedOn` for every initial radius `a`.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), boundedness definitions (*globally uniformly
bounded*). -/
@[blueprint "def:continuousSystem-globallyUniformlyBoundedOn"
  (title := "Global uniform boundedness relative to a set")
  (statement := /-- Trajectories starting in a set $C \subseteq E$ are \emph{globally uniformly
    bounded} around $x_c$ when the bound of \cref{def:continuousSystem-uniformlyBoundedOn} holds
    for every $a > 0$, with no radius $c$.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), boundedness definitions. -/)]
def GloballyUniformlyBoundedOn (s : ContinuousSystem E Unit Y) (C : Set E) (x_c : E) : Prop :=
  ∀ a > 0, ∃ β > 0, ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ (t₁ : ℝ) (x : ℝ → E),
    s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ t₁) → x t₀ ∈ C → ‖x t₀ - x_c‖ ≤ a →
      ∀ t ∈ Icc t₀ t₁, ‖x t - x_c‖ ≤ β

/-- Trajectories are **globally uniformly bounded** around `x_c`: relative to all of `E`. -/
@[blueprint "def:continuousSystem-globallyUniformlyBounded"
  (title := "Global uniform boundedness")
  (statement := /-- Trajectories are \emph{globally uniformly bounded} around $x_c$ when the
    trajectories starting in all of $E$ are
    (\cref{def:continuousSystem-globallyUniformlyBoundedOn}). -/)]
abbrev GloballyUniformlyBounded (s : ContinuousSystem E Unit Y) (x_c : E) : Prop :=
  s.GloballyUniformlyBoundedOn univ x_c

/-- Trajectories starting in `C` are **uniformly ultimately bounded** with ultimate bound `b`
around `x_c`: there is `c > 0` such that the system is forward complete from the points of `C`
in the ball of radius `c` about `x_c`, and for every `a < c` a time `T(a, b)` brings every
trajectory starting in `C` within `a` of `x_c` to within `b` of it.

Forward completeness is part of the definition: the bound only constrains times after `t₀ + T`,
so a solution escaping before then would otherwise pass untested.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), boundedness definitions (*uniformly ultimately
bounded*). -/
@[blueprint "def:continuousSystem-uniformlyUltimatelyBoundedOn"
  (title := "Uniform ultimate boundedness relative to a set")
  (statement := /-- Trajectories starting in a set $C \subseteq E$ are \emph{uniformly ultimately
    bounded} with ultimate bound $b$ around $x_c$ when there is $c > 0$ such that for every
    $t_0 \ge 0$ the system is forward complete from the points of $C$ in the ball of radius $c$
    about $x_c$ (\cref{def:continuousSystem-isForwardCompleteOn}), and for every $0 < a < c$
    there is $T = T(a, b) \ge 0$ with
    \[
      \|x(t_0) - x_c\| \le a \;\Rightarrow\; \|x(t) - x_c\| \le b \qquad \forall\, t \ge t_0 + T
    \]
    for every trajectory on $[t_0, \infty)$ with $x(t_0) \in C$.  The point $x_c$ need not be an
    equilibrium.  Khalil leaves forward completeness implicit; without it, a solution escaping
    before $t_0 + T$ would never be tested.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), boundedness definitions. -/)]
def UniformlyUltimatelyBoundedOn (s : ContinuousSystem E Unit Y) (C : Set E) (x_c : E) (b : ℝ) :
    Prop :=
  ∃ c > 0,
    (∀ t₀ : ℝ, 0 ≤ t₀ → s.IsForwardCompleteOn (fun _ => ()) t₀ (Metric.ball x_c c ∩ C)) ∧
    ∀ a, 0 < a → a < c → ∃ T ≥ 0, ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : ℝ → E,
      s.IsTrajectoryOn (fun _ => ()) x (Ici t₀) → x t₀ ∈ C → ‖x t₀ - x_c‖ ≤ a →
        ∀ t ≥ t₀ + T, ‖x t - x_c‖ ≤ b

/-- Trajectories are **uniformly ultimately bounded** with ultimate bound `b` around `x_c`:
relative to all of `E`. -/
@[blueprint "def:continuousSystem-uniformlyUltimatelyBounded"
  (title := "Uniform ultimate boundedness")
  (statement := /-- Trajectories are \emph{uniformly ultimately bounded} with ultimate bound $b$
    around $x_c$ when the trajectories starting in all of $E$ are
    (\cref{def:continuousSystem-uniformlyUltimatelyBoundedOn}). -/)]
abbrev UniformlyUltimatelyBounded (s : ContinuousSystem E Unit Y) (x_c : E) (b : ℝ) : Prop :=
  s.UniformlyUltimatelyBoundedOn univ x_c b

/-- Trajectories starting in `C` are **globally uniformly ultimately bounded** with ultimate
bound `b` around `x_c`: the system is forward complete from `C`, and
`UniformlyUltimatelyBoundedOn` holds for every initial radius `a`.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), boundedness definitions (*globally uniformly
ultimately bounded*). -/
@[blueprint "def:continuousSystem-globallyUniformlyUltimatelyBoundedOn"
  (title := "Global uniform ultimate boundedness relative to a set")
  (statement := /-- Trajectories starting in a set $C \subseteq E$ are \emph{globally uniformly
    ultimately bounded} with ultimate bound $b$ around $x_c$ when the system is forward complete
    from every state of $C$ at every $t_0 \ge 0$
    (\cref{def:continuousSystem-isForwardCompleteOn}) and the ultimate bound of
    \cref{def:continuousSystem-uniformlyUltimatelyBoundedOn} holds for every $a > 0$, with no
    radius $c$.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), boundedness definitions. -/)]
def GloballyUniformlyUltimatelyBoundedOn (s : ContinuousSystem E Unit Y) (C : Set E) (x_c : E)
    (b : ℝ) : Prop :=
  (∀ t₀ : ℝ, 0 ≤ t₀ → s.IsForwardCompleteOn (fun _ => ()) t₀ C) ∧
    ∀ a > 0, ∃ T ≥ 0, ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : ℝ → E,
      s.IsTrajectoryOn (fun _ => ()) x (Ici t₀) → x t₀ ∈ C → ‖x t₀ - x_c‖ ≤ a →
        ∀ t ≥ t₀ + T, ‖x t - x_c‖ ≤ b

/-- Trajectories are **globally uniformly ultimately bounded** with ultimate bound `b` around
`x_c`: relative to all of `E`. -/
@[blueprint "def:continuousSystem-globallyUniformlyUltimatelyBounded"
  (title := "Global uniform ultimate boundedness")
  (statement := /-- Trajectories are \emph{globally uniformly ultimately bounded} with ultimate
    bound $b$ around $x_c$ when the trajectories starting in all of $E$ are
    (\cref{def:continuousSystem-globallyUniformlyUltimatelyBoundedOn}). -/)]
abbrev GloballyUniformlyUltimatelyBounded (s : ContinuousSystem E Unit Y) (x_c : E) (b : ℝ) :
    Prop :=
  s.GloballyUniformlyUltimatelyBoundedOn univ x_c b

/-! ## Implications between the notions -/

variable {s : ContinuousSystem E Unit Y} {x_eq : E}

/-- **Instability relative to `C` from a fixed escape radius.**  If for every `δ > 0` some
trajectory on a segment `[0, T]` starts in `C` within `δ` of `x_eq` and reaches distance `ε`, then
`x_eq` is unstable relative to `C`: stability relative to `C` at `t₀ = 0` with tolerance `ε` is
violated. -/
@[blueprint "lem:continuousSystem-unstableOn-of-escape"
  (title := "Instability relative to a set from a fixed escape radius")
  (latexEnv := "lemma")
  (statement := /-- Let $C \subseteq E$ and fix $\varepsilon > 0$.  If for every $\delta > 0$
    some trajectory on a segment $[0, T]$ starts in $C$ within $\delta$ of $x_{\mathrm{eq}}$ and
    reaches distance at least $\varepsilon$ from it, then $x_{\mathrm{eq}}$ is unstable relative
    to $C$ (\cref{def:continuousSystem-unstableOn}). -/)
  (proof := /-- Stability relative to $C$ at $t_0 = 0$ with tolerance $\varepsilon$ gives a
    $\delta$; the trajectory for that $\delta$ contradicts it. -/)]
lemma unstableOn_of_escape {C : Set E} {ε : ℝ} (hε : 0 < ε)
    (hescape : ∀ δ > 0, ∃ (T : ℝ) (x : ℝ → E) (t : ℝ),
      s.IsTrajectoryOn (fun _ => ()) x (Icc 0 T) ∧ x 0 ∈ C ∧ ‖x 0 - x_eq‖ < δ ∧
        t ∈ Icc 0 T ∧ ε ≤ ‖x t - x_eq‖) :
    s.UnstableOn C x_eq := by
  intro h
  obtain ⟨δ, hδ, h_bound⟩ := h ε hε 0 le_rfl
  obtain ⟨T, x, t, hx, hxC, hx₀, ht, h_far⟩ := hescape δ hδ
  exact h_far.not_gt (h_bound T x hx hxC hx₀ t ht)

/-- **Instability from a fixed escape radius.**  If for every `δ > 0` some trajectory on a segment
`[0, T]` starts within `δ` of `x_eq` and reaches distance `ε`, then `x_eq` is unstable: stability
at `t₀ = 0` with tolerance `ε` is violated.  This is the form in which instability theorems
produce their witnesses. -/
@[blueprint "lem:continuousSystem-unstable-of-escape"
  (title := "Instability from a fixed escape radius")
  (latexEnv := "lemma")
  (statement := /-- Fix $\varepsilon > 0$.  If for every $\delta > 0$ some trajectory on a segment
    $[0, T]$ starts within $\delta$ of $x_{\mathrm{eq}}$ and reaches distance at least
    $\varepsilon$ from it, then $x_{\mathrm{eq}}$ is unstable
    (\cref{def:continuousSystem-unstable}). -/)
  (proof := /-- The case $C = E$ of \cref{lem:continuousSystem-unstableOn-of-escape}. -/)]
lemma unstable_of_escape {ε : ℝ} (hε : 0 < ε)
    (hescape : ∀ δ > 0, ∃ (T : ℝ) (x : ℝ → E) (t : ℝ),
      s.IsTrajectoryOn (fun _ => ()) x (Icc 0 T) ∧ ‖x 0 - x_eq‖ < δ ∧
        t ∈ Icc 0 T ∧ ε ≤ ‖x t - x_eq‖) :
    s.Unstable x_eq :=
  unstableOn_of_escape hε fun δ hδ => (hescape δ hδ).imp fun _ ⟨x, t, hx, h⟩ =>
    ⟨x, t, hx, trivial, h⟩

/-- Uniform stability relative to `C` implies stability relative to `C`. -/
@[blueprint "lem:continuousSystem-uniformlyStable-stableOn"
  (title := "Uniform stability implies stability, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- An equilibrium that is uniformly stable relative to a set $C \subseteq E$
    (\cref{def:continuousSystem-uniformlyStableOn}) is stable relative to $C$
    (\cref{def:continuousSystem-stableOn}). -/)]
lemma UniformlyStableOn.stableOn {C : Set E} (h : s.UniformlyStableOn C x_eq) : s.StableOn C x_eq :=
  fun ε hε t₀ ht₀ => by
    obtain ⟨δ, hδ, h_bound⟩ := h ε hε
    exact ⟨δ, hδ, h_bound t₀ ht₀⟩

/-- Uniform stability implies stability. -/
@[blueprint "lem:continuousSystem-uniformlyStable-stable"
  (title := "Uniform stability implies stability")
  (latexEnv := "lemma")
  (statement := /-- A uniformly stable equilibrium (\cref{def:continuousSystem-uniformlyStable})
    is stable (\cref{def:continuousSystem-stable}). -/)]
lemma UniformlyStable.stable (h : s.UniformlyStable x_eq) : s.Stable x_eq :=
  UniformlyStableOn.stableOn h

/-- Uniform stability relative to `S` gives uniform stability relative to `C` when `S` contains
the points of `C` near `x_eq`. -/
lemma UniformlyStableOn.mono_of_mem_nhdsWithin {C S : Set E} (h : s.UniformlyStableOn S x_eq)
    (hS : S ∈ 𝓝[C] x_eq) : s.UniformlyStableOn C x_eq := by
  obtain ⟨η, hη, hηS⟩ := Metric.mem_nhdsWithin_iff.mp hS
  intro ε hε
  obtain ⟨δ, hδ, h_bound⟩ := h ε hε
  refine ⟨min δ η, lt_min hδ hη, fun t₀ ht₀ t₁ x hx hxC hx₀ =>
    h_bound t₀ ht₀ t₁ x hx ?_ (hx₀.trans_le (min_le_left _ _))⟩
  exact hηS ⟨mem_ball_iff_norm.mpr (hx₀.trans_le (min_le_right _ _)), hxC⟩

/-- Global uniform stability relative to `C` implies uniform stability relative to `C`. -/
lemma GloballyUniformlyStableOn.uniformlyStableOn {C : Set E}
    (h : s.GloballyUniformlyStableOn C x_eq) :
    s.UniformlyStableOn C x_eq := fun ε hε => by
  obtain ⟨δ, hδ_pos, -, h_bound⟩ := h
  exact ⟨δ ε, hδ_pos ε hε, h_bound ε hε⟩

/-- Global uniform stability implies uniform stability. -/
lemma GloballyUniformlyStable.uniformlyStable (h : s.GloballyUniformlyStable x_eq) :
    s.UniformlyStable x_eq :=
  GloballyUniformlyStableOn.uniformlyStableOn h

/-- Local asymptotic stability relative to `C` implies stability relative to `C`. -/
lemma LocallyAsymptoticallyStableOn.stableOn {C : Set E}
    (h : s.LocallyAsymptoticallyStableOn C x_eq) :
    s.StableOn C x_eq :=
  h.1

/-- Local asymptotic stability implies stability. -/
lemma LocallyAsymptoticallyStable.stable (h : s.LocallyAsymptoticallyStable x_eq) :
    s.Stable x_eq :=
  LocallyAsymptoticallyStableOn.stableOn h

/-- Global asymptotic stability relative to `C` implies local asymptotic stability relative to
`C`. -/
@[blueprint "lem:continuousSystem-globallyAsymptoticallyStable-localOn"
  (title := "Global asymptotic stability implies local asymptotic stability, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- An equilibrium that is globally asymptotically stable relative to a set
    $C \subseteq E$ (\cref{def:continuousSystem-globallyAsymptoticallyStableOn}) is locally
    asymptotically stable relative to $C$
    (\cref{def:continuousSystem-locallyAsymptoticallyStableOn}). -/)]
lemma GloballyAsymptoticallyStableOn.locallyAsymptoticallyStableOn {C : Set E}
    (h : s.GloballyAsymptoticallyStableOn C x_eq) : s.LocallyAsymptoticallyStableOn C x_eq :=
  ⟨h.1, fun t₀ ht₀ => ⟨1, one_pos,
    fun t₁ x ht hx hx₀ => (h.2 t₀ ht₀).1 t₁ x ht hx hx₀.2,
    fun x hx hxC _ => (h.2 t₀ ht₀).2 x hx hxC⟩⟩

/-- Global asymptotic stability implies local asymptotic stability. -/
@[blueprint "lem:continuousSystem-globallyAsymptoticallyStable-local"
  (title := "Global asymptotic stability implies local asymptotic stability")
  (latexEnv := "lemma")
  (statement := /-- A globally asymptotically stable equilibrium
    (\cref{def:continuousSystem-globallyAsymptoticallyStable}) is locally asymptotically stable
    (\cref{def:continuousSystem-locallyAsymptoticallyStable}). -/)]
lemma GloballyAsymptoticallyStable.locallyAsymptoticallyStable
    (h : s.GloballyAsymptoticallyStable x_eq) : s.LocallyAsymptoticallyStable x_eq :=
  GloballyAsymptoticallyStableOn.locallyAsymptoticallyStableOn h

/-- A uniform convergence time relative to `C` gives convergence of every trajectory on a ray
starting in `C`: past `t₀ + T(η)` the trajectory stays within `η`, on every segment and so on the
ray. -/
lemma HasUniformConvergenceTimeOn.tendsto {C : Set E}
    {c : ℝ} (h : s.HasUniformConvergenceTimeOn C x_eq c)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {x : ℝ → E} (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici t₀))
    (hxC : x t₀ ∈ C) (hx₀ : ‖x t₀ - x_eq‖ < c) : Tendsto x atTop (𝓝 x_eq) := by
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
  intro η hη
  obtain ⟨T, -, hT⟩ := h η hη
  refine ⟨t₀ + T, fun t ht => ?_⟩
  -- restrict the ray trajectory to the segment `[t₀, t]`
  have h_seg : s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ t) :=
    hx.mono Icc_subset_Ici_self
  have h_near := hT t₀ ht₀ t x h_seg hxC hx₀ t ⟨ht, le_rfl⟩
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]

/-- A uniform convergence time gives convergence of every trajectory on a ray: past `t₀ + T(η)`
the trajectory stays within `η`, on every segment and so on the ray. -/
lemma HasUniformConvergenceTime.tendsto {c : ℝ} (h : s.HasUniformConvergenceTime x_eq c)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {x : ℝ → E} (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici t₀))
    (hx₀ : ‖x t₀ - x_eq‖ < c) : Tendsto x atTop (𝓝 x_eq) :=
  HasUniformConvergenceTimeOn.tendsto h ht₀ hx trivial hx₀

/-- Uniform asymptotic stability relative to `C` implies local asymptotic stability relative to
`C`, for a forward-complete system. -/
@[blueprint "lem:continuousSystem-uniformlyAsymptoticallyStable-localOn"
  (title := "Uniform asymptotic stability implies local asymptotic stability, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- An equilibrium of a forward-complete system
    (\cref{def:continuousSystem-isForwardComplete}) that is uniformly asymptotically stable
    relative to a set $C \subseteq E$
    (\cref{def:continuousSystem-uniformlyAsymptoticallyStableOn}) is locally asymptotically
    stable relative to $C$ (\cref{def:continuousSystem-locallyAsymptoticallyStableOn}). -/)
  (proof := /-- Uniform stability relative to $C$ gives stability relative to $C$; a uniform
    convergence time gives convergence of every trajectory on a ray starting in $C$, with the
    same radius $c$ for every $t_0$. -/)]
lemma UniformlyAsymptoticallyStableOn.locallyAsymptoticallyStableOn {C : Set E}
    (h : s.UniformlyAsymptoticallyStableOn C x_eq) (hfc : s.IsForwardComplete (fun _ => ())) :
    s.LocallyAsymptoticallyStableOn C x_eq := by
  obtain ⟨h_us, c, hc, h_time⟩ := h
  exact ⟨h_us.stableOn, fun t₀ ht₀ => ⟨c, hc,
    fun t₁ x ht hx _ => hfc t₀ t₁ x ht hx (mem_univ _),
    fun x hx hxC hx₀ => h_time.tendsto ht₀ hx hxC hx₀⟩⟩

/-- Uniform asymptotic stability implies local asymptotic stability, for a forward-complete
system.  Completeness is a genuine hypothesis: uniform asymptotic stability bounds every solution
segment but does not say that segments extend to `[t₀, ∞)`. -/
@[blueprint "lem:continuousSystem-uniformlyAsymptoticallyStable-local"
  (title := "Uniform asymptotic stability implies local asymptotic stability")
  (latexEnv := "lemma")
  (statement := /-- A uniformly asymptotically stable equilibrium
    (\cref{def:continuousSystem-uniformlyAsymptoticallyStable}) of a forward-complete system
    (\cref{def:continuousSystem-isForwardComplete}) is locally asymptotically stable
    (\cref{def:continuousSystem-locallyAsymptoticallyStable}).  Forward completeness is needed:
    bounds on solution segments do not by themselves make the segments extend. -/)
  (proof := /-- The case $C = E$ of
    \cref{lem:continuousSystem-uniformlyAsymptoticallyStable-localOn}. -/)]
lemma UniformlyAsymptoticallyStable.locallyAsymptoticallyStable
    (h : s.UniformlyAsymptoticallyStable x_eq) (hfc : s.IsForwardComplete (fun _ => ())) :
    s.LocallyAsymptoticallyStable x_eq :=
  UniformlyAsymptoticallyStableOn.locallyAsymptoticallyStableOn h hfc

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
relative to `C`, for a forward-complete system. -/
@[blueprint "lem:continuousSystem-globallyUniformlyAsymptoticallyStable-globalOn"
  (title := "Global uniform asymptotic stability implies global, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- An equilibrium of a forward-complete system
    (\cref{def:continuousSystem-isForwardComplete}) that is globally uniformly asymptotically
    stable relative to a set $C \subseteq E$
    (\cref{def:continuousSystem-globallyUniformlyAsymptoticallyStableOn}) is globally
    asymptotically stable relative to $C$
    (\cref{def:continuousSystem-globallyAsymptoticallyStableOn}). -/)
  (proof := /-- Every trajectory starts in some ball, and every ball has a uniform convergence
    time for trajectories starting in $C$. -/)]
lemma GloballyUniformlyAsymptoticallyStableOn.globallyAsymptoticallyStableOn {C : Set E}
    (h : s.GloballyUniformlyAsymptoticallyStableOn C x_eq)
    (hfc : s.IsForwardComplete (fun _ => ())) : s.GloballyAsymptoticallyStableOn C x_eq :=
  ⟨h.1.uniformlyStableOn.stableOn, fun t₀ ht₀ =>
    ⟨fun t₁ x ht hx _ => hfc t₀ t₁ x ht hx (mem_univ _), fun x hx hxC =>
      (h.2 (‖x t₀ - x_eq‖ + 1) (by positivity)).tendsto ht₀ hx hxC (lt_add_one _)⟩⟩

/-- Global uniform asymptotic stability implies global asymptotic stability, for a
forward-complete system. -/
@[blueprint "lem:continuousSystem-globallyUniformlyAsymptoticallyStable-global"
  (title := "Global uniform asymptotic stability implies global asymptotic stability")
  (latexEnv := "lemma")
  (statement := /-- A globally uniformly asymptotically stable equilibrium
    (\cref{def:continuousSystem-globallyUniformlyAsymptoticallyStable}) is globally
    asymptotically stable (\cref{def:continuousSystem-globallyAsymptoticallyStable}), given
    forward completeness (\cref{def:continuousSystem-isForwardComplete}). -/)
  (proof := /-- The case $C = E$ of
    \cref{lem:continuousSystem-globallyUniformlyAsymptoticallyStable-globalOn}. -/)]
lemma GloballyUniformlyAsymptoticallyStable.globallyAsymptoticallyStable
    (h : s.GloballyUniformlyAsymptoticallyStable x_eq) (hfc : s.IsForwardComplete (fun _ => ())) :
    s.GloballyAsymptoticallyStable x_eq :=
  GloballyUniformlyAsymptoticallyStableOn.globallyAsymptoticallyStableOn h hfc

/-- An exponential estimate with constant `k` bounds every trajectory by `k` times its initial
distance, since `e^{-γ (t - t₀)} ≤ 1` for `t ≥ t₀`. -/
private lemma exp_bound_le {k γ t₀ t r : ℝ} (hk : 0 < k) (hγ : 0 < γ) (ht : t₀ ≤ t)
    (hr : 0 ≤ r) : k * r * Real.exp (-γ * (t - t₀)) ≤ k * r := by
  have h_exp : Real.exp (-γ * (t - t₀)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  calc k * r * Real.exp (-γ * (t - t₀)) ≤ k * r * 1 :=
        mul_le_mul_of_nonneg_left h_exp (by positivity)
    _ = k * r := mul_one _

/-- Local exponential stability relative to `C` implies uniform stability relative to `C`: take
`δ = min c (ε / k)`. -/
@[blueprint "lem:continuousSystem-locallyExponentiallyStable-uniformlyStableOn"
  (title := "Exponential stability implies uniform stability, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- An equilibrium that is locally exponentially stable relative to a set
    $C \subseteq E$ (\cref{def:continuousSystem-locallyExponentiallyStableOn}) is uniformly
    stable relative to $C$ (\cref{def:continuousSystem-uniformlyStableOn}). -/)
  (proof := /-- The estimate bounds the distance by $k$ times the initial distance, so
    $\delta = \min(c, \varepsilon / k)$ works for every $t_0$. -/)]
lemma LocallyExponentiallyStableOn.uniformlyStableOn {C : Set E}
    (h : s.LocallyExponentiallyStableOn C x_eq) :
    s.UniformlyStableOn C x_eq := by
  obtain ⟨c, hc, k, hk, γ, hγ, h_est⟩ := h
  intro ε hε
  refine ⟨min c (ε / k), lt_min hc (div_pos hε hk), fun t₀ ht₀ t₁ x hx hxC hx₀ t ht => ?_⟩
  -- the estimate bounds the distance by `k ‖x t₀ - x_eq‖ < k (ε / k) = ε`
  have hx₀_c : ‖x t₀ - x_eq‖ < c := hx₀.trans_le (min_le_left _ _)
  have hx₀_ε : k * ‖x t₀ - x_eq‖ < ε := by
    have := hx₀.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀' hk] at this
  calc ‖x t - x_eq‖ ≤ k * ‖x t₀ - x_eq‖ * Real.exp (-γ * (t - t₀)) :=
        h_est t₀ ht₀ t₁ x hx hxC hx₀_c t ht
    _ ≤ k * ‖x t₀ - x_eq‖ := exp_bound_le hk hγ ht.1 (norm_nonneg _)
    _ < ε := hx₀_ε

/-- Local exponential stability implies uniform stability: take `δ = min c (ε / k)`. -/
@[blueprint "lem:continuousSystem-locallyExponentiallyStable-uniformlyStable"
  (title := "Exponential stability implies uniform stability")
  (latexEnv := "lemma")
  (statement := /-- A locally exponentially stable equilibrium
    (\cref{def:continuousSystem-locallyExponentiallyStable}) is uniformly stable
    (\cref{def:continuousSystem-uniformlyStable}). -/)
  (proof := /-- The case $C = E$ of
    \cref{lem:continuousSystem-locallyExponentiallyStable-uniformlyStableOn}. -/)]
lemma LocallyExponentiallyStable.uniformlyStable (h : s.LocallyExponentiallyStable x_eq) :
    s.UniformlyStable x_eq :=
  LocallyExponentiallyStableOn.uniformlyStableOn h

/-- An exponential estimate from the points of `C` in the ball of radius `c` gives a uniform
convergence time relative to `C` from that ball: after time `T` the distance is below
`k c e^{-γ T}`, which is below any `η > 0` for `T` large. -/
private lemma hasUniformConvergenceTimeOn_of_exp_estimate {C : Set E}
    {c k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ)
    (h_est : ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ (t₁ : ℝ) (x : ℝ → E),
      s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ t₁) → x t₀ ∈ C → ‖x t₀ - x_eq‖ < c →
        ∀ t ∈ Icc t₀ t₁, ‖x t - x_eq‖ ≤ k * ‖x t₀ - x_eq‖ * Real.exp (-γ * (t - t₀))) :
    s.HasUniformConvergenceTimeOn C x_eq c := by
  intro η hη
  -- a time `T > 0` with `k c e^{-γ T} < η`
  have h_decay : Tendsto (fun T : ℝ => k * c * Real.exp (-γ * T)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hγ)).const_mul (k * c)
    simpa [Function.comp_def, neg_mul] using this
  obtain ⟨T, hT, hT_pos⟩ := ((h_decay.eventually (gt_mem_nhds hη)).and
    (eventually_gt_atTop 0)).exists
  refine ⟨T, hT_pos, fun t₀ ht₀ t₁ x hx hxC hx₀ t ht => ?_⟩
  have ht_seg : t ∈ Icc t₀ t₁ := ⟨by linarith [ht.1], ht.2⟩
  -- past `t₀ + T` the estimate is below `k c e^{-γ T} < η`
  have h_exp_mono : Real.exp (-γ * (t - t₀)) ≤ Real.exp (-γ * T) :=
    Real.exp_le_exp.mpr (by nlinarith [ht.1])
  calc ‖x t - x_eq‖ ≤ k * ‖x t₀ - x_eq‖ * Real.exp (-γ * (t - t₀)) :=
        h_est t₀ ht₀ t₁ x hx hxC hx₀ t ht_seg
    _ ≤ k * c * Real.exp (-γ * T) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hx₀.le hk.le) h_exp_mono (Real.exp_pos _).le
          (mul_nonneg hk.le ((norm_nonneg _).trans hx₀.le))
    _ < η := hT

/-- An exponential estimate from the ball of radius `c` gives a uniform convergence time from
that ball: after time `T` the distance is below `k c e^{-γ T}`, which is below any `η > 0` for `T`
large. -/
private lemma hasUniformConvergenceTime_of_exp_estimate {c k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ)
    (h_est : ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ (t₁ : ℝ) (x : ℝ → E),
      s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ t₁) → ‖x t₀ - x_eq‖ < c →
        ∀ t ∈ Icc t₀ t₁, ‖x t - x_eq‖ ≤ k * ‖x t₀ - x_eq‖ * Real.exp (-γ * (t - t₀))) :
    s.HasUniformConvergenceTime x_eq c :=
  hasUniformConvergenceTimeOn_of_exp_estimate hk hγ fun t₀ ht₀ t₁ x hx _ => h_est t₀ ht₀ t₁ x hx

/-- Local exponential stability relative to `C` implies uniform asymptotic stability relative to
`C`: the exponential estimate gives a uniform convergence time from the same ball. -/
@[blueprint "lem:continuousSystem-locallyExponentiallyStable-uniformlyAsymptoticallyStableOn"
  (title := "Exponential stability implies uniform asymptotic stability, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- An equilibrium that is locally exponentially stable relative to a set
    $C \subseteq E$ (\cref{def:continuousSystem-locallyExponentiallyStableOn}) is uniformly
    asymptotically stable relative to $C$
    (\cref{def:continuousSystem-uniformlyAsymptoticallyStableOn}). -/)
  (proof := /-- Uniform stability relative to $C$ is
    \cref{lem:continuousSystem-locallyExponentiallyStable-uniformlyStableOn}.  From the ball of
    radius $c$ the distance after time $T$ is below $k c\, e^{-\gamma T}$, which is below any
    $\eta > 0$ for $T$ large, independently of $t_0$. -/)]
lemma LocallyExponentiallyStableOn.uniformlyAsymptoticallyStableOn {C : Set E}
    (h : s.LocallyExponentiallyStableOn C x_eq) : s.UniformlyAsymptoticallyStableOn C x_eq := by
  refine ⟨h.uniformlyStableOn, ?_⟩
  obtain ⟨c, hc, k, hk, γ, hγ, h_est⟩ := h
  exact ⟨c, hc, hasUniformConvergenceTimeOn_of_exp_estimate hk hγ h_est⟩

/-- Local exponential stability implies uniform asymptotic stability: the exponential estimate
gives a uniform convergence time from the same ball. -/
@[blueprint "lem:continuousSystem-locallyExponentiallyStable-uniformlyAsymptoticallyStable"
  (title := "Exponential stability implies uniform asymptotic stability")
  (latexEnv := "lemma")
  (statement := /-- A locally exponentially stable equilibrium
    (\cref{def:continuousSystem-locallyExponentiallyStable}) is uniformly asymptotically stable
    (\cref{def:continuousSystem-uniformlyAsymptoticallyStable}). -/)
  (proof := /-- The case $C = E$ of
    \cref{lem:continuousSystem-locallyExponentiallyStable-uniformlyAsymptoticallyStableOn}. -/)]
lemma LocallyExponentiallyStable.uniformlyAsymptoticallyStable
    (h : s.LocallyExponentiallyStable x_eq) : s.UniformlyAsymptoticallyStable x_eq :=
  LocallyExponentiallyStableOn.uniformlyAsymptoticallyStableOn h

/-- Local exponential stability relative to `C` implies local asymptotic stability relative to
`C`, for a forward-complete system. -/
lemma LocallyExponentiallyStableOn.locallyAsymptoticallyStableOn {C : Set E}
    (h : s.LocallyExponentiallyStableOn C x_eq) (hfc : s.IsForwardComplete (fun _ => ())) :
    s.LocallyAsymptoticallyStableOn C x_eq :=
  h.uniformlyAsymptoticallyStableOn.locallyAsymptoticallyStableOn hfc

/-- Local exponential stability implies local asymptotic stability, for a forward-complete
system. -/
lemma LocallyExponentiallyStable.locallyAsymptoticallyStable
    (h : s.LocallyExponentiallyStable x_eq) (hfc : s.IsForwardComplete (fun _ => ())) :
    s.LocallyAsymptoticallyStable x_eq :=
  LocallyExponentiallyStableOn.locallyAsymptoticallyStableOn h hfc

/-- Global exponential stability relative to `C` implies local exponential stability relative to
`C`, with any radius. -/
@[blueprint "lem:continuousSystem-globallyExponentiallyStable-localOn"
  (title := "Global exponential stability implies local exponential stability, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- An equilibrium that is globally exponentially stable relative to a set
    $C \subseteq E$ (\cref{def:continuousSystem-globallyExponentiallyStableOn}) is locally
    exponentially stable relative to $C$
    (\cref{def:continuousSystem-locallyExponentiallyStableOn}). -/)]
lemma GloballyExponentiallyStableOn.locallyExponentiallyStableOn {C : Set E}
    (h : s.GloballyExponentiallyStableOn C x_eq) : s.LocallyExponentiallyStableOn C x_eq := by
  obtain ⟨k, hk, γ, hγ, h_est⟩ := h
  exact ⟨1, one_pos, k, hk, γ, hγ, fun t₀ ht₀ t₁ x hx hxC _ => h_est t₀ ht₀ t₁ x hx hxC⟩

/-- Global exponential stability implies local exponential stability, with any radius. -/
@[blueprint "lem:continuousSystem-globallyExponentiallyStable-local"
  (title := "Global exponential stability implies local exponential stability")
  (latexEnv := "lemma")
  (statement := /-- A globally exponentially stable equilibrium
    (\cref{def:continuousSystem-globallyExponentiallyStable}) is locally exponentially stable
    (\cref{def:continuousSystem-locallyExponentiallyStable}). -/)]
lemma GloballyExponentiallyStable.locallyExponentiallyStable
    (h : s.GloballyExponentiallyStable x_eq) : s.LocallyExponentiallyStable x_eq :=
  GloballyExponentiallyStableOn.locallyExponentiallyStableOn h

/-- Global exponential stability relative to `C` implies global uniform asymptotic stability
relative to `C`: `δ(ε) = ε / k` grows without bound, and every ball has a uniform convergence
time. -/
@[blueprint
  "lem:continuousSystem-globallyExponentiallyStable-globallyUniformlyAsymptoticallyStableOn"
  (title := "Global exponential stability implies global uniform, relative to a set")
  (latexEnv := "lemma")
  (statement := /-- An equilibrium that is globally exponentially stable relative to a set
    $C \subseteq E$ (\cref{def:continuousSystem-globallyExponentiallyStableOn}) is globally
    uniformly asymptotically stable relative to $C$
    (\cref{def:continuousSystem-globallyUniformlyAsymptoticallyStableOn}). -/)
  (proof := /-- The estimate bounds the distance by $k$ times the initial distance, so
    $\delta(\varepsilon) = \varepsilon / k$ witnesses global uniform stability relative to $C$.
    For each radius $c$ the estimate is locally exponential from that ball, which gives a uniform
    convergence time by
    \cref{lem:continuousSystem-locallyExponentiallyStable-uniformlyAsymptoticallyStableOn}. -/)]
lemma GloballyExponentiallyStableOn.globallyUniformlyAsymptoticallyStableOn {C : Set E}
    (h : s.GloballyExponentiallyStableOn C x_eq) :
    s.GloballyUniformlyAsymptoticallyStableOn C x_eq := by
  obtain ⟨k, hk, γ, hγ, h_est⟩ := h
  refine ⟨⟨fun ε => ε / k, fun ε hε => div_pos hε hk, tendsto_id.atTop_div_const hk,
    fun ε hε t₀ ht₀ t₁ x hx hxC hx₀ t ht => ?_⟩, fun c hc => ?_⟩
  · -- global uniform stability with `δ(ε) = ε / k`
    have hx₀_ε : k * ‖x t₀ - x_eq‖ < ε := by rwa [lt_div_iff₀' hk] at hx₀
    calc ‖x t - x_eq‖ ≤ k * ‖x t₀ - x_eq‖ * Real.exp (-γ * (t - t₀)) :=
          h_est t₀ ht₀ t₁ x hx hxC t ht
      _ ≤ k * ‖x t₀ - x_eq‖ := exp_bound_le hk hγ ht.1 (norm_nonneg _)
      _ < ε := hx₀_ε
  · -- from every ball the estimate gives a uniform convergence time
    exact hasUniformConvergenceTimeOn_of_exp_estimate hk hγ fun t₀ ht₀ t₁ x hx hxC _ =>
      h_est t₀ ht₀ t₁ x hx hxC

/-- Global exponential stability implies global uniform asymptotic stability: `δ(ε) = ε / k`
grows without bound, and every ball has a uniform convergence time. -/
@[blueprint "lem:continuousSystem-globallyExponentiallyStable-globallyUniformlyAsymptoticallyStable"
  (title := "Global exponential stability implies global uniform asymptotic stability")
  (latexEnv := "lemma")
  (statement := /-- A globally exponentially stable equilibrium
    (\cref{def:continuousSystem-globallyExponentiallyStable}) is globally uniformly asymptotically
    stable (\cref{def:continuousSystem-globallyUniformlyAsymptoticallyStable}). -/)
  (proof := /-- The case $C = E$ of
    \cref{lem:continuousSystem-globallyExponentiallyStable-globallyUniformlyAsymptoticallyStableOn}.
    -/)]
lemma GloballyExponentiallyStable.globallyUniformlyAsymptoticallyStable
    (h : s.GloballyExponentiallyStable x_eq) : s.GloballyUniformlyAsymptoticallyStable x_eq :=
  GloballyExponentiallyStableOn.globallyUniformlyAsymptoticallyStableOn h

/-- **Exponential stability pulls back along a semiconjugacy.**  Let a linear map `e : E → E'`
carry the field of `s`, centred at `x_eq`, into the field of `s'`, centred at `x_eq'`:
`F'(t, x_eq' + e(x - x_eq)) = e(F(t, x))`, with `E` and `E'` complete.  If `e` distorts norms by
bounded factors, local exponential stability of `x_eq'` for `s'` gives it for `x_eq` and `s`:
trajectories of `s` are carried to trajectories of `s'`. -/
@[blueprint "lem:continuousSystem-locallyExponentiallyStable-of-semiconj"
  (title := "Exponential stability under a change of coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $E, E'$ be Banach spaces, $e : E \to E'$ continuous linear with
    $\|x\| \le a\|e x\|$ and $\|e x\| \le b\|x\|$, $a, b > 0$, and let
    $F'(t, x_{\mathrm{eq}}' + e(x - x_{\mathrm{eq}})) = e(F(t, x))$.  If $x_{\mathrm{eq}}'$ is
    locally exponentially stable for $s'$
    (\cref{def:continuousSystem-locallyExponentiallyStable}), so is $x_{\mathrm{eq}}$ for $s$. -/)
  (proof := /-- If $x$ is a trajectory of $s$, then $x_{\mathrm{eq}}' + e(x - x_{\mathrm{eq}})$
    is one of $s'$: applying $e$ to the integral equation of $x$ gives the integral equation of
    the image, since $e$ commutes with the integral.  Its estimate, with radius $c / b$ and
    constant $abk$, is one for $x$. -/)]
lemma LocallyExponentiallyStable.of_semiconj {E' Y' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [CompleteSpace E'] {s' : ContinuousSystem E' Unit Y'} {x_eq' : E'}
    (e : E →L[ℝ] E')
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h_lo : ∀ x, ‖x‖ ≤ a * ‖e x‖)
    (h_up : ∀ x, ‖e x‖ ≤ b * ‖x‖)
    (h_conj : ∀ t x, s'.F t (x_eq' + e (x - x_eq)) () = e (s.F t x ()))
    (h : s'.LocallyExponentiallyStable x_eq') : s.LocallyExponentiallyStable x_eq := by
  obtain ⟨c, hc, k, hk, γ, hγ, h_est⟩ := h
  refine ⟨c / b, div_pos hc hb, a * b * k, by positivity, γ, hγ,
    fun t₀ ht₀ t₁ x hx _ hx₀ t ht => ?_⟩
  -- The image `y = x_eq' + e(x - x_eq)` is a trajectory of `s'`.
  set y : ℝ → E' := fun τ => (x_eq' - e x_eq) + e (x τ)
  have hy : s'.IsTrajectoryOn (fun _ => ()) y (Icc t₀ t₁) := hx.semiconj e _ fun t z => by
    rw [← h_conj, map_sub, sub_add_eq_add_sub, add_sub_assoc]
  have hy_sub : ∀ τ, y τ - x_eq' = e (x τ - x_eq) := fun τ => by
    simp only [y, map_sub]; abel
  have hy₀ : ‖y t₀ - x_eq'‖ < c :=
    calc ‖y t₀ - x_eq'‖
        ≤ b * ‖x t₀ - x_eq‖ := by rw [hy_sub]; exact h_up _
      _ < b * (c / b) := by gcongr
      _ = c := by field_simp
  calc ‖x t - x_eq‖
      ≤ a * ‖y t - x_eq'‖ := by rw [hy_sub]; exact h_lo _
    _ ≤ a * (k * ‖y t₀ - x_eq'‖ * Real.exp (-γ * (t - t₀))) :=
        mul_le_mul_of_nonneg_left (h_est t₀ ht₀ t₁ y hy trivial hy₀ t ht) ha.le
    _ ≤ a * (k * (b * ‖x t₀ - x_eq‖) * Real.exp (-γ * (t - t₀))) := by
        rw [hy_sub]
        gcongr
        exact h_up _
    _ = a * b * k * ‖x t₀ - x_eq‖ * Real.exp (-γ * (t - t₀)) := by ring

/-- **Exponential stability under time rescaling.**  Let `ε > 0` and let the field of `s'` at time
`t` be `ε` times the field of `s` at time `ε t`.  If `x_eq` is globally exponentially stable with
rate `c` relative to `C` for `s`, it is so with rate `ε c` for `s'`: the trajectories of `s'` are
those of `s` with time rescaled by `ε`. -/
@[blueprint "lem:continuousSystem-globallyExponentiallyStableWithRateOn-of-time-rescaling"
  (title := "Exponential stability under time rescaling")
  (latexEnv := "lemma")
  (statement := /-- Let $s$, $s'$ be systems with vector fields $F$, $F'$, $\varepsilon > 0$, and
    $F'(t, x) = \varepsilon\,F(\varepsilon t, x)$ for all $t$ and $x$.  If $x_{\mathrm{eq}}$ is
    globally exponentially stable with rate $c$ relative to $C$ for $s$
    (\cref{def:continuousSystem-globallyExponentiallyStableWithRateOn}), it is globally
    exponentially stable with rate $\varepsilon c$ relative to $C$ for $s'$. -/)
  (proof := /-- Let $y$ be a trajectory of $s'$ on $[t_0, t_1]$, $t_0 \ge 0$, with
    $y(t_0) \in C$.  Since $F(\tau, x) = \varepsilon^{-1} F'(\varepsilon^{-1} \tau, x)$,
    $x(\tau) = y(\varepsilon^{-1} \tau)$ is a trajectory of $s$ on
    $[\varepsilon t_0, \varepsilon t_1]$
    (\cref{lem:continuousSystem-isTrajectoryOn-comp-mul-of-vectorField-eq}),
    and $\varepsilon t_0 \ge 0$.  Its estimate at $\tau = \varepsilon t$ reads
    $\|y(t) - x_{\mathrm{eq}}\| \le k\,\|y(t_0) - x_{\mathrm{eq}}\|\,
    e^{-c(\varepsilon t - \varepsilon t_0)}$, and
    $c(\varepsilon t - \varepsilon t_0) = (\varepsilon c)(t - t_0)$. -/)]
lemma GloballyExponentiallyStableWithRateOn.of_time_rescaling {Y' : Type*}
    {s' : ContinuousSystem E Unit Y'} {C : Set E} {c ε : ℝ}
    (hε : 0 < ε)
    (hF : ∀ t x, s'.F t x () = ε • s.F (ε * t) x ())
    (h : s.GloballyExponentiallyStableWithRateOn C x_eq c) :
    s'.GloballyExponentiallyStableWithRateOn C x_eq (ε * c) := by
  obtain ⟨k, hk, h_est⟩ := h
  refine ⟨k, hk, fun t₀ ht₀ t₁ y hy hy₀ t ht => ?_⟩
  -- `x(τ) = y(τ / ε)` is a trajectory of `s` on `[ε t₀, ε t₁]`
  have hx : s.IsTrajectoryOn (fun _ => ()) (fun τ => y (ε⁻¹ * τ)) (Icc (ε * t₀) (ε * t₁)) := by
    refine (hy.comp_mul_of_vectorField_eq (inv_pos.2 hε) fun τ => funext fun z => ?_).mono
      fun τ hτ => ?_
    · simp only [Pi.smul_apply, vectorField_apply, hF, smul_smul, inv_mul_cancel₀ hε.ne', one_smul,
        mul_inv_cancel_left₀ hε.ne']
    · exact ⟨(le_inv_mul_iff₀ hε).2 hτ.1, (inv_mul_le_iff₀ hε).2 hτ.2⟩
  have := h_est (ε * t₀) (by positivity) (ε * t₁) _ hx (by simpa [hε.ne'] using hy₀) (ε * t)
    ⟨by gcongr; exact ht.1, by gcongr; exact ht.2⟩
  simp only [inv_mul_cancel_left₀ hε.ne'] at this
  calc ‖y t - x_eq‖
      ≤ k * ‖y t₀ - x_eq‖ * Real.exp (-c * (ε * t - ε * t₀)) := this
    _ = k * ‖y t₀ - x_eq‖ * Real.exp (-(ε * c) * (t - t₀)) := by ring_nf

/-! ## Time-invariant systems: initial time zero

For a time-invariant system `ẋ = f(x)` that is forward complete from `C` at time `0`, each notion
may be read with initial time `0` and with solutions on `[0, ∞)`. -/

end ContinuousSystem
