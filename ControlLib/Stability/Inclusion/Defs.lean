/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import ControlLib.Systems.DifferentialInclusion
public import Architect

/-!
# `Stability.Inclusion.Defs` — stability of differential inclusions

Stability notions for an equilibrium `x_eq` of a time-invariant differential inclusion
`ẋ ∈ F(x)` (`DifferentialInclusion`).  Solutions need not be unique, so a notion is *weak* when it
asks for one solution with the property from each initial state, and *strong* when it constrains
every solution.

* `WeaklyStable`: from every state near `x_eq` some solution on `[0, ∞)` stays near `x_eq`.
* `StronglyStable`: every solution starting near `x_eq` stays near `x_eq`.
* `StronglyAsymptoticallyStable`: strongly stable, and every solution on `[0, ∞)` starting near
  `x_eq` converges to `x_eq`.

## Which solutions are quantified over

As in `Stability.Continuous.Defs`, bounds quantify over solutions on *segments* `[0, T]`: a
solution that leaves a neighborhood of `x_eq` in finite time counts against strong stability,
whether or not it extends to `[0, ∞)`.  Limits quantify over solutions on `[0, ∞)`, since a limit
needs the whole forward time axis.  Unlike the asymptotic notions of `Stability.Continuous.Defs`,
strong asymptotic stability does not require every solution on a segment to extend to
`[0, ∞)`: a solution that cannot be extended is constrained by strong stability but not by the
convergence condition.

The inclusion is time-invariant, so solutions start at time `0`.  Inequalities are strict, and the
point `x_eq` need not be an equilibrium (`DifferentialInclusion.IsEquilibrium`) for the
definitions to make sense.
-/

@[expose] public section

open Set Filter Topology

namespace DifferentialInclusion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The equilibrium `x_eq` is **weakly stable**: for every `ε > 0` there is `δ > 0` such that from
every state within `δ` of `x_eq` some solution on `[0, ∞)` starts and stays within `ε` of `x_eq`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008), weak
and strong stability. -/
@[blueprint "def:differentialInclusion-weaklyStable"
  (title := "Weak stability")
  (statement := /-- The equilibrium $x_{\mathrm{eq}}$ of $\dot x \in F(x)$
    (\cref{def:differentialInclusion}) is \emph{weakly stable} when for every $\varepsilon > 0$
    there is $\delta > 0$ such that for every $x_0$ with $\|x_0 - x_{\mathrm{eq}}\| < \delta$
    there is a solution $x$ on $[0, \infty)$ (\cref{def:differentialInclusion-isSolutionOn}) with
    $x(0) = x_0$ and $\|x(t) - x_{\mathrm{eq}}\| < \varepsilon$ for all $t \ge 0$.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), weak and strong stability. -/)]
def WeaklyStable (S : DifferentialInclusion E) (x_eq : E) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x₀ : E, ‖x₀ - x_eq‖ < δ →
    ∃ x : ℝ → E, x 0 = x₀ ∧ S.IsSolutionOn x (Ici 0) ∧ ∀ t, 0 ≤ t → ‖x t - x_eq‖ < ε

/-- The equilibrium `x_eq` is **strongly stable**: for every `ε > 0` there is `δ > 0` such that
every solution on a segment `[0, T]` starting within `δ` of `x_eq` stays within `ε` of it.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008), weak
and strong stability. -/
@[blueprint "def:differentialInclusion-stronglyStable"
  (title := "Strong stability")
  (statement := /-- The equilibrium $x_{\mathrm{eq}}$ of $\dot x \in F(x)$
    (\cref{def:differentialInclusion}) is \emph{strongly stable} when for every
    $\varepsilon > 0$ there is $\delta > 0$ such that every solution $x$ on a segment $[0, T]$
    (\cref{def:differentialInclusion-isSolutionOn}) with $\|x(0) - x_{\mathrm{eq}}\| < \delta$
    satisfies $\|x(t) - x_{\mathrm{eq}}\| < \varepsilon$ for all $t \in [0, T]$.

    Quantifying over segments means a solution that leaves the $\varepsilon$-ball in finite time
    counts against stability whether or not it extends to $[0, \infty)$.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), weak and strong stability. -/)]
def StronglyStable (S : DifferentialInclusion E) (x_eq : E) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ (T : ℝ) (x : ℝ → E), S.IsSolutionOn x (Icc 0 T) → ‖x 0 - x_eq‖ < δ →
    ∀ t ∈ Icc 0 T, ‖x t - x_eq‖ < ε

/-- The equilibrium `x_eq` is **strongly asymptotically stable**: it is strongly stable, and there
is `δ > 0` such that every solution on `[0, ∞)` starting within `δ` of `x_eq` converges to `x_eq`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008), weak
and strong stability. -/
@[blueprint "def:differentialInclusion-stronglyAsymptoticallyStable"
  (title := "Strong asymptotic stability")
  (statement := /-- The equilibrium $x_{\mathrm{eq}}$ of $\dot x \in F(x)$
    (\cref{def:differentialInclusion}) is \emph{strongly asymptotically stable} when it is
    strongly stable (\cref{def:differentialInclusion-stronglyStable}) and there is $\delta > 0$
    such that every solution $x$ on $[0, \infty)$
    (\cref{def:differentialInclusion-isSolutionOn}) with $\|x(0) - x_{\mathrm{eq}}\| < \delta$
    satisfies $x(t) \to x_{\mathrm{eq}}$ as $t \to \infty$.

    The convergence condition constrains only solutions defined on all of $[0, \infty)$.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), weak and strong stability. -/)]
def StronglyAsymptoticallyStable (S : DifferentialInclusion E) (x_eq : E) : Prop :=
  S.StronglyStable x_eq ∧ ∃ δ > 0, ∀ x : ℝ → E, S.IsSolutionOn x (Ici 0) → ‖x 0 - x_eq‖ < δ →
    Tendsto x atTop (𝓝 x_eq)

end DifferentialInclusion
