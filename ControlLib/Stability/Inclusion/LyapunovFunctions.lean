/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import ControlLib.Stability.Inclusion.Defs
public import Architect

/-!
# `Stability.Inclusion.LyapunovFunctions` — nonsmooth Lyapunov functions

Lyapunov functions for an equilibrium of a differential inclusion `ẋ ∈ F(x)` need not be
differentiable: they are locally Lipschitz and regular, and their decrease is measured by the
set-valued Lie derivative `setValuedLieDerivative`.

* `IsNonsmoothLyapunovFunctionOn`: `f` is locally Lipschitz and regular on an open set `D`
  containing `x_eq`, vanishes at `x_eq`, is positive elsewhere on `D`, and every element of its
  set-valued Lie derivative is nonpositive on `D`.
* `IsStrictNonsmoothLyapunovFunctionOn`: in addition, every element of the set-valued Lie
  derivative is negative on `D \ {x_eq}`.

The paper's convention `max ∅ = -∞` is built in: a condition on every element of the set-valued
Lie derivative holds when that set is empty.
-/

@[expose] public section

open Set

namespace DifferentialInclusion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `f` is a **nonsmooth Lyapunov function** for `x_eq` on the open set `D`: it is locally
Lipschitz and regular on `D`, vanishes at `x_eq`, is positive on `D \ {x_eq}`, and every element of
its set-valued Lie derivative along `F` is nonpositive on `D`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Theorem 1. -/
@[blueprint "def:differentialInclusion-isNonsmoothLyapunovFunctionOn"
  (title := "Nonsmooth Lyapunov function")
  (statement := /-- Let $E$ be a real inner product space, $D \subseteq E$ open and
    $x_{\mathrm{eq}} \in D$.  A function $f : E \to \mathbb{R}$ is a \emph{nonsmooth Lyapunov
    function} for $x_{\mathrm{eq}}$ on $D$ for $\dot x \in F(x)$
    (\cref{def:differentialInclusion}) when
    \begin{enumerate}
    \item $f$ is locally Lipschitz on $D$ and regular at every point of $D$
      (\cref{def:isClarkeRegularAt});
    \item $f(x_{\mathrm{eq}}) = 0$ and $f(y) > 0$ for $y \in D \setminus \{x_{\mathrm{eq}}\}$;
    \item every element of $\widetilde{\mathcal{L}}_F f(y)$ is nonpositive for every $y \in D$
      (\cref{def:setValuedLieDerivative}).
    \end{enumerate}

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Theorem 1. -/)]
structure IsNonsmoothLyapunovFunctionOn (S : DifferentialInclusion E) (f : E → ℝ) (D : Set E)
    (x_eq : E) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen D
  /-- The equilibrium lies in the domain. -/
  mem : x_eq ∈ D
  /-- `f` is locally Lipschitz on the domain. -/
  locallyLipschitzOn : LocallyLipschitzOn D f
  /-- `f` is regular at every point of the domain. -/
  isClarkeRegularAt : ∀ y ∈ D, IsClarkeRegularAt f y
  /-- `f` vanishes at the equilibrium. -/
  apply_eq_zero : f x_eq = 0
  /-- `f` is positive away from the equilibrium. -/
  pos : ∀ y ∈ D, y ≠ x_eq → 0 < f y
  /-- The set-valued Lie derivative is nonpositive on the domain. -/
  lie_nonpos : ∀ y ∈ D, ∀ c ∈ setValuedLieDerivative S.F f y, c ≤ 0

/-- `f` is a **strict nonsmooth Lyapunov function** for `x_eq` on `D`: a nonsmooth Lyapunov
function whose set-valued Lie derivative has only negative elements on `D \ {x_eq}`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Theorem 1. -/
@[blueprint "def:differentialInclusion-isStrictNonsmoothLyapunovFunctionOn"
  (title := "Strict nonsmooth Lyapunov function")
  (statement := /-- A nonsmooth Lyapunov function $f$ for $x_{\mathrm{eq}}$ on $D$
    (\cref{def:differentialInclusion-isNonsmoothLyapunovFunctionOn}) is \emph{strict} when every
    element of $\widetilde{\mathcal{L}}_F f(y)$ is negative for every
    $y \in D \setminus \{x_{\mathrm{eq}}\}$.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Theorem 1. -/)]
structure IsStrictNonsmoothLyapunovFunctionOn (S : DifferentialInclusion E) (f : E → ℝ)
    (D : Set E) (x_eq : E) : Prop extends S.IsNonsmoothLyapunovFunctionOn f D x_eq where
  /-- The set-valued Lie derivative is negative away from the equilibrium. -/
  lie_neg : ∀ y ∈ D, y ≠ x_eq → ∀ c ∈ setValuedLieDerivative S.F f y, c < 0

end DifferentialInclusion
