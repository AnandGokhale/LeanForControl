/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import LeanForControl.Systems.Continuous
public import Mathlib.Analysis.Analytic.Basic
public import Architect

/-!
# Real-analytic solutions of real-analytic ODEs

A trajectory of a time-invariant system `ẋ = F(x)` is real analytic wherever the field is real
analytic along it:

* `ContinuousSystem.IsTrajectoryOn.analyticOnNhd` — if `F` is real analytic at every point of a
  set `U` and `x` is a trajectory on an open set `I` of times with values in `U`, then `x` is real
  analytic at every time of `I`.

The proof is local: near a time `t₀`, the power series of `F` at `x(t₀)` determines a power series
solution by Cauchy's method of majorants, and uniqueness of solutions of a locally Lipschitz field
identifies it with `x`.
-/

@[expose] public section

open Set

namespace ContinuousSystem

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {s : ContinuousSystem E Unit Y} {F : E → E} {U : Set E} {x : ℝ → E} {I : Set ℝ}

/-- **Solutions of real-analytic ODEs are real analytic**: for the time-invariant system
`ẋ = F(x)`, with `F` real analytic at every point of `U`, every trajectory on an open set `I`
with values in `U` is real analytic at every time of `I`. -/
@[blueprint "thm:continuousSystem-isTrajectoryOn-analyticOnNhd"
  (title := "Solutions of real-analytic ODEs are real analytic")
  (statement := /-- Consider the time-invariant system $\dot x = F(x)$ on a Banach space $E$,
    with $F$ real analytic at every point of a set $U \subseteq E$.  Let $I \subseteq \mathbb{R}$
    be open and let $x$ be a trajectory on $I$ (\cref{def:continuousSystem-isTrajectoryOn}) with
    $x(t) \in U$ for $t \in I$.  Then $x$ is real analytic at every $t \in I$: near each such
    $t$ it is the sum of a convergent power series in $\tau - t$. -/)
  (proof := /-- Fix $t_0 \in I$ and let $x_0 = x(t_0)$.  An interval $[t_0 - \varepsilon,
    t_0 + \varepsilon] \subseteq I$ is a segment on which $x$ is a trajectory; $F$ is continuous
    near $x_0$ and $x$ is continuous, so on a smaller interval $x$ is a classical solution,
    $\dot x(t) = F(x(t))$ (\cref{thm:continuousSystem-isTrajectoryOn-iff-isIntegralCurveOn}).

    \emph{Power series solution.}  Since $F$ is analytic at $x_0$, $F(x_0 + y) = \sum_k p_k(y,
    \dots, y)$ for $\|y\| < r$, with continuous symmetric $k$-linear maps $p_k$ bounded by
    $\|p_k\| \le M r^{-k}$.  Look for $z(t) = x_0 + \sum_{j \ge 1} c_j (t - t_0)^j$ with
    $\dot z = F(z)$: comparing coefficients, $(j + 1) c_{j+1}$ is a polynomial, with nonnegative
    coefficients, in the $p_k$ and in $c_1, \dots, c_j$, so the $c_j$ are determined recursively.
    The same recursion for the scalar problem $\dot\zeta = M / (1 - \zeta / r)$, $\zeta(t_0) = 0$,
    whose solution $\zeta(t) = r\bigl(1 - \sqrt{1 - 2M(t - t_0)/r}\bigr)$ is analytic for
    $|t - t_0| < r / (2M)$, produces nonnegative coefficients $\gamma_j$ with
    $\|c_j\| \le \gamma_j$ (induction on $j$; Cauchy's method of majorants).  Hence the series of
    $z$ converges for $|t - t_0| < r / (2M)$, $z$ is analytic at $t_0$, $\|z(t) - x_0\| \le
    \zeta(|t - t_0|) < r$, and differentiating term by term and composing the power series of $F$
    with that of $z$ gives $\dot z = F(z)$ near $t_0$.

    \emph{Uniqueness.}  An analytic map is continuously differentiable, hence Lipschitz near
    $x_0$, so $x$ and $z$, two solutions with $x(t_0) = z(t_0) = x_0$, agree near $t_0$
    (Picard--Lindel\"of uniqueness).  So $x$ is analytic at $t_0$. -/)]
theorem IsTrajectoryOn.analyticOnNhd
    (hF : ∀ t x, s.F t x () = F x)
    (hFU : AnalyticOnNhd ℝ F U)
    (hI : IsOpen I)
    (hx : s.IsTrajectoryOn (fun _ => ()) x I)
    (hxU : MapsTo x I U) :
    AnalyticOnNhd ℝ x I := by
  sorry

end ContinuousSystem
