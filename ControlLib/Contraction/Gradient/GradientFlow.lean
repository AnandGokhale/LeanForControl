/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Contraction.Nonexpansive.FixedPointIteration
public import ControlLib.Contraction.Nonexpansive.RadialModulus
public import ControlLib.Stability.Continuous.LyapunovFunctions
public import ControlLib.Analysis.DiniDeriv
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.ODE.Basic
public import Architect
import ControlLib.Analysis.ConvexAnalysis.StrongConvex
import ControlLib.Contraction.Nonexpansive.Convergence
import ControlLib.Contraction.Nonexpansive.Dichotomy
import ControlLib.Contraction.Nonexpansive.Monotonicity
import ControlLib.Contraction.Properties.Equilibrium
import ControlLib.Contraction.Systems.ContractionBound
import ControlLib.ODEs.ComparisonLemma

/-!
# Gradient flows

The negative gradient flow `ẋ = -∇E(x)` of a cost `E` on a real inner product space `X`, as a
time-invariant `ContinuousSystem` whose vector field is `-∇E` (hypothesis `hF`).  The Hessian is
`fderiv ℝ (∇ E) x`; curvature bounds are written inline, `c ‖u‖² ≤ ⟪fderiv ℝ (∇ E) x u, u⟫`.

* `GradientFlow.hasDerivWithinAt_comp_trajectory` — the dissipation identity
  `d/dt E(x(t)) = -‖∇E(x(t))‖²` along a trajectory;
* `GradientFlow.convexOn_iff_isInfinitesimallyContractingOn`,
  `GradientFlow.strictConvexOn_iff_isStrictlyInfinitesimallyContractingOn`,
  `GradientFlow.strongConvexOn_iff_isInfinitesimallyContractingOn` — the three grades of
  convexity of `E` are the three grades of contractivity of the flow;
* convex costs: forward completeness, nonincreasing distances and speed, the dichotomy between
  unbounded trajectories and convergence to a minimizer, the rates `E(x(t)) - E⋆ ≤ ‖x₀ - x⋆‖²/(2t)`
  and `‖∇E(x(t))‖ ≤ ‖x₀ - x⋆‖/t`; stability of the minimizers and weak Lyapunov functions;
* radial curvature: a lower bound `g` on the curvature along rays from a minimizer gives
  `D⁺‖x(t) - x⋆‖ ≤ -G(‖x(t) - x⋆‖)`, `G(r) = ∫₀ʳ g`, the comparison bound `‖x(t) - x⋆‖ ≤ ρ(t)`
  with `ρ̇ = -G(ρ)`, linear–exponential and exponential decay under local and global curvature;
* strongly convex costs: exponential contraction of trajectories, of the error and of the speed
  with rate `ν`, and of the optimality gap with rate `2ν`;
* smooth convex costs: `N = id - (2/ℓ)∇E` is nonexpansive and the flow is its time-rescaled
  fixed-point flow, giving the speed bound `‖∇E(x(t))‖ ≤ ℓ dist(x(0), argmin E)/√(1 + 2ℓt)`, and
  under an error bound exponential decay of the distance to the minimizers and the PL inequality.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory

open scoped Gradient RealInnerProductSpace

namespace GradientFlow

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {s : ContinuousSystem X Unit Y} {E : X → ℝ} {C : Set X}

/-! ## The dissipation identity -/

/-- For `E` continuously differentiable, a trajectory of the gradient flow on an interval is a
classical solution: `ẋ(t) = -∇E(x(t))` within `I`. -/
private lemma hasDerivWithinAt_of_isTrajectoryOn {x : ℝ → X} {I : Set ℝ}
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hE : ContDiff ℝ 1 E)
    (hI : I.OrdConnected)
    (hx : s.IsTrajectoryOn (fun _ => ()) x I) :
    ∀ t ∈ I, HasDerivWithinAt x (-∇ E (x t)) I t := by
  -- `-∇E` is continuous, so `x` is an integral curve of it on `I`
  have hcurve := (ContinuousSystem.isTrajectoryOn_iff_isIntegralCurveOn_of_continuous
    (ContinuousSystem.continuous_uncurry_vectorField_of_timeInvariant hF
      (hE.gradient (m := 0) le_rfl).continuous.neg) hI).1 hx
  intro t ht
  simpa [hF] using hcurve t ht

/-- **The dissipation identity**: along a trajectory of the gradient flow `ẋ = -∇E(x)` of a
continuously differentiable cost `E`, on an interval `I`, the cost decreases at the rate
`d/dt E(x(t)) = -‖∇E(x(t))‖²`. -/
@[blueprint "lem:gradientFlow-dissipation"
  (title := "The dissipation identity of a gradient flow")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real Hilbert space, $\mathcal{E} : X \to \mathbb{R}$
    continuously differentiable, and consider the gradient flow
    $\dot x = -\nabla \mathcal{E}(x)$ (\cref{def:continuousSystem}).  Every trajectory $x$ on an
    interval $I$ (\cref{def:continuousSystem-isTrajectoryOn}) satisfies, for $t \in I$,
    \[ \frac{d}{dt} \mathcal{E}\bigl(x(t)\bigr) = -\bigl\|\nabla \mathcal{E}\bigl(x(t)\bigr)
      \bigr\|^2, \]
    the derivative taken within $I$. -/)
  (proof := /-- The vector field $-\nabla \mathcal{E}$ is continuous
    (\cref{lem:contDiff-gradient}), so $x$ is a classical solution on $I$
    (\cref{thm:continuousSystem-isTrajectoryOn-iff-isIntegralCurveOn-of-continuous}):
    $\dot x(t) = -\nabla \mathcal{E}(x(t))$ within $I$.  By the chain rule,
    $\frac{d}{dt} \mathcal{E}(x(t)) = D\mathcal{E}(x(t))\bigl(-\nabla \mathcal{E}(x(t))\bigr)
    = -\|\nabla \mathcal{E}(x(t))\|^2$ (\cref{lem:fderiv-apply-neg-gradient}). -/)]
theorem hasDerivWithinAt_comp_trajectory {x : ℝ → X} {I : Set ℝ}
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hE : ContDiff ℝ 1 E)
    (hI : I.OrdConnected)
    (hx : s.IsTrajectoryOn (fun _ => ()) x I) :
    ∀ t ∈ I, HasDerivWithinAt (fun τ => E (x τ)) (-‖∇ E (x t)‖ ^ 2) I t := by
  intro t ht
  -- the chain rule along the classical solution, with `DE(y)(-∇E(y)) = -‖∇E(y)‖²`
  have h := ((hE.differentiable one_ne_zero) (x t)).hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_of_isTrajectoryOn hF hE hI hx t ht)
  rw [fderiv_apply_neg_gradient] at h
  exact h

/-! ## Convexity and contractivity -/

omit [CompleteSpace X] in
/-- A time-invariant system `ẋ = f(x)` is infinitesimally contracting with rate `c` on `C` exactly
when `osL(f) ≤ -c` on `C`. -/
private lemma isInfinitesimallyContractingOn_iff_oneSidedLipschitz_le {f : X → X} {c : ℝ}
    (hF : ∀ t x, s.F t x () = f x) :
    s.IsInfinitesimallyContractingOn (fun _ => ()) C c ↔
      oneSidedLipschitz C f ≤ ((-c : ℝ) : EReal) := by
  refine ⟨fun h => ?_, ContinuousSystem.isInfinitesimallyContractingOn_of_oneSidedLipschitz_le hF⟩
  -- the field is `f` at every time, and the bound holds at some time
  obtain ⟨t, ht⟩ := h.exists
  rwa [ContinuousSystem.vectorField_eq_of_timeInvariant hF] at ht

/-- **Convex costs give nonexpansive gradient flows**: for `E` differentiable at every point of a
convex set `C`, `E` is convex on `C` if and only if the gradient flow `ẋ = -∇E(x)`
is infinitesimally nonexpansive on `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.5 (i). -/
@[blueprint "ctds:cor:convexity-contractivity:i"
  (title := "Convexity and nonexpansivity of the gradient flow")
  (statement := /-- Let $C \subseteq X$ be convex and $\mathcal{E}$ differentiable at every
    point of $C$.  Then $\mathcal{E}$ is convex on $C$ if and only if the gradient flow
    $\dot x = -\nabla \mathcal{E}(x)$ is infinitesimally nonexpansive on $C$
    (\cref{def:continuousSystem-isInfinitesimallyContractingOn} with rate $0$):
    $\operatorname{osL}(-\nabla \mathcal{E}) \le 0$ on $C$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~8.5~(i). -/)
  (proof := /-- The case $c = 0$ of \cref{ctds:cor:convexity-contractivity:iii}: a
    $0$-strongly convex function is a convex function. -/)]
theorem convexOn_iff_isInfinitesimallyContractingOn
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hC : Convex ℝ C)
    (hE : ∀ x ∈ C, DifferentiableAt ℝ E x) :
    ConvexOn ℝ C E ↔ s.IsInfinitesimallyContractingOn (fun _ => ()) C 0 := by
  rw [← strongConvexOn_zero, strongConvexOn_iff_oneSidedLipschitz_neg_gradient_le hC hE,
    isInfinitesimallyContractingOn_iff_oneSidedLipschitz_le hF]

/-- **Strictly convex costs give strictly contracting gradient flows**: for `E` differentiable
at every point of a convex set `C`, `E` is strictly convex on `C` if and only if the gradient flow
`ẋ = -∇E(x)` is strictly infinitesimally contracting on `C`, that is,
`⟪∇E(x) - ∇E(y), x - y⟫ > 0` for distinct `x, y ∈ C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.5 (ii). -/
@[blueprint "ctds:cor:convexity-contractivity:ii"
  (title := "Strict convexity and strict contractivity of the gradient flow")
  (statement := /-- Let $C \subseteq X$ be convex and $\mathcal{E}$ differentiable at every
    point of $C$.  Then $\mathcal{E}$ is strictly convex on $C$ if and only if the gradient flow
    $\dot x = -\nabla \mathcal{E}(x)$ is strictly infinitesimally contracting on $C$
    (\cref{ctds:fact:strong-contractivity:strict}):
    $\langle \nabla \mathcal{E}(x) - \nabla \mathcal{E}(y), x - y \rangle > 0$ for all distinct
    $x, y \in C$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~8.5~(ii). -/)
  (proof := /-- The norm of $X$ is differentiable away from $0$ and its pairing is the inner
    product, so strict infinitesimal contractivity of $-\nabla \mathcal{E}$
    (\cref{ctds:fact:strong-contractivity:strict}) is the strict monotonicity
    $\langle \nabla \mathcal{E}(x) - \nabla \mathcal{E}(y), x - y \rangle > 0$ for $x \ne y$ in
    $C$, which is strict convexity (\cref{thm:strictConvexOn-iff-inner-gradient-sub-pos}). -/)]
theorem strictConvexOn_iff_isStrictlyInfinitesimallyContractingOn
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hC : Convex ℝ C)
    (hE : ∀ x ∈ C, DifferentiableAt ℝ E x) :
    StrictConvexOn ℝ C E ↔ s.IsStrictlyInfinitesimallyContractingOn (fun _ => ()) C := by
  -- the pairing of the inner-product norm is the inner product, and the field is `-∇E`
  simp only [ContinuousSystem.IsStrictlyInfinitesimallyContractingOn,
    RegularPairing.normPairing_eq_inner, ContinuousSystem.vectorField_eq_of_timeInvariant hF,
    neg_sub_neg, strictConvexOn_iff_inner_gradient_sub_pos hC hE, inner_sub_left, sub_neg,
    sub_pos]
  exact ⟨fun h => ⟨fun x hx => differentiableAt_id.norm ℝ hx, fun _ => h⟩, fun h => h.2 0⟩

/-- **Strongly convex costs give strongly contracting gradient flows**: for `E` differentiable
at every point of a convex set `C` and every real `c`, `E` is `c`-strongly convex on `C`
if and only if the gradient flow `ẋ = -∇E(x)` is infinitesimally contracting with rate `c` on
`C`, that is, `osL(-∇E) ≤ -c` on `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.5 (iii). -/
@[blueprint "ctds:cor:convexity-contractivity:iii"
  (title := "Strong convexity and strong contractivity of the gradient flow")
  (statement := /-- Let $C \subseteq X$ be convex, $\mathcal{E}$ differentiable at every point of
    $C$, and $c \in \mathbb{R}$.  Then $\mathcal{E}$ is $c$-strongly convex on $C$
    if and only if the gradient flow $\dot x = -\nabla \mathcal{E}(x)$ is infinitesimally
    contracting with rate $c$ on $C$ (\cref{def:continuousSystem-isInfinitesimallyContractingOn}):
    $\operatorname{osL}(-\nabla \mathcal{E}) \le -c$ on $C$.  For $c > 0$ this is strong
    infinitesimal contractivity.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~8.5~(iii). -/)
  (proof := /-- The vector field is $-\nabla \mathcal{E}$ at every time, so the right-hand side is
    $\operatorname{osL}(-\nabla \mathcal{E}) \le -c$ on $C$
    (\cref{lem:continuousSystem-isInfinitesimallyContractingOn-of-oneSidedLipschitz-le}), which is
    $c$-strong convexity on $C$ (\cref{ctds:lemma:convexity+Demidovich:C1-iff-C4:osL}). -/)]
theorem strongConvexOn_iff_isInfinitesimallyContractingOn {c : ℝ}
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hC : Convex ℝ C)
    (hE : ∀ x ∈ C, DifferentiableAt ℝ E x) :
    StrongConvexOn C c E ↔ s.IsInfinitesimallyContractingOn (fun _ => ()) C c := by
  rw [strongConvexOn_iff_oneSidedLipschitz_neg_gradient_le hC hE,
    isInfinitesimallyContractingOn_iff_oneSidedLipschitz_le hF]

/-! ## Convex gradient flows -/

/-- The negative gradient flow of a differentiable convex cost is infinitesimally nonexpansive:
`osL(-∇E) ≤ 0` (`convexOn_iff_isInfinitesimallyContractingOn`). -/
private lemma oneSidedLipschitz_neg_gradient_nonpos
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hE : Differentiable ℝ E)
    (hconv : ConvexOn ℝ univ E) :
    oneSidedLipschitz univ (fun y => -∇ E y) ≤ 0 := by
  simpa using (isInfinitesimallyContractingOn_iff_oneSidedLipschitz_le hF).1
    ((convexOn_iff_isInfinitesimallyContractingOn hF convex_univ fun x _ => hE x).1 hconv)

/-- **Convex gradient flows are forward complete**: for a continuously differentiable convex `E`
on a finite-dimensional space, every solution of `ẋ = -∇E(x)` extends to `[t₀, ∞)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.6. -/
@[blueprint "ctds:thm:convex-gradient-convergence:forward-complete"
  (title := "Convex gradient flows are forward complete")
  (statement := /-- Let $X$ be finite-dimensional and $\mathcal{E} : X \to \mathbb{R}$
    continuously differentiable and convex.  The gradient flow
    $\dot x = -\nabla \mathcal{E}(x)$ is forward complete
    (\cref{def:continuousSystem-isForwardComplete}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~8.6. -/)
  (proof := /-- By \cref{ctds:cor:convexity-contractivity:i}, $-\nabla \mathcal{E}$ is
    continuous and infinitesimally nonexpansive, so solutions exist and extend to
    $[t_0, \infty)$ (\cref{ctds:thm:osL-well-posedness:iii:exists}). -/)]
theorem isForwardComplete [FiniteDimensional ℝ X]
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hE : ContDiff ℝ 1 E)
    (hconv : ConvexOn ℝ univ E) :
    s.IsForwardComplete (fun _ => ()) := by
  -- `-∇E` is continuous and `osL(-∇E) ≤ 0` at every time
  have hosL : ∀ t, oneSidedLipschitz univ (s.vectorField (fun _ => ()) t) ≤ ((0 : ℝ) : EReal) :=
    fun t => by
      rw [ContinuousSystem.vectorField_eq_of_timeInvariant hF]
      exact_mod_cast oneSidedLipschitz_neg_gradient_nonpos hF (hE.differentiable one_ne_zero) hconv
  -- from time `0`: a solution on `[0, ∞)` from `x(0)` exists, and agrees with `x` on `[0, t₁]`
  have h0 : s.IsForwardCompleteOn (fun _ => ()) 0 univ := by
    intro t₁ x _ hx _
    obtain ⟨y, hy, hy₀⟩ := ContinuousSystem.exists_isTrajectoryOn_Ici_of_oneSidedLipschitz_le
      (b := fun _ => 0) (ContinuousSystem.continuous_uncurry_vectorField_of_timeInvariant hF
        (hE.gradient (m := 0) le_rfl).continuous.neg).continuousOn continuousOn_const
      (fun t _ => hosL t) le_rfl (x 0)
    exact ⟨y, hy, ContinuousSystem.IsTrajectoryOn.eqOn_of_oneSidedLipschitz_le
      (p := RegularPairing.ofNorm X) (b := fun _ => 0) continuousOn_const (fun r _ => hosL r)
      (hy.mono Icc_subset_Ici_self) hx hy₀⟩
  -- the field does not depend on time, so the same holds from every initial time
  exact fun t₀ => h0.of_zero hF t₀

/-- **The distance between two solutions of a convex gradient flow is nonincreasing.**

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.6. -/
@[blueprint "ctds:thm:convex-gradient-convergence:distance"
  (title := "Distances between solutions of a convex gradient flow do not increase")
  (statement := /-- Let $\mathcal{E} : X \to \mathbb{R}$ be differentiable and convex.  Any two
    trajectories $x, y$ of $\dot x = -\nabla \mathcal{E}(x)$ on $[t_0, t_1]$
    (\cref{def:continuousSystem-isTrajectoryOn}) have nonincreasing distance
    $t \mapsto \|x(t) - y(t)\|$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~8.6. -/)
  (proof := /-- The flow is infinitesimally nonexpansive
    (\cref{ctds:cor:convexity-contractivity:i}), and \cref{ctds:thm:monotonicity:i} applies. -/)]
theorem antitoneOn_norm_sub {x y : ℝ → X} {t₀ t₁ : ℝ}
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hE : Differentiable ℝ E)
    (hconv : ConvexOn ℝ univ E)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ t₁))
    (hy : s.IsTrajectoryOn (fun _ => ()) y (Icc t₀ t₁)) :
    AntitoneOn (fun t => ‖x t - y t‖) (Icc t₀ t₁) := by
  -- the flow is infinitesimally nonexpansive
  exact ((convexOn_iff_isInfinitesimallyContractingOn hF convex_univ fun x _ => hE x).1
    hconv).antitoneOn_norm_sub hx hy (mapsTo_univ _ _) (mapsTo_univ _ _)

/-- **The speed of a convex gradient flow is nonincreasing**: `t ↦ ‖∇E(x(t))‖` is
nonincreasing along every trajectory.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.6. -/
@[blueprint "ctds:thm:convex-gradient-convergence:speed"
  (title := "The speed of a convex gradient flow does not increase")
  (statement := /-- Let $\mathcal{E} : X \to \mathbb{R}$ be continuously differentiable and
    convex.  Along every trajectory $x$ of $\dot x = -\nabla \mathcal{E}(x)$ on $[t_0, t_1]$,
    the speed $t \mapsto \|\nabla \mathcal{E}(x(t))\|$ is nonincreasing.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~8.6. -/)
  (proof := /-- $-\nabla \mathcal{E}$ is continuous and $\operatorname{osL}(-\nabla \mathcal{E})
    \le 0$ (\cref{ctds:cor:convexity-contractivity:i}), so \cref{ctds:thm:monotonicity:ii}
    applies with the speed $\|{-\nabla \mathcal{E}}\| = \|\nabla \mathcal{E}\|$. -/)]
theorem antitoneOn_norm_gradient {x : ℝ → X} {t₀ t₁ : ℝ}
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hE : ContDiff ℝ 1 E)
    (hconv : ConvexOn ℝ univ E)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ t₁)) :
    AntitoneOn (fun t => ‖∇ E (x t)‖) (Icc t₀ t₁) := by
  -- the speed `‖-∇E‖` of the continuous, nonexpansive field
  simpa using ContinuousSystem.IsTrajectoryOn.antitoneOn_norm_apply_of_oneSidedLipschitz_nonpos hF
    (hE.gradient (m := 0) le_rfl).continuous.neg.continuousOn
    (oneSidedLipschitz_neg_gradient_nonpos hF (hE.differentiable one_ne_zero) hconv) hx
    (mapsTo_univ _ _)

/-- **Without a minimizer every trajectory is unbounded**: if the continuously differentiable
convex `E` on a finite-dimensional space has no minimizer, every trajectory of `ẋ = -∇E(x)` on
`[t₀, ∞)` is unbounded.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.6 (i). -/
@[blueprint "ctds:thm:convex-gradient-convergence:i"
  (title := "Convex gradient flows without a minimizer have unbounded trajectories")
  (statement := /-- Let $X$ be finite-dimensional and $\mathcal{E} : X \to \mathbb{R}$
    continuously differentiable and convex.  If $\mathcal{E}$ has no minimizer, every trajectory
    $x$ of $\dot x = -\nabla \mathcal{E}(x)$ on $[t_0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}) is unbounded.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.6~(i). -/)
  (proof := /-- The equilibria of $-\nabla \mathcal{E}$ are the zeros of $\nabla \mathcal{E}$,
    which are the minimizers of the convex $\mathcal{E}$
    (\cref{thm:convexOn-isMinOn-iff-gradient-eq-zero}); there are none.  The flow is
    infinitesimally nonexpansive on $X$ (\cref{ctds:cor:convexity-contractivity:i}), $X$ is
    closed, convex and forward invariant, and solutions are forward complete
    (\cref{ctds:thm:convex-gradient-convergence:forward-complete}), so the Dichotomy Theorem
    (\cref{ctds:thm:dichotomy:C1}) applies. -/)]
theorem not_isBounded_image [FiniteDimensional ℝ X] {x : ℝ → X} {t₀ : ℝ}
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hE : ContDiff ℝ 1 E)
    (hconv : ConvexOn ℝ univ E)
    (hmin : ∀ y, ¬ IsMinOn E univ y)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici t₀)) :
    ¬ Bornology.IsBounded (x '' Ici t₀) := by
  -- the equilibria, the zeros of `∇E`, are the minimizers: there are none
  refine ContinuousSystem.IsTrajectoryOn.not_isBounded_image_of_equilibria_eq_empty hF isOpen_univ
    (hE.gradient (m := 0) le_rfl).continuous.neg.continuousOn subset_rfl
    (oneSidedLipschitz_neg_gradient_nonpos hF (hE.differentiable one_ne_zero) hconv) isClosed_univ
    convex_univ (fun _ _ _ _ _ _ _ => mem_univ _) (isForwardComplete hF hE hconv 0)
    (eq_empty_of_forall_notMem fun y ⟨_, hy⟩ => hmin y ?_) hx (mem_univ _)
  exact (hconv.isMinOn_iff_gradient_eq_zero (by simp) (hE.differentiable one_ne_zero y)).2
    (neg_eq_zero.1 hy)

/-- At a minimizer in the interior of `C` the gradient vanishes. -/
private lemma gradient_eq_zero_of_isMinOn {xstar : X} (hC_open : IsOpen C) (hxstar : xstar ∈ C)
    (hmin : IsMinOn E C xstar) :
    ∇ E xstar = 0 := by
  simp [gradient, (hmin.isLocalMin (hC_open.mem_nhds hxstar)).fderiv_eq_zero]

/-- **With a minimizer every trajectory converges to a minimizer**: if the continuously
differentiable convex `E` on a finite-dimensional space attains its minimum, every trajectory of
`ẋ = -∇E(x)` on `[t₀, ∞)` converges to a minimizer.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.6 (ii). -/
@[blueprint "ctds:thm:convex-gradient-convergence:ii"
  (title := "Convex gradient flows with a minimizer converge to a minimizer")
  (statement := /-- Let $X$ be finite-dimensional and $\mathcal{E} : X \to \mathbb{R}$
    continuously differentiable and convex, with a minimizer $x^\star$.  Every trajectory $x$ of
    $\dot x = -\nabla \mathcal{E}(x)$ on $[t_0, \infty)$ converges to a minimizer
    $x^\infty$ of $\mathcal{E}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.6~(ii). -/)
  (proof := /-- The minimizer is an equilibrium, so $x$ is bounded
    (\cref{ctds:thm:dichotomy:C2}, the flow being nonexpansive by
    \cref{ctds:cor:convexity-contractivity:i}).  Fix $t \ge t_0$.  The speed is
    nonincreasing (\cref{ctds:thm:convex-gradient-convergence:speed}), so by the dissipation
    identity (\cref{lem:gradientFlow-dissipation}) $\tau \mapsto \mathcal{E}(x(\tau)) + \tau
    \|\nabla \mathcal{E}(x(t))\|^2$ has derivative $-\|\nabla \mathcal{E}(x(\tau))\|^2 +
    \|\nabla \mathcal{E}(x(t))\|^2 \le 0$ on $[t_0, t]$.  Hence
    $(t - t_0) \|\nabla \mathcal{E}(x(t))\|^2 \le \mathcal{E}(x(t_0)) - \mathcal{E}(x(t)) \le
    \mathcal{E}(x(t_0)) - \mathcal{E}(x^\star)$, and $\nabla \mathcal{E}(x(t)) \to 0$.
    Boundedness in finite dimension gives an accumulation point $x^\infty$ of $x(t)$ as
    $t \to \infty$; by continuity $\nabla \mathcal{E}(x^\infty) = 0$, so $x^\infty$ is a
    minimizer (\cref{thm:convexOn-isMinOn-iff-gradient-eq-zero}) and an equilibrium.  The
    distance $\|x(t) - x^\infty\|$ is nonincreasing
    (\cref{ctds:thm:convex-gradient-convergence:distance}, applied to $x$ and the constant
    trajectory at $x^\infty$) and tends to $0$ along a sequence, hence $x(t) \to x^\infty$. -/)]
theorem exists_isMinOn_tendsto [FiniteDimensional ℝ X] {x : ℝ → X} {t₀ : ℝ} {xstar : X}
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hE : ContDiff ℝ 1 E)
    (hconv : ConvexOn ℝ univ E)
    (hxstar : IsMinOn E univ xstar)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici t₀)) :
    ∃ xinf, IsMinOn E univ xinf ∧ Tendsto x atTop (𝓝 xinf) := by
  have hd := hE.differentiable one_ne_zero
  have hg := (hE.gradient (m := 0) le_rfl).continuous
  -- `x⋆` is an equilibrium, so `x` is bounded
  have h0 := gradient_eq_zero_of_isMinOn isOpen_univ (mem_univ xstar) hxstar
  have hbdd := ContinuousSystem.IsTrajectoryOn.isBounded_image_of_equilibria_nonempty hF
    (oneSidedLipschitz_neg_gradient_nonpos hF hd hconv) (fun _ _ _ _ _ _ _ => mem_univ _)
    ⟨xstar, mem_univ _, by simp [h0]⟩ hx (mem_univ _)
  -- for `t ≥ t₀`, `(t - t₀) ‖∇E(x(t))‖² ≤ E(x(t₀)) - E(x⋆)`: by the dissipation identity and the
  -- nonincreasing speed, `τ ↦ E(x(τ)) + τ ‖∇E(x(t))‖²` is nonincreasing on `[t₀, t]`
  have hdiss := hasDerivWithinAt_comp_trajectory hF hE ordConnected_Ici hx
  have hbound : ∀ t ∈ Ici t₀, (t - t₀) * ‖∇ E (x t)‖ ^ 2 ≤ E (x t₀) - E xstar := by
    intro t ht
    have hk : AntitoneOn (fun τ => E (x τ) + τ * ‖∇ E (x t)‖ ^ 2) (Icc t₀ t) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (((hE.continuous.comp_continuousOn (hx.continuousOn ordConnected_Ici)).mono
          Icc_subset_Ici_self).add (continuousOn_id.mul continuousOn_const))
        (fun τ hτ => (((hdiss τ (Icc_subset_Ici_self (interior_subset hτ))).mono
          (interior_subset.trans Icc_subset_Ici_self)).add
            ((hasDerivWithinAt_id τ _).mul_const _))) fun τ hτ => ?_
      rw [interior_Icc] at hτ
      have hW := antitoneOn_norm_gradient hF hE hconv
        (hx.mono (Icc_subset_Ici_self : Icc t₀ t ⊆ Ici t₀)) ⟨hτ.1.le, hτ.2.le⟩
        (right_mem_Icc.2 ht) hτ.2.le
      nlinarith [norm_nonneg (∇ E (x t))]
    have := hk (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
    have hmin : E xstar ≤ E (x t) := hxstar (mem_univ _)
    simp only at this
    nlinarith
  -- so the speed tends to `0`
  have hW : Tendsto (fun t => ‖∇ E (x t)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => by positivity) ?_
      ((tendsto_const_nhds (x := E (x t₀) - E xstar)).div_atTop
        (tendsto_atTop_add_const_right _ (-t₀) tendsto_id))
    filter_upwards [eventually_gt_atTop t₀] with t ht
    rw [le_div_iff₀ (by simp; linarith), mul_comm]
    simpa [sub_eq_add_neg] using hbound t ht.le
  -- an ω-limit point `q` of the bounded trajectory has `∇E(q) = 0`: a minimizer and an equilibrium
  obtain ⟨q, hq⟩ := nonempty_omegaLimitSet_of_isBounded hbdd
  have hq0 : ∇ E q = 0 := by
    simpa using eq_of_tendsto_of_mem_omegaLimitSet (g := fun y => ‖∇ E y‖ ^ 2)
      (hg.norm.pow 2).continuousAt hW hq
  refine ⟨q, (hconv.isMinOn_iff_gradient_eq_zero (by simp) (hd q)).2 hq0,
    tendsto_iff_dist_tendsto_zero.2 ?_⟩
  -- `‖x(t) - q‖` does not increase and is frequently small, so it tends to `0`
  have h := tendsto_infDist_of_antitoneOn (S := {q}) (t₀ := t₀) (fun a ha b hb hab => by
    simpa [infDist_singleton, dist_eq_norm] using antitoneOn_norm_sub hF hd hconv
      (hx.mono (Icc_subset_Ici_self : Icc t₀ b ⊆ Ici t₀))
      (ContinuousSystem.isTrajectoryOn_const fun t => by simp [hF, hq0]) ⟨ha, hab⟩
      (right_mem_Icc.2 ((mem_Ici.1 ha).trans hab)) hab) ⟨q, hq, rfl⟩
  simpa [infDist_singleton] using h

/-- Along a trajectory of a convex gradient flow on `[0, ∞)` with a minimizer `x⋆`, for `t ≥ 0`
and `c` a lower bound of `‖∇E(x(τ))‖²` on `[0, t]`:
`t (E(x(t)) - E(x⋆)) + ‖x(t) - x⋆‖²/2 + t²/2 c ≤ ‖x(0) - x⋆‖²/2`.  The auxiliary function
`τ ↦ τ (E(x(τ)) - E(x⋆)) + ‖x(τ) - x⋆‖²/2 + τ²/2 c` is nonincreasing on `[0, t]`. -/
private lemma mul_optimalityGap_add_le {x : ℝ → X} {xstar : X} {t c : ℝ}
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hE : ContDiff ℝ 1 E)
    (hconv : ConvexOn ℝ univ E)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (ht : 0 ≤ t)
    (hc : ∀ τ ∈ Icc 0 t, c ≤ ‖∇ E (x τ)‖ ^ 2) :
    t * (E (x t) - E xstar) + ‖x t - xstar‖ ^ 2 / 2 + t ^ 2 / 2 * c ≤ ‖x 0 - xstar‖ ^ 2 / 2 := by
  have hdiss := hasDerivWithinAt_comp_trajectory hF hE ordConnected_Ici hx
  have hxd := hasDerivWithinAt_of_isTrajectoryOn hF hE ordConnected_Ici hx
  have hsub : interior (Icc 0 t) ⊆ Ici 0 := interior_subset.trans Icc_subset_Ici_self
  have hΦ : AntitoneOn (fun τ => τ * (E (x τ) - E xstar) + ‖x τ - xstar‖ ^ 2 / 2 +
      τ * τ * (c / 2)) (Icc 0 t) := by
    have hxc := (hx.continuousOn ordConnected_Ici).mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (((continuousOn_id.mul ((hE.continuous.comp_continuousOn hxc).sub continuousOn_const)).add
        (((hxc.sub continuousOn_const).norm.pow 2).div_const 2)).add
          ((continuousOn_id.mul continuousOn_id).mul continuousOn_const))
      (fun τ hτ => ((((hasDerivWithinAt_id τ _).mul ((hdiss τ (hsub hτ)).sub_const _)).add
        (((hxd τ (hsub hτ)).sub_const xstar).norm_sq.div_const 2)).add
          (((hasDerivWithinAt_id τ _).mul (hasDerivWithinAt_id τ _)).mul_const _)).mono hsub)
      fun τ hτ => ?_
    rw [interior_Icc] at hτ
    -- the first-order convexity inequality at `x(τ)` towards `x⋆`, and `c ≤ ‖∇E(x(τ))‖²`
    have h1 := hconv.add_inner_gradient_le (mem_univ (x τ)) (hE.differentiable one_ne_zero _)
      (mem_univ xstar)
    have h2 : ⟪x τ - xstar, -∇ E (x τ)⟫ = ⟪∇ E (x τ), xstar - x τ⟫ := by
      rw [inner_neg_right, ← inner_neg_left, neg_sub, real_inner_comm]
    have h3 := hc τ ⟨hτ.1.le, hτ.2.le⟩
    simp only [id, h2]
    nlinarith [hτ.1]
  have := hΦ (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
  simp only at this
  nlinarith

/-- **The optimality gap of a convex gradient flow decays like `1/t`**: for every point `x⋆`,
in particular every minimizer, every trajectory on `[0, ∞)` satisfies
`E(x(t)) - E(x⋆) ≤ ‖x(0) - x⋆‖² / (2t)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.6 (ii),
equation (8.2). -/
@[blueprint "ctds:thm:convex-gradient-convergence:ii:rate"
  (title := "The optimality gap of a convex gradient flow")
  (statement := /-- Let $\mathcal{E} : X \to \mathbb{R}$ be continuously differentiable and
    convex, and let $x^\star \in X$.  Every trajectory $x$ of
    $\dot x = -\nabla \mathcal{E}(x)$ on $[0, \infty)$ satisfies, for $t > 0$,
    \[ \mathcal{E}\bigl(x(t)\bigr) - \mathcal{E}(x^\star) \le \frac{\|x(0) - x^\star\|^2}{2t}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.6~(ii), equation~(8.2). -/)
  (proof := /-- Let $V(\tau) = \frac12 \|x(\tau) - x^\star\|^2$ and
    $W(\tau) = \|\nabla \mathcal{E}(x(\tau))\|^2$.  By the first-order convexity inequality
    (\cref{ctds:lemma:convexity+Demidovich:C1-iff-C3} with $\nu = 0$),
    $\dot V(\tau) = -\langle \nabla \mathcal{E}(x(\tau)), x(\tau) - x^\star \rangle
    \le -(\mathcal{E}(x(\tau)) - \mathcal{E}(x^\star))$, and by the dissipation identity
    (\cref{lem:gradientFlow-dissipation}) $\frac{d}{d\tau} \mathcal{E}(x(\tau)) = -W(\tau)$.
    Hence $\tau (\mathcal{E}(x(\tau)) - \mathcal{E}(x^\star)) + V(\tau)$ has derivative at most
    $-\tau W(\tau) \le 0$, so it is nonincreasing on $[0, t]$:
    $t (\mathcal{E}(x(t)) - \mathcal{E}(x^\star)) + V(t) \le V(0)$, and $V(t) \ge 0$. -/)]
theorem optimalityGap_le {x : ℝ → X} {xstar : X} {t : ℝ}
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hE : ContDiff ℝ 1 E)
    (hconv : ConvexOn ℝ univ E)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (ht : 0 < t) :
    E (x t) - E xstar ≤ ‖x 0 - xstar‖ ^ 2 / (2 * t) := by
  have h := mul_optimalityGap_add_le (xstar := xstar) (c := 0) hF hE hconv hx ht.le
    fun τ _ => by positivity
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖x t - xstar‖]

/-- **The speed of a convex gradient flow decays like `1/t`**: for every minimizer `x⋆`, every
trajectory on `[0, ∞)` satisfies `‖∇E(x(t))‖ ≤ ‖x(0) - x⋆‖ / t`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.6 (ii),
equation (8.3). -/
@[blueprint "ctds:thm:convex-gradient-convergence:ii:speed-rate"
  (title := "The speed decay of a convex gradient flow")
  (statement := /-- Let $\mathcal{E} : X \to \mathbb{R}$ be continuously differentiable and
    convex, and let $x^\star$ be a minimizer.  Every trajectory $x$ of
    $\dot x = -\nabla \mathcal{E}(x)$ on $[0, \infty)$ satisfies, for $t > 0$,
    \[ \bigl\|\nabla \mathcal{E}\bigl(x(t)\bigr)\bigr\| \le \frac{\|x(0) - x^\star\|}{t}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.6~(ii), equation~(8.3). -/)
  (proof := /-- With $V$, $W$ as in \cref{ctds:thm:convex-gradient-convergence:ii:rate},
    the speed is nonincreasing (\cref{ctds:thm:convex-gradient-convergence:speed}), so
    $W(t) \le W(\tau)$ for $\tau \in [0, t]$, and
    $\tau (\mathcal{E}(x(\tau)) - \mathcal{E}^\star) + V(\tau) + \frac{\tau^2}{2} W(t)$ has
    derivative at most $-\tau W(\tau) + \tau W(t) \le 0$ on $[0, t]$.  Hence
    $t (\mathcal{E}(x(t)) - \mathcal{E}^\star) + V(t) + \frac{t^2}{2} W(t) \le V(0)$; the first
    two terms are nonnegative, so $\frac{t^2}{2} W(t) \le \frac12 \|x(0) - x^\star\|^2$. -/)]
theorem norm_gradient_le_div {x : ℝ → X} {xstar : X} {t : ℝ}
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hE : ContDiff ℝ 1 E)
    (hconv : ConvexOn ℝ univ E)
    (hxstar : IsMinOn E univ xstar)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (ht : 0 < t) :
    ‖∇ E (x t)‖ ≤ ‖x 0 - xstar‖ / t := by
  -- the speed is nonincreasing, so `‖∇E(x(t))‖² ≤ ‖∇E(x(τ))‖²` on `[0, t]`
  have h := mul_optimalityGap_add_le (xstar := xstar) (c := ‖∇ E (x t)‖ ^ 2) hF hE hconv hx ht.le
    fun τ hτ => pow_le_pow_left₀ (norm_nonneg _) (antitoneOn_norm_gradient hF hE hconv
      (hx.mono Icc_subset_Ici_self) hτ (right_mem_Icc.2 ht.le) hτ.2) 2
  have hmin : E xstar ≤ E (x t) := hxstar (mem_univ _)
  rw [le_div_iff₀ ht, ← pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero]
  nlinarith [sq_nonneg ‖x t - xstar‖]

/-! ## Stability of the minimizers -/

/-- **Every minimizer of a convex cost is a stable equilibrium of its gradient flow.**

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remarks 8.7 (i). -/
@[blueprint "ctds:rem:convex-gradient-convergence:i:stable"
  (title := "Minimizers of a convex cost are stable")
  (statement := /-- Let $\mathcal{E} : X \to \mathbb{R}$ be differentiable and convex.  Every
    minimizer $x^\star$ of $\mathcal{E}$ is a stable equilibrium of
    $\dot x = -\nabla \mathcal{E}(x)$ (\cref{def:continuousSystem-stable}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remarks~8.7~(i). -/)
  (proof := /-- $\nabla \mathcal{E}(x^\star) = 0$
    (\cref{thm:convexOn-isMinOn-iff-gradient-eq-zero}), the flow is nonexpansive on $X$
    (\cref{ctds:cor:convexity-contractivity:i}), and $X$ is forward invariant, so
    \cref{ctds:thm:monotonicity:iii:stable} applies. -/)]
theorem stable_of_isMinOn {xstar : X}
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hE : Differentiable ℝ E)
    (hconv : ConvexOn ℝ univ E)
    (hxstar : IsMinOn E univ xstar) :
    s.Stable xstar := by
  -- `x⋆` is an equilibrium of the nonexpansive flow, on the forward invariant set `X`
  have h0 := gradient_eq_zero_of_isMinOn isOpen_univ (mem_univ xstar) hxstar
  exact ContinuousSystem.stableOn_of_oneSidedLipschitz_nonpos hF
    (oneSidedLipschitz_neg_gradient_nonpos hF hE hconv) (fun _ _ _ _ _ _ _ => mem_univ _)
    (mem_univ _) (by simp [h0])

/-- **The distance to a minimizer is a weak Lyapunov function** of a convex gradient flow.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remarks 8.7 (i). -/
@[blueprint "ctds:rem:convex-gradient-convergence:i:weak-lyapunov-error"
  (title := "The distance to a minimizer is a weak Lyapunov function")
  (statement := /-- Let $\mathcal{E} : X \to \mathbb{R}$ be differentiable and convex with a
    minimizer $x^\star$.  Then $x \mapsto \|x - x^\star\|$ is a weak Lyapunov function for
    $\{x^\star\}$ within $X$
    (\cref{ctds:sec:weakly-contracting:intro:weak-lyapunov}) for
    $\dot x = -\nabla \mathcal{E}(x)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remarks~8.7~(i). -/)
  (proof := /-- $x^\star$ is an equilibrium and the flow is nonexpansive
    (\cref{ctds:cor:convexity-contractivity:i}), so
    \cref{ctds:thm:monotonicity:iii:weak-lyapunov-error} applies. -/)]
theorem isWeakLyapunovFunctionOn_norm_sub {xstar : X}
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hE : Differentiable ℝ E)
    (hconv : ConvexOn ℝ univ E)
    (hxstar : IsMinOn E univ xstar) :
    s.IsWeakLyapunovFunctionOn (fun x => ‖x - xstar‖) {xstar} univ := by
  have h0 := gradient_eq_zero_of_isMinOn isOpen_univ (mem_univ xstar) hxstar
  exact ContinuousSystem.isWeakLyapunovFunctionOn_norm_sub_of_oneSidedLipschitz_nonpos hF
    (oneSidedLipschitz_neg_gradient_nonpos hF hE hconv) (mem_univ _) (by simp [h0])

/-- The equilibria of a convex gradient flow are the minimizers. -/
private lemma setOf_neg_gradient_eq_zero (hE : Differentiable ℝ E) (hconv : ConvexOn ℝ univ E) :
    {z ∈ univ | -∇ E z = 0} = {y | IsMinOn E univ y} := by
  ext y
  simp [hconv.isMinOn_iff_gradient_eq_zero (by simp) (hE y)]

/-- **The distance to the set of minimizers is a weak Lyapunov function** of a convex gradient
flow with a minimizer.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remarks 8.7 (i). -/
@[blueprint "ctds:rem:convex-gradient-convergence:i:weak-lyapunov-distance"
  (title := "The distance to the minimizers is a weak Lyapunov function")
  (statement := /-- Let $\mathcal{E} : X \to \mathbb{R}$ be continuously differentiable and
    convex with a minimizer.  Then $x \mapsto \operatorname{dist}(x, \operatorname{argmin}
    \mathcal{E})$ is a weak Lyapunov function for $\operatorname{argmin} \mathcal{E}$ within $X$
    (\cref{ctds:sec:weakly-contracting:intro:weak-lyapunov}) for
    $\dot x = -\nabla \mathcal{E}(x)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remarks~8.7~(i). -/)
  (proof := /-- The equilibria of $-\nabla \mathcal{E}$ are the minimizers
    (\cref{thm:convexOn-isMinOn-iff-gradient-eq-zero}), a nonempty set; the flow is continuous
    and nonexpansive (\cref{ctds:cor:convexity-contractivity:i}), so
    \cref{ctds:thm:monotonicity:iii:weak-lyapunov-distance} applies. -/)]
theorem isWeakLyapunovFunctionOn_infDist {xstar : X}
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hE : ContDiff ℝ 1 E)
    (hconv : ConvexOn ℝ univ E)
    (hxstar : IsMinOn E univ xstar) :
    s.IsWeakLyapunovFunctionOn (fun x => infDist x {y | IsMinOn E univ y})
      {y | IsMinOn E univ y} univ := by
  -- the equilibria are the minimizers, a nonempty set
  have hd := hE.differentiable one_ne_zero
  rw [← setOf_neg_gradient_eq_zero hd hconv]
  exact ContinuousSystem.isWeakLyapunovFunctionOn_infDist_of_oneSidedLipschitz_nonpos hF
    (hE.gradient (m := 0) le_rfl).continuous.neg.continuousOn
    (oneSidedLipschitz_neg_gradient_nonpos hF hd hconv) (mem_univ xstar)
    (by simp [(hconv.isMinOn_iff_gradient_eq_zero (by simp) (hd xstar)).1 hxstar])

/-- **The speed is a weak Lyapunov function** of a convex gradient flow, for the set of
minimizers.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remarks 8.7 (i). -/
@[blueprint "ctds:rem:convex-gradient-convergence:i:weak-lyapunov-speed"
  (title := "The speed is a weak Lyapunov function")
  (statement := /-- Let $\mathcal{E} : X \to \mathbb{R}$ be continuously differentiable and
    convex.  Then $x \mapsto \|\nabla \mathcal{E}(x)\|$ is a weak Lyapunov function for
    $\operatorname{argmin} \mathcal{E}$ within $X$
    (\cref{ctds:sec:weakly-contracting:intro:weak-lyapunov}) for
    $\dot x = -\nabla \mathcal{E}(x)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remarks~8.7~(i). -/)
  (proof := /-- $\|\nabla \mathcal{E}\|$ is continuous and nonnegative, it vanishes exactly on the
    minimizers (\cref{thm:convexOn-isMinOn-iff-gradient-eq-zero}), and it is nonincreasing along
    trajectories (\cref{ctds:thm:convex-gradient-convergence:speed}). -/)]
theorem isWeakLyapunovFunctionOn_norm_gradient
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hE : ContDiff ℝ 1 E)
    (hconv : ConvexOn ℝ univ E) :
    s.IsWeakLyapunovFunctionOn (fun x => ‖∇ E x‖) {y | IsMinOn E univ y} univ := by
  have hd := hE.differentiable one_ne_zero
  refine ⟨(hE.gradient (m := 0) le_rfl).continuous.norm.continuousOn, fun _ _ => norm_nonneg _,
    ?_, fun t₀ _ t₁ x hx _ => antitoneOn_norm_gradient hF hE hconv hx⟩
  -- `‖∇E‖` vanishes exactly on the minimizers
  rw [← setOf_neg_gradient_eq_zero hd hconv]
  simp

/-- **A locally asymptotically stable minimizer is globally asymptotically stable**, for a
continuously differentiable convex cost on a finite-dimensional space.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remarks 8.7 (i). -/
@[blueprint "ctds:rem:convex-gradient-convergence:i:gas"
  (title := "A locally asymptotically stable minimizer is globally asymptotically stable")
  (statement := /-- Let $X$ be finite-dimensional and $\mathcal{E} : X \to \mathbb{R}$
    continuously differentiable and convex.  If a minimizer $x^\star$ is locally asymptotically
    stable for $\dot x = -\nabla \mathcal{E}(x)$
    (\cref{def:continuousSystem-locallyAsymptoticallyStable}), it is globally asymptotically
    stable (\cref{def:continuousSystem-globallyAsymptoticallyStable}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remarks~8.7~(i). -/)
  (proof := /-- The flow is nonexpansive (\cref{ctds:cor:convexity-contractivity:i}) and
    forward complete (\cref{ctds:thm:convex-gradient-convergence:forward-complete}), and
    $x^\star$ is an equilibrium, so \cref{ctds:thm:convergence:ii} applies with $C = X$. -/)]
theorem globallyAsymptoticallyStable_of_locallyAsymptoticallyStable [FiniteDimensional ℝ X]
    {xstar : X}
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hE : ContDiff ℝ 1 E)
    (hconv : ConvexOn ℝ univ E)
    (hxstar : IsMinOn E univ xstar)
    (hlas : s.LocallyAsymptoticallyStable xstar) :
    s.GloballyAsymptoticallyStable xstar := by
  -- a nonexpansive, forward complete flow with the equilibrium `x⋆`
  have h0 := gradient_eq_zero_of_isMinOn isOpen_univ (mem_univ xstar) hxstar
  exact ContinuousSystem.globallyAsymptoticallyStableOn_of_locallyAsymptoticallyStableOn hF
    (oneSidedLipschitz_neg_gradient_nonpos hF (hE.differentiable one_ne_zero) hconv) convex_univ
    (fun _ _ _ _ _ _ _ => mem_univ _) (isForwardComplete hF hE hconv 0) (mem_univ _)
    (by simp [h0]) hlas

/-- **A locally asymptotically stable minimizer is the only minimizer**, for a continuously
differentiable convex cost on a finite-dimensional space.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remarks 8.7 (i). -/
@[blueprint "ctds:rem:convex-gradient-convergence:i:unique"
  (title := "A locally asymptotically stable minimizer is unique")
  (statement := /-- Let $X$ be finite-dimensional and $\mathcal{E} : X \to \mathbb{R}$
    continuously differentiable and convex.  If a minimizer $x^\star$ is locally asymptotically
    stable for $\dot x = -\nabla \mathcal{E}(x)$
    (\cref{def:continuousSystem-locallyAsymptoticallyStable}), then
    $\operatorname{argmin} \mathcal{E} = \{x^\star\}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remarks~8.7~(i). -/)
  (proof := /-- $x^\star$ is globally asymptotically stable
    (\cref{ctds:rem:convex-gradient-convergence:i:gas}), so it is the only equilibrium
    (\cref{ctds:thm:convergence:ii:unique}); the equilibria are the minimizers
    (\cref{thm:convexOn-isMinOn-iff-gradient-eq-zero}). -/)]
theorem setOf_isMinOn_eq_singleton_of_locallyAsymptoticallyStable [FiniteDimensional ℝ X]
    {xstar : X}
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hE : ContDiff ℝ 1 E)
    (hconv : ConvexOn ℝ univ E)
    (hxstar : IsMinOn E univ xstar)
    (hlas : s.LocallyAsymptoticallyStable xstar) :
    {y | IsMinOn E univ y} = {xstar} := by
  -- `x⋆` is globally asymptotically stable, so it is the only equilibrium
  have h0 := gradient_eq_zero_of_isMinOn isOpen_univ (mem_univ xstar) hxstar
  rw [← setOf_neg_gradient_eq_zero (hE.differentiable one_ne_zero) hconv]
  exact ContinuousSystem.equilibria_eq_singleton_of_globallyAsymptoticallyStableOn hF
    (mem_univ _) (by simp [h0])
    (globallyAsymptoticallyStable_of_locallyAsymptoticallyStable hF hE hconv hxstar hlas)

/-- **The minimizer of a strictly convex cost is globally asymptotically stable** for its
gradient flow, on a finite-dimensional space.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remarks 8.7 (ii). -/
@[blueprint "ctds:fact:convex-gradient:slow"
  (title := "The minimizer of a strictly convex cost is globally asymptotically stable")
  (statement := /-- Let $X$ be finite-dimensional and $\mathcal{E} : X \to \mathbb{R}$
    continuously differentiable and strictly convex, with a minimizer $x^\star$.  Then
    $x^\star$ is globally asymptotically stable for $\dot x = -\nabla \mathcal{E}(x)$
    (\cref{def:continuousSystem-globallyAsymptoticallyStable}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remarks~8.7~(ii). -/)
  (proof := /-- $x^\star$ is the only minimizer (strict convexity).  It is stable
    (\cref{ctds:rem:convex-gradient-convergence:i:stable}), solutions are forward complete
    (\cref{ctds:thm:convex-gradient-convergence:forward-complete}), and every trajectory
    converges to a minimizer (\cref{ctds:thm:convex-gradient-convergence:ii}), which is
    $x^\star$. -/)]
theorem globallyAsymptoticallyStable_of_strictConvexOn [FiniteDimensional ℝ X] {xstar : X}
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hE : ContDiff ℝ 1 E)
    (hconv : StrictConvexOn ℝ univ E)
    (hxstar : IsMinOn E univ xstar) :
    s.GloballyAsymptoticallyStable xstar := by
  refine ⟨stable_of_isMinOn hF (hE.differentiable one_ne_zero) hconv.convexOn hxstar,
    fun t₀ _ => ⟨isForwardComplete hF hE hconv.convexOn t₀, fun x hx _ => ?_⟩⟩
  -- `x` converges to a minimizer, which is `x⋆`, the only one
  obtain ⟨xinf, hxinf, hlim⟩ := exists_isMinOn_tendsto hF hE hconv.convexOn hxstar hx
  rwa [hconv.eq_of_isMinOn hxinf hxstar (mem_univ _) (mem_univ _)] at hlim

/-! ## Radial curvature -/

/-- On an open set where `E` is `C²`, the gradient is `C¹`: `DE` followed by the inverse Riesz
isomorphism. -/
private lemma contDiffOn_gradient (hC_open : IsOpen C) (hE : ContDiffOn ℝ 2 E C) :
    ContDiffOn ℝ 1 (∇ E) C :=
  (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (hE.fderiv_of_isOpen hC_open (by norm_num))

/-- A trajectory of the gradient flow on `[0, ∞)` with values in an open set `C` where `E` is `C²`
is a classical solution: `ẋ(t) = -∇E(x(t))` within `[0, ∞)`. -/
private lemma hasDerivWithinAt_of_isTrajectoryOn_of_mapsTo {x : ℝ → X}
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hC_open : IsOpen C)
    (hE : ContDiffOn ℝ 2 E C)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hxC : MapsTo x (Ici 0) C) :
    ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (-∇ E (x t)) (Ici 0) t := by
  -- `τ ↦ -∇E(x(τ))` is continuous on `[0, ∞)`, so `x` is an integral curve of the field
  have hcurve := (ContinuousSystem.isTrajectoryOn_iff_isIntegralCurveOn ordConnected_Ici
    (by
      simp only [ContinuousSystem.vectorField_apply, hF]
      exact ((contDiffOn_gradient hC_open hE).continuousOn.comp
        (hx.continuousOn ordConnected_Ici) hxC).neg)).1 hx
  intro t ht
  simpa [hF] using hcurve t ht

/-- **The radial comparison inequality**: on an open convex set `C`, for `E` twice continuously
differentiable on `C` with a minimizer `x⋆ ∈ C`, and a locally integrable `g` bounding the
curvature along rays from `x⋆`, `g(s) ≤ ⟪∇²E(x⋆ + s u) u, u⟫` for unit `u` and `s ≥ 0` with
`x⋆ + s u ∈ C`, every trajectory of `ẋ = -∇E(x)` on `[0, ∞)` with values in `C` satisfies
`D⁺‖x(t) - x⋆‖ ≤ -G(‖x(t) - x⋆‖)` with `G(r) = ∫₀ʳ g`.  Convexity of `E` is not needed.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.8 (i),
equation (8.5). -/
@[blueprint "ctds:thm:gradient-radial-curvature:i"
  (title := "Radial comparison inequality of a gradient flow")
  (statement := /-- Let $C \subseteq X$ be open and convex, $\mathcal{E}$ twice continuously
    differentiable on $C$, and $x^\star \in C$ a minimizer of $\mathcal{E}$ on $C$.  Let
    $g : \mathbb{R} \to \mathbb{R}$ be locally integrable on $[0, \infty)$ with the radial
    curvature bound
    \[ g(s) \le \bigl\langle D\nabla\mathcal{E}(x^\star + s u)\, u, u \bigr\rangle, \qquad
      \|u\| = 1, \quad s \ge 0 \text{ with } x^\star + s u \in C, \]
    and $G(r) = \int_0^r g(s) \, ds$.  Every trajectory $x$ of
    $\dot x = -\nabla \mathcal{E}(x)$ on $[0, \infty)$ with values in $C$ satisfies, for
    $t \ge 0$,
    \[ D^{+} \|x(t) - x^\star\| \le -G\bigl(\|x(t) - x^\star\|\bigr). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.8~(i), equation~(8.5). -/)
  (proof := /-- $\nabla \mathcal{E}(x^\star) = 0$, $x^\star$ being an interior minimizer.  Let
    $r = \|x(t) - x^\star\| > 0$ and $u = (x(t) - x^\star)/r$.  The segment from $x^\star$ to
    $x(t)$ lies in $C$, so the integrated radial curvature bound
    (\cref{ctds:fact:gradient-radial:convexity:integrated}, with $F = \nabla \mathcal{E}$) gives
    $\langle u, \nabla \mathcal{E}(x(t)) \rangle \ge G(r)$.
    The trajectory is a classical solution ($-\nabla
    \mathcal{E}$ is continuous on $C$), and the norm is differentiable at $x(t) - x^\star \ne 0$,
    so $r$ is differentiable at $t$ with derivative
    $\langle u, \dot x(t) \rangle = -\langle u, \nabla \mathcal{E}(x(t)) \rangle \le -G(r)$.  If
    $x(t) = x^\star$, then $G(0) = 0$, and the right derivative of $x$ at $t$ is
    $-\nabla \mathcal{E}(x^\star) = 0$, so $\|x(t + h) - x^\star\| = o(h)$ and
    $D^{+} \|x(t) - x^\star\| = 0$. -/)]
theorem diniDerivRight_norm_sub_le_of_radialCurvature {g : ℝ → ℝ} {x : ℝ → X} {xstar : X}
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hC_open : IsOpen C)
    (hC : Convex ℝ C)
    (hE : ContDiffOn ℝ 2 E C)
    (hxstar : xstar ∈ C)
    (hmin : IsMinOn E C xstar)
    (hg : LocallyIntegrableOn g (Ici 0))
    (hcurv : ∀ u : X, ‖u‖ = 1 → ∀ r, 0 ≤ r → xstar + r • u ∈ C →
      g r ≤ ⟪fderiv ℝ (∇ E) (xstar + r • u) u, u⟫)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hxC : MapsTo x (Ici 0) C) :
    ∀ t ∈ Ici (0 : ℝ),
      D⁺ (fun τ => ‖x τ - xstar‖) t ≤ ((-∫ r in (0 : ℝ)..‖x t - xstar‖, g r : ℝ) : EReal) := by
  -- `∇E(x⋆) = 0`, `x⋆` being an interior minimizer
  have h0 := gradient_eq_zero_of_isMinOn hC_open hxstar hmin
  intro t ht
  -- `x` is a classical solution, so `x - x⋆` has right derivative `-∇E(x(t))` at `t`
  have hxd : HasDerivWithinAt (fun r => x r - xstar) (-∇ E (x t)) (Ioi t) t :=
    ((hasDerivWithinAt_of_isTrajectoryOn_of_mapsTo hF hC_open hE hx hxC t ht).mono
      (Ioi_subset_Ici_self.trans (Ici_subset_Ici.2 ht))).sub_const xstar
  rcases eq_or_ne (x t) xstar with h | h
  · -- at the equilibrium the right derivative is `-∇E(x⋆) = 0`, so `‖x - x⋆‖ = o(h)`
    rw [h, sub_self, norm_zero, intervalIntegral.integral_same, neg_zero, EReal.coe_zero]
    rw [h, h0, neg_zero, hasDerivWithinAt_iff_isLittleO] at hxd
    have hd0 : HasDerivWithinAt (fun r => ‖x r - xstar‖) 0 (Ioi t) t := by
      rw [hasDerivWithinAt_iff_isLittleO]
      simpa [h] using hxd.norm_left
    rw [diniDerivRight_of_hasDerivWithinAt (hasDerivWithinAt_Ioi_iff_Ici.1 hd0), EReal.coe_zero]
  -- the integrated radial curvature bound: `r G(r) ≤ ⟪∇E(x(t)), x(t) - x⋆⟫`, `r = ‖x(t) - x⋆‖`
  have hr : 0 < ‖x t - xstar‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  have hG := mul_integral_le_inner_sub_of_radial_curvature (F := ∇ E) hC hxstar (hxC ht)
    (fun z hz => ((contDiffOn_gradient hC_open hE).differentiableOn one_ne_zero z
      hz).differentiableAt (hC_open.mem_nhds hz))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.le).2
      (hg.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc)) hcurv
  rw [h0, sub_zero] at hG
  -- `r D⁺r = ⟪-∇E(x(t)), x(t) - x⋆⟫`, the pairing of the inner-product norm
  have heq : (‖x t - xstar‖ : EReal) * D⁺ (fun r => ‖x r - xstar‖) t =
      ((⟪-∇ E (x t), x t - xstar⟫ : ℝ) : EReal) := by
    rw [RegularPairing.norm_mul_diniDerivRight_norm_eq hxd, RegularPairing.normPairing_eq_inner]
  rw [inner_neg_left] at heq
  calc D⁺ (fun r => ‖x r - xstar‖) t
      = ((‖x t - xstar‖⁻¹ : ℝ) : EReal) *
          ((‖x t - xstar‖ : EReal) * D⁺ (fun r => ‖x r - xstar‖) t) := by
        rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hr.ne', EReal.coe_one, one_mul]
    _ = ((‖x t - xstar‖⁻¹ * -⟪∇ E (x t), x t - xstar⟫ : ℝ) : EReal) := by
        rw [heq, EReal.coe_mul]
    _ ≤ ((-∫ r in (0 : ℝ)..‖x t - xstar‖, g r : ℝ) : EReal) :=
        EReal.coe_le_coe_iff.2 ((inv_mul_le_iff₀ hr).2 (by linarith))

/-- **The radial comparison bound**: under the hypotheses of
`diniDerivRight_norm_sub_le_of_radialCurvature` with `g ≥ 0` locally integrable on `ℝ`, if `ρ`
solves `ρ̇ = -G(ρ)` on
`[0, ∞)` with `ρ(0) = ‖x(0) - x⋆‖`, `G(r) = ∫₀ʳ g`, then `‖x(t) - x⋆‖ ≤ ρ(t)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.8 (i). -/
@[blueprint "ctds:thm:gradient-radial-curvature:i:comparison"
  (title := "Radial comparison bound of a gradient flow")
  (statement := /-- Under the hypotheses of \cref{ctds:thm:gradient-radial-curvature:i}, let
    also $g \ge 0$ and locally integrable on $\mathbb{R}$, and let $\rho : \mathbb{R} \to
    \mathbb{R}$ solve
    $\dot \rho = -G(\rho)$ on $[0, \infty)$ with $\rho(0) = \|x(0) - x^\star\|$.  Then
    \[ \|x(t) - x^\star\| \le \rho(t), \qquad t \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.8~(i). -/)
  (proof := /-- $z(t) = \|x(t) - x^\star\|$ is continuous, nonnegative and satisfies
    $D^{+} z \le -G(z)$ (\cref{ctds:thm:gradient-radial-curvature:i}).  Since $g \ge 0$ is
    locally integrable, $G$ is nondecreasing on $\mathbb{R}$, so the nonlinear
    comparison lemma (\cref{thm:nonlinear-comparison-of-antitoneOn}, with $f = -G$
    nonincreasing on $\mathbb{R}$) gives $z \le \rho$. -/)]
theorem norm_sub_le_of_radialCurvature {g ρ : ℝ → ℝ} {x : ℝ → X} {xstar : X}
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hC_open : IsOpen C)
    (hC : Convex ℝ C)
    (hE : ContDiffOn ℝ 2 E C)
    (hxstar : xstar ∈ C)
    (hmin : IsMinOn E C xstar)
    (hg : LocallyIntegrable g)
    (hg_nonneg : ∀ r, 0 ≤ g r)
    (hcurv : ∀ u : X, ‖u‖ = 1 → ∀ r, 0 ≤ r → xstar + r • u ∈ C →
      g r ≤ ⟪fderiv ℝ (∇ E) (xstar + r • u) u, u⟫)
    (hρ : IsIntegralCurveOn ρ (fun _ r => -∫ s in (0 : ℝ)..r, g s) (Ici 0))
    (hρ₀ : ρ 0 = ‖x 0 - xstar‖)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hxC : MapsTo x (Ici 0) C) :
    ∀ t ∈ Ici (0 : ℝ), ‖x t - xstar‖ ≤ ρ t := by
  -- `G(r) = ∫₀ʳ g` is nondecreasing, `g` being nonnegative, so `-G` is nonincreasing
  have hGm : Monotone fun r => ∫ s in (0 : ℝ)..r, g s := fun a b hab => by
    dsimp only
    have hII : ∀ a b, IntervalIntegrable g volume a b := fun a b =>
      (hg.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals (hII 0 a) (hII a b)]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hab fun s _ => hg_nonneg s)
  -- the nonlinear comparison lemma with `D⁺‖x - x⋆‖ ≤ -G(‖x - x⋆‖)`
  exact nonlinear_comparison_of_antitoneOn (J := univ) (fun _ _ _ _ hab => neg_le_neg (hGm hab))
    ((hx.continuousOn ordConnected_Ici).sub continuousOn_const).norm (mapsTo_univ _ _) hρ
    (mapsTo_univ _ _) hρ₀.ge
    (diniDerivRight_norm_sub_le_of_radialCurvature hF hC_open hC hE hxstar hmin
      (hg.locallyIntegrableOn _) hcurv hx hxC)

/-- **Local curvature gives linear–exponential decay**: on an open convex set `C`, for `E`
convex and twice continuously differentiable on `C`, with a minimizer `x⋆` and curvature at least
`c > 0` on the ball `B̄(x⋆, δ)`, every trajectory on `[0, ∞)` with values in `C` satisfies
`‖x(t) - x⋆‖ ≤ led(t; ‖x(0) - x⋆‖, δ, c)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.8 (ii). -/
@[blueprint "ctds:thm:gradient-radial-curvature:ii"
  (title := "Local curvature gives linear--exponential decay")
  (statement := /-- Let $C \subseteq X$ be open and convex, $\mathcal{E}$ convex and twice
    continuously differentiable on $C$, and $x^\star \in C$ a minimizer of $\mathcal{E}$ on $C$.
    Let $c, \delta > 0$ with
    $c \|u\|^2 \le \langle D\nabla\mathcal{E}(y) u, u \rangle$ for all
    $y \in \overline{B}(x^\star, \delta)$ and $u \in X$.  Every trajectory $x$ of
    $\dot x = -\nabla \mathcal{E}(x)$ on $[0, \infty)$ with values in $C$ satisfies
    \[ \|x(t) - x^\star\| \le \operatorname{led}\bigl(t; \|x(0) - x^\star\|, \delta, c\bigr),
      \qquad t \ge 0 \]
    (\cref{ctds:def:linear-exponential-decay}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.8~(ii). -/)
  (proof := /-- Convexity gives $\langle D\nabla\mathcal{E}(y) u, u \rangle \ge 0$ on $C$, so
    $g(s) = c$ for $s \le \delta$ and $g(s) = 0$ for $s > \delta$ is a radial curvature bound,
    with $G(r) = c \operatorname{sat}_{\delta}(r)$ for $r \ge 0$
    (\cref{lem:integral-indicator-Iic-eq-mul-symmetricSaturation}).  By
    \cref{ctds:thm:gradient-radial-curvature:i},
    $D^{+} \|x(t) - x^\star\| \le -c \operatorname{sat}_{\delta}(\|x(t) - x^\star\|)$, and the
    linear--exponential comparison (\cref{ctds:ex:linear-exponential-decay:i:comparison}) gives
    the bound. -/)]
theorem norm_sub_le_linearExponentialDecay_of_curvature {x : ℝ → X} {xstar : X} {c δ : ℝ}
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hC_open : IsOpen C)
    (hC : Convex ℝ C)
    (hE : ContDiffOn ℝ 2 E C)
    (hconv : ConvexOn ℝ C E)
    (hxstar : xstar ∈ C)
    (hmin : IsMinOn E C xstar)
    (hc : 0 < c)
    (hδ : 0 < δ)
    (hcurv : ∀ y ∈ closedBall xstar δ, ∀ u : X, c * ‖u‖ ^ 2 ≤ ⟪fderiv ℝ (∇ E) y u, u⟫)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hxC : MapsTo x (Ici 0) C) :
    ∀ t ∈ Ici (0 : ℝ), ‖x t - xstar‖ ≤ linearExponentialDecay t ‖x 0 - xstar‖ δ c := by
  -- convexity: the curvature is nonnegative on `C`
  have hd2 := contDiffOn_gradient hC_open hE
  have hpsd : ∀ y ∈ C, ∀ u : X, 0 ≤ ⟪fderiv ℝ (∇ E) y u, u⟫ := by
    have := (strongConvexOn_iff_mul_norm_sq_le_inner_fderiv_gradient hC_open hC
      (fun y hy => (hE.differentiableOn (by norm_num) y hy).differentiableAt
        (hC_open.mem_nhds hy))
      (fun y hy => (hd2.differentiableOn one_ne_zero y hy).differentiableAt
        (hC_open.mem_nhds hy))).1 (strongConvexOn_zero.2 hconv)
    simpa using this
  -- `g = c` on `[0, δ]` and `0` beyond is a radial curvature bound, with `G(r) = c sat_δ(r)`
  set g : ℝ → ℝ := (Iic δ).indicator fun _ => c
  have hD := diniDerivRight_norm_sub_le_of_radialCurvature (g := g) hF hC_open hC hE hxstar hmin
    (((locallyIntegrable_const c).indicator measurableSet_Iic).locallyIntegrableOn _)
    (fun u hu r hr hrC => by
      by_cases hrδ : r ≤ δ
      · have hmem : xstar + r • u ∈ closedBall xstar δ := by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
            Real.norm_of_nonneg hr]
          exact hrδ
        simpa [g, indicator_of_mem (mem_Iic.2 hrδ), hu] using hcurv _ hmem u
      · simpa [g, indicator_of_notMem (notMem_Iic.2 (not_le.1 hrδ))] using hpsd _ hrC u)
    hx hxC
  -- the linear–exponential comparison
  exact le_linearExponentialDecay_of_diniDerivRight_le (norm_nonneg _) hδ hc
    ((hx.continuousOn ordConnected_Ici).sub continuousOn_const).norm le_rfl fun t ht => by
      simpa [g, integral_indicator_Iic_eq_mul_symmetricSaturation hδ.le (norm_nonneg _)] using
        hD t ht

/-- **Global curvature gives exponential decay**: on an open convex set `C`, for `E` twice
continuously differentiable on `C` with curvature at least `c` on `C` and a minimizer `x⋆`,
every trajectory on `[0, ∞)` with values in `C` satisfies `‖x(t) - x⋆‖ ≤ e^{-ct} ‖x(0) - x⋆‖`.
The sign of `c` plays no role.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.8 (iii). -/
@[blueprint "ctds:thm:gradient-radial-curvature:iii"
  (title := "Global curvature gives exponential decay")
  (statement := /-- Let $C \subseteq X$ be open and convex, $\mathcal{E}$ twice continuously
    differentiable on $C$, and $x^\star \in C$ a minimizer of $\mathcal{E}$ on $C$.  Let
    $c \in \mathbb{R}$ with $c \|u\|^2 \le \langle D\nabla\mathcal{E}(y) u, u \rangle$ for all
    $y \in C$ and $u \in X$.  Every trajectory $x$ of $\dot x = -\nabla \mathcal{E}(x)$ on
    $[0, \infty)$ with values in $C$ satisfies
    \[ \|x(t) - x^\star\| \le e^{-ct} \|x(0) - x^\star\|, \qquad t \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.8~(iii). -/)
  (proof := /-- $g \equiv c$ is a locally integrable radial curvature bound with $G(r) = c r$,
    so $r(t) = \|x(t) - x^\star\|$, continuous on $[0, \infty)$, satisfies
    $D^{+} r(t) \le -c \, r(t)$ (\cref{ctds:thm:gradient-radial-curvature:i}).  The
    Gr\"onwall--Bellman comparison lemma on a half-line
    (\cref{ctds:ex:comparison-lemma:i:half-line}, with $a \equiv -c$ and $b \equiv 0$) gives
    $r(t) \le e^{-ct} r(0)$. -/)]
theorem norm_sub_le_exp_mul_of_curvature {x : ℝ → X} {xstar : X} {c : ℝ}
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hC_open : IsOpen C)
    (hC : Convex ℝ C)
    (hE : ContDiffOn ℝ 2 E C)
    (hxstar : xstar ∈ C)
    (hmin : IsMinOn E C xstar)
    (hcurv : ∀ y ∈ C, ∀ u : X, c * ‖u‖ ^ 2 ≤ ⟪fderiv ℝ (∇ E) y u, u⟫)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hxC : MapsTo x (Ici 0) C) :
    ∀ t ∈ Ici (0 : ℝ), ‖x t - xstar‖ ≤ Real.exp (-c * t) * ‖x 0 - xstar‖ := by
  -- `g ≡ c` is a radial curvature bound, `G(r) = c r`, so `D⁺r ≤ -c r`
  have hD := diniDerivRight_norm_sub_le_of_radialCurvature (g := fun _ => c) hF hC_open hC hE
    hxstar hmin ((locallyIntegrable_const c).locallyIntegrableOn _)
    (fun u hu r _ hrC => by simpa [hu] using hcurv _ hrC u) hx hxC
  intro t ht
  -- the Grönwall–Bellman comparison lemma with `a ≡ -c`, `b ≡ 0`
  have h := gronwall_bellman_comparison_Ici (a := fun _ => -c) (b := fun _ => 0)
    continuousOn_const continuousOn_const
    ((hx.continuousOn ordConnected_Ici).sub continuousOn_const).norm
    (fun τ hτ => by simpa [mul_comm] using hD τ hτ) t ht
  simpa [mul_comm t] using h

/-- A bound `‖x(t) - x⋆‖ ≤ K(r) r e^{-ct}`, `r = ‖x(0) - x⋆‖`, on the trajectories from time `0`
with values in `C`, with `K(r) = 1` for small `r`, gives global asymptotic stability relative to
a forward invariant `C` from which solutions are forward complete. -/
private lemma globallyAsymptoticallyStableOn_of_le_mul_exp {xstar : X} {c ρ : ℝ} {K : ℝ → ℝ}
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hc : 0 < c)
    (hρ : 0 < ρ)
    (hK : ∀ r, r ≤ ρ → K r = 1)
    (hbound : ∀ y : ℝ → X, s.IsTrajectoryOn (fun _ => ()) y (Ici 0) → MapsTo y (Ici 0) C →
      ∀ t ∈ Ici (0 : ℝ), ‖y t - xstar‖ ≤ K ‖y 0 - xstar‖ * ‖y 0 - xstar‖ * Real.exp (-c * t))
    (hC_inv : s.IsForwardInvariant (fun _ => ()) C)
    (hcomplete : s.IsForwardCompleteOn (fun _ => ()) 0 C) :
    s.GloballyAsymptoticallyStableOn C xstar := by
  have hs := ContinuousSystem.F_eq_of_timeInvariant hF
  refine ⟨fun ε hε t₀ _ => ⟨min ε ρ, lt_min hε hρ, fun t₁ x hx hx₀ hxδ t ht => ?_⟩,
    fun t₀ _ => ⟨hcomplete.of_zero hF t₀, fun x hx hx₀ => ?_⟩⟩
  · -- shift the segment to start at time `0` and extend it to `[0, ∞)`
    obtain ⟨y, hy, hyx⟩ := hcomplete (t₁ - t₀) (fun τ => x (τ + t₀))
      (by linarith [ht.1, ht.2])
      (hx.comp_add_of_mapsTo hs t₀ fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
      (by simpa using hx₀)
    have hy0 : y 0 = x t₀ := by simpa using hyx ⟨le_rfl, by linarith [ht.1, ht.2]⟩
    have hyt : y (t - t₀) = x t := by
      simpa using
        hyx (show t - t₀ ∈ Icc 0 (t₁ - t₀) from ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hr : ‖y 0 - xstar‖ < min ε ρ := hy0 ▸ hxδ
    calc ‖x t - xstar‖ = ‖y (t - t₀) - xstar‖ := by rw [hyt]
      _ ≤ K ‖y 0 - xstar‖ * ‖y 0 - xstar‖ * Real.exp (-c * (t - t₀)) :=
          hbound y hy (hy.mapsTo_of_isForwardInvariant hC_inv (hy0 ▸ hx₀)) _
            (mem_Ici.2 (by linarith [ht.1]))
      _ ≤ ‖y 0 - xstar‖ := by
          rw [hK _ (hr.le.trans (min_le_right _ _)), one_mul]
          exact mul_le_of_le_one_right (norm_nonneg _)
            (Real.exp_le_one_iff.2 (by nlinarith [ht.1]))
      _ < ε := hr.trans_le (min_le_left _ _)
  · -- the trajectory shifted to start at time `0` decays to `x⋆`
    have hy : s.IsTrajectoryOn (fun _ => ()) (fun τ => x (τ + t₀)) (Ici 0) :=
      hx.comp_add_of_mapsTo hs t₀ fun τ hτ => mem_Ici.2 (by linarith [mem_Ici.1 hτ])
    have hyC := hy.mapsTo_of_isForwardInvariant hC_inv (by simpa using hx₀)
    have hlim : Tendsto (fun τ => x (τ + t₀)) atTop (𝓝 xstar) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (.of_forall fun _ => norm_nonneg _)
        ((eventually_ge_atTop 0).mono fun τ hτ => hbound _ hy hyC τ hτ) ?_
      simpa using tendsto_const_nhds.mul
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hc)))
    simpa [Function.comp_def] using
      hlim.comp (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id)

/-- **Under local curvature the minimizer is globally asymptotically stable relative to `C`**,
for the hypotheses of `norm_sub_le_linearExponentialDecay_of_curvature`, `C` forward invariant
and solutions from `C` forward complete.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.8. -/
@[blueprint "ctds:thm:gradient-radial-curvature:ii:gas"
  (title := "Local curvature: global asymptotic stability relative to the domain")
  (statement := /-- Under the hypotheses of \cref{ctds:thm:gradient-radial-curvature:ii}, let
    $C$ be forward invariant (\cref{def:continuousSystem-isForwardInvariant}) with solutions
    from $C$ forward complete (\cref{def:continuousSystem-isForwardCompleteOn}).  Then
    $x^\star$ is globally asymptotically stable relative to $C$
    (\cref{def:continuousSystem-globallyAsymptoticallyStableOn}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~8.8. -/)
  (proof := /-- By time invariance, a trajectory from $x(t_0) \in C$ shifted by $t_0$ is a
    trajectory from time $0$ (\cref{lem:continuousSystem-isTrajectoryOn-comp-add}), and by forward
    invariance and completeness every segment from $C$ extends to $[t_0, \infty)$ within $C$.
    The bound of \cref{ctds:thm:gradient-radial-curvature:ii} lies below its exponential
    envelope $\gamma(r/\delta)\, r\, e^{-c(t - t_0)}$, $r = \|x(t_0) - x^\star\|$
    (\cref{ctds:ex:linear-exponential-decay:iii:upper}), with $\gamma(r/\delta) = 1$ for
    $r \le \delta$.  This is at most $r$ for $r \le \delta$, which gives stability with
    $\min\{\varepsilon, \delta\}$, and tends to $0$ as $t \to \infty$, which gives
    attractivity. -/)]
theorem globallyAsymptoticallyStableOn_of_curvature_ball {xstar : X} {c δ : ℝ}
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hC_open : IsOpen C)
    (hC : Convex ℝ C)
    (hE : ContDiffOn ℝ 2 E C)
    (hconv : ConvexOn ℝ C E)
    (hxstar : xstar ∈ C)
    (hmin : IsMinOn E C xstar)
    (hc : 0 < c)
    (hδ : 0 < δ)
    (hcurv : ∀ y ∈ closedBall xstar δ, ∀ u : X, c * ‖u‖ ^ 2 ≤ ⟪fderiv ℝ (∇ E) y u, u⟫)
    (hC_inv : s.IsForwardInvariant (fun _ => ()) C)
    (hcomplete : s.IsForwardCompleteOn (fun _ => ()) 0 C) :
    s.GloballyAsymptoticallyStableOn C xstar := by
  -- the linear–exponential bound lies below its exponential envelope `γ(r/δ) r e^{-ct}`
  refine globallyAsymptoticallyStableOn_of_le_mul_exp
    (K := fun r => exponentialEnvelopeFactor (r / δ)) hF hc hδ
    (fun r hr => ite_eq_left ((div_le_one hδ).2 hr)) (fun y hy hyC t ht => ?_) hC_inv hcomplete
  exact (norm_sub_le_linearExponentialDecay_of_curvature hF hC_open hC hE hconv hxstar hmin hc hδ
    hcurv hy hyC t ht).trans (linearExponentialDecay_le_exponentialEnvelopeFactor_mul hδ hc ht)

/-- **Under global curvature the minimizer is globally asymptotically stable relative to `C`**,
for the hypotheses of `norm_sub_le_exp_mul_of_curvature` with `c > 0`, `C` forward invariant and
solutions from `C` forward complete.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.8. -/
@[blueprint "ctds:thm:gradient-radial-curvature:iii:gas"
  (title := "Global curvature: global asymptotic stability relative to the domain")
  (statement := /-- Under the hypotheses of \cref{ctds:thm:gradient-radial-curvature:iii}, let
    $c > 0$ and $C$ be forward invariant (\cref{def:continuousSystem-isForwardInvariant}) with
    solutions from $C$ forward complete (\cref{def:continuousSystem-isForwardCompleteOn}).  Then
    $x^\star$ is globally asymptotically stable relative to $C$
    (\cref{def:continuousSystem-globallyAsymptoticallyStableOn}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~8.8. -/)
  (proof := /-- As in \cref{ctds:thm:gradient-radial-curvature:ii:gas}, with the bound
    $e^{-c(t - t_0)} \|x(t_0) - x^\star\|$ of \cref{ctds:thm:gradient-radial-curvature:iii}. -/)]
theorem globallyAsymptoticallyStableOn_of_curvature {xstar : X} {c : ℝ}
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hC_open : IsOpen C)
    (hC : Convex ℝ C)
    (hE : ContDiffOn ℝ 2 E C)
    (hxstar : xstar ∈ C)
    (hmin : IsMinOn E C xstar)
    (hc : 0 < c)
    (hcurv : ∀ y ∈ C, ∀ u : X, c * ‖u‖ ^ 2 ≤ ⟪fderiv ℝ (∇ E) y u, u⟫)
    (hC_inv : s.IsForwardInvariant (fun _ => ()) C)
    (hcomplete : s.IsForwardCompleteOn (fun _ => ()) 0 C) :
    s.GloballyAsymptoticallyStableOn C xstar := by
  refine globallyAsymptoticallyStableOn_of_le_mul_exp (K := fun _ => 1) hF hc one_pos
    (fun _ _ => rfl) (fun y hy hyC t ht => ?_) hC_inv hcomplete
  rw [one_mul, mul_comm]
  exact norm_sub_le_exp_mul_of_curvature hF hC_open hC hE hxstar hmin hcurv hy hyC t ht

/-! ### Consequences and hypotheses of the radial-curvature rates -/

/-- **The comparison bound bounds the speed**: under the hypotheses of
`norm_sub_le_of_radialCurvature`, if `∇E` is `ℓ`-Lipschitz on `C`, then
`‖∇E(x(t))‖ ≤ ℓ ρ(t)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remarks 8.9 (i),
equation (8.6). -/
@[blueprint "ctds:rem:gradient-radial-curvature:i:gradient"
  (title := "Radial comparison: the speed bound")
  (statement := /-- Under the hypotheses of
    \cref{ctds:thm:gradient-radial-curvature:i:comparison}, let $\nabla \mathcal{E}$ be
    $\ell$-Lipschitz on $C$.  Then
    \[ \bigl\|\nabla \mathcal{E}\bigl(x(t)\bigr)\bigr\| \le \ell \rho(t), \qquad t \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remarks~8.9~(i), equation~(8.6). -/)
  (proof := /-- $\nabla \mathcal{E}(x^\star) = 0$, so
    $\|\nabla \mathcal{E}(x(t))\| = \|\nabla \mathcal{E}(x(t)) - \nabla \mathcal{E}(x^\star)\|
    \le \ell \|x(t) - x^\star\| \le \ell \rho(t)$
    (\cref{ctds:thm:gradient-radial-curvature:i:comparison}). -/)]
theorem norm_gradient_le_of_radialCurvature {g ρ : ℝ → ℝ} {x : ℝ → X} {xstar : X} {ℓ : NNReal}
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hC_open : IsOpen C)
    (hC : Convex ℝ C)
    (hE : ContDiffOn ℝ 2 E C)
    (hxstar : xstar ∈ C)
    (hmin : IsMinOn E C xstar)
    (hg : LocallyIntegrable g)
    (hg_nonneg : ∀ r, 0 ≤ g r)
    (hcurv : ∀ u : X, ‖u‖ = 1 → ∀ r, 0 ≤ r → xstar + r • u ∈ C →
      g r ≤ ⟪fderiv ℝ (∇ E) (xstar + r • u) u, u⟫)
    (hℓ : LipschitzOnWith ℓ (∇ E) C)
    (hρ : IsIntegralCurveOn ρ (fun _ r => -∫ s in (0 : ℝ)..r, g s) (Ici 0))
    (hρ₀ : ρ 0 = ‖x 0 - xstar‖)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hxC : MapsTo x (Ici 0) C) :
    ∀ t ∈ Ici (0 : ℝ), ‖∇ E (x t)‖ ≤ ℓ * ρ t := by
  intro t ht
  calc ‖∇ E (x t)‖ = ‖∇ E (x t) - ∇ E xstar‖ := by
        rw [gradient_eq_zero_of_isMinOn hC_open hxstar hmin, sub_zero]
    _ ≤ ℓ * ‖x t - xstar‖ := by
        simpa [dist_eq_norm] using hℓ.dist_le_mul (x t) (hxC ht) xstar hxstar
    _ ≤ ℓ * ρ t := by
        gcongr
        exact norm_sub_le_of_radialCurvature hF hC_open hC hE hxstar hmin hg hg_nonneg hcurv hρ hρ₀
          hx hxC t ht

/-- **The comparison bound bounds the optimality gap**: under the hypotheses of
`norm_sub_le_of_radialCurvature`, if `∇E` is `ℓ`-Lipschitz on `C`, then
`E(x(t)) - E(x⋆) ≤ ℓ/2 ρ(t)²`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remarks 8.9 (i),
equation (8.6). -/
@[blueprint "ctds:rem:gradient-radial-curvature:i:gap"
  (title := "Radial comparison: the optimality gap bound")
  (statement := /-- Under the hypotheses of
    \cref{ctds:thm:gradient-radial-curvature:i:comparison}, let $\nabla \mathcal{E}$ be
    $\ell$-Lipschitz on $C$.  Then
    \[ \mathcal{E}\bigl(x(t)\bigr) - \mathcal{E}(x^\star) \le \frac{\ell}{2} \rho(t)^2, \qquad
      t \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remarks~8.9~(i), equation~(8.6). -/)
  (proof := /-- The descent inequality on the segment from $x^\star$ to $x(t)$, which lies in
    $C$, with $\nabla \mathcal{E}(x^\star) = 0$, gives
    $\mathcal{E}(x(t)) - \mathcal{E}(x^\star) \le \frac{\ell}{2} \|x(t) - x^\star\|^2$; then
    \cref{ctds:thm:gradient-radial-curvature:i:comparison}. -/)]
theorem optimalityGap_le_of_radialCurvature {g ρ : ℝ → ℝ} {x : ℝ → X} {xstar : X}
    {ℓ : NNReal}
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hC_open : IsOpen C)
    (hC : Convex ℝ C)
    (hE : ContDiffOn ℝ 2 E C)
    (hxstar : xstar ∈ C)
    (hmin : IsMinOn E C xstar)
    (hg : LocallyIntegrable g)
    (hg_nonneg : ∀ r, 0 ≤ g r)
    (hcurv : ∀ u : X, ‖u‖ = 1 → ∀ r, 0 ≤ r → xstar + r • u ∈ C →
      g r ≤ ⟪fderiv ℝ (∇ E) (xstar + r • u) u, u⟫)
    (hℓ : LipschitzOnWith ℓ (∇ E) C)
    (hρ : IsIntegralCurveOn ρ (fun _ r => -∫ s in (0 : ℝ)..r, g s) (Ici 0))
    (hρ₀ : ρ 0 = ‖x 0 - xstar‖)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hxC : MapsTo x (Ici 0) C) :
    ∀ t ∈ Ici (0 : ℝ), E (x t) - E xstar ≤ ℓ / 2 * ρ t ^ 2 := by
  intro t ht
  -- the descent inequality on the segment from `x⋆` to `x(t)`, where `DE(x⋆) = 0`
  have hd := hC.norm_image_sub_sub_le_of_lipschitzOnWith (f' := fderiv ℝ E)
    (fun y hy => ((hE.differentiableOn (by norm_num) y hy).differentiableAt
      (hC_open.mem_nhds hy)).hasFDerivAt.hasFDerivWithinAt)
    (by simpa [Function.comp_def, gradient] using
      (InnerProductSpace.toDual ℝ X).isometry.lipschitzWith.comp_lipschitzOnWith hℓ)
    hxstar (hxC ht)
  rw [(hmin.isLocalMin (hC_open.mem_nhds hxstar)).fderiv_eq_zero, zero_apply, sub_zero,
    Real.norm_eq_abs] at hd
  calc E (x t) - E xstar ≤ ℓ / 2 * ‖x t - xstar‖ ^ 2 := (le_abs_self _).trans hd
    _ ≤ ℓ / 2 * ρ t ^ 2 := by
        gcongr
        exact norm_sub_le_of_radialCurvature hF hC_open hC hE hxstar hmin hg hg_nonneg hcurv hρ hρ₀
          hx hxC t ht

/-- **On the whole space a nonnegative radial curvature bound makes the flow forward
complete**: for `E` twice continuously differentiable on a finite-dimensional `X` with a
minimizer `x⋆` and a radial curvature bound `g ≥ 0`, the gradient flow is forward complete.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remarks 8.9 (ii). -/
@[blueprint "ctds:rem:gradient-radial-curvature:ii"
  (title := "Radial curvature on the whole space: forward completeness")
  (statement := /-- Let $X$ be finite-dimensional, $\mathcal{E} : X \to \mathbb{R}$ twice
    continuously differentiable with a minimizer $x^\star$, and $g \ge 0$ on $[0, \infty)$ with
    $g(s) \le \langle D\nabla\mathcal{E}(x^\star + s u) u, u \rangle$ for $\|u\| = 1$ and
    $s \ge 0$.  Then $\dot x = -\nabla \mathcal{E}(x)$ is forward complete
    (\cref{def:continuousSystem-isForwardComplete}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remarks~8.9~(ii). -/)
  (proof := /-- $\nabla \mathcal{E}(x^\star) = 0$, $x^\star$ being a minimizer.  Since
    $g \ge 0$, the curvature along every ray from $x^\star$ is nonnegative,
    $0 \le \langle D\nabla\mathcal{E}(x^\star + s u) u, u \rangle$, so the integrated radial
    curvature bound with the zero function in place of $g$
    (\cref{ctds:fact:gradient-radial:convexity:integrated}, with $F = \nabla \mathcal{E}$ and
    $C = X$) gives $\langle \nabla \mathcal{E}(y), y - x^\star \rangle \ge 0$ for every $y$.
    On each solution segment $x : [t_0, t_1] \to X$ ($-\nabla \mathcal{E}$ is continuous, so
    $x$ is a classical solution), $\frac{d}{dt} \|x(t) - x^\star\|^2 =
    -2 \langle \nabla \mathcal{E}(x(t)), x(t) - x^\star \rangle \le 0$, so the distance to
    $x^\star$ is nonincreasing and the segment stays in the compact ball
    $\overline{B}(x^\star, \|x(t_0) - x^\star\|)$.  Solutions of a continuous vector field
    confined to a compact set extend to $[t_0, \infty)$
    (\cref{thm:continuousSystem-isForwardCompleteOn-of-forall-mapsTo-isCompact}). -/)]
theorem isForwardComplete_of_radialCurvature [FiniteDimensional ℝ X] {g : ℝ → ℝ} {xstar : X}
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hE : ContDiff ℝ 2 E)
    (hmin : IsMinOn E univ xstar)
    (hg_nonneg : ∀ r, 0 ≤ r → 0 ≤ g r)
    (hcurv : ∀ u : X, ‖u‖ = 1 → ∀ r, 0 ≤ r → g r ≤ ⟪fderiv ℝ (∇ E) (xstar + r • u) u, u⟫) :
    s.IsForwardComplete (fun _ => ()) := by
  have hE1 : ContDiff ℝ 1 E := hE.of_le (by norm_num)
  -- the integrated radial curvature bound with `0` in place of `g`: `⟪∇E(y), y - x⋆⟫ ≥ 0`
  have hmono : ∀ y, 0 ≤ ⟪∇ E y, y - xstar⟫ := fun y => by
    simpa [gradient_eq_zero_of_isMinOn isOpen_univ (mem_univ xstar) hmin] using
      mul_integral_le_inner_sub_of_radial_curvature (F := ∇ E) (g := fun _ => 0) convex_univ
        (mem_univ xstar) (mem_univ y)
        (fun z _ => (hE.gradient (m := 1) (by norm_num)).differentiable one_ne_zero z)
        intervalIntegrable_const fun u hu r hr _ => (hg_nonneg r hr).trans (hcurv u hu r hr)
  -- solution segments stay in the compact ball `B̄(x⋆, ‖x(t₀) - x⋆‖)`
  intro t₀
  refine ContinuousSystem.isForwardCompleteOn_of_forall_mapsTo_isCompact
    (ContinuousSystem.continuous_uncurry_vectorField_of_timeInvariant hF
      (hE1.gradient (m := 0) le_rfl).continuous.neg).continuousOn
    fun x₀ _ T => ⟨closedBall xstar ‖x₀ - xstar‖, isCompact_closedBall _ _,
      fun t₁ _ x hx hx₀ t ht => ?_⟩
  -- `‖x - x⋆‖²` is nonincreasing: its derivative is `-2⟪∇E(x), x - x⋆⟫ ≤ 0`
  have hxd := hasDerivWithinAt_of_isTrajectoryOn hF hE1 ordConnected_Icc hx
  have hanti : AntitoneOn (fun τ => ‖x τ - xstar‖ ^ 2) (Icc t₀ t₁) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (((hx.continuousOn ordConnected_Icc).sub continuousOn_const).norm.pow 2)
      (fun τ hτ => ((hxd τ (interior_subset hτ)).sub_const xstar).norm_sq.mono interior_subset)
      fun τ _ => by
        rw [inner_neg_right]
        linarith [hmono (x τ), real_inner_comm (∇ E (x τ)) (x τ - xstar)]
  rw [mem_closedBall, dist_eq_norm, ← hx₀]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)

/-- **A radial profile is a curvature bound**: if `g` is a radial profile of `-∇E` at `x⋆`,
then `g(‖x - x⋆‖) ‖u‖² ≤ ⟪∇²E(x) u, u⟫` for every `x ≠ x⋆` and every `u`: the profile bounds
the curvature in every direction.  In particular it is a radial curvature bound.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remarks 8.9 (iii). -/
@[blueprint "ctds:rem:gradient-radial-curvature:iii"
  (title := "A radial profile bounds the curvature")
  (statement := /-- Let $g$ be a radial profile for $(-\nabla \mathcal{E}, \|\cdot\|)$ at
    $x^\star$ (\cref{ctds:def:radial-modulus:ii}), with derivatives $DF(x)$.  Then for every
    $x \ne x^\star$ and $u \in X$,
    \[ g\bigl(\|x - x^\star\|\bigr) \|u\|^2 \le \bigl\langle D\nabla\mathcal{E}(x)\, u, u
      \bigr\rangle . \]
    In particular, $g$ satisfies the radial curvature bound of
    \cref{ctds:thm:gradient-radial-curvature:i} at every $s > 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remarks~8.9~(iii). -/)
  (proof := /-- At $x \ne x^\star$, $-\nabla \mathcal{E}$ has derivative $DF(x)$, so
    $DF(x) = -D\nabla\mathcal{E}(x)$.  For the inner-product norm,
    $\langle A u, u \rangle \le \mu(A) \|u\|^2$ for every operator $A$
    (\cref{thm:logNorm-le-iff-inner-le}), so
    $-\langle D\nabla\mathcal{E}(x) u, u \rangle \le \mu(DF(x)) \|u\|^2
    \le -g(\|x - x^\star\|) \|u\|^2$. -/)]
theorem le_inner_fderiv_gradient_of_isRadialProfile {DF : X → X →L[ℝ] X} {g : ℝ → ℝ}
    {xstar x : X}
    (hg : IsRadialProfile (fun y => -∇ E y) DF xstar g)
    (hx : x ≠ xstar)
    (u : X) :
    g ‖x - xstar‖ * ‖u‖ ^ 2 ≤ ⟪fderiv ℝ (∇ E) x u, u⟫ := by
  rcases subsingleton_or_nontrivial X with hX | hX
  · simp [Subsingleton.elim u 0]
  -- `∇E = -(-∇E)` has derivative `-DF(x)` at `x`
  have hD : fderiv ℝ (∇ E) x = -DF x := by
    have h := (hg.hasFDerivAt x hx).neg
    rw [show (-fun y => -∇ E y) = ∇ E by funext y; simp] at h
    exact h.fderiv
  have := (logNorm_le_iff_inner_le (DF x) _).1 (hg.logNorm_le x hx) u
  rw [hD, neg_apply, inner_neg_left]
  linarith

/-- **A positive integrated radial curvature bound is a radial modulus**: for `E` twice
continuously differentiable on `X` with a minimizer `x⋆` and a locally integrable radial
curvature bound `g` whose primitive `G(r) = ∫₀ʳ g` is positive for `r > 0`, `G` is a radial
modulus of `-∇E` at `x⋆`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remarks 8.9 (iv). -/
@[blueprint "ctds:fact:gradient-radial:convexity"
  (title := "A positive integrated radial curvature bound is a radial modulus")
  (statement := /-- Let $\mathcal{E} : X \to \mathbb{R}$ be twice continuously differentiable
    with a minimizer $x^\star$, and let $g$ be locally integrable on $[0, \infty)$ with
    $g(s) \le \langle D\nabla\mathcal{E}(x^\star + s u) u, u \rangle$ for $\|u\| = 1$ and
    $s \ge 0$.  If $G(r) = \int_0^r g(s) \, ds > 0$ for every $r > 0$, then $G$ is a radial
    modulus for $(-\nabla \mathcal{E}, \|\cdot\|)$ at $x^\star$
    (\cref{ctds:def:radial-modulus:i}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remarks~8.9~(iv). -/)
  (proof := /-- $G$ is continuous on $[0, \infty)$ ($g$ being locally integrable), $G(0) = 0$,
    and $G > 0$ on $(0, \infty)$ by hypothesis.  The pairing of the inner-product norm is the
    inner product.  $\nabla \mathcal{E}(x^\star) = 0$, and the integrated radial curvature bound
    (\cref{ctds:fact:gradient-radial:convexity:integrated}, with $F = \nabla \mathcal{E}$ and
    $C = X$) gives $\langle \nabla \mathcal{E}(x), x - x^\star \rangle \ge \|x - x^\star\|
    G(\|x - x^\star\|)$, that is, $\langle -\nabla \mathcal{E}(x), x - x^\star \rangle \le
    -\|x - x^\star\| G(\|x - x^\star\|)$. -/)]
theorem isRadialModulus_of_radialCurvature {g : ℝ → ℝ} {xstar : X}
    (hE : ContDiff ℝ 2 E)
    (hmin : IsMinOn E univ xstar)
    (hg : LocallyIntegrableOn g (Ici 0))
    (hcurv : ∀ u : X, ‖u‖ = 1 → ∀ r, 0 ≤ r → g r ≤ ⟪fderiv ℝ (∇ E) (xstar + r • u) u, u⟫)
    (hG : ∀ r, 0 < r → 0 < ∫ s in (0 : ℝ)..r, g s) :
    (RegularPairing.ofNorm X).IsRadialModulus (fun y => -∇ E y) xstar
      (fun r => ∫ s in (0 : ℝ)..r, g s) := by
  have hgi : ∀ r, 0 ≤ r → IntegrableOn g (Icc 0 r) :=
    fun r _ => hg.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc
  refine ⟨fun r hr => ?_, intervalIntegral.integral_same, hG, fun x _ => ?_⟩
  · -- `G` is continuous on `[0, r + 1]`, a neighbourhood of `r` within `[0, ∞)`
    exact (continuousOn_integral_Icc (by linarith [mem_Ici.1 hr]) (hgi (r + 1)
      (by linarith [mem_Ici.1 hr])) r ⟨hr, by linarith⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.2 ⟨Iio (r + 1), isOpen_Iio, lt_add_one r, fun y hy => ⟨hy.2, hy.1.le⟩⟩)
  · -- the integrated radial curvature bound, with `∇E(x⋆) = 0`
    have h := mul_integral_le_inner_sub_of_radial_curvature (F := ∇ E) convex_univ
      (mem_univ xstar) (mem_univ x)
      (fun z _ => (hE.gradient (m := 1) (by norm_num)).differentiable one_ne_zero z)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (norm_nonneg _)).2
        (hgi _ (norm_nonneg _))) fun u hu r hr _ => hcurv u hu r hr
    rw [gradient_eq_zero_of_isMinOn isOpen_univ (mem_univ xstar) hmin, sub_zero] at h
    rw [RegularPairing.normPairing_eq_inner, inner_neg_left]
    linarith

/-! ## Strongly convex gradient flows -/

/-- **Exponential contraction of a strongly convex gradient flow**: for `E` differentiable and
`ν`-strongly convex, any two trajectories on `[0, ∞)` satisfy
`‖x(t) - y(t)‖ ≤ e^{-νt} ‖x(0) - y(0)‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.10,
equation (8.7). -/
@[blueprint "ctds:thm:strongly-convex-gradient-flow:two-trajectories"
  (title := "Exponential contraction of a strongly convex gradient flow")
  (statement := /-- Let $\mathcal{E} : X \to \mathbb{R}$ be differentiable and $\nu$-strongly
    convex.  Any two trajectories $x, y$ of $\dot x = -\nabla \mathcal{E}(x)$ on $[0, \infty)$
    satisfy
    \[ \|x(t) - y(t)\| \le e^{-\nu t} \|x(0) - y(0)\|, \qquad t \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~8.10,
    equation~(8.7). -/)
  (proof := /-- The flow is infinitesimally contracting with rate $\nu$ on $X$
    (\cref{ctds:cor:convexity-contractivity:iii}), and the contraction bound
    (\cref{thm:continuousSystem-isInfinitesimallyContractingOn-isContractingOn}) on $[0, t]$
    gives the estimate. -/)]
theorem norm_sub_le_exp_mul {ν : ℝ} {x y : ℝ → X}
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hE : Differentiable ℝ E)
    (hconv : StrongConvexOn univ ν E)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hy : s.IsTrajectoryOn (fun _ => ()) y (Ici 0)) :
    ∀ t ∈ Ici (0 : ℝ), ‖x t - y t‖ ≤ Real.exp (-ν * t) * ‖x 0 - y 0‖ := by
  intro t ht
  rcases (mem_Ici.1 ht).eq_or_lt with rfl | ht₀
  · simp
  -- the flow is infinitesimally contracting with rate `ν`; the contraction bound on `[0, t]`
  simpa using ((strongConvexOn_iff_isInfinitesimallyContractingOn hF convex_univ
    fun x _ => hE x).1 hconv).isContractingOn 0 t ht₀ x y (hx.mono Icc_subset_Ici_self)
    (hy.mono Icc_subset_Ici_self) (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) t
    (right_mem_Icc.2 ht₀.le)

/-- **Exponential convergence to the minimizer**: for `E` differentiable and `ν`-strongly
convex with minimizer `x⋆`, every trajectory on `[0, ∞)` satisfies
`‖x(t) - x⋆‖ ≤ e^{-νt} ‖x(0) - x⋆‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.10,
equation (8.8). -/
@[blueprint "ctds:thm:strongly-convex-gradient-flow:equilibrium"
  (title := "Exponential convergence of a strongly convex gradient flow to the minimizer")
  (statement := /-- Let $\mathcal{E} : X \to \mathbb{R}$ be differentiable and $\nu$-strongly
    convex with minimizer $x^\star$.  Every trajectory $x$ of $\dot x = -\nabla \mathcal{E}(x)$
    on $[0, \infty)$ satisfies
    \[ \|x(t) - x^\star\| \le e^{-\nu t} \|x(0) - x^\star\|, \qquad t \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~8.10,
    equation~(8.8). -/)
  (proof := /-- $\nabla \mathcal{E}(x^\star) = 0$, so the constant map $x^\star$ is a trajectory
    (\cref{lem:continuousSystem-isTrajectoryOn-const}), and
    \cref{ctds:thm:strongly-convex-gradient-flow:two-trajectories} applies to $x$ and it. -/)]
theorem norm_sub_le_exp_mul_of_isMinOn {ν : ℝ} {x : ℝ → X} {xstar : X}
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hE : Differentiable ℝ E)
    (hconv : StrongConvexOn univ ν E)
    (hxstar : IsMinOn E univ xstar)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0)) :
    ∀ t ∈ Ici (0 : ℝ), ‖x t - xstar‖ ≤ Real.exp (-ν * t) * ‖x 0 - xstar‖ := by
  -- `∇E(x⋆) = 0`, so the constant map at `x⋆` is a trajectory
  have h0 := gradient_eq_zero_of_isMinOn isOpen_univ (mem_univ xstar) hxstar
  exact norm_sub_le_exp_mul hF hE hconv hx (y := fun _ => xstar)
    (ContinuousSystem.isTrajectoryOn_const fun t => by simp [hF, h0])

/-- **Exponential decay of the speed**: for `E` continuously differentiable and `ν`-strongly
convex, every trajectory on `[0, ∞)` satisfies `‖∇E(x(t))‖ ≤ e^{-νt} ‖∇E(x(0))‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.10,
equation (8.8). -/
@[blueprint "ctds:thm:strongly-convex-gradient-flow:speed"
  (title := "Exponential decay of the speed of a strongly convex gradient flow")
  (statement := /-- Let $\mathcal{E} : X \to \mathbb{R}$ be continuously differentiable and
    $\nu$-strongly convex.  Every trajectory $x$ of $\dot x = -\nabla \mathcal{E}(x)$ on
    $[0, \infty)$ satisfies
    \[ \bigl\|\nabla \mathcal{E}\bigl(x(t)\bigr)\bigr\| \le e^{-\nu t}
      \bigl\|\nabla \mathcal{E}\bigl(x(0)\bigr)\bigr\|, \qquad t \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~8.10,
    equation~(8.8). -/)
  (proof := /-- $-\nabla \mathcal{E}$ is continuous with $\operatorname{osL}(-\nabla
    \mathcal{E}) \le -\nu$ (\cref{ctds:cor:convexity-contractivity:iii}), so the speed decay of
    \cref{ctds:thm:main-contractivity-result:ii:speed-decay} applies on each $[0, t]$. -/)]
theorem norm_gradient_le_exp_mul {ν : ℝ} {x : ℝ → X}
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hE : ContDiff ℝ 1 E)
    (hconv : StrongConvexOn univ ν E)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0)) :
    ∀ t ∈ Ici (0 : ℝ), ‖∇ E (x t)‖ ≤ Real.exp (-ν * t) * ‖∇ E (x 0)‖ := by
  intro t ht
  -- `osL(-∇E) ≤ -ν`, and the speed decay of a continuous field on `[0, t]`
  have hosL := (isInfinitesimallyContractingOn_iff_oneSidedLipschitz_le hF).1
    ((strongConvexOn_iff_isInfinitesimallyContractingOn hF convex_univ
      fun x _ => (hE.differentiable one_ne_zero) x).1 hconv)
  simpa using ContinuousSystem.IsTrajectoryOn.norm_apply_le_of_oneSidedLipschitz_le hF
    (hE.gradient (m := 0) le_rfl).continuous.neg.continuousOn hosL
    (hx.mono Icc_subset_Ici_self) (fun _ _ => mem_univ _) t (right_mem_Icc.2 ht) 0
    (left_mem_Icc.2 ht)

/-- **Exponential decay of the optimality gap at twice the rate**: for `E` continuously
differentiable and `ν`-strongly convex, `ν > 0`, and every point `x⋆`, in particular the
minimizer, every trajectory on `[0, ∞)` satisfies `E(x(t)) - E(x⋆) ≤ e^{-2νt} (E(x(0)) - E(x⋆))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.10,
equation (8.9). -/
@[blueprint "ctds:thm:strongly-convex-gradient-flow:gap"
  (title := "Exponential decay of the optimality gap of a strongly convex gradient flow")
  (statement := /-- Let $\mathcal{E} : X \to \mathbb{R}$ be continuously differentiable and
    $\nu$-strongly convex, $\nu > 0$, and let $x^\star \in X$.  Every trajectory $x$ of
    $\dot x = -\nabla \mathcal{E}(x)$ on $[0, \infty)$ satisfies
    \[ \mathcal{E}\bigl(x(t)\bigr) - \mathcal{E}(x^\star) \le e^{-2\nu t}
      \bigl(\mathcal{E}\bigl(x(0)\bigr) - \mathcal{E}(x^\star)\bigr), \qquad t \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~8.10,
    equation~(8.9). -/)
  (proof := /-- Minimizing the right-hand side of the strong-convexity inequality
    $\mathcal{E}(x) \ge \mathcal{E}(y) + \langle \nabla \mathcal{E}(y), x - y \rangle
    + \frac{\nu}{2} \|x - y\|^2$ over $x$ gives the Polyak--{\L}ojasiewicz inequality
    $\mathcal{E}(x^\star) \ge \mathcal{E}(y) - \|\nabla \mathcal{E}(y)\|^2 / (2\nu)$, for every
    $x^\star$.  With the
    dissipation identity (\cref{lem:gradientFlow-dissipation}), $z(t) = \mathcal{E}(x(t)) -
    \mathcal{E}(x^\star)$ satisfies $\dot z = -\|\nabla \mathcal{E}(x(t))\|^2 \le -2\nu z$, and
    the Gr\"onwall--Bellman comparison lemma (\cref{ctds:ex:comparison-lemma:i:half-line}) gives
    $z(t) \le e^{-2\nu t} z(0)$. -/)]
theorem optimalityGap_le_exp_mul {ν : ℝ} {x : ℝ → X} {xstar : X}
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hE : ContDiff ℝ 1 E)
    (hconv : StrongConvexOn univ ν E)
    (hν : 0 < ν)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0)) :
    ∀ t ∈ Ici (0 : ℝ), E (x t) - E xstar ≤ Real.exp (-(2 * ν) * t) * (E (x 0) - E xstar) := by
  have hd := hE.differentiable one_ne_zero
  -- the Polyak–Łojasiewicz inequality `2ν (E(y) - E(x⋆)) ≤ ‖∇E(y)‖²`, from the first-order
  -- strong-convexity inequality at `y` towards `x⋆`
  have hPL : ∀ y, -‖∇ E y‖ ^ 2 ≤ -(2 * ν) * (E y - E xstar) := fun y => by
    have h1 := hconv.add_inner_gradient_add_le (mem_univ y) (hd y) (mem_univ xstar)
    have h2 := neg_le_of_abs_le (abs_real_inner_le_norm (∇ E y) (xstar - y))
    nlinarith [sq_nonneg (‖∇ E y‖ - ν * ‖xstar - y‖)]
  -- with the dissipation identity, `z(t) = E(x(t)) - E(x⋆)` satisfies `D⁺ z ≤ -2ν z`
  have hdiss := hasDerivWithinAt_comp_trajectory hF hE ordConnected_Ici hx
  intro t ht
  have h := gronwall_bellman_comparison_Ici (a := fun _ => -(2 * ν)) (b := fun _ => 0)
    (x := fun t => E (x t) - E xstar) continuousOn_const continuousOn_const
    ((hE.continuous.comp_continuousOn (hx.continuousOn ordConnected_Ici)).sub continuousOn_const)
    (fun t ht => by
      rw [diniDerivRight_of_hasDerivWithinAt (((hdiss t ht).sub_const (E xstar)).mono
        (Ici_subset_Ici.2 ht))]
      exact EReal.coe_le_coe_iff.2 (by simpa using hPL (x t))) t ht
  simpa [mul_comm t, mul_assoc] using h

/-! ## The fixed-point representation -/

-- Port: `../predictiveCoding/Research/Foundations/ProximalGradient/Basic.lean`,
-- `isTrajectoryOn_proximalGradientFlow_iff` (line 247), with `R = 0` and `γ = 2/ℓ`; restated on
-- a system with `hF` for Carathéodory trajectories.
/-- **The gradient flow is a time-rescaled fixed-point flow**: for `ℓ > 0`, `x` is a trajectory of
`ẋ = -∇E(x)` on `I` if and only if `t ↦ x(2t/ℓ)` is a trajectory of the fixed-point flow of
`N = id - (2/ℓ) ∇E` on `{t | 2t/ℓ ∈ I}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remarks 8.11 (ii). -/
@[blueprint "ctds:rem:strongly-convex-gradient-flow:ii:rescaling"
  (title := "The gradient flow is a time-rescaled fixed-point flow")
  (statement := /-- Let $\mathcal{E} : X \to \mathbb{R}$ and $\ell > 0$, and
    $\mathsf{N} = \mathrm{id} - (2/\ell) \nabla \mathcal{E}$.  A map $x$ is a trajectory of
    $\dot x = -\nabla \mathcal{E}(x)$ on $I$ if and only if $t \mapsto x(2t/\ell)$ is a
    trajectory of the fixed-point flow $\dot y = \mathsf{N}(y) - y$
    (\cref{def:continuousSystem-fixedPointFlow}) on $\{t : 2t/\ell \in I\}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remarks~8.11~(ii). -/)
  (proof := /-- The field of the fixed-point flow is $\mathsf{N}(y) - y = (2/\ell)(-\nabla
    \mathcal{E}(y))$, so time rescaling
    (\cref{lem:continuousSystem-isTrajectoryOn-comp-mul-of-vectorField-eq}) with factor
    $2/\ell$ gives one direction and with factor $\ell/2$ the other; the time sets correspond
    under $t \mapsto 2t/\ell$. -/)]
theorem isTrajectoryOn_iff_fixedPointFlow {ℓ : ℝ} {x : ℝ → X} {I : Set ℝ}
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hℓ : 0 < ℓ) :
    s.IsTrajectoryOn (fun _ => ()) x I ↔
      (ContinuousSystem.fixedPointFlow fun y => y - (2 / ℓ) • ∇ E y).IsTrajectoryOn (fun _ => ())
        (fun t => x (2 * t / ℓ)) ((fun t => 2 * t / ℓ) ⁻¹' I) := by
  -- the field of the fixed-point flow of `N` is `N(y) - y = (2/ℓ)(-∇E(y))`
  have hv : ∀ t, (ContinuousSystem.fixedPointFlow
      fun y => y - (2 / ℓ) • ∇ E y).vectorField (fun _ => ()) t =
        (2 / ℓ) • s.vectorField (fun _ => ()) (2 / ℓ * t) := fun t => by
    funext y
    simp [ContinuousSystem.fixedPointFlow, ContinuousSystem.timeInvariant, hF]
  constructor
  · -- rescale time by `2/ℓ`
    intro hx
    simpa only [div_mul_eq_mul_div] using hx.comp_mul_of_vectorField_eq (by positivity) hv
  · -- rescale time back by `ℓ/2`
    intro hy
    have hc : ℓ / 2 * (2 / ℓ) = 1 := by field_simp
    have hv' : ∀ t, s.vectorField (fun _ => ()) t = (ℓ / 2) • (ContinuousSystem.fixedPointFlow
        fun y => y - (2 / ℓ) • ∇ E y).vectorField (fun _ => ()) (ℓ / 2 * t) := fun t => by
      rw [hv, smul_smul, hc, one_smul, ← mul_assoc, mul_comm (2 / ℓ), hc, one_mul]
    have ht : ∀ t, 2 * (ℓ / 2 * t) / ℓ = t := fun t => by field_simp
    simpa only [ht, preimage_preimage, preimage_id'] using
      hy.comp_mul_of_vectorField_eq (half_pos hℓ) hv'

/-- For `E` convex and differentiable with `∇E` `ℓ`-Lipschitz, `ℓ > 0`, the gradient step
`N = id - (2/ℓ)∇E` is nonexpansive. -/
private lemma lipschitzWith_sub_smul_gradient {ℓ : NNReal}
    (hconv : ConvexOn ℝ univ E)
    (hE : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hℓ : 0 < (ℓ : ℝ)) :
    LipschitzWith 1 fun y => y - (2 / (ℓ : ℝ)) • ∇ E y := by
  -- `Lip(N) ≤ max{|1 - 0|, |1 - 2|} = 1`
  have h := (strongConvexOn_zero.2 hconv).lipschitzConstant_sub_smul_gradient_le hE hL (2 / ℓ)
  rw [mul_zero, sub_zero, div_mul_cancel₀ _ hℓ.ne', show |(1 : ℝ)| = 1 by norm_num,
    show |(1 : ℝ) - 2| = 1 by norm_num, max_self, ENNReal.ofReal_one, ← ENNReal.coe_one,
    lipschitzConstant_le_iff] at h
  exact lipschitzOnWith_univ.1 h

/-- For `E` convex and differentiable and `ℓ > 0`, the fixed points of `N = id - (2/ℓ)∇E` are
the minimizers of `E`. -/
private lemma fixedPoints_sub_smul_gradient {ℓ : ℝ}
    (hconv : ConvexOn ℝ univ E)
    (hE : Differentiable ℝ E)
    (hℓ : 0 < ℓ) :
    Function.fixedPoints (fun y => y - (2 / ℓ) • ∇ E y) = {y | IsMinOn E univ y} := by
  ext y
  rw [Function.mem_fixedPoints, Function.IsFixedPt, sub_eq_self, smul_eq_zero,
    or_iff_right (by positivity), mem_ofPred_eq,
    hconv.isMinOn_iff_gradient_eq_zero (by simp) (hE y)]

/-- For `ℓ > 0`, a trajectory `x` on `[0, ∞)` rescales to the trajectory `τ ↦ x(2τ/ℓ)` on
`[0, ∞)` of the fixed-point flow of `N = id - (2/ℓ)∇E`. -/
private lemma isTrajectoryOn_fixedPointFlow_Ici {ℓ : ℝ} {x : ℝ → X}
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hℓ : 0 < ℓ)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0)) :
    (ContinuousSystem.fixedPointFlow fun y => y - (2 / ℓ) • ∇ E y).IsTrajectoryOn (fun _ => ())
      (fun τ => x (2 * τ / ℓ)) (Ici 0) := by
  have h := (isTrajectoryOn_iff_fixedPointFlow hF hℓ).1 hx
  rwa [show (fun τ => 2 * τ / ℓ) ⁻¹' Ici (0 : ℝ) = Ici 0 by
    ext τ; simp [le_div_iff₀ hℓ]] at h

/-- **Speed decay through the fixed-point representation**: for `E` convex and differentiable with
`∇E` `ℓ`-Lipschitz and a minimizer, every trajectory of `ẋ = -∇E(x)` on `[0, ∞)` satisfies
`‖∇E(x(t))‖ ≤ ℓ dist(x(0), argmin E) / √(1 + 2ℓt)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remarks 8.11 (ii). -/
@[blueprint "ctds:rem:strongly-convex-gradient-flow:ii:speed"
  (title := "Speed decay of a smooth convex gradient flow")
  (statement := /-- Let $\mathcal{E} : X \to \mathbb{R}$ be convex and differentiable with
    $\nabla \mathcal{E}$ Lipschitz with constant $\ell \ge 0$, and with a minimizer.  Every
    trajectory $x$ of $\dot x = -\nabla \mathcal{E}(x)$ on $[0, \infty)$ satisfies
    \[ \bigl\|\nabla \mathcal{E}\bigl(x(t)\bigr)\bigr\| \le
      \frac{\ell \operatorname{dist}(x(0), \operatorname{argmin} \mathcal{E})}
        {\sqrt{1 + 2\ell t}}, \qquad t \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remarks~8.11~(ii). -/)
  (proof := /-- If $\ell = 0$, $\nabla \mathcal{E}$ is constant and vanishes at the minimizer, so
    both sides are $0$.  Otherwise, $y(\tau) = x(2\tau/\ell)$ is a trajectory of the fixed-point
    flow of $\mathsf{N} = \mathrm{id} - (2/\ell)\nabla \mathcal{E}$
    (\cref{ctds:rem:strongly-convex-gradient-flow:ii:rescaling}), $\mathsf{N}$ is nonexpansive
    (\cref{ctds:ex:gradient-step-contraction:iii} with $\nu = 0$ and step $2/\ell$, where
    $\max\{|1 - 0|, |1 - 2|\} = 1$) and its fixed points are the zeros of
    $\nabla \mathcal{E}$, the minimizers of the convex $\mathcal{E}$.  The residual decay
    (\cref{ctds:thm:fixed-point-flow:ii:residual-decay}) at $\tau = \ell t/2$ gives
    $(2/\ell) \|\nabla \mathcal{E}(x(t))\| \le 2 \operatorname{dist}(x(0), \operatorname{argmin}
    \mathcal{E})/\sqrt{1 + 2\ell t}$. -/)]
theorem norm_gradient_le_div_sqrt {ℓ : NNReal} {x : ℝ → X} {xstar : X} {t : ℝ}
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hconv : ConvexOn ℝ univ E)
    (hE : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hxstar : IsMinOn E univ xstar)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (ht : 0 ≤ t) :
    ‖∇ E (x t)‖ ≤ ℓ * infDist (x 0) {y | IsMinOn E univ y} / √(1 + 2 * ℓ * t) := by
  rcases eq_zero_or_pos ℓ with hℓ | hℓ
  · -- `ℓ = 0`: `∇E` is constant and vanishes at `x⋆`
    subst hℓ
    have h := hL.dist_le_mul (x t) xstar
    rw [NNReal.coe_zero, zero_mul, dist_le_zero,
      (hconv.isMinOn_iff_gradient_eq_zero (by simp) (hE xstar)).1 hxstar] at h
    simp [h]
  have hℓ' : (0 : ℝ) < ℓ := hℓ
  -- the residual decay of the fixed-point flow at `τ = ℓt/2`
  have h := (isTrajectoryOn_fixedPointFlow_Ici hF hℓ' hx).norm_apply_sub_le_two_mul_infDist_div_sqrt
    (lipschitzWith_sub_smul_gradient hconv hE hL hℓ')
    (by rw [fixedPoints_sub_smul_gradient hconv hE hℓ']; exact ⟨xstar, hxstar⟩)
    (t := ℓ * t / 2) (by positivity)
  rw [show 2 * (ℓ * t / 2) / (ℓ : ℝ) = t by field_simp, mul_zero, zero_div,
    show 4 * ((ℓ : ℝ) * t / 2) = 2 * ℓ * t by ring, fixedPoints_sub_smul_gradient hconv hE hℓ',
    sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)] at h
  -- `‖N(y) - y‖ = (2/ℓ)‖∇E(y)‖`
  calc ‖∇ E (x t)‖ = ℓ / 2 * (2 / ℓ * ‖∇ E (x t)‖) := by field_simp
    _ ≤ ℓ / 2 * (2 * infDist (x 0) {y | IsMinOn E univ y} / √(1 + 2 * ℓ * t)) := by gcongr
    _ = ℓ * infDist (x 0) {y | IsMinOn E univ y} / √(1 + 2 * ℓ * t) := by ring

/-- **An error bound gives exponential decay of the distance to the minimizers**: for `E` convex
and differentiable with `∇E` `ℓ`-Lipschitz, if `σ dist(y, argmin E) ≤ ‖∇E(y)‖` for every `y`,
`σ ≥ 0`, then every trajectory of `ẋ = -∇E(x)` on `[0, ∞)` satisfies
`dist(x(t), argmin E) ≤ e^{-σ²t/ℓ} dist(x(0), argmin E)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remarks 8.11 (iii). -/
@[blueprint "ctds:rem:strongly-convex-gradient-flow:iii"
  (title := "Error bounds give exponential convergence of a smooth convex gradient flow")
  (statement := /-- Let $\mathcal{E} : X \to \mathbb{R}$ be convex and differentiable with
    $\nabla \mathcal{E}$ Lipschitz with constant $\ell \ge 0$, and let $\sigma \ge 0$ with the
    error bound
    \[ \sigma \operatorname{dist}(y, \operatorname{argmin} \mathcal{E}) \le
      \|\nabla \mathcal{E}(y)\|, \qquad y \in X. \]
    Every trajectory $x$ of $\dot x = -\nabla \mathcal{E}(x)$ on $[0, \infty)$ satisfies
    \[ \operatorname{dist}(x(t), \operatorname{argmin} \mathcal{E}) \le e^{-\sigma^2 t/\ell}
      \operatorname{dist}(x(0), \operatorname{argmin} \mathcal{E}), \qquad t \ge 0 \]
    (for $\ell = 0$ the factor is $1$).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remarks~8.11~(iii). -/)
  (proof := /-- If $\ell = 0$, $\nabla \mathcal{E}$ is constant: either $\mathcal{E}$ has no
    minimizer, and both distances are to the empty set and vanish, or $\nabla \mathcal{E} = 0$
    and every point is a minimizer (\cref{thm:convexOn-isMinOn-iff-gradient-eq-zero}), and the
    left side vanishes.  Otherwise rescale time
    as in \cref{ctds:rem:strongly-convex-gradient-flow:ii:speed}: since $\|\mathsf{N}(y) - y\| =
    (2/\ell)\|\nabla \mathcal{E}(y)\|$, the error bound is the linear error bound of the
    nonexpansive $\mathsf{N}$ with constant $2\sigma/\ell$, and
    \cref{ctds:thm:fixed-point-flow:iv} gives the rate $(2\sigma/\ell)^2/2$ in the rescaled time
    $\ell t/2$, that is, $\sigma^2/\ell$ in the original time. -/)]
theorem infDist_le_exp_of_errorBound {ℓ : NNReal} {σ t : ℝ} {x : ℝ → X}
    (hF : ∀ t x, s.F t x () = -∇ E x)
    (hconv : ConvexOn ℝ univ E)
    (hE : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hσ : 0 ≤ σ)
    (hbound : ∀ y, σ * infDist y {z | IsMinOn E univ z} ≤ ‖∇ E y‖)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (ht : 0 ≤ t) :
    infDist (x t) {z | IsMinOn E univ z} ≤
      Real.exp (-σ ^ 2 * t / ℓ) * infDist (x 0) {z | IsMinOn E univ z} := by
  rcases eq_zero_or_pos ℓ with hℓ | hℓ
  · -- `ℓ = 0`: `∇E` is constant, so without a minimizer the set is empty, and with one every
    -- point is a minimizer; either way the left side is `0`
    subst hℓ
    refine le_of_eq_of_le ?_ (mul_nonneg (Real.exp_pos _).le infDist_nonneg)
    rcases eq_empty_or_nonempty {z | IsMinOn E univ z} with hS | ⟨p, hp⟩
    · rw [hS, infDist_empty]
    refine infDist_zero_of_mem ((hconv.isMinOn_iff_gradient_eq_zero (by simp) (hE _)).2 ?_)
    have h := hL.dist_le_mul (x t) p
    rw [NNReal.coe_zero, zero_mul, dist_le_zero,
      (hconv.isMinOn_iff_gradient_eq_zero (by simp) (hE p)).1 hp] at h
    exact h
  have hℓ' : (0 : ℝ) < ℓ := hℓ
  -- the error bound of `N` with constant `2σ/ℓ`, since `‖N(y) - y‖ = (2/ℓ)‖∇E(y)‖`
  have hres : ∀ y, ‖(y - (2 / (ℓ : ℝ)) • ∇ E y) - y‖ = 2 / ℓ * ‖∇ E y‖ := fun y => by
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h := (isTrajectoryOn_fixedPointFlow_Ici hF hℓ' hx).infDist_fixedPoints_le_exp
    (lipschitzWith_sub_smul_gradient hconv hE hL hℓ') (σ := 2 * σ / ℓ) (K := univ)
    (by positivity)
    (fun y _ => by
      rw [fixedPoints_sub_smul_gradient hconv hE hℓ', hres]
      calc 2 * σ / ℓ * infDist y {z | IsMinOn E univ z}
          = 2 / ℓ * (σ * infDist y {z | IsMinOn E univ z}) := by ring
        _ ≤ 2 / ℓ * ‖∇ E y‖ := by gcongr; exact hbound y)
    (mapsTo_univ _ _) (t := ℓ * t / 2) (by positivity)
  rw [show 2 * (ℓ * t / 2) / (ℓ : ℝ) = t by field_simp, mul_zero, zero_div,
    fixedPoints_sub_smul_gradient hconv hE hℓ',
    show -(2 * σ / ℓ) ^ 2 * (ℓ * t / 2) / 2 = -σ ^ 2 * t / ℓ by field_simp] at h
  exact h

/-- **An error bound implies the Polyak–Łojasiewicz inequality**: for `E` differentiable with
`∇E` `ℓ`-Lipschitz and a minimizer `x⋆`, if `σ dist(y, argmin E) ≤ ‖∇E(y)‖` for every `y`,
`σ ≥ 0`, then `(σ²/ℓ)(E(y) - E(x⋆)) ≤ ‖∇E(y)‖²/2` for every `y`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remarks 8.11 (iii). -/
@[blueprint "ctds:rem:strongly-convex-gradient-flow:iii:pl"
  (title := "Error bounds imply the Polyak--Lojasiewicz inequality")
  (statement := /-- Let $\mathcal{E} : X \to \mathbb{R}$ be differentiable with
    $\nabla \mathcal{E}$ Lipschitz with constant $\ell \ge 0$ and a minimizer $x^\star$, and let
    $\sigma \ge 0$ with $\sigma \operatorname{dist}(y, \operatorname{argmin} \mathcal{E}) \le
    \|\nabla \mathcal{E}(y)\|$ for every $y \in X$.  Then $\mathcal{E}$ satisfies the
    Polyak--{\L}ojasiewicz inequality with constant $\sigma^2/\ell$:
    \[ \frac{\sigma^2}{\ell} \bigl(\mathcal{E}(y) - \mathcal{E}(x^\star)\bigr) \le
      \frac{1}{2} \|\nabla \mathcal{E}(y)\|^2, \qquad y \in X \]
    (for $\ell = 0$ the left side is $0$).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remarks~8.11~(iii). -/)
  (proof := /-- For a minimizer $p$, $\nabla \mathcal{E}(p) = 0$, and the descent inequality
    $\mathcal{E}(y) \le \mathcal{E}(p) + \langle \nabla \mathcal{E}(p), y - p \rangle +
    \frac{\ell}{2}\|y - p\|^2$ (the fundamental theorem of calculus along the segment and the
    Lipschitz bound on $\nabla \mathcal{E}$) gives $\mathcal{E}(y) - \mathcal{E}(x^\star) \le
    \frac{\ell}{2}\|y - p\|^2$; taking the infimum over $p$,
    $\mathcal{E}(y) - \mathcal{E}(x^\star) \le \frac{\ell}{2}
    \operatorname{dist}(y, \operatorname{argmin}\mathcal{E})^2$.  If $\sigma > 0$, the error
    bound gives $\operatorname{dist}(y, \operatorname{argmin}\mathcal{E}) \le
    \|\nabla \mathcal{E}(y)\|/\sigma$; multiply by $\sigma^2/\ell$.  If $\sigma = 0$ or
    $\ell = 0$ the left side is $0$. -/)]
theorem mul_sub_le_norm_gradient_sq_of_errorBound {ℓ : NNReal} {σ : ℝ} {xstar : X}
    (hE : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hxstar : IsMinOn E univ xstar)
    (hσ : 0 ≤ σ)
    (hbound : ∀ y, σ * infDist y {z | IsMinOn E univ z} ≤ ‖∇ E y‖)
    (y : X) :
    σ ^ 2 / ℓ * (E y - E xstar) ≤ ‖∇ E y‖ ^ 2 / 2 := by
  have hgap : 0 ≤ E y - E xstar := sub_nonneg.2 (hxstar (mem_univ y))
  rcases eq_zero_or_pos ℓ with hℓ | hℓ
  · subst hℓ
    simp only [NNReal.coe_zero, div_zero, zero_mul]
    positivity
  have hℓ' : (0 : ℝ) < ℓ := hℓ
  -- the descent inequality at a minimizer `p`, where `DE(p) = 0` and `E(p) = E(x⋆)`:
  -- `E(y) - E(x⋆) ≤ ℓ/2 ‖y - p‖²`, so `√(2(E(y) - E(x⋆))/ℓ) ≤ dist(y, argmin E)`
  have hdist : √(2 * (E y - E xstar) / ℓ) ≤ infDist y {z | IsMinOn E univ z} := by
    refine (le_infDist ⟨xstar, hxstar⟩).2 fun p hp => ?_
    have hd := convex_univ.norm_image_sub_sub_le_of_lipschitzOnWith (f' := fderiv ℝ E)
      (fun z _ => (hE z).hasFDerivAt.hasFDerivWithinAt)
      (by simpa [Function.comp_def, gradient] using
            (InnerProductSpace.toDual ℝ X).isometry.lipschitzWith.comp_lipschitzOnWith
              (hL.lipschitzOnWith : LipschitzOnWith ℓ (∇ E) univ))
      (mem_univ p) (mem_univ y)
    rw [(hp.isLocalMin univ_mem).fderiv_eq_zero, zero_apply, sub_zero, Real.norm_eq_abs,
      (le_antisymm (hp (mem_univ xstar)) (hxstar (mem_univ p)) : E p = E xstar)] at hd
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (y - p))]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ hℓ']
    nlinarith [le_abs_self (E y - E xstar)]
  -- the error bound: `σ √(2(E(y) - E(x⋆))/ℓ) ≤ ‖∇E(y)‖`; square it
  have h := (mul_le_mul_of_nonneg_left hdist hσ).trans (hbound y)
  have h2 := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
  calc σ ^ 2 / ℓ * (E y - E xstar) = σ ^ 2 * (2 * (E y - E xstar) / ℓ) / 2 := by ring
    _ ≤ ‖∇ E y‖ ^ 2 / 2 := by gcongr

end GradientFlow
