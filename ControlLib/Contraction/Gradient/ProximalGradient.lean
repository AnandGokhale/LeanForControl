/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Analysis.ConvexAnalysis.MoreauEnvelope
public import ControlLib.Analysis.DiniDeriv
public import ControlLib.Contraction.Nonexpansive.FixedPointIteration
public import ControlLib.Contraction.Nonexpansive.RadialModulus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Architect
import ControlLib.Analysis.ConvexAnalysis.CocoerciveGradient
import ControlLib.Analysis.ConvexAnalysis.StrongConvex
import ControlLib.Contraction.Nonexpansive.Convergence
import ControlLib.Contraction.Nonexpansive.Dichotomy
import ControlLib.Contraction.Nonexpansive.Monotonicity
import ControlLib.Contraction.Systems.ContractionBound
import ControlLib.MatrixAlgebra.SingularValues
import ControlLib.ODEs.ComparisonLemma

/-!
# Proximal gradient dynamics

For the composite problem `min_x E(x) + R(x)`, with `E : X → ℝ` differentiable with an
`ℓ`-Lipschitz gradient and `R : X → EReal` closed, convex and proper, the *proximal gradient
dynamics* with step `γ > 0` are

    ẋ = -x + prox_{γR}(x - γ ∇E(x)) =: F_γ(x).

The minimizers `S` of `E + R` (written `{y | IsMinOn (fun z => (E z : EReal) + R z) univ y}`) are
the equilibria.  Results about solutions are stated on a `ContinuousSystem` whose vector field is
`F_γ` (hypothesis `hF`); the forward–backward iteration `x⁺ = x + F_γ(x)` is a `DiscreteSystem`.
Constants are written inline or fixed by a hypothesis `hα : α = 2 / (4 - γ * ℓ)`.

## Main definitions

* `proximalGradientField γ E R` — the proximal gradient field `F_γ`.

## Main results

* Curves following `ẋ = w(t) - x`: variation of constants and convex invariance.
* Well-posedness and equilibria: `F_γ` is `(2 + γℓ)`-Lipschitz, solutions exist and are unique,
  and the equilibria are the minimizers.
* Energy: `dom R` is forward invariant and the cost `E + R` dissipates at rate `‖F_γ‖²/γ`.
* Nonexpansive representation: for `γℓ ≤ 4` the dynamics are infinitesimally nonexpansive; for
  `γℓ < 4` they are a time-rescaled fixed-point flow of the nonexpansive map
  `N_γ = id + α_γ⁻¹ F_γ`, `α_γ = 2/(4 - γℓ)`.
* Convergence to a minimizer, the speed decay `‖F_γ(x(t))‖ ≤ 2α_γ dist(x(0), S)/√(1 + 4α_γ t)`,
  weak Lyapunov functions, and exponential convergence under an error bound.
* The forward–backward iteration for `γℓ < 2`: an averaged iteration of `N_γ`, with the discrete
  counterparts of these estimates.
* The convergence hierarchy: local curvature gives linear–exponential convergence, strict
  convexity strict contraction, a radial curvature bound a comparison rate, and strong convexity
  of `E` or `R` strong contraction, with the certified rate maximized at `γ⋆ = 2/(ν_E + ℓ)`.
-/

@[expose] public section

open Set Filter Topology Metric Function MeasureTheory

open scoped Gradient RealInnerProductSpace

/-! ## Curves following `ẋ = w(t) - x` -/

section FirstOrderLag

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

-- Port: `../predictiveCoding/Research/Foundations/WellPosedness.lean`,
-- `ContinuousSystem.firstOrderLag_eq_exp_smul_add_integral` (F17.2, line 220); restated for a
-- curve with time constant `1`, with no first-order lag system.
/-- **Variation of constants for `ẋ = w(t) - x`**: if `x` has derivative `w(s) - x(s)` within
`[t₁, t]` at every `s ∈ [t₁, t]`, with `w` continuous there, then
`x(t) = e^{-(t - t₁)} x(t₁) + ∫_{t₁}^{t} e^{-(t - s)} w(s) ds`. -/
@[blueprint "lem:eq-exp-smul-add-integral-of-hasDerivWithinAt-sub"
  (title := "Variation of constants for a first-order lag")
  (latexEnv := "lemma")
  (statement := /-- Let $V$ be a real Banach space, $t_1 \le t$, $w : \mathbb{R} \to V$
    continuous on $[t_1, t]$, and $x : \mathbb{R} \to V$ with derivative
    $\dot x(s) = w(s) - x(s)$, within $[t_1, t]$, at every $s \in [t_1, t]$.  Then
    \[ x(t) = e^{-(t - t_1)} x(t_1) + \int_{t_1}^{t} e^{-(t - s)} w(s) \, ds. \] -/)
  (proof := /-- The curve $y(s) = e^{s} x(s)$ has derivative
    $e^{s} (\dot x(s) + x(s)) = e^{s} w(s)$ within $[t_1, t]$, a continuous function there.  The
    fundamental theorem of calculus gives
    $e^{t} x(t) - e^{t_1} x(t_1) = \int_{t_1}^{t} e^{s} w(s) \, ds$; multiply by $e^{-t}$. -/)]
theorem eq_exp_smul_add_integral_of_hasDerivWithinAt_sub {x w : ℝ → V} {t₁ t : ℝ}
    (ht : t₁ ≤ t)
    (hw : ContinuousOn w (Icc t₁ t))
    (hx : ∀ s ∈ Icc t₁ t, HasDerivWithinAt x (w s - x s) (Icc t₁ t) s) :
    x t = Real.exp (-(t - t₁)) • x t₁ + ∫ s in t₁..t, Real.exp (-(t - s)) • w s := by
  have hxc : ContinuousOn x (Icc t₁ t) := fun s hs => (hx s hs).continuousWithinAt
  -- `y(s) = e^{s} x(s)` has right derivative `e^{s} w(s)` on `(t₁, t)`
  have hderiv : ∀ s ∈ Ioo t₁ t,
      HasDerivWithinAt (fun r => Real.exp r • x r) (Real.exp s • w s) (Ioi s) s := fun s hs => by
    have hmem : Icc t₁ t ∈ 𝓝[>] s := mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
    have h := ((Real.hasDerivAt_exp s).hasDerivWithinAt.smul
      (hx s (Ioo_subset_Icc_self hs))).mono_of_mem_nhdsWithin hmem
    convert h using 1
    module
  -- the fundamental theorem of calculus on `[t₁, t]`, then multiply by `e^{-t}`
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    (f := fun r => Real.exp r • x r) ht
    (Real.continuous_exp.continuousOn.smul hxc) hderiv
    ((Real.continuous_exp.continuousOn.smul hw).intervalIntegrable_of_Icc ht)
  have hint : ∫ s in t₁..t, Real.exp (-(t - s)) • w s =
      Real.exp (-t) • ∫ s in t₁..t, Real.exp s • w s := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [smul_smul, ← Real.exp_add]
    congr 2
    ring
  rw [hint, hFTC, smul_sub, smul_smul, smul_smul, ← Real.exp_add, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, one_smul, show -t + t₁ = -(t - t₁) by ring]
  abel

-- Port: `../predictiveCoding/Research/Foundations/WellPosedness.lean`,
-- `ContinuousSystem.firstOrderLag_mem_of_convex` (F17.3, line 265); restated for a curve with time
-- constant `1`, with no first-order lag system.
/-- **Convex invariance for `ẋ = w(t) - x`**: if the input `w` is continuous on `[a, b]` with
values in a closed convex set `C`, and `x` follows `ẋ = w(t) - x` on `[a, b]` from `x(a) ∈ C`,
then `x(t) ∈ C` for every `t ∈ [a, b]`. -/
@[blueprint "lem:mem-of-hasDerivWithinAt-sub-of-mem"
  (title := "Convex invariance for a first-order lag")
  (latexEnv := "lemma")
  (statement := /-- Let $V$ be a real Banach space, $C \subseteq V$ closed and convex, $a \le b$,
    $w : \mathbb{R} \to V$ continuous on $[a, b]$ with $w(s) \in C$ for $s \in [a, b]$, and
    $x : \mathbb{R} \to V$ with derivative $\dot x(s) = w(s) - x(s)$, within $[a, b]$, at every
    $s \in [a, b]$.  If $x(a) \in C$, then $x(t) \in C$ for every $t \in [a, b]$. -/)
  (proof := /-- Fix $t \in [a, b]$.  The closed convex set $C$ is the intersection of the closed
    half-spaces that contain it, so it suffices to find, for every continuous linear functional
    $\ell$, a point $c \in C$ with $\ell(x(t)) \le \ell(c)$.  Let
    $m = \max_{s \in [a, t]} \ell(w(s)) = \ell(w(s_0))$ and $\lambda = e^{-(t - a)}$.  By
    variation of constants (\cref{lem:eq-exp-smul-add-integral-of-hasDerivWithinAt-sub}), and as
    the weights $e^{-(t - s)}$ integrate to $1 - \lambda$ over $[a, t]$,
    \[ \ell(x(t)) = \lambda \ell(x(a)) + \int_a^t e^{-(t - s)} \ell(w(s)) \, ds \le
      \lambda \ell(x(a)) + (1 - \lambda) m. \]
    This convex combination is at most $\ell(x(a))$ or at most $\ell(w(s_0))$, with
    $x(a), w(s_0) \in C$. -/)]
theorem mem_of_hasDerivWithinAt_sub_of_mem {C : Set V} {x w : ℝ → V} {a b : ℝ}
    (hC : Convex ℝ C)
    (hCc : IsClosed C)
    (hw : ContinuousOn w (Icc a b))
    (hwC : ∀ s ∈ Icc a b, w s ∈ C)
    (hx : ∀ s ∈ Icc a b, HasDerivWithinAt x (w s - x s) (Icc a b) s)
    (hxa : x a ∈ C) :
    ∀ t ∈ Icc a b, x t ∈ C := by
  intro t ht
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  -- `C` is the intersection of the closed half-spaces that contain it
  rw [← iInter_halfSpaces_eq hC hCc]
  simp only [mem_iInter, mem_ofPred_eq]
  intro l
  set lam := Real.exp (-(t - a))
  have hlam1 : lam ≤ 1 := Real.exp_le_one_iff.2 (by linarith [ht.1])
  -- `l ∘ w` attains its maximum `m` on `[a, t]`
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 ht.1)
    (l.continuous.comp_continuousOn (hw.mono hsub))
  set m := l (w s₀)
  -- the weights `e^{-(t - s)}` integrate to `1 - λ` over `[a, t]`
  have hweight : ∫ s in a..t, Real.exp (-(t - s)) = 1 - lam := by
    have hd : ∀ s ∈ uIcc a t,
        HasDerivAt (fun r => Real.exp (-(t - r))) (Real.exp (-(t - s))) s := fun s _ => by
      simpa using ((hasDerivAt_id' s).const_sub t).neg.exp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun s => Real.exp (-(t - s))).intervalIntegrable a t)]
    simp [lam]
  -- variation of constants:
  -- `l(x(t)) = λ l(x(a)) + ∫ e^{-(t - s)} l(w(s)) ds ≤ λ l(x(a)) + (1 - λ) m`
  have hwcont : ContinuousOn (fun s => Real.exp (-(t - s)) • w s) (Icc a t) :=
    (by fun_prop : Continuous fun s => Real.exp (-(t - s))).continuousOn.smul (hw.mono hsub)
  have hlx : l (x t) ≤ lam * l (x a) + (1 - lam) * m := by
    rw [eq_exp_smul_add_integral_of_hasDerivWithinAt_sub ht.1 (hw.mono hsub)
      (fun s hs => (hx s (hsub hs)).mono hsub), map_add, map_smul, smul_eq_mul,
      ← ContinuousLinearMap.intervalIntegral_comp_comm l (hwcont.intervalIntegrable_of_Icc ht.1)]
    have hle : ∫ s in a..t, l (Real.exp (-(t - s)) • w s) ≤
        ∫ s in a..t, Real.exp (-(t - s)) * m := by
      refine intervalIntegral.integral_mono_on ht.1
        ((l.continuous.comp_continuousOn hwcont).intervalIntegrable_of_Icc ht.1)
        ((by fun_prop : Continuous fun s => Real.exp (-(t - s)) * m).intervalIntegrable _ _)
        fun s hs => ?_
      rw [map_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hmax hs) (Real.exp_pos _).le
    rw [intervalIntegral.integral_mul_const, hweight] at hle
    linarith
  -- a convex combination is at most the larger of the two values
  by_cases h : m ≤ l (x a)
  · exact ⟨x a, hxa, by nlinarith [Real.exp_pos (-(t - a))]⟩
  · exact ⟨w s₀, hwC s₀ (hsub hs₀), by nlinarith [Real.exp_pos (-(t - a))]⟩

end FirstOrderLag

/-! ## The proximal gradient field -/

section Field

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

-- Port: `../predictiveCoding/Research/Foundations/ProximalGradient/Defs.lean`,
-- `proximalGradientField` (line 39), as-is.
/-- **The proximal gradient field** `F_γ(x) = -x + prox_{γR}(x - γ ∇E(x))` of the composite
problem `min E + R` with step `γ`.  Its speed is `‖F_γ(x)‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (8.39). -/
@[blueprint "ctds:eq:proximal-gradient-dynamics"
  (title := "Proximal gradient field")
  (statement := /-- Let $X$ be a real inner product space, $\mathcal{E} : X \to \mathbb{R}$,
    $R : X \to \mathbb{R} \cup \{+\infty\}$ and $\gamma \in \mathbb{R}$.  The \emph{proximal
    gradient field} of the composite problem $\min_x \mathcal{E}(x) + R(x)$ with step $\gamma$ is
    \[ F_{\mathrm{prox},\gamma}(x) = -x + \operatorname{prox}_{\gamma R}\bigl(x - \gamma \nabla
      \mathcal{E}(x)\bigr), \]
    and the \emph{proximal gradient dynamics} are $\dot x = F_{\mathrm{prox},\gamma}(x)$.  Their
    speed is $\|F_{\mathrm{prox},\gamma}(x)\|$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(8.39). -/)]
noncomputable def proximalGradientField [CompleteSpace X] (γ : ℝ) (E : X → ℝ) (R : X → EReal)
    (x : X) : X :=
  -x + prox γ R (x - γ • ∇ E x)

/-- **The forward–backward step**: the proximal point of the gradient step from `x` is
`x + F_γ(x)`, that is, `prox_{γR}(x - γ ∇E(x)) = x + F_γ(x)`. -/
@[blueprint "lem:prox-sub-smul-gradient-eq-add-proximalGradientField"
  (title := "The forward--backward step")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real Hilbert space, $\mathcal{E} : X \to \mathbb{R}$,
    $R : X \to \mathbb{R} \cup \{+\infty\}$ and $\gamma \in \mathbb{R}$.  For $x \in X$,
    \[ \operatorname{prox}_{\gamma R}\bigl(x - \gamma \nabla \mathcal{E}(x)\bigr) =
      x + F_{\mathrm{prox},\gamma}(x) \]
    (\cref{ctds:eq:proximal-gradient-dynamics}). -/)
  (proof := /-- The definition of $F_{\mathrm{prox},\gamma}$. -/)]
theorem prox_sub_smul_gradient_eq_add_proximalGradientField [CompleteSpace X] {γ : ℝ}
    {E : X → ℝ} {R : X → EReal} (x : X) :
    prox γ R (x - γ • ∇ E x) = x + proximalGradientField γ E R x := by
  rw [proximalGradientField, add_neg_cancel_left]

variable [FiniteDimensional ℝ X] {E : X → ℝ} {R : X → EReal} {γ : ℝ}

-- Port: `../predictiveCoding/Research/Foundations/ProximalGradient/GradientFlow.lean`,
-- `proximalGradientField_zero` (line 33), as-is.
/-- **Without a regularizer the dynamics are a rescaled gradient flow**: for `R = 0` and
`γ > 0`, `F_γ(x) = -γ ∇E(x)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 8.4.2. -/
@[blueprint "ctds:eq:proximal-gradient-dynamics:zero"
  (title := "Proximal gradient field without a regularizer")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space,
    $\mathcal{E} : X \to \mathbb{R}$ and $\gamma > 0$.  For $R = 0$ the proximal gradient field
    (\cref{ctds:eq:proximal-gradient-dynamics}) is the rescaled negative gradient,
    $F_{\mathrm{prox},\gamma}(x) = -\gamma \nabla \mathcal{E}(x)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~8.4.2. -/)
  (proof := /-- The zero function is closed, convex and proper, and its subdifferential at every
    point contains $0$.  By the proximal optimality condition, $\operatorname{prox}_{\gamma 0}(v)
    = v$ for every $v$, so $F_{\mathrm{prox},\gamma}(x) = -x + x - \gamma \nabla \mathcal{E}(x)$.
    -/)]
theorem proximalGradientField_zero (hγ : 0 < γ) (x : X) :
    proximalGradientField γ E 0 x = -(γ • ∇ E x) := by
  -- the zero function is linear, `x ↦ ⟪0, x⟫`, with proximal operator the identity
  have h0 : (0 : X → EReal) = fun x => ((⟪(0 : X), x⟫ : ℝ) : EReal) := by
    funext x
    simp
  rw [proximalGradientField, h0, prox_inner hγ, smul_zero, sub_zero]
  abel

/-! ### Well-posedness and equilibria -/

-- Port: `../predictiveCoding/Research/Foundations/ProximalGradient/Basic.lean`,
-- `lipschitzWith_proximalGradientField` (line 48), as-is (no convexity of `E`).
/-- **The proximal gradient field is Lipschitz**: for `R` closed, convex and proper, `γ > 0` and
`∇E` `ℓ`-Lipschitz, `F_γ` is Lipschitz with constant `2 + γℓ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.23 (i). -/
@[blueprint "ctds:prop:proximal-gradient-basics:i:lipschitz"
  (title := "The proximal gradient field is Lipschitz")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space,
    $R : X \to \mathbb{R} \cup \{+\infty\}$ proper, lower semicontinuous and convex
    (\cref{ctds:sec:composite-optimization:closed-convex-proper}), $\gamma > 0$, and
    $\mathcal{E} : X \to \mathbb{R}$ with $\nabla \mathcal{E}$ Lipschitz with constant
    $\ell \ge 0$.  Then the proximal gradient field (\cref{ctds:eq:proximal-gradient-dynamics}) is
    Lipschitz with constant $2 + \gamma\ell$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.23~(i). -/)
  (proof := /-- For $x, y \in X$,
    \[ \|F_{\mathrm{prox},\gamma}(x) - F_{\mathrm{prox},\gamma}(y)\| \le
      \|(x - y) - \gamma(\nabla \mathcal{E}(x) - \nabla \mathcal{E}(y))\| + \|x - y\|
      \le (2 + \gamma\ell) \|x - y\|, \]
    by the triangle inequality, the nonexpansivity of the proximal operator, and the Lipschitz
    bound on $\nabla \mathcal{E}$. -/)]
theorem lipschitzWith_proximalGradientField {ℓ : NNReal}
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hL : LipschitzWith ℓ (∇ E)) :
    LipschitzWith (2 + γ * ℓ).toNNReal (proximalGradientField γ E R) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  calc ‖proximalGradientField γ E R x - proximalGradientField γ E R y‖
      = ‖(prox γ R (x - γ • ∇ E x) - prox γ R (y - γ • ∇ E y)) - (x - y)‖ := by
        simp only [proximalGradientField]
        congr 1
        abel
    _ ≤ ‖prox γ R (x - γ • ∇ E x) - prox γ R (y - γ • ∇ E y)‖ + ‖x - y‖ := norm_sub_le _ _
    -- the proximal operator is nonexpansive
    _ ≤ ‖(x - y) - γ • (∇ E x - ∇ E y)‖ + ‖x - y‖ := by
        gcongr
        simpa [smul_sub, sub_sub_sub_comm] using
          (lipschitzWith_prox hR hγ).norm_sub_le (x - γ • ∇ E x) (y - γ • ∇ E y)
    -- the Lipschitz bound on `∇E`
    _ ≤ (‖x - y‖ + γ * (ℓ * ‖x - y‖)) + ‖x - y‖ := by
        gcongr
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg hγ.le]
        gcongr
        exact hL.norm_sub_le x y
    _ = (2 + γ * ℓ) * ‖x - y‖ := by ring

/-- **The proximal gradient field is continuous** for `R` closed, convex and proper, `γ > 0` and
`∇E` continuous. -/
@[blueprint "lem:continuous-proximalGradientField"
  (title := "The proximal gradient field is continuous")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space,
    $R : X \to \mathbb{R} \cup \{+\infty\}$ proper, lower semicontinuous and convex, $\gamma > 0$,
    and $\mathcal{E} : X \to \mathbb{R}$ with $\nabla \mathcal{E}$ continuous.  Then the proximal
    gradient field (\cref{ctds:eq:proximal-gradient-dynamics}) is continuous. -/)
  (proof := /-- $F_{\mathrm{prox},\gamma}(x) = -x + \operatorname{prox}_{\gamma R}(x - \gamma
    \nabla \mathcal{E}(x))$, and the proximal operator is nonexpansive
    (\cref{ctds:lemma:prox:iii:lipschitz}), hence continuous. -/)]
theorem continuous_proximalGradientField
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hg : Continuous (∇ E)) :
    Continuous (proximalGradientField γ E R) :=
  continuous_id.neg.add ((lipschitzWith_prox hR hγ).continuous.comp
    (continuous_id.sub (hg.const_smul γ)))

-- Port: `../predictiveCoding/Research/Foundations/ProximalGradient/Basic.lean`,
-- `proximalGradientField_eq_zero_iff_mem_subdifferential` (line 90), as-is.
/-- **Equilibria and the subdifferential**: for `R` closed, convex and proper and `γ > 0`,
`F_γ(x) = 0` if and only if `-∇E(x) ∈ ∂R(x)`, that is, `0 ∈ ∇E(x) + ∂R(x)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.23 (i). -/
@[blueprint "ctds:prop:proximal-gradient-basics:i:subdifferential"
  (title := "Equilibria of the proximal gradient field")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space,
    $R : X \to \mathbb{R} \cup \{+\infty\}$ proper, lower semicontinuous and convex,
    $\mathcal{E} : X \to \mathbb{R}$ and $\gamma > 0$.  Then
    $F_{\mathrm{prox},\gamma}(x^\star) = 0$ (\cref{ctds:eq:proximal-gradient-dynamics}) if and
    only if $0 \in \nabla \mathcal{E}(x^\star) + \partial R(x^\star)$
    (\cref{ctds:sec:composite-optimization:subdifferential}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.23~(i). -/)
  (proof := /-- $F_{\mathrm{prox},\gamma}(x^\star) = 0$ says $x^\star =
    \operatorname{prox}_{\gamma R}(x^\star - \gamma \nabla \mathcal{E}(x^\star))$.  By the
    proximal optimality condition this holds if and only if
    $\gamma^{-1}\bigl((x^\star - \gamma \nabla \mathcal{E}(x^\star)) - x^\star\bigr)
    = -\nabla \mathcal{E}(x^\star) \in \partial R(x^\star)$. -/)]
theorem proximalGradientField_eq_zero_iff_neg_gradient_mem_subdifferential {x : X}
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ) :
    proximalGradientField γ E R x = 0 ↔ -∇ E x ∈ subdifferential R x := by
  -- `F_γ(x) = 0` says `x = prox_{γR}(x - γ∇E(x))`: the proximal optimality condition
  rw [proximalGradientField, neg_add_eq_zero, eq_prox_iff hR hγ, sub_sub_cancel_left, smul_neg,
    smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]

-- Port: `../predictiveCoding/Research/Foundations/Averaged.lean`,
-- `proximalGradientField_eq_zero_iff_mem_minimizers` (line 175); restated with the composite
-- Fermat rule `isMinOn_add_iff_neg_gradient_mem_subdifferential`.
/-- **Equilibria are minimizers**: for `R` closed, convex and proper, `γ > 0`, and `E` convex on
`dom R` and differentiable at `x`, `F_γ(x) = 0` if and only if `x` minimizes `E + R`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.23 (i). -/
@[blueprint "ctds:prop:proximal-gradient-basics:i"
  (title := "Equilibria of the proximal gradient dynamics are the minimizers")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space,
    $R : X \to \mathbb{R} \cup \{+\infty\}$ proper, lower semicontinuous and convex, $\gamma > 0$,
    and $\mathcal{E} : X \to \mathbb{R}$ convex on $\operatorname{dom} R$ and differentiable at
    $x^\star$.  Then $F_{\mathrm{prox},\gamma}(x^\star) = 0$
    (\cref{ctds:eq:proximal-gradient-dynamics}) if and only if $x^\star$ minimizes
    $\mathcal{E} + R$ on $X$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.23~(i). -/)
  (proof := /-- By \cref{ctds:prop:proximal-gradient-basics:i:subdifferential},
    $F_{\mathrm{prox},\gamma}(x^\star) = 0$ if and only if
    $-\nabla \mathcal{E}(x^\star) \in \partial R(x^\star)$, which is equivalent to
    $x^\star$ minimizing $\mathcal{E} + R$ by the composite Fermat rule
    (\cref{ctds:lemma:composite-Fermat:ii}). -/)]
theorem proximalGradientField_eq_zero_iff_isMinOn {x : X}
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ (effectiveDomain R) E)
    (hd : DifferentiableAt ℝ E x) :
    proximalGradientField γ E R x = 0 ↔ IsMinOn (fun y => (E y : EReal) + R y) univ x := by
  rw [proximalGradientField_eq_zero_iff_neg_gradient_mem_subdifferential hR hγ,
    isMinOn_add_iff_neg_gradient_mem_subdifferential hE hR.isConvex hR.isProper hd]

/-- **The equilibria are the minimizers**, as sets: for `R` closed, convex and proper, `γ > 0`,
and `E` convex and differentiable, the zero set of `F_γ` is the set `S` of minimizers of
`E + R`. -/
@[blueprint "lem:setOf-proximalGradientField-eq-zero"
  (title := "The equilibrium set of the proximal gradient dynamics")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space,
    $R : X \to \mathbb{R} \cup \{+\infty\}$ proper, lower semicontinuous and convex, $\gamma > 0$,
    and $\mathcal{E} : X \to \mathbb{R}$ convex and differentiable.  The zero set
    $\{x : F_{\mathrm{prox},\gamma}(x) = 0\}$ (\cref{ctds:eq:proximal-gradient-dynamics}) is the
    set $S$ of minimizers of $\mathcal{E} + R$. -/)
  (proof := /-- $\mathcal{E}$ is convex on $\operatorname{dom} R$, and
    \cref{ctds:prop:proximal-gradient-basics:i} applies at every point. -/)]
theorem setOf_proximalGradientField_eq_zero
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E) :
    {x | proximalGradientField γ E R x = 0} =
      {x | IsMinOn (fun y => (E y : EReal) + R y) univ x} := by
  ext x
  exact proximalGradientField_eq_zero_iff_isMinOn hR hγ
    (hE.subset (subset_univ _) hR.isConvex.convex_effectiveDomain) (hd x)

/-! ### Two-point estimates -/

-- Port: `../predictiveCoding/Research/Foundations/Operators.lean`,
-- `inner_forwardBackwardField_sub_le_aux` (line 96, private there), with `J = prox_{γR}`.
/-- **The firm nonexpansivity estimate of the proximal gradient field**: for `R` closed, convex
and proper and `γ > 0`, with `ΔF = F_γ(x) - F_γ(y)` and `Δg = ∇E(x) - ∇E(y)`,
`⟪x - y, ΔF⟫ ≤ -‖ΔF‖² - γ ⟪ΔF, Δg⟫ - γ ⟪x - y, Δg⟫`.  No hypothesis on `E` is needed.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (8.45). -/
@[blueprint "ctds:eq:proxgrad-firm-expanded"
  (title := "Firm nonexpansivity estimate of the proximal gradient field")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space,
    $R : X \to \mathbb{R} \cup \{+\infty\}$ proper, lower semicontinuous and convex,
    $\mathcal{E} : X \to \mathbb{R}$ and $\gamma > 0$.  For $x, y \in X$, with
    $\Delta F = F_{\mathrm{prox},\gamma}(x) - F_{\mathrm{prox},\gamma}(y)$
    (\cref{ctds:eq:proximal-gradient-dynamics}) and
    $\Delta g = \nabla \mathcal{E}(x) - \nabla \mathcal{E}(y)$,
    \[ \langle x - y, \Delta F \rangle \le -\|\Delta F\|^2 - \gamma \langle \Delta F, \Delta g
      \rangle - \gamma \langle x - y, \Delta g \rangle. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(8.45). -/)
  (proof := /-- The points $x + F_{\mathrm{prox},\gamma}(x)$ and $y + F_{\mathrm{prox},\gamma}(y)$
    are the proximal points of $x - \gamma \nabla \mathcal{E}(x)$ and
    $y - \gamma \nabla \mathcal{E}(y)$.  Firm nonexpansivity of the proximal operator bounds
    $\|(x - y) + \Delta F\|^2$ by $\langle (x - y) + \Delta F, (x - y) - \gamma \Delta g \rangle$.
    Expanding both sides and cancelling $\|x - y\|^2$ gives the estimate. -/)]
theorem inner_sub_proximalGradientField_sub_le
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (x y : X) :
    ⟪x - y, proximalGradientField γ E R x - proximalGradientField γ E R y⟫ ≤
      -‖proximalGradientField γ E R x - proximalGradientField γ E R y‖ ^ 2
        - γ * ⟪proximalGradientField γ E R x - proximalGradientField γ E R y, ∇ E x - ∇ E y⟫
        - γ * ⟪x - y, ∇ E x - ∇ E y⟫ := by
  -- `z + F_γ(z)` is the proximal point of `z - γ∇E(z)`: firm nonexpansivity of the proximal
  -- operator, expanded
  have h := norm_prox_sub_prox_sq_le hR hγ (x - γ • ∇ E x) (y - γ • ∇ E y)
  rw [prox_sub_smul_gradient_eq_add_proximalGradientField,
    prox_sub_smul_gradient_eq_add_proximalGradientField,
    show x + proximalGradientField γ E R x - (y + proximalGradientField γ E R y) =
      (x - y) +(proximalGradientField γ E R x - proximalGradientField γ E R y) by abel,
    show x - γ • ∇ E x - (y - γ • ∇ E y) = (x - y) - γ • (∇ E x - ∇ E y) by
      rw [smul_sub]; abel] at h
  set ΔF := proximalGradientField γ E R x - proximalGradientField γ E R y
  set Δg := ∇ E x - ∇ E y
  set d := x - y
  clear_value ΔF Δg d
  have e : ⟪d + ΔF, d - γ • Δg⟫ = ‖d‖ ^ 2 - γ * ⟪d, Δg⟫ + ⟪d, ΔF⟫ - γ * ⟪ΔF, Δg⟫ := by
    rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm ΔF d]
    ring
  rw [norm_add_sq_real, e] at h
  linarith

-- Port: `../predictiveCoding/Research/Foundations/Operators.lean`,
-- `cocoerciveOnWith_neg_forwardBackwardField` (line 142), and
-- `../predictiveCoding/Research/Foundations/Averaged.lean`,
-- `cocoerciveOnWith_neg_proximalGradientField` (line 69); cocoercivity written as the inequality.
/-- **The residual estimate**: for `R` closed, convex and proper, `γ > 0`, and `E` convex and
differentiable with `∇E` `ℓ`-Lipschitz,
`⟪x - y, F_γ(x) - F_γ(y)⟫ ≤ -(1 - γℓ/4) ‖F_γ(x) - F_γ(y)‖²`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (8.46a). -/
@[blueprint "ctds:eq:proxgrad-firm-residual"
  (title := "Residual estimate of the proximal gradient field")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space,
    $R : X \to \mathbb{R} \cup \{+\infty\}$ proper, lower semicontinuous and convex, $\gamma > 0$,
    and $\mathcal{E} : X \to \mathbb{R}$ convex and differentiable with $\nabla \mathcal{E}$
    Lipschitz with constant $\ell \ge 0$.  For $x, y \in X$,
    \[ \langle x - y, F_{\mathrm{prox},\gamma}(x) - F_{\mathrm{prox},\gamma}(y) \rangle \le
      -\Bigl(1 - \frac{\gamma\ell}{4}\Bigr)
      \|F_{\mathrm{prox},\gamma}(x) - F_{\mathrm{prox},\gamma}(y)\|^2 \]
    (\cref{ctds:eq:proximal-gradient-dynamics}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(8.46a). -/)
  (proof := /-- Write $\Delta F$, $\Delta g$ as in \cref{ctds:eq:proxgrad-firm-expanded}.  The
    Baillon--Haddad inequality combined with Cauchy--Schwarz and Young's inequality
    (\cref{lem:convexOn-neg-inner-sub-inner-gradient-le} with $u = \Delta F$) gives
    $-\langle \Delta F, \Delta g \rangle - \langle x - y, \Delta g \rangle \le \frac{\ell}{4}
    \|\Delta F\|^2$.  Multiplied by $\gamma$, this bounds the last two terms of
    \cref{ctds:eq:proxgrad-firm-expanded} by $\frac{\gamma\ell}{4} \|\Delta F\|^2$. -/)]
theorem inner_sub_proximalGradientField_sub_le_neg_mul_norm_sq {ℓ : NNReal}
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (x y : X) :
    ⟪x - y, proximalGradientField γ E R x - proximalGradientField γ E R y⟫ ≤
      -(1 - γ * ℓ / 4) * ‖proximalGradientField γ E R x - proximalGradientField γ E R y‖ ^ 2 := by
  have h := inner_sub_proximalGradientField_sub_le (E := E) hR hγ x y
  -- `-⟪ΔF, Δg⟫ - ⟪x - y, Δg⟫ ≤ ℓ/4 ‖ΔF‖²`: Baillon–Haddad with Cauchy–Schwarz and Young
  have key := hE.neg_inner_sub_inner_gradient_le hd
    (LipschitzWith.inner_sub_sub_le hL.norm_sub_le) ℓ.coe_nonneg x y
    (proximalGradientField γ E R x - proximalGradientField γ E R y)
  nlinarith [mul_le_mul_of_nonneg_left key hγ.le]

-- Port: `../predictiveCoding/Research/Foundations/Averaged.lean`,
-- `oneSidedLipschitz_proximalGradientField_add_smul_gradient_le` (line 79), and
-- `../predictiveCoding/Research/Foundations/ProximalGradient/Hierarchy.lean`,
-- `inner_proximalGradientField_add_inner_gradient_le` (line 208, private there).
/-- **The gradient estimate**: for `R` closed, convex and proper, `γ > 0`, and `E` convex and
differentiable with `∇E` `ℓ`-Lipschitz,
`⟪x - y, F_γ(x) - F_γ(y)⟫ ≤ -γ (1 - γℓ/4) ⟪x - y, ∇E(x) - ∇E(y)⟫`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (8.46b). -/
@[blueprint "ctds:eq:proxgrad-firm-gradient"
  (title := "Gradient estimate of the proximal gradient field")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of \cref{ctds:eq:proxgrad-firm-residual}, for
    $x, y \in X$,
    \[ \langle x - y, F_{\mathrm{prox},\gamma}(x) - F_{\mathrm{prox},\gamma}(y) \rangle \le
      -\gamma\Bigl(1 - \frac{\gamma\ell}{4}\Bigr)
      \langle x - y, \nabla \mathcal{E}(x) - \nabla \mathcal{E}(y) \rangle. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(8.46b). -/)
  (proof := /-- Write $\Delta F$, $\Delta g$ as in \cref{ctds:eq:proxgrad-firm-expanded}.  By
    Cauchy--Schwarz and Young's inequality, $-\gamma \langle \Delta F, \Delta g \rangle \le
    \|\Delta F\|^2 + \frac{\gamma^2}{4} \|\Delta g\|^2$; the first summand cancels the first term
    of \cref{ctds:eq:proxgrad-firm-expanded}, and the Baillon--Haddad inequality
    (\cref{lem:convexOn-cocoercive-gradient}) bounds the second by
    $\frac{\gamma^2 \ell}{4} \langle x - y, \Delta g \rangle$. -/)]
theorem inner_sub_proximalGradientField_sub_le_neg_mul_inner_gradient {ℓ : NNReal}
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (x y : X) :
    ⟪x - y, proximalGradientField γ E R x - proximalGradientField γ E R y⟫ ≤
      -(γ * (1 - γ * ℓ / 4)) * ⟪x - y, ∇ E x - ∇ E y⟫ := by
  set ΔF := proximalGradientField γ E R x - proximalGradientField γ E R y
  set Δg := ∇ E x - ∇ E y
  have h := inner_sub_proximalGradientField_sub_le (E := E) hR hγ x y
  -- Baillon–Haddad: `‖Δg‖² ≤ ℓ ⟪Δg, x - y⟫`
  have hco := hE.cocoercive_gradient hd hL x y
  rw [real_inner_comm] at hco
  -- Cauchy–Schwarz and Young: `-γ ⟪ΔF, Δg⟫ ≤ γ ‖ΔF‖ ‖Δg‖ ≤ ‖ΔF‖² + γ²/4 ‖Δg‖²`
  have hcs := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (abs_real_inner_le_norm ΔF Δg)) hγ.le
  have hyoung : γ * (‖ΔF‖ * ‖Δg‖) ≤ ‖ΔF‖ ^ 2 + γ ^ 2 / 4 * ‖Δg‖ ^ 2 := by
    nlinarith [sq_nonneg (‖ΔF‖ - γ / 2 * ‖Δg‖)]
  have hco' := mul_le_mul_of_nonneg_left hco (by positivity : (0 : ℝ) ≤ γ ^ 2 / 4)
  nlinarith

/-! ### The nonexpansive representation -/

-- Port: `../predictiveCoding/Research/Foundations/Averaged.lean`,
-- `lipschitzOnWith_one_proximalNonexpansiveMap` (line 194), with `K = univ` and `N_γ` inline.
/-- **The map `N_γ` is nonexpansive**: for `R` closed, convex and proper, `γ > 0`, `E` convex
and differentiable with `∇E` `ℓ`-Lipschitz, and `γℓ < 4`, the map `N_γ = id + α_γ⁻¹ F_γ` with
`α_γ = 2/(4 - γℓ)` is `1`-Lipschitz.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.23 (iii),
equation (8.41). -/
@[blueprint "ctds:prop:proximal-gradient-basics:iii:nonexpansive"
  (title := "The nonexpansive map of the proximal gradient dynamics")
  (statement := /-- Under the hypotheses of \cref{ctds:eq:proxgrad-firm-residual}, let
    $\gamma\ell < 4$ and $\alpha_\gamma = 2/(4 - \gamma\ell)$.  Then the map
    $N_\gamma = \mathrm{id} + \alpha_\gamma^{-1} F_{\mathrm{prox},\gamma}$ is nonexpansive.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.23~(iii), equation~(8.41). -/)
  (proof := /-- With $\Delta F$ as in \cref{ctds:eq:proxgrad-firm-expanded},
    $\|N_\gamma(x) - N_\gamma(y)\|^2 = \|x - y\|^2 + 2\alpha_\gamma^{-1} \langle x - y, \Delta F
    \rangle + \alpha_\gamma^{-2} \|\Delta F\|^2$.  Since $\alpha_\gamma^{-1} = 2(1 - \gamma\ell/4)$,
    the residual estimate (\cref{ctds:eq:proxgrad-firm-residual}) bounds the middle term by
    $-\alpha_\gamma^{-2} \|\Delta F\|^2$, so $\|N_\gamma(x) - N_\gamma(y)\| \le \|x - y\|$. -/)]
theorem lipschitzWith_one_add_smul_proximalGradientField {α : ℝ} {ℓ : NNReal}
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 4)
    (hα : α = 2 / (4 - γ * ℓ)) :
    LipschitzWith 1 (fun x => x + α⁻¹ • proximalGradientField γ E R x) := by
  have hα' : α⁻¹ = 2 * (1 - γ * ℓ / 4) := by
    rw [hα, inv_div]
    ring
  have hα0 : 0 ≤ α⁻¹ := by rw [hα']; linarith
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    show x + α⁻¹ • proximalGradientField γ E R x - (y + α⁻¹ • proximalGradientField γ E R y) =
      (x - y) + α⁻¹ • (proximalGradientField γ E R x - proximalGradientField γ E R y) by
      rw [smul_sub]; abel]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  -- `‖N(x) - N(y)‖² = ‖x - y‖² + 2α⁻¹ ⟪x - y, ΔF⟫ + α⁻² ‖ΔF‖²`, and the residual estimate
  have hres := mul_le_mul_of_nonneg_left
    (inner_sub_proximalGradientField_sub_le_neg_mul_norm_sq hR hγ hE hd hL x y) hα0
  rw [norm_add_sq_real, norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [hα'] at hres ⊢
  nlinarith

-- Port: `../predictiveCoding/Research/Foundations/ProximalGradient/Basic.lean`,
-- `fixedPoints_proximalNonexpansiveMap` (line 237) and `ProximalGradient.fixedPoints_N`
-- (line 287), with `N_γ` inline.
/-- **The fixed points of `N_γ` are the minimizers**: for `R` closed, convex and proper, `γ > 0`,
`E` convex on `dom R` and differentiable, and `α ≠ 0`, the fixed points of `id + α⁻¹ F_γ` are the
minimizers of `E + R`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.23 (iii). -/
@[blueprint "ctds:prop:proximal-gradient-basics:iii:fixed-points"
  (title := "Fixed points of the nonexpansive map are the minimizers")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space,
    $R : X \to \mathbb{R} \cup \{+\infty\}$ proper, lower semicontinuous and convex, $\gamma > 0$,
    $\mathcal{E} : X \to \mathbb{R}$ differentiable and convex on $\operatorname{dom} R$, and
    $\alpha \ne 0$.  The fixed points of $N = \mathrm{id} + \alpha^{-1} F_{\mathrm{prox},\gamma}$
    (\cref{ctds:eq:proximal-gradient-dynamics}) are the minimizers of $\mathcal{E} + R$:
    $E_N = E_{F_{\mathrm{prox},\gamma}} = S$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.23~(iii). -/)
  (proof := /-- $N(x) = x$ if and only if $\alpha^{-1} F_{\mathrm{prox},\gamma}(x) = 0$, that is,
    $F_{\mathrm{prox},\gamma}(x) = 0$, which holds exactly at the minimizers
    (\cref{ctds:prop:proximal-gradient-basics:i}). -/)]
theorem fixedPoints_add_smul_proximalGradientField {α : ℝ}
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ (effectiveDomain R) E)
    (hd : Differentiable ℝ E)
    (hα : α ≠ 0) :
    fixedPoints (fun x => x + α⁻¹ • proximalGradientField γ E R x) =
      {x | IsMinOn (fun y => (E y : EReal) + R y) univ x} := by
  ext x
  simp only [mem_fixedPoints, IsFixedPt, mem_ofPred_eq, add_eq_left, smul_eq_zero, inv_eq_zero,
    hα, false_or]
  exact proximalGradientField_eq_zero_iff_isMinOn hR hγ hE (hd x)

-- Port: `../predictiveCoding/Research/Foundations/ProximalGradient/Convergence.lean`,
-- `norm_proximalGradientField_le_two_mul_infDist` (line 38), with `α_γ` inline.
/-- **The speed is at most `2α_γ` times the distance to the minimizers**: under the hypotheses of
`lipschitzWith_one_add_smul_proximalGradientField`, if `E + R` has a minimizer, then
`‖F_γ(y)‖ ≤ 2α_γ dist(y, S)` for every `y`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.24 (ii). -/
@[blueprint "ctds:prop:proximal-gradient-convergence:ii:speed-le"
  (title := "The speed is at most twice the scaled distance to the minimizers")
  (statement := /-- Under the hypotheses of
    \cref{ctds:prop:proximal-gradient-basics:iii:nonexpansive}, let $S$, the set of minimizers of
    $\mathcal{E} + R$, be nonempty.  Then
    \[ \|F_{\mathrm{prox},\gamma}(y)\| \le 2\alpha_\gamma \operatorname{dist}(y, S),
      \qquad y \in X. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.24~(ii). -/)
  (proof := /-- $F_{\mathrm{prox},\gamma} = \alpha_\gamma (N_\gamma - \mathrm{id})$, where
    $N_\gamma$ is nonexpansive (\cref{ctds:prop:proximal-gradient-basics:iii:nonexpansive}) with
    fixed-point set $S$ (\cref{ctds:prop:proximal-gradient-basics:iii:fixed-points}).  The
    residual of a nonexpansive map is at most twice the distance to its fixed points
    (\cref{ctds:thm:fixed-point-flow:iii:residual-le}). -/)]
theorem norm_proximalGradientField_le_two_mul_infDist {α : ℝ} {ℓ : NNReal} {xstar : X}
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 4)
    (hα : α = 2 / (4 - γ * ℓ))
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar)
    (y : X) :
    ‖proximalGradientField γ E R y‖ ≤
      2 * α * infDist y {x | IsMinOn (fun z => (E z : EReal) + R z) univ x} := by
  have hα0 : 0 < α := by
    rw [hα]
    exact div_pos two_pos (by linarith)
  -- `F_γ = α (N_γ - id)`, with `N_γ` nonexpansive with fixed-point set `S`
  have hfix := fixedPoints_add_smul_proximalGradientField hR hγ
    (hE.subset (subset_univ _) hR.isConvex.convex_effectiveDomain) hd hα0.ne'
  have h := (lipschitzWith_one_add_smul_proximalGradientField hR hγ hE hd hL hγℓ
    hα).norm_apply_sub_le_two_mul_infDist (by rw [hfix]; exact ⟨xstar, hxstar⟩) y
  rw [hfix, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hα0.le)] at h
  calc ‖proximalGradientField γ E R y‖ = α * (α⁻¹ * ‖proximalGradientField γ E R y‖) := by
        field_simp
    _ ≤ α * (2 * infDist y {x | IsMinOn (fun z => (E z : EReal) + R z) univ x}) := by gcongr
    _ = 2 * α * infDist y {x | IsMinOn (fun z => (E z : EReal) + R z) univ x} := by ring

/-- **An affine proximal gradient field has a global error bound**: for `R` closed, convex and
proper, `γ > 0`, `E` convex and differentiable, if `E + R` has a minimizer and `F_γ` is affine,
`F_γ(y) = A y + b`, then `σ dist(y, S) ≤ ‖F_γ(y)‖` on all of `X` for some `σ > 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 8.4.2. -/
@[blueprint "ctds:prop:proximal-gradient-convergence:affine"
  (title := "An affine proximal gradient field has a global error bound")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space,
    $R : X \to \mathbb{R} \cup \{+\infty\}$ proper, lower semicontinuous and convex, $\gamma > 0$,
    and $\mathcal{E} : X \to \mathbb{R}$ convex and differentiable, with a nonempty set $S$ of
    minimizers of $\mathcal{E} + R$.  If the proximal gradient field is affine,
    $F_{\mathrm{prox},\gamma}(y) = A y + b$ with $A$ linear, then for some $\sigma > 0$
    \[ \sigma \operatorname{dist}(y, S) \le \|F_{\mathrm{prox},\gamma}(y)\|, \qquad y \in X. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~8.4.2. -/)
  (proof := /-- The minimizers are the zeros of $F_{\mathrm{prox},\gamma}$
    (\cref{ctds:prop:proximal-gradient-basics:i}).  Fix $x^\star \in S$; then $b = -A x^\star$,
    $F_{\mathrm{prox},\gamma}(y) = A(y - x^\star)$ and $S = x^\star + \ker A$, so
    $\operatorname{dist}(y, S) = \operatorname{dist}(y - x^\star, \ker A)$.  If $A = 0$, then
    $S = X$ and any $\sigma > 0$ works.  Otherwise take $\sigma$ the smallest nonzero singular
    value of $A$, positive (\cref{lem:smallestNonzeroSingularValue-pos}), and the error bound
    $\sigma \operatorname{dist}(y - x^\star, \ker A) \le \|A(y - x^\star)\|$
    (\cref{lem:smallestNonzeroSingularValue-mul-infDist-ker-le}) is the claim. -/)]
theorem exists_mul_infDist_le_norm_proximalGradientField_of_affine {A : X →L[ℝ] X} {b xstar : X}
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar)
    (haff : ∀ y, proximalGradientField γ E R y = A y + b) :
    ∃ σ > 0, ∀ y,
      σ * infDist y {x | IsMinOn (fun z => (E z : EReal) + R z) univ x} ≤
        ‖proximalGradientField γ E R y‖ := by
  set S := {x | IsMinOn (fun z => (E z : EReal) + R z) univ x}
  -- the minimizers are the zeros of `F_γ`
  have hzero (y : X) : proximalGradientField γ E R y = 0 ↔ y ∈ S :=
    Set.ext_iff.1 (setOf_proximalGradientField_eq_zero hR hγ hE hd) y
  -- `F_γ(y) = A(y - x⋆)`, as `A x⋆ + b = F_γ(x⋆) = 0`
  have hb : A xstar + b = 0 := haff xstar ▸ (hzero xstar).2 hxstar
  have hF (y : X) : proximalGradientField γ E R y = A (y - xstar) := by
    rw [haff, map_sub, ← neg_eq_of_add_eq_zero_right hb, sub_eq_add_neg]
  -- `x⋆ + ker A ⊆ S`, so `dist(y, S) ≤ dist(y - x⋆, ker A)`
  have hdist (y : X) : infDist y S ≤ infDist (y - xstar) (LinearMap.ker (A : X →ₗ[ℝ] X)) :=
    (le_infDist ⟨0, Submodule.zero_mem _⟩).2 fun k hk => by
      have hk' : A k = 0 := LinearMap.mem_ker.1 hk
      calc infDist y S ≤ dist y (xstar + k) :=
            infDist_le_dist_of_mem ((hzero _).1 (by rw [hF, add_sub_cancel_left, hk']))
        _ = dist (y - xstar) k := by rw [dist_eq_norm, dist_eq_norm, sub_add_eq_sub_sub]
  by_cases hA : A = 0
  · -- `A = 0`: every point is a minimizer
    refine ⟨1, one_pos, fun y => ?_⟩
    rw [infDist_zero_of_mem ((hzero y).1 (by rw [hF, hA, zero_apply])), mul_zero]
    exact norm_nonneg _
  · -- the smallest nonzero singular value of `A`
    have hA' : (A : X →ₗ[ℝ] X) ≠ 0 := fun h =>
      hA (ContinuousLinearMap.coe_injective (h.trans ContinuousLinearMap.toLinearMap_zero.symm))
    refine ⟨_, LinearMap.smallestNonzeroSingularValue_pos _ hA', fun y => ?_⟩
    calc (A : X →ₗ[ℝ] X).smallestNonzeroSingularValue * infDist y S
        ≤ (A : X →ₗ[ℝ] X).smallestNonzeroSingularValue *
            infDist (y - xstar) (LinearMap.ker (A : X →ₗ[ℝ] X)) :=
          mul_le_mul_of_nonneg_left (hdist y)
            (LinearMap.smallestNonzeroSingularValue_pos _ hA').le
      _ ≤ ‖(A : X →ₗ[ℝ] X) (y - xstar)‖ :=
          LinearMap.smallestNonzeroSingularValue_mul_infDist_ker_le _ _
      _ = ‖proximalGradientField γ E R y‖ := by rw [hF]; rfl

/-! ### The forward–backward map -/

/-- **The forward–backward map is the averaged map of `N`**: for `α ≠ 0`,
`id + F_γ = (1 - α) id + α N` with `N = id + α⁻¹ F_γ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.25 (i). -/
@[blueprint "ctds:cor:proxgrad-iteration:i"
  (title := "The forward--backward map is an averaged map")
  (latexEnv := "corollary")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space,
    $\mathcal{E} : X \to \mathbb{R}$, $R : X \to \mathbb{R} \cup \{+\infty\}$,
    $\gamma \in \mathbb{R}$ and $\alpha \ne 0$.  Then the forward--backward map
    $T_\gamma = \mathrm{id} + F_{\mathrm{prox},\gamma}$
    (\cref{ctds:eq:proximal-gradient-dynamics}) is the averaged map
    (\cref{ctds:eq:averaged-weak-iteration}) of
    $N = \mathrm{id} + \alpha^{-1} F_{\mathrm{prox},\gamma}$ with relaxation parameter $\alpha$:
    $T_\gamma = (1 - \alpha)\,\mathrm{id} + \alpha N$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~8.25~(i). -/)
  (proof := /-- For every $x$,
    $(1 - \alpha) x + \alpha (x + \alpha^{-1} F_{\mathrm{prox},\gamma}(x))
    = x + F_{\mathrm{prox},\gamma}(x)$, as $\alpha \alpha^{-1} = 1$. -/)]
theorem averaged_add_proximalGradientField {α : ℝ}
    (hα : α ≠ 0) :
    (fun x => x + proximalGradientField γ E R x) =
      fun x => (1 - α) • x + α • (x + α⁻¹ • proximalGradientField γ E R x) := by
  funext x
  rw [smul_add, smul_smul, mul_inv_cancel₀ hα, one_smul, ← add_assoc, ← add_smul, sub_add_cancel,
    one_smul]

/-- **The averaging factor of the forward–backward iteration**: for `0 < γ`, `0 < ℓ` and
`γℓ < 2`, the averaging factor `α_γ = 2/(4 - γℓ)` lies in `(1/2, 1)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.25 (i). -/
@[blueprint "ctds:cor:proxgrad-iteration:i:alpha"
  (title := "The averaging factor of the forward--backward iteration")
  (latexEnv := "corollary")
  (statement := /-- Let $\gamma, \ell > 0$ with $\gamma\ell < 2$, and
    $\alpha_\gamma = 2/(4 - \gamma\ell)$.  Then $\alpha_\gamma \in (1/2, 1)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~8.25~(i). -/)
  (proof := /-- Since $0 < \gamma\ell < 2$, $4 - \gamma\ell \in (2, 4)$, so
    $\alpha_\gamma = 2/(4 - \gamma\ell) \in (1/2, 1)$. -/)]
theorem ProximalGradient.averagingFactor_mem_Ioo {α ℓ : ℝ}
    (hγ : 0 < γ)
    (hℓ : 0 < ℓ)
    (hγℓ : γ * ℓ < 2)
    (hα : α = 2 / (4 - γ * ℓ)) :
    α ∈ Ioo (1 / 2) 1 := by
  have hpos : 0 < γ * ℓ := mul_pos hγ hℓ
  rw [hα]
  constructor
  · rw [lt_div_iff₀ (by linarith)]
    linarith
  · rw [div_lt_one (by linarith)]
    linarith

/-- **The forward–backward map is nonexpansive**: for `R` closed, convex and proper, `γ > 0`,
`E` convex and differentiable with `∇E` `ℓ`-Lipschitz, and `γℓ < 2`, the map
`T_γ = id + F_γ = prox_{γR} ∘ (id - γ∇E)` is `1`-Lipschitz.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.25 (i). -/
@[blueprint "ctds:cor:proxgrad-iteration:i:nonexpansive"
  (title := "The forward--backward map is nonexpansive")
  (latexEnv := "corollary")
  (statement := /-- Under the hypotheses of \cref{ctds:eq:proxgrad-firm-residual}, let
    $\gamma\ell < 2$.  Then the forward--backward map
    $T_\gamma = \mathrm{id} + F_{\mathrm{prox},\gamma}$ is nonexpansive.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~8.25~(i). -/)
  (proof := /-- Since $0 \le \gamma\ell < 2$, $\alpha_\gamma = 2/(4 - \gamma\ell) \in (0, 1]$,
    and $T_\gamma = (1 - \alpha_\gamma)\,\mathrm{id} + \alpha_\gamma N_\gamma$
    (\cref{ctds:cor:proxgrad-iteration:i}) with $N_\gamma$
    nonexpansive (\cref{ctds:prop:proximal-gradient-basics:iii:nonexpansive}); a convex
    combination of nonexpansive maps is nonexpansive
    (\cref{ctds:thm:averaged-iteration:i}). -/)]
theorem lipschitzWith_one_add_proximalGradientField {ℓ : NNReal}
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 2) :
    LipschitzWith 1 (fun x => x + proximalGradientField γ E R x) := by
  -- `α = 2/(4 - γℓ) ∈ (0, 1]`, as `0 ≤ γℓ < 2`
  have hγℓ0 : 0 ≤ γ * ℓ := mul_nonneg hγ.le ℓ.coe_nonneg
  set α : ℝ := 2 / (4 - γ * ℓ) with hα
  have hα0 : 0 < α := div_pos two_pos (by linarith)
  have hα1 : α ≤ 1 := by
    rw [hα, div_le_one (by linarith)]
    linarith
  -- `T_γ = (1 - α) id + α N_γ` is the averaged map of the nonexpansive `N_γ`
  rw [averaged_add_proximalGradientField hα0.ne', ← lipschitzOnWith_univ,
    ← lipschitzConstant_le_iff]
  exact DiscreteSystem.isContractingOn_averagedIteration (u := fun _ => ())
    (lipschitzWith_one_add_smul_proximalGradientField hR hγ hE hd hL (by linarith)
      hα).lipschitzOnWith hα0.le hα1 0

/-- **The fixed points of the forward–backward map are the minimizers**: for `R` closed, convex and
proper, `γ > 0`, and `E` convex on `dom R` and differentiable, the fixed points of
`T_γ = id + F_γ` are the minimizers of `E + R`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.25 (i). -/
@[blueprint "ctds:cor:proxgrad-iteration:i:fixed-points"
  (title := "Fixed points of the forward--backward map")
  (latexEnv := "corollary")
  (statement := /-- Under the hypotheses of
    \cref{ctds:prop:proximal-gradient-basics:iii:fixed-points}, the fixed points of the
    forward--backward map $T_\gamma = \mathrm{id} + F_{\mathrm{prox},\gamma}$ are the minimizers
    of $\mathcal{E} + R$: $E_{T_\gamma} = S$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~8.25~(i). -/)
  (proof := /-- The case $\alpha = 1$ of
    \cref{ctds:prop:proximal-gradient-basics:iii:fixed-points}. -/)]
theorem fixedPoints_add_proximalGradientField
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ (effectiveDomain R) E)
    (hd : Differentiable ℝ E) :
    fixedPoints (fun x => x + proximalGradientField γ E R x) =
      {x | IsMinOn (fun y => (E y : EReal) + R y) univ x} := by
  simpa using fixedPoints_add_smul_proximalGradientField hR hγ hE hd one_ne_zero

/-- **The geometric rate of the forward–backward iteration**: for `α ∈ (1/2, 1)` and
`σ ∈ (0, 2α]`, the factor `q = √(1 - (1 - α)σ²/α)` lies in `(0, 1)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.25 (iv). -/
@[blueprint "ctds:cor:proxgrad-iteration:iv:rate"
  (title := "The geometric rate of the forward--backward iteration")
  (latexEnv := "corollary")
  (statement := /-- Let $\alpha \in (1/2, 1)$, $\sigma \in (0, 2\alpha]$ and
    $q = \sqrt{1 - (1 - \alpha)\sigma^2/\alpha}$.  Then $q \in (0, 1)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~8.25~(iv). -/)
  (proof := /-- $0 < (1 - \alpha)\sigma^2/\alpha \le 4\alpha(1 - \alpha) < 1$, because
    $0 < \sigma \le 2\alpha$ and $\alpha \in (1/2, 1)$: the product $4\alpha(1 - \alpha)$ is
    below its maximum $1$, attained only at $\alpha = 1/2$.  Hence the radicand lies in
    $(0, 1)$. -/)]
theorem ProximalGradient.iterationRate_mem_Ioo {α σ q : ℝ}
    (hα : α ∈ Ioo (1 / 2) 1)
    (hσ : σ ∈ Ioc 0 (2 * α))
    (hq : q = √(1 - (1 - α) * σ ^ 2 / α)) :
    q ∈ Ioo 0 1 := by
  obtain ⟨hα1, hα2⟩ := hα
  obtain ⟨hσ0, hσ1⟩ := hσ
  have hα0 : 0 < α := by linarith
  -- the radicand `1 - (1 - α)σ²/α` lies in `(0, 1)`
  have hσsq : σ ^ 2 ≤ (2 * α) ^ 2 := pow_le_pow_left₀ hσ0.le hσ1 2
  have hu0 : 0 < (1 - α) * σ ^ 2 / α := div_pos (mul_pos (by linarith) (pow_pos hσ0 2)) hα0
  have hu1 : (1 - α) * σ ^ 2 / α < 1 := by
    rw [div_lt_one hα0]
    nlinarith [mul_le_mul_of_nonneg_left hσsq (by linarith : (0 : ℝ) ≤ 1 - α),
      mul_pos hα0 (pow_pos (by linarith : (0 : ℝ) < 2 * α - 1) 2)]
  rw [hq]
  exact ⟨Real.sqrt_pos.2 (by linarith), (Real.sqrt_lt' one_pos).2 (by linarith)⟩

/-- **An error bound with `σ > 2α_γ` forces `S = X`**: under the hypotheses of
`norm_proximalGradientField_le_two_mul_infDist`, if for some `r > 0` the error bound
`σ dist(y, S) ≤ ‖F_γ(y)‖` holds on `{dist(·, S) ≤ r}` with `σ > 2α_γ`, then every point is a
minimizer.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.25 (iv). -/
@[blueprint "ctds:cor:proxgrad-iteration:iv:sigma"
  (title := "Error bounds with a large constant hold only when every point is a minimizer")
  (latexEnv := "corollary")
  (statement := /-- Under the hypotheses of
    \cref{ctds:prop:proximal-gradient-convergence:ii:speed-le}, let $r > 0$ and
    $\sigma > 2\alpha_\gamma$ with
    $\sigma \operatorname{dist}(y, S) \le \|F_{\mathrm{prox},\gamma}(y)\|$ whenever
    $\operatorname{dist}(y, S) \le r$.  Then $S = X$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~8.25~(iv). -/)
  (proof := /-- On the set $\{\operatorname{dist}(\cdot, S) \le r\}$, the error bound and
    \cref{ctds:prop:proximal-gradient-convergence:ii:speed-le} give
    $\sigma \operatorname{dist}(y, S) \le 2\alpha_\gamma \operatorname{dist}(y, S)$, so
    $\operatorname{dist}(y, S) = 0$ there.  $S$ is closed (the zero set of the continuous field,
    \cref{ctds:prop:proximal-gradient-basics:i}), so $\operatorname{dist}(y, S) > 0$ for
    $y \notin S$.  Along the segment from $x^\star \in S$ to such a $y$, the continuous function
    $\operatorname{dist}(\cdot, S)$ goes from $0$ to $\operatorname{dist}(y, S)$, so by the
    intermediate value theorem it takes the value $\min\{r, \operatorname{dist}(y, S)\} \in
    (0, r]$, a contradiction. -/)]
theorem setOf_isMinOn_eq_univ_of_two_mul_lt {α σ r : ℝ} {ℓ : NNReal} {xstar : X}
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 4)
    (hα : α = 2 / (4 - γ * ℓ))
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar)
    (hr : 0 < r)
    (hσ : 2 * α < σ)
    (hbound : ∀ y, infDist y {x | IsMinOn (fun z => (E z : EReal) + R z) univ x} ≤ r →
      σ * infDist y {x | IsMinOn (fun z => (E z : EReal) + R z) univ x} ≤
        ‖proximalGradientField γ E R y‖) :
    {x | IsMinOn (fun z => (E z : EReal) + R z) univ x} = univ := by
  set S := {x | IsMinOn (fun z => (E z : EReal) + R z) univ x}
  -- near `S` the error bound and `‖F_γ‖ ≤ 2α dist(·, S)` force `dist(·, S) = 0`
  have hS0 (y : X) (hy : infDist y S ≤ r) : infDist y S = 0 := by
    have h1 := hbound y hy
    have h2 := norm_proximalGradientField_le_two_mul_infDist hR hγ hE hd hL hγℓ hα hxstar y
    nlinarith [infDist_nonneg (x := y) (s := S)]
  -- `S` is closed: the zero set of the continuous field
  have hSc : IsClosed S := by
    have hS : S = proximalGradientField γ E R ⁻¹' {0} :=
      (setOf_proximalGradientField_eq_zero hR hγ hE hd).symm
    rw [hS]
    exact isClosed_singleton.preimage (lipschitzWith_proximalGradientField hR hγ hL).continuous
  -- a point `y ∉ S`: on the segment `[x⋆, y]` the distance to `S` takes every value in
  -- `[0, dist(y, S)]`, among them `min r dist(y, S) ∈ (0, r]`
  refine eq_univ_of_forall fun y => ?_
  by_contra hy
  have hpos := (hSc.notMem_iff_infDist_pos ⟨xstar, hxstar⟩).1 hy
  have hcont : ContinuousOn (fun τ : ℝ => infDist (xstar + τ • (y - xstar)) S) (Icc 0 1) :=
    ((continuous_infDist_pt S).comp (by fun_prop)).continuousOn
  obtain ⟨τ, -, hτ⟩ := intermediate_value_Icc zero_le_one hcont
    (show min r (infDist y S) ∈ Icc _ _ by
      simp only [zero_smul, add_zero, one_smul, add_sub_cancel, infDist_zero_of_mem (s := S) hxstar]
      exact ⟨le_min hr.le hpos.le, min_le_right _ _⟩)
  dsimp only at hτ
  have h := hS0 _ (hτ.trans_le (min_le_left _ _))
  rw [hτ] at h
  exact (lt_min hr hpos).ne' h

/-! ### The convergence hierarchy: rates -/

/-- **The certified rate is positive under curvature**: for `γ > 0`, `γℓ < 4` and `ν > 0`, the
rate `c_γ(ν, ℓ) = max {1 - L_γ(ν, ℓ), θ_γ ν}`, with `L_γ(ν, ℓ) = max {|1 - γν|, |1 - γℓ|}` and
`θ_γ = γ(1 - γℓ/4)`, is positive.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.27,
equation (8.53). -/
@[blueprint "ctds:thm:proximal-gradient-hierarchy:rate-pos"
  (title := "The certified rate of the proximal gradient dynamics is positive")
  (statement := /-- Let $\gamma > 0$, $\ell \in \mathbb{R}$ with $\gamma\ell < 4$, and $\nu > 0$.
    With $L_\gamma(\nu, \ell) = \max\{|1 - \gamma\nu|, |1 - \gamma\ell|\}$ and
    $\theta_\gamma = \gamma(1 - \gamma\ell/4)$,
    \[ c_\gamma(\nu, \ell) = \max\{1 - L_\gamma(\nu, \ell), \theta_\gamma \nu\} > 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~8.27,
    equation~(8.53). -/)
  (proof := /-- $c_\gamma(\nu, \ell) \ge \theta_\gamma \nu > 0$
    (\cref{ctds:rem:proximal-gradient-hierarchy:i:firm}). -/)]
theorem ProximalGradient.certifiedRate_pos {ν ℓ : ℝ}
    (hγ : 0 < γ)
    (hγℓ : γ * ℓ < 4)
    (hν : 0 < ν) :
    0 < max (1 - max |1 - γ * ν| |1 - γ * ℓ|) (γ * (1 - γ * ℓ / 4) * ν) := by
  exact lt_max_of_lt_right (mul_pos (mul_pos hγ (by linarith)) hν)

/-- **The Lipschitz term of the rate needs `γ < 2/ℓ`**: if `1 - L_γ(ν, ℓ) > 0`, with
`L_γ(ν, ℓ) = max {|1 - γν|, |1 - γℓ|}` and `ℓ > 0`, then `γ < 2/ℓ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remarks 8.28 (i). -/
@[blueprint "ctds:rem:proximal-gradient-hierarchy:i"
  (title := "The Lipschitz term of the certified rate")
  (statement := /-- Let $\ell > 0$ and $\gamma, \nu \in \mathbb{R}$.  If
    $1 - \max\{|1 - \gamma\nu|, |1 - \gamma\ell|\} > 0$, then $\gamma < 2/\ell$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remarks~8.28~(i). -/)
  (proof := /-- The hypothesis gives $|1 - \gamma\ell| < 1$, so $\gamma\ell < 2$. -/)]
theorem ProximalGradient.lt_two_div_of_one_sub_pos {ν ℓ : ℝ}
    (hℓ : 0 < ℓ)
    (h : 0 < 1 - max |1 - γ * ν| |1 - γ * ℓ|) :
    γ < 2 / ℓ := by
  have h1 : |1 - γ * ℓ| < 1 := (le_max_right _ _).trans_lt (by linarith)
  rw [lt_div_iff₀ hℓ]
  linarith [(abs_lt.1 h1).1]

/-- **The firm term of the rate is positive on the whole step range**: for `γ > 0`, `γℓ < 4` and
`ν > 0`, `θ_γ ν = γ(1 - γℓ/4) ν > 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remarks 8.28 (i). -/
@[blueprint "ctds:rem:proximal-gradient-hierarchy:i:firm"
  (title := "The firm nonexpansivity term of the certified rate")
  (statement := /-- Let $\gamma > 0$, $\ell \in \mathbb{R}$ with $\gamma\ell < 4$, and $\nu > 0$.
    Then $\theta_\gamma \nu = \gamma(1 - \gamma\ell/4)\nu > 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remarks~8.28~(i). -/)
  (proof := /-- Each factor is positive: $\gamma > 0$, $1 - \gamma\ell/4 > 0$ and $\nu > 0$. -/)]
theorem ProximalGradient.firmRate_pos {ν ℓ : ℝ}
    (hγ : 0 < γ)
    (hγℓ : γ * ℓ < 4)
    (hν : 0 < ν) :
    0 < γ * (1 - γ * ℓ / 4) * ν := by
  exact mul_pos (mul_pos hγ (by linarith)) hν

/-- **The composite rate is at most its value at `γ⋆ = 2/(ν_E + ℓ)`**: for `0 ≤ ν_E ≤ ℓ`,
`0 < ℓ`, `0 ≤ ν_R`, and every `γ > 0`,
`c̄_γ = max {θ_γ ν_E, 1 - L_γ(ν_E, ℓ)/(1 + γν_R)} ≤ 2(ν_E + ν_R)/(ℓ + ν_E + 2ν_R)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.27 (iii). -/
@[blueprint "ctds:thm:proximal-gradient-hierarchy:iii:optimal"
  (title := "The certified composite rate is largest at the optimal step")
  (statement := /-- Let $0 \le \nu_E \le \ell$, $\ell > 0$ and $\nu_R \ge 0$.  For every
    $\gamma > 0$,
    \[ \bar c_\gamma(\nu_E, \nu_R, \ell) = \max\Bigl\{\gamma\Bigl(1 - \frac{\gamma\ell}{4}\Bigr)
      \nu_E, 1 - \frac{\max\{|1 - \gamma\nu_E|, |1 - \gamma\ell|\}}{1 + \gamma\nu_R}\Bigr\}
      \le \frac{2(\nu_E + \nu_R)}{\ell + \nu_E + 2\nu_R}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.27~(iii). -/)
  (proof := /-- For $\gamma \le \gamma^\star = 2/(\nu_E + \ell)$ the second term is
    $1 - (1 - \gamma\nu_E)/(1 + \gamma\nu_R)$, which increases with $\gamma$; for
    $\gamma \ge \gamma^\star$ it is $1 - (\gamma\ell - 1)/(1 + \gamma\nu_R)$, which decreases.
    So it is at most its value at $\gamma^\star$, which is
    $2(\nu_E + \nu_R)/(\ell + \nu_E + 2\nu_R)$: cross-multiplying, the two differences are
    $(\nu_E + \nu_R)(2 - \gamma(\nu_E + \ell)) \ge 0$ and
    $(\ell + \nu_R)(\gamma(\nu_E + \ell) - 2) \ge 0$, up to positive factors.  For the first term,
    $\gamma(1 - \gamma\ell/4) \le 1/\ell$ (a concave quadratic in $\gamma$, maximal at
    $\gamma = 2/\ell$), so $\theta_\gamma \nu_E \le \nu_E/\ell$, and the value at $\gamma^\star$
    exceeds $\nu_E/\ell$ by $(\ell - \nu_E)(\nu_E + 2\nu_R)/(\ell(\ell + \nu_E + 2\nu_R))
    \ge 0$. -/)]
theorem ProximalGradient.compositeRate_le {νE νR ℓ : ℝ}
    (hνE : 0 ≤ νE)
    (hνEℓ : νE ≤ ℓ)
    (hℓ : 0 < ℓ)
    (hνR : 0 ≤ νR)
    (hγ : 0 < γ) :
    max (γ * (1 - γ * ℓ / 4) * νE) (1 - max |1 - γ * νE| |1 - γ * ℓ| / (1 + γ * νR)) ≤
      2 * (νE + νR) / (ℓ + νE + 2 * νR) := by
  have hD : 0 < ℓ + νE + 2 * νR := by linarith
  have hR1 : 0 < 1 + γ * νR := by nlinarith [mul_nonneg hγ.le hνR]
  refine max_le ?_ ?_
  · -- `θ_γ ν_E ≤ ν_E/ℓ`, as `γ(1 - γℓ/4) ≤ 1/ℓ`
    calc γ * (1 - γ * ℓ / 4) * νE ≤ νE / ℓ := by
          rw [le_div_iff₀ hℓ]
          nlinarith [mul_nonneg hνE (sq_nonneg (γ * ℓ - 2))]
      _ ≤ 2 * (νE + νR) / (ℓ + νE + 2 * νR) := by
          rw [div_le_div_iff₀ hℓ hD]
          nlinarith [mul_nonneg hνE (sub_nonneg.2 hνEℓ), mul_nonneg hνR (sub_nonneg.2 hνEℓ)]
  · -- `L_γ/(1 + γν_R) ≥ (ℓ - ν_E)/(ℓ + ν_E + 2ν_R)`, on either side of `γ⋆`
    rw [show 2 * (νE + νR) / (ℓ + νE + 2 * νR) = 1 - (ℓ - νE) / (ℓ + νE + 2 * νR) by
      field_simp; ring, sub_le_sub_iff_left, div_le_div_iff₀ hD hR1]
    rcases le_total (γ * (ℓ + νE)) 2 with h | h
    · have hL : 1 - γ * νE ≤ max |1 - γ * νE| |1 - γ * ℓ| :=
        (le_abs_self _).trans (le_max_left _ _)
      nlinarith [mul_le_mul_of_nonneg_right hL hD.le,
        mul_nonneg (by linarith : (0 : ℝ) ≤ νE + νR) (by linarith : (0 : ℝ) ≤ 2 - γ * (ℓ + νE))]
    · have hL : -(1 - γ * ℓ) ≤ max |1 - γ * νE| |1 - γ * ℓ| :=
        (neg_le_abs _).trans (le_max_right _ _)
      nlinarith [mul_le_mul_of_nonneg_right hL hD.le,
        mul_nonneg (by linarith : (0 : ℝ) ≤ ℓ + νR) (by linarith : (0 : ℝ) ≤ γ * (ℓ + νE) - 2)]

/-- **The composite rate at the optimal step**: for `0 ≤ ν_E ≤ ℓ`, `0 < ℓ`, `0 ≤ ν_R` and
`γ⋆ = 2/(ν_E + ℓ)`, `c̄_{γ⋆} = 2(ν_E + ν_R)/(ℓ + ν_E + 2ν_R)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.27 (iii). -/
@[blueprint "ctds:thm:proximal-gradient-hierarchy:iii:optimal-value"
  (title := "The certified composite rate at the optimal step")
  (statement := /-- Let $0 \le \nu_E \le \ell$, $\ell > 0$, $\nu_R \ge 0$ and
    $\gamma^\star = 2/(\nu_E + \ell)$.  Then
    \[ \bar c_{\gamma^\star}(\nu_E, \nu_R, \ell) = \max\Bigl\{\gamma^\star\Bigl(1 -
      \frac{\gamma^\star\ell}{4}\Bigr) \nu_E, 1 - \frac{\max\{|1 - \gamma^\star\nu_E|,
      |1 - \gamma^\star\ell|\}}{1 + \gamma^\star\nu_R}\Bigr\}
      = \frac{2(\nu_E + \nu_R)}{\ell + \nu_E + 2\nu_R}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.27~(iii). -/)
  (proof := /-- At $\gamma^\star$, $1 - \gamma^\star\nu_E = (\ell - \nu_E)/(\ell + \nu_E) =
    \gamma^\star\ell - 1 \ge 0$, so $L_{\gamma^\star}(\nu_E, \ell) = (\ell - \nu_E)/(\ell +
    \nu_E)$ and the second term is $1 - (\ell - \nu_E)/(\ell + \nu_E + 2\nu_R) =
    2(\nu_E + \nu_R)/(\ell + \nu_E + 2\nu_R)$.  The first term is at most $\nu_E/\ell$, as
    $\gamma(1 - \gamma\ell/4) \le 1/\ell$ for every $\gamma$, and $\nu_E/\ell$ is at most the
    second term, their difference being
    $(\ell - \nu_E)(\nu_E + 2\nu_R)/(\ell(\ell + \nu_E + 2\nu_R)) \ge 0$. -/)]
theorem ProximalGradient.compositeRate_optimalStep {νE νR ℓ γstar : ℝ}
    (hνE : 0 ≤ νE)
    (hνEℓ : νE ≤ ℓ)
    (hℓ : 0 < ℓ)
    (hνR : 0 ≤ νR)
    (hγstar : γstar = 2 / (νE + ℓ)) :
    max (γstar * (1 - γstar * ℓ / 4) * νE)
        (1 - max |1 - γstar * νE| |1 - γstar * ℓ| / (1 + γstar * νR)) =
      2 * (νE + νR) / (ℓ + νE + 2 * νR) := by
  have hs : 0 < νE + ℓ := by linarith
  have hγ : 0 < γstar := hγstar ▸ div_pos two_pos hs
  -- the first term is at most the second (`compositeRate_le`), which is the value
  refine le_antisymm (ProximalGradient.compositeRate_le hνE hνEℓ hℓ hνR hγ)
    (le_max_of_le_right (le_of_eq ?_))
  have hL : max |1 - γstar * νE| |1 - γstar * ℓ| = (ℓ - νE) / (νE + ℓ) := by
    have e1 : 1 - γstar * νE = (ℓ - νE) / (νE + ℓ) := by
      rw [hγstar]
      field_simp
      ring
    have e2 : 1 - γstar * ℓ = -((ℓ - νE) / (νE + ℓ)) := by
      rw [hγstar]
      field_simp
      ring
    rw [e1, e2, abs_neg, max_self, abs_of_nonneg (div_nonneg (by linarith) hs.le)]
  rw [hL, hγstar]
  field_simp
  ring

/-! ### The convergence hierarchy: uniqueness of the minimizer -/

-- Port: `../predictiveCoding/Research/Foundations/ProximalGradient/Hierarchy.lean`,
-- `minimizers_eq_singleton_of_hessian` (line 311); restated without the flow (only the
-- convexity of `E + R` and the local curvature are used).
/-- **Local curvature makes the minimizer unique**: for `R` convex and proper, `E` convex and
twice continuously differentiable with `ν‖u‖² ≤ ⟪∇²E(y) u, u⟫` on `B̄(x⋆, δ)`, `ν, δ > 0`, a
minimizer `x⋆` of `E + R` is the only one.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.27 (i). -/
@[blueprint "ctds:thm:proximal-gradient-hierarchy:i"
  (title := "Local curvature makes the composite minimizer unique")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space,
    $R : X \to \mathbb{R} \cup \{+\infty\}$ proper and convex, and
    $\mathcal{E} : X \to \mathbb{R}$ convex and twice continuously differentiable.  Let
    $x^\star$ minimize $\mathcal{E} + R$, and let $\nu, \delta > 0$ with
    $\nu \|u\|^2 \le \langle D\nabla\mathcal{E}(y) u, u \rangle$ for every
    $y \in \overline{B}(x^\star, \delta)$ and $u \in X$.  Then $x^\star$ is the unique minimizer
    of $\mathcal{E} + R$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.27~(i). -/)
  (proof := /-- On the open ball $B(x^\star, \delta)$, $\mathcal{E}$ is $\nu$-strongly convex
    (\cref{ctds:lemma:convexity+Demidovich:C1-iff-C5}).  Let $y \ne x^\star$ be a second
    minimizer, $d = y - x^\star$, and $z = x^\star + t d$ with $t \in (0, 1)$ small enough that
    $z \in B(x^\star, \delta)$.  Strong convexity on the ball gives
    $\langle \nabla \mathcal{E}(z) - \nabla \mathcal{E}(x^\star), d \rangle > 0$, and the
    gradient of the convex $\mathcal{E}$ is monotone, so
    $\langle \nabla \mathcal{E}(y) - \nabla \mathcal{E}(z), d \rangle \ge 0$.  At both
    minimizers $-\nabla \mathcal{E} \in \partial R$ (\cref{ctds:lemma:composite-Fermat:i}), and
    the subdifferential is monotone, so
    $\langle \nabla \mathcal{E}(y) - \nabla \mathcal{E}(x^\star), d \rangle \le 0$, a
    contradiction. -/)]
theorem ProximalGradient.setOf_isMinOn_eq_singleton_of_curvature {ν δ : ℝ} {xstar : X}
    (hRc : IsConvex R)
    (hRp : IsProper R)
    (hE : ContDiff ℝ 2 E)
    (hconv : ConvexOn ℝ univ E)
    (hν : 0 < ν)
    (hδ : 0 < δ)
    (hcurv : ∀ y ∈ closedBall xstar δ, ∀ u : X, ν * ‖u‖ ^ 2 ≤ ⟪fderiv ℝ (∇ E) y u, u⟫)
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar) :
    {x | IsMinOn (fun y => (E y : EReal) + R y) univ x} = {xstar} := by
  have hd : Differentiable ℝ E := hE.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (∇ E) :=
    (hE.gradient (m := 1) (by norm_num)).differentiable (by norm_num)
  -- `E` is `ν`-strongly convex on the open ball `B(x⋆, δ)`
  have hstrong : StrongConvexOn (ball xstar δ) ν E :=
    (strongConvexOn_iff_mul_norm_sq_le_inner_fderiv_gradient isOpen_ball (convex_ball _ _)
      (fun x _ => hd x) (fun x _ => hd2 x)).2 fun x hx u => hcurv x (ball_subset_closedBall hx) u
  ext y
  refine ⟨fun hy => ?_, fun hy => (mem_singleton_iff.1 hy) ▸ hxstar⟩
  by_contra hne
  have hd0 : 0 < ‖y - xstar‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  -- a point `z = x⋆ + t (y - x⋆)`, `t ∈ (0, 1)`, inside the ball
  obtain ⟨t, ht0, ht1, hz⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ xstar + t • (y - xstar) ∈ ball xstar δ := by
    refine ⟨min (1 / 2) (δ / (2 * ‖y - xstar‖)), lt_min (by norm_num) (by positivity),
      (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (le_min (by norm_num) (by positivity))]
    calc min (1 / 2) (δ / (2 * ‖y - xstar‖)) * ‖y - xstar‖
        ≤ δ / (2 * ‖y - xstar‖) * ‖y - xstar‖ := by gcongr; exact min_le_right _ _
      _ = δ / 2 := by field_simp
      _ < δ := by linarith
  -- strong convexity on the ball: `⟪∇E(z) - ∇E(x⋆), y - x⋆⟫ > 0`
  have h1 := hstrong.mul_norm_sub_sq_le_inner_gradient_sub (hd _) (hd xstar) hz
    (mem_ball_self hδ)
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le, inner_smul_right] at h1
  have hA : 0 < ⟪∇ E (xstar + t • (y - xstar)) - ∇ E xstar, y - xstar⟫ :=
    pos_of_mul_pos_right ((mul_pos hν (pow_pos (mul_pos ht0 hd0) 2)).trans_le h1) ht0.le
  -- monotone gradient: `⟪∇E(y) - ∇E(z), y - x⋆⟫ ≥ 0`
  have h2 := (strongConvexOn_zero.2 hconv).mul_norm_sub_sq_le_inner_gradient_sub (hd y)
    (hd (xstar + t • (y - xstar))) (mem_univ _) (mem_univ _)
  rw [show y - (xstar + t • (y - xstar)) = (1 - t) • (y - xstar) by
    rw [sub_smul, one_smul]; abel, inner_smul_right, zero_mul] at h2
  have hB := (mul_nonneg_iff_of_pos_left (by linarith : (0 : ℝ) < 1 - t)).1 h2
  -- the composite Fermat rule at both minimizers and the monotone subdifferential
  have h3 := inner_sub_sub_nonneg_of_mem_subdifferential hRp
    (neg_gradient_mem_subdifferential_of_isMinOn hRc hRp (hd y) hy)
    (neg_gradient_mem_subdifferential_of_isMinOn hRc hRp (hd xstar) hxstar)
  rw [show -∇ E y - -∇ E xstar = -((∇ E y - ∇ E (xstar + t • (y - xstar))) +
      (∇ E (xstar + t • (y - xstar)) - ∇ E xstar)) by abel, inner_neg_left, inner_add_left] at h3
  linarith

omit [FiniteDimensional ℝ X] in
/-- **Strict convexity makes the minimizer unique**: for `R` convex and proper and `E` convex,
if `E` is strictly convex or `R` is strictly convex on `dom R`, a minimizer `x⋆` of `E + R` is the
only one.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.27 (ii). -/
@[blueprint "ctds:thm:proximal-gradient-hierarchy:ii:unique"
  (title := "Strict convexity makes the composite minimizer unique")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space,
    $R : X \to \mathbb{R} \cup \{+\infty\}$ proper and convex, and
    $\mathcal{E} : X \to \mathbb{R}$ convex, and let $\mathcal{E}$ be strictly convex or $R$
    strictly convex on $\operatorname{dom} R$.  A minimizer $x^\star$ of $\mathcal{E} + R$ is its
    unique minimizer.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.27~(ii). -/)
  (proof := /-- Every minimizer lies in $\operatorname{dom} R$, as $R$ is proper.  On the convex
    set $\operatorname{dom} R$ the function $\mathcal{E} + R$ is the sum of a convex and a
    strictly convex function, hence strictly convex; a strictly convex function has at most one
    minimizer. -/)]
theorem ProximalGradient.setOf_isMinOn_eq_singleton_of_strictConvexOn {xstar : X}
    (hRc : IsConvex R)
    (hRp : IsProper R)
    (hconv : ConvexOn ℝ univ E)
    (hstrict : StrictConvexOn ℝ univ E ∨
      StrictConvexOn ℝ (effectiveDomain R) fun x => (R x).toReal)
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar) :
    {x | IsMinOn (fun y => (E y : EReal) + R y) univ x} = {xstar} := by
  -- every minimizer lies in `dom R`, as `R` is proper
  have hdom : ∀ y, IsMinOn (fun y => (E y : EReal) + R y) univ y → y ∈ effectiveDomain R :=
    fun _ hy => mem_effectiveDomain_of_isMinOn hRp hy
  -- on `dom R` the cost is the real function `E + R`, strictly convex there
  have hmin : ∀ y, IsMinOn (fun y => (E y : EReal) + R y) univ y →
      IsMinOn (fun z => E z + (R z).toReal) (effectiveDomain R) y := by
    intro y hy
    refine isMinOn_iff.2 fun z hz => ?_
    have h := isMinOn_iff.1 hy z (mem_univ z)
    rwa [← hRp.coe_toReal (hdom y hy), ← hRp.coe_toReal hz, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at h
  have hf : StrictConvexOn ℝ (effectiveDomain R) fun z => E z + (R z).toReal := by
    rcases hstrict with h | h
    · exact (h.subset (subset_univ _) hRc.convex_effectiveDomain).add_convexOn
        (hRc.convexOn_toReal hRp)
    · exact (hconv.subset (subset_univ _) hRc.convex_effectiveDomain).add_strictConvexOn h
  -- a strictly convex function has at most one minimizer
  ext y
  refine ⟨fun hy => mem_singleton_iff.2 (hf.eq_of_isMinOn (hmin y hy) (hmin xstar hxstar)
    (hdom y hy) (hdom xstar hxstar)), fun hy => (mem_singleton_iff.1 hy) ▸ hxstar⟩

/-- **A radial curvature bound makes the minimizer unique**: for `R` convex and proper and `E`
twice continuously differentiable with `g(r) ≤ ⟪∇²E(x⋆ + r u) u, u⟫` for unit `u` and `r ≥ 0`,
where `G(r) = ∫₀ʳ g > 0` for `r > 0`, a minimizer `x⋆` of `E + R` is the only one.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.27 (ii). -/
@[blueprint "ctds:thm:proximal-gradient-hierarchy:ii:radial-unique"
  (title := "A radial curvature bound makes the composite minimizer unique")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space,
    $R : X \to \mathbb{R} \cup \{+\infty\}$ proper and convex, $\mathcal{E} : X \to \mathbb{R}$
    twice continuously differentiable, and $x^\star$ a minimizer of $\mathcal{E} + R$.  Let
    $g : \mathbb{R} \to \mathbb{R}$ be locally integrable on $[0, \infty)$ with
    $G(r) = \int_0^r g(s) \, ds > 0$ for $r > 0$ and the radial curvature bound
    \[ g(r) \le \bigl\langle D\nabla\mathcal{E}(x^\star + r u) u, u \bigr\rangle,
      \qquad \|u\| = 1, \quad r \ge 0. \]
    Then $x^\star$ is the unique minimizer of $\mathcal{E} + R$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.27~(ii). -/)
  (proof := /-- Let $y \ne x^\star$ be a minimizer and $r = \|y - x^\star\| > 0$.  The radial
    curvature bound integrates (\cref{ctds:fact:gradient-radial:convexity:integrated}) to
    $\langle \nabla \mathcal{E}(y) - \nabla \mathcal{E}(x^\star), y - x^\star \rangle \ge
    r G(r) > 0$.  Both minimizers lie in $\operatorname{dom} R$, as $R$ is proper, so at both
    $-\nabla \mathcal{E} \in \partial R$ (the composite Fermat rule for local minimizers,
    \cref{ctds:lemma:composite-Fermat:i}, which needs no convexity of $\mathcal{E}$), and the
    subdifferential is monotone, so
    $\langle -\nabla \mathcal{E}(y) + \nabla \mathcal{E}(x^\star), y - x^\star \rangle \ge 0$, a
    contradiction. -/)]
theorem ProximalGradient.setOf_isMinOn_eq_singleton_of_radialCurvature {g : ℝ → ℝ} {xstar : X}
    (hRc : IsConvex R)
    (hRp : IsProper R)
    (hE : ContDiff ℝ 2 E)
    (hg : LocallyIntegrableOn g (Ici 0))
    (hG : ∀ r, 0 < r → 0 < ∫ s in (0 : ℝ)..r, g s)
    (hcurv : ∀ u : X, ‖u‖ = 1 → ∀ r, 0 ≤ r → g r ≤ ⟪fderiv ℝ (∇ E) (xstar + r • u) u, u⟫)
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar) :
    {x | IsMinOn (fun y => (E y : EReal) + R y) univ x} = {xstar} := by
  have hd : Differentiable ℝ E := hE.differentiable (by norm_num)
  ext y
  refine ⟨fun hy => ?_, fun hy => (mem_singleton_iff.1 hy) ▸ hxstar⟩
  by_contra hne
  have hr : 0 < ‖y - xstar‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  -- the integrated curvature bound: `⟪∇E(y) - ∇E(x⋆), y - x⋆⟫ ≥ r G(r) > 0`
  have hint := mul_integral_le_inner_sub_of_radial_curvature convex_univ (mem_univ xstar)
    (mem_univ y)
    (fun z _ => (hE.gradient (m := 1) (by norm_num)).differentiable (by norm_num) z)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (norm_nonneg _)).2
      (hg.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc))
    (fun u hu r hr _ => hcurv u hu r hr)
  -- the composite Fermat rule at both minimizers and the monotone subdifferential
  have hmono := inner_sub_sub_nonneg_of_mem_subdifferential hRp
    (neg_gradient_mem_subdifferential_of_isMinOn hRc hRp (hd y) hy)
    (neg_gradient_mem_subdifferential_of_isMinOn hRc hRp (hd xstar) hxstar)
  rw [show -∇ E y - -∇ E xstar = -(∇ E y - ∇ E xstar) by abel, inner_neg_left] at hmono
  linarith [mul_pos hr (hG _ hr)]

end Field

/-! ## Proximal gradient dynamics -/

namespace ProximalGradient

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {s : ContinuousSystem X Unit Y} {E : X → ℝ} {R : X → EReal} {γ : ℝ}

/-! ### Well-posedness -/

-- Port: `../predictiveCoding/Research/Foundations/ProximalGradient/Basic.lean`,
-- `isForwardComplete_proximalGradientFlow` (line 74), on a system with `hF`.
/-- **Solutions of the proximal gradient dynamics exist for all forward time.**

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.23 (i). -/
@[blueprint "ctds:prop:proximal-gradient-basics:i:forward-complete"
  (title := "Proximal gradient dynamics are forward complete")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space,
    $R : X \to \mathbb{R} \cup \{+\infty\}$ proper, lower semicontinuous and convex, $\gamma > 0$,
    and $\mathcal{E} : X \to \mathbb{R}$ with $\nabla \mathcal{E}$ Lipschitz.  The proximal
    gradient dynamics $\dot x = F_{\mathrm{prox},\gamma}(x)$
    (\cref{ctds:eq:proximal-gradient-dynamics}) are forward complete
    (\cref{def:continuousSystem-isForwardComplete}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.23~(i). -/)
  (proof := /-- The field is globally Lipschitz
    (\cref{ctds:prop:proximal-gradient-basics:i:lipschitz}), hence continuous, and a globally
    Lipschitz time-invariant field is forward complete
    (\cref{thm:continuousSystem-isForwardComplete-of-lipschitz}). -/)]
theorem isForwardComplete {ℓ : NNReal}
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hL : LipschitzWith ℓ (∇ E)) :
    s.IsForwardComplete (fun _ => ()) := by
  exact ContinuousSystem.isForwardComplete_of_lipschitz
    (ContinuousSystem.continuous_uncurry_vectorField_of_timeInvariant hF
      (lipschitzWith_proximalGradientField hR hγ hL).continuous)
    fun t => ContinuousSystem.vectorField_eq_of_timeInvariant hF t ▸
      lipschitzWith_proximalGradientField hR hγ hL

-- Port: `../predictiveCoding/Research/Foundations/ProximalGradient/Basic.lean`,
-- `hasUniqueSolutions_proximalGradientFlow` (line 83), on a system with `hF`.
/-- **Solutions of the proximal gradient dynamics are unique.**

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.23 (i). -/
@[blueprint "ctds:prop:proximal-gradient-basics:i:unique"
  (title := "Proximal gradient dynamics have unique solutions")
  (statement := /-- Under the hypotheses of
    \cref{ctds:prop:proximal-gradient-basics:i:forward-complete}, the proximal gradient dynamics
    have unique solutions (\cref{def:continuousSystem-hasUniqueSolutions}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.23~(i). -/)
  (proof := /-- The field is globally Lipschitz
    (\cref{ctds:prop:proximal-gradient-basics:i:lipschitz}), and a Lipschitz field has unique
    solutions (\cref{thm:continuousSystem-hasUniqueSolutions-of-lipschitz}). -/)]
theorem hasUniqueSolutions {ℓ : NNReal}
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hL : LipschitzWith ℓ (∇ E)) :
    s.HasUniqueSolutions (fun _ => ()) := by
  exact ContinuousSystem.hasUniqueSolutions_of_lipschitz fun t =>
    ContinuousSystem.vectorField_eq_of_timeInvariant hF t ▸
      lipschitzWith_proximalGradientField hR hγ hL

/-- With the field continuous, a trajectory on an order-connected time set `I` is a classical
solution: `ẋ(τ) = F_γ(x(τ))` within `I`. -/
private lemma hasDerivWithinAt_of_isTrajectoryOn {x : ℝ → X} {I : Set ℝ}
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hFc : Continuous (proximalGradientField γ E R))
    (hI : I.OrdConnected)
    (hx : s.IsTrajectoryOn (fun _ => ()) x I) :
    ∀ τ ∈ I, HasDerivWithinAt x (proximalGradientField γ E R (x τ)) I τ := fun τ hτ => by
  simpa [ContinuousSystem.vectorField, hF] using
    (ContinuousSystem.isTrajectoryOn_iff_isIntegralCurveOn_of_continuous
      (ContinuousSystem.continuous_uncurry_vectorField_of_timeInvariant hF hFc) hI).1 hx τ hτ

/-! ### Energy dissipation -/

/-- **The epigraph argument**: along `ẋ = z(t) - x` on `[a, b]`, with `z` continuous in `dom R`
and `R ∘ z` continuous, the scalar lag `ṙ = R(z(t)) - r` from `r(a) = R(x(a))` dominates `R ∘ x`:
the pair `(x, r)` follows the lag toward `(z, R ∘ z)`, in the closed convex epigraph of `R`. -/
private lemma exists_le_of_hasDerivWithinAt_sub {x z : ℝ → X} {a b : ℝ}
    (hR : IsClosedConvexProper R)
    (hab : a ≤ b)
    (hz : ContinuousOn z (Icc a b))
    (hzD : ∀ s ∈ Icc a b, z s ∈ effectiveDomain R)
    (hRz : ContinuousOn (fun s => (R (z s)).toReal) (Icc a b))
    (hx : ∀ s ∈ Icc a b, HasDerivWithinAt x (z s - x s) (Icc a b) s)
    (hxa : x a ∈ effectiveDomain R) :
    ∃ r : ℝ → ℝ, r a = (R (x a)).toReal ∧
      (∀ s ∈ Icc a b, HasDerivWithinAt r ((R (z s)).toReal - r s) (Ici s) s) ∧
      ∀ s ∈ Icc a b, R (x s) ≤ r s := by
  -- the scalar lag, with its input extended continuously to `ℝ`
  have hproj (s : ℝ) : max a (min b s) ∈ Icc a b :=
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hρ : Continuous fun s => (R (z (max a (min b s)))).toReal :=
    hRz.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hproj
  have hρeq (s : ℝ) (hs : s ∈ Icc a b) : (R (z (max a (min b s)))).toReal = (R (z s)).toReal := by
    rw [min_eq_right hs.2, max_eq_right hs.1]
  obtain ⟨r, hr0, hr, -⟩ := exists_isIntegralCurveOn_Ici
    (f := fun t q => (R (z (max a (min b t)))).toReal - q) (K := 1)
    ((hρ.comp continuous_fst).sub continuous_snd)
    (fun t => LipschitzWith.of_dist_le_mul fun q q' => by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_sub_comm q q',
        show (R (z (max a (min b t)))).toReal - q - ((R (z (max a (min b t)))).toReal - q') =
          q' - q by ring])
    a (R (x a)).toReal
  have hrderiv (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivWithinAt r ((R (z s)).toReal - r s) (Icc a b) s := by
    rw [← hρeq s hs]
    exact (hr s hs.1).mono Icc_subset_Ici_self
  refine ⟨r, hr0, fun s hs => ?_, fun s hs => ?_⟩
  · rw [← hρeq s hs]
    exact (hr s hs.1).mono (Ici_subset_Ici.2 hs.1)
  · -- `(x, r)` follows the lag toward `(z, R ∘ z)`, which lies in the epigraph of `R`
    exact mem_of_hasDerivWithinAt_sub_of_mem (C := {p : X × ℝ | R p.1 ≤ p.2})
      (x := fun s => (x s, r s)) (w := fun s => (z s, (R (z s)).toReal)) hR.isConvex
      (hR.lowerSemicontinuous.isClosed_epigraph.preimage
        (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd)))
      (hz.prodMk hRz) (fun s hs => (hR.isProper.coe_toReal (hzD s hs)).ge)
      (fun s hs => (hx s hs).prodMk (hrderiv s hs))
      (show R (x a) ≤ ((r a : ℝ) : EReal) by rw [hr0, hR.isProper.coe_toReal hxa]) s hs

-- Port: `../predictiveCoding/Research/Foundations/ProximalGradient/Energy.lean`,
-- `mem_effectiveDomain_of_isTrajectoryOn` (line 153) and
-- `mem_effectiveDomain_of_isTrajectoryOn_firstOrderLag` (line 101); here as forward invariance on
-- segments.
/-- **The effective domain of the regularizer is forward invariant** for the proximal gradient
dynamics of a continuously differentiable `E`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.23 (ii). -/
@[blueprint "ctds:prop:proximal-gradient-basics:ii:invariant"
  (title := "The effective domain is forward invariant")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space,
    $R : X \to \mathbb{R} \cup \{+\infty\}$ proper, lower semicontinuous and convex, $\gamma > 0$,
    and $\mathcal{E} : X \to \mathbb{R}$ continuously differentiable.  The effective domain
    $\operatorname{dom} R$ (\cref{ctds:sec:composite-optimization:effective-domain}) is forward
    invariant (\cref{def:continuousSystem-isForwardInvariant}) for the proximal gradient
    dynamics (\cref{ctds:eq:proximal-gradient-dynamics}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.23~(ii). -/)
  (proof := /-- Let $x$ be a trajectory on $[t_1, t]$ with $x(t_1) \in \operatorname{dom} R$.  The
    field is continuous, so $x$ is a classical solution
    (\cref{thm:continuousSystem-isTrajectoryOn-iff-isIntegralCurveOn-of-continuous}) of
    $\dot x = z(s) - x$, with $z(s) = \operatorname{prox}_{\gamma R}(x(s) - \gamma \nabla
    \mathcal{E}(x(s)))$ continuous and in $\operatorname{dom} R$, and $s \mapsto R(z(s))$
    continuous (\cref{lem:continuous-toReal-comp-prox}).  The pair $(x(s), r(s))$, where $r$
    solves the scalar lag $\dot r = R(z(s)) - r$ with $r(t_1) = R(x(t_1))$, follows the lag
    toward $(z(s), R(z(s)))$, which lies in the epigraph of $R$, closed and convex by lower
    semicontinuity and convexity.  Convex invariance for the lag
    (\cref{lem:mem-of-hasDerivWithinAt-sub-of-mem}) keeps $(x(s), r(s))$ in the epigraph, so
    $R(x(t)) \le r(t) < \infty$. -/)]
theorem isForwardInvariant_effectiveDomain
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ContDiff ℝ 1 E) :
    s.IsForwardInvariant (fun _ => ()) (effectiveDomain R) := by
  intro t₀ t₁ x hx hx₀ t ht
  have hgc : Continuous (∇ E) := (hE.gradient (m := 0) (by norm_num)).continuous
  have hv : Continuous fun y => y - γ • ∇ E y := continuous_id.sub (hgc.const_smul γ)
  have hxc : ContinuousOn x (Icc t₀ t₁) := hx.continuousOn ordConnected_Icc
  obtain ⟨r, -, -, hle⟩ := exists_le_of_hasDerivWithinAt_sub
    (z := fun τ => prox γ R (x τ - γ • ∇ E (x τ))) hR (ht.1.trans ht.2)
    ((lipschitzWith_prox hR hγ).continuous.comp_continuousOn (hv.comp_continuousOn hxc))
    (fun τ _ => prox_mem hR hγ _)
    ((continuous_toReal_comp_prox hR hγ).comp_continuousOn (hv.comp_continuousOn hxc))
    (fun τ hτ => by
      -- `x` is a classical solution of `ẋ = z - x`, `z = prox_{γR}(x - γ∇E(x))`
      rw [prox_sub_smul_gradient_eq_add_proximalGradientField, add_sub_cancel_left]
      exact hasDerivWithinAt_of_isTrajectoryOn hF (continuous_proximalGradientField hR hγ hgc)
        ordConnected_Icc hx τ hτ)
    hx₀
  exact lt_of_le_of_lt (hle t ht) (EReal.coe_lt_top _)

-- Port: `../predictiveCoding/Research/Foundations/ProximalGradient/Energy.lean`,
-- `diniDerivRight_cost_le` (line 206), with the chord bound
-- `diniDerivRight_le_of_isTrajectoryOn_firstOrderLag` (line 116).
/-- **The dissipation inequality**: along a trajectory of the proximal gradient dynamics on
`[0, ∞)`, at every time `t ≥ 0` with `x(t) ∈ dom R`,
`D⁺ (E + R)(x(t)) ≤ -‖F_γ(x(t))‖² / γ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.23 (ii),
equation (8.40). -/
@[blueprint "ctds:eq:proxgrad-cost-dissipation"
  (title := "Dissipation inequality of the proximal gradient dynamics")
  (statement := /-- Under the hypotheses of
    \cref{ctds:prop:proximal-gradient-basics:ii:invariant}, let $x$ be a trajectory on
    $[0, \infty)$ (\cref{def:continuousSystem-isTrajectoryOn}) and $t \ge 0$ with
    $x(t) \in \operatorname{dom} R$.  Then the cost $\mathcal{E}_{\mathrm{tot}} = \mathcal{E} + R$
    is finite at $x(t)$ and
    \[ D^{+} \mathcal{E}_{\mathrm{tot}}\bigl(x(t)\bigr) \le
      -\frac{1}{\gamma} \bigl\|F_{\mathrm{prox},\gamma}\bigl(x(t)\bigr)\bigr\|^2 \]
    (\cref{ctds:def:Dini-derivatives}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.23~(ii), equation~(8.40). -/)
  (proof := /-- Let $z(s) = \operatorname{prox}_{\gamma R}(x(s) - \gamma \nabla \mathcal{E}(x(s)))$,
    so that $\dot x = z - x$, and $z = z(t)$.  As in
    \cref{ctds:prop:proximal-gradient-basics:ii:invariant}, the solution $r$ of the scalar lag
    $\dot r = R(z(s)) - r$ with $r(t) = R(x(t))$ satisfies $R(x(s)) \le r(s)$ for $s \ge t$
    (convex invariance of the epigraph, \cref{lem:mem-of-hasDerivWithinAt-sub-of-mem}), with
    equality at $s = t$; $s \mapsto R(z(s))$ is continuous
    (\cref{lem:continuous-toReal-comp-prox}), so $r$ has right derivative $R(z) - R(x(t))$ at
    $t$ and $D^{+} R(x(t)) \le R(z) - R(x(t))$.  The chain rule for
    $\mathcal{E}$ and the sum rule (\cref{lem:diniDerivRight-add-of-hasDerivWithinAt}) give
    $D^{+} \mathcal{E}_{\mathrm{tot}}(x(t)) \le \langle \nabla \mathcal{E}(x(t)), z - x(t)
    \rangle + R(z) - R(x(t))$.  The subgradient
    $s_z = (x(t) - z)/\gamma - \nabla \mathcal{E}(x(t)) \in \partial R(z)$ (proximal optimality)
    gives $R(z) - R(x(t)) \le \langle s_z, z - x(t) \rangle$, and the sum is
    $-\|z - x(t)\|^2/\gamma$, with $z - x(t) = F_{\mathrm{prox},\gamma}(x(t))$. -/)]
theorem diniDerivRight_cost_le {x : ℝ → X} {t : ℝ}
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ContDiff ℝ 1 E)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (ht : 0 ≤ t)
    (hdom : x t ∈ effectiveDomain R) :
    D⁺ (fun τ => E (x τ) + (R (x τ)).toReal) t ≤
      ((-‖proximalGradientField γ E R (x t)‖ ^ 2 / γ : ℝ) : EReal) := by
  have hd : Differentiable ℝ E := hE.differentiable (by norm_num)
  have hgc : Continuous (∇ E) := (hE.gradient (m := 0) (by norm_num)).continuous
  have hv : Continuous fun y => y - γ • ∇ E y := continuous_id.sub (hgc.const_smul γ)
  -- `x` is a classical solution of `ẋ = z - x`, `z = prox_{γR}(x - γ∇E(x))`
  have hlag (τ : ℝ) (hτ : τ ∈ Ici (0 : ℝ)) :
      HasDerivWithinAt x (prox γ R (x τ - γ • ∇ E (x τ)) - x τ) (Ici 0) τ := by
    rw [prox_sub_smul_gradient_eq_add_proximalGradientField, add_sub_cancel_left]
    exact hasDerivWithinAt_of_isTrajectoryOn hF (continuous_proximalGradientField hR hγ hgc)
      ordConnected_Ici hx τ hτ
  have hsub : Icc t (t + 1) ⊆ Ici 0 := fun τ hτ => mem_Ici.2 (ht.trans hτ.1)
  have hxc : ContinuousOn x (Icc t (t + 1)) := (hx.continuousOn ordConnected_Ici).mono hsub
  -- the chord bound: `R ∘ x` stays below the scalar lag `r` with `ṙ(t) = R(z) - R(x(t))`
  obtain ⟨r, hr0, hr, hle⟩ := exists_le_of_hasDerivWithinAt_sub
    (z := fun τ => prox γ R (x τ - γ • ∇ E (x τ))) hR (by linarith : t ≤ t + 1)
    ((lipschitzWith_prox hR hγ).continuous.comp_continuousOn (hv.comp_continuousOn hxc))
    (fun τ _ => prox_mem hR hγ _)
    ((continuous_toReal_comp_prox hR hγ).comp_continuousOn (hv.comp_continuousOn hxc))
    (fun τ hτ => (hlag τ (hsub hτ)).mono hsub) hdom
  have hDR : D⁺ (fun τ => (R (x τ)).toReal) t ≤
      (((R (prox γ R (x t - γ • ∇ E (x t)))).toReal - (R (x t)).toReal : ℝ) : EReal) := by
    calc D⁺ (fun τ => (R (x τ)).toReal) t ≤ D⁺ r t :=
          diniDerivRight_mono hr0.symm (by
            filter_upwards [Ioo_mem_nhdsGT (lt_add_one t)] with τ hτ
            have h := hle τ ⟨hτ.1.le, hτ.2.le⟩
            rwa [← hR.isProper.coe_toReal (lt_of_le_of_lt h (EReal.coe_lt_top _)),
              EReal.coe_le_coe_iff] at h)
      _ = _ := by
          rw [diniDerivRight_of_hasDerivWithinAt (hr t ⟨le_rfl, by linarith⟩), hr0]
  -- the chain rule for `E`
  have hEd : HasDerivWithinAt (fun τ => E (x τ))
      ⟪∇ E (x t), prox γ R (x t - γ • ∇ E (x t)) - x t⟫ (Ici t) t := by
    rw [inner_gradient_left]
    exact (hd (x t)).hasFDerivAt.comp_hasDerivWithinAt t ((hlag t ht).mono (Ici_subset_Ici.2 ht))
  rw [show (fun τ => E (x τ) + (R (x τ)).toReal) =
      (fun τ => (R (x τ)).toReal) + fun τ => E (x τ) from funext fun τ => add_comm _ _,
    diniDerivRight_add_of_hasDerivWithinAt hEd]
  refine (add_le_add hDR le_rfl).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  -- the subgradient `γ⁻¹ (x - γ∇E(x) - z) ∈ ∂R(z)` of proximal optimality, tested at `x(t)`
  have hsg := (eq_prox_iff hR hγ (v := x t - γ • ∇ E (x t))).1 rfl (x t)
  rw [← hR.isProper.coe_toReal (prox_mem hR hγ _), ← hR.isProper.coe_toReal hdom,
    ← EReal.coe_add, EReal.coe_le_coe_iff,
    show x t - γ • ∇ E (x t) - prox γ R (x t - γ • ∇ E (x t)) =
      (x t - prox γ R (x t - γ • ∇ E (x t))) - γ • ∇ E (x t) by abel,
    real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    mul_sub, ← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul, ← div_eq_inv_mul] at hsg
  rw [proximalGradientField, neg_add_eq_sub, ← neg_sub (x t), inner_neg_right, norm_neg, neg_div]
  linarith

-- Port: `../predictiveCoding/Research/Foundations/ProximalGradient/Energy.lean`,
-- `cost_add_integral_le` (line 249), with the cost in `EReal`.
/-- **The energy inequality**: along a trajectory on `[0, ∞)` starting in `dom R`,
`(E + R)(x(t)) + γ⁻¹ ∫₀ᵗ ‖F_γ(x(s))‖² ds ≤ (E + R)(x(0))` for `t ≥ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.23 (ii). -/
@[blueprint "ctds:prop:proximal-gradient-basics:ii"
  (title := "Energy inequality of the proximal gradient dynamics")
  (statement := /-- Under the hypotheses of
    \cref{ctds:prop:proximal-gradient-basics:ii:invariant}, every trajectory $x$ on $[0, \infty)$
    with $x(0) \in \operatorname{dom} R$ satisfies, for $t \ge 0$,
    \[ \mathcal{E}_{\mathrm{tot}}\bigl(x(t)\bigr) + \frac{1}{\gamma} \int_0^t
      \bigl\|F_{\mathrm{prox},\gamma}\bigl(x(s)\bigr)\bigr\|^2 \, ds \le
      \mathcal{E}_{\mathrm{tot}}\bigl(x(0)\bigr). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.23~(ii). -/)
  (proof := /-- By forward invariance (\cref{ctds:prop:proximal-gradient-basics:ii:invariant})
    the cost is finite along the trajectory, and by the dissipation inequality
    (\cref{ctds:eq:proxgrad-cost-dissipation}) and the sum rule
    (\cref{lem:diniDerivRight-add-of-hasDerivWithinAt}) the function
    $\psi(t) = \mathcal{E}_{\mathrm{tot}}(x(t)) + \gamma^{-1} \int_0^t
    \|F_{\mathrm{prox},\gamma}(x(s))\|^2 \, ds$ has $D^{+} \psi \le 0$ on $[0, \infty)$; the
    integrand is continuous, so the integral term is differentiable.  The function $\psi$ is
    lower semicontinuous: $\mathcal{E}_{\mathrm{tot}}$ is, and $x$ is continuous.  A lower
    semicontinuous function with nonpositive upper right Dini derivative is nonincreasing
    (\cref{lem:lowerSemicontinuousOn-antitoneOn-of-diniDerivRight-nonpos}), so
    $\psi(t) \le \psi(0)$. -/)]
theorem cost_add_integral_le {x : ℝ → X} {t : ℝ}
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ContDiff ℝ 1 E)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hdom : x 0 ∈ effectiveDomain R)
    (ht : 0 ≤ t) :
    (E (x t) : EReal) + R (x t) +
        ((γ⁻¹ * ∫ τ in (0 : ℝ)..t, ‖proximalGradientField γ E R (x τ)‖ ^ 2 : ℝ) : EReal) ≤
      (E (x 0) : EReal) + R (x 0) := by
  have hFc := continuous_proximalGradientField hR hγ
    (hE.gradient (m := 0) (by norm_num)).continuous
  have hxc : ContinuousOn x (Ici 0) := hx.continuousOn ordConnected_Ici
  -- the trajectory stays in `dom R`
  have hxD (τ : ℝ) (hτ : τ ∈ Ici (0 : ℝ)) : x τ ∈ effectiveDomain R :=
    isForwardInvariant_effectiveDomain hF hR hγ hE 0 τ x (hx.mono Icc_subset_Ici_self) hdom τ
      ⟨hτ, le_rfl⟩
  -- the squared speed, extended continuously to `ℝ`
  set V : ℝ → ℝ := fun τ => ‖proximalGradientField γ E R (x (max 0 τ))‖ ^ 2 with hV
  have hVc : Continuous V :=
    ((hFc.comp_continuousOn hxc).comp_continuous (continuous_const.max continuous_id)
      fun τ => le_max_left 0 τ).norm.pow 2
  have hint (τ : ℝ) :
      HasDerivAt (fun u => γ⁻¹ * ∫ v in (0 : ℝ)..u, V v) (γ⁻¹ * V τ) τ :=
    (hVc.integral_hasStrictDerivAt 0 τ).hasDerivAt.const_mul γ⁻¹
  -- `ψ = (E + R) ∘ x + γ⁻¹ ∫₀ V` is lower semicontinuous with `D⁺ ψ ≤ 0` on `[0, t]`
  have hψ : AntitoneOn ((fun τ => E (x τ) + (R (x τ)).toReal) +
      fun τ => γ⁻¹ * ∫ u in (0 : ℝ)..τ, V u) (Icc 0 t) := by
    refine LowerSemicontinuousOn.antitoneOn_of_diniDerivRight_nonpos ?_ fun τ hτ => ?_
    · refine LowerSemicontinuousOn.add ?_ (continuous_iff_continuousAt.2 fun τ =>
        (hint τ).continuousAt).continuousOn.lowerSemicontinuousOn
      refine ((hE.continuous.comp_continuousOn hxc).mono
        Icc_subset_Ici_self).lowerSemicontinuousOn.add ?_
      -- `R ∘ x` is lower semicontinuous, and finite on `[0, t]`
      intro τ hτ y hy
      have h1 : ((y : ℝ) : EReal) < R (x τ) := by
        rw [← hR.isProper.coe_toReal (hxD τ hτ.1)]
        exact EReal.coe_lt_coe_iff.2 hy
      filter_upwards [((hxc τ hτ.1).mono Icc_subset_Ici_self).tendsto.eventually
        (hR.lowerSemicontinuous (x τ) y h1), self_mem_nhdsWithin] with u hu hu'
      rw [← hR.isProper.coe_toReal (hxD u hu'.1)] at hu
      exact EReal.coe_lt_coe_iff.1 hu
    · rw [diniDerivRight_add_of_hasDerivWithinAt (hint τ).hasDerivWithinAt]
      refine (add_le_add (diniDerivRight_cost_le hF hR hγ hE hx hτ.1 (hxD τ hτ.1))
        le_rfl).trans ?_
      rw [← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff, hV]
      simp only [max_eq_right hτ.1]
      rw [neg_div, div_eq_inv_mul]
      linarith
  have h := hψ ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [Pi.add_apply, intervalIntegral.integral_same, mul_zero, add_zero] at h
  have hVt : ∫ τ in (0 : ℝ)..t, V τ =
      ∫ τ in (0 : ℝ)..t, ‖proximalGradientField γ E R (x τ)‖ ^ 2 :=
    intervalIntegral.integral_congr fun τ hτ => by
      rw [uIcc_of_le ht] at hτ
      simp only [hV, max_eq_right hτ.1]
  rw [hVt] at h
  rw [← hR.isProper.coe_toReal (hxD t ht), ← hR.isProper.coe_toReal hdom]
  exact_mod_cast h

-- Port: `../predictiveCoding/Research/Foundations/ProximalGradient/Energy.lean`,
-- `antitoneOn_cost` (line 233), with the cost in `EReal` and without `x(0) ∈ dom R`.
/-- **The cost is nonincreasing**: along every trajectory on `[0, ∞)` the cost
`(E + R)(x(t)) ∈ EReal` is nonincreasing; it is finite from the first time the trajectory is in
`dom R` on.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.23 (ii). -/
@[blueprint "ctds:prop:proximal-gradient-basics:ii:antitone"
  (title := "The cost of the proximal gradient dynamics is nonincreasing")
  (statement := /-- Under the hypotheses of
    \cref{ctds:prop:proximal-gradient-basics:ii:invariant}, along every trajectory $x$ on
    $[0, \infty)$ the cost $t \mapsto \mathcal{E}_{\mathrm{tot}}(x(t)) \in \mathbb{R} \cup
    \{+\infty\}$ is nonincreasing.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.23~(ii). -/)
  (proof := /-- Let $0 \le t_1 \le t_2$.  If $x(t_1) \notin \operatorname{dom} R$, the cost at
    $t_1$ is $+\infty$.  Otherwise apply the energy inequality
    (\cref{ctds:prop:proximal-gradient-basics:ii}) to the trajectory shifted to start at $t_1$;
    the integral term is nonnegative. -/)]
theorem antitoneOn_cost {x : ℝ → X}
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ContDiff ℝ 1 E)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0)) :
    AntitoneOn (fun t => (E (x t) : EReal) + R (x t)) (Ici 0) := by
  intro a ha b hb hab
  by_cases hxa : x a ∈ effectiveDomain R
  · -- the energy inequality for the trajectory shifted to start at `a`
    have h := cost_add_integral_le hF hR hγ hE
      (hx.comp_add_of_mapsTo (ContinuousSystem.F_eq_of_timeInvariant hF) a fun τ hτ =>
        mem_Ici.2 (by linarith [mem_Ici.1 hτ, mem_Ici.1 ha]))
      (by simpa using hxa) (sub_nonneg.2 hab)
    simp only [zero_add, sub_add_cancel] at h
    refine le_trans (le_add_of_nonneg_right ?_) h
    exact EReal.coe_nonneg.2 (mul_nonneg (inv_nonneg.2 hγ.le)
      (intervalIntegral.integral_nonneg (sub_nonneg.2 hab) fun _ _ => sq_nonneg _))
  · -- the cost at `a` is `+∞`
    simp only
    rw [notMem_effectiveDomain_iff.1 hxa, EReal.coe_add_top]
    exact le_top

/-- **Trajectories from outside the domain**: a trajectory on `[0, ∞)` either never enters
`dom R`, or lies in `dom R` at every time after `t₁ = inf {τ ≥ 0 | x(τ) ∈ dom R}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 8.4.2. -/
@[blueprint "ctds:prop:proximal-gradient-basics:outside-domain"
  (title := "Trajectories from outside the effective domain")
  (statement := /-- Under the hypotheses of
    \cref{ctds:prop:proximal-gradient-basics:ii:invariant}, let $x$ be a trajectory on
    $[0, \infty)$.  Either $x(t) \notin \operatorname{dom} R$ for every $t \ge 0$, or
    $x(t) \in \operatorname{dom} R$ for every $t > t_1$, where
    $t_1 = \inf\{\tau \ge 0 : x(\tau) \in \operatorname{dom} R\}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~8.4.2. -/)
  (proof := /-- If some $x(\tau)$, $\tau \ge 0$, lies in $\operatorname{dom} R$, then for
    $t > t_1$ there is such a $\tau \le t$, by definition of the infimum, and forward invariance
    (\cref{ctds:prop:proximal-gradient-basics:ii:invariant}) on $[\tau, t]$ gives
    $x(t) \in \operatorname{dom} R$. -/)]
theorem forall_notMem_or_forall_mem_effectiveDomain {x : ℝ → X}
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ContDiff ℝ 1 E)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0)) :
    (∀ t ∈ Ici (0 : ℝ), x t ∉ effectiveDomain R) ∨
      ∀ t > sInf {τ ∈ Ici (0 : ℝ) | x τ ∈ effectiveDomain R}, x t ∈ effectiveDomain R := by
  by_cases h : ∃ τ ∈ Ici (0 : ℝ), x τ ∈ effectiveDomain R
  · -- below each `t > t₁` the trajectory enters `dom R`, which is forward invariant
    right
    intro t ht
    obtain ⟨τ, ⟨hτ0, hτ⟩, hτt⟩ :=
      exists_lt_of_csInf_lt (s := {τ ∈ Ici (0 : ℝ) | x τ ∈ effectiveDomain R})
        (by obtain ⟨τ, hτ0, hτ⟩ := h; exact ⟨τ, hτ0, hτ⟩) ht
    exact isForwardInvariant_effectiveDomain hF hR hγ hE τ t x
      (hx.mono ((Icc_subset_Ici_iff hτt.le).2 hτ0)) hτ t ⟨hτt.le, le_rfl⟩
  · left
    exact fun t ht hxt => h ⟨t, ht, hxt⟩

/-! ### Nonexpansivity and the fixed-point representation -/

open scoped LogNorm in
/-- **The proximal gradient field has a nonpositive one-sided Lipschitz constant**: for `R`
closed, convex and proper, `γ > 0`, `E` convex and differentiable with `∇E` `ℓ`-Lipschitz, and
`γℓ ≤ 4`, `osL(F_γ) ≤ 0` on `X`. -/
@[blueprint "lem:oneSidedLipschitz-proximalGradientField-nonpos"
  (title := "One-sided Lipschitz bound of the proximal gradient field")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of \cref{ctds:eq:proxgrad-firm-residual}, let
    $\gamma\ell \le 4$.  Then the proximal gradient field
    (\cref{ctds:eq:proximal-gradient-dynamics}) satisfies
    $\operatorname{osL}(F_{\mathrm{prox},\gamma}) \le 0$ on $X$ (\cref{def:oneSidedLipschitz}).
    -/)
  (proof := /-- By the residual estimate (\cref{ctds:eq:proxgrad-firm-residual}),
    $\langle x - y, F_{\mathrm{prox},\gamma}(x) - F_{\mathrm{prox},\gamma}(y) \rangle \le
    -(1 - \gamma\ell/4) \|F_{\mathrm{prox},\gamma}(x) - F_{\mathrm{prox},\gamma}(y)\|^2 \le 0$,
    and for the Euclidean norm this inner-product bound is
    $\operatorname{osL}(F_{\mathrm{prox},\gamma}) \le 0$
    (\cref{thm:oneSidedLipschitz-le-iff-inner}). -/)]
theorem oneSidedLipschitz_proximalGradientField_nonpos {ℓ : NNReal}
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ ≤ 4) :
    osL (proximalGradientField γ E R) on univ ≤ 0 := by
  have h := (oneSidedLipschitz_le_iff_inner (F := proximalGradientField γ E R) (C := univ) 0).2
    fun x _ y _ => by
      rw [zero_mul, real_inner_comm]
      nlinarith [inner_sub_proximalGradientField_sub_le_neg_mul_norm_sq hR hγ hE hd hL x y,
        mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - γ * ℓ / 4)
          (sq_nonneg ‖proximalGradientField γ E R x - proximalGradientField γ E R y‖)]
  simpa using h

-- Port: `../predictiveCoding/Research/Foundations/ProximalGradient/Basic.lean`,
-- `oneSidedLipschitz_proximalGradientField_nonpos` (line 204), on a system with `hF`.
/-- **The proximal gradient dynamics are infinitesimally nonexpansive** for `γℓ ≤ 4`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.23 (iii). -/
@[blueprint "ctds:prop:proximal-gradient-basics:iii"
  (title := "Proximal gradient dynamics are infinitesimally nonexpansive")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space,
    $R : X \to \mathbb{R} \cup \{+\infty\}$ proper, lower semicontinuous and convex, $\gamma > 0$,
    and $\mathcal{E} : X \to \mathbb{R}$ convex and differentiable with $\nabla \mathcal{E}$
    Lipschitz with constant $\ell \ge 0$, $\gamma\ell \le 4$.  The proximal gradient dynamics
    (\cref{ctds:eq:proximal-gradient-dynamics}) are infinitesimally nonexpansive on $X$
    (\cref{def:continuousSystem-isInfinitesimallyContractingOn} with rate $0$).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.23~(iii). -/)
  (proof := /-- $\operatorname{osL}(F_{\mathrm{prox},\gamma}) \le 0$ on $X$
    (\cref{lem:oneSidedLipschitz-proximalGradientField-nonpos}), which is infinitesimal
    nonexpansivity. -/)]
theorem isInfinitesimallyContractingOn {ℓ : NNReal}
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ ≤ 4) :
    s.IsInfinitesimallyContractingOn (fun _ => ()) univ 0 := by
  exact ContinuousSystem.isInfinitesimallyContractingOn_of_oneSidedLipschitz_le hF
    (by simpa using oneSidedLipschitz_proximalGradientField_nonpos hR hγ hE hd hL hγℓ)

-- Port: `../predictiveCoding/Research/Foundations/ProximalGradient/Basic.lean`,
-- `isTrajectoryOn_proximalGradientFlow_iff` (line 247); restated on a system with `hF` for
-- Carathéodory trajectories, with any time-scaling factor `α > 0`.
/-- **Time rescaling to a fixed-point flow**: for `α > 0`, `x` is a trajectory of the proximal
gradient dynamics on `I` if and only if `t ↦ x(t/α)` is a trajectory of the fixed-point flow
`ẏ = -y + N(y)` of `N = id + α⁻¹ F_γ` on `{t | t/α ∈ I}`.  With `α = α_γ` this is the fixed-point
flow of `N_γ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.23 (iii). -/
@[blueprint "ctds:prop:proximal-gradient-basics:iii:rescaling"
  (title := "Proximal gradient dynamics are a rescaled fixed-point flow")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space,
    $\mathcal{E} : X \to \mathbb{R}$, $R : X \to \mathbb{R} \cup \{+\infty\}$, $\gamma \in
    \mathbb{R}$ and $\alpha > 0$, and $N = \mathrm{id} + \alpha^{-1} F_{\mathrm{prox},\gamma}$.
    A map $x$ is a trajectory of the proximal gradient dynamics
    (\cref{ctds:eq:proximal-gradient-dynamics}) on $I$ if and only if $t \mapsto x(t/\alpha)$ is
    a trajectory of the fixed-point flow $\dot y = N(y) - y$
    (\cref{def:continuousSystem-fixedPointFlow}) on $\{t : t/\alpha \in I\}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.23~(iii). -/)
  (proof := /-- The field of the fixed-point flow of $N$ is
    $N(y) - y = \alpha^{-1} F_{\mathrm{prox},\gamma}(y)$, so time rescaling
    (\cref{lem:continuousSystem-isTrajectoryOn-comp-mul-of-vectorField-eq}) with factor
    $\alpha^{-1}$ carries trajectories of the proximal gradient dynamics to trajectories of the
    fixed-point flow, and with factor $\alpha$ back; the time sets correspond under
    $t \mapsto t/\alpha$. -/)]
theorem isTrajectoryOn_iff_fixedPointFlow {α : ℝ} {x : ℝ → X} {I : Set ℝ}
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hα : 0 < α) :
    s.IsTrajectoryOn (fun _ => ()) x I ↔
      (ContinuousSystem.fixedPointFlow
          fun y => y + α⁻¹ • proximalGradientField γ E R y).IsTrajectoryOn (fun _ => ())
        (fun t => x (t / α)) ((fun t => t / α) ⁻¹' I) := by
  -- the field of the fixed-point flow of `N` is `N(y) - y = α⁻¹ F_γ(y)`
  have hv : ∀ t, (ContinuousSystem.fixedPointFlow
      fun y => y + α⁻¹ • proximalGradientField γ E R y).vectorField (fun _ => ()) t =
        α⁻¹ • s.vectorField (fun _ => ()) (α⁻¹ * t) := fun t => by
    funext y
    simp [ContinuousSystem.fixedPointFlow, ContinuousSystem.timeInvariant, hF]
  constructor
  · -- rescale time by `α⁻¹`
    intro hx
    simpa only [div_eq_inv_mul] using hx.comp_mul_of_vectorField_eq (inv_pos.2 hα) hv
  · -- rescale time back by `α`
    intro hy
    have hv' : ∀ t, s.vectorField (fun _ => ()) t = α • (ContinuousSystem.fixedPointFlow
        fun y => y + α⁻¹ • proximalGradientField γ E R y).vectorField (fun _ => ()) (α * t) :=
      fun t => by
        rw [hv, smul_smul, mul_inv_cancel₀ hα.ne', one_smul, ← mul_assoc,
          inv_mul_cancel₀ hα.ne', one_mul]
    simpa only [mul_div_cancel_left₀ _ hα.ne', preimage_preimage, preimage_id'] using
      hy.comp_mul_of_vectorField_eq hα hv'

/-- **Without a minimizer every trajectory is unbounded**: for `γℓ ≤ 4`, if `E + R` has no
minimizer, every trajectory of the proximal gradient dynamics on `[t₀, ∞)` is unbounded.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 8.4.2. -/
@[blueprint "ctds:prop:proximal-gradient-basics:unbounded"
  (title := "Without a minimizer the trajectories are unbounded")
  (statement := /-- Under the hypotheses of \cref{ctds:prop:proximal-gradient-basics:iii}, if
    $\mathcal{E} + R$ has no minimizer, every trajectory $x$ of the proximal gradient dynamics on
    $[t_0, \infty)$ is unbounded.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~8.4.2. -/)
  (proof := /-- The field is continuous (\cref{ctds:prop:proximal-gradient-basics:i:lipschitz}),
    infinitesimally nonexpansive (\cref{ctds:prop:proximal-gradient-basics:iii}), and has no
    equilibria, as its equilibria are the minimizers
    (\cref{ctds:prop:proximal-gradient-basics:i}); solutions are forward complete
    (\cref{ctds:prop:proximal-gradient-basics:i:forward-complete}).  The Dichotomy Theorem
    (\cref{ctds:thm:dichotomy:C1}) with $C = X$ applies. -/)]
theorem not_isBounded_image {ℓ : NNReal} {x : ℝ → X} {t₀ : ℝ}
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ ≤ 4)
    (hS : ∀ y, ¬ IsMinOn (fun z => (E z : EReal) + R z) univ y)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici t₀)) :
    ¬ Bornology.IsBounded (x '' Ici t₀) := by
  exact ContinuousSystem.IsTrajectoryOn.not_isBounded_image_of_equilibria_eq_empty hF isOpen_univ
    (lipschitzWith_proximalGradientField hR hγ hL).continuous.continuousOn (subset_univ _)
    (oneSidedLipschitz_proximalGradientField_nonpos hR hγ hE hd hL hγℓ) isClosed_univ convex_univ
    (fun _ _ _ _ _ _ _ => mem_univ _) (isForwardComplete hF hR hγ hL 0)
    (eq_empty_of_forall_notMem fun z hz =>
      hS z ((setOf_proximalGradientField_eq_zero hR hγ hE hd).subset hz.2))
    hx (mem_univ _)

/-! ### Convergence -/

section Convergence

variable {ℓ : NNReal} {α : ℝ} {xstar : X} {x : ℝ → X}

/-- For `α > 0`, a trajectory `x` on `[0, ∞)` rescales to the trajectory `t ↦ x(t/α)` on
`[0, ∞)` of the fixed-point flow of `id + α⁻¹ F_γ`. -/
private lemma isTrajectoryOn_fixedPointFlow_Ici
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hα : 0 < α)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0)) :
    (ContinuousSystem.fixedPointFlow
        fun y => y + α⁻¹ • proximalGradientField γ E R y).IsTrajectoryOn (fun _ => ())
      (fun t => x (t / α)) (Ici 0) := by
  have h := (isTrajectoryOn_iff_fixedPointFlow hF hα).1 hx
  rwa [show (fun t => t / α) ⁻¹' Ici (0 : ℝ) = Ici 0 by ext t; simp [le_div_iff₀ hα]] at h

-- Port: `../predictiveCoding/Research/Foundations/ProximalGradient/Convergence.lean`,
-- `proximalGradientFlow_tendsto` (line 77); through CL Theorem 6.9 and the time rescaling.
/-- **Convergence to a minimizer**: for `γℓ < 4`, if `E + R` has a minimizer, every trajectory
of the proximal gradient dynamics on `[0, ∞)` converges to a minimizer.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.24 (i). -/
@[blueprint "ctds:prop:proximal-gradient-convergence:i"
  (title := "Proximal gradient dynamics converge to a minimizer")
  (statement := /-- Under the hypotheses of \cref{ctds:prop:proximal-gradient-basics:iii}, let
    $\gamma\ell < 4$ and let $S$, the set of minimizers of $\mathcal{E} + R$, be nonempty.  Every
    trajectory $x$ of the proximal gradient dynamics on $[0, \infty)$ converges to some
    $x^\infty \in S$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.24~(i). -/)
  (proof := /-- Let $\alpha_\gamma = 2/(4 - \gamma\ell)$.  The map
    $N_\gamma = \mathrm{id} + \alpha_\gamma^{-1} F_{\mathrm{prox},\gamma}$ is nonexpansive
    (\cref{ctds:prop:proximal-gradient-basics:iii:nonexpansive}) with fixed-point set $S$
    (\cref{ctds:prop:proximal-gradient-basics:iii:fixed-points}), and
    $y(t) = x(t/\alpha_\gamma)$ is a trajectory of its fixed-point flow on $[0, \infty)$
    (\cref{ctds:prop:proximal-gradient-basics:iii:rescaling}).  By
    \cref{ctds:thm:fixed-point-flow:ii}, $y(t) \to x^\infty \in S$, hence $x(t) = y(\alpha_\gamma
    t) \to x^\infty$. -/)]
theorem exists_isMinOn_tendsto
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 4)
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0)) :
    ∃ xinf ∈ {y | IsMinOn (fun z => (E z : EReal) + R z) univ y}, Tendsto x atTop (𝓝 xinf) := by
  have hα : 0 < 2 / (4 - γ * ℓ) := div_pos two_pos (by linarith)
  -- `N_γ` is nonexpansive with fixed-point set `S`, and `y(t) = x(t/α_γ)` is a trajectory of its
  -- fixed-point flow, which converges to a fixed point
  have hfix := fixedPoints_add_smul_proximalGradientField hR hγ
    (hE.subset (subset_univ _) hR.isConvex.convex_effectiveDomain) hd hα.ne'
  obtain ⟨xinf, hxinf, hlim⟩ :=
    (isTrajectoryOn_fixedPointFlow_Ici hF hα hx).exists_mem_fixedPoints_tendsto
      (lipschitzWith_one_add_smul_proximalGradientField hR hγ hE hd hL hγℓ rfl)
      (by rw [hfix]; exact ⟨xstar, hxstar⟩)
  rw [hfix] at hxinf
  refine ⟨xinf, hxinf, Tendsto.congr (fun t => ?_) (hlim.comp (tendsto_id.const_mul_atTop hα))⟩
  -- `x(t) = y(α_γ t)`
  simp [mul_div_cancel_left₀ _ hα.ne']

/-- For `γℓ < 4` and `α = 2/(4 - γℓ)`: `α > 0`, the map `N = id + α⁻¹ F_γ` is nonexpansive with
the minimizers as fixed points, and a trajectory `x` on `[0, ∞)` rescales to the trajectory
`t ↦ x(t/α)` of its fixed-point flow. -/
private lemma fixedPointFlow_rescaling
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 4)
    (hα : α = 2 / (4 - γ * ℓ))
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0)) :
    0 < α ∧ LipschitzWith 1 (fun y => y + α⁻¹ • proximalGradientField γ E R y) ∧
      fixedPoints (fun y => y + α⁻¹ • proximalGradientField γ E R y) =
        {y | IsMinOn (fun z => (E z : EReal) + R z) univ y} ∧
      (ContinuousSystem.fixedPointFlow
        fun y => y + α⁻¹ • proximalGradientField γ E R y).IsTrajectoryOn (fun _ => ())
          (fun t => x (t / α)) (Ici 0) := by
  have hα0 : 0 < α := hα ▸ div_pos two_pos (by linarith)
  exact ⟨hα0, lipschitzWith_one_add_smul_proximalGradientField hR hγ hE hd hL hγℓ hα,
    fixedPoints_add_smul_proximalGradientField hR hγ
      (hE.subset (subset_univ _) hR.isConvex.convex_effectiveDomain) hd hα0.ne',
    isTrajectoryOn_fixedPointFlow_Ici hF hα0 hx⟩

/-- An error bound `σ dist(y, S) ≤ ‖F_γ(y)‖` is the error bound of `N = id + α⁻¹ F_γ` with
constant `σ/α`. -/
private lemma mul_infDist_fixedPoints_le {σ : ℝ} {y : X}
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hα0 : 0 < α)
    (h : σ * infDist y {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} ≤
      ‖proximalGradientField γ E R y‖) :
    σ / α * infDist y (fixedPoints fun y => y + α⁻¹ • proximalGradientField γ E R y) ≤
      ‖(y + α⁻¹ • proximalGradientField γ E R y) - y‖ := by
  rw [fixedPoints_add_smul_proximalGradientField hR hγ
      (hE.subset (subset_univ _) hR.isConvex.convex_effectiveDomain) hd hα0.ne',
    add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hα0.le),
    div_mul_eq_mul_div, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left h (inv_nonneg.2 hα0.le)

/-- Undoing the time rescaling: for `α > 0`, if `τ ↦ g(τ/α)` is strictly decreasing on
`[0, ∞)`, so is `g`. -/
private lemma strictAntiOn_of_rescaling {g : ℝ → ℝ}
    (hα0 : 0 < α)
    (h : StrictAntiOn (fun τ => g (τ / α)) (Ici 0)) :
    StrictAntiOn g (Ici 0) := by
  intro a ha b hb hab
  simpa [mul_div_cancel_left₀ _ hα0.ne'] using h (mem_Ici.2 (mul_nonneg hα0.le ha))
    (mem_Ici.2 (mul_nonneg hα0.le hb)) (mul_lt_mul_of_pos_left hab hα0)

/-- The decay rate `(σ/α)²/2` in the rescaled time `αt` is the rate `σ²/(2α)` in the time `t`. -/
private lemma rescaled_rate {σ : ℝ} (hα0 : α ≠ 0) (t : ℝ) :
    -(σ / α) ^ 2 * (α * t) / 2 = -σ ^ 2 * t / (2 * α) := by
  field_simp

-- Port: `../predictiveCoding/Research/Foundations/ProximalGradient/Convergence.lean`,
-- `proximalGradientFlow_strictAntiOn_norm_sub` (line 90).
/-- **The distance to each minimizer decreases strictly** along a trajectory that does not start
at a minimizer, for `γℓ < 4`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.24 (i). -/
@[blueprint "ctds:prop:proximal-gradient-convergence:i:strict-anti"
  (title := "The distance to each minimizer decreases strictly")
  (statement := /-- Under the hypotheses of \cref{ctds:prop:proximal-gradient-convergence:i},
    let $p \in S$ and let $x$ be a trajectory on $[0, \infty)$ with $x(0) \notin S$.  Then
    $t \mapsto \|x(t) - p\|$ is strictly decreasing on $[0, \infty)$.  In particular this holds
    for the limit $p = x^\infty$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.24~(i). -/)
  (proof := /-- With $y(t) = x(t/\alpha_\gamma)$ the fixed-point flow of $N_\gamma$ as in
    \cref{ctds:prop:proximal-gradient-convergence:i}, $p$ is a fixed point and $y(0) = x(0)$ is
    not, so $t \mapsto \|y(t) - p\|$ is strictly decreasing
    (\cref{ctds:thm:fixed-point-flow:ii:strict-anti}); the rescaling $t \mapsto \alpha_\gamma t$
    is increasing. -/)]
theorem strictAntiOn_norm_sub {p : X}
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 4)
    (hp : IsMinOn (fun y => (E y : EReal) + R y) univ p)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hx₀ : ¬ IsMinOn (fun y => (E y : EReal) + R y) univ (x 0)) :
    StrictAntiOn (fun t => ‖x t - p‖) (Ici 0) := by
  obtain ⟨hα0, hN, hfix, hy⟩ := fixedPointFlow_rescaling hF hR hγ hE hd hL hγℓ rfl hx
  -- `x(t) = y(α_γ t)`
  exact strictAntiOn_of_rescaling hα0 (hy.strictAntiOn_norm_sub_of_mem_fixedPoints hN
    (by rw [hfix]; exact hp) (by rw [hfix]; simpa using hx₀))

-- Port: `../predictiveCoding/Research/Foundations/ProximalGradient/Convergence.lean`,
-- `proximalGradientFlow_speed_le` (line 106).
/-- **Speed decay**: for `γℓ < 4` and `α_γ = 2/(4 - γℓ)`, if `E + R` has a minimizer, every
trajectory on `[0, ∞)` satisfies `‖F_γ(x(t))‖ ≤ 2α_γ dist(x(0), S) / √(1 + 4α_γ t)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.24 (i),
equation (8.47). -/
@[blueprint "ctds:eq:proxgrad-residual-decay"
  (title := "Speed decay of the proximal gradient dynamics")
  (statement := /-- Under the hypotheses of \cref{ctds:prop:proximal-gradient-convergence:i},
    let $\alpha_\gamma = 2/(4 - \gamma\ell)$.  Every trajectory $x$ on $[0, \infty)$ satisfies
    \[ \bigl\|F_{\mathrm{prox},\gamma}\bigl(x(t)\bigr)\bigr\| \le
      \frac{2\alpha_\gamma \operatorname{dist}(x(0), S)}{\sqrt{1 + 4\alpha_\gamma t}},
      \qquad t \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.24~(i), equation~(8.47). -/)
  (proof := /-- With $y(\tau) = x(\tau/\alpha_\gamma)$ as in
    \cref{ctds:prop:proximal-gradient-convergence:i}, the residual decay of the fixed-point flow
    (\cref{ctds:thm:fixed-point-flow:ii:residual-decay}) at $\tau = \alpha_\gamma t$ gives
    $\|N_\gamma(x(t)) - x(t)\| \le 2 \operatorname{dist}(x(0), S)/\sqrt{1 + 4\alpha_\gamma t}$;
    multiply by $\alpha_\gamma$, as $F_{\mathrm{prox},\gamma} = \alpha_\gamma (N_\gamma -
    \mathrm{id})$. -/)]
theorem norm_proximalGradientField_le_div_sqrt {t : ℝ}
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 4)
    (hα : α = 2 / (4 - γ * ℓ))
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (ht : 0 ≤ t) :
    ‖proximalGradientField γ E R (x t)‖ ≤
      2 * α * infDist (x 0) {y | IsMinOn (fun z => (E z : EReal) + R z) univ y} /
        √(1 + 4 * α * t) := by
  obtain ⟨hα0, hN, hfix, hy⟩ := fixedPointFlow_rescaling hF hR hγ hE hd hL hγℓ hα hx
  -- the residual decay of the fixed-point flow at `α_γ t`
  have h := hy.norm_apply_sub_le_two_mul_infDist_div_sqrt hN (by rw [hfix]; exact ⟨xstar, hxstar⟩)
    (mul_nonneg hα0.le ht)
  simp only [mul_div_cancel_left₀ _ hα0.ne', add_sub_cancel_left, zero_div, hfix, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hα0.le)] at h
  -- `F_γ = α_γ (N_γ - id)`
  calc ‖proximalGradientField γ E R (x t)‖
      = α * (α⁻¹ * ‖proximalGradientField γ E R (x t)‖) := by field_simp
    _ ≤ α * (2 * infDist (x 0) {y | IsMinOn (fun z => (E z : EReal) + R z) univ y} /
          √(1 + 4 * (α * t))) := mul_le_mul_of_nonneg_left h hα0.le
    _ = _ := by
        rw [mul_assoc 4 α t]
        ring

/-- **The distance to the minimizers is a weak Lyapunov function** of the proximal gradient
dynamics, for `γℓ < 4`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.24 (ii). -/
@[blueprint "ctds:prop:proximal-gradient-convergence:ii"
  (title := "The distance to the minimizers is a weak Lyapunov function")
  (statement := /-- Under the hypotheses of \cref{ctds:prop:proximal-gradient-convergence:i},
    $V_S(x) = \operatorname{dist}(x, S)$ is a weak Lyapunov function for $S$ within $X$
    (\cref{ctds:sec:weakly-contracting:intro:weak-lyapunov}) for the proximal gradient dynamics.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.24~(ii). -/)
  (proof := /-- The field is continuous (\cref{ctds:prop:proximal-gradient-basics:i:lipschitz})
    with $\operatorname{osL}(F_{\mathrm{prox},\gamma}) \le 0$ on $X$
    (\cref{ctds:prop:proximal-gradient-basics:iii}), and its zero set is $S$
    (\cref{ctds:prop:proximal-gradient-basics:i}), which contains $x^\star$.  So the distance to
    the equilibrium set is a weak Lyapunov function for it
    (\cref{ctds:thm:monotonicity:iii:weak-lyapunov-distance}, with $C = X$). -/)]
theorem isWeakLyapunovFunctionOn_infDist
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 4)
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar) :
    s.IsWeakLyapunovFunctionOn
      (fun y => infDist y {z | IsMinOn (fun w => (E w : EReal) + R w) univ z})
      {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} univ := by
  -- `S` is the zero set of the field, continuous with `osL ≤ 0`
  have hS := setOf_proximalGradientField_eq_zero hR hγ hE hd
  have h := ContinuousSystem.isWeakLyapunovFunctionOn_infDist_of_oneSidedLipschitz_nonpos hF
    (lipschitzWith_proximalGradientField hR hγ hL).continuous.continuousOn
    (oneSidedLipschitz_proximalGradientField_nonpos hR hγ hE hd hL hγℓ.le) (mem_univ xstar)
    (hS.superset hxstar)
  rwa [sep_univ, hS] at h

/-- **The speed is a weak Lyapunov function** of the proximal gradient dynamics, for `γℓ < 4`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.24 (ii). -/
@[blueprint "ctds:prop:proximal-gradient-convergence:ii:speed"
  (title := "The speed is a weak Lyapunov function")
  (statement := /-- Under the hypotheses of \cref{ctds:prop:proximal-gradient-basics:iii}, let
    $\gamma\ell < 4$ and let $S$ be the set of minimizers of $\mathcal{E} + R$.  The speed
    $\|F_{\mathrm{prox},\gamma}(x)\|$ is a weak Lyapunov function for $S$ within $X$
    (\cref{ctds:sec:weakly-contracting:intro:weak-lyapunov}) for the proximal gradient dynamics.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.24~(ii). -/)
  (proof := /-- The speed is continuous, nonnegative, and vanishes exactly on $S$
    (\cref{ctds:prop:proximal-gradient-basics:i}).  The field is continuous
    (\cref{ctds:prop:proximal-gradient-basics:i:lipschitz}) with
    $\operatorname{osL}(F_{\mathrm{prox},\gamma}) \le 0$ on $X$
    (\cref{ctds:prop:proximal-gradient-basics:iii}), so the speed does not increase along
    trajectories (\cref{ctds:thm:monotonicity:ii}). -/)]
theorem isWeakLyapunovFunctionOn_norm_proximalGradientField
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 4) :
    s.IsWeakLyapunovFunctionOn (fun y => ‖proximalGradientField γ E R y‖)
      {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} univ := by
  refine ⟨(lipschitzWith_proximalGradientField hR hγ hL).continuous.norm.continuousOn,
    fun _ _ => norm_nonneg _, ?_, fun t₀ _ t₁ x hx hxC =>
      ContinuousSystem.IsTrajectoryOn.antitoneOn_norm_apply_of_oneSidedLipschitz_nonpos hF
        (lipschitzWith_proximalGradientField hR hγ hL).continuous.continuousOn
        (oneSidedLipschitz_proximalGradientField_nonpos hR hγ hE hd hL hγℓ.le) hx hxC⟩
  -- the speed vanishes exactly at the minimizers
  simpa only [sep_univ, norm_eq_zero] using setOf_proximalGradientField_eq_zero hR hγ hE hd

/-- **The distance to the minimizers tends to zero** along every trajectory, for `γℓ < 4`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.24 (ii). -/
@[blueprint "ctds:prop:proximal-gradient-convergence:ii:tendsto-distance"
  (title := "The distance to the minimizers tends to zero")
  (statement := /-- Under the hypotheses of \cref{ctds:prop:proximal-gradient-convergence:i},
    every trajectory $x$ on $[0, \infty)$ satisfies $\operatorname{dist}(x(t), S) \to 0$ as
    $t \to \infty$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.24~(ii). -/)
  (proof := /-- $0 \le \operatorname{dist}(x(t), S) \le \|x(t) - x^\infty\| \to 0$, with
    $x^\infty \in S$ the limit of \cref{ctds:prop:proximal-gradient-convergence:i}. -/)]
theorem tendsto_infDist
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 4)
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0)) :
    Tendsto (fun t => infDist (x t) {y | IsMinOn (fun z => (E z : EReal) + R z) univ y}) atTop
      (𝓝 0) := by
  obtain ⟨xinf, hxinf, hlim⟩ := exists_isMinOn_tendsto hF hR hγ hE hd hL hγℓ hxstar hx
  exact squeeze_zero (fun _ => infDist_nonneg) (fun _ => infDist_le_dist_of_mem hxinf)
    (tendsto_iff_dist_tendsto_zero.1 hlim)

/-- **The speed tends to zero** along every trajectory, for `γℓ < 4`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.24 (ii). -/
@[blueprint "ctds:prop:proximal-gradient-convergence:ii:tendsto-speed"
  (title := "The speed tends to zero")
  (statement := /-- Under the hypotheses of \cref{ctds:prop:proximal-gradient-convergence:i},
    every trajectory $x$ on $[0, \infty)$ satisfies
    $\|F_{\mathrm{prox},\gamma}(x(t))\| \to 0$ as $t \to \infty$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.24~(ii). -/)
  (proof := /-- Squeeze between $0$ and the speed decay bound
    (\cref{ctds:eq:proxgrad-residual-decay}), which tends to $0$. -/)]
theorem tendsto_norm_proximalGradientField
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 4)
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0)) :
    Tendsto (fun t => ‖proximalGradientField γ E R (x t)‖) atTop (𝓝 0) := by
  have hα : 0 < 2 / (4 - γ * ℓ) := div_pos two_pos (by linarith)
  have hlim : Tendsto (fun t : ℝ => 2 * (2 / (4 - γ * ℓ)) *
      infDist (x 0) {y | IsMinOn (fun z => (E z : EReal) + R z) univ y} /
        √(1 + 4 * (2 / (4 - γ * ℓ)) * t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop (mul_pos four_pos hα))))
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact norm_proximalGradientField_le_div_sqrt hF hR hγ hE hd hL hγℓ rfl hxstar hx ht

/-- **The distance to the minimizers decreases strictly** along a trajectory that does not start
at a minimizer, for `γℓ < 4`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.24 (ii). -/
@[blueprint "ctds:prop:proximal-gradient-convergence:ii:strict-anti"
  (title := "The distance to the minimizers decreases strictly")
  (statement := /-- Under the hypotheses of \cref{ctds:prop:proximal-gradient-convergence:i},
    let $x$ be a trajectory on $[0, \infty)$ with $x(0) \notin S$.  Then
    $t \mapsto \operatorname{dist}(x(t), S)$ is strictly decreasing on $[0, \infty)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.24~(ii). -/)
  (proof := /-- Rescale time as in \cref{ctds:prop:proximal-gradient-convergence:i}; the
    distance to the fixed points decreases strictly along the fixed-point flow of $N_\gamma$
    from a non-fixed point (\cref{ctds:thm:fixed-point-flow:iii:strict-anti}). -/)]
theorem strictAntiOn_infDist
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 4)
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hx₀ : ¬ IsMinOn (fun y => (E y : EReal) + R y) univ (x 0)) :
    StrictAntiOn (fun t => infDist (x t) {y | IsMinOn (fun z => (E z : EReal) + R z) univ y})
      (Ici 0) := by
  obtain ⟨hα0, hN, hfix, hy⟩ := fixedPointFlow_rescaling hF hR hγ hE hd hL hγℓ rfl hx
  have h := hy.strictAntiOn_infDist_fixedPoints hN (by rw [hfix]; exact ⟨xstar, hxstar⟩)
    (by rw [hfix]; simpa using hx₀)
  rw [hfix] at h
  -- `x(t) = y(α_γ t)`
  exact strictAntiOn_of_rescaling hα0 h

/-- For `γℓ < 4`, a trajectory on `[0, ∞)` with `dist(x(0), S) ≤ r` rescales to a curve
`t ↦ x(t/α)` that stays in `{dist(·, S) ≤ r}`: the distance to `S` does not increase. -/
private lemma mapsTo_infDist_le {r : ℝ}
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 4)
    (hα0 : 0 < α)
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hx₀ : infDist (x 0) {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} ≤ r) :
    MapsTo (fun τ => x (τ / α)) (Ici 0)
      {y | infDist y {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} ≤ r} := fun τ hτ => by
  have hτ' : 0 ≤ τ / α := div_nonneg hτ hα0.le
  exact ((isWeakLyapunovFunctionOn_infDist hF hR hγ hE hd hL hγℓ hxstar).antitoneOn 0 le_rfl
    (τ / α) x (hx.mono Icc_subset_Ici_self) (mapsTo_univ _ _) ⟨le_rfl, hτ'⟩ ⟨hτ', le_rfl⟩
    hτ').trans hx₀

-- Port: `../predictiveCoding/Research/Foundations/ProximalGradient/Convergence.lean`,
-- `proximalGradientFlow_infDist_le_exp_of_hasErrorBoundOn` (line 125).
/-- **Exponential decay of the distance under an error bound**: for `γℓ < 4` and
`α_γ = 2/(4 - γℓ)`, if `σ dist(y, S) ≤ ‖F_γ(y)‖` whenever `dist(y, S) ≤ r`, then every
trajectory on `[0, ∞)` with `dist(x(0), S) ≤ r` satisfies
`dist(x(t), S) ≤ e^{-σ²t/(2α_γ)} dist(x(0), S)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.24 (iii),
equation (8.49). -/
@[blueprint "ctds:prop:proximal-gradient-convergence:iii"
  (title := "Error bounds give exponential decay of the distance to the minimizers")
  (statement := /-- Under the hypotheses of \cref{ctds:prop:proximal-gradient-convergence:i},
    let $\alpha_\gamma = 2/(4 - \gamma\ell)$, $\sigma \ge 0$, $r \in \mathbb{R}$, and assume the
    error bound
    \[ \sigma \operatorname{dist}(y, S) \le \|F_{\mathrm{prox},\gamma}(y)\| \quad
      \text{whenever } \operatorname{dist}(y, S) \le r. \]
    Every trajectory $x$ on $[0, \infty)$ with $\operatorname{dist}(x(0), S) \le r$ satisfies
    \[ \operatorname{dist}(x(t), S) \le e^{-\sigma^2 t/(2\alpha_\gamma)}
      \operatorname{dist}(x(0), S), \qquad t \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.24~(iii), equation~(8.49). -/)
  (proof := /-- The distance to $S$ is nonincreasing along the trajectory
    (\cref{ctds:prop:proximal-gradient-convergence:ii}), so $x(t) \in K =
    \{\operatorname{dist}(\cdot, S) \le r\}$ for all $t \ge 0$.  Rescale time as in
    \cref{ctds:prop:proximal-gradient-convergence:i}: since $\|N_\gamma(y) - y\| =
    \alpha_\gamma^{-1} \|F_{\mathrm{prox},\gamma}(y)\|$, the error bound is the linear error
    bound of $N_\gamma$ on $K$ with constant $\sigma/\alpha_\gamma$, and
    \cref{ctds:thm:fixed-point-flow:iv} gives decay at the rate
    $(\sigma/\alpha_\gamma)^2/2$ in the rescaled time $\alpha_\gamma t$, that is,
    $\sigma^2/(2\alpha_\gamma)$ in the original time. -/)]
theorem infDist_le_exp {σ r t : ℝ}
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 4)
    (hα : α = 2 / (4 - γ * ℓ))
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar)
    (hσ : 0 ≤ σ)
    (hbound : ∀ y, infDist y {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} ≤ r →
      σ * infDist y {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} ≤
        ‖proximalGradientField γ E R y‖)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hx₀ : infDist (x 0) {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} ≤ r)
    (ht : 0 ≤ t) :
    infDist (x t) {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} ≤
      Real.exp (-σ ^ 2 * t / (2 * α)) *
        infDist (x 0) {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} := by
  obtain ⟨hα0, hN, hfix, hy⟩ := fixedPointFlow_rescaling hF hR hγ hE hd hL hγℓ hα hx
  have hα0' := hα0.ne'
  -- the error bound of `N_γ` with constant `σ/α_γ`, along `y(τ) = x(τ/α_γ)`, at `τ = α_γ t`
  have h := hy.infDist_fixedPoints_le_exp hN (div_nonneg hσ hα0.le)
    (fun y hy => mul_infDist_fixedPoints_le hR hγ hE hd hα0 (hbound y hy))
    (mapsTo_infDist_le hF hR hγ hE hd hL hγℓ hα0 hxstar hx hx₀) (mul_nonneg hα0.le ht)
  rw [hfix, rescaled_rate hα0'] at h
  simpa [mul_div_cancel_left₀ _ hα0'] using h

-- Port: `../predictiveCoding/Research/Foundations/ProximalGradient/Convergence.lean`,
-- `proximalGradientFlow_norm_sub_le_exp_of_hasErrorBoundOn` (line 146).
/-- **Exponential convergence to the limit under an error bound**: under the hypotheses of
`infDist_le_exp`, if `x(t) → x∞`, then `‖x(t) - x∞‖ ≤ 2 e^{-σ²t/(2α_γ)} dist(x(0), S)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.24 (iii),
equation (8.49). -/
@[blueprint "ctds:prop:proximal-gradient-convergence:iii:limit"
  (title := "Error bounds give exponential convergence to the limit")
  (statement := /-- Under the hypotheses of \cref{ctds:prop:proximal-gradient-convergence:iii},
    if $x(t) \to x^\infty$, then
    \[ \|x(t) - x^\infty\| \le 2 e^{-\sigma^2 t/(2\alpha_\gamma)} \operatorname{dist}(x(0), S),
      \qquad t \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.24~(iii), equation~(8.49). -/)
  (proof := /-- Rescale time as in \cref{ctds:prop:proximal-gradient-convergence:iii} and apply
    \cref{ctds:thm:fixed-point-flow:iv:limit} at time $\alpha_\gamma t$; the rescaled trajectory
    has the same limit. -/)]
theorem norm_sub_le_two_mul_exp {σ r t : ℝ} {xinf : X}
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 4)
    (hα : α = 2 / (4 - γ * ℓ))
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar)
    (hσ : 0 ≤ σ)
    (hbound : ∀ y, infDist y {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} ≤ r →
      σ * infDist y {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} ≤
        ‖proximalGradientField γ E R y‖)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hx₀ : infDist (x 0) {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} ≤ r)
    (hlim : Tendsto x atTop (𝓝 xinf))
    (ht : 0 ≤ t) :
    ‖x t - xinf‖ ≤ 2 * Real.exp (-σ ^ 2 * t / (2 * α)) *
      infDist (x 0) {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} := by
  obtain ⟨hα0, hN, hfix, hy⟩ := fixedPointFlow_rescaling hF hR hγ hE hd hL hγℓ hα hx
  have hα0' := hα0.ne'
  have h := hy.norm_sub_le_two_mul_exp hN (by rw [hfix]; exact ⟨xstar, hxstar⟩)
    (div_nonneg hσ hα0.le) (fun y hy => mul_infDist_fixedPoints_le hR hγ hE hd hα0 (hbound y hy))
    (mapsTo_infDist_le hF hR hγ hE hd hL hγℓ hα0 hxstar hx hx₀)
    (hlim.comp (tendsto_id.atTop_div_const hα0)) (mul_nonneg hα0.le ht)
  rw [hfix, rescaled_rate hα0'] at h
  simpa [mul_div_cancel_left₀ _ hα0'] using h

-- Port: `../predictiveCoding/Research/Foundations/ProximalGradient/Convergence.lean`,
-- `proximalGradientFlow_speed_le_exp_of_hasErrorBoundOn` (line 170).
/-- **Exponential decay of the speed under an error bound**: under the hypotheses of
`infDist_le_exp`, `‖F_γ(x(t))‖ ≤ 2α_γ e^{-σ²t/(2α_γ)} dist(x(0), S)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.24 (iii),
equation (8.49). -/
@[blueprint "ctds:prop:proximal-gradient-convergence:iii:speed"
  (title := "Error bounds give exponential decay of the speed")
  (statement := /-- Under the hypotheses of \cref{ctds:prop:proximal-gradient-convergence:iii},
    \[ \bigl\|F_{\mathrm{prox},\gamma}\bigl(x(t)\bigr)\bigr\| \le 2\alpha_\gamma
      e^{-\sigma^2 t/(2\alpha_\gamma)} \operatorname{dist}(x(0), S), \qquad t \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.24~(iii), equation~(8.49). -/)
  (proof := /-- The speed is at most $2\alpha_\gamma \operatorname{dist}(\cdot, S)$
    (\cref{ctds:prop:proximal-gradient-convergence:ii:speed-le}); apply
    \cref{ctds:prop:proximal-gradient-convergence:iii}. -/)]
theorem norm_proximalGradientField_le_two_mul_exp {σ r t : ℝ}
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 4)
    (hα : α = 2 / (4 - γ * ℓ))
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar)
    (hσ : 0 ≤ σ)
    (hbound : ∀ y, infDist y {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} ≤ r →
      σ * infDist y {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} ≤
        ‖proximalGradientField γ E R y‖)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hx₀ : infDist (x 0) {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} ≤ r)
    (ht : 0 ≤ t) :
    ‖proximalGradientField γ E R (x t)‖ ≤ 2 * α * Real.exp (-σ ^ 2 * t / (2 * α)) *
      infDist (x 0) {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} := by
  have hα0 : 0 < α := hα ▸ div_pos two_pos (by linarith)
  calc ‖proximalGradientField γ E R (x t)‖
      ≤ 2 * α * infDist (x t) {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} :=
        norm_proximalGradientField_le_two_mul_infDist hR hγ hE hd hL hγℓ hα hxstar (x t)
    _ ≤ 2 * α * (Real.exp (-σ ^ 2 * t / (2 * α)) *
          infDist (x 0) {z | IsMinOn (fun w => (E w : EReal) + R w) univ z}) :=
        mul_le_mul_of_nonneg_left
          (infDist_le_exp hF hR hγ hE hd hL hγℓ hα hxstar hσ hbound hx hx₀ ht)
          (mul_nonneg zero_le_two hα0.le)
    _ = _ := by ring

/-- **An error bound near the limit gives eventual exponential decay**: under the hypotheses of
`exists_isMinOn_tendsto` except the minimizer, if `x(t) → x∞` and the error bound
`σ dist(y, S) ≤ ‖F_γ(y)‖` holds on a ball `B̄(x∞, r)`, `r > 0`, then from some time `T` on the
distance to `S` decays at the rate `σ²/(2α_γ)`, with time restarted at `T`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.24 (iii). -/
@[blueprint "ctds:prop:proximal-gradient-convergence:iii:eventually"
  (title := "Error bounds near the limit give eventual exponential decay")
  (statement := /-- Under the hypotheses of \cref{ctds:prop:proximal-gradient-convergence:i}
    except the minimizer $x^\star$, let $\alpha_\gamma = 2/(4 - \gamma\ell)$, $\sigma \ge 0$ and
    $r > 0$, and let $x$ be a trajectory on $[0, \infty)$ with $x(t) \to x^\infty$.  If
    $\sigma \operatorname{dist}(y, S) \le \|F_{\mathrm{prox},\gamma}(y)\|$ for every
    $y \in \overline{B}(x^\infty, r)$, then there is $T \ge 0$ with
    \[ \operatorname{dist}(x(t), S) \le e^{-\sigma^2 (t - T)/(2\alpha_\gamma)}
      \operatorname{dist}(x(T), S), \qquad t \ge T. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.24~(iii). -/)
  (proof := /-- As $x(t) \to x^\infty$, there is $T \ge 0$ with
    $x(t) \in \overline{B}(x^\infty, r)$ for every $t \ge T$.  The trajectory shifted by $T$ is
    a trajectory on $[0, \infty)$ with values in $K = \overline{B}(x^\infty, r)$, and the
    argument of \cref{ctds:prop:proximal-gradient-convergence:iii} with this $K$, which uses the
    error bound only at the points of the trajectory (\cref{ctds:thm:fixed-point-flow:iv}),
    gives the estimate. -/)]
theorem exists_infDist_le_exp {σ r : ℝ} {xinf : X}
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 4)
    (hα : α = 2 / (4 - γ * ℓ))
    (hσ : 0 ≤ σ)
    (hr : 0 < r)
    (hbound : ∀ y ∈ closedBall xinf r,
      σ * infDist y {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} ≤
        ‖proximalGradientField γ E R y‖)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hlim : Tendsto x atTop (𝓝 xinf)) :
    ∃ T ≥ 0, ∀ t ≥ T, infDist (x t) {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} ≤
      Real.exp (-σ ^ 2 * (t - T) / (2 * α)) *
        infDist (x T) {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} := by
  -- from some time on the trajectory stays in `B̄(x∞, r)`
  obtain ⟨T₀, hT₀⟩ := (hlim.eventually (closedBall_mem_nhds xinf hr)).exists_forall_of_atTop
  refine ⟨max T₀ 0, le_max_right _ _, fun t ht => ?_⟩
  -- the trajectory shifted by `T`, rescaled to the fixed-point flow of `N_γ`
  obtain ⟨hα0, hN, hfix, hy⟩ := fixedPointFlow_rescaling hF hR hγ hE hd hL hγℓ hα
    (hx.comp_add_of_mapsTo (ContinuousSystem.F_eq_of_timeInvariant hF) (max T₀ 0) fun τ hτ =>
      mem_Ici.2 (by linarith [mem_Ici.1 hτ, le_max_right T₀ 0]))
  have hα0' := hα0.ne'
  have h := hy.infDist_fixedPoints_le_exp hN (div_nonneg hσ hα0.le)
    (fun y hy => mul_infDist_fixedPoints_le hR hγ hE hd hα0 (hbound y hy))
    (fun τ hτ => hT₀ _ (by linarith [div_nonneg (mem_Ici.1 hτ) hα0.le, le_max_left T₀ 0]))
    (mul_nonneg hα0.le (sub_nonneg.2 ht))
  rw [hfix, rescaled_rate hα0'] at h
  simpa [mul_div_cancel_left₀ _ hα0'] using h

end Convergence

/-! ### The convergence hierarchy -/

section Hierarchy

variable {ℓ : NNReal} {xstar : X} {x : ℝ → X}

/-- For `γℓ ≤ 4`, the distance `‖x(t) - x⋆‖` to a minimizer does not increase along a trajectory
on `[0, ∞)`. -/
private lemma antitoneOn_norm_sub
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hconv : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ ≤ 4)
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0)) :
    AntitoneOn (fun t => ‖x t - xstar‖) (Ici 0) := fun _ ha _ _ hab =>
  ContinuousSystem.IsTrajectoryOn.antitoneOn_norm_sub_of_oneSidedLipschitz_nonpos hF
    (oneSidedLipschitz_proximalGradientField_nonpos hR hγ hconv hd hL hγℓ) (mem_univ xstar)
    ((setOf_proximalGradientField_eq_zero hR hγ hconv hd).superset hxstar)
    (hx.mono (Icc_subset_Ici_iff hab |>.2 ha)) (mapsTo_univ _ _) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- Along a trajectory on `[0, ∞)`, for `γℓ ≤ 4`, `D⁺‖x(t) - x⋆‖ ≤ b` when `b ≥ 0` at
`x(t) = x⋆` and `⟪x(t) - x⋆, F_γ(x(t))⟫ ≤ b ‖x(t) - x⋆‖` elsewhere: the distance is
nonincreasing, and away from `x⋆` the trajectory is a classical solution. -/
private lemma diniDerivRight_norm_sub_le {b t : ℝ}
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hconv : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ ≤ 4)
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (ht : t ∈ Ici (0 : ℝ))
    (hb₀ : x t = xstar → 0 ≤ b)
    (hb : x t ≠ xstar → ⟪x t - xstar, proximalGradientField γ E R (x t)⟫ ≤ b * ‖x t - xstar‖) :
    D⁺ (fun τ => ‖x τ - xstar‖) t ≤ (b : EReal) := by
  rcases eq_or_ne (x t) xstar with h | h
  · -- at the minimizer the distance stays `0`
    calc D⁺ (fun τ => ‖x τ - xstar‖) t ≤ D⁺ (fun _ => (0 : ℝ)) t :=
          diniDerivRight_mono (by simp [h]) (eventually_nhdsWithin_of_forall fun τ hτ => by
            simpa [h] using antitoneOn_norm_sub hF hR hγ hconv hd hL hγℓ hxstar hx ht
              (mem_Ici.2 (ht.trans (le_of_lt hτ))) (le_of_lt hτ))
      _ = 0 := diniDerivRight_const 0 t
      _ ≤ b := EReal.coe_nonneg.2 (hb₀ h)
  · -- the trajectory is a classical solution: `x - x⋆` has right derivative `F_γ(x(t))`
    have hxd : HasDerivWithinAt (fun τ => x τ - xstar) (proximalGradientField γ E R (x t))
        (Ioi t) t :=
      ((hasDerivWithinAt_of_isTrajectoryOn hF
        (lipschitzWith_proximalGradientField hR hγ hL).continuous ordConnected_Ici hx t ht).mono
          fun τ hτ => mem_Ici.2 (ht.trans (le_of_lt hτ))).sub_const xstar
    refine RegularPairing.diniDerivRight_norm_le_of_pairing_le hxd
      (norm_pos_iff.2 (sub_ne_zero.2 h)) ?_
    rw [RegularPairing.normPairing_eq_inner, real_inner_comm]
    exact hb h

/-- If `⟪y - x⋆, F_γ(y)⟫ ≤ -c ‖y - x⋆‖²` on `B̄(x⋆, δ)`, for `γℓ ≤ 4`, every trajectory on
`[0, ∞)` starting in the ball satisfies `‖y(t) - x⋆‖ ≤ e^{-ct} ‖y(0) - x⋆‖`: it stays in the
ball, where `D⁺‖y(t) - x⋆‖ ≤ -c ‖y(t) - x⋆‖`. -/
private lemma norm_sub_le_exp_of_inner_le {c δ : ℝ} {y : ℝ → X}
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hconv : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ ≤ 4)
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar)
    (hball : ∀ z ∈ closedBall xstar δ,
      ⟪z - xstar, proximalGradientField γ E R z⟫ ≤ -c * ‖z - xstar‖ ^ 2)
    (hy : s.IsTrajectoryOn (fun _ => ()) y (Ici 0))
    (hy₀ : ‖y 0 - xstar‖ ≤ δ) :
    ∀ t ∈ Ici (0 : ℝ), ‖y t - xstar‖ ≤ Real.exp (-c * t) * ‖y 0 - xstar‖ := by
  -- `D⁺‖y(t) - x⋆‖ ≤ -c ‖y(t) - x⋆‖`, as `y(t)` stays in the ball
  have hD : ∀ t ∈ Ici (0 : ℝ),
      D⁺ (fun τ => ‖y τ - xstar‖) t ≤ ((-c * ‖y t - xstar‖ + 0 : ℝ) : EReal) := fun t ht => by
    rw [add_zero]
    refine diniDerivRight_norm_sub_le hF hR hγ hconv hd hL hγℓ hxstar hy ht
      (fun h => by simp [h]) fun _ => ?_
    have := hball (y t) (by
      rw [mem_closedBall, dist_eq_norm]
      exact (antitoneOn_norm_sub hF hR hγ hconv hd hL hγℓ hxstar hy self_mem_Ici ht ht).trans
        hy₀)
    nlinarith
  -- the Grönwall–Bellman comparison with `a = -c`, `b = 0`
  intro t ht
  simpa [mul_comm] using gronwall_bellman_comparison_Ici (a := fun _ => -c) (b := fun _ => 0)
    continuousOn_const continuousOn_const ((hy.continuousOn ordConnected_Ici).sub
      continuousOn_const).norm hD t ht

/-- Under local curvature `ν` on `B̄(x⋆, δ)`, with `prox_{γR}` `k`-Lipschitz, the field satisfies
`⟪y - x⋆, F_γ(y)⟫ ≤ -max {1 - k L_γ(ν, ℓ), θ_γ ν} ‖y - x⋆‖²` on the ball. -/
private lemma inner_sub_proximalGradientField_le_of_curvature {ν δ : ℝ} {k : NNReal} {y : X}
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ContDiff ℝ 2 E)
    (hconv : ConvexOn ℝ univ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 4)
    (hcurv : ∀ y ∈ closedBall xstar δ, ∀ u : X, ν * ‖u‖ ^ 2 ≤ ⟪fderiv ℝ (∇ E) y u, u⟫)
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar)
    (hk : LipschitzWith k (prox γ R))
    (hy : y ∈ closedBall xstar δ) :
    ⟪y - xstar, proximalGradientField γ E R y⟫ ≤
      -max (1 - k * max |1 - γ * ν| |1 - γ * ℓ|) (γ * (1 - γ * ℓ / 4) * ν) *
        ‖y - xstar‖ ^ 2 := by
  have hd : Differentiable ℝ E := hE.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (∇ E) :=
    (hE.gradient (m := 1) (by norm_num)).differentiable (by norm_num)
  -- the averaged Hessian `H` on the segment `[y, x⋆] ⊆ B̄(x⋆, δ)`: `ν I ≤ H ≤ ℓ I`
  obtain ⟨H, hH, hΔ, hform⟩ :=
    hE.contDiffOn.exists_averaged_hessian isOpen_univ (subset_univ (segment ℝ y xstar))
  have hseg : segment ℝ y xstar ⊆ closedBall xstar δ :=
    (convex_closedBall xstar δ).segment_subset hy (mem_closedBall_self (dist_nonneg.trans hy))
  have hν : ∀ w, ν * ‖w‖ ^ 2 ≤ ⟪H w, w⟫ := fun w => by
    obtain ⟨z, hz, hzw⟩ := hform w
    rw [hzw]
    exact hcurv z (hseg hz) w
  have hℓ : ∀ w, ⟪H w, w⟫ ≤ ℓ * ‖w‖ ^ 2 := fun w => by
    obtain ⟨z, hz, hzw⟩ := hform w
    rw [hzw]
    exact (hconv.lipschitzWith_gradient_iff_inner_fderiv_gradient_le hd hd2).1 hL z w
  set L := max |1 - γ * ν| |1 - γ * ℓ|
  -- `F_γ(x⋆) = 0`: `x⋆` is the proximal point of `x⋆ - γ∇E(x⋆)`
  have hFx : proximalGradientField γ E R xstar = 0 :=
    (setOf_proximalGradientField_eq_zero hR hγ hconv hd).superset hxstar
  -- the Lipschitz term: `‖(y - x⋆) + F_γ(y)‖ ≤ k ‖(1 - γH)(y - x⋆)‖ ≤ k L ‖y - x⋆‖`
  have hstep : ‖(y - xstar) + proximalGradientField γ E R y‖ ≤ k * (L * ‖y - xstar‖) := by
    calc ‖(y - xstar) + proximalGradientField γ E R y‖
        = ‖prox γ R (y - γ • ∇ E y) - prox γ R (xstar - γ • ∇ E xstar)‖ := by
          rw [prox_sub_smul_gradient_eq_add_proximalGradientField,
            prox_sub_smul_gradient_eq_add_proximalGradientField, hFx, add_zero,
            sub_add_eq_add_sub]
      _ ≤ k * ‖(y - γ • ∇ E y) - (xstar - γ • ∇ E xstar)‖ :=
          hk.norm_sub_le (y - γ • ∇ E y) (xstar - γ • ∇ E xstar)
      _ = k * ‖(1 - γ • H) (y - xstar)‖ := by
          rw [sub_apply, one_apply_eq_self,
            smul_apply, ← hΔ, smul_sub]
          congr 2
          abel
      _ ≤ k * (L * ‖y - xstar‖) := by
          gcongr
          exact ((1 - γ • H).le_opNorm (y - xstar)).trans (by
            gcongr
            exact IsSelfAdjoint.norm_one_sub_smul_le_max hH hν hℓ γ)
  have h1 : ⟪y - xstar, proximalGradientField γ E R y⟫ ≤ -(1 - k * L) * ‖y - xstar‖ ^ 2 := by
    have hcs := real_inner_le_norm (y - xstar) ((y - xstar) + proximalGradientField γ E R y)
    rw [inner_add_right, real_inner_self_eq_norm_sq] at hcs
    nlinarith [mul_le_mul_of_nonneg_left hstep (norm_nonneg (y - xstar))]
  -- the firm term: the gradient estimate and `⟪y - xstar, H (y - xstar)⟫ ≥ ν ‖y - xstar‖²`
  have h2 : ⟪y - xstar, proximalGradientField γ E R y⟫ ≤
      -(γ * (1 - γ * ℓ / 4) * ν) * ‖y - xstar‖ ^ 2 := by
    have hgrad := inner_sub_proximalGradientField_sub_le_neg_mul_inner_gradient hR hγ hconv hd hL
      y xstar
    rw [hFx, sub_zero, hΔ, real_inner_comm (H (y - xstar))] at hgrad
    have hθ : 0 ≤ γ * (1 - γ * ℓ / 4) := mul_nonneg hγ.le (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left (hν (y - xstar)) hθ]
  rcases le_total (1 - k * L) (γ * (1 - γ * ℓ / 4) * ν) with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

/-- Under local curvature `ν` on `B̄(x⋆, δ)`, with `prox_{γR}` `k`-Lipschitz, every trajectory on
`[0, ∞)` starting in the ball satisfies `‖y(t) - x⋆‖ ≤ e^{-ct} ‖y(0) - x⋆‖`, with
`c = max {1 - k L_γ(ν, ℓ), θ_γ ν}`. -/
private lemma norm_sub_le_exp_of_curvature {ν δ c : ℝ} {k : NNReal} {y : ℝ → X}
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ContDiff ℝ 2 E)
    (hconv : ConvexOn ℝ univ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 4)
    (hcurv : ∀ y ∈ closedBall xstar δ, ∀ u : X, ν * ‖u‖ ^ 2 ≤ ⟪fderiv ℝ (∇ E) y u, u⟫)
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar)
    (hk : LipschitzWith k (prox γ R))
    (hc : c = max (1 - k * max |1 - γ * ν| |1 - γ * ℓ|) (γ * (1 - γ * ℓ / 4) * ν))
    (hy : s.IsTrajectoryOn (fun _ => ()) y (Ici 0))
    (hy₀ : ‖y 0 - xstar‖ ≤ δ) :
    ∀ t ∈ Ici (0 : ℝ), ‖y t - xstar‖ ≤ Real.exp (-c * t) * ‖y 0 - xstar‖ :=
  norm_sub_le_exp_of_inner_le hF hR hγ hconv (hE.differentiable (by norm_num)) hL hγℓ.le hxstar
    (fun _ hz => by
      rw [hc]
      exact inner_sub_proximalGradientField_le_of_curvature hR hγ hE hconv hL hγℓ hcurv hxstar
        hk hz) hy hy₀

-- Port: `../predictiveCoding/Research/Foundations/ProximalGradient/Hierarchy.lean`,
-- `proximalGradientFlow_norm_sub_le_linExp` (line 335) and its private helper
-- `inner_proximalGradientField_le_of_hessian` (line 231); restated through CL Theorem 6.7 (iii).
/-- **The saturated error inequality under local curvature**: for `γℓ < 4`, if `E` is twice
continuously differentiable with `ν‖u‖² ≤ ⟪∇²E(y) u, u⟫` on `B̄(x⋆, δ)` around a minimizer `x⋆` of
`E + R`, then every trajectory on `[0, ∞)` satisfies
`D⁺‖x(t) - x⋆‖ ≤ -c_γ(ν, ℓ) sat_δ(‖x(t) - x⋆‖)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.27 (i),
equation (8.54). -/
@[blueprint "ctds:eq:proxgrad-saturated-error"
  (title := "Saturated error inequality of the proximal gradient dynamics")
  (statement := /-- Under the hypotheses of \cref{ctds:prop:proximal-gradient-basics:iii}, let
    $\gamma\ell < 4$, $\mathcal{E}$ twice continuously differentiable, $x^\star$ a minimizer of
    $\mathcal{E} + R$, and $\nu \in \mathbb{R}$, $\delta > 0$ with
    $\nu \|u\|^2 \le \langle D\nabla\mathcal{E}(y) u, u \rangle$ for every
    $y \in \overline{B}(x^\star, \delta)$ and $u \in X$.  With
    $c_\gamma(\nu, \ell) = \max\{1 - \max\{|1 - \gamma\nu|, |1 - \gamma\ell|\},
    \gamma(1 - \gamma\ell/4)\nu\}$, every trajectory $x$ on $[0, \infty)$ satisfies
    \[ D^{+} \|x(t) - x^\star\| \le -c_\gamma(\nu, \ell) \operatorname{sat}_\delta
      \bigl(\|x(t) - x^\star\|\bigr), \qquad t \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.27~(i), equation~(8.54). -/)
  (proof := /-- For $y \in \overline{B}(x^\star, \delta)$, the averaged Hessian
    (\cref{lem:exists-averaged-hessian}) on the segment $[y, x^\star]$ is self-adjoint with
    $\nu I \preceq \bar H \preceq \ell I$, the upper bound from the Lipschitz gradient
    (\cref{ctds:lemma:smoothness:hessian}), so
    $\|I - \gamma \bar H\| \le L_\gamma(\nu, \ell)$
    (\cref{lem:isSelfAdjoint-norm-one-sub-smul-le-max}) and, by nonexpansivity of the proximal
    operator and $F_{\mathrm{prox},\gamma}(x^\star) = 0$,
    $\|(y - x^\star) + F_{\mathrm{prox},\gamma}(y)\| \le L_\gamma(\nu, \ell) \|y - x^\star\|$.
    Taking the inner product with $y - x^\star$ gives
    $\langle y - x^\star, F_{\mathrm{prox},\gamma}(y) \rangle \le -(1 - L_\gamma(\nu, \ell))
    \|y - x^\star\|^2$; the gradient estimate (\cref{ctds:eq:proxgrad-firm-gradient}) and
    $\langle y - x^\star, \nabla \mathcal{E}(y) - \nabla \mathcal{E}(x^\star) \rangle \ge \nu
    \|y - x^\star\|^2$ give the bound $-\theta_\gamma \nu \|y - x^\star\|^2$.  So the error
    satisfies $D^{+} \|x(t) - x^\star\| \le -c_\gamma(\nu, \ell) \|x(t) - x^\star\|$ while
    $x(t)$ is in the ball; the ball is forward invariant, as $\|x(t) - x^\star\|$ is
    nonincreasing (\cref{ctds:prop:proximal-gradient-basics:iii},
    \cref{ctds:thm:monotonicity:i}), and the Gr\"onwall--Bellman comparison
    (\cref{ctds:ex:comparison-lemma:i:half-line}) gives
    $\|y(t) - x^\star\| \le e^{-c_\gamma t} \|y(0) - x^\star\|$ for trajectories starting in the
    ball.  The field is continuous and infinitesimally nonexpansive on $X$, and solutions are
    forward complete (\cref{ctds:prop:proximal-gradient-basics:i:forward-complete}), so
    \cref{ctds:eq:continuous-saturated-error} with $C = X$ gives the inequality. -/)]
theorem diniDerivRight_norm_sub_le_of_curvature {ν δ c : ℝ}
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ContDiff ℝ 2 E)
    (hconv : ConvexOn ℝ univ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 4)
    (hδ : 0 < δ)
    (hcurv : ∀ y ∈ closedBall xstar δ, ∀ u : X, ν * ‖u‖ ^ 2 ≤ ⟪fderiv ℝ (∇ E) y u, u⟫)
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar)
    (hc : c = max (1 - max |1 - γ * ν| |1 - γ * ℓ|) (γ * (1 - γ * ℓ / 4) * ν))
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0)) :
    ∀ t ∈ Ici (0 : ℝ),
      D⁺ (fun τ => ‖x τ - xstar‖) t ≤ ((-c * symmetricSaturation δ ‖x t - xstar‖ : ℝ) : EReal) := by
  have hd : Differentiable ℝ E := hE.differentiable (by norm_num)
  exact ContinuousSystem.IsTrajectoryOn.diniDerivRight_norm_sub_le_of_norm_sub_le_exp_mul hF
    (oneSidedLipschitz_proximalGradientField_nonpos hR hγ hconv hd hL hγℓ.le) convex_univ
    (fun _ _ _ _ _ _ _ => mem_univ _) (isForwardComplete hF hR hγ hL 0) (mem_univ xstar) hδ
    (fun y hy _ hy₀ => norm_sub_le_exp_of_curvature hF hR hγ hE hconv hL hγℓ hcurv hxstar
      (lipschitzWith_prox hR hγ) (by rw [hc, NNReal.coe_one, one_mul]) hy hy₀) hx (mem_univ _)

-- Port: `../predictiveCoding/Research/Foundations/ProximalGradient/Hierarchy.lean`,
-- `proximalGradientFlow_norm_sub_le_linExp` (line 335); restated through CL Theorem 6.7 (iii).
/-- **Linear–exponential convergence under local curvature**: under the hypotheses of
`diniDerivRight_norm_sub_le_of_curvature` with `ν > 0`, every trajectory on `[0, ∞)`
satisfies `‖x(t) - x⋆‖ ≤ led(t; ‖x(0) - x⋆‖, δ, c_γ(ν, ℓ))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.27 (i),
equation (8.55). -/
@[blueprint "ctds:eq:proxgrad-linear-exponential"
  (title := "Linear--exponential convergence of the proximal gradient dynamics")
  (statement := /-- Under the hypotheses of \cref{ctds:eq:proxgrad-saturated-error}, with
    $\nu > 0$, every trajectory $x$ on $[0, \infty)$ satisfies
    \[ \|x(t) - x^\star\| \le \operatorname{led}\bigl(t; \|x(0) - x^\star\|, \delta,
      c_\gamma(\nu, \ell)\bigr), \qquad t \ge 0 \]
    (\cref{ctds:def:linear-exponential-decay}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.27~(i), equation~(8.55). -/)
  (proof := /-- As in \cref{ctds:eq:proxgrad-saturated-error}, trajectories starting in
    $\overline{B}(x^\star, \delta)$ satisfy $\|y(t) - x^\star\| \le e^{-c_\gamma t}
    \|y(0) - x^\star\|$, with $c_\gamma(\nu, \ell) > 0$
    (\cref{ctds:thm:proximal-gradient-hierarchy:rate-pos}); the field is infinitesimally
    nonexpansive on $X$ and forward complete, and \cref{ctds:eq:continuous-linear-exponential}
    with $C = X$ gives the bound. -/)]
theorem norm_sub_le_linearExponentialDecay_of_curvature {ν δ c : ℝ}
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ContDiff ℝ 2 E)
    (hconv : ConvexOn ℝ univ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 4)
    (hν : 0 < ν)
    (hδ : 0 < δ)
    (hcurv : ∀ y ∈ closedBall xstar δ, ∀ u : X, ν * ‖u‖ ^ 2 ≤ ⟪fderiv ℝ (∇ E) y u, u⟫)
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar)
    (hc : c = max (1 - max |1 - γ * ν| |1 - γ * ℓ|) (γ * (1 - γ * ℓ / 4) * ν))
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0)) :
    ∀ t ∈ Ici (0 : ℝ), ‖x t - xstar‖ ≤ linearExponentialDecay t ‖x 0 - xstar‖ δ c := by
  have hd : Differentiable ℝ E := hE.differentiable (by norm_num)
  exact ContinuousSystem.IsTrajectoryOn.norm_sub_le_linearExponentialDecay_of_norm_sub_le_exp_mul
    hF (oneSidedLipschitz_proximalGradientField_nonpos hR hγ hconv hd hL hγℓ.le) convex_univ
    (fun _ _ _ _ _ _ _ => mem_univ _) (isForwardComplete hF hR hγ hL 0) (mem_univ xstar)
    (by rw [hc]; exact certifiedRate_pos hγ hγℓ hν) hδ
    (fun y hy _ hy₀ => norm_sub_le_exp_of_curvature hF hR hγ hE hconv hL hγℓ hcurv hxstar
      (lipschitzWith_prox hR hγ) (by rw [hc, NNReal.coe_one, one_mul]) hy hy₀) hx (mem_univ _)

/-- **The saturated error inequality with a strongly convex regularizer**: under the hypotheses
of `diniDerivRight_norm_sub_le_of_curvature`, if `R` is `ν_R`-strongly convex on `dom R` with
`ν_R ≥ 0`, the rate improves to `max {1 - L_γ(ν, ℓ)/(1 + γν_R), θ_γ ν}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remarks 8.28 (iii). -/
@[blueprint "ctds:rem:proximal-gradient-hierarchy:iii:dini"
  (title := "Saturated error inequality with a strongly convex regularizer")
  (statement := /-- Under the hypotheses of \cref{ctds:eq:proxgrad-saturated-error}, let $R$ be
    $\nu_R$-strongly convex on $\operatorname{dom} R$, $\nu_R \ge 0$, and
    \[ c = \max\Bigl\{1 - \frac{\max\{|1 - \gamma\nu|, |1 - \gamma\ell|\}}{1 + \gamma\nu_R},
      \gamma\Bigl(1 - \frac{\gamma\ell}{4}\Bigr)\nu\Bigr\}. \]
    Every trajectory $x$ on $[0, \infty)$ satisfies
    $D^{+} \|x(t) - x^\star\| \le -c \operatorname{sat}_\delta(\|x(t) - x^\star\|)$ for $t \ge 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remarks~8.28~(iii). -/)
  (proof := /-- The proof of \cref{ctds:eq:proxgrad-saturated-error}, with the Lipschitz bound
    $(1 + \gamma\nu_R)^{-1}$ of the proximal operator of a strongly convex $R$
    (\cref{ctds:lemma:prox:iv:lipschitz}) in place of nonexpansivity:
    $\|(y - x^\star) + F_{\mathrm{prox},\gamma}(y)\| \le L_\gamma(\nu, \ell)/(1 + \gamma\nu_R)
    \|y - x^\star\|$ on the ball. -/)]
theorem diniDerivRight_norm_sub_le_of_curvature_of_strongConvexOn {ν νR δ c : ℝ}
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hRν : StrongConvexOn (effectiveDomain R) νR fun x => (R x).toReal)
    (hνR : 0 ≤ νR)
    (hγ : 0 < γ)
    (hE : ContDiff ℝ 2 E)
    (hconv : ConvexOn ℝ univ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 4)
    (hδ : 0 < δ)
    (hcurv : ∀ y ∈ closedBall xstar δ, ∀ u : X, ν * ‖u‖ ^ 2 ≤ ⟪fderiv ℝ (∇ E) y u, u⟫)
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar)
    (hc : c = max (1 - max |1 - γ * ν| |1 - γ * ℓ| / (1 + γ * νR)) (γ * (1 - γ * ℓ / 4) * ν))
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0)) :
    ∀ t ∈ Ici (0 : ℝ),
      D⁺ (fun τ => ‖x τ - xstar‖) t ≤ ((-c * symmetricSaturation δ ‖x t - xstar‖ : ℝ) : EReal) := by
  have hd : Differentiable ℝ E := hE.differentiable (by norm_num)
  exact ContinuousSystem.IsTrajectoryOn.diniDerivRight_norm_sub_le_of_norm_sub_le_exp_mul hF
    (oneSidedLipschitz_proximalGradientField_nonpos hR hγ hconv hd hL hγℓ.le) convex_univ
    (fun _ _ _ _ _ _ _ => mem_univ _) (isForwardComplete hF hR hγ hL 0) (mem_univ xstar) hδ
    (fun y hy _ hy₀ => norm_sub_le_exp_of_curvature hF hR hγ hE hconv hL hγℓ hcurv hxstar
      (hRν.lipschitzWith_prox hR hνR hγ) (by
        rw [hc, Real.coe_toNNReal _ (inv_nonneg.2 (add_nonneg zero_le_one (mul_nonneg hγ.le hνR))),
          inv_mul_eq_div]) hy hy₀) hx (mem_univ _)

/-- **Linear–exponential convergence with a strongly convex regularizer**: under the hypotheses
of `diniDerivRight_norm_sub_le_of_curvature_of_strongConvexOn` with `ν > 0`, every trajectory
on `[0, ∞)` satisfies `‖x(t) - x⋆‖ ≤ led(t; ‖x(0) - x⋆‖, δ, c)` with the improved rate `c`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remarks 8.28 (iii). -/
@[blueprint "ctds:rem:proximal-gradient-hierarchy:iii"
  (title := "Linear--exponential convergence with a strongly convex regularizer")
  (statement := /-- Under the hypotheses of \cref{ctds:rem:proximal-gradient-hierarchy:iii:dini},
    with $\nu > 0$, every trajectory $x$ on $[0, \infty)$ satisfies
    $\|x(t) - x^\star\| \le \operatorname{led}(t; \|x(0) - x^\star\|, \delta, c)$ for $t \ge 0$
    (\cref{ctds:def:linear-exponential-decay}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remarks~8.28~(iii). -/)
  (proof := /-- The proof of \cref{ctds:eq:proxgrad-linear-exponential}, with the local
    exponential estimate at the rate $c$ of \cref{ctds:rem:proximal-gradient-hierarchy:iii:dini};
    $c \ge \theta_\gamma \nu > 0$ (\cref{ctds:rem:proximal-gradient-hierarchy:i:firm}). -/)]
theorem norm_sub_le_linearExponentialDecay_of_curvature_of_strongConvexOn {ν νR δ c : ℝ}
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hRν : StrongConvexOn (effectiveDomain R) νR fun x => (R x).toReal)
    (hνR : 0 ≤ νR)
    (hγ : 0 < γ)
    (hE : ContDiff ℝ 2 E)
    (hconv : ConvexOn ℝ univ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 4)
    (hν : 0 < ν)
    (hδ : 0 < δ)
    (hcurv : ∀ y ∈ closedBall xstar δ, ∀ u : X, ν * ‖u‖ ^ 2 ≤ ⟪fderiv ℝ (∇ E) y u, u⟫)
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar)
    (hc : c = max (1 - max |1 - γ * ν| |1 - γ * ℓ| / (1 + γ * νR)) (γ * (1 - γ * ℓ / 4) * ν))
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0)) :
    ∀ t ∈ Ici (0 : ℝ), ‖x t - xstar‖ ≤ linearExponentialDecay t ‖x 0 - xstar‖ δ c := by
  have hd : Differentiable ℝ E := hE.differentiable (by norm_num)
  exact ContinuousSystem.IsTrajectoryOn.norm_sub_le_linearExponentialDecay_of_norm_sub_le_exp_mul
    hF (oneSidedLipschitz_proximalGradientField_nonpos hR hγ hconv hd hL hγℓ.le) convex_univ
    (fun _ _ _ _ _ _ _ => mem_univ _) (isForwardComplete hF hR hγ hL 0) (mem_univ xstar)
    (by rw [hc]; exact lt_max_of_lt_right (firmRate_pos hγ hγℓ hν)) hδ
    (fun y hy _ hy₀ => norm_sub_le_exp_of_curvature hF hR hγ hE hconv hL hγℓ hcurv hxstar
      (hRν.lipschitzWith_prox hR hνR hγ) (by
        rw [hc, Real.coe_toNNReal _ (inv_nonneg.2 (add_nonneg zero_le_one (mul_nonneg hγ.le hνR))),
          inv_mul_eq_div]) hy hy₀) hx (mem_univ _)

/-- **Strict convexity gives strict contraction**: for `γℓ < 4`, if `E` is strictly convex or
`R` is strictly convex on `dom R`, the proximal gradient dynamics are strictly infinitesimally
contracting on `X`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.27 (ii). -/
@[blueprint "ctds:thm:proximal-gradient-hierarchy:ii"
  (title := "Strict convexity gives strictly contracting proximal gradient dynamics")
  (statement := /-- Under the hypotheses of \cref{ctds:prop:proximal-gradient-basics:iii}, let
    $\gamma\ell < 4$, and let $\mathcal{E}$ be strictly convex or $R$ strictly convex on
    $\operatorname{dom} R$.  The proximal gradient dynamics are strictly infinitesimally
    contracting on $X$ (\cref{ctds:fact:strong-contractivity:strict}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.27~(ii). -/)
  (proof := /-- The Euclidean norm is differentiable away from $0$ with the inner product as
    pairing, so it suffices that $\langle x - y, F_{\mathrm{prox},\gamma}(x) -
    F_{\mathrm{prox},\gamma}(y) \rangle < 0$ for $x \ne y$.  If $\mathcal{E}$ is strictly convex,
    $\langle x - y, \nabla \mathcal{E}(x) - \nabla \mathcal{E}(y) \rangle > 0$
    (\cref{thm:strictConvexOn-iff-inner-gradient-sub-pos}) and the gradient estimate
    (\cref{ctds:eq:proxgrad-firm-gradient}) with $\theta_\gamma > 0$ gives the claim.  If $R$ is
    strictly convex, its subdifferential is strictly monotone
    (\cref{ctds:sec:composite-optimization:subdifferential-strictly-monotone}); if the proximal
    points $x + F_{\mathrm{prox},\gamma}(x)$ and $y + F_{\mathrm{prox},\gamma}(y)$ differ, the
    proximal optimality condition makes firm nonexpansivity strict there, and the derivation of
    the residual estimate (\cref{ctds:eq:proxgrad-firm-residual}) gives it with strict
    inequality and a nonpositive right side; if they agree,
    $F_{\mathrm{prox},\gamma}(x) - F_{\mathrm{prox},\gamma}(y) = y - x$ and the inner product is
    $-\|x - y\|^2 < 0$. -/)]
theorem isStrictlyInfinitesimallyContractingOn
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hconv : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 4)
    (hstrict : StrictConvexOn ℝ univ E ∨
      StrictConvexOn ℝ (effectiveDomain R) fun x => (R x).toReal) :
    s.IsStrictlyInfinitesimallyContractingOn (fun _ => ()) univ := by
  refine ⟨fun x hx => DifferentiableAt.norm ℝ differentiableAt_id hx, fun t x _ y _ hxy => ?_⟩
  simp only [ContinuousSystem.vectorField_apply, hF]
  rw [RegularPairing.normPairing_eq_inner]
  rcases hstrict with hE | hRs
  · -- `E` strictly convex: the gradient estimate with `⟪x - y, ∇E(x) - ∇E(y)⟫ > 0`
    have hpos := (strictConvexOn_iff_inner_gradient_sub_pos convex_univ fun z _ => hd z).1 hE x
      (mem_univ x) y (mem_univ y) hxy
    rw [real_inner_comm] at hpos
    rw [real_inner_comm]
    have h := inner_sub_proximalGradientField_sub_le_neg_mul_inner_gradient hR hγ hconv hd hL x y
    linarith [mul_pos (mul_pos hγ (by linarith : (0 : ℝ) < 1 - γ * ℓ / 4)) hpos]
  -- `R` strictly convex: compare the proximal points `z + F_γ(z) = prox_{γR}(z - γ∇E(z))`
  by_cases hpq : x + proximalGradientField γ E R x = y + proximalGradientField γ E R y
  · -- equal proximal points: `F_γ(x) - F_γ(y) = y - x`
    have h0 : proximalGradientField γ E R x - proximalGradientField γ E R y = -(x - y) := by
      rw [eq_neg_iff_add_eq_zero, ← sub_eq_zero.2 hpq]
      abel
    rw [h0, inner_neg_left, real_inner_self_eq_norm_sq, neg_lt_zero]
    exact pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hxy)) 2
  -- distinct proximal points: firm nonexpansivity is strict there
  have hpos := inner_sub_sub_pos_of_mem_subdifferential hRs hR.isProper
    ((eq_prox_iff hR hγ).1 (prox_sub_smul_gradient_eq_add_proximalGradientField x).symm)
    ((eq_prox_iff hR hγ).1 (prox_sub_smul_gradient_eq_add_proximalGradientField y).symm) hpq
  rw [← smul_sub, real_inner_smul_left] at hpos
  have hpos' := (mul_pos_iff_of_pos_left (inv_pos.2 hγ)).1 hpos
  rw [show x - γ • ∇ E x - (x + proximalGradientField γ E R x) -
        (y - γ • ∇ E y - (y + proximalGradientField γ E R y)) =
        -(proximalGradientField γ E R x - proximalGradientField γ E R y) - γ • (∇ E x - ∇ E y) by
        rw [smul_sub]; abel,
    show x + proximalGradientField γ E R x - (y + proximalGradientField γ E R y) =
        (x - y) + (proximalGradientField γ E R x - proximalGradientField γ E R y) by abel]
    at hpos'
  -- `-⟪ΔF, Δg⟫ - ⟪x - y, Δg⟫ ≤ ℓ/4 ‖ΔF‖²`: Baillon–Haddad with Cauchy–Schwarz and Young
  have key := hconv.neg_inner_sub_inner_gradient_le hd
    (LipschitzWith.inner_sub_sub_le hL.norm_sub_le) ℓ.coe_nonneg x y
    (proximalGradientField γ E R x - proximalGradientField γ E R y)
  set ΔF := proximalGradientField γ E R x - proximalGradientField γ E R y
  set Δg := ∇ E x - ∇ E y
  set d := x - y
  rw [inner_sub_left, inner_neg_left, real_inner_smul_left, inner_add_right, inner_add_right,
    real_inner_self_eq_norm_sq, real_inner_comm d Δg, real_inner_comm ΔF Δg] at hpos'
  nlinarith [mul_le_mul_of_nonneg_left key hγ.le,
    mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - γ * ℓ / 4) (sq_nonneg ‖ΔF‖)]

/-- **Strict convexity gives global asymptotic stability**: under the hypotheses of
`isStrictlyInfinitesimallyContractingOn`, a minimizer `x⋆` of `E + R` is a globally
asymptotically stable equilibrium.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.27 (ii). -/
@[blueprint "ctds:thm:proximal-gradient-hierarchy:ii:gas"
  (title := "Strict convexity gives a globally asymptotically stable minimizer")
  (statement := /-- Under the hypotheses of \cref{ctds:thm:proximal-gradient-hierarchy:ii}, a
    minimizer $x^\star$ of $\mathcal{E} + R$ is a globally asymptotically stable equilibrium
    (\cref{def:continuousSystem-globallyAsymptoticallyStable}) of the proximal gradient
    dynamics.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.27~(ii). -/)
  (proof := /-- The minimizer is unique
    (\cref{ctds:thm:proximal-gradient-hierarchy:ii:unique}), so every trajectory converges to it
    (\cref{ctds:prop:proximal-gradient-convergence:i}).  Stability: $\|x(t) - x^\star\|$ is
    nonincreasing along every trajectory (\cref{ctds:prop:proximal-gradient-basics:iii},
    \cref{ctds:thm:monotonicity:i}), and solutions are forward complete
    (\cref{ctds:prop:proximal-gradient-basics:i:forward-complete}). -/)]
theorem globallyAsymptoticallyStable_of_strictConvexOn
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hconv : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 4)
    (hstrict : StrictConvexOn ℝ univ E ∨
      StrictConvexOn ℝ (effectiveDomain R) fun x => (R x).toReal)
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar) :
    s.GloballyAsymptoticallyStable xstar := by
  -- stability: the field is infinitesimally nonexpansive and vanishes at `x⋆`
  refine ⟨ContinuousSystem.stableOn_of_oneSidedLipschitz_nonpos hF
    (oneSidedLipschitz_proximalGradientField_nonpos hR hγ hconv hd hL hγℓ.le)
    (fun _ _ _ _ _ _ _ => mem_univ _) (mem_univ xstar)
    ((setOf_proximalGradientField_eq_zero hR hγ hconv hd).superset hxstar),
    fun t₀ _ => ⟨isForwardComplete hF hR hγ hL t₀, fun x hx _ => ?_⟩⟩
  -- the trajectory shifted to start at `0` converges to a minimizer, which is `x⋆`
  obtain ⟨xinf, hxinf, hlim⟩ := exists_isMinOn_tendsto hF hR hγ hconv hd hL hγℓ hxstar
    (hx.comp_add_of_mapsTo (ContinuousSystem.F_eq_of_timeInvariant hF) t₀ fun t ht => by
      simp only [mem_Ici] at ht ⊢; linarith)
  rw [setOf_isMinOn_eq_singleton_of_strictConvexOn hR.isConvex hR.isProper hconv hstrict hxstar,
    mem_singleton_iff] at hxinf
  subst hxinf
  refine Tendsto.congr (fun t => ?_)
    (hlim.comp (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id))
  simp

/-- Under the radial curvature bound, `⟪y - x⋆, F_γ(y)⟫ ≤ -θ_γ G(‖y - x⋆‖) ‖y - x⋆‖`, with
`G(r) = ∫₀ʳ g`: the integrated curvature bound and the gradient estimate. -/
private lemma inner_sub_proximalGradientField_le_of_radialCurvature {g : ℝ → ℝ} {θ : ℝ}
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ContDiff ℝ 2 E)
    (hconv : ConvexOn ℝ univ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 4)
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar)
    (hg : LocallyIntegrableOn g (Ici 0))
    (hcurv : ∀ u : X, ‖u‖ = 1 → ∀ r, 0 ≤ r → g r ≤ ⟪fderiv ℝ (∇ E) (xstar + r • u) u, u⟫)
    (hθ : θ = γ * (1 - γ * ℓ / 4))
    (y : X) :
    ⟪y - xstar, proximalGradientField γ E R y⟫ ≤
      -(θ * ∫ s in (0 : ℝ)..‖y - xstar‖, g s) * ‖y - xstar‖ := by
  have hd : Differentiable ℝ E := hE.differentiable (by norm_num)
  -- `‖y - x⋆‖ G(‖y - x⋆‖) ≤ ⟪∇E(y) - ∇E(x⋆), y - x⋆⟫`
  have hint := mul_integral_le_inner_sub_of_radial_curvature convex_univ (mem_univ xstar)
    (mem_univ y)
    (fun z _ => (hE.gradient (m := 1) (by norm_num)).differentiable (by norm_num) z)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (norm_nonneg _)).2
      (hg.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc))
    (fun u hu r hr _ => hcurv u hu r hr)
  -- the gradient estimate with second point `x⋆`, where `F_γ(x⋆) = 0`
  have hgrad := inner_sub_proximalGradientField_sub_le_neg_mul_inner_gradient hR hγ hconv hd hL
    y xstar
  have hFx : proximalGradientField γ E R xstar = 0 :=
    (setOf_proximalGradientField_eq_zero hR hγ hconv hd).superset hxstar
  rw [hFx, sub_zero, ← hθ] at hgrad
  rw [real_inner_comm (y - xstar)] at hint
  have hθ0 : 0 ≤ θ := by rw [hθ]; exact mul_nonneg hγ.le (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hint hθ0]

-- Port: `../predictiveCoding/Research/Foundations/ProximalGradient/RadialRates.lean`,
-- `hasDerivWithinAt_norm_sub` (line 108), and
-- `../predictiveCoding/Research/Foundations/ProximalGradient/Hierarchy.lean`,
-- `mul_integral_le_inner_gradient_sub` (line 169, private there).
/-- **The radial Dini inequality**: for `γℓ < 4`, if `E` is twice continuously differentiable
with the radial curvature bound `g(r) ≤ ⟪∇²E(x⋆ + r u) u, u⟫` for unit `u` and `r ≥ 0`, `g`
locally integrable on `[0, ∞)`, then every trajectory on `[0, ∞)` satisfies
`D⁺‖x(t) - x⋆‖ ≤ -θ_γ G(‖x(t) - x⋆‖)`, `G(r) = ∫₀ʳ g`, `θ_γ = γ(1 - γℓ/4)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.27 (ii),
equation (8.57). -/
@[blueprint "ctds:eq:proxgrad-radial-Dini"
  (title := "Radial Dini inequality of the proximal gradient dynamics")
  (statement := /-- Under the hypotheses of \cref{ctds:prop:proximal-gradient-basics:iii}, let
    $\gamma\ell < 4$, $\theta_\gamma = \gamma(1 - \gamma\ell/4)$, $\mathcal{E}$ twice
    continuously differentiable, and $x^\star$ a minimizer of $\mathcal{E} + R$.  Let
    $g : \mathbb{R} \to \mathbb{R}$ be locally integrable on $[0, \infty)$ with the radial
    curvature bound
    \[ g(r) \le \bigl\langle D\nabla\mathcal{E}(x^\star + r u) u, u \bigr\rangle,
      \qquad \|u\| = 1, \quad r \ge 0, \]
    and $G(r) = \int_0^r g(s) \, ds$.  Every trajectory $x$ on $[0, \infty)$ satisfies
    \[ D^{+} \|x(t) - x^\star\| \le -\theta_\gamma G\bigl(\|x(t) - x^\star\|\bigr),
      \qquad t \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.27~(ii), equation~(8.57). -/)
  (proof := /-- For $y \ne x^\star$ with $r = \|y - x^\star\|$, the radial curvature bound
    integrates (\cref{ctds:fact:gradient-radial:convexity:integrated}) to
    $\langle y - x^\star, \nabla \mathcal{E}(y) - \nabla \mathcal{E}(x^\star) \rangle \ge
    r G(r)$.  Since $F_{\mathrm{prox},\gamma}(x^\star) = 0$, the gradient estimate
    (\cref{ctds:eq:proxgrad-firm-gradient}) with second point $x^\star$ gives
    $\langle y - x^\star, F_{\mathrm{prox},\gamma}(y) \rangle \le -\theta_\gamma r G(r)$.  The
    field is continuous, so the trajectory is a classical solution
    (\cref{thm:continuousSystem-isTrajectoryOn-iff-isIntegralCurveOn-of-continuous}); where
    $x(t) \ne x^\star$, $\|x(\cdot) - x^\star\|$ is differentiable at $t$ with derivative
    $\langle x(t) - x^\star, F_{\mathrm{prox},\gamma}(x(t)) \rangle / \|x(t) - x^\star\| \le
    -\theta_\gamma G(\|x(t) - x^\star\|)$.  Where $x(t) = x^\star$, the distance
    $\|x(\cdot) - x^\star\|$ is nonincreasing (\cref{ctds:prop:proximal-gradient-basics:iii},
    \cref{ctds:thm:monotonicity:i}) and vanishes at $t$, so
    $D^{+} \|x(t) - x^\star\| \le 0 = -\theta_\gamma G(0)$. -/)]
theorem diniDerivRight_norm_sub_le_of_radialCurvature {g : ℝ → ℝ} {θ : ℝ}
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ContDiff ℝ 2 E)
    (hconv : ConvexOn ℝ univ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 4)
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar)
    (hg : LocallyIntegrableOn g (Ici 0))
    (hcurv : ∀ u : X, ‖u‖ = 1 → ∀ r, 0 ≤ r → g r ≤ ⟪fderiv ℝ (∇ E) (xstar + r • u) u, u⟫)
    (hθ : θ = γ * (1 - γ * ℓ / 4))
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0)) :
    ∀ t ∈ Ici (0 : ℝ), D⁺ (fun τ => ‖x τ - xstar‖) t ≤
      ((-(θ * ∫ s in (0 : ℝ)..‖x t - xstar‖, g s) : ℝ) : EReal) := by
  intro t ht
  exact diniDerivRight_norm_sub_le hF hR hγ hconv (hE.differentiable (by norm_num)) hL hγℓ.le
    hxstar hx ht (fun h => by simp [h]) fun _ =>
      inner_sub_proximalGradientField_le_of_radialCurvature hR hγ hE hconv hL hγℓ hxstar hg hcurv
        hθ (x t)

-- Port: `../predictiveCoding/Research/Foundations/ProximalGradient/Hierarchy.lean`,
-- `proximalGradientFlow_norm_sub_le_of_radial` (line 376), with `ρ` a hypothesis as there.
/-- **The radial comparison bound**: under the hypotheses of
`diniDerivRight_norm_sub_le_of_radialCurvature` with `g ≥ 0`, if `ρ` solves
`ρ̇ = -θ_γ G(ρ)` on `[0, ∞)` with `ρ(0) = ‖x(0) - x⋆‖`, then `‖x(t) - x⋆‖ ≤ ρ(t)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.27 (ii),
equation (8.58). -/
@[blueprint "ctds:eq:proxgrad-radial-comparison"
  (title := "Radial comparison bound of the proximal gradient dynamics")
  (statement := /-- Under the hypotheses of \cref{ctds:eq:proxgrad-radial-Dini}, let also
    $g \ge 0$ and locally integrable on $\mathbb{R}$, and let $\rho : \mathbb{R} \to \mathbb{R}$
    solve $\dot\rho = -\theta_\gamma G(\rho)$ on $[0, \infty)$ with
    $\rho(0) = \|x(0) - x^\star\|$.  Then
    \[ \|x(t) - x^\star\| \le \rho(t), \qquad t \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.27~(ii), equation~(8.58). -/)
  (proof := /-- $z(t) = \|x(t) - x^\star\|$ is continuous, nonnegative, and satisfies
    $D^{+} z \le -\theta_\gamma G(z)$ (\cref{ctds:eq:proxgrad-radial-Dini}).  Since $g \ge 0$ is
    locally integrable, $\theta_\gamma G$ is nondecreasing on $\mathbb{R}$
    ($\theta_\gamma > 0$), and the nonlinear comparison lemma
    (\cref{thm:nonlinear-comparison-of-antitoneOn}, with $f = -\theta_\gamma G$ nonincreasing on
    $\mathbb{R}$) gives $z \le \rho$. -/)]
theorem norm_sub_le_of_radialCurvature {g ρ : ℝ → ℝ} {θ : ℝ}
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ContDiff ℝ 2 E)
    (hconv : ConvexOn ℝ univ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 4)
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar)
    (hg : LocallyIntegrable g)
    (hg_nonneg : ∀ r, 0 ≤ g r)
    (hcurv : ∀ u : X, ‖u‖ = 1 → ∀ r, 0 ≤ r → g r ≤ ⟪fderiv ℝ (∇ E) (xstar + r • u) u, u⟫)
    (hθ : θ = γ * (1 - γ * ℓ / 4))
    (hρ : IsIntegralCurveOn ρ (fun _ r => -(θ * ∫ s in (0 : ℝ)..r, g s)) (Ici 0))
    (hρ₀ : ρ 0 = ‖x 0 - xstar‖)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0)) :
    ∀ t ∈ Ici (0 : ℝ), ‖x t - xstar‖ ≤ ρ t := by
  have hθ0 : 0 ≤ θ := hθ ▸ mul_nonneg hγ.le (by linarith)
  -- `-θ G` is nonincreasing, as `g ≥ 0`
  have hanti : AntitoneOn (fun r => -(θ * ∫ s in (0 : ℝ)..r, g s)) univ := fun a _ b _ hab => by
    have hab' : ∫ s in (0 : ℝ)..a, g s ≤ ∫ s in (0 : ℝ)..b, g s := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg.integrableOn_isCompact (isCompact_uIcc (a := 0) (b := a))).intervalIntegrable
        (hg.integrableOn_isCompact (isCompact_uIcc (a := a) (b := b))).intervalIntegrable]
      linarith [intervalIntegral.integral_nonneg (μ := volume) hab fun r _ => hg_nonneg r]
    nlinarith [mul_le_mul_of_nonneg_left hab' hθ0]
  exact nonlinear_comparison_of_antitoneOn hanti
    ((hx.continuousOn ordConnected_Ici).sub continuousOn_const).norm (mapsTo_univ _ _) hρ
    (mapsTo_univ _ _) hρ₀.ge
    (diniDerivRight_norm_sub_le_of_radialCurvature hF hR hγ hE hconv hL hγℓ hxstar
      (hg.locallyIntegrableOn _) hcurv hθ hx)

/-- **A radial curvature bound gives global asymptotic stability**: under the hypotheses of
`diniDerivRight_norm_sub_le_of_radialCurvature`, the minimizer `x⋆` is a globally asymptotically
stable equilibrium.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.27 (ii). -/
@[blueprint "ctds:thm:proximal-gradient-hierarchy:ii:radial-gas"
  (title := "A radial curvature bound gives a globally asymptotically stable minimizer")
  (statement := /-- Under the hypotheses of \cref{ctds:eq:proxgrad-radial-Dini}, the minimizer
    $x^\star$ is a globally asymptotically stable equilibrium
    (\cref{def:continuousSystem-globallyAsymptoticallyStable}) of the proximal gradient
    dynamics.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.27~(ii). -/)
  (proof := /-- As in \cref{ctds:eq:proxgrad-radial-Dini}, $\theta_\gamma G$ is a radial modulus
    for the continuous field at $x^\star$, and a radial modulus makes $x^\star$ globally
    asymptotically stable (\cref{ctds:thm:radial-modulus:i:gas}). -/)]
theorem globallyAsymptoticallyStable_of_radialCurvature {g : ℝ → ℝ}
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ContDiff ℝ 2 E)
    (hconv : ConvexOn ℝ univ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 4)
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar)
    (hg : LocallyIntegrableOn g (Ici 0))
    (hG : ∀ r, 0 < r → 0 < ∫ s in (0 : ℝ)..r, g s)
    (hcurv : ∀ u : X, ‖u‖ = 1 → ∀ r, 0 ≤ r → g r ≤ ⟪fderiv ℝ (∇ E) (xstar + r • u) u, u⟫) :
    s.GloballyAsymptoticallyStable xstar := by
  refine ContinuousSystem.globallyAsymptoticallyStable_of_isRadialModulus
    (p := RegularPairing.ofNorm X) (G := fun r => γ * (1 - γ * ℓ / 4) * ∫ s in (0 : ℝ)..r, g s)
    hF (lipschitzWith_proximalGradientField hR hγ hL).continuous
    ⟨fun b hb => ?_, by simp, fun r hr => mul_pos (firmRate_pos hγ hγℓ zero_lt_one |>.trans_eq
      (mul_one _)) (hG r hr), fun y _ => ?_⟩
  · -- `G` is continuous on `[0, b + 1]`, a neighbourhood of `b` in `[0, ∞)`
    have hsub : uIcc 0 (b + 1) ⊆ Ici (0 : ℝ) := by
      rw [uIcc_of_le (by linarith [mem_Ici.1 hb])]
      exact Icc_subset_Ici_self
    refine continuousWithinAt_const.mul
      ((intervalIntegral.continuousOn_primitive_interval
        (hg.integrableOn_compact_subset hsub isCompact_uIcc) b ?_).mono_of_mem_nhdsWithin ?_)
    · rw [uIcc_of_le (by linarith [mem_Ici.1 hb])]
      exact ⟨hb, by linarith⟩
    · refine mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds (lt_add_one b)))
        fun z hz => ?_
      rw [uIcc_of_le (by linarith [mem_Ici.1 hb])]
      exact ⟨hz.1, hz.2.le⟩
  · rw [RegularPairing.normPairing_eq_inner, real_inner_comm]
    have := inner_sub_proximalGradientField_le_of_radialCurvature hR hγ hE hconv hL hγℓ hxstar hg
      hcurv rfl y
    linarith

-- Port: `../predictiveCoding/Research/Foundations/ProximalGradient/Hierarchy.lean`,
-- `oneSidedLipschitz_proximalGradientField_le_of_strongConvexOn` (line 442), and
-- `../predictiveCoding/Research/Foundations/Operators.lean`,
-- `oneSidedLipschitz_forwardBackwardField_le` (line 223); on a system with `hF`.
/-- **Strong convexity gives strong contraction**: for `γℓ < 4`, if `E` is `ν_E`-strongly convex
and `R` is `ν_R`-strongly convex on `dom R`, `ν_E, ν_R ≥ 0`, the proximal gradient dynamics are
infinitesimally contracting on `X` with rate
`c̄_γ = max {θ_γ ν_E, 1 - L_γ(ν_E, ℓ)/(1 + γν_R)}`; strongly so when `c̄_γ > 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.27 (iii),
equation (8.59). -/
@[blueprint "ctds:thm:proximal-gradient-hierarchy:iii"
  (title := "Strong convexity gives strongly contracting proximal gradient dynamics")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space,
    $R : X \to \mathbb{R} \cup \{+\infty\}$ proper, lower semicontinuous and convex, and
    $\nu_R$-strongly convex on $\operatorname{dom} R$, $\gamma > 0$, and
    $\mathcal{E} : X \to \mathbb{R}$ differentiable and $\nu_E$-strongly convex with
    $\nabla \mathcal{E}$ Lipschitz with constant $\ell \ge 0$, where $\nu_E, \nu_R \ge 0$ and
    $\gamma\ell < 4$.  With
    \[ \bar c_\gamma(\nu_E, \nu_R, \ell) = \max\Bigl\{\gamma\Bigl(1 - \frac{\gamma\ell}{4}\Bigr)
      \nu_E, 1 - \frac{\max\{|1 - \gamma\nu_E|, |1 - \gamma\ell|\}}{1 + \gamma\nu_R}\Bigr\}, \]
    the proximal gradient dynamics are infinitesimally contracting on $X$ with rate
    $\bar c_\gamma$ (\cref{def:continuousSystem-isInfinitesimallyContractingOn}), strongly when
    $\bar c_\gamma > 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.27~(iii), equation~(8.59). -/)
  (proof := /-- The proximal operator of $R$ has Lipschitz constant at most
    $(1 + \gamma\nu_R)^{-1}$ (\cref{ctds:lemma:prox:iv:lipschitz}) and the gradient step
    $\mathrm{id} - \gamma\nabla\mathcal{E}$ at most $L_\gamma(\nu_E, \ell)$
    (\cref{ctds:ex:gradient-step-contraction:iii}), so the forward--backward map
    $\mathrm{id} + F_{\mathrm{prox},\gamma}$ has Lipschitz constant at most
    $L_\gamma(\nu_E, \ell)/(1 + \gamma\nu_R)$, and
    $\langle x - y, F_{\mathrm{prox},\gamma}(x) - F_{\mathrm{prox},\gamma}(y) \rangle \le
    (L_\gamma/(1 + \gamma\nu_R) - 1)\|x - y\|^2$ by Cauchy--Schwarz
    (\cref{lem:lipschitzWith-inner-sub-sub-le}).  The gradient estimate
    (\cref{ctds:eq:proxgrad-firm-gradient}) and strong monotonicity
    $\langle x - y, \nabla\mathcal{E}(x) - \nabla\mathcal{E}(y) \rangle \ge \nu_E \|x - y\|^2$
    (\cref{ctds:lemma:convexity+Demidovich:C1-iff-C4}) give the bound
    $-\theta_\gamma \nu_E \|x - y\|^2$.  The better of the two is
    $\operatorname{osL}(F_{\mathrm{prox},\gamma}) \le -\bar c_\gamma$
    (\cref{thm:oneSidedLipschitz-le-iff-inner}). -/)]
theorem isInfinitesimallyContractingOn_of_strongConvexOn {νE νR c : ℝ}
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hRν : StrongConvexOn (effectiveDomain R) νR fun x => (R x).toReal)
    (hνR : 0 ≤ νR)
    (hγ : 0 < γ)
    (hEν : StrongConvexOn univ νE E)
    (hνE : 0 ≤ νE)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 4)
    (hc : c = max (γ * (1 - γ * ℓ / 4) * νE) (1 - max |1 - γ * νE| |1 - γ * ℓ| / (1 + γ * νR))) :
    s.IsInfinitesimallyContractingOn (fun _ => ()) univ c := by
  refine ContinuousSystem.isInfinitesimallyContractingOn_of_oneSidedLipschitz_le hF
    ((oneSidedLipschitz_le_iff_inner (-c)).2 fun x _ y _ => ?_)
  rw [hc]
  rcases le_total (γ * (1 - γ * ℓ / 4) * νE)
    (1 - max |1 - γ * νE| |1 - γ * ℓ| / (1 + γ * νR)) with h | h
  · -- `id + F_γ = prox_{γR} ∘ (id - γ∇E)` has Lipschitz constant `L_γ / (1 + γν_R)`, so by
    -- Cauchy–Schwarz `⟪(x + F_γ(x)) - (y + F_γ(y)), x - y⟫ ≤ L_γ / (1 + γν_R) ‖x - y‖²`
    rw [max_eq_right h]
    have hstep := hEν.lipschitzConstant_sub_smul_gradient_le hd hL γ
    rw [ENNReal.ofReal, lipschitzConstant_le_iff, lipschitzOnWith_univ] at hstep
    have hT := LipschitzWith.inner_sub_sub_le
      ((hRν.lipschitzWith_prox hR hνR hγ).comp hstep).norm_sub_le x y
    simp only [comp_apply, prox_sub_smul_gradient_eq_add_proximalGradientField, NNReal.coe_mul,
      Real.coe_toNNReal _ (inv_nonneg.2 (add_nonneg zero_le_one (mul_nonneg hγ.le hνR))),
      Real.coe_toNNReal _ ((abs_nonneg _).trans (le_max_left _ _))] at hT
    rw [show x + proximalGradientField γ E R x - (y + proximalGradientField γ E R y) =
      (proximalGradientField γ E R x - proximalGradientField γ E R y) + (x - y) by abel,
      inner_add_left, real_inner_self_eq_norm_sq] at hT
    rw [div_eq_inv_mul]
    linarith
  · -- the gradient estimate and strong monotonicity of `∇E`
    rw [max_eq_left h, real_inner_comm]
    have hg := inner_sub_proximalGradientField_sub_le_neg_mul_inner_gradient hR hγ
      (hEν.convexOn hνE) hd hL x y
    have hm := hEν.mul_norm_sub_sq_le_inner_gradient_sub (hd x) (hd y) (mem_univ x) (mem_univ y)
    rw [real_inner_comm] at hm
    nlinarith [mul_le_mul_of_nonneg_left hm
      (mul_nonneg hγ.le (by linarith : (0 : ℝ) ≤ 1 - γ * ℓ / 4))]

/-- **Exponential contraction under strong convexity**: under the hypotheses of
`isInfinitesimallyContractingOn_of_strongConvexOn`, any two trajectories on `[0, ∞)` satisfy
`‖x(t) - y(t)‖ ≤ e^{-c̄_γ t} ‖x(0) - y(0)‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.27 (iii),
equation (8.60). -/
@[blueprint "ctds:eq:proxgrad-exponential-contraction"
  (title := "Exponential contraction of the proximal gradient dynamics")
  (statement := /-- Under the hypotheses of \cref{ctds:thm:proximal-gradient-hierarchy:iii},
    any two trajectories $x, y$ on $[0, \infty)$ satisfy
    \[ \|x(t) - y(t)\| \le e^{-\bar c_\gamma(\nu_E, \nu_R, \ell) t} \|x(0) - y(0)\|,
      \qquad t \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.27~(iii), equation~(8.60). -/)
  (proof := /-- The dynamics are infinitesimally contracting on $X$ with rate $\bar c_\gamma$
    (\cref{ctds:thm:proximal-gradient-hierarchy:iii}), and the contraction bound
    (\cref{thm:continuousSystem-isInfinitesimallyContractingOn-isContractingOn}) on $[0, t]$
    gives the estimate. -/)]
theorem norm_sub_le_exp_mul_of_strongConvexOn {νE νR c : ℝ} {y : ℝ → X}
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hRν : StrongConvexOn (effectiveDomain R) νR fun x => (R x).toReal)
    (hνR : 0 ≤ νR)
    (hγ : 0 < γ)
    (hEν : StrongConvexOn univ νE E)
    (hνE : 0 ≤ νE)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 4)
    (hc : c = max (γ * (1 - γ * ℓ / 4) * νE) (1 - max |1 - γ * νE| |1 - γ * ℓ| / (1 + γ * νR)))
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hy : s.IsTrajectoryOn (fun _ => ()) y (Ici 0)) :
    ∀ t ∈ Ici (0 : ℝ), ‖x t - y t‖ ≤ Real.exp (-c * t) * ‖x 0 - y 0‖ := by
  intro t ht
  rcases (mem_Ici.1 ht).eq_or_lt with rfl | ht₀
  · simp
  -- infinitesimal contractivity with rate `c̄_γ`, and the contraction bound on `[0, t]`
  simpa using ContinuousSystem.IsInfinitesimallyContractingOn.isContractingOn
    (isInfinitesimallyContractingOn_of_strongConvexOn hF hR hRν hνR hγ hEν hνE hd hL hγℓ hc)
    0 t ht₀ x y (hx.mono Icc_subset_Ici_self)
    (hy.mono Icc_subset_Ici_self) (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) t
    (right_mem_Icc.2 ht₀.le)

end Hierarchy

/-! ## The proximal gradient iteration -/

section Iteration

variable {Y' : Type*} {s' : DiscreteSystem X Unit Y'} {ℓ : NNReal} {α : ℝ} {xstar : X}
  {x : ℕ → X}

/-- For `γℓ < 2` and `α_γ = 2/(4 - γℓ)`: `α_γ > 0`, `N_γ = id + α_γ⁻¹ F_γ` is nonexpansive with
fixed-point set `S`, and every trajectory of the proximal gradient iteration is one of the averaged
iteration of `N_γ` with relaxation `α_γ`. -/
private lemma averagedIteration_rescaling
    (hT : ∀ k x, s'.F k x () = x + proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 2)
    (hα : α = 2 / (4 - γ * ℓ))
    (hx : s'.IsTrajectory (fun _ => ()) x) :
    0 < α ∧ LipschitzWith 1 (fun y => y + α⁻¹ • proximalGradientField γ E R y) ∧
      fixedPoints (fun y => y + α⁻¹ • proximalGradientField γ E R y) =
        {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} ∧
      (DiscreteSystem.averagedIteration (fun y => y + α⁻¹ • proximalGradientField γ E R y)
        α).IsTrajectory (fun _ => ()) x := by
  have hα0 : 0 < α := hα ▸ div_pos two_pos (by linarith)
  refine ⟨hα0, lipschitzWith_one_add_smul_proximalGradientField hR hγ hE hd hL (by linarith) hα,
    fixedPoints_add_smul_proximalGradientField hR hγ
      (hE.subset (subset_univ _) hR.isConvex.convex_effectiveDomain) hd hα0.ne', fun k => ?_⟩
  -- `id + F_γ = (1 - α) id + α N_γ`
  rw [hx k, DiscreteSystem.vectorField_apply, hT]
  simp only [DiscreteSystem.averagedIteration, DiscreteSystem.vectorField_apply,
    DiscreteSystem.timeInvariant_F]
  exact congrFun (averaged_add_proximalGradientField hα0.ne') (x k)

/-- **Convergence of the proximal gradient iteration**: for `γℓ < 2`, if `E + R` has a minimizer,
every trajectory of `x(k + 1) = x(k) + F_γ(x(k))` converges to a minimizer.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.25 (ii). -/
@[blueprint "ctds:cor:proxgrad-iteration:ii"
  (title := "The proximal gradient iteration converges to a minimizer")
  (latexEnv := "corollary")
  (statement := /-- Under the hypotheses of \cref{ctds:eq:proxgrad-firm-residual}, let
    $\gamma\ell < 2$ and let $S$, the set of minimizers of $\mathcal{E} + R$, be nonempty.
    Every trajectory (\cref{def:discreteSystem-isTrajectory}) of the proximal gradient iteration
    $x(k + 1) = T_\gamma(x(k)) = x(k) + F_{\mathrm{prox},\gamma}(x(k))$ converges to some
    $x^\infty \in S$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~8.25~(ii). -/)
  (proof := /-- Since $0 \le \gamma\ell < 2$, the relaxation $\alpha_\gamma = 2/(4 - \gamma\ell)$
    lies in $(0, 1)$.  The iteration is the averaged iteration of $N_\gamma$
    (\cref{ctds:cor:proxgrad-iteration:i}) with relaxation $\alpha_\gamma$, $N_\gamma$ is
    nonexpansive
    (\cref{ctds:prop:proximal-gradient-basics:iii:nonexpansive}) with fixed-point set $S$
    (\cref{ctds:prop:proximal-gradient-basics:iii:fixed-points}), and
    \cref{ctds:thm:averaged-iteration:ii} applies. -/)]
theorem iteration_exists_isMinOn_tendsto
    (hT : ∀ k x, s'.F k x () = x + proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 2)
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar)
    (hx : s'.IsTrajectory (fun _ => ()) x) :
    ∃ xinf ∈ {y | IsMinOn (fun z => (E z : EReal) + R z) univ y}, Tendsto x atTop (𝓝 xinf) := by
  have hγℓ0 : 0 ≤ γ * ℓ := mul_nonneg hγ.le ℓ.coe_nonneg
  obtain ⟨hα0, hN, hfix, hxN⟩ := averagedIteration_rescaling hT hR hγ hE hd hL hγℓ rfl hx
  obtain ⟨xinf, hxinf, hlim⟩ := hxN.exists_mem_fixedPoints_tendsto hN
    (by rw [hfix]; exact ⟨xstar, hxstar⟩) hα0 ((div_lt_one (by linarith)).2 (by linarith))
  exact ⟨xinf, by rwa [hfix] at hxinf, hlim⟩

/-- **The distance to each minimizer does not increase** along the proximal gradient iteration,
for `γℓ < 2`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.25 (ii). -/
@[blueprint "ctds:cor:proxgrad-iteration:ii:antitone"
  (title := "The distance to each minimizer does not increase along the iteration")
  (latexEnv := "corollary")
  (statement := /-- Under the hypotheses of \cref{ctds:cor:proxgrad-iteration:i:nonexpansive},
    let $p$ minimize $\mathcal{E} + R$.  Along every trajectory of the proximal gradient
    iteration, $k \mapsto \|x(k) - p\|$ is nonincreasing.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~8.25~(ii). -/)
  (proof := /-- $p$ is a fixed point of the nonexpansive map $T_\gamma$
    (\cref{ctds:cor:proxgrad-iteration:i:nonexpansive},
    \cref{ctds:cor:proxgrad-iteration:i:fixed-points}), so
    $\|x(k + 1) - p\| = \|T_\gamma(x(k)) - T_\gamma(p)\| \le \|x(k) - p\|$. -/)]
theorem iteration_antitone_norm_sub {p : X}
    (hT : ∀ k x, s'.F k x () = x + proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 2)
    (hp : IsMinOn (fun y => (E y : EReal) + R y) univ p)
    (hx : s'.IsTrajectory (fun _ => ()) x) :
    Antitone (fun k => ‖x k - p‖) := by
  intro a b hab
  exact DiscreteSystem.IsTrajectoryOn.antitoneOn_norm_sub_of_lipschitzOnWith
    (T := fun y => y + proximalGradientField γ E R y) (C := univ) hT
    (lipschitzWith_one_add_proximalGradientField hR hγ hE hd hL hγℓ).lipschitzOnWith (mem_univ p)
    (mem_fixedPoints.1 (by
      rw [fixedPoints_add_proximalGradientField hR hγ
        (hE.subset (subset_univ _) hR.isConvex.convex_effectiveDomain) hd]
      exact hp))
    (hx.isTrajectoryOn _) (mapsTo_univ _ _) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- **Step-size decay of the proximal gradient iteration**: for `γℓ < 2`, `ℓ > 0` and
`α_γ = 2/(4 - γℓ)`, if `E + R` has a minimizer, every trajectory satisfies
`‖x(k + 1) - x(k)‖ ≤ 2α_γ dist(x(0), S) / √(1 + 4kα_γ(1 - α_γ))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.25 (ii),
equation (8.51). -/
@[blueprint "ctds:eq:proxgrad-iteration-residual"
  (title := "Step-size decay of the proximal gradient iteration")
  (latexEnv := "corollary")
  (statement := /-- Under the hypotheses of \cref{ctds:cor:proxgrad-iteration:ii}, let $\ell > 0$
    and $\alpha_\gamma = 2/(4 - \gamma\ell)$.  Every trajectory satisfies
    \[ \|x(k + 1) - x(k)\| \le
      \frac{2\alpha_\gamma \operatorname{dist}(x(0), S)}{\sqrt{1 + 4k\alpha_\gamma
      (1 - \alpha_\gamma)}}, \qquad k \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~8.25~(ii), equation~(8.51). -/)
  (proof := /-- The trajectory is one of the averaged iteration of $N_\gamma$ with relaxation
    $\alpha_\gamma$ (\cref{ctds:cor:proxgrad-iteration:i},
    \cref{ctds:cor:proxgrad-iteration:i:alpha}), and
    $x(k + 1) - x(k) = F_{\mathrm{prox},\gamma}(x(k)) = \alpha_\gamma (N_\gamma(x(k)) - x(k))$.
    The residual decay of the averaged iteration
    (\cref{ctds:thm:averaged-iteration:ii:residual-decay}), multiplied by $\alpha_\gamma$, gives
    the bound. -/)]
theorem iteration_norm_succ_sub_le {k : ℕ}
    (hT : ∀ k x, s'.F k x () = x + proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hℓ : 0 < ℓ)
    (hγℓ : γ * ℓ < 2)
    (hα : α = 2 / (4 - γ * ℓ))
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar)
    (hx : s'.IsTrajectory (fun _ => ()) x) :
    ‖x (k + 1) - x k‖ ≤
      2 * α * infDist (x 0) {y | IsMinOn (fun z => (E z : EReal) + R z) univ y} /
        √(1 + 4 * k * α * (1 - α)) := by
  have hα' := averagingFactor_mem_Ioo hγ (NNReal.coe_pos.2 hℓ) hγℓ hα
  obtain ⟨hα0, hN, hfix, hxN⟩ := averagedIteration_rescaling hT hR hγ hE hd hL hγℓ hα hx
  -- the residual decay of the averaged iteration, with `N_γ(y) - y = α⁻¹ F_γ(y)`
  have h := hxN.norm_apply_sub_le_two_mul_infDist_div_sqrt hN
    (by rw [hfix]; exact ⟨xstar, hxstar⟩) hα0.le hα'.2.le k
  rw [hfix, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hα0.le)] at h
  -- `x(k + 1) - x(k) = F_γ(x(k))`
  rw [hx k, DiscreteSystem.vectorField_apply, hT, add_sub_cancel_left]
  exact ((inv_mul_le_iff₀ hα0).1 h).trans_eq (by ring)

/-- **The distance to the minimizers is a weak Lyapunov function** of the proximal gradient
iteration, for `γℓ < 2`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.25 (iii). -/
@[blueprint "ctds:cor:proxgrad-iteration:iii"
  (title := "The distance to the minimizers is a weak Lyapunov function of the iteration")
  (latexEnv := "corollary")
  (statement := /-- Under the hypotheses of \cref{ctds:cor:proxgrad-iteration:ii},
    $V_S(x) = \operatorname{dist}(x, S)$ is a weak Lyapunov function for $S$ within $X$
    (\cref{ctds:sec:weakly-contracting:intro:weak-lyapunov:discrete}) for the proximal gradient
    iteration.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~8.25~(iii). -/)
  (proof := /-- $V_S$ is continuous, nonnegative, and vanishes exactly on the closed set $S$.  It
    does not increase along the iteration: for $p \in S$,
    $\|x(k + 1) - p\| \le \|x(k) - p\|$ (\cref{ctds:cor:proxgrad-iteration:ii:antitone}); take
    the infimum over $p$. -/)]
theorem iteration_isWeakLyapunovFunctionOn_infDist
    (hT : ∀ k x, s'.F k x () = x + proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 2)
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar) :
    s'.IsWeakLyapunovFunctionOn
      (fun y => infDist y {z | IsMinOn (fun w => (E w : EReal) + R w) univ z})
      {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} univ := by
  -- the distance to the fixed points of the nonexpansive map `T_γ`, which are the minimizers
  have hfix := fixedPoints_add_proximalGradientField hR hγ
    (hE.subset (subset_univ _) hR.isConvex.convex_effectiveDomain) hd
  have h := DiscreteSystem.isWeakLyapunovFunctionOn_infDist_of_lipschitzOnWith (s := s')
    (T := fun y => y + proximalGradientField γ E R y) (C := univ) hT
    (lipschitzWith_one_add_proximalGradientField hR hγ hE hd hL hγℓ).lipschitzOnWith
    (mem_univ xstar) (mem_fixedPoints.1 (by rw [hfix]; exact hxstar))
  rwa [sep_univ, show {z | IsFixedPt (fun y => y + proximalGradientField γ E R y) z} = _ from hfix]
    at h

/-- **The residual is a weak Lyapunov function** of the proximal gradient iteration, for
`γℓ < 2`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.25 (iii). -/
@[blueprint "ctds:cor:proxgrad-iteration:iii:residual"
  (title := "The residual is a weak Lyapunov function of the iteration")
  (latexEnv := "corollary")
  (statement := /-- Under the hypotheses of \cref{ctds:cor:proxgrad-iteration:ii}, the residual
    $V_{T_\gamma}(x) = \|T_\gamma(x) - x\| = \|F_{\mathrm{prox},\gamma}(x)\|$ is a weak
    Lyapunov function for $S$ within $X$
    (\cref{ctds:sec:weakly-contracting:intro:weak-lyapunov:discrete}) for the proximal gradient
    iteration.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~8.25~(iii). -/)
  (proof := /-- The residual of the nonexpansive map $T_\gamma$
    (\cref{ctds:cor:proxgrad-iteration:i:nonexpansive}) is continuous and vanishes exactly on
    $E_{T_\gamma} = S$ (\cref{ctds:cor:proxgrad-iteration:i:fixed-points}).  It does not increase
    along the iteration: $\|T_\gamma(x(k + 1)) - x(k + 1)\| = \|T_\gamma(T_\gamma(x(k))) -
    T_\gamma(x(k))\| \le \|T_\gamma(x(k)) - x(k)\|$. -/)]
theorem iteration_isWeakLyapunovFunctionOn_norm_proximalGradientField
    (hT : ∀ k x, s'.F k x () = x + proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 2) :
    s'.IsWeakLyapunovFunctionOn (fun y => ‖proximalGradientField γ E R y‖)
      {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} univ := by
  refine ⟨(lipschitzWith_proximalGradientField hR hγ hL).continuous.norm.continuousOn,
    fun _ _ => norm_nonneg _, ?_, fun k₀ k₁ y hy hyC => ?_⟩
  · -- the zeros of `F_γ` are the minimizers
    simpa only [sep_univ, norm_eq_zero] using setOf_proximalGradientField_eq_zero hR hγ hE hd
  · -- the residual `‖T_γ(y) - y‖ = ‖F_γ(y)‖` of the nonexpansive `T_γ` does not increase
    simpa only [add_sub_cancel_left] using
      DiscreteSystem.IsTrajectoryOn.antitoneOn_norm_apply_sub_of_lipschitzOnWith
        (T := fun y => y + proximalGradientField γ E R y) hT
        (lipschitzWith_one_add_proximalGradientField hR hγ hE hd hL hγℓ).lipschitzOnWith hy hyC

/-- **The distance to the minimizers tends to zero** along the proximal gradient iteration, for
`γℓ < 2`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.25 (iii). -/
@[blueprint "ctds:cor:proxgrad-iteration:iii:tendsto-distance"
  (title := "The distance to the minimizers tends to zero along the iteration")
  (latexEnv := "corollary")
  (statement := /-- Under the hypotheses of \cref{ctds:cor:proxgrad-iteration:ii}, every
    trajectory of the proximal gradient iteration satisfies $\operatorname{dist}(x(k), S) \to 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~8.25~(iii). -/)
  (proof := /-- $0 \le \operatorname{dist}(x(k), S) \le \|x(k) - x^\infty\| \to 0$
    (\cref{ctds:cor:proxgrad-iteration:ii}). -/)]
theorem iteration_tendsto_infDist
    (hT : ∀ k x, s'.F k x () = x + proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 2)
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar)
    (hx : s'.IsTrajectory (fun _ => ()) x) :
    Tendsto (fun k => infDist (x k) {y | IsMinOn (fun z => (E z : EReal) + R z) univ y}) atTop
      (𝓝 0) := by
  obtain ⟨xinf, hxinf, hlim⟩ := iteration_exists_isMinOn_tendsto hT hR hγ hE hd hL hγℓ hxstar hx
  exact squeeze_zero (fun _ => infDist_nonneg) (fun _ => infDist_le_dist_of_mem hxinf)
    (tendsto_iff_dist_tendsto_zero.1 hlim)

/-- **The residual tends to zero** along the proximal gradient iteration, for `γℓ < 2`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.25 (iii). -/
@[blueprint "ctds:cor:proxgrad-iteration:iii:tendsto-residual"
  (title := "The residual tends to zero along the iteration")
  (latexEnv := "corollary")
  (statement := /-- Under the hypotheses of \cref{ctds:cor:proxgrad-iteration:ii}, every
    trajectory of the proximal gradient iteration satisfies
    $\|F_{\mathrm{prox},\gamma}(x(k))\| \to 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~8.25~(iii). -/)
  (proof := /-- The residual is continuous and vanishes at the limit $x^\infty \in S$
    (\cref{ctds:cor:proxgrad-iteration:ii}). -/)]
theorem iteration_tendsto_norm_proximalGradientField
    (hT : ∀ k x, s'.F k x () = x + proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 2)
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar)
    (hx : s'.IsTrajectory (fun _ => ()) x) :
    Tendsto (fun k => ‖proximalGradientField γ E R (x k)‖) atTop (𝓝 0) := by
  obtain ⟨xinf, hxinf, hlim⟩ := iteration_exists_isMinOn_tendsto hT hR hγ hE hd hL hγℓ hxstar hx
  have h := (((lipschitzWith_proximalGradientField hR hγ hL).continuous.tendsto xinf).comp
    hlim).norm
  -- the residual vanishes at the limit `x∞ ∈ S`
  have hFx : proximalGradientField γ E R xinf = 0 :=
    (setOf_proximalGradientField_eq_zero hR hγ hE hd).superset hxinf
  rwa [hFx, norm_zero] at h

/-- Under the error bound `σ dist(y, S) ≤ ‖F_γ(y)‖` on `K = {dist(·, S) ≤ r}`, `N_γ` satisfies the
linear error bound with constant `σ/α_γ` on `K`, a trajectory of the iteration starting in `K`
stays in `K`, and `q = √(1 - α_γ(1 - α_γ)(σ/α_γ)²)`. -/
private lemma iteration_errorBound {σ r q : ℝ}
    (hT : ∀ k x, s'.F k x () = x + proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hγℓ : γ * ℓ < 2)
    (hα0 : 0 < α)
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar)
    (hq : q = √(1 - (1 - α) * σ ^ 2 / α))
    (hbound : ∀ y, infDist y {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} ≤ r →
      σ * infDist y {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} ≤
        ‖proximalGradientField γ E R y‖)
    (hx : s'.IsTrajectory (fun _ => ()) x)
    (hx₀ : infDist (x 0) {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} ≤ r) :
    (∀ y ∈ {y | infDist y {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} ≤ r},
      σ / α * infDist y (fixedPoints fun y => y + α⁻¹ • proximalGradientField γ E R y) ≤
        ‖y + α⁻¹ • proximalGradientField γ E R y - y‖) ∧
      (∀ k, x k ∈ {y | infDist y {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} ≤ r}) ∧
      q = √(1 - α * (1 - α) * (σ / α) ^ 2) := by
  -- `‖N_γ(y) - y‖ = α⁻¹ ‖F_γ(y)‖`, as for the dynamics
  refine ⟨fun y hy => mul_infDist_fixedPoints_le hR hγ hE hd hα0 (hbound y hy), fun k => ?_, ?_⟩
  · -- `dist(x(k), S) ≤ dist(x(0), S) ≤ r`: the distance does not increase
    exact ((iteration_isWeakLyapunovFunctionOn_infDist hT hR hγ hE hd hL hγℓ hxstar).antitoneOn
      0 k x (hx.isTrajectoryOn _) (mapsTo_univ _ _) ⟨le_rfl, k.zero_le⟩ ⟨k.zero_le, le_rfl⟩
      k.zero_le).trans hx₀
  · rw [hq]
    congr 2
    field_simp

/-- **Geometric decay of the distance under an error bound**: for `γℓ < 2`, `ℓ > 0` and
`α_γ = 2/(4 - γℓ)`, if `σ dist(y, S) ≤ ‖F_γ(y)‖` whenever `dist(y, S) ≤ r`, `σ ≥ 0`, then every
trajectory of the iteration with `dist(x(0), S) ≤ r` satisfies `dist(x(k), S) ≤ q^k dist(x(0), S)`
with `q = √(1 - (1 - α_γ)σ²/α_γ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.25 (iv),
equation (8.52). -/
@[blueprint "ctds:cor:proxgrad-iteration:iv"
  (title := "Error bounds give geometric decay along the iteration")
  (latexEnv := "corollary")
  (statement := /-- Under the hypotheses of \cref{ctds:cor:proxgrad-iteration:ii}, let $\ell > 0$,
    $\alpha_\gamma = 2/(4 - \gamma\ell)$, $\sigma \ge 0$, $r \in \mathbb{R}$,
    $q = \sqrt{1 - (1 - \alpha_\gamma)\sigma^2/\alpha_\gamma}$, and assume the error bound
    $\sigma \operatorname{dist}(y, S) \le \|F_{\mathrm{prox},\gamma}(y)\|$ whenever
    $\operatorname{dist}(y, S) \le r$.  Every trajectory with $\operatorname{dist}(x(0), S) \le r$
    satisfies
    \[ \operatorname{dist}(x(k), S) \le q^k \operatorname{dist}(x(0), S), \qquad k \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~8.25~(iv), equation~(8.52). -/)
  (proof := /-- $V_S$ does not increase along the iteration
    (\cref{ctds:cor:proxgrad-iteration:iii}), so the trajectory stays in
    $K = \{\operatorname{dist}(\cdot, S) \le r\}$.  On $K$ the error bound is the linear error
    bound of $N_\gamma$ with constant $\sigma/\alpha_\gamma$, as $\|N_\gamma(y) - y\| =
    \alpha_\gamma^{-1} \|F_{\mathrm{prox},\gamma}(y)\|$.  The trajectory is one of the averaged
    iteration of $N_\gamma$ with relaxation $\alpha_\gamma$
    (\cref{ctds:cor:proxgrad-iteration:i}, \cref{ctds:cor:proxgrad-iteration:i:alpha}), and
    \cref{ctds:thm:averaged-iteration:iv}, which uses
    the error bound only at the points of the trajectory, gives the factor
    $\sqrt{1 - \alpha_\gamma(1 - \alpha_\gamma)(\sigma/\alpha_\gamma)^2} = q$. -/)]
theorem iteration_infDist_le_pow {σ r q : ℝ}
    (hT : ∀ k x, s'.F k x () = x + proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hℓ : 0 < ℓ)
    (hγℓ : γ * ℓ < 2)
    (hα : α = 2 / (4 - γ * ℓ))
    (hσ : 0 ≤ σ)
    (hq : q = √(1 - (1 - α) * σ ^ 2 / α))
    (hbound : ∀ y, infDist y {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} ≤ r →
      σ * infDist y {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} ≤
        ‖proximalGradientField γ E R y‖)
    (hx : s'.IsTrajectory (fun _ => ()) x)
    (hx₀ : infDist (x 0) {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} ≤ r)
    (k : ℕ) :
    infDist (x k) {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} ≤
      q ^ k * infDist (x 0) {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} := by
  rcases {z | IsMinOn (fun w => (E w : EReal) + R w) univ z}.eq_empty_or_nonempty with
    hS | ⟨xstar, hxstar⟩
  · simp [hS]
  have hα' := averagingFactor_mem_Ioo hγ (NNReal.coe_pos.2 hℓ) hγℓ hα
  obtain ⟨hα0, hN, hfix, hxN⟩ := averagedIteration_rescaling hT hR hγ hE hd hL hγℓ hα hx
  obtain ⟨hbound', hxK, hq'⟩ :=
    iteration_errorBound hT hR hγ hE hd hL hγℓ hα0 hxstar hq hbound hx hx₀
  have h := hxN.infDist_fixedPoints_le_pow hN hα0.le hα'.2.le (div_nonneg hσ hα0.le) hbound'
    hxK k
  rwa [hfix, ← hq'] at h

/-- **Geometric convergence to the limit under an error bound**: under the hypotheses of
`iteration_infDist_le_pow`, if `x(k) → x∞`, then `‖x(k) - x∞‖ ≤ 2 q^k dist(x(0), S)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.25 (iv),
equation (8.52). -/
@[blueprint "ctds:cor:proxgrad-iteration:iv:limit"
  (title := "Error bounds give geometric convergence of the iteration to the limit")
  (latexEnv := "corollary")
  (statement := /-- Under the hypotheses of \cref{ctds:cor:proxgrad-iteration:iv}, if
    $x(k) \to x^\infty$, then
    $\|x(k) - x^\infty\| \le 2 q^k \operatorname{dist}(x(0), S)$ for $k \ge 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~8.25~(iv), equation~(8.52). -/)
  (proof := /-- As in \cref{ctds:cor:proxgrad-iteration:iv}, from
    \cref{ctds:thm:averaged-iteration:iv:limit} for the averaged iteration of $N_\gamma$. -/)]
theorem iteration_norm_sub_le_two_mul_pow {σ r q : ℝ} {xinf : X}
    (hT : ∀ k x, s'.F k x () = x + proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hℓ : 0 < ℓ)
    (hγℓ : γ * ℓ < 2)
    (hα : α = 2 / (4 - γ * ℓ))
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar)
    (hσ : 0 ≤ σ)
    (hq : q = √(1 - (1 - α) * σ ^ 2 / α))
    (hbound : ∀ y, infDist y {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} ≤ r →
      σ * infDist y {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} ≤
        ‖proximalGradientField γ E R y‖)
    (hx : s'.IsTrajectory (fun _ => ()) x)
    (hx₀ : infDist (x 0) {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} ≤ r)
    (hlim : Tendsto x atTop (𝓝 xinf))
    (k : ℕ) :
    ‖x k - xinf‖ ≤
      2 * q ^ k * infDist (x 0) {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} := by
  have hα' := averagingFactor_mem_Ioo hγ (NNReal.coe_pos.2 hℓ) hγℓ hα
  obtain ⟨hα0, hN, hfix, hxN⟩ := averagedIteration_rescaling hT hR hγ hE hd hL hγℓ hα hx
  obtain ⟨hbound', hxK, hq'⟩ :=
    iteration_errorBound hT hR hγ hE hd hL hγℓ hα0 hxstar hq hbound hx hx₀
  have h := hxN.norm_sub_le_two_mul_pow hN (by rw [hfix]; exact ⟨xstar, hxstar⟩) hα0.le hα'.2.le
    (div_nonneg hσ hα0.le) hbound' hxK hlim k
  rwa [hfix, ← hq'] at h

/-- **Geometric decay of the residual under an error bound**: under the hypotheses of
`iteration_infDist_le_pow`, `‖F_γ(x(k))‖ ≤ 2α_γ q^k dist(x(0), S)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.25 (iv),
equation (8.52). -/
@[blueprint "ctds:cor:proxgrad-iteration:iv:residual"
  (title := "Error bounds give geometric decay of the residual of the iteration")
  (latexEnv := "corollary")
  (statement := /-- Under the hypotheses of \cref{ctds:cor:proxgrad-iteration:iv},
    $\|F_{\mathrm{prox},\gamma}(x(k))\| \le 2\alpha_\gamma q^k \operatorname{dist}(x(0), S)$ for
    $k \ge 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~8.25~(iv), equation~(8.52). -/)
  (proof := /-- As in \cref{ctds:cor:proxgrad-iteration:iv}, from
    \cref{ctds:thm:averaged-iteration:iv:residual} for the averaged iteration of $N_\gamma$,
    multiplied by $\alpha_\gamma$. -/)]
theorem iteration_norm_proximalGradientField_le_two_mul_pow {σ r q : ℝ}
    (hT : ∀ k x, s'.F k x () = x + proximalGradientField γ E R x)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (hℓ : 0 < ℓ)
    (hγℓ : γ * ℓ < 2)
    (hα : α = 2 / (4 - γ * ℓ))
    (hxstar : IsMinOn (fun y => (E y : EReal) + R y) univ xstar)
    (hσ : 0 ≤ σ)
    (hq : q = √(1 - (1 - α) * σ ^ 2 / α))
    (hbound : ∀ y, infDist y {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} ≤ r →
      σ * infDist y {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} ≤
        ‖proximalGradientField γ E R y‖)
    (hx : s'.IsTrajectory (fun _ => ()) x)
    (hx₀ : infDist (x 0) {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} ≤ r)
    (k : ℕ) :
    ‖proximalGradientField γ E R (x k)‖ ≤
      2 * α * q ^ k * infDist (x 0) {z | IsMinOn (fun w => (E w : EReal) + R w) univ z} := by
  have hα' := averagingFactor_mem_Ioo hγ (NNReal.coe_pos.2 hℓ) hγℓ hα
  obtain ⟨hα0, hN, hfix, hxN⟩ := averagedIteration_rescaling hT hR hγ hE hd hL hγℓ hα hx
  obtain ⟨hbound', hxK, hq'⟩ :=
    iteration_errorBound hT hR hγ hE hd hL hγℓ hα0 hxstar hq hbound hx hx₀
  -- the residual decay of the averaged iteration, with `N_γ(y) - y = α⁻¹ F_γ(y)`
  have h := hxN.norm_apply_sub_le_two_mul_pow hN (by rw [hfix]; exact ⟨xstar, hxstar⟩) hα0.le
    hα'.2.le (div_nonneg hσ hα0.le) hbound' hxK k
  rw [hfix, ← hq', add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hα0.le)] at h
  exact ((inv_mul_le_iff₀ hα0).1 h).trans_eq (by ring)

end Iteration

end ProximalGradient
