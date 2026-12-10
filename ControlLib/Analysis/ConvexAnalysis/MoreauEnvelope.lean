/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Analysis.ConvexAnalysis.Prox
public import ControlLib.Analysis.SpecialFunctions.Saturation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Group.Measure
public import Architect
import ControlLib.Analysis.FrechetDerivative
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Data.EReal.BigOperators

/-!
# `Analysis.ConvexAnalysis.MoreauEnvelope` — the Moreau envelope

For `γ > 0` and `R : X → EReal`, the *Moreau envelope* of `γR` is the optimal value of the
proximal problem,

    M_{γR}(v) = min_y R(y) + ‖y - v‖² / (2γ) = R(prox v) + ‖prox v - v‖² / (2γ).

For closed, convex, proper `R` it is a convex, continuously differentiable smoothing of `R`, with
gradient `(v - prox v)/γ`.  Like `prox`, `moreauEnvelope` is total: it is the real part of an
infimum in the extended reals, a value that the existence of the proximal point makes the
minimum.

## Main definitions

* `moreauEnvelope γ R` — the Moreau envelope `M_{γR}`.

## Main results

* `moreauEnvelope_eq` — the minimum is attained at the proximal point.
* `hasGradientAt_moreauEnvelope`, `contDiff_moreauEnvelope`, `convexOn_moreauEnvelope`,
  `moreauEnvelope_le_add_inner_add` — the envelope is convex and `C¹`, with gradient
  `(v - prox v)/γ`, and lies below its tangent paraboloids of curvature `1/γ`.
* `mul_norm_gradient_moreauEnvelope_sub_sq_le`, `lipschitzWith_gradient_moreauEnvelope` — the
  gradient is `γ`-cocoercive, hence `1/γ`-Lipschitz.
* `ae_differentiableAt_prox`, `isSelfAdjoint_fderiv_prox`, `zero_le_fderiv_prox`,
  `fderiv_prox_le_one`, `hasFDerivAt_gradient_moreauEnvelope` — almost everywhere the proximal
  operator is differentiable, with a symmetric Jacobian between `0` and `I`, and the gradient of
  the envelope has Jacobian `γ⁻¹ (I - D prox)`.
* `continuous_toReal_comp_prox` — `v ↦ R(prox v)` is continuous.
* `prox_separable_apply`, `moreauEnvelope_separable` — separable functions have blockwise
  proximal operators and additive envelopes.
* The catalog of proximal operators and envelopes: linear functions, `‖·‖² / 2`, indicator
  functions, `λ‖·‖₁` (soft thresholding, Huber) and `λ‖·‖` (block soft thresholding).
-/

@[expose] public section

open Set Filter Metric MeasureTheory
open scoped RealInnerProductSpace Gradient

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

-- Port: `../predictiveCoding/Research/Foundations/Convex/MoreauEnvelope.lean`, `moreauEnvelope`
-- (line 49); identical encoding.
/-- The **Moreau envelope** of `γR`: the optimal value `min_y R(y) + ‖y - v‖² / (2γ)` of the
proximal problem, as a real number.  It is the real part of the infimum over `y` in the extended
reals; for closed convex proper `R` and `γ > 0` the infimum is attained at `prox γ R v` and finite
(`moreauEnvelope_eq`).

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (8.33). -/
@[blueprint "ctds:eq:Moreau-envelope"
  (title := "Moreau envelope")
  (statement := /-- For $\gamma > 0$ and $R : X \to \mathbb{R} \cup \{+\infty\}$, the
    \emph{Moreau envelope} of $R$ is the function $M_{\gamma R} : X \to \mathbb{R}$,
    \[ M_{\gamma R}(v) = \min_{y \in X} \Bigl\{ R(y) + \frac{1}{2\gamma} \|y - v\|^2 \Bigr\}. \]
    It is defined here as the real part of the infimum, for every $R : X \to [-\infty, +\infty]$
    and every real $\gamma$; for $R$ proper, lower semicontinuous and convex and $\gamma > 0$ the
    infimum is a finite minimum (\cref{ctds:eq:Moreau-envelope:prox}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(8.33). -/)]
noncomputable def moreauEnvelope (γ : ℝ) (R : X → EReal) (v : X) : ℝ :=
  (⨅ y, R y + ((‖y - v‖ ^ 2 / (2 * γ) : ℝ) : EReal)).toReal

variable {R : X → EReal} {γ : ℝ}

section Envelope

variable [FiniteDimensional ℝ X]

/-- The minimality of the proximal point, in real terms, against any `y ∈ dom R`. -/
private lemma objective_prox_le (hR : IsClosedConvexProper R) (hγ : 0 < γ) (v : X) {y : X}
    (hy : y ∈ effectiveDomain R) :
    (R (prox γ R v)).toReal + ‖prox γ R v - v‖ ^ 2 / (2 * γ) ≤
      (R y).toReal + ‖y - v‖ ^ 2 / (2 * γ) := by
  have h := isMinOn_univ_iff.1 (isMinOn_prox hR hγ v) y
  beta_reduce at h
  rwa [← hR.isProper.coe_toReal (prox_mem hR hγ v), ← hR.isProper.coe_toReal hy, ← EReal.coe_add,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at h

-- Port: PC `MoreauEnvelope.lean`, `moreauEnvelope_eq` (line 708); proof as-is: the infimum is
-- below the objective at `prox γ R v` and above it by `isMinOn_prox`.
/-- **The envelope is attained at the proximal point**:
`M_{γR}(v) = R(prox v) + ‖prox v - v‖² / (2γ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (8.33). -/
@[blueprint "ctds:eq:Moreau-envelope:prox"
  (title := "The Moreau envelope is attained at the proximal point")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space,
    $R : X \to \mathbb{R} \cup \{+\infty\}$ proper, lower semicontinuous and convex, and
    $\gamma > 0$.  Then, for every $v \in X$ (\cref{ctds:eq:Moreau-envelope}),
    \[ M_{\gamma R}(v) = R\bigl(\operatorname{prox}_{\gamma R}(v)\bigr)
      + \frac{1}{2\gamma} \bigl\|\operatorname{prox}_{\gamma R}(v) - v\bigr\|^2, \]
    and both terms are finite.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(8.33). -/)
  (proof := /-- The proximal point minimizes $y \mapsto R(y) + \|y - v\|^2 / (2\gamma)$ and lies
    in $\operatorname{dom} R$, so the infimum is the value there, which is finite. -/)]
theorem moreauEnvelope_eq (hR : IsClosedConvexProper R) (hγ : 0 < γ) (v : X) :
    moreauEnvelope γ R v = (R (prox γ R v)).toReal + ‖prox γ R v - v‖ ^ 2 / (2 * γ) := by
  rw [moreauEnvelope, le_antisymm (iInf_le _ (prox γ R v))
      (le_iInf fun y => isMinOn_univ_iff.1 (isMinOn_prox hR hγ v) y),
    EReal.toReal_add (prox_mem hR hγ v).ne (hR.isProper.bot_lt _).ne' (EReal.coe_ne_top _)
      (EReal.coe_ne_bot _), EReal.toReal_coe]

/-- The upper bound: the objective defining `M(w)` evaluated at `prox v`. -/
private lemma moreauEnvelope_le_of_prox (hR : IsClosedConvexProper R) (hγ : 0 < γ) (v w : X) :
    moreauEnvelope γ R w ≤
      moreauEnvelope γ R v + ⟪γ⁻¹ • (v - prox γ R v), w - v⟫ + ‖w - v‖ ^ 2 / (2 * γ) := by
  rw [moreauEnvelope_eq hR hγ, moreauEnvelope_eq hR hγ]
  refine (objective_prox_le hR hγ w (prox_mem hR hγ v)).trans (le_of_eq ?_)
  rw [show prox γ R v - w = (prox γ R v - v) - (w - v) by abel, norm_sub_sq_real,
    real_inner_smul_left, ← neg_sub (prox γ R v) v, inner_neg_left]
  field_simp
  ring

/-- The lower bound: the subgradient inequality at `prox v`, minimized over `y`. -/
private lemma le_moreauEnvelope_of_prox (hR : IsClosedConvexProper R) (hγ : 0 < γ) (v w : X) :
    moreauEnvelope γ R v + ⟪γ⁻¹ • (v - prox γ R v), w - v⟫ ≤ moreauEnvelope γ R w := by
  rw [moreauEnvelope_eq hR hγ, moreauEnvelope_eq hR hγ]
  set p := prox γ R v
  set q := prox γ R w
  -- the subgradient `(v - p)/γ ∈ ∂R(p)`, tested at `q`
  have hs := (eq_prox_iff hR hγ).1 (rfl : p = prox γ R v) q
  rw [← hR.isProper.coe_toReal (prox_mem hR hγ v), ← hR.isProper.coe_toReal (prox_mem hR hγ w),
    ← EReal.coe_add, EReal.coe_le_coe_iff, show q - p = (q - w) + (w - v) + (v - p) by abel,
    real_inner_smul_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq] at hs
  -- the gap is `‖(q - w) + (v - p)‖² / (2γ) ≥ 0`
  have hsq : 0 ≤ ‖(q - w) + (v - p)‖ ^ 2 / (2 * γ) := by positivity
  rw [norm_add_sq_real, real_inner_comm] at hsq
  rw [real_inner_smul_left, norm_sub_rev p v]
  linear_combination hs + hsq

-- Port: PC `MoreauEnvelope.lean`, `hasGradientAt_moreauEnvelope` (line 720).  PC bounds both
-- sides through `prox (v + h)` and nonexpansivity; here the upper bound evaluates the objective
-- at `prox v` and the lower bound uses the subgradient `(v - prox v)/γ` (as in the sketch), which
-- squeeze `M (v + h) - M v - ⟪(v - prox v)/γ, h⟫` between `0` and `‖h‖² / (2γ)`.
/-- **Gradient of the Moreau envelope**: `∇M_{γR}(v) = (v - prox v)/γ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 8.22 (i),
equation (8.34). -/
@[blueprint "ctds:eq:Moreau-gradient"
  (title := "Gradient of the Moreau envelope")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space,
    $R : X \to \mathbb{R} \cup \{+\infty\}$ proper, lower semicontinuous and convex, and
    $\gamma > 0$.  Then $M_{\gamma R}$ (\cref{ctds:eq:Moreau-envelope}) is differentiable at
    every $v \in X$, with
    \[ \nabla M_{\gamma R}(v)
      = \frac{1}{\gamma}\bigl(v - \operatorname{prox}_{\gamma R}(v)\bigr). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~8.22~(i), equation~(8.34). -/)
  (proof := /-- Let $z = \operatorname{prox}_{\gamma R}(v)$ and $s = (v - z)/\gamma$, so that
    $s \in \partial R(z)$ by the proximal optimality condition, and
    $M_{\gamma R}(v) = R(z) + \frac{\gamma}{2}\|s\|^2$ (\cref{ctds:eq:Moreau-envelope:prox}).
    Upper bound: evaluating the objective at $w$ in $y = z$ gives
    $M_{\gamma R}(w) \le M_{\gamma R}(v) + \langle s, w - v \rangle + \|w - v\|^2 / (2\gamma)$,
    since $\|z - w\|^2 - \|z - v\|^2 = 2\langle z - v, v - w \rangle + \|v - w\|^2$.  Lower
    bound: the subgradient inequality $R(y) \ge R(z) + \langle s, y - z \rangle$ bounds the
    objective at $w$ below by $R(z) + \langle s, y - z \rangle + \|y - w\|^2 / (2\gamma)$, whose
    minimum over $y$, attained at $y = w - \gamma s$, gives
    $M_{\gamma R}(w) \ge M_{\gamma R}(v) + \langle s, w - v \rangle$.  The two bounds squeeze
    $M_{\gamma R}(w) - M_{\gamma R}(v) - \langle s, w - v \rangle$ between $0$ and
    $\|w - v\|^2 / (2\gamma)$. -/)]
theorem hasGradientAt_moreauEnvelope (hR : IsClosedConvexProper R) (hγ : 0 < γ) (v : X) :
    HasGradientAt (moreauEnvelope γ R) (γ⁻¹ • (v - prox γ R v)) v := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO ?_ (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  refine Asymptotics.IsBigO.of_bound (1 / (2 * γ)) (Eventually.of_forall fun h => ?_)
  rw [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs, norm_pow, norm_norm, abs_le,
    one_div_mul_eq_div]
  have hup := moreauEnvelope_le_of_prox hR hγ v (v + h)
  have hlow := le_moreauEnvelope_of_prox hR hγ v (v + h)
  rw [add_sub_cancel_left] at hup hlow
  have : 0 ≤ ‖h‖ ^ 2 / (2 * γ) := by positivity
  constructor <;> linarith

-- Port: PC `MoreauEnvelope.lean`, `contDiff_moreauEnvelope` (line 766); proof as-is: the
-- gradient `v ↦ γ⁻¹ • (v - prox v)` is continuous because `prox` is nonexpansive.
/-- **The Moreau envelope is continuously differentiable.**

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 8.22 (i). -/
@[blueprint "ctds:lemma:Moreau-envelope:i:contDiff"
  (title := "The Moreau envelope is continuously differentiable")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of \cref{ctds:eq:Moreau-gradient}, $M_{\gamma R}$ is
    continuously differentiable.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~8.22~(i). -/)
  (proof := /-- The gradient $v \mapsto (v - \operatorname{prox}_{\gamma R}(v))/\gamma$
    (\cref{ctds:eq:Moreau-gradient}) is continuous, because the proximal operator is
    nonexpansive. -/)]
theorem contDiff_moreauEnvelope (hR : IsClosedConvexProper R) (hγ : 0 < γ) :
    ContDiff ℝ 1 (moreauEnvelope γ R) := by
  have hd : ∀ v, HasFDerivAt (moreauEnvelope γ R)
      (InnerProductSpace.toDual ℝ X (γ⁻¹ • (v - prox γ R v))) v :=
    fun v => (hasGradientAt_moreauEnvelope hR hγ v).hasFDerivAt
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun v => (hd v).differentiableAt, ?_⟩
  rw [show fderiv ℝ (moreauEnvelope γ R) =
      fun v => InnerProductSpace.toDual ℝ X (γ⁻¹ • (v - prox γ R v)) from
    funext fun v => (hd v).fderiv]
  exact (InnerProductSpace.toDual ℝ X).continuous.comp
    (continuous_const.smul (continuous_id.sub (lipschitzWith_prox hR hγ).continuous))

-- Port: PC `MoreauEnvelope.lean`, `convexOn_moreauEnvelope` (line 829).  PC derives it from the
-- monotone gradient; the lower bound in the proof of `hasGradientAt_moreauEnvelope` (the envelope
-- lies above its tangent planes) gives it directly.
/-- **The Moreau envelope is convex.**

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 8.22 (i). -/
@[blueprint "ctds:lemma:Moreau-envelope:i:convex"
  (title := "The Moreau envelope is convex")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of \cref{ctds:eq:Moreau-gradient}, $M_{\gamma R}$ is
    convex.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~8.22~(i). -/)
  (proof := /-- The lower bound in the proof of \cref{ctds:eq:Moreau-gradient} says
    $M_{\gamma R}(w) \ge M_{\gamma R}(v) + \langle \nabla M_{\gamma R}(v), w - v \rangle$ for all
    $v, w$: the function lies above each of its tangent affine functions, so it is convex. -/)]
theorem convexOn_moreauEnvelope (hR : IsClosedConvexProper R) (hγ : 0 < γ) :
    ConvexOn ℝ univ (moreauEnvelope γ R) := by
  have hd := hasGradientAt_moreauEnvelope hR hγ
  rw [← strongConvexOn_zero, strongConvexOn_iff_add_inner_gradient_add_le convex_univ
    fun v _ => (hd v).differentiableAt]
  intro v _ w _
  rw [(hd v).gradient, zero_div, zero_mul, add_zero]
  exact le_moreauEnvelope_of_prox hR hγ v w

-- Port: PC `MoreauEnvelope.lean`, `moreauEnvelope_le_add_inner_add` (line 841).  PC derives it
-- from the descent lemma for the `1/γ`-Lipschitz gradient; the upper bound in the proof of
-- `hasGradientAt_moreauEnvelope` gives it directly.
/-- **Upper bound**: `M(w) ≤ M(v) + ⟪∇M(v), w - v⟫ + ‖w - v‖² / (2γ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 8.22 (i). -/
@[blueprint "ctds:lemma:Moreau-envelope:i:upper-bound"
  (title := "Quadratic upper bound for the Moreau envelope")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of \cref{ctds:eq:Moreau-gradient}, for all
    $v, w \in X$,
    \[ M_{\gamma R}(w) \le M_{\gamma R}(v) + \langle \nabla M_{\gamma R}(v), w - v \rangle
      + \frac{1}{2\gamma} \|w - v\|^2. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~8.22~(i). -/)
  (proof := /-- This is the upper bound in the proof of \cref{ctds:eq:Moreau-gradient}: evaluate
    the objective defining $M_{\gamma R}(w)$ at $y = \operatorname{prox}_{\gamma R}(v)$ and
    expand the square. -/)]
theorem moreauEnvelope_le_add_inner_add (hR : IsClosedConvexProper R) (hγ : 0 < γ) (v w : X) :
    moreauEnvelope γ R w ≤
      moreauEnvelope γ R v + ⟪∇ (moreauEnvelope γ R) v, w - v⟫ + ‖w - v‖ ^ 2 / (2 * γ) := by
  rw [(hasGradientAt_moreauEnvelope hR hγ v).gradient]
  exact moreauEnvelope_le_of_prox hR hγ v w

-- Port: PC `MoreauEnvelope.lean`, `cocoerciveWith_gradient_moreauEnvelope` (line 798); restated
-- as the inequality (no `CocoerciveWith`).  Proof as-is: `∇M = γ⁻¹ (id - prox)` and `id - prox`
-- is firmly nonexpansive because `prox` is.
/-- **The gradient of the Moreau envelope is `γ`-cocoercive**:
`γ ‖∇M(v) - ∇M(w)‖² ≤ ⟪∇M(v) - ∇M(w), v - w⟫`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 8.22 (ii). -/
@[blueprint "ctds:lemma:Moreau-envelope:ii"
  (title := "The gradient of the Moreau envelope is cocoercive")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of \cref{ctds:eq:Moreau-gradient}, $\nabla M_{\gamma R}$
    is $\gamma$-cocoercive: for all $v, w \in X$,
    \[ \bigl\langle \nabla M_{\gamma R}(v) - \nabla M_{\gamma R}(w), v - w \bigr\rangle
      \ge \gamma \bigl\|\nabla M_{\gamma R}(v) - \nabla M_{\gamma R}(w)\bigr\|^2. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~8.22~(ii). -/)
  (proof := /-- Let $p, q$ be the proximal points of $v, w$ and $s_v = (v - p)/\gamma$,
    $s_w = (w - q)/\gamma$ the gradients (\cref{ctds:eq:Moreau-gradient}), so that
    $\gamma (s_v - s_w) = (v - w) - (p - q)$.  Expanding the squares,
    \[ \langle s_v - s_w, v - w \rangle - \gamma \|s_v - s_w\|^2
      = \frac{1}{\gamma}\bigl(\langle p - q, v - w \rangle - \|p - q\|^2\bigr) \ge 0 \]
    by firm nonexpansivity of the proximal operator. -/)]
theorem mul_norm_gradient_moreauEnvelope_sub_sq_le (hR : IsClosedConvexProper R) (hγ : 0 < γ)
    (v w : X) :
    γ * ‖∇ (moreauEnvelope γ R) v - ∇ (moreauEnvelope γ R) w‖ ^ 2 ≤
      ⟪∇ (moreauEnvelope γ R) v - ∇ (moreauEnvelope γ R) w, v - w⟫ := by
  rw [(hasGradientAt_moreauEnvelope hR hγ v).gradient,
    (hasGradientAt_moreauEnvelope hR hγ w).gradient,
    show γ⁻¹ • (v - prox γ R v) - γ⁻¹ • (w - prox γ R w) =
      γ⁻¹ • ((v - w) - (prox γ R v - prox γ R w)) by module]
  have hfirm := norm_prox_sub_prox_sq_le hR hγ v w
  generalize v - w = a at hfirm ⊢
  generalize prox γ R v - prox γ R w = b at hfirm ⊢
  -- `id - prox` is firmly nonexpansive: `‖a - b‖² ≤ ⟪a - b, a⟫`
  have key : ‖a - b‖ ^ 2 ≤ ⟪a - b, a⟫ := by
    rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq]
    linarith [real_inner_comm a b]
  rw [norm_smul, real_inner_smul_left, Real.norm_of_nonneg (inv_nonneg.2 hγ.le), mul_pow,
    show γ * (γ⁻¹ ^ 2 * ‖a - b‖ ^ 2) = γ⁻¹ * ‖a - b‖ ^ 2 by field_simp]
  exact mul_le_mul_of_nonneg_left key (inv_nonneg.2 hγ.le)

-- Port: PC `MoreauEnvelope.lean`, `lipschitzWith_gradient_moreauEnvelope` (line 819); proof
-- as-is (cocoercivity and Cauchy–Schwarz).
/-- **The gradient of the Moreau envelope is `1/γ`-Lipschitz.**

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 8.22 (ii). -/
@[blueprint "ctds:lemma:Moreau-envelope:ii:lipschitz"
  (title := "The gradient of the Moreau envelope is Lipschitz")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of \cref{ctds:eq:Moreau-gradient},
    $\nabla M_{\gamma R}$ is $(1/\gamma)$-Lipschitz.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~8.22~(ii). -/)
  (proof := /-- By \cref{ctds:lemma:Moreau-envelope:ii} and the Cauchy--Schwarz inequality,
    $\gamma \|\Delta\|^2 \le \|\Delta\| \, \|v - w\|$ with
    $\Delta = \nabla M_{\gamma R}(v) - \nabla M_{\gamma R}(w)$; divide by $\|\Delta\|$
    when $\Delta \ne 0$ (\cref{lem:mul-norm-le-norm-of-mul-norm-sq-le-inner}), and then by
    $\gamma$. -/)]
theorem lipschitzWith_gradient_moreauEnvelope (hR : IsClosedConvexProper R) (hγ : 0 < γ) :
    LipschitzWith γ⁻¹.toNNReal (∇ (moreauEnvelope γ R)) := by
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (inv_nonneg.2 hγ.le), ← div_eq_inv_mul,
    le_div_iff₀' hγ]
  -- `γ ‖Δ‖² ≤ ⟪Δ, v - w⟫`, then Cauchy–Schwarz
  exact mul_norm_le_norm_of_mul_norm_sq_le_inner
    (mul_norm_gradient_moreauEnvelope_sub_sq_le hR hγ v w)

-- Port: PC `MoreauEnvelope.lean`, `continuous_comp_prox` (line 855); proof as-is:
-- `R (prox v) = M(v) - ‖prox v - v‖² / (2γ)` by `moreauEnvelope_eq`, and both terms on the right
-- are continuous.
/-- **`R ∘ prox` is continuous**: for closed convex proper `R` and `γ > 0`, `v ↦ R(prox v)` is a
continuous real function, the envelope minus the continuous term `‖prox v - v‖² / (2γ)`. -/
@[blueprint "lem:continuous-toReal-comp-prox"
  (title := "The regularizer is continuous along the proximal operator")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space,
    $R : X \to \mathbb{R} \cup \{+\infty\}$ proper, lower semicontinuous and convex, and
    $\gamma > 0$.  Then $v \mapsto R\bigl(\operatorname{prox}_{\gamma R}(v)\bigr)$ is a continuous
    real-valued function on $X$. -/)
  (proof := /-- By \cref{ctds:eq:Moreau-envelope:prox},
    $R(\operatorname{prox}_{\gamma R}(v)) = M_{\gamma R}(v)
    - \|\operatorname{prox}_{\gamma R}(v) - v\|^2 / (2\gamma)$.  The envelope is continuous
    (\cref{ctds:lemma:Moreau-envelope:i:contDiff}) and the proximal operator is nonexpansive. -/)]
theorem continuous_toReal_comp_prox (hR : IsClosedConvexProper R) (hγ : 0 < γ) :
    Continuous fun v => (R (prox γ R v)).toReal := by
  rw [show (fun v => (R (prox γ R v)).toReal) =
      fun v => moreauEnvelope γ R v - ‖prox γ R v - v‖ ^ 2 / (2 * γ) from
    funext fun v => by rw [moreauEnvelope_eq hR hγ]; ring]
  exact (contDiff_moreauEnvelope hR hγ).continuous.sub
    ((((lipschitzWith_prox hR hγ).continuous.sub continuous_id).norm.pow 2).div_const _)

end Envelope

/-! ### The Jacobian of the proximal operator -/

section Jacobian

variable [FiniteDimensional ℝ X]

/-- **The proximal operator is differentiable almost everywhere** (Rademacher's theorem): it is
`1`-Lipschitz.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 8.22 (iii). -/
@[blueprint "ctds:lemma:Moreau-envelope:iii:ae"
  (title := "The proximal operator is differentiable almost everywhere")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space with an additive
    Haar measure $\mu$, $R : X \to \mathbb{R} \cup \{+\infty\}$ proper, lower semicontinuous and
    convex, and $\gamma > 0$.  Then $\operatorname{prox}_{\gamma R}$ is differentiable at
    $\mu$-almost every $v \in X$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~8.22~(iii). -/)
  (proof := /-- The proximal operator is $1$-Lipschitz, and a Lipschitz map between
    finite-dimensional real vector spaces is differentiable almost everywhere (Rademacher's
    theorem). -/)]
theorem ae_differentiableAt_prox [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [μ.IsAddHaarMeasure]
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ) :
    ∀ᵐ v ∂μ, DifferentiableAt ℝ (prox γ R) v :=
  -- Rademacher's theorem for the `1`-Lipschitz proximal operator
  (lipschitzWith_prox hR hγ).ae_differentiableAt (μ := μ)

/-- **The Jacobian of the proximal operator is symmetric** at every point where the proximal
operator is differentiable: it is the second derivative of `v ↦ ‖v‖² / 2 - γ M(v)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 8.22 (iii). -/
@[blueprint "ctds:lemma:Moreau-envelope:iii:symmetric"
  (title := "The Jacobian of the proximal operator is symmetric")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space,
    $R : X \to \mathbb{R} \cup \{+\infty\}$ proper, lower semicontinuous and convex, and
    $\gamma > 0$.  If $\operatorname{prox}_{\gamma R}$ is differentiable at $v$, then its
    Jacobian $D\operatorname{prox}_{\gamma R}(v)$ is self-adjoint.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~8.22~(iii). -/)
  (proof := /-- Let $h(v) = \frac12 \|v\|^2 - \gamma M_{\gamma R}(v)$.  By
    \cref{ctds:eq:Moreau-gradient}, $h$ is differentiable everywhere with
    $\nabla h = \operatorname{prox}_{\gamma R}$, and $\nabla h$ is differentiable at $v$.  So
    the Hessian $D\operatorname{prox}_{\gamma R}(v)$ of $h$ at $v$ is self-adjoint
    (\cref{lem:differentiableAt-isSelfAdjoint-fderiv-gradient}). -/)]
theorem isSelfAdjoint_fderiv_prox {v : X}
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hv : DifferentiableAt ℝ (prox γ R) v) :
    IsSelfAdjoint (fderiv ℝ (prox γ R) v) := by
  -- `h(y) = ‖y‖² / (2γ) - M(y)` has gradient `γ⁻¹ prox y`
  set h : X → ℝ := fun y => ‖y - 0‖ ^ 2 / (2 * γ) - moreauEnvelope γ R y
  have hg : ∀ y, HasGradientAt h (γ⁻¹ • prox γ R y) y := fun y => by
    refine hasGradientAt_iff_hasFDerivAt.2 (((hasGradientAt_norm_sub_sq_div 0 y γ).hasFDerivAt.sub
      (hasGradientAt_moreauEnvelope hR hγ y).hasFDerivAt).congr_fderiv ?_)
    rw [← map_sub]
    congr 1
    module
  have hgrad : ∇ h = γ⁻¹ • prox γ R := funext fun y => (hg y).gradient
  -- its Hessian `γ⁻¹ D prox(v)` is self-adjoint
  have hH := DifferentiableAt.isSelfAdjoint_fderiv_gradient (E := h) (x := v)
    (.of_forall fun y => (hg y).differentiableAt) (by rw [hgrad]; exact hv.const_smul γ⁻¹)
  rw [hgrad, (hv.hasFDerivAt.const_smul γ⁻¹).fderiv] at hH
  -- multiply by `γ`
  simpa [smul_smul, mul_inv_cancel₀ hγ.ne'] using (IsSelfAdjoint.all γ).smul hH

/-- The Jacobian of the proximal operator is firmly nonexpansive: `‖J e‖² ≤ ⟪J e, e⟫`, the limit
of firm nonexpansivity between `v` and `v + t e` divided by `t²`. -/
private lemma norm_fderiv_prox_sq_le (hR : IsClosedConvexProper R) (hγ : 0 < γ) {v : X}
    (hv : DifferentiableAt ℝ (prox γ R) v) (e : X) :
    ‖fderiv ℝ (prox γ R) v e‖ ^ 2 ≤ ⟪fderiv ℝ (prox γ R) v e, e⟫ := by
  have hlim := (hv.hasFDerivAt.hasLineDerivAt e).tendsto_slope_zero_right
  have hg := (hlim.inner (tendsto_const_nhds (x := e))).sub (hlim.norm.pow 2)
  refine sub_nonneg.1 (ge_of_tendsto hg ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have h := norm_prox_sub_prox_sq_le hR hγ (v + t • e) v
  rw [add_sub_cancel_left, real_inner_smul_right] at h
  simp only [real_inner_smul_left, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 ht.le), mul_pow]
  set d := prox γ R (v + t • e) - prox γ R v
  rw [show t⁻¹ * ⟪d, e⟫ - t⁻¹ ^ 2 * ‖d‖ ^ 2 = t⁻¹ ^ 2 * (t * ⟪d, e⟫ - ‖d‖ ^ 2) by
    field_simp]
  exact mul_nonneg (by positivity) (by linarith)

/-- **The Jacobian of the proximal operator is positive semidefinite**, `0 ⪯ D prox(v)`, at every
point where the proximal operator is differentiable.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 8.22 (iii). -/
@[blueprint "ctds:lemma:Moreau-envelope:iii:nonneg"
  (title := "The Jacobian of the proximal operator is positive semidefinite")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of \cref{ctds:lemma:Moreau-envelope:iii:symmetric},
    $0 \preceq D\operatorname{prox}_{\gamma R}(v)$ in the Loewner order.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~8.22~(iii). -/)
  (proof := /-- Let $J = D\operatorname{prox}_{\gamma R}(v)$, self-adjoint by
    \cref{ctds:lemma:Moreau-envelope:iii:symmetric}.  Firm nonexpansivity applied to $v$ and
    $v + \varepsilon e$, divided by $\varepsilon^2$, gives as $\varepsilon \to 0^+$
    $\|J e\|^2 \le \langle J e, e \rangle$ for every $e$; in particular
    $\langle J e, e \rangle \ge 0$. -/)]
theorem zero_le_fderiv_prox {v : X}
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hv : DifferentiableAt ℝ (prox γ R) v) :
    0 ≤ fderiv ℝ (prox γ R) v := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
    (isSelfAdjoint_fderiv_prox hR hγ hv), fun e => ?_⟩
  simp only [ContinuousLinearMap.reApplyInnerSelf, RCLike.re_to_real]
  exact (sq_nonneg _).trans (norm_fderiv_prox_sq_le hR hγ hv e)

/-- **The Jacobian of the proximal operator is at most the identity**, `D prox(v) ⪯ I`, at every
point where the proximal operator is differentiable.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 8.22 (iii). -/
@[blueprint "ctds:lemma:Moreau-envelope:iii:le-one"
  (title := "The Jacobian of the proximal operator is at most the identity")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of \cref{ctds:lemma:Moreau-envelope:iii:symmetric},
    $D\operatorname{prox}_{\gamma R}(v) \preceq I$ in the Loewner order.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~8.22~(iii). -/)
  (proof := /-- Let $J = D\operatorname{prox}_{\gamma R}(v)$, self-adjoint by
    \cref{ctds:lemma:Moreau-envelope:iii:symmetric}.  As in
    \cref{ctds:lemma:Moreau-envelope:iii:nonneg}, $\|J e\|^2 \le \langle J e, e \rangle$ for
    every $e$.  Hence $\langle (I - J) e, e \rangle = \|e\|^2 - \langle J e, e \rangle$ and
    $\langle J e, e \rangle \le \|J e\| \, \|e\| \le \langle J e, e \rangle^{1/2} \|e\|$ give
    $\langle J e, e \rangle \le \|e\|^2$, so $I - J$ is positive semidefinite. -/)]
theorem fderiv_prox_le_one {v : X}
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hv : DifferentiableAt ℝ (prox γ R) v) :
    fderiv ℝ (prox γ R) v ≤ 1 := by
  rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
    ((IsSelfAdjoint.one _).sub (isSelfAdjoint_fderiv_prox hR hγ hv)), fun e => ?_⟩
  simp only [ContinuousLinearMap.reApplyInnerSelf, RCLike.re_to_real,
    sub_apply, one_apply_eq_self, inner_sub_left,
    real_inner_self_eq_norm_sq, sub_nonneg]
  -- `‖J e‖² ≤ ⟪J e, e⟫ ≤ ‖J e‖ ‖e‖` gives `‖J e‖ ≤ ‖e‖`, so `⟪J e, e⟫ ≤ ‖e‖²`
  have h1 := norm_fderiv_prox_sq_le hR hγ hv e
  have h2 := real_inner_le_norm (fderiv ℝ (prox γ R) v e) e
  have hJ : ‖fderiv ℝ (prox γ R) v e‖ ≤ ‖e‖ := by
    nlinarith [norm_nonneg (fderiv ℝ (prox γ R) v e), norm_nonneg e]
  nlinarith [mul_le_mul_of_nonneg_right hJ (norm_nonneg e)]

/-- **Jacobian of the gradient of the Moreau envelope**: at every point where the proximal
operator is differentiable, `∇M` is differentiable with Jacobian `γ⁻¹ (I - D prox(v))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 8.22 (iii). -/
@[blueprint "ctds:lemma:Moreau-envelope:iii:jacobian"
  (title := "Jacobian of the gradient of the Moreau envelope")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of \cref{ctds:lemma:Moreau-envelope:iii:symmetric},
    $\nabla M_{\gamma R}$ is differentiable at $v$ with Jacobian
    $\gamma^{-1}\bigl(I - D\operatorname{prox}_{\gamma R}(v)\bigr)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~8.22~(iii). -/)
  (proof := /-- $\nabla M_{\gamma R} = \gamma^{-1}(\mathrm{id} - \operatorname{prox}_{\gamma R})$
    (\cref{ctds:eq:Moreau-gradient}); differentiate at $v$. -/)]
theorem hasFDerivAt_gradient_moreauEnvelope {v : X}
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (hv : DifferentiableAt ℝ (prox γ R) v) :
    HasFDerivAt (∇ (moreauEnvelope γ R)) (γ⁻¹ • (1 - fderiv ℝ (prox γ R) v)) v := by
  rw [show ∇ (moreauEnvelope γ R) = fun w => γ⁻¹ • (w - prox γ R w) from
    funext fun w => (hasGradientAt_moreauEnvelope hR hγ w).gradient]
  exact ((hasFDerivAt_id v).sub hv.hasFDerivAt).const_smul γ⁻¹

end Jacobian

/-! ### Separable functions -/

section Separable

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)] {R : ∀ i, E i → EReal}

-- Port: PC `MoreauEnvelope.lean`, `prox_separable_apply` (line 691), with its helpers
-- `mem_subdifferential_separable_iff` (:571), `isProper_separable` (:616), `isConvex_separable`
-- (:650), `lowerSemicontinuous_separable` (:670); hypotheses bundled into
-- `IsClosedConvexProper` (`isClosedConvexProper_separable`).  Proof as PC: the blockwise proximal
-- points satisfy the optimality condition blockwise, which gives the optimality condition of the
-- sum (only this direction of PC's `mem_subdifferential_separable_iff` is needed).
/-- **Proximal operator of a separable function**: for `R(x) = Σᵢ Rᵢ(xᵢ)` on `Π Eᵢ` with the
Euclidean product norm, `prox_{γR}` acts blockwise, `(prox_{γR}(v))ᵢ = prox_{γRᵢ}(vᵢ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E8.11 (i). -/
@[blueprint "ctds:ex:prox-formulas:i"
  (title := "Proximal operator of a separable function")
  (latexEnv := "lemma")
  (statement := /-- Let $E_1, \dots, E_d$ be finite-dimensional real inner product spaces,
    $R_i : E_i \to \mathbb{R} \cup \{+\infty\}$ proper, lower semicontinuous and convex, and
    $\gamma > 0$.  Let $R(x) = \sum_i R_i(x_i)$ on $E_1 \times \dots \times E_d$ with the
    Euclidean product norm.  Then
    $\bigl[\operatorname{prox}_{\gamma R}(v)\bigr]_i = \operatorname{prox}_{\gamma R_i}(v_i)$ for
    every $v$ and $i$.  The blocks may have any dimension, and the index set is any finite
    type.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E8.11~(i). -/)
  (proof := /-- $R$ is proper, lower semicontinuous and convex
    (\cref{lem:isClosedConvexProper-separable}).  Let $p_i = \operatorname{prox}_{\gamma R_i}(v_i)$,
    so that $(v_i - p_i)/\gamma \in \partial R_i(p_i)$ by the proximal optimality condition
    (\cref{ctds:lemma:prox:ii}).  Adding the subgradient inequalities of the blocks,
    $R(p) + \langle (v - p)/\gamma, y - p \rangle
    = \sum_i \bigl(R_i(p_i) + \langle (v_i - p_i)/\gamma, y_i - p_i \rangle\bigr)
    \le R(y)$ for every $y$, so $(v - p)/\gamma \in \partial R(p)$ and
    $p = \operatorname{prox}_{\gamma R}(v)$ by the optimality condition again. -/)]
theorem prox_separable_apply
    (hR : ∀ i, IsClosedConvexProper (R i))
    (hγ : 0 < γ)
    (v : PiLp 2 E)
    (i : ι) :
    prox γ (fun x : PiLp 2 E => ∑ j, R j (x j)) v i = prox γ (R i) (v i) := by
  set p : PiLp 2 E := WithLp.toLp 2 fun j => prox γ (R j) (v j)
  -- blockwise subgradients `(vⱼ - pⱼ)/γ ∈ ∂Rⱼ(pⱼ)` make a subgradient of the sum
  have hsub : γ⁻¹ • (v - p) ∈ subdifferential (fun x : PiLp 2 E => ∑ j, R j (x j)) p := fun y =>
    calc ∑ j, R j (p j) + ((⟪γ⁻¹ • (v - p), y - p⟫ : ℝ) : EReal)
        = ∑ j, (R j (p j) + ((⟪γ⁻¹ • (v j - p j), y j - p j⟫ : ℝ) : EReal)) := by
          rw [Finset.sum_add_distrib, PiLp.inner_apply, EReal.coe_finsetSum]
          simp
      _ ≤ ∑ j, R j (y j) :=
          Finset.sum_le_sum fun j _ => (eq_prox_iff (hR j) hγ).1 rfl (y j)
  rw [← (eq_prox_iff (isClosedConvexProper_separable hR) hγ).2 hsub]

/-- **Moreau envelope of a separable function**: for `R(x) = Σᵢ Rᵢ(xᵢ)` on `Π Eᵢ` with the
Euclidean product norm, `M_{γR}(v) = Σᵢ M_{γRᵢ}(vᵢ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E8.11 (i). -/
@[blueprint "ctds:ex:prox-formulas:i:envelope"
  (title := "Moreau envelope of a separable function")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of \cref{ctds:ex:prox-formulas:i},
    $M_{\gamma R}(v) = \sum_i M_{\gamma R_i}(v_i)$ for every $v$
    (\cref{ctds:eq:Moreau-envelope}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E8.11~(i). -/)
  (proof := /-- By \cref{ctds:eq:Moreau-envelope:prox} and \cref{ctds:ex:prox-formulas:i}, the
    envelope is the objective at the blockwise proximal points, which is the sum of the blockwise
    objectives at their minimizers, that is, of the blockwise envelopes. -/)]
theorem moreauEnvelope_separable
    (hR : ∀ i, IsClosedConvexProper (R i))
    (hγ : 0 < γ)
    (v : PiLp 2 E) :
    moreauEnvelope γ (fun x : PiLp 2 E => ∑ j, R j (x j)) v =
      ∑ i, moreauEnvelope γ (R i) (v i) := by
  have hp := prox_separable_apply hR hγ v
  have hfin := fun j => (EReal.coe_toReal (prox_mem (hR j) hγ (v j)).ne
    ((hR j).isProper.bot_lt (prox γ (R j) (v j))).ne')
  rw [moreauEnvelope_eq (isClosedConvexProper_separable hR) hγ, PiLp.norm_sq_eq_of_L2]
  simp only [hp, PiLp.sub_apply]
  rw [EReal.sum_eq_coe_sum_toReal fun j _ => ⟨(prox_mem (hR j) hγ (v j)).ne,
      ((hR j).isProper.bot_lt _).ne'⟩, EReal.toReal_coe, Finset.sum_div,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => (moreauEnvelope_eq (hR j) hγ (v j)).symm

end Separable

/-! ### A catalog of proximal operators and Moreau envelopes -/

section Catalog

variable [FiniteDimensional ℝ X]

omit [FiniteDimensional ℝ X] in
/-- A linear function `x ↦ ⟪c, x⟫` is closed, convex and proper. -/
@[blueprint "lem:isClosedConvexProper-inner"
  (title := "Linear functions are closed, convex and proper")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real inner product space and $c \in X$.  Then
    $x \mapsto \langle c, x \rangle$ is proper, lower semicontinuous and convex
    (\cref{ctds:sec:composite-optimization:closed-convex-proper}). -/)
  (proof := /-- It is linear, hence convex, and continuous;
    \cref{lem:convexOn-isClosedConvexProper} applies. -/)]
theorem isClosedConvexProper_inner (c : X) :
    IsClosedConvexProper fun x : X => ((⟪c, x⟫ : ℝ) : EReal) :=
  ((innerₛₗ ℝ c).convexOn convex_univ).isClosedConvexProper
    (continuous_const.inner continuous_id).lowerSemicontinuous

/-- Half the squared norm, `x ↦ ‖x‖² / 2`, is closed, convex and proper. -/
@[blueprint "lem:isClosedConvexProper-norm-sq-div-two"
  (title := "Half the squared norm is closed, convex and proper")
  (latexEnv := "lemma")
  (statement := /-- Let $E$ be a real normed space.  Then $x \mapsto \|x\|^2 / 2$ is proper,
    lower semicontinuous and convex
    (\cref{ctds:sec:composite-optimization:closed-convex-proper}). -/)
  (proof := /-- The square of the nonnegative convex function $\|\cdot\|$ is convex, and it is
    continuous; \cref{lem:convexOn-isClosedConvexProper} applies. -/)]
theorem isClosedConvexProper_norm_sq_div_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    IsClosedConvexProper fun x : E => ((‖x‖ ^ 2 / 2 : ℝ) : EReal) := by
  refine ConvexOn.isClosedConvexProper ?_ (Continuous.lowerSemicontinuous (by fun_prop))
  simpa [div_eq_inv_mul] using
    (convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2).smul (by norm_num : (0 : ℝ) ≤ 2⁻¹)

/-- A nonnegative multiple of the norm, `x ↦ λ ‖x‖` with `λ ≥ 0`, is closed, convex and
proper. -/
@[blueprint "lem:isClosedConvexProper-mul-norm"
  (title := "Multiples of the norm are closed, convex and proper")
  (latexEnv := "lemma")
  (statement := /-- Let $E$ be a real normed space and $\lambda \ge 0$.  Then
    $x \mapsto \lambda \|x\|$ is proper, lower semicontinuous and convex
    (\cref{ctds:sec:composite-optimization:closed-convex-proper}). -/)
  (proof := /-- A nonnegative multiple of the convex function $\|\cdot\|$ is convex, and it is
    continuous; \cref{lem:convexOn-isClosedConvexProper} applies. -/)]
theorem isClosedConvexProper_mul_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam : ℝ} (hlam : 0 ≤ lam) :
    IsClosedConvexProper fun x : E => ((lam * ‖x‖ : ℝ) : EReal) :=
  (convexOn_univ_norm.smul hlam).isClosedConvexProper
    (Continuous.lowerSemicontinuous (by fun_prop))

/-- **Linear function**: the proximal operator of `v ↦ ⟪c, v⟫` is the shift `v - γc`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 8.1. -/
@[blueprint "ctds:table:prox-catalog:linear"
  (title := "Proximal operator of a linear function")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space, $c \in X$ and
    $\gamma > 0$.  Then
    $\operatorname{prox}_{\gamma \langle c, \cdot \rangle}(v) = v - \gamma c$ for every $v$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Table~8.1. -/)
  (proof := /-- The function is closed, convex and proper with subdifferential $\{c\}$
    everywhere, and $z = v - \gamma c$ satisfies the proximal optimality condition
    $(v - z)/\gamma = c$. -/)]
theorem prox_inner (hγ : 0 < γ) (c v : X) :
    prox γ (fun x => ((⟪c, x⟫ : ℝ) : EReal)) v = v - γ • c := by
  have hR := isClosedConvexProper_inner c
  -- the subgradient of a linear function is `c`, and `(v - (v - γc))/γ = c`
  refine ((eq_prox_iff hR hγ).2 fun y => ?_).symm
  rw [sub_sub_cancel, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul, ← EReal.coe_add,
    EReal.coe_le_coe_iff, ← inner_add_right, add_sub_cancel]

/-- **Linear function**: the Moreau envelope of `v ↦ ⟪c, v⟫` is `⟪c, v⟫ - γ ‖c‖² / 2`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 8.1. -/
@[blueprint "ctds:table:prox-catalog:linear:envelope"
  (title := "Moreau envelope of a linear function")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of \cref{ctds:table:prox-catalog:linear},
    $M_{\gamma \langle c, \cdot \rangle}(v) = \langle c, v \rangle - \frac{\gamma}{2} \|c\|^2$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Table~8.1. -/)
  (proof := /-- Substitute the proximal point $v - \gamma c$
    (\cref{ctds:table:prox-catalog:linear}) in \cref{ctds:eq:Moreau-envelope:prox}:
    $\langle c, v - \gamma c \rangle + \|\gamma c\|^2 / (2\gamma)$. -/)]
theorem moreauEnvelope_inner (hγ : 0 < γ) (c v : X) :
    moreauEnvelope γ (fun x => ((⟪c, x⟫ : ℝ) : EReal)) v = ⟪c, v⟫ - γ / 2 * ‖c‖ ^ 2 := by
  have hR := isClosedConvexProper_inner c
  rw [moreauEnvelope_eq hR hγ, prox_inner hγ, EReal.toReal_coe, sub_sub_cancel_left, norm_neg,
    norm_smul, Real.norm_of_nonneg hγ.le, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp
  ring

-- Port: PC `Convex/Regularizers.lean`, `prox_quadratic` (line 332), the case `κ = 1`; PC's proof
-- goes through the quadratic shift `prox_add_quadratic` (`MoreauEnvelope.lean:340`).  The
-- optimality condition `(v - z)/γ = z` is shorter.
/-- **Quadratic function**: the proximal operator of `‖·‖² / 2` is the shrinkage `v / (1 + γ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 8.1. -/
@[blueprint "ctds:table:prox-catalog:quadratic"
  (title := "Proximal operator of the squared norm")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space and $\gamma > 0$.
    Then $\operatorname{prox}_{\gamma \|\cdot\|^2/2}(v) = v / (1 + \gamma)$ for every $v$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Table~8.1. -/)
  (proof := /-- The function is closed, convex and proper with gradient $z$ at $z$, so the
    proximal optimality condition reads $(v - z)/\gamma = z$, that is,
    $z = v / (1 + \gamma)$. -/)]
theorem prox_norm_sq_div_two (hγ : 0 < γ) (v : X) :
    prox γ (fun x => ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) v = (1 + γ)⁻¹ • v := by
  have hR := isClosedConvexProper_norm_sq_div_two (E := X)
  -- the gradient of `‖·‖² / 2` at `z` is `z`, and `(v - v/(1 + γ))/γ = v/(1 + γ)`
  refine ((eq_prox_iff hR hγ).2 fun y => ?_).symm
  rw [show γ⁻¹ • (v - (1 + γ)⁻¹ • v) = (1 + γ)⁻¹ • v by
    match_scalars
    field_simp
    ring]
  set z := (1 + γ)⁻¹ • v
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, inner_sub_right, real_inner_self_eq_norm_sq]
  nlinarith [norm_sub_sq_real y z, sq_nonneg ‖y - z‖, real_inner_comm y z]

/-- **Quadratic function**: the Moreau envelope of `‖·‖² / 2` is `‖v‖² / (2(1 + γ))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 8.1. -/
@[blueprint "ctds:table:prox-catalog:quadratic:envelope"
  (title := "Moreau envelope of the squared norm")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of \cref{ctds:table:prox-catalog:quadratic},
    $M_{\gamma \|\cdot\|^2/2}(v) = \|v\|^2 / \bigl(2(1 + \gamma)\bigr)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Table~8.1. -/)
  (proof := /-- Substitute the proximal point $v / (1 + \gamma)$
    (\cref{ctds:table:prox-catalog:quadratic}) in \cref{ctds:eq:Moreau-envelope:prox}:
    $\frac{\|v\|^2}{2(1 + \gamma)^2} + \frac{\gamma^2 \|v\|^2}{2\gamma(1 + \gamma)^2}
    = \frac{\|v\|^2}{2(1 + \gamma)}$. -/)]
theorem moreauEnvelope_norm_sq_div_two (hγ : 0 < γ) (v : X) :
    moreauEnvelope γ (fun x => ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) v = ‖v‖ ^ 2 / (2 * (1 + γ)) := by
  have hR := isClosedConvexProper_norm_sq_div_two (E := X)
  have h1 : 0 < 1 + γ := by linarith
  rw [moreauEnvelope_eq hR hγ, prox_norm_sq_div_two hγ, EReal.toReal_coe,
    show (1 + γ)⁻¹ • v - v = (-(γ / (1 + γ))) • v by
      match_scalars
      field_simp
      ring,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
    abs_of_pos (inv_pos.2 h1), abs_of_pos (div_pos hγ h1)]
  field_simp

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] in
/-- **Indicator function**: the Moreau envelope of `ι_C` is `dist(v, C)² / (2γ)`.  Neither
convexity nor closedness of `C` is needed.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 8.1. -/
@[blueprint "ctds:table:prox-catalog:indicator:envelope"
  (title := "Moreau envelope of an indicator function")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space, $C \subseteq X$
    and $\gamma > 0$.  Then
    $M_{\gamma \iota_C}(v) = \operatorname{dist}(v, C)^2 / (2\gamma)$ for every $v$.  The set
    $C$ is arbitrary (both sides are $0$ for $C = \emptyset$).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Table~8.1. -/)
  (proof := /-- The objective is $+\infty$ off $C$ and $\|y - v\|^2 / (2\gamma)$ on $C$, so the
    infimum is $\inf_{y \in C} \|y - v\|^2 / (2\gamma) = \operatorname{dist}(v, C)^2 / (2\gamma)$,
    since $t \mapsto t^2 / (2\gamma)$ is continuous and nondecreasing on $[0, \infty)$.  For empty
    $C$ the infimum is $+\infty$, whose real part is $0$, and the distance to $\emptyset$ is
    $0$. -/)]
theorem moreauEnvelope_convexIndicator (C : Set X) (hγ : 0 < γ) (v : X) :
    moreauEnvelope γ C.convexIndicator v = infDist v C ^ 2 / (2 * γ) := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp [moreauEnvelope, Set.convexIndicator_of_notMem]
  rw [moreauEnvelope]
  have hinf : (⨅ y, C.convexIndicator y + ((‖y - v‖ ^ 2 / (2 * γ) : ℝ) : EReal)) =
      ((infDist v C ^ 2 / (2 * γ) : ℝ) : EReal) := by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_) (le_iInf fun y => ?_)
    · -- above the value, some point of `C` is closer than `√(2γc)`
      induction c using EReal.rec with
      | bot => exact absurd hc not_lt_bot
      | top => exact le_top
      | coe c =>
        rw [EReal.coe_lt_coe_iff, div_lt_iff₀ (by positivity)] at hc
        obtain ⟨y, hy, hyd⟩ := (infDist_lt_iff hne).1
          ((Real.lt_sqrt infDist_nonneg).2 hc)
        refine iInf_le_of_le y ?_
        rw [Set.convexIndicator_of_mem hy, zero_add, EReal.coe_le_coe_iff,
          div_le_iff₀ (by positivity)]
        rw [dist_comm, dist_eq_norm] at hyd
        have := pow_lt_pow_left₀ hyd (norm_nonneg _) two_ne_zero
        rw [Real.sq_sqrt (by nlinarith [infDist_nonneg (x := v) (s := C)])] at this
        exact this.le
    · -- every point of `C` is at distance at least `dist(v, C)`
      by_cases hy : y ∈ C
      · rw [Set.convexIndicator_of_mem hy, zero_add, EReal.coe_le_coe_iff]
        refine div_le_div_of_nonneg_right (pow_le_pow_left₀ infDist_nonneg ?_ 2) (by positivity)
        rw [← dist_eq_norm, dist_comm]
        exact infDist_le_dist_of_mem hy
      · rw [Set.convexIndicator_of_notMem hy, EReal.top_add_coe]
        exact le_top
  rw [hinf, EReal.toReal_coe]

/-- Block soft thresholding vanishes on the ball `‖v‖ ≤ c`: `(1 - c / ‖v‖)₊ v = 0`. -/
private lemma max_one_sub_div_norm_smul_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E} {c : ℝ} (hv : ‖v‖ ≤ c) :
    max (1 - c / ‖v‖) 0 • v = 0 := by
  rcases eq_or_ne v 0 with rfl | hv0
  · exact smul_zero _
  rw [max_eq_right (by rw [sub_nonpos, one_le_div (norm_pos_iff.2 hv0)]; exact hv), zero_smul]

/-- **`ℓ₂` norm**: the proximal operator of `λ‖·‖` is block soft thresholding,
`(1 - γλ / ‖v‖)₊ v`, which is `0` at `v = 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 8.1. -/
@[blueprint "ctds:table:prox-catalog:l2"
  (title := "Proximal operator of the norm: block soft thresholding")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space, $\lambda \ge 0$ and
    $\gamma > 0$.  Then
    \[ \operatorname{prox}_{\gamma \lambda \|\cdot\|}(v)
      = \Bigl(1 - \frac{\gamma\lambda}{\|v\|}\Bigr)_{+} v \]
    for every $v$, with the right side $0$ at $v = 0$.  The case $\lambda = 0$ is included.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Table~8.1. -/)
  (proof := /-- The subdifferential of $\lambda \|\cdot\|$ is the closed ball of radius $\lambda$
    at $0$ and $\{\lambda z / \|z\|\}$ at $z \ne 0$.  If $\|v\| \le \gamma\lambda$, then
    $z = 0$ satisfies the proximal optimality condition $(v - z)/\gamma \in \partial(\lambda
    \|\cdot\|)(z)$.  Otherwise $z = (1 - \gamma\lambda / \|v\|) v \ne 0$ does, because
    $(v - z)/\gamma = \lambda v / \|v\| = \lambda z / \|z\|$. -/)]
theorem prox_mul_norm {lam : ℝ} (hlam : 0 ≤ lam) (hγ : 0 < γ) (v : X) :
    prox γ (fun x => ((lam * ‖x‖ : ℝ) : EReal)) v = max (1 - γ * lam / ‖v‖) 0 • v := by
  have hR := isClosedConvexProper_mul_norm (E := X) hlam
  rcases le_or_gt ‖v‖ (γ * lam) with hv | hv
  · -- `‖v‖ ≤ γλ`: the proximal point is `0`, with subgradient `v/γ` of norm at most `λ`
    rw [max_one_sub_div_norm_smul_eq_zero hv]
    refine ((eq_prox_iff hR hγ).2 fun y => ?_).symm
    beta_reduce
    rw [sub_zero, sub_zero, norm_zero, mul_zero, ← EReal.coe_add, EReal.coe_le_coe_iff, zero_add]
    calc ⟪γ⁻¹ • v, y⟫ ≤ ‖γ⁻¹ • v‖ * ‖y‖ := real_inner_le_norm _ _
      _ ≤ lam * ‖y‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hγ.le), inv_mul_le_iff₀ hγ]
        exact hv
  · -- `‖v‖ > γλ`: the subgradient is `λ v/‖v‖`
    have hv0 : 0 < ‖v‖ := lt_of_le_of_lt (by positivity) hv
    have ht : 0 ≤ 1 - γ * lam / ‖v‖ := by rw [sub_nonneg, div_le_one hv0]; exact hv.le
    rw [max_eq_left ht]
    refine ((eq_prox_iff hR hγ).2 fun y => ?_).symm
    rw [show γ⁻¹ • (v - (1 - γ * lam / ‖v‖) • v) = (lam / ‖v‖) • v by
      match_scalars
      field_simp
      ring]
    beta_reduce
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    simp only [inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg ht]
    have hcs : ⟪v, y⟫ ≤ ‖v‖ * ‖y‖ := real_inner_le_norm _ _
    have key : lam / ‖v‖ * ⟪v, y⟫ ≤ lam * ‖y‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hv0]
      nlinarith
    have hval : (1 - γ * lam / ‖v‖) * (lam / ‖v‖ * ‖v‖ ^ 2) =
        lam * ((1 - γ * lam / ‖v‖) * ‖v‖) := by
      field_simp
    linarith

/-- **`ℓ₂` norm**: the Moreau envelope of `λ‖·‖` is the Huber function `h_{γ,λ}(‖v‖)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 8.1. -/
@[blueprint "ctds:table:prox-catalog:l2:envelope"
  (title := "Moreau envelope of the norm")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of \cref{ctds:table:prox-catalog:l2},
    $M_{\gamma \lambda \|\cdot\|}(v) = h_{\gamma,\lambda}(\|v\|)$ (\cref{ctds:eq:scaled-Huber}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Table~8.1. -/)
  (proof := /-- Substitute the proximal point of \cref{ctds:table:prox-catalog:l2} in
    \cref{ctds:eq:Moreau-envelope:prox}.  If $\|v\| \le \gamma\lambda$ it is $0$, and the value
    is $\|v\|^2 / (2\gamma)$.  Otherwise it is $(1 - \gamma\lambda / \|v\|) v$, at distance
    $\gamma\lambda$ from $v$ and with norm $\|v\| - \gamma\lambda$, and the value is
    $\lambda (\|v\| - \gamma\lambda) + \gamma\lambda^2 / 2
    = \lambda \|v\| - \gamma\lambda^2 / 2$. -/)]
theorem moreauEnvelope_mul_norm {lam : ℝ} (hlam : 0 ≤ lam) (hγ : 0 < γ) (v : X) :
    moreauEnvelope γ (fun x => ((lam * ‖x‖ : ℝ) : EReal)) v = huber γ lam ‖v‖ := by
  have hR := isClosedConvexProper_mul_norm (E := X) hlam
  rw [moreauEnvelope_eq hR hγ, prox_mul_norm hlam hγ, EReal.toReal_coe, huber, abs_norm]
  rcases le_or_gt ‖v‖ (γ * lam) with hv | hv
  · -- the proximal point is `0`
    simp only [hv, ↓reduceIte]
    rw [max_one_sub_div_norm_smul_eq_zero hv, norm_zero, mul_zero, zero_add, zero_sub, norm_neg]
  · -- the proximal point has norm `‖v‖ - γλ` and lies at distance `γλ` from `v`
    have hv0 : 0 < ‖v‖ := lt_of_le_of_lt (by positivity) hv
    have ht : 0 ≤ 1 - γ * lam / ‖v‖ := by rw [sub_nonneg, div_le_one hv0]; exact hv.le
    simp only [hv.not_ge, ↓reduceIte]
    rw [max_eq_left ht,
      show (1 - γ * lam / ‖v‖) • v - v = (-(γ * lam / ‖v‖)) • v by module,
      norm_smul, norm_smul, Real.norm_of_nonneg ht, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity)]
    field_simp
    ring

end Catalog

section Coordinates

variable {ι : Type*} [Fintype ι]

/-- `λ ‖x‖₁` is the separable sum of the `λ |xⱼ|`, written with the norm of `ℝ`. -/
private lemma mul_sum_abs_eq_sum_mul_norm (lam : ℝ) :
    (fun x : EuclideanSpace ℝ ι => ((lam * ∑ j, |x j| : ℝ) : EReal)) =
      fun x => ∑ j, ((lam * ‖x j‖ : ℝ) : EReal) := by
  funext x
  simp [Finset.mul_sum, Real.norm_eq_abs, EReal.coe_finsetSum]

-- Port: PC `Convex/Regularizers.lean`, `prox_l1_apply` (line 435); proof as PC: the separable
-- rule reduces to one coordinate, where `λ|·|` is the case `X = ℝ` of `prox_mul_norm`
-- (`softThreshold_eq_sub_mul_symmetricSaturation` relates the two formulas).
/-- **`ℓ₁` norm**: the proximal operator of `λ‖·‖₁` is soft thresholding,
`(prox v)ᵢ = soft_{γλ}(vᵢ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 8.1. -/
@[blueprint "ctds:table:prox-catalog:l1"
  (title := "Proximal operator of the one-norm: soft thresholding")
  (latexEnv := "lemma")
  (statement := /-- Let $\lambda \ge 0$ and $\gamma > 0$.  Then
    $\operatorname{prox}_{\gamma \lambda \|\cdot\|_1}(v) = \operatorname{soft}_{\gamma\lambda}(v)$
    (\cref{ctds:eq:soft-thresholding}) for every $v \in \mathbb{R}^{d}$, that is,
    $\bigl[\operatorname{prox}_{\gamma \lambda \|\cdot\|_1}(v)\bigr]_i
    = \operatorname{soft}_{\gamma\lambda}(v_i)$ for every $i$.  The case $\lambda = 0$ is
    included, and the index set is any finite type.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Table~8.1. -/)
  (proof := /-- $\lambda \|v\|_1 = \sum_i \lambda |v_i|$ is separable, so the proximal operator
    acts coordinatewise (\cref{ctds:ex:prox-formulas:i}).  On one coordinate, $\lambda |\cdot|$
    is $\lambda \|\cdot\|$ on $\mathbb{R}$, whose proximal operator
    $(1 - \gamma\lambda / |s|)_{+} s$ (\cref{ctds:table:prox-catalog:l2}) is
    $\operatorname{sign}(s) \max\{|s| - \gamma\lambda, 0\}$. -/)]
theorem prox_mul_sum_abs_apply {γ lam : ℝ}
    (hlam : 0 ≤ lam)
    (hγ : 0 < γ)
    (v : EuclideanSpace ℝ ι)
    (i : ι) :
    prox γ (fun x : EuclideanSpace ℝ ι => ((lam * ∑ j, |x j| : ℝ) : EReal)) v i =
      softThreshold (γ * lam) (v i) := by
  have hR := isClosedConvexProper_mul_norm (E := ℝ) hlam
  have hsep := prox_separable_apply (R := fun (_ : ι) (t : ℝ) => ((lam * ‖t‖ : ℝ) : EReal))
    (fun _ => hR) hγ v i
  rw [mul_sum_abs_eq_sum_mul_norm, hsep, prox_mul_norm hlam hγ, softThreshold, smul_eq_mul,
    Real.norm_eq_abs]
  -- `(1 - γλ/|s|)₊ s = sign(s) (|s| - γλ)₊`
  rcases lt_trichotomy (v i) 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h,
      show max (1 - γ * lam / -v i) 0 * v i = -(max (1 - γ * lam / -v i) 0 * -v i) by ring,
      max_mul_of_nonneg _ _ (neg_nonneg.2 h.le), zero_mul, sub_mul, one_mul,
      div_mul_cancel₀ _ (neg_ne_zero.2 h.ne), neg_one_mul]
  · simp [h]
  · rw [Real.sign_of_pos h, abs_of_pos h, max_mul_of_nonneg _ _ h.le, zero_mul, sub_mul, one_mul,
      div_mul_cancel₀ _ h.ne', one_mul]

/-- **`ℓ₁` norm**: the Moreau envelope of `λ‖·‖₁` is the sum of Huber functions
`Σᵢ h_{γ,λ}(vᵢ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 8.1. -/
@[blueprint "ctds:table:prox-catalog:l1:envelope"
  (title := "Moreau envelope of the one-norm")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of \cref{ctds:table:prox-catalog:l1},
    $M_{\gamma \lambda \|\cdot\|_1}(v) = \sum_i h_{\gamma,\lambda}(v_i)$
    (\cref{ctds:eq:scaled-Huber}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Table~8.1. -/)
  (proof := /-- The envelope of a separable function is the sum of the coordinate envelopes
    (\cref{ctds:ex:prox-formulas:i:envelope}), and on one coordinate the envelope of
    $\lambda |\cdot|$ is $h_{\gamma,\lambda}$ (\cref{ctds:table:prox-catalog:l2:envelope} on
    $\mathbb{R}$). -/)]
theorem moreauEnvelope_mul_sum_abs {γ lam : ℝ}
    (hlam : 0 ≤ lam)
    (hγ : 0 < γ)
    (v : EuclideanSpace ℝ ι) :
    moreauEnvelope γ (fun x : EuclideanSpace ℝ ι => ((lam * ∑ j, |x j| : ℝ) : EReal)) v =
      ∑ i, huber γ lam (v i) := by
  have hR := isClosedConvexProper_mul_norm (E := ℝ) hlam
  have hsep := moreauEnvelope_separable (R := fun (_ : ι) (t : ℝ) => ((lam * ‖t‖ : ℝ) : EReal))
    (fun _ => hR) hγ v
  rw [mul_sum_abs_eq_sum_mul_norm, hsep]
  -- on each coordinate, the envelope of `λ|·|` is the Huber function, which is even
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [moreauEnvelope_mul_norm hlam hγ, Real.norm_eq_abs, huber, huber, abs_abs, sq_abs]

/-- **Gradient of the envelope of a translated nonpositive orthant**: for
`D_b = {y | y ≤ b}`, `∇M_{γ ι_{D_b}}(v) = relu(v - b) / γ`, componentwise
`max 0 (vᵢ - bᵢ) / γ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (8.37). -/
@[blueprint "ctds:eq:Moreau-negative-orthant-gradient"
  (title := "Gradient of the envelope of an orthant indicator")
  (latexEnv := "lemma")
  (statement := /-- Let $\gamma > 0$, $b \in \mathbb{R}^{d}$ and
    $D_b = \{y \in \mathbb{R}^{d} : y \le b\}$ (componentwise).  Then
    \[ \nabla M_{\gamma \iota_{D_b}}(v) = \frac{1}{\gamma} \operatorname{relu}(v - b), \]
    that is, $\bigl[\nabla M_{\gamma \iota_{D_b}}(v)\bigr]_i = \max\{0, v_i - b_i\} / \gamma$ for
    every $v$ and $i$.  The index set is any finite type.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(8.37). -/)
  (proof := /-- By \cref{ctds:eq:Moreau-gradient} the $i$-th component of the gradient is
    $(v_i - [\operatorname{prox}_{\gamma \iota_{D_b}}(v)]_i)/\gamma
    = (v_i - \min\{v_i, b_i\})/\gamma$ (\cref{ctds:table:prox-catalog:proj-le}), and
    $v_i - \min\{v_i, b_i\} = \max\{0, v_i - b_i\}$. -/)]
theorem gradient_moreauEnvelope_convexIndicator_le_apply {γ : ℝ}
    (hγ : 0 < γ)
    (b v : EuclideanSpace ℝ ι)
    (i : ι) :
    ∇ (moreauEnvelope γ (Set.convexIndicator {y : EuclideanSpace ℝ ι | ∀ j, y j ≤ b j})) v i =
      γ⁻¹ * max 0 (v i - b i) := by
  have hR : IsClosedConvexProper
      (Set.convexIndicator {y : EuclideanSpace ℝ ι | ∀ j, y j ≤ b j}) :=
    isClosedConvexProper_convexIndicator
      (nonempty_setOf_forall_apply_mem fun j => Set.nonempty_Iic (a := b j))
      (convex_setOf_forall_apply_mem fun j => convex_Iic (b j))
      (isClosed_setOf_forall_apply_mem fun j => isClosed_Iic (a := b j))
  rw [(hasGradientAt_moreauEnvelope hR hγ v).gradient, PiLp.smul_apply, PiLp.sub_apply,
    prox_convexIndicator_le_apply hγ b v i, smul_eq_mul]
  -- `vᵢ - min vᵢ bᵢ = max 0 (vᵢ - bᵢ)`
  rcases le_total (v i) (b i) with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonpos.2 h), sub_self]
  · rw [min_eq_right h, max_eq_right (sub_nonneg.2 h)]

end Coordinates
