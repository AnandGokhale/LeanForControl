/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Analysis.ConvexAnalysis.Subdifferential
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Basic.Real.Sign
public import ControlLib.Analysis.Lipschitz
public import ControlLib.Analysis.SpecialFunctions.Saturation
public import Architect

/-!
# `Analysis.ConvexAnalysis.Prox` — the proximal operator

For `γ > 0` and `R : X → EReal`, the *proximal operator* of `γR` is

    prox_{γR}(v) = argmin_z R(z) + ‖z - v‖² / (2γ).

For closed, convex, proper `R` the minimizer exists, is unique, and lies in the effective domain
of `R`.  Following Mathlib's convention for partial operations (`deriv`, `Real.sqrt`), `prox` is a
total function: where no minimizer exists it returns `v`, a value that the existence theorem
shows is never used.

* `IsClosedConvexProper.exists_lower_bound` — `R` grows at most linearly downwards, so the
  quadratic term makes the prox objective coercive.
* `isMinOn_prox_objective_iff` — `z` minimizes the prox objective iff `(v - z)/γ ∈ ∂R(z)`.
* `isMinOn_prox` — existence: `prox` is a minimizer.
* `eq_prox_of_isMinOn` — uniqueness: every minimizer is `prox`.
* `eq_prox_iff` — the optimality condition `z = prox_{γR}(v) ↔ (v - z)/γ ∈ ∂R(z)`.
* `prox_mem` — the proximal point lies in the effective domain.
* `norm_prox_sub_prox_sq_le`, `lipschitzWith_prox` — firm nonexpansivity, hence nonexpansivity.
* `StrongConvexOn.mul_norm_prox_sub_prox_sq_le`, `StrongConvexOn.lipschitzWith_prox` — for
  `ν`-strongly convex `R`, `(1 + γν)`-cocoercivity and the Lipschitz constant `(1 + γν)⁻¹`.

## Projection onto a closed convex set

The Euclidean projection onto a nonempty closed convex `C` is `prox` of the indicator `ι_C`
(any `γ > 0`; the notation `proj[C]` uses `γ = 1`, after `open scoped ConvexAnalysis`).

* `eq_prox_convexIndicator_iff_isMinOn` — it is the unique nearest point of `C`.
* `eq_prox_convexIndicator_iff` — the variational characterization `⟪x - p, y - p⟫ ≤ 0`.
* `prox_convexIndicator_singleton`, `prox_convexIndicator_nonneg_apply`,
  `prox_convexIndicator_box_apply`, `prox_convexIndicator_le_apply` — the projections onto a
  point, the nonnegative orthant (the positive part), a box (the saturation) and the set
  `{y | y ≤ b}` (the componentwise minimum).
* `norm_prox_convexIndicator_box_sub_le`, `norm_prox_convexIndicator_le_sub_le` — the projections
  onto boxes and onto `{y | y ≤ b}` depend Lipschitz-continuously on the bounds.
-/

@[expose] public section

open Set Filter Metric
open scoped RealInnerProductSpace Gradient

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

open scoped Classical in
/-- The *proximal operator* of `γR`: a minimizer of `y ↦ R y + ‖y - v‖² / (2γ)`, and `v` when
there is none.  For `R` closed, convex and proper and `γ > 0` the minimizer exists and is
unique; otherwise (`γ ≤ 0`, or several minimizers) it is an unspecified one of them.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (8.29). -/
@[blueprint "ctds:eq:prox-definition"
  (title := "Proximal operator")
  (statement := /-- Let $X$ be a real inner product space, $R : X \to \mathbb{R} \cup \{\pm\infty\}$
    and $\gamma \in \mathbb{R}$.  The \emph{proximal operator} of $\gamma R$ maps $v \in X$ to
    \[ \operatorname{prox}_{\gamma R}(v) = \operatorname*{argmin}_{z \in X}
      \Bigl\{ R(z) + \frac{1}{2\gamma} \|z - v\|^2 \Bigr\}, \]
    a chosen minimizer when one exists, and $v$ otherwise.  For $R$ proper, lower
    semicontinuous and convex and $\gamma > 0$ the minimizer exists and is unique
    (\cref{ctds:lemma:prox:i}, \cref{ctds:lemma:prox:i:unique}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(8.29). -/)]
noncomputable def prox (γ : ℝ) (R : X → EReal) (v : X) : X :=
  if h : ∃ z, IsMinOn (fun y => R y + ((‖y - v‖ ^ 2 / (2 * γ) : ℝ) : EReal)) univ z then h.choose
  else v

namespace IsClosedConvexProper

variable {R : X → EReal}

/-- **Linear lower bound.**  A closed convex proper function grows at most linearly downwards:
for `x₀` in its effective domain there are `m` and `C ≥ 0` with `m - C ‖y - x₀‖ ≤ R y`.  It is
bounded below on the unit ball about `x₀` by compactness, and outside it by convexity along the
segment from `x₀`. -/
theorem exists_lower_bound [FiniteDimensional ℝ X] (hR : IsClosedConvexProper R) {x₀ : X}
    (hx₀ : x₀ ∈ effectiveDomain R) :
    ∃ m C : ℝ, 0 ≤ C ∧ ∀ y, ((m - C * ‖y - x₀‖ : ℝ) : EReal) ≤ R y := by
  -- `R` attains its minimum `R a` on the compact set `{y | R y ≤ R x₀} ∩ B̄(x₀, 1)`.
  obtain ⟨a, ha, hmin⟩ := (hR.lowerSemicontinuous.lowerSemicontinuousOn _).exists_isMinOn
    (⟨x₀, (le_rfl : R x₀ ≤ R x₀), mem_closedBall_self zero_le_one⟩ :
      ({y | R y ≤ R x₀} ∩ closedBall x₀ 1).Nonempty)
    ((isCompact_closedBall x₀ 1).inter_left (hR.lowerSemicontinuous.isClosed_preimage (R x₀)))
  -- In real terms, on the effective domain.
  have h_ball : ∀ y ∈ effectiveDomain R, ‖y - x₀‖ ≤ 1 → (R a).toReal ≤ (R y).toReal :=
    fun y hy hr => by
      refine EReal.toReal_le_toReal ?_ (hR.isProper.bot_lt a).ne' hy.ne
      by_cases h : R y ≤ R x₀
      · exact hmin ⟨h, mem_closedBall_iff_norm.2 hr⟩
      · exact ha.1.trans (le_of_not_ge h)
  have ha₀ : (R a).toReal ≤ (R x₀).toReal :=
    EReal.toReal_le_toReal ha.1 (hR.isProper.bot_lt a).ne' hx₀.ne
  have hc := hR.isConvex.convexOn_toReal hR.isProper
  refine ⟨(R a).toReal, (R x₀).toReal - (R a).toReal, sub_nonneg.2 ha₀, fun y => ?_⟩
  by_cases hy : y ∈ effectiveDomain R
  swap
  · rw [notMem_effectiveDomain_iff.1 hy]
    exact le_top
  rw [← hR.isProper.coe_toReal hy, EReal.coe_le_coe_iff]
  rcases le_or_gt ‖y - x₀‖ 1 with hr | hr
  · nlinarith [h_ball y hy hr, norm_nonneg (y - x₀)]
  -- Outside the ball, compare with the point `p` at distance `1` on the segment to `y`.
  set r := ‖y - x₀‖
  have hr₀ : 0 < r := by linarith
  have h_p : (R a).toReal ≤ (1 - r⁻¹) * (R x₀).toReal + r⁻¹ * (R y).toReal := calc
    (R a).toReal ≤ (R (x₀ + r⁻¹ • (y - x₀))).toReal :=
      h_ball _ (hc.1.add_smul_sub_mem hx₀ hy
        ⟨inv_nonneg.2 hr₀.le, inv_le_one_of_one_le₀ hr.le⟩)
        (by rw [add_sub_cancel_left, norm_smul, norm_inv, Real.norm_of_nonneg hr₀.le,
          inv_mul_cancel₀ hr₀.ne'])
    _ = (R ((1 - r⁻¹) • x₀ + r⁻¹ • y)).toReal := by congr 2; module
    _ ≤ (1 - r⁻¹) * (R x₀).toReal + r⁻¹ * (R y).toReal :=
      hc.2 hx₀ hy (sub_nonneg.2 (inv_le_one_of_one_le₀ hr.le)) (inv_nonneg.2 hr₀.le)
        (sub_add_cancel 1 _)
  have h_r : r * (R a).toReal ≤ (r - 1) * (R x₀).toReal + (R y).toReal := by
    have := mul_le_mul_of_nonneg_left h_p hr₀.le
    rwa [mul_add, ← mul_assoc, ← mul_assoc, mul_sub, mul_one, mul_inv_cancel₀ hr₀.ne',
      one_mul] at this
  nlinarith

end IsClosedConvexProper

variable {R : X → EReal} {γ : ℝ}

/-- For closed convex proper `R` and `γ > 0`, the prox objective `R y + ‖y - v‖² / (2γ)` has a
minimizer: it is lower semicontinuous, and coercive by the linear lower bound.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 8.21 (i). -/
@[blueprint "ctds:lemma:prox:i"
  (title := "The proximal problem has a solution")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space,
    $R : X \to \mathbb{R} \cup \{+\infty\}$ proper, lower semicontinuous and convex, and
    $\gamma > 0$.  For every $v \in X$ the function
    $z \mapsto R(z) + \frac{1}{2\gamma}\|z - v\|^2$ attains its minimum on $X$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~8.21~(i). -/)
  (proof := /-- Pick $x_0 \in \operatorname{dom} R$.  A proper, lower semicontinuous convex
    function grows at most linearly downwards: $R(y) \ge m - C\|y - x_0\|$ for some $m$ and
    $C \ge 0$ ($R$ is bounded below on the unit ball about $x_0$ by compactness and lower
    semicontinuity, and outside it by convexity along the segment from $x_0$).  So the
    objective, whose quadratic term grows faster, exceeds its value at $x_0$ outside a large
    ball $\bar B(x_0, \rho)$.  It is lower semicontinuous, so it attains its minimum on the
    compact set $\bar B(x_0, \rho) \cap \{R \le c\}$, and this minimum is global. -/)]
theorem exists_isMinOn_prox_objective [FiniteDimensional ℝ X]
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (v : X) :
    ∃ z, IsMinOn (fun y => R y + ((‖y - v‖ ^ 2 / (2 * γ) : ℝ) : EReal)) univ z := by
  obtain ⟨x₀, hx₀⟩ := hR.isProper.nonempty
  obtain ⟨m, C, hC, hm⟩ := hR.exists_lower_bound hx₀
  set c := (R x₀).toReal + ‖x₀ - v‖ ^ 2 / (2 * γ)
  set d := ‖x₀ - v‖
  set ρ := d + 2 * γ * (C + |c - m| + C * d) + 1
  -- Minimize on the compact `K = {y | R y ≤ c} ∩ B̄(x₀, ρ)`, which contains `x₀`.
  have hρ : 0 ≤ ρ := by positivity
  have hx₀K : x₀ ∈ {y | R y ≤ c} ∩ closedBall x₀ ρ := by
    refine ⟨?_, mem_closedBall_self hρ⟩
    change R x₀ ≤ c
    rw [← hR.isProper.coe_toReal hx₀, EReal.coe_le_coe_iff]
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨z, -, hzmin⟩ := ((hR.lowerSemicontinuous.add' (continuous_coe_real_ereal.comp
      (show Continuous fun y : X => ‖y - v‖ ^ 2 / (2 * γ) by fun_prop)).lowerSemicontinuous
      fun _ => EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _))
        (Or.inr (EReal.coe_ne_top _))).lowerSemicontinuousOn _).exists_isMinOn ⟨x₀, hx₀K⟩
    ((isCompact_closedBall x₀ ρ).inter_left (hR.lowerSemicontinuous.isClosed_preimage c))
  refine ⟨z, fun y _ => ?_⟩
  change R z + ((‖z - v‖ ^ 2 / (2 * γ) : ℝ) : EReal) ≤ R y + ((‖y - v‖ ^ 2 / (2 * γ) : ℝ) : EReal)
  have hzc : R z + ((‖z - v‖ ^ 2 / (2 * γ) : ℝ) : EReal) ≤ c := by
    have h : R z + ((‖z - v‖ ^ 2 / (2 * γ) : ℝ) : EReal)
        ≤ R x₀ + ((‖x₀ - v‖ ^ 2 / (2 * γ) : ℝ) : EReal) := hzmin hx₀K
    rwa [← hR.isProper.coe_toReal hx₀, ← EReal.coe_add] at h
  by_cases hK : y ∈ {y | R y ≤ c} ∩ closedBall x₀ ρ
  · exact hzmin hK
  -- Off `K`, the objective exceeds `c`.
  refine hzc.trans ?_
  by_cases hy : y ∈ effectiveDomain R
  swap
  · rw [notMem_effectiveDomain_iff.1 hy, EReal.top_add_coe]
    exact le_top
  have hmy := hm y
  rw [← hR.isProper.coe_toReal hy, EReal.coe_le_coe_iff] at hmy
  rw [← hR.isProper.coe_toReal hy, ← EReal.coe_add, EReal.coe_le_coe_iff]
  change ¬(R y ≤ c ∧ y ∈ closedBall x₀ ρ) at hK
  rw [← hR.isProper.coe_toReal hy, EReal.coe_le_coe_iff, mem_closedBall_iff_norm, not_and_or,
    not_le, not_le] at hK
  rcases hK with hRy | hr
  · linarith [div_nonneg (sq_nonneg ‖y - v‖) (by positivity : (0 : ℝ) ≤ 2 * γ)]
  · have h_tri : ‖y - x₀‖ - d ≤ ‖y - v‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub y v x₀
      rw [norm_sub_rev v x₀] at this
      linarith
    have hs : 1 ≤ ‖y - x₀‖ - d := by
      have : 0 ≤ 2 * γ * (C + |c - m| + C * d) := by positivity
      linarith
    have h_sq : (‖y - x₀‖ - d) ^ 2 ≤ ‖y - v‖ ^ 2 := pow_le_pow_left₀ (by linarith) h_tri 2
    have h_key : 2 * γ * (c - m + C * ‖y - x₀‖) ≤ (‖y - x₀‖ - d) ^ 2 := by
      have h₁ : c - m ≤ |c - m| := le_abs_self _
      have h₂ : 2 * γ * (C + |c - m| + C * d) ≤ ‖y - x₀‖ - d := by linarith
      have h₃ : 0 ≤ 2 * γ * (|c - m| + C * d) :=
        mul_nonneg (by positivity) (add_nonneg (abs_nonneg _) (mul_nonneg hC (norm_nonneg _)))
      calc 2 * γ * (c - m + C * ‖y - x₀‖)
          ≤ 2 * γ * (|c - m| + C * d) + 2 * γ * C * (‖y - x₀‖ - d) := by
            linarith [mul_le_mul_of_nonneg_left h₁ (by positivity : (0 : ℝ) ≤ 2 * γ)]
        _ ≤ 2 * γ * (|c - m| + C * d) * (‖y - x₀‖ - d) + 2 * γ * C * (‖y - x₀‖ - d) := by
            linarith [le_mul_of_one_le_right h₃ hs]
        _ = 2 * γ * (C + |c - m| + C * d) * (‖y - x₀‖ - d) := by ring
        _ ≤ (‖y - x₀‖ - d) * (‖y - x₀‖ - d) := mul_le_mul_of_nonneg_right h₂ (by linarith)
        _ = (‖y - x₀‖ - d) ^ 2 := by ring
    have h_quad : c - m + C * ‖y - x₀‖ ≤ ‖y - v‖ ^ 2 / (2 * γ) :=
      (le_div_iff₀ (by positivity)).2 (by nlinarith)
    linarith

/-- The gradient of the prox quadratic `y ↦ ‖y - v‖² / (2γ)` at `z` is `γ⁻¹ (z - v)`. -/
theorem hasGradientAt_norm_sub_sq_div [CompleteSpace X] (v z : X) (γ : ℝ) :
    HasGradientAt (fun y => ‖y - v‖ ^ 2 / (2 * γ)) (γ⁻¹ • (z - v)) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const v).norm_sq.mul_const (2 * γ)⁻¹
  simp only [id, ← div_eq_mul_inv] at h
  refine h.congr_fderiv ?_
  ext w
  simp
  ring

/-- **Prox optimality.**  For `R` proper and convex and `γ > 0`, `z` minimizes the prox
objective `R y + ‖y - v‖² / (2γ)` if and only if `(v - z)/γ ∈ ∂R(z)`. -/
theorem isMinOn_prox_objective_iff [CompleteSpace X] (hR : IsConvex R) (hp : IsProper R)
    (hγ : 0 < γ) {v z : X} :
    IsMinOn (fun y => R y + ((‖y - v‖ ^ 2 / (2 * γ) : ℝ) : EReal)) univ z ↔
      γ⁻¹ • (v - z) ∈ subdifferential R z := by
  -- The composite Fermat rule with the convex quadratic `y ↦ ‖y - v‖² / (2γ)`.
  have hq : ConvexOn ℝ univ fun y : X => ‖y - v‖ ^ 2 / (2 * γ) := by
    have := ((convexOn_univ_norm.translate_left (-v)).pow (fun _ _ => norm_nonneg _) 2).smul
      (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ 2 * γ))
    simpa [preimage_univ, ← sub_eq_add_neg, div_eq_inv_mul] using this
  rw [show (fun y => R y + ((‖y - v‖ ^ 2 / (2 * γ) : ℝ) : EReal))
      = fun y => ((‖y - v‖ ^ 2 / (2 * γ) : ℝ) : EReal) + R y from funext fun _ => add_comm _ _,
    isMinOn_add_iff_neg_gradient_mem_subdifferential
      (hq.subset (subset_univ _) hR.convex_effectiveDomain) hR hp
      (hasGradientAt_norm_sub_sq_div v z γ).differentiableAt,
    (hasGradientAt_norm_sub_sq_div v z γ).gradient, ← smul_neg, neg_sub]

/-- **Firm nonexpansivity, pointwise.**  For proper `R`, if `(v - p)/γ ∈ ∂R(p)` and
`(w - q)/γ ∈ ∂R(q)`, then `‖p - q‖² ≤ ⟪p - q, v - w⟫`: monotonicity of `∂R`. -/
theorem norm_sub_sq_le_inner_of_mem_subdifferential (hR : IsProper R) (hγ : 0 < γ) {v w p q : X}
    (hp : γ⁻¹ • (v - p) ∈ subdifferential R p) (hq : γ⁻¹ • (w - q) ∈ subdifferential R q) :
    ‖p - q‖ ^ 2 ≤ ⟪p - q, v - w⟫ := by
  have h := inner_sub_sub_nonneg_of_mem_subdifferential hR hp hq
  rw [← smul_sub, real_inner_smul_left] at h
  have h' : 0 ≤ ⟪(v - w) - (p - q), p - q⟫ := by
    rw [show (v - w) - (p - q) = (v - p) - (w - q) by abel]
    exact (mul_nonneg_iff_of_pos_left (inv_pos.2 hγ)).1 h
  rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm] at h'
  linarith

section Properties

/-- **Existence.**  For closed, convex, proper `R` and `γ > 0`, the proximal point minimizes
`R y + ‖y - v‖² / (2γ)`. -/
theorem isMinOn_prox [FiniteDimensional ℝ X] (hR : IsClosedConvexProper R) (hγ : 0 < γ)
    (v : X) :
    IsMinOn (fun y => R y + ((‖y - v‖ ^ 2 / (2 * γ) : ℝ) : EReal)) univ (prox γ R v) := by
  rw [prox, dite_eq_left (exists_isMinOn_prox_objective hR hγ v)]
  exact (exists_isMinOn_prox_objective hR hγ v).choose_spec

/-- **Uniqueness.**  Every minimizer of `R y + ‖y - v‖² / (2γ)` is the proximal point.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 8.21 (i). -/
@[blueprint "ctds:lemma:prox:i:unique"
  (title := "The proximal problem has a unique solution")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of \cref{ctds:lemma:prox:i}, every minimizer $z$ of
    $y \mapsto R(y) + \frac{1}{2\gamma}\|y - v\|^2$ is
    $\operatorname{prox}_{\gamma R}(v)$ (\cref{ctds:eq:prox-definition}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~8.21~(i). -/)
  (proof := /-- By \cref{ctds:lemma:prox:i}, $p = \operatorname{prox}_{\gamma R}(v)$ is a
    minimizer.  By the composite Fermat rule (\cref{ctds:lemma:composite-Fermat:ii}) with the
    convex quadratic, both $z$ and $p$ satisfy $(v - z)/\gamma \in \partial R(z)$ and
    $(v - p)/\gamma \in \partial R(p)$.  Monotonicity of the subdifferential
    (\cref{ctds:sec:composite-optimization:subdifferential-monotone}) gives
    $\langle (v - z) - (v - p), z - p \rangle \ge 0$, that is $\|z - p\|^2 \le 0$. -/)]
theorem eq_prox_of_isMinOn [FiniteDimensional ℝ X]
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    {v z : X}
    (hmin : IsMinOn (fun y => R y + ((‖y - v‖ ^ 2 / (2 * γ) : ℝ) : EReal)) univ z) :
    z = prox γ R v := by
  -- Both are minimizers, so both satisfy the optimality condition; monotonicity of `∂R` then
  -- gives `‖z - prox v‖² ≤ 0`.
  have h := norm_sub_sq_le_inner_of_mem_subdifferential hR.isProper hγ
    ((isMinOn_prox_objective_iff hR.isConvex hR.isProper hγ).1 hmin)
    ((isMinOn_prox_objective_iff hR.isConvex hR.isProper hγ).1 (isMinOn_prox hR hγ v))
  rw [sub_self, inner_zero_right] at h
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm h (sq_nonneg _))))

/-- **Proximal optimality condition.**  `z = prox_{γR}(v)` if and only if `(v - z)/γ ∈ ∂R(z)`.
Equivalently, `prox_{γR} = (id + γ ∂R)⁻¹`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 8.21 (ii) and (v),
equation (8.30). -/
@[blueprint "ctds:lemma:prox:ii"
  (title := "Proximal optimality condition")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of \cref{ctds:lemma:prox:i}, for all $v, z \in X$,
    \[ z = \operatorname{prox}_{\gamma R}(v) \iff
      \frac{v - z}{\gamma} \in \partial R(z) \]
    (\cref{ctds:sec:composite-optimization:subdifferential}).  Equivalently,
    $\operatorname{prox}_{\gamma R} = (\operatorname{id} + \gamma\,\partial R)^{-1}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~8.21~(ii) and~(v), equation~(8.30). -/)
  (proof := /-- The quadratic $y \mapsto \frac{1}{2\gamma}\|y - v\|^2$ is convex and
    differentiable with gradient $(y - v)/\gamma$.  By the composite Fermat rule
    (\cref{ctds:lemma:composite-Fermat:ii}), $z$ minimizes the proximal objective if and only if
    $(v - z)/\gamma \in \partial R(z)$.  The minimizers are exactly
    $\operatorname{prox}_{\gamma R}(v)$ by \cref{ctds:lemma:prox:i} and
    \cref{ctds:lemma:prox:i:unique}. -/)]
theorem eq_prox_iff [FiniteDimensional ℝ X]
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    {v z : X} :
    z = prox γ R v ↔ γ⁻¹ • (v - z) ∈ subdifferential R z := by
  constructor
  · rintro rfl
    exact (isMinOn_prox_objective_iff hR.isConvex hR.isProper hγ).1 (isMinOn_prox hR hγ v)
  · intro h
    exact eq_prox_of_isMinOn hR hγ ((isMinOn_prox_objective_iff hR.isConvex hR.isProper hγ).2 h)

/-- For closed, convex, proper `R` and `γ > 0`, the proximal point lies in the effective domain
of `R`. -/
theorem prox_mem [FiniteDimensional ℝ X] (hR : IsClosedConvexProper R) (hγ : 0 < γ) (v : X) :
    prox γ R v ∈ effectiveDomain R :=
  mem_effectiveDomain_of_mem_subdifferential hR.isProper ((eq_prox_iff hR hγ).1 rfl)

/-- **Firm nonexpansivity.**
`‖prox_{γR}(v) - prox_{γR}(w)‖² ≤ ⟪prox_{γR}(v) - prox_{γR}(w), v - w⟫`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 8.21 (iii),
equation (8.31). -/
@[blueprint "ctds:lemma:prox:iii"
  (title := "The proximal operator is firmly nonexpansive")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of \cref{ctds:lemma:prox:i}, for all $v, w \in X$,
    \[ \bigl\|\operatorname{prox}_{\gamma R}(v) - \operatorname{prox}_{\gamma R}(w)\bigr\|^2
      \le \bigl\langle \operatorname{prox}_{\gamma R}(v) - \operatorname{prox}_{\gamma R}(w),
      v - w \bigr\rangle. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~8.21~(iii), equation~(8.31). -/)
  (proof := /-- Let $p = \operatorname{prox}_{\gamma R}(v)$ and
    $q = \operatorname{prox}_{\gamma R}(w)$.  By \cref{ctds:lemma:prox:ii},
    $(v - p)/\gamma \in \partial R(p)$ and $(w - q)/\gamma \in \partial R(q)$.  Monotonicity
    of the subdifferential (\cref{ctds:sec:composite-optimization:subdifferential-monotone})
    gives $\langle (v - w) - (p - q), p - q \rangle \ge 0$, which rearranges to the claim. -/)]
theorem norm_prox_sub_prox_sq_le [FiniteDimensional ℝ X]
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (v w : X) :
    ‖prox γ R v - prox γ R w‖ ^ 2 ≤ ⟪prox γ R v - prox γ R w, v - w⟫ :=
  norm_sub_sq_le_inner_of_mem_subdifferential hR.isProper hγ ((eq_prox_iff hR hγ).1 rfl)
    ((eq_prox_iff hR hγ).1 rfl)

/-- **Nonexpansivity.**  The proximal operator is `1`-Lipschitz.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 8.21 (iii). -/
@[blueprint "ctds:lemma:prox:iii:lipschitz"
  (title := "The proximal operator is nonexpansive")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of \cref{ctds:lemma:prox:i},
    $\operatorname{prox}_{\gamma R}$ is $1$-Lipschitz:
    $\operatorname{Lip}(\operatorname{prox}_{\gamma R}) \le 1$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~8.21~(iii). -/)
  (proof := /-- By \cref{ctds:lemma:prox:iii} and the Cauchy--Schwarz inequality,
    $\|p - q\|^2 \le \|p - q\| \, \|v - w\|$; divide by $\|p - q\|$ when $p \ne q$
    (\cref{lem:mul-norm-le-norm-of-mul-norm-sq-le-inner}). -/)]
theorem lipschitzWith_prox [FiniteDimensional ℝ X]
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ) :
    LipschitzWith 1 (prox γ R) := by
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    ← one_mul ‖prox γ R v - prox γ R w‖]
  -- `1 ‖Δ‖² ≤ ⟪Δ, v - w⟫` by firm nonexpansivity, then Cauchy–Schwarz
  refine mul_norm_le_norm_of_mul_norm_sq_le_inner ?_
  rw [one_mul]
  exact norm_prox_sub_prox_sq_le hR hγ v w

-- Port: `../predictiveCoding/Research/Foundations/Convex/MoreauEnvelope.lean`,
-- `cocoerciveWith_prox_of_isStronglyConvex` (line 308); restated with Mathlib's `StrongConvexOn` on
-- the effective domain instead of PC's `IsStronglyConvex`, and without `0 ≤ ν`.  Proof as PC:
-- strong monotonicity of `∂R`
-- (PC `IsStronglyConvex.mul_norm_sub_sq_le_inner_of_mem_subdifferential`,
-- `Convex/Strong.lean:200`) at the optimality conditions `(v - p)/γ ∈ ∂R(p)`, `(w - q)/γ ∈ ∂R(q)`.
/-- **Strongly convex regularizer.**  If `R` is closed convex proper and `ν`-strongly convex on its
effective domain, then `(1 + γν) ‖prox v - prox w‖² ≤ ⟪prox v - prox w, v - w⟫`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 8.21 (iv),
equation (8.32). -/
@[blueprint "ctds:lemma:prox:iv"
  (title := "Proximal operator of a strongly convex function")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space,
    $R : X \to \mathbb{R} \cup \{+\infty\}$ proper, lower semicontinuous and convex, strongly
    convex with parameter $\nu$ on $\operatorname{dom} R$, and $\gamma > 0$.  Then, for all
    $v, w \in X$,
    \[ (1 + \gamma\nu) \bigl\|\operatorname{prox}_{\gamma R}(v)
      - \operatorname{prox}_{\gamma R}(w)\bigr\|^2
      \le \bigl\langle \operatorname{prox}_{\gamma R}(v) - \operatorname{prox}_{\gamma R}(w),
      v - w \bigr\rangle. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~8.21~(iv), equation~(8.32). -/)
  (proof := /-- Let $p = \operatorname{prox}_{\gamma R}(v)$ and
    $q = \operatorname{prox}_{\gamma R}(w)$, so that $(v - p)/\gamma \in \partial R(p)$ and
    $(w - q)/\gamma \in \partial R(q)$ by the proximal optimality condition.  The
    subdifferential of a $\nu$-strongly convex function is $\nu$-strongly monotone:
    $\langle s_p - s_q, p - q \rangle \ge \nu \|p - q\|^2$ for subgradients $s_p, s_q$, by
    adding the two strong subgradient inequalities
    (\cref{lem:strongConvexOn-add-inner-add-le-of-mem-subdifferential}).  With
    $s_p = (v - p)/\gamma$ and $s_q = (w - q)/\gamma$ this reads
    $\langle (v - w) - (p - q), p - q \rangle \ge \gamma\nu \|p - q\|^2$, which rearranges
    to the claim. -/)]
theorem StrongConvexOn.mul_norm_prox_sub_prox_sq_le [FiniteDimensional ℝ X] {ν : ℝ}
    (hRν : StrongConvexOn (effectiveDomain R) ν fun x => (R x).toReal)
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ)
    (v w : X) :
    (1 + γ * ν) * ‖prox γ R v - prox γ R w‖ ^ 2 ≤ ⟪prox γ R v - prox γ R w, v - w⟫ := by
  set p := prox γ R v
  set q := prox γ R w
  -- the strong subgradient inequalities at `p` and `q`, with the subgradients
  -- `(v - p)/γ ∈ ∂R(p)` and `(w - q)/γ ∈ ∂R(q)`, added
  have h1 := hRν.add_inner_add_le_of_mem_subdifferential hR.isProper
    ((eq_prox_iff hR hγ).1 (rfl : p = prox γ R v)) (prox_mem hR hγ w)
  have h2 := hRν.add_inner_add_le_of_mem_subdifferential hR.isProper
    ((eq_prox_iff hR hγ).1 (rfl : q = prox γ R w)) (prox_mem hR hγ v)
  rw [real_inner_smul_left, norm_sub_rev q p] at h1
  rw [real_inner_smul_left] at h2
  have key : ⟪v - p, q - p⟫ + ⟪w - q, p - q⟫ = ‖p - q‖ ^ 2 - ⟪p - q, v - w⟫ := by
    rw [show q - p = -(p - q) by abel, inner_neg_right, neg_add_eq_sub, ← inner_sub_left,
      show w - q - (v - p) = (p - q) - (v - w) by abel, inner_sub_left,
      real_inner_self_eq_norm_sq, real_inner_comm]
  have hsum : γ⁻¹ * (⟪v - p, q - p⟫ + ⟪w - q, p - q⟫) + ν * ‖p - q‖ ^ 2 ≤ 0 := by linarith
  rw [key] at hsum
  have := mul_le_mul_of_nonneg_left hsum hγ.le
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul, mul_zero] at this
  nlinarith

-- Port: `../predictiveCoding/Research/Foundations/Convex/MoreauEnvelope.lean`,
-- `lipschitzWith_prox_of_isStronglyConvex` (line 329); restated as above.  Proof as PC: divide
-- `StrongConvexOn.mul_norm_prox_sub_prox_sq_le` by `(1 + γν) ‖prox v - prox w‖` after
-- Cauchy–Schwarz.
/-- **Strongly convex regularizer, Lipschitz bound.**  If `R` is closed convex proper and
`ν`-strongly convex on its effective domain with `ν ≥ 0`, then `prox_{γR}` is
`(1 + γν)⁻¹`-Lipschitz.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 8.21 (iv). -/
@[blueprint "ctds:lemma:prox:iv:lipschitz"
  (title := "Proximal operator of a strongly convex function: Lipschitz bound")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of \cref{ctds:lemma:prox:iv}, with $\nu \ge 0$,
    $\operatorname{Lip}(\operatorname{prox}_{\gamma R}) \le (1 + \gamma\nu)^{-1}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~8.21~(iv). -/)
  (proof := /-- By \cref{ctds:lemma:prox:iv} and the Cauchy--Schwarz inequality,
    $(1 + \gamma\nu) \|p - q\|^2 \le \|p - q\| \, \|v - w\|$; divide by $\|p - q\|$ when
    $p \ne q$ (\cref{lem:mul-norm-le-norm-of-mul-norm-sq-le-inner}), and then by
    $1 + \gamma\nu > 0$. -/)]
theorem StrongConvexOn.lipschitzWith_prox [FiniteDimensional ℝ X] {ν : ℝ}
    (hRν : StrongConvexOn (effectiveDomain R) ν fun x => (R x).toReal)
    (hR : IsClosedConvexProper R)
    (hν : 0 ≤ ν)
    (hγ : 0 < γ) :
    LipschitzWith (1 + γ * ν)⁻¹.toNNReal (prox γ R) := by
  have hpos : 0 < 1 + γ * ν := by positivity
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  rw [Real.coe_toNNReal _ (inv_nonneg.2 hpos.le), dist_eq_norm, dist_eq_norm, inv_mul_eq_div,
    le_div_iff₀' hpos]
  -- `(1 + γν) ‖Δ‖² ≤ ⟪Δ, v - w⟫`, then Cauchy–Schwarz
  exact mul_norm_le_norm_of_mul_norm_sq_le_inner (hRν.mul_norm_prox_sub_prox_sq_le hR hγ v w)

end Properties

/-! ## Projection onto a closed convex set -/

namespace ConvexAnalysis

/-- `proj[C]`: the Euclidean projection onto `C`, the proximal operator of the indicator of `C`. -/
scoped notation "proj[" C "]" => prox 1 (Set.convexIndicator C)

end ConvexAnalysis

open Function
open scoped ConvexAnalysis Lipschitz NNReal ENNReal Topology

section Projection

variable [FiniteDimensional ℝ X] {C : Set X}

/-- For a nonempty closed convex `C` and `γ > 0`, `prox γ ι_C x` is the unique point of `C`
nearest to `x`. -/
@[blueprint "lem:eq-prox-convexIndicator-iff-isMinOn"
  (title := "The projection is the nearest point")
  (latexEnv := "lemma")
  (statement := /-- Let $C$ be a nonempty closed convex subset of a finite-dimensional real inner
    product space, $\gamma > 0$ and $\iota_C$ the indicator of $C$.  Then
    $p = \operatorname{prox}_{\gamma \iota_C}(x)$ if and only if $p \in C$ and
    $\|x - p\| \le \|x - y\|$ for all $y \in C$. -/)
  (proof := /-- The prox objective is $\iota_C(y) + \|y - x\|^2 / (2\gamma)$, which is $+\infty$
    off $C$ and an increasing function of $\|x - y\|$ on $C$: its minimizers are the nearest
    points of $C$.  The prox of the closed convex proper function $\iota_C$ is its unique
    minimizer. -/)]
theorem eq_prox_convexIndicator_iff_isMinOn {x p : X}
    (hne : C.Nonempty)
    (hconv : Convex ℝ C)
    (hcl : IsClosed C)
    (hγ : 0 < γ) :
    p = prox γ C.convexIndicator x ↔ p ∈ C ∧ IsMinOn (fun y => ‖x - y‖) C p := by
  have hR := isClosedConvexProper_convexIndicator hne hconv hcl
  -- on `C` the prox objective is an increasing function of `‖x - y‖`
  have hq : ∀ z y : X, ‖x - z‖ ≤ ‖x - y‖ ↔ ‖z - x‖ ^ 2 / (2 * γ) ≤ ‖y - x‖ ^ 2 / (2 * γ) := by
    intro z y
    rw [div_le_div_iff_of_pos_right (by positivity), sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_sub_rev z, norm_sub_rev y]
  constructor
  · intro hpx
    -- the proximal point lies in the effective domain `C` of `ι_C`
    have hp : p ∈ C := by
      simpa [hpx] using prox_mem hR hγ x
    -- and minimizes the prox objective
    have hmin := hpx ▸ isMinOn_prox hR hγ x
    refine ⟨hp, fun y hy => (hq _ _).2 ?_⟩
    simpa [hp, hy] using hmin (mem_univ y)
  · rintro ⟨hp, hmin⟩
    refine eq_prox_of_isMinOn hR hγ fun y _ => ?_
    by_cases hy : y ∈ C
    · simpa [hp, hy] using (hq p y).1 (hmin hy)
    · simp [hy]

/-- **Projection characterization.**  For a nonempty closed convex `C` and `γ > 0`,
`p = prox γ ι_C x` if and only if `p ∈ C` and `⟪x - p, y - p⟫ ≤ 0` for every `y ∈ C`. -/
@[blueprint "lem:eq-prox-convexIndicator-iff"
  (title := "Projection characterization")
  (latexEnv := "lemma")
  (statement := /-- Let $C$ be a nonempty closed convex subset of a finite-dimensional real inner
    product space and $\gamma > 0$.  Then $p = \operatorname{prox}_{\gamma \iota_C}(x)$ if and
    only if $p \in C$ and $\langle x - p, y - p \rangle \le 0$ for all $y \in C$. -/)
  (proof := /-- The proximal optimality condition reads $\gamma^{-1}(x - p) \in
    \partial \iota_C(p)$, and the subgradients of $\iota_C$ at $p \in C$ are the $s$ with
    $\langle s, y - p \rangle \le 0$ for all $y \in C$ (the normal cone). -/)]
theorem eq_prox_convexIndicator_iff {x p : X}
    (hne : C.Nonempty)
    (hconv : Convex ℝ C)
    (hcl : IsClosed C)
    (hγ : 0 < γ) :
    p = prox γ C.convexIndicator x ↔ p ∈ C ∧ ∀ y ∈ C, ⟪x - p, y - p⟫ ≤ 0 := by
  have hR := isClosedConvexProper_convexIndicator hne hconv hcl
  -- the proximal optimality condition: `γ⁻¹ (x - p) ∈ ∂ι_C(p)`
  rw [eq_prox_iff hR hγ]
  -- for `p, y ∈ C` the subgradient inequality of `ι_C` reads `γ⁻¹ ⟪x - p, y - p⟫ ≤ 0`
  have hineq : ∀ y ∈ C, p ∈ C → (C.convexIndicator p + ((⟪γ⁻¹ • (x - p), y - p⟫ : ℝ) : EReal)
      ≤ C.convexIndicator y ↔ ⟪x - p, y - p⟫ ≤ 0) := by
    intro y hy hp
    simp only [Set.convexIndicator_of_mem hp, Set.convexIndicator_of_mem hy, zero_add,
      EReal.coe_nonpos]
    rw [real_inner_smul_left, inv_mul_le_iff₀ hγ, mul_zero]
  constructor
  · intro h
    -- a proper function has subgradients only on its effective domain `C`
    have hp : p ∈ C := by
      simpa using mem_effectiveDomain_of_mem_subdifferential hR.isProper h
    exact ⟨hp, fun y hy => (hineq y hy hp).1 (h y)⟩
  · rintro ⟨hp, h⟩ y
    by_cases hy : y ∈ C
    · exact (hineq y hy hp).2 (h y hy)
    · simp [hy]

-- Point, orthant and box projections.  Ports: `../predictiveCoding/Research/Foundations/Convex/
-- Regularizers.lean`, `prox_indicator_nonneg_apply` (line 483) and `prox_indicator_box_apply`
-- (line 532), restated with `Set.convexIndicator` and `saturation`.  Their proofs go through the
-- separable rule (`prox_separable_apply`, `MoreauEnvelope.lean`); here the projection
-- characterization `eq_prox_convexIndicator_iff` gives a direct proof, componentwise.

/-- The projection onto a single point `p` is the constant map `p`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 8.4.1. -/
@[blueprint "ctds:table:prox-catalog:proj-point"
  (title := "Projection onto a point")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space, $p \in X$ and
    $\gamma > 0$.  Then $\operatorname{prox}_{\gamma \iota_{\{p\}}}(v) = p$ for every $v \in X$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~8.4.1. -/)
  (proof := /-- $p$ is the only point of $\{p\}$, so it is the nearest one
    (\cref{lem:eq-prox-convexIndicator-iff-isMinOn}). -/)]
theorem prox_convexIndicator_singleton (hγ : 0 < γ) (p v : X) :
    prox γ ({p} : Set X).convexIndicator v = p := by
  refine ((eq_prox_convexIndicator_iff_isMinOn (singleton_nonempty p) (convex_singleton p)
    isClosed_singleton hγ).2 ⟨rfl, fun y hy => ?_⟩).symm
  rw [mem_singleton_iff.1 hy]
  exact le_rfl

end Projection

section Coordinates

variable {ι : Type*} [Fintype ι] {γ : ℝ}

omit [Fintype ι] in
/-- A set of `ℝ^ι` given by constraints `yⱼ ∈ Sⱼ` on the coordinates is nonempty when each `Sⱼ`
is. -/
@[blueprint "lem:nonempty-setOf-forall-apply-mem"
  (title := "Coordinatewise constraint sets are nonempty")
  (latexEnv := "lemma")
  (statement := /-- Let $\iota$ be an index type and $S_j \subseteq \mathbb{R}$ nonempty for every
    $j \in \iota$.  Then $\{ y \in \mathbb{R}^{\iota} : y_j \in S_j \text{ for every } j \}$ is
    nonempty. -/)
  (proof := /-- Choose $y_j \in S_j$ for every $j$. -/)]
theorem nonempty_setOf_forall_apply_mem {S : ι → Set ℝ} (hne : ∀ j, (S j).Nonempty) :
    {y : EuclideanSpace ℝ ι | ∀ j, y j ∈ S j}.Nonempty :=
  ⟨WithLp.toLp 2 fun j => (hne j).some, fun j => (hne j).some_mem⟩

omit [Fintype ι] in
/-- A set of `ℝ^ι` given by convex constraints `yⱼ ∈ Sⱼ` on the coordinates is convex. -/
@[blueprint "lem:convex-setOf-forall-apply-mem"
  (title := "Coordinatewise convex constraint sets are convex")
  (latexEnv := "lemma")
  (statement := /-- Let $\iota$ be an index type and $S_j \subseteq \mathbb{R}$ convex for every
    $j \in \iota$.  Then $\{ y \in \mathbb{R}^{\iota} : y_j \in S_j \text{ for every } j \}$ is
    convex. -/)
  (proof := /-- Convex combinations act coordinatewise, and each $S_j$ is convex. -/)]
theorem convex_setOf_forall_apply_mem {S : ι → Set ℝ} (hconv : ∀ j, Convex ℝ (S j)) :
    Convex ℝ {y : EuclideanSpace ℝ ι | ∀ j, y j ∈ S j} := by
  intro x hx y hy a b ha hb hab j
  simpa using hconv j (hx j) (hy j) ha hb hab

omit [Fintype ι] in
/-- A set of `ℝ^ι` given by closed constraints `yⱼ ∈ Sⱼ` on the coordinates is closed. -/
@[blueprint "lem:isClosed-setOf-forall-apply-mem"
  (title := "Coordinatewise closed constraint sets are closed")
  (latexEnv := "lemma")
  (statement := /-- Let $\iota$ be an index type and $S_j \subseteq \mathbb{R}$ closed for every
    $j \in \iota$.  Then $\{ y \in \mathbb{R}^{\iota} : y_j \in S_j \text{ for every } j \}$, with
    the Euclidean norm, is closed. -/)
  (proof := /-- It is the intersection of the preimages of the closed sets $S_j$ under the
    continuous coordinate maps. -/)]
theorem isClosed_setOf_forall_apply_mem {S : ι → Set ℝ} (hcl : ∀ j, IsClosed (S j)) :
    IsClosed {y : EuclideanSpace ℝ ι | ∀ j, y j ∈ S j} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun j => (hcl j).preimage (by fun_prop)

/-- The projection onto the nonnegative orthant is the positive part, `max 0 (vᵢ)`
componentwise.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 8.4.1. -/
@[blueprint "ctds:table:prox-catalog:proj-nonneg"
  (title := "Projection onto the nonnegative orthant")
  (latexEnv := "lemma")
  (statement := /-- Let $\gamma > 0$ and $v \in \mathbb{R}^{d}$.  Then
    $\operatorname{prox}_{\gamma \iota_{\mathbb{R}^{d}_{\ge 0}}}(v) = \operatorname{relu}(v)$,
    that is, $\bigl[\operatorname{prox}_{\gamma \iota_{\mathbb{R}^{d}_{\ge 0}}}(v)\bigr]_i
    = \max\{0, v_i\}$ for every $i$.  The index set is any finite type.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~8.4.1. -/)
  (proof := /-- Let $p_i = \max\{0, v_i\}$.  Then $p \ge 0$, and for $y \ge 0$,
    $\langle v - p, y - p \rangle = \sum_i (v_i - p_i)(y_i - p_i) \le 0$ term by term: where
    $v_i \ge 0$ the factor $v_i - p_i$ vanishes, and where $v_i < 0$ it is negative while
    $y_i - p_i = y_i \ge 0$.  Conclude by \cref{lem:eq-prox-convexIndicator-iff}. -/)]
theorem prox_convexIndicator_nonneg_apply (hγ : 0 < γ) (v : EuclideanSpace ℝ ι) (i : ι) :
    prox γ (Set.convexIndicator {x : EuclideanSpace ℝ ι | ∀ j, 0 ≤ x j}) v i = max 0 (v i) := by
  have hne := nonempty_setOf_forall_apply_mem (ι := ι) fun _ => nonempty_Ici (a := (0 : ℝ))
  have hconv := convex_setOf_forall_apply_mem (ι := ι) fun _ => convex_Ici (0 : ℝ)
  have hcl := isClosed_setOf_forall_apply_mem (ι := ι) fun _ => isClosed_Ici (a := (0 : ℝ))
  -- `p = max 0 v` satisfies the projection characterization, term by term
  set p : EuclideanSpace ℝ ι := WithLp.toLp 2 fun j => max 0 (v j)
  have hp : p = prox γ (Set.convexIndicator {x : EuclideanSpace ℝ ι | ∀ j, 0 ≤ x j}) v := by
    refine (eq_prox_convexIndicator_iff hne hconv hcl hγ).2
      ⟨fun j => le_max_left 0 (v j), fun y hy => ?_⟩
    rw [PiLp.inner_apply]
    refine Finset.sum_nonpos fun j _ => ?_
    have hyj : 0 ≤ y j := hy j
    simp only [PiLp.sub_apply, p, RCLike.inner_apply, conj_trivial]
    -- the term vanishes where `vⱼ ≥ 0`, and is `vⱼ yⱼ ≤ 0` where `vⱼ < 0`
    simp only [max_def]
    split_ifs <;> nlinarith
  rw [← hp]

/-- The projection onto the box `{x | a ≤ x ≤ b}` is the saturation `sat_{[a,b]}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 8.4.1. -/
@[blueprint "ctds:table:prox-catalog:proj-box"
  (title := "Projection onto a box")
  (latexEnv := "lemma")
  (statement := /-- Let $\gamma > 0$, $a, b \in \mathbb{R}^{d}$ with $a \le b$ and
    $v \in \mathbb{R}^{d}$.  Then
    $\operatorname{prox}_{\gamma \iota_{[a, b]}}(v) = \operatorname{sat}_{[a, b]}(v)$
    (\cref{ctds:eq:saturation}), where $[a, b] = \{x : a \le x \le b\}$ componentwise.  The
    bounds may differ from component to component, and the index set is any finite type.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~8.4.1. -/)
  (proof := /-- Let $p_i = \min\{b_i, \max\{a_i, v_i\}\}$ (\cref{lem:saturation-coe-apply}).
    Then $p \in [a, b]$, and for $y \in [a, b]$ each term $(v_i - p_i)(y_i - p_i)$ is
    nonpositive: it vanishes when $a_i \le v_i \le b_i$; when $v_i < a_i$, $p_i = a_i \le y_i$;
    when $v_i > b_i$, $p_i = b_i \ge y_i$.  Conclude by \cref{lem:eq-prox-convexIndicator-iff}. -/)]
theorem prox_convexIndicator_box_apply {a b : ι → ℝ}
    (hab : ∀ j, a j ≤ b j)
    (hγ : 0 < γ)
    (v : EuclideanSpace ℝ ι)
    (i : ι) :
    prox γ (Set.convexIndicator {x : EuclideanSpace ℝ ι | ∀ j, x j ∈ Icc (a j) (b j)}) v i =
      saturation (fun j => (a j : EReal)) (fun j => (b j : EReal)) (fun j => v j) i := by
  have hne := nonempty_setOf_forall_apply_mem fun j => nonempty_Icc.2 (hab j)
  have hconv := convex_setOf_forall_apply_mem (ι := ι) fun j => convex_Icc (a j) (b j)
  have hcl := isClosed_setOf_forall_apply_mem (ι := ι) fun j => isClosed_Icc (a := a j) (b := b j)
  rw [saturation_coe_apply]
  -- `p = min b (max a v)` satisfies the projection characterization, term by term
  set p : EuclideanSpace ℝ ι := WithLp.toLp 2 fun j => min (b j) (max (a j) (v j))
  have hp : p = prox γ (Set.convexIndicator
      {x : EuclideanSpace ℝ ι | ∀ j, x j ∈ Icc (a j) (b j)}) v := by
    refine (eq_prox_convexIndicator_iff hne hconv hcl hγ).2
      ⟨fun j => ⟨le_min (hab j) (le_max_left _ _), min_le_left _ _⟩, fun y hy => ?_⟩
    rw [PiLp.inner_apply]
    refine Finset.sum_nonpos fun j _ => ?_
    have hyj : y j ∈ Icc (a j) (b j) := hy j
    simp only [PiLp.sub_apply, p, RCLike.inner_apply, conj_trivial]
    -- the term vanishes where `aⱼ ≤ vⱼ ≤ bⱼ`; otherwise `pⱼ` is the bound on the side of `vⱼ`
    simp only [min_def, max_def]
    split_ifs <;> nlinarith [hyj.1, hyj.2, hab j]
  rw [← hp]

/-- The projection onto `D_b = {y | y ≤ b}` is the componentwise minimum `min (vᵢ) (bᵢ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 8.4.1. -/
@[blueprint "ctds:table:prox-catalog:proj-le"
  (title := "Projection onto a translated nonpositive orthant")
  (latexEnv := "lemma")
  (statement := /-- Let $\gamma > 0$, $b \in \mathbb{R}^{d}$ and
    $D_b = \{y \in \mathbb{R}^{d} : y \le b\}$ (componentwise).  Then
    $\bigl[\operatorname{prox}_{\gamma \iota_{D_b}}(v)\bigr]_i = \min\{v_i, b_i\}$ for every
    $v$ and $i$.  The index set is any finite type.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~8.4.1. -/)
  (proof := /-- Let $p_i = \min\{v_i, b_i\}$.  Then $p \in D_b$, and for $y \in D_b$ each term
    $(v_i - p_i)(y_i - p_i)$ is nonpositive: it vanishes when $v_i \le b_i$, and otherwise
    $v_i - b_i > 0$ and $y_i - b_i \le 0$.  Conclude by
    \cref{lem:eq-prox-convexIndicator-iff}. -/)]
theorem prox_convexIndicator_le_apply (hγ : 0 < γ) (b v : EuclideanSpace ℝ ι) (i : ι) :
    prox γ (Set.convexIndicator {y : EuclideanSpace ℝ ι | ∀ j, y j ≤ b j}) v i =
      min (v i) (b i) := by
  have hne := nonempty_setOf_forall_apply_mem fun j => nonempty_Iic (a := b j)
  have hconv := convex_setOf_forall_apply_mem (ι := ι) fun j => convex_Iic (b j)
  have hcl := isClosed_setOf_forall_apply_mem (ι := ι) fun j => isClosed_Iic (a := b j)
  -- `p = min v b` satisfies the projection characterization, term by term
  set p : EuclideanSpace ℝ ι := WithLp.toLp 2 fun j => min (v j) (b j)
  have hp : p = prox γ (Set.convexIndicator {y : EuclideanSpace ℝ ι | ∀ j, y j ≤ b j}) v := by
    refine (eq_prox_convexIndicator_iff hne hconv hcl hγ).2
      ⟨fun j => min_le_right _ _, fun y hy => ?_⟩
    rw [PiLp.inner_apply]
    refine Finset.sum_nonpos fun j _ => ?_
    have hyj : y j ≤ b j := hy j
    simp only [PiLp.sub_apply, p, RCLike.inner_apply, conj_trivial]
    -- the term vanishes where `vⱼ ≤ bⱼ`, and is `(vⱼ - bⱼ)(yⱼ - bⱼ) ≤ 0` otherwise
    simp only [min_def]
    split_ifs <;> nlinarith
  rw [← hp]

/-- **Proximal sensitivity of box projections.**  If the bounds `α(u) ≤ β(u)` of a box depend
`ℓ_α`- and `ℓ_β`-Lipschitz on a parameter `u`, then the projection onto the box is
`√(ℓ_α² + ℓ_β²)`-Lipschitz in `u`, uniformly in the projected point.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E8.16 (ii). -/
@[blueprint "ctds:ex:prox-parameter-sensitivity:ii"
  (title := "Parameter sensitivity of box projections")
  (latexEnv := "lemma")
  (statement := /-- Let $\gamma > 0$, let $\mathcal{U}$ be a metric space and let
    $\alpha, \beta : \mathcal{U} \to \mathbb{R}^{d}$ be Lipschitz with constants $\ell_\alpha$
    and $\ell_\beta$ and $\alpha(u) \le \beta(u)$ componentwise.  Let $\mathcal{R}_u$ be the
    indicator function of the box $\{y : \alpha(u) \le y \le \beta(u)\}$.  Then
    $\sqrt{\ell_\alpha^2 + \ell_\beta^2}$ is a proximal sensitivity bound of $\mathcal{R}_u$:
    \[ \bigl\|\operatorname{prox}_{\gamma \mathcal{R}_u}(w)
      - \operatorname{prox}_{\gamma \mathcal{R}_v}(w)\bigr\|_2
      \le \sqrt{\ell_\alpha^2 + \ell_\beta^2} \, d_{\mathcal{U}}(u, v) \]
    for all $w \in \mathbb{R}^{d}$ and $u, v \in \mathcal{U}$.  The index set is any finite
    type.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E8.16~(ii). -/)
  (proof := /-- By \cref{ctds:table:prox-catalog:proj-box}, the $i$-th component of the
    projection is $\min\{\beta_i(u), \max\{\alpha_i(u), w_i\}\}$.  For real numbers,
    $|\max\{a, t\} - \max\{a', t\}| \le |a - a'|$ and
    $|\min\{a, t\} - \min\{a', t'\}| \le \max\{|a - a'|, |t - t'|\}$, so the $i$-th component
    changes by at most $\max\{|\alpha_i(u) - \alpha_i(v)|, |\beta_i(u) - \beta_i(v)|\}$.
    Squaring and summing, the squared distance is at most
    $\|\alpha(u) - \alpha(v)\|_2^2 + \|\beta(u) - \beta(v)\|_2^2
    \le (\ell_\alpha^2 + \ell_\beta^2) d_{\mathcal{U}}(u, v)^2$; take square roots. -/)]
theorem norm_prox_convexIndicator_box_sub_le {U : Type*} [MetricSpace U]
    {α β : U → EuclideanSpace ℝ ι} {ℓα ℓβ : NNReal}
    (hα : LipschitzWith ℓα α)
    (hβ : LipschitzWith ℓβ β)
    (hαβ : ∀ u j, α u j ≤ β u j)
    (hγ : 0 < γ)
    (w : EuclideanSpace ℝ ι)
    (u v : U) :
    ‖prox γ (Set.convexIndicator {y : EuclideanSpace ℝ ι | ∀ j, y j ∈ Icc (α u j) (β u j)}) w -
        prox γ (Set.convexIndicator {y : EuclideanSpace ℝ ι | ∀ j, y j ∈ Icc (α v j) (β v j)}) w‖
      ≤ √((ℓα : ℝ) ^ 2 + (ℓβ : ℝ) ^ 2) * dist u v := by
  -- the squared distance between the bounds, as a sum over coordinates
  have hdist : ∀ {f : U → EuclideanSpace ℝ ι} {ℓ : NNReal}, LipschitzWith ℓ f →
      ∑ i, (f u i - f v i) ^ 2 ≤ (ℓ : ℝ) ^ 2 * dist u v ^ 2 := fun {f ℓ} hf => by
    have h := pow_le_pow_left₀ dist_nonneg (hf.dist_le_mul u v) 2
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), mul_pow] at h
    simpa [Real.dist_eq, sq_abs] using h
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
  -- each coordinate moves by at most `max |Δαᵢ| |Δβᵢ|`
  calc ∑ i, ‖(prox γ (Set.convexIndicator
          {y : EuclideanSpace ℝ ι | ∀ j, y j ∈ Icc (α u j) (β u j)}) w -
        prox γ (Set.convexIndicator
          {y : EuclideanSpace ℝ ι | ∀ j, y j ∈ Icc (α v j) (β v j)}) w) i‖ ^ 2
      ≤ ∑ i, ((α u i - α v i) ^ 2 + (β u i - β v i) ^ 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [PiLp.sub_apply, prox_convexIndicator_box_apply (hαβ u) hγ,
          prox_convexIndicator_box_apply (hαβ v) hγ, saturation_coe_apply, saturation_coe_apply,
          Real.norm_eq_abs, sq_abs]
        have h := (abs_min_sub_min_le_max (β u i) (max (α u i) (w i)) (β v i)
          (max (α v i) (w i))).trans (max_le_max le_rfl
          ((abs_max_sub_max_le_max (α u i) (w i) (α v i) (w i)).trans
            (by rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)])))
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
        rw [sq_abs] at h2
        refine h2.trans ?_
        rcases le_total |β u i - β v i| |α u i - α v i| with hm | hm
        · rw [max_eq_right hm, sq_abs]
          nlinarith [sq_nonneg (β u i - β v i)]
        · rw [max_eq_left hm, sq_abs]
          nlinarith [sq_nonneg (α u i - α v i)]
    _ = ∑ i, (α u i - α v i) ^ 2 + ∑ i, (β u i - β v i) ^ 2 := Finset.sum_add_distrib
    _ ≤ ((ℓα : ℝ) ^ 2 + (ℓβ : ℝ) ^ 2) * dist u v ^ 2 := by
        nlinarith [hdist hα, hdist hβ]

/-- **Proximal sensitivity of projections onto `{y | y ≤ b}`.**  If the bound `b(u)` depends
`ℓ_b`-Lipschitz on a parameter `u`, then the projection onto `{y | y ≤ b(u)}` is `ℓ_b`-Lipschitz
in `u`, uniformly in the projected point.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E8.16 (ii). -/
@[blueprint "ctds:ex:prox-parameter-sensitivity:ii:orthant"
  (title := "Parameter sensitivity of orthant projections")
  (latexEnv := "lemma")
  (statement := /-- Let $\gamma > 0$, let $\mathcal{U}$ be a metric space and let
    $b : \mathcal{U} \to \mathbb{R}^{d}$ be Lipschitz with constant $\ell_b$.  Let
    $\mathcal{R}_u$ be the indicator function of the orthant $\{y : y \le b(u)\}$.  Then $\ell_b$
    is a proximal sensitivity bound of $\mathcal{R}_u$:
    \[ \bigl\|\operatorname{prox}_{\gamma \mathcal{R}_u}(w)
      - \operatorname{prox}_{\gamma \mathcal{R}_v}(w)\bigr\|_2
      \le \ell_b \, d_{\mathcal{U}}(u, v) \]
    for all $w \in \mathbb{R}^{d}$ and $u, v \in \mathcal{U}$.  The index set is any finite
    type.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E8.16~(ii). -/)
  (proof := /-- By \cref{ctds:table:prox-catalog:proj-le}, the projection is
    $\min\{w, b(u)\}$ componentwise, and
    $|\min\{w_i, b_i(u)\} - \min\{w_i, b_i(v)\}| \le |b_i(u) - b_i(v)|$.  Squaring and summing,
    the distance is at most $\|b(u) - b(v)\|_2 \le \ell_b \, d_{\mathcal{U}}(u, v)$. -/)]
theorem norm_prox_convexIndicator_le_sub_le {U : Type*} [MetricSpace U]
    {b : U → EuclideanSpace ℝ ι} {ℓb : NNReal}
    (hb : LipschitzWith ℓb b)
    (hγ : 0 < γ)
    (w : EuclideanSpace ℝ ι)
    (u v : U) :
    ‖prox γ (Set.convexIndicator {y : EuclideanSpace ℝ ι | ∀ j, y j ≤ b u j}) w -
        prox γ (Set.convexIndicator {y : EuclideanSpace ℝ ι | ∀ j, y j ≤ b v j}) w‖
      ≤ ℓb * dist u v := by
  have h := pow_le_pow_left₀ dist_nonneg (hb.dist_le_mul u v) 2
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)] at h
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine (Finset.sum_le_sum fun i _ => ?_).trans h
  -- each coordinate moves by at most `|Δbᵢ|`
  rw [PiLp.sub_apply, prox_convexIndicator_le_apply hγ, prox_convexIndicator_le_apply hγ,
    Real.norm_eq_abs, Real.dist_eq]
  have h := (abs_min_sub_min_le_max (w i) (b u i) (w i) (b v i)).trans
    (by rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)])
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

end Coordinates
