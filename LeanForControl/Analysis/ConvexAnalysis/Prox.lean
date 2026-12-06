import LeanForControl.Analysis.ConvexAnalysis.Subdifferential
import Mathlib.Order.Filter.Extr
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Basic.Real.Sign
import LeanForControl.Analysis.Lipschitz
import Architect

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

## Projection onto a closed convex set

The Euclidean projection onto a nonempty closed convex `C` is `prox` of the indicator `ι_C`
(any `γ > 0`; the notation `proj[C]` uses `γ = 1`, after `open scoped ConvexAnalysis`).

* `eq_prox_convexIndicator_iff_isMinOn` — it is the unique nearest point of `C`.
* `eq_prox_convexIndicator_iff` — the variational characterization `⟪x - p, y - p⟫ ≤ 0`.
-/

open Set Filter Metric
open scoped RealInnerProductSpace Gradient

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

open scoped Classical in
/-- The *proximal operator* of `γR`: a minimizer of `y ↦ R y + ‖y - v‖² / (2γ)`, and `v` when
there is none.  For `R` closed, convex and proper and `γ > 0` the minimizer exists and is
unique; otherwise (`γ ≤ 0`, or several minimizers) it is an unspecified one of them. -/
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
minimizer: it is lower semicontinuous, and coercive by the linear lower bound. -/
theorem exists_isMinOn_prox_objective [FiniteDimensional ℝ X] (hR : IsClosedConvexProper R)
    (hγ : 0 < γ) (v : X) :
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

/-- **Uniqueness.**  Every minimizer of `R y + ‖y - v‖² / (2γ)` is the proximal point. -/
theorem eq_prox_of_isMinOn [FiniteDimensional ℝ X] (hR : IsClosedConvexProper R) (hγ : 0 < γ)
    {v z : X} (hmin : IsMinOn (fun y => R y + ((‖y - v‖ ^ 2 / (2 * γ) : ℝ) : EReal)) univ z) :
    z = prox γ R v := by
  -- Both are minimizers, so both satisfy the optimality condition; monotonicity of `∂R` then
  -- gives `‖z - prox v‖² ≤ 0`.
  have h := norm_sub_sq_le_inner_of_mem_subdifferential hR.isProper hγ
    ((isMinOn_prox_objective_iff hR.isConvex hR.isProper hγ).1 hmin)
    ((isMinOn_prox_objective_iff hR.isConvex hR.isProper hγ).1 (isMinOn_prox hR hγ v))
  rw [sub_self, inner_zero_right] at h
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm h (sq_nonneg _))))

/-- **Proximal optimality condition.**  `z = prox_{γR}(v)` if and only if `(v - z)/γ ∈ ∂R(z)`. -/
theorem eq_prox_iff [FiniteDimensional ℝ X] (hR : IsClosedConvexProper R) (hγ : 0 < γ)
    {v z : X} : z = prox γ R v ↔ γ⁻¹ • (v - z) ∈ subdifferential R z := by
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
`‖prox_{γR}(v) - prox_{γR}(w)‖² ≤ ⟪prox_{γR}(v) - prox_{γR}(w), v - w⟫`. -/
theorem norm_prox_sub_prox_sq_le [FiniteDimensional ℝ X] (hR : IsClosedConvexProper R)
    (hγ : 0 < γ) (v w : X) :
    ‖prox γ R v - prox γ R w‖ ^ 2 ≤ ⟪prox γ R v - prox γ R w, v - w⟫ :=
  norm_sub_sq_le_inner_of_mem_subdifferential hR.isProper hγ ((eq_prox_iff hR hγ).1 rfl)
    ((eq_prox_iff hR hγ).1 rfl)

/-- **Nonexpansivity.**  The proximal operator is `1`-Lipschitz. -/
theorem lipschitzWith_prox [FiniteDimensional ℝ X] (hR : IsClosedConvexProper R) (hγ : 0 < γ) :
    LipschitzWith 1 (prox γ R) := by
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have h := (norm_prox_sub_prox_sq_le hR hγ v w).trans (real_inner_le_norm _ _)
  nlinarith [norm_nonneg (prox γ R v - prox γ R w), norm_nonneg (v - w)]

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
      have hdom : p ∈ effectiveDomain C.convexIndicator := hpx ▸ prox_mem hR hγ x
      by_contra hp
      simp [effectiveDomain, Set.convexIndicator, hp] at hdom
    -- and minimizes the prox objective
    have hmin := hpx ▸ isMinOn_prox hR hγ x
    refine ⟨hp, fun y hy => (hq _ _).2 ?_⟩
    simpa [Set.convexIndicator, hp, hy] using hmin (mem_univ y)
  · rintro ⟨hp, hmin⟩
    refine eq_prox_of_isMinOn hR hγ fun y _ => ?_
    by_cases hy : y ∈ C
    · simpa [Set.convexIndicator, hp, hy] using (hq p y).1 (hmin hy)
    · simp [Set.convexIndicator, hy]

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
    simp only [Set.convexIndicator, indicator_of_notMem (notMem_compl_iff.2 hp),
      indicator_of_notMem (notMem_compl_iff.2 hy), zero_add, EReal.coe_nonpos]
    rw [real_inner_smul_left, inv_mul_le_iff₀ hγ, mul_zero]
  constructor
  · intro h
    -- a proper function has subgradients only on its effective domain `C`
    have hp : p ∈ C := by
      by_contra hp
      simpa [effectiveDomain, Set.convexIndicator, hp] using
        mem_effectiveDomain_of_mem_subdifferential hR.isProper h
    exact ⟨hp, fun y hy => (hineq y hy hp).1 (h y)⟩
  · rintro ⟨hp, h⟩ y
    by_cases hy : y ∈ C
    · exact (hineq y hy hp).2 (h y hy)
    · simp [Set.convexIndicator, hy]

end Projection
