/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Analysis.ConvexAnalysis.MoreauEnvelope
public import ControlLib.Analysis.SpecialFunctions.Saturation
public import ControlLib.Contraction.Gradient.GradientFlow
public import ControlLib.Contraction.Gradient.PrimalDual
public import ControlLib.Contraction.Gradient.ProximalGradient
public import ControlLib.Contraction.Gradient.SaddleFlow
public import ControlLib.Contraction.Interconnection.Games
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import ControlLib.Analysis.SpecialFunctions.Tanh
import ControlLib.Contraction.Systems.ContractionBound
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.InnerProductSpace.NormPow

/-!
# Examples: gradient systems

Worked examples on gradient systems and their convex-analysis tools that the rest of the library
does not use.

* A strictly convex function with a degenerate Hessian: `x⁴` is strictly convex on `ℝ` and its
  Hessian vanishes at `0`.
* Moreau smoothing and proximal shrinkage of the absolute value `|·|` on `ℝ`: its Moreau envelope
  is the Huber function `h_{γ,1}`, which lies below `|v|` and tends to it as `γ → 0⁺`; its
  proximal operator is soft thresholding `soft_γ`, with dead zone `[-γ, γ]`; and the residual
  `(v - soft_γ(v))/γ` is the saturation `sat_1(v/γ)`, the derivative of the envelope.
* Slow convergence under strict convexity: the gradient flow of `|x|ᵖ/p`, `p > 2`, on `ℝ` has
  explicit solutions converging to `0` only at the algebraic rate `t^{-1/(p-2)}`.
* The rate of a strongly convex gradient flow is sharp: for `E = ν/2 ‖x‖²` every bound holds with
  equality.
* The bilinear saddle `L(x, y) = xy`: its saddle flow rotates, and nonzero trajectories do not
  converge.
* The regularized saddle `L_{a,b,κ}(x, y) = χ_{a,b}(x) + κxy - χ_{a,b}(y)`,
  `χ_{a,b}(s) = a/2 s² + b log cosh s`: for `a > 0`, `b ≥ 0`, its saddle flow is strongly
  infinitesimally contracting with rate `a`.
* Proximal gradient dynamics: with the indicator of `{0}` the field is `-x`, whose trajectories
  never enter the effective domain `{0}` yet converge to the minimizer `0`; the step-size limits
  `4/ℓ` (a planar problem whose dynamics converge but are not infinitesimally nonexpansive) and
  `2/ℓ` (an iteration that does not converge) are sharp; and the per-step factor of the iteration
  is at most `e^{-(1-α)σ²/(2α)}`.
* Antagonistic opinion dynamics: agents with signed interaction weights `aᵢⱼ` and attachments
  `bᵢ` to private opinions play a game whose pseudogradient gain matrix is Hurwitz under weak
  antagonism `bᵢ > ∑_{aᵢⱼ < 0} |aᵢⱼ|`, so pseudogradient and best-response play contract.
* Uniformity in the state for parametric optimization: `E(x, u) = u ‖x‖²/2` has uniform curvature
  but no uniform parameter Lipschitz bound, and primal-dual fields with different constraint
  matrices differ by an unbounded amount.
-/

-- An examples-only module: its declarations are `example`s.
set_option linter.privateModule false

@[expose] public section

open Set Filter Topology

open scoped Gradient RealInnerProductSpace

/-! ## A strictly convex function with a degenerate Hessian -/

section QuarticCost

-- `E(x) = x⁴` is strictly convex on `ℝ`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 8.2.
example : StrictConvexOn ℝ univ (fun x : ℝ => x ^ 4) := by
  exact (by decide : Even 4).strictConvexOn_pow (by norm_num)

-- The Hessian of `E(x) = x⁴` vanishes at `0`, so it is not positive definite there: a positive
-- definite Hessian (`strictConvexOn_of_inner_fderiv_gradient_pos`) is sufficient but not necessary
-- for strict convexity.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 8.2.
example : fderiv ℝ (∇ fun x : ℝ => x ^ 4) 0 = 0 := by
  -- `∇E(x) = E'(x) = 4 x³`, whose derivative `12 x²` vanishes at `0`
  have h : (∇ fun x : ℝ => x ^ 4) = fun x => 4 * x ^ 3 :=
    funext fun x => by rw [gradient_eq_deriv', (hasDerivAt_pow 4 x).deriv]; norm_num
  rw [h, ((hasDerivAt_pow 3 (0 : ℝ)).const_mul 4).hasFDerivAt.fderiv]
  ext
  simp

end QuarticCost

/-! ## Moreau smoothing of the absolute value -/

section AbsoluteValue

variable {γ : ℝ}

/-- `|·|` on `ℝ` is `λ‖·‖` with `λ = 1`. -/
private lemma abs_eq_one_mul_norm :
    (fun x : ℝ => ((|x| : ℝ) : EReal)) = fun x => ((1 * ‖x‖ : ℝ) : EReal) := by
  funext x
  rw [one_mul, Real.norm_eq_abs]

/-- The proximal operator of `|·|` is soft thresholding. -/
private lemma prox_abs (hγ : 0 < γ) (v : ℝ) :
    prox γ (fun x : ℝ => ((|x| : ℝ) : EReal)) v = softThreshold γ v := by
  rw [abs_eq_one_mul_norm, prox_mul_norm zero_le_one hγ, softThreshold, smul_eq_mul,
    Real.norm_eq_abs, mul_one]
  -- `(1 - γ/|v|)₊ v = sign(v) (|v| - γ)₊`
  rcases lt_trichotomy v 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h,
      show max (1 - γ / -v) 0 * v = -(max (1 - γ / -v) 0 * -v) by ring,
      max_mul_of_nonneg _ _ (neg_nonneg.2 h.le), zero_mul, sub_mul, one_mul,
      div_mul_cancel₀ _ (neg_ne_zero.2 h.ne), neg_one_mul]
  · simp [h]
  · rw [Real.sign_of_pos h, abs_of_pos h, max_mul_of_nonneg _ _ h.le, zero_mul, sub_mul, one_mul,
      div_mul_cancel₀ _ h.ne', one_mul]

/-- The Huber function `h_{γ,1}` lies below `|·|`. -/
private lemma huber_one_le_abs (hγ : 0 < γ) (v : ℝ) :
    huber γ 1 v ≤ |v| := by
  unfold huber
  split_ifs with h
  · rw [mul_one] at h
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_abs v, abs_nonneg v, mul_le_mul_of_nonneg_left h (abs_nonneg v)]
  · simp only [one_mul, one_pow, mul_one]
    linarith

-- The Moreau envelope of `|·|` is the Huber function `h_{γ,1}`: the case `X = ℝ`, `λ = 1` of
-- `moreauEnvelope_mul_norm`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Figure 8.6.
example (hγ : 0 < γ) (v : ℝ) :
    moreauEnvelope γ (fun x : ℝ => ((|x| : ℝ) : EReal)) v = huber γ 1 v := by
  rw [abs_eq_one_mul_norm, moreauEnvelope_mul_norm zero_le_one hγ, Real.norm_eq_abs]
  simp only [huber, abs_abs, sq_abs]

-- The Huber function `h_{γ,1}` lies below `|·|`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Figure 8.6.
example (hγ : 0 < γ) (v : ℝ) :
    huber γ 1 v ≤ |v| := by
  exact huber_one_le_abs hγ v

-- The Huber function `h_{γ,1}` tends to `|·|` as `γ → 0⁺`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Figure 8.6.
example (v : ℝ) :
    Tendsto (fun γ => huber γ 1 v) (𝓝[>] 0) (𝓝 |v|) := by
  -- squeeze between `|v| - γ/2` and `|v|`
  have hlow (γ : ℝ) (hγ : 0 < γ) : |v| - γ / 2 ≤ huber γ 1 v := by
    unfold huber
    split_ifs with h
    · rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_abs v, sq_nonneg (|v| - γ)]
    · simp only [one_mul, one_pow, mul_one]
      linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun γ => |v| - γ / 2)
    (h := fun _ => |v|) ?_ tendsto_const_nhds
    (eventually_mem_nhdsWithin.mono fun γ hγ => hlow γ hγ)
    (eventually_mem_nhdsWithin.mono fun γ hγ => huber_one_le_abs hγ v)
  have h : Tendsto (fun γ : ℝ => |v| - γ / 2) (𝓝 0) (𝓝 (|v| - 0 / 2)) :=
    tendsto_const_nhds.sub (tendsto_id.div_const 2)
  simpa using h.mono_left nhdsWithin_le_nhds

-- The proximal operator of `|·|` is soft thresholding `soft_γ`: the case `X = ℝ`, `λ = 1` of
-- `prox_mul_norm`, rewritten with `softThreshold_eq_sub_mul_symmetricSaturation`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Figure 8.6.
example (hγ : 0 < γ) (v : ℝ) :
    prox γ (fun x : ℝ => ((|x| : ℝ) : EReal)) v = softThreshold γ v := by
  exact prox_abs hγ v

-- Soft thresholding `soft_γ` has the dead zone `[-γ, γ]`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Figure 8.6.
example (hγ : 0 < γ) (v : ℝ) :
    softThreshold γ v = 0 ↔ v ∈ Icc (-γ) γ := by
  rw [softThreshold, mul_eq_zero, Real.sign_eq_zero_iff, max_eq_right_iff, sub_nonpos, mem_Icc,
    ← abs_le]
  exact or_iff_right_of_imp fun h => by simp [h, hγ.le]

-- The residual of soft thresholding is the projection onto `[-1, 1]` (the saturation `sat_1`,
-- `prox_convexIndicator_box_apply`) of `v / γ`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Figure 8.6.
example (hγ : 0 < γ) (v : ℝ) :
    (v - softThreshold γ v) / γ = symmetricSaturation 1 (v / γ) := by
  rw [softThreshold_eq_sub_mul_symmetricSaturation hγ, sub_sub_cancel,
    mul_div_cancel_left₀ _ hγ.ne']

-- The residual of soft thresholding is the gradient of the envelope
-- (`hasGradientAt_moreauEnvelope`).
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Figure 8.6.
example (hγ : 0 < γ) (v : ℝ) :
    ∇ (moreauEnvelope γ (fun x : ℝ => ((|x| : ℝ) : EReal))) v =
      (v - softThreshold γ v) / γ := by
  have hR : IsClosedConvexProper fun x : ℝ => ((|x| : ℝ) : EReal) := by
    rw [abs_eq_one_mul_norm]
    exact (convexOn_univ_norm.smul zero_le_one).isClosedConvexProper
      (continuous_const.mul continuous_norm).lowerSemicontinuous
  rw [(hasGradientAt_moreauEnvelope hR hγ v).gradient, prox_abs hγ v, smul_eq_mul,
    inv_mul_eq_div]

end AbsoluteValue

/-! ## Slow convergence under strict convexity -/

section SlowConvergence

variable {p x₀ : ℝ}

-- The gradient of `|x|ᵖ/p`, `p > 2`, on `ℝ` is `|x|^{p-2} x`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remarks 8.7 (ii).
example (hp : 2 < p) (x : ℝ) :
    ∇ (fun x : ℝ => |x| ^ p / p) x = |x| ^ (p - 2) * x := by
  rw [((hasDerivAt_abs_rpow x (by linarith : (1 : ℝ) < p)).div_const p).hasGradientAt'.gradient,
    mul_assoc, mul_div_cancel_left₀ _ (by linarith : p ≠ 0)]

-- The gradient flow `ẋ = -|x|^{p-2} x` has the solution
-- `x(t) = x₀ (1 + (p - 2)|x₀|^{p-2} t)^{-1/(p-2)}` on `[0, ∞)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remarks 8.7 (ii).
example (hp : 2 < p) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun τ => x₀ * (1 + (p - 2) * |x₀| ^ (p - 2) * τ) ^ (-(1 / (p - 2))))
      (-(|x₀ * (1 + (p - 2) * |x₀| ^ (p - 2) * t) ^ (-(1 / (p - 2)))| ^ (p - 2) *
        (x₀ * (1 + (p - 2) * |x₀| ^ (p - 2) * t) ^ (-(1 / (p - 2)))))) t := by
  have hq : p - 2 ≠ 0 := by linarith
  set a := |x₀| ^ (p - 2)
  set u := 1 + (p - 2) * a * t
  have hu : 0 < u := by positivity
  -- `u(τ)^r` has derivative `(p - 2) a r u^{r - 1}`, `r = -1/(p - 2)`
  convert ((((hasDerivAt_id' t).const_mul ((p - 2) * a)).const_add 1).rpow_const
    (p := -(1 / (p - 2))) (Or.inl hu.ne')).const_mul x₀ using 1
  -- `|x₀ u^r|^{p-2} = a u⁻¹` and `u^{r-1} = u^r u⁻¹`
  have hr : (u ^ (-(1 / (p - 2)))) ^ (p - 2) = u⁻¹ := by
    rw [← Real.rpow_mul hu.le, show -(1 / (p - 2)) * (p - 2) = -1 by field_simp,
      Real.rpow_neg_one]
  rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
    abs_of_pos (Real.rpow_pos_of_pos hu _), hr, Real.rpow_sub_one hu.ne']
  field_simp
  simp only [a]
  ring

-- For `x₀ ≠ 0` the solution converges to `0` only at the algebraic rate `t^{-1/(p-2)}`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remarks 8.7 (ii).
example (hp : 2 < p) (hx₀ : x₀ ≠ 0) :
    (fun t => x₀ * (1 + (p - 2) * |x₀| ^ (p - 2) * t) ^ (-(1 / (p - 2)))) =Θ[atTop]
      fun t => t ^ (-(1 / (p - 2))) := by
  have hc : 0 < (p - 2) * |x₀| ^ (p - 2) := by
    have := abs_pos.2 hx₀
    have : 0 < p - 2 := by linarith
    positivity
  -- `1 + c t =Θ t`, the constant being negligible
  have h : (fun t : ℝ => 1 + (p - 2) * |x₀| ^ (p - 2) * t) =Θ[atTop] fun t => t :=
    (Asymptotics.isLittleO_const_id_atTop (1 : ℝ)).add_isTheta
      (Asymptotics.isTheta_rfl.const_mul_left hc.ne')
  refine (h.rpow ?_ ?_).const_mul_left hx₀
  · filter_upwards [eventually_ge_atTop 0] with t ht
    positivity
  · exact eventually_ge_atTop 0

-- At `p = 4` the solution is `x(t) = x₀ / √(1 + 2 x₀² t)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remarks 8.7 (ii).
example (t : ℝ) (ht : 0 ≤ t) :
    x₀ * (1 + (4 - 2) * |x₀| ^ ((4 : ℝ) - 2) * t) ^ (-(1 / ((4 : ℝ) - 2))) =
      x₀ / √(1 + 2 * x₀ ^ 2 * t) := by
  have hu : 0 ≤ 1 + 2 * x₀ ^ 2 * t := by positivity
  rw [show (4 : ℝ) - 2 = 2 by norm_num, Real.rpow_two, sq_abs, Real.rpow_neg hu,
    ← Real.sqrt_eq_rpow, div_eq_mul_inv]

end SlowConvergence

/-! ## The rate of a strongly convex gradient flow is sharp -/

section QuadraticCost

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] {ν : ℝ}

/-- The gradient of `ν/2 ‖x‖²` is `ν x`. -/
private lemma gradient_mul_norm_sq (x : X) :
    ∇ (fun x : X => ν / 2 * ‖x‖ ^ 2) x = ν • x := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (ν / 2) using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, inner_smul_left,
    smul_apply, innerSL_apply_apply, smul_eq_mul, RCLike.conj_to_real,
    nsmul_eq_mul]
  ring

-- The gradient of `ν/2 ‖x‖²` is `ν x`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.10.
example (x : X) :
    ∇ (fun x : X => ν / 2 * ‖x‖ ^ 2) x = ν • x := by
  exact gradient_mul_norm_sq x

-- Its gradient flow has the solutions `x(t) = e^{-νt} x₀`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.10.
example (x₀ : X) (t : ℝ) :
    HasDerivAt (fun τ => Real.exp (-ν * τ) • x₀)
      (-∇ (fun x : X => ν / 2 * ‖x‖ ^ 2) (Real.exp (-ν * t) • x₀)) t := by
  convert (((hasDerivAt_id' t).const_mul (-ν)).exp).smul_const x₀ using 1
  rw [gradient_mul_norm_sq, smul_smul, ← neg_smul]
  congr 1
  ring

-- Equality in the bound on two trajectories, equation (8.7).
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.10.
example (x₀ y₀ : X) (t : ℝ) :
    ‖Real.exp (-ν * t) • x₀ - Real.exp (-ν * t) • y₀‖ = Real.exp (-ν * t) * ‖x₀ - y₀‖ := by
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]

-- Equality in the speed bound, equation (8.8).
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.10.
example (x₀ : X) (t : ℝ) :
    ‖∇ (fun x : X => ν / 2 * ‖x‖ ^ 2) (Real.exp (-ν * t) • x₀)‖ =
      Real.exp (-ν * t) * ‖∇ (fun x : X => ν / 2 * ‖x‖ ^ 2) x₀‖ := by
  rw [gradient_mul_norm_sq, gradient_mul_norm_sq, smul_comm, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le]

-- Equality in the optimality-gap bound, equation (8.9), with minimizer `x⋆ = 0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.10.
example (x₀ : X) (t : ℝ) :
    ν / 2 * ‖Real.exp (-ν * t) • x₀‖ ^ 2 - ν / 2 * ‖(0 : X)‖ ^ 2 =
      Real.exp (-(2 * ν) * t) * (ν / 2 * ‖x₀‖ ^ 2 - ν / 2 * ‖(0 : X)‖ ^ 2) := by
  rw [show -(2 * ν) * t = -ν * t + -ν * t by ring, Real.exp_add, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le, norm_zero]
  ring

end QuadraticCost

/-! ## The bilinear saddle -/

section BilinearSaddle

/-- The saddle field of `L(x, y) = xy` is `(-y, x)`. -/
private lemma saddleField_mul (x y : ℝ) :
    saddleField (fun x y : ℝ => x * y) (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (-y, x) := by
  simp [saddleField, gradient_eq_deriv']

-- The saddle flow of `L(x, y) = xy` is the rotation `ẋ = -y`, `ẏ = x`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.12.
example (x y : ℝ) :
    saddleField (fun x y : ℝ => x * y) (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (-y, x) := by
  exact saddleField_mul x y

-- Its unique saddle point is the origin.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.12.
example (x y : ℝ) :
    IsSaddlePointOn univ univ (fun x y : ℝ => x * y) x y ↔ x = 0 ∧ y = 0 := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨hx, hy⟩ x' _ y' _ => by simp [hx, hy]⟩
  · -- `x x ≤ 0 y`
    exact mul_self_eq_zero.1 (le_antisymm (by simpa using h 0 (mem_univ _) x (mem_univ _))
      (mul_self_nonneg x))
  · -- `x 0 ≤ (-y) y`
    have := h (-y) (mem_univ _) 0 (mem_univ _)
    simp only [mul_zero, neg_mul] at this
    exact mul_self_eq_zero.1 (le_antisymm (neg_nonneg.1 this) (mul_self_nonneg y))

-- The unit circle `t ↦ (cos t, sin t)` is a trajectory of the saddle flow.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.12.
example (t : ℝ) :
    HasDerivAt (fun τ => WithLp.toLp 2 (Real.cos τ, Real.sin τ))
      (saddleField (fun x y : ℝ => x * y) (WithLp.toLp 2 (Real.cos t, Real.sin t))) t := by
  rw [saddleField_mul]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.hasFDerivAt.comp_hasDerivAt t
    ((Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t))

-- It does not converge: trajectories of a nonexpansive saddle flow need not converge.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.12.
example :
    ¬ ∃ zinf : WithLp 2 (ℝ × ℝ),
      Tendsto (fun τ => WithLp.toLp 2 (Real.cos τ, Real.sin τ)) atTop (𝓝 zinf) := by
  rintro ⟨zinf, h⟩
  -- half a turn later the point is opposite, so the limit is its own opposite: `z∞ = 0`
  have hshift : Tendsto (fun τ => -WithLp.toLp 2 (Real.cos τ, Real.sin τ)) atTop (𝓝 zinf) :=
    (h.comp (tendsto_atTop_add_const_right atTop Real.pi tendsto_id)).congr fun τ => by
      simp only [Function.comp_apply, id, Real.cos_add_pi, Real.sin_add_pi]
      rfl
  have h0 : zinf = 0 := by
    have h2 : zinf + zinf = 0 := by
      nth_rewrite 1 [← tendsto_nhds_unique h.neg hshift]
      exact neg_add_cancel zinf
    rw [← two_smul ℝ, smul_eq_zero] at h2
    exact h2.resolve_left two_ne_zero
  -- but the point stays on the unit circle: `‖z∞‖ = 1`
  have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 ‖zinf‖) :=
    h.norm.congr fun τ => by simp [WithLp.prod_norm_eq_of_L2]
  simpa [h0] using tendsto_nhds_unique tendsto_const_nhds h1

end BilinearSaddle

/-! ## The regularized nonlinear saddle -/

section LogCoshSaddle

variable {Y : Type*} {s : ContinuousSystem (WithLp 2 (ℝ × ℝ)) Unit Y} {a b κ : ℝ}

/-- For `b ≥ 0`, `x ↦ b log cosh x + c x + d` is convex: its derivative `b tanh x + c` is
nondecreasing. -/
private lemma convexOn_logCosh (hb : 0 ≤ b) (c d : ℝ) :
    ConvexOn ℝ univ fun x : ℝ => b * Real.log (Real.cosh x) + c * x + d := by
  have h (x : ℝ) : HasDerivAt (fun x : ℝ => b * Real.log (Real.cosh x) + c * x + d)
      (b * Real.tanh x + c) x := by
    convert ((((Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne').const_mul b).add
      ((hasDerivAt_id' x).const_mul c)).add_const d using 1
    rw [Real.tanh_eq_sinh_div_cosh, mul_one]
  refine Monotone.convexOn_univ_of_deriv (fun x => (h x).differentiableAt) ?_
  rw [funext fun x => (h x).deriv]
  exact fun u v huv => add_le_add_left
    (mul_le_mul_of_nonneg_left (Real.tanh_strictMono.monotone huv) hb) c

/-- The regularized saddle function is jointly differentiable. -/
private lemma differentiable_logCoshSaddle :
    Differentiable ℝ fun z : WithLp 2 (ℝ × ℝ) => a / 2 * z.fst ^ 2 +
      b * Real.log (Real.cosh z.fst) + κ * z.fst * z.snd -
        (a / 2 * z.snd ^ 2 + b * Real.log (Real.cosh z.snd)) := by
  have hfst : Differentiable ℝ fun z : WithLp 2 (ℝ × ℝ) => z.fst :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ × ℝ)).differentiable
  have hsnd : Differentiable ℝ fun z : WithLp 2 (ℝ × ℝ) => z.snd :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ × ℝ)).differentiable
  have hlc : Differentiable ℝ fun x : ℝ => Real.log (Real.cosh x) :=
    Real.differentiable_cosh.log fun x => (Real.cosh_pos x).ne'
  exact ((((hfst.pow 2).const_mul _).add ((hlc.comp hfst).const_mul b)).add
    ((hfst.const_mul κ).mul hsnd)).sub (((hsnd.pow 2).const_mul _).add
      ((hlc.comp hsnd).const_mul b))

/-- For `b ≥ 0`, the regularized saddle function is `a`-strongly convex in `x`. -/
private lemma strongConvexOn_logCoshSaddle (hb : 0 ≤ b) (y : ℝ) :
    StrongConvexOn univ a fun x : ℝ => a / 2 * x ^ 2 + b * Real.log (Real.cosh x) + κ * x * y -
      (a / 2 * y ^ 2 + b * Real.log (Real.cosh y)) := by
  rw [strongConvexOn_iff_convex]
  convert convexOn_logCosh hb (κ * y) (-(a / 2 * y ^ 2 + b * Real.log (Real.cosh y))) using 1
  funext x
  rw [Real.norm_eq_abs, sq_abs]
  ring

/-- For `b ≥ 0`, the regularized saddle function is `a`-strongly concave in `y`. -/
private lemma strongConcaveOn_logCoshSaddle (hb : 0 ≤ b) (x : ℝ) :
    StrongConcaveOn univ a fun y : ℝ => a / 2 * x ^ 2 + b * Real.log (Real.cosh x) + κ * x * y -
      (a / 2 * y ^ 2 + b * Real.log (Real.cosh y)) := by
  rw [strongConcaveOn_iff_convex, ← neg_convexOn_iff]
  convert convexOn_logCosh hb (-(κ * x)) (-(a / 2 * x ^ 2 + b * Real.log (Real.cosh x)))
    using 1
  funext y
  rw [Pi.neg_apply, Real.norm_eq_abs, sq_abs]
  ring

/-- For `b ≥ 0`, the regularized saddle flow is infinitesimally contracting with rate `a`. -/
private lemma isInfinitesimallyContractingOn_logCoshSaddle (hb : 0 ≤ b)
    (hF : ∀ t z, s.F t z () = saddleField (fun x y : ℝ => a / 2 * x ^ 2 +
      b * Real.log (Real.cosh x) + κ * x * y - (a / 2 * y ^ 2 + b * Real.log (Real.cosh y))) z) :
    s.IsInfinitesimallyContractingOn (fun _ => ()) univ a := by
  simpa using SaddleFlow.isInfinitesimallyContractingOn_of_strongConvexOn hF
    differentiable_logCoshSaddle (strongConvexOn_logCoshSaddle hb)
    (strongConcaveOn_logCoshSaddle hb)

/-- The origin is an equilibrium of the regularized saddle flow: both partial gradients
`a s + b tanh s ± κ s'` vanish at `0`. -/
private lemma saddleField_logCoshSaddle_zero :
    saddleField (fun x y : ℝ => a / 2 * x ^ 2 + b * Real.log (Real.cosh x) + κ * x * y -
      (a / 2 * y ^ 2 + b * Real.log (Real.cosh y))) 0 = 0 := by
  -- `a/2 s² + b log cosh s + d` has derivative `a s + b tanh s = 0` at `s = 0`
  have hd (d : ℝ) :
      HasDerivAt (fun s : ℝ => a / 2 * s ^ 2 + b * Real.log (Real.cosh s) + d) 0 0 := by
    convert (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (a / 2)).add
      (((Real.hasDerivAt_cosh 0).log (Real.cosh_pos 0).ne').const_mul b)).add_const d using 1
    simp
  rw [saddleField, WithLp.zero_fst, WithLp.zero_snd, gradient_eq_deriv', gradient_eq_deriv',
    (show (fun x : ℝ => a / 2 * x ^ 2 + b * Real.log (Real.cosh x) + κ * x * 0 -
      (a / 2 * 0 ^ 2 + b * Real.log (Real.cosh 0))) =
        fun x => a / 2 * x ^ 2 + b * Real.log (Real.cosh x) + -(a / 2 * 0 ^ 2 +
          b * Real.log (Real.cosh 0)) from funext fun x => by ring),
    (show (fun y : ℝ => a / 2 * 0 ^ 2 + b * Real.log (Real.cosh 0) + κ * 0 * y -
      (a / 2 * y ^ 2 + b * Real.log (Real.cosh y))) =
        fun y => -(a / 2 * y ^ 2 + b * Real.log (Real.cosh y) + -(a / 2 * 0 ^ 2 +
          b * Real.log (Real.cosh 0))) from funext fun y => by ring),
    deriv.fun_neg, (hd _).deriv]
  simp

-- For `b ≥ 0`, the saddle flow of
-- `L_{a,b,κ}(x, y) = a/2 x² + b log cosh x + κxy - (a/2 y² + b log cosh y)` is infinitesimally
-- contracting with rate `a` on `ℝ²` (strongly for `a > 0`): the case `ν_x = ν_y = a` of
-- `SaddleFlow.isInfinitesimallyContractingOn_of_strongConvexOn`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 8.3.2.
example (hb : 0 ≤ b)
    (hF : ∀ t z, s.F t z () = saddleField (fun x y : ℝ => a / 2 * x ^ 2 +
      b * Real.log (Real.cosh x) + κ * x * y - (a / 2 * y ^ 2 + b * Real.log (Real.cosh y))) z) :
    s.IsInfinitesimallyContractingOn (fun _ => ()) univ a := by
  exact isInfinitesimallyContractingOn_logCoshSaddle hb hF

-- The origin, its equilibrium (the unique one for `a > 0`), is globally exponentially stable with
-- rate `a`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 8.3.2.
example (hb : 0 ≤ b)
    (hF : ∀ t z, s.F t z () = saddleField (fun x y : ℝ => a / 2 * x ^ 2 +
      b * Real.log (Real.cosh x) + κ * x * y - (a / 2 * y ^ 2 + b * Real.log (Real.cosh y))) z) :
    s.GloballyExponentiallyStableWithRate 0 a := by
  -- the contraction bound for a trajectory and the constant trajectory at the equilibrium `0`
  refine ⟨1, one_pos, fun t₀ _ t₁ z hz _ t ht => ?_⟩
  rw [one_mul, mul_comm]
  rcases ht.1.eq_or_lt with rfl | ht'
  · simp
  exact (isInfinitesimallyContractingOn_logCoshSaddle hb hF).isContractingOn t₀ t ht' z
    (fun _ => 0) (hz.mono (Icc_subset_Icc_right ht.2))
    (ContinuousSystem.isTrajectoryOn_const fun r => by
      rw [ContinuousSystem.vectorField_eq_of_timeInvariant hF, saddleField_logCoshSaddle_zero])
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) t (right_mem_Icc.2 ht'.le)

end LogCoshSaddle

/-! ## Proximal gradient dynamics -/

section ProximalGradient

section SingletonIndicator

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {Y : Type*} {s : ContinuousSystem X Unit Y} {E : X → ℝ} {γ : ℝ}

/-- With `R` the indicator of `{0}`, the proximal gradient field is `-x`. -/
private lemma proximalGradientField_singleton_zero (hγ : 0 < γ) (x : X) :
    proximalGradientField γ E ({0} : Set X).convexIndicator x = -x := by
  rw [proximalGradientField, prox_convexIndicator_singleton hγ, add_zero]

/-- With `R` the indicator of `{0}`, a trajectory on `[0, ∞)` is `x(t) = e^{-t} x(0)`. -/
private lemma eq_exp_neg_smul_of_singleton (hγ : 0 < γ)
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E ({0} : Set X).convexIndicator x)
    {x : ℝ → X} (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    x t = Real.exp (-t) • x 0 := by
  have hF' : ∀ t x, s.F t x () = -x := fun t x => by
    rw [hF, proximalGradientField_singleton_zero hγ]
  -- `x` is a classical solution of the first-order lag `ẋ = 0 - x`
  have hcurve := (ContinuousSystem.isTrajectoryOn_iff_isIntegralCurveOn_of_continuous
    (ContinuousSystem.continuous_uncurry_vectorField_of_timeInvariant hF' continuous_neg)
    ordConnected_Ici).1 hx
  have h := eq_exp_smul_add_integral_of_hasDerivWithinAt_sub (w := fun _ => (0 : X)) ht
    continuousOn_const fun τ hτ => by
      have h := (hcurve τ hτ.1).mono (Icc_subset_Ici_self : Icc (0 : ℝ) t ⊆ Ici 0)
      rwa [ContinuousSystem.vectorField_apply, hF', ← zero_sub] at h
  simpa using h

-- With `R` the indicator of `{0}`, the proximal gradient field is `-x` for every cost `E`
-- (`prox_convexIndicator_singleton`).
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 8.4.2.
example (hγ : 0 < γ) (x : X) :
    proximalGradientField γ E ({0} : Set X).convexIndicator x = -x := by
  exact proximalGradientField_singleton_zero hγ x

-- For every cost `E`, `0` is the unique minimizer of `E + R`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 8.4.2.
example :
    {x | IsMinOn (fun y => (E y : EReal) + ({0} : Set X).convexIndicator y) univ x} = {0} := by
  ext x
  simp only [mem_ofPred_eq, mem_singleton_iff]
  constructor
  · -- off `0` the objective is `+∞`, above its value `E(0)` at `0`
    intro h
    by_contra hx
    have h0 := h (mem_univ 0)
    simp [Set.convexIndicator_of_notMem (show x ∉ ({0} : Set X) from hx)] at h0
  · rintro rfl y -
    by_cases hy : y = 0
    · simp [hy]
    · simp [Set.convexIndicator_of_notMem (show y ∉ ({0} : Set X) from hy)]

-- A trajectory from `x(0) ≠ 0`, `x(t) = e^{-t} x(0)`, never enters the effective domain `{0}`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 8.4.2.
example (hγ : 0 < γ)
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E ({0} : Set X).convexIndicator x)
    {x : ℝ → X} (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0)) (hx₀ : x 0 ≠ 0) :
    ∀ t ∈ Ici (0 : ℝ), x t ∉ effectiveDomain ({0} : Set X).convexIndicator := by
  intro t ht
  rw [effectiveDomain_convexIndicator, mem_singleton_iff, eq_exp_neg_smul_of_singleton hγ hF hx ht]
  exact smul_ne_zero (Real.exp_pos _).ne' hx₀

-- Every trajectory converges to the minimizer `0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 8.4.2.
example (hγ : 0 < γ)
    (hF : ∀ t x, s.F t x () = proximalGradientField γ E ({0} : Set X).convexIndicator x)
    {x : ℝ → X} (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0)) :
    Tendsto x atTop (𝓝 0) := by
  refine Tendsto.congr' ((eventually_ge_atTop 0).mono fun t ht =>
    (eq_exp_neg_smul_of_singleton hγ hF hx ht).symm) ?_
  simpa using Real.tendsto_exp_neg_atTop_nhds_zero.smul_const (x 0)

end SingletonIndicator

section StepSizeLimits

variable {Y : Type*} {s : ContinuousSystem (EuclideanSpace ℝ (Fin 2)) Unit Y}
  {s' : DiscreteSystem (EuclideanSpace ℝ (Fin 2)) Unit Y} {γ ℓ θ : ℝ}

/-- The inner product of `ℝ²` in coordinates. -/
private lemma inner_fin_two (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- The gradient of `ℓ/2 x₁²` is `ℓ x₁ (1, 0)`. -/
private lemma hasGradientAt_half_mul_sq_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun x : EuclideanSpace ℝ (Fin 2) => ℓ / 2 * x 0 ^ 2) ((ℓ * x 0) • !₂[1, 0])
      x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    (x := x)).pow 2 |>.const_mul (ℓ / 2)).congr_fderiv ?_
  ext w
  simp [inner_fin_two]
  ring

/-- The projection onto the line spanned by a unit vector `e` is `v ↦ ⟪e, v⟫ e`. -/
private lemma prox_span_singleton {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {e : V} (he : ⟪e, e⟫ = 1) (hγ : 0 < γ) (v : V) :
    prox γ (Submodule.span ℝ {e} : Set V).convexIndicator v = ⟪e, v⟫ • e := by
  refine ((eq_prox_convexIndicator_iff ⟨0, Submodule.zero_mem _⟩ (Submodule.convex _)
    (Submodule.isClosed_of_finiteDimensional _) hγ).2
    ⟨Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e), fun y hy => ?_⟩).symm
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  refine le_of_eq ?_
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, he,
    real_inner_comm e v]
  ring

/-- The proximal gradient field of `ℓ/2 x₁²` and the indicator of the line spanned by
`e = (cos θ, sin θ)` is `x ↦ ⟪u, x⟫ e - x`. -/
private lemma proximalGradientField_line (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin 2)) :
    proximalGradientField γ (fun x : EuclideanSpace ℝ (Fin 2) => ℓ / 2 * x 0 ^ 2)
        (Submodule.span ℝ {!₂[Real.cos θ, Real.sin θ]} :
          Set (EuclideanSpace ℝ (Fin 2))).convexIndicator x =
      ⟪!₂[Real.cos θ, Real.sin θ] - (γ * ℓ * Real.cos θ) • !₂[1, 0], x⟫ •
          !₂[Real.cos θ, Real.sin θ] - x := by
  have he : ⟪!₂[Real.cos θ, Real.sin θ], !₂[Real.cos θ, Real.sin θ]⟫ = 1 := by
    rw [inner_fin_two]
    simp
    linear_combination Real.cos_sq_add_sin_sq θ
  rw [proximalGradientField, (hasGradientAt_half_mul_sq_apply_zero x).gradient,
    prox_span_singleton he hγ, neg_add_eq_sub]
  congr 2
  simp [inner_fin_two]
  ring

-- For `E(x) = ℓ/2 x₁²` and `R` the indicator of the line spanned by `e = (cos θ, sin θ)`, the
-- proximal gradient field is `F(x) = ⟪u, x⟫ e - x` with `u = e - γℓ cos θ (1, 0)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 8.26.
example (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin 2)) :
    proximalGradientField γ (fun x : EuclideanSpace ℝ (Fin 2) => ℓ / 2 * x 0 ^ 2)
        (Submodule.span ℝ {!₂[Real.cos θ, Real.sin θ]} :
          Set (EuclideanSpace ℝ (Fin 2))).convexIndicator x =
      ⟪!₂[Real.cos θ, Real.sin θ] - (γ * ℓ * Real.cos θ) • !₂[1, 0], x⟫ •
          !₂[Real.cos θ, Real.sin θ] - x := by
  exact proximalGradientField_line hγ x

-- For `γ > 4/ℓ` and `4/(γℓ) < sin² θ < 1`, the dynamics are not infinitesimally nonexpansive.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 8.26.
example (hγ : 0 < γ) (hℓ : 0 < ℓ) (hθ : 4 / (γ * ℓ) < Real.sin θ ^ 2)
    (hθ₁ : Real.sin θ ^ 2 < 1)
    (hF : ∀ t x, s.F t x () =
      proximalGradientField γ (fun x : EuclideanSpace ℝ (Fin 2) => ℓ / 2 * x 0 ^ 2)
        (Submodule.span ℝ {!₂[Real.cos θ, Real.sin θ]} :
          Set (EuclideanSpace ℝ (Fin 2))).convexIndicator x) :
    ¬ s.IsInfinitesimallyContractingOn (fun _ => ()) univ 0 := by
  intro h
  have hF' (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : s.F t x () =
      ⟪!₂[Real.cos θ, Real.sin θ] - (γ * ℓ * Real.cos θ) • !₂[1, 0], x⟫ •
          !₂[Real.cos θ, Real.sin θ] - x := by
    rw [hF, proximalGradientField_line hγ]
  obtain ⟨t, ht⟩ := h.exists
  rw [ContinuousSystem.vectorField_eq_of_timeInvariant hF' t, neg_zero,
    oneSidedLipschitz_le_iff_inner] at ht
  set cθ := Real.cos θ
  set sθ := Real.sin θ
  set k := γ * ℓ
  set e : EuclideanSpace ℝ (Fin 2) := !₂[cθ, sθ]
  set u : EuclideanSpace ℝ (Fin 2) := e - (k * cθ) • !₂[1, 0]
  have hcs : cθ ^ 2 + sθ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hk : 0 < k := mul_pos hγ hℓ
  have h4 : 4 < k * sθ ^ 2 := by
    have := (div_lt_iff₀ hk).1 hθ
    linarith
  have hc2 : 0 < cθ ^ 2 := by linarith
  -- `r = ‖u‖ > 1 + γℓ cos² θ`, which is where `γℓ sin² θ > 4` enters
  set r := √((cθ - k * cθ) ^ 2 + sθ ^ 2)
  have hr2 : r ^ 2 = (cθ - k * cθ) ^ 2 + sθ ^ 2 := Real.sq_sqrt (by positivity)
  have hdiff : (cθ - k * cθ) ^ 2 + sθ ^ 2 - (1 + k * cθ ^ 2) ^ 2 =
      cθ ^ 2 * k * (k * sθ ^ 2 - 4) := by
    linear_combination (1 - k ^ 2 * cθ ^ 2) * hcs
  have hr : 1 + k * cθ ^ 2 < r := (Real.lt_sqrt (by positivity)).2
    (by linarith [mul_pos (mul_pos hc2 hk) (sub_pos.2 h4)])
  have huu : ⟪u, u⟫ = r ^ 2 := by
    rw [inner_fin_two, hr2]
    simp [u, e]
    ring
  have hue : ⟪u, e⟫ = 1 - k * cθ ^ 2 := by
    rw [inner_fin_two]
    simp [u, e]
    linear_combination hcs
  have heu : ⟪e, u⟫ = 1 - k * cθ ^ 2 := by rw [real_inner_comm, hue]
  have hee : ⟪e, e⟫ = 1 := by
    rw [inner_fin_two]
    simp [e]
    linear_combination hcs
  -- at `z = u + r e`, `⟪F z, z⟫ = r (r + b) (r + b - 2) > 0` with `b = ⟪u, e⟫`
  have hz := ht (u + r • e) (mem_univ _) 0 (mem_univ _)
  simp only [inner_zero_right, zero_smul, sub_zero, zero_mul] at hz
  simp only [inner_sub_left, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, huu, hue, heu, hee] at hz
  have hpos : 0 < r * (r + (1 - k * cθ ^ 2)) * (r + (1 - k * cθ ^ 2) - 2) :=
    mul_pos (mul_pos (by nlinarith) (by nlinarith)) (by linarith)
  nlinarith [hpos]

-- Yet every trajectory converges to the unique minimizer `0`: the eigenvalues of the linear
-- field are `-1` and `-γℓ cos² θ`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 8.26.
example (hγ : 0 < γ) (hℓ : 0 < ℓ) (hθ₁ : Real.sin θ ^ 2 < 1)
    (hF : ∀ t x, s.F t x () =
      proximalGradientField γ (fun x : EuclideanSpace ℝ (Fin 2) => ℓ / 2 * x 0 ^ 2)
        (Submodule.span ℝ {!₂[Real.cos θ, Real.sin θ]} :
          Set (EuclideanSpace ℝ (Fin 2))).convexIndicator x)
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0)) :
    Tendsto x atTop (𝓝 0) := by
  have hF' (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : s.F t x () =
      ⟪!₂[Real.cos θ, Real.sin θ] - (γ * ℓ * Real.cos θ) • !₂[1, 0], x⟫ •
          !₂[Real.cos θ, Real.sin θ] - x := by
    rw [hF, proximalGradientField_line hγ]
  set cθ := Real.cos θ
  set sθ := Real.sin θ
  set k := γ * ℓ
  have hcs : cθ ^ 2 + sθ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hlam : 0 < k * cθ ^ 2 := mul_pos (mul_pos hγ hℓ) (by linarith)
  -- in the coordinates `z = (⟪e, x⟫, ε ⟪e⊥, x⟫)`, `e⊥ = (-sin θ, cos θ)`, the field is
  -- `(-λ z₀ + (m/ε) z₁, -z₁)` with `λ = γℓ cos² θ` and `m = γℓ sin θ cos θ`
  set lam := k * cθ ^ 2
  set m := sθ * cθ * k
  set ε := 1 + m ^ 2 / lam
  have hε : 1 ≤ ε := le_add_of_nonneg_right (by positivity)
  have hq : ε * ε⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  let T : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => !₂[cθ * x 0 + sθ * x 1, ε * (-sθ * x 0 + cθ * x 1)]
      invFun := fun z => !₂[cθ * z 0 - sθ * ε⁻¹ * z 1, sθ * z 0 + cθ * ε⁻¹ * z 1]
      map_add' := fun x y => by
        ext i
        fin_cases i
        · simp
          ring
        · simp
          ring
      map_smul' := fun a x => by
        ext i
        fin_cases i
        · simp
          ring
        · simp
          ring
      left_inv := fun x => by
        ext i
        fin_cases i
        · simp
          linear_combination x 0 * hcs + (sθ ^ 2 * x 0 - sθ * cθ * x 1) * hq
        · simp
          linear_combination x 1 * hcs + (cθ ^ 2 * x 1 - cθ * sθ * x 0) * hq
      right_inv := fun z => by
        ext i
        fin_cases i
        · simp
          linear_combination z 0 * hcs
        · simp
          linear_combination z 1 * (cθ ^ 2 + sθ ^ 2) * hq + z 1 * hcs }
  let Tc := T.toContinuousLinearEquiv
  have hG (t : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
      Tc (s.vectorField (fun _ => ()) t (Tc.symm z)) =
        !₂[-lam * z 0 + ε⁻¹ * m * z 1, -z 1] := by
    rw [ContinuousSystem.vectorField_apply, hF']
    ext i
    fin_cases i
    · simp [Tc, T, inner_fin_two]
      linear_combination (z 0 * (cθ ^ 2 + sθ ^ 2) - k * cθ ^ 2 * z 0 +
        ε⁻¹ * k * cθ * sθ * z 1) * hcs
    · simp [Tc, T, inner_fin_two]
      linear_combination (-z 1 * (cθ ^ 2 + sθ ^ 2)) * hq + (-z 1) * hcs
  -- `(m/ε)² ≤ λ`, so the conjugate field has `osL ≤ -min(λ, 1)/2`
  have hmq : (ε⁻¹ * m) ^ 2 ≤ lam := by
    have hlε : lam * ε = lam + m ^ 2 := by
      simp only [ε]
      field_simp
    have h1 : m ^ 2 ≤ lam * ε ^ 2 := by
      have : ε ≤ ε ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this hlam.le]
    calc (ε⁻¹ * m) ^ 2 = ε⁻¹ ^ 2 * m ^ 2 := by ring
      _ ≤ ε⁻¹ ^ 2 * (lam * ε ^ 2) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = lam * (ε * ε⁻¹) ^ 2 := by ring
      _ = lam := by rw [hq, one_pow, mul_one]
  have hc : 0 < min lam 1 / 2 := half_pos (lt_min hlam one_pos)
  have hosL : ∀ᵐ t, oneSidedLipschitz (Tc '' univ)
      (fun z => Tc (s.vectorField (fun _ => ()) t (Tc.symm z))) ≤
        ((-(min lam 1 / 2) : ℝ) : EReal) := .of_forall fun t => by
    rw [oneSidedLipschitz_le_iff_inner]
    intro z _ w _
    simp only [hG]
    rw [← real_inner_self_eq_norm_sq, inner_fin_two, inner_fin_two]
    simp
    nlinarith [sq_nonneg ((z 1 - w 1) - ε⁻¹ * m * (z 0 - w 0)),
      mul_nonneg (sub_nonneg.2 hmq) (sq_nonneg (z 0 - w 0)),
      mul_nonneg (by linarith [min_le_left lam 1] : (0 : ℝ) ≤ lam / 2 - min lam 1 / 2)
        (sq_nonneg (z 0 - w 0)),
      mul_nonneg (by linarith [min_le_right lam 1] : (0 : ℝ) ≤ 1 / 2 - min lam 1 / 2)
        (sq_nonneg (z 1 - w 1))]
  -- the contraction bound against the equilibrium `0`, in the distance `‖T (x - y)‖`
  have hcontr := ContinuousSystem.IsContractingOn.of_oneSidedLipschitz_conj Tc hosL
  have hbound (t : ℝ) (ht : 0 ≤ t) :
      ‖Tc (x t)‖ ≤ Real.exp (-(min lam 1 / 2) * t) * ‖Tc (x 0)‖ := by
    have h := hcontr 0 (t + 1) (by linarith) x (fun _ => 0) (hx.mono Icc_subset_Ici_self)
      (ContinuousSystem.isTrajectoryOn_const fun τ => by
        rw [ContinuousSystem.vectorField_apply, hF']
        simp)
      (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) t ⟨ht, by linarith⟩
    simpa only [sub_zero] using h
  have hT : Tendsto (fun t => Tc (x t)) atTop (𝓝 0) :=
    LinearSystems.tendsto_zero_of_norm_le_envelope 1 ‖Tc (x 0)‖ 0 hc
      ((eventually_ge_atTop 0).mono fun t ht => by
        rw [one_mul, sub_zero]
        exact hbound t ht)
  simpa [Function.comp_def] using (Tc.symm.continuous.tendsto 0).comp hT

/-- For `E = ℓ/2 ‖x‖²` and `R = 0`, the forward–backward map is `(1 - γℓ) id`. -/
private lemma add_proximalGradientField_norm_sq (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin 2)) :
    x + proximalGradientField γ (fun x : EuclideanSpace ℝ (Fin 2) => ℓ / 2 * ‖x‖ ^ 2) 0 x =
      (1 - γ * ℓ) • x := by
  rw [proximalGradientField_zero hγ, gradient_mul_norm_sq]
  module

-- For `E = ℓ/2 ‖x‖²` and `R = 0`, the forward–backward map is `(1 - γℓ) id`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 8.26.
example (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin 2)) :
    x + proximalGradientField γ (fun x : EuclideanSpace ℝ (Fin 2) => ℓ / 2 * ‖x‖ ^ 2) 0 x =
      (1 - γ * ℓ) • x := by
  exact add_proximalGradientField_norm_sq hγ x

-- For `γℓ ≥ 2`, no trajectory of the iteration from `x(0) ≠ 0` converges.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 8.26.
example (hγ : 0 < γ) (hγℓ : 2 ≤ γ * ℓ)
    (hT : ∀ k x, s'.F k x () =
      x + proximalGradientField γ (fun x : EuclideanSpace ℝ (Fin 2) => ℓ / 2 * ‖x‖ ^ 2) 0 x)
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} (hx : s'.IsTrajectory (fun _ => ()) x) (hx₀ : x 0 ≠ 0) :
    ¬ ∃ xinf, Tendsto x atTop (𝓝 xinf) := by
  rintro ⟨xinf, h⟩
  have hstep (k : ℕ) : x (k + 1) = (1 - γ * ℓ) • x k := by
    rw [hx k, DiscreteSystem.vectorField_apply, hT, add_proximalGradientField_norm_sq hγ]
  -- `|1 - γℓ| ≥ 1`, so the norm never decreases
  have hnorm (k : ℕ) : ‖x 0‖ ≤ ‖x k‖ := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [hstep, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      nlinarith [norm_nonneg (x k)]
  -- each step has length `γℓ ‖x(k)‖ ≥ 2 ‖x(0)‖`, yet the steps tend to `0`
  have hdiff : Tendsto (fun k => ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
    simpa using ((h.comp (tendsto_add_atTop_nat 1)).sub h).norm
  have hle := ge_of_tendsto hdiff (Eventually.of_forall fun k => by
    rw [hstep, show (1 - γ * ℓ) • x k - x k = (-(γ * ℓ)) • x k by module, norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
    exact (mul_le_mul_of_nonneg_left (hnorm k) (by linarith)).trans' (by
      nlinarith [norm_nonneg (x 0)]) : ∀ᶠ k in atTop, 2 * ‖x 0‖ ≤ ‖x (k + 1) - x k‖)
  linarith [norm_pos_iff.2 hx₀]

end StepSizeLimits

-- The per-step factor `q = √(1 - (1 - α)σ²/α)` of the iteration is at most
-- `e^{-(1-α)σ²/(2α)}`, the decay of the flow with time-scaling factor `α` per step, that is,
-- per unit of flow time: `√(1 - a) ≤ e^{-a/2}` for every real `a`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 8.26.
example (α σ : ℝ) :
    √(1 - (1 - α) * σ ^ 2 / α) ≤ Real.exp (-((1 - α) * σ ^ 2 / (2 * α))) := by
  rw [show -((1 - α) * σ ^ 2 / (2 * α)) = -((1 - α) * σ ^ 2 / α) / 2 by ring, Real.exp_half]
  exact Real.sqrt_le_sqrt (by linarith [Real.add_one_le_exp (-((1 - α) * σ ^ 2 / α))])

end ProximalGradient

/-! ## Antagonistic opinion dynamics -/

section AntagonisticOpinions

open Network LinearSystems Matrix

open scoped NNReal LogNorm

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ι → (ι → ℝ) → ℝ} {a : ι → ι → ℝ}
  {b p : ι → ℝ} {ψ : ℝ → ℝ} {Y : Type*}

/-- Agent `i`'s cost as a function of its own opinion `z`. -/
private lemma opinionCost_update
    (hJ : ∀ i x, J i x = 1 / 2 * ∑ j ∈ Finset.univ.erase i, a i j * (x i - x j) ^ 2 +
      b i * (x i - p i) ^ 2 + ψ (x i))
    (x : ι → ℝ) (i : ι) :
    (fun z => J i (Function.update x i z)) = fun z =>
      1 / 2 * ∑ j ∈ Finset.univ.erase i, a i j * (z - x j) ^ 2 + b i * (z - p i) ^ 2 + ψ z := by
  funext z
  rw [hJ, Function.update_self, Finset.sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]

/-- The derivative of the quadratic part of agent `i`'s own-opinion cost. -/
private lemma hasDerivAt_opinionQuadratic (x : ι → ℝ) (i : ι) (z : ℝ) :
    HasDerivAt (fun z => 1 / 2 * ∑ j ∈ Finset.univ.erase i, a i j * (z - x j) ^ 2 +
        b i * (z - p i) ^ 2)
      (∑ j ∈ Finset.univ.erase i, a i j * (z - x j) + 2 * b i * (z - p i)) z := by
  have h1 : HasDerivAt (fun z => ∑ j ∈ Finset.univ.erase i, a i j * (z - x j) ^ 2)
      (∑ j ∈ Finset.univ.erase i, a i j * (2 * (z - x j))) z :=
    HasDerivAt.fun_sum fun j _ => ((((hasDerivAt_id' z).sub_const (x j)).fun_pow 2).const_mul
      (a i j)).congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun z => b i * (z - p i) ^ 2) (b i * (2 * (z - p i))) z :=
    ((((hasDerivAt_id' z).sub_const (p i)).fun_pow 2).const_mul (b i)).congr_deriv
      (by norm_num)
  refine ((h1.const_mul (1 / 2)).add h2).congr_deriv ?_
  rw [Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by ring
  · ring

/-- The pseudogradient of the opinion game, where `ψ` is differentiable. -/
private lemma pseudogradient_opinion
    (hJ : ∀ i x, J i x = 1 / 2 * ∑ j ∈ Finset.univ.erase i, a i j * (x i - x j) ^ 2 +
      b i * (x i - p i) ^ 2 + ψ (x i))
    {x : ι → ℝ} {i : ι} (hψ : DifferentiableAt ℝ ψ (x i)) :
    pseudogradient J x i =
      ∑ j ∈ Finset.univ.erase i, a i j * (x i - x j) + 2 * b i * (x i - p i) +
        deriv ψ (x i) := by
  simp only [pseudogradient]
  rw [opinionCost_update hJ, gradient_eq_deriv']
  exact ((hasDerivAt_opinionQuadratic x i (x i)).add hψ.hasDerivAt).deriv

/-- The pseudogradient of the opinion game vanishes where `ψ` is not differentiable. -/
private lemma pseudogradient_opinion_of_not_differentiableAt
    (hJ : ∀ i x, J i x = 1 / 2 * ∑ j ∈ Finset.univ.erase i, a i j * (x i - x j) ^ 2 +
      b i * (x i - p i) ^ 2 + ψ (x i))
    {x : ι → ℝ} {i : ι} (hψ : ¬ DifferentiableAt ℝ ψ (x i)) :
    pseudogradient J x i = 0 := by
  have hq := hasDerivAt_opinionQuadratic (a := a) (b := b) (p := p) x i (x i)
  simp only [pseudogradient]
  rw [opinionCost_update hJ, gradient_eq_deriv']
  -- the quadratic part is differentiable, so the sum is not
  refine deriv_zero_of_not_differentiableAt fun hd => hψ ?_
  exact (hd.sub hq.differentiableAt).congr_of_eventuallyEq
    (Eventually.of_forall fun z => by simp only [Pi.sub_apply]; ring)

/-- The partial gradient of agent `i` is `|aᵢⱼ|`-Lipschitz in `xⱼ`. -/
private lemma lipschitzWith_pseudogradient_opinion
    (hJ : ∀ i x, J i x = 1 / 2 * ∑ j ∈ Finset.univ.erase i, a i j * (x i - x j) ^ 2 +
      b i * (x i - p i) ^ 2 + ψ (x i))
    {i j : ι} (hji : j ≠ i) (x : ι → ℝ) :
    LipschitzWith ‖a i j‖₊ fun w => pseudogradient J (Function.update x j w) i := by
  have hxi (w : ℝ) : Function.update x j w i = x i := Function.update_of_ne hji.symm w x
  by_cases h : DifferentiableAt ℝ ψ (x i)
  · refine LipschitzWith.of_dist_le_mul fun w w' => le_of_eq ?_
    -- only the `j`-th term of the sum depends on `w`
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩
    rw [pseudogradient_opinion hJ (by rwa [hxi]), pseudogradient_opinion hJ (by rwa [hxi]),
      hxi, hxi, Real.dist_eq, Real.dist_eq, coe_nnNorm, Real.norm_eq_abs,
      add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single_of_mem j hj fun k _ hkj => by
        simp [Function.update_of_ne hkj],
      Function.update_self, Function.update_self,
      show a i j * (x i - w) - a i j * (x i - w') = a i j * (w' - w) by ring, abs_mul,
      abs_sub_comm w' w]
  · -- the partial gradient vanishes identically
    rw [show (fun w => pseudogradient J (Function.update x j w) i) = fun _ => 0 from
      funext fun w => pseudogradient_opinion_of_not_differentiableAt hJ (by rwa [hxi])]
    exact (LipschitzWith.const 0).weaken zero_le

/-- For convex `ψ`, agent `i`'s cost is `(2bᵢ + ∑ⱼ aᵢⱼ)`-strongly convex in its own opinion. -/
private lemma strongConvexOn_opinionCost
    (hJ : ∀ i x, J i x = 1 / 2 * ∑ j ∈ Finset.univ.erase i, a i j * (x i - x j) ^ 2 +
      b i * (x i - p i) ^ 2 + ψ (x i))
    (hψ : ConvexOn ℝ univ ψ) (i : ι) (x : ι → ℝ) :
    StrongConvexOn univ (2 * b i + ∑ j ∈ Finset.univ.erase i, a i j)
      fun z => J i (Function.update x i z) := by
  rw [opinionCost_update hJ, strongConvexOn_iff_convex]
  -- the cost minus `(νᵢ/2) z²` is an affine function plus `ψ`
  refine (((convexOn_const (1 / 2 * ∑ j ∈ Finset.univ.erase i, a i j * x j ^ 2 + b i * p i ^ 2)
    convex_univ).add ((LinearMap.mulLeft ℝ
      (-(∑ j ∈ Finset.univ.erase i, a i j * x j) - 2 * b i * p i)).convexOn convex_univ)).add
    hψ).congr fun z _ => ?_
  have hsum : ∑ j ∈ Finset.univ.erase i, a i j * (z - x j) ^ 2 =
      (∑ j ∈ Finset.univ.erase i, a i j) * z ^ 2 + ∑ j ∈ Finset.univ.erase i, a i j * x j ^ 2 -
        2 * z * ∑ j ∈ Finset.univ.erase i, a i j * x j := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [Pi.add_apply, LinearMap.mulLeft_apply, Real.norm_eq_abs, sq_abs, hsum]
  ring

/-- `∑ⱼ (|aᵢⱼ| - aᵢⱼ)` is twice the total antagonistic weight `∑_{aᵢⱼ < 0} |aᵢⱼ|`. -/
private lemma sum_abs_sub_eq_two_mul_sum_neg (i : ι) :
    ∑ j ∈ Finset.univ.erase i, (|a i j| - a i j) =
      2 * ∑ j ∈ (Finset.univ.erase i).filter (fun j => a i j < 0), |a i j| := by
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [abs_of_neg h]
    ring
  · rw [abs_of_nonneg (not_lt.1 h)]
    ring

/-- Under weak antagonism every rate `νᵢ = 2bᵢ + ∑ⱼ aᵢⱼ` is positive. -/
private lemma rate_pos_of_weakAntagonism
    (hb : ∀ i, ∑ j ∈ (Finset.univ.erase i).filter (fun j => a i j < 0), |a i j| < b i)
    (i : ι) :
    0 < 2 * b i + ∑ j ∈ Finset.univ.erase i, a i j := by
  have h := sum_abs_sub_eq_two_mul_sum_neg (a := a) i
  rw [Finset.sum_sub_distrib] at h
  -- the antagonistic weight is at most the total weight, and nonnegative
  have hle : ∑ j ∈ (Finset.univ.erase i).filter (fun j => a i j < 0), |a i j| ≤
      ∑ j ∈ Finset.univ.erase i, |a i j| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _
  have h0 : 0 ≤ ∑ j ∈ (Finset.univ.erase i).filter (fun j => a i j < 0), |a i j| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  linarith [hb i]

/-- Under weak antagonism the pseudogradient gain matrix is Hurwitz. -/
private lemma isHurwitz_opinionGain
    (hb : ∀ i, ∑ j ∈ (Finset.univ.erase i).filter (fun j => a i j < 0), |a i j| < b i) :
    IsHurwitz (gainMatrix (fun i => 2 * b i + ∑ j ∈ Finset.univ.erase i, a i j)
      fun i j => ‖a i j‖₊) := by
  -- the Metzler gain matrix maps `𝟙 > 0` to the negative row sums
  refine (isMetzler_gainMatrix _ _).isHurwitz_iff_exists_pos_mulVec_neg.2
    ⟨1, fun _ => one_pos, fun i => ?_⟩
  have hoff : ∑ j ∈ Finset.univ.erase i,
      gainMatrix (fun i => 2 * b i + ∑ j ∈ Finset.univ.erase i, a i j) (fun i j => ‖a i j‖₊) i j *
        (1 : ι → ℝ) j = ∑ j ∈ Finset.univ.erase i, |a i j| :=
    Finset.sum_congr rfl fun j hj => by
      simp [gainMatrix, (Finset.ne_of_mem_erase hj).symm]
  rw [mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hoff]
  simp only [gainMatrix, of_apply, ↓reduceIte, Pi.one_apply, mul_one]
  have h := sum_abs_sub_eq_two_mul_sum_neg (a := a) i
  rw [Finset.sum_sub_distrib] at h
  linarith [hb i]

/-- The costs of the opinion game are continuously differentiable. -/
private lemma contDiff_opinionCost
    (hJ : ∀ i x, J i x = 1 / 2 * ∑ j ∈ Finset.univ.erase i, a i j * (x i - x j) ^ 2 +
      b i * (x i - p i) ^ 2 + ψ (x i))
    (hψd : ContDiff ℝ 1 ψ) (i : ι) :
    ContDiff ℝ 1 (J i) := by
  have hev (k : ι) : ContDiff ℝ 1 fun x : ι → ℝ => x k := contDiff_apply ℝ (fun _ => ℝ) k
  rw [show J i = _ from funext (hJ i)]
  exact ((contDiff_const.mul (ContDiff.sum fun j _ => contDiff_const.mul
    (((hev i).sub (hev j)).pow 2))).add
    (contDiff_const.mul (((hev i).sub contDiff_const).pow 2))).add (hψd.comp (hev i))

-- The opinion game: agent `i` has cost
-- `Jᵢ(x) = ½ ∑_{j ≠ i} aᵢⱼ (xᵢ - xⱼ)² + bᵢ (xᵢ - pᵢ)² + ψ(xᵢ)`, and its pseudogradient is
-- `∑_{j ≠ i} aᵢⱼ (xᵢ - xⱼ) + 2bᵢ (xᵢ - pᵢ) + ψ'(xᵢ)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 8.37.
example (hJ : ∀ i x, J i x = 1 / 2 * ∑ j ∈ Finset.univ.erase i, a i j * (x i - x j) ^ 2 +
      b i * (x i - p i) ^ 2 + ψ (x i))
    (hψ : Differentiable ℝ ψ) (x : ι → ℝ) (i : ι) :
    pseudogradient J x i =
      ∑ j ∈ Finset.univ.erase i, a i j * (x i - x j) + 2 * b i * (x i - p i) + deriv ψ (x i) := by
  exact pseudogradient_opinion hJ (hψ (x i))

-- The partial gradient of agent `i` is `|aᵢⱼ|`-Lipschitz in `xⱼ`: the gains are
-- `ℓᵢⱼ = |aᵢⱼ|`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 8.37.
example (hJ : ∀ i x, J i x = 1 / 2 * ∑ j ∈ Finset.univ.erase i, a i j * (x i - x j) ^ 2 +
      b i * (x i - p i) ^ 2 + ψ (x i))
    {i j : ι} (hji : j ≠ i) (x : ι → ℝ) :
    LipschitzWith ‖a i j‖₊ fun w => pseudogradient J (Function.update x j w) i := by
  exact lipschitzWith_pseudogradient_opinion hJ hji x

-- For convex `ψ`, agent `i`'s cost is `νᵢ`-strongly convex in its own opinion, with
-- `νᵢ = 2bᵢ + ∑_{j ≠ i} aᵢⱼ`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 8.37.
example (hJ : ∀ i x, J i x = 1 / 2 * ∑ j ∈ Finset.univ.erase i, a i j * (x i - x j) ^ 2 +
      b i * (x i - p i) ^ 2 + ψ (x i))
    (hψ : ConvexOn ℝ univ ψ) (i : ι) (x : ι → ℝ) :
    StrongConvexOn univ (2 * b i + ∑ j ∈ Finset.univ.erase i, a i j)
      fun z => J i (Function.update x i z) := by
  exact strongConvexOn_opinionCost hJ hψ i x

-- Under weak antagonism `bᵢ > ∑_{aᵢⱼ < 0} |aᵢⱼ|`, every rate `νᵢ` is positive.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 8.37, eq. (8.82).
example (hb : ∀ i, ∑ j ∈ (Finset.univ.erase i).filter (fun j => a i j < 0), |a i j| < b i)
    (i : ι) :
    0 < 2 * b i + ∑ j ∈ Finset.univ.erase i, a i j := by
  exact rate_pos_of_weakAntagonism hb i

-- Under weak antagonism the pseudogradient gain matrix is Hurwitz: it is Metzler, and its row
-- sums are `2 (∑_{aᵢⱼ < 0} |aᵢⱼ| - bᵢ) < 0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 8.37, eq. (8.82).
example (hb : ∀ i, ∑ j ∈ (Finset.univ.erase i).filter (fun j => a i j < 0), |a i j| < b i) :
    IsHurwitz (gainMatrix (fun i => 2 * b i + ∑ j ∈ Finset.univ.erase i, a i j)
      fun i j => ‖a i j‖₊) := by
  exact isHurwitz_opinionGain hb

-- Under weak antagonism, for continuously differentiable convex `ψ`, pseudogradient play is
-- strongly infinitesimally contracting in a weighted ℓ₂ composite norm.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 8.37.
example {s : ContinuousSystem (ι → ℝ) Unit Y}
    (hJ : ∀ i x, J i x = 1 / 2 * ∑ j ∈ Finset.univ.erase i, a i j * (x i - x j) ^ 2 +
      b i * (x i - p i) ^ 2 + ψ (x i))
    (hψ : ConvexOn ℝ univ ψ) (hψd : ContDiff ℝ 1 ψ)
    (hb : ∀ i, ∑ j ∈ (Finset.univ.erase i).filter (fun j => a i j < 0), |a i j| < b i)
    (hF : ∀ t x, s.F t x () = -pseudogradient J x) :
    ∃ c > 0, ∃ (η : ι → ℝ) (hη : (diagonal η).PosDef), ∀ t,
      (VectorNorm.composite (fun _ => VectorNorm.induced (LinearEquiv.refl ℝ ℝ))
          (VectorNorm.isMonotone_weightedEuclidean_diagonal hη)).oneSidedLipschitz univ
          (s.vectorField (fun _ => ()) t) ≤ ((-c : ℝ) : EReal) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- no agents: the state space is a point, where every one-sided Lipschitz bound holds
    refine ⟨1, one_pos, fun _ => 1, posDef_diagonal_iff.2 fun _ => one_pos, fun t => ?_⟩
    rw [VectorNorm.oneSidedLipschitz_univ]
    exact oneSidedLipschitz_le_of_forall fun a _ b _ hab =>
      (hab (WithVectorNorm.ext (funext isEmptyElim))).elim
  -- the rates `νᵢ = 2bᵢ + ∑ⱼ aᵢⱼ > 0`, the gains `|aᵢⱼ|`, and the Hurwitz gain matrix
  let ν : ι → ℝ≥0 := fun i => ⟨_, (rate_pos_of_weakAntagonism hb i).le⟩
  have hα : (gainMatrix (fun i => (ν i : ℝ)) fun i j => ‖a i j‖₊).spectralAbscissa < 0 :=
    (isHurwitz_iff_spectralAbscissa_neg _).1 (isHurwitz_opinionGain hb)
  -- take `c = -α(Γ_PG) / 2`
  obtain ⟨η, hη, h⟩ := PseudogradientPlay.contraction (ν := ν) (ℓ := fun i j => ‖a i j‖₊) hF
    (contDiff_opinionCost hJ hψd) (strongConvexOn_opinionCost hJ hψ)
    (fun i j hji x => lipschitzWith_pseudogradient_opinion hJ hji x)
    (c := -(gainMatrix (fun i => (ν i : ℝ)) fun i j => ‖a i j‖₊).spectralAbscissa / 2)
    (by linarith)
  exact ⟨_, by linarith, η, hη, h⟩

-- Under the same assumptions, best-response play is strongly infinitesimally contracting in a
-- weighted ℓ₂ composite norm: the best-response gain matrix is Hurwitz as well.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 8.37.
example {s : ContinuousSystem (ι → ℝ) Unit Y}
    (hJ : ∀ i x, J i x = 1 / 2 * ∑ j ∈ Finset.univ.erase i, a i j * (x i - x j) ^ 2 +
      b i * (x i - p i) ^ 2 + ψ (x i))
    (hψ : ConvexOn ℝ univ ψ) (hψd : ContDiff ℝ 1 ψ)
    (hb : ∀ i, ∑ j ∈ (Finset.univ.erase i).filter (fun j => a i j < 0), |a i j| < b i)
    (hF : ∀ t x, s.F t x () = bestResponse J x - x) :
    ∃ c > 0, ∃ (η : ι → ℝ) (hη : (diagonal η).PosDef), ∀ t,
      (VectorNorm.composite (fun _ => VectorNorm.induced (LinearEquiv.refl ℝ ℝ))
          (VectorNorm.isMonotone_weightedEuclidean_diagonal hη)).oneSidedLipschitz univ
          (s.vectorField (fun _ => ()) t) ≤ ((-c : ℝ) : EReal) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- no agents: the state space is a point, where every one-sided Lipschitz bound holds
    refine ⟨1, one_pos, fun _ => 1, posDef_diagonal_iff.2 fun _ => one_pos, fun t => ?_⟩
    rw [VectorNorm.oneSidedLipschitz_univ]
    exact oneSidedLipschitz_le_of_forall fun a _ b _ hab =>
      (hab (WithVectorNorm.ext (funext isEmptyElim))).elim
  -- the rates `νᵢ = 2bᵢ + ∑ⱼ aᵢⱼ > 0`; the best-response gain matrix is Hurwitz too
  let ν : ι → ℝ≥0 := fun i => ⟨_, (rate_pos_of_weakAntagonism hb i).le⟩
  have hν (i : ι) : 0 < ν i := NNReal.coe_pos.1 (rate_pos_of_weakAntagonism hb i)
  have hH := (isHurwitz_gainMatrix_iff_isHurwitz_gainMatrix_div hν fun i j => ‖a i j‖₊).1
    (isHurwitz_opinionGain hb)
  have hα := (isHurwitz_iff_spectralAbscissa_neg _).1 hH
  -- take `c = -α(Γ_BR) / 2`
  obtain ⟨η, hη, h⟩ := BestResponsePlay.contraction (ν := ν) (ℓ := fun i j => ‖a i j‖₊) hF
    (fun i => (contDiff_opinionCost hJ hψd i).differentiable one_ne_zero)
    (strongConvexOn_opinionCost hJ hψ) hν
    (fun i j hji x => lipschitzWith_pseudogradient_opinion hJ hji x)
    (c := -(gainMatrix (fun _ => 1) fun i j => ‖a i j‖₊ / ν i).spectralAbscissa / 2)
    (by linarith)
  exact ⟨_, by linarith, η, hη, h⟩

end AntagonisticOpinions

/-! ## Parametric optimization: uniformity in the state -/

section ParametricUniformity

variable {X Λ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ] [CompleteSpace Λ]

-- The cost `E(x, u) = u ‖x‖²/2` has gradient `u x`, so its Hessian `u I` satisfies the curvature
-- bounds `ν I ⪯ u I ⪯ ℓ I` for `u ∈ [ν, ℓ]`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remarks 8.39 (i).
example (u : ℝ) (x : X) :
    ∇ (fun y : X => u * ‖y‖ ^ 2 / 2) x = u • x := by
  simp_rw [← div_mul_eq_mul_div]
  exact gradient_mul_norm_sq x

-- Yet it has no uniform parameter Lipschitz bound: `∇ₓE(x, u) - ∇ₓE(x, v) = (u - v) x` is
-- unbounded in `x` for `u ≠ v`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remarks 8.39 (i).
example [Nontrivial X] {ν ℓ : ℝ} (hνℓ : ν < ℓ) :
    ¬ ∃ ℓEu : ℝ, ∀ x : X, ∀ u ∈ Icc ν ℓ, ∀ v ∈ Icc ν ℓ,
      ‖∇ (fun y : X => u * ‖y‖ ^ 2 / 2) x - ∇ (fun y : X => v * ‖y‖ ^ 2 / 2) x‖ ≤
        ℓEu * |u - v| := by
  rintro ⟨M, hM⟩
  -- at a point of norm `|M| + 1`, with `u = ℓ` and `v = ν`
  obtain ⟨y, hy⟩ := exists_norm_eq X (c := |M| + 1) (by positivity)
  have h := hM y ℓ ⟨hνℓ.le, le_rfl⟩ ν ⟨le_rfl, hνℓ.le⟩
  simp only [← div_mul_eq_mul_div, gradient_mul_norm_sq] at h
  rw [← sub_smul, norm_smul, Real.norm_eq_abs, hy] at h
  nlinarith [abs_pos.2 (sub_ne_zero.2 hνℓ.ne'), le_abs_self M]

-- Primal-dual fields with different constraint matrices `A₁ ≠ A₂` differ by
-- `(-(A₁ - A₂)ᵀ λ, (A₁ - A₂) x / τ)`, which is unbounded on `X × Λ`: with a parameter-dependent
-- constraint matrix there is no uniform parameter Lipschitz bound.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remarks 8.39 (ii).
example (E : X → ℝ) (b : Λ) (τ : ℝ) {A₁ A₂ : X →L[ℝ] Λ} (hA : A₁ ≠ A₂) :
    ¬ ∃ M : ℝ, ∀ z : WithLp 2 (X × Λ),
      ‖primalDualField E A₁ b τ z - primalDualField E A₂ b τ z‖ ≤ M := by
  rintro ⟨M, hM⟩
  -- a multiplier `l` on which the adjoints differ
  obtain ⟨l, hl⟩ : ∃ l, ContinuousLinearMap.adjoint A₁ l ≠ ContinuousLinearMap.adjoint A₂ l := by
    by_contra! h
    exact hA (ContinuousLinearMap.adjoint.injective (ContinuousLinearMap.ext h))
  have hw : 0 < ‖ContinuousLinearMap.adjoint A₁ l - ContinuousLinearMap.adjoint A₂ l‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 hl)
  -- at `z = (0, c l)` the fields differ by `(-c (A₁ᵀ - A₂ᵀ) l, 0)`
  set c := (|M| + 1) / ‖ContinuousLinearMap.adjoint A₁ l - ContinuousLinearMap.adjoint A₂ l‖
  have h := hM (WithLp.toLp 2 (0, c • l))
  rw [show primalDualField E A₁ b τ (WithLp.toLp 2 (0, c • l)) -
      primalDualField E A₂ b τ (WithLp.toLp 2 (0, c • l)) =
      WithLp.toLp 2 (-(c • (ContinuousLinearMap.adjoint A₁ l -
        ContinuousLinearMap.adjoint A₂ l)), (0 : Λ)) by
    simp only [primalDualField, ← WithLp.toLp_sub, Prod.mk_sub_mk, WithLp.toLp_fst,
      WithLp.toLp_snd, map_zero, map_smul, smul_sub]
    congr 2 <;> abel,
    WithLp.norm_toLp_fst, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ hw.ne'] at h
  linarith [le_abs_self M]

end ParametricUniformity
