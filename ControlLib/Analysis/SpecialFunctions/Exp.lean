/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Architect
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The exponential function

Facts about `Real.exp` that Mathlib does not have: the decay of an exponential envelope
`K e^{-γ (t - t₀)}` at infinity, the comparison `s / (1 + s) ≤ 1 - e^{-s}`, and the exponential
convolution kernel `Φ(a, b, t) = ∫₀ᵗ e^{-a (t - τ)} e^{-b τ} dτ`.

## Main results

* `Real.tendsto_const_mul_exp_neg` — `K e^{-γ (t - t₀)} → 0` as `t → ∞`, for `γ > 0`.
* `Real.tendsto_const_mul_exp_neg_nhdsGT` — `K e^{-γ t} → 0` from above, for `K, γ > 0`.
* `Real.div_one_add_le_one_sub_exp_neg` — `s / (1 + s) ≤ 1 - e^{-s}` for `s ≥ 0`.
* `Real.expConvolutionKernel` — the kernel `Φ(a, b, t)`: `(e^{-b t} - e^{-a t}) / (a - b)` for
  `a ≠ b`, `t e^{-a t}` for `a = b`; `Real.integral_exp_mul_exp_eq_expConvolutionKernel` — it is
  the convolution `∫_{t₀}^t e^{-a (t - τ)} e^{-b (τ - t₀)} dτ`;
  `Real.expConvolutionKernel_le_of_ne`, `Real.expConvolutionKernel_self_le` — its exponential
  bounds, at the rate `min(a, b)` for `a ≠ b` and at every rate `a - δ` for `a = b`.
-/

@[expose] public section

open Filter Topology

namespace Real

/-- The decay envelope `t ↦ K e^{-γ (t - t₀)}` vanishes at infinity, for `γ > 0`.

Nothing but `Real.tendsto_exp_atBot` composed with the affine map `t ↦ -γ (t - t₀)`, which
tends to `atBot` because `-γ < 0`. -/
@[blueprint "lem:tendsto-const-mul-exp-neg"
  (title := "The decay envelope vanishes")
  (latexEnv := "lemma")
  (statement := /-- For $\gamma > 0$ and any constants $K, t_{0}$,
    \[
      \lim_{t \to \infty} K\,e^{-\gamma(t - t_{0})} = 0.
    \] -/)
  (proof := /-- The affine map $t \mapsto -\gamma(t - t_{0})$ tends to $-\infty$ because
    $-\gamma < 0$; compose with $\exp$ and scale by $K$. -/)]
lemma tendsto_const_mul_exp_neg (K t₀ : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => K * Real.exp (-γ * (t - t₀))) atTop (𝓝 0) := by
  have haff : Tendsto (fun t : ℝ => -γ * (t - t₀)) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (by linarith)
      (by simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-t₀) tendsto_id)
  simpa using (Real.tendsto_exp_atBot.comp haff).const_mul K

/-- For `K, γ > 0`, the envelope `K e^{-γ t}` tends to `0` from above as `t → ∞`. -/
@[blueprint "lem:real-tendsto-const-mul-exp-neg-nhdsGT"
  (title := "A positive decay envelope vanishes from above")
  (latexEnv := "lemma")
  (statement := /-- For $K > 0$ and $\gamma > 0$, $K e^{-\gamma t} \to 0$ from above as
    $t \to \infty$. -/)
  (proof := /-- The envelope tends to $0$ (\cref{lem:tendsto-const-mul-exp-neg} with
    $t_{0} = 0$), and it is positive. -/)]
theorem tendsto_const_mul_exp_neg_nhdsGT {K γ : ℝ}
    (hK : 0 < K)
    (hγ : 0 < γ) :
    Tendsto (fun t => K * exp (-γ * t)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_const_mul_exp_neg K 0 hγ,
    Eventually.of_forall fun _ => mul_pos hK (exp_pos _)⟩

/-- `s / (1 + s) ≤ 1 - e^{-s}` for `s ≥ 0`, from `1 + s ≤ eˢ`. -/
@[blueprint "lem:real-div-one-add-le-one-sub-exp-neg"
  (title := "A lower bound for one minus a decaying exponential")
  (latexEnv := "lemma")
  (statement := /-- For $s \ge 0$, $\dfrac{s}{1 + s} \le 1 - e^{-s}$. -/)
  (proof := /-- $1 + s \le e^{s}$, so $e^{-s} \le 1/(1 + s)$, and
    $s/(1 + s) = 1 - 1/(1 + s)$. -/)]
theorem div_one_add_le_one_sub_exp_neg {s : ℝ}
    (hs : 0 ≤ s) :
    s / (1 + s) ≤ 1 - exp (-s) := by
  have h : exp (-s) ≤ 1 / (1 + s) := by
    rw [exp_neg, one_div]
    exact inv_anti₀ (by linarith) (by linarith [add_one_le_exp s])
  calc s / (1 + s) = 1 - 1 / (1 + s) := by field_simp; ring
    _ ≤ 1 - exp (-s) := by linarith

/-! ### The exponential convolution kernel -/

/-- **The exponential convolution kernel**
`Φ(a, b, t) = (e^{-b t} - e^{-a t}) / (a - b)` for `a ≠ b` and `Φ(a, a, t) = t e^{-a t}`: the
convolution `∫₀ᵗ e^{-a (t - τ)} e^{-b τ} dτ` of two decaying exponentials
(`Real.integral_exp_mul_exp_eq_expConvolutionKernel`). -/
@[blueprint "def:real-expConvolutionKernel"
  (title := "The exponential convolution kernel")
  (statement := /-- For $a, b, t \in \mathbb{R}$,
    \[ \Phi(a, b, t) = \begin{cases} \dfrac{e^{-b t} - e^{-a t}}{a - b}, & a \ne b, \\[1ex]
      t\, e^{-a t}, & a = b. \end{cases} \] -/)]
noncomputable def expConvolutionKernel (a b t : ℝ) : ℝ :=
  if a = b then t * exp (-a * t) else (exp (-b * t) - exp (-a * t)) / (a - b)

/-- **The kernel is the convolution of two exponentials**:
`∫_{t₀}^t e^{-a (t - τ)} e^{-b (τ - t₀)} dτ = Φ(a, b, t - t₀)`. -/
@[blueprint "lem:real-integral-exp-mul-exp-eq-expConvolutionKernel"
  (title := "The exponential convolution kernel is a convolution")
  (latexEnv := "lemma")
  (statement := /-- For $a, b, t_0, t \in \mathbb{R}$,
    \[ \int_{t_0}^{t} e^{-a (t - \tau)} e^{-b (\tau - t_0)}\, \mathrm{d}\tau
      = \Phi(a, b, t - t_0) \]
    (\cref{def:real-expConvolutionKernel}). -/)
  (proof := /-- For $a \ne b$, the function
    $\tau \mapsto e^{-a (t - \tau)} e^{-b (\tau - t_0)} / (a - b)$ is a primitive of the
    integrand; evaluate it at $t$ and $t_0$.  For $a = b$, the integrand is the constant
    $e^{-a (t - t_0)}$. -/)]
theorem integral_exp_mul_exp_eq_expConvolutionKernel (a b t₀ t : ℝ) :
    ∫ τ in t₀..t, exp (-a * (t - τ)) * exp (-b * (τ - t₀)) =
      expConvolutionKernel a b (t - t₀) := by
  unfold expConvolutionKernel
  split_ifs with hab
  · -- `a = b`: the integrand is the constant `e^{-a (t - t₀)}`
    subst hab
    rw [intervalIntegral.integral_congr (g := fun _ => exp (-a * (t - t₀))) fun τ _ => by
      simp only [← exp_add]
      ring_nf, intervalIntegral.integral_const, smul_eq_mul]
  · -- `a ≠ b`: a primitive of the integrand
    have hab' : a - b ≠ 0 := sub_ne_zero.2 hab
    have hprim : ∀ τ, HasDerivAt
        (fun τ => exp (-a * (t - τ)) * exp (-b * (τ - t₀)) / (a - b))
        (exp (-a * (t - τ)) * exp (-b * (τ - t₀))) τ := fun τ => by
      refine ((((hasDerivAt_id τ).const_sub t).const_mul (-a)).exp.mul
        (((hasDerivAt_id τ).sub_const t₀).const_mul (-b)).exp).div_const (a - b)
        |>.congr_deriv ?_
      simp only [id]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hprim τ)
      ((by fun_prop : Continuous fun τ =>
        exp (-a * (t - τ)) * exp (-b * (τ - t₀))).intervalIntegrable _ _)]
    simp only [sub_self, mul_zero, exp_zero, one_mul, mul_one]
    ring

/-- **The kernel decays at the slower rate**: for `a ≠ b` and `t ≥ 0`,
`Φ(a, b, t) ≤ e^{-min(a, b) t} / |a - b|`. -/
@[blueprint "lem:real-expConvolutionKernel-le-of-ne"
  (title := "Exponential bound of the convolution kernel")
  (latexEnv := "lemma")
  (statement := /-- For $a \ne b$ and $t \ge 0$,
    $\Phi(a, b, t) \le \dfrac{e^{-\min(a, b)\, t}}{|a - b|}$
    (\cref{def:real-expConvolutionKernel}). -/)
  (proof := /-- $\Phi(a, b, t) = |e^{-b t} - e^{-a t}| / |a - b|$, since the numerator and the
    denominator have the same sign.  The two exponentials are positive, so their difference is
    at most the larger one, $\max(e^{-a t}, e^{-b t}) = e^{-\min(a, b)\, t}$ for $t \ge 0$. -/)]
theorem expConvolutionKernel_le_of_ne {a b t : ℝ}
    (hab : a ≠ b)
    (ht : 0 ≤ t) :
    expConvolutionKernel a b t ≤ exp (-min a b * t) / |a - b| := by
  rw [expConvolutionKernel, ite_eq_right hab]
  calc (exp (-b * t) - exp (-a * t)) / (a - b)
      ≤ |exp (-b * t) - exp (-a * t)| / |a - b| := by
        rw [← abs_div]
        exact le_abs_self _
    -- a difference of two positive numbers is at most the larger one
    _ ≤ max (exp (-a * t)) (exp (-b * t)) / |a - b| := by
        have ha := exp_pos (-a * t)
        have hb := exp_pos (-b * t)
        gcongr
        exact abs_sub_le_iff.2 ⟨by linarith [le_max_right (exp (-a * t)) (exp (-b * t))],
          by linarith [le_max_left (exp (-a * t)) (exp (-b * t))]⟩
    _ = exp (-min a b * t) / |a - b| := by
        rw [← exp_monotone.map_max, ← max_mul_of_nonneg _ _ ht, ← neg_inf]

/-- **The resonant kernel decays at every slower rate**: for `δ > 0`,
`Φ(a, a, t) = t e^{-a t} ≤ e^{-(a - δ) t} / (δ e)`. -/
@[blueprint "lem:real-expConvolutionKernel-self-le"
  (title := "Exponential bound of the resonant convolution kernel")
  (latexEnv := "lemma")
  (statement := /-- For $\delta > 0$ and every $t$,
    $\Phi(a, a, t) = t\, e^{-a t} \le (\delta e)^{-1} e^{-(a - \delta) t}$
    (\cref{def:real-expConvolutionKernel}). -/)
  (proof := /-- $y e^{-y} \le e^{-1}$ for every real $y$; at $y = \delta t$ this is
    $t e^{-\delta t} \le (\delta e)^{-1}$.  Multiply by $e^{-(a - \delta) t}$. -/)]
theorem expConvolutionKernel_self_le {a δ : ℝ}
    (hδ : 0 < δ)
    (t : ℝ) :
    expConvolutionKernel a a t ≤ exp (-(a - δ) * t) / (δ * exp 1) := by
  rw [expConvolutionKernel, ite_eq_left rfl]
  calc t * exp (-a * t) = δ * t * exp (-(δ * t)) * exp (-(a - δ) * t) / δ := by
        rw [mul_assoc (δ * t), ← exp_add, show -(δ * t) + -(a - δ) * t = -a * t by ring]
        field_simp
    -- `y e^{-y} ≤ e^{-1}` at `y = δ t`
    _ ≤ exp (-1) * exp (-(a - δ) * t) / δ := by
        gcongr
        exact mul_exp_neg_le_exp_neg_one (δ * t)
    _ = exp (-(a - δ) * t) / (δ * exp 1) := by
        rw [exp_neg]
        field_simp

end Real
