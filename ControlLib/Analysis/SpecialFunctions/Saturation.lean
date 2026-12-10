/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Architect
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The saturation

The saturation `sat_{[a,b]}` clips each component of a vector to an interval `[a i, b i]`, with
bounds in the extended reals.  Its symmetric scalar case `sat_δ(r) = sign(r) min {|r|, δ}` is the
clipping of `r` to `[-δ, δ]`.

## Main definitions

* `saturation a b x` — the componentwise saturation `min (b i) (max (a i) (x i))`, with bounds in
  `EReal`.
* `symmetricSaturation δ r` — the symmetric saturation `sat_δ` of a real number.

## Main results

* `saturation_apply`, `saturation_coe_apply` — the components of the saturation, with extended
  and with real bounds.
* `saturation_symmetric` — the symmetric saturation has components `sign (x i) * min |x i| δ`.
* `saturation_zero_top` — the saturation to `[0, +∞]` is the positive part.
* `symmetricSaturation_eq_min_max` — `sat_δ(r) = min δ (max (-δ) r)`.
* `lipschitzWith_symmetricSaturation`, `lipschitzWith_mul_symmetricSaturation` — `sat_δ` is
  `1`-Lipschitz and `r ↦ a sat_δ(r)` is `|a|`-Lipschitz.
* `symmetricSaturation_of_abs_le`, `symmetricSaturation_of_nonneg` — `sat_δ(r) = δ` beyond `|δ|`
  and `sat_δ(r) = min r δ` for `r ≥ 0`.
* `integral_indicator_Iic_eq_mul_symmetricSaturation` — `∫₀ʳ c 1_{s ≤ δ} ds = c sat_δ(r)` for
  `δ, r ≥ 0`.
* `abs_sub_mul_symmetricSaturation` — `|r - a sat_δ(r)| = |r| - a min {|r|, δ}` for `a ≤ 1`.

## Soft thresholding and the Huber function

* `softThreshold θ s` — the soft-thresholding map `soft_θ(s) = sign(s) max {|s| - θ, 0}`.
* `huber γ lam s` — the scaled Huber function `h_{γ,λ}`: quadratic `s² / (2γ)` on `|s| ≤ γλ`,
  affine `λ|s| - γλ² / 2` beyond.
* `softThreshold_eq_sub_mul_symmetricSaturation` — `soft_θ(s) = s - θ sat_1(s / θ)`.
* `hasDerivAt_huber` — `h_{γ,λ}' (s) = sat_λ(s / γ)`.
-/

@[expose] public section

/-- The **saturation** of `x : ι → ℝ` to the box `[a, b]`, for `a i ∈ [-∞, +∞)` and
`b i ∈ (-∞, +∞]`: componentwise `min (b i) (max (a i) (x i))`.  With `a i ≤ b i` the value is
finite; otherwise it is an unspecified real number.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.4 (iv),
equation (1.23). -/
@[blueprint "ctds:eq:saturation"
  (title := "Saturation")
  (statement := /-- Given $a \in (\mathbb{R} \cup \{-\infty\})^{n}$ and
    $b \in (\mathbb{R} \cup \{+\infty\})^{n}$, the \emph{saturation function}
    $\operatorname{sat}_{[a,b]} : \mathbb{R}^{n} \to \mathbb{R}^{n}$ is defined componentwise by
    \[ \bigl(\operatorname{sat}_{[a,b]}(x)\bigr)_i = \min\bigl\{b_i, \max\{a_i, x_i\}\bigr\}. \]
    With $a_i \le b_i$ the value is finite; otherwise it is an unspecified real number.  The
    index set is any type.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E1.4~(iv), equation~(1.23). -/)]
noncomputable def saturation {ι : Type*} (a b : ι → EReal) (x : ι → ℝ) : ι → ℝ :=
  fun i => (min (b i) (max (a i) (x i : EReal))).toReal

/-- The components of the saturation: `min (b i) (max (a i) (x i))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.4 (iv),
equation (1.23). -/
@[blueprint "ctds:eq:saturation:apply"
  (title := "Components of the saturation")
  (latexEnv := "lemma")
  (statement := /-- $\bigl(\operatorname{sat}_{[a,b]}(x)\bigr)_i$ (\cref{ctds:eq:saturation}) is
    $\min\{b_i, \max\{a_i, x_i\}\}$, read as a real number.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E1.4~(iv), equation~(1.23). -/)
  (proof := /-- The definition. -/)]
theorem saturation_apply {ι : Type*} (a b : ι → EReal) (x : ι → ℝ) (i : ι) :
    saturation a b x i = (min (b i) (max (a i) (x i : EReal))).toReal :=
  rfl

/-- With real bounds the saturation is the real number `min (b i) (max (a i) (x i))`. -/
@[blueprint "lem:saturation-coe-apply"
  (title := "Saturation with real bounds")
  (latexEnv := "lemma")
  (statement := /-- If the bounds $a, b$ are real, then
    $\bigl(\operatorname{sat}_{[a,b]}(x)\bigr)_i = \min\{b_i, \max\{a_i, x_i\}\}$
    (\cref{ctds:eq:saturation}), computed in $\mathbb{R}$. -/)
  (proof := /-- By \cref{ctds:eq:saturation:apply}; the inclusion of $\mathbb{R}$ into the
    extended reals is monotone, so it commutes with $\min$ and $\max$. -/)]
theorem saturation_coe_apply {ι : Type*} (a b x : ι → ℝ) (i : ι) :
    saturation (fun j => (a j : EReal)) (fun j => (b j : EReal)) x i =
      min (b i) (max (a i) (x i)) := by
  rw [saturation_apply, ← EReal.coe_strictMono.monotone.map_max,
    ← EReal.coe_strictMono.monotone.map_min, EReal.toReal_coe]

/- Proof sketch: Case split on the sign of $x_i$ and on $|x_i| \le \delta$. -/
/-- The symmetric saturation has components `sign (x i) * min |x i| δ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.4(iv). -/
@[blueprint "ctds:ex:elementary-maps:iv:symmetric"
  (title := "Components of the symmetric saturation")
  (latexEnv := "lemma")
  (statement := /-- For $\delta > 0$, the symmetric saturation
    $\operatorname{sat}_{\delta} = \operatorname{sat}_{[-\delta \mathbb{1}_n, \delta \mathbb{1}_n]}$
    (\cref{ctds:eq:saturation}) has components
    $\operatorname{sign}(x_i) \min\{|x_i|, \delta\}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E1.4~(iv). -/)
  (proof := /-- Case split on the sign of $x_i$ and on $|x_i| \le \delta$. -/)]
theorem saturation_symmetric {n : ℕ} {δ : ℝ}
    (hδ : 0 < δ)
    (x : Fin n → ℝ)
    (i : Fin n) :
    saturation (fun _ => ((-δ : ℝ) : EReal)) (fun _ => (δ : EReal)) x i =
      Real.sign (x i) * min |x i| δ := by
  rw [saturation_coe_apply (fun _ => -δ) (fun _ => δ)]
  rcases lt_trichotomy (x i) 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h, min_def, max_def, min_def]
    split_ifs <;> linarith
  · rw [h, Real.sign_zero, abs_zero, zero_mul, max_eq_right (by linarith), min_eq_right hδ.le]
  · rw [Real.sign_of_pos h, abs_of_pos h, min_def, max_def, min_def]
    split_ifs <;> linarith

/-- The saturation to `[0, +∞]` is the positive part (rectified linear unit).

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.4(iv). -/
@[blueprint "ctds:ex:elementary-maps:iv:relu"
  (title := "The saturation to the nonnegative half-line")
  (latexEnv := "lemma")
  (statement := /-- The saturation $\operatorname{sat}_{[0, +\infty \mathbb{1}_n]}$
    (\cref{ctds:eq:saturation}) is the positive part (rectified linear unit): its components are
    $\max\{0, x_i\}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E1.4~(iv). -/)
  (proof := /-- $\min\{+\infty, \max\{0, x_i\}\} = \max\{0, x_i\}$. -/)]
theorem saturation_zero_top {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    saturation 0 (fun _ => ⊤) x i = max 0 (x i) := by
  rw [saturation_apply, Pi.zero_apply, ← EReal.coe_zero, ← EReal.coe_strictMono.monotone.map_max,
    min_top_left, EReal.toReal_coe]

/-- The **symmetric saturation** `sat_δ` of a real number `r`: the saturation of `r` to
`[-δ, δ]`, seen as a vector with one component.  For `δ > 0` it is `sign r * min |r| δ`
(`saturation_symmetric`).

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.4 (iv). -/
@[blueprint "ctds:ex:linear-exponential-decay:symmetric-saturation"
  (title := "Symmetric saturation of a real number")
  (statement := /-- For $\delta > 0$, the \emph{symmetric saturation}
    $\operatorname{sat}_{\delta} : \mathbb{R} \to \mathbb{R}$ is the saturation
    $\operatorname{sat}_{[-\delta, \delta]}$ (\cref{ctds:eq:saturation}) in dimension one,
    \[ \operatorname{sat}_{\delta}(r) = \operatorname{sign}(r) \min\{|r|, \delta\}
      \]
    (\cref{ctds:ex:elementary-maps:iv:symmetric}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E1.4~(iv). -/)]
noncomputable def symmetricSaturation (δ r : ℝ) : ℝ :=
  saturation (fun _ : Fin 1 => ((-δ : ℝ) : EReal)) (fun _ => (δ : EReal)) (fun _ => r) 0

/-- The symmetric saturation is the clipping `min δ (max (-δ) r)`. -/
@[blueprint "lem:symmetricSaturation-eq-min-max"
  (title := "The symmetric saturation as a clipping")
  (latexEnv := "lemma")
  (statement := /-- For all $\delta$ and $r$,
    $\operatorname{sat}_{\delta}(r) = \min\{\delta, \max\{-\delta, r\}\}$
    (\cref{ctds:ex:linear-exponential-decay:symmetric-saturation}). -/)
  (proof := /-- The saturation with the real bounds $-\delta$ and $\delta$
    (\cref{lem:saturation-coe-apply}). -/)]
theorem symmetricSaturation_eq_min_max (δ r : ℝ) :
    symmetricSaturation δ r = min δ (max (-δ) r) :=
  saturation_coe_apply (fun _ => -δ) (fun _ => δ) (fun _ => r) 0

/-- The symmetric saturation is `1`-Lipschitz: it is `min δ (max (-δ) r)`. -/
@[blueprint "lem:lipschitzWith-symmetricSaturation"
  (title := "The symmetric saturation is nonexpansive")
  (latexEnv := "lemma")
  (statement := /-- For every $\delta$, the symmetric saturation $\operatorname{sat}_{\delta}$
    (\cref{ctds:ex:linear-exponential-decay:symmetric-saturation}) is $1$-Lipschitz. -/)
  (proof := /-- By \cref{lem:symmetricSaturation-eq-min-max},
    $\operatorname{sat}_{\delta}(r) = \min\{\delta, \max\{-\delta, r\}\}$, a composition of
    $1$-Lipschitz maps. -/)]
theorem lipschitzWith_symmetricSaturation (δ : ℝ) :
    LipschitzWith 1 (symmetricSaturation δ) := by
  rw [funext (symmetricSaturation_eq_min_max δ)]
  exact (LipschitzWith.id.const_max (-δ)).const_min δ

/-- The saturated field `r ↦ a sat_δ(r)` is `|a|`-Lipschitz. -/
@[blueprint "lem:lipschitzWith-mul-symmetricSaturation"
  (title := "The saturated field is Lipschitz")
  (latexEnv := "lemma")
  (statement := /-- For all $a$ and $\delta$, the map
    $r \mapsto a \operatorname{sat}_{\delta}(r)$
    (\cref{ctds:ex:linear-exponential-decay:symmetric-saturation}) is $|a|$-Lipschitz. -/)
  (proof := /-- $\operatorname{sat}_{\delta}$ is $1$-Lipschitz
    (\cref{lem:lipschitzWith-symmetricSaturation}) and multiplication by $a$ is
    $|a|$-Lipschitz. -/)]
theorem lipschitzWith_mul_symmetricSaturation (a δ : ℝ) :
    LipschitzWith ‖a‖₊ fun r => a * symmetricSaturation δ r :=
  mul_one ‖a‖₊ ▸ (lipschitzWith_smul a).comp (lipschitzWith_symmetricSaturation δ)

/-- Beyond `|δ|` the symmetric saturation is the constant `δ`. -/
@[blueprint "lem:symmetricSaturation-of-abs-le"
  (title := "The symmetric saturation beyond the threshold")
  (latexEnv := "lemma")
  (statement := /-- If $|\delta| \le r$, then $\operatorname{sat}_{\delta}(r) = \delta$
    (\cref{ctds:ex:linear-exponential-decay:symmetric-saturation}). -/)
  (proof := /-- By \cref{lem:symmetricSaturation-eq-min-max}, since
    $\pm\delta \le |\delta| \le r$. -/)]
theorem symmetricSaturation_of_abs_le {δ r : ℝ}
    (hr : |δ| ≤ r) :
    symmetricSaturation δ r = δ := by
  rw [symmetricSaturation_eq_min_max, max_eq_right ((neg_le_abs δ).trans hr),
    min_eq_left ((le_abs_self δ).trans hr)]

/-- On nonnegative numbers the symmetric saturation is `min r δ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.3 (i). -/
@[blueprint "ctds:ex:linear-exponential-decay:i:saturation-nonneg"
  (title := "Symmetric saturation of a nonnegative number")
  (latexEnv := "lemma")
  (statement := /-- For $r \ge 0$,
    $\operatorname{sat}_{\delta}(r) = \min\{r, \delta\}$
    (\cref{ctds:ex:linear-exponential-decay:symmetric-saturation}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.3~(i). -/)
  (proof := /-- By \cref{lem:symmetricSaturation-eq-min-max} the value is
    $\min\{\delta, \max\{-\delta, r\}\}$.  If $\delta \ge 0$, then $\max\{-\delta, r\} = r$.  If
    $\delta < 0$, then $\max\{-\delta, r\} \ge -\delta > \delta$, so both sides equal
    $\delta$. -/)]
theorem symmetricSaturation_of_nonneg {δ r : ℝ}
    (hr : 0 ≤ r) :
    symmetricSaturation δ r = min r δ := by
  rw [symmetricSaturation_eq_min_max, min_def, max_def, min_def]
  split_ifs <;> linarith

/-- **The integral of a truncated constant is a saturation**: for `δ, r ≥ 0`,
`∫₀ʳ c 1_{s ≤ δ} ds = c sat_δ(r)`. -/
@[blueprint "lem:integral-indicator-Iic-eq-mul-symmetricSaturation"
  (title := "The integral of a truncated constant is a saturation")
  (latexEnv := "lemma")
  (statement := /-- For $\delta \ge 0$, $r \ge 0$ and every real $c$,
    \[ \int_0^r c\, \mathbb{1}_{\{s \le \delta\}}\, ds = c \operatorname{sat}_{\delta}(r) \]
    (\cref{ctds:ex:linear-exponential-decay:symmetric-saturation}). -/)
  (proof := /-- For $r \ge 0$, $\operatorname{sat}_{\delta}(r) = \min\{r, \delta\}$
    (\cref{ctds:ex:linear-exponential-decay:i:saturation-nonneg}).  If $r \le \delta$, the
    integrand is $c$ on $[0, r]$.  Otherwise split the integral at $\delta$: the integrand is $c$
    on $[0, \delta]$ and $0$ on $(\delta, r]$. -/)]
theorem integral_indicator_Iic_eq_mul_symmetricSaturation {c δ r : ℝ}
    (hδ : 0 ≤ δ)
    (hr : 0 ≤ r) :
    ∫ s in (0 : ℝ)..r, (Set.Iic δ).indicator (fun _ => c) s = c * symmetricSaturation δ r := by
  rw [symmetricSaturation_of_nonneg hr]
  rcases le_total r δ with hrδ | hδr
  · -- `r ≤ δ`: the integrand is `c` on `[0, r]`
    rw [min_eq_left hrδ, intervalIntegral.integral_congr (g := fun _ => c) fun s hs => by
      rw [Set.uIcc_of_le hr] at hs
      exact Set.indicator_of_mem (Set.mem_Iic.2 (hs.2.trans hrδ)) _]
    simp [mul_comm]
  · -- `δ ≤ r`: the integrand is `c` on `[0, δ]` and `0` on `(δ, r]`
    have hII (a b : ℝ) : IntervalIntegrable ((Set.Iic δ).indicator fun _ => c)
        MeasureTheory.volume a b :=
      (((MeasureTheory.locallyIntegrable_const c).indicator
        measurableSet_Iic).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
    rw [min_eq_right hδr, ← intervalIntegral.integral_add_adjacent_intervals (hII 0 δ) (hII δ r),
      intervalIntegral.integral_congr (a := 0) (b := δ) (g := fun _ => c) fun s hs => by
        rw [Set.uIcc_of_le hδ] at hs
        exact Set.indicator_of_mem (Set.mem_Iic.2 hs.2) _,
      intervalIntegral.integral_congr_ae (a := δ) (b := r) (g := fun _ => (0 : ℝ))
        (.of_forall fun s hs => by
          rw [Set.uIoc_of_le hδr] at hs
          exact Set.indicator_of_notMem (Set.notMem_Iic.2 hs.1) _)]
    simp [mul_comm]

/-- **A saturated step shrinks the magnitude**: for `δ ≥ 0` and `a ≤ 1`,
`|r - a sat_δ(r)| = |r| - a min {|r|, δ}`. -/
@[blueprint "lem:abs-sub-mul-symmetricSaturation"
  (title := "A saturated step shrinks the magnitude")
  (latexEnv := "lemma")
  (statement := /-- For $\delta \ge 0$, $a \le 1$ and every real $r$,
    \[ \bigl|r - a \operatorname{sat}_{\delta}(r)\bigr| = |r| - a \min\{|r|, \delta\} \]
    (\cref{ctds:ex:linear-exponential-decay:symmetric-saturation}). -/)
  (proof := /-- $\operatorname{sat}_{\delta}(r)$ has the sign of $r$ and magnitude
    $\min\{|r|, \delta\} \le |r|$ (\cref{lem:symmetricSaturation-eq-min-max}), so
    $r - a \operatorname{sat}_{\delta}(r)$ has the sign of $r$ and magnitude
    $|r| - a \min\{|r|, \delta\} \ge (1 - a) \min\{|r|, \delta\} \ge 0$.  Case split on the sign
    of $r$ and on $|r| \le \delta$. -/)]
theorem abs_sub_mul_symmetricSaturation {a δ : ℝ}
    (ha : a ≤ 1)
    (hδ : 0 ≤ δ)
    (r : ℝ) :
    |r - a * symmetricSaturation δ r| = |r| - a * min |r| δ := by
  rw [symmetricSaturation_eq_min_max]
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr]
    simp only [min_def, max_def]
    split_ifs <;> rw [abs_of_nonneg (by nlinarith)] <;> nlinarith
  · rw [abs_of_nonpos hr]
    simp only [min_def, max_def]
    split_ifs <;> rw [abs_of_nonpos (by nlinarith)] <;> nlinarith

/-! ## Soft thresholding and the Huber function -/

/-- The **soft-thresholding map** `soft_θ(s) = sign(s) max {|s| - θ, 0}`, on a real number; on
vectors it acts componentwise.  For `θ ≥ 0` it is the proximal operator of `θ |·|`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (8.36). -/
@[blueprint "ctds:eq:soft-thresholding"
  (title := "Soft thresholding")
  (statement := /-- For $\theta > 0$, the \emph{soft-thresholding map}
    $\operatorname{soft}_{\theta} : \mathbb{R}^{d} \to \mathbb{R}^{d}$ is defined componentwise
    by
    \[ \bigl[\operatorname{soft}_{\theta}(v)\bigr]_i
      = \operatorname{sign}(v_i) \max\{|v_i| - \theta, 0\}. \]
    It is defined here on a real number, for every real $\theta$; on vectors it is applied to
    each component.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(8.36). -/)]
noncomputable def softThreshold (θ s : ℝ) : ℝ :=
  Real.sign s * max (|s| - θ) 0

/-- The **scaled Huber function** `h_{γ,λ}`: `s² / (2γ)` for `|s| ≤ γλ` and `λ|s| - γλ² / 2`
beyond.  It is the Moreau envelope of `λ |·|` for `γ > 0`, `λ ≥ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (8.35). -/
@[blueprint "ctds:eq:scaled-Huber"
  (title := "Scaled Huber function")
  (statement := /-- For $\gamma, \lambda > 0$, the \emph{scaled Huber function}
    $h_{\gamma,\lambda} : \mathbb{R} \to \mathbb{R}_{\ge 0}$ is
    \[ h_{\gamma,\lambda}(s) =
      \begin{cases}
        \dfrac{s^2}{2\gamma}, & |s| \le \gamma\lambda, \\[1ex]
        \lambda|s| - \dfrac{\gamma\lambda^2}{2}, & |s| > \gamma\lambda.
      \end{cases} \]
    It is defined here for all real $\gamma, \lambda$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(8.35). -/)]
noncomputable def huber (γ lam s : ℝ) : ℝ :=
  if |s| ≤ γ * lam then s ^ 2 / (2 * γ) else lam * |s| - γ * lam ^ 2 / 2

/-- Soft thresholding is the identity minus a saturation: for `θ > 0`,
`soft_θ(s) = s - θ sat_1(s / θ)`. -/
@[blueprint "lem:softThreshold-eq-sub-mul-symmetricSaturation"
  (title := "Soft thresholding is the identity minus a saturation")
  (latexEnv := "lemma")
  (statement := /-- For $\theta > 0$ and every real $s$,
    $\operatorname{soft}_{\theta}(s) = s - \theta \operatorname{sat}_{1}(s / \theta)$
    (\cref{ctds:eq:soft-thresholding},
    \cref{ctds:ex:linear-exponential-decay:symmetric-saturation}). -/)
  (proof := /-- By \cref{lem:symmetricSaturation-eq-min-max},
    $\theta \operatorname{sat}_{1}(s / \theta) = \min\{\theta, \max\{-\theta, s\}\}$.  Case split
    on $s < -\theta$, $|s| \le \theta$ and $s > \theta$: the two sides are $s + \theta$, $0$ and
    $s - \theta$. -/)]
theorem softThreshold_eq_sub_mul_symmetricSaturation {θ : ℝ}
    (hθ : 0 < θ)
    (s : ℝ) :
    softThreshold θ s = s - θ * symmetricSaturation 1 (s / θ) := by
  rw [symmetricSaturation_eq_min_max, softThreshold]
  -- `θ sat_1(s / θ) = min θ (max (-θ) s)`
  rw [show θ * min 1 (max (-1) (s / θ)) = min θ (max (-θ) s) by
    rw [mul_min_of_nonneg _ _ hθ.le, mul_max_of_nonneg _ _ hθ.le, mul_one, mul_neg_one,
      mul_div_cancel₀ _ hθ.ne']]
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [Real.sign_of_neg hs, abs_of_neg hs]
    simp only [min_def, max_def]
    split_ifs <;> linarith
  · rw [Real.sign_zero, zero_mul]
    simp only [min_def, max_def]
    split_ifs <;> linarith
  · rw [Real.sign_of_pos hs, abs_of_pos hs]
    simp only [min_def, max_def]
    split_ifs <;> linarith

/-- The derivative of the scaled Huber function is a saturation: for `γ > 0` and `λ ≥ 0`,
`h_{γ,λ}'(s) = sat_λ(s / γ)`. -/
@[blueprint "lem:hasDerivAt-huber"
  (title := "The derivative of the Huber function")
  (latexEnv := "lemma")
  (statement := /-- For $\gamma > 0$, $\lambda \ge 0$ and every real $s$, the scaled Huber
    function $h_{\gamma,\lambda}$ (\cref{ctds:eq:scaled-Huber}) is differentiable at $s$ with
    \[ h_{\gamma,\lambda}'(s) = \operatorname{sat}_{\lambda}(s / \gamma) \]
    (\cref{ctds:ex:linear-exponential-decay:symmetric-saturation}). -/)
  (proof := /-- On the open set $|s| < \gamma\lambda$ the function is $s^2 / (2\gamma)$, with
    derivative $s / \gamma \in (-\lambda, \lambda)$; on $|s| > \gamma\lambda$ it is
    $\lambda |s| - \gamma\lambda^2 / 2$, with derivative $\lambda \operatorname{sign}(s)$.  Both
    agree with $\operatorname{sat}_{\lambda}(s/\gamma)$
    (\cref{lem:symmetricSaturation-eq-min-max}).  At $s = \pm\gamma\lambda$ the two pieces have
    the same value $\gamma\lambda^2 / 2$ and the same one-sided derivatives $\pm\lambda$, so the
    function is differentiable there too.  For $\lambda = 0$ the function is $0$ off the origin
    and $0$ at it, with derivative $0 = \operatorname{sat}_{0}(s / \gamma)$. -/)]
theorem hasDerivAt_huber {γ lam : ℝ}
    (hγ : 0 < γ)
    (hlam : 0 ≤ lam)
    (s : ℝ) :
    HasDerivAt (huber γ lam) (symmetricSaturation lam (s / γ)) s := by
  rw [symmetricSaturation_eq_min_max]
  rcases hlam.eq_or_lt with rfl | hlam
  · -- `λ = 0`: the function vanishes identically
    have h0 : huber γ 0 = fun _ => 0 := funext fun y => by
      unfold huber
      split_ifs with hy
      · obtain rfl : y = 0 := by simpa using hy
        simp
      · simp
    rw [h0, neg_zero, min_eq_left (le_max_left _ _)]
    exact hasDerivAt_const s 0
  set c := γ * lam with hc
  have hc0 : 0 < c := mul_pos hγ hlam
  -- the quadratic piece on `|y| ≤ c` and the affine pieces on `y ≥ c` and `y ≤ -c`
  have hin : ∀ y, |y| ≤ c → huber γ lam y = y ^ 2 / (2 * γ) := fun y hy => by
    simp [huber, show |y| ≤ γ * lam from hy]
  have hout : ∀ y, c ≤ |y| → huber γ lam y = lam * |y| - γ * lam ^ 2 / 2 := fun y hy => by
    unfold huber
    split_ifs with h
    · rw [← sq_abs, le_antisymm h hy]
      field_simp
      ring
    · rfl
  have hpos : ∀ y, c ≤ y → huber γ lam y = lam * y - γ * lam ^ 2 / 2 := fun y hy => by
    rw [hout y (by rwa [abs_of_pos (by linarith)]), abs_of_pos (by linarith)]
  have hneg : ∀ y, y ≤ -c → huber γ lam y = lam * -y - γ * lam ^ 2 / 2 := fun y hy => by
    rw [hout y (by rw [abs_of_neg (by linarith)]; linarith), abs_of_neg (by linarith)]
  have hq : ∀ y, HasDerivAt (fun y : ℝ => y ^ 2 / (2 * γ)) (y / γ) y := fun y => by
    convert (hasDerivAt_pow 2 y).div_const (2 * γ) using 1
    norm_num
    field_simp
  have hp : HasDerivAt (fun y : ℝ => lam * y - γ * lam ^ 2 / 2) lam s := by
    simpa using ((hasDerivAt_id s).const_mul lam).sub_const (γ * lam ^ 2 / 2)
  have hn : HasDerivAt (fun y : ℝ => lam * -y - γ * lam ^ 2 / 2) (-lam) s := by
    simpa using ((hasDerivAt_neg s).const_mul lam).sub_const (γ * lam ^ 2 / 2)
  -- `s / γ` against `±λ`
  have hsl : ∀ t, s / γ < t ↔ s < γ * t := fun t => by rw [div_lt_iff₀ hγ, mul_comm]
  have hls : ∀ t, t < s / γ ↔ γ * t < s := fun t => by rw [lt_div_iff₀ hγ, mul_comm]
  rcases lt_trichotomy s c with hs | rfl | hs
  · rcases lt_trichotomy s (-c) with hs' | rfl | hs'
    · -- `s < -c`: the affine piece `-λ y - γλ² / 2`
      rw [max_eq_left ((hsl _).2 (by linarith)).le, min_eq_right (by linarith)]
      refine hn.congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds hs'] with y hy using hneg y hy.le
    · -- `s = -c`: the quadratic piece on the right, the affine one on the left
      have hsγ : -c / γ = -lam := by rw [hc]; field_simp
      rw [hsγ, max_self, min_eq_right (by linarith)]
      have hl : HasDerivWithinAt (huber γ lam) (-lam) (Set.Iic (-c)) (-c) :=
        hn.hasDerivWithinAt.congr_of_eventuallyEq
          (eventually_nhdsWithin_of_forall fun y hy => hneg y hy) (hneg _ le_rfl)
      have hr : HasDerivWithinAt (huber γ lam) (-lam) (Set.Ici (-c)) (-c) := by
        have h := ((hq (-c)).hasDerivWithinAt (s := Set.Ici (-c)))
        rw [hsγ] at h
        refine h.congr_of_eventuallyEq ?_ (hin _ (by rw [abs_neg, abs_of_pos hc0]))
        filter_upwards [Ico_mem_nhdsGE (show -c < c by linarith)] with y hy
        exact hin y (abs_le.2 ⟨hy.1, hy.2.le⟩)
      have h := hl.union hr
      rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at h
    · -- `|s| < c`: the quadratic piece
      rw [max_eq_right ((hls _).2 (by linarith)).le, min_eq_right ((hsl _).2 (by linarith)).le]
      refine (hq s).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs' hs] with y hy using hin y (abs_le.2 ⟨hy.1.le, hy.2.le⟩)
  · -- `s = c`: the quadratic piece on the left, the affine one on the right
    have hsγ : c / γ = lam := by rw [hc]; field_simp
    rw [hsγ, max_eq_right (by linarith), min_self]
    have hl : HasDerivWithinAt (huber γ lam) lam (Set.Iic c) c := by
      have h := ((hq c).hasDerivWithinAt (s := Set.Iic c))
      rw [hsγ] at h
      refine h.congr_of_eventuallyEq ?_ (hin _ (by rw [abs_of_pos hc0]))
      filter_upwards [Ioc_mem_nhdsLE (show -c < c by linarith)] with y hy
      exact hin y (abs_le.2 ⟨hy.1.le, hy.2⟩)
    have hr : HasDerivWithinAt (huber γ lam) lam (Set.Ici c) c :=
      hp.hasDerivWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun y hy => hpos y hy) (hpos _ le_rfl)
    have h := hl.union hr
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at h
  · -- `s > c`: the affine piece `λ y - γλ² / 2`
    rw [max_eq_right (by linarith [(hls lam).2 hs]), min_eq_left ((hls _).2 hs).le]
    refine hp.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hs] with y hy using hpos y hy.le
