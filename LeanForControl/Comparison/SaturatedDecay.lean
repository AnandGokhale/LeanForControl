/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import LeanForControl.Systems.Continuous
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.EReal.Basic
public import Mathlib.Basic.Real.Sign
public import Architect
import LeanForControl.ODEs.ComparisonLemma

/-!
# Saturated decay: the saturation and the linear–exponential and linear–geometric profiles

The saturation `sat_{[a,b]}` clips each component of a vector to an interval `[a i, b i]`.  Its
symmetric scalar case `sat_δ(r) = sign(r) min {|r|, δ}` drives the comparison equations
`ṙ = -c sat_{h₁}(r)` in continuous time and `r(k+1) = r(k) - (1 - q) sat_{h₁}(r(k))` in discrete
time, whose solutions are a linear transient followed by an exponential or geometric tail.

## Main definitions

* `saturation a b x` — the componentwise saturation `min (b i) (max (a i) (x i))`, with bounds in
  `EReal`.
* `symmetricSaturation δ r` — the symmetric saturation `sat_δ` of a real number.
* `linearExponentialDecay t h₀ h₁ c` — `h₀ - c h₁ t` up to `t⋆ = max (0, (h₀/h₁ - 1)/c)`, then
  `min {h₀, h₁} e^{-c(t - t⋆)}`.
* `exponentialEnvelopeFactor u` — `1` for `u ≤ 1`, `e^{u-1}/u` for `u > 1`.
* `linearGeometricDecay k h₀ h₁ q` — `h₀ - kζ` up to the entry index `N`, then `q^{k-N}(h₀ - Nζ)`
  (or `0` when `q = 0`), with `ζ = (1 - q) h₁`.
* `softLinearExponentialDecay t r₀ h₁ c` — `h₁ log(1 + (e^{r₀/h₁} - 1) e^{-ct})`.

## Main results

* `isTrajectoryOn_linearExponentialDecay`,
  `ContinuousSystem.IsTrajectoryOn.eqOn_linearExponentialDecay` — `linearExponentialDecay` is the
  unique solution of `ṙ = -c sat_{h₁}(r)`, `r(0) = h₀`.
* `le_linearExponentialDecay_of_diniDerivRight_le` — the scalar comparison: `D⁺z ≤ -c sat_{h₁}(z)`
  and `z(0) ≤ h₀` give `z ≤ linearExponentialDecay`.
* `mul_exp_le_linearExponentialDecay`, `linearExponentialDecay_le_exponentialEnvelopeFactor_mul` —
  the exponential envelope `h₀ e^{-ct} ≤ led ≤ γ h₀ e^{-ct}`.
* `linearGeometricDecay_eq_iterate`, `le_linearGeometricDecay_of_sub_le` — the discrete
  counterparts.
* `isTrajectoryOn_softLinearExponentialDecay` — `softLinearExponentialDecay` solves
  `ṙ = -c h₁ (1 - e^{-r/h₁})`, `r(0) = r₀`.
-/

@[expose] public section

open Set Filter Topology

/-! ## The saturation -/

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
  rw [saturation_apply, ← EReal.coe_strictMono.monotone.map_max,
    ← EReal.coe_strictMono.monotone.map_min, EReal.toReal_coe]
  rcases lt_trichotomy (x i) 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h, min_def, max_def, min_def]
    split_ifs <;> linarith
  · rw [h, Real.sign_zero, abs_zero, zero_mul, max_eq_right (by linarith), min_eq_right hδ.le]
  · rw [Real.sign_of_pos h, abs_of_pos h, min_def, max_def, min_def]
    split_ifs <;> linarith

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

/-- The symmetric saturation is `1`-Lipschitz: it is `min δ (max (-δ) r)`. -/
@[blueprint "lem:lipschitzWith-symmetricSaturation"
  (title := "The symmetric saturation is nonexpansive")
  (latexEnv := "lemma")
  (statement := /-- For every $\delta$, the symmetric saturation $\operatorname{sat}_{\delta}$
    (\cref{ctds:ex:linear-exponential-decay:symmetric-saturation}) is $1$-Lipschitz. -/)
  (proof := /-- By \cref{ctds:eq:saturation:apply},
    $\operatorname{sat}_{\delta}(r) = \min\{\delta, \max\{-\delta, r\}\}$, a composition of
    $1$-Lipschitz maps. -/)]
theorem lipschitzWith_symmetricSaturation (δ : ℝ) :
    LipschitzWith 1 (symmetricSaturation δ) := by
  have h : symmetricSaturation δ = fun r => min δ (max (-δ) r) := by
    funext r
    change (min (δ : EReal) (max ((-δ : ℝ) : EReal) (r : EReal))).toReal = _
    rw [← EReal.coe_strictMono.monotone.map_max, ← EReal.coe_strictMono.monotone.map_min,
      EReal.toReal_coe]
  rw [h]
  exact (LipschitzWith.id.const_max (-δ)).const_min δ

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
  (proof := /-- By \cref{ctds:eq:saturation:apply} the value is
    $\min\{\delta, \max\{-\delta, r\}\}$.  If $\delta \ge 0$, then $\max\{-\delta, r\} = r$.  If
    $\delta < 0$, then $\max\{-\delta, r\} \ge -\delta > \delta$, so both sides equal
    $\delta$. -/)]
theorem symmetricSaturation_of_nonneg {δ r : ℝ}
    (hr : 0 ≤ r) :
    symmetricSaturation δ r = min r δ := by
  change (min (δ : EReal) (max ((-δ : ℝ) : EReal) (r : EReal))).toReal = _
  rw [← EReal.coe_strictMono.monotone.map_max, ← EReal.coe_strictMono.monotone.map_min,
    EReal.toReal_coe, min_def, max_def, min_def]
  split_ifs <;> linarith

/-! ## The linear–exponential decay function -/

/-- The **linear–exponential decay function** `led(t; h₀, h₁, c)`: the linear transient
`h₀ - c h₁ t` for `t ≤ t⋆`, then the exponential tail `min {h₀, h₁} e^{-c(t - t⋆)}`, where
`t⋆ = max (0, (h₀/h₁ - 1)/c)`.  Meaningful for `h₀ ≥ 0`, `h₁ > 0`, `c > 0`, `t ≥ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Definition 6.6. -/
@[blueprint "ctds:def:linear-exponential-decay"
  (title := "Linear--exponential decay function")
  (statement := /-- Given $h_0 \ge 0$, $h_1 > 0$ and $c > 0$, the \emph{linear--exponential decay
    function} is
    \[ \operatorname{led}(t; h_0, h_1, c) =
      \begin{cases} h_0 - c h_1 t, & 0 \le t \le t^{\star} \quad\text{(linear transient)}, \\
        \min\{h_0, h_1\}\, e^{-c(t - t^{\star})}, & t > t^{\star} \quad\text{(exponential tail)},
      \end{cases} \]
    where $t^{\star} = \max\bigl(0, (h_0/h_1 - 1)/c\bigr)$.  The arguments are real numbers; the
    value outside $t \ge 0$ and the stated ranges of the data is given by the same formula.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Definition~6.6. -/)]
noncomputable def linearExponentialDecay (t h₀ h₁ c : ℝ) : ℝ :=
  let tstar := max 0 ((h₀ / h₁ - 1) / c)
  if t ≤ tstar then h₀ - c * h₁ * t else min h₀ h₁ * Real.exp (-c * (t - tstar))

/-- Without saturation the linear–exponential decay function is the exponential `h₀ e^{-ct}`:
if `h₀ ≤ h₁`, then `t⋆ = 0` and `led(t; h₀, h₁, c) = h₀ e^{-ct}` for `t ≥ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Definition 6.6. -/
@[blueprint "ctds:def:linear-exponential-decay:of-le"
  (title := "Linear--exponential decay below the threshold")
  (latexEnv := "lemma")
  (statement := /-- Let $h_1 > 0$ and $c > 0$.  If $h_0 \le h_1$, then
    $\operatorname{led}(t; h_0, h_1, c) = h_0 e^{-ct}$ for $t \ge 0$
    (\cref{ctds:def:linear-exponential-decay}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Definition~6.6. -/)
  (proof := /-- Since $h_0/h_1 \le 1$ and $c > 0$, $t^{\star} = 0$.  At $t = 0$ the linear
    transient gives $h_0$; for $t > 0$ the exponential tail gives $\min\{h_0, h_1\} e^{-ct} =
    h_0 e^{-ct}$. -/)]
theorem linearExponentialDecay_of_le {t h₀ h₁ c : ℝ}
    (hh₁ : 0 < h₁)
    (hc : 0 < c)
    (hh : h₀ ≤ h₁)
    (ht : 0 ≤ t) :
    linearExponentialDecay t h₀ h₁ c = h₀ * Real.exp (-c * t) := by
  have hT : max 0 ((h₀ / h₁ - 1) / c) = 0 :=
    max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ((div_le_one hh₁).2 hh)) hc.le)
  dsimp only [linearExponentialDecay]
  rw [hT]
  rcases ht.eq_or_lt with rfl | ht
  · simp
  · rw [ite_eq_right (not_le.2 ht), min_eq_left hh, sub_zero]

/-- The linear–exponential decay function starts at `h₀`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.3 (i). -/
@[blueprint "ctds:ex:linear-exponential-decay:i:initial-value"
  (title := "Initial value of the linear--exponential decay function")
  (latexEnv := "lemma")
  (statement := /-- $\operatorname{led}(0; h_0, h_1, c) = h_0$
    (\cref{ctds:def:linear-exponential-decay}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.3~(i). -/)
  (proof := /-- $0 \le t^{\star}$, so the linear transient applies:
    $h_0 - c h_1 \cdot 0 = h_0$. -/)]
theorem linearExponentialDecay_zero (h₀ h₁ c : ℝ) :
    linearExponentialDecay 0 h₀ h₁ c = h₀ := by
  dsimp only [linearExponentialDecay]
  rw [ite_eq_left (le_max_left _ _), mul_zero, sub_zero]

/-- The linear–exponential decay function solves `ṙ = -c sat_{h₁}(r)` on `[0, ∞)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.3 (i). -/
@[blueprint "ctds:ex:linear-exponential-decay:i:solution"
  (title := "The linear--exponential decay function solves the saturated equation")
  (statement := /-- Let $h_0 \ge 0$, $h_1 > 0$ and $c > 0$.  The function
    $t \mapsto \operatorname{led}(t; h_0, h_1, c)$ (\cref{ctds:def:linear-exponential-decay}) is
    a trajectory on $[0, \infty)$ (\cref{def:continuousSystem-isTrajectoryOn}) of
    \[ \dot r = -c \operatorname{sat}_{h_1}(r) \]
    (\cref{ctds:ex:linear-exponential-decay:symmetric-saturation}); its initial value is $h_0$
    (\cref{ctds:ex:linear-exponential-decay:i:initial-value}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.3~(i). -/)
  (proof := /-- Both phases are classical solutions, so it suffices to check the derivative and
    continuity (a continuous right-hand side along a continuous solution makes it a trajectory).
    On $\operatorname{led} \ge 0$, $\operatorname{sat}_{h_1}(r) = \min\{r, h_1\}$
    (\cref{ctds:ex:linear-exponential-decay:i:saturation-nonneg}).  If $h_0 > h_1$: on
    $[0, t^{\star}]$, $r(t) = h_0 - c h_1 t \ge h_1$, so $\dot r = -c h_1 = -c \min\{r, h_1\}$; at
    $t^{\star}$, $r = h_1$; from $t^{\star}$ on, $r(t) = h_1 e^{-c(t - t^{\star})} \le h_1$, so
    $\dot r = -c r = -c \min\{r, h_1\}$.  The two expressions agree at $t^{\star}$, and so do
    their one-sided derivatives ($-c h_1$).  If $h_0 \le h_1$, $t^{\star} = 0$ and
    $r(t) = h_0 e^{-ct} \le h_1$ solves $\dot r = -c r$. -/)]
theorem isTrajectoryOn_linearExponentialDecay {h₀ h₁ c : ℝ}
    (hh₀ : 0 ≤ h₀)
    (hh₁ : 0 < h₁)
    (hc : 0 < c) :
    (ContinuousSystem.autonomous (fun _ r => -c * symmetricSaturation h₁ r)
      (fun _ _ => ())).IsTrajectoryOn (fun _ => ()) (fun t => linearExponentialDecay t h₀ h₁ c)
      (Ici 0) := by
  set T := max 0 ((h₀ / h₁ - 1) / c) with hT
  have hled : ∀ s, linearExponentialDecay s h₀ h₁ c =
      if s ≤ T then h₀ - c * h₁ * s else min h₀ h₁ * Real.exp (-c * (s - T)) := fun _ => rfl
  -- at the switching time the linear transient has reached `min {h₀, h₁}`
  have hval : h₀ - c * h₁ * T = min h₀ h₁ := by
    rcases le_total h₀ h₁ with h | h
    · rw [hT, max_eq_left (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 ((div_le_one hh₁).2 h)) hc.le), min_eq_left h]
      ring
    · rw [hT, max_eq_right (div_nonneg (sub_nonneg.2 ((one_le_div hh₁).2 h)) hc.le),
        min_eq_right h]
      field_simp
      ring
  have hcont : Continuous fun s => linearExponentialDecay s h₀ h₁ c := by
    simp only [hled]
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
      fun s hs => ?_
    rw [hs, sub_self, mul_zero, Real.exp_zero, mul_one, hval]
  -- the right derivative is `-c sat_{h₁}(r)`, phase by phase
  have hderiv : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => linearExponentialDecay s h₀ h₁ c)
      (-c * symmetricSaturation h₁ (linearExponentialDecay t h₀ h₁ c)) (Ici t) t := by
    intro t ht
    rcases lt_or_ge t T with htT | htT
    · -- linear transient: `h₀ > h₁` and `r(t) ≥ h₁`
      have hh : h₁ < h₀ := by
        by_contra h
        rw [hT, max_eq_left (div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.2 ((div_le_one hh₁).2 (not_lt.1 h))) hc.le)] at htT
        linarith
      have hr : h₁ ≤ linearExponentialDecay t h₀ h₁ c := by
        rw [hled, ite_eq_left htT.le]
        nlinarith [mul_le_mul_of_nonneg_left htT.le (mul_pos hc hh₁).le, min_eq_right hh.le]
      rw [symmetricSaturation_of_nonneg (hh₁.le.trans hr), min_eq_right hr]
      have heq : (fun s => linearExponentialDecay s h₀ h₁ c) =ᶠ[𝓝 t]
          fun s => h₀ - c * h₁ * s := by
        filter_upwards [Iio_mem_nhds htT] with s hs
        exact ite_eq_left hs.le
      exact ((((hasDerivAt_id' t).const_mul (c * h₁)).const_sub h₀).congr_deriv (by ring)
        |>.congr_of_eventuallyEq heq).hasDerivWithinAt
    · -- exponential tail: `r(t) ≤ h₁`
      have heq : ∀ s ∈ Ici t,
          linearExponentialDecay s h₀ h₁ c = min h₀ h₁ * Real.exp (-c * (s - T)) := by
        intro s hs
        rcases (htT.trans hs).eq_or_lt with rfl | h
        · rw [hled, ite_eq_left le_rfl, hval, sub_self, mul_zero, Real.exp_zero, mul_one]
        · exact ite_eq_right (not_le.2 h)
      have hmin : 0 ≤ min h₀ h₁ := le_min hh₀ hh₁.le
      have hr : linearExponentialDecay t h₀ h₁ c ≤ h₁ := by
        rw [heq t self_mem_Ici]
        calc min h₀ h₁ * Real.exp (-c * (t - T)) ≤ min h₀ h₁ * 1 :=
              mul_le_mul_of_nonneg_left
                (Real.exp_le_one_iff.2 (by nlinarith [sub_nonneg.2 htT])) hmin
          _ ≤ h₁ := by rw [mul_one]; exact min_le_right _ _
      rw [symmetricSaturation_of_nonneg
          (by rw [heq t self_mem_Ici]; exact mul_nonneg hmin (Real.exp_pos _).le),
        min_eq_left hr, heq t self_mem_Ici]
      have hd : HasDerivAt (fun s => min h₀ h₁ * Real.exp (-c * (s - T)))
          (-c * (min h₀ h₁ * Real.exp (-c * (t - T)))) t :=
        ((((hasDerivAt_id' t).sub_const T).const_mul (-c)).exp.const_mul (min h₀ h₁)).congr_deriv
          (by ring)
      exact hd.hasDerivWithinAt.congr heq (heq t self_mem_Ici)
  -- fundamental theorem of calculus with right derivatives, on each segment
  have hg : Continuous fun τ => -c * symmetricSaturation h₁ (linearExponentialDecay τ h₀ h₁ c) :=
    continuous_const.mul ((lipschitzWith_symmetricSaturation h₁).continuous.comp hcont)
  intro a b hab hJ
  exact ⟨hg.intervalIntegrable a b, (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    hcont.continuousOn (fun t ht => (hderiv t (hJ (Ioo_subset_Icc_self ht))).mono
      Ioi_subset_Ici_self) (hg.intervalIntegrable a b)).symm⟩

/-- The linear–exponential decay function is the only solution of `ṙ = -c sat_{h₁}(r)`,
`r(0) = h₀`, on `[0, ∞)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.3 (i). -/
@[blueprint "ctds:ex:linear-exponential-decay:i:unique"
  (title := "Uniqueness of the saturated solution")
  (statement := /-- Let $h_0 \ge 0$, $h_1 > 0$ and $c > 0$.  Every trajectory $r$ on $[0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}) of
    $\dot r = -c \operatorname{sat}_{h_1}(r)$
    (\cref{ctds:ex:linear-exponential-decay:symmetric-saturation}) with $r(0) = h_0$ equals
    $\operatorname{led}(\cdot; h_0, h_1, c)$ (\cref{ctds:def:linear-exponential-decay}) on
    $[0, \infty)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.3~(i). -/)
  (proof := /-- The right-hand side $r \mapsto -c \operatorname{sat}_{h_1}(r)$ is $c$-Lipschitz,
    since $\operatorname{sat}_{h_1}(r) = \min\{h_1, \max\{-h_1, r\}\}$
    (\cref{ctds:eq:saturation:apply}) is $1$-Lipschitz, so the system has unique solutions
    (\cref{thm:continuousSystem-hasUniqueSolutions-of-lipschitz}).  On each segment $[0, T]$,
    $r$ and $\operatorname{led}$ are trajectories
    (\cref{ctds:ex:linear-exponential-decay:i:solution}) with the same initial value
    (\cref{ctds:ex:linear-exponential-decay:i:initial-value}), hence agree. -/)]
theorem ContinuousSystem.IsTrajectoryOn.eqOn_linearExponentialDecay {h₀ h₁ c : ℝ} {r : ℝ → ℝ}
    (hh₀ : 0 ≤ h₀)
    (hh₁ : 0 < h₁)
    (hc : 0 < c)
    (hr : (ContinuousSystem.autonomous (fun _ ρ => -c * symmetricSaturation h₁ ρ)
      (fun _ _ => ())).IsTrajectoryOn (fun _ => ()) r (Ici 0))
    (hr₀ : r 0 = h₀) :
    EqOn r (fun t => linearExponentialDecay t h₀ h₁ c) (Ici 0) := by
  have hu : (ContinuousSystem.autonomous (fun _ ρ => -c * symmetricSaturation h₁ ρ)
      (fun _ _ => ())).HasUniqueSolutions (fun _ => ()) :=
    ContinuousSystem.hasUniqueSolutions_of_lipschitz fun _ =>
      (lipschitzWith_smul (-c)).comp (lipschitzWith_symmetricSaturation h₁)
  intro t ht
  exact hu 0 t r _ (hr.mono Icc_subset_Ici_self)
    ((isTrajectoryOn_linearExponentialDecay hh₀ hh₁ hc).mono Icc_subset_Ici_self)
    (mapsTo_univ _ _) (mapsTo_univ _ _) (hr₀.trans (linearExponentialDecay_zero h₀ h₁ c).symm)
    ⟨ht, le_rfl⟩

/-- **Linear–exponential scalar comparison**: a continuous `z` with `z(0) ≤ h₀` and
`D⁺z ≤ -c sat_{h₁}(z)` stays below the linear–exponential decay function.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.3 (i). -/
@[blueprint "ctds:ex:linear-exponential-decay:i:comparison"
  (title := "Linear--exponential scalar comparison")
  (statement := /-- Let $h_0 \ge 0$, $h_1 > 0$ and $c > 0$.  If $z$ is continuous on
    $[0, \infty)$, $z(0) \le h_0$ and
    \[ D^{+} z(t) \le -c \operatorname{sat}_{h_1}\bigl(z(t)\bigr), \qquad t \ge 0 \]
    (\cref{ctds:def:Dini-derivatives},
    \cref{ctds:ex:linear-exponential-decay:symmetric-saturation}), then
    $z(t) \le \operatorname{led}(t; h_0, h_1, c)$ for all $t \ge 0$
    (\cref{ctds:def:linear-exponential-decay}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.3~(i). -/)
  (proof := /-- Apply the nonlinear comparison lemma (\cref{ctds:ex:comparison-lemma:ii}) on
    $[0, T)$ for each $T > 0$, with the Lipschitz scalar field
    $f(r) = -c \operatorname{sat}_{h_1}(r)$ (\cref{ctds:eq:saturation:apply}: a composition of
    $1$-Lipschitz maps, times $c$) and the solution
    $r = \operatorname{led}(\cdot; h_0, h_1, c)$ of $\dot r = f(r)$, $r(0) = h_0$
    (\cref{ctds:ex:linear-exponential-decay:i:solution},
    \cref{ctds:ex:linear-exponential-decay:i:initial-value}), which is continuously
    differentiable because $f$ is continuous along it. -/)]
theorem le_linearExponentialDecay_of_diniDerivRight_le {h₀ h₁ c : ℝ} {z : ℝ → ℝ}
    (hh₀ : 0 ≤ h₀)
    (hh₁ : 0 < h₁)
    (hc : 0 < c)
    (hz : ContinuousOn z (Ici 0))
    (hz₀ : z 0 ≤ h₀)
    (hD : ∀ t ∈ Ici 0, D⁺ z t ≤ (-c * symmetricSaturation h₁ (z t) : ℝ)) :
    ∀ t ∈ Ici 0, z t ≤ linearExponentialDecay t h₀ h₁ c := by
  have hf : LipschitzWith (‖-c‖₊ * 1) fun r => -c * symmetricSaturation h₁ r :=
    (lipschitzWith_smul (-c)).comp (lipschitzWith_symmetricSaturation h₁)
  -- `led` is a classical solution of `ṙ = -c sat_{h₁}(r)` on `[0, ∞)`
  have hr : IsIntegralCurveOn (fun t => linearExponentialDecay t h₀ h₁ c)
      (fun _ r => -c * symmetricSaturation h₁ r) (Ici 0) :=
    (ContinuousSystem.isTrajectoryOn_iff_isIntegralCurveOn_of_continuous
      (by exact hf.continuous.comp continuous_snd) ordConnected_Ici).1
    (isTrajectoryOn_linearExponentialDecay hh₀ hh₁ hc)
  exact nonlinear_comparison_Ici (J := univ) (locallyLipschitzOn_univ.2 hf.locallyLipschitz) hz
    (mapsTo_univ _ _) hr (mapsTo_univ _ _) (hz₀.trans_eq (linearExponentialDecay_zero h₀ h₁ c).symm)
    hD

/-- The linear–exponential decay function decays no faster than the unsaturated exponential:
`h₀ e^{-ct} ≤ led(t; h₀, h₁, c)` for `t ≥ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.3 (iii). -/
@[blueprint "ctds:ex:linear-exponential-decay:iii:lower"
  (title := "Exponential lower envelope")
  (statement := /-- Let $h_0 \ge 0$, $h_1 > 0$ and $c > 0$.  For $t \ge 0$,
    \[ h_0 e^{-ct} \le \operatorname{led}(t; h_0, h_1, c) \]
    (\cref{ctds:def:linear-exponential-decay}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.3~(iii). -/)
  (proof := /-- $z(t) = h_0 e^{-ct}$ is continuous and nonnegative with $z(0) = h_0$, and
    $\operatorname{sat}_{h_1}(z) = \min\{z, h_1\} \le z$
    (\cref{ctds:ex:linear-exponential-decay:i:saturation-nonneg}), so
    $D^{+} z = -c z \le -c \operatorname{sat}_{h_1}(z)$.  The comparison
    (\cref{ctds:ex:linear-exponential-decay:i:comparison}) gives
    $z(t) \le \operatorname{led}(t; h_0, h_1, c)$. -/)]
theorem mul_exp_le_linearExponentialDecay {t h₀ h₁ c : ℝ}
    (hh₀ : 0 ≤ h₀)
    (hh₁ : 0 < h₁)
    (hc : 0 < c)
    (ht : 0 ≤ t) :
    h₀ * Real.exp (-c * t) ≤ linearExponentialDecay t h₀ h₁ c := by
  refine le_linearExponentialDecay_of_diniDerivRight_le hh₀ hh₁ hc
    (by fun_prop : Continuous fun t => h₀ * Real.exp (-c * t)).continuousOn (by simp)
    (fun s _ => ?_) t ht
  have hd : HasDerivAt (fun t => h₀ * Real.exp (-c * t)) (-c * (h₀ * Real.exp (-c * s))) s :=
    (((hasDerivAt_id' s).const_mul (-c)).exp.const_mul h₀).congr_deriv (by ring)
  rw [hd.diniDeriv_eq.1, symmetricSaturation_of_nonneg (mul_nonneg hh₀ (Real.exp_pos _).le)]
  exact EReal.coe_le_coe_iff.2 (mul_le_mul_of_nonpos_left (min_le_left _ _) (by linarith))

/-- The **exponential-envelope factor** `γ(u)`: `1` for `u ≤ 1` and `e^{u-1}/u` for `u > 1`, at
the ratio `u = h₀/h₁` of the initial value to the threshold.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.3 (iii). -/
@[blueprint "ctds:ex:linear-exponential-decay:iii:factor"
  (title := "Exponential-envelope factor")
  (statement := /-- The \emph{exponential-envelope factor} at the ratio $u$ is
    \[ \gamma(u) = \begin{cases} 1, & u \le 1, \\ e^{u - 1}/u, & u > 1. \end{cases} \]
    It is used at $u = h_0/h_1$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.3~(iii). -/)]
noncomputable def exponentialEnvelopeFactor (u : ℝ) : ℝ :=
  if u ≤ 1 then 1 else Real.exp (u - 1) / u

/-- The linear–exponential decay function lies below the exponential envelope
`γ(h₀/h₁) h₀ e^{-ct}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.3 (iii). -/
@[blueprint "ctds:ex:linear-exponential-decay:iii:upper"
  (title := "Exponential upper envelope")
  (statement := /-- Let $h_1 > 0$ and $c > 0$.  For $t \ge 0$,
    \[ \operatorname{led}(t; h_0, h_1, c) \le \gamma(h_0/h_1)\, h_0 e^{-ct} \]
    (\cref{ctds:def:linear-exponential-decay},
    \cref{ctds:ex:linear-exponential-decay:iii:factor}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.3~(iii). -/)
  (proof := /-- With $u = h_0/h_1$, $\gamma(u) h_0 = \min\{h_0, h_1\} e^{c t^{\star}}$ in both
    cases, so the right-hand side is the exponential tail extended to all $t \ge 0$, with
    equality for $t \ge t^{\star}$.  For $0 \le t < t^{\star}$ (so $h_0 > h_1$), put
    $s = c(t^{\star} - t) > 0$ and use $h_0 - c h_1 t^{\star} = h_1$:
    $h_0 - c h_1 t = h_1 (1 + s) \le h_1 e^{s} = \gamma(u) h_0 e^{-ct}$. -/)]
theorem linearExponentialDecay_le_exponentialEnvelopeFactor_mul {t h₀ h₁ c : ℝ}
    (hh₁ : 0 < h₁)
    (hc : 0 < c)
    (ht : 0 ≤ t) :
    linearExponentialDecay t h₀ h₁ c ≤
      exponentialEnvelopeFactor (h₀ / h₁) * h₀ * Real.exp (-c * t) := by
  rcases le_or_gt h₀ h₁ with hh | hh
  · rw [linearExponentialDecay_of_le hh₁ hc hh ht, exponentialEnvelopeFactor,
      ite_eq_left ((div_le_one hh₁).2 hh), one_mul]
  -- with `u = h₀/h₁ > 1`: `t⋆ = (u - 1)/c` and `γ(u) h₀ e^{-ct} = h₁ e^{u - 1 - ct}`
  have hu : 1 < h₀ / h₁ := (one_lt_div hh₁).2 hh
  have h0 : 0 < h₀ := hh₁.trans hh
  have henv : exponentialEnvelopeFactor (h₀ / h₁) * h₀ * Real.exp (-c * t) =
      h₁ * Real.exp (h₀ / h₁ - 1 - c * t) := by
    rw [exponentialEnvelopeFactor, ite_eq_right hu.not_ge,
      show h₀ / h₁ - 1 - c * t = (h₀ / h₁ - 1) + -c * t by ring, Real.exp_add]
    field_simp
  rw [henv]
  dsimp only [linearExponentialDecay]
  rw [max_eq_right (div_nonneg (by linarith) hc.le), min_eq_right hh.le]
  split_ifs
  · -- linear transient: `h₀ - c h₁ t = h₁ (1 + s) ≤ h₁ eˢ` with `s = u - 1 - ct`
    calc h₀ - c * h₁ * t = h₁ * ((h₀ / h₁ - 1 - c * t) + 1) := by field_simp; ring
      _ ≤ h₁ * Real.exp (h₀ / h₁ - 1 - c * t) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hh₁.le
  · -- exponential tail: equality
    rw [show -c * (t - (h₀ / h₁ - 1) / c) = h₀ / h₁ - 1 - c * t by field_simp; ring]

/-- The exponential-envelope factor is at least `1`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.3 (iii). -/
@[blueprint "ctds:ex:linear-exponential-decay:iii:one-le-factor"
  (title := "The exponential-envelope factor is at least one")
  (latexEnv := "lemma")
  (statement := /-- $\gamma(u) \ge 1$ for every $u$
    (\cref{ctds:ex:linear-exponential-decay:iii:factor}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.3~(iii). -/)
  (proof := /-- For $u > 1$, $e^{u - 1} \ge 1 + (u - 1) = u$. -/)]
theorem one_le_exponentialEnvelopeFactor (u : ℝ) :
    1 ≤ exponentialEnvelopeFactor u := by
  rw [exponentialEnvelopeFactor]
  split_ifs with hu
  · exact le_rfl
  · rw [not_le] at hu
    rw [le_div_iff₀ (by linarith)]
    linarith [Real.add_one_le_exp (u - 1)]

/-- The exponential-envelope factor is nondecreasing in the ratio `u`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.3 (iii). -/
@[blueprint "ctds:ex:linear-exponential-decay:iii:factor-monotone"
  (title := "The exponential-envelope factor is nondecreasing")
  (latexEnv := "lemma")
  (statement := /-- $u \mapsto \gamma(u)$ is nondecreasing
    (\cref{ctds:ex:linear-exponential-decay:iii:factor}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.3~(iii). -/)
  (proof := /-- $\gamma = 1$ on $(-\infty, 1]$ and $\gamma(u) \ge 1$ for $u > 1$
    (\cref{ctds:ex:linear-exponential-decay:iii:one-le-factor}).  For $1 < a \le b$,
    $e^{b - a} \ge 1 + (b - a) \ge 1 + (b - a)/a = b/a$, that is,
    $e^{a - 1}/a \le e^{b - 1}/b$. -/)]
theorem monotone_exponentialEnvelopeFactor :
    Monotone exponentialEnvelopeFactor := by
  intro a b hab
  by_cases ha : a ≤ 1
  · rw [exponentialEnvelopeFactor, ite_eq_left ha]
    exact one_le_exponentialEnvelopeFactor b
  have ha' : 1 < a := not_le.1 ha
  rw [exponentialEnvelopeFactor, exponentialEnvelopeFactor, ite_eq_right ha,
    ite_eq_right fun hb => ha (hab.trans hb), div_le_div_iff₀ (by linarith) (by linarith)]
  -- `e^{b-a} ≥ 1 + (b - a) ≥ 1 + (b - a)/a = b/a`
  have h : b ≤ a * Real.exp (b - a) := by
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b - a)) (by linarith : (0 : ℝ) ≤ a),
      mul_nonneg (by linarith : (0 : ℝ) ≤ a - 1) (sub_nonneg.2 hab)]
  calc Real.exp (a - 1) * b ≤ Real.exp (a - 1) * (a * Real.exp (b - a)) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = Real.exp (b - 1) * a := by
      rw [mul_left_comm, ← Real.exp_add, show a - 1 + (b - a) = b - 1 by ring, mul_comm]

/-! ## The linear–geometric decay sequence -/

/-- The **entry index** `N = max (0, ⌈(h₀ - h₁)/ζ⌉)` of the linear–geometric decay sequence, with
decrement `ζ = (1 - q) h₁`: the first index at which the sequence is at most `h₁`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Definition 6.15. -/
@[blueprint "ctds:def:linear-geometric-decay:entry-index"
  (title := "Entry index of the linear--geometric decay sequence")
  (statement := /-- Given $h_0 \ge 0$, $h_1 > 0$ and $q \in [0, 1)$, the \emph{decrement} is
    $\zeta = (1 - q) h_1$ and the \emph{entry index} is
    $N = \max\bigl(0, \lceil (h_0 - h_1)/\zeta \rceil\bigr)$, a natural number.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Definition~6.15. -/)]
noncomputable def linearGeometricDecay.entryIndex (h₀ h₁ q : ℝ) : ℕ :=
  ⌈(h₀ - h₁) / ((1 - q) * h₁)⌉₊

/-- The **linear–geometric decay sequence** `lgd(k; h₀, h₁, q)`: the linear transient
`h₀ - kζ` for `k ≤ N`, then the geometric tail `q^{k-N}(h₀ - Nζ)` if `q > 0`, or the deadbeat
tail `0` if `q = 0`; here `ζ = (1 - q) h₁` and `N` is the entry index.  Meaningful for
`h₀ ≥ 0`, `h₁ > 0`, `q ∈ [0, 1)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Definition 6.15. -/
@[blueprint "ctds:def:linear-geometric-decay"
  (title := "Linear--geometric decay sequence")
  (statement := /-- Given $h_0 \ge 0$, $h_1 > 0$ and $q \in [0, 1)$, the
    \emph{linear--geometric decay sequence} is
    \[ \operatorname{lgd}(k; h_0, h_1, q) =
      \begin{cases} h_0 - k \zeta, & 0 \le k \le N \quad\text{(linear transient)}, \\
        q^{k - N} (h_0 - N \zeta), & k > N \text{ and } q > 0 \quad\text{(geometric tail)}, \\
        0, & k > N \text{ and } q = 0 \quad\text{(deadbeat tail)},
      \end{cases} \]
    with the decrement $\zeta = (1 - q) h_1$ and the entry index $N$
    (\cref{ctds:def:linear-geometric-decay:entry-index}).  The data are real numbers; outside
    the stated ranges the value is given by the same formula (with the deadbeat tail for
    $q \le 0$).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Definition~6.15. -/)]
noncomputable def linearGeometricDecay (k : ℕ) (h₀ h₁ q : ℝ) : ℝ :=
  let ζ := (1 - q) * h₁
  let N := linearGeometricDecay.entryIndex h₀ h₁ q
  if k ≤ N then h₀ - k * ζ else if 0 < q then q ^ (k - N) * (h₀ - N * ζ) else 0

/-- The linear transient of the linear–geometric decay sequence: `lgd(k) = h₀ - kζ` for `k ≤ N`. -/
private lemma linearGeometricDecay_transient {h₀ h₁ q : ℝ} {k : ℕ}
    (hk : k ≤ linearGeometricDecay.entryIndex h₀ h₁ q) :
    linearGeometricDecay k h₀ h₁ q = h₀ - k * ((1 - q) * h₁) := by
  simp only [linearGeometricDecay, ite_eq_left hk]

/-- The tail of the linear–geometric decay sequence: `lgd(k) = q^{k-N} (h₀ - Nζ)` for `k ≥ N`, the
deadbeat tail included. -/
private lemma linearGeometricDecay_tail {h₀ h₁ q : ℝ} {k : ℕ}
    (hq₀ : 0 ≤ q)
    (hk : linearGeometricDecay.entryIndex h₀ h₁ q ≤ k) :
    linearGeometricDecay k h₀ h₁ q = q ^ (k - linearGeometricDecay.entryIndex h₀ h₁ q) *
      (h₀ - linearGeometricDecay.entryIndex h₀ h₁ q * ((1 - q) * h₁)) := by
  rcases hk.eq_or_lt with rfl | hk
  · rw [linearGeometricDecay_transient le_rfl, Nat.sub_self, pow_zero, one_mul]
  simp only [linearGeometricDecay, ite_eq_right hk.not_ge]
  split_ifs with hq
  · rfl
  · obtain rfl : q = 0 := (not_lt.1 hq).antisymm hq₀
    rw [zero_pow (by omega), zero_mul]

/-- The residual `h₀ - Nζ` at the entry index lies in `(q h₁, h₁]` when `h₀ > h₁`. -/
private lemma linearGeometricDecay_residual_mem_Ioc {h₀ h₁ q : ℝ}
    (hh₁ : 0 < h₁)
    (hq₁ : q < 1)
    (hh : h₁ < h₀) :
    h₀ - linearGeometricDecay.entryIndex h₀ h₁ q * ((1 - q) * h₁) ∈ Ioc (q * h₁) h₁ := by
  have hζ : 0 < (1 - q) * h₁ := mul_pos (by linarith) hh₁
  unfold linearGeometricDecay.entryIndex
  constructor
  · have : ((⌈(h₀ - h₁) / ((1 - q) * h₁)⌉₊ : ℝ) - 1) * ((1 - q) * h₁) < h₀ - h₁ := by
      rw [← lt_div_iff₀ hζ]
      linarith [Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.2 hh.le) hζ.le)]
    linarith
  · linarith [(div_le_iff₀ hζ).1 (Nat.le_ceil ((h₀ - h₁) / ((1 - q) * h₁)))]

/-- Without saturation the linear–geometric decay sequence is geometric: if `h₀ ≤ h₁`, then
`N = 0` and `lgd(k; h₀, h₁, q) = h₀ qᵏ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Definition 6.15. -/
@[blueprint "ctds:def:linear-geometric-decay:of-le"
  (title := "Linear--geometric decay below the threshold")
  (latexEnv := "lemma")
  (statement := /-- Let $h_1 > 0$ and $q \in [0, 1)$.  If $h_0 \le h_1$, then
    $\operatorname{lgd}(k; h_0, h_1, q) = h_0 q^{k}$ for every $k$
    (\cref{ctds:def:linear-geometric-decay}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Definition~6.15. -/)
  (proof := /-- Since $\zeta > 0$ and $h_0 - h_1 \le 0$, $N = 0$.  At $k = 0$ the linear transient
    gives $h_0$; for $k > 0$ the geometric tail gives $h_0 q^{k}$ if $q > 0$, and the deadbeat
    tail gives $0 = h_0 \cdot 0^{k}$ if $q = 0$. -/)]
theorem linearGeometricDecay_of_le {h₀ h₁ q : ℝ}
    (hh₁ : 0 < h₁)
    (hq₀ : 0 ≤ q)
    (hq₁ : q < 1)
    (hh : h₀ ≤ h₁)
    (k : ℕ) :
    linearGeometricDecay k h₀ h₁ q = h₀ * q ^ k := by
  have hN : linearGeometricDecay.entryIndex h₀ h₁ q = 0 :=
    Nat.ceil_eq_zero.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith))
  rw [linearGeometricDecay_tail hq₀ (hN ▸ k.zero_le), hN, Nat.cast_zero, zero_mul, sub_zero,
    Nat.sub_zero, mul_comm]

/-- The linear–geometric decay sequence is nonnegative.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.5 (i). -/
@[blueprint "ctds:ex:linear-geometric-decay:i:nonneg"
  (title := "The linear--geometric decay sequence is nonnegative")
  (latexEnv := "lemma")
  (statement := /-- Let $\ell_0 \ge 0$, $\ell_1 > 0$ and $q \in [0, 1)$.  Then
    $\operatorname{lgd}(k; \ell_0, \ell_1, q) \ge 0$ for every $k$
    (\cref{ctds:def:linear-geometric-decay}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.5~(i). -/)
  (proof := /-- If $\ell_0 \le \ell_1$, $\operatorname{lgd}(k) = \ell_0 q^{k} \ge 0$
    (\cref{ctds:def:linear-geometric-decay:of-le}).  Otherwise the linear transient decreases to
    $\operatorname{lgd}(N) > q \ell_1 \ge 0$ (\cref{ctds:ex:linear-geometric-decay:i:residual}),
    and the tail is $q^{k - N} \operatorname{lgd}(N) \ge 0$ or $0$. -/)]
theorem linearGeometricDecay_nonneg {ℓ₀ ℓ₁ q : ℝ}
    (hℓ₀ : 0 ≤ ℓ₀)
    (hℓ₁ : 0 < ℓ₁)
    (hq₀ : 0 ≤ q)
    (hq₁ : q < 1)
    (k : ℕ) :
    0 ≤ linearGeometricDecay k ℓ₀ ℓ₁ q := by
  rcases le_or_gt ℓ₀ ℓ₁ with h | h
  · rw [linearGeometricDecay_of_le hℓ₁ hq₀ hq₁ h]
    positivity
  have hr := (linearGeometricDecay_residual_mem_Ioc hℓ₁ hq₁ h).1
  have hqℓ₁ : 0 ≤ q * ℓ₁ := mul_nonneg hq₀ hℓ₁.le
  rcases le_total k (linearGeometricDecay.entryIndex ℓ₀ ℓ₁ q) with hk | hk
  · rw [linearGeometricDecay_transient hk]
    have : (k : ℝ) * ((1 - q) * ℓ₁) ≤ linearGeometricDecay.entryIndex ℓ₀ ℓ₁ q * ((1 - q) * ℓ₁) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (mul_nonneg (by linarith) hℓ₁.le)
    linarith
  · rw [linearGeometricDecay_tail hq₀ hk]
    exact mul_nonneg (pow_nonneg hq₀ _) (by linarith)

/-- After the linear transient the sequence lies in `(q ℓ₁, ℓ₁]`: if `ℓ₀ > ℓ₁`, then
`q ℓ₁ < lgd(N) ≤ ℓ₁`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.5 (i). -/
@[blueprint "ctds:ex:linear-geometric-decay:i:residual"
  (title := "Value at the entry index")
  (latexEnv := "lemma")
  (statement := /-- Let $\ell_1 > 0$ and $q < 1$.  If $\ell_0 > \ell_1$, then, with the entry index
    $N$ (\cref{ctds:def:linear-geometric-decay:entry-index}),
    \[ q \ell_1 < \operatorname{lgd}(N; \ell_0, \ell_1, q) \le \ell_1 \]
    (\cref{ctds:def:linear-geometric-decay}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.5~(i). -/)
  (proof := /-- $\operatorname{lgd}(N) = \ell_0 - N \zeta$ with $\zeta = (1 - q)\ell_1 > 0$ and
    $N = \lceil (\ell_0 - \ell_1)/\zeta \rceil \ge 1$.  From $N \ge (\ell_0 - \ell_1)/\zeta$,
    $\ell_0 - N\zeta \le \ell_1$; from $N - 1 < (\ell_0 - \ell_1)/\zeta$,
    $\ell_0 - N\zeta > \ell_1 - \zeta = q \ell_1$. -/)]
theorem linearGeometricDecay_entryIndex_mem_Ioc {ℓ₀ ℓ₁ q : ℝ}
    (hℓ₁ : 0 < ℓ₁)
    (hq₁ : q < 1)
    (hℓ : ℓ₁ < ℓ₀) :
    linearGeometricDecay (linearGeometricDecay.entryIndex ℓ₀ ℓ₁ q) ℓ₀ ℓ₁ q ∈
      Ioc (q * ℓ₁) ℓ₁ := by
  rw [linearGeometricDecay_transient le_rfl]
  exact linearGeometricDecay_residual_mem_Ioc hℓ₁ hq₁ hℓ

/-- The linear–geometric decay sequence is the solution of
`r(k+1) = r(k) - (1 - q) sat_{ℓ₁}(r(k))`, `r(0) = ℓ₀`: the iterates of that map from `ℓ₀`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.5 (i). -/
@[blueprint "ctds:ex:linear-geometric-decay:i:recursion"
  (title := "The linear--geometric decay sequence solves the saturated recursion")
  (statement := /-- Let $\ell_0 \ge 0$, $\ell_1 > 0$ and $q \in [0, 1)$.  The sequence
    $\operatorname{lgd}(\cdot; \ell_0, \ell_1, q)$ (\cref{ctds:def:linear-geometric-decay}) is the
    unique solution of
    \[ r(k+1) = r(k) - (1 - q) \operatorname{sat}_{\ell_1}\bigl(r(k)\bigr), \qquad r(0) = \ell_0
      \]
    (\cref{ctds:ex:linear-exponential-decay:symmetric-saturation}): its $k$-th term is the $k$-th
    iterate of $r \mapsto r - (1 - q) \operatorname{sat}_{\ell_1}(r)$ at $\ell_0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.5~(i). -/)
  (proof := /-- By induction on $k$; on nonnegative values
    $\operatorname{sat}_{\ell_1}(r) = \min\{r, \ell_1\}$
    (\cref{ctds:ex:linear-exponential-decay:i:saturation-nonneg},
    \cref{ctds:ex:linear-geometric-decay:i:nonneg}).  If $\ell_0 \le \ell_1$, $N = 0$ and
    $\ell_0 q^{k} \le \ell_1$ is mapped to $\ell_0 q^{k+1}$
    (\cref{ctds:def:linear-geometric-decay:of-le}).  Otherwise, for $k < N$,
    $\operatorname{lgd}(k) = \ell_0 - k\zeta > \ell_1$ (minimality of $N$), so the map subtracts
    $\zeta$; at $N$, $\operatorname{lgd}(N) \le \ell_1$
    (\cref{ctds:ex:linear-geometric-decay:i:residual}), and from $N$ on the map is
    $r \mapsto q r$, which gives the geometric tail if $q > 0$ and $0$ if $q = 0$. -/)]
theorem linearGeometricDecay_eq_iterate {ℓ₀ ℓ₁ q : ℝ}
    (hℓ₀ : 0 ≤ ℓ₀)
    (hℓ₁ : 0 < ℓ₁)
    (hq₀ : 0 ≤ q)
    (hq₁ : q < 1)
    (k : ℕ) :
    linearGeometricDecay k ℓ₀ ℓ₁ q =
      (fun r => r - (1 - q) * symmetricSaturation ℓ₁ r)^[k] ℓ₀ := by
  have hstep : ∀ k, linearGeometricDecay (k + 1) ℓ₀ ℓ₁ q = linearGeometricDecay k ℓ₀ ℓ₁ q -
      (1 - q) * symmetricSaturation ℓ₁ (linearGeometricDecay k ℓ₀ ℓ₁ q) := by
    intro k
    rw [symmetricSaturation_of_nonneg (linearGeometricDecay_nonneg hℓ₀ hℓ₁ hq₀ hq₁ k)]
    rcases le_or_gt ℓ₀ ℓ₁ with h | h
    · rw [linearGeometricDecay_of_le hℓ₁ hq₀ hq₁ h, linearGeometricDecay_of_le hℓ₁ hq₀ hq₁ h,
        min_eq_left (by
          nlinarith [mul_nonneg hℓ₀ (sub_nonneg.2 (pow_le_one₀ (n := k) hq₀ hq₁.le))])]
      ring
    obtain ⟨hlo, hhi⟩ := linearGeometricDecay_residual_mem_Ioc hℓ₁ hq₁ h
    rcases lt_or_ge k (linearGeometricDecay.entryIndex ℓ₀ ℓ₁ q) with hk | hk
    · have : (k : ℝ) * ((1 - q) * ℓ₁) < ℓ₀ - ℓ₁ := by
        rw [← lt_div_iff₀ (mul_pos (by linarith) hℓ₁)]
        exact Nat.lt_ceil.1 hk
      rw [linearGeometricDecay_transient hk, linearGeometricDecay_transient hk.le,
        min_eq_right (by linarith)]
      push_cast
      ring
    · have hr : 0 ≤ ℓ₀ - linearGeometricDecay.entryIndex ℓ₀ ℓ₁ q * ((1 - q) * ℓ₁) := by
        nlinarith
      rw [linearGeometricDecay_tail hq₀ (hk.trans k.le_succ), linearGeometricDecay_tail hq₀ hk,
        min_eq_left (by nlinarith [mul_nonneg hr (sub_nonneg.2 (pow_le_one₀
          (n := k - linearGeometricDecay.entryIndex ℓ₀ ℓ₁ q) hq₀ hq₁.le))]),
        Nat.succ_sub hk, pow_succ]
      ring
  induction k with
  | zero => simp [linearGeometricDecay_transient (Nat.zero_le _)]
  | succ k ih => rw [Function.iterate_succ_apply', ← ih, hstep]

/-- **Linear–geometric scalar comparison**: a sequence with `d(0) ≤ ℓ₀` and
`d(k+1) - d(k) ≤ -(1 - q) sat_{ℓ₁}(d(k))` stays below the linear–geometric decay sequence.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.5 (i). -/
@[blueprint "ctds:ex:linear-geometric-decay:i:comparison"
  (title := "Linear--geometric scalar comparison")
  (statement := /-- Let $\ell_0 \ge 0$, $\ell_1 > 0$ and $q \in [0, 1)$.  If a sequence $d$
    satisfies $d(0) \le \ell_0$ and
    \[ d(k+1) - d(k) \le -(1 - q) \operatorname{sat}_{\ell_1}\bigl(d(k)\bigr), \qquad
      k \in \mathbb{N} \]
    (\cref{ctds:ex:linear-exponential-decay:symmetric-saturation}), then
    $d(k) \le \operatorname{lgd}(k; \ell_0, \ell_1, q)$ for every $k$
    (\cref{ctds:def:linear-geometric-decay}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.5~(i). -/)
  (proof := /-- The map $g(r) = r - (1 - q) \operatorname{sat}_{\ell_1}(r)$ is nondecreasing: by
    \cref{ctds:eq:saturation:apply}, $\operatorname{sat}_{\ell_1}(r) =
    \min\{\ell_1, \max\{-\ell_1, r\}\}$, and a case split on the position of $r \le s$ relative
    to $\pm\ell_1$ gives $0 \le \operatorname{sat}_{\ell_1}(s) - \operatorname{sat}_{\ell_1}(r)
    \le s - r$, so $g(s) - g(r) \ge q (s - r) \ge 0$.  By induction, $d(k + 1) \le g(d(k)) \le
    g(\operatorname{lgd}(k)) = \operatorname{lgd}(k + 1)$
    (\cref{ctds:ex:linear-geometric-decay:i:recursion}). -/)]
theorem le_linearGeometricDecay_of_sub_le {ℓ₀ ℓ₁ q : ℝ} {d : ℕ → ℝ}
    (hℓ₀ : 0 ≤ ℓ₀)
    (hℓ₁ : 0 < ℓ₁)
    (hq₀ : 0 ≤ q)
    (hq₁ : q < 1)
    (hd₀ : d 0 ≤ ℓ₀)
    (hd : ∀ k, d (k + 1) - d k ≤ -(1 - q) * symmetricSaturation ℓ₁ (d k))
    (k : ℕ) :
    d k ≤ linearGeometricDecay k ℓ₀ ℓ₁ q := by
  have hsat : ∀ r, symmetricSaturation ℓ₁ r = min ℓ₁ (max (-ℓ₁) r) := fun r => by
    rw [symmetricSaturation, saturation_apply, ← EReal.coe_strictMono.monotone.map_max,
      ← EReal.coe_strictMono.monotone.map_min, EReal.toReal_coe]
  have hg : Monotone fun r => r - (1 - q) * symmetricSaturation ℓ₁ r := fun r s hrs => by
    simp only [hsat, min_def, max_def]
    split_ifs <;> nlinarith
  induction k with
  | zero => simpa [linearGeometricDecay_transient (Nat.zero_le _)] using hd₀
  | succ k ih => calc
      d (k + 1) ≤ d k - (1 - q) * symmetricSaturation ℓ₁ (d k) := by linarith [hd k]
      _ ≤ linearGeometricDecay k ℓ₀ ℓ₁ q - (1 - q) * symmetricSaturation ℓ₁
          (linearGeometricDecay k ℓ₀ ℓ₁ q) := hg ih
      _ = linearGeometricDecay (k + 1) ℓ₀ ℓ₁ q := by
        rw [linearGeometricDecay_eq_iterate hℓ₀ hℓ₁ hq₀ hq₁,
          linearGeometricDecay_eq_iterate hℓ₀ hℓ₁ hq₀ hq₁, Function.iterate_succ_apply']

/-! ## The soft linear–exponential decay function -/

/-- The **soft linear–exponential decay function**
`sle(t; r₀, h₁, c) = h₁ log(1 + (e^{r₀/h₁} - 1) e^{-ct})`.  Meaningful for `r₀ ≥ 0`, `h₁ > 0`,
`c > 0`, `t ≥ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (6.55). -/
@[blueprint "ctds:eq:soft-led"
  (title := "Soft linear--exponential decay function")
  (statement := /-- Given $r_0 \ge 0$, $h_1 > 0$ and $c > 0$, the \emph{soft
    linear--exponential decay function} is
    \[ \operatorname{sle}(t; r_0, h_1, c)
      = h_1 \log\bigl(1 + (e^{r_0/h_1} - 1) e^{-ct}\bigr). \]
    The arguments are real numbers; the value outside $t \ge 0$ and the stated ranges of the data
    is given by the same formula.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(6.55). -/)]
noncomputable def softLinearExponentialDecay (t r₀ h₁ c : ℝ) : ℝ :=
  h₁ * Real.log (1 + (Real.exp (r₀ / h₁) - 1) * Real.exp (-c * t))

/-- The soft linear–exponential decay function starts at `r₀`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (6.55). -/
@[blueprint "ctds:eq:soft-led:initial-value"
  (title := "Initial value of the soft linear--exponential decay function")
  (latexEnv := "lemma")
  (statement := /-- Let $h_1 \ne 0$.  Then $\operatorname{sle}(0; r_0, h_1, c) = r_0$
    (\cref{ctds:eq:soft-led}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(6.55). -/)
  (proof := /-- At $t = 0$ the argument of the logarithm is
    $1 + (e^{r_0/h_1} - 1) = e^{r_0/h_1}$, so the value is $h_1 \cdot r_0/h_1 = r_0$. -/)]
theorem softLinearExponentialDecay_zero {r₀ h₁ : ℝ}
    (hh₁ : h₁ ≠ 0)
    (c : ℝ) :
    softLinearExponentialDecay 0 r₀ h₁ c = r₀ := by
  sorry

/-- The soft linear–exponential decay function solves `ṙ = -c h₁ (1 - e^{-r/h₁})` on `[0, ∞)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (6.55). -/
@[blueprint "ctds:eq:soft-led:solution"
  (title := "The soft linear--exponential decay function solves its comparison equation")
  (statement := /-- Let $r_0 \ge 0$, $h_1 > 0$ and $c \in \mathbb{R}$.  The function
    $t \mapsto \operatorname{sle}(t; r_0, h_1, c)$ (\cref{ctds:eq:soft-led}) is a trajectory on
    $[0, \infty)$ (\cref{def:continuousSystem-isTrajectoryOn}) of
    \[ \dot r = -c h_1 \bigl(1 - e^{-r/h_1}\bigr); \]
    its initial value is $r_0$ (\cref{ctds:eq:soft-led:initial-value}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(6.55). -/)
  (proof := /-- Let $A = e^{r_0/h_1} - 1 \ge 0$ and $u(t) = 1 + A e^{-ct} > 0$, so that
    $r(t) = \operatorname{sle}(t; r_0, h_1, c) = h_1 \log u(t)$ and $e^{-r(t)/h_1} = 1/u(t)$.
    Then $r$ is continuously differentiable with
    \[ \dot r = h_1 \frac{\dot u}{u} = -c h_1 \frac{A e^{-ct}}{u}
      = -c h_1 \Bigl(1 - \frac{1}{u}\Bigr) = -c h_1 \bigl(1 - e^{-r/h_1}\bigr). \]
    The right-hand side is continuous, so the classical solution is a trajectory. -/)]
theorem isTrajectoryOn_softLinearExponentialDecay {r₀ h₁ c : ℝ}
    (hr₀ : 0 ≤ r₀)
    (hh₁ : 0 < h₁) :
    (ContinuousSystem.autonomous (fun _ r => -(c * h₁ * (1 - Real.exp (-r / h₁))))
      (fun _ _ => ())).IsTrajectoryOn (fun _ => ())
      (fun t => softLinearExponentialDecay t r₀ h₁ c) (Ici 0) := by
  sorry
