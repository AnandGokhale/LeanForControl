/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Analysis.SpecialFunctions.Saturation
public import ControlLib.Systems.Continuous
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.EReal.Basic
public import Mathlib.Basic.Real.Sign
public import Architect
import ControlLib.ODEs.ComparisonLemma

/-!
# Saturated decay: the linear–exponential and linear–geometric profiles

The symmetric saturation `sat_δ(r) = sign(r) min {|r|, δ}` (`Analysis/SpecialFunctions/Saturation`)
drives the comparison equations
`ṙ = -c sat_{h₁}(r)` in continuous time and `r(k+1) = r(k) - (1 - q) sat_{h₁}(r(k))` in discrete
time, whose solutions are a linear transient followed by an exponential or geometric tail.

## Main definitions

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

/-- Below the threshold there is no linear transient: `t⋆ = 0` when `h₀ ≤ h₁`. -/
private lemma linearExponentialDecay_switchingTime_of_le {h₀ h₁ c : ℝ}
    (hh₁ : 0 < h₁)
    (hc : 0 < c)
    (hh : h₀ ≤ h₁) :
    max 0 ((h₀ / h₁ - 1) / c) = 0 :=
  max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ((div_le_one hh₁).2 hh)) hc.le)

/-- Above the threshold the linear transient lasts `t⋆ = (h₀/h₁ - 1)/c` when `h₁ ≤ h₀`. -/
private lemma linearExponentialDecay_switchingTime_of_ge {h₀ h₁ c : ℝ}
    (hh₁ : 0 < h₁)
    (hc : 0 < c)
    (hh : h₁ ≤ h₀) :
    max 0 ((h₀ / h₁ - 1) / c) = (h₀ / h₁ - 1) / c :=
  max_eq_right (div_nonneg (sub_nonneg.2 ((one_le_div hh₁).2 hh)) hc.le)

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
  dsimp only [linearExponentialDecay]
  rw [linearExponentialDecay_switchingTime_of_le hh₁ hc hh]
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
    · rw [hT, linearExponentialDecay_switchingTime_of_le hh₁ hc h, min_eq_left h, mul_zero,
        sub_zero]
    · rw [hT, linearExponentialDecay_switchingTime_of_ge hh₁ hc h, min_eq_right h]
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
      have hh : h₁ < h₀ := lt_of_not_ge fun h => by
        rw [hT, linearExponentialDecay_switchingTime_of_le hh₁ hc h] at htT
        linarith
      have hr : h₁ ≤ linearExponentialDecay t h₀ h₁ c := by
        rw [hled, ite_eq_left htT.le]
        calc h₁ = h₀ - c * h₁ * T := by rw [hval, min_eq_right hh.le]
          _ ≤ h₀ - c * h₁ * t := by gcongr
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
              mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hc.le) (sub_nonneg.2 htT))) hmin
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
      lipschitzWith_mul_symmetricSaturation (-c) h₁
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
  have hf := lipschitzWith_mul_symmetricSaturation (-c) h₁
  -- `led` is a classical solution of `ṙ = -c sat_{h₁}(r)` on `[0, ∞)`
  have hr : IsIntegralCurveOn (fun t => linearExponentialDecay t h₀ h₁ c)
      (fun _ r => -c * symmetricSaturation h₁ r) (Ici 0) :=
    (ContinuousSystem.isTrajectoryOn_iff_isIntegralCurveOn_of_continuous
      (ContinuousSystem.continuous_uncurry_vectorField_of_timeInvariant (fun _ _ => rfl)
        hf.continuous) ordConnected_Ici).1
    (isTrajectoryOn_linearExponentialDecay hh₀ hh₁ hc)
  exact nonlinear_comparison_Ici (J := univ) (locallyLipschitzOn_univ.2 hf.locallyLipschitz) hz
    (mapsTo_univ _ _) hr (mapsTo_univ _ _) (hz₀.trans_eq (linearExponentialDecay_zero h₀ h₁ c).symm)
    hD

/-- The linear–exponential decay function lies above its linear transient:
`h₀ - c h₁ s ≤ led(s; h₀, h₁, c)` for `s ≥ 0`. -/
@[blueprint "lem:sub-mul-le-linearExponentialDecay"
  (title := "The linear--exponential decay lies above its linear transient")
  (latexEnv := "lemma")
  (statement := /-- Let $h_0 \ge 0$, $h_1 > 0$ and $c > 0$.  For $s \ge 0$,
    \[ h_0 - c h_1 s \le \operatorname{led}(s; h_0, h_1, c) \]
    (\cref{ctds:def:linear-exponential-decay}). -/)
  (proof := /-- $z(s) = h_0 - c h_1 s$ is continuous with $z(0) = h_0$ and
    $D^{+} z = -c h_1 \le -c \operatorname{sat}_{h_1}(z)$, since
    $\operatorname{sat}_{h_1}(z) = \min\{h_1, \max\{-h_1, z\}\} \le h_1$
    (\cref{lem:symmetricSaturation-eq-min-max}).  The comparison
    (\cref{ctds:ex:linear-exponential-decay:i:comparison}) gives
    $z(s) \le \operatorname{led}(s; h_0, h_1, c)$. -/)]
theorem sub_mul_le_linearExponentialDecay {s h₀ h₁ c : ℝ}
    (hh₀ : 0 ≤ h₀)
    (hh₁ : 0 < h₁)
    (hc : 0 < c)
    (hs : 0 ≤ s) :
    h₀ - c * h₁ * s ≤ linearExponentialDecay s h₀ h₁ c := by
  refine le_linearExponentialDecay_of_diniDerivRight_le hh₀ hh₁ hc
    (by fun_prop : Continuous fun s => h₀ - c * h₁ * s).continuousOn (by simp)
    (fun τ _ => ?_) s hs
  have hd : HasDerivAt (fun s => h₀ - c * h₁ * s) (-c * h₁) τ := by
    simpa using ((hasDerivAt_id' τ).const_mul (c * h₁)).const_sub h₀
  rw [hd.diniDeriv_eq.1, symmetricSaturation_eq_min_max]
  exact EReal.coe_le_coe_iff.2 (mul_le_mul_of_nonpos_left (min_le_left _ _) (by linarith))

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
  rw [linearExponentialDecay_switchingTime_of_ge hh₁ hc hh.le, min_eq_right hh.le]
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
    rw [le_div_iff₀ (by linarith), one_mul]
    calc u = (u - 1) + 1 := by ring
      _ ≤ Real.exp (u - 1) := Real.add_one_le_exp _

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
  -- `e^{b-a} ≥ 1 + (b - a) ≥ 1 + (b - a)/a = b/a`, multiplied by `a > 0`
  have h : b ≤ a * Real.exp (b - a) := calc
    b ≤ b + (a - 1) * (b - a) :=
      le_add_of_nonneg_right (mul_nonneg (by linarith) (sub_nonneg.2 hab))
    _ = a * ((b - a) + 1) := by ring
    _ ≤ a * Real.exp (b - a) := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith)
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
    Nat.ceil_eq_zero.2 (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hh)
      (mul_nonneg (sub_nonneg.2 hq₁.le) hh₁.le))
  rw [linearGeometricDecay_tail hq₀ (hN ▸ k.zero_le), hN, Nat.cast_zero, zero_mul, sub_zero,
    Nat.sub_zero, mul_comm]

/-- The linear–geometric decay sequence tends to `0`. -/
@[blueprint "lem:tendsto-linearGeometricDecay-atTop"
  (title := "The linear--geometric decay sequence tends to zero")
  (latexEnv := "lemma")
  (statement := /-- Let $q \in [0, 1)$.  Then
    $\operatorname{lgd}(k; h_0, h_1, q) \to 0$ as $k \to \infty$
    (\cref{ctds:def:linear-geometric-decay}). -/)
  (proof := /-- From the entry index $N$ on, the sequence is
    $q^{k - N} (h_0 - N \zeta)$, the deadbeat tail included, and $q^{k - N} \to 0$. -/)]
theorem tendsto_linearGeometricDecay_atTop {h₀ h₁ q : ℝ}
    (hq₀ : 0 ≤ q)
    (hq₁ : q < 1) :
    Tendsto (fun k => linearGeometricDecay k h₀ h₁ q) atTop (𝓝 0) := by
  refine (tendsto_add_atTop_iff_nat (linearGeometricDecay.entryIndex h₀ h₁ q)).1 ?_
  simp only [linearGeometricDecay_tail hq₀ (Nat.le_add_left _ _), Nat.add_sub_cancel]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁).mul_const
    (h₀ - linearGeometricDecay.entryIndex h₀ h₁ q * ((1 - q) * h₁))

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
  -- the residual at the entry index is positive: `ℓ₀ - Nζ > q ℓ₁ ≥ 0`
  have hr : 0 ≤ ℓ₀ - linearGeometricDecay.entryIndex ℓ₀ ℓ₁ q * ((1 - q) * ℓ₁) :=
    (mul_nonneg hq₀ hℓ₁.le).trans (linearGeometricDecay_residual_mem_Ioc hℓ₁ hq₁ h).1.le
  rcases le_total k (linearGeometricDecay.entryIndex ℓ₀ ℓ₁ q) with hk | hk
  · -- the linear transient decreases down to the residual
    rw [linearGeometricDecay_transient hk]
    exact hr.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hk)
      (mul_nonneg (sub_nonneg.2 hq₁.le) hℓ₁.le)) ℓ₀)
  · rw [linearGeometricDecay_tail hq₀ hk]
    exact mul_nonneg (pow_nonneg hq₀ _) hr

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
    · -- no transient: `ℓ₀ qᵏ ≤ ℓ₀ ≤ ℓ₁`, and the map multiplies by `q`
      rw [linearGeometricDecay_of_le hℓ₁ hq₀ hq₁ h, linearGeometricDecay_of_le hℓ₁ hq₀ hq₁ h,
        min_eq_left ((mul_le_of_le_one_right hℓ₀ (pow_le_one₀ hq₀ hq₁.le)).trans h)]
      ring
    obtain ⟨hlo, hhi⟩ := linearGeometricDecay_residual_mem_Ioc hℓ₁ hq₁ h
    rcases lt_or_ge k (linearGeometricDecay.entryIndex ℓ₀ ℓ₁ q) with hk | hk
    · -- before the entry index, `ℓ₀ - kζ > ℓ₁` (minimality of `N`), so the map subtracts `ζ`
      have : (k : ℝ) * ((1 - q) * ℓ₁) < ℓ₀ - ℓ₁ := by
        rw [← lt_div_iff₀ (mul_pos (by linarith) hℓ₁)]
        exact Nat.lt_ceil.1 hk
      rw [linearGeometricDecay_transient hk, linearGeometricDecay_transient hk.le,
        min_eq_right (by linarith)]
      push_cast
      ring
    · -- from the entry index on, `q^{k-N} (ℓ₀ - Nζ) ≤ ℓ₀ - Nζ ≤ ℓ₁`, so the map multiplies by `q`
      have hr : 0 ≤ ℓ₀ - linearGeometricDecay.entryIndex ℓ₀ ℓ₁ q * ((1 - q) * ℓ₁) :=
        (mul_nonneg hq₀ hℓ₁.le).trans hlo.le
      rw [linearGeometricDecay_tail hq₀ (hk.trans k.le_succ), linearGeometricDecay_tail hq₀ hk,
        min_eq_left ((mul_le_of_le_one_left hr (pow_le_one₀ hq₀ hq₁.le)).trans hhi),
        Nat.succ_sub hk, pow_succ]
      ring
  induction k with
  | zero => simp [linearGeometricDecay_transient (Nat.zero_le _)]
  | succ k ih => rw [Function.iterate_succ_apply', ← ih, hstep]

/-- The linear–geometric decay sequence lies above its linear transient:
`h₀ - (1 - q) h₁ k ≤ lgd(k; h₀, h₁, q)`. -/
@[blueprint "lem:sub-mul-le-linearGeometricDecay"
  (title := "The linear--geometric decay lies above its linear transient")
  (latexEnv := "lemma")
  (statement := /-- Let $h_0 \ge 0$, $h_1 > 0$ and $q \in [0, 1)$.  For every $k$,
    \[ h_0 - (1 - q) h_1 k \le \operatorname{lgd}(k; h_0, h_1, q) \]
    (\cref{ctds:def:linear-geometric-decay}). -/)
  (proof := /-- By induction on $k$.  The sequence is nonnegative
    (\cref{ctds:ex:linear-geometric-decay:i:nonneg}) and solves
    $r(k+1) = r(k) - (1 - q) \min\{r(k), h_1\}$
    (\cref{ctds:ex:linear-geometric-decay:i:recursion},
    \cref{ctds:ex:linear-exponential-decay:i:saturation-nonneg}), so each step decreases it by
    at most $(1 - q) h_1$. -/)]
theorem sub_mul_le_linearGeometricDecay {h₀ h₁ q : ℝ}
    (hh₀ : 0 ≤ h₀)
    (hh₁ : 0 < h₁)
    (hq₀ : 0 ≤ q)
    (hq₁ : q < 1)
    (k : ℕ) :
    h₀ - (1 - q) * h₁ * k ≤ linearGeometricDecay k h₀ h₁ q := by
  induction k with
  | zero => rw [linearGeometricDecay_eq_iterate hh₀ hh₁ hq₀ hq₁]; simp
  | succ k ih =>
    rw [linearGeometricDecay_eq_iterate hh₀ hh₁ hq₀ hq₁, Function.iterate_succ_apply',
      ← linearGeometricDecay_eq_iterate hh₀ hh₁ hq₀ hq₁,
      symmetricSaturation_of_nonneg (linearGeometricDecay_nonneg hh₀ hh₁ hq₀ hq₁ k)]
    push_cast
    nlinarith [min_le_right (linearGeometricDecay k h₀ h₁ q) h₁]

/-- **The averages of `1, q, q², …` do not increase**: `ℓ (1 - qᵐ) ≤ m (1 - q^ℓ)` for `ℓ ≤ m` and
`q ∈ [0, 1]`. -/
@[blueprint "lem:mul-one-sub-pow-le-mul-one-sub-pow"
  (title := "The averages of a geometric sequence do not increase")
  (latexEnv := "lemma")
  (statement := /-- Let $q \in [0, 1]$ and $\ell \le m$ be natural numbers.  Then
    \[ \ell \, (1 - q^{m}) \le m \, (1 - q^{\ell}), \]
    that is, for $q < 1$ the averages $\frac1n (1 + q + \dots + q^{n-1})$ do not increase in
    $n$. -/)
  (proof := /-- By induction on $m \ge \ell$.  The step from $m$ to $m + 1$ needs
    $\ell q^{m} (1 - q) \le 1 - q^{\ell}$: each of the $\ell$ terms of
    $1 + q + \dots + q^{\ell - 1}$ is at least $q^{m}$, and the sum times $1 - q$ is
    $1 - q^{\ell}$. -/)]
theorem mul_one_sub_pow_le_mul_one_sub_pow {q : ℝ} {ℓ m : ℕ}
    (hq₀ : 0 ≤ q)
    (hq₁ : q ≤ 1)
    (hℓm : ℓ ≤ m) :
    (ℓ : ℝ) * (1 - q ^ m) ≤ m * (1 - q ^ ℓ) := by
  induction m, hℓm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hℓm ih =>
    -- `ℓ qᵐ (1 - q) ≤ (1 - q) (1 + q + ⋯ + q^{ℓ-1}) = 1 - q^ℓ`
    have hsum : (ℓ : ℝ) * q ^ m ≤ ∑ i ∈ Finset.range ℓ, q ^ i := by
      simpa using Finset.card_nsmul_le_sum (Finset.range ℓ) (q ^ ·) (q ^ m) fun i hi =>
        pow_le_pow_of_le_one hq₀ hq₁ ((Finset.mem_range.1 hi).le.trans hℓm)
    have hgeom := geom_sum_mul_neg q ℓ
    push_cast
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_right hsum (sub_nonneg.2 hq₁)]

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
  (proof := /-- The map $g(r) = r - (1 - q) \operatorname{sat}_{\ell_1}(r)$ is nondecreasing:
    $\operatorname{sat}_{\ell_1}$ is $1$-Lipschitz (\cref{lem:lipschitzWith-symmetricSaturation}),
    so for $r \le s$, $\operatorname{sat}_{\ell_1}(s) - \operatorname{sat}_{\ell_1}(r) \le s - r$
    and $g(s) - g(r) \ge q (s - r) \ge 0$.  By induction, $d(k + 1) \le g(d(k)) \le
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
  -- `g(r) = r - (1 - q) sat(r)` is nondecreasing: `sat` is `1`-Lipschitz, so for `r ≤ s`,
  -- `sat(s) ≤ sat(r) + (s - r)` and `g(s) - g(r) ≥ q (s - r) ≥ 0`
  have hg : Monotone fun r => r - (1 - q) * symmetricSaturation ℓ₁ r := fun r s hrs => by
    have hlip : symmetricSaturation ℓ₁ s ≤ symmetricSaturation ℓ₁ r + (s - r) := by
      simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hrs)] using
        (lipschitzWith_symmetricSaturation ℓ₁).le_add_mul s r
    calc r - (1 - q) * symmetricSaturation ℓ₁ r
        ≤ r - (1 - q) * symmetricSaturation ℓ₁ r + q * (s - r) :=
          le_add_of_nonneg_right (mul_nonneg hq₀ (sub_nonneg.2 hrs))
      _ = s - (1 - q) * (symmetricSaturation ℓ₁ r + (s - r)) := by ring
      _ ≤ s - (1 - q) * symmetricSaturation ℓ₁ s :=
          sub_le_sub_left (mul_le_mul_of_nonneg_left hlip (sub_nonneg.2 hq₁.le)) s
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
  rw [softLinearExponentialDecay, mul_zero, Real.exp_zero, mul_one, add_sub_cancel,
    Real.log_exp, mul_div_cancel₀ _ hh₁]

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
    (ContinuousSystem.autonomous (fun _ r => -(c * h₁ * (1 - Real.exp (-(r / h₁)))))
      (fun _ _ => ())).IsTrajectoryOn (fun _ => ())
      (fun t => softLinearExponentialDecay t r₀ h₁ c) (Ici 0) := by
  refine (ContinuousSystem.isTrajectoryOn_iff_isIntegralCurveOn_of_continuous
    (by exact (by fun_prop : Continuous fun p : ℝ × ℝ =>
      -(c * h₁ * (1 - Real.exp (-(p.2 / h₁)))))) ordConnected_Ici).2 fun t _ => ?_
  -- `r(t) = h₁ log u(t)` with `u(t) = 1 + A e^{-ct} > 0` and `A = e^{r₀/h₁} - 1 ≥ 0`
  set A := Real.exp (r₀ / h₁) - 1
  have hA : 0 ≤ A := sub_nonneg.2 (Real.one_le_exp (div_nonneg hr₀ hh₁.le))
  have hu : 0 < 1 + A * Real.exp (-c * t) := by positivity
  have hd : HasDerivAt (fun s => softLinearExponentialDecay s r₀ h₁ c)
      (h₁ * ((A * (Real.exp (-c * t) * (-c * 1))) / (1 + A * Real.exp (-c * t)))) t :=
    ((((hasDerivAt_id' t).const_mul (-c)).exp.const_mul A).const_add 1).log hu.ne' |>.const_mul h₁
  refine hd.hasDerivWithinAt.congr_deriv ?_
  change _ = -(c * h₁ * (1 - Real.exp (-(softLinearExponentialDecay t r₀ h₁ c / h₁))))
  rw [softLinearExponentialDecay, mul_div_cancel_left₀ _ hh₁.ne', Real.exp_neg,
    Real.exp_log hu]
  field_simp
  ring

/-- **A larger threshold gives a smaller linear–geometric bound**: for `q ∈ [0, 1)`, the
linear–geometric decay sequence `lgd(k; ℓ₀, ℓ₁, q)` is nonincreasing in the threshold `ℓ₁ > 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.6 (iii). -/
@[blueprint "ctds:ex:mixed-norms-linear-geometric:iii:antitone"
  (title := "A larger threshold gives a smaller linear--geometric bound")
  (latexEnv := "lemma")
  (statement := /-- Let $q \in [0, 1)$ and $k \in \mathbb{N}$.  Then
    $\ell_1 \mapsto \operatorname{lgd}(k; \ell_0, \ell_1, q)$
    (\cref{ctds:def:linear-geometric-decay}) is nonincreasing on $\ell_1 > 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.6~(iii). -/)
  (proof := /-- If $\ell_0 < 0$, then $\ell_0 \le \ell_1$ and
    $\operatorname{lgd}(k) = \ell_0 q^{k}$ does not depend on $\ell_1$
    (\cref{ctds:def:linear-geometric-decay:of-le}).  Let $\ell_0 \ge 0$ and
    $0 < \ell_1 \le \ell_1'$.  The sequence $d = \operatorname{lgd}(\cdot; \ell_0, \ell_1', q)$
    is nonnegative (\cref{ctds:ex:linear-geometric-decay:i:nonneg}) and solves
    $d(k+1) = d(k) - (1 - q) \operatorname{sat}_{\ell_1'}(d(k))$
    (\cref{ctds:ex:linear-geometric-decay:i:recursion}).  On nonnegative values
    $\operatorname{sat}_{\ell_1}(d) = \min\{d, \ell_1\} \le \min\{d, \ell_1'\}$
    (\cref{ctds:ex:linear-exponential-decay:i:saturation-nonneg}), so
    \[ d(k+1) - d(k) \le -(1 - q) \operatorname{sat}_{\ell_1}\bigl(d(k)\bigr), \]
    and the linear--geometric comparison
    (\cref{ctds:ex:linear-geometric-decay:i:comparison}) with $d(0) = \ell_0$ gives
    $d(k) \le \operatorname{lgd}(k; \ell_0, \ell_1, q)$. -/)]
theorem antitoneOn_linearGeometricDecay_threshold {ℓ₀ q : ℝ}
    (hq₀ : 0 ≤ q)
    (hq₁ : q < 1)
    (k : ℕ) :
    AntitoneOn (fun ℓ₁ => linearGeometricDecay k ℓ₀ ℓ₁ q) (Ioi 0) := by
  intro ℓ₁ hℓ₁ ℓ₁' hℓ₁' hle
  rcases lt_or_ge ℓ₀ 0 with hℓ₀ | hℓ₀
  · simp only [linearGeometricDecay_of_le hℓ₁ hq₀ hq₁ (hℓ₀.le.trans hℓ₁.le),
      linearGeometricDecay_of_le hℓ₁' hq₀ hq₁ (hℓ₀.le.trans hℓ₁'.le), le_refl]
  refine le_linearGeometricDecay_of_sub_le (d := fun j => linearGeometricDecay j ℓ₀ ℓ₁' q) hℓ₀ hℓ₁
    hq₀ hq₁ (by simp [linearGeometricDecay_transient (Nat.zero_le _)]) (fun j => ?_) k
  -- `d(j+1) - d(j) = -(1 - q) min {d(j), ℓ₁'} ≤ -(1 - q) min {d(j), ℓ₁}`
  have hd := linearGeometricDecay_nonneg hℓ₀ hℓ₁' hq₀ hq₁ j
  rw [linearGeometricDecay_eq_iterate hℓ₀ hℓ₁' hq₀ hq₁ (j + 1), Function.iterate_succ_apply',
    ← linearGeometricDecay_eq_iterate hℓ₀ hℓ₁' hq₀ hq₁, symmetricSaturation_of_nonneg hd,
    symmetricSaturation_of_nonneg hd]
  calc _ = -(1 - q) * min (linearGeometricDecay j ℓ₀ ℓ₁' q) ℓ₁' := by ring
    _ ≤ -(1 - q) * min (linearGeometricDecay j ℓ₀ ℓ₁' q) ℓ₁ :=
      mul_le_mul_of_nonpos_left (min_le_min_left _ hle) (by linarith)
