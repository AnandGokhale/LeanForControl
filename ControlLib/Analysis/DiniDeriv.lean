/-
Copyright (c) 2026 Anand Gokhale, Titus Quah. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale, Titus Quah
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Algebra.Group.Order
public import Mathlib.Topology.Semicontinuity.Basic

public import Architect
import ControlLib.Analysis.AbsolutelyContinuous

/-!
# Upper right Dini derivative

## Main definitions

* `diniDerivRight f t` (notation `D⁺ f t`) : the upper right Dini derivative
  `limsup_{h→0⁺} (f(t+h) - f(t)) / h`, valued in the extended reals `EReal = [-∞, +∞]`.

## Main results

* `diniDerivRight_le_iff` : `D⁺ f t ≤ L` iff the forward quotients are eventually below `L + ε`
  for every `ε > 0`.
* `diniDerivRight_of_hasDerivWithinAt` : `D⁺ f t` is the right derivative where one exists.
* `diniDerivRight_mono` : `D⁺` is monotone among functions that agree at the point.
* `le_mul_exp_of_diniDerivRight_le` : Grönwall's inequality in Dini form, `D⁺ v ≤ K v`.
* `diniDerivRight_le_of_add_integral_le` : a dissipation inequality `f(z) + ∫_r^z g ≤ f(r)` gives
  `D⁺ f(r) ≤ -g(r)`.
* `LocallyLipschitzOn.diniDerivRight_le_of_ae_deriv_le`,
  `LocallyLipschitzOn.diniDerivRight_le_of_ae_mul_diniDerivRight_le` : the Promotion Lemma, from an
  almost-everywhere bound on a locally Lipschitz function to a Dini bound at every point.
* `LowerSemicontinuousOn.antitoneOn_of_diniDerivRight_nonpos` : a lower semicontinuous function
  with `D⁺ f ≤ 0` is nonincreasing.
* `diniDerivRight_add_le`, `diniDerivRight_add_of_hasDerivWithinAt` : the sum rule.

## Why `EReal`

The upper right Dini derivative is classically extended-real valued: the forward quotients may be
unbounded (`√t` at `0` has `D⁺ = +∞`).  Valued in `EReal`, a complete lattice, `limsup` always
exists and needs no boundedness side conditions.  Bounds are stated against real numbers,
`D⁺ f t ≤ (L : EReal)`, and `diniDerivRight_le_iff` turns them into statements about the real
difference quotients, where the arithmetic is done.
-/

@[expose] public section

open Filter Set Topology

noncomputable section

/-- The upper right Dini derivative of `f` at `t`, in the extended reals:
$$D^+ f(t) \;=\; \limsup_{h \to 0^+} \frac{f(t+h) - f(t)}{h} \in [-\infty, +\infty].$$ -/
@[blueprint "def:diniDerivRight"
  (title := "Upper right Dini derivative")
  (statement := /-- The \emph{upper right Dini derivative} of $f : \mathbb{R} \to \mathbb{R}$
    at $t$ is
    \[
      D^{+} f(t) \;=\; \limsup_{h \to 0^{+}} \frac{f(t+h)-f(t)}{h} \in [-\infty, +\infty].
    \]
    When $f$ is differentiable at $t$ this equals $f'(t)$. -/)]
def diniDerivRight (f : ℝ → ℝ) (t : ℝ) : EReal :=
  limsup (fun h => (((f (t + h) - f t) / h : ℝ) : EReal)) (𝓝[>] 0)

/-- Notation `D⁺ f` for the upper right Dini derivative of `f`. -/
notation "D⁺" => diniDerivRight

/-- Two functions whose forward increments `f (t + h) - f t` and `g (s + h) - g s` agree for small
`h > 0` have the same upper right Dini derivative, at `t` and at `s` respectively. -/
theorem diniDerivRight_congr {f g : ℝ → ℝ} {t s : ℝ}
    (h : ∀ᶠ h in 𝓝[>] 0, f (t + h) - f t = g (s + h) - g s) : D⁺ f t = D⁺ g s :=
  limsup_congr (h.mono fun h hh => by rw [hh])

/-- The upper right Dini derivative of a constant function is `0`. -/
@[simp]
theorem diniDerivRight_const (c t : ℝ) : D⁺ (fun _ => c) t = 0 := by
  simp [diniDerivRight]

/-- The **upper left Dini derivative** of `f` at `t`, in the extended reals:
$$D^- f(t) \;=\; \limsup_{h \to 0^-} \frac{f(t+h) - f(t)}{h} \in [-\infty, +\infty].$$
The left-sided mirror of `diniDerivRight`; together they are the Dini derivatives of `f`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Definition 2.2. -/
@[blueprint "ctds:def:Dini-derivatives"
  (title := "Dini derivatives")
  (statement := /-- The \emph{upper right Dini derivative} of $f : \mathbb{R} \to \mathbb{R}$
    at $t$ is $D^{+} f(t)$ (\cref{def:diniDerivRight}), and its \emph{upper left Dini
    derivative} at $t$ is
    \[
      D^{-} f(t) \;=\; \limsup_{h \to 0^{-}} \frac{f(t+h)-f(t)}{h} \in [-\infty, +\infty].
    \]
    Both are defined for every $f$ and $t$, as extended reals.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Definition~2.2. -/)]
def diniDerivLeft (f : ℝ → ℝ) (t : ℝ) : EReal :=
  limsup (fun h => (((f (t + h) - f t) / h : ℝ) : EReal)) (𝓝[<] 0)

/-- Notation `D⁻ f` for the upper left Dini derivative of `f`. -/
notation "D⁻" => diniDerivLeft

/-- **The upper left Dini derivative by reflection**: `D⁻ f(t) = D⁺ g(-t)` for
`g(s) = -f(-s)`. -/
@[blueprint "lem:diniDerivLeft-eq-diniDerivRight"
  (title := "Upper left Dini derivative by reflection")
  (latexEnv := "lemma")
  (statement := /-- $D^{-} f(t) = D^{+} g(-t)$ (\cref{ctds:def:Dini-derivatives}) for
    $g(s) = -f(-s)$. -/)
  (proof := /-- For $h > 0$,
    $\frac{g(-t + h) - g(-t)}{h} = \frac{f(t - h) - f(t)}{-h}$, the quotient of $f$ at $t$ with
    increment $-h < 0$; the substitution $h \mapsto -h$ carries $h \to 0^{+}$ to
    $h \to 0^{-}$. -/)]
theorem diniDerivLeft_eq_diniDerivRight (f : ℝ → ℝ) (t : ℝ) :
    D⁻ f t = D⁺ (fun s => -f (-s)) (-t) := by
  -- `h ↦ -h` carries `𝓝[>] 0` to `𝓝[<] 0`.
  rw [diniDerivLeft, ← neg_zero, ← Filter.neg_nhdsGT, ← Filter.map_neg, ← Filter.limsup_comp]
  unfold diniDerivRight
  congr 1
  ext h
  -- the quotient of `f` at `t` with increment `-h` is that of `g` at `-t` with increment `h`
  simp only [Function.comp_apply]
  congr 1
  ring_nf

/-! ### Relationship to the classical derivative -/

/-- A right derivative at `x` is the limit of the forward difference quotients
`h⁻¹ • (f (x + h) - f x)` as `h → 0⁺`.  The one-sided version of Mathlib's
`HasDerivAt.tendsto_slope_zero_right`. -/
@[blueprint "lem:hasDerivWithinAt-tendsto-slope-zero-right"
  (title := "Forward difference quotients of a right-differentiable function")
  (latexEnv := "lemma")
  (statement := /-- If $f : \mathbb{R} \to E$ has right derivative $f'$ at $x$, then
    $h^{-1} (f(x+h) - f(x)) \to f'$ as $h \to 0^{+}$. -/)]
theorem HasDerivWithinAt.tendsto_slope_zero_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {f' : E} {x : ℝ} (hf : HasDerivWithinAt f f' (Ici x) x) :
    Tendsto (fun h => h⁻¹ • (f (x + h) - f x)) (𝓝[>] 0) (𝓝 f') := by
  have h_shift : Tendsto (fun h => x + h) (𝓝[>] 0) (𝓝[Ici x \ {x}] x) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto' 0 x (add_zero x)
      ).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun h (hh : 0 < h) => ⟨by simp [hh.le], by simp [hh.ne']⟩⟩
  simpa [Function.comp_def, slope_def_module] using
    (hasDerivWithinAt_iff_tendsto_slope.1 hf).comp h_shift

/-- A left derivative at `x` is the limit of the difference quotients
`h⁻¹ • (f (x + h) - f x)` as `h → 0⁻`.  The one-sided version of Mathlib's
`HasDerivAt.tendsto_slope_zero_left`. -/
@[blueprint "lem:hasDerivWithinAt-tendsto-slope-zero-left"
  (title := "Backward difference quotients of a left-differentiable function")
  (latexEnv := "lemma")
  (statement := /-- If $f : \mathbb{R} \to E$ has left derivative $f'$ at $x$, then
    $h^{-1} (f(x+h) - f(x)) \to f'$ as $h \to 0^{-}$. -/)]
theorem HasDerivWithinAt.tendsto_slope_zero_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {f' : E} {x : ℝ} (hf : HasDerivWithinAt f f' (Iic x) x) :
    Tendsto (fun h => h⁻¹ • (f (x + h) - f x)) (𝓝[<] 0) (𝓝 f') := by
  have h_shift : Tendsto (fun h => x + h) (𝓝[<] 0) (𝓝[Iic x \ {x}] x) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto' 0 x (add_zero x)
      ).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun h (hh : h < 0) => ⟨by simp [hh.le], by simp [hh.ne]⟩⟩
  simpa [Function.comp_def, slope_def_module] using
    (hasDerivWithinAt_iff_tendsto_slope.1 hf).comp h_shift

/-- If `f` has a right derivative `L` at `t`, then `D⁺ f t = L`. -/
@[blueprint "lem:diniDerivRight-of-hasDerivWithinAt"
  (title := "Dini derivative of a differentiable function")
  (latexEnv := "lemma")
  (statement := /-- If $f$ has right derivative $L$ at $t$, then $D^{+}f(t) = L$: the Dini
    derivative agrees with the classical one wherever the latter exists. -/)]
theorem diniDerivRight_of_hasDerivWithinAt {f : ℝ → ℝ} {t L : ℝ}
    (hf : HasDerivWithinAt f L (Ici t) t) : D⁺ f t = L :=
  ((continuous_coe_real_ereal.tendsto L).comp
    (by simpa [div_eq_inv_mul] using hf.tendsto_slope_zero_right)).limsup_eq

/-! ### Upper bounds -/

/-- `D⁺ f t ≤ L` if and only if, for every `ε > 0`, the forward difference quotient
`(f (t + h) - f t) / h` is eventually at most `L + ε` as `h → 0⁺`. -/
@[blueprint "lem:diniDerivRight-le-iff"
  (title := "Upper bound on the Dini derivative")
  (latexEnv := "lemma")
  (statement := /-- $D^{+}f(t) \le L$ if and only if for every $\varepsilon > 0$ the quotient
    $\frac{f(t+h)-f(t)}{h}$ is eventually at most $L + \varepsilon$ as $h \to 0^{+}$. -/)]
theorem diniDerivRight_le_iff {f : ℝ → ℝ} {t L : ℝ} :
    D⁺ f t ≤ L ↔ ∀ ε > 0, ∀ᶠ h in 𝓝[>] 0, (f (t + h) - f t) / h ≤ L + ε := by
  rw [diniDerivRight, limsup_le_iff]
  constructor
  · intro h ε hε
    filter_upwards [h (L + ε : ℝ) (EReal.coe_lt_coe_iff.2 (by linarith))] with x hx
    exact (EReal.coe_lt_coe_iff.1 hx).le
  · intro h y hy
    induction y using EReal.rec with
    | bot => exact absurd hy (not_lt_bot)
    | coe r =>
      filter_upwards [h ((r - L) / 2) (by linarith [EReal.coe_lt_coe_iff.1 hy])] with x hx
      exact EReal.coe_lt_coe_iff.2 (by linarith [EReal.coe_lt_coe_iff.1 hy])
    | top => exact Eventually.of_forall fun _ => EReal.coe_lt_top _

/-- **The norm grows no faster than the velocity.**  If `x` has right derivative `v` at `t` and
`f` changes no faster than `‖x‖` does, `f s - f t ≤ ‖x s - x t‖`, then `D⁺ f t ≤ ‖v‖`.  Both
`f = ‖x‖` and `f = -‖x‖` qualify. -/
@[blueprint "lem:diniDerivRight-le-norm-of-hasDerivWithinAt"
  (title := "Dini derivative of a norm")
  (latexEnv := "lemma")
  (statement := /-- If $x$ has right derivative $v$ at $t$ and $f(s) - f(t) \le \|x(s) - x(t)\|$
    for all $s$, then $D^{+}f(t) \le \|v\|$; in particular for $f = \pm\|x\|$. -/)
  (proof := /-- For $h > 0$ the forward quotient of $f$ is at most
    $\|h^{-1}(x(t + h) - x(t))\|$, which tends to $\|v\|$. -/)]
theorem diniDerivRight_le_norm_of_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → ℝ} {x : ℝ → E} {v : E} {t : ℝ}
    (hx : HasDerivWithinAt x v (Ici t) t) (hf : ∀ s, f s - f t ≤ ‖x s - x t‖) :
    D⁺ f t ≤ (‖v‖ : ℝ) := by
  rw [diniDerivRight_le_iff]
  intro ε hε
  filter_upwards [hx.tendsto_slope_zero_right.norm.eventually
      (gt_mem_nhds (lt_add_of_pos_right ‖v‖ hε)), self_mem_nhdsWithin] with h hh (hpos : 0 < h)
  calc (f (t + h) - f t) / h
      ≤ ‖x (t + h) - x t‖ / h := div_le_div_of_nonneg_right (hf _) hpos.le
    _ = ‖h⁻¹ • (x (t + h) - x t)‖ := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_eq_div]
    _ ≤ ‖v‖ + ε := hh.le

/-- **Monotonicity.**  If `f` and `g` agree at `a` and `f ≤ g` just to the right of `a`, then
`D⁺ f a ≤ D⁺ g a`. -/
@[blueprint "lem:diniDerivRight-mono"
  (title := "Monotonicity of the Dini derivative")
  (latexEnv := "lemma")
  (statement := /-- If $f(a) = g(a)$ and $f \le g$ on a right neighbourhood of $a$, then
    $D^{+}f(a) \le D^{+}g(a)$. -/)
  (proof := /-- The forward quotients of $f$ at $a$ are eventually below those of $g$, and
    $\limsup$ is monotone. -/)]
theorem diniDerivRight_mono {f g : ℝ → ℝ} {a : ℝ} (h_eq : f a = g a)
    (h_le : ∀ᶠ x in 𝓝[>] a, f x ≤ g x) : D⁺ f a ≤ D⁺ g a := by
  refine limsup_le_limsup ?_
  have h_shift : Tendsto (a + ·) (𝓝[>] 0) (𝓝[>] a) := by
    unfold Tendsto; rw [Filter.map_add_left_nhdsGT, add_zero]
  filter_upwards [h_shift.eventually h_le, self_mem_nhdsWithin] with h hh (h_pos : 0 < h)
  rw [h_eq]
  exact EReal.coe_le_coe_iff.2 (div_le_div_of_nonneg_right (by linarith) h_pos.le)

/-- **Right derivatives are monotone at a point of contact.**  If `f` and `g` agree at `a`,
`f ≤ g` just to the right of `a`, and both have right derivatives at `a`, then `f' ≤ g'`. -/
@[blueprint "lem:hasDerivWithinAt-le-of-le-of-eq"
  (title := "Monotonicity of the right derivative")
  (latexEnv := "lemma")
  (statement := /-- If $f(a) = g(a)$, $f \le g$ on a right neighbourhood of $a$, and $f$, $g$
    have right derivatives $f'$, $g'$ at $a$, then $f' \le g'$. -/)
  (proof := /-- Both right derivatives are Dini derivatives
    (\cref{lem:diniDerivRight-of-hasDerivWithinAt}); apply \cref{lem:diniDerivRight-mono}. -/)]
theorem HasDerivWithinAt.le_of_le_of_eq {f g : ℝ → ℝ} {f' g' a : ℝ}
    (hf : HasDerivWithinAt f f' (Ioi a) a) (hg : HasDerivWithinAt g g' (Ioi a) a)
    (h_eq : f a = g a) (h_le : ∀ᶠ x in 𝓝[>] a, f x ≤ g x) : f' ≤ g' := by
  have h := diniDerivRight_mono h_eq h_le
  rwa [diniDerivRight_of_hasDerivWithinAt (hasDerivWithinAt_Ioi_iff_Ici.1 hf),
    diniDerivRight_of_hasDerivWithinAt (hasDerivWithinAt_Ioi_iff_Ici.1 hg),
    EReal.coe_le_coe_iff] at h

/-! ### Grönwall's inequality in Dini form -/

/-- **Grönwall's inequality, Dini form.**  If `v` is continuous on `[a, b]` and `D⁺ v ≤ K v` on
`[a, b)`, then `v(t) ≤ v(a) e^{K (t - a)}`.  A wrapper of Mathlib's
`le_gronwallBound_of_liminf_deriv_right_le`. -/
@[blueprint "thm:le-mul-exp-of-diniDerivRight-le"
  (title := "Grönwall's inequality, Dini form")
  (statement := /-- Let $v$ be continuous on $[a, b]$ with $D^{+} v(t) \le K\, v(t)$ for
    $t \in [a, b)$.  Then $v(t) \le v(a)\, e^{K (t - a)}$ on $[a, b]$. -/)]
theorem le_mul_exp_of_diniDerivRight_le {v : ℝ → ℝ} {K a b : ℝ} (hv : ContinuousOn v (Icc a b))
    (hD : ∀ t ∈ Ico a b, D⁺ v t ≤ (K * v t : ℝ)) :
    ∀ t ∈ Icc a b, v t ≤ v a * Real.exp (K * (t - a)) := by
  simpa [gronwallBound_ε0] using le_gronwallBound_of_liminf_deriv_right_le (f' := fun t => K * v t)
    (ε := 0) hv (fun t ht r hr => by
      -- Pull the quotient bound in `h` back to `z = t + h`.
      have h_shift : Tendsto (fun z => z - t) (𝓝[>] t) (𝓝[>] 0) := by
        unfold Tendsto
        simp only [sub_eq_add_neg]
        rw [Filter.map_add_right_nhdsGT, add_neg_cancel]
      refine (h_shift.eventually (diniDerivRight_le_iff.1 (hD t ht) ((r - K * v t) / 2)
        (by linarith))).frequently.mono fun z hz => ?_
      rw [add_sub_cancel] at hz
      rw [← div_eq_inv_mul]
      linarith)
    le_rfl (fun _ _ => by simp)

/-- **Dini derivative from a dissipation inequality.**  If `f(z) + ∫_r^z g ≤ f(r)` for `z` just
to the right of `r` and `g` is continuous on `[r, ∞)`, then `D⁺ f(r) ≤ -g(r)`. -/
@[blueprint "lem:diniDerivRight-le-of-add-integral-le"
  (title := "Dini derivative from a dissipation inequality")
  (latexEnv := "lemma")
  (statement := /-- If $g$ is continuous on $[r, \infty)$ and
    $f(z) + \int_r^z g \le f(r)$ for $z$ in a right neighbourhood of $r$, then
    $D^{+} f(r) \le -g(r)$. -/)
  (proof := /-- $\frac{f(r+h) - f(r)}{h} \le -\frac1h \int_r^{r+h} g \to -g(r)$. -/)]
theorem diniDerivRight_le_of_add_integral_le {f g : ℝ → ℝ} {r : ℝ} (hg : ContinuousOn g (Ici r))
    (hf : ∀ᶠ z in 𝓝[>] r, f z + ∫ u in r..z, g u ≤ f r) : D⁺ f r ≤ (-g r : ℝ) := by
  refine diniDerivRight_le_iff.2 fun ε hε => ?_
  -- The average of `g` over `[r, r + h]` tends to `g(r)`.
  have h_avg := (intervalIntegral.integral_hasDerivWithinAt_right (s := Ici r) (t := Ioi r)
    IntervalIntegrable.refl ((hg.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
      measurableSet_Ioi r) ((hg r self_mem_Ici).mono Ioi_subset_Ici_self)).tendsto_slope_zero_right
  have h_shift : Tendsto (r + ·) (𝓝[>] 0) (𝓝[>] r) := by
    unfold Tendsto; rw [Filter.map_add_left_nhdsGT, add_zero]
  filter_upwards [h_avg.eventually (eventually_gt_nhds (by linarith : g r - ε < g r)),
    h_shift.eventually hf, self_mem_nhdsWithin] with h hh_avg hh_f (hh : 0 < h)
  simp only [intervalIntegral.integral_same, sub_zero, smul_eq_mul] at hh_avg
  rw [inv_mul_eq_div] at hh_avg
  calc (f (r + h) - f r) / h ≤ -(∫ u in r..r + h, g u) / h := by gcongr; linarith
    _ = -((∫ u in r..r + h, g u) / h) := neg_div _ _
    _ ≤ -g r + ε := by linarith


/-- **Promotion Lemma, almost-everywhere promotion**: if `m` is locally Lipschitz on `[t₀, T)`,
`c` is continuous there, and `ṁ ≤ c` at almost every `t ∈ [t₀, T)`, then `D⁺ m ≤ c` at every
`t ∈ [t₀, T)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.42 (i). -/
@[blueprint "ctds:lemma:promotion:i"
  (title := "Promotion Lemma: almost-everywhere promotion")
  (latexEnv := "lemma")
  (statement := /-- Let $t_0 < T$, let $m$ be locally Lipschitz on $[t_0, T)$ and $c$ continuous
    on $[t_0, T)$.  If $\dot m(t) \le c(t)$ at almost every $t \in [t_0, T)$, then
    $D^{+} m(t) \le c(t)$ (\cref{ctds:def:Dini-derivatives}) for every $t \in [t_0, T)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~3.42~(i). -/)
  (proof := /-- A locally Lipschitz function is absolutely continuous on every compact
    interval, so for $t \in [t_0, T)$ and $0 < h < T - t$,
    $m(t + h) - m(t) = \int_t^{t + h} \dot m(s)\,\mathrm{d}s \le \int_t^{t + h} c(s)\,
    \mathrm{d}s$.  Dividing by $h$, the mean value of the continuous $c$ over $[t, t + h]$
    tends to $c(t)$ as $h \to 0^{+}$, so $D^{+} m(t) \le c(t)$
    (\cref{lem:diniDerivRight-le-of-add-integral-le}, applied to a continuous extension of $c$
    from $[t, (t + T)/2]$ to $[t, \infty)$, which agrees with $c$ near $t$). -/)]
theorem LocallyLipschitzOn.diniDerivRight_le_of_ae_deriv_le {m c : ℝ → ℝ} {t₀ T : ℝ}
    (hm : LocallyLipschitzOn (Ico t₀ T) m)
    (hc : ContinuousOn c (Ico t₀ T))
    (hle : ∀ᵐ t, t ∈ Ico t₀ T → deriv m t ≤ c t) :
    ∀ t ∈ Ico t₀ T, D⁺ m t ≤ (c t : ℝ) := by
  intro t ht
  -- Work on `[t, s]`, `s = (t + T) / 2`, where `m` is Lipschitz.
  set s := (t + T) / 2 with hs
  have hts : t < s := by linarith [ht.2]
  have hsub : Icc t s ⊆ Ico t₀ T := Icc_subset_Ico ht.1 (by linarith [ht.2])
  obtain ⟨K, hK⟩ := (hm.mono hsub).exists_lipschitzOnWith_of_compact isCompact_Icc
  -- `c̄`: the continuous extension of `c` from `[t, s]` to `ℝ`, constant outside.
  set cbar : ℝ → ℝ := fun u => c (projIcc t s hts.le u)
  have hcbar : Continuous cbar := hc.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun u => hsub (projIcc t s hts.le u).2
  have hcbar_eq : EqOn cbar c (Icc t s) := fun u hu => by simp [cbar, projIcc_of_mem _ hu]
  have h := diniDerivRight_le_of_add_integral_le (f := m) (g := fun u => -cbar u) (r := t)
    hcbar.neg.continuousOn ?_
  · simpa [cbar, projIcc_left] using h
  -- `m(z) - m(t) ≤ ∫_t^z c̄` for `z ∈ (t, s]`, by the fundamental theorem of calculus.
  filter_upwards [Ioc_mem_nhdsGT hts] with z hz
  have hac : AbsolutelyContinuousOnInterval m t z := (hK.mono (by
    rw [uIcc_of_le hz.1.le]; exact Icc_subset_Icc_right hz.2)).absolutelyContinuousOnInterval
  have h_int := hac.sub_le_integral_of_deriv_le hz.1.le (hcbar.intervalIntegrable t z)
    (hle.mono fun u hu hmem => (hu (hsub ⟨hmem.1.le, hmem.2.le.trans hz.2⟩)).trans_eq
      (hcbar_eq ⟨hmem.1.le, hmem.2.le.trans hz.2⟩).symm)
  rw [intervalIntegral.integral_neg]
  linarith

/-- **Promotion Lemma, almost-everywhere promotion on a half-line**: if `m` is locally
Lipschitz on `[t₀, ∞)`, `c` is continuous there, and `ṁ ≤ c` at almost every `t ≥ t₀`, then
`D⁺ m ≤ c` at every `t ≥ t₀`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.42 (i). -/
@[blueprint "ctds:lemma:promotion:i:half-line"
  (title := "Promotion Lemma: almost-everywhere promotion on a half-line")
  (latexEnv := "lemma")
  (statement := /-- Let $m$ be locally Lipschitz on $[t_0, \infty)$ and $c$ continuous on
    $[t_0, \infty)$.  If $\dot m(t) \le c(t)$ at almost every $t \ge t_0$, then
    $D^{+} m(t) \le c(t)$ (\cref{ctds:def:Dini-derivatives}) for every $t \ge t_0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~3.42~(i). -/)
  (proof := /-- Given $t \ge t_0$, apply \cref{ctds:lemma:promotion:i} on $[t_0, t + 1)$. -/)]
theorem LocallyLipschitzOn.diniDerivRight_le_of_ae_deriv_le_Ici {m c : ℝ → ℝ} {t₀ : ℝ}
    (hm : LocallyLipschitzOn (Ici t₀) m)
    (hc : ContinuousOn c (Ici t₀))
    (hle : ∀ᵐ t, t ∈ Ici t₀ → deriv m t ≤ c t) :
    ∀ t ∈ Ici t₀, D⁺ m t ≤ (c t : ℝ) := fun t ht =>
  (hm.mono Ico_subset_Ici_self).diniDerivRight_le_of_ae_deriv_le (hc.mono Ico_subset_Ici_self)
    (hle.mono fun _ hu hmem => hu hmem.1) t ⟨ht, lt_add_one t⟩

/-- **Promotion Lemma, quadratic-to-linear promotion**: if `m ≥ 0` is locally Lipschitz on
`[t₀, T)`, `a` and `b ≥ 0` are continuous there, and `m D⁺ m ≤ a m² + b m` at almost every
`t ∈ [t₀, T)`, then `D⁺ m ≤ a m + b` at every `t ∈ [t₀, T)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.42 (ii). -/
@[blueprint "ctds:lemma:promotion:ii"
  (title := "Promotion Lemma: quadratic-to-linear promotion")
  (latexEnv := "lemma")
  (statement := /-- Let $t_0 < T$, let $m \ge 0$ be locally Lipschitz on $[t_0, T)$, and let
    $a$ and $b \ge 0$ be continuous on $[t_0, T)$.  If
    \[ m(t)\, D^{+} m(t) \le a(t)\, m(t)^2 + b(t)\, m(t) \]
    at almost every $t \in [t_0, T)$ (\cref{ctds:def:Dini-derivatives}), then
    $D^{+} m(t) \le a(t)\, m(t) + b(t)$ for every $t \in [t_0, T)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~3.42~(ii). -/)
  (proof := /-- At almost every $t \in (t_0, T)$, $m$ is differentiable (Rademacher's theorem),
    so $D^{+} m(t) = \dot m(t)$ (\cref{ctds:lemma:Dini-properties:i}), and the hypothesis holds.
    At such a $t$: if $m(t) > 0$, dividing by $m(t)$ gives $\dot m(t) \le a(t) m(t) + b(t)$;
    if $m(t) = 0$, the nonnegative $m$ has a minimum at the interior point $t$, so
    $\dot m(t) = 0 \le b(t) = a(t) m(t) + b(t)$.  Hence $\dot m \le a m + b$ almost everywhere,
    with $a m + b$ continuous, and \cref{ctds:lemma:promotion:i} promotes the bound to every
    $t \in [t_0, T)$. -/)]
theorem LocallyLipschitzOn.diniDerivRight_le_of_ae_mul_diniDerivRight_le {m a b : ℝ → ℝ}
    {t₀ T : ℝ}
    (hm : LocallyLipschitzOn (Ico t₀ T) m)
    (hm₀ : ∀ t ∈ Ico t₀ T, 0 ≤ m t)
    (ha : ContinuousOn a (Ico t₀ T))
    (hb : ContinuousOn b (Ico t₀ T))
    (hb₀ : ∀ t ∈ Ico t₀ T, 0 ≤ b t)
    (hle : ∀ᵐ t, t ∈ Ico t₀ T → (m t : EReal) * D⁺ m t ≤ (a t * m t ^ 2 + b t * m t : ℝ)) :
    ∀ t ∈ Ico t₀ T, D⁺ m t ≤ (a t * m t + b t : ℝ) := by
  -- `ṁ ≤ a m + b` almost everywhere on `[t₀, T)`; then promote it.
  refine hm.diniDerivRight_le_of_ae_deriv_le ((ha.mul hm.continuousOn).add hb) ?_
  -- `m` is differentiable at almost every point of `(t₀, T)`: it is absolutely continuous on
  -- every compact interval inside.
  have h_diff : ∀ᵐ t, t ∈ interior (Ico t₀ T) → DifferentiableAt ℝ m t :=
    ae_mem_interior_imp_of_forall_Icc_subset fun c d hcd hsub => by
      obtain ⟨K, hK⟩ := (hm.mono hsub).exists_lipschitzOnWith_of_compact isCompact_Icc
      rw [← uIcc_of_le hcd.le] at hK
      exact hK.absolutelyContinuousOnInterval.ae_differentiableAt.mono fun u hu hmem =>
        hu (Icc_subset_uIcc (Ioo_subset_Icc_self hmem))
  rw [interior_Ico] at h_diff
  filter_upwards [hle, h_diff,
    MeasureTheory.compl_mem_ae_iff.2 (MeasureTheory.measure_singleton t₀)]
    with u hu hdu (hne : u ≠ t₀) hmem
  have hIoo : u ∈ Ioo t₀ T := ⟨lt_of_le_of_ne hmem.1 (Ne.symm hne), hmem.2⟩
  have hd := (hdu hIoo).hasDerivAt
  have hmul : m u * deriv m u ≤ a u * m u ^ 2 + b u * m u := by
    have h := hu hmem
    rwa [diniDerivRight_of_hasDerivWithinAt hd.hasDerivWithinAt, ← EReal.coe_mul,
      EReal.coe_le_coe_iff] at h
  rcases (hm₀ u hmem).lt_or_eq with hpos | hzero
  · -- `m(u) > 0`: divide by `m(u)`.
    exact le_of_mul_le_mul_left (hmul.trans_eq (by ring)) hpos
  · -- `m(u) = 0`: the nonnegative `m` has a minimum at the interior point `u`, so `ṁ(u) = 0`.
    have hmin : IsLocalMin m u := by
      filter_upwards [Ioo_mem_nhds hIoo.1 hIoo.2] with v hv
      rw [← hzero]
      exact hm₀ v (Ioo_subset_Ico_self hv)
    rw [hmin.hasDerivAt_eq_zero hd, ← hzero, mul_zero, zero_add]
    exact hb₀ u hmem

/-- **Promotion Lemma, quadratic-to-linear promotion on a half-line**: if `m ≥ 0` is locally
Lipschitz on `[t₀, ∞)`, `a` and `b ≥ 0` are continuous there, and `m D⁺ m ≤ a m² + b m` at
almost every `t ≥ t₀`, then `D⁺ m ≤ a m + b` at every `t ≥ t₀`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.42 (ii). -/
@[blueprint "ctds:lemma:promotion:ii:half-line"
  (title := "Promotion Lemma: quadratic-to-linear promotion on a half-line")
  (latexEnv := "lemma")
  (statement := /-- Let $m \ge 0$ be locally Lipschitz on $[t_0, \infty)$, and let $a$ and
    $b \ge 0$ be continuous on $[t_0, \infty)$.  If
    \[ m(t)\, D^{+} m(t) \le a(t)\, m(t)^2 + b(t)\, m(t) \]
    at almost every $t \ge t_0$ (\cref{ctds:def:Dini-derivatives}), then
    $D^{+} m(t) \le a(t)\, m(t) + b(t)$ for every $t \ge t_0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~3.42~(ii). -/)
  (proof := /-- Given $t \ge t_0$, apply \cref{ctds:lemma:promotion:ii} on $[t_0, t + 1)$. -/)]
theorem LocallyLipschitzOn.diniDerivRight_le_of_ae_mul_diniDerivRight_le_Ici {m a b : ℝ → ℝ}
    {t₀ : ℝ}
    (hm : LocallyLipschitzOn (Ici t₀) m)
    (hm₀ : ∀ t ∈ Ici t₀, 0 ≤ m t)
    (ha : ContinuousOn a (Ici t₀))
    (hb : ContinuousOn b (Ici t₀))
    (hb₀ : ∀ t ∈ Ici t₀, 0 ≤ b t)
    (hle : ∀ᵐ t, t ∈ Ici t₀ → (m t : EReal) * D⁺ m t ≤ (a t * m t ^ 2 + b t * m t : ℝ)) :
    ∀ t ∈ Ici t₀, D⁺ m t ≤ (a t * m t + b t : ℝ) := fun t ht =>
  (hm.mono Ico_subset_Ici_self).diniDerivRight_le_of_ae_mul_diniDerivRight_le
    (fun u hu => hm₀ u hu.1) (ha.mono Ico_subset_Ici_self) (hb.mono Ico_subset_Ici_self)
    (fun u hu => hb₀ u hu.1) (hle.mono fun _ hu hmem => hu hmem.1) t ⟨ht, lt_add_one t⟩

/-! ### Properties of the upper Dini derivatives -/

/-- **Dini derivatives of a differentiable function**: both are its derivative.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 2.3(i). -/
@[blueprint "ctds:lemma:Dini-properties:i"
  (title := "Dini derivatives of a differentiable function")
  (latexEnv := "lemma")
  (statement := /-- If $f$ is differentiable at $t$ with derivative $f'$, then
    $D^{+} f(t) = D^{-} f(t) = f'$ (\cref{ctds:def:Dini-derivatives}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~2.3(i). -/)
  (proof := /-- The forward quotients tend to $f'$
    (\cref{lem:hasDerivWithinAt-tendsto-slope-zero-right}), and so do the backward ones
    (\cref{lem:hasDerivWithinAt-tendsto-slope-zero-left}); the $\limsup$ of a convergent function
    is its limit.  The right half is \cref{lem:diniDerivRight-of-hasDerivWithinAt}. -/)]
theorem HasDerivAt.diniDeriv_eq {f : ℝ → ℝ} {f' t : ℝ}
    (hf : HasDerivAt f f' t) :
    D⁺ f t = f' ∧ D⁻ f t = f' :=
  ⟨diniDerivRight_of_hasDerivWithinAt hf.hasDerivWithinAt,
    ((continuous_coe_real_ereal.tendsto f').comp
      (by simpa [div_eq_inv_mul] using hf.hasDerivWithinAt.tendsto_slope_zero_left)).limsup_eq⟩

/-- **A function with nonpositive Dini derivative is nonincreasing**: if `f` is continuous on
`(a, b)` and either `D⁺ f ≤ 0` or `D⁻ f ≤ 0` at every point of `(a, b)`, then `f` is
nonincreasing on `(a, b)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 2.3(ii). -/
@[blueprint "ctds:lemma:Dini-properties:ii"
  (title := "Nonpositive Dini derivative implies nonincreasing")
  (latexEnv := "lemma")
  (statement := /-- Let $f$ be continuous on $(a, b)$.  If either $D^{+} f(t) \le 0$ for all
    $t \in (a, b)$ or $D^{-} f(t) \le 0$ for all $t \in (a, b)$
    (\cref{ctds:def:Dini-derivatives}), then $f$ is nonincreasing on $(a, b)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~2.3(ii). -/)
  (proof := /-- Case $D^{+} f \le 0$: on each $[x, y] \subset (a, b)$, Grönwall's inequality in
    Dini form with $K = 0$ (\cref{thm:le-mul-exp-of-diniDerivRight-le}) gives $f(y) \le f(x)$.
    Case $D^{-} f \le 0$: $g(s) = -f(-s)$ is continuous on $(-b, -a)$ with
    $D^{+} g(s) = D^{-} f(-s) \le 0$ (\cref{lem:diniDerivLeft-eq-diniDerivRight}), so $g$ is
    nonincreasing by the first case, which says that $f$ is nonincreasing. -/)]
theorem antitoneOn_of_diniDeriv_nonpos {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Ioo a b))
    (hD : (∀ t ∈ Ioo a b, D⁺ f t ≤ 0) ∨ (∀ t ∈ Ioo a b, D⁻ f t ≤ 0)) :
    AntitoneOn f (Ioo a b) := by
  -- Case `D⁺ ≤ 0`, for any function and interval: Grönwall with `K = 0` on each `[x, y]`.
  have h_right {g : ℝ → ℝ} {c d : ℝ} (hg : ContinuousOn g (Ioo c d))
      (hD : ∀ t ∈ Ioo c d, D⁺ g t ≤ 0) : AntitoneOn g (Ioo c d) := by
    intro x hx y hy hxy
    simpa using le_mul_exp_of_diniDerivRight_le (K := 0) (hg.mono (Icc_subset_Ioo hx.1 hy.2))
      (fun t ht => by simpa using hD t ⟨hx.1.trans_le ht.1, ht.2.trans hy.2⟩) y ⟨hxy, le_rfl⟩
  rcases hD with hD | hD
  · exact h_right hf hD
  -- Case `D⁻ ≤ 0`: the reflection `g(s) = -f(-s)` has `D⁺ g ≤ 0` on `(-b, -a)`.
  have hg : AntitoneOn (fun s => -f (-s)) (Ioo (-b) (-a)) :=
    h_right ((hf.comp continuousOn_neg
        fun s (hs : s ∈ Ioo (-b) (-a)) => ⟨lt_neg.1 hs.2, neg_lt.1 hs.1⟩).neg)
      fun s hs => by
        simpa [diniDerivLeft_eq_diniDerivRight] using hD (-s) ⟨lt_neg.1 hs.2, neg_lt.1 hs.1⟩
  intro x hx y hy hxy
  simpa using hg ⟨neg_lt_neg hy.2, neg_lt_neg hy.1⟩ ⟨neg_lt_neg hx.2, neg_lt_neg hx.1⟩
    (neg_le_neg hxy)

/-- **Danskin's Lemma**: the Dini derivatives of a finite maximum `f_max(t) = max_i f_i(t)` of
functions differentiable at `t` are the largest and the smallest derivative among the active
indices `I(t) = {i | f_i(t) = f_max(t)}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 2.3(iii). -/
@[blueprint "ctds:lemma:Dini-properties:iii"
  (title := "Danskin's Lemma")
  (latexEnv := "lemma")
  (statement := /-- Let $f_1, \dots, f_m$ be differentiable at $t$, with derivatives
    $f_i'(t)$, and let $f_{\max}(s) = \max_i f_i(s)$ and
    $I(t) = \{i : f_i(t) = f_{\max}(t)\}$.  Then (\cref{ctds:def:Dini-derivatives})
    \[
      D^{+} f_{\max}(t) = \max_{i \in I(t)} f_i'(t), \qquad
      D^{-} f_{\max}(t) = \min_{i \in I(t)} f_i'(t).
    \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~2.3(iii). -/)
  (proof := /-- An inactive index satisfies $f_i < f_{\max}$ near $t$, by continuity, so near
    $t$ the maximum is over $I(t)$ only:
    $f_{\max}(t + h) - f_{\max}(t) = \max_{i \in I(t)} (f_i(t + h) - f_i(t))$.  Dividing by
    $h > 0$, the forward quotient of $f_{\max}$ is the maximum over $I(t)$ of the forward
    quotients of the $f_i$, which tends to $\max_{i \in I(t)} f_i'(t)$.  Dividing by $h < 0$
    turns the maximum into a minimum, so the backward quotient tends to
    $\min_{i \in I(t)} f_i'(t)$.  The $\limsup$ of a convergent function is its limit. -/)]
theorem diniDeriv_iSup_eq {ι : Type*} [Finite ι] [Nonempty ι] {f : ι → ℝ → ℝ} {f' : ι → ℝ}
    {t : ℝ}
    (hf : ∀ i, HasDerivAt (f i) (f' i) t) :
    D⁺ (fun s => ⨆ i, f i s) t = ⨆ i ∈ {i | f i t = ⨆ j, f j t}, ((f' i : ℝ) : EReal) ∧
      D⁻ (fun s => ⨆ i, f i s) t = ⨅ i ∈ {i | f i t = ⨆ j, f j t}, ((f' i : ℝ) : EReal) := by
  classical
  cases nonempty_fintype ι
  -- `I`: the indices active at `t`.
  set I : Finset ι := Finset.univ.filter fun i => f i t = ⨆ j, f j t
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := fun i => f i t)
  have hi₀I : i₀ ∈ I := by simpa [I] using hi₀
  have hI : I.Nonempty := ⟨i₀, hi₀I⟩
  -- Near `t` the maximum is over `I` only: an inactive `f j` stays below `f i₀`, by continuity.
  have h_max : ∀ᶠ h in 𝓝 (0 : ℝ),
      (⨆ j, f j (t + h)) - ⨆ j, f j t = I.sup' hI fun i => f i (t + h) - f i t := by
    have h_cont (i : ι) : Tendsto (fun h => f i (t + h)) (𝓝 0) (𝓝 (f i t)) := by
      simpa [Function.comp_def] using ((hf i).continuousAt.comp_of_eq (x := 0)
        (continuous_const.add continuous_id).continuousAt (add_zero t)).tendsto
    have h_below : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ j ∉ I, f j (t + h) < f i₀ (t + h) := by
      refine eventually_all.2 fun j => ?_
      by_cases hj : j ∈ I
      · exact Eventually.of_forall fun _ h => absurd hj h
      have hlt : f j t < f i₀ t :=
        (hi₀ ▸ le_ciSup (Set.finite_range _).bddAbove j).lt_of_ne (by simpa [I, hi₀] using hj)
      filter_upwards [((h_cont j).sub (h_cont i₀)).eventually (gt_mem_nhds (sub_neg.2 hlt))]
        with h hh _ using sub_neg.1 hh
    filter_upwards [h_below] with h hh
    have h_eq : (⨆ j, f j (t + h)) = I.sup' hI fun i => f i (t + h) :=
      le_antisymm
        (ciSup_le fun j => if hj : j ∈ I then Finset.le_sup' (fun i => f i (t + h)) hj
          else (hh j hj).le.trans (Finset.le_sup' (fun i => f i (t + h)) hi₀I))
        (Finset.sup'_le _ _ fun i _ =>
          le_ciSup (f := fun j => f j (t + h)) (Set.finite_range _).bddAbove i)
    rw [h_eq, Finset.apply_sup'_eq_sup'_comp hI (· - ⨆ j, f j t)
      fun x y => (max_sub_sub_right x y _).symm]
    exact Finset.sup'_congr hI rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]; rfl
  constructor
  · -- The forward quotients tend to `max_{i ∈ I} f_i'`.
    have h_lim : Tendsto (fun h => ((⨆ j, f j (t + h)) - ⨆ j, f j t) / h) (𝓝[>] 0)
        (𝓝 (I.sup' hI f')) := by
      refine (Tendsto.finset_sup'_nhds_apply (f := fun i h => (f i (t + h) - f i t) / h) hI
        fun i _ => by simpa only [smul_eq_mul, ← div_eq_inv_mul]
          using (hf i).tendsto_slope_zero_right).congr' ?_
      filter_upwards [nhdsWithin_le_nhds h_max, self_mem_nhdsWithin] with h hh (hpos : 0 < h)
      rw [hh, Finset.sup'_div₀ hpos.le]
    refine ((continuous_coe_real_ereal.tendsto _).comp h_lim).limsup_eq.trans ?_
    rw [Finset.apply_sup'_eq_sup'_comp hI _ fun x y => EReal.coe_strictMono.monotone.map_max,
      Finset.sup'_eq_sup, Finset.sup_eq_iSup]
    simp [I]
  · -- The backward quotients tend to `min_{i ∈ I} f_i'`.
    have h_lim : Tendsto (fun h => ((⨆ j, f j (t + h)) - ⨆ j, f j t) / h) (𝓝[<] 0)
        (𝓝 (I.inf' hI f')) := by
      refine (Tendsto.finset_inf'_nhds_apply (f := fun i h => (f i (t + h) - f i t) / h) hI
        fun i _ => by simpa only [smul_eq_mul, ← div_eq_inv_mul]
          using (hf i).tendsto_slope_zero_left).congr' ?_
      filter_upwards [nhdsWithin_le_nhds h_max, self_mem_nhdsWithin] with h hh (hneg : h < 0)
      rw [hh]
      -- Dividing by `h < 0` turns the maximum into a minimum.
      obtain ⟨k, hk, hk_eq⟩ := I.exists_mem_eq_sup' hI fun i => f i (t + h) - f i t
      exact le_antisymm (hk_eq ▸ Finset.inf'_le _ hk) (Finset.le_inf' _ _ fun i hi =>
        div_le_div_of_nonpos_of_le hneg.le (Finset.le_sup' (fun i => f i (t + h) - f i t) hi))
    refine ((continuous_coe_real_ereal.tendsto _).comp h_lim).limsup_eq.trans ?_
    rw [Finset.apply_inf'_eq_inf'_comp hI _ fun x y => EReal.coe_strictMono.monotone.map_min,
      Finset.inf'_eq_inf, Finset.inf_eq_iInf]
    simp [I]

/-- **A finite maximum with nonpositive Dini derivative is nonincreasing.**

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 2.3(iv). -/
@[blueprint "ctds:lemma:Dini-properties:iv"
  (title := "Nonincreasing finite maxima")
  (latexEnv := "lemma")
  (statement := /-- Let $f_1, \dots, f_m$ be differentiable on $(a, b)$ and
    $f_{\max}(t) = \max_i f_i(t)$.  If $D^{+} f_{\max}(t) \le 0$ for all $t \in (a, b)$
    (\cref{ctds:def:Dini-derivatives}), then $f_{\max}$ is nonincreasing on $(a, b)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~2.3(iv). -/)
  (proof := /-- $f_{\max}$ is continuous on $(a, b)$, as a finite maximum of continuous
    functions; apply \cref{ctds:lemma:Dini-properties:ii}. -/)]
theorem antitoneOn_iSup_of_diniDerivRight_nonpos {ι : Type*} [Finite ι] {f : ι → ℝ → ℝ}
    {a b : ℝ}
    (hf : ∀ i, DifferentiableOn ℝ (f i) (Ioo a b))
    (hD : ∀ t ∈ Ioo a b, D⁺ (fun s => ⨆ i, f i s) t ≤ 0) :
    AntitoneOn (fun s => ⨆ i, f i s) (Ioo a b) := by
  refine antitoneOn_of_diniDeriv_nonpos ?_ (Or.inl hD)
  -- A finite maximum of continuous functions is continuous.
  cases nonempty_fintype ι
  rcases isEmpty_or_nonempty ι with _ | _
  · simpa using continuousOn_const
  · simpa only [← Finset.sup'_univ_eq_ciSup] using
      ContinuousOn.finset_sup'_apply Finset.univ_nonempty fun i _ => (hf i).continuousOn

/-! ### Lower semicontinuous functions and the sum rule -/

-- Port: `../predictiveCoding/Research/Foundations/DiniRates.lean`,
-- `antitoneOn_of_diniDerivRight_nonpos` (line 70); same statement, proof ports as-is.
/-- **A lower semicontinuous function with nonpositive Dini derivative is nonincreasing**: if `f`
is lower semicontinuous on `[a, b]` and `D⁺ f ≤ 0` on `[a, b)`, then `f` is nonincreasing on
`[a, b]`.  Continuity is not needed. -/
@[blueprint "lem:lowerSemicontinuousOn-antitoneOn-of-diniDerivRight-nonpos"
  (title := "Lower semicontinuous functions with nonpositive Dini derivative")
  (latexEnv := "lemma")
  (statement := /-- Let $f : \mathbb{R} \to \mathbb{R}$ be lower semicontinuous on $[a, b]$ with
    $D^{+} f(t) \le 0$ for all $t \in [a, b)$ (\cref{def:diniDerivRight}).  Then $f$ is
    nonincreasing on $[a, b]$. -/)
  (proof := /-- Fix $x \le y$ in $[a, b]$ and $\varepsilon > 0$, and let
    $g(t) = f(t) - \varepsilon (t - x)$; it suffices to show $g(y) \le g(x)$.  The set
    $T = \{t \in [x, y] : g(t) \le g(x)\}$ is closed in $[x, y]$ by lower semicontinuity of $g$,
    and contains $x$; let $s$ be its supremum, so $s \in T$.  If $s < y$, then
    $D^{+} g(s) = D^{+} f(s) - \varepsilon < 0$ (\cref{lem:diniDerivRight-le-iff}), so $g(t) < g(s)
    \le g(x)$ for $t$ slightly larger than $s$, which contradicts the maximality of $s$.  Hence
    $s = y$ and $f(y) \le f(x) + \varepsilon (y - x)$; let $\varepsilon \to 0$. -/)]
theorem LowerSemicontinuousOn.antitoneOn_of_diniDerivRight_nonpos {f : ℝ → ℝ} {a b : ℝ}
    (hf : LowerSemicontinuousOn f (Icc a b))
    (hD : ∀ t ∈ Ico a b, D⁺ f t ≤ 0) :
    AntitoneOn f (Icc a b) := by
  intro x hx y hy hxy
  -- for each `ε > 0`, `g = f - ε (· - x)` stays at most `g x` on `[x, y]`
  have key : ∀ ε > 0, f y ≤ f x + ε * (y - x) := fun ε hε => by
    set g : ℝ → ℝ := fun t => f t + -(ε * (t - x))
    have hg : LowerSemicontinuousOn g (Icc x y) :=
      (hf.mono (Icc_subset_Icc hx.1 hy.2)).add
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).neg.lowerSemicontinuousOn
    -- the sublevel set `{g ≤ g x}` is closed in `[x, y]`
    have hclosed : IsClosed (g ⁻¹' Iic (g x) ∩ Icc x y) := by
      obtain ⟨v, hv, hv'⟩ := lowerSemicontinuousOn_iff_preimage_Iic.1 hg (g x)
      rw [inter_comm, hv']
      exact isClosed_Icc.inter hv
    -- from each of its points in `[x, y)` it extends to the right, since `D⁺ f ≤ 0 < ε`
    have hgt : ∀ t ∈ g ⁻¹' Iic (g x) ∩ Ico x y, g ⁻¹' Iic (g x) ∈ 𝓝[>] t := by
      rintro t ⟨hts, ht⟩
      have hD0 : D⁺ f t ≤ ((0 : ℝ) : EReal) := by
        exact_mod_cast hD t ⟨hx.1.trans ht.1, ht.2.trans_le hy.2⟩
      have h_shift : Tendsto (fun z => z - t) (𝓝[>] t) (𝓝[>] 0) := by
        unfold Tendsto
        simp only [sub_eq_add_neg]
        rw [Filter.map_add_right_nhdsGT, add_neg_cancel]
      filter_upwards [h_shift.eventually (diniDerivRight_le_iff.1 hD0 ε hε),
        self_mem_nhdsWithin] with z hz (hzt : t < z)
      rw [add_sub_cancel, zero_add, div_le_iff₀ (sub_pos.2 hzt)] at hz
      have hts' : g t ≤ g x := hts
      change g z ≤ g x
      simp only [g] at hts' ⊢
      nlinarith
    have hy' := hclosed.Icc_subset_of_forall_mem_nhdsWithin (le_refl (g x)) hgt ⟨hxy, le_rfl⟩
    change g y ≤ g x at hy'
    simp only [g, sub_self, mul_zero, neg_zero, add_zero] at hy'
    linarith
  -- let `ε → 0`
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hpos : 0 < y - x + 1 := by linarith
  have := key (ε / (y - x + 1)) (div_pos hε hpos)
  have hfrac : ε / (y - x + 1) * (y - x) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    nlinarith
  linarith

-- Port: `../predictiveCoding/Research/Foundations/DiniRates.lean`, `diniDerivRight_add_le`
-- (line 164); same statement, proof ports as-is (`EReal.limsup_add_le`).
/-- **Sum rule** for the upper right Dini derivative: `D⁺(f + g) ≤ D⁺ f + D⁺ g`, unless the right
side is the undefined sum `+∞ + (-∞)`. -/
@[blueprint "lem:diniDerivRight-add-le"
  (title := "Sum rule for the Dini derivative")
  (latexEnv := "lemma")
  (statement := /-- Let $f, g : \mathbb{R} \to \mathbb{R}$ and $t \in \mathbb{R}$, and suppose
    that $D^{+} f(t) + D^{+} g(t)$ is not of the form $+\infty + (-\infty)$ or
    $-\infty + (+\infty)$ (\cref{def:diniDerivRight}).  Then
    $D^{+}(f + g)(t) \le D^{+} f(t) + D^{+} g(t)$. -/)
  (proof := /-- The forward quotient of $f + g$ is the sum of the forward quotients of $f$ and
    $g$, and the $\limsup$ of a sum is at most the sum of the $\limsup$s whenever that sum is
    defined. -/)]
theorem diniDerivRight_add_le {f g : ℝ → ℝ} {t : ℝ}
    (h : D⁺ f t ≠ ⊥ ∨ D⁺ g t ≠ ⊤)
    (h' : D⁺ f t ≠ ⊤ ∨ D⁺ g t ≠ ⊥) :
    D⁺ (f + g) t ≤ D⁺ f t + D⁺ g t := by
  -- the forward quotient of `f + g` is the sum of the forward quotients
  have hsplit : (fun h => ((((f + g) (t + h) - (f + g) t) / h : ℝ) : EReal)) =
      (fun h => (((f (t + h) - f t) / h : ℝ) : EReal)) +
        fun h => (((g (t + h) - g t) / h : ℝ) : EReal) := by
    funext h
    simp only [Pi.add_apply, ← EReal.coe_add]
    congr 1
    ring
  unfold diniDerivRight
  rw [hsplit]
  exact EReal.limsup_add_le h h'

-- Port: `../predictiveCoding/Research/Foundations/DiniRates.lean`,
-- `diniDerivRight_add_of_hasDerivWithinAt` (line 180); same statement, proof ports as-is.
/-- **Sum rule, equality case**: adding a function with right derivative `g'` at `t` adds `g'` to
the upper right Dini derivative. -/
@[blueprint "lem:diniDerivRight-add-of-hasDerivWithinAt"
  (title := "Sum rule with a differentiable summand")
  (latexEnv := "lemma")
  (statement := /-- Let $f, g : \mathbb{R} \to \mathbb{R}$ and let $g$ have right derivative
    $g'$ at $t$.  Then $D^{+}(f + g)(t) = D^{+} f(t) + g'$ (\cref{def:diniDerivRight}). -/)
  (proof := /-- $D^{+} g(t) = g'$ and $D^{+}(-g)(t) = -g'$
    (\cref{lem:diniDerivRight-of-hasDerivWithinAt}).  The sum rule
    (\cref{lem:diniDerivRight-add-le}) gives $D^{+}(f + g)(t) \le D^{+} f(t) + g'$, and, applied to
    $f = (f + g) + (-g)$, the reverse inequality. -/)]
theorem diniDerivRight_add_of_hasDerivWithinAt {f g : ℝ → ℝ} {g' t : ℝ}
    (hg : HasDerivWithinAt g g' (Ici t) t) :
    D⁺ (f + g) t = D⁺ f t + g' := by
  have hDg := diniDerivRight_of_hasDerivWithinAt hg
  have hDg' : D⁺ (-g) t = ((-g' : ℝ) : EReal) := diniDerivRight_of_hasDerivWithinAt hg.neg
  apply le_antisymm
  · rw [← hDg]
    exact diniDerivRight_add_le (.inr (hDg ▸ EReal.coe_ne_top _))
      (.inr (hDg ▸ EReal.coe_ne_bot _))
  · -- `f = (f + g) + (-g)`
    have h := diniDerivRight_add_le (f := f + g) (g := -g) (t := t)
      (.inr (hDg' ▸ EReal.coe_ne_top _)) (.inr (hDg' ▸ EReal.coe_ne_bot _))
    rw [show f + g + -g = f by ext; simp, hDg'] at h
    have := add_le_add_right h (g' : EReal)
    rw [add_comm (D⁺ (f + g) t), ← add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero,
      zero_add] at this
    rwa [add_comm]

end
