/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Architect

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
* `abs_sub_mul_symmetricSaturation` — `|r - a sat_δ(r)| = |r| - a min {|r|, δ}` for `a ≤ 1`.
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
