/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Count

public import Architect
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Integrals

Interval integrals: bounds, the derivative of an integral with moving endpoints, continuity of the
primitive, mean values over moving windows, Lipschitz dependence on the integrand, and
`L^p` bounds for convolutions with a kernel.
-/


@[expose] public section

open MeasureTheory intervalIntegral Set Filter Topology

/-- Additivity of the interval integral in subtraction form: continuity on `[a, t]` supplies the
integrability side conditions, so the caller only has to supply `s ∈ [a, t]`. -/
@[blueprint "lem:integral-sub-adjacent-intervals"
  (title := "Difference of integrals over adjacent intervals")
  (latexEnv := "lemma")
  (statement := /-- For $\mu$ continuous on $[a, t]$ and $s \in [a, t]$,
    \[
      \int_a^t \mu - \int_a^s \mu = \int_s^t \mu .
    \] -/)]
lemma ContinuousOn.integral_sub_adjacent_intervals {a t : ℝ} {μ : ℝ → ℝ} {s : ℝ}
    (hμ_t : ContinuousOn μ (Icc a t))
    (hs : s ∈ Icc a t) :
    (∫ τ in a..t, μ τ) - ∫ τ in a..s, μ τ = ∫ τ in s..t, μ τ := by
  linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hμ_t.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)
    ((hμ_t.mono (Icc_subset_Icc_left hs.1)).intervalIntegrable_of_Icc hs.2)]


/-- A pointwise bound `‖u s‖ ≤ L * v s` by a scalar multiple of a real function integrates to
`‖∫ u‖ ≤ L * ∫ v`. The comparison form used whenever a vector-valued estimate is transferred to
a scalar one, as in Grönwall arguments. -/
@[blueprint "lem:norm-integral-le-of-norm-le-mul"
  (title := "Integral bound from a pointwise multiplicative bound")
  (latexEnv := "lemma")
  (statement := /-- Let $u$ take values in a normed space and $v$ be real, both integrable on
    $[a,b]$ with $a \le b$. If $\|u(s)\| \le L\, v(s)$ for all $s \in [a,b]$, then
    \[
      \Bigl\| \int_a^b u \Bigr\| \le L \int_a^b v .
    \] -/)]
lemma intervalIntegral.norm_integral_le_of_norm_le_mul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {v : ℝ → ℝ} {a b L : ℝ}
    (hab : a ≤ b)
    (hu_norm_int : IntervalIntegrable (fun s => ‖u s‖) volume a b)
    (hv_int : IntervalIntegrable v volume a b)
    (h_bound : ∀ s ∈ Icc a b, ‖u s‖ ≤ L * v s) :
    ‖∫ s in a..b, u s‖ ≤ L * ∫ s in a..b, v s := by
  calc ‖∫ s in a..b, u s‖
    _ ≤ ∫ s in a..b, ‖u s‖   := norm_integral_le_integral_norm hab
    _ ≤ ∫ s in a..b, L * v s := integral_mono_on hab hu_norm_int (hv_int.const_mul L) h_bound
    _ = L * ∫ s in a..b, v s := integral_const_mul L v

/-- `‖∫ a..b, u‖ ≤ C * (b - a)` from a uniform pointwise bound `‖u s‖ ≤ C` on `Icc a b`.
Hides the `uIoc`-to-`Icc` membership conversion required by Mathlib's
`norm_integral_le_of_norm_le_const`. -/
@[blueprint "lem:norm-integral-le-const-mul"
  (title := "Integral bound from a constant pointwise bound")
  (latexEnv := "lemma")
  (statement := /-- If $\|u(s)\| \le C$ for all $s \in [a,b]$ with $a \le b$, then
    \[
      \Bigl\| \int_a^b u \Bigr\| \le C\,(b-a).
    \] -/)]
lemma intervalIntegral.norm_integral_le_const_mul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {C : ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (h : ∀ s ∈ Icc a b, ‖u s‖ ≤ C) :
    ‖∫ s in a..b, u s‖ ≤ C * (b - a) := by
  have key : ‖∫ s in a..b, u s‖ ≤ C * |b - a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    rw [uIoc_of_le hab] at hs
    exact h s ⟨hs.1.le, hs.2⟩
  rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at key

/-- The interval integral of a real constant equals `(b - a) * C`.
Convenience form of `intervalIntegral.integral_const` for `ℝ`, avoiding `•` notation. -/
@[blueprint "lem:integral-const-eq"
  (title := "Integral of a constant")
  (latexEnv := "lemma")
  (statement := /-- $\int_a^b C \,\mathrm{d}s = (b-a)\,C$ for a real constant $C$. -/)]
lemma intervalIntegral.integral_const_eq {a b C : ℝ} :
    ∫ _ in a..b, C = (b - a) * C := by
  rw [intervalIntegral.integral_const, smul_eq_mul]


/-- The composition `s ↦ f(s, z(s))` is interval-integrable between `t₀` and `t₁` (in either
    order) when `f` is jointly continuous and `z` is continuous on the segment between them.

No ordering of `t₀` and `t₁` is required: `uIcc` is the segment either way, which is also the
interval the integral itself is taken over. -/
@[blueprint "lem:intervalIntegrable-comp"
  (title := "Interval integrability of a continuous composition")
  (latexEnv := "lemma")
  (statement := /-- If $f$ is jointly continuous and $z$ is continuous on the segment between
    $t_0$ and $t_1$, then $s \mapsto f(s, z(s))$ is interval-integrable between them.  This is
    the integrability side condition every integral-form solution argument needs. -/)]
lemma Continuous.intervalIntegrable_comp {t₀ t₁ : ℝ}
    {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E → E} {z : ℝ → E}
    (hf_cont : Continuous (fun p : ℝ × E => f p.1 p.2))
    (hz : ContinuousOn z (uIcc t₀ t₁)) :
    IntervalIntegrable (fun s => f s (z s)) volume t₀ t₁ :=
  (hf_cont.comp_continuousOn
    (ContinuousOn.prodMk continuous_id.continuousOn hz)).intervalIntegrable



/-! ## The primitive of a continuous function -/

/-- The primitive `x ↦ ∫ τ in a..x, μ τ` of a continuous `μ` has derivative `μ t` at every
    interior point of `[a, b]`. A packaging of the fundamental theorem of calculus that supplies
    the three side conditions from a single `ContinuousOn` hypothesis. -/
@[blueprint "lem:hasDerivAt-integral"
  (title := "Differentiating an integral in its upper limit")
  (latexEnv := "lemma")
  (statement := /-- For $\mu$ continuous on $[a,b]$ and $t \in (a,b)$,
    \[
      \frac{\mathrm{d}}{\mathrm{d}x}\Big|_{x=t} \int_{a}^{x} \mu(\tau)\,\mathrm{d}\tau
        \;=\; \mu(t).
    \] -/)]
lemma hasDerivAt_integral {a b : ℝ} {μ : ℝ → ℝ}
    (hμ : ContinuousOn μ (Icc a b)) (t : ℝ) (ht : t ∈ Ioo a b) :
    HasDerivAt (fun x ↦ ∫ τ in a..x, μ τ) (μ t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((hμ.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
    ((hμ.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hμ.continuousAt (Icc_mem_nhds ht.1 ht.2))

/-- **Differentiating an integral in its lower limit**: for `f` continuous on `(a, ∞)` and
`b > a`, the integral `x ↦ ∫ₓᵇ f` has derivative `-f(u)` at every `u > a`.  The fundamental
theorem of calculus, with the side conditions supplied by continuity on `(a, ∞)`. -/
@[blueprint "lem:continuousOn-hasDerivAt-integral-left"
  (title := "Differentiating an integral in its lower limit")
  (latexEnv := "lemma")
  (statement := /-- Let $f$ be continuous on $(a, \infty)$ and $b > a$.  For every $u > a$,
    \[
      \frac{\mathrm{d}}{\mathrm{d}x}\Big|_{x=u} \int_{x}^{b} f(s)\,\mathrm{d}s \;=\; -f(u).
    \] -/)
  (proof := /-- The fundamental theorem of calculus: $f$ is continuous, hence integrable, on the
    segment between $u$ and $b$, which lies in $(a, \infty)$, and continuous at $u$. -/)]
theorem ContinuousOn.hasDerivAt_integral_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {a b u : ℝ}
    (hf : ContinuousOn f (Ioi a))
    (hb : a < b)
    (hu : a < u) :
    HasDerivAt (fun x => ∫ s in x..b, f s) (-f u) u :=
  integral_hasDerivAt_left
    (ContinuousOn.intervalIntegrable <|
      hf.mono fun s (hs : s ∈ uIcc u b) => (lt_min hu hb).trans_le hs.1)
    (hf.stronglyMeasurableAtFilter isOpen_Ioi u hu) (hf.continuousAt (Ioi_mem_nhds hu))

/-- **An integral of a positive function decreases in its lower limit**: for `f` continuous and
positive on `(a, ∞)` and `b > a`, `u ↦ ∫ᵤᵇ f` is strictly decreasing on `(a, ∞)`. -/
@[blueprint "lem:continuousOn-strictAntiOn-integral-left"
  (title := "An integral of a positive function decreases in its lower limit")
  (latexEnv := "lemma")
  (statement := /-- Let $f$ be continuous and positive on $(a, \infty)$ and $b > a$.  Then
    $u \mapsto \int_u^b f(s)\,\mathrm{d}s$ is strictly decreasing on $(a, \infty)$. -/)
  (proof := /-- For $a < u < v$, $\int_u^b f - \int_v^b f = \int_u^v f > 0$, since $f$ is
    continuous and positive on $[u, v]$. -/)]
theorem ContinuousOn.strictAntiOn_integral_left {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Ioi a))
    (hpos : ∀ x > a, 0 < f x)
    (hb : a < b) :
    StrictAntiOn (fun u => ∫ s in u..b, f s) (Ioi a) := by
  intro u (hu : a < u) v (hv : a < v) huv
  -- `f` is integrable between any two points of `(a, ∞)`
  have hi {x y : ℝ} (hx : a < x) (hy : a < y) : IntervalIntegrable f volume x y :=
    ContinuousOn.intervalIntegrable <|
      hf.mono fun s (hs : s ∈ uIcc x y) => (lt_min hx hy).trans_le hs.1
  simp only
  rw [← integral_add_adjacent_intervals (hi hu hv) (hi hv hb), lt_add_iff_pos_left]
  exact intervalIntegral_pos_of_pos_on (hi hu hv) (fun s hs => hpos s (hu.trans hs.1)) huv

/-- A function antitone on `(c, ∞)` and integrable near `c` is interval-integrable between any
two points of `[c, ∞)`: near `c` by hypothesis, and on `[e, r]` with `e > c` because it is
monotone there. -/
@[blueprint "lem:antitoneOn-intervalIntegrable-of-integrableAtFilter"
  (title := "Integrability of an antitone function integrable near its endpoint")
  (latexEnv := "lemma")
  (statement := /-- Let $f$ be nonincreasing on $(c, \infty)$ and integrable on some interval
    $(c, c + \varepsilon)$, $\varepsilon > 0$.  Then $f$ is integrable on the segment between any
    $a, b \ge c$. -/)
  (proof := /-- It suffices to take the segment $[c, r]$.  Pick $e \in (c, \min\{r, c +
    \varepsilon\})$: $f$ is integrable on $(c, e]$ by hypothesis, and on $[e, r]$ because it is
    monotone there. -/)]
theorem AntitoneOn.intervalIntegrable_of_integrableAtFilter {f : ℝ → ℝ} {c a b : ℝ}
    (hf : AntitoneOn f (Ioi c))
    (hfc : IntegrableAtFilter f (𝓝[>] c))
    (ha : c ≤ a)
    (hb : c ≤ b) :
    IntervalIntegrable f volume a b := by
  suffices h : ∀ r, c ≤ r → IntervalIntegrable f volume c r from (h a ha).symm.trans (h b hb)
  intro r hr
  obtain ⟨s, hs, hfs⟩ := hfc
  obtain ⟨d, hd, hds⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one c)).1 hs
  have hd : c < d := hd
  rcases hr.eq_or_lt with rfl | hr
  · exact IntervalIntegrable.refl
  -- integrable on `(c, e]` with `e < d`, and monotone, hence integrable, on `[e, r]`
  set e := min ((c + d) / 2) r
  have he : c < e := lt_min (by linarith) hr
  have h₁ : IntervalIntegrable f volume c e :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le he.le).2 <| hfs.mono_set fun u hu =>
      hds ⟨hu.1, hu.2.trans_lt ((min_le_left _ _).trans_lt (by linarith))⟩
  have h₂ : IntervalIntegrable f volume e r := by
    refine AntitoneOn.intervalIntegrable (hf.mono fun u hu => ?_)
    rw [uIcc_of_le (min_le_right _ _)] at hu
    exact he.trans_le hu.1
  exact h₁.trans h₂

/-- The primitive `r ↦ ∫_c^r f` of a function antitone on `(c, ∞)` and integrable near `c` is
continuous on `[c, ∞)`. -/
@[blueprint "lem:antitoneOn-continuousOn-primitive-of-integrableAtFilter"
  (title := "Continuity of the primitive of an antitone function")
  (latexEnv := "lemma")
  (statement := /-- Let $f$ be nonincreasing on $(c, \infty)$ and integrable on some interval
    $(c, c + \varepsilon)$, $\varepsilon > 0$.  Then $r \mapsto \int_c^r f(s)\,\mathrm{d}s$ is
    continuous on $[c, \infty)$. -/)
  (proof := /-- By \cref{lem:antitoneOn-intervalIntegrable-of-integrableAtFilter}, $f$ is
    integrable on every $[c, R]$, so its primitive is continuous there; every $r \ge c$ has
    $[c, r + 1]$ as a neighborhood within $[c, \infty)$. -/)]
theorem AntitoneOn.continuousOn_primitive_of_integrableAtFilter {f : ℝ → ℝ} {c : ℝ}
    (hf : AntitoneOn f (Ioi c))
    (hfc : IntegrableAtFilter f (𝓝[>] c)) :
    ContinuousOn (fun r => ∫ s in c..r, f s) (Ici c) := by
  intro r (hr : c ≤ r)
  have h := continuousOn_primitive_interval'
    (hf.intervalIntegrable_of_integrableAtFilter hfc le_rfl (by linarith : c ≤ r + 1))
    left_mem_uIcc
  rw [uIcc_of_le (by linarith)] at h
  refine (h r ⟨hr, by linarith⟩).mono_of_mem_nhdsWithin (mem_of_superset
    (inter_mem_nhdsWithin (Ici c) (Iio_mem_nhds (by linarith : r < r + 1)))
    fun u hu => ⟨hu.1, hu.2.le⟩)

/-- **Differentiating an integral with variable limits** (Leibniz's rule): for `w` continuous
and `g`, `h` differentiable at `t`, `d/dτ ∫_{g(τ)}^{h(τ)} w = h'(t) w(h(t)) - g'(t) w(g(t))` at
`τ = t`.  The fundamental theorem of calculus and the chain rule. -/
@[blueprint "lem:continuous-hasDerivAt-integral-comp"
  (title := "Differentiating an integral with variable limits")
  (latexEnv := "lemma")
  (statement := /-- For $w$ continuous on $\mathbb{R}$ and $g$, $h$ differentiable at $t$,
    \[
      \frac{\mathrm{d}}{\mathrm{d}\tau}\Big|_{\tau = t}
        \int_{g(\tau)}^{h(\tau)} w(s)\,\mathrm{d}s = h'(t)\, w(h(t)) - g'(t)\, w(g(t)).
    \] -/)
  (proof := /-- $\int_{g}^{h} w = \int_0^{h} w - \int_0^{g} w$; differentiate each term by the
    fundamental theorem of calculus and the chain rule. -/)]
lemma Continuous.hasDerivAt_integral_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {w : ℝ → E} (hw : Continuous w) {g h : ℝ → ℝ} {g' h' t : ℝ}
    (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun τ => ∫ s in g τ..h τ, w s) (h' • w (h t) - g' • w (g t)) t := by
  convert ((hw.integral_hasStrictDerivAt 0 (h t)).hasDerivAt.scomp t hh).sub
    ((hw.integral_hasStrictDerivAt 0 (g t)).hasDerivAt.scomp t hg) using 1
  funext τ
  exact (intervalIntegral.integral_interval_sub_left (hw.intervalIntegrable _ _)
    (hw.intervalIntegrable _ _)).symm

/-- The primitive `s ↦ ∫ τ in a..s, f τ` of an integrable `f` is continuous on `[a, t]`.

Mathlib's `continuousOn_primitive_interval` is stated on the unordered `uIcc`; requiring `a ≤ t`
explicitly lets callers stay in `Icc` throughout. -/
@[blueprint "lem:continuousOn-integral-Icc"
  (title := "Continuity of an integral in its upper limit")
  (latexEnv := "lemma")
  (statement := /-- If $f$ is integrable on $[a,t]$ with $a \le t$, then
    $s \mapsto \int_{a}^{s} f(\tau)\,\mathrm{d}\tau$ is continuous on $[a,t]$. -/)]
lemma continuousOn_integral_Icc {a t : ℝ} {f : ℝ → ℝ} (h : a ≤ t)
    (hf_int : IntegrableOn f (Icc a t) volume) :
    ContinuousOn (fun s ↦ ∫ τ in a..s, f τ) (Icc a t) := by
  have hu : Set.uIcc a t = Set.Icc a t := Set.uIcc_of_le h
  rw [← hu] at hf_int ⊢
  exact intervalIntegral.continuousOn_primitive_interval hf_int


/-! ## Integrals with moving endpoints -/

/-- The integral of a locally integrable `f` between two continuously varying positive endpoints
is continuous. -/
@[blueprint "lem:continuousOn-integral-endpoints"
  (title := "Continuity of an integral in both endpoints")
  (latexEnv := "lemma")
  (statement := /-- Let $f$ be locally integrable on $(0,\infty)$, and let $a, b$ be continuous on
    a set $S$ with $a(\eta), b(\eta) > 0$ in $S$. Then
    \[
      \eta \;\longmapsto\; \int_{a(\eta)}^{b(\eta)} f(x)\,\mathrm{d}x
    \]
    is continuous on $S$. -/)]
lemma continuousOn_integral_endpoints {f : ℝ → ℝ} {S : Set ℝ} {a b : ℝ → ℝ}
    (hf_int : ∀ x y, 0 < x → 0 < y → IntervalIntegrable f volume x y)
    (ha : ContinuousOn a S) (hb : ContinuousOn b S)
    (ha_pos : ∀ η ∈ S, 0 < a η) (hb_pos : ∀ η ∈ S, 0 < b η) :
    ContinuousOn (fun η => ∫ x in (a η)..(b η), f x) S := by
  intro η₀ hη₀
  have ha₀ : 0 < a η₀ := ha_pos η₀ hη₀
  have hb₀ : 0 < b η₀ := hb_pos η₀ hη₀
  -- A fixed window `[A, B]` straddling both endpoints, on which the primitive is continuous.
  obtain ⟨A, hA_pos, hAa, hAb⟩ : ∃ A : ℝ, 0 < A ∧ A < a η₀ ∧ A < b η₀ :=
    ⟨min (a η₀) (b η₀) / 2, half_pos (lt_min ha₀ hb₀),
      by linarith [min_le_left (a η₀) (b η₀), lt_min ha₀ hb₀],
      by linarith [min_le_right (a η₀) (b η₀), lt_min ha₀ hb₀]⟩
  obtain ⟨B, haB, hbB⟩ : ∃ B : ℝ, a η₀ < B ∧ b η₀ < B :=
    ⟨max (a η₀) (b η₀) + 1, by linarith [le_max_left (a η₀) (b η₀)],
      by linarith [le_max_right (a η₀) (b η₀)]⟩
  have h_prim : ContinuousOn (fun x => ∫ y in A..x, f y) (Set.Icc A B) := by
    have h := continuousOn_primitive_interval'
      (hf_int A B hA_pos (by linarith)) (left_mem_uIcc (b := B))
    rwa [uIcc_of_le (by linarith)] at h
  have contA : ContinuousWithinAt (fun η => ∫ y in A..(a η), f y) S η₀ :=
    (h_prim.continuousAt (Icc_mem_nhds hAa haB)).comp_continuousWithinAt (ha η₀ hη₀)
  have contB : ContinuousWithinAt (fun η => ∫ y in A..(b η), f y) S η₀ :=
    (h_prim.continuousAt (Icc_mem_nhds hAb hbB)).comp_continuousWithinAt (hb η₀ hη₀)
  -- Splitting at `A` is exactly the difference of the two primitives.
  have key : ∀ η ∈ S,
      (∫ x in (a η)..(b η), f x) = (∫ y in A..(b η), f y) - ∫ y in A..(a η), f y := by
    intro η hη
    linarith [integral_add_adjacent_intervals (hf_int A (a η) hA_pos (ha_pos η hη))
      (hf_int (a η) (b η) (ha_pos η hη) (hb_pos η hη))]
  exact (contB.sub contA).congr key (key η₀ hη₀)



/-! ## Mean values over moving windows

Normalizing by the window length `b η - a η` rather than by a factor tied to `η` makes the
quantity a genuine mean value, and then monotone endpoints are all that antitonicity needs — no
proportionality, and no rescaling substitution. Monotonicity of *both* endpoints is essential:
`a η < b η` alone permits a window that jumps leftwards into a steeper region, which raises the
mean. -/

/-- Moving the **right** endpoint right does not raise the mean value of an antitone `f`: the
material added on `[b₁, b₂]` lies below `f b₁`, which already lies below the old mean. -/
private lemma average_antitone_right {f : ℝ → ℝ} {a b₁ b₂ : ℝ}
    (hf_anti : AntitoneOn f (Set.Ioi 0))
    (hf_int : ∀ x y, 0 < x → 0 < y → IntervalIntegrable f volume x y)
    (ha : 0 < a) (hab : a < b₁) (hb : b₁ ≤ b₂) :
    (∫ x in a..b₂, f x) / (b₂ - a) ≤ (∫ x in a..b₁, f x) / (b₁ - a) := by
  have hb₁ : 0 < b₁ := ha.trans hab
  have hb₂ : 0 < b₂ := hb₁.trans_le hb
  -- `f b₁` is a lower bound for `f` on `[a, b₁]`, hence for the mean there.
  have hlow : (b₁ - a) * f b₁ ≤ ∫ x in a..b₁, f x := by
    have h := intervalIntegral.integral_mono_on (f := fun _ => f b₁) (g := f) hab.le
      intervalIntegrable_const (hf_int a b₁ ha hb₁)
      (fun x hx => hf_anti (Set.mem_Ioi.mpr (ha.trans_le hx.1)) (Set.mem_Ioi.mpr hb₁) hx.2)
    rwa [intervalIntegral.integral_const_eq] at h
  -- and an upper bound for `f` on `[b₁, b₂]`.
  have hhigh : (∫ x in b₁..b₂, f x) ≤ (b₂ - b₁) * f b₁ := by
    have h := intervalIntegral.integral_mono_on (f := f) (g := fun _ => f b₁) hb
      (hf_int b₁ b₂ hb₁ hb₂) intervalIntegrable_const
      (fun x hx => hf_anti (Set.mem_Ioi.mpr hb₁) (Set.mem_Ioi.mpr (hb₁.trans_le hx.1)) hx.1)
    rwa [intervalIntegral.integral_const_eq] at h
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hf_int a b₁ ha hb₁) (hf_int b₁ b₂ hb₁ hb₂)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [hlow, hhigh, hsplit]

/-- Moving the **left** endpoint right does not raise the mean value of an antitone `f`: the
material dropped from `[a₁, a₂]` lies above `f a₂`, which already lies above the new mean. -/
private lemma average_antitone_left {f : ℝ → ℝ} {a₁ a₂ b : ℝ}
    (hf_anti : AntitoneOn f (Set.Ioi 0))
    (hf_int : ∀ x y, 0 < x → 0 < y → IntervalIntegrable f volume x y)
    (ha : 0 < a₁) (ha₁₂ : a₁ ≤ a₂) (hab : a₂ < b) :
    (∫ x in a₂..b, f x) / (b - a₂) ≤ (∫ x in a₁..b, f x) / (b - a₁) := by
  have ha₂ : 0 < a₂ := ha.trans_le ha₁₂
  have hb : 0 < b := ha₂.trans hab
  -- `f a₂` is an upper bound for the mean on `[a₂, b]`.
  have hhigh : (∫ x in a₂..b, f x) ≤ (b - a₂) * f a₂ := by
    have h := intervalIntegral.integral_mono_on (f := f) (g := fun _ => f a₂) hab.le
      (hf_int a₂ b ha₂ hb) intervalIntegrable_const
      (fun x hx => hf_anti (Set.mem_Ioi.mpr ha₂) (Set.mem_Ioi.mpr (ha₂.trans_le hx.1)) hx.1)
    rwa [intervalIntegral.integral_const_eq] at h
  -- and a lower bound for `f` on `[a₁, a₂]`.
  have hlow : (a₂ - a₁) * f a₂ ≤ ∫ x in a₁..a₂, f x := by
    have h := intervalIntegral.integral_mono_on (f := fun _ => f a₂) (g := f) ha₁₂
      intervalIntegrable_const (hf_int a₁ a₂ ha ha₂)
      (fun x hx => hf_anti (Set.mem_Ioi.mpr (ha.trans_le hx.1)) (Set.mem_Ioi.mpr ha₂) hx.2)
    rwa [intervalIntegral.integral_const_eq] at h
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hf_int a₁ a₂ ha ha₂) (hf_int a₂ b ha₂ hb)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [hlow, hhigh, hsplit]

/-- The **mean value** of an antitone `f` over a window whose endpoints both move right is
antitone. Both endpoints must be monotone: `a η < b η` alone is not enough, since a window that
jumps leftwards into a steeper region raises the mean. -/
@[blueprint "lem:antitoneOn-integral-average"
  (title := "The sliding average of an antitone function is antitone")
  (latexEnv := "lemma")
  (statement := /-- Let $f$ be antitone and locally integrable on $(0,\infty)$, and let
    $a, b$ be monotone on a set $S$ with $0 < a(\eta) < b(\eta)$. Then the mean value
    \[
      \eta \;\longmapsto\; \frac{1}{b(\eta) - a(\eta)}\int_{a(\eta)}^{b(\eta)} f(x)\,\mathrm{d}x
    \]
    is antitone on $S$. -/)]
lemma antitoneOn_integral_average {f : ℝ → ℝ} {S : Set ℝ} {a b : ℝ → ℝ}
    (hf_anti : AntitoneOn f (Set.Ioi 0))
    (hf_int : ∀ x y, 0 < x → 0 < y → IntervalIntegrable f volume x y)
    (ha_pos : ∀ η ∈ S, 0 < a η) (hab : ∀ η ∈ S, a η < b η)
    (ha_mono : MonotoneOn a S) (hb_mono : MonotoneOn b S) :
    AntitoneOn (fun η => (∫ x in (a η)..(b η), f x) / (b η - a η)) S := by
  intro η₁ h₁ η₂ h₂ h₁₂
  -- Compose through the intermediate window `[a η₁, b η₂]`, which contains both.
  calc (∫ x in (a η₂)..(b η₂), f x) / (b η₂ - a η₂)
      ≤ (∫ x in (a η₁)..(b η₂), f x) / (b η₂ - a η₁) :=
        average_antitone_left hf_anti hf_int (ha_pos η₁ h₁) (ha_mono h₁ h₂ h₁₂) (hab η₂ h₂)
    _ ≤ (∫ x in (a η₁)..(b η₁), f x) / (b η₁ - a η₁) :=
        average_antitone_right hf_anti hf_int (ha_pos η₁ h₁) (hab η₁ h₁) (hb_mono h₁ h₂ h₁₂)


/-- The mean value of a nonneg antitone `f` that decays to `0` tends to `0`, provided the *left*
endpoint tends to `+∞`. -/
@[blueprint "lem:tendsto-integral-average-atTop-zero"
  (title := "Sliding average of an eventually vanishing function")
  (latexEnv := "lemma")
  (statement := /-- Let $f$ be nonneg, antitone and locally integrable on $(0,\infty)$ with
    $f(s) \to 0$ as $s \to +\infty$, and let $a(\eta) < b(\eta)$ with
    $a(\eta) \to +\infty$ as $\eta \to +\infty$. Then
    \[
      \frac{1}{b(\eta) - a(\eta)}\int_{a(\eta)}^{b(\eta)} f(x)\,\mathrm{d}x \;\longrightarrow\; 0
      \qquad (\eta \to +\infty).
    \]
    The mean is squeezed between $0$ and $f(a(\eta))$; no hypothesis relating $a$ to $b$ is
    needed. -/)]
lemma tendsto_integral_average_atTop_zero {f a b : ℝ → ℝ}
    (hf_nonneg : ∀ s > 0, 0 ≤ f s)
    (hf_anti : AntitoneOn f (Set.Ioi 0))
    (hf_int : ∀ x y, 0 < x → 0 < y → IntervalIntegrable f volume x y)
    (hf_tendsto : Filter.Tendsto f Filter.atTop (nhds 0))
    (hab : ∀ᶠ η in Filter.atTop, a η < b η)
    (ha_top : Filter.Tendsto a Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun η => (∫ x in (a η)..(b η), f x) / (b η - a η))
      Filter.atTop (nhds 0) := by
  have ha_pos : ∀ᶠ η in Filter.atTop, 0 < a η := ha_top.eventually_gt_atTop 0
  -- Squeeze between `0` and `f (a η)`, the largest value `f` takes on the window.
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (hf_tendsto.comp ha_top)
  · filter_upwards [ha_pos, hab] with η hη hlt
    exact div_nonneg (integral_nonneg hlt.le fun s hs => hf_nonneg s (hη.trans_le hs.1))
      (by linarith)
  · filter_upwards [ha_pos, hab] with η hη hlt
    rw [div_le_iff₀ (by linarith)]
    calc (∫ x in (a η)..(b η), f x)
        ≤ ∫ _ in (a η)..(b η), f (a η) :=
          integral_mono_on hlt.le (hf_int _ _ hη (hη.trans hlt))
            intervalIntegrable_const
            fun s hs => hf_anti hη (hη.trans_le hs.1) hs.1
      _ = f (a η) * (b η - a η) := by
          rw [intervalIntegral.integral_const_eq]; ring

/-- **Translating an integral over a half-line**: `∫_a^∞ w(σ + c) dσ = ∫_{a+c}^∞ w`.  Lebesgue
measure is translation invariant. -/
@[blueprint "lem:setIntegral-Ioi-comp-add-right"
  (title := "Translating an integral over a half-line")
  (latexEnv := "lemma")
  (statement := /-- For any $w$ and $a, c \in \mathbb{R}$,
    $\int_a^\infty w(\sigma + c)\,\mathrm{d}\sigma = \int_{a + c}^\infty w(s)\,\mathrm{d}s$. -/)]
theorem setIntegral_Ioi_comp_add_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : ℝ → E) (a c : ℝ) : ∫ σ in Ioi a, w (σ + c) = ∫ s in Ioi (a + c), w s := by
  have h := (measurePreserving_add_right volume c).setIntegral_preimage_emb
    (measurableEmbedding_addRight c) w (Ioi (a + c))
  rwa [preimage_add_const_Ioi, add_sub_cancel_right] at h


/-- **The integral of a Lipschitz family is Lipschitz.**  If `x ↦ F x a` is Lipschitz on `s` with
constant `bound a` for almost every `a`, with `bound` integrable, then `x ↦ ∫ a, F x a ∂μ` is
Lipschitz on `s` with constant `∫ a, bound a ∂μ`.  It is the estimate behind differentiation
under the integral sign (`hasFDerivAt_integral_of_dominated_loc_of_lip`), which does not export
it. -/
@[blueprint "lem:lipschitzOnWith-integral-of-norm-sub-le"
  (title := "The integral of a Lipschitz family is Lipschitz")
  (latexEnv := "lemma")
  (statement := /-- Let $\mu$ be a measure, $s$ a subset of a metric space, and $F(x, \cdot)$
    $\mu$-integrable for every $x \in s$, with values in a normed space.  If $b$ is
    $\mu$-integrable and, for $\mu$-almost every $a$,
    $\|F(x, a) - F(y, a)\| \le b(a)\, d(x, y)$ for all $x, y \in s$, then
    $x \mapsto \int F(x, a)\,\mathrm{d}\mu(a)$ is Lipschitz on $s$ with constant
    $\max\bigl(\int b\,\mathrm{d}\mu, 0\bigr)$. -/)
  (proof := /-- The difference of the integrals is the integral of the difference, whose norm is
    at most $\int b(a)\, d(x, y)\,\mathrm{d}\mu(a)$. -/)]
theorem lipschitzOnWith_integral_of_norm_sub_le {α X E : Type*} [MeasurableSpace α]
    {μ : Measure α} [PseudoMetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → α → E} {bound : α → ℝ} {s : Set X} (hF_int : ∀ x ∈ s, Integrable (F x) μ)
    (hbound : Integrable bound μ)
    (h_lip : ∀ᵐ a ∂μ, ∀ x ∈ s, ∀ y ∈ s, ‖F x a - F y a‖ ≤ bound a * dist x y) :
    LipschitzOnWith (∫ a, bound a ∂μ).toNNReal (fun x => ∫ a, F x a ∂μ) s :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy =>
    calc dist (∫ a, F x a ∂μ) (∫ a, F y a ∂μ)
        = ‖∫ a, (F x a - F y a) ∂μ‖ := by
          rw [dist_eq_norm, integral_sub (hF_int x hx) (hF_int y hy)]
      _ ≤ ∫ a, bound a * dist x y ∂μ := norm_integral_le_of_norm_le (hbound.mul_const _)
          (h_lip.mono fun a ha => ha x hx y hy)
      _ = (∫ a, bound a ∂μ) * dist x y := integral_mul_const _ _
      _ ≤ (∫ a, bound a ∂μ).toNNReal * dist x y := by
          gcongr
          exact Real.le_coe_toNNReal _

/-- **The interval integral of a Lipschitz family is Lipschitz**: the interval form of
`lipschitzOnWith_integral_of_norm_sub_le`, for `a ≤ b`. -/
@[blueprint "lem:intervalIntegral-lipschitzOnWith-integral-of-norm-sub-le"
  (title := "The interval integral of a Lipschitz family is Lipschitz")
  (latexEnv := "lemma")
  (statement := /-- Let $a \le b$, $s$ a subset of a metric space, and $F(x, \cdot)$ integrable
    on $(a, b]$ with respect to a measure $\mu$ on $\mathbb{R}$ for every $x \in s$, with values
    in a normed space.  If $\beta$ is $\mu$-integrable on $(a, b]$ and, for $\mu$-almost every
    $t \in (a, b]$, $\|F(x, t) - F(y, t)\| \le \beta(t)\, d(x, y)$ for all $x, y \in s$, then
    $x \mapsto \int_a^b F(x, t)\,\mathrm{d}\mu(t)$ is Lipschitz on $s$ with constant
    $\max\bigl(\int_a^b \beta\,\mathrm{d}\mu, 0\bigr)$. -/)
  (proof := /-- \cref{lem:lipschitzOnWith-integral-of-norm-sub-le} for the restriction of $\mu$
    to $(a, b]$. -/)]
theorem intervalIntegral.lipschitzOnWith_integral_of_norm_sub_le {X E : Type*}
    [PseudoMetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure ℝ}
    {F : X → ℝ → E} {bound : ℝ → ℝ} {s : Set X} {a b : ℝ} (hab : a ≤ b)
    (hF_int : ∀ x ∈ s, IntervalIntegrable (F x) μ a b) (hbound : IntervalIntegrable bound μ a b)
    (h_lip : ∀ᵐ t ∂μ, t ∈ uIoc a b → ∀ x ∈ s, ∀ y ∈ s, ‖F x t - F y t‖ ≤ bound t * dist x y) :
    LipschitzOnWith (∫ t in a..b, bound t ∂μ).toNNReal (fun x => ∫ t in a..b, F x t ∂μ) s := by
  simp only [intervalIntegral.integral_of_le hab]
  rw [uIoc_of_le hab] at h_lip
  exact _root_.lipschitzOnWith_integral_of_norm_sub_le (fun x hx => (hF_int x hx).1) hbound.1
    ((ae_restrict_iff' measurableSet_Ioc).2 h_lip)

/-! ### Exponential convolutions -/

/-- For `a < 0` and `0 ≤ b ≤ B` on `[s, t]`, the convolution `∫_s^t e^{a(t - τ)} b(τ) dτ` is at
most `B / (-a)`. -/
@[blueprint "lem:integral-exp-mul-le-div"
  (title := "Bound on an exponential convolution")
  (statement := /-- Let $a < 0$, $s \le t$, $B \ge 0$, and $b$ continuous on $[s, t]$ with
    $b \le B$ there.  Then
    \[ \int_s^t e^{a(t - \tau)} b(\tau)\, d\tau \le \frac{B}{-a}. \] -/)
  (proof := /-- Bound $b$ by $B$ and integrate the exponential exactly:
    $\int_s^t e^{a(t-\tau)} d\tau = (1 - e^{a(t-s)})/(-a) \le 1/(-a)$. -/)]
theorem integral_exp_mul_le_div {b : ℝ → ℝ} {a s t B : ℝ} (ha : a < 0) (hst : s ≤ t)
    (hb : ContinuousOn b (Icc s t)) (hbB : ∀ τ ∈ Icc s t, b τ ≤ B) (hB : 0 ≤ B) :
    ∫ τ in s..t, Real.exp (a * (t - τ)) * b τ ≤ B / (-a) := by
  have h_exp : Continuous fun τ => Real.exp (a * (t - τ)) := by fun_prop
  -- `τ ↦ -e^{a(t - τ)} / a` is a primitive of `e^{a(t - τ)}`.
  have h_prim : ∀ τ, HasDerivAt (fun τ => -Real.exp (a * (t - τ)) / a) (Real.exp (a * (t - τ))) τ :=
    fun τ => by
      convert ((((hasDerivAt_id' τ).const_sub t).const_mul a).exp.neg.div_const a) using 1
      field_simp [ha.ne]
  calc ∫ τ in s..t, Real.exp (a * (t - τ)) * b τ
      ≤ ∫ τ in s..t, Real.exp (a * (t - τ)) * B :=
        intervalIntegral.integral_mono_on hst ((h_exp.continuousOn.mul hb).intervalIntegrable_of_Icc
          hst) ((h_exp.mul continuous_const).intervalIntegrable s t)
          fun τ hτ => mul_le_mul_of_nonneg_left (hbB τ hτ) (Real.exp_pos _).le
    _ = B / (-a) + Real.exp (a * (t - s)) * B / a := by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun τ _ => h_prim τ) (h_exp.intervalIntegrable s t), sub_self, mul_zero, Real.exp_zero]
        field_simp [ha.ne]
        ring
    _ ≤ B / (-a) := by
        linarith [div_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.exp_pos (a * (t - s))).le hB)
          ha.le]

/-! ### Young's convolution inequality -/

open scoped ENNReal

/-- **Schur's test**: for a measurable kernel `K ≥ 0` whose rows and columns all have integral at
most `A`, and `q ∈ [1, ∞]`, a function bounded by the kernel applied to `|g|`,
`|f(t)| ≤ ∫ K(t, τ) |g(τ)| dτ`, has `‖f‖_q ≤ A ‖g‖_q`. -/
@[blueprint "lem:eLpNorm-le-of-eNorm-le-lintegral-kernel"
  (title := "Schur's test")
  (latexEnv := "lemma")
  (statement := /-- Let $\mu$ and $\nu$ be s-finite measures, $q \in [1, +\infty]$, and
    $K \ge 0$ a measurable kernel whose rows and columns all have integral at most $A$:
    $\int K(t, \tau)\,\mathrm{d}\nu(\tau) \le A$ for every $t$ and
    $\int K(t, \tau)\,\mathrm{d}\mu(t) \le A$ for every $\tau$.  Let $f$ and $g$, with values
    in normed spaces, be almost everywhere strongly measurable, with
    $|f(t)| \le \int K(t, \tau)\, |g(\tau)|\,\mathrm{d}\nu(\tau)$ for $\mu$-almost every $t$.
    Then $\|f\|_{q} \le A\, \|g\|_{q}$, the norms valued in $[0, +\infty]$. -/)
  (proof := /-- For $q = \infty$, $\int K(t, \tau) |g(\tau)|\,\mathrm{d}\tau \le
    \|g\|_{\infty} \int K(t, \tau)\,\mathrm{d}\tau \le A \|g\|_{\infty}$.  For $q < \infty$,
    H\"older's inequality for the weights $K(t, \cdot)$ gives
    $\bigl(\int K(t, \tau) |g(\tau)|\,\mathrm{d}\tau\bigr)^q \le
    A^{q - 1} \int K(t, \tau) |g(\tau)|^q\,\mathrm{d}\tau$; integrate over $t$ and exchange
    the integrals (Tonelli): the column bound gives $\|f\|_{q}^q \le A^q \|g\|_{q}^q$. -/)]
theorem eLpNorm_le_of_eNorm_le_lintegral_kernel {α β E F : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup E] [NormedAddCommGroup F] {μ : Measure α}
    {ν : Measure β} [SFinite μ] [SFinite ν]
    {K : α → β → ℝ≥0∞} {A : ℝ≥0∞} {f : α → E} {g : β → F} {q : ℝ≥0∞}
    (hq : 1 ≤ q)
    (hK : Measurable (Function.uncurry K))
    (hrow : ∀ t, ∫⁻ τ, K t τ ∂ν ≤ A)
    (hcol : ∀ τ, ∫⁻ t, K t τ ∂μ ≤ A)
    (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g ν)
    (hfg : ∀ᵐ t ∂μ, ‖f t‖ₑ ≤ ∫⁻ τ, K t τ * ‖g τ‖ₑ ∂ν) :
    eLpNorm f q μ ≤ A * eLpNorm g q ν := by
  -- replace `g` by a strongly measurable function `g'` equal to it almost everywhere
  obtain ⟨g', hg', hgg'⟩ := hg
  rw [eLpNorm_congr_ae hgg']
  replace hfg : ∀ᵐ t ∂μ, ‖f t‖ₑ ≤ ∫⁻ τ, K t τ * ‖g' τ‖ₑ ∂ν := hfg.mono fun t ht =>
    ht.trans_eq (lintegral_congr_ae (hgg'.mono fun τ hτ => by simp only [hτ]))
  have hKt : ∀ t, Measurable (K t) := fun t => hK.comp measurable_prodMk_left
  rcases eq_or_ne q ∞ with rfl | hq_top
  · -- `q = ∞`: `∫ K(t, ·) |g| ≤ (∫ K(t, ·)) ‖g‖_∞ ≤ A ‖g‖_∞`
    rw [eLpNorm_exponent_top hf, eLpNorm_exponent_top hg'.aestronglyMeasurable]
    refine essSup_le_of_ae_le _ (hfg.mono fun t ht => ht.trans ?_)
    calc ∫⁻ τ, K t τ * ‖g' τ‖ₑ ∂ν ≤ ∫⁻ τ, K t τ * eLpNormEssSup g' ν ∂ν :=
          lintegral_mono_ae ((ae_le_essSup (f := fun τ => ‖g' τ‖ₑ)).mono fun τ hτ => by
            gcongr; exact hτ)
      _ = (∫⁻ τ, K t τ ∂ν) * eLpNormEssSup g' ν := lintegral_mul_const _ (hKt t)
      _ ≤ A * eLpNormEssSup g' ν := by gcongr; exact hrow t
  have hp : 1 ≤ q.toReal := by
    simpa using ENNReal.toReal_mono hq_top hq
  have hp0 : 0 < q.toReal := by linarith
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hg'.aestronglyMeasurable]
  set p := q.toReal
  have hp1 : 0 ≤ 1 - 1 / p := sub_nonneg.2 ((div_le_one hp0).2 hp)
  have hgp : Measurable fun τ => ‖g' τ‖ₑ ^ p := hg'.eNorm.pow_const p
  have hKg : Measurable (Function.uncurry fun t τ => K t τ * ‖g' τ‖ₑ ^ p) :=
    hK.mul (hgp.comp measurable_snd)
  -- Hölder's inequality for the weights `K(t, ·)`: `(∫ K |g|)^p ≤ A^(p - 1) ∫ K |g|^p`
  have holder : ∀ t, (∫⁻ τ, K t τ * ‖g' τ‖ₑ ∂ν) ^ p ≤
      A ^ (p - 1) * ∫⁻ τ, K t τ * ‖g' τ‖ₑ ^ p ∂ν := fun t =>
    calc (∫⁻ τ, K t τ * ‖g' τ‖ₑ ∂ν) ^ p
        = (∫⁻ τ, K t τ ^ (1 - 1 / p) * (K t τ * ‖g' τ‖ₑ ^ p) ^ (1 / p) ∂ν) ^ p := by
          congr 1
          refine lintegral_congr fun τ => ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hp0.ne', ENNReal.rpow_one, ← mul_assoc,
            ← ENNReal.rpow_add_of_nonneg _ _ hp1 (by positivity), sub_add_cancel,
            ENNReal.rpow_one]
      _ ≤ ((∫⁻ τ, K t τ ∂ν) ^ (1 - 1 / p) * (∫⁻ τ, K t τ * ‖g' τ‖ₑ ^ p ∂ν) ^ (1 / p)) ^ p := by
          gcongr
          exact ENNReal.lintegral_mul_norm_pow_le (hKt t).aemeasurable
            ((hKt t).mul hgp).aemeasurable hp1 (by positivity) (sub_add_cancel _ _)
      _ = (∫⁻ τ, K t τ ∂ν) ^ (p - 1) * ∫⁻ τ, K t τ * ‖g' τ‖ₑ ^ p ∂ν := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div_mul_cancel hp0.ne', ENNReal.rpow_one, sub_mul, one_div_mul_cancel hp0.ne',
            one_mul]
      _ ≤ A ^ (p - 1) * ∫⁻ τ, K t τ * ‖g' τ‖ₑ ^ p ∂ν := by
          exact mul_le_mul_left (ENNReal.rpow_le_rpow (hrow t) (sub_nonneg.2 hp)) _
  calc (∫⁻ t, ‖f t‖ₑ ^ p ∂μ) ^ (1 / p)
      ≤ (A ^ p * ∫⁻ τ, ‖g' τ‖ₑ ^ p ∂ν) ^ (1 / p) := by
        gcongr
        calc ∫⁻ t, ‖f t‖ₑ ^ p ∂μ
            ≤ ∫⁻ t, A ^ (p - 1) * ∫⁻ τ, K t τ * ‖g' τ‖ₑ ^ p ∂ν ∂μ :=
              lintegral_mono_ae (hfg.mono fun t ht =>
                (ENNReal.rpow_le_rpow ht hp0.le).trans (holder t))
          -- Tonelli: integrate over `t` first
          _ = A ^ (p - 1) * ∫⁻ τ, (∫⁻ t, K t τ ∂μ) * ‖g' τ‖ₑ ^ p ∂ν := by
              have hm : Measurable fun t => ∫⁻ τ, K t τ * ‖g' τ‖ₑ ^ p ∂ν :=
                hKg.lintegral_prod_right'
              rw [lintegral_const_mul _ hm,
                lintegral_lintegral_swap hKg.aemeasurable]
              congr 1
              exact lintegral_congr fun τ =>
                lintegral_mul_const _ (hK.comp measurable_prodMk_right)
          _ ≤ A ^ (p - 1) * ∫⁻ τ, A * ‖g' τ‖ₑ ^ p ∂ν := by
              gcongr with τ
              exact hcol τ
          _ = A ^ p * ∫⁻ τ, ‖g' τ‖ₑ ^ p ∂ν := by
              rw [lintegral_const_mul _ hgp, ← mul_assoc]
              congr 1
              conv_rhs => rw [← sub_add_cancel p 1,
                ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 hp) zero_le_one, ENNReal.rpow_one]
    _ = A * (∫⁻ τ, ‖g' τ‖ₑ ^ p ∂ν) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

/-- **Young's convolution inequality, continuous time**: for signals on `[0, ∞)` and
`q ∈ [1, ∞]`, the causal convolution `(k ∗ v)(t) = ∫_0^t k(t - τ) v(τ) dτ` satisfies
`‖k ∗ v‖_q ≤ ‖k‖₁ ‖v‖_q`, all norms taken on `[0, ∞)`. -/
@[blueprint "lem:eLpNorm-convolution-Ici-le"
  (title := "Young's convolution inequality, continuous time")
  (latexEnv := "lemma")
  (statement := /-- Let $q \in [1, +\infty]$ and let $k, v : [0, \infty) \to \mathbb{R}$ be
    measurable.  Then the causal convolution
    $(k * v)(t) = \int_0^t k(t - \tau)\, v(\tau)\,\mathrm{d}\tau$ satisfies
    \[ \|k * v\|_{q} \le \|k\|_{1}\, \|v\|_{q}, \]
    with the $L^q$ norms on $[0, \infty)$, valued in $[0, +\infty]$. -/)
  (proof := /-- Changing $k$ and $v$ on a null set changes neither side, so we may assume them
    measurable.  For $t \ge 0$,
    $|(k * v)(t)| \le \int_0^\infty K(t, \tau)\, |v(\tau)|\,\mathrm{d}\tau$ with the kernel
    $K(t, \tau) = |k(t - \tau)|$ for $\tau \le t$ and $K(t, \tau) = 0$ otherwise.  By translation
    and reflection invariance of Lebesgue measure, every row and every column of $K$ has integral
    at most $\|k\|_{1}$; apply Schur's test
    (\cref{lem:eLpNorm-le-of-eNorm-le-lintegral-kernel}). -/)]
theorem eLpNorm_convolution_Ici_le {k v : ℝ → ℝ} {q : ℝ≥0∞}
    (hq : 1 ≤ q)
    (hk : AEStronglyMeasurable k (volume.restrict (Ici 0)))
    (hv : AEStronglyMeasurable v (volume.restrict (Ici 0))) :
    eLpNorm (fun t => ∫ τ in 0..t, k (t - τ) * v τ) q (volume.restrict (Ici 0)) ≤
      eLpNorm k 1 (volume.restrict (Ici 0)) * eLpNorm v q (volume.restrict (Ici 0)) := by
  -- Lebesgue measure is invariant under `τ ↦ -τ`, hence under `τ ↦ t - τ`
  have : (volume : Measure ℝ).IsNegInvariant := ⟨by
    simpa [Measure.neg, neg_one_mul] using Real.map_volume_mul_left (neg_ne_zero.2 one_ne_zero)⟩
  -- on `[0, ∞)` the convolution only sees `k` and `v` on `[0, ∞)`: replace them by measurable
  -- functions `k'` and `v'` equal to them there
  have hconv : (fun t => ∫ τ in 0..t, k (t - τ) * v τ) =ᵐ[volume.restrict (Ici 0)]
      fun t => ∫ τ in 0..t, hk.mk k (t - τ) * hv.mk v τ := by
    have hk0 := (ae_restrict_iff' measurableSet_Ici).1 hk.ae_eq_mk
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with t ht
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le ht]
    filter_upwards
      [(Measure.measurePreserving_sub_left (volume : Measure ℝ) t).quasiMeasurePreserving.ae hk0,
      (ae_restrict_iff' measurableSet_Ici).1 hv.ae_eq_mk] with τ hkτ hvτ hτ
    rw [hkτ (sub_nonneg.2 hτ.2), hvτ hτ.1.le]
  rw [eLpNorm_congr_ae hconv, eLpNorm_congr_ae hk.ae_eq_mk, eLpNorm_congr_ae hv.ae_eq_mk]
  have hk' := hk.stronglyMeasurable_mk
  have hv' := hv.stronglyMeasurable_mk
  set k' := hk.mk k
  set v' := hv.mk v
  -- Schur's test for the kernel `|k'(t - τ)|`, `0 ≤ τ ≤ t`, whose rows and columns have
  -- integral at most `‖k‖₁` by translation invariance
  have hK : Measurable ((Ici (0 : ℝ)).indicator fun s => ‖k' s‖ₑ) :=
    hk'.measurable.eNorm.indicator measurableSet_Ici
  have hk1 : ∫⁻ s, (Ici (0 : ℝ)).indicator (fun s => ‖k' s‖ₑ) s =
      eLpNorm k' 1 (volume.restrict (Ici 0)) := by
    rw [lintegral_indicator measurableSet_Ici,
      eLpNorm_one_eq_lintegral_eNorm hk'.aestronglyMeasurable]
  refine eLpNorm_le_of_eNorm_le_lintegral_kernel
    (K := fun t τ => (Ici (0 : ℝ)).indicator (fun s => ‖k' s‖ₑ) (t - τ)) hq
    (hK.comp (measurable_fst.sub measurable_snd)) (fun t => ?_) (fun τ => ?_) ?_
    hv'.aestronglyMeasurable ?_
  · exact ((setLIntegral_le_lintegral _ _).trans_eq (lintegral_sub_left_eq_self _ t)).trans_eq
      hk1
  · exact ((setLIntegral_le_lintegral _ _).trans_eq (lintegral_sub_right_eq_self _ τ)).trans_eq
      hk1
  · -- for `t ≥ 0` the convolution integrates a measurable function of `(t, τ)` over `τ`
    refine (StronglyMeasurable.integral_prod_right' (ν := volume)
      (((hk'.comp_measurable (measurable_fst.sub measurable_snd)).mul
        (hv'.comp_measurable measurable_snd)).indicator
        ((measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_snd).inter
          (measurableSet_le measurable_snd measurable_fst)))).aestronglyMeasurable.congr ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with t ht
    rw [intervalIntegral.integral_of_le ht, ← MeasureTheory.integral_indicator measurableSet_Ioc]
    rfl
  · filter_upwards [self_mem_ae_restrict measurableSet_Ici] with t ht
    have hm : Measurable fun τ => (Ici (0 : ℝ)).indicator (fun s => ‖k' s‖ₑ) (t - τ) * ‖v' τ‖ₑ :=
      (hK.comp (measurable_const.sub measurable_id)).mul hv'.measurable.eNorm
    rw [intervalIntegral.integral_of_le ht]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ((setLIntegral_mono hm fun τ hτ => ?_).trans
      (lintegral_mono_set fun τ (hτ : τ ∈ Ioc 0 t) => (hτ.1.le : (0 : ℝ) ≤ τ)))
    rw [eNorm_mul, indicator_of_mem (sub_nonneg.2 hτ.2 : t - τ ∈ Ici 0)]

/-- **Young's convolution inequality, discrete time**: for sequences on `ℕ` and `q ∈ [1, ∞]`,
the convolution `(k ∗ v)(n) = ∑_{j=0}^n k(n - j) v(j)` satisfies `‖k ∗ v‖_q ≤ ‖k‖₁ ‖v‖_q`, the
norms being those of `ℓ^q` (the `L^q` norms for the counting measure). -/
@[blueprint "lem:eLpNorm-convolution-nat-le"
  (title := "Young's convolution inequality, discrete time")
  (latexEnv := "lemma")
  (statement := /-- Let $q \in [1, +\infty]$ and let $k, v : \mathbb{N} \to \mathbb{R}$.  Then
    the convolution $(k * v)(n) = \sum_{j=0}^{n} k(n - j)\, v(j)$ satisfies
    \[ \|k * v\|_{q} \le \|k\|_{1}\, \|v\|_{q}, \]
    with the $\ell^q$ norms, valued in $[0, +\infty]$. -/)
  (proof := /-- As in continuous time (\cref{lem:eLpNorm-convolution-Ici-le}):
    $|(k * v)(n)| \le \sum_j K(n, j)\, |v(j)|$ with $K(n, j) = |k(n - j)|$ for $j \le n$ and
    $K(n, j) = 0$ otherwise; every row and every column of $K$ sums to at most $\|k\|_{1}$, and
    Schur's test (\cref{lem:eLpNorm-le-of-eNorm-le-lintegral-kernel}) applies. -/)]
theorem eLpNorm_convolution_nat_le {k v : ℕ → ℝ} {q : ℝ≥0∞}
    (hq : 1 ≤ q) :
    eLpNorm (fun n => ∑ j ∈ Finset.range (n + 1), k (n - j) * v j) q Measure.count ≤
      eLpNorm k 1 Measure.count * eLpNorm v q Measure.count := by
  -- Schur's test for the kernel `|k(n - j)|`, `j ≤ n`, whose rows and columns sum to at most
  -- `‖k‖₁`
  have hk1 : eLpNorm k 1 Measure.count = ∑' i, ‖k i‖ₑ := by
    rw [eLpNorm_one_eq_lintegral_eNorm (measurable_of_countable k).aestronglyMeasurable,
      lintegral_count]
  refine eLpNorm_le_of_eNorm_le_lintegral_kernel
    (K := fun n j => if j ≤ n then ‖k (n - j)‖ₑ else 0) hq (measurable_of_countable _)
    (fun n => ?_) (fun j => ?_) (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable v).aestronglyMeasurable (Eventually.of_forall fun n => ?_)
  · rw [lintegral_count, hk1, tsum_eq_sum (s := Finset.range (n + 1)) fun j hj =>
      ite_eq_right (by simpa [Nat.lt_succ_iff] using hj)]
    calc ∑ j ∈ Finset.range (n + 1), (if j ≤ n then ‖k (n - j)‖ₑ else 0)
        = ∑ j ∈ Finset.range (n + 1), ‖k (n + 1 - 1 - j)‖ₑ :=
          Finset.sum_congr rfl fun j hj => by
            rw [ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), Nat.add_sub_cancel]
      _ = ∑ i ∈ Finset.range (n + 1), ‖k i‖ₑ :=
          Finset.sum_range_reflect (fun i => ‖k i‖ₑ) (n + 1)
      _ ≤ ∑' i, ‖k i‖ₑ := sum_le_tsum _
  · rw [lintegral_count, hk1, ← (add_left_injective j).tsum_eq fun n hn => ?_]
    · simp
    · exact ⟨n - j, Nat.sub_add_cancel (by_contra fun h => hn (ite_eq_right h))⟩
  · rw [lintegral_count]
    refine (eNorm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj => ?_).trans
      (sum_le_tsum (Finset.range (n + 1))))
    rw [eNorm_mul, ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
