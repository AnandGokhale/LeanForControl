/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Contraction.Systems.Defs
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Analysis.Convex.Integral
public import Architect

/-!
# `Contraction.Norms.LipschitzAlmostEverywhere` — Lipschitz constants of locally Lipschitz maps

A locally Lipschitz map need not be differentiable everywhere, but by Rademacher's theorem it is
differentiable almost everywhere.  Its Lipschitz and one-sided Lipschitz constants on a convex set
`C` with nonempty interior are the essential suprema of `‖DF‖` and `μ(DF)` over the interior of
`C`, with `DF = fderiv ℝ F` (`lipschitzConstant_eq_essSup_norm`,
`RegularPairing.oneSidedLipschitz_eq_essSup_logNorm`).  The essential supremum is Mathlib's
`essSup` for a Haar measure restricted to `interior C`.

* `ContinuousOn.essSup_interior_eq_iSup` — for `g` continuous on `C`, the essential supremum over
  the interior is the supremum over `C`, so the two formulas extend the Jacobian test for
  continuously differentiable maps.
* The mean value formula along translated segments: almost every translate of a segment meets a
  null set only at almost no parameter (`ae_ae_translatedSegment_notMem`), and along such a
  translate `F(x + w) - F(y + w) = ∫₀¹ DF(y + w + s (x - y)) (x - y) ds`
  (`LocallyLipschitzOn.meanValue_translatedSegment`); translations tending to `0` exist
  (`LocallyLipschitzOn.frequently_meanValue_translatedSegment`).
* `LocallyLipschitzOn.ae_differentiableWithinAt_of_mem` — Rademacher's theorem on a set: a map
  locally Lipschitz on `s` is differentiable within `s` at almost every point of `s`.
* `LipschitzOnWith.ae_norm_deriv_comp_le` — the speed of a Lipschitz image of a locally
  Lipschitz curve is at most `ℓ` times the speed of the curve, at almost every time.
* `LocallyLipschitzOn.sub_mem_of_ae_fderiv_mem` — the mean value inclusion: if
  `DF(z) (x - y)` lies in a closed convex `S` at almost every `z` of an open `U ⊇ [x, y]`, then
  `F x - F y ∈ S`.
* Ordered increments on `ℝⁿ` from almost-everywhere sign conditions on the Jacobian.
* The grades of contractivity in their almost-everywhere Jacobian form.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped LogNorm Lipschitz ENNReal NNReal

/-! ### The essential supremum of a continuous function -/

section EssentialSupremum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {β : Type*} [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]

/-- **The essential supremum of a continuous function**: for `C` convex with nonempty interior and
`g` continuous on `C`, the essential supremum of `g` over the interior of `C`, for a Borel measure
positive on nonempty open sets, is the supremum of `g` over `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 4.6,
equation (4.66). -/
@[blueprint "ctds:eq:esssup-continuous"
  (title := "Essential supremum of a continuous function")
  (latexEnv := "lemma")
  (statement := /-- Let $C \subseteq E$ be convex with nonempty interior, $\nu$ a Borel measure on
    $E$ that is positive on nonempty open sets, and $g$ continuous on $C$, with values in a complete
    linear order.  Then
    \[ \operatorname*{ess\,sup}_{x \in \operatorname{int} C} g(x) = \sup_{x \in C} g(x), \]
    the essential supremum taken for $\nu$ restricted to the interior of $C$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Section~4.6,
    equation~(4.66). -/)
  (proof := /-- The essential supremum never exceeds the supremum of $g$ over the interior,
    which is at most the supremum over $C$.  Conversely, let $x \in C$ and suppose the essential
    supremum, the infimum of the almost-everywhere bounds of $g$, is below $g(x)$; then some
    $a < g(x)$ bounds $g$ almost everywhere on the interior.  By continuity,
    $\{y \in C : a < g(y)\} \supseteq V \cap C$ for an open $V \ni x$.  The interior of a convex
    set with nonempty interior is dense in it, so $V \cap \operatorname{int} C$ is a nonempty open
    set, of positive measure, on which $g > a$, a contradiction. -/)]
theorem ContinuousOn.essSup_interior_eq_iSup {ν : Measure E} [ν.IsOpenPosMeasure]
    {C : Set E} {g : E → β}
    (hg : ContinuousOn g C)
    (hCc : Convex ℝ C)
    (hCi : (interior C).Nonempty) :
    essSup g (ν.restrict (interior C)) = ⨆ x ∈ C, g x := by
  refine le_antisymm (essSup_le_of_ae_le _ ?_) (iSup₂_le fun x hx => ?_)
  · exact ae_restrict_of_forall_mem measurableSet_interior fun y hy =>
      le_biSup g (interior_subset hy)
  -- if `g x` exceeded the essential supremum, so would it some `a` with `g ≤ a` a.e. on the
  -- interior
  by_contra! hlt
  rw [essSup_eq_sInf, sInf_lt_iff] at hlt
  obtain ⟨a, ha, hax⟩ := hlt
  rw [mem_ofPred_eq, Measure.restrict_apply' measurableSet_interior] at ha
  -- `g > a` on `V ∩ C` for an open `V ∋ x`
  obtain ⟨V, hVo, hxV, hV⟩ := mem_nhdsWithin.1 ((hg x hx).eventually (lt_mem_nhds hax))
  -- the interior is dense in `C`, so `V` meets it in a nonempty open set, of positive measure
  have hx_closure : x ∈ closure (interior C) := by
    rw [hCc.closure_interior_eq_closure_of_nonempty_interior hCi]
    exact subset_closure hx
  refine ((hVo.inter isOpen_interior).measure_pos ν
    (mem_closure_iff.1 hx_closure V hVo hxV)).ne' ?_
  refine measure_mono_null ?_ ha
  exact fun z hz => ⟨hV ⟨hz.1, interior_subset hz.2⟩, hz.2⟩

end EssentialSupremum

/-! ### The mean value formula along translated segments -/

section MeanValue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- **The mean value formula along a translated segment**: for `F` locally Lipschitz on a set
`U` and differentiable at every point of `U` outside `N`, if the translated segment
`s ↦ y + w + s (x - y)`, `s ∈ [0, 1]`, lies in `U` and meets `N` for almost no `s`, then
`F(x + w) - F(y + w) = ∫₀¹ DF(y + w + s (x - y)) (x - y) ds`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 4.27(ii). -/
@[blueprint "ctds:lemma:mvt-translated:ii"
  (title := "Mean value formula along a translated segment")
  (latexEnv := "lemma")
  (statement := /-- Let $U \subseteq E$, $W$ a real Banach space, $F : E \to W$ locally
    Lipschitz on $U$ and differentiable at every point of $U \setminus N$.  Let $x, y, w \in E$
    be such that $y + w + s (x - y) \in U$ for all $s \in [0, 1]$ and
    $y + w + s (x - y) \notin N$ for almost every $s \in [0, 1]$.  Then
    \[ F(x + w) - F(y + w) = \int_0^1 DF\bigl(y + w + s (x - y)\bigr) (x - y) \, ds. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~4.27(ii). -/)
  (proof := /-- The translated segment is compact and lies in $U$, where $F$ is locally
    Lipschitz, so $F$ is Lipschitz on it and the curve $s \mapsto F(y + w + s (x - y))$ is
    Lipschitz, hence absolutely continuous, on $[0, 1]$.  At almost every $s$ the point
    $y + w + s (x - y)$ lies in $U \setminus N$, where $F$ is differentiable, and the chain rule
    gives the derivative $DF(y + w + s (x - y)) (x - y)$ of the curve.  The fundamental theorem of
    calculus for absolutely continuous curves gives the formula. -/)]
theorem LocallyLipschitzOn.meanValue_translatedSegment {U N : Set E} {F : E → W}
    (hF : LocallyLipschitzOn U F)
    (hdiff : ∀ z ∈ U \ N, DifferentiableAt ℝ F z)
    {x y w : E}
    (hw : ∀ s ∈ Icc (0 : ℝ) 1, y + w + s • (x - y) ∈ U)
    (havoid : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) 1)), y + w + s • (x - y) ∉ N) :
    F (x + w) - F (y + w) = ∫ s in (0 : ℝ)..1, fderiv ℝ F (y + w + s • (x - y)) (x - y) := by
  set γ : ℝ → W := fun s => F (y + w + s • (x - y))
  set g : ℝ → W := fun s => fderiv ℝ F (y + w + s • (x - y)) (x - y)
  -- the segment is compact and lies in `U`, so `F` is Lipschitz on it and `γ` on `[0, 1]`
  have hpath : LipschitzWith ‖x - y‖₊ fun s : ℝ => y + w + s • (x - y) :=
    LipschitzWith.of_dist_le_mul fun s t => by
      rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.dist_eq, Real.norm_eq_abs,
        coe_nnNorm, mul_comm]
  obtain ⟨K, hK⟩ := (hF.mono (image_subset_iff.2 hw)).exists_lipschitzOnWith_of_compact
    (isCompact_Icc.image hpath.continuous)
  have hγ : LipschitzOnWith (K * ‖x - y‖₊) γ (Icc 0 1) :=
    hK.comp hpath.lipschitzOnWith (mapsTo_image _ _)
  -- at almost every `s ∈ [0, 1]`, the point lies in `U \ N` and the chain rule gives
  -- `γ' s = g s`
  have hderiv : ∀ᵐ s, s ∈ Icc (0 : ℝ) 1 → HasDerivAt γ (g s) s := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 havoid] with s hs hs01
    simpa [γ, g, Function.comp_def] using
      (hdiff _ ⟨hw s hs01, hs hs01⟩).hasFDerivAt.comp_hasDerivAt s
        (((hasDerivAt_id s).smul_const (x - y)).const_add (y + w))
  -- `g` is integrable on `[0, 1]`: it agrees a.e. with `deriv γ` and is bounded by `K ‖x - y‖`
  have hg : IntervalIntegrable g volume 0 1 := by
    have hderiv' : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)), HasDerivAt γ (g s) s :=
      (ae_restrict_iff' measurableSet_Ioo).2 (hderiv.mono fun s hs hs01 =>
        hs (Ioo_subset_Icc_self hs01))
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      (Integrable.mono' (integrable_const ((K * ‖x - y‖₊ : ℝ≥0) : ℝ)) ?_ ?_)
    · exact (stronglyMeasurable_deriv γ).aestronglyMeasurable.congr
        (hderiv'.mono fun s hs => hs.deriv)
    · filter_upwards [hderiv', ae_restrict_mem measurableSet_Ioo] with s hs hs01
      exact hs.le_of_lipschitzOn (Icc_mem_nhds hs01.1 hs01.2) hγ
  -- `γ` minus the primitive of `g` is absolutely continuous with derivative `0` a.e. on `[0, 1]`,
  -- hence constant
  have hac : AbsolutelyContinuousOnInterval (fun s => γ s - ∫ τ in (0 : ℝ)..s, g τ) 0 1 :=
    (uIcc_of_le (zero_le_one' ℝ) ▸ hγ).absolutelyContinuousOnInterval.sub
      (hg.absolutelyContinuousOnInterval_primitive left_mem_uIcc)
  obtain ⟨c, hc⟩ := hac.const_of_ae_hasDerivAt_zero (by
    filter_upwards [hderiv, hg.ae_hasDerivAt_integral] with s hs hprim hsI
    have hs01 : s ∈ Icc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one] at hsI
    simpa using (hs hs01).fun_sub (hprim hsI 0 left_mem_uIcc))
  -- comparing the constant at `s = 0` and `s = 1`
  have h0 : F (y + w) = c := by simpa [γ] using hc 0 left_mem_uIcc
  have h1 : F (x + w) - ∫ s in (0 : ℝ)..1, g s = c := by
    simpa [γ, show y + w + (x - y) = x + w by abel] using hc 1 right_mem_uIcc
  rw [h0, ← h1, sub_sub_cancel]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ν : Measure E} [ν.IsAddHaarMeasure]

/-- **Rademacher's theorem**, local form: a map between finite-dimensional spaces that is locally
Lipschitz on `s` is differentiable within `s` at almost every point of `s`. -/
@[blueprint "lem:locallyLipschitzOn-ae-differentiableWithinAt"
  (title := "Rademacher's theorem for locally Lipschitz maps")
  (latexEnv := "lemma")
  (statement := /-- Let $E$ and $F$ be finite-dimensional real normed spaces, $\nu$ a Haar measure
    on $E$, and $f : E \to F$ locally Lipschitz on $S \subseteq E$.  Then $f$ is differentiable
    within $S$ at almost every point of $S$. -/)
  (proof := /-- Every point of $S$ is the center of a ball $B$ such that $f$ is Lipschitz on
    $S \cap B$, where Rademacher's theorem applies.  Countably many of these sets cover $S$
    (Lindel\"of), and at a point of the open ball $B$, differentiability within $S \cap B$ is
    differentiability within $S$. -/)]
theorem LocallyLipschitzOn.ae_differentiableWithinAt_of_mem {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ν : Measure E}
    [ν.IsAddHaarMeasure] {f : E → F} {s : Set E}
    (hf : LocallyLipschitzOn s f) :
    ∀ᵐ x ∂ν, x ∈ s → DifferentiableWithinAt ℝ f s x := by
  have hε : ∀ x ∈ s, ∃ ε > 0, ∃ K, LipschitzOnWith K f (s ∩ Metric.ball x ε) := fun x hx => by
    obtain ⟨K, t, ht, hft⟩ := hf hx
    obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhdsWithin_iff.1 ht
    exact ⟨ε, hε, K, hft.mono fun y hy => hεt ⟨hy.2, hy.1⟩⟩
  choose! ε hε K hK using hε
  -- Lindelöf: countably many of the sets `s ∩ ball x (ε x)` cover `s`
  obtain ⟨c, hcs, hc, hsc⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun x => s ∩ Metric.ball x (ε x)) fun x hx =>
      inter_mem_nhdsWithin s (Metric.ball_mem_nhds x (hε x hx))
  filter_upwards [(ae_ball_iff hc).2 fun z hz =>
    (hK z (hcs hz)).ae_differentiableWithinAt_of_mem] with x hx hxs
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hsc hxs)
  exact (hx z hz hxz).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin s (Metric.isOpen_ball.mem_nhds hxz.2))

/-- **The speed of a Lipschitz image of a curve**: if `T` is `ℓ`-Lipschitz on `𝒰` and the curve
`x` in a finite-dimensional space is locally Lipschitz on `[0, ∞)` with values in `𝒰`, then at
almost every `t ≥ 0` the curve `T ∘ x` is differentiable, with speed at most `ℓ` times the speed
of `x`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.2 (ii). -/
@[blueprint "ctds:ex:cts-Lip:ii"
  (title := "The speed of a Lipschitz image of a curve")
  (latexEnv := "lemma")
  (statement := /-- Let $\mathcal{X}$ and $\mathcal{Y}$ be finite-dimensional normed spaces,
    $T : \mathcal{X} \to \mathcal{Y}$ $\ell$-Lipschitz on $\mathcal{U} \subseteq \mathcal{X}$,
    and $x : [0, \infty) \to \mathcal{U}$ locally Lipschitz.  Then for almost every $t \ge 0$,
    $y = T \circ x$ is differentiable at $t$ and
    \[ \|\dot y(t)\|_{\mathcal{Y}} \le \ell\, \|\dot x(t)\|_{\mathcal{X}}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E1.2~(ii). -/)
  (proof := /-- By \cref{ctds:ex:cts-Lip:i} and Rademacher's theorem on a set
    (\cref{lem:locallyLipschitzOn-ae-differentiableWithinAt}), $x$ and $y$ are differentiable at
    almost every $t > 0$.  At such a $t$, for $s \ge 0$,
    $\|y(s) - y(t)\| \le \ell\, \|x(s) - x(t)\|$, as $x(s), x(t) \in \mathcal{U}$; dividing by
    $|s - t|$ and letting $s \to t$ gives $\|\dot y(t)\| \le \ell \|\dot x(t)\|$. -/)]
theorem LipschitzOnWith.ae_norm_deriv_comp_le {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {T : X → Y} {ℓ : ℝ≥0} {𝒰 : Set X} {x : ℝ → X}
    (hT : LipschitzOnWith ℓ T 𝒰)
    (hx : LocallyLipschitzOn (Ici 0) x)
    (hx𝒰 : MapsTo x (Ici 0) 𝒰) :
    ∀ᵐ t ∂(volume.restrict (Ici 0)),
      DifferentiableAt ℝ (T ∘ x) t ∧ ‖deriv (T ∘ x) t‖ ≤ ℓ * ‖deriv x t‖ := by
  -- Rademacher's theorem on `[0, ∞)` for `x` and for `y = T ∘ x`, and `t ≠ 0` almost surely
  rw [ae_restrict_iff' measurableSet_Ici]
  filter_upwards [hx.ae_differentiableWithinAt_of_mem (ν := volume),
    (hT.locallyLipschitzOn_comp hx hx𝒰).ae_differentiableWithinAt_of_mem (ν := volume),
    compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t hxt hyt ht0 ht
  have hIci : Ici (0 : ℝ) ∈ 𝓝 t := Ici_mem_nhds (lt_of_le_of_ne ht (Ne.symm ht0))
  have hyd := (hyt ht).differentiableAt hIci
  refine ⟨hyd, ?_⟩
  -- pass to the limit in `‖y(s) - y(t)‖ / |s - t| ≤ ℓ ‖x(s) - x(t)‖ / |s - t|`, `s ≥ 0`
  refine le_of_tendsto_of_tendsto (hasDerivAt_iff_tendsto_slope.1 hyd.hasDerivAt).norm
    ((hasDerivAt_iff_tendsto_slope.1 ((hxt ht).differentiableAt hIci).hasDerivAt).norm.const_mul
      (ℓ : ℝ)) ?_
  filter_upwards [nhdsWithin_le_nhds hIci] with s hs
  simp only [slope_def_module, norm_smul, Function.comp_apply]
  rw [mul_left_comm]
  gcongr
  exact hT.norm_sub_le (hx𝒰 hs) (hx𝒰 ht)

/-- **Almost every translated segment avoids a null set**: for a null set `N` and `x, y ∈ E`, for
almost every `w`, the point `y + w + s (x - y)` lies outside `N` for almost every `s ∈ [0, 1]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 4.27(i). -/
@[blueprint "ctds:lemma:mvt-translated:i:avoid"
  (title := "Translated segments avoid a null set")
  (latexEnv := "lemma")
  (statement := /-- Let $E$ be a finite-dimensional real normed space with a Haar measure $\nu$
    (on $\mathbb{R}^n$, Lebesgue measure), $N \subseteq E$ a null set, and $x, y \in E$.  Then,
    for almost every $w \in E$,
    \[ y + w + s (x - y) \notin N \quad \text{for almost every } s \in [0, 1]. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~4.27(i). -/)
  (proof := /-- Every null set is contained in a Borel null set, so we may assume $N$ Borel;
    then $(w, s) \mapsto \mathbf{1}_N(y + w + s (x - y))$ is jointly measurable.  For each fixed
    $s$, translation invariance of $\nu$ gives $\int \mathbf{1}_N(y + w + s (x - y)) \, dw =
    \nu(N) = 0$.  Integrating over $s \in [0, 1]$ and applying Tonelli's theorem,
    $\int \int_0^1 \mathbf{1}_N(y + w + s (x - y)) \, ds \, dw = 0$, so the inner integral
    vanishes for almost every $w$. -/)]
theorem ae_ae_translatedSegment_notMem {N : Set E}
    (hN : ν N = 0)
    (x y : E) :
    ∀ᵐ w ∂ν, ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) 1)), y + w + s • (x - y) ∉ N := by
  -- enlarge `N` to a Borel null set `N'`
  obtain ⟨N', hNN', hN'm, hN'0⟩ := exists_measurable_superset_of_null hN
  -- for each `s`, the `w` with `y + w + s (x - y) ∈ N'` form a translate of `N'`, a null set;
  -- by Tonelli the pairs `(w, s)` with `y + w + s (x - y) ∈ N'` form a null set
  have hprod : (ν.prod (volume.restrict (Icc (0 : ℝ) 1)))
      ((fun q : E × ℝ => y + q.1 + q.2 • (x - y)) ⁻¹' N') = 0 := by
    have h (s : ℝ) : ν ((fun w : E => (w, s)) ⁻¹'
        ((fun q : E × ℝ => y + q.1 + q.2 • (x - y)) ⁻¹' N')) = 0 := by
      rw [preimage_preimage, show (fun w : E => y + (w, s).1 + (w, s).2 • (x - y)) =
        fun w => w + (y + s • (x - y)) by ext; simp only; abel, measure_preimage_add_right]
      exact hN'0
    rw [Measure.prod_apply_symm (hN'm.preimage (by fun_prop))]
    simp_rw [h, lintegral_zero]
  filter_upwards [Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.1 hprod)] with w hw
  filter_upwards [hw] with s hs hsN
  exact hs (hNN' hsN)

/-- A segment is compact. -/
private lemma isCompact_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) :
    IsCompact (segment ℝ x y) := by
  rw [← convexHull_pair]
  exact (toFinite _).isCompact_convexHull ℝ

/-- Translates of the segment `[x, y]` by `‖w‖ < r` lie in its `r`-thickening. -/
private lemma add_mem_thickening_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y w : E} {r : ℝ} (hw : w ∈ Metric.ball 0 r) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    y + w + s • (x - y) ∈ Metric.thickening r (segment ℝ x y) := by
  rw [← add_ball_zero, add_right_comm]
  exact add_mem_add ((convex_segment x y).add_smul_sub_mem (right_mem_segment ℝ x y)
    (left_mem_segment ℝ x y) hs) hw

/-- **Small translates of a segment stay in an open set**: for `U` open and a segment
`[x, y] ⊆ U`, there is `ε > 0` such that, for every `w` with `‖w‖ ≤ ε`, the translated segment
`s ↦ y + w + s (x - y)`, `s ∈ [0, 1]`, lies in `U`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 4.27(i). -/
@[blueprint "ctds:lemma:mvt-translated:i:subset"
  (title := "Small translates of a segment stay in an open set")
  (latexEnv := "lemma")
  (statement := /-- Let $E$ be a real normed space, $U \subseteq E$ open, and $x, y \in E$ with
    $[x, y] \subseteq U$.  Then there exists $\varepsilon > 0$ such that, for every $w$ with
    $\|w\| \le \varepsilon$, the translated segment $[x + w, y + w]$ is contained in $U$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~4.27(i). -/)
  (proof := /-- The segment $[x, y]$ is compact and lies in the open set $U$, so some
    $r$-thickening of it lies in $U$; every translate of the segment by $\|w\| \le r/2$ lies in
    that thickening, and we take $\varepsilon = r/2$. -/)]
theorem exists_pos_translatedSegment_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U) {x y : E} (hxy : segment ℝ x y ⊆ U) :
    ∃ ε > 0, ∀ w : E, ‖w‖ ≤ ε → ∀ s ∈ Icc (0 : ℝ) 1, y + w + s • (x - y) ∈ U := by
  -- a thickening of the compact segment lies in the open set `U`
  obtain ⟨r, hr, hrU⟩ := (isCompact_segment x y).exists_thickening_subset_open hU hxy
  refine ⟨r / 2, half_pos hr, fun w hw s hs => hrU (add_mem_thickening_segment ?_ hs)⟩
  rw [mem_ball_zero_iff]
  linarith

/-- **Translations arbitrarily close to `0` along which the mean value formula holds**: for `F`
locally Lipschitz on an open set `U` and differentiable at every point of `U` outside a null set
`N`, and a segment `[x, y] ⊆ U`, every neighborhood of `0` contains a translation `w` whose
translated segment meets `N` for almost no parameter and along which
`F(x + w) - F(y + w) = ∫₀¹ DF(y + w + s (x - y)) (x - y) ds`; so there is a sequence of such
translations tending to `0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 4.27(iii). -/
@[blueprint "ctds:lemma:mvt-translated:iii"
  (title := "Mean value formula along translations tending to zero")
  (latexEnv := "lemma")
  (statement := /-- Let $E$ be a finite-dimensional real normed space with a Haar measure, $W$ a
    real Banach space, $U \subseteq E$ open, $F : E \to W$ locally Lipschitz on $U$, and
    $N \subseteq E$ a null set such that $F$ is differentiable at every point of
    $U \setminus N$.  Let $x, y \in E$ with $[x, y] \subseteq U$.  Then every neighborhood of
    $0$ contains a $w$ such that $y + w + s (x - y) \notin N$ for almost every $s \in [0, 1]$
    and
    \[ F(x + w) - F(y + w) = \int_0^1 DF\bigl(y + w + s (x - y)\bigr) (x - y) \, ds. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~4.27(iii). -/)
  (proof := /-- The segment $[x, y]$ is compact and lies in the open set $U$, so there is
    $r > 0$ with $y + w + s (x - y) \in U$ for all $\|w\| \le r$ and $s \in [0, 1]$.  By
    \cref{ctds:lemma:mvt-translated:i:avoid}, the translations $w$ whose segment meets $N$ for
    almost no $s$ have full measure, and every ball of positive radius has positive measure;
    so every ball of radius at most $r$ about $0$ contains such a $w$, and
    \cref{ctds:lemma:mvt-translated:ii} gives the formula along it. -/)]
theorem LocallyLipschitzOn.frequently_meanValue_translatedSegment {U N : Set E} {F : E → W}
    (hU : IsOpen U)
    (hF : LocallyLipschitzOn U F)
    (hN : ν N = 0)
    (hdiff : ∀ z ∈ U \ N, DifferentiableAt ℝ F z)
    {x y : E}
    (hxy : segment ℝ x y ⊆ U) :
    ∃ᶠ w in 𝓝 0,
      (∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) 1)), y + w + s • (x - y) ∉ N) ∧
        F (x + w) - F (y + w) = ∫ s in (0 : ℝ)..1, fderiv ℝ F (y + w + s • (x - y)) (x - y) := by
  -- the segment is compact and lies in the open set `U`, so translates by `‖w‖ < r` stay in `U`
  obtain ⟨r, hr, hrU⟩ := (isCompact_segment x y).exists_thickening_subset_open hU hxy
  -- the translations whose segment avoids `N` have full measure, and every ball has positive
  -- measure, so every ball about `0` of radius at most `r` contains one
  refine Filter.frequently_iff.2 fun hS => ?_
  obtain ⟨ρ, hρ, hρS⟩ := Metric.mem_nhds_iff.1 hS
  obtain ⟨w, hwb, hwN⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (Metric.isOpen_ball.measure_pos ν (Metric.nonempty_ball (x := (0 : E)).2 (lt_min hr hρ))).ne'
    (ae_restrict_of_ae (ae_ae_translatedSegment_notMem hN x y))
  refine ⟨w, hρS (Metric.ball_subset_ball (min_le_right _ _) hwb), hwN, ?_⟩
  exact hF.meanValue_translatedSegment hdiff (fun s hs =>
    hrU (add_mem_thickening_segment (Metric.ball_subset_ball (min_le_left _ _) hwb) hs)) hwN

end MeanValue

/-! ### Lipschitz and one-sided Lipschitz constants as essential suprema -/

section Jacobian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  {C : Set E} {F : E → E}

/-- **Mean value inclusion for locally Lipschitz maps**: for `F` locally Lipschitz on an open set
`U` and a segment `[x, y] ⊆ U`, if `DF(z) (x - y)` lies in a closed convex set `S` at almost every
`z ∈ U`, then `F x - F y ∈ S`. -/
@[blueprint "lem:locallyLipschitzOn-sub-mem-of-ae-fderiv-mem"
  (title := "Mean value inclusion for locally Lipschitz maps")
  (latexEnv := "lemma")
  (statement := /-- Let $E$ and $W$ be finite-dimensional real normed spaces, $\nu$ a Haar measure
    on $E$, $U \subseteq E$ open, $F : E \to W$ locally Lipschitz on $U$, and $S \subseteq W$
    closed and convex.  If $[x, y] \subseteq U$ and $DF(z) (x - y) \in S$ for almost every
    $z \in U$, then $F(x) - F(y) \in S$. -/)
  (proof := /-- Let $N$ be the null set of points of $U$ where $F$ is not differentiable
    (\cref{lem:locallyLipschitzOn-ae-differentiableWithinAt}) or $DF(z) (x - y) \notin S$.  By
    \cref{ctds:lemma:mvt-translated:iii} there are translations $w \to 0$ with
    $F(x + w) - F(y + w) = \int_0^1 DF(y + w + s (x - y)) (x - y) \, ds$, the integrand lying in
    $S$ for almost every $s$.  For small $w$ the translated segment lies in a compact neighborhood
    of $[x, y]$ in $U$ on which $F$ is Lipschitz, so the integrand is bounded, and its integral, a
    mean of points of the closed convex set $S$, lies in $S$.  As $w \to 0$,
    $F(x + w) - F(y + w) \to F(x) - F(y)$, which lies in $S$ since $S$ is closed. -/)]
theorem LocallyLipschitzOn.sub_mem_of_ae_fderiv_mem {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] {U : Set E} {S : Set W} {F : E → W}
    (hU : IsOpen U)
    (hF : LocallyLipschitzOn U F)
    (hS : Convex ℝ S)
    (hSc : IsClosed S)
    {x y : E}
    (hxy : segment ℝ x y ⊆ U)
    (hDF : ∀ᵐ z ∂(ν.restrict U), fderiv ℝ F z (x - y) ∈ S) :
    F x - F y ∈ S := by
  borelize W
  -- `N`: the points of `U` where `F` is not differentiable or `DF (x - y) ∉ S`, a null set
  set N := {z | ¬(z ∈ U → DifferentiableAt ℝ F z ∧ fderiv ℝ F z (x - y) ∈ S)}
  have hN : ν N = 0 := by
    refine ae_iff.1 ?_
    filter_upwards [hF.ae_differentiableWithinAt_of_mem (ν := ν),
      (ae_restrict_iff' hU.measurableSet).1 hDF] with z hd hz hzU
    exact ⟨(hd hzU).differentiableAt (hU.mem_nhds hzU), hz hzU⟩
  -- `F` is Lipschitz, with some `K`, on a compact neighborhood `cthickening δ [x, y]` of the
  -- segment in `U`; translates of the segment by `‖w‖ < δ` lie in its interior
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_segment x y).exists_cthickening_subset_open hU hxy
  obtain ⟨K, hK⟩ := (hF.mono hδU).exists_lipschitzOnWith_of_compact
    ((isCompact_segment x y).cthickening (r := δ))
  have hnhds (w : E) (hw : w ∈ Metric.ball 0 δ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      Metric.cthickening δ (segment ℝ x y) ∈ 𝓝 (y + w + s • (x - y)) :=
    mem_of_superset (Metric.isOpen_thickening.mem_nhds (add_mem_thickening_segment hw hs))
      (Metric.thickening_subset_cthickening _ _)
  -- `F (x + w) - F (y + w) → F x - F y` as `w → 0`, and `S` is closed
  have hFx := hF.continuousOn.continuousAt (hU.mem_nhds (hxy (left_mem_segment ℝ x y)))
  have hFy := hF.continuousOn.continuousAt (hU.mem_nhds (hxy (right_mem_segment ℝ x y)))
  refine hSc.mem_of_frequently_of_tendsto (f := fun w => F (x + w) - F (y + w)) ?_ (by
    simpa [Function.comp_def] using (hFx.comp_of_eq (by fun_prop) (add_zero x)).tendsto.sub
      (hFy.comp_of_eq (by fun_prop) (add_zero y)).tendsto)
  -- along translations `w → 0` given by the translated mean value formula, the increment is the
  -- mean of `DF (x - y)` over a segment avoiding `N`, a mean of points of `S`
  refine ((hF.frequently_meanValue_translatedSegment hU hN (fun z hz => (not_not.1 hz.2 hz.1).1)
    hxy).and_eventually (Metric.ball_mem_nhds 0 hδ)).mono fun w ⟨⟨havoid, heq⟩, hw⟩ => ?_
  rw [heq, intervalIntegral.integral_of_le zero_le_one]
  have : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  refine hS.integral_mem hSc ?_ (Integrable.mono' (integrable_const ((K : ℝ) * ‖x - y‖))
    ((measurable_fderiv_apply_const ℝ F (x - y)).comp (by fun_prop)).aestronglyMeasurable ?_)
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self havoid,
      ae_restrict_mem measurableSet_Ioc] with s hs hsI
    exact (not_not.1 hs (hδU (mem_of_mem_nhds (hnhds w hw s (Ioc_subset_Icc_self hsI))))).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (norm_fderiv_le_of_lipschitzOn ℝ (hnhds w hw s (Ioc_subset_Icc_self hs)) hK) (norm_nonneg _))

/-- The essential supremum is at most `c` exactly when `f ≤ c` almost everywhere. -/
private lemma essSup_le_iff_ae_le {α β : Type*} [MeasurableSpace α] {ν : Measure α}
    [CompleteLinearOrder β] [TopologicalSpace β] [FirstCountableTopology β] [OrderTopology β]
    {f : α → β} {c : β} :
    essSup f ν ≤ c ↔ ∀ᵐ x ∂ν, f x ≤ c :=
  ⟨fun h => (ae_le_essSup (f := f)).mono fun _ hx => hx.trans h, essSup_le_of_ae_le c⟩

/-- **Passing to the boundary**: for `x, y ∈ C`, a point `p` of the interior of the convex set
`C` and `F` continuous on `C`, a closed condition `P (F x' - F y') t` that holds at the interior
points `x' = x + t (p - x)` and `y' = y + t (p - y)` for every `t ∈ (0, 1)` holds at
`P (F x - F y) 0`. -/
private lemma mem_of_interior_increments {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] {C : Set E} {F : E → W} {p x y : E} {P : W → ℝ → Prop}
    (hCc : Convex ℝ C) (hF : ContinuousOn F C) (hp : p ∈ interior C) (hx : x ∈ C) (hy : y ∈ C)
    (hP : IsClosed {q : W × ℝ | P q.1 q.2})
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, x + t • (p - x) ∈ interior C → y + t • (p - y) ∈ interior C →
      P (F (x + t • (p - x)) - F (y + t • (p - y))) t) :
    P (F x - F y) 0 := by
  -- `F (a + t (p - a)) → F a` as `t → 0⁺`, along the segment from `a ∈ C` to `p`
  have hmove (a : E) (ha : a ∈ C) :
      Tendsto (fun t : ℝ => F (a + t • (p - a))) (𝓝[>] 0) (𝓝 (F a)) := by
    have hc : ContinuousOn (fun t : ℝ => F (a + t • (p - a))) (Icc 0 1) :=
      hF.comp (by fun_prop) fun t ht => hCc.add_smul_sub_mem ha (interior_subset hp) ht
    simpa using ((hc 0 (left_mem_Icc.2 zero_le_one)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT one_pos)).tendsto
  refine hP.mem_of_tendsto (((hmove x hx).sub (hmove y hy)).prodMk_nhds
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)) ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
  exact h t ht (hCc.add_smul_sub_mem_interior hx hp ⟨ht.1, ht.2.le⟩)
    (hCc.add_smul_sub_mem_interior hy hp ⟨ht.1, ht.2.le⟩)

/-- **`Lip` of a locally Lipschitz map as an essential supremum**: on a convex set `C` with
nonempty interior, for `F` locally Lipschitz on `C`, `Lip F on C` is the essential supremum of
`‖DF(x)‖` over the interior of `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 4.28,
equation (4.69a). -/
@[blueprint "ctds:eq:Lip-ae-Jacobian"
  (title := "Minimal Lipschitz constant of a locally Lipschitz map")
  (statement := /-- Let $E$ be a finite-dimensional real normed space with a Haar measure (on
    $\mathbb{R}^n$, Lebesgue measure), $C \subseteq E$ convex with nonempty interior, and
    $F : E \to E$ locally Lipschitz on $C$.  Then, with $+\infty$ allowed,
    \[ \operatorname{Lip}(F) = \operatorname*{ess\,sup}_{x \in \operatorname{int} C} \|DF(x)\| \]
    on $C$ (\cref{def:lipschitzConstant}), where $DF(x)$ is the derivative of $F$ at $x$, defined
    at almost every $x$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~4.28,
    equation~(4.69a). -/)
  (proof := /-- Upper bound: let $\ell$ be a finite bound of $\|DF\|$ almost everywhere on the
    interior.  For $x, y$ in the interior, $DF(z) (x - y)$ lies in the closed ball of radius
    $\ell \|x - y\|$ for almost every interior $z$, so the mean value inclusion
    (\cref{lem:locallyLipschitzOn-sub-mem-of-ae-fderiv-mem}) on the open convex interior gives
    $\|F(x) - F(y)\| \le \ell \|x - y\|$.  For $x, y \in C$, fix $z$ in the interior;
    $x_\varepsilon = x + \varepsilon (z - x)$ and $y_\varepsilon$ likewise lie in the interior for
    $\varepsilon \in (0, 1)$, with $x_\varepsilon - y_\varepsilon = (1 - \varepsilon)(x - y)$;
    continuity of $F$ on $C$ and $\varepsilon \to 0^+$ give the bound on $C$.  Lower bound: at
    every point $x$ of the interior, $F$ is $\operatorname{Lip}(F)$-Lipschitz on the neighborhood
    $C$ of $x$, so $\|DF(x)\| \le \operatorname{Lip}(F)$ (at points where $F$ is not
    differentiable, $DF(x) = 0$). -/)]
theorem lipschitzConstant_eq_essSup_norm
    (hCc : Convex ℝ C)
    (hCi : (interior C).Nonempty)
    (hF : LocallyLipschitzOn C F) :
    Lip F on C = essSup (fun x => ENNReal.ofReal ‖fderiv ℝ F x‖) (ν.restrict (interior C)) := by
  refine le_antisymm ?_ ?_
  · -- upper bound: a finite bound `ℓ` of `‖DF‖` almost everywhere on the interior is a Lipschitz
    -- constant
    rcases eq_or_ne (essSup (fun x => ENNReal.ofReal ‖fderiv ℝ F x‖) (ν.restrict (interior C))) ⊤
      with htop | htop
    · rw [htop]
      exact le_top
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ≥0, (ℓ : ℝ≥0∞) =
        essSup (fun x => ENNReal.ofReal ‖fderiv ℝ F x‖) (ν.restrict (interior C)) :=
      ⟨_, ENNReal.coe_toNNReal htop⟩
    rw [← hℓ, lipschitzConstant_le_iff]
    have hbound : ∀ᵐ z ∂(ν.restrict (interior C)), ‖fderiv ℝ F z‖ ≤ ℓ :=
      (essSup_le_iff_ae_le.1 hℓ.ge).mono fun z hz => ENNReal.ofReal_le_coe.1 hz
    -- on the interior, the increments lie in the ball of radius `ℓ ‖x - y‖`
    have hint (x : E) (hx : x ∈ interior C) (y : E) (hy : y ∈ interior C) :
        ‖F x - F y‖ ≤ ℓ * ‖x - y‖ := by
      simpa using (hF.mono interior_subset).sub_mem_of_ae_fderiv_mem isOpen_interior
        (convex_closedBall (0 : E) (ℓ * ‖x - y‖)) Metric.isClosed_closedBall
        (hCc.interior.segment_subset hx hy) (hbound.mono fun z hz => by
          simpa using (fderiv ℝ F z).le_of_opNorm_le hz (x - y))
    -- on `C`: pass to the boundary through the interior points `x + t (z - x)` and
    -- `y + t (z - y)`, `t ∈ (0, 1)`, whose difference is `(1 - t) (x - y)`
    obtain ⟨z, hz⟩ := hCi
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    simpa [dist_eq_norm] using mem_of_interior_increments
      (P := fun u t => ‖u‖ ≤ ℓ * ((1 - t) * ‖x - y‖)) hCc hF.continuousOn hz hx hy
      (isClosed_le (by fun_prop) (by fun_prop)) fun t ht hxt hyt => by
        have h := hint _ hxt _ hyt
        rwa [show x + t • (z - x) - (y + t • (z - y)) = (1 - t) • (x - y) by module, norm_smul,
          Real.norm_of_nonneg (sub_pos.2 ht.2).le] at h
  · -- lower bound: at every interior point, `‖DF‖` is at most a Lipschitz constant on a
    -- neighborhood
    rcases eq_or_ne (Lip F on C) ⊤ with htop | htop
    · rw [htop]
      exact le_top
    refine essSup_le_of_ae_le _ (ae_restrict_of_forall_mem measurableSet_interior fun z hz => ?_)
    exact ENNReal.ofReal_le_of_le_toReal (norm_fderiv_le_of_lipschitzOn ℝ
      (mem_interior_iff_mem_nhds.1 hz) (lipschitzOnWith_lipschitzConstant htop))

/-- **`osL` of a locally Lipschitz map as an essential supremum, for every regular pairing**: on a
convex set `C` with nonempty interior, for `F` locally Lipschitz on `C`,
`p.oneSidedLipschitz C F` is the essential supremum of `μ(DF(x))` over the interior of `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 4.28,
equation (4.69b). -/
@[blueprint "ctds:eq:osL-ae-Jacobian-appendix"
  (title := "One-sided Lipschitz constant of a locally Lipschitz map")
  (statement := /-- Let $E$ be a nontrivial finite-dimensional real normed space with a Haar
    measure (on $\mathbb{R}^n$, Lebesgue measure) and a regular pairing
    (\cref{def:regularPairing}), $C \subseteq E$ convex with nonempty interior, and
    $F : E \to E$ locally Lipschitz on $C$.  Then, with $+\infty$ allowed,
    \[ \operatorname{osL}(F) = \operatorname*{ess\,sup}_{x \in \operatorname{int} C}
      \mu\bigl(DF(x)\bigr) \]
    on $C$ (\cref{ctds:eq:osLip} and \cref{def:logNorm}), where $DF(x)$ is the derivative of $F$
    at $x$, defined at almost every $x$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~4.28,
    equation~(4.69b). -/)
  (proof := /-- As for \cref{ctds:eq:Lip-ae-Jacobian}, with the norm replaced by the pairing and
    the induced norm by the log norm.  The pairing is continuous in its first argument, by
    subadditivity and Cauchy--Schwarz: $|\pair{u}{v} - \pair{u'}{v}| \le \|u - u'\| \, \|v\|$.
    Upper bound: if $\mu(DF) \le c$ almost everywhere on the interior, then for $x, y$ in the
    interior and $v = x - y$, Lumer's inequality (\cref{thm:regularPairing-pairing-le-logNorm})
    puts $DF(z) v$ in the half-space $\{u : \pair{u}{v} \le c \|v\|^2\}$ for almost every interior
    $z$; the half-space is convex, by subadditivity and positive homogeneity of the pairing in its
    first argument, and closed, so the mean value inclusion
    (\cref{lem:locallyLipschitzOn-sub-mem-of-ae-fderiv-mem}) gives
    $\pair{F(x) - F(y)}{v} \le c \|v\|^2$.  Pass to the boundary of $C$ through
    $x_\varepsilon, y_\varepsilon$, removing the factor $1 - \varepsilon$ from the second argument
    by homogeneity.  Lower bound: at a differentiability point $x$ of the interior (almost every
    point, by \cref{lem:locallyLipschitzOn-ae-differentiableWithinAt}), $C$ is a neighbourhood of
    $x$, so $\mu(DF(x)) \le \operatorname{osL}(F)$
    (\cref{lem:logNorm-le-of-oneSidedLipschitz-le}). -/)]
theorem RegularPairing.oneSidedLipschitz_eq_essSup_logNorm [Nontrivial E] (p : RegularPairing E)
    (hCc : Convex ℝ C)
    (hCi : (interior C).Nonempty)
    (hF : LocallyLipschitzOn C F) :
    p.oneSidedLipschitz C F =
      essSup (fun x => (μ (fderiv ℝ F x) : EReal)) (ν.restrict (interior C)) := by
  refine le_antisymm (EReal.le_of_forall_lt_iff_le.1 fun b hb => ?_)
    (EReal.le_of_forall_lt_iff_le.1 fun b hb => ?_)
  · -- upper bound: `μ (DF) ≤ b` almost everywhere on the interior gives the pairing bound with `b`
    have hbound : ∀ᵐ z ∂(ν.restrict (interior C)), μ (fderiv ℝ F z) ≤ b :=
      (essSup_le_iff_ae_le.1 hb.le).mono fun z hz => EReal.coe_le_coe_iff.1 hz
    -- on the interior, the increments lie in the half-space `⟦u; x - y⟧ ≤ b ‖x - y‖²`, convex by
    -- subadditivity and homogeneity of the pairing, closed by its continuity; Lumer's inequality
    -- puts `DF(z) (x - y)` there
    have hint (x : E) (hx : x ∈ interior C) (y : E) (hy : y ∈ interior C) :
        p (F x - F y) (x - y) ≤ b * ‖x - y‖ ^ 2 := by
      refine (hF.mono interior_subset).sub_mem_of_ae_fderiv_mem
        (S := {u | p u (x - y) ≤ b * ‖x - y‖ ^ 2}) isOpen_interior
        (fun u hu v hv a c ha hc hac => ?_) (isClosed_le (p.continuous_left _) continuous_const)
        (hCc.interior.segment_subset hx hy) (hbound.mono fun z hz =>
          (p.pairing_le_logNorm _ _).trans (mul_le_mul_of_nonneg_right hz (sq_nonneg _)))
      calc p (a • u + c • v) (x - y) ≤ a * p u (x - y) + c * p v (x - y) := by
            rw [← p.smul_left a ha, ← p.smul_left c hc]
            exact p.add_left_le _ _ _
        _ ≤ a * (b * ‖x - y‖ ^ 2) + c * (b * ‖x - y‖ ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hc)
        _ = b * ‖x - y‖ ^ 2 := by rw [← add_mul, hac, one_mul]
    -- on `C`: pass to the boundary through the interior points `x + t (z - x)` and
    -- `y + t (z - y)`, `t ∈ (0, 1)`, whose difference is `(1 - t) (x - y)`
    obtain ⟨z, hz⟩ := hCi
    refine (p.oneSidedLipschitz_le_iff b).2 fun x hx y hy => ?_
    have h : p (F x - F y) (x - y) ≤ (1 - 0) * (b * ‖x - y‖ ^ 2) := mem_of_interior_increments
      (P := fun u t => p u (x - y) ≤ (1 - t) * (b * ‖x - y‖ ^ 2)) hCc hF.continuousOn hz hx hy
      (isClosed_le ((p.continuous_left _).comp continuous_fst) (by fun_prop))
      fun t ht hxt hyt => by
        have h := hint _ hxt _ hyt
        have h1t : 0 < 1 - t := sub_pos.2 ht.2
        -- homogeneity of the pairing in its second argument removes the factor `1 - t`
        rw [show x + t • (z - x) - (y + t • (z - y)) = (1 - t) • (x - y) by module,
          p.smul_right _ h1t.le, norm_smul, Real.norm_of_nonneg h1t.le] at h
        exact le_of_mul_le_mul_left (h.trans_eq (by ring)) h1t
    rwa [sub_zero, one_mul] at h
  · -- lower bound: at a differentiability point `z` of the interior (almost every point, by
    -- Rademacher's theorem), `osL F on C < b` bounds `μ(DF(z)) ≤ b`
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [ae_restrict_of_ae
        ((hF.mono interior_subset).ae_differentiableWithinAt_of_mem (ν := ν)),
      ae_restrict_mem measurableSet_interior] with z hd hz
    exact EReal.coe_le_coe_iff.2 (p.logNorm_le_of_oneSidedLipschitz_le hb.le
      (mem_interior_iff_mem_nhds.1 hz)
      ((hd hz).differentiableAt (isOpen_interior.mem_nhds hz)).hasFDerivAt)

end Jacobian

/-! ### Ordered increments on `ℝⁿ` -/

section OrderedIncrements

variable {n : Type*} [Fintype n] [DecidableEq n] {C : Set (n → ℝ)} {F : (n → ℝ) → n → ℝ}

/-- A linear map on `ℝⁿ` acts through its columns: `(A v)ᵢ = ∑ⱼ vⱼ (A eⱼ)ᵢ`. -/
private lemma apply_eq_sum_mul_single (A : (n → ℝ) →L[ℝ] n → ℝ) (v : n → ℝ) (i : n) :
    A v i = ∑ j, v j * A (Pi.single j 1) i := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp [Finset.sum_apply]

/-- **Ordered increments from almost-everywhere nonnegative off-diagonal Jacobian entries**: on a
convex set `C` with nonempty interior, for `F` locally Lipschitz on `C` whose Jacobian has
nonnegative off-diagonal entries at almost every point of the interior, every compact `K ⊆ C` has
an `ℓ ≥ 0` with `F x i - F y i ≥ -ℓ (x i - y i)` for all `y ≤ x` in `K`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 4.29(i). -/
@[blueprint "ctds:fact:ae-Jacobian-ordered-increments:quasimonotone"
  (title := "Ordered increments from almost-everywhere Metzler Jacobians")
  (latexEnv := "corollary")
  (statement := /-- Let $C \subseteq \mathbb{R}^n$ be convex with nonempty interior and
    $F : \mathbb{R}^n \to \mathbb{R}^n$ locally Lipschitz on $C$, with
    $DF(z)_{ij} \ge 0$ for all $i \ne j$ and almost every $z$ in the interior of $C$.  Then for
    every compact $K \subseteq C$ there is $\ell_K \ge 0$ such that
    \[ F_i(x) - F_i(y) \ge -\ell_K (x_i - y_i), \qquad i \in \{1, \dots, n\}, \]
    for all $x, y \in K$ with $y \le x$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~4.29(i). -/)
  (proof := /-- Fix $p$ in the interior.  The set $K'$ of points $c + t (p - c)$, with $c$ on
    a segment between two points of $K$ and $t \in [0, 1]$, is compact (a continuous image of
    $K \times K \times [0, 1]^2$) and lies in $C$.  Each point of $K'$ has an open neighborhood
    $V$ such that $F$ is Lipschitz on $V \cap C$, so $\|DF\|$ is bounded on
    $V \cap \operatorname{int} C$; finitely many cover $K'$, which gives an open $V \supseteq K'$
    and $\ell_K \ge 0$ with $\|DF(z)\|_\infty \le \ell_K$, hence $DF(z)_{ii} \ge -\ell_K$, on
    $V \cap \operatorname{int} C$.  For $x, y \in K$ with $y \le x$ and $\varepsilon \in (0, 1)$,
    the points $x_\varepsilon = x + \varepsilon (p - x)$ and $y_\varepsilon$ are interior, the
    segment between them lies in $K' \cap \operatorname{int} C$, and
    $v = x_\varepsilon - y_\varepsilon = (1 - \varepsilon)(x - y) \ge 0$.  The off-diagonal terms
    are nonnegative almost everywhere, so $(DF(z) v)_i \ge DF(z)_{ii} v_i \ge -\ell_K v_i$ for
    almost every $z \in V \cap \operatorname{int} C$, and the mean value inclusion
    (\cref{lem:locallyLipschitzOn-sub-mem-of-ae-fderiv-mem}) on the open set
    $V \cap \operatorname{int} C$, for the half-space $\{u : u_i \ge -\ell_K v_i\}$, gives
    $F_i(x_\varepsilon) - F_i(y_\varepsilon) \ge -\ell_K (1 - \varepsilon)(x_i - y_i)$.  Let
    $\varepsilon \to 0^+$. -/)]
theorem LocallyLipschitzOn.exists_ordered_increment_lower_bound
    (hCc : Convex ℝ C)
    (hCi : (interior C).Nonempty)
    (hF : LocallyLipschitzOn C F)
    (hJ : ∀ᵐ z ∂(volume.restrict (interior C)),
      ∀ i j, i ≠ j → 0 ≤ fderiv ℝ F z (Pi.single j 1) i)
    {K : Set (n → ℝ)}
    (hK : IsCompact K)
    (hKC : K ⊆ C) :
    ∃ ℓ ≥ 0, ∀ x ∈ K, ∀ y ∈ K, y ≤ x → ∀ i, -ℓ * (x i - y i) ≤ F x i - F y i := by
  obtain ⟨p, hp⟩ := hCi
  -- `K'`: the points `c + t (p - c)` with `c` on a segment between points of `K` and
  -- `t ∈ [0, 1]`, a compact subset of `C`
  set g : (n → ℝ) × (n → ℝ) × ℝ × ℝ → n → ℝ := fun q =>
    q.1 + q.2.2.1 • (q.2.1 - q.1) + q.2.2.2 • (p - (q.1 + q.2.2.1 • (q.2.1 - q.1)))
  set K' := g '' (K ×ˢ K ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hK'C : K' ⊆ C := by
    rintro _ ⟨⟨a, b, s, t⟩, ⟨ha, hb, hs, ht⟩, rfl⟩
    exact hCc.add_smul_sub_mem (hCc.add_smul_sub_mem (hKC ha) (hKC hb) hs) (interior_subset hp) ht
  -- `‖DF‖` is bounded, by some `ℓ`, on `V ∩ interior C` for an open `V ⊇ K'`: near each point
  -- `q ∈ C`, `F` is Lipschitz on `V ∩ C` for an open `V ∋ q`, and `K'` is covered by finitely many
  obtain ⟨ℓ, V, hVo, hK'V, hℓ⟩ : ∃ ℓ : ℝ, ∃ V, IsOpen V ∧ K' ⊆ V ∧
      ∀ z ∈ V ∩ interior C, ‖fderiv ℝ F z‖ ≤ ℓ := by
    refine IsCompact.induction_on (p := fun s => ∃ ℓ : ℝ, ∃ V, IsOpen V ∧ s ⊆ V ∧
        ∀ z ∈ V ∩ interior C, ‖fderiv ℝ F z‖ ≤ ℓ)
      ((hK.prod (hK.prod (isCompact_Icc.prod isCompact_Icc))).image (by fun_prop : Continuous g))
      ⟨0, ∅, isOpen_empty, subset_rfl, by simp⟩
      (fun s t hst ⟨ℓ, V, hV, htV, h⟩ => ⟨ℓ, V, hV, hst.trans htV, h⟩)
      (fun s t ⟨ℓ₁, V₁, hV₁, hs, h₁⟩ ⟨ℓ₂, V₂, hV₂, ht, h₂⟩ => ⟨max ℓ₁ ℓ₂, V₁ ∪ V₂,
        hV₁.union hV₂, union_subset_union hs ht, fun z hz => hz.1.elim
          (fun h => (h₁ z ⟨h, hz.2⟩).trans (le_max_left _ _))
          (fun h => (h₂ z ⟨h, hz.2⟩).trans (le_max_right _ _))⟩) fun q hq => ?_
    obtain ⟨L, t, ht, hLt⟩ := hF (hK'C hq)
    obtain ⟨V, hVo, hqV, hVt⟩ := mem_nhdsWithin.1 ht
    exact ⟨V, mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hqV), L, V, hVo, subset_rfl,
      fun z hz => norm_fderiv_le_of_lipschitzOn ℝ (mem_of_superset
        ((hVo.inter isOpen_interior).mem_nhds hz) fun w hw => hVt ⟨hw.1, interior_subset hw.2⟩) hLt⟩
  refine ⟨max ℓ 0, le_max_right _ _, fun x hx y hy hyx i => ?_⟩
  -- pointwise: for `A` with nonnegative off-diagonal entries, `‖A‖ ≤ ℓ` and `v ≥ 0`,
  -- `(A v)ᵢ = ∑ⱼ vⱼ Aᵢⱼ ≥ vᵢ Aᵢᵢ ≥ -ℓ vᵢ`
  have hdiag (A : (n → ℝ) →L[ℝ] n → ℝ) (hA : ∀ i j, i ≠ j → 0 ≤ A (Pi.single j 1) i)
      (hAℓ : ‖A‖ ≤ max ℓ 0) (v : n → ℝ) (hv : 0 ≤ v) : -max ℓ 0 * v i ≤ A v i := by
    -- the diagonal entry: `|Aᵢᵢ| ≤ ‖A eᵢ‖ ≤ ‖A‖ ≤ ℓ`
    have hii : -max ℓ 0 ≤ A (Pi.single i 1) i := by
      refine neg_le_of_abs_le ((norm_le_pi_norm (A (Pi.single i 1)) i).trans
        ((A.le_opNorm _).trans ?_))
      rwa [Pi.norm_single, norm_one, mul_one]
    -- the off-diagonal terms are nonnegative
    have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase i, v j * A (Pi.single j 1) i :=
      Finset.sum_nonneg fun j hj => mul_nonneg (hv j) (hA i j (Finset.ne_of_mem_erase hj).symm)
    rw [apply_eq_sum_mul_single, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    nlinarith [mul_le_mul_of_nonneg_left hii (hv i)]
  -- pass to the boundary through the interior points `x + t (p - x)` and `y + t (p - y)`,
  -- `t ∈ (0, 1)`, whose difference is `v = (1 - t) (x - y) ≥ 0`
  have h := mem_of_interior_increments (P := fun u t => -max ℓ 0 * ((1 - t) * (x i - y i)) ≤ u i)
    hCc hF.continuousOn hp (hKC hx) (hKC hy) (isClosed_le (by fun_prop) (by fun_prop))
    fun t ht hxt hyt => ?_
  · simpa using h
  have hdiff : x + t • (p - x) - (y + t • (p - y)) = (1 - t) • (x - y) := by module
  have hv : 0 ≤ x + t • (p - x) - (y + t • (p - y)) := by
    rw [hdiff]
    exact smul_nonneg (sub_pos.2 ht.2).le (sub_nonneg.2 hyx)
  -- the segment between the two points lies in `K' ∩ interior C ⊆ V ∩ interior C`
  have hseg : segment ℝ (x + t • (p - x)) (y + t • (p - y)) ⊆ V ∩ interior C := by
    refine fun w hw => ⟨hK'V ?_, hCc.interior.segment_subset hxt hyt hw⟩
    rw [segment_eq_image'] at hw
    obtain ⟨s, hs, rfl⟩ := hw
    exact ⟨(x, y, s, t), ⟨hx, hy, hs, ht.1.le, ht.2.le⟩, by simp only [g]; module⟩
  -- the mean value inclusion on `V ∩ interior C`, in the half-space `uᵢ ≥ -ℓ vᵢ`
  have hU : IsOpen (V ∩ interior C) := hVo.inter isOpen_interior
  have hmvi := (hF.mono (inter_subset_right.trans interior_subset)).sub_mem_of_ae_fderiv_mem
    (S := {u | -max ℓ 0 * (x + t • (p - x) - (y + t • (p - y))) i ≤ u i}) hU
    (convex_halfSpace_ge (f := fun u : n → ℝ => u i) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _)
    (isClosed_Ici.preimage (continuous_apply i)) hseg (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right hJ,
        ae_restrict_mem hU.measurableSet] with z hz hzU
      exact hdiag _ hz ((hℓ z hzU).trans (le_max_left _ _)) _ hv)
  rw [hdiff] at hmvi
  simpa using hmvi

/-- **Nonincreasing total along ordered pairs from almost-everywhere column sums**: on a convex set
`C` with nonempty interior, for `F` locally Lipschitz on `C` whose Jacobian has nonpositive column
sums at almost every point of the interior, `∑ᵢ (F x i - F y i) ≤ 0` for all `y ≤ x` in `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 4.29(ii). -/
@[blueprint "ctds:fact:ae-Jacobian-ordered-increments:column-dissipation"
  (title := "Ordered increments from almost-everywhere column dissipation")
  (latexEnv := "corollary")
  (statement := /-- Let $C \subseteq \mathbb{R}^n$ be convex with nonempty interior and
    $F : \mathbb{R}^n \to \mathbb{R}^n$ locally Lipschitz on $C$, with
    $\mathbb{1}_n^\top DF(z) \le \mathbb{0}_n^\top$ for almost every $z$ in the interior of $C$.
    Then
    \[ \mathbb{1}_n^\top \bigl(F(x) - F(y)\bigr) \le 0 \]
    for all $x, y \in C$ with $y \le x$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~4.29(ii). -/)
  (proof := /-- As for \cref{ctds:fact:ae-Jacobian-ordered-increments:quasimonotone}: for an
    interior point $p$, $x_\varepsilon = x + \varepsilon (p - x)$ and $y_\varepsilon$ are interior
    with $v = x_\varepsilon - y_\varepsilon = (1 - \varepsilon)(x - y) \ge 0$, and
    $\mathbb{1}_n^\top DF(z) v = \sum_j v_j \sum_i DF(z)_{ij} \le 0$ for almost every interior
    $z$; the mean value inclusion (\cref{lem:locallyLipschitzOn-sub-mem-of-ae-fderiv-mem}) for the
    half-space $\{u : \mathbb{1}_n^\top u \le 0\}$ gives
    $\mathbb{1}_n^\top (F(x_\varepsilon) - F(y_\varepsilon)) \le 0$; let
    $\varepsilon \to 0^+$. -/)]
theorem LocallyLipschitzOn.sum_sub_nonpos_of_ae_column_sum_nonpos
    (hCc : Convex ℝ C)
    (hCi : (interior C).Nonempty)
    (hF : LocallyLipschitzOn C F)
    (hJ : ∀ᵐ z ∂(volume.restrict (interior C)), ∀ j, ∑ i, fderiv ℝ F z (Pi.single j 1) i ≤ 0)
    {x y : n → ℝ}
    (hx : x ∈ C)
    (hy : y ∈ C)
    (hyx : y ≤ x) :
    ∑ i, (F x i - F y i) ≤ 0 := by
  obtain ⟨p, hp⟩ := hCi
  -- pointwise: for `A` with nonpositive column sums and `v ≥ 0`,
  -- `∑ᵢ (A v)ᵢ = ∑ⱼ vⱼ ∑ᵢ Aᵢⱼ ≤ 0`
  have hcol (A : (n → ℝ) →L[ℝ] n → ℝ) (hA : ∀ j, ∑ i, A (Pi.single j 1) i ≤ 0) (v : n → ℝ)
      (hv : 0 ≤ v) : ∑ i, A v i ≤ 0 := by
    simp only [apply_eq_sum_mul_single A v]
    rw [Finset.sum_comm]
    exact Finset.sum_nonpos fun j _ => by
      rw [← Finset.mul_sum]
      exact mul_nonpos_of_nonneg_of_nonpos (hv j) (hA j)
  -- pass to the boundary through the interior points `x + t (p - x)` and `y + t (p - y)`,
  -- `t ∈ (0, 1)`, whose difference is `(1 - t) (x - y) ≥ 0`
  refine mem_of_interior_increments (P := fun u _ => ∑ i, u i ≤ 0) hCc hF.continuousOn hp hx hy
    (isClosed_le (by fun_prop) continuous_const) fun t ht hxt hyt => ?_
  have hv : 0 ≤ x + t • (p - x) - (y + t • (p - y)) := by
    rw [show x + t • (p - x) - (y + t • (p - y)) = (1 - t) • (x - y) by module]
    exact smul_nonneg (sub_pos.2 ht.2).le (sub_nonneg.2 hyx)
  -- the mean value inclusion on the interior, in the half-space `∑ᵢ uᵢ ≤ 0`
  exact (hF.mono interior_subset).sub_mem_of_ae_fderiv_mem
    (S := {u | ∑ i, u i ≤ 0}) isOpen_interior
    (convex_halfSpace_le (f := fun u : n → ℝ => ∑ i, u i)
      ⟨fun u v => Finset.sum_add_distrib, fun c u => by simp [Finset.mul_sum]⟩ 0)
    (isClosed_le (by fun_prop) continuous_const) (hCc.interior.segment_subset hxt hyt)
    (hJ.mono fun z hz => hcol _ hz _ hv)

/-- **The integral Kamke–Müller condition from almost-everywhere Metzler Jacobians**: on a convex
set `C` with nonempty interior, for `F` locally Lipschitz on `C` whose Jacobian has nonnegative
off-diagonal entries at almost every point of the interior, `F y i ≤ F x i` whenever `y ≤ x` in
`C` and `y i = x i`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 4.29. -/
@[blueprint "ctds:cor:ae-Jacobian-ordered-increments:Kamke-Muller"
  (title := "Integral Kamke--M\\\"uller condition from almost-everywhere Metzler Jacobians")
  (latexEnv := "corollary")
  (statement := /-- Let $C \subseteq \mathbb{R}^n$ be convex with nonempty interior and
    $F : \mathbb{R}^n \to \mathbb{R}^n$ locally Lipschitz on $C$, with
    $DF(z)_{ij} \ge 0$ for all $i \ne j$ and almost every $z$ in the interior of $C$.  Then
    \[ y \le x, \quad y_i = x_i \quad \Longrightarrow \quad F_i(y) \le F_i(x),
      \qquad x, y \in C, \ i \in \{1, \dots, n\}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~4.29. -/)
  (proof := /-- Apply \cref{ctds:fact:ae-Jacobian-ordered-increments:quasimonotone} to the
    compact set $K = \{x, y\}$: $F_i(x) - F_i(y) \ge -\ell_K (x_i - y_i) = 0$. -/)]
theorem LocallyLipschitzOn.integral_kamke_muller_of_ae_offDiag_nonneg
    (hCc : Convex ℝ C)
    (hCi : (interior C).Nonempty)
    (hF : LocallyLipschitzOn C F)
    (hJ : ∀ᵐ z ∂(volume.restrict (interior C)),
      ∀ i j, i ≠ j → 0 ≤ fderiv ℝ F z (Pi.single j 1) i) :
    ∀ x ∈ C, ∀ y ∈ C, y ≤ x → ∀ i, y i = x i → F y i ≤ F x i := by
  intro x hx y hy hyx i hi
  obtain ⟨ℓ, -, hℓ⟩ := hF.exists_ordered_increment_lower_bound hCc hCi hJ (K := {x, y})
    (toFinite _).isCompact (insert_subset hx (singleton_subset_iff.2 hy))
  have h := hℓ x (mem_insert x _) y (mem_insert_of_mem x rfl) hyx i
  rw [hi, sub_self, mul_zero] at h
  linarith

end OrderedIncrements

/-! ### The grades of contractivity for locally Lipschitz maps -/

section Grades

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  {U Y : Type*} {C : Set E}

/-- **Infinitesimal contractivity of a locally Lipschitz vector field**: on a convex set `C` with
nonempty interior, if for almost every `t` the vector field is locally Lipschitz on `C`, the
system is infinitesimally contracting with rate `c` on `C` exactly when, for almost every `t`,
`μ(DF t x) ≤ -c` for almost every `x` in the interior of `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 4.16. -/
@[blueprint "ctds:rem:contractivity-locally-Lipschitz:continuous"
  (title := "Infinitesimal contractivity of a locally Lipschitz vector field")
  (statement := /-- Let $E$ be a nontrivial finite-dimensional real normed space with a Haar
    measure (on $\mathbb{R}^n$, Lebesgue measure) and $C \subseteq E$ convex with nonempty
    interior.  Suppose that, for almost every $t$, $x \mapsto F(t, x, u(t))$ is locally Lipschitz
    on $C$.  The system is infinitesimally contracting with rate $c$ on $C$
    (\cref{def:continuousSystem-isInfinitesimallyContractingOn}) if and only if, for almost
    every $t$,
    \[ \mu\bigl(DF(t, x)\bigr) \le -c \quad \text{for almost every } x \in \operatorname{int} C \]
    (\cref{def:logNorm}), where $DF(t, x)$ is the derivative of $x \mapsto F(t, x, u(t))$.  At
    $c = 0$ this characterizes infinitesimal nonexpansiveness, at $c > 0$ strong infinitesimal
    contractivity.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Remark~4.16. -/)
  (proof := /-- At every $t$ where the vector field is locally Lipschitz on $C$,
    \cref{ctds:eq:osL-ae-Jacobian-appendix} for the regular pairing of the norm gives
    $\operatorname{osL}(F(t, \cdot, u(t))) = \operatorname{ess\,sup}_{x \in \operatorname{int} C}
    \mu(DF(t, x))$ on $C$, which is at most $-c$ if and only if $\mu(DF(t, x)) \le -c$ for almost
    every $x$ in the interior.  Both sides hold at almost every $t$ together, intersecting with
    the full-measure set of the hypothesis. -/)]
theorem ContinuousSystem.isInfinitesimallyContractingOn_iff_ae_logNorm_le [Nontrivial E]
    {s : ContinuousSystem E U Y} {u : ℝ → U} {c : ℝ}
    (hCc : Convex ℝ C)
    (hCi : (interior C).Nonempty)
    (hF : ∀ᵐ t, LocallyLipschitzOn C (s.vectorField u t)) :
    s.IsInfinitesimallyContractingOn u C c ↔
      ∀ᵐ t, ∀ᵐ x ∂(ν.restrict (interior C)), μ (fderiv ℝ (s.vectorField u t) x) ≤ -c := by
  -- at every `t` where the vector field is locally Lipschitz, `osL = ess sup μ (DF)` on `C`
  refine Filter.eventually_congr (hF.mono fun t ht => ?_)
  rw [← RegularPairing.ofNorm_oneSidedLipschitz,
    (RegularPairing.ofNorm E).oneSidedLipschitz_eq_essSup_logNorm (ν := ν) hCc hCi ht,
    essSup_le_iff_ae_le]
  simp only [EReal.coe_le_coe_iff]

/-- **Contractivity of locally Lipschitz maps in discrete time**: on a convex set `C` with
nonempty interior, if every next-state map is locally Lipschitz on `C`, the system is contracting
with factor `ρ` on `C` exactly when, for every `k`, `‖DF k x‖ ≤ ρ` for almost every `x` in the
interior of `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 4.16. -/
@[blueprint "ctds:rem:contractivity-locally-Lipschitz:discrete"
  (title := "Contractivity of locally Lipschitz maps in discrete time")
  (statement := /-- Let $E$ be a finite-dimensional real normed space with a Haar measure (on
    $\mathbb{R}^n$, Lebesgue measure) and $C \subseteq E$ convex with nonempty interior.  Suppose
    every next-state map $x \mapsto F(k, x, u(k))$ is locally Lipschitz on $C$.  The
    discrete-time system is contracting with factor $\rho$ on $C$
    (\cref{ctds:def:discrete-contractivity}) if and only if, for every $k \in \mathbb{N}$,
    \[ \bigl\|DF(k, x)\bigr\| \le \rho \quad \text{for almost every }
      x \in \operatorname{int} C, \]
    where $DF(k, x)$ is the derivative of $x \mapsto F(k, x, u(k))$.  At $\rho = 1$ this
    characterizes nonexpansiveness, at $\rho < 1$ strong contractivity.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Remark~4.16. -/)
  (proof := /-- At each $k$, \cref{ctds:eq:Lip-ae-Jacobian} gives
    $\operatorname{Lip}(F(k, \cdot, u(k))) = \operatorname{ess\,sup}_{x \in \operatorname{int} C}
    \|DF(k, x)\|$ on $C$, which is at most $\rho$ if and only if $\|DF(k, x)\| \le \rho$ for
    almost every $x$ in the interior. -/)]
theorem DiscreteSystem.isContractingOn_iff_ae_norm_le
    {s : DiscreteSystem E U Y} {u : ℕ → U} {ρ : ℝ≥0}
    (hCc : Convex ℝ C)
    (hCi : (interior C).Nonempty)
    (hF : ∀ k, LocallyLipschitzOn C (s.vectorField u k)) :
    s.IsContractingOn u C ρ ↔
      ∀ k, ∀ᵐ x ∂(ν.restrict (interior C)), ‖fderiv ℝ (s.vectorField u k) x‖ ≤ ρ := by
  -- at each `k`, `Lip = ess sup ‖DF‖` on `C`
  refine forall_congr' fun k => ?_
  rw [lipschitzConstant_eq_essSup_norm (ν := ν) hCc hCi (hF k), essSup_le_iff_ae_le]
  simp only [ENNReal.ofReal_le_coe]

end Grades

/-! ### Operator-weighted Euclidean norms -/

section WeightedInner

namespace VectorNorm

open ContinuousLinearMap
open scoped RealInnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] {ν : Measure X} [ν.IsAddHaarMeasure]
  {C : Set X} {F : X → X} {P : X →L[ℝ] X}

/-- **Demidovich almost everywhere in an operator-weighted Euclidean norm**: on a convex set `C`
with nonempty interior, for `F` locally Lipschitz on `C` and `P` strictly positive,
`osL F ≤ b` on `C` in `‖·‖_P` iff `DF(x)† P + P DF(x) ⪯ 2 b P` for almost every `x` in the
interior of `C`.  The measure is a Haar measure of `X` itself, so no measure on `X` carrying
`‖·‖_P` is needed. -/
@[blueprint "thm:oneSidedLipschitz-weightedInner-le-iff-ae-lmi"
  (title := "Demidovich almost everywhere in an operator-weighted Euclidean norm")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space with a Haar
    measure, $P$ a strictly positive operator on $X$, $C \subseteq X$ convex with nonempty
    interior, and $F : X \to X$ locally Lipschitz on $C$.  Then
    $\operatorname{osL}_{P}(F) \le b$ on $C$ (\cref{def:vectorNorm-oneSidedLipschitz},
    \cref{def:vectorNorm-weightedInner}) if and only if
    \[ DF(x)^{\dagger} P + P \, DF(x) \preceq 2 b P \quad \text{for almost every }
      x \in \operatorname{int} C, \]
    where $DF(x)$ is the derivative of $F$ at $x$, defined at almost every $x$. -/)
  (proof := /-- If $X = \{0\}$, both sides hold: every operator is $0$, and so is every
    increment (\cref{thm:oneSidedLipschitz-weightedInner-le-iff}).  Otherwise, at each $z$ the
    LMI is $\mu_{P}(DF(z)) \le b$ (\cref{thm:logNorm-weightedInner-le-iff-lmi}).
    ($\Leftarrow$) Fix $x, y \in \operatorname{int} C$ and $v = x - y$.  The set
    $S = \{u : \langle P u, v \rangle \le b \langle P v, v \rangle\}$ is a closed half-space.  At
    almost every interior $z$, $\mu_{P}(DF(z)) \le b$ gives
    $\langle P \, DF(z) v, v \rangle \le b \langle P v, v \rangle$
    (\cref{thm:logNorm-le-iff-inner-le} on $X$ carrying $\|\cdot\|_{P}$), so $DF(z) v \in S$, and
    the mean value inclusion
    (\cref{lem:locallyLipschitzOn-sub-mem-of-ae-fderiv-mem}) gives $F(x) - F(y) \in S$.  Pass to
    the boundary of $C$ as in \cref{ctds:eq:osL-ae-Jacobian-appendix} (through
    $x + \varepsilon (z_0 - x)$, $z_0$ interior, and continuity of $F$ on $C$), and conclude by
    \cref{thm:oneSidedLipschitz-weightedInner-le-iff}.  ($\Rightarrow$) At almost every interior
    $x$, $F$ is differentiable (\cref{lem:locallyLipschitzOn-ae-differentiableWithinAt}) and
    $C$ is a neighbourhood of $x$.  Read on $X$ carrying $\|\cdot\|_{P}$ through the identity $e$
    (\cref{def:withVectorNorm-continuousLinearEquiv}), $e \circ F \circ e^{-1}$ has derivative
    $e \, DF(x) \, e^{-1}$ at $e(x)$ and one-sided Lipschitz constant at most $b$ on the
    neighbourhood $e(C)$ of $e(x)$, so $\mu_{P}(DF(x)) \le b$
    (\cref{lem:logNorm-le-of-oneSidedLipschitz-le}): the LMI at $x$. -/)]
theorem oneSidedLipschitz_weightedInner_le_iff_ae_lmi (hP : IsStrictlyPositive P)
    (b : ℝ)
    (hCc : Convex ℝ C)
    (hCi : (interior C).Nonempty)
    (hF : LocallyLipschitzOn C F) :
    (weightedInner hP).oneSidedLipschitz C F ≤ b ↔
      ∀ᵐ x ∂(ν.restrict (interior C)),
        adjoint (fderiv ℝ F x) ∘L P + P ∘L fderiv ℝ F x ≤ (2 * b) • P := by
  -- on `X = {0}` both sides hold: every operator is `0`, and so is every increment
  cases subsingleton_or_nontrivial X
  · refine iff_of_true ((oneSidedLipschitz_weightedInner_le_iff hP b).2 fun x _ y _ => ?_)
      (.of_forall fun x => (Subsingleton.elim _ _).le)
    simp [Subsingleton.elim (F x - F y) 0, Subsingleton.elim (x - y) 0]
  -- at each `z`, the LMI is `μ_P(DF z) ≤ b`, read on `X` carrying `‖·‖_P` through the identity `e`
  let e := WithVectorNorm.continuousLinearEquiv (weightedInner hP)
  constructor
  · intro h
    -- at a differentiability point `z` of the interior (almost every point, by Rademacher's
    -- theorem), `e '' C` is a neighbourhood of `e z`, so `osL ≤ b` bounds `μ_P(DF z) ≤ b`
    filter_upwards [ae_restrict_of_ae
        ((hF.mono interior_subset).ae_differentiableWithinAt_of_mem (ν := ν)),
      ae_restrict_mem measurableSet_interior] with z hd hz
    refine (logNorm_weightedInner_le_iff_lmi hP _ b).1
      ((RegularPairing.ofNorm _).logNorm_le_of_oneSidedLipschitz_le
        (F := fun w => e (F (e.symm w))) (C := e '' C) h
        (mem_of_superset ((e.isOpenMap _ isOpen_interior).mem_nhds ⟨z, hz, rfl⟩)
          (image_mono interior_subset)) ?_)
    refine e.hasFDerivAt.comp _ (HasFDerivAt.comp _ ?_ e.symm.hasFDerivAt)
    rw [e.symm_apply_apply]
    exact ((hd hz).differentiableAt (isOpen_interior.mem_nhds hz)).hasFDerivAt
  · intro h
    -- at almost every interior `z`, Lumer's inequality for `μ_P(DF z) ≤ b` gives
    -- `⟪P DF(z) v, v⟫ ≤ b ⟪P v, v⟫` for every `v`
    have hbound : ∀ᵐ z ∂(ν.restrict (interior C)),
        ∀ v, ⟪P (fderiv ℝ F z v), v⟫ ≤ b * ⟪P v, v⟫ := h.mono fun z hz v => by
      have h1 : ⟪P (fderiv ℝ F z v), v⟫ ≤ b * √⟪P v, v⟫ ^ 2 :=
        (logNorm_le_iff_inner_le _ b).1 ((logNorm_weightedInner_le_iff_lmi hP _ b).2 hz)
          (WithVectorNorm.of _ v)
      rwa [Real.sq_sqrt ((nonneg_iff_isPositive.1 hP.nonneg).inner_nonneg_left v)] at h1
    -- on the interior, `F x - F y` lies in the closed half-space `⟪P u, x - y⟫ ≤ b ⟪P v, v⟫`,
    -- `v = x - y`, by the mean value inclusion
    have hint (x : X) (hx : x ∈ interior C) (y : X) (hy : y ∈ interior C) :
        ⟪P (F x - F y), x - y⟫ ≤ b * ⟪P (x - y), x - y⟫ :=
      (hF.mono interior_subset).sub_mem_of_ae_fderiv_mem
        (S := {u | ⟪P u, x - y⟫ ≤ b * ⟪P (x - y), x - y⟫}) isOpen_interior
        (convex_halfSpace_le ⟨fun u w => by rw [map_add, inner_add_left],
          fun c u => by rw [map_smul, inner_smul_left, conj_trivial, smul_eq_mul]⟩ _)
        (isClosed_le (by fun_prop) continuous_const) (hCc.interior.segment_subset hx hy)
        (hbound.mono fun z hz => hz _)
    -- on `C`: pass to the boundary through the interior points `x + t (p - x)` and
    -- `y + t (p - y)`, `t ∈ (0, 1)`, whose difference is `(1 - t) (x - y)`
    obtain ⟨p, hp⟩ := hCi
    refine (oneSidedLipschitz_weightedInner_le_iff hP b).2 fun x hx y hy => ?_
    have h := mem_of_interior_increments
      (P := fun u t => ⟪P u, x - y⟫ ≤ (1 - t) * (b * ⟪P (x - y), x - y⟫)) hCc hF.continuousOn hp
      hx hy (isClosed_le (by fun_prop) (by fun_prop)) fun t ht hxt hyt => by
        have h := hint _ hxt _ hyt
        rw [show x + t • (p - x) - (y + t • (p - y)) = (1 - t) • (x - y) by module] at h
        simp only [map_smul, inner_smul_left, inner_smul_right, conj_trivial] at h
        exact le_of_mul_le_mul_left (h.trans_eq (by ring)) (sub_pos.2 ht.2)
    simpa using h

end VectorNorm

end WeightedInner
