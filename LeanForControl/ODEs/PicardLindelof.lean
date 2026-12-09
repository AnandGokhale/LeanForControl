/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import LeanForControl.ODEs.ODE_properties
public import Architect
import Mathlib.Algebra.Order.Interval.Set.Group

/-!
# `ODEs.PicardLindelof`

Global-in-time existence for a globally Lipschitz vector field.

Mathlib's `IsPicardLindelof` carries the clause
`mul_max_le : L * max (tmax - t₀) (t₀ - tmin) ≤ a - r`, where `L` bounds `‖f‖` on the ball of
radius `a` about the initial point. For a `K`-Lipschitz field the best available bound is
`L ≈ M + K·a`, so that clause reduces to `K · Δt < 1`: a single application never covers a long
interval, however nice `f` is. Continuation is therefore unavoidable, and is what this file adds.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), Theorem 3.2 (Global Existence and
Uniqueness), proved in his Appendix C.1. His Theorem 3.1 is the local version: a locally
Lipschitz `f` on a ball gives a solution on some `[t₀, t₀ + δ]` only.

## Main results

* `exists_isIntegralCurveOn_Icc` — existence on an arbitrary compact interval.
* `eqOn_of_isIntegralCurveOn_Icc` — two solutions with the same initial value agree there.
* `norm_picard_sub_picard_le`, `picard_fixedPoint_iff`, `picard_lindelof` — on a symmetric
  interval of length `2δ` with `ℓ δ < 1`, the Picard operator is a contraction of the continuous
  functions with the max-norm, and its fixed point is the unique solution, which is `C¹`.
* `peano` — Peano's existence theorem for a merely continuous field, from smooth approximations,
  Picard–Lindelöf on a cylinder and the Arzelà–Ascoli theorem;
  `exists_isIntegralCurveOn_Icc_of_norm_le` is its quantitative form, with an existence time
  that depends only on the size of the cylinder and a bound for the field on it.
-/

@[expose] public section

open Set Filter Topology Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-! ## One short step -/

/-- On a time interval short enough that `K · h ≤ 1/2`, the Picard–Lindelöf hypotheses hold with
an explicit ball radius and bound, so a solution exists on all of `[s, s + h]`.

The radius `a = 2Mh` and bound `L = 2M` are chosen so that `mul_max_le` holds with equality:
`L · h = 2Mh = a`. `M` bounds `‖f t x₀‖` over the (compact) time interval. -/
private lemma exists_isIntegralCurveOn_Icc_of_mul_le_half
    {f : ℝ → E → E} {K : NNReal}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_lip : ∀ t, LipschitzWith K (f t))
    {s h : ℝ} (hh : 0 < h) (hKh : (K : ℝ) * h ≤ 1 / 2) (x₀ : E) :
    ∃ α : ℝ → E, α s = x₀ ∧ IsIntegralCurveOn α f (Icc s (s + h)) := by
  -- `M` bounds `‖f t x₀‖` on the compact time interval.
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ t ∈ Icc s (s + h), ‖f t x₀‖ ≤ M :=
    (isCompact_Icc.image_of_continuousOn
      ((hf_cont.comp (continuous_id.prodMk continuous_const)).norm.continuousOn)).bddAbove.imp
      fun _ hb _ ht => hb ⟨_, ht, rfl⟩
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM s ⟨le_rfl, by linarith⟩)
  set a : NNReal := ⟨2 * M * h, by positivity⟩ with ha_def
  set L : NNReal := ⟨2 * M, by positivity⟩ with hL_def
  have hac : (a : ℝ) = 2 * M * h := rfl
  have hLc : (L : ℝ) = 2 * M := rfl
  have hPL : IsPicardLindelof f (tmin := s) (tmax := s + h) ⟨s, ⟨le_rfl, by linarith⟩⟩
      x₀ a 0 L K := by
    refine ⟨fun t _ => (hf_lip t).lipschitzOnWith, fun x _ => ?_, fun t ht x hx => ?_, ?_⟩
    · exact (hf_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
    · -- `‖f t x‖ ≤ ‖f t x₀‖ + K‖x - x₀‖ ≤ M + K·a ≤ 2M`, using `2Kh ≤ 1`.
      have hdist : ‖x - x₀‖ ≤ (a : ℝ) := by
        rw [← dist_eq_norm]; exact mem_closedBall.mp hx
      have hlip : ‖f t x - f t x₀‖ ≤ (K : ℝ) * ‖x - x₀‖ := by
        simpa [dist_eq_norm] using (hf_lip t).dist_le_mul x x₀
      have hKa : (K : ℝ) * (a : ℝ) ≤ M := by
        rw [hac, show (K : ℝ) * (2 * M * h) = 2 * ((K : ℝ) * h) * M by ring]
        nlinarith [K.coe_nonneg]
      calc ‖f t x‖ ≤ ‖f t x - f t x₀‖ + ‖f t x₀‖ := norm_le_norm_sub_add _ _
        _ ≤ (K : ℝ) * (a : ℝ) + M := by
            gcongr
            · exact hlip.trans (by gcongr)
            · exact hM t ht
        _ ≤ M + M := by linarith
        _ = (L : ℝ) := by rw [hLc]; ring
    · have hmax : max (s + h - s) (s - s) = h := by
        rw [show s + h - s = h by ring, show s - s = (0 : ℝ) by ring]
        exact max_eq_left hh.le
      simp only [NNReal.coe_zero, sub_zero, hac, hLc, hmax]
      exact le_of_eq (by ring)
  obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨α, hα0, hα⟩

/-! ## Gluing two consecutive solution segments -/

omit [CompleteSpace E] in
/-- Two solutions on abutting intervals, agreeing at the shared endpoint, splice into a solution
on the union.

The only delicate point is the junction `b`, where the derivative is two-sided: it is obtained by
`HasDerivWithinAt.union` from the left piece on `Icc a b` and the right piece on `Icc b c`. Away
from `b` the glued function agrees with one piece on a neighbourhood, so the derivative transfers
by congruence. -/
private lemma isIntegralCurveOn_glue
    {f : ℝ → E → E} {α β : ℝ → E} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hα : IsIntegralCurveOn α f (Icc a b))
    (hβ : IsIntegralCurveOn β f (Icc b c))
    (hjoin : β b = α b) :
    IsIntegralCurveOn (fun t => if t ≤ b then α t else β t) f (Icc a c) := by
  set γ : ℝ → E := fun t => if t ≤ b then α t else β t with hγ
  -- `γ` agrees with `α` on `Iic b` and with `β` on `Icc b c` (at `b` because of `hjoin`).
  have hγα : ∀ t ≤ b, γ t = α t := fun t ht => by simp [hγ, ht]
  have hγβ : ∀ t ∈ Icc b c, γ t = β t := by
    rintro t ⟨ht, -⟩
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp [hγ, hjoin]
    · simp [hγ, not_le.mpr hlt]
  intro t ht
  rcases lt_trichotomy t b with hlt | rfl | hgt
  · -- `t < b`: `Icc a b` is a neighbourhood of `t` within `Icc a c`, and `γ = α` near `t`.
    have hsub : Icc a b ∈ 𝓝[Icc a c] t :=
      mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds hlt))
        fun y hy => ⟨hy.1.1, hy.2.le⟩
    have hd : HasDerivWithinAt α (f t (α t)) (Icc a c) t :=
      (hα t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin hsub
    refine (hd.congr_of_eventuallyEq ?_ (hγα t hlt.le)).congr_deriv (by rw [hγα t hlt.le])
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with y hy using hγα y (le_of_lt hy)
  · -- `t = b`: two-sided, one side from each piece.
    have hleft : HasDerivWithinAt γ (f t (γ t)) (Icc a t) t := by
      refine (hα t ⟨hab, le_rfl⟩).congr (fun y hy => hγα y hy.2) (hγα t le_rfl) |>.congr_deriv ?_
      rw [hγα t le_rfl]
    have hright : HasDerivWithinAt γ (f t (γ t)) (Icc t c) t := by
      refine (hβ t ⟨le_rfl, hbc⟩).congr hγβ (hγβ t ⟨le_rfl, hbc⟩) |>.congr_deriv ?_
      rw [hγβ t ⟨le_rfl, hbc⟩]
    exact (Icc_union_Icc_eq_Icc hab hbc) ▸ hleft.union hright
  · -- `t > b`: symmetric to the first case.
    have hsub : Icc b c ∈ 𝓝[Icc a c] t :=
      mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds hgt))
        fun y hy => ⟨hy.2.le, hy.1.2⟩
    have hd : HasDerivWithinAt β (f t (β t)) (Icc a c) t :=
      (hβ t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin hsub
    have hγt : γ t = β t := hγβ t ⟨hgt.le, ht.2⟩
    refine (hd.congr_of_eventuallyEq ?_ hγt).congr_deriv (by rw [hγt])
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with y hy using by
      simp [hγ, not_le.mpr (mem_Ioi.mp hy)]

/-! ## Continuation: any number of short steps -/

/-- Chaining `n + 1` short steps. Indexing by `n + 1` rather than `n` avoids the degenerate
interval `Icc s s`, on which the statement is vacuously true but awkward to prove. -/
private lemma exists_isIntegralCurveOn_Icc_succ
    {f : ℝ → E → E} {K : NNReal}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_lip : ∀ t, LipschitzWith K (f t))
    {h : ℝ} (hh : 0 < h) (hKh : (K : ℝ) * h ≤ 1 / 2) :
    ∀ (n : ℕ) (s : ℝ) (x₀ : E),
      ∃ α : ℝ → E, α s = x₀ ∧ IsIntegralCurveOn α f (Icc s (s + (n + 1) * h)) := by
  intro n
  induction n with
  | zero =>
      intro s x₀
      simpa using exists_isIntegralCurveOn_Icc_of_mul_le_half hf_cont hf_lip hh hKh (s := s) x₀
  | succ m ih =>
      intro s x₀
      obtain ⟨α, hα0, hα⟩ := ih s x₀
      set b : ℝ := s + ((m : ℝ) + 1) * h with hb
      have hsb : s ≤ b := by rw [hb]; nlinarith [hh.le, Nat.cast_nonneg (α := ℝ) m]
      have hbh : b + h = s + (((m : ℝ) + 1) + 1) * h := by rw [hb]; ring
      obtain ⟨β, hβ0, hβ⟩ :=
        exists_isIntegralCurveOn_Icc_of_mul_le_half hf_cont hf_lip hh hKh (s := b) (α b)
      refine ⟨fun t => if t ≤ b then α t else β t, by simp [hsb, hα0], ?_⟩
      have hglue := isIntegralCurveOn_glue hsb (by linarith : b ≤ b + h) hα (hbh ▸ hβ) hβ0
      have hcast : s + ((↑(m + 1) : ℝ) + 1) * h = b + h := by push_cast; rw [hb]; ring
      rw [hcast]
      exact hglue

/-! ## Existence on an arbitrary compact interval -/

/-- **Picard–Lindelöf, global on a compact interval.** A continuous, globally Lipschitz
time-dependent vector field admits an integral curve through any initial condition, defined on
all of `[t₀, t₁]`.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), Theorem 3.2 (Global Existence and
Uniqueness), proved in his Appendix C.1. Difference: Khalil assumes `f` piecewise continuous
in `t`; here it is jointly continuous. -/
@[blueprint "thm:exists-isIntegralCurveOn-Icc"
  (title := "Picard--Lindel\\\"of on a compact interval")
  (statement := /-- Let $f : \mathbb{R} \to E \to E$ be jointly continuous and $K$-Lipschitz in
    the state variable, uniformly in time, on a Banach space $E$.  Then for every $t_0 \le t_1$
    and every $x_0 \in E$ there is an $\alpha$ with $\alpha(t_0) = x_0$ solving
    $\dot\alpha = f(t, \alpha)$ on all of $[t_0, t_1]$.

    Global — rather than merely local — Lipschitz continuity is what makes the solution reach
    $t_1$: it forces linear growth in the state, ruling out finite-time blowup.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), Theorem 3.2 (Global Existence and
    Uniqueness), proved in his Appendix C.1.  Difference: Khalil assumes $f$ piecewise continuous
    in $t$; here it is jointly continuous.
  -/)
  (proof := /-- Mathlib's Picard--Lindel\"of theorem supplies a solution on a time interval of
    length $\Delta t$ only when $\|f\| \le L$ on a ball of radius $a$ about $x_0$ with
    $L\,\Delta t \le a$.  For a $K$-Lipschitz field the sharpest available bound on that ball is
    $L = M + K a$, where $M$ bounds $\|f(t, x_0)\|$, so the condition becomes
    $M\Delta t \le a(1 - K \Delta t)$ --- solvable in $a$ exactly when $K \Delta t < 1$.  One
    application therefore never covers a long interval.

    Take instead a step $h$ with $Kh \le 1/2$; then $a = 2Mh$ and $L = 2M$ satisfy the
    hypotheses, since $\|f(t,x)\| \le M + Ka = M(1 + 2Kh) \le 2M$ and $Lh = 2Mh = a$.  This gives
    a solution on $[s, s+h]$ from any initial state.  Chain $n$ such steps, splicing consecutive
    segments at their shared endpoint: away from a junction the glued curve agrees with one piece
    on a neighbourhood, and at a junction the two one-sided derivatives combine.  Choosing $n$
    with $nh \ge t_1 - t_0$ covers $[t_0, t_1]$. -/)]
theorem exists_isIntegralCurveOn_Icc
    {f : ℝ → E → E} {K : NNReal}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_lip : ∀ t, LipschitzWith K (f t))
    (t₀ t₁ : ℝ) (x₀ : E) :
    ∃ α : ℝ → E, α t₀ = x₀ ∧ IsIntegralCurveOn α f (Icc t₀ t₁) := by
  -- A step short enough for the one-step lemma, and enough steps to reach `t₁`.
  set h : ℝ := 1 / (2 * ((K : ℝ) + 1)) with hh_def
  have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hh : 0 < h := by rw [hh_def]; positivity
  have hKh : (K : ℝ) * h ≤ 1 / 2 := by
    rw [hh_def, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [K.coe_nonneg]
  obtain ⟨n, hn⟩ := exists_nat_gt ((t₁ - t₀) / h)
  obtain ⟨α, hα0, hα⟩ := exists_isIntegralCurveOn_Icc_succ hf_cont hf_lip hh hKh n t₀ x₀
  refine ⟨α, hα0, hα.mono (Icc_subset_Icc le_rfl ?_)⟩
  have : t₁ - t₀ < (n : ℝ) * h := by
    rw [div_lt_iff₀ hh] at hn; linarith
  nlinarith [hh.le]

/-! ## The right-ray derivative form, and uniqueness -/

omit [CompleteSpace E] in
/-- The derivative hypothesis Mathlib's Grönwall and uniqueness results want — `HasDerivWithinAt`
on the right ray `Ici s` — from the one an integral curve on a segment supplies. Inside the
segment the two agree, because `[s, t₁)` is a neighbourhood of `s` within `Ici s`. -/
@[blueprint "lem:hasDerivWithinAt-Ici-of-isIntegralCurveOn"
  (title := "Right derivatives of an integral curve")
  (latexEnv := "lemma")
  (statement := /-- If $\alpha$ is an integral curve of $f$ on $[t_0, t_1]$, then for every
    $s \in [t_0, t_1)$ it has right derivative $f(s, \alpha(s))$ at $s$, i.e.
    $\alpha$ has derivative $f(s,\alpha(s))$ within $[s,\infty)$ at $s$. -/)]
lemma hasDerivWithinAt_Ici_of_isIntegralCurveOn
    {f : ℝ → E → E} {α : ℝ → E} {t₀ t₁ : ℝ}
    (hα : IsIntegralCurveOn α f (Icc t₀ t₁)) :
    ∀ s ∈ Ico t₀ t₁, HasDerivWithinAt α (f s (α s)) (Ici s) s := fun s hs =>
  (hα s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin <|
    Set.ordConnected_Icc.mem_nhdsGE ⟨hs.1, hs.2.le⟩ ⟨hs.1.trans hs.2.le, le_rfl⟩ hs.2

omit [CompleteSpace E] in
/-- **Grönwall separation.** Two integral curves of a Lipschitz field separate at most
exponentially in the elapsed time. 

Reference: Khalil, *Nonlinear Systems* (3rd ed.), Theorem 3.4, in the unperturbed case: two
solutions of the *same* field, so the perturbation bound is zero. -/
@[blueprint "lem:dist-le-of-isIntegralCurveOn-Icc"
  (title := "Gronwall separation of two solutions")
  (latexEnv := "lemma")
  (statement := /-- Let $f$ be $K$-Lipschitz in the state variable, uniformly in time, and let
    $\alpha, \beta$ be integral curves of $f$ on $[t_0, t_1]$.  Then
    \[
      d(\alpha(t), \beta(t)) \le d(\alpha(t_0), \beta(t_0))\, e^{K(t - t_0)}
      \qquad \forall\, t \in [t_0, t_1].
    \]
    Uniqueness (\cref{lem:eqOn-of-isIntegralCurveOn-Icc}) is the case where the initial
    distance is zero; continuous dependence on the initial state is the statement read as a
    bound on the whole interval.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), Theorem 3.4, in the unperturbed case: two
    solutions of the \emph{same} field, so the perturbation bound is zero.
  -/)]
lemma dist_le_of_isIntegralCurveOn_Icc
    {f : ℝ → E → E} {K : NNReal} (hf_lip : ∀ t, LipschitzWith K (f t))
    {α β : ℝ → E} {t₀ t₁ : ℝ}
    (hα : IsIntegralCurveOn α f (Icc t₀ t₁)) (hβ : IsIntegralCurveOn β f (Icc t₀ t₁)) :
    ∀ t ∈ Icc t₀ t₁, dist (α t) (β t) ≤ dist (α t₀) (β t₀) * Real.exp (K * (t - t₀)) :=
  dist_le_of_trajectories_ODE (fun t => hf_lip t) hα.continuousOn
    (hasDerivWithinAt_Ici_of_isIntegralCurveOn hα) hβ.continuousOn
    (hasDerivWithinAt_Ici_of_isIntegralCurveOn hβ) le_rfl

omit [CompleteSpace E] in
/-- **Uniqueness.** Two integral curves of a Lipschitz field agreeing at the left endpoint agree
throughout the interval. 

Reference: Khalil, *Nonlinear Systems* (3rd ed.), the uniqueness half of Theorem 3.2. -/
@[blueprint "lem:eqOn-of-isIntegralCurveOn-Icc"
  (title := "Uniqueness of solutions")
  (latexEnv := "lemma")
  (statement := /-- Let $f$ be $K$-Lipschitz in the state variable, uniformly in time, and let
    $\alpha, \beta$ be integral curves of $f$ on $[t_0, t_1]$ with
    $\alpha(t_0) = \beta(t_0)$.  Then $\alpha = \beta$ on $[t_0, t_1]$.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), the uniqueness half of Theorem 3.2.
  -/)
  (proof := /-- The initial distance in \cref{lem:dist-le-of-isIntegralCurveOn-Icc} is zero, so
    the bound forces the distance to vanish throughout. -/)]
lemma eqOn_of_isIntegralCurveOn_Icc
    {f : ℝ → E → E} {K : NNReal} (hf_lip : ∀ t, LipschitzWith K (f t))
    {α β : ℝ → E} {t₀ t₁ : ℝ}
    (hα : IsIntegralCurveOn α f (Icc t₀ t₁)) (hβ : IsIntegralCurveOn β f (Icc t₀ t₁))
    (h₀ : α t₀ = β t₀) :
    EqOn α β (Icc t₀ t₁) := fun t ht =>
  dist_le_zero.mp <| by
    simpa [h₀] using dist_le_of_isIntegralCurveOn_Icc hf_lip hα hβ t ht

/-! ## The scalar instance, in integral form -/

/-- **Picard–Lindelöf for scalar ODEs on compact intervals.**

The form the comparison lemma consumes: a solution in the integral sense, continuous on the
closed interval, with right derivatives matching `g` on the half-open one. 

Reference: Khalil, *Nonlinear Systems* (3rd ed.), Theorem 3.2, scalar case. -/
@[blueprint "thm:exists-isIntegralSolution-Icc-of-lipschitz"
  (title := "Picard--Lindel\\\"of, scalar integral form")
  (statement := /-- Let $g : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ be jointly continuous and
    $L$-Lipschitz in its state argument, uniformly in time, and let $t_0 \le t_1$.  Then for
    every $x_0$ there is a $z$, continuous on $[t_0, t_1]$, that is an integral solution of
    $\dot z = g(t, z)$ with $z(t_0) = x_0$ and has right derivative $g(s, z(s))$ at each
    $s \in [t_0, t_1)$.

    This is the scalar specialization of \cref{thm:exists-isIntegralCurveOn-Icc}; it discharges
    the perturbed-solution hypothesis that \cref{thm:comparison-lemma} takes for generality.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), Theorem 3.2, scalar case.
  -/)
  (proof := /-- Apply \cref{thm:exists-isIntegralCurveOn-Icc} with $E = \mathbb{R}$.  Continuity
    on $[t_0,t_1]$ is automatic for an integral curve, which converts the differential form into
    the integral one (\cref{lem:isIntegralSolution-iff-isIntegralCurveOn-Icc}); the right
    derivatives are \cref{lem:hasDerivWithinAt-Ici-of-isIntegralCurveOn}. -/)]
theorem exists_isIntegralSolution_Icc_of_lipschitz
    {g : ℝ → ℝ → ℝ} {L : NNReal}
    (hg_cont : Continuous (Function.uncurry g))
    (hg_lip : ∀ t : ℝ, LipschitzWith L (g t))
    {t₀ t₁ x₀ : ℝ} (ht : t₀ ≤ t₁) :
    ∃ z : ℝ → ℝ,
      IsIntegralSolution t₀ t₁ z x₀ g ∧
      ContinuousOn z (Icc t₀ t₁) ∧
      ∀ s ∈ Ico t₀ t₁, HasDerivWithinAt z (g s (z s)) (Ici s) s := by
  obtain ⟨α, hα0, hα⟩ := exists_isIntegralCurveOn_Icc hg_cont hg_lip t₀ t₁ x₀
  have hcont : ContinuousOn α (Icc t₀ t₁) := hα.continuousOn
  have hFx : ContinuousOn (fun s => g s (α s)) (Icc t₀ t₁) :=
    hg_cont.comp_continuousOn (continuousOn_id.prodMk hcont)
  refine ⟨α, ?_, hcont, hasDerivWithinAt_Ici_of_isIntegralCurveOn hα⟩
  have := (isIntegralSolution_iff_isIntegralCurveOn_Icc ht hFx).mpr hα
  rwa [hα0] at this

/-! ## Existence on the forward ray -/

/-- **Picard–Lindelöf on `[t₀, ∞)`.** A continuous, globally Lipschitz field admits a forward-
complete integral curve through any initial condition, unique on the ray.

Uniqueness is stated as agreement *on `Ici t₀`* rather than as `∃!`. That is not a weakening: a
predicate built from `HasDerivWithinAt _ _ (Ici t₀)` constrains a function only on `Ici t₀`, so
two solutions may differ freely below `t₀` and `∃!` over `ℝ → E` would be false.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), Theorem 3.2, whose $t_1$ is arbitrary, extended
to the forward ray. -/
@[blueprint "thm:exists-isIntegralCurveOn-Ici"
  (title := "Picard--Lindel\\\"of on the forward ray")
  (statement := /-- Let $f$ be jointly continuous and $K$-Lipschitz in the state variable,
    uniformly in time.  Then for every $t_0$ and $x_0$ there is an $\alpha$ with
    $\alpha(t_0) = x_0$ solving $\dot\alpha = f(t,\alpha)$ on all of $[t_0,\infty)$, and any
    other such solution agrees with it on $[t_0,\infty)$.

    Uniqueness is agreement on $[t_0,\infty)$, not equality of functions: the defining condition
    says nothing about $t < t_0$, so solutions may differ there.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), Theorem 3.2, whose $t_1$ is arbitrary,
    extended to the forward ray.
  -/)
  (proof := /-- For each $n$ take a solution $\alpha_n$ on $[t_0, t_0+n]$
    (\cref{thm:exists-isIntegralCurveOn-Icc}).  By uniqueness
    (\cref{lem:eqOn-of-isIntegralCurveOn-Icc}) these agree wherever two of them are both defined,
    so $\Phi(t) := \alpha_{\lceil t - t_0\rceil}(t)$ is well defined and agrees with $\alpha_n$ on
    all of $[t_0, t_0+n]$.  Near any $t \ge t_0$ choose $n > t - t_0$; then $[t_0, t_0+n]$ is a
    neighbourhood of $t$ within $[t_0,\infty)$ on which $\Phi = \alpha_n$, so $\Phi$ inherits the
    derivative there.  Uniqueness on the ray follows by applying the compact-interval uniqueness
    at each $n$. -/)]
theorem exists_isIntegralCurveOn_Ici
    {f : ℝ → E → E} {K : NNReal}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_lip : ∀ t, LipschitzWith K (f t))
    (t₀ : ℝ) (x₀ : E) :
    ∃ α : ℝ → E, α t₀ = x₀ ∧ IsIntegralCurveOn α f (Ici t₀) ∧
      ∀ β : ℝ → E, β t₀ = x₀ → IsIntegralCurveOn β f (Ici t₀) → EqOn β α (Ici t₀) := by
  choose α hα0 hα using fun n : ℕ =>
    exists_isIntegralCurveOn_Icc hf_cont hf_lip t₀ (t₀ + n) x₀
  -- Solutions for different horizons agree as far as both are defined.
  have hmono : ∀ m n : ℕ, m ≤ n → Icc t₀ (t₀ + (m : ℝ)) ⊆ Icc t₀ (t₀ + (n : ℝ)) := fun m n hmn =>
    Icc_subset_Icc le_rfl (by have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn; linarith)
  have hagree : ∀ m n : ℕ, m ≤ n → EqOn (α m) (α n) (Icc t₀ (t₀ + (m : ℝ))) := fun m n hmn =>
    eqOn_of_isIntegralCurveOn_Icc hf_lip (hα m) ((hα n).mono (hmono m n hmn))
      ((hα0 m).trans (hα0 n).symm)
  set Φ : ℝ → E := fun t => α ⌈t - t₀⌉₊ t with hΦ
  -- `Φ` agrees with every horizon that reaches far enough.
  have hΦeq : ∀ (n : ℕ), ∀ t ∈ Icc t₀ (t₀ + (n : ℝ)), Φ t = α n t := by
    intro n t ht
    have hle : ⌈t - t₀⌉₊ ≤ n := Nat.ceil_le.mpr (by linarith [ht.2])
    exact hagree _ n hle ⟨ht.1, by
      have := Nat.le_ceil (t - t₀); linarith⟩
  have hΦ0 : Φ t₀ = x₀ := by simp [hΦ, hα0 0]
  refine ⟨Φ, hΦ0, fun t ht => ?_, fun β hβ0 hβ t ht => ?_⟩
  · -- derivative at `t`, read off the horizon `n = ⌈t - t₀⌉ + 1`
    set n : ℕ := ⌈t - t₀⌉₊ + 1 with hn
    have htn : t < t₀ + (n : ℝ) := by
      have := Nat.le_ceil (t - t₀); push_cast [hn]; linarith
    have hmem : Icc t₀ (t₀ + (n : ℝ)) ∈ 𝓝[Ici t₀] t :=
      mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds htn)) fun y hy => ⟨hy.1, hy.2.le⟩
    have hd : HasDerivWithinAt (α n) (f t (α n t)) (Ici t₀) t :=
      (hα n t ⟨ht, htn.le⟩).mono_of_mem_nhdsWithin hmem
    have hΦt : Φ t = α n t := hΦeq n t ⟨ht, htn.le⟩
    refine (hd.congr_of_eventuallyEq ?_ hΦt).congr_deriv (by rw [hΦt])
    filter_upwards [hmem] with y hy using hΦeq n y hy
  · -- uniqueness on the ray, horizon by horizon
    set n : ℕ := ⌈t - t₀⌉₊ with hn
    have htn : t ∈ Icc t₀ (t₀ + (n : ℝ)) := ⟨ht, by have := Nat.le_ceil (t - t₀); linarith⟩
    have hβn : IsIntegralCurveOn β f (Icc t₀ (t₀ + (n : ℝ))) :=
      hβ.mono fun y hy => hy.1
    have := eqOn_of_isIntegralCurveOn_Icc hf_lip hβn (hα n) (hβ0.trans (hα0 n).symm) htn
    rw [this, ← hΦeq n t htn]

/-! ## Peano's existence theorem

The field is approximated uniformly on a compact cylinder by smooth fields; each has a solution by
Picard–Lindelöf, all Lipschitz with one constant and staying in the cylinder; by Arzelà–Ascoli a
subsequence converges uniformly, and the limit solves the original equation. -/

open scoped ContDiff in
/-- **Smooth approximation on a compact set.** A function continuous on a compact subset of a
finite-dimensional space, with values in a finite-dimensional space, is uniformly approximated there
by smooth functions. -/
@[blueprint "lem:exists-contDiff-dist-lt"
  (title := "Smooth approximation on a compact set")
  (latexEnv := "lemma")
  (statement := /-- Let $V$ and $F$ be finite-dimensional real normed spaces, $K \subseteq V$
    compact, and $f : V \to F$ continuous on $K$.  For every $\varepsilon > 0$ there is a smooth
    $g : V \to F$ with $\|g(x) - f(x)\| < \varepsilon$ for all $x \in K$. -/)
  (proof := /-- Since $F$ is finite-dimensional, the Tietze extension theorem extends $f|_K$ to a
    continuous $\tilde f : V \to F$.  On the compact $1$-thickening of $K$ it is uniformly
    continuous, so there is $\delta \in (0, 1]$ with $\|\tilde f(y) - \tilde f(x)\| \le
    \varepsilon/2$ whenever $x \in K$ and $\|y - x\| < \delta$.  Convolving $\tilde f$ with a
    normalised smooth bump supported in the ball of radius $\delta$ gives a smooth $g$, and
    $\|g(x) - \tilde f(x)\| \le \varepsilon/2 < \varepsilon$ for $x \in K$, because $g(x)$ is an
    average of values $\tilde f(y)$ with $\|y - x\| < \delta$. -/)]
theorem IsCompact.exists_contDiff_dist_lt {V F : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {K : Set V} {f : V → F} {ε : ℝ}
    (hK : IsCompact K)
    (hf : ContinuousOn f K)
    (hε : 0 < ε) :
    ∃ g : V → F, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, dist (g x) (f x) < ε := by
  -- Tietze: `f|_K` extends to a continuous `fext : V → F`.
  obtain ⟨fext, hfext⟩ :=
    ContinuousMap.exists_restrict_eq hK.isClosed ⟨K.domRestrict f, hf.domRestrict⟩
  -- `fext` is uniformly continuous on the compact `1`-thickening of `K`.
  obtain ⟨δ, hδ, hfextδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.cthickening (r := 1).uniformContinuousOn_of_continuous fext.continuous.continuousOn)
    (ε / 2) (half_pos hε)
  -- Convolution with a bump of radius `min 1 δ`.
  obtain ⟨g, hg, hgfext⟩ :=
    fext.continuous.exists_contDiff_dist_le_of_forall_mem_ball_dist_le (lt_min one_pos hδ)
  refine ⟨g, hg, fun x hx => ?_⟩
  rw [← show fext x = f x from congr($hfext ⟨x, hx⟩)]
  refine (hgfext x _ fun y hy => ?_).trans_lt (half_lt_self hε)
  rw [mem_ball, lt_min_iff] at hy
  exact (hfextδ y (mem_cthickening_of_dist_le y x 1 K hx hy.1.le) x
    (self_subset_cthickening K hx) hy.2).le

/-- **Arzelà–Ascoli for uniformly Lipschitz sequences.** A sequence of maps that are Lipschitz with
one constant on a compact set, and map it into a compact set, has a subsequence converging
uniformly on it. -/
@[blueprint "lem:exists-subseq-tendstoUniformlyOn-of-lipschitzOnWith"
  (title := "Arzel\\`a--Ascoli for uniformly Lipschitz sequences")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ and $Y$ be metric spaces, $K \subseteq X$ and $S \subseteq Y$
    compact, and $(u_n)$ a sequence of maps $X \to Y$, each $L$-Lipschitz on $K$ and mapping $K$
    into $S$.  Then some subsequence $(u_{n_k})$ converges uniformly on $K$. -/)
  (proof := /-- Restricted to $K$, the $u_n$ are bounded continuous functions $K \to Y$ (as $K$ is
    compact) with values in the compact $S$, and they are equicontinuous, having a common
    Lipschitz constant.  By the Arzel\`a--Ascoli theorem their closure is compact for the uniform
    metric, so a subsequence converges uniformly on $K$ to a continuous $w : K \to Y$.  Extend $w$
    arbitrarily off $K$. -/)]
theorem exists_subseq_tendstoUniformlyOn_of_lipschitzOnWith {X Y : Type*} [MetricSpace X]
    [MetricSpace Y] {K : Set X} {S : Set Y} {u : ℕ → X → Y} {L : NNReal}
    (hK : IsCompact K)
    (hS : IsCompact S)
    (hu : ∀ n, LipschitzOnWith L (u n) K)
    (huS : ∀ n, MapsTo (u n) K S) :
    ∃ v : X → Y, ∃ ns : ℕ → ℕ, StrictMono ns ∧
      TendstoUniformlyOn (fun k => u (ns k)) v atTop K := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  -- The `u n` restricted to `K`, as bounded continuous functions.
  let g : ℕ → BoundedContinuousFunction K Y := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨K.domRestrict (u n), (hu n).continuousOn.domRestrict⟩
  -- Arzelà–Ascoli: their closure is compact, so a subsequence converges.
  have hcpt : IsCompact (closure (range g)) := by
    refine BoundedContinuousFunction.arzela_ascoli S hS _ ?_ ?_
    · rintro f x ⟨n, rfl⟩
      exact huS n x.2
    · -- equicontinuous, with the common modulus of continuity `r ↦ L r`
      refine Metric.equicontinuous_of_continuity_modulus (fun r => L * r)
        ((continuous_const_mul (L : ℝ)).tendsto' 0 0 (mul_zero _)) _ ?_
      rintro x y ⟨f, n, rfl⟩
      exact (hu n).dist_le_mul x x.2 y y.2
  obtain ⟨w, -, ns, hns, hw⟩ := hcpt.tendsto_subseq fun n => subset_closure (mem_range_self n)
  -- Extend the limit `w` arbitrarily off `K`.
  refine ⟨fun x => if hx : x ∈ K then w ⟨x, hx⟩ else u 0 x, ns, hns, ?_⟩
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  convert BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hw
  · rfl
  · ext x
    simp [x.2]

/-- **Uniform convergence of compositions.** If `F i → f` uniformly on a compact set `S`, with `f`
continuous there, and `u i → v` uniformly on `I` with `u i` mapping `I` into `S`, then
`F i ∘ u i → f ∘ v` uniformly on `I`. -/
@[blueprint "lem:tendstoUniformlyOn-comp-tendstoUniformlyOn"
  (title := "Uniform convergence of compositions")
  (latexEnv := "lemma")
  (statement := /-- Let $Y$ and $Z$ be metric spaces, $S \subseteq Y$ compact, $f : Y \to Z$
    continuous on $S$, and $F_i \to f$ uniformly on $S$.  Let $u_i \to v$ uniformly on a set $I$,
    with $u_i(I) \subseteq S$ for every $i$.  Then $F_i \circ u_i \to f \circ v$ uniformly on
    $I$. -/)
  (proof := /-- If the filter is trivial there is nothing to prove; otherwise $v(I) \subseteq S$,
    since $S$ is closed and $v$ is a pointwise limit of the $u_i$.  By compactness $f$ is
    uniformly continuous on $S$.  Split
    \[
      d\bigl(F_i(u_i(x)), f(v(x))\bigr) \le d\bigl(F_i(u_i(x)), f(u_i(x))\bigr)
        + d\bigl(f(u_i(x)), f(v(x))\bigr).
    \]
    The first term is eventually small uniformly in $x \in I$ because $u_i(x) \in S$ and
    $F_i \to f$ uniformly on $S$; the second because $u_i \to v$ uniformly and $f$ is uniformly
    continuous on $S$. -/)]
theorem TendstoUniformlyOn.comp_tendstoUniformlyOn {ι X Y Z : Type*} [MetricSpace Y]
    [MetricSpace Z] {l : Filter ι} {F : ι → Y → Z} {f : Y → Z} {u : ι → X → Y} {v : X → Y}
    {S : Set Y} {I : Set X}
    (hF : TendstoUniformlyOn F f l S)
    (hS : IsCompact S)
    (hf : ContinuousOn f S)
    (hu : TendstoUniformlyOn u v l I)
    (huS : ∀ i, MapsTo (u i) I S) :
    TendstoUniformlyOn (fun i x => F i (u i x)) (fun x => f (v x)) l I := by
  rcases l.eq_or_neBot with rfl | hl
  · exact fun _ _ => eventually_bot
  -- `v` maps `I` into `S`: it is a pointwise limit of the `u i`, and `S` is closed.
  have hvS : ∀ x ∈ I, v x ∈ S := fun x hx =>
    hS.isClosed.mem_of_tendsto (hu.tendsto_at hx) (Eventually.of_forall fun i => huS i hx)
  -- The second term: `f` is uniformly continuous on the compact `S`.
  have hfu : TendstoUniformlyOn (fun i x => f (u i x)) (fun x => f (v x)) l I :=
    (hS.uniformContinuousOn_of_continuous hf).comp_tendstoUniformlyOn_eventually
      (Eventually.of_forall huS) hvS hu
  rw [Metric.tendstoUniformlyOn_iff] at hF hfu ⊢
  intro ε hε
  filter_upwards [hF (ε / 2) (half_pos hε), hfu (ε / 2) (half_pos hε)] with i hFi hfui x hx
  calc dist (f (v x)) (F i (u i x))
      ≤ dist (f (v x)) (f (u i x)) + dist (f (u i x)) (F i (u i x)) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hfui x hx) (hFi _ (huS i hx))
    _ = ε := add_halves ε

/-- **Picard–Lindelöf on a cylinder.** A field continuous on `[t₀, t₀ + T] × B̄(x₀, b)`, Lipschitz
in the state there and bounded by `L` with `L T ≤ b`, has an `L`-Lipschitz solution through
`(t₀, x₀)` on `[t₀, t₀ + T]`, in integral form: a fixed point of the Picard operator there. -/
@[blueprint "lem:exists-lipschitzWith-forall-mem-Icc-eq-picard"
  (title := "Picard--Lindel\\\"of on a cylinder")
  (latexEnv := "lemma")
  (statement := /-- Let $E$ be a Banach space and $f : \mathbb{R} \times E \to E$ continuous on
    the cylinder $C = [t_0, t_0 + T] \times \bar B(x_0, b)$, $K$-Lipschitz in the state on
    $\bar B(x_0, b)$ at each $t \in [t_0, t_0 + T]$, and bounded there by $L$, with $L T \le b$.
    Then there is an $L$-Lipschitz $\alpha : \mathbb{R} \to E$ with
    \[
      \alpha(t) = x_0 + \int_{t_0}^{t} f(\tau, \alpha(\tau))\, d\tau
      \qquad \forall\, t \in [t_0, t_0 + T].
    \] -/)
  (proof := /-- If $T < 0$ the interval is empty and the constant $x_0$ works.  Otherwise the
    hypotheses are those of the Picard--Lindel\"of theorem with ball radius $b$, bound $L$ and
    Lipschitz constant $K$.  Its proof finds the solution as a fixed point of the Picard operator
    on the space of $L$-Lipschitz curves $[t_0, t_0 + T] \to E$ starting at $x_0$; these stay in
    $\bar B(x_0, b)$ because $L T \le b$.  Extended to $\mathbb{R}$ by its endpoint values, the
    fixed point is still $L$-Lipschitz and satisfies the integral equation on
    $[t_0, t_0 + T]$. -/)]
theorem exists_lipschitzWith_forall_mem_Icc_eq_picard
    {f : ℝ → E → E} {K L : NNReal} {t₀ T b : ℝ} {x₀ : E}
    (hf_cont : ContinuousOn (Function.uncurry f) (Icc t₀ (t₀ + T) ×ˢ closedBall x₀ b))
    (hf_lip : ∀ t ∈ Icc t₀ (t₀ + T), LipschitzOnWith K (f t) (closedBall x₀ b))
    (hf_le : ∀ t ∈ Icc t₀ (t₀ + T), ∀ x ∈ closedBall x₀ b, ‖f t x‖ ≤ L)
    (hLT : L * T ≤ b) :
    ∃ α : ℝ → E, (∀ t ∈ Icc t₀ (t₀ + T), α t = ODE.picard f t₀ x₀ α t) ∧ LipschitzWith L α := by
  rcases lt_or_ge T 0 with hT | hT
  · -- the interval is empty: the constant `x₀` works
    refine ⟨fun _ => x₀, fun t ht => absurd (ht.1.trans ht.2) (by linarith), ?_⟩
    exact LipschitzWith.const' x₀
  -- the hypotheses of Mathlib's Picard–Lindelöf theorem, with ball radius `b` and initial radius 0
  have hb : 0 ≤ b := (mul_nonneg L.2 hT).trans hLT
  set t₀' : Icc t₀ (t₀ + T) := ⟨t₀, le_rfl, by linarith⟩
  have hPL : IsPicardLindelof f t₀' x₀ (⟨b, hb⟩ : NNReal) 0 L K :=
    { lipschitzOnWith := hf_lip
      continuousOn := fun x hx => hf_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht => ⟨ht, hx⟩
      norm_le := hf_le
      mul_max_le := by
        simp only [t₀', add_sub_cancel_left, sub_self, max_eq_left hT, NNReal.coe_zero, sub_zero]
        exact hLT }
  -- its fixed point in the space of `L`-Lipschitz curves on `[t₀, t₀ + T]`, extended by its
  -- endpoint values
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hPL (mem_closedBall_self le_rfl)
  refine ⟨α.compProj, fun t ht => ?_, ?_⟩
  · calc α.compProj t = ODE.FunSpace.next hPL _ α ⟨t, ht⟩ := by
          rw [hα.eq, ODE.FunSpace.compProj_of_mem ht]
      _ = ODE.picard f t₀ x₀ α.compProj t := rfl
  · exact (α.lipschitzWith.comp (LipschitzWith.projIcc _)).weaken (mul_one _).le

/-- **Uniform limits of approximate solutions.** If fields `g n` converge uniformly to a
continuous `f` on `[t₀, t₁] × K`, `K` compact, and solutions `α n` of the integral equations of
the `g n`, with values in `K`, converge uniformly to `φ`, then `φ` solves `ẋ = f(t, x)`,
`φ(t₀) = x₀` on `[t₀, t₁]`. -/
@[blueprint "lem:isIntegralCurveOn-of-tendstoUniformlyOn"
  (title := "Uniform limits of approximate solutions")
  (latexEnv := "lemma")
  (statement := /-- Let $K \subseteq E$ be compact, $f$ continuous on $[t_0, t_1] \times K$, and
    $g_n$ continuous there with $g_n \to f$ uniformly on $[t_0, t_1] \times K$.  Let $\alpha_n$ be
    continuous on $[t_0, t_1]$, with values in $K$, satisfying
    $\alpha_n(t) = x_0 + \int_{t_0}^{t} g_n(\tau, \alpha_n(\tau))\, d\tau$ for
    $t \in [t_0, t_1]$, and $\alpha_n \to \varphi$ uniformly on $[t_0, t_1]$.  Then
    $\varphi(t_0) = x_0$ and $\dot\varphi = f(t, \varphi)$ on $[t_0, t_1]$. -/)
  (proof := /-- As a uniform limit, $\varphi$ is continuous on $[t_0, t_1]$, and it takes values
    in $K$, which is closed.  By \cref{lem:tendstoUniformlyOn-comp-tendstoUniformlyOn}, applied to
    the curves $t \mapsto (t, \alpha_n(t))$ in the compact set $[t_0, t_1] \times K$, the
    integrands $g_n(t, \alpha_n(t))$ converge to $f(t, \varphi(t))$ uniformly on $[t_0, t_1]$,
    so their integrals over $[t_0, t]$ converge.  Passing to the limit in the integral equation
    gives $\varphi(t) = x_0 + \int_{t_0}^{t} f(\tau, \varphi(\tau))\, d\tau$ on $[t_0, t_1]$; at
    $t = t_0$ this is $\varphi(t_0) = x_0$.  The integrand is continuous, so by the fundamental
    theorem of calculus $\varphi$ has derivative $f(t, \varphi(t))$ within $[t_0, t_1]$. -/)]
theorem isIntegralCurveOn_of_tendstoUniformlyOn
    {f : ℝ → E → E} {g : ℕ → ℝ → E → E} {α : ℕ → ℝ → E} {φ : ℝ → E} {t₀ t₁ : ℝ} {x₀ : E}
    {K : Set E}
    (ht : t₀ ≤ t₁)
    (hK : IsCompact K)
    (hf : ContinuousOn (Function.uncurry f) (Icc t₀ t₁ ×ˢ K))
    (hg_cont : ∀ n, ContinuousOn (Function.uncurry (g n)) (Icc t₀ t₁ ×ˢ K))
    (hg : TendstoUniformlyOn (fun n => Function.uncurry (g n)) (Function.uncurry f) atTop
      (Icc t₀ t₁ ×ˢ K))
    (hα_cont : ∀ n, ContinuousOn (α n) (Icc t₀ t₁))
    (hαK : ∀ n, MapsTo (α n) (Icc t₀ t₁) K)
    (hα : ∀ n, ∀ t ∈ Icc t₀ t₁, α n t = ODE.picard (g n) t₀ x₀ (α n) t)
    (hφ : TendstoUniformlyOn α φ atTop (Icc t₀ t₁)) :
    φ t₀ = x₀ ∧ IsIntegralCurveOn φ f (Icc t₀ t₁) := by
  set I := Icc t₀ t₁
  have ht₀ : t₀ ∈ I := left_mem_Icc.mpr ht
  -- `φ` is continuous on `[t₀, t₁]` and takes values in the closed set `K`
  have hφ_cont : ContinuousOn φ I := hφ.continuousOn (Frequently.of_forall hα_cont)
  have hφK : MapsTo φ I K := fun t ht =>
    hK.isClosed.mem_of_tendsto (hφ.tendsto_at ht) (Eventually.of_forall fun n => hαK n ht)
  -- the integrands `g n (t, α n t)` converge to `f (t, φ t)` uniformly on `[t₀, t₁]`
  have hgα : TendstoUniformlyOn (fun n t => g n t (α n t)) (fun t => f t (φ t)) atTop I := by
    refine hg.comp_tendstoUniformlyOn (u := fun n t => (t, α n t)) (v := fun t => (t, φ t))
      (isCompact_Icc.prod hK) hf ?_
      (fun n t ht => ⟨ht, hαK n ht⟩)
    -- the curves `t ↦ (t, α n t)` converge to `t ↦ (t, φ t)` uniformly on `[t₀, t₁]`
    rw [Metric.tendstoUniformlyOn_iff] at hφ ⊢
    intro ε hε
    filter_upwards [hφ ε hε] with n hn t ht
    simpa [Prod.dist_eq, hε] using hn t ht
  -- passing to the limit in the integral equation, `φ` is a fixed point of the Picard operator
  have hφ_eq : ∀ t ∈ I, φ t = ODE.picard f t₀ x₀ φ t := fun t ht' => by
    have hsub : uIcc t₀ t ⊆ I := uIcc_subset_Icc ht₀ ht'
    refine tendsto_nhds_unique (hφ.tendsto_at ht') ?_
    simp_rw [hα _ t ht', ODE.picard_apply]
    exact (hgα.mono hsub).tendsto_intervalIntegral_of_continuousOn (Eventually.of_forall
      fun n => (ODE.continuousOn_comp (hg_cont n) (hα_cont n) (hαK n)).mono hsub) |>.const_add x₀
  refine ⟨(hφ_eq t₀ ht₀).trans ODE.picard_apply₀, fun t ht' => ?_⟩
  -- the integrand is continuous, so the fundamental theorem of calculus gives the derivative
  exact (ODE.hasDerivWithinAt_picard_Icc ht₀ hf hφ_cont hφK x₀ ht').congr_of_mem
    hφ_eq ht'

/-- **Peano's existence theorem with an explicit existence time.**  A vector field `f(t, x)`
continuous on the cylinder `[t₀, t₀ + r] × B̄(x₀, r)` of a finite-dimensional space and bounded
there by `M` has a solution through `(t₀, x₀)` on `[t₀, t₀ + min r (r / (M + 1))]`.  The time
depends only on `r` and `M`, not on `f` or on the initial point. -/
@[blueprint "thm:exists-isIntegralCurveOn-Icc-of-norm-le"
  (title := "Peano's theorem with an explicit existence time")
  (statement := /-- Let $E$ be finite-dimensional, $r > 0$, and $f : \mathbb{R} \times E \to E$
    continuous on the cylinder $[t_0, t_0 + r] \times \bar B(x_0, r)$ with $\|f\| \le M$ there.
    Then there is $\alpha$ with $\alpha(t_0) = x_0$ and $\dot\alpha(t) = f(t, \alpha(t))$ on
    $[t_0, t_0 + T]$, where $T = \min(r, r/(M+1))$. -/)
  (proof := /-- Let $C = [t_0, t_0 + T] \times \bar B(x_0, r)$.  By
    \cref{lem:exists-contDiff-dist-lt} there are smooth $G_n$ with $\|G_n - f\| < 1/(n+1)$ on
    $C$; each is Lipschitz on the compact $C$, being $C^1$, and bounded there by $M + 1$.
    By \cref{lem:exists-lipschitzWith-forall-mem-Icc-eq-picard} each $G_n$ has an
    $(M+1)$-Lipschitz solution $\alpha_n$ of its integral equation on $[t_0, t_0 + T]$ with
    $\alpha_n(t_0) = x_0$; since $(M+1)T \le r$, it stays in $\bar B(x_0, r)$.
    By \cref{lem:exists-subseq-tendstoUniformlyOn-of-lipschitzOnWith} a subsequence converges
    uniformly on $[t_0, t_0 + T]$ to some $\varphi$, and along it $G_n \to f$ uniformly on $C$.
    By \cref{lem:isIntegralCurveOn-of-tendstoUniformlyOn}, $\varphi(t_0) = x_0$ and $\varphi$ is
    a solution on $[t_0, t_0 + T]$. -/)]
theorem exists_isIntegralCurveOn_Icc_of_norm_le [FiniteDimensional ℝ E] {f : ℝ → E → E}
    {t₀ r M : ℝ} {x₀ : E}
    (hr : 0 < r)
    (hf : ContinuousOn (Function.uncurry f) (Icc t₀ (t₀ + r) ×ˢ closedBall x₀ r))
    (hM : ∀ t ∈ Icc t₀ (t₀ + r), ∀ x ∈ closedBall x₀ r, ‖f t x‖ ≤ M) :
    ∃ α : ℝ → E, α t₀ = x₀ ∧ IsIntegralCurveOn α f (Icc t₀ (t₀ + min r (r / (M + 1)))) := by
  have hM0 : 0 ≤ M :=
    (norm_nonneg _).trans (hM t₀ ⟨le_rfl, by linarith⟩ x₀ (mem_closedBall_self hr.le))
  -- the time horizon: short enough that a field bounded by `M + 1` stays in the ball
  set T := min r (r / (M + 1))
  have hT : 0 ≤ T := le_min hr.le (by positivity)
  have hTr : T ≤ r := min_le_left _ _
  have hMT : (M + 1) * T ≤ r := by
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  set I := Icc t₀ (t₀ + T)
  set C := I ×ˢ closedBall x₀ r
  have hCsub : C ⊆ Icc t₀ (t₀ + r) ×ˢ closedBall x₀ r :=
    prod_mono (Icc_subset_Icc le_rfl (by linarith)) subset_rfl
  have hC : IsCompact C := isCompact_Icc.prod (isCompact_closedBall x₀ r)
  have hfC : ContinuousOn (Function.uncurry f) C := hf.mono hCsub
  -- smooth fields `G n` within `1 / (n + 1)` of `f` on the cylinder
  choose G hG_smooth hG_near using fun n : ℕ =>
    hC.exists_contDiff_dist_lt hfC (Nat.one_div_pos_of_nat (n := n))
  -- each is Lipschitz on the cylinder, and bounded there by `M + 1`
  choose K hK using fun n => LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hC
    ((hG_smooth n).of_le (by simp)).locallyLipschitz.locallyLipschitzOn
  have hG_le : ∀ n, ∀ p ∈ C, ‖G n p‖ ≤ M + 1 := fun n p hp => by
    have h1 : dist (G n p) (Function.uncurry f p) < 1 :=
      (hG_near n p hp).trans_le (by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have h2 : ‖Function.uncurry f p‖ ≤ M := hM p.1 (hCsub hp).1 p.2 (hCsub hp).2
    rw [dist_eq_norm] at h1
    linarith [norm_le_norm_sub_add (G n p) (Function.uncurry f p)]
  -- Picard–Lindelöf for each smooth field: an `(M + 1)`-Lipschitz solution `α n`
  set L : NNReal := ⟨M + 1, by linarith⟩
  choose α hα hα_lip using fun n =>
    exists_lipschitzWith_forall_mem_Icc_eq_picard (f := fun t x => G n (t, x)) (x₀ := x₀)
      (t₀ := t₀) (T := T) (b := r) (K := K n) (L := L)
      (hG_smooth n).continuous.continuousOn
      (fun t ht => (hK n).comp (LipschitzWith.prodMk_left t).lipschitzOnWith
        (fun x hx => ⟨ht, hx⟩) |>.weaken (by simp))
      (fun t ht x hx => hG_le n (t, x) ⟨ht, hx⟩) hMT
  have hα₀ : ∀ n, α n t₀ = x₀ := fun n =>
    (hα n t₀ ⟨le_rfl, le_add_of_nonneg_right hT⟩).trans ODE.picard_apply₀
  -- the solutions stay in the ball
  have hα_ball : ∀ n, MapsTo (α n) I (closedBall x₀ r) := fun n t ht => by
    rw [mem_closedBall, ← hα₀ n]
    refine ((hα_lip n).dist_le_mul t t₀).trans ?_
    rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
    calc (L : ℝ) * (t - t₀) ≤ (M + 1) * T :=
          mul_le_mul le_rfl (by linarith [ht.2]) (by linarith [ht.1]) (by linarith)
      _ ≤ r := hMT
  -- Arzelà–Ascoli: a subsequence converges uniformly on `[t₀, t₀ + T]`
  obtain ⟨φ, ns, hns, hφ⟩ := exists_subseq_tendstoUniformlyOn_of_lipschitzOnWith isCompact_Icc
    (isCompact_closedBall x₀ r) (fun n => (hα_lip n).lipschitzOnWith) hα_ball
  -- along it the smooth fields converge uniformly to `f` on the cylinder
  have hG : TendstoUniformlyOn (fun k => G (ns k)) (Function.uncurry f) atTop C := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop N] with k hk p hp
    rw [dist_comm]
    refine (hG_near (ns k) p hp).trans (lt_of_le_of_lt ?_ hN)
    gcongr
    exact le_trans (by exact_mod_cast hk) (hns.id_le k)
  -- the limit solves the equation
  exact ⟨φ, isIntegralCurveOn_of_tendstoUniformlyOn
    (g := fun k t x => G (ns k) (t, x)) (le_add_of_nonneg_right hT)
    (isCompact_closedBall x₀ r) hfC (fun k => (hG_smooth (ns k)).continuous.continuousOn) hG
    (fun k => (hα_lip (ns k)).continuous.continuousOn) (fun k => hα_ball (ns k))
    (fun k => hα (ns k)) hφ⟩

/-- **Peano's existence theorem.**  A vector field `f(t, x)` continuous on an open set
`W ⊆ ℝ × E` of a finite-dimensional space has, through every `(t₀, x₀) ∈ W`, a solution on some
`[t₀, t₀ + T]` with `T > 0`.  Shrinking `T`, it stays in `W`, by continuity.  Solutions need not
be unique.

Reference: Hale, *Ordinary Differential Equations* (1969), Theorem I.1.1. -/
@[blueprint "thm:peano"
  (title := "Peano's existence theorem")
  (statement := /-- Let $E$ be finite-dimensional, $W \subseteq \mathbb{R} \times E$ open, and
    $f : \mathbb{R} \times E \to E$ continuous on $W$.  For every $(t_0, x_0) \in W$ there are
    $T > 0$ and $\alpha$ with $\alpha(t_0) = x_0$ and $\dot\alpha(t) = f(t, \alpha(t))$ on
    $[t_0, t_0 + T]$.

    Reference: Hale, \emph{Ordinary Differential Equations} (1969), Theorem~I.1.1. -/)
  (proof := /-- Pick $r > 0$ with $[t_0, t_0 + r] \times \bar B(x_0, r) \subseteq W$ and a bound
    $M$ for $\|f\|$ there, which exists by compactness.  Then
    \cref{thm:exists-isIntegralCurveOn-Icc-of-norm-le} gives a solution on $[t_0, t_0 + T]$ with
    $T = \min(r, r/(M+1)) > 0$. -/)]
theorem peano [FiniteDimensional ℝ E] {f : ℝ → E → E} {W : Set (ℝ × E)}
    (hW : IsOpen W)
    (hf : ContinuousOn (Function.uncurry f) W)
    {t₀ : ℝ} {x₀ : E}
    (h₀ : (t₀, x₀) ∈ W) :
    ∃ T > 0, ∃ α : ℝ → E, α t₀ = x₀ ∧ IsIntegralCurveOn α f (Icc t₀ (t₀ + T)) := by
  -- a cylinder `[t₀, t₀ + r] × B̄(x₀, r)` inside `W`, on which `‖f‖ ≤ M`
  obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.mp hW _ h₀
  set r := ρ / 2 with hr_def
  have hr : 0 < r := half_pos hρ
  have hCW : Icc t₀ (t₀ + r) ×ˢ closedBall x₀ r ⊆ W := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    refine hρW ?_
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
    exact ⟨by linarith [ht.2], (mem_closedBall.mp hx).trans_lt (half_lt_self hρ)⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_closedBall x₀ r)).exists_bound_of_continuousOn
    (hf.mono hCW)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (t₀, x₀) ⟨⟨le_rfl, by linarith⟩,
    mem_closedBall_self hr.le⟩)
  obtain ⟨α, hα₀, hα⟩ := exists_isIntegralCurveOn_Icc_of_norm_le hr (hf.mono hCW)
    fun t ht x hx => hM (t, x) ⟨ht, hx⟩
  exact ⟨_, lt_min hr (by positivity), α, hα₀, hα⟩

/-! ## The Picard operator as a contraction -/

/-- The Picard operator `P φ (t) = x₀ + ∫_{t₀}^t F(τ, φ τ) dτ` (Mathlib's `ODE.picard`) maps
functions continuous on `[t₀ - δ, t₀ + δ]` to functions continuous there.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.8(ii). -/
@[blueprint "ctds:ex:Picard-Lindelof-from-Banach:ii:continuous"
  (title := "The Picard operator preserves continuity")
  (statement := /-- Let $F : \mathbb{R} \times E \to E$ be continuous in its first argument and
    $\ell$-Lipschitz in its second.  For $\phi \in \mathcal{F}$, the function
    $P(\phi)(t) = x_0 + \int_{t_0}^t F(\tau, \phi(\tau)) \, d\tau$ is continuous on
    $[t_0 - \delta, t_0 + \delta]$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E1.8(ii). -/)
  (proof := /-- $F$ is jointly continuous (at $(s, z)$, add and subtract $F(t, z)$), so
    $\tau \mapsto F(\tau, \phi(\tau))$ is continuous on the interval and its integral is continuous
    in the upper limit. -/)]
theorem continuousOn_picard {F : ℝ → E → E} {ℓ : NNReal} {φ : ℝ → E}
    (hF_cont : ∀ x, Continuous fun t => F t x)
    (hF_lip : ∀ t, LipschitzWith ℓ (F t))
    (t₀ : ℝ)
    (x₀ : E)
    (δ : ℝ)
    (hφ : ContinuousOn φ (Icc (t₀ - δ) (t₀ + δ))) :
    ContinuousOn (ODE.picard F t₀ x₀ φ) (Icc (t₀ - δ) (t₀ + δ)) := by
  -- `F` is jointly continuous: continuous in time, Lipschitz in the state
  have hF : Continuous (Function.uncurry F) :=
    continuous_prod_of_continuous_lipschitzWith' (Function.uncurry F) ℓ hF_lip hF_cont
  -- the integral of the continuous integrand is differentiable in `t`, hence continuous
  intro t ht
  exact (ODE.hasDerivWithinAt_picard_Icc ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
    hF.continuousOn hφ (fun _ _ => mem_univ _) x₀ ht).continuousWithinAt

omit [CompleteSpace E] in
/-- The Picard operator is `ℓ δ`-Lipschitz for the max-norm: if `‖φ₁ - φ₂‖ ≤ M` on the interval,
then `‖P φ₁ - P φ₂‖ ≤ ℓ δ M` there.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.8(ii). -/
@[blueprint "ctds:ex:Picard-Lindelof-from-Banach:ii"
  (title := "Lipschitz bound for the Picard operator")
  (statement := /-- In the setting of \cref{ctds:ex:Picard-Lindelof-from-Banach:ii:continuous},
    if $\|\phi_1(s) - \phi_2(s)\| \le M$ for all $s \in [t_0 - \delta, t_0 + \delta]$, then
    $\|P(\phi_1)(t) - P(\phi_2)(t)\| \le \ell \delta M$ for all
    $t \in [t_0 - \delta, t_0 + \delta]$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E1.8(ii). -/)
  (proof := /-- $\|P(\phi_1)(t) - P(\phi_2)(t)\| \le |\int_{t_0}^t \ell
    \|\phi_1(\tau) - \phi_2(\tau)\| \, d\tau| \le \ell |t - t_0| M \le \ell \delta M$. -/)]
theorem norm_picard_sub_picard_le {F : ℝ → E → E} {ℓ : NNReal} {φ₁ φ₂ : ℝ → E} {δ M t : ℝ}
    (hF_cont : ∀ x, Continuous fun t => F t x)
    (hF_lip : ∀ t, LipschitzWith ℓ (F t))
    (t₀ : ℝ)
    (x₀ : E)
    (hφ₁ : ContinuousOn φ₁ (Icc (t₀ - δ) (t₀ + δ)))
    (hφ₂ : ContinuousOn φ₂ (Icc (t₀ - δ) (t₀ + δ)))
    (hM : ∀ s ∈ Icc (t₀ - δ) (t₀ + δ), ‖φ₁ s - φ₂ s‖ ≤ M)
    (ht : t ∈ Icc (t₀ - δ) (t₀ + δ)) :
    ‖ODE.picard F t₀ x₀ φ₁ t - ODE.picard F t₀ x₀ φ₂ t‖ ≤ ℓ * δ * M := by
  have ht₀ : t₀ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  have hsub : uIcc t₀ t ⊆ Icc (t₀ - δ) (t₀ + δ) := uIcc_subset_Icc ht₀ ht
  -- `F` is jointly continuous, so both integrands are integrable on `[t₀, t]`
  have hF := continuous_prod_of_continuous_lipschitzWith' (Function.uncurry F) ℓ hF_lip hF_cont
  -- `P φ₁ t - P φ₂ t = ∫_{t₀}^t (F(τ, φ₁ τ) - F(τ, φ₂ τ)) dτ`
  rw [ODE.picard_apply, ODE.picard_apply, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_sub
      (ODE.continuousOn_comp hF.continuousOn (hφ₁.mono hsub) (mapsTo_univ _ _)).intervalIntegrable
      (ODE.continuousOn_comp hF.continuousOn (hφ₂.mono hsub) (mapsTo_univ _ _)).intervalIntegrable]
  -- the integrand is bounded by `ℓ ‖φ₁ τ - φ₂ τ‖ ≤ ℓ M`, over an interval of length `|t - t₀| ≤ δ`
  calc ‖∫ τ in t₀..t, (F τ (φ₁ τ) - F τ (φ₂ τ))‖ ≤ ℓ * M * |t - t₀| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ =>
          ((hF_lip τ).norm_sub_le _ _).trans
            (by gcongr; exact hM τ (hsub (uIoc_subset_uIcc hτ)))
    _ ≤ ℓ * δ * M := by
        rw [mul_right_comm]
        gcongr
        · exact (norm_nonneg _).trans (hM t₀ ht₀)
        · exact (abs_sub_comm t t₀).trans_le (mem_Icc_iff_abs_le.2 ht)

/-- A function continuous on `[t₀ - δ, t₀ + δ]` is a fixed point of the Picard operator there iff
it solves `ẋ = F(t, x)`, `x(t₀) = x₀` there.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.8(iii). -/
@[blueprint "ctds:ex:Picard-Lindelof-from-Banach:iii"
  (title := "Fixed points of the Picard operator are solutions")
  (statement := /-- In the setting of \cref{ctds:ex:Picard-Lindelof-from-Banach:ii:continuous},
    with $\delta > 0$, $\phi \in \mathcal{F}$ is a fixed point of $P$ if and only if it solves
    $\dot x = F(t, x)$ on $[t_0 - \delta, t_0 + \delta]$ with $\phi(t_0) = x_0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E1.8(iii). -/)
  (proof := /-- A fixed point has derivative $F(t, \phi(t))$ by the fundamental theorem of
    calculus and value $x_0$ at $t_0$; conversely a solution has the continuous derivative
    $F(t, \phi(t))$ and integrates to $P(\phi) = \phi$. -/)]
theorem picard_fixedPoint_iff {F : ℝ → E → E} {ℓ : NNReal} {φ : ℝ → E} {δ : ℝ}
    (hF_cont : ∀ x, Continuous fun t => F t x)
    (hF_lip : ∀ t, LipschitzWith ℓ (F t))
    (t₀ : ℝ)
    (x₀ : E)
    (hδ : 0 < δ)
    (hφ : ContinuousOn φ (Icc (t₀ - δ) (t₀ + δ))) :
    (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ODE.picard F t₀ x₀ φ t = φ t) ↔
      φ t₀ = x₀ ∧ IsIntegralCurveOn φ F (Icc (t₀ - δ) (t₀ + δ)) := by
  -- `F` is jointly continuous
  have hF := continuous_prod_of_continuous_lipschitzWith' (Function.uncurry F) ℓ hF_lip hF_cont
  have ht₀ : t₀ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  constructor
  · -- fundamental theorem of calculus: `ODE.hasDerivWithinAt_picard_Icc`
    intro hfix
    refine ⟨(hfix t₀ ht₀).symm.trans ODE.picard_apply₀, fun t ht => ?_⟩
    exact (ODE.hasDerivWithinAt_picard_Icc ht₀ hF.continuousOn hφ (fun _ _ => mem_univ _) x₀
      ht).congr (fun s hs => (hfix s hs).symm) (hfix t ht).symm
  · -- integrating the derivative: `ODE.picard_eq_of_hasDerivAt`
    rintro ⟨h₀, hsol⟩ t ht
    have hsub : uIcc t₀ t ⊆ Icc (t₀ - δ) (t₀ + δ) := uIcc_subset_Icc ht₀ ht
    rw [← h₀]
    exact ODE.picard_eq_of_hasDerivAt hF.continuousOn (fun s hs => (hsol s (hsub hs)).mono hsub)
      (mapsTo_univ _ _)

/-- A fixed point of the Picard operator is continuously differentiable on the interval.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.8(iv). -/
@[blueprint "ctds:ex:Picard-Lindelof-from-Banach:iv"
  (title := "Fixed points of the Picard operator are continuously differentiable")
  (statement := /-- In the setting of \cref{ctds:ex:Picard-Lindelof-from-Banach:ii:continuous},
    every fixed point $\phi \in \mathcal{F}$ of $P$ is continuously differentiable on
    $[t_0 - \delta, t_0 + \delta]$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E1.8(iv). -/)
  (proof := /-- Its derivative $t \mapsto F(t, \phi(t))$
    (\cref{ctds:ex:Picard-Lindelof-from-Banach:iii}) is continuous. -/)]
theorem contDiffOn_of_picard_fixedPoint {F : ℝ → E → E} {ℓ : NNReal} {φ : ℝ → E} {δ : ℝ}
    (hF_cont : ∀ x, Continuous fun t => F t x)
    (hF_lip : ∀ t, LipschitzWith ℓ (F t))
    (t₀ : ℝ)
    (x₀ : E)
    (hφ : ContinuousOn φ (Icc (t₀ - δ) (t₀ + δ)))
    (hfix : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ODE.picard F t₀ x₀ φ t = φ t) :
    ContDiffOn ℝ 1 φ (Icc (t₀ - δ) (t₀ + δ)) := by
  rcases le_or_gt δ 0 with hδ | hδ
  · -- the interval is at most a point
    intro t ht
    rw [(subsingleton_Icc_of_ge (by linarith)).eq_singleton_of_mem ht]
    exact contDiffWithinAt_singleton
  · -- `φ` solves the equation, so its derivative is `t ↦ F(t, φ(t))`
    obtain ⟨-, hsol⟩ := (picard_fixedPoint_iff hF_cont hF_lip t₀ x₀ hδ hφ).mp hfix
    -- which is continuous, since `F` is jointly continuous
    have hderiv : ContinuousOn (fun t => F t (φ t)) (Icc (t₀ - δ) (t₀ + δ)) :=
      ODE.continuousOn_comp (continuous_prod_of_continuous_lipschitzWith'
        (Function.uncurry F) ℓ hF_lip hF_cont).continuousOn hφ (mapsTo_univ _ _)
    have hI := uniqueDiffOn_Icc (show t₀ - δ < t₀ + δ by linarith)
    exact (contDiffOn_one_iff_derivWithin hI).mpr
      ⟨fun t ht => (hsol t ht).differentiableWithinAt,
        hderiv.congr fun t ht => (hsol t ht).derivWithin (hI t ht)⟩

/-- **Picard–Lindelöf theorem**, existence.  For `F` continuous in time and `ℓ`-Lipschitz in the
state, and `ℓ δ < 1`, the initial value problem `ẋ = F(t, x)`, `x(t₀) = x₀` has a solution on
`[t₀ - δ, t₀ + δ]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 1.19. -/
@[blueprint "ctds:thm:PL:existence"
  (title := "Picard--Lindel\\\"of theorem: existence")
  (statement := /-- Let $F : \mathbb{R} \times E \to E$ be continuous in its first argument and
    $\ell$-Lipschitz in its second, on a Banach space $E$.  Given $(t_0, x_0)$ and $\delta > 0$
    with $\ell \delta < 1$, the equation $\dot x = F(t, x)$ has a solution
    $\phi : [t_0 - \delta, t_0 + \delta] \to E$ with $\phi(t_0) = x_0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~1.19. -/)
  (proof := /-- Let $\mathcal{F}$ be the continuous functions on $[t_0 - \delta, t_0 + \delta]$
    with the max-norm, a complete space since the interval is compact.  Extend
    $\phi \in \mathcal{F}$ to $\tilde\phi : \mathbb{R} \to E$ by its endpoint values outside the
    interval.  Then $P(\tilde\phi)$ is continuous on the interval
    (\cref{ctds:ex:Picard-Lindelof-from-Banach:ii:continuous}), so its restriction defines a
    self-map $\phi \mapsto P(\tilde\phi)$ of $\mathcal{F}$, which is $\ell\delta$-Lipschitz for
    the max-norm (\cref{ctds:ex:Picard-Lindelof-from-Banach:ii}), a contraction since
    $\ell\delta < 1$.  \Cref{ctds:thm:BCT:i} gives a fixed point $\phi$; its extension
    $\tilde\phi$ satisfies $P(\tilde\phi) = \tilde\phi$ on the interval, so it solves the initial
    value problem (\cref{ctds:ex:Picard-Lindelof-from-Banach:iii}). -/)]
theorem picard_lindelof {F : ℝ → E → E} {ℓ : NNReal} {δ : ℝ}
    (hF_cont : ∀ x, Continuous fun t => F t x)
    (hF_lip : ∀ t, LipschitzWith ℓ (F t))
    (t₀ : ℝ)
    (x₀ : E)
    (hδ : 0 < δ)
    (hℓδ : (ℓ : ℝ) * δ < 1) :
    ∃ φ : ℝ → E, φ t₀ = x₀ ∧ IsIntegralCurveOn φ F (Icc (t₀ - δ) (t₀ + δ)) := by
  have hI : t₀ - δ ≤ t₀ + δ := by linarith
  -- `φ ∈ C([t₀ - δ, t₀ + δ], E)`, extended by its endpoint values (`IccExtend`), is continuous
  have hext : ∀ φ : C(Icc (t₀ - δ) (t₀ + δ), E),
      ContinuousOn (IccExtend hI φ) (Icc (t₀ - δ) (t₀ + δ)) :=
    fun φ => (φ.continuous.Icc_extend' (h := hI)).continuousOn
  -- the Picard operator `φ ↦ P(φ̃)` on `C([t₀ - δ, t₀ + δ], E)`
  let T : C(Icc (t₀ - δ) (t₀ + δ), E) → C(Icc (t₀ - δ) (t₀ + δ), E) := fun φ =>
    ⟨fun t => ODE.picard F t₀ x₀ (IccExtend hI φ) t,
      (continuousOn_picard hF_cont hF_lip t₀ x₀ δ (hext φ)).domRestrict⟩
  -- `T` is `ℓ δ`-Lipschitz for the max-norm, a contraction since `ℓ δ < 1`
  have hT : ContractingWith (ℓ * ⟨δ, hδ.le⟩) T := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; exact hℓδ, LipschitzWith.of_dist_le_mul fun φ ψ => ?_⟩
    refine (ContinuousMap.dist_le (by positivity)).mpr fun t => ?_
    rw [dist_eq_norm]
    refine norm_picard_sub_picard_le hF_cont hF_lip t₀ x₀ (hext φ) (hext ψ) (fun s hs => ?_) t.2
    -- on the interval the extensions are `φ` and `ψ`, at distance at most `‖φ - ψ‖_max`
    rw [IccExtend_of_mem hI _ hs, IccExtend_of_mem hI _ hs, ← dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist _
  -- Banach's theorem gives a fixed point `φ`; its extension solves the problem
  obtain ⟨φ, hfix⟩ : ∃ φ, Function.IsFixedPt T φ := ⟨_, hT.fixedPoint_isFixedPt⟩
  refine ⟨IccExtend hI φ, (picard_fixedPoint_iff hF_cont hF_lip t₀ x₀ hδ (hext φ)).mp
    fun t ht => ?_⟩
  rw [IccExtend_of_mem hI _ ht]
  exact congrArg (· ⟨t, ht⟩) hfix

omit [CompleteSpace E] in
/-- **Picard–Lindelöf theorem**, uniqueness.  For `F` `ℓ`-Lipschitz in the state, two solutions of
`ẋ = F(t, x)` with the same initial value `x(t₀) = x₀` agree on `[t₀ - δ, t₀ + δ]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 1.19. -/
@[blueprint "ctds:thm:PL:uniqueness"
  (title := "Picard--Lindel\\\"of theorem: uniqueness")
  (statement := /-- Let $F : \mathbb{R} \times E \to E$ be $\ell$-Lipschitz in its second
    argument, on a normed space $E$.  Two solutions
    $\phi_1, \phi_2 : [t_0 - \delta, t_0 + \delta] \to E$ of $\dot x = F(t, x)$ with
    $\phi_1(t_0) = \phi_2(t_0) = x_0$ are equal.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~1.19. -/)
  (proof := /-- No bound on $\ell \delta$ is assumed, so the argument is Gr\"onwall's inequality
    rather than the contraction estimate: on $[t_0, t_0 + \delta]$, and after reversing time on
    $[t_0 - \delta, t_0]$, it gives
    $\|\phi_1(t) - \phi_2(t)\| \le \|\phi_1(t_0) - \phi_2(t_0)\| e^{\ell |t - t_0|} = 0$. -/)]
theorem picard_lindelof_eqOn {F : ℝ → E → E} {ℓ : NNReal} {δ t₀ : ℝ} {x₀ : E} {φ₁ φ₂ : ℝ → E}
    (hF_lip : ∀ t, LipschitzWith ℓ (F t))
    (hφ₁ : φ₁ t₀ = x₀)
    (hφ₂ : φ₂ t₀ = x₀)
    (h₁ : IsIntegralCurveOn φ₁ F (Icc (t₀ - δ) (t₀ + δ)))
    (h₂ : IsIntegralCurveOn φ₂ F (Icc (t₀ - δ) (t₀ + δ))) :
    EqOn φ₁ φ₂ (Icc (t₀ - δ) (t₀ + δ)) := by
  intro t ht
  rcases (show 0 ≤ δ by linarith [ht.1, ht.2]).eq_or_lt with rfl | hδ
  · -- `δ = 0`: the interval is the single point `t₀`
    obtain rfl : t = t₀ := by linarith [ht.1, ht.2]
    rw [hφ₁, hφ₂]
  · -- Grönwall on each side of `t₀` (`ODE_solution_unique_of_mem_Icc`)
    exact ODE_solution_unique_of_mem_Icc (s := fun _ => univ)
      (fun t _ => (hF_lip t).lipschitzOnWith) ⟨by linarith, by linarith⟩ h₁.continuousOn
      (fun t ht => (h₁ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (fun _ _ => mem_univ _) h₂.continuousOn
      (fun t ht => (h₂ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (fun _ _ => mem_univ _) (hφ₁.trans hφ₂.symm) ht

/-- **Picard–Lindelöf theorem**, regularity: a solution on `[t₀ - δ, t₀ + δ]` is continuously
differentiable there.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 1.19. -/
@[blueprint "ctds:thm:PL:regularity"
  (title := "Picard--Lindel\\\"of theorem: regularity")
  (statement := /-- In the setting of \cref{ctds:thm:PL:existence}, every solution on
    $[t_0 - \delta, t_0 + \delta]$ is continuously differentiable there.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~1.19. -/)
  (proof := /-- If $\delta \le 0$ the interval is at most a point.  Otherwise a solution is a fixed
    point of the Picard operator started at its own initial value
    (\cref{ctds:ex:Picard-Lindelof-from-Banach:iii}), hence continuously differentiable
    (\cref{ctds:ex:Picard-Lindelof-from-Banach:iv}): its derivative $t \mapsto F(t, \phi(t))$ is
    continuous, since $F$ is jointly continuous. -/)]
theorem contDiffOn_of_isIntegralCurveOn {F : ℝ → E → E} {ℓ : NNReal} {δ t₀ : ℝ} {φ : ℝ → E}
    (hF_cont : ∀ x, Continuous fun t => F t x)
    (hF_lip : ∀ t, LipschitzWith ℓ (F t))
    (hφ : IsIntegralCurveOn φ F (Icc (t₀ - δ) (t₀ + δ))) :
    ContDiffOn ℝ 1 φ (Icc (t₀ - δ) (t₀ + δ)) := by
  rcases le_or_gt δ 0 with hδ | hδ
  · -- the interval is at most a point
    intro t ht
    rw [(subsingleton_Icc_of_ge (by linarith)).eq_singleton_of_mem ht]
    exact contDiffWithinAt_singleton
  · -- a solution is a fixed point of the Picard operator started at its initial value
    exact contDiffOn_of_picard_fixedPoint hF_cont hF_lip t₀ (φ t₀) hφ.continuousOn
      ((picard_fixedPoint_iff hF_cont hF_lip t₀ (φ t₀) hδ hφ.continuousOn).mpr ⟨rfl, hφ⟩)
