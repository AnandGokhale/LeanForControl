/-
Copyright (c) 2026 Anand Gokhale, Titus Quah. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale, Titus Quah
-/
module

public import ControlLib.Analysis.DiniDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import ControlLib.ODEs.ODE_properties
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.ContinuousOn
public import ControlLib.Analysis.Continuity
public import ControlLib.Analysis.AbsolutelyContinuous
public import ControlLib.MatrixAlgebra.Metzler
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Architect
import ControlLib.MatrixAlgebra.Exponential
import ControlLib.ODEs.PicardLindelof

/-!
# `ODEs.ComparisonLemma`

The comparison lemma for scalar ODEs: if `u` is an exact solution of `u̇ = f(t, u)` with
`u(t₀) = u₀`, and `v` is continuous with upper Dini derivative satisfying
`D⁺v(t) ≤ f(t, v(t))` and `v(t₀) ≤ u₀`, then `v(t) ≤ u(t)` for all `t ∈ [t₀, t₁]`.

## Proof strategy (Khalil)

* **Claim 1** (`comparison_claim_1`): For any perturbed solution `z` of `ż = f(t, z) + λ`
  with `λ > 0`, we have `v(t) ≤ z(t)` on `[t₀, t₁]`. Proved by contradiction: assuming
  the set `S = {s | v(s) = z(s)}` has a supremum `a < t_bad` (where `v(t_bad) > z(t_bad)`),
  the Dini derivative inequality at `a` forces `f(a, z(a)) + λ ≤ f(a, v(a))`, contradicting
  `v(a) = z(a)` and `λ > 0`.

* **Claim 2** (`comparison_lemma`): `v(t) ≤ u(t)` follows by sending `λ → 0`. For each
  `λ > 0`, `v(t) ≤ z_λ(t)` by Claim 1, and `z_λ(t) ≤ u(t) + ε/2` by the
  continuous-dependence estimate (`continuous_dependence_parameters`). Since `ε > 0` is arbitrary,
  `v(t) ≤ u(t)`.

## Main declarations

* `isIntegralSolution_of_hasDerivAt` — converts a pointwise derivative condition into an
  integral solution.
* `comparison_lemma` — the full comparison inequality `v ≤ u`.
* `gronwall_bellman_comparison` — the Grönwall–Bellman Comparison Lemma: `D⁺ x ≤ a x + b` gives
  `x(t) ≤ e^{A(t₀, t)} x(t₀) + ∫_{t₀}^t e^{A(τ, t)} b(τ) dτ`, for `a` of either sign.
* `le_exp_mul_add_integral_of_diniDerivRight_le` — its constant-rate form on a closed interval
  `[0, T]`, with the continuity of the right-hand side (`continuous_exp_mul_add_integral`).
* `nonlinear_comparison` — the comparison lemma for an autonomous, locally Lipschitz right-hand
  side: `D⁺ x ≤ f(x)`, `ṙ = f(r)` and `x(t₀) ≤ r(t₀)` give `x ≤ r`.
* `nonlinear_comparison_of_antitoneOn` — the same for a nonincreasing `f`, with no Lipschitz
  bound; for `f = -G` with `G` nondecreasing, the solutions of `ρ̇ = -G(ρ)` exist on `[0, ∞)`
  (`exists_isIntegralCurveOn_neg_of_monotone`) and, when `G(0) = 0` and `ρ(0) ≥ 0`, stay
  nonnegative, are nonincreasing and converge to a zero of `G`
  (`IsIntegralCurveOn.exists_tendsto_of_monotone`, `IsIntegralCurveOn.tendsto_zero_of_monotone`).
* `LocallyLipschitzOn.le_exp_mul_add_integral_of_ae_mul_diniDerivRight_le` and the asymptotic and
  uniform estimates after it — the consequences of the Promotion Lemma for `m D⁺ m ≤ a m² + b m`.
* `AbsolutelyContinuousOnInterval.comparison_lemma` — the comparison lemma for absolutely
  continuous functions, with the differential inequalities holding almost everywhere.  Neither
  form implies the other: this one asks more of `v` (absolute continuity) and less of the
  inequality (almost everywhere, classical derivative) and of `f` (a one-sided Lipschitz bound
  along the two curves, no continuity).
* `cooperative_comparison` and its half-line form — the
  comparison lemma for cooperative linear systems: `M` Metzler and `ẋ ≤ M x + u` componentwise
  almost everywhere give `x(t) ≤ e^{M(t - t₀)} x(t₀) + ∫_{t₀}^t e^{M(t - s)} u(s) ds`.  Its
  discrete twin, `Matrix.IsNonnegative.le_pow_mulVec_of_succ_le_mulVec`, is matrix algebra and
  lives in `MatrixAlgebra/Metzler.lean`.

`comparison_claim_1` is a private step of the proof of `comparison_lemma`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

/-! ## Integral solution helper -/

/-- Converts a classical (pointwise) ODE solution into an integral solution.

If `u` has derivative `f(t, u(t))` at every interior point of `[t₀, t₁]`, is continuous on
`[t₀, t₁]`, and satisfies `u(t₀) = u₀`, then `u` is an integral solution in the sense of
`IsIntegralSolution`. -/
@[blueprint "lem:isIntegralSolution-of-hasDerivAt"
  (title := "Integral form from a pointwise derivative")
  (latexEnv := "lemma")
  (statement := /-- Let $u$ be continuous on $[t_0, t_1]$ with $u(t_0) = u_0$ and
    $\dot u(t) = f(t, u(t))$ at every interior point, and let $f$ be jointly continuous.  Then
    $u$ is an integral solution:
    \[
      u(s) = u_0 + \int_{t_0}^{s} f(\tau, u(\tau))\,\mathrm{d}\tau .
    \]. -/)
  (proof := /-- The fundamental theorem of calculus on $[t_0, s]$; the integrand is continuous
    there, being a composition of continuous maps. -/)]
lemma isIntegralSolution_of_hasDerivAt {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {t₀ t₁ u₀ : ℝ}
    (ht : t₀ ≤ t₁)
    (hu_deriv : ∀ t ∈ Ioo t₀ t₁, HasDerivAt u (f t (u t)) t)
    (hu_cont : ContinuousOn u (Icc t₀ t₁))
    (hf_cont : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hu₀      : u t₀ = u₀) :
    IsIntegralSolution t₀ t₁ u u₀ f := by
  unfold IsIntegralSolution
  rw [uIcc_of_le ht]
  intro s hs
  have h := hu_cont.mono (Icc_subset_Icc_right hs.2)
  have hint : IntervalIntegrable (fun τ => f τ (u τ)) MeasureTheory.volume t₀ s :=
    ContinuousOn.intervalIntegrable_of_Icc hs.1 (by fun_prop)
  refine ⟨hint, ?_⟩
  linarith [hu₀, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 h
    (fun _ hτ ↦ hu_deriv _ ⟨hτ.1, hτ.2.trans_le hs.2⟩) hint]

/-! ## The comparison lemma -/

/-- **Claim 1** of the comparison lemma: the subsolution `v` lies below every perturbed
solution `z` of `ż = f(t, z) + λ` when `λ > 0`.

Proved by contradiction. If `v(t_bad) > z(t_bad)` for some `t_bad ∈ [t₀, t₁]`, then since
`v(t₀) ≤ z(t₀) = u₀`, the intermediate value theorem gives a last crossing time
`a = sup {s ∈ [t₀, t_bad] | v(s) = z(s)}`. At `a`, the difference quotients of `v - z`
are eventually nonneg (because `v > z` on `(a, t_bad]`), so `D⁺v(a) ≥ ż(a)`. Combined with
`D⁺v(a) ≤ f(a, v(a)) = f(a, z(a))`, this gives `f(a, z(a)) + λ ≤ f(a, z(a))`,
contradicting `λ > 0`. -/
private lemma comparison_claim_1
    {f : ℝ → ℝ → ℝ} {v z : ℝ → ℝ} {t₀ t₁ u₀ lam : ℝ}
    (hlam : 0 < lam)
    (hz_sol : IsIntegralSolution t₀ t₁ z u₀ (fun s x => f s x + lam))
    (hz_deriv : ∀ t ∈ Ico t₀ t₁, HasDerivWithinAt z (f t (z t) + lam) (Ici t) t)
    (hv_cont : ContinuousOn v (Icc t₀ t₁))
    (hz_cont : ContinuousOn z (Icc t₀ t₁))
    (hDv : ∀ t ∈ Ico t₀ t₁, D⁺ v t ≤ f t (v t))
    (hv₀ : v t₀ ≤ u₀) :
    ∀ t ∈ Icc t₀ t₁, v t ≤ z t := by
  by_contra h_not
  push Not at h_not
  obtain ⟨t_bad, ht_bad_mem, h_bad_ineq⟩ := h_not
  have hz₀ : z t₀ = u₀ := by
    simpa [intervalIntegral.integral_same] using hz_sol t₀ left_mem_uIcc
  let diff s := v s - z s
  have h_cont_diff : ContinuousOn diff (Icc t₀ t_bad) :=
    (hv_cont.mono <| Icc_subset_Icc_right ht_bad_mem.2).sub
      (hz_cont.mono <| Icc_subset_Icc_right ht_bad_mem.2)
  have h_start : diff t₀ ≤ 0 := by simpa [diff, hz₀] using hv₀
  have h_end : 0 < diff t_bad := sub_pos.mpr h_bad_ineq
  have ht_lt : t₀ < t_bad := lt_of_le_of_ne ht_bad_mem.1 <| by
    rintro rfl; linarith
  obtain ⟨a, ha_mem, ha_eq_zero, h_strict⟩ :=
    h_cont_diff.exists_greatest_zero_of_nonpos_of_pos ht_lt h_start h_end
  have h_eq_a : z a = v a := sub_eq_zero.mp ha_eq_zero |>.symm
  have ha_strict_v : ∀ t ∈ Ioc a t_bad, z t < v t :=
    fun t ht_mem => sub_pos.mp (h_strict t ht_mem)
  have ha_Ico : a ∈ Ico t₀ t₁ := ⟨ha_mem.1, ha_mem.2.trans_le ht_bad_mem.2⟩
  -- `z` touches `v` at `a` and stays below it to the right, so `ż(a) = D⁺z(a) ≤ D⁺v(a)`.
  have h_chain : ((f a (z a) + lam : ℝ) : EReal) ≤ f a (v a) := calc
    ((f a (z a) + lam : ℝ) : EReal) = D⁺ z a :=
      (diniDerivRight_of_hasDerivWithinAt (hz_deriv a ha_Ico)).symm
    _ ≤ D⁺ v a := diniDerivRight_mono h_eq_a <| Filter.mem_of_superset
      (Ioc_mem_nhdsGT ha_mem.2) fun t ht => (ha_strict_v t ht).le
    _ ≤ f a (v a) := hDv a ha_Ico
  rw [h_eq_a] at h_chain
  linarith [EReal.coe_le_coe_iff.1 h_chain]

/-- **Comparison lemma.**  If `u` solves `u̇ = f(t, u)` with `u(t₀) = u₀`, and `v` is
continuous with `D⁺v(t) ≤ f(t, v(t))` and `v(t₀) ≤ u₀`, then `v(t) ≤ u(t)` on `[t₀, t₁]`.

Hypotheses:
* `f` is jointly continuous and globally Lipschitz in the state variable on `[t₀, t₁]`.
* `u` solves the ODE classically (pointwise derivative).
* `v` satisfies the Dini subsolution inequality.
* For each `λ > 0`, a perturbed solution `z_λ` of `ż = f(t, z) + λ` exists on `[t₀, t₁]`
  (the existence hypothesis `hz_exists`, kept for generality; it is always discharged by
  `exists_isIntegralSolution_Icc_of_lipschitz`).

The proof uses `comparison_claim_1` to get `v ≤ z_λ`, then `continuous_dependence_parameters`
to bound `‖u - z_λ‖ ≤ ε/2`, and concludes `v(t) < u(t) + ε` for all `ε > 0`.

For an absolutely continuous `v` satisfying the inequality only almost everywhere, as along a
Carathéodory trajectory, see `AbsolutelyContinuousOnInterval.comparison_lemma`.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), the comparison lemma. -/
@[blueprint "thm:comparison-lemma"
  (title := "Comparison lemma")
  (statement := /-- The comparison lemma of Khalil, \emph{Nonlinear Systems} (3rd ed.).  Let
    $f$ be jointly continuous and $L$-Lipschitz in its state argument on $[t_0, t_1]$, and suppose
    \begin{enumerate}
      \item $u$ is continuous on $[t_0,t_1]$ and solves $\dot u = f(t,u)$ with $u(t_0) = u_0$;
      \item $v$ is continuous on $[t_0,t_1]$ with $v(t_0) \le u_0$, satisfies the Dini
        subsolution inequality $D^{+}v(t) \le f(t, v(t))$;
      \item for every $\lambda > 0$ the perturbed equation
        $\dot z = f(t,z) + \lambda$, $z(t_0) = u_0$, has a solution on $[t_0,t_1]$.
    \end{enumerate}
    Then $v(t) \le u(t)$ for all $t \in [t_0, t_1]$.

    The perturbed solutions in (3) are taken as a hypothesis for generality, so that callers with
    solutions already in hand need not re-derive them.  Under the hypotheses already listed they
    always exist: $f + \lambda$ is Lipschitz exactly when $f$ is, so
    \cref{thm:exists-isIntegralSolution-Icc-of-lipschitz} discharges (3). -/)
  (proof := /-- Fix $\lambda > 0$ and let $z_\lambda$ be as in hypothesis (3).

    \emph{Claim: $v \le z_\lambda$ on $[t_0,t_1]$.}  Otherwise $v(t_{\mathrm{bad}}) >
    z_\lambda(t_{\mathrm{bad}})$ for some $t_{\mathrm{bad}}$, and since $v(t_0) \le
    z_\lambda(t_0)$ the continuous difference $v - z_\lambda$ has a last zero $a <
    t_{\mathrm{bad}}$, with $v > z_\lambda$ on $(a, t_{\mathrm{bad}}]$.  Being below $v$
    immediately to the right of $a$ forces $\dot z_\lambda(a) \le D^{+}v(a)$, so
    \[
      f(a, z_\lambda(a)) + \lambda \;\le\; D^{+}v(a) \;\le\; f(a, v(a)) = f(a, z_\lambda(a)),
    \]
    contradicting $\lambda > 0$.

    Now let $\varepsilon > 0$ and choose $\lambda$ small enough that
    \cref{thm:continuous-dependence-parameters} — which applies because $f$ is Lipschitz in its
    state argument, and which treats $\lambda$ as a perturbation of size $\lambda$ — gives
    $\|u - z_\lambda\| \le \varepsilon/2$ on $[t_0,t_1]$.  Then $v \le z_\lambda \le u +
    \varepsilon$.  As $\varepsilon$ was arbitrary, $v \le u$. -/)]
theorem comparison_lemma
    {f : ℝ → ℝ → ℝ} {u v : ℝ → ℝ} {t₀ t₁ u₀ : ℝ} {L : ℝ}
    (ht : t₀ < t₁)
    (hL : 0 < L)
    (hf_cont : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hLip     : ∀ t ∈ Icc t₀ t₁, LipschitzWith ⟨L, hL.le⟩ (f t))
    (hu_deriv : ∀ t ∈ Ioo t₀ t₁, HasDerivAt u (f t (u t)) t)
    (hu_cont  : ContinuousOn u (Icc t₀ t₁))
    (hu₀      : u t₀ = u₀)
    (hv_cont  : ContinuousOn v (Icc t₀ t₁))
    (hDv      : ∀ t ∈ Ico t₀ t₁, D⁺ v t ≤ f t (v t))
    (hv₀      : v t₀ ≤ u₀)
    (hz_exists : ∀ (lam : ℝ), 0 < lam →
        ∃ z : ℝ → ℝ, IsIntegralSolution t₀ t₁ z u₀ (fun s x => f s x + lam) ∧
                     ContinuousOn z (Icc t₀ t₁) ∧
                     ∀ s ∈ Ico t₀ t₁, HasDerivWithinAt z (f s (z s) + lam) (Ici s) s) :
    ∀ t ∈ Icc t₀ t₁, v t ≤ u t := by
  intro t ht_mem
  apply le_of_forall_pos_lt_add
  intro ε hε
  set C := (1 + 1 / L) * Real.exp (L * (t₁ - t₀)) with hC_def
  have hC : 0 < C := by positivity
  set lam := ε / 2 / C with hlam_def
  have hlam_pos : 0 < lam := div_pos (half_pos hε) hC
  have hlam_cond : lam * (1 + 1 / L) * Real.exp (L * (t₁ - t₀)) ≤ ε / 2 := by
    have hcancel : lam * C = ε / 2 := div_mul_cancel₀ _ hC.ne'
    linarith [show lam * (1 + 1 / L) * Real.exp (L * (t₁ - t₀)) = lam * C by
      rw [hC_def]; ring]
  obtain ⟨z, hz_sol, hz_cont, hz_deriv⟩ := hz_exists lam hlam_pos
  have hv_le_z : v t ≤ z t :=
    comparison_claim_1 hlam_pos hz_sol hz_deriv hv_cont hz_cont
      hDv hv₀ t ht_mem
  have hz_close : ‖u t - z t‖ ≤ ε / 2 := by
    have hu_sol : IsIntegralSolution t₀ t₁ u u₀ f :=
      isIntegralSolution_of_hasDerivAt ht.le hu_deriv hu_cont hf_cont hu₀
    have hg_cont : Continuous (fun (_ : ℝ × ℝ) => lam) := continuous_const
    have hg_bound : ∀ τ ∈ Icc t₀ t₁, ∀ x : ℝ, ‖lam‖ ≤ lam := by
      intro τ _ x
      rw [Real.norm_eq_abs, abs_of_pos hlam_pos]
    have hz₀_bound : ‖u₀ - u₀‖ ≤ lam := by simp [hlam_pos.le]
    exact continuous_dependence_parameters (K := ⟨L, hL.le⟩) (le_of_lt ht) hL hlam_cond
      hu_sol hz_sol hLip hg_bound hz₀_bound t ht_mem
  linarith [half_lt_self hε,
    (abs_le.mp (by rwa [← Real.norm_eq_abs] : |u t - z t| ≤ ε/2)).1]

/-! ## The Grönwall–Bellman Comparison Lemma -/

/-- **The Grönwall–Bellman Comparison Lemma**: if `a`, `b`, `x` are continuous on `[t₀, T)` and
`D⁺ x ≤ a x + b` there, then `x` lies below the solution of the corresponding differential
equation, `x(t) ≤ e^{A(t₀, t)} x(t₀) + ∫_{t₀}^t e^{A(τ, t)} b(τ) dτ` with
`A(s, t) = ∫_s^t a`.  The rate `a` may take either sign.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E3.30 (i). -/
@[blueprint "ctds:ex:comparison-lemma:i"
  (title := "Grönwall–Bellman Comparison Lemma")
  (statement := /-- Let $t_0 < T$, let $a, b, x$ be continuous on $[t_0, T)$, and suppose
    \[ D^{+} x(t) \le a(t)\, x(t) + b(t), \qquad t \in [t_0, T) \]
    (\cref{ctds:def:Dini-derivatives}).  Then, with $A(s, t) = \int_s^t a(\tau)\,\mathrm{d}\tau$,
    \[ x(t) \le e^{A(t_0, t)}\, x(t_0) + \int_{t_0}^t e^{A(\tau, t)}\, b(\tau)\,\mathrm{d}\tau,
      \qquad t \in [t_0, T). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E3.30~(i). -/)
  (proof := /-- At $t = t_0$ both sides equal $x(t_0)$.  Fix $t \in (t_0, T)$ and work on
    $[t_0, t]$, where $a$ and $b$ are continuous; extend them to continuous functions
    $\bar a, \bar b$ on $\mathbb{R}$ that agree with them on $[t_0, t]$ (compose with the
    projection onto $[t_0, t]$), and let $L = 1 + \max_{[t_0, t]} |a|$.  The field
    $f(s, y) = \bar a(s)\, y + \bar b(s)$ is jointly continuous and $L$-Lipschitz in $y$.
    The function $u(s) = e^{A(t_0, s)} x(t_0) + \int_{t_0}^s e^{A(\tau, s)}\, b(\tau)\,
    \mathrm{d}\tau$ solves $\dot u = f(s, u)$ on $(t_0, t)$ with $u(t_0) = x(t_0)$, by the
    fundamental theorem of calculus and differentiation of the integral in its upper limit;
    for $\lambda > 0$, the same formula with $b + \lambda$ in place of $b$ gives the perturbed
    solutions $z_\lambda$.  Since $D^{+} x(s) \le f(s, x(s))$ on $[t_0, t)$, the comparison lemma
    (\cref{thm:comparison-lemma}) on $[t_0, t]$ gives $x(t) \le u(t)$. -/)]
theorem gronwall_bellman_comparison {a b x : ℝ → ℝ} {t₀ T : ℝ}
    (ha : ContinuousOn a (Ico t₀ T))
    (hb : ContinuousOn b (Ico t₀ T))
    (hx : ContinuousOn x (Ico t₀ T))
    (hD : ∀ t ∈ Ico t₀ T, D⁺ x t ≤ (a t * x t + b t : ℝ)) :
    ∀ t ∈ Ico t₀ T, x t ≤ Real.exp (∫ τ in t₀..t, a τ) * x t₀ +
      ∫ τ in t₀..t, Real.exp (∫ r in τ..t, a r) * b τ := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht₀
  · simp
  -- Work on `[t₀, t]`, extending `a` and `b` continuously to `ℝ`, constant outside.
  have hsub : Icc t₀ t ⊆ Ico t₀ T := Icc_subset_Ico_right ht.2
  have hproj : Continuous fun s => (projIcc t₀ t ht₀.le s : ℝ) :=
    continuous_subtype_val.comp continuous_projIcc
  set abar : ℝ → ℝ := fun s => a (projIcc t₀ t ht₀.le s)
  set bbar : ℝ → ℝ := fun s => b (projIcc t₀ t ht₀.le s)
  have habar : Continuous abar := ha.comp_continuous hproj fun s => hsub (projIcc _ _ _ s).2
  have hbbar : Continuous bbar := hb.comp_continuous hproj fun s => hsub (projIcc _ _ _ s).2
  have habar_eq : EqOn abar a (Icc t₀ t) := fun s hs => by simp [abar, projIcc_of_mem _ hs]
  have hbbar_eq : EqOn bbar b (Icc t₀ t) := fun s hs => by simp [bbar, projIcc_of_mem _ hs]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (ha.mono hsub)
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM t₀ (left_mem_Icc.2 ht₀.le))
  -- `A(t₀, s)`, and the solutions `z_λ` of `ż = ā z + b̄ + λ`, `z(t₀) = x(t₀)`.
  set A : ℝ → ℝ := fun s => ∫ τ in t₀..s, abar τ
  have hA : ∀ s, HasDerivAt A (abar s) s := fun s =>
    (habar.integral_hasStrictDerivAt t₀ s).hasDerivAt
  have hA_cont : Continuous A := continuous_iff_continuousAt.2 fun s => (hA s).continuousAt
  set z : ℝ → ℝ → ℝ := fun lam s =>
    Real.exp (A s) * (x t₀ + ∫ τ in t₀..s, Real.exp (-A τ) * (bbar τ + lam))
  have hz : ∀ lam s, HasDerivAt (z lam) (abar s * z lam s + bbar s + lam) s := by
    intro lam s
    have h_int : Continuous fun τ => Real.exp (-A τ) * (bbar τ + lam) := by fun_prop
    have h : HasDerivAt (z lam) (Real.exp (A s) * abar s *
        (x t₀ + ∫ τ in t₀..s, Real.exp (-A τ) * (bbar τ + lam)) +
        Real.exp (A s) * (Real.exp (-A s) * (bbar s + lam))) s :=
      (hA s).exp.mul ((h_int.integral_hasStrictDerivAt t₀ s).hasDerivAt.const_add (x t₀))
    have h_one : Real.exp (A s) * Real.exp (-A s) = 1 := by rw [← Real.exp_add]; simp
    refine h.congr_deriv ?_
    simp only [z]
    linear_combination (bbar s + lam) * h_one
  have hz₀ : ∀ lam, z lam t₀ = x t₀ := fun lam => by simp [z, A]
  -- The comparison lemma for `f(s, y) = ā(s) y + b̄(s)`, which is `(M + 1)`-Lipschitz in `y`.
  have h_cmp := comparison_lemma (f := fun s y => abar s * y + bbar s) (u := z 0) (v := x)
    (u₀ := x t₀) (L := M + 1) ht₀ (by linarith) (by fun_prop)
    (fun s hs => LipschitzWith.of_dist_le_mul fun y w => by
      rw [Real.dist_eq, Real.dist_eq,
        show abar s * y + bbar s - (abar s * w + bbar s) = abar s * (y - w) by ring, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [habar_eq hs, ← Real.norm_eq_abs]
      exact (hM s hs).trans (le_add_of_nonneg_right zero_le_one))
    (fun s _ => (hz 0 s).congr_deriv (add_zero _))
    (fun s _ => (hz 0 s).continuousAt.continuousWithinAt) (hz₀ 0) (hx.mono hsub)
    (fun s hs => by
      simpa only [habar_eq (Ico_subset_Icc_self hs), hbbar_eq (Ico_subset_Icc_self hs)]
        using hD s (hsub (Ico_subset_Icc_self hs)))
    le_rfl
    (fun lam _ => ⟨z lam, isIntegralSolution_of_hasDerivAt ht₀.le (fun s _ => hz lam s)
      (fun s _ => (hz lam s).continuousAt.continuousWithinAt) (by fun_prop) (hz₀ lam),
      fun s _ => (hz lam s).continuousAt.continuousWithinAt,
      fun s _ => (hz lam s).hasDerivWithinAt⟩)
    t (right_mem_Icc.2 ht₀.le)
  -- `z₀(t)` is the right-hand side: `A(τ, t) = A(t₀, t) - A(t₀, τ)`.
  have hA_eq : ∀ τ ∈ Icc t₀ t, ∫ r in τ..t, a r = A t - A τ := fun τ hτ => by
    rw [intervalIntegral.integral_interval_sub_left (habar.intervalIntegrable _ _)
      (habar.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun r hr => (habar_eq ?_).symm
    rw [uIcc_of_le hτ.2] at hr
    exact ⟨hτ.1.trans hr.1, hr.2⟩
  have hA₀ : ∫ τ in t₀..t, a τ = A t := by simpa [A] using hA_eq t₀ (left_mem_Icc.2 ht₀.le)
  refine h_cmp.trans_eq ?_
  simp only [z, add_zero]
  rw [mul_add, ← intervalIntegral.integral_const_mul, hA₀]
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [uIcc_of_le ht₀.le] at hτ
  rw [hA_eq τ hτ, hbbar_eq hτ, Real.exp_sub, Real.exp_neg, div_eq_mul_inv]
  ring

/-- **The Grönwall–Bellman Comparison Lemma on a half-line**: if `a`, `b`, `x` are continuous
on `[t₀, ∞)` and `D⁺ x ≤ a x + b` there, then
`x(t) ≤ e^{A(t₀, t)} x(t₀) + ∫_{t₀}^t e^{A(τ, t)} b(τ) dτ` for `t ≥ t₀`, with
`A(s, t) = ∫_s^t a`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E3.30 (i). -/
@[blueprint "ctds:ex:comparison-lemma:i:half-line"
  (title := "Grönwall–Bellman Comparison Lemma on a half-line")
  (statement := /-- Let $a, b, x$ be continuous on $[t_0, \infty)$, and suppose
    \[ D^{+} x(t) \le a(t)\, x(t) + b(t), \qquad t \ge t_0 \]
    (\cref{ctds:def:Dini-derivatives}).  Then, with $A(s, t) = \int_s^t a(\tau)\,\mathrm{d}\tau$,
    \[ x(t) \le e^{A(t_0, t)}\, x(t_0) + \int_{t_0}^t e^{A(\tau, t)}\, b(\tau)\,\mathrm{d}\tau,
      \qquad t \ge t_0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E3.30~(i). -/)
  (proof := /-- Given $t \ge t_0$, apply \cref{ctds:ex:comparison-lemma:i} on
    $[t_0, t + 1)$. -/)]
theorem gronwall_bellman_comparison_Ici {a b x : ℝ → ℝ} {t₀ : ℝ}
    (ha : ContinuousOn a (Ici t₀))
    (hb : ContinuousOn b (Ici t₀))
    (hx : ContinuousOn x (Ici t₀))
    (hD : ∀ t ∈ Ici t₀, D⁺ x t ≤ (a t * x t + b t : ℝ)) :
    ∀ t ∈ Ici t₀, x t ≤ Real.exp (∫ τ in t₀..t, a τ) * x t₀ +
      ∫ τ in t₀..t, Real.exp (∫ r in τ..t, a r) * b τ := fun t ht =>
  gronwall_bellman_comparison (T := t + 1) (ha.mono Ico_subset_Ici_self)
    (hb.mono Ico_subset_Ici_self) (hx.mono Ico_subset_Ici_self) (fun s hs => hD s hs.1) t
    ⟨ht, lt_add_one t⟩

/-- The right-hand side `e^{μ t} c + ∫₀ᵗ e^{(t-τ) μ} g(τ) dτ` of the forced bound is continuous. -/
@[blueprint "lem:continuous-exp-mul-add-integral"
  (title := "Continuity of the forced bound")
  (latexEnv := "lemma")
  (statement := /-- For $\mu, c \in \mathbb{R}$ and a continuous $g : \mathbb{R} \to \mathbb{R}$,
    the function
    \[ t \mapsto e^{\mu t} c + \int_0^t e^{(t - \tau) \mu} g(\tau)\, \mathrm{d}\tau \]
    is continuous. -/)
  (proof := /-- The integral equals $e^{\mu t} \int_0^t e^{-\tau \mu} g(\tau)\, \mathrm{d}\tau$.
    The integral of a continuous function is continuous in its upper limit, and products and
    sums of continuous functions are continuous. -/)]
theorem continuous_exp_mul_add_integral
    (μ c : ℝ)
    {g : ℝ → ℝ}
    (hg : Continuous g) :
    Continuous fun t => Real.exp (μ * t) * c + ∫ τ in (0 : ℝ)..t, Real.exp ((t - τ) * μ) * g τ := by
  have hk : Continuous fun τ => Real.exp (-(τ * μ)) * g τ :=
    (Real.continuous_exp.comp (continuous_id.mul continuous_const).neg).mul hg
  have hprim : Continuous fun t => ∫ τ in (0 : ℝ)..t, Real.exp (-(τ * μ)) * g τ :=
    continuous_iff_continuousAt.2 fun b =>
      (hk.integral_hasStrictDerivAt 0 b).hasDerivAt.continuousAt
  have hint : (fun t => Real.exp (μ * t) * c + ∫ τ in (0 : ℝ)..t, Real.exp ((t - τ) * μ) * g τ) =
      fun t => Real.exp (μ * t) * c +
        Real.exp (μ * t) * ∫ τ in (0 : ℝ)..t, Real.exp (-(τ * μ)) * g τ := by
    funext t
    rw [← intervalIntegral.integral_const_mul]
    refine congrArg (Real.exp (μ * t) * c + ·) (intervalIntegral.integral_congr fun τ _ => ?_)
    rw [← mul_assoc, ← Real.exp_add, show μ * t + -(τ * μ) = (t - τ) * μ by ring]
  rw [hint]
  have he : Continuous fun t : ℝ => Real.exp (μ * t) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  exact (he.mul continuous_const).add (he.mul hprim)

/-- **Comparison on a closed interval** with a constant rate: if `g` is continuous on `[0, T]`,
`b` is continuous and `D⁺ g(t) ≤ μ g(t) + b(t)` for `0 ≤ t < T`, then
`g(t) ≤ e^{μ t} g(0) + ∫₀ᵗ e^{(t-τ) μ} b(τ) dτ` for `t ∈ [0, T]`. -/
@[blueprint "lem:le-exp-mul-add-integral-of-diniDerivRight-le"
  (title := "Comparison with a constant rate on a closed interval")
  (latexEnv := "lemma")
  (statement := /-- Let $\mu, T \in \mathbb{R}$, let $g : \mathbb{R} \to \mathbb{R}$ be
    continuous on $[0, T]$ and let $b : \mathbb{R} \to \mathbb{R}$ be continuous. If
    $D^{+} g(t) \le \mu\, g(t) + b(t)$ for $0 \le t < T$, then, for every $t \in [0, T]$,
    \[ g(t) \le e^{\mu t} g(0) + \int_0^t e^{(t - \tau) \mu} b(\tau)\, \mathrm{d}\tau. \] -/)
  (proof := /-- The Comparison Lemma (\cref{ctds:ex:comparison-lemma:i}) gives the bound for
    $0 \le t < T$, and continuity of both sides
    (\cref{lem:continuous-exp-mul-add-integral}) extends it to $t = T$. -/)]
theorem le_exp_mul_add_integral_of_diniDerivRight_le
    {g b : ℝ → ℝ} {μ T : ℝ}
    (hg : ContinuousOn g (Icc 0 T))
    (hb : Continuous b)
    (hD : ∀ t ∈ Ico 0 T, D⁺ g t ≤ ((μ * g t + b t : ℝ) : EReal)) :
    ∀ t ∈ Icc 0 T, g t ≤ Real.exp (μ * t) * g 0 +
      ∫ τ in (0 : ℝ)..t, Real.exp ((t - τ) * μ) * b τ := by
  have hIco : ∀ t ∈ Ico 0 T, g t ≤ Real.exp (μ * t) * g 0 +
      ∫ τ in (0 : ℝ)..t, Real.exp ((t - τ) * μ) * b τ := by
    intro t ht
    have h := gronwall_bellman_comparison (a := fun _ => μ) (b := b) (x := g) (t₀ := 0) (T := T)
      continuousOn_const hb.continuousOn (hg.mono Ico_subset_Icc_self) hD t ht
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
    rwa [mul_comm μ t]
  have hcont := continuous_exp_mul_add_integral μ (g 0) hb
  intro t ht
  rcases eq_or_lt_of_le ht.2 with htT | htT
  · subst htT
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0
      simp
    · have hcl : t ∈ closure (Ico 0 t) := by
        rw [closure_Ico h0.ne]
        exact right_mem_Icc.2 h0.le
      exact ContinuousWithinAt.closure_le hcl ((hg t ht).mono Ico_subset_Icc_self)
        hcont.continuousWithinAt hIco
  · exact hIco t ⟨ht.1, htT⟩

/-! ## The nonlinear comparison lemma -/

/-- **The nonlinear comparison lemma**: let `f` be locally Lipschitz on `J ⊆ ℝ`, let `x` be
continuous on `[t₀, T)` and let `r` solve `ṙ = f(r)` on `[t₀, T)`, both with values in `J`.  If
`x(t₀) ≤ r(t₀)` and `D⁺ x ≤ f(x)` on `[t₀, T)`, then `x ≤ r` on `[t₀, T)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E3.30 (ii). -/
@[blueprint "ctds:ex:comparison-lemma:ii"
  (title := "Nonlinear comparison lemma")
  (statement := /-- Let $t_0 < T$, let $J \subseteq \mathbb{R}$, let $f : J \to \mathbb{R}$ be
    locally Lipschitz, and let $x, r : [t_0, T) \to J$, with $x$ continuous and $r$
    differentiable, satisfy
    \[ x(t_0) \le r(t_0), \qquad D^{+} x(t) \le f\bigl(x(t)\bigr), \qquad
      \dot r(t) = f\bigl(r(t)\bigr), \qquad t \in [t_0, T) \]
    (\cref{ctds:def:Dini-derivatives}).  Then $x(t) \le r(t)$ for $t \in [t_0, T)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E3.30~(ii). -/)
  (proof := /-- At $t = t_0$ this is the assumption.  Fix $t \in (t_0, T)$ and work on
    $[t_0, t]$.  The function $r$ is continuous there, being differentiable, so
    $K = x([t_0, t]) \cup r([t_0, t])$ is a compact subset of $J$, and $f$, locally Lipschitz on
    $J$, is $\ell$-Lipschitz on $K$ for some $\ell \ge 0$.  Extend $f|_K$ to an $\ell$-Lipschitz
    function $g : \mathbb{R} \to \mathbb{R}$ (McShane extension).  On $[t_0, t]$ the curves stay
    in $K$, so $\dot r = g(r)$ and $D^{+} x \le g(x)$.  The field $(s, y) \mapsto g(y)$ is
    jointly continuous and $(\ell + 1)$-Lipschitz in $y$, and for $\lambda > 0$ the perturbed
    equation $\dot z = g(z) + \lambda$, $z(t_0) = r(t_0)$, has a solution on $[t_0, t]$
    (\cref{thm:exists-isIntegralSolution-Icc-of-lipschitz}).  The comparison lemma
    (\cref{thm:comparison-lemma}) on $[t_0, t]$ with $u = r$ and $v = x$ gives
    $x(t) \le r(t)$. -/)]
theorem nonlinear_comparison {f x r : ℝ → ℝ} {J : Set ℝ} {t₀ T : ℝ}
    (hf : LocallyLipschitzOn J f)
    (hx : ContinuousOn x (Ico t₀ T))
    (hxJ : MapsTo x (Ico t₀ T) J)
    (hr : IsIntegralCurveOn r (fun _ y => f y) (Ico t₀ T))
    (hrJ : MapsTo r (Ico t₀ T) J)
    (h₀ : x t₀ ≤ r t₀)
    (hD : ∀ t ∈ Ico t₀ T, D⁺ x t ≤ f (x t)) :
    ∀ t ∈ Ico t₀ T, x t ≤ r t := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht₀
  · exact h₀
  -- Work on `[t₀, t]`, where both curves stay in the compact set `K ⊆ J`.
  have hsub : Icc t₀ t ⊆ Ico t₀ T := Icc_subset_Ico_right ht.2
  have hr_cont : ContinuousOn r (Icc t₀ t) := (hr.mono hsub).continuousOn
  set K := x '' Icc t₀ t ∪ r '' Icc t₀ t
  have hK : IsCompact K := (isCompact_Icc.image_of_continuousOn (hx.mono hsub)).union
    (isCompact_Icc.image_of_continuousOn hr_cont)
  have hKJ : K ⊆ J := union_subset ((hxJ.mono_left hsub).image_subset)
    ((hrJ.mono_left hsub).image_subset)
  -- `f` is `ℓ`-Lipschitz on `K`; `g` is its McShane extension to `ℝ`.
  obtain ⟨ℓ, hℓ⟩ := (hf.mono hKJ).exists_lipschitzOnWith_of_compact hK
  obtain ⟨g, hg, hfg⟩ := hℓ.extend_real
  have hg_cont := hg.continuous
  have hL : (0 : ℝ) < ℓ + 1 := by positivity
  exact comparison_lemma (f := fun _ y ↦ g y) (u := r) (v := x) (u₀ := r t₀) ht₀ hL
    (by fun_prop) (fun _ _ ↦ hg.weaken (NNReal.coe_le_coe.mp (le_add_of_nonneg_right zero_le_one)))
    (fun s hs ↦ by
      rw [← hfg (Or.inr ⟨s, Ioo_subset_Icc_self hs, rfl⟩)]
      exact (hr s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
        (Ico_mem_nhds hs.1 (hs.2.trans ht.2)))
    hr_cont rfl (hx.mono hsub)
    (fun s hs ↦ by
      rw [← hfg (Or.inl ⟨s, Ico_subset_Icc_self hs, rfl⟩)]
      exact hD s (hsub (Ico_subset_Icc_self hs)))
    h₀
    (fun lam _ ↦ exists_isIntegralSolution_Icc_of_lipschitz (g := fun _ y ↦ g y + lam)
      (by fun_prop)
      (fun _ ↦ LipschitzWith.of_dist_le_mul fun y w ↦ by
        simpa [Real.dist_eq] using hg.dist_le_mul y w)
      ht₀.le)
    t (right_mem_Icc.2 ht₀.le)

/-- **The nonlinear comparison lemma on a half-line**: let `f` be locally Lipschitz on
`J ⊆ ℝ`, let `x` be continuous on `[t₀, ∞)` and let `r` solve `ṙ = f(r)` on `[t₀, ∞)`, both with
values in `J`.  If `x(t₀) ≤ r(t₀)` and `D⁺ x ≤ f(x)` for `t ≥ t₀`, then `x ≤ r` for `t ≥ t₀`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E3.30 (ii). -/
@[blueprint "ctds:ex:comparison-lemma:ii:half-line"
  (title := "Nonlinear comparison lemma on a half-line")
  (statement := /-- Let $J \subseteq \mathbb{R}$, let $f : J \to \mathbb{R}$ be locally
    Lipschitz, and let $x, r : [t_0, \infty) \to J$, with $x$ continuous and $r$
    differentiable, satisfy
    \[ x(t_0) \le r(t_0), \qquad D^{+} x(t) \le f\bigl(x(t)\bigr), \qquad
      \dot r(t) = f\bigl(r(t)\bigr), \qquad t \ge t_0 \]
    (\cref{ctds:def:Dini-derivatives}).  Then $x(t) \le r(t)$ for $t \ge t_0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E3.30~(ii). -/)
  (proof := /-- Given $t \ge t_0$, apply \cref{ctds:ex:comparison-lemma:ii} on
    $[t_0, t + 1)$. -/)]
theorem nonlinear_comparison_Ici {f x r : ℝ → ℝ} {J : Set ℝ} {t₀ : ℝ}
    (hf : LocallyLipschitzOn J f)
    (hx : ContinuousOn x (Ici t₀))
    (hxJ : MapsTo x (Ici t₀) J)
    (hr : IsIntegralCurveOn r (fun _ y => f y) (Ici t₀))
    (hrJ : MapsTo r (Ici t₀) J)
    (h₀ : x t₀ ≤ r t₀)
    (hD : ∀ t ∈ Ici t₀, D⁺ x t ≤ f (x t)) :
    ∀ t ∈ Ici t₀, x t ≤ r t := fun t ht ↦
  nonlinear_comparison (T := t + 1) hf (hx.mono Ico_subset_Ici_self)
    (hxJ.mono_left Ico_subset_Ici_self) (hr.mono Ico_subset_Ici_self)
    (hrJ.mono_left Ico_subset_Ici_self) h₀ (fun s hs ↦ hD s hs.1) t ⟨ht, lt_add_one t⟩

/-! ## Comparison for a nonincreasing field

For `ṙ = f(r)` with `f` nonincreasing, as `f = -G` with `G` nondecreasing, comparison needs no
Lipschitz bound, and the solutions from `r(0) ≥ 0` of `ṙ = -G(r)` with `G(0) = 0` decrease to a
zero of `G`. -/

-- Port: `../predictiveCoding/Research/Foundations/DiniRates.lean`, `le_of_diniDerivRight_le_neg`
-- (line 465; `f = -k` with `k` monotone on `ℝ`, `t₀ = 0`, `J = ℝ`); PC proves it through
-- `max (x - r) 0`, which has `D⁺ ≤ 0`.
/-- **Comparison for a nonincreasing field**: let `f` be nonincreasing on `J ⊆ ℝ`, let `x` be
continuous on `[t₀, ∞)` and let `r` solve `ṙ = f(r)` on `[t₀, ∞)`, both with values in `J`.  If
`x(t₀) ≤ r(t₀)` and `D⁺ x ≤ f(x)` for `t ≥ t₀`, then `x ≤ r` for `t ≥ t₀`.  No Lipschitz or
continuity assumption on `f`. -/
@[blueprint "thm:nonlinear-comparison-of-antitoneOn"
  (title := "Comparison lemma for a nonincreasing field")
  (statement := /-- Let $J \subseteq \mathbb{R}$, let $f : J \to \mathbb{R}$ be nonincreasing,
    and let $x, r : [t_0, \infty) \to J$, with $x$ continuous and $r$ differentiable, satisfy
    \[ x(t_0) \le r(t_0), \qquad D^{+} x(t) \le f\bigl(x(t)\bigr), \qquad
      \dot r(t) = f\bigl(r(t)\bigr), \qquad t \ge t_0 \]
    (\cref{ctds:def:Dini-derivatives}).  Then $x(t) \le r(t)$ for $t \ge t_0$. -/)
  (proof := /-- Let $W = x - r$, continuous on $[t_0, \infty)$, and $W^{+} = \max(W, 0)$, with
    $W^{+}(t_0) = 0$.  We show $D^{+} W^{+}(t) \le 0$ for $t \ge t_0$.  If $W(t) < 0$, then
    $W^{+} = 0$ just after $t$.  If $W(t) \ge 0$, then $x(t) \ge r(t)$ and, $f$ being
    nonincreasing, $D^{+} W(t) = D^{+} x(t) - \dot r(t) \le f(x(t)) - f(r(t)) \le 0$
    (\cref{lem:diniDerivRight-add-of-hasDerivWithinAt}); as $W^{+}(t) = W(t) \ge 0$,
    $W^{+}(t + h) - W^{+}(t) \le \max(W(t + h) - W(t), 0)$, so $D^{+} W^{+}(t) \le 0$.  By
    \cref{lem:lowerSemicontinuousOn-antitoneOn-of-diniDerivRight-nonpos}, $W^{+}$ is
    nonincreasing on $[t_0, t]$, so $W^{+}(t) \le W^{+}(t_0) = 0$, that is $x(t) \le r(t)$. -/)]
theorem nonlinear_comparison_of_antitoneOn {f x r : ℝ → ℝ} {J : Set ℝ} {t₀ : ℝ}
    (hf : AntitoneOn f J)
    (hx : ContinuousOn x (Ici t₀))
    (hxJ : MapsTo x (Ici t₀) J)
    (hr : IsIntegralCurveOn r (fun _ y => f y) (Ici t₀))
    (hrJ : MapsTo r (Ici t₀) J)
    (h₀ : x t₀ ≤ r t₀)
    (hD : ∀ t ∈ Ici t₀, D⁺ x t ≤ f (x t)) :
    ∀ t ∈ Ici t₀, x t ≤ r t := by
  -- `W⁺ = max (x - r) 0` is continuous, vanishes at `t₀` and has `D⁺ W⁺ ≤ 0`, so it stays `0`.
  set W : ℝ → ℝ := fun s => x s - r s
  have hWc : ContinuousOn W (Ici t₀) := hx.sub hr.continuousOn
  set Wp : ℝ → ℝ := fun s => max (W s) 0
  have hDWp : ∀ t ∈ Ici t₀, D⁺ Wp t ≤ 0 := fun t ht => by
    have hWt : ContinuousWithinAt W (Ici t) t := (hWc t ht).mono (Ici_subset_Ici.2 ht)
    suffices h : D⁺ Wp t ≤ ((0 : ℝ) : EReal) by exact_mod_cast h
    refine diniDerivRight_le_iff.2 fun ε hε => ?_
    rcases lt_or_ge (W t) 0 with hneg | hnn
    · -- `W < 0` just after `t`, where `W⁺ = 0`.
      have h_shift : Tendsto (fun h : ℝ => t + h) (𝓝[>] 0) (𝓝[Ici t] t) :=
        tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto' 0 t
          (add_zero t)).mono_left nhdsWithin_le_nhds,
          eventually_mem_nhdsWithin.mono fun h (hh : 0 < h) => by
            simp only [mem_Ici]; linarith⟩
      filter_upwards [(hWt.tendsto.comp h_shift).eventually (gt_mem_nhds hneg)] with h hh
      simp only [Function.comp_apply] at hh
      simp [Wp, max_eq_right hh.le, max_eq_right hneg.le, hε.le]
    · -- Where `x ≥ r`, `D⁺ W ≤ f(x) - f(r) ≤ 0`, and `W⁺` grows no faster than `W`.
      have hDW : D⁺ W t ≤ ((0 : ℝ) : EReal) := by
        rw [show W = x + -r by ext; simp [W, sub_eq_add_neg],
          diniDerivRight_add_of_hasDerivWithinAt ((hr t ht).mono (Ici_subset_Ici.2 ht)).neg]
        have hff : f (x t) ≤ f (r t) := hf (hrJ ht) (hxJ ht) (by simpa [W] using hnn)
        calc D⁺ x t + ((-f (r t) : ℝ) : EReal) ≤ ((f (x t) : ℝ) : EReal) + ((-f (r t) : ℝ)) :=
              add_le_add (hD t ht) le_rfl
          _ ≤ ((0 : ℝ) : EReal) := by
              rw [← EReal.coe_add]; exact EReal.coe_le_coe_iff.2 (by linarith)
      filter_upwards [diniDerivRight_le_iff.1 hDW ε hε, self_mem_nhdsWithin]
        with h hq (hh : 0 < h)
      rw [zero_add, div_le_iff₀ hh] at hq ⊢
      change max (W (t + h)) 0 - max (W t) 0 ≤ ε * h
      rw [max_eq_left hnn]
      have := max_le (show W (t + h) ≤ W t + ε * h by linarith)
        (show (0 : ℝ) ≤ W t + ε * h by nlinarith)
      linarith
  intro t ht
  have hanti := LowerSemicontinuousOn.antitoneOn_of_diniDerivRight_nonpos (a := t₀) (b := t)
    ((hWc.sup continuousOn_const).mono Icc_subset_Ici_self).lowerSemicontinuousOn
    fun s hs => hDWp s hs.1
  have h2 : W t ≤ 0 := (le_max_left (W t) 0).trans
    ((hanti (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht).trans (max_eq_right (sub_nonpos.2 h₀)).le)
  simpa [W, sub_nonpos] using h2

/-- Uniqueness for `ρ̇ = -H(ρ)` with `H` nondecreasing: two solutions on `[0, T]` with the same
initial value agree there, as `(u - v)²` is nonincreasing. -/
private theorem eqOn_Icc_of_isIntegralCurveOn_neg_of_monotone {H u v : ℝ → ℝ} {T : ℝ}
    (hH : Monotone H)
    (hu : IsIntegralCurveOn u (fun _ r => -H r) (Icc 0 T))
    (hv : IsIntegralCurveOn v (fun _ r => -H r) (Icc 0 T))
    (h0 : u 0 = v 0) :
    EqOn u v (Icc 0 T) := by
  -- The derivative of `(u - v)²` is `-2 (u - v)(H(u) - H(v)) ≤ 0`.
  have hanti : AntitoneOn (fun t => (u t - v t) ^ 2) (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      ((hu.continuousOn.sub hv.continuousOn).pow 2)
      (fun t ht => (((hu t (interior_subset ht)).sub (hv t (interior_subset ht))).pow 2).mono
        interior_subset) fun t _ => ?_
    have h : 0 ≤ (u t - v t) * (H (u t) - H (v t)) := by
      rcases le_total (v t) (u t) with h | h
      · exact mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (hH h))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) (sub_nonpos.2 (hH h))
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    simp only [Nat.cast_ofNat, Pi.sub_apply]
    nlinarith
  intro t ht
  have h : (u t - v t) ^ 2 ≤ (u 0 - v 0) ^ 2 := hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  rw [h0, sub_self, zero_pow two_ne_zero] at h
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _)))

/-- Global solutions of `ρ̇ = -H(ρ)` for `H` continuous, nondecreasing and bounded: Peano on each
`[0, n]`, and the solutions agree, so they glue. -/
private theorem exists_isIntegralCurveOn_neg_of_monotone_of_abs_le {H : ℝ → ℝ} {c : ℝ}
    (hH : Continuous H)
    (hHm : Monotone H)
    (hc : ∀ r, |H r| ≤ c)
    (r₀ : ℝ) :
    ∃ ρ, ρ 0 = r₀ ∧ IsIntegralCurveOn ρ (fun _ r => -H r) (Ici 0) := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  -- A solution on `[0, n]`, from Peano on the cylinder of radius `(c + 1)(n + 1)`.
  have hloc (n : ℕ) :
      ∃ α : ℝ → ℝ, α 0 = r₀ ∧ IsIntegralCurveOn α (fun _ r => -H r) (Icc 0 n) := by
    obtain ⟨α, hα0, hα⟩ := exists_isIntegralCurveOn_Icc_of_norm_le (f := fun _ r => -H r)
      (t₀ := 0) (x₀ := r₀) (r := (c + 1) * (n + 1)) (M := c) (by positivity)
      (hH.comp continuous_snd).neg.continuousOn
      (fun _ _ x _ => by rw [norm_neg, Real.norm_eq_abs]; exact hc x)
    refine ⟨α, hα0, hα.mono (Icc_subset_Icc le_rfl ?_)⟩
    rw [zero_add, mul_div_cancel_left₀ _ (by positivity : c + 1 ≠ 0)]
    exact le_min (by nlinarith) (by linarith)
  choose α hα0 hα using hloc
  have hagree (m n : ℕ) (hmn : m ≤ n) : EqOn (α m) (α n) (Icc 0 (m : ℝ)) :=
    eqOn_Icc_of_isIntegralCurveOn_neg_of_monotone hHm (hα m)
      ((hα n).mono (Icc_subset_Icc le_rfl (Nat.cast_le.2 hmn))) ((hα0 m).trans (hα0 n).symm)
  -- `Φ(t) = α_{⌈t⌉}(t)` agrees with every `α n` on `[0, n]`.
  set Φ : ℝ → ℝ := fun t => α ⌈t⌉₊ t
  have hΦeq (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 (n : ℝ)) : Φ t = α n t :=
    hagree _ n (Nat.ceil_le.2 ht.2) ⟨ht.1, Nat.le_ceil t⟩
  refine ⟨Φ, by simp [Φ, hα0 0], fun t ht => ?_⟩
  set n : ℕ := ⌈t⌉₊ + 1
  have htn : t < n := by have := Nat.le_ceil t; push_cast [n]; linarith
  have hmem : Icc 0 (n : ℝ) ∈ 𝓝[Ici 0] t :=
    mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds htn)) fun y hy => ⟨hy.1, hy.2.le⟩
  have hΦt := hΦeq n t ⟨ht, htn.le⟩
  refine (((hα n t ⟨ht, htn.le⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq ?_
    hΦt).congr_deriv (by rw [hΦt])
  filter_upwards [hmem] with y hy using hΦeq n y hy

-- New (no PC source: PC assumes the solution `ρ` given).  Local solutions by Peano
-- (`peano`, `exists_isIntegralCurveOn_Icc_of_norm_le` in `ODEs/PicardLindelof.lean`).
/-- **Solutions of `ρ̇ = -G(ρ)` exist on `[0, ∞)`** for `G` continuous and nondecreasing, from
every initial value. -/
@[blueprint "thm:exists-isIntegralCurveOn-neg-of-monotone"
  (title := "Global solutions for a nondecreasing scalar field")
  (statement := /-- Let $G : \mathbb{R} \to \mathbb{R}$ be continuous and nondecreasing, and
    $r_0 \in \mathbb{R}$.  There is $\rho$ with $\rho(0) = r_0$ and
    $\dot\rho(t) = -G(\rho(t))$ for $t \ge 0$. -/)
  (proof := /-- Replacing $G$ by $r \mapsto -G(-r)$ and $\rho$ by $-\rho$, we may assume
    $G(r_0) \ge 0$.  Let $\tilde G(r) = \max(G(\min(r, r_0)), 0)$, which is continuous,
    nondecreasing, and satisfies $0 \le \tilde G \le G(r_0)$.  For every $n$,
    $\dot\rho = -\tilde G(\rho)$ has a solution on $[0, n]$ from $r_0$
    (\cref{thm:exists-isIntegralCurveOn-Icc-of-norm-le}, with the bound $G(r_0)$ on a cylinder of
    radius $(G(r_0) + 1)(n + 1)$).  Two solutions $u, v$ agree:
    $(u - v)(\tilde G(u) - \tilde G(v)) \ge 0$, so $(u - v)^2$ is nonincreasing and vanishes at
    $0$.  Gluing the solutions on $[0, n]$ gives a solution $\rho$ on $[0, \infty)$.  As
    $\dot\rho = -\tilde G(\rho) \le 0$, $\rho \le r_0$.  If $G(z) \le 0$ for some $z \le r_0$,
    $G$ has a zero $a \in [z, r_0]$, the constant $a$ solves $\dot z = -\tilde G(z)$, and
    \cref{thm:nonlinear-comparison-of-antitoneOn} gives $a \le \rho$, so $G(\rho) \ge G(a) = 0$;
    otherwise $G > 0$ on $(-\infty, r_0]$.  Either way $G(\rho(t)) \ge 0$ and
    $\tilde G(\rho(t)) = G(\rho(t))$. -/)]
theorem exists_isIntegralCurveOn_neg_of_monotone {G : ℝ → ℝ}
    (hG : Continuous G)
    (hGm : Monotone G)
    (r₀ : ℝ) :
    ∃ ρ, ρ 0 = r₀ ∧ IsIntegralCurveOn ρ (fun _ r => -G r) (Ici 0) := by
  -- Reduce to `G(r₀) ≥ 0` through the reflection `r ↦ -r`.
  wlog hr₀ : 0 ≤ G r₀ generalizing G r₀
  · obtain ⟨ρ, hρ0, hρ⟩ := this (G := fun r => -G (-r)) (hG.comp continuous_neg).neg
      (fun a b hab => neg_le_neg (hGm (neg_le_neg hab))) (-r₀) (by simp; linarith)
    refine ⟨fun t => -ρ t, by simp [hρ0], fun t ht => ?_⟩
    have h := (hρ t ht).neg
    simp only [neg_neg] at h
    exact h
  -- `H(r) = max (G (min r r₀)) 0` is continuous, nondecreasing and `0 ≤ H ≤ G(r₀)`.
  set H : ℝ → ℝ := fun r => max (G (min r r₀)) 0
  have hHm : Monotone H := fun a b hab => max_le_max_right 0 (hGm (min_le_min_right r₀ hab))
  obtain ⟨ρ, hρ0, hρ⟩ := exists_isIntegralCurveOn_neg_of_monotone_of_abs_le (c := G r₀)
    ((hG.comp (continuous_id.min continuous_const)).max continuous_const) hHm
    (fun r => by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (hGm (min_le_right _ _)) hr₀) r₀
  -- `ρ̇ = -H(ρ) ≤ 0`, so `ρ ≤ r₀`.
  have hle : ∀ t ∈ Ici (0 : ℝ), ρ t ≤ r₀ := fun t ht => by
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hρ.continuousOn
      (fun s hs => (hρ s (interior_subset hs)).mono interior_subset)
      (fun s _ => neg_nonpos.2 (le_max_right _ _))
    exact hρ0 ▸ hanti self_mem_Ici ht ht
  -- `G(ρ) ≥ 0`: either `G > 0` below `r₀`, or `ρ` stays above a zero `a ≤ r₀` of `G`, a constant
  -- solution.
  have hpos : ∀ t ∈ Ici (0 : ℝ), 0 ≤ G (ρ t) := by
    by_cases hz : ∃ z ≤ r₀, G z ≤ 0
    · obtain ⟨z, hzr, hGz⟩ := hz
      obtain ⟨a, ha, hGa⟩ := intermediate_value_Icc hzr hG.continuousOn ⟨hGz, hr₀⟩
      have hHa : H a = 0 := by simp [H, min_eq_left ha.2, hGa]
      intro t ht
      have hat := nonlinear_comparison_of_antitoneOn (f := fun r => -H r) (x := fun _ => a)
        (J := univ) (fun _ _ _ _ hab => neg_le_neg (hHm hab)) continuousOn_const
        (mapsTo_univ _ _) hρ (mapsTo_univ _ _) (hρ0 ▸ ha.2)
        (fun s _ => by simp [diniDerivRight_const, hHa]) t ht
      rw [← hGa]
      exact hGm hat
    · simp only [not_exists, not_and, not_le] at hz
      exact fun t ht => (hz _ (hle t ht)).le
  -- Along `ρ`, `H(ρ) = G(ρ)`.
  refine ⟨ρ, hρ0, fun t ht => ?_⟩
  have hH : H (ρ t) = G (ρ t) := by simp [H, min_eq_left (hle t ht), max_eq_left (hpos t ht)]
  change HasDerivWithinAt ρ (-G (ρ t)) (Ici 0) t
  rw [← hH]
  exact hρ t ht

-- New (no PC source).
/-- **Solutions of `ρ̇ = -G(ρ)` stay nonnegative** when `G` is nondecreasing with `G(0) = 0` and
`ρ(0) ≥ 0`. -/
@[blueprint "lem:isIntegralCurveOn-nonneg-of-monotone"
  (title := "Nonnegative solutions for a nondecreasing scalar field")
  (latexEnv := "lemma")
  (statement := /-- Let $G : \mathbb{R} \to \mathbb{R}$ be nondecreasing with $G(0) = 0$, and let
    $\rho$ satisfy $\dot\rho(t) = -G(\rho(t))$ for $t \ge 0$, with $\rho(0) \ge 0$.  Then
    $\rho(t) \ge 0$ for $t \ge 0$. -/)
  (proof := /-- The constant $0$ solves $\dot z = -G(z)$, as $G(0) = 0$, and $0 \le \rho(0)$.
    Apply \cref{thm:nonlinear-comparison-of-antitoneOn} with $f = -G$, nonincreasing on
    $\mathbb{R}$, $x = 0$ and $r = \rho$. -/)]
theorem IsIntegralCurveOn.nonneg_of_monotone {G ρ : ℝ → ℝ}
    (hρ : IsIntegralCurveOn ρ (fun _ r => -G r) (Ici 0))
    (hGm : Monotone G)
    (hG0 : G 0 = 0)
    (hρ0 : 0 ≤ ρ 0) :
    ∀ t ∈ Ici (0 : ℝ), 0 ≤ ρ t :=
  -- The constant `0` solves `ż = -G(z)`; compare it with `ρ`.
  nonlinear_comparison_of_antitoneOn (f := fun r => -G r) (x := fun _ => 0) (J := univ)
    (fun _ _ _ _ hab => neg_le_neg (hGm hab)) continuousOn_const (mapsTo_univ _ _) hρ
    (mapsTo_univ _ _) hρ0 fun t _ => by simp [diniDerivRight_const, hG0]

-- New (no PC source).
/-- **Solutions of `ρ̇ = -G(ρ)` are nonincreasing** when `G` is nondecreasing with `G(0) = 0` and
`ρ(0) ≥ 0`. -/
@[blueprint "lem:isIntegralCurveOn-antitoneOn-of-monotone"
  (title := "Nonincreasing solutions for a nondecreasing scalar field")
  (latexEnv := "lemma")
  (statement := /-- Let $G : \mathbb{R} \to \mathbb{R}$ be nondecreasing with $G(0) = 0$, and let
    $\rho$ satisfy $\dot\rho(t) = -G(\rho(t))$ for $t \ge 0$, with $\rho(0) \ge 0$.  Then $\rho$ is
    nonincreasing on $[0, \infty)$. -/)
  (proof := /-- By \cref{lem:isIntegralCurveOn-nonneg-of-monotone}, $\rho(t) \ge 0$, so
    $\dot\rho(t) = -G(\rho(t)) \le -G(0) = 0$ for $t \ge 0$.  A function with nonpositive
    derivative on an interval is nonincreasing there. -/)]
theorem IsIntegralCurveOn.antitoneOn_of_monotone {G ρ : ℝ → ℝ}
    (hρ : IsIntegralCurveOn ρ (fun _ r => -G r) (Ici 0))
    (hGm : Monotone G)
    (hG0 : G 0 = 0)
    (hρ0 : 0 ≤ ρ 0) :
    AntitoneOn ρ (Ici 0) := by
  -- `ρ̇ = -G(ρ) ≤ -G(0) = 0`, as `ρ ≥ 0`.
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hρ.continuousOn
    (fun t ht => (hρ t (interior_subset ht)).mono interior_subset) fun t ht => ?_
  rw [neg_nonpos, ← hG0]
  exact hGm (hρ.nonneg_of_monotone hGm hG0 hρ0 t (interior_subset ht))

-- New (no PC source).
/-- **Solutions of `ρ̇ = -G(ρ)` converge to a zero of `G`** when `G` is nondecreasing with
`G(0) = 0` and `ρ(0) ≥ 0`. -/
@[blueprint "lem:isIntegralCurveOn-exists-tendsto-of-monotone"
  (title := "Solutions for a nondecreasing scalar field converge to a zero")
  (latexEnv := "lemma")
  (statement := /-- Let $G : \mathbb{R} \to \mathbb{R}$ be nondecreasing with $G(0) = 0$, and
    let $\rho$ satisfy $\dot\rho(t) = -G(\rho(t))$ for $t \ge 0$, with $\rho(0) \ge 0$.  Then
    $\rho(t) \to L$ as $t \to \infty$ for some $L$ with $G(L) = 0$. -/)
  (proof := /-- By \cref{lem:isIntegralCurveOn-nonneg-of-monotone} and
    \cref{lem:isIntegralCurveOn-antitoneOn-of-monotone}, $\rho$ is nonincreasing and bounded
    below by $0$, so $\rho(t) \to L \ge 0$.  Then $G(L) \ge G(0) = 0$, and if $G(L) > 0$, then
    $\dot\rho(t) = -G(\rho(t)) \le -G(L)$ for all $t \ge 0$, as $\rho(t) \ge L$, so
    $\rho(t) \le \rho(0) - G(L) t \to -\infty$, a contradiction.  Hence $G(L) = 0$. -/)]
theorem IsIntegralCurveOn.exists_tendsto_of_monotone {G ρ : ℝ → ℝ}
    (hρ : IsIntegralCurveOn ρ (fun _ r => -G r) (Ici 0))
    (hGm : Monotone G)
    (hG0 : G 0 = 0)
    (hρ0 : 0 ≤ ρ 0) :
    ∃ L, G L = 0 ∧ Tendsto ρ atTop (𝓝 L) := by
  have hnn := hρ.nonneg_of_monotone hGm hG0 hρ0
  have hanti := hρ.antitoneOn_of_monotone hGm hG0 hρ0
  -- `ρ` is nonincreasing and bounded below by `0`: it converges to its infimum `L`, via the
  -- nonincreasing function `ρ̃(t) = ρ(max t 0)`, equal to `ρ` for `t ≥ 0`.
  set ρ' : ℝ → ℝ := fun t => ρ (max t 0)
  have hanti' : Antitone ρ' := fun s t hst =>
    hanti (le_max_right s 0) (le_max_right t 0) (max_le_max_right 0 hst)
  have hbdd : BddBelow (range ρ') := ⟨0, by rintro _ ⟨t, rfl⟩; exact hnn _ (le_max_right t 0)⟩
  set L := ⨅ t, ρ' t
  have hlim : Tendsto ρ atTop (𝓝 L) := (tendsto_atTop_ciInf hanti' hbdd).congr'
    (eventually_ge_atTop 0 |>.mono fun t ht => by simp [ρ', max_eq_left ht])
  have hLle : ∀ t ∈ Ici (0 : ℝ), L ≤ ρ t := fun t ht => by
    simpa [ρ', max_eq_left (show 0 ≤ t from ht)] using ciInf_le hbdd t
  have hL0 : 0 ≤ L := ge_of_tendsto hlim (eventually_ge_atTop 0 |>.mono fun t ht => hnn t ht)
  refine ⟨L, le_antisymm (not_lt.1 fun hGL => ?_) (hG0 ▸ hGm hL0), hlim⟩
  · -- If `G(L) > 0`, then `ρ̇ ≤ -G(L)` and `ρ(t) ≤ ρ(0) - G(L) t` eventually drops below `L`.
    have hmono : AntitoneOn (fun t => ρ t + G L * t) (Ici 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (hρ.continuousOn.add (by fun_prop))
        (fun t ht => ((hρ t (interior_subset ht)).mono interior_subset).add
          ((hasDerivWithinAt_id t _).const_mul (G L))) fun t ht => ?_
      have := hGm (hLle t (interior_subset ht))
      simp only [mul_one]
      linarith
    have ht : 0 ≤ (ρ 0 + 1) / G L := div_nonneg (by linarith) hGL.le
    have h1 := hmono self_mem_Ici ht ht
    have h2 := hLle _ ht
    simp only [mul_zero, add_zero] at h1
    rw [mul_div_cancel₀ _ hGL.ne'] at h1
    linarith

-- New (no PC source).
/-- **Solutions of `ρ̇ = -G(ρ)` converge to `0`** when `G` is nondecreasing with `G(0) = 0` and
`G > 0` on `(0, ∞)`, and `ρ(0) ≥ 0`. -/
@[blueprint "lem:isIntegralCurveOn-tendsto-zero-of-monotone"
  (title := "Solutions for a positive nondecreasing scalar field converge to zero")
  (latexEnv := "lemma")
  (statement := /-- Let $G : \mathbb{R} \to \mathbb{R}$ be nondecreasing with $G(0) = 0$ and
    $G(r) > 0$ for $r > 0$, and let $\rho$ satisfy $\dot\rho(t) = -G(\rho(t))$
    for $t \ge 0$, with $\rho(0) \ge 0$.  Then $\rho(t) \to 0$ as $t \to \infty$. -/)
  (proof := /-- By \cref{lem:isIntegralCurveOn-exists-tendsto-of-monotone}, $\rho(t) \to L$ with
    $G(L) = 0$, and $L \ge 0$ by \cref{lem:isIntegralCurveOn-nonneg-of-monotone}.  As $G > 0$ on
    $(0, \infty)$, $L = 0$. -/)]
theorem IsIntegralCurveOn.tendsto_zero_of_monotone {G ρ : ℝ → ℝ}
    (hρ : IsIntegralCurveOn ρ (fun _ r => -G r) (Ici 0))
    (hGm : Monotone G)
    (hG0 : G 0 = 0)
    (hGpos : ∀ r > 0, 0 < G r)
    (hρ0 : 0 ≤ ρ 0) :
    Tendsto ρ atTop (𝓝 0) := by
  obtain ⟨L, hGL, hlim⟩ := hρ.exists_tendsto_of_monotone hGm hG0 hρ0
  -- `L ≥ 0` as a limit of nonnegative values, and `G > 0` on `(0, ∞)`.
  have hL : 0 ≤ L := ge_of_tendsto hlim
    (eventually_ge_atTop 0 |>.mono fun t ht => hρ.nonneg_of_monotone hGm hG0 hρ0 t ht)
  obtain rfl : L = 0 := le_antisymm (not_lt.1 fun hpos => (hGpos L hpos).ne' hGL) hL
  exact hlim

/-! ## Consequences of the Promotion Lemma -/

/-- **Promotion Lemma, exponential estimate**: if `m ≥ 0` is locally Lipschitz on `[t₀, T)`,
`b ≥ 0` is continuous there, and `m D⁺ m ≤ a m² + b m` at almost every `t ∈ [t₀, T)` for a
constant `a`, then `m(t) ≤ e^{a(t - t₀)} m(t₀) + ∫_{t₀}^t e^{a(t - τ)} b(τ) dτ` on `[t₀, T)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E3.31 (iii). -/
@[blueprint "ctds:lemma:promotion:iii"
  (title := "Promotion Lemma: exponential estimate")
  (latexEnv := "lemma")
  (statement := /-- Let $t_0 < T$, $a \in \mathbb{R}$, let $m \ge 0$ be locally Lipschitz on
    $[t_0, T)$ and $b \ge 0$ continuous on $[t_0, T)$.  If
    \[ m(t)\, D^{+} m(t) \le a\, m(t)^2 + b(t)\, m(t) \]
    at almost every $t \in [t_0, T)$ (\cref{ctds:def:Dini-derivatives}), then
    \[ m(t) \le e^{a(t - t_0)}\, m(t_0) + \int_{t_0}^t e^{a(t - \tau)}\, b(\tau)\,\mathrm{d}\tau,
      \qquad t \in [t_0, T). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E3.31~(iii). -/)
  (proof := /-- \cref{ctds:lemma:promotion:ii} with the constant $a$ gives
    $D^{+} m \le a\, m + b$ on $[t_0, T)$, and $m$ is continuous; the Gr\"onwall--Bellman
    Comparison Lemma (\cref{ctds:ex:comparison-lemma:i}) with $A(s, t) = a(t - s)$ gives the
    estimate. -/)]
theorem LocallyLipschitzOn.le_exp_mul_add_integral_of_ae_mul_diniDerivRight_le {m b : ℝ → ℝ}
    {a t₀ T : ℝ}
    (hm : LocallyLipschitzOn (Ico t₀ T) m)
    (hm₀ : ∀ t ∈ Ico t₀ T, 0 ≤ m t)
    (hb : ContinuousOn b (Ico t₀ T))
    (hb₀ : ∀ t ∈ Ico t₀ T, 0 ≤ b t)
    (hle : ∀ᵐ t, t ∈ Ico t₀ T → (m t : EReal) * D⁺ m t ≤ (a * m t ^ 2 + b t * m t : ℝ)) :
    ∀ t ∈ Ico t₀ T,
      m t ≤ Real.exp (a * (t - t₀)) * m t₀ + ∫ τ in t₀..t, Real.exp (a * (t - τ)) * b τ := by
  intro t ht
  -- `D⁺ m ≤ a m + b` everywhere on `[t₀, T)`, then the comparison lemma with `A(s, t) = a(t - s)`.
  simpa [mul_comm] using gronwall_bellman_comparison continuousOn_const hb hm.continuousOn
    (hm.diniDerivRight_le_of_ae_mul_diniDerivRight_le (a := fun _ => a) hm₀ continuousOn_const hb
      hb₀ hle) t ht

/-- **Promotion Lemma, exponential estimate on a half-line**: if `m ≥ 0` is locally Lipschitz on
`[t₀, ∞)`, `b ≥ 0` is continuous there, and `m D⁺ m ≤ a m² + b m` at almost every `t ≥ t₀` for a
constant `a`, then `m(t) ≤ e^{a(t - t₀)} m(t₀) + ∫_{t₀}^t e^{a(t - τ)} b(τ) dτ` for `t ≥ t₀`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E3.31 (iii). -/
@[blueprint "ctds:lemma:promotion:iii:half-line"
  (title := "Promotion Lemma: exponential estimate on a half-line")
  (latexEnv := "lemma")
  (statement := /-- Let $a \in \mathbb{R}$, let $m \ge 0$ be locally Lipschitz on
    $[t_0, \infty)$ and $b \ge 0$ continuous on $[t_0, \infty)$.  If
    \[ m(t)\, D^{+} m(t) \le a\, m(t)^2 + b(t)\, m(t) \]
    at almost every $t \ge t_0$ (\cref{ctds:def:Dini-derivatives}), then
    \[ m(t) \le e^{a(t - t_0)}\, m(t_0) + \int_{t_0}^t e^{a(t - \tau)}\, b(\tau)\,\mathrm{d}\tau,
      \qquad t \ge t_0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E3.31~(iii). -/)
  (proof := /-- Given $t \ge t_0$, apply \cref{ctds:lemma:promotion:iii} on $[t_0, t + 1)$. -/)]
theorem LocallyLipschitzOn.le_exp_mul_add_integral_of_ae_mul_diniDerivRight_le_Ici
    {m b : ℝ → ℝ} {a t₀ : ℝ}
    (hm : LocallyLipschitzOn (Ici t₀) m)
    (hm₀ : ∀ t ∈ Ici t₀, 0 ≤ m t)
    (hb : ContinuousOn b (Ici t₀))
    (hb₀ : ∀ t ∈ Ici t₀, 0 ≤ b t)
    (hle : ∀ᵐ t, t ∈ Ici t₀ → (m t : EReal) * D⁺ m t ≤ (a * m t ^ 2 + b t * m t : ℝ)) :
    ∀ t ∈ Ici t₀,
      m t ≤ Real.exp (a * (t - t₀)) * m t₀ + ∫ τ in t₀..t, Real.exp (a * (t - τ)) * b τ :=
  fun t ht => (hm.mono Ico_subset_Ici_self).le_exp_mul_add_integral_of_ae_mul_diniDerivRight_le
    (T := t + 1) (fun u hu => hm₀ u hu.1) (hb.mono Ico_subset_Ici_self) (fun u hu => hb₀ u hu.1)
    (hle.mono fun _ hu hmem => hu hmem.1) t ⟨ht, lt_add_one t⟩

/-- **Promotion Lemma, asymptotic estimate**: under the hypotheses of the exponential estimate
on `[t₀, ∞)` with `a < 0` and `b` bounded above as `t → ∞`,
`limsup m ≤ limsup b / (-a)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E3.31 (iv),
equation (3.101). -/
@[blueprint "ctds:lemma:promotion:iv:limsup"
  (title := "Promotion Lemma: asymptotic estimate")
  (latexEnv := "lemma")
  (statement := /-- Let $a < 0$, let $m \ge 0$ be locally Lipschitz on $[t_0, \infty)$ and
    $b \ge 0$ continuous on $[t_0, \infty)$ and bounded above as $t \to +\infty$.  If
    \[ m(t)\, D^{+} m(t) \le a\, m(t)^2 + b(t)\, m(t) \]
    at almost every $t \ge t_0$ (\cref{ctds:def:Dini-derivatives}), then
    \[ \limsup_{t \to +\infty} m(t) \le \frac{1}{-a} \limsup_{t \to +\infty} b(t). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E3.31~(iv), equation~(3.101). -/)
  (proof := /-- Let $\beta = \limsup_{t} b(t)$ and $\varepsilon > 0$; pick $t_1 \ge t_0$ with
    $b \le \beta + \varepsilon$ on $[t_1, \infty)$, so that $\beta + \varepsilon \ge b(t_1) \ge 0$.
    The exponential estimate (\cref{ctds:lemma:promotion:iii:half-line}) started at $t_1$ gives,
    for $t \ge t_1$,
    \[ m(t) \le e^{a(t - t_1)} m(t_1) + (\beta + \varepsilon) \int_{t_1}^t e^{a(t - \tau)}
      \,\mathrm{d}\tau \le e^{a(t - t_1)} m(t_1) + \frac{\beta + \varepsilon}{-a}. \]
    The first term tends to $0$ as $t \to +\infty$, so
    $\limsup_{t} m(t) \le (\beta + \varepsilon)/(-a)$; let $\varepsilon \to 0^{+}$. -/)]
theorem LocallyLipschitzOn.limsup_le_limsup_div_of_ae_mul_diniDerivRight_le {m b : ℝ → ℝ}
    {a t₀ : ℝ}
    (ha : a < 0)
    (hm : LocallyLipschitzOn (Ici t₀) m)
    (hm₀ : ∀ t ∈ Ici t₀, 0 ≤ m t)
    (hb : ContinuousOn b (Ici t₀))
    (hb₀ : ∀ t ∈ Ici t₀, 0 ≤ b t)
    (hb_bdd : IsBoundedUnder (· ≤ ·) atTop b)
    (hle : ∀ᵐ t, t ∈ Ici t₀ → (m t : EReal) * D⁺ m t ≤ (a * m t ^ 2 + b t * m t : ℝ)) :
    limsup m atTop ≤ limsup b atTop / (-a) := by
  have hm_cobdd : IsCoboundedUnder (· ≤ ·) atTop m :=
    isCoboundedUnder_le_of_eventually_le atTop ((eventually_ge_atTop t₀).mono hm₀)
  -- For each `ε > 0`, `limsup m ≤ (limsup b + ε) / (-a)`.
  have h_eps : ∀ ε > 0, limsup m atTop ≤ (limsup b atTop + ε) / (-a) := by
    intro ε hε
    -- `b ≤ limsup b + ε` on `[t₁, ∞)`.
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (eventually_lt_of_limsup_lt (lt_add_of_pos_right (limsup b atTop) hε) hb_bdd)
    set t₁ := max N t₀
    have hIci : Ici t₁ ⊆ Ici t₀ := Ici_subset_Ici.2 (le_max_right _ _)
    have hβ : 0 ≤ limsup b atTop + ε :=
      (hb₀ t₁ (le_max_right _ _)).trans (hN t₁ (le_max_left _ _)).le
    -- The exponential estimate started at `t₁`.
    have h_est : ∀ t ≥ t₁, m t ≤ Real.exp (a * (t - t₁)) * m t₁ + (limsup b atTop + ε) / (-a) :=
      fun t ht => ((hm.mono hIci).le_exp_mul_add_integral_of_ae_mul_diniDerivRight_le_Ici
        (fun u hu => hm₀ u (hIci hu)) (hb.mono hIci) (fun u hu => hb₀ u (hIci hu))
        (hle.mono fun _ hu hmem => hu (hIci hmem)) t ht).trans (add_le_add_right
          (integral_exp_mul_le_div ha ht (hb.mono (Icc_subset_Ici_self.trans hIci))
            (fun τ hτ => (hN τ ((le_max_left _ _).trans hτ.1)).le) hβ) _)
    -- Its transient `e^{a(t - t₁)} m(t₁)` tends to `0`.
    have h_lin : Tendsto (fun t => a * (t - t₁)) atTop atBot := by
      simpa [sub_eq_add_neg] using
        (tendsto_atTop_add_const_right atTop (-t₁) tendsto_id).const_mul_atTop_of_neg ha
    have h_tend : Tendsto (fun t => Real.exp (a * (t - t₁)) * m t₁) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp h_lin).mul_const (m t₁)
    refine le_of_forall_pos_le_add fun δ hδ => limsup_le_of_le hm_cobdd ?_
    filter_upwards [eventually_ge_atTop t₁, h_tend.eventually (Iic_mem_nhds hδ)]
      with t ht (hδt : _ ≤ δ)
    linarith [h_est t ht]
  refine le_of_forall_pos_le_add fun η hη => (h_eps (η * (-a)) (by nlinarith)).trans_eq ?_
  rw [add_div, mul_div_assoc, div_self (neg_ne_zero.2 ha.ne), mul_one]

/-- **Promotion Lemma, uniform estimate**: under the hypotheses of the exponential estimate
on `[t₀, T)` with `a < 0` and `m(t₀) = 0`, every bound `B` of `b` on `[t₀, T)` gives
`m ≤ B / (-a)` there.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E3.31 (iv),
equation (3.102). -/
@[blueprint "ctds:lemma:promotion:iv:sup"
  (title := "Promotion Lemma: uniform estimate")
  (latexEnv := "lemma")
  (statement := /-- Let $t_0 < T$, $a < 0$, let $m \ge 0$ be locally Lipschitz on $[t_0, T)$ with
    $m(t_0) = 0$, and let $b \ge 0$ be continuous on $[t_0, T)$ with $b \le B$ there.  If
    \[ m(t)\, D^{+} m(t) \le a\, m(t)^2 + b(t)\, m(t) \]
    at almost every $t \in [t_0, T)$ (\cref{ctds:def:Dini-derivatives}), then
    \[ m(t) \le \frac{B}{-a}, \qquad t \in [t_0, T); \]
    that is, $\sup_{t_0 \le t < T} m(t) \le \frac{1}{-a} \sup_{t_0 \le t < T} b(t)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E3.31~(iv), equation~(3.102). -/)
  (proof := /-- By the exponential estimate (\cref{ctds:lemma:promotion:iii}) with
    $m(t_0) = 0$,
    \[ m(t) \le \int_{t_0}^t e^{a(t - \tau)} b(\tau)\,\mathrm{d}\tau
      \le B \int_{t_0}^t e^{a(t - \tau)}\,\mathrm{d}\tau = B\,\frac{1 - e^{a(t - t_0)}}{-a}
      \le \frac{B}{-a}, \]
    the last step because $B \ge b(t_0) \ge 0$. -/)]
theorem LocallyLipschitzOn.le_div_of_ae_mul_diniDerivRight_le {m b : ℝ → ℝ} {a t₀ T B : ℝ}
    (ha : a < 0)
    (hm : LocallyLipschitzOn (Ico t₀ T) m)
    (hm₀ : ∀ t ∈ Ico t₀ T, 0 ≤ m t)
    (hmt₀ : m t₀ = 0)
    (hb : ContinuousOn b (Ico t₀ T))
    (hb₀ : ∀ t ∈ Ico t₀ T, 0 ≤ b t)
    (hbB : ∀ t ∈ Ico t₀ T, b t ≤ B)
    (hle : ∀ᵐ t, t ∈ Ico t₀ T → (m t : EReal) * D⁺ m t ≤ (a * m t ^ 2 + b t * m t : ℝ)) :
    ∀ t ∈ Ico t₀ T, m t ≤ B / (-a) := by
  intro t ht
  have hsub : Icc t₀ t ⊆ Ico t₀ T := Icc_subset_Ico_right ht.2
  have ht₀ : t₀ ∈ Ico t₀ T := ⟨le_rfl, ht.1.trans_lt ht.2⟩
  have h := hm.le_exp_mul_add_integral_of_ae_mul_diniDerivRight_le hm₀ hb hb₀ hle t ht
  rw [hmt₀, mul_zero, zero_add] at h
  exact h.trans (integral_exp_mul_le_div ha ht.1 (hb.mono hsub) (fun τ hτ => hbB τ (hsub hτ))
    ((hb₀ t₀ ht₀).trans (hbB t₀ ht₀)))

/-- **Promotion Lemma, uniform estimate on a half-line**: under the hypotheses of the
exponential estimate on `[t₀, ∞)` with `a < 0` and `m(t₀) = 0`, every bound `B` of `b` on
`[t₀, ∞)` gives `m ≤ B / (-a)` there.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E3.31 (iv),
equation (3.102). -/
@[blueprint "ctds:lemma:promotion:iv:sup:half-line"
  (title := "Promotion Lemma: uniform estimate on a half-line")
  (latexEnv := "lemma")
  (statement := /-- Let $a < 0$, let $m \ge 0$ be locally Lipschitz on $[t_0, \infty)$ with
    $m(t_0) = 0$, and let $b \ge 0$ be continuous on $[t_0, \infty)$ with $b \le B$ there.  If
    \[ m(t)\, D^{+} m(t) \le a\, m(t)^2 + b(t)\, m(t) \]
    at almost every $t \ge t_0$ (\cref{ctds:def:Dini-derivatives}), then
    $m(t) \le B/(-a)$ for every $t \ge t_0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E3.31~(iv), equation~(3.102). -/)
  (proof := /-- Given $t \ge t_0$, apply \cref{ctds:lemma:promotion:iv:sup} on
    $[t_0, t + 1)$. -/)]
theorem LocallyLipschitzOn.le_div_of_ae_mul_diniDerivRight_le_Ici {m b : ℝ → ℝ} {a t₀ B : ℝ}
    (ha : a < 0)
    (hm : LocallyLipschitzOn (Ici t₀) m)
    (hm₀ : ∀ t ∈ Ici t₀, 0 ≤ m t)
    (hmt₀ : m t₀ = 0)
    (hb : ContinuousOn b (Ici t₀))
    (hb₀ : ∀ t ∈ Ici t₀, 0 ≤ b t)
    (hbB : ∀ t ∈ Ici t₀, b t ≤ B)
    (hle : ∀ᵐ t, t ∈ Ici t₀ → (m t : EReal) * D⁺ m t ≤ (a * m t ^ 2 + b t * m t : ℝ)) :
    ∀ t ∈ Ici t₀, m t ≤ B / (-a) := fun t ht =>
  (hm.mono Ico_subset_Ici_self).le_div_of_ae_mul_diniDerivRight_le (T := t + 1) ha
    (fun u hu => hm₀ u hu.1) hmt₀ (hb.mono Ico_subset_Ici_self) (fun u hu => hb₀ u hu.1)
    (fun u hu => hbB u hu.1) (hle.mono fun _ hu hmem => hu hmem.1) t ⟨ht, lt_add_one t⟩

/-! ## The comparison lemma for absolutely continuous functions -/

/-- **Comparison lemma, absolutely continuous form.**  Let `v` and `u` be absolutely continuous on
`[a, b]` with `v̇ ≤ f(t, v)` and `f(t, u) ≤ u̇` almost everywhere, and `v(a) ≤ u(a)`.  If `f` is
one-sided Lipschitz along the two curves, `f(t, v(t)) - f(t, u(t)) ≤ L (v(t) - u(t))` for almost
every `t` with `u(t) < v(t)`, then `v ≤ u` on `[a, b]`.

The one-sided bound holds when `f t` is `L`-Lipschitz; `L` is any real, and `f` needs no
regularity in time.  In particular `u` may be a solution, `u̇ = f(t, u)`.

This is the form that applies along Carathéodory trajectories.  The textbook form,
`comparison_lemma`, asks `v` only continuous with the Dini inequality `D⁺v ≤ f(t, v)` at every
point, and `f` continuous and Lipschitz; neither form implies the other.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), the comparison lemma, there for a continuous
`v` and the upper right Dini derivative. -/
@[blueprint "thm:absolutelyContinuousOnInterval-comparison-lemma"
  (title := "Comparison lemma for absolutely continuous functions")
  (statement := /-- Let $v, u$ be real and absolutely continuous on $[a, b]$ with
    $v(a) \le u(a)$, and let $f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ and
    $L \in \mathbb{R}$ be such that, for almost every $t \in (a, b)$,
    \[
      v'(t) \le f(t, v(t)), \qquad f(t, u(t)) \le u'(t), \qquad
      f(t, v(t)) - f(t, u(t)) \le L\,\bigl(v(t) - u(t)\bigr) \ \text{ if } u(t) < v(t).
    \]
    Then $v(t) \le u(t)$ for all $t \in [a, b]$.

    The last condition holds when $f(t, \cdot)$ is $L$-Lipschitz.  The textbook comparison lemma
    (\cref{thm:comparison-lemma}) asks $v$ only continuous, with the Dini inequality at every
    point; neither implies the other.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), the comparison lemma. -/)
  (proof := /-- The function $w(t) = e^{-L(t - a)}(v(t) - u(t))$ is absolutely continuous with
    $w(a) \le 0$, and for almost every $t$ with $w(t) > 0$, that is, $u(t) < v(t)$,
    \[
      w'(t) = e^{-L(t-a)}\bigl(v'(t) - u'(t) - L(v(t) - u(t))\bigr)
      \le e^{-L(t-a)}\bigl(f(t, v(t)) - f(t, u(t)) - L(v(t) - u(t))\bigr) \le 0.
    \]
    By \cref{lem:absolutelyContinuousOnInterval-le-max-of-deriv-nonpos}, $w \le 0$ on $[a, b]$,
    that is, $v \le u$. -/)]
theorem AbsolutelyContinuousOnInterval.comparison_lemma {f : ℝ → ℝ → ℝ} {u v : ℝ → ℝ}
    {a b L : ℝ} (hv : AbsolutelyContinuousOnInterval v a b)
    (hu : AbsolutelyContinuousOnInterval u a b)
    (hf : ∀ᵐ t, t ∈ Ioo a b → u t < v t → f t (v t) - f t (u t) ≤ L * (v t - u t))
    (hv' : ∀ᵐ t, t ∈ Ioo a b → deriv v t ≤ f t (v t))
    (hu' : ∀ᵐ t, t ∈ Ioo a b → f t (u t) ≤ deriv u t)
    (h₀ : v a ≤ u a) :
    ∀ t ∈ Icc a b, v t ≤ u t := by
  -- `w(t) = e^{-L(t - a)} (v(t) - u(t))` starts nonpositive and cannot rise above `0`.
  have hw : AbsolutelyContinuousOnInterval
      (fun t => Real.exp (-L * (t - a)) * (v t - u t)) a b :=
    (ContDiff.contDiffOn (by fun_prop)).absolutelyContinuousOnInterval.fun_mul (hv.sub hu)
  intro t ht
  have key := hw.le_max_of_deriv_nonpos (η := 0) ?_ t ht
  · rw [sub_self, mul_zero, Real.exp_zero, one_mul, max_eq_right (sub_nonpos.2 h₀)] at key
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right key (Real.exp_pos _))
  filter_upwards [hf, hv', hu', hv.ae_differentiableAt, hu.ae_differentiableAt]
    with s hfs hvs hus hdv hdu hmem hpos
  have hmem' : s ∈ uIcc a b := Icc_subset_uIcc (Ioo_subset_Icc_self hmem)
  have hd := ((((hasDerivAt_id s).sub_const a).const_mul (-L)).exp).mul
    ((hdv hmem').hasDerivAt.sub (hdu hmem').hasDerivAt)
  rw [show deriv (fun t => Real.exp (-L * (t - a)) * (v t - u t)) s = _ from hd.deriv]
  have hvu : 0 < v s - u s := pos_of_mul_pos_right hpos (Real.exp_pos _).le
  have h_rate : deriv v s - deriv u s - L * (v s - u s) ≤ 0 := by
    linarith [hfs hmem (sub_pos.1 hvu), hvs hmem, hus hmem]
  simp only [id, mul_one, Pi.sub_apply]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-L * (s - a))).le h_rate]

/-! ## The comparison lemma for cooperative linear systems -/

section Cooperative

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Comparison lemma for cooperative linear systems, time-invariant case**: let `M` be Metzler,
`u` continuous on `[t₀, T)` and `x` locally Lipschitz on `[t₀, T)` with `ẋ ≤ M x + u`
componentwise at almost every `t ∈ [t₀, T)`.  Then, componentwise,
`x(t) ≤ e^{M(t - t₀)} x(t₀) + ∫_{t₀}^t e^{M(t - s)} u(s) ds` on `[t₀, T)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E3.32 (iii). -/
@[blueprint "ctds:ex:comparison-lemma-linear:iii"
  (title := "Comparison lemma for cooperative linear systems: time-invariant case")
  (statement := /-- Let $M \in \mathbb{R}^{n \times n}$ be Metzler (\cref{def:isMetzler}), let
    $t_0 < T$, let $u : [t_0, T) \to \mathbb{R}^n$ be continuous and
    $x : [t_0, T) \to \mathbb{R}^n$ locally Lipschitz, with
    \[ \dot x(t) \le M x(t) + u(t) \]
    componentwise at almost every $t \in [t_0, T)$.  Then, componentwise,
    \[ x(t) \le e^{M(t - t_0)}\, x(t_0) + \int_{t_0}^t e^{M(t - s)}\, u(s)\,\mathrm{d}s,
      \qquad t \in [t_0, T). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E3.32~(iii). -/)
  (proof := /-- At $t = t_0$ both sides equal $x(t_0)$.  Fix $t \in (t_0, T)$; on $[t_0, t]$ the
    function $x$ is Lipschitz, hence absolutely continuous and differentiable almost everywhere.
    So is $w(s) = e^{M(t - s)} x(s)$, and at almost every $s \in [t_0, t]$
    \[ \dot w(s) = e^{M(t - s)} \bigl(\dot x(s) - M x(s)\bigr) \le e^{M(t - s)}\, u(s), \]
    because $e^{M(t - s)}$ is nonnegative for $s \le t$
    (\cref{lem:isMetzler-isNonnegative-exp-smul}) and multiplication by a nonnegative matrix
    preserves the componentwise order.  Integrating over $[t_0, t]$ (fundamental theorem of
    calculus for absolutely continuous functions),
    \[ x(t) - e^{M(t - t_0)} x(t_0) = w(t) - w(t_0) = \int_{t_0}^t \dot w(s)\,\mathrm{d}s
      \le \int_{t_0}^t e^{M(t - s)}\, u(s)\,\mathrm{d}s. \] -/)]
theorem cooperative_comparison {M : Matrix n n ℝ}
    {x u : ℝ → n → ℝ} {t₀ T : ℝ}
    (hM : M.IsMetzler)
    (hx : LocallyLipschitzOn (Ico t₀ T) x)
    (hu : ContinuousOn u (Ico t₀ T))
    (hle : ∀ᵐ t, t ∈ Ico t₀ T → deriv x t ≤ M *ᵥ x t + u t) :
    ∀ t ∈ Ico t₀ T, x t ≤ NormedSpace.exp ((t - t₀) • M) *ᵥ x t₀ +
      ∫ s in t₀..t, NormedSpace.exp ((t - s) • M) *ᵥ u s := by
  intro t ht
  have hsub : uIcc t₀ t ⊆ Ico t₀ T := uIcc_of_le ht.1 ▸ Icc_subset_Ico_right ht.2
  -- `E(s) = e^{M(t - s)}`, whose entries have derivative `-(E(s) M)ᵢₖ`.
  set E : ℝ → Matrix n n ℝ := fun s => NormedSpace.exp ((t - s) • M) with hE
  have hE' : ∀ s i k, HasDerivAt (fun s => E s i k) (-(E s * M) i k) s := fun s i k => by
    have h : HasDerivAt E ((-1 : ℝ) • (E s * M)) s := by
      -- any norm on matrices will do: the derivative does not depend on it
      open scoped Matrix.Norms.Operator in
      exact HasDerivAt.scomp s
        (hasDerivAt_exp_smul_const (𝕂 := ℝ) M (t - s)) ((hasDerivAt_id' s).const_sub t)
    simpa using hasDerivAt_pi.1 (hasDerivAt_pi.1 h i) k
  have hEc : Continuous E := continuous_pi fun i => continuous_pi fun k =>
    continuous_iff_continuousAt.2 fun s => (hE' s i k).continuousAt
  -- On `[t₀, t]` the entries of `E` and the components of `x` are absolutely continuous.
  have hEac : ∀ i k, AbsolutelyContinuousOnInterval (fun s => E s i k) t₀ t := fun i k => by
    obtain ⟨K, hK⟩ := ((locallyLipschitzOn_of_hasDerivWithinAt convex_univ
      (fun s _ => (hE' s i k).hasDerivWithinAt)
      ((hEc.matrix_mul continuous_const).matrix_elem i k).neg.continuousOn).mono
        (subset_univ (uIcc t₀ t))).exists_lipschitzOnWith_of_compact isCompact_uIcc
    exact hK.absolutelyContinuousOnInterval
  obtain ⟨K, hK⟩ := (hx.mono hsub).exists_lipschitzOnWith_of_compact isCompact_uIcc
  have hxac : ∀ k, AbsolutelyContinuousOnInterval (fun s => x s k) t₀ t := fun k =>
    ((LipschitzWith.eval k).comp_lipschitzOnWith hK).absolutelyContinuousOnInterval
  have hEu : ContinuousOn (fun s => E s *ᵥ u s) (uIcc t₀ t) := continuousOn_pi.2 fun i => by
    simpa [mulVec, dotProduct] using continuousOn_finsetSum Finset.univ fun j _ =>
      (hEc.matrix_elem i j).continuousOn.mul ((continuous_apply j).comp_continuousOn (hu.mono hsub))
  intro i
  -- `v(s) = (E(s) x(s))ᵢ` is absolutely continuous on `[t₀, t]` ...
  have hv : AbsolutelyContinuousOnInterval (fun s => (E s *ᵥ x s) i) t₀ t := by
    have := Finset.sum_induction (s := Finset.univ) (fun j s => E s i j * x s j)
      (fun f => AbsolutelyContinuousOnInterval f t₀ t)
      (fun _ _ => AbsolutelyContinuousOnInterval.add)
      (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
      fun j _ => (hEac i j).mul (hxac j)
    simpa [Finset.sum_fn, mulVec, dotProduct] using this
  -- ... and at almost every `s ∈ (t₀, t)`, as `E(s) ≥ 0` for `s ≤ t`,
  -- `v̇(s) = (E(s) (ẋ(s) - M x(s)))ᵢ ≤ (E(s) u(s))ᵢ`.
  have hv' : ∀ᵐ s, s ∈ Ioo t₀ t → deriv (fun s => (E s *ᵥ x s) i) s ≤ (E s *ᵥ u s) i := by
    filter_upwards [hle, ae_all_iff.2 fun k => (hxac k).ae_differentiableAt] with s hles hxs hs
    have hx' : HasDerivAt x (deriv x s) s := (differentiableAt_pi.2 fun k =>
      hxs k (Icc_subset_uIcc (Ioo_subset_Icc_self hs))).hasDerivAt
    have hd : HasDerivAt (fun s => (E s *ᵥ x s) i) ((E s *ᵥ (deriv x s - M *ᵥ x s)) i) s := by
      convert HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        (hE' s i j).mul (hasDerivAt_pi.1 hx' j) using 1
      · ext r
        simp [mulVec, dotProduct]
      · rw [mulVec_sub, mulVec_mulVec, Pi.sub_apply]
        simp only [mulVec, dotProduct, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
        ring
    rw [hd.deriv]
    exact (hM.isNonnegative_exp_smul (sub_nonneg.2 hs.2.le)).mulVec_mono
      (sub_le_iff_le_add'.2 (hles ⟨hs.1.le, hs.2.trans ht.2⟩)) i
  -- Integrate over `[t₀, t]`: `v(t) = xᵢ(t)` as `E(t) = 1`, and the `i`-th component of the
  -- integral is the integral of the `i`-th components.
  have key := hv.sub_le_integral_of_deriv_le (g := fun s => (E s *ᵥ u s) i) ht.1
    ((continuous_apply i).comp_continuousOn hEu).intervalIntegrable hv'
  simp only [hE, sub_self, zero_smul, NormedSpace.exp_zero, one_mulVec] at key
  have hint := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n => ℝ) i)
    |>.intervalIntegral_comp_comm (hEu.intervalIntegrable (μ := volume))
  simp only [ContinuousLinearMap.proj_apply] at hint
  rw [Pi.add_apply, ← hint]
  linarith

/-- **Comparison lemma for cooperative linear systems, time-invariant case, on a half-line**: let
`M` be Metzler, `u` continuous on `[t₀, ∞)` and `x` locally Lipschitz on `[t₀, ∞)` with
`ẋ ≤ M x + u` componentwise at almost every `t ≥ t₀`.  Then, componentwise,
`x(t) ≤ e^{M(t - t₀)} x(t₀) + ∫_{t₀}^t e^{M(t - s)} u(s) ds` for `t ≥ t₀`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E3.32 (iii). -/
@[blueprint "ctds:ex:comparison-lemma-linear:iii:half-line"
  (title := "Comparison lemma for cooperative linear systems on a half-line")
  (statement := /-- Let $M \in \mathbb{R}^{n \times n}$ be Metzler (\cref{def:isMetzler}), let
    $u : [t_0, \infty) \to \mathbb{R}^n$ be continuous and
    $x : [t_0, \infty) \to \mathbb{R}^n$ locally Lipschitz, with
    \[ \dot x(t) \le M x(t) + u(t) \]
    componentwise at almost every $t \ge t_0$.  Then, componentwise,
    \[ x(t) \le e^{M(t - t_0)}\, x(t_0) + \int_{t_0}^t e^{M(t - s)}\, u(s)\,\mathrm{d}s,
      \qquad t \ge t_0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E3.32~(iii). -/)
  (proof := /-- Given $t \ge t_0$, apply \cref{ctds:ex:comparison-lemma-linear:iii} on
    $[t_0, t + 1)$. -/)]
theorem cooperative_comparison_Ici {M : Matrix n n ℝ}
    {x u : ℝ → n → ℝ} {t₀ : ℝ}
    (hM : M.IsMetzler)
    (hx : LocallyLipschitzOn (Ici t₀) x)
    (hu : ContinuousOn u (Ici t₀))
    (hle : ∀ᵐ t, t ∈ Ici t₀ → deriv x t ≤ M *ᵥ x t + u t) :
    ∀ t ∈ Ici t₀, x t ≤ NormedSpace.exp ((t - t₀) • M) *ᵥ x t₀ +
      ∫ s in t₀..t, NormedSpace.exp ((t - s) • M) *ᵥ u s := by
  intro t ht
  exact cooperative_comparison (T := t + 1) hM (hx.mono Ico_subset_Ici_self)
    (hu.mono Ico_subset_Ici_self) (hle.mono fun _ hs hmem => hs hmem.1) t ⟨ht, lt_add_one t⟩

end Cooperative
