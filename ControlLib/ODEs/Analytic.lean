/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Systems.Continuous
public import Mathlib.Analysis.Analytic.Basic
public import Architect

/-!
# Real-analytic solutions of real-analytic ODEs

A trajectory of a time-invariant system `ẋ = F(x)` is real analytic wherever the field is real
analytic along it:

* `AnalyticAt.exists_isIntegralCurveAt_analyticAt` — Cauchy's local existence theorem: if `F` is
  real analytic at `x₀`, some solution of `ẋ = F(x)` through `x₀` at time `t₀` is real analytic at
  `t₀`.
* `ContinuousSystem.IsTrajectoryOn.analyticOnNhd` — if `F` is real analytic at every point of a
  set `U` and `x` is a trajectory on an open set `I` of times with values in `U`, then `x` is real
  analytic at every time of `I`.

The proof is local: near a time `t₀`, the power series of `F` at `x(t₀)` determines a power series
solution by Cauchy's method of majorants, and uniqueness of solutions of a locally Lipschitz field
identifies it with `x`.
-/

@[expose] public section

open Set

namespace ContinuousSystem

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {s : ContinuousSystem E Unit Y} {F : E → E} {U : Set E} {x : ℝ → E} {I : Set ℝ}

/-- Taylor coefficients at `0` of the solution of `ẋ = F(x)`, `x(0) = x₀`, where `p` is the power
series of `F` at `x₀`: `c₀ = x₀` and `(n + 1) c_{n+1} = ∑ p_k(c_{b₁}, …, c_{b_k})`, the sum over
the compositions `b₁ + ⋯ + b_k = n`.  The right side is the `n`-th coefficient of `F(x(t))`. -/
private noncomputable def odeCoeff (p : FormalMultilinearSeries ℝ E E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | n + 1 => ((n + 1 : ℝ)⁻¹) •
      ∑ c : Composition n, p c.length fun i => odeCoeff p x₀ (c.blocksFun i)
decreasing_by exact Nat.lt_succ_of_le (c.blocksFun_le i)

/-- The power series `∑ₙ cₙ tⁿ` with the coefficients `odeCoeff p x₀`. -/
private noncomputable def odeSeries (p : FormalMultilinearSeries ℝ E E) (x₀ : E) :
    FormalMultilinearSeries ℝ ℝ E :=
  fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (odeCoeff p x₀ n)

omit [CompleteSpace E] in
private lemma odeSeries_coeff (p : FormalMultilinearSeries ℝ E E) (x₀ : E) (n : ℕ) :
    (odeSeries p x₀).coeff n = odeCoeff p x₀ n := by
  simp [odeSeries, FormalMultilinearSeries.coeff]

omit [CompleteSpace E] in
/-- The recursion of `odeCoeff`: the `n`-th coefficient of `F` composed with the series is
`(n + 1) c_{n+1}`. -/
private lemma comp_odeSeries_coeff (p : FormalMultilinearSeries ℝ E E) (x₀ : E) (n : ℕ) :
    (p.comp (odeSeries p x₀)).coeff n = (n + 1 : ℝ) • odeCoeff p x₀ (n + 1) := by
  rw [odeCoeff, smul_inv_smul₀ (by positivity)]
  simp only [FormalMultilinearSeries.coeff, FormalMultilinearSeries.comp,
    sum_apply, FormalMultilinearSeries.compAlongComposition_apply]
  refine Finset.sum_congr rfl fun c _ => congrArg _ (funext fun i => ?_)
  simp [FormalMultilinearSeries.applyComposition, odeSeries]

omit [CompleteSpace E] in
/-- **Cauchy's majorant bound**: the series of `odeCoeff` converges near `0`.  With
`‖p_k‖ r^k ≤ C` and `ρ = r / (4 (C + 1))`, the partial sums `S_N = ∑_{1 ≤ n < N} ‖cₙ‖ ρⁿ` satisfy
`S_{N+1} ≤ ρ ∑_k ‖p_k‖ S_N^k`, so `S_N ≤ r / 2` for every `N` by induction. -/
private lemma odeSeries_radius_pos (p : FormalMultilinearSeries ℝ E E) (x₀ : E)
    (hp : 0 < p.radius) : 0 < (odeSeries p x₀).radius := by
  obtain ⟨r, hr0, hrp⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp
  obtain ⟨C, hC0, hC⟩ := p.norm_mul_pow_le_of_lt_radius hrp
  have hr : (0 : ℝ) < r := by exact_mod_cast hr0
  set a := odeCoeff p x₀
  set ρ : ℝ := r / (4 * (C + 1)) with hρ_def
  have hρ : 0 < ρ := by positivity
  have key : ∀ N, ∑ n ∈ Finset.Ico 1 N, ‖a n‖ * ρ ^ n ≤ r / 2 := by
    intro N
    induction N with
    | zero => simp only [Finset.Ico_eq_empty_of_le zero_le_one, Finset.sum_empty]; positivity
    | succ N ih =>
      set S := ∑ n ∈ Finset.Ico 1 N, ‖a n‖ * ρ ^ n
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
      set g : (Σ n, Composition n) → ℝ :=
        fun e => ‖p e.2.length‖ * ∏ i, ‖a (e.2.blocksFun i)‖ * ρ ^ e.2.blocksFun i
      calc ∑ n ∈ Finset.Ico 1 (N + 1), ‖a n‖ * ρ ^ n
          = ∑ m ∈ Finset.range N, ‖a (m + 1)‖ * ρ ^ (m + 1) := by
            rw [Finset.sum_Ico_eq_sum_range]; simp [add_comm]
        _ ≤ ∑ m ∈ Finset.range N, ρ * ∑ c : Composition m, g ⟨m, c⟩ := by
            refine Finset.sum_le_sum fun m _ => ?_
            -- the recursion, with `1/(m + 1) ≤ 1` and `‖p_k(v)‖ ≤ ‖p_k‖ ∏ ‖vᵢ‖`
            have h1 : ‖a (m + 1)‖ ≤ ∑ c : Composition m, ‖p c.length‖ *
                ∏ i, ‖a (c.blocksFun i)‖ := by
              rw [show a (m + 1) = _ from odeCoeff.eq_2 p x₀ m, norm_smul]
              refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ((norm_sum_le _ _).trans
                (Finset.sum_le_sum fun c _ => (p c.length).le_opNorm _))
              rw [norm_inv, Real.norm_of_nonneg (by positivity)]
              exact inv_le_one_of_one_le₀ (by linarith [m.cast_nonneg (α := ℝ)])
            -- `ρ^{m+1} = ρ ∏ ρ^{bᵢ}`, since the parts `bᵢ` of `m` add up to `m`
            calc ‖a (m + 1)‖ * ρ ^ (m + 1)
                ≤ (∑ c : Composition m, ‖p c.length‖ * ∏ i, ‖a (c.blocksFun i)‖) *
                    ρ ^ (m + 1) := by gcongr
              _ = ρ * ∑ c : Composition m, g ⟨m, c⟩ := by
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun c _ => ?_
                simp only [g, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
                  c.sum_blocksFun]
                ring
        _ = ρ * ∑ e ∈ (Finset.range N).sigma fun _ => Finset.univ, g e := by
            rw [← Finset.mul_sum, Finset.sum_sigma]
        -- a composition of `m < N` has fewer than `N` parts, each smaller than `N`
        _ ≤ ρ * ∑ e ∈ FormalMultilinearSeries.compPartialSumTarget 0 N N, g e := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
              fun e _ _ => by positivity) hρ.le
            rintro ⟨m, c⟩ hm
            simp only [Finset.mem_sigma, Finset.mem_range] at hm
            simp only [FormalMultilinearSeries.mem_compPartialSumTarget_iff, zero_le,
              true_and]
            exact ⟨c.length_le.trans_lt hm.1, fun j => (c.blocksFun_le j).trans_lt hm.1⟩
        -- these are the terms of the expansion of `S^k`, `k < N`
        _ = ρ * ∑ k ∈ Finset.range N, ‖p k‖ * S ^ k := by
            rw [← FormalMultilinearSeries.compChangeOfVariables_sum 0 N N
              (fun e => ‖p e.1‖ * ∏ i, ‖a (e.2 i)‖ * ρ ^ e.2 i)]
            · rw [FormalMultilinearSeries.compPartialSumSource, Finset.sum_sigma,
                ← Finset.range_eq_Ico]
              refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
              rw [show S ^ k = ∏ _i : Fin k, S by simp, Finset.prod_univ_sum, Finset.mul_sum]
            · rintro ⟨k, b⟩ H
              have hl := FormalMultilinearSeries.compChangeOfVariables_length 0 N N H
              simp only [g]
              rw [← Fin.prod_congr' _ hl.symm]
              refine congrArg₂ _ (by rw [hl]) (Finset.prod_congr rfl fun i _ => ?_)
              have := FormalMultilinearSeries.compChangeOfVariables_blocksFun 0 N N H i
              simp only at this
              rw [← this]
              rfl
        -- the induction hypothesis `S ≤ r/2`, and `‖p_k‖ r^k ≤ C`
        _ ≤ ρ * ∑ k ∈ Finset.range N, C * (1 / 2) ^ k := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) hρ.le
            calc ‖p k‖ * S ^ k ≤ ‖p k‖ * (r / 2) ^ k := by gcongr
              _ = ‖p k‖ * r ^ k * (1 / 2) ^ k := by ring
              _ ≤ C * (1 / 2) ^ k := by gcongr; exact hC k
        _ ≤ ρ * (C * 2) := by
            rw [← Finset.mul_sum]; gcongr; exact sum_geometric_two_le N
        _ ≤ ρ * (2 * (C + 1)) := mul_le_mul_of_nonneg_left (by linarith) hρ.le
        _ = r / 2 := by rw [hρ_def]; field_simp; ring
  -- every term `‖cₙ‖ ρⁿ` is at most `‖x₀‖ + r/2`, so the radius is at least `ρ > 0`
  refine lt_of_lt_of_le (ENNReal.coe_pos.2 (show (0 : NNReal) < ⟨ρ, hρ.le⟩ from hρ))
    ((odeSeries p x₀).le_radius_of_bound (‖x₀‖ + r / 2) fun n => ?_)
  simp only [odeSeries, ContinuousMultilinearMap.norm_mkPiRing]
  rcases n with _ | n
  · simp only [pow_zero, mul_one]
    rw [odeCoeff]
    linarith [hr.le]
  · calc ‖a (n + 1)‖ * ρ ^ (n + 1) ≤ ∑ m ∈ Finset.Ico 1 (n + 2), ‖a m‖ * ρ ^ m :=
          Finset.single_le_sum (f := fun m => ‖a m‖ * ρ ^ m) (fun _ _ => by positivity)
            (by simp)
      _ ≤ r / 2 := key _
      _ ≤ _ := by linarith [norm_nonneg x₀]

/-- **Analytic fields have analytic solutions** (Cauchy): if `F` is real analytic at `x₀`, then
`ẋ = F(x)` has a solution through `x₀` at time `t₀` that is real analytic at `t₀`. -/
@[blueprint "lem:analyticAt-exists-isIntegralCurveAt-analyticAt"
  (title := "Analytic fields have analytic solutions")
  (latexEnv := "lemma")
  (statement := /-- Let $F : E \to E$, with $E$ a Banach space, be real analytic at $x_0$, and
    let $t_0 \in \mathbb{R}$.  Then there is a map $z : \mathbb{R} \to E$, real analytic at
    $t_0$, with $z(t_0) = x_0$ and $\dot z(t) = F(z(t))$ for every $t$ near $t_0$. -/)
  (proof := /-- Let $F(x_0 + y) = \sum_k p_k(y, \dots, y)$ near $y = 0$, with continuous
    $k$-linear maps $p_k$ and $\|p_k\| r^k \le C$ for some $r > 0$.  Define $c_0 = x_0$ and,
    recursively,
    \[
      (n + 1)\, c_{n+1} = \sum_{b_1 + \dots + b_k = n} p_k(c_{b_1}, \dots, c_{b_k}),
    \]
    the sum over the compositions of $n$ into positive parts; this is well defined since each
    $b_i \le n$.  The right side is the $n$-th coefficient of the composition of the series of
    $F$ with $\sum_j c_j \tau^j$.

    \emph{Majorant bound.}  Let $\rho = r / (4(C + 1))$ and $S_N = \sum_{1 \le n < N}
    \|c_n\| \rho^n$.  Since $\rho^n = \prod_i \rho^{b_i}$,
    \[
      S_{N+1} \le \rho \sum_{n < N} \sum_{b_1 + \dots + b_k = n} \|p_k\|
        \prod_i \|c_{b_i}\| \rho^{b_i} \le \rho \sum_{k < N} \|p_k\|\, S_N^k ,
    \]
    the second step because every composition of $n < N$ has fewer than $N$ parts, each
    smaller than $N$, and these terms appear in the expansion of $S_N^k$.  So $S_N \le r/2$
    implies $S_{N+1} \le \rho \sum_k C 2^{-k} \le 2 C \rho \le r/2$, and by induction
    $\|c_n\| \rho^n \le \|x_0\| + r/2$ for every $n$: the series
    $z(t) = \sum_n c_n (t - t_0)^n$ has positive radius of convergence, and $z$ is analytic at
    $t_0$ with $z(t_0) = c_0 = x_0$.

    \emph{The equation.}  Near $t_0$, $F \circ z$ has as power series the composition of the
    two series, whose $n$-th coefficient is $(n+1) c_{n+1}$ by the recursion; $\dot z$ has the
    term-by-term derivative, with the same coefficients.  Two functions with the same power
    series at $t_0$ agree near $t_0$, so $\dot z = F \circ z$ near $t_0$. -/)]
theorem _root_.AnalyticAt.exists_isIntegralCurveAt_analyticAt {x₀ : E}
    (hF : AnalyticAt ℝ F x₀)
    (t₀ : ℝ) :
    ∃ z : ℝ → E, z t₀ = x₀ ∧ IsIntegralCurveAt z (fun _ => F) t₀ ∧ AnalyticAt ℝ z t₀ := by
  obtain ⟨p, r, hp⟩ := hF
  -- `z` is the sum of the power series `∑ cₙ (t - t₀)ⁿ`, which converges near `t₀`
  set w := odeSeries p x₀
  set z : ℝ → E := fun t => w.sum (t - t₀)
  have hz : HasFPowerSeriesOnBall z w t₀ w.radius := by
    simpa using
      (w.hasFPowerSeriesOnBall (odeSeries_radius_pos p x₀ (hp.r_pos.trans_le hp.r_le))).comp_sub t₀
  have hz₀ : z t₀ = x₀ := by
    rw [← hz.coeff_zero fun _ => 0]
    simp [w, odeSeries, odeCoeff]
  refine ⟨z, hz₀, ?_, hz.analyticAt⟩
  -- `F ∘ z` has the composed series, whose `n`-th coefficient is `(n + 1) c_{n+1}`
  have hcomp : HasFPowerSeriesAt (F ∘ z) (p.comp w) t₀ :=
    HasFPowerSeriesAt.comp (by rw [hz₀]; exact hp.hasFPowerSeriesAt) hz.hasFPowerSeriesAt
  -- `ż` has the term-by-term derivative series, with the same coefficients
  have hseries : (ContinuousLinearMap.apply ℝ E (1 : ℝ)).compFormalMultilinearSeries
      w.derivSeries = p.comp w := by
    funext n
    rw [← (p.comp w).mkPiRing_coeff_eq,
      ← ((ContinuousLinearMap.apply ℝ E (1 : ℝ)).compFormalMultilinearSeries
        w.derivSeries).mkPiRing_coeff_eq]
    congr 1
    have h1 : ((ContinuousLinearMap.apply ℝ E (1 : ℝ)).compFormalMultilinearSeries
        w.derivSeries).coeff n = w.derivSeries.coeff n 1 := rfl
    rw [h1, FormalMultilinearSeries.derivSeries_coeff_one, odeSeries_coeff,
      comp_odeSeries_coeff, ← Nat.cast_smul_eq_nsmul ℝ]
    push_cast
    rfl
  have hderiv : HasFPowerSeriesAt (deriv z) (p.comp w) t₀ :=
    hseries ▸ ((ContinuousLinearMap.apply ℝ E (1 : ℝ)).comp_hasFPowerSeriesOnBall
      hz.fderiv).hasFPowerSeriesAt
  -- two functions with the same power series at `t₀` agree near `t₀`: `ż = F ∘ z`
  have heq := hderiv.sub hcomp
  rw [sub_self] at heq
  filter_upwards [heq.eventually_eq_zero, hz.analyticAt.eventually_analyticAt] with t ht hta
  exact (sub_eq_zero.1 ht : deriv z t = F (z t)) ▸ hta.differentiableAt.hasDerivAt

/-- **Solutions of real-analytic ODEs are real analytic**: for the time-invariant system
`ẋ = F(x)`, with `F` real analytic at every point of `U`, every trajectory on an open set `I`
with values in `U` is real analytic at every time of `I`. -/
@[blueprint "thm:continuousSystem-isTrajectoryOn-analyticOnNhd"
  (title := "Solutions of real-analytic ODEs are real analytic")
  (statement := /-- Consider the time-invariant system $\dot x = F(x)$ on a Banach space $E$,
    with $F$ real analytic at every point of a set $U \subseteq E$.  Let $I \subseteq \mathbb{R}$
    be open and let $x$ be a trajectory on $I$ (\cref{def:continuousSystem-isTrajectoryOn}) with
    $x(t) \in U$ for $t \in I$.  Then $x$ is real analytic at every $t \in I$: near each such
    $t$ it is the sum of a convergent power series in $\tau - t$. -/)
  (proof := /-- Fix $t_0 \in I$ and let $x_0 = x(t_0)$.  A segment $[t_0 - \varepsilon,
    t_0 + \varepsilon] \subseteq I$ is one on which $x$ is a trajectory, so $x$ is continuous
    there.  $F$ is analytic, hence continuously differentiable, near $x_0$, so it is Lipschitz on
    a neighbourhood $V$ of $x_0$; on a smaller segment $x$ stays in $V$, $\tau \mapsto F(x(\tau))$
    is continuous, and $x$ is a classical solution, $\dot x(t) = F(x(t))$
    (\cref{thm:continuousSystem-isTrajectoryOn-iff-isIntegralCurveOn}).

    By \cref{lem:analyticAt-exists-isIntegralCurveAt-analyticAt} (Cauchy's method of majorants)
    there is a solution $z$ with $z(t_0) = x_0$, analytic at $t_0$.  Both $x$ and $z$ solve
    $\dot y = F(y)$ near $t_0$ with values in $V$, where $F$ is Lipschitz, so they agree near
    $t_0$ (Picard--Lindel\"of uniqueness).  So $x$ is analytic at $t_0$. -/)]
theorem IsTrajectoryOn.analyticOnNhd
    (hF : ∀ t x, s.F t x () = F x)
    (hFU : AnalyticOnNhd ℝ F U)
    (hI : IsOpen I)
    (hx : s.IsTrajectoryOn (fun _ => ()) x I)
    (hxU : MapsTo x I U) :
    AnalyticOnNhd ℝ x I := by
  intro t₀ ht₀
  have hFx := hFU _ (hxU ht₀)
  -- a solution `z` analytic at `t₀`, and a neighbourhood `V` of `x t₀` where `F` is Lipschitz
  obtain ⟨z, hz₀, hzF, hza⟩ := hFx.exists_isIntegralCurveAt_analyticAt t₀
  obtain ⟨K, V, hV, hK⟩ := (hFx.contDiffAt (n := 1)).exists_lipschitzOnWith
  -- `x` is continuous at `t₀`, being a trajectory on a segment around `t₀`
  have hseg : ∀ ε > 0, Icc (t₀ - ε / 2) (t₀ + ε / 2) ∈ nhds t₀ := fun ε hε =>
    Icc_mem_nhds (by linarith) (by linarith)
  have hball : ∀ ε > 0, Icc (t₀ - ε / 2) (t₀ + ε / 2) ⊆ Metric.ball t₀ ε := fun ε hε => by
    rw [← Real.closedBall_eq_Icc]
    exact Metric.closedBall_subset_ball (half_lt_self hε)
  obtain ⟨ε, hε, hεI⟩ := Metric.isOpen_iff.1 hI t₀ ht₀
  have hxt : ContinuousAt x t₀ :=
    ((hx.mono ((hball ε hε).trans hεI)).continuousOn ordConnected_Icc).continuousAt (hseg ε hε)
  -- on a smaller segment `x` stays in `V`, so it is a classical solution there
  obtain ⟨δ, hδ, hδV⟩ :=
    Metric.mem_nhds_iff.1 (Filter.inter_mem (hxt.preimage_mem_nhds hV) (hI.mem_nhds ht₀))
  have hJ := (hball δ hδ).trans hδV
  have hxJ := hx.mono (hJ.trans inter_subset_right)
  have hFxJ : ContinuousOn (fun τ => s.vectorField (fun _ => ()) τ (x τ))
      (Icc (t₀ - δ / 2) (t₀ + δ / 2)) := by
    simp only [vectorField_apply, hF]
    exact hK.continuousOn.comp (hxJ.continuousOn ordConnected_Icc) fun t ht => (hJ ht).1
  have hxF := (hxJ.isIntegralCurveOn ordConnected_Icc hFxJ).isIntegralCurveAt (hseg δ hδ)
  -- uniqueness: `x = z` near `t₀`
  have hxz : x =ᶠ[nhds t₀] z :=
    ODE_solution_unique_of_eventually (v := fun _ => F) (s := fun _ => V)
    (Filter.Eventually.of_forall fun _ => hK)
    ((hxF.and (hxt.preimage_mem_nhds hV)).mono fun t ht => ⟨by simpa [hF] using ht.1, ht.2⟩)
    (hzF.and (hza.continuousAt.preimage_mem_nhds (hz₀ ▸ hV))) hz₀.symm
  exact hza.congr hxz.symm

end ContinuousSystem
