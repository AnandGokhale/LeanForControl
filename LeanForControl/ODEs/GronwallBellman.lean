/-
Copyright (c) 2026 Anand Gokhale, Titus Quah. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale, Titus Quah
-/
module

public import Mathlib.Analysis.ODE.DiscreteGronwall
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import LeanForControl.Analysis.Integrals
public import Architect

/-!
# Gronwall's Inequality

Reference: Khalil, *Nonlinear Systems* (3rd ed.), Lemma A.1 (Appendix A).

## Proof strategy (integrating-factor / variation of parameters)

Define:
  z(t) = ∫_a^t μ(s) y(s) ds
  v(t) = z(t) + Λ(t) − y(t) ≥ 0   (non-negative by hypothesis)
  M(t) = ∫_a^t μ(τ) dτ
  w(t) = exp(−M(t)) · z(t)         (integrating-factor transform)

By FTC + product rule:
  ẇ(t) = exp(−M(t)) · (μ(t)·y(t) − μ(t)·z(t))
        = exp(−M(t)) · μ(t) · (Λ(t) − v(t))
        ≤ exp(−M(t)) · μ(t) · Λ(t)   -- since exp, μ, v ≥ 0

Integrating from a (where w(a) = 0):
  w(t) ≤ ∫_a^t exp(−M(s)) μ(s) Λ(s) ds

Multiplying by exp(M(t)) and using exp(M(t))·exp(−M(s)) = exp(∫_s^t μ):
  z(t) ≤ ∫_a^t Λ(s) μ(s) exp(∫_s^t μ) ds
-/


@[expose] public section

open MeasureTheory intervalIntegral Real Set Filter


/-! ## General form

The two facts about primitives of continuous functions that this proof rests on —
`hasDerivAt_integral` and `continuousOn_integral_Icc` — are general interval-integral
statements with no Gronwall content, and live in `Analysis/Integrals.lean`.
-/

/-- **Gronwall--Bellman inequality.** If $\Lambda, \mu$ are continuous on $[a,b]$ with
    $\mu \ge 0$, and $y$ is continuous satisfying
    $y(t) \le \Lambda(t) + \int_{a}^{t} \mu(s)\, y(s)\, ds$, then
    $y(t) \le \Lambda(t) + \int_{a}^{t} \Lambda(s)\,\mu(s)\,e^{\int_{s}^{t}\mu(\tau)\,d\tau}\,ds$.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), Lemma A.1. -/
@[blueprint "thm:gronwall-bellman"
  (title := "Gronwall--Bellman inequality")
  (statement := /-- Khalil, Lemma A.1.  Let $\Lambda, \mu : [a,b] \to \mathbb{R}$ be continuous
    with $\mu \ge 0$,
    and let
    $y : [a,b] \to \mathbb{R}$ be continuous satisfying
    \[
      y(t) \;\le\; \Lambda(t) + \int_{a}^{t} \mu(s)\,y(s)\,\mathrm{d}s
      \qquad \forall\, t \in [a,b].
    \]
    Then
    \[
      y(t) \;\le\; \Lambda(t)
        + \int_{a}^{t} \Lambda(s)\,\mu(s)\,
            e^{\int_{s}^{t}\mu(\tau)\,\mathrm{d}\tau}\,\mathrm{d}s
      \qquad \forall\, t \in [a,b].
    \] -/)
  (proof := /-- An integrating-factor argument.  Write
    $z(t) = \int_a^t \mu y$, $M(t) = \int_a^t \mu$, and $v = z + \Lambda - y$, so that
    $v \ge 0$ is exactly the hypothesis.  The transform $w = e^{-M}z$ has, by the product rule
    and \cref{lem:hasDerivAt-integral},
    \[
      \dot w = e^{-M}\mu\,(y - z) = e^{-M}\mu\,(\Lambda - v) \;\le\; e^{-M}\mu\Lambda ,
    \]
    the inequality because $e^{-M}$, $\mu$ and $v$ are all nonnegative — this is the only place
    $\mu \ge 0$ is used, and it is essential: a sign change would reverse it.  Integrating from
    $a$, where $w(a) = 0$, gives $w(t) \le \int_a^t e^{-M(s)}\mu(s)\Lambda(s)\,ds$.  Multiplying
    by $e^{M(t)}$ and folding $e^{M(t)}e^{-M(s)} = e^{\int_s^t \mu}$ turns this into the stated
    bound on $z(t)$, and $y \le \Lambda + z$ finishes. -/)]
theorem gronwall_bellman_inequality {a b : ℝ} {Λ μ y : ℝ → ℝ}
    (hΛ : ContinuousOn Λ (Icc a b))
    (hμ : ContinuousOn μ (Icc a b))
    (hμ_nn : ∀ t ∈ Icc a b, 0 ≤ μ t)
    (hy : ContinuousOn y (Icc a b))
    (hineq : ∀ t ∈ Icc a b, y t ≤ Λ t + ∫ s in a..t, μ s * y s) :
    ∀ t ∈ Icc a b,
      y t ≤ Λ t + ∫ s in a..t, Λ s * μ s * exp (∫ τ in s..t, μ τ) := by
  intro t ht
  -- ── Notation and Continuity properties ──────────────────────────
  let z : ℝ → ℝ := fun t => ∫ s in a..t, μ s * y s
  let M : ℝ → ℝ := fun t => ∫ τ in a..t, μ τ
  have hμ_t : ContinuousOn μ (Icc a t) := hμ.mono (by grind)
  have hΛ_t : ContinuousOn Λ (Icc a t) := hΛ.mono (by grind)
  have hy_t : ContinuousOn y (Icc a t) := hy.mono (by grind)
  have hμy_int : IntegrableOn (fun s => μ s * y s) (Icc a t) volume :=
    (by fun_prop : ContinuousOn (fun s => μ s * y s) (Icc a t)).integrableOn_compact isCompact_Icc
  have hz_cont : ContinuousOn z (Icc a t) := continuousOn_integral_Icc ht.1 hμy_int
  have hexp_M : ContinuousOn (fun s ↦ rexp (-M s)) (Icc a t) := by
    have hM_cont := continuousOn_integral_Icc ht.1 (hμ_t.integrableOn_compact isCompact_Icc)
    fun_prop
  -- ── Integrate the bound to get an estimate on w ─────────────────
  have hw_bound : exp (-M t) * ∫ s in a..t, μ s * y s ≤ ∫ s in a..t, exp (-M s) * (μ s * Λ s) := by
    calc
      exp (-M t) * z t = exp (-M t) * z t - exp (-M a) * z a := by simp [z]
      _ = ∫ s in a..t, rexp (-M s) * (μ s * Λ s - μ s * (z s + Λ s - y s)) := by
        symm; apply integral_eq_sub_of_hasDerivAt_of_le ht.1
        · exact hexp_M.mul (continuousOn_integral_Icc ht.1 hμy_int)
        · intro s hs
          convert ((hasDerivAt_integral hμ s (by grind : s ∈ Ioo a b)).neg.exp.mul
            (hasDerivAt_integral (hμ.mul hy) s (by grind : s ∈ Ioo a b))) using 1
          dsimp; ring
        · exact (by fun_prop : ContinuousOn _ (Icc a t)).intervalIntegrable_of_Icc ht.1
      _ ≤ ∫ s in a..t, rexp (-M s) * (μ s * Λ s) := by
        apply intervalIntegral.integral_mono_on ht.1
        · exact ContinuousOn.intervalIntegrable_of_Icc ht.1 (by fun_prop)
        · exact ContinuousOn.intervalIntegrable_of_Icc ht.1 (by fun_prop)
        · intro s hs
          apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos _))
          have := hμ_nn s (by grind : s ∈ Icc a b)
          have := hineq s (by grind : s ∈ Icc a b)
          nlinarith
  have h_interval_diff : ∀ s ∈ Icc a t, M t - M s = ∫ τ in s..t, μ τ :=
    fun s hs => hμ_t.integral_sub_adjacent_intervals hs
  -- ── Multiply by exp(M t) ────────────────────────────────────────
  have hzt_bound : z t ≤ ∫ s in a..t, Λ s * μ s * exp (∫ τ in s..t, μ τ) := by
    calc
      z t = rexp (M t) * exp (-M t) * ∫ s in a..t, μ s * y s := by
        simp[z, ← Real.exp_add]
      _ ≤ rexp (M t) * ∫ s in a..t, rexp (-M s) * (μ s * Λ s) := by
        nlinarith [hw_bound, Real.exp_pos (M t)]
      _ = ∫ s in a..t, rexp (M t) * (rexp (-M s) * (μ s * Λ s)) := by
        rw [← smul_eq_mul, ← intervalIntegral.integral_smul]
        simp_rw [smul_eq_mul]
      _ = ∫ s in a..t, Λ s * μ s * rexp (∫ τ in s..t, μ τ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        dsimp only
        rw [← h_interval_diff s (by simpa [ht.1] using hs)]
        rw [← mul_assoc, ← Real.exp_add]
        ring_nf
  linarith [hineq t ht, hzt_bound]


/-! ## Special case 1: constant Λ -/

/-- **Gronwall, constant `Λ`.** If `y t ≤ C + ∫ s in a..t, μ s * y s`, then
`y t ≤ C * exp (∫ τ in a..t, μ τ)` — the familiar exponential-growth bound. -/
@[blueprint "lem:gronwall-const-lambda"
  (title := "Gronwall--Bellman with a constant rate")
  (latexEnv := "lemma")
  (statement := /-- Khalil, Lemma A.1 (the case $\Lambda(t) \equiv \Lambda$ constant).
    Let $\mu$ be continuous and nonnegative on $[a,b]$, and let $y$ be
    continuous with
    \[
      y(t) \;\le\; C + \int_{a}^{t} \mu(s)\,y(s)\,\mathrm{d}s
      \qquad \forall\, t \in [a,b].
    \]
    Then $y(t) \le C\,e^{\int_{a}^{t}\mu(\tau)\,\mathrm{d}\tau}$ on $[a,b]$. -/)
  (proof := /-- \cref{thm:gronwall-bellman} at $\Lambda \equiv C$ gives
    $y(t) \le C + \int_a^t C\mu(s)e^{\int_s^t \mu}\,ds$, and the integral evaluates in closed
    form: $s \mapsto -C\,e^{M(t)-M(s)}$ is an antiderivative of the integrand, so the integral
    is $C e^{M(t)} - C$.  The two $C$'s cancel. -/)]
theorem gronwall_const_lambda
    {a b C : ℝ} {μ y : ℝ → ℝ}
    (hμ : ContinuousOn μ (Icc a b))
    (hμ_nn : ∀ t ∈ Icc a b, 0 ≤ μ t)
    (hy : ContinuousOn y (Icc a b))
    (hineq : ∀ t ∈ Icc a b, y t ≤ C + ∫ s in a..t, μ s * y s) :
    ∀ t ∈ Icc a b,
      y t ≤ C * rexp (∫ τ in a..t, μ τ) := by
  intro t ht
  have h_base := gronwall_bellman_inequality continuousOn_const hμ hμ_nn hy hineq t ht
  let M := fun x ↦ ∫ τ in a..x, μ τ
  have hμ_t : ContinuousOn μ (Icc a t) := hμ.mono (Icc_subset_Icc_right ht.2)
  have hM_cont : ContinuousOn M (Icc a t) :=
    continuousOn_integral_Icc ht.1 (hμ_t.integrableOn_compact isCompact_Icc)
  have h_interval_diff : ∀ s ∈ Icc a t, M t - M s = ∫ τ in s..t, μ τ :=
    fun s hs => (hμ.mono (Icc_subset_Icc_right ht.2)).integral_sub_adjacent_intervals hs
  have h_int_eval : ∫ s in a..t, C * μ s * rexp (∫ τ in s..t, μ τ) = C * rexp (M t) - C := by
    have h_antideriv : ∀ s ∈ Ioo a t,
        HasDerivAt (fun s ↦ -C * rexp (M t - M s)) (C * μ s * rexp (M t - M s)) s := by
      intro s hs
      convert (((hasDerivAt_const s (M t)).sub
        (hasDerivAt_integral hμ s (Ioo_subset_Ioo le_rfl ht.2 hs))).exp.const_mul (-C)) using 1
      simp only [M]
      dsimp;ring
    have h_rw : ∫ s in a..t, C * μ s * rexp (∫ τ in s..t, μ τ)
              = ∫ s in a..t, C * μ s * rexp (M t - M s) := by
      apply intervalIntegral.integral_congr; intro s hs
      dsimp [M]
      rw [← h_interval_diff s (by simpa [uIcc_of_le ht.1] using hs)]
    rw [h_rw]
    have  := integral_eq_sub_of_hasDerivAt_of_le ht.1 (by fun_prop) h_antideriv
      ((by fun_prop : ContinuousOn (fun s => C * μ s * rexp (M t - M s))
        (Icc a t)).intervalIntegrable_of_Icc ht.1)
    simp [M] at this
    linarith
  simp only [M] at h_int_eval
  linarith [h_int_eval]



/-! ## Special case 2: constant Λ and μ -/

/-- **Gronwall, constant `Λ` and `μ`.** If `y t ≤ C + ∫ s in a..t, μ * y s` for a constant
`μ ≥ 0`, then `y t ≤ C * exp (μ * (t - a))`. This is the form the ODE estimates use. -/
@[blueprint "lem:gronwall-const"
  (title := "Gronwall--Bellman with constant data")
  (latexEnv := "lemma")
  (statement := /-- Khalil, Lemma A.1 (the case $\Lambda$ and $\mu \ge 0$ both constant).
    Let $\mu \ge 0$ be constant and let $y$ be continuous with
    \[
      y(t) \;\le\; C + \int_{a}^{t} \mu\,y(s)\,\mathrm{d}s
      \qquad \forall\, t \in [a,b].
    \]
    Then $y(t) \le C\,e^{\mu(t-a)}$ on $[a,b]$.  This is the form the continuous-dependence
    estimates use, and the reason their bounds carry a factor $e^{L(t-t_0)}$. -/)
  (proof := /-- \cref{lem:gronwall-const-lambda} with $\int_a^t \mu = \mu(t-a)$. -/)]
theorem gronwall_const
    {a b C μ : ℝ}
    (hμ_nn : 0 ≤ μ)
    {y : ℝ → ℝ}
    (hy : ContinuousOn y (Icc a b))
    (hineq : ∀ t ∈ Icc a b, y t ≤ C + ∫ s in a..t, μ * y s) :
    ∀ t ∈ Icc a b,
      y t ≤ C * rexp (μ * (t - a)) := by
    intro t ht
    have hbase := gronwall_const_lambda continuousOn_const (fun t _ => hμ_nn) hy hineq t ht
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hbase
    exact hbase


/-! ## Discrete time: `p(k+1) ≤ θ p(k) + q(k)`

For a constant rate `θ ≥ 0` the trajectory bound
`p(k) ≤ θ ^ k p(0) + ∑_{s < k} θ ^ (k - 1 - s) q(s)` is Mathlib's
`discrete_gronwall_prod_general` with `c = θ`, reindexed.  For `θ < 1` the geometric series turns
it into the two bounds below, one uniform in `k` and one asymptotic. -/

/-- **Discrete Grönwall, trajectory bound.** If `p(n+1) ≤ θ p(n) + q(n)` for every `n < k`, with
`θ ≥ 0`, then `p(k) ≤ θ ^ k p(0) + ∑_{s < k} θ ^ (k - 1 - s) q(s)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 3.13. -/
@[blueprint "ctds:rem:discrete-time-bounds-sequences:trajectory"
  (title := "Trajectory bound for a scalar recursion")
  (statement := /-- Let $p, q : \mathbb{N} \to \mathbb{R}$, $\theta \ge 0$ and $k \in \mathbb{N}$
    satisfy $p(n+1) \le \theta\, p(n) + q(n)$ for all $n < k$.  Then
    \[ p(k) \le \theta^k p(0) + \sum_{s=0}^{k-1} \theta^{k-1-s} q(s). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Remark~3.13. -/)
  (proof := /-- By induction on $k$: Mathlib's discrete Gr\"onwall inequality at the constant
    rate $\theta$. -/)]
theorem discrete_gronwall_pow_sum {p q : ℕ → ℝ} {θ : ℝ} {k : ℕ}
    (hθ : 0 ≤ θ)
    (hpq : ∀ n < k, p (n + 1) ≤ θ * p n + q n) :
    p k ≤ θ ^ k * p 0 + ∑ s ∈ Finset.range k, θ ^ (k - 1 - s) * q s := by
  -- Mathlib's version asks the recursion at every `n`; past `k`, take `q` to make it an equality.
  have h := discrete_gronwall_prod_general (u := p) (c := fun _ => θ) (n₀ := 0)
    (b := fun n => if n < k then q n else p (n + 1) - θ * p n)
    (fun n _ => by split_ifs with hn; exacts [hpq n hn, by linarith]) (fun _ _ => hθ)
    (Nat.zero_le k)
  simp only [Finset.prod_const, Nat.card_Ico, ← Finset.range_eq_Ico, Finset.card_range] at h
  refine h.trans_eq ?_
  rw [mul_comm]
  refine congrArg _ (Finset.sum_congr rfl fun s hs => ?_)
  simp only [Finset.mem_range.1 hs, ↓reduceIte]
  rw [show k - (s + 1) = k - 1 - s by omega, mul_comm]

/-- **Discrete Grönwall, uniform bound.** If `q ≥ 0` is bounded by `β` and
`p(k+1) ≤ θ p(k) + q(k)` with `θ ∈ [0, 1)`, then `p(k) ≤ θ ^ k p(0) + β / (1 - θ)` for every `k`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 3.13. -/
@[blueprint "ctds:rem:discrete-time-bounds-sequences:sup"
  (title := "Uniform bound for a contracting scalar recursion")
  (statement := /-- Let $p, q : \mathbb{N} \to \mathbb{R}$ with $q \ge 0$ and
    $\theta \in [0, 1)$ satisfy $p(k+1) \le \theta\, p(k) + q(k)$ for all $k \in \mathbb{N}$,
    and let $q(k) \le \beta$ for all $k$.  Then, for all $k \in \mathbb{N}$,
    \[ p(k) \le \theta^k p(0) + \frac{\beta}{1 - \theta}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Remark~3.13. -/)
  (proof := /-- By induction, $p(k) \le \theta^k p(0) + \sum_{s=0}^{k-1} \theta^{k-s-1} q(s)$, and
    $\sum_{s=0}^{k-1} \theta^{k-s-1} q(s) \le \beta \sum_{s=0}^{+\infty} \theta^s
    = \beta / (1 - \theta)$ by the geometric series. -/)]
theorem discrete_gronwall_sup {p q : ℕ → ℝ} {θ β : ℝ}
    (hq : ∀ k, 0 ≤ q k)
    (hqβ : ∀ k, q k ≤ β)
    (hθ : θ ∈ Ico 0 1)
    (hpq : ∀ k, p (k + 1) ≤ θ * p k + q k)
    (k : ℕ) :
    p k ≤ θ ^ k * p 0 + β / (1 - θ) := by
  -- the input sum of the trajectory bound is at most `β` times the geometric series
  calc p k ≤ θ ^ k * p 0 + ∑ s ∈ Finset.range k, θ ^ (k - 1 - s) * q s :=
        discrete_gronwall_pow_sum hθ.1 fun n _ => hpq n
    _ ≤ θ ^ k * p 0 + β * ∑ s ∈ Finset.range k, θ ^ (k - 1 - s) := by
        rw [Finset.mul_sum]
        refine add_le_add_right (Finset.sum_le_sum fun s _ => ?_) _
        rw [mul_comm β]
        exact mul_le_mul_of_nonneg_left (hqβ s) (pow_nonneg hθ.1 _)
    _ ≤ θ ^ k * p 0 + β * ∑' s, θ ^ s := by
        rw [Finset.sum_range_reflect (fun s => θ ^ s)]
        gcongr
        · exact (hq 0).trans (hqβ 0)
        · exact (summable_geometric_of_lt_one hθ.1 hθ.2).sum_le_tsum _
            fun s _ => pow_nonneg hθ.1 s
    _ = θ ^ k * p 0 + β / (1 - θ) := by
        rw [tsum_geometric_of_lt_one hθ.1 hθ.2, div_eq_mul_inv]

/-- **Discrete Grönwall, asymptotic bound.** If `p, q ≥ 0` satisfy `p(k+1) ≤ θ p(k) + q(k)` with
`θ ∈ [0, 1)` and `q` is bounded above, then `limsup p ≤ limsup q / (1 - θ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 3.13. -/
@[blueprint "ctds:rem:discrete-time-bounds-sequences:limsup"
  (title := "Asymptotic bound for a contracting scalar recursion")
  (statement := /-- Let $p, q : \mathbb{N} \to \mathbb{R}_{\ge 0}$ and $\theta \in [0, 1)$
    satisfy $p(k+1) \le \theta\, p(k) + q(k)$ for all $k \in \mathbb{N}$, with $q$ bounded
    above.  Then
    \[ \limsup_{k \to +\infty} p(k) \le \frac{1}{1 - \theta}
      \limsup_{k \to +\infty} q(k). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Remark~3.13. -/)
  (proof := /-- Let $L = \limsup_{k} q(k)$ and $c > L$, and pick $K$ with $q(s) \le c$ for all
    $s \ge K$.  The shifted sequences $k \mapsto p(k + K)$ and $k \mapsto q(k + K)$ satisfy the
    same recursion, so the uniform bound (\cref{ctds:rem:discrete-time-bounds-sequences:sup})
    gives, for all $k$,
    \[ p(k + K) \le \theta^k p(K) + \frac{c}{1 - \theta}. \]
    The first term tends to $0$ as $k \to +\infty$, so
    $\limsup_{k} p(k) \le c/(1 - \theta)$; let $c \to L^+$. -/)]
theorem discrete_gronwall_limsup {p q : ℕ → ℝ} {θ : ℝ}
    (hp : ∀ k, 0 ≤ p k)
    (hq : ∀ k, 0 ≤ q k)
    (hq_bdd : IsBoundedUnder (· ≤ ·) atTop q)
    (hθ : θ ∈ Ico 0 1)
    (hpq : ∀ k, p (k + 1) ≤ θ * p k + q k) :
    limsup p atTop ≤ limsup q atTop / (1 - θ) := by
  have hrate : 0 < 1 - θ := sub_pos.2 hθ.2
  rw [le_div_iff₀ hrate]
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  -- past some `K`, `q ≤ c`; restarted at `K`, the uniform bound gives
  -- `p (k + K) ≤ θ ^ k p K + c / (1 - θ)`, whose right side tends to `c / (1 - θ)`
  obtain ⟨K, hK⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hc hq_bdd)
  have hlim : Tendsto (fun k => θ ^ k * p K + c / (1 - θ)) atTop (nhds (c / (1 - θ))) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1 hθ.2).mul_const (p K)).add_const
      (c / (1 - θ))
  rw [← le_div_iff₀ hrate, ← limsup_nat_add p K, ← hlim.limsup_eq]
  refine limsup_le_limsup (Eventually.of_forall fun k => ?_)
    (isCoboundedUnder_le_of_le atTop fun k => hp (k + K)) hlim.isBoundedUnder_le
  simpa using discrete_gronwall_sup (p := fun k => p (k + K)) (q := fun k => q (k + K))
    (fun k => hq (k + K)) (fun k => (hK (k + K) (by omega)).le) hθ
    (fun k => by simpa [add_right_comm] using hpq (k + K)) k

