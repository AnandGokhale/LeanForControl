/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import LeanForControl.Analysis.OmegaLimit
public import LeanForControl.Contraction.Norms.OneSidedLipschitz
public import LeanForControl.Stability.Continuous.LyapunovTheorems
public import LeanForControl.Stability.Continuous.Linearization
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Architect
import LeanForControl.Contraction.Systems.ContractionBound

/-!
# `Stability.Continuous.LaSalle` — LaSalle's invariance principle

LaSalle's invariance principle for a time-invariant system `ẋ = f(x)`, given as a
`ContinuousSystem E Unit Y` whose state equation is `s.F t x () = f x`, and its two stability
corollaries, the theorems of Barbashin and Krasovskii.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), the lemma on positive limit sets, LaSalle's
theorem and its two corollaries.

## Main results

* `isForwardInvariant_omegaLimitSet` — the ω-limit set of a trajectory in a closed forward
  invariant `Ω`, on which `f` has a one-sided Lipschitz bound (for instance, is Lipschitz), is
  forward invariant (Khalil's lemma on positive limit sets).
* `isForwardInvariant_closure_image` — the closure of a trajectory that stays in a compact subset
  of a forward invariant `W`, on which `f` is locally Lipschitz, is forward invariant.
* `exists_tendsto_comp_of_fderiv_nonpos` — if `∇V · f ≤ 0` on a compact set containing the
  trajectory, then `V` converges along it.
* `fderiv_apply_eq_zero_of_mem_omegaLimitSet` — if `∇V · f ≤ 0` on a compact forward invariant
  `Ω` containing the trajectory, then `∇V · f = 0` on its ω-limit set.
* `lasalle_invariance_principle` — every trajectory starting in `Ω` approaches, for some level
  `b`, the largest forward invariant subset of `{x ∈ Ω | ∇V(x) · f(x) = 0} ∩ V⁻¹(b)`.
* `isForwardCompleteOn_of_isCompact` — a field Lipschitz on a neighbourhood of a compact forward
  invariant set is forward complete from it.
* `locallyAsymptoticallyStableOn_of_lasalle` (Barbashin) and
  `globallyAsymptoticallyStableOn_of_lasalle` (Krasovskii), relative to a set `C`, and their cases
  `C = E`, `locallyAsymptoticallyStable_of_lasalle` and `globallyAsymptoticallyStable_of_lasalle`.
* `krasovskii_lasalle` — the invariance principle on an open state space for bounded
  trajectories from a closed forward invariant set, by `lasalle_invariance_principle` on the
  closure of the trajectory; `isForwardCompleteOn_of_trajectories_bounded` — such trajectories
  exist for all forward time.
* The negative gradient flow `ẋ = -∇V(x)`: invariant sublevel sets, approach to the critical
  points, stable minima, unstable saddles, convergence when critical points are isolated.

## Hypotheses

The invariance principle asks its hypotheses only on the compact forward invariant `Ω` the
trajectory lives in: `f` Lipschitz on `Ω`, which gives uniqueness in the quantitative form that
the invariance of the ω-limit set needs (a one-sided Lipschitz bound is enough there), and `V`
`C¹` at the points of `Ω`.  The
stability corollaries also need forward completeness, hence existence of solutions: there `f` is
Lipschitz on a neighbourhood of the sublevel set (Barbashin) or of `C` (Krasovskii), and `E` is
finite-dimensional, so that solutions exist near every point and continue while they stay in a
compact set (`isForwardCompleteOn_of_mapsTo_isCompact`).  A neighbourhood is needed:
forward invariance only constrains the solutions that exist, and a field tame on a set but wild
outside it may have no solution through a boundary point.  With `f` continuous, the
(Carathéodory) trajectories are exactly the classical solutions
(`isTrajectoryOn_iff_isIntegralCurveOn`).

Invariance of `ω(φ)` is proved in the *forward* direction only.  Khalil's limit set is the
largest invariant subset of `{x ∈ Ω | ∇V(x) · f(x) = 0}`; here it is the largest *forward*
invariant subset, the union `⋃₀` of all of them, which may be larger.  The stability corollaries
ask `{x_eq}` to contain every forward invariant subset, a correspondingly stronger hypothesis.
-/

@[expose] public section

open Filter Set Topology Metric
open scoped Pointwise

namespace ContinuousSystem

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Complete

variable [CompleteSpace E]

/-! ## Trajectories in a forward invariant set -/

/-- A trajectory on `[t₀, ∞)` that starts in a forward invariant `Ω` stays in `Ω`: apply the
invariance to the segment `[t₀, t]`. -/
private lemma mem_of_isForwardInvariant {s : ContinuousSystem E Unit Y} {Ω : Set E}
    (hΩ : s.IsForwardInvariant (fun _ => ()) Ω) {t₀ : ℝ} {φ : ℝ → E}
    (hφ : s.IsTrajectoryOn (fun _ => ()) φ (Ici t₀)) (hφ₀ : φ t₀ ∈ Ω) : ∀ t ≥ t₀, φ t ∈ Ω :=
  fun t ht => hΩ t₀ t φ (hφ.mono Icc_subset_Ici_self) hφ₀ t ⟨ht, le_rfl⟩

/-! ## The ω-limit set of a trajectory -/

open scoped LogNorm in
/-- **The ω-limit set of a trajectory is forward invariant**, for a time-invariant system whose
field has a one-sided Lipschitz bound `osL f ≤ K` on a closed forward invariant `Ω` containing
the trajectory; for instance, `f` Lipschitz on `Ω` with constant `K`.

The hypotheses are asked on `Ω` only: both trajectories that the proof compares stay in `Ω`, the
first by assumption and the second because `ω(φ) ⊆ Ω` and `Ω` is forward invariant.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), the lemma on positive limit sets. -/
@[blueprint "lem:continuousSystem-isForwardInvariant-omegaLimitSet"
  (title := "The $\\omega$-limit set is forward invariant")
  (latexEnv := "lemma")
  (statement := /-- Let $\dot x = f(x)$, let $\Omega$ be closed and forward invariant
    (\cref{def:continuousSystem-isForwardInvariant}) with
    $\operatorname{osL}(f) \le K$ on $\Omega$ (\cref{def:oneSidedLipschitz}) for some
    $K \in \mathbb{R}$, and let $\varphi$ be a trajectory on $[t_0, \infty)$ with
    $\varphi(t_0) \in \Omega$.  Then its $\omega$-limit set $\omega(\varphi)$
    (\cref{def:omegaLimitSet}) is forward invariant.

    The bound holds with $K = \ell$ when $f$ is $\ell$-Lipschitz on $\Omega$
    (\cref{ctds:eq:osLip:product}).  Neither boundedness of $\varphi$ nor compactness of
    $\Omega$ is needed; those hypotheses of Khalil's lemma are what make $\omega(\varphi)$
    nonempty and compact, not what make it invariant.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), the lemma on positive limit
    sets. -/)
  (proof := /-- The trajectory stays in $\Omega$, which is closed, so $\omega(\varphi) \subseteq
    \Omega$ (\cref{lem:omegaLimitSet-subset-of-eventually-mem}).  Let $\psi$ be a trajectory on
    $[a, b]$ with $p = \psi(a) \in \omega(\varphi)$; it stays in $\Omega$ by invariance.  Fix
    $t \in [a, b]$.  Given $\varepsilon > 0$, put $M = e^{|K|(b - a)}$ and pick, by the
    definition of the $\omega$-limit set, arbitrarily large $r$ with
    $\|\varphi(r) - p\| < \varepsilon / M$.  The equation does not depend on time, so the
    time-shifted curve $u(\cdot) = \varphi(\cdot + r - a)$ is a trajectory on $[a, b]$
    (\cref{lem:continuousSystem-isTrajectoryOn-comp-add}) with $u(a) = \varphi(r)$, and it lies
    in $\Omega$.  The system is infinitesimally contracting with rate $-K$ on $\Omega$
    (\cref{def:continuousSystem-isInfinitesimallyContractingOn}), so the contraction bound
    (\cref{thm:continuousSystem-isInfinitesimallyContractingOn-isContractingOn}) gives
    \[
      \|\varphi(r + t - a) - \psi(t)\| = \|u(t) - \psi(t)\|
        \le e^{K(t - a)} \|\varphi(r) - p\| < \varepsilon .
    \]
    Since $r$ may be taken arbitrarily large, so may $r + t - a$; hence $\varphi$ is frequently
    within $\varepsilon$ of $\psi(t)$, i.e. $\psi(t) \in \omega(\varphi)$.

    Khalil argues instead with the flow map and the semigroup identity, which presumes a
    globally defined flow; comparing the two solutions directly needs only the distance
    estimate between solutions. -/)]
theorem isForwardInvariant_omegaLimitSet {s : ContinuousSystem E Unit Y} {f : E → E}
    (hF : ∀ t x, s.F t x () = f x) {K : ℝ} {Ω : Set E} (hf : osL f on Ω ≤ (K : EReal))
    (hΩ : IsClosed Ω) (hΩ_inv : s.IsForwardInvariant (fun _ => ()) Ω) {t₀ : ℝ} {φ : ℝ → E}
    (hφ : s.IsTrajectoryOn (fun _ => ()) φ (Ici t₀)) (hφ₀ : φ t₀ ∈ Ω) :
    s.IsForwardInvariant (fun _ => ()) (omegaLimitSet φ) := by
  have h_in := mem_of_isForwardInvariant hΩ_inv hφ hφ₀
  -- `osL f ≤ K` on `Ω`: the system is infinitesimally contracting with rate `-K` on `Ω`
  have hcontr : s.IsContractingOn (fun _ => ()) Ω (fun x y => ‖x - y‖) (-K) :=
    IsInfinitesimallyContractingOn.isContractingOn
      (.of_forall fun t => by
        simpa [show s.vectorField (fun _ => ()) t = f from funext (hF t)] using hf)
  intro a b ψ hψ hψa t ht
  -- `ψ` starts in `ω(φ) ⊆ Ω`, so it stays in `Ω`.
  have hψΩ := hΩ_inv a b ψ hψ
    (omegaLimitSet_subset_of_eventually_mem hΩ ((eventually_ge_atTop t₀).mono h_in) hψa)
  rw [mem_omegaLimitSet_iff] at hψa ⊢
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  -- Shrink `ε` by the worst-case amplification over the whole segment.
  set M : ℝ := Real.exp (|K| * (b - a))
  have hM : 0 < M := Real.exp_pos _
  have h_freq := hψa (ball (ψ a) (ε / M)) (ball_mem_nhds _ (div_pos hε hM))
  rw [frequently_atTop] at h_freq ⊢
  intro T
  obtain ⟨r, hr_ge, hr⟩ := h_freq (max T t₀)
  have hr₀ : t₀ ≤ r := (le_max_right T t₀).trans hr_ge
  -- The trajectory restarted at time `r`, re-anchored to `a`.
  have hu : s.IsTrajectoryOn (fun _ => ()) (fun σ => φ (σ + (r - a))) (Icc a b) :=
    hφ.comp_add_of_mapsTo (fun t t' => funext fun x => funext fun _ => by rw [hF, hF]) (r - a)
      fun σ hσ => mem_Ici.2 (by linarith [hσ.1])
  refine ⟨t + (r - a), by linarith [(le_max_left T t₀).trans hr_ge, ht.1], hball ?_⟩
  rw [mem_ball, dist_eq_norm] at hr ⊢
  calc ‖φ (t + (r - a)) - ψ t‖
      ≤ Real.exp (K * (t - a)) * ‖φ r - ψ a‖ := by
        rcases ht.1.eq_or_lt with rfl | hat
        · simp
        · simpa [show a + (r - a) = r by ring] using hcontr a b (hat.trans_le ht.2) _ ψ hu hψ
            (fun σ hσ => h_in _ (by linarith [hσ.1])) hψΩ t ht
    _ ≤ M * ‖φ r - ψ a‖ := by
        gcongr
        -- `K (t - a) ≤ |K| (t - a) ≤ |K| (b - a)`
        exact Real.exp_le_exp.2
          ((mul_le_mul_of_nonneg_right (le_abs_self K) (sub_nonneg.2 ht.1)).trans
            (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) (abs_nonneg K)))
    _ < M * (ε / M) := by gcongr
    _ = ε := mul_div_cancel₀ ε hM.ne'

/-- **The closure of a trajectory is forward invariant**, for a time-invariant system whose field
is locally Lipschitz on a forward invariant `W`, when the trajectory stays in a compact `K ⊆ W`.

One argument covers the points of the trajectory and its limit points: a solution from a point
of the closure is the limit of time-shifts of the trajectory, by Grönwall on a compact subset
of `W` holding both. -/
@[blueprint "lem:continuousSystem-isForwardInvariant-closure-image"
  (title := "The closure of a trajectory is forward invariant")
  (latexEnv := "lemma")
  (statement := /-- Let $\dot x = f(x)$, let $W$ be forward invariant
    (\cref{def:continuousSystem-isForwardInvariant}) with $f$ locally Lipschitz on $W$, and let
    $K \subseteq W$ be compact.  If $x$ is a trajectory on $[t_0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}) with $x(t) \in K$ for all $t \ge t_0$, then the
    closure $\overline{\{x(t) : t \ge t_0\}}$ of the trajectory is forward invariant. -/)
  (proof := /-- The closure lies in the closed set $K \subseteq W$.  Let $\psi$ be a trajectory on
    $[a, b]$ starting at a point $p$ of the closure; it stays in $W$ by invariance.  The set
    $S = K \cup \psi([a, b])$ is compact, $\psi$ being continuous, and lies in $W$, so $f$ is
    Lipschitz on $S$, with some constant $L$, as a function locally Lipschitz on a compact set.
    Write $p = \lim_k x(\tau_k)$ with $\tau_k \ge t_0$.  The equation does not depend on time, so
    the shifted curves $u_k(\sigma) = x(\sigma + \tau_k - a)$ are trajectories on $[a, b]$
    (\cref{lem:continuousSystem-isTrajectoryOn-comp-add}) with $u_k(a) = x(\tau_k)$, and they stay
    in $K \subseteq S$.  Grönwall on $S$
    (\cref{thm:continuousSystem-isTrajectoryOn-dist-le-mul-exp}) gives, for $t \in [a, b]$,
    \[
      \|x(t + \tau_k - a) - \psi(t)\| \le \|x(\tau_k) - p\|\, e^{L(t - a)} \to 0 ,
    \]
    and $t + \tau_k - a \ge t_0$, so $\psi(t)$ is a limit of points of the trajectory: it lies in
    the closure. -/)]
theorem isForwardInvariant_closure_image {s : ContinuousSystem E Unit Y} {f : E → E}
    (hF : ∀ t x, s.F t x () = f x)
    {W K : Set E}
    (hf : LocallyLipschitzOn W f)
    (hW_inv : s.IsForwardInvariant (fun _ => ()) W)
    (hK : IsCompact K)
    (hKW : K ⊆ W)
    {t₀ : ℝ} {x : ℝ → E}
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici t₀))
    (hxK : ∀ t ≥ t₀, x t ∈ K) :
    s.IsForwardInvariant (fun _ => ()) (closure (x '' Ici t₀)) := by
  have hv : s.vectorField (fun _ => ()) = fun _ x => f x := funext fun t => funext fun x => hF t x
  intro a b ψ hψ hψa t ht
  -- `ψ` starts in the closure, which lies in the closed `K ⊆ W`, so it stays in `W`.
  have hψW := hW_inv a b ψ hψ
    (hKW (closure_minimal (image_subset_iff.2 fun t ht => hxK t ht) hK.isClosed hψa))
  -- `f` is Lipschitz on the compact set `S = K ∪ ψ([a, b]) ⊆ W`.
  obtain ⟨L, hL⟩ := (hf.mono (union_subset hKW (image_subset_iff.2 hψW))
    ).exists_lipschitzOnWith_of_compact
    (hK.union (isCompact_Icc.image_of_continuousOn (hψ.continuousOn ordConnected_Icc)))
  -- `ψ(a) = lim x(τ_k)` with `τ_k ≥ t₀`.
  obtain ⟨y, hy, hy_lim⟩ := mem_closure_iff_seq_limit.1 hψa
  choose τ hτ₀ hxτ using hy
  obtain rfl : y = fun k => x (τ k) := (funext hxτ).symm
  -- Grönwall on `S` against the trajectory restarted at time `τ_k`, re-anchored to `a`; it stays
  -- in `K ⊆ S`.
  have h_cmp k : dist (x (t + (τ k - a))) (ψ t) ≤
      dist (x (τ k)) (ψ a) * Real.exp (L * (t - a)) := by
    -- The equation does not depend on time, so the shifted curve is a trajectory.
    have hu : s.IsTrajectoryOn (fun _ => ()) (fun σ => x (σ + (τ k - a))) (Icc a b) :=
      hx.comp_add_of_mapsTo (fun t t' => funext fun x => funext fun _ => by rw [hF, hF])
        (τ k - a) fun σ hσ => mem_Ici.2 (by linarith [hσ.1, mem_Ici.1 (hτ₀ k)])
    simpa only [show a + (τ k - a) = τ k by ring] using hu.dist_le_mul_exp hψ
      (by rw [hv]; exact fun _ _ => hL)
      (fun σ hσ => Or.inl (hxK (σ + (τ k - a)) (by linarith [hσ.1, mem_Ici.1 (hτ₀ k)])))
      (fun σ hσ => Or.inr (mem_image_of_mem ψ hσ)) t ht
  -- The bound `‖x(τ_k) - ψ(a)‖ e^{L(t - a)}` tends to `0` and `t + τ_k - a ≥ t₀`: `ψ(t)` is a
  -- limit of points of the trajectory.
  refine mem_closure_of_tendsto (f := fun k => x (t + (τ k - a))) (b := atTop)
    (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) h_cmp ?_))
    (.of_forall fun k => mem_image_of_mem x (by
      simp only [mem_Ici]; linarith [ht.1, mem_Ici.1 (hτ₀ k)]))
  simpa using (tendsto_iff_dist_tendsto_zero.1 hy_lim).mul_const (Real.exp (L * (t - a)))

/-- **`V` converges along a trajectory in a compact set where `∇V · f ≤ 0`.**  If a trajectory on
`[t₀, ∞)` stays in a compact `Ω`, at every point of which `V` is `C¹` with `∇V · f ≤ 0`, then
`V(φ(t))` is nonincreasing and bounded below, so it converges, to a limit at most `V(φ(t₀))`. -/
@[blueprint "lem:continuousSystem-exists-tendsto-comp-of-fderiv-nonpos"
  (title := "$V$ converges along a trajectory where $\\dot V \\le 0$")
  (latexEnv := "lemma")
  (statement := /-- Let $\dot x = f(x)$, let $\Omega$ be compact, and let $V$ be $C^1$ at every
    point of $\Omega$ with $\nabla V \cdot f \le 0$ on $\Omega$.  If $\varphi$ is a trajectory on
    $[t_0, \infty)$ (\cref{def:continuousSystem-isTrajectoryOn}) with $\varphi(t) \in \Omega$ for
    all $t \ge t_0$, then $V(\varphi(t)) \to L$ as $t \to \infty$ for some
    $L \le V(\varphi(t_0))$. -/)
  (proof := /-- $V(\varphi(t))$ is nonincreasing on $[t_0, \infty)$
    (\cref{lem:continuousSystem-isTrajectoryOn-antitoneOn-of-fderiv-nonpos}; a function $C^1$ at
    the points of $\Omega$ is locally Lipschitz on $\Omega$) and bounded below, $V$ being
    continuous on the compact $\Omega$.  So it converges
    (\cref{lem:antitoneOn-exists-tendsto-atTop}), to a limit at most its value at $t_0$. -/)]
theorem exists_tendsto_comp_of_fderiv_nonpos {s : ContinuousSystem E Unit Y} {f : E → E}
    (hF : ∀ t x, s.F t x () = f x)
    {Ω : Set E}
    {V : E → ℝ}
    (hV_c1 : ∀ x ∈ Ω, ContDiffAt ℝ 1 V x)
    (hΩ : IsCompact Ω)
    (h_nonpos : ∀ x ∈ Ω, fderiv ℝ V x (f x) ≤ 0)
    {t₀ : ℝ}
    {φ : ℝ → E}
    (hφ : s.IsTrajectoryOn (fun _ => ()) φ (Ici t₀))
    (h_in : ∀ t ≥ t₀, φ t ∈ Ω) :
    ∃ L ≤ V (φ t₀), Tendsto (fun t => V (φ t)) atTop (𝓝 L) := by
  -- `V(φ(t))` is nonincreasing on `[t₀, ∞)`
  have hanti : AntitoneOn (fun t => V (φ t)) (Ici t₀) := fun a ha b _ hab =>
    (hφ.mono (J := Icc a b) fun _ hσ => ha.trans hσ.1).antitoneOn_of_fderiv_nonpos
      (locallyLipschitzOn_of_contDiffAt hV_c1) (fun t ht => h_in t (ha.trans ht.1))
      (.of_forall fun t ht => (hV_c1 _ (h_in t (ha.trans ht.1.le))).differentiableAt one_ne_zero)
      (.of_forall fun t ht =>
        (congrArg _ (hF t _)).trans_le (h_nonpos _ (h_in t (ha.trans ht.1.le))))
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  -- bounded below, `V` being continuous on the compact `Ω`
  obtain ⟨L, hL⟩ := hanti.exists_tendsto_atTop
    ((hΩ.bddBelow_image fun x hx => (hV_c1 x hx).continuousAt.continuousWithinAt).mono
      (image_comp V φ _ ▸ image_mono (image_subset_iff.2 h_in)))
  exact ⟨L, le_of_tendsto hL ((eventually_ge_atTop t₀).mono fun t ht =>
    hanti self_mem_Ici ht ht), hL⟩

/-- **`∇V · f = 0` on the ω-limit set.**  Along the trajectory `V` is nonincreasing and bounded
below, so it converges.  If `∇V · f < 0` at an ω-limit point `y`, it stays below some `-η < 0`
near `y`.  The trajectory comes back near `y` at arbitrarily large times and, moving at bounded
speed, stays near `y` for a fixed time `τ`, over which `V` drops by at least `η τ`: this
contradicts the convergence of `V` along the trajectory.

The hypotheses on `f` and `V` are asked on `Ω` only, the compact set the trajectory lives in.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), proof of LaSalle's theorem. -/
@[blueprint "lem:continuousSystem-fderiv-apply-eq-zero-of-mem-omegaLimitSet"
  (title := "$\\dot V$ vanishes on the $\\omega$-limit set")
  (latexEnv := "lemma")
  (statement := /-- Let $\dot x = f(x)$, let $\Omega$ be compact and forward invariant with $f$
    Lipschitz on $\Omega$, let $V$ be $C^1$ at every point of $\Omega$ with
    $\nabla V \cdot f \le 0$ on $\Omega$, and let $\varphi$ be a trajectory on $[t_0, \infty)$
    with $\varphi(t_0) \in \Omega$.  Then $\nabla V(y) \cdot f(y) = 0$ for every
    $y \in \omega(\varphi)$.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), proof of LaSalle's theorem. -/)
  (proof := /-- The trajectory stays in $\Omega$ by invariance, so $V(\varphi(t))$ converges
    (\cref{lem:continuousSystem-exists-tendsto-comp-of-fderiv-nonpos}).  Let
    $y \in \omega(\varphi)$; it lies in $\Omega$, which is closed
    (\cref{lem:omegaLimitSet-subset-of-eventually-mem}), so $\nabla V(y) \cdot f(y) \le 0$.
    Suppose $\nabla V(y) \cdot f(y) = -2\eta < 0$.  The map $x \mapsto \nabla V(x) \cdot f(x)$
    is continuous on $\Omega$ at $y$, so it is below $-\eta$ on the points of $\Omega$ within some
    $\rho$ of $y$.  On $\Omega$, $\|f\| \le M$, so the trajectory moves at speed at most $M$
    (\cref{lem:continuousSystem-isTrajectoryOn-norm-sub-le}); with $\tau > 0$ and
    $M \tau < \rho / 2$, a time $r$ with $\|\varphi(r) - y\| < \rho / 2$ gives
    $\|\varphi(t) - y\| < \rho$ on $[r, r + \tau]$, hence
    $V(\varphi(r + \tau)) - V(\varphi(r)) \le -\eta \tau$
    (\cref{lem:continuousSystem-isTrajectoryOn-sub-le-integral-of-fderiv-le}).  Such $r$ exist
    arbitrarily late, while $V(\varphi(r)) - V(\varphi(r + \tau)) \to 0$ since $V \circ \varphi$
    converges: a contradiction.

    Khalil argues through the solution starting at $y$, which stays in $\omega(\varphi)$ where
    $V$ is constant.  That solution need not exist when $f$ is only Lipschitz on $\Omega$, and the
    direct argument avoids it. -/)]
theorem fderiv_apply_eq_zero_of_mem_omegaLimitSet {s : ContinuousSystem E Unit Y} {f : E → E}
    (hF : ∀ t x, s.F t x () = f x) {K : NNReal} {Ω : Set E} (hf : LipschitzOnWith K f Ω)
    {V : E → ℝ} (hV_c1 : ∀ x ∈ Ω, ContDiffAt ℝ 1 V x) (hΩ : IsCompact Ω)
    (hΩ_inv : s.IsForwardInvariant (fun _ => ()) Ω) (h_nonpos : ∀ x ∈ Ω, fderiv ℝ V x (f x) ≤ 0)
    {t₀ : ℝ} {φ : ℝ → E} (hφ : s.IsTrajectoryOn (fun _ => ()) φ (Ici t₀)) (hφ₀ : φ t₀ ∈ Ω) :
    ∀ y ∈ omegaLimitSet φ, fderiv ℝ V y (f y) = 0 := by
  have hv : s.vectorField (fun _ => ()) = fun _ x => f x := funext fun t => funext fun x => hF t x
  have h_in := mem_of_isForwardInvariant hΩ_inv hφ hφ₀
  have hV_lip : LocallyLipschitzOn Ω V := locallyLipschitzOn_of_contDiffAt hV_c1
  -- `V(φ(t)) → L`
  obtain ⟨L, -, hL⟩ := exists_tendsto_comp_of_fderiv_nonpos hF hV_c1 hΩ h_nonpos hφ h_in
  intro y hy
  have hyΩ : y ∈ Ω :=
    omegaLimitSet_subset_of_eventually_mem hΩ.isClosed ((eventually_ge_atTop t₀).mono h_in) hy
  refine le_antisymm (h_nonpos y hyΩ) (not_lt.1 fun h_neg => ?_)
  -- Near `y` in `Ω`, `∇V · f < -η`.
  obtain ⟨η, hη, hη_eq⟩ : ∃ η > 0, fderiv ℝ V y (f y) = -2 * η :=
    ⟨-fderiv ℝ V y (f y) / 2, by linarith, by ring⟩
  obtain ⟨ρ, hρ, h_near⟩ := Metric.continuousWithinAt_iff.1
    (((hV_c1 y hyΩ).continuousAt_fderiv one_ne_zero).continuousWithinAt.clm_apply
      (hf.continuousOn y hyΩ)) η hη
  -- `φ` moves at speed at most `M` in `Ω`; over a time `τ` it moves less than `ρ / 2`.
  obtain ⟨M, hM⟩ := hΩ.exists_bound_of_continuousOn hf.continuousOn
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM y hyΩ)
  obtain ⟨τ, hτ, hMτ⟩ : ∃ τ > 0, M * τ < ρ / 2 :=
    ⟨ρ / (2 * (M + 1)), by positivity, by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]; nlinarith⟩
  -- `V(φ(r)) - V(φ(r + τ)) → 0`; take such an `r` with `φ(r)` within `ρ / 2` of `y`.
  have h_diff : Tendsto (fun r => V (φ r) - V (φ (r + τ))) atTop (𝓝 0) := by
    simpa using hL.sub (hL.comp (tendsto_atTop_add_const_right _ τ tendsto_id))
  obtain ⟨r, hr_near, hr₀, hr_small⟩ :=
    ((mem_omegaLimitSet_iff.1 hy _ (ball_mem_nhds y (half_pos hρ))).and_eventually
      ((eventually_ge_atTop t₀).and (h_diff.eventually (gt_mem_nhds (by positivity :
        (0 : ℝ) < η * τ))))).exists
  have h_seg : s.IsTrajectoryOn (fun _ => ()) φ (Icc r (r + τ)) :=
    hφ.mono fun σ hσ => hr₀.trans hσ.1
  have h_close : ∀ σ ∈ Icc r (r + τ), dist (φ σ) y < ρ := fun σ hσ => by
    have h_mv := h_seg.norm_sub_le hσ.1 (Icc_subset_Icc le_rfl hσ.2) (B := M)
      fun σ' hσ' => by rw [hv]; exact hM _ (h_in _ (hr₀.trans hσ'.1))
    calc dist (φ σ) y ≤ dist (φ σ) (φ r) + dist (φ r) y := dist_triangle _ _ _
      _ < ρ / 2 + ρ / 2 := by
          refine add_lt_add_of_le_of_lt ?_ (mem_ball.1 hr_near)
          rw [dist_eq_norm]
          nlinarith [hσ.2]
      _ = ρ := add_halves ρ
  -- Over `[r, r + τ]`, `V` drops by at least `η τ`.
  have h_drop := h_seg.sub_le_integral_of_fderiv_le (by linarith) hV_lip
    (fun σ hσ => h_in σ (hr₀.trans hσ.1))
    (.of_forall fun σ hσ => (hV_c1 _ (h_in σ (hr₀.trans hσ.1.le))).differentiableAt one_ne_zero)
    (h := fun _ => -η) intervalIntegrable_const (.of_forall fun σ hσ => by
      have h := h_near (h_in σ (hr₀.trans hσ.1.le)) (h_close σ (Ioo_subset_Icc_self hσ))
      rw [Real.dist_eq, hη_eq] at h
      rw [hv]
      linarith [(abs_lt.1 h).2])
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h_drop
  linarith

/-! ## LaSalle's invariance principle -/

open scoped LogNorm in
/-- **LaSalle's invariance principle.**  Let `Ω` be compact and forward invariant for the
time-invariant system `ẋ = f(x)`, `f` Lipschitz on `Ω`, and `V` a function `C¹` at the points of
`Ω` with `∇V · f ≤ 0` on `Ω`.  Every trajectory starting in `Ω` approaches, for some level `b`,
the largest forward invariant subset of `{x ∈ Ω | ∇V(x) · f(x) = 0} ∩ V⁻¹(b)`, which is the union
of all its forward invariant subsets; hence also every set containing it (`nhdsSet_mono`).

Reference: Khalil, *Nonlinear Systems* (3rd ed.), LaSalle's theorem. -/
@[blueprint "thm:continuousSystem-lasalle-invariance-principle"
  (title := "LaSalle's invariance principle")
  (statement := /-- Let $\dot x = f(x)$, let $\Omega$ be compact and forward invariant
    (\cref{def:continuousSystem-isForwardInvariant}) with $f$ Lipschitz on $\Omega$, and let $V$
    be $C^1$ at every point of $\Omega$ with $\nabla V \cdot f \le 0$ on $\Omega$.  Then for every
    trajectory $\varphi$ on $[t_0, \infty)$ with $\varphi(t_0) \in \Omega$ there is
    $b \in \mathbb{R}$ such that $\varphi$ approaches the largest forward invariant set $L_b$
    contained in
    \[
      \{x \in \Omega : \nabla V(x) \cdot f(x) = 0\} \cap V^{-1}(b),
    \]
    that is, the union of all forward invariant subsets of that set: $\varphi(t)$ is eventually
    in every neighbourhood of $L_b$.

    Khalil's limit set is the largest \emph{invariant} subset of
    $\{x \in \Omega : \nabla V(x) \cdot f(x) = 0\}$.  Here $L_b$ is the largest \emph{forward}
    invariant one, which may be larger: backward invariance of $\omega(\varphi)$ would need
    solutions through its points to extend backwards in time.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), LaSalle's theorem. -/)
  (proof := /-- The trajectory stays in $\Omega$ by invariance, so $V(\varphi(t))$ converges to
    some $b$ (\cref{lem:continuousSystem-exists-tendsto-comp-of-fderiv-nonpos}).  The
    $\omega$-limit set lies in $\Omega$, which is closed
    (\cref{lem:omegaLimitSet-subset-of-eventually-mem}); $\nabla V \cdot f$ vanishes on it
    (\cref{lem:continuousSystem-fderiv-apply-eq-zero-of-mem-omegaLimitSet}); and $V = b$ on it,
    $V$ being continuous at the points of $\Omega$
    (\cref{lem:eq-of-tendsto-of-mem-omegaLimitSet}).  So
    $\omega(\varphi) \subseteq \{x \in \Omega : \nabla V(x) \cdot f(x) = 0\} \cap V^{-1}(b)$.  It
    is forward invariant (\cref{lem:continuousSystem-isForwardInvariant-omegaLimitSet}), so
    $\omega(\varphi) \subseteq L_b$.  A trajectory confined to a compact set converges to every
    set containing its $\omega$-limit set (\cref{lem:tendsto-nhdsSet-of-omegaLimitSet-subset}). -/)]
theorem lasalle_invariance_principle {s : ContinuousSystem E Unit Y} {f : E → E}
    (hF : ∀ t x, s.F t x () = f x)
    {K : NNReal}
    {Ω : Set E}
    (hf : LipschitzOnWith K f Ω)
    {V : E → ℝ}
    (hV_c1 : ∀ x ∈ Ω, ContDiffAt ℝ 1 V x)
    (hΩ : IsCompact Ω)
    (hΩ_inv : s.IsForwardInvariant (fun _ => ()) Ω)
    (h_nonpos : ∀ x ∈ Ω, fderiv ℝ V x (f x) ≤ 0)
    {t₀ : ℝ}
    {φ : ℝ → E}
    (hφ : s.IsTrajectoryOn (fun _ => ()) φ (Ici t₀))
    (hφ₀ : φ t₀ ∈ Ω) :
    ∃ b : ℝ, Tendsto φ atTop
      (𝓝ˢ (⋃₀ {N | N ⊆ {x ∈ Ω | fderiv ℝ V x (f x) = 0} ∩ V ⁻¹' {b} ∧
        s.IsForwardInvariant (fun _ => ()) N})) := by
  have h_in := mem_of_isForwardInvariant hΩ_inv hφ hφ₀
  -- `V(φ(t)) → b`
  obtain ⟨b, -, hb⟩ := exists_tendsto_comp_of_fderiv_nonpos hF hV_c1 hΩ h_nonpos hφ h_in
  have h_ev : ∀ᶠ t in atTop, φ t ∈ Ω := (eventually_ge_atTop t₀).mono h_in
  -- a field Lipschitz on `Ω` with constant `K` has `osL f ≤ K` on `Ω`
  refine ⟨b, tendsto_nhdsSet_of_omegaLimitSet_subset hΩ h_ev (subset_sUnion_of_mem ⟨?_,
    isForwardInvariant_omegaLimitSet hF (hf.oneSidedLipschitz_le (RegularPairing.ofNorm E))
      hΩ.isClosed hΩ_inv hφ hφ₀⟩)⟩
  -- On `ω(φ) ⊆ Ω`, `∇V · f = 0`, and `V = b` since `V` is continuous there.
  intro y hy
  have hyΩ : y ∈ Ω := omegaLimitSet_subset_of_eventually_mem hΩ.isClosed h_ev hy
  exact ⟨⟨hyΩ, fderiv_apply_eq_zero_of_mem_omegaLimitSet hF hf hV_c1 hΩ hΩ_inv h_nonpos hφ hφ₀
    y hy⟩, eq_of_tendsto_of_mem_omegaLimitSet (hV_c1 y hyΩ).continuousAt hb hy⟩

end Complete

/-! ## The theorems of Barbashin and Krasovskii -/

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- **Forward completeness from a compact forward invariant set.**  If the field of a
time-invariant system is Lipschitz on a neighbourhood of a compact forward invariant `Ω`, every
solution segment starting in `Ω` extends to `[t₀, ∞)`.

A neighbourhood is needed, not `Ω` alone: forward invariance only constrains the solutions that
exist, and a field that is tame on `Ω` but wild outside it may have no solution through a boundary
point of `Ω` at all. -/
@[blueprint "lem:continuousSystem-isForwardCompleteOn-of-isCompact"
  (title := "Forward completeness from a compact forward invariant set")
  (latexEnv := "lemma")
  (statement := /-- Let $\dot x = f(x)$ on a finite-dimensional space, let $\Omega$ be compact and
    forward invariant (\cref{def:continuousSystem-isForwardInvariant}), and let $f$ be Lipschitz
    on a neighbourhood of $\Omega$.  Then the system is forward complete from $\Omega$ at every
    initial time (\cref{def:continuousSystem-isForwardCompleteOn}). -/)
  (proof := /-- A special case of
    \cref{thm:continuousSystem-isForwardCompleteOn-of-mapsTo-isCompact}: take for the open set
    the interior of the neighbourhood, on which $f$ is Lipschitz, and which contains $\Omega$;
    take $K = S = \Omega$.  A trajectory segment starting in $\Omega$ stays in $\Omega$, by
    invariance. -/)]
theorem isForwardCompleteOn_of_isCompact {s : ContinuousSystem E Unit Y} {f : E → E}
    (hF : ∀ t x, s.F t x () = f x) {Ω D : Set E} (hΩ : IsCompact Ω)
    (hΩ_inv : s.IsForwardInvariant (fun _ => ()) Ω) (hD : D ∈ 𝓝ˢ Ω) {K : NNReal}
    (hf : LipschitzOnWith K f D) (t₀ : ℝ) : s.IsForwardCompleteOn (fun _ => ()) t₀ Ω :=
  -- the continuation lemma, with the open set `interior D ⊇ Ω` and `S = K = Ω`
  isForwardCompleteOn_of_mapsTo_isCompact hF isOpen_interior
    (fun _ _ => ⟨K, interior D, self_mem_nhdsWithin, hf.mono interior_subset⟩) hΩ
    (subset_interior_iff_mem_nhdsSet.2 hD) subset_rfl
    fun t₁ x hx hx₀ _ => hΩ_inv t₀ t₁ x hx hx₀

/-- The trajectory converges to `x_eq` once LaSalle's principle applies on `{x ∈ C | V x ≤ c}`
and `{x_eq}` contains every forward invariant subset of it on which `∇V · f` vanishes. -/
private lemma tendsto_equilibrium_of_lasalle {s : ContinuousSystem E Unit Y} {f : E → E}
    {C : Set E} {V : E → ℝ} {x_eq : E} {c b : ℝ}
    (hE : ∀ N ⊆ {x ∈ C | V x ≤ c ∧ fderiv ℝ V x (f x) = 0}, s.IsForwardInvariant (fun _ => ()) N →
      N ⊆ {x_eq}) {φ : ℝ → E}
    (h_lim : Tendsto φ atTop
      (𝓝ˢ (⋃₀ {N | N ⊆ {x ∈ {x ∈ C | V x ≤ c} | fderiv ℝ V x (f x) = 0} ∩ V ⁻¹' {b} ∧
        s.IsForwardInvariant (fun _ => ()) N}))) :
    Tendsto φ atTop (𝓝 x_eq) := by
  rw [← nhdsSet_singleton]
  exact h_lim.mono_right (nhdsSet_mono (sUnion_subset fun N hN => hE N
    (fun y hy => ⟨(hN.1 hy).1.1.1, (hN.1 hy).1.1.2, (hN.1 hy).1.2⟩) hN.2))

/-- **Barbashin's theorem relative to `C`**: local asymptotic stability by LaSalle.  Some sublevel
set `Ω_c = {x ∈ C | V x ≤ c}` with `c > 0` is compact and forward invariant; `V` is `C¹`,
positive definite and nonincreasing along `f` on `Ω_c`; `f` is Lipschitz on a neighbourhood of
`Ω_c`; and `{x_eq}` contains every forward invariant subset of `Ω_c` on which `∇V · f` vanishes.

Every hypothesis lives on `Ω_c`, apart from the neighbourhood on which `f` is Lipschitz, which
gives existence of solutions.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), the first corollary of LaSalle's
theorem. -/
@[blueprint "thm:continuousSystem-locallyAsymptoticallyStableOn-of-lasalle"
  (title := "Barbashin's theorem, relative to a set")
  (statement := /-- Let $\dot x = f(x)$ on a finite-dimensional space, $C$ a set containing
    $x_{\mathrm{eq}}$, and $c > 0$ such that the sublevel set
    $\Omega_c = \{x \in C : V(x) \le c\}$ is compact and forward invariant
    (\cref{def:continuousSystem-isForwardInvariant}).  Let $f$ be Lipschitz on a neighbourhood of
    $\Omega_c$, and $V$ be $C^1$ at every point of $\Omega_c$, positive definite on $\Omega_c$
    (\cref{def:isPositiveDefiniteOn}) with $\nabla V \cdot f \le 0$ on $\Omega_c$.  Suppose that
    $\{x_{\mathrm{eq}}\}$ contains every forward invariant subset of
    $\{x \in \Omega_c : \nabla V(x) \cdot f(x) = 0\}$.  Then $x_{\mathrm{eq}}$ is locally
    asymptotically stable relative to $C$
    (\cref{def:continuousSystem-locallyAsymptoticallyStableOn}).

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), the first corollary of
    LaSalle's theorem. -/)
  (proof := /-- $V$ is continuous at $x_{\mathrm{eq}}$ with $V(x_{\mathrm{eq}}) = 0 < c$, so
    the points of $C$ near $x_{\mathrm{eq}}$ lie in $\Omega_c$.  Stability: $V$ is a uniform
    Lyapunov function relative to $\Omega_c$
    (\cref{lem:continuousSystem-isUniformLyapunovFunction-of-timeInvariant-of-contDiffAt}), and
    $\Omega_c$ is closed and forward invariant, so $x_{\mathrm{eq}}$ is uniformly stable relative
    to $\Omega_c$ (\cref{thm:continuousSystem-isUniformLyapunovFunction-uniformlyStableOn}), hence
    stable relative to $C$.  Forward completeness from $\Omega_c$:
    \cref{lem:continuousSystem-isForwardCompleteOn-of-isCompact}.  Convergence: a trajectory
    starting in $C$ near $x_{\mathrm{eq}}$ starts in $\Omega_c$, and
    \cref{thm:continuousSystem-lasalle-invariance-principle} gives $b$ such that it approaches
    the union of the forward invariant subsets of
    $\{x \in \Omega_c : \nabla V(x) \cdot f(x) = 0\} \cap V^{-1}(b)$.  Each of them is a forward
    invariant subset of $\{x \in \Omega_c : \nabla V(x) \cdot f(x) = 0\}$, hence lies in
    $\{x_{\mathrm{eq}}\}$. -/)]
theorem locallyAsymptoticallyStableOn_of_lasalle {s : ContinuousSystem E Unit Y} {f : E → E}
    (hF : ∀ t x, s.F t x () = f x) {C : Set E} {V : E → ℝ} {x_eq : E} (hx_eq : x_eq ∈ C)
    {c : ℝ} (hc : 0 < c) {D : Set E} (hD : D ∈ 𝓝ˢ {x ∈ C | V x ≤ c}) {K : NNReal}
    (hf : LipschitzOnWith K f D) (hV_c1 : ∀ x ∈ {x ∈ C | V x ≤ c}, ContDiffAt ℝ 1 V x)
    (hV_pos : IsPositiveDefiniteOn V x_eq {x ∈ C | V x ≤ c})
    (h_nonpos : ∀ x ∈ {x ∈ C | V x ≤ c}, fderiv ℝ V x (f x) ≤ 0)
    (hΩ : IsCompact {x ∈ C | V x ≤ c})
    (hΩ_inv : s.IsForwardInvariant (fun _ => ()) {x ∈ C | V x ≤ c})
    (hE : ∀ N ⊆ {x ∈ C | V x ≤ c ∧ fderiv ℝ V x (f x) = 0}, s.IsForwardInvariant (fun _ => ()) N →
      N ⊆ {x_eq}) :
    s.LocallyAsymptoticallyStableOn C x_eq := by
  -- Near `x_eq`, the points of `C` lie in `Ω_c`, since `V < c` there.
  obtain ⟨δ, hδ, h_near⟩ := Metric.continuousAt_iff.mp
    (hV_c1 x_eq ⟨hx_eq, hV_pos.2.1 ▸ hc.le⟩).continuousAt c hc
  have h_mem : ∀ x ∈ C, ‖x - x_eq‖ < δ → x ∈ {x ∈ C | V x ≤ c} := fun x hx hxδ => by
    have h := h_near (show dist x x_eq < δ by rwa [dist_eq_norm])
    rw [Real.dist_eq, hV_pos.2.1, sub_zero] at h
    exact ⟨hx, (abs_lt.mp h).2.le⟩
  have h_us := (IsUniformLyapunovFunctionOn.of_timeInvariant_of_contDiffAt (s := s)
    self_mem_nhdsWithin hV_c1 hV_pos fun t _ x hx => by
      rw [hF]
      exact h_nonpos x hx).uniformlyStableOn hΩ_inv hΩ.isClosed
  have hS : {x ∈ C | V x ≤ c} ∈ 𝓝[C] x_eq :=
    Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, fun x hx => h_mem x hx.2 (mem_ball_iff_norm.1 hx.1)⟩
  have h_fc := isForwardCompleteOn_of_isCompact hF hΩ hΩ_inv hD hf
  refine ⟨(h_us.mono_of_mem_nhdsWithin hS).stableOn, fun t₀ _ => ⟨δ, hδ, fun t₁ x ht hx hx₀ =>
    h_fc t₀ t₁ x ht hx (h_mem _ hx₀.2 (mem_ball_iff_norm.1 hx₀.1)), fun x hx hxC hx₀ => ?_⟩⟩
  obtain ⟨b, h_lim⟩ := lasalle_invariance_principle hF (hf.mono (subset_of_mem_nhdsSet hD))
    hV_c1 hΩ hΩ_inv h_nonpos hx (h_mem _ hxC hx₀)
  exact tendsto_equilibrium_of_lasalle hE h_lim

/-- **Barbashin's theorem**: local asymptotic stability by LaSalle.  `V` is `C¹` and positive
definite on a neighbourhood `D` of `x_eq` with `∇V · f ≤ 0` there; some sublevel set
`{V ≤ c}` is contained in `D`, compact and forward invariant; and `{x_eq}` contains every
forward invariant subset of `{V ≤ c}` on which `∇V · f` vanishes.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), the first corollary of LaSalle's
theorem. -/
@[blueprint "thm:continuousSystem-locallyAsymptoticallyStable-of-lasalle"
  (title := "Barbashin's theorem")
  (statement := /-- Let $\dot x = f(x)$ on $\mathbb{R}^n$ with $f$ Lipschitz, and
    $V \in C^1$ positive definite on a neighbourhood $D$ of $x_{\mathrm{eq}}$
    (\cref{def:isPositiveDefiniteOn}) with $\nabla V \cdot f \le 0$ on $D$.  Suppose that for some
    $c > 0$ the sublevel set $\Omega_c = \{V \le c\}$ is contained in $D$, compact and forward
    invariant, and that $\{x_{\mathrm{eq}}\}$ contains every forward invariant subset of
    $\{x \in \Omega_c : \nabla V(x) \cdot f(x) = 0\}$.  Then $x_{\mathrm{eq}}$ is locally
    asymptotically stable (\cref{def:continuousSystem-locallyAsymptoticallyStable}).

    The hypothesis on $E$ is the one a user of LaSalle discharges: solve $\nabla V \cdot f = 0$
    and check that no solution can stay there but the equilibrium.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), the first corollary of
    LaSalle's theorem. -/)
  (proof := /-- The case $C = E$ of
    \cref{thm:continuousSystem-locallyAsymptoticallyStableOn-of-lasalle}. -/)]
theorem locallyAsymptoticallyStable_of_lasalle {s : ContinuousSystem E Unit Y}
    {f : E → E} (hF : ∀ t x, s.F t x () = f x) {K : NNReal} (hf : LipschitzWith K f)
    {V : E → ℝ} {x_eq : E} {D : Set E} (_hD : D ∈ 𝓝 x_eq) (hV_c1 : ContDiff ℝ 1 V)
    (hV_pos : IsPositiveDefiniteOn V x_eq D) (h_nonpos : ∀ x ∈ D, fderiv ℝ V x (f x) ≤ 0)
    {c : ℝ} (hc : 0 < c) (hΩ_sub : {x | V x ≤ c} ⊆ D) (hΩ : IsCompact {x | V x ≤ c})
    (hΩ_inv : s.IsForwardInvariant (fun _ => ()) {x | V x ≤ c})
    (hE : ∀ N ⊆ {x | V x ≤ c ∧ fderiv ℝ V x (f x) = 0}, s.IsForwardInvariant (fun _ => ()) N →
      N ⊆ {x_eq}) :
    s.LocallyAsymptoticallyStable x_eq :=
  locallyAsymptoticallyStableOn_of_lasalle hF (mem_univ x_eq) hc univ_mem hf.lipschitzOnWith
    (fun _ _ => hV_c1.contDiffAt) (hV_pos.mono fun x hx => hΩ_sub hx.2)
    (fun x hx => h_nonpos x (hΩ_sub hx.2)) (by rwa [sep_univ]) (by rwa [sep_univ])
    fun N hN => hE N fun x hx => (hN hx).2

/-- **Krasovskii's theorem relative to `C`**: global asymptotic stability by LaSalle.  `C` is
forward invariant and contains `x_eq`; `V` is `C¹`, positive definite and nonincreasing along `f`
on `C`, with compact sublevel sets `{x ∈ C | V x ≤ c}`; `f` is Lipschitz on a neighbourhood of
`C`; and for every `c`, `{x_eq}` contains every forward invariant subset of `{x ∈ C | V x ≤ c}`
on which `∇V · f` vanishes.

Lipschitz on `C` alone would not do: forward completeness from `C` needs solutions to exist, and
a field tame on `C` but wild outside it may have none through a boundary point of `C`.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), the second corollary of LaSalle's
theorem. -/
@[blueprint "thm:continuousSystem-globallyAsymptoticallyStableOn-of-lasalle"
  (title := "Krasovskii's theorem, relative to a set")
  (statement := /-- Let $\dot x = f(x)$ on a finite-dimensional space, $C$ a forward invariant
    set (\cref{def:continuousSystem-isForwardInvariant}) containing $x_{\mathrm{eq}}$, and $f$
    Lipschitz on a neighbourhood of $C$.  Let $V$ be $C^1$ at every point of $C$, positive
    definite on $C$ (\cref{def:isPositiveDefiniteOn}), with compact sublevel sets
    $\{x \in C : V(x) \le c\}$ and $\nabla V \cdot f \le 0$ on $C$.  Suppose that for every
    $c$, $\{x_{\mathrm{eq}}\}$ contains every forward invariant subset of
    $\{x \in C : V(x) \le c,\ \nabla V(x) \cdot f(x) = 0\}$.  Then $x_{\mathrm{eq}}$ is globally
    asymptotically stable relative to $C$
    (\cref{def:continuousSystem-globallyAsymptoticallyStableOn}).

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), the second corollary of
    LaSalle's theorem. -/)
  (proof := /-- Each sublevel set $\Omega_c = \{x \in C : V(x) \le c\}$ is compact and forward
    invariant: a trajectory starting in it stays in $C$, along which $V$ does not increase
    (\cref{lem:continuousSystem-isTrajectoryOn-antitoneOn-of-fderiv-nonpos}).  Stability: the
    stability half of \cref{thm:continuousSystem-locallyAsymptoticallyStableOn-of-lasalle} with
    $c = 1$.  Forward completeness from $C$: a trajectory starting at $x(t_0) \in C$ starts in
    $\Omega_{V(x(t_0))}$ (\cref{lem:continuousSystem-isForwardCompleteOn-of-isCompact}).
    Convergence: \cref{thm:continuousSystem-lasalle-invariance-principle} on
    $\Omega_{V(x(t_0))}$; as in Barbashin's theorem, the set it approaches lies in
    $\{x_{\mathrm{eq}}\}$. -/)]
theorem globallyAsymptoticallyStableOn_of_lasalle {s : ContinuousSystem E Unit Y} {f : E → E}
    (hF : ∀ t x, s.F t x () = f x) {C : Set E} (hC : s.IsForwardInvariant (fun _ => ()) C)
    {V : E → ℝ} {x_eq : E} (hx_eq : x_eq ∈ C) {D : Set E} (hD : D ∈ 𝓝ˢ C) {K : NNReal}
    (hf : LipschitzOnWith K f D) (hV_c1 : ∀ x ∈ C, ContDiffAt ℝ 1 V x)
    (hV_pos : IsPositiveDefiniteOn V x_eq C) (hV_sub : ∀ c, IsCompact {x ∈ C | V x ≤ c})
    (h_nonpos : ∀ x ∈ C, fderiv ℝ V x (f x) ≤ 0)
    (hE : ∀ c, ∀ N ⊆ {x ∈ C | V x ≤ c ∧ fderiv ℝ V x (f x) = 0},
      s.IsForwardInvariant (fun _ => ()) N → N ⊆ {x_eq}) :
    s.GloballyAsymptoticallyStableOn C x_eq := by
  -- Each sublevel set within `C` is forward invariant, since `V` does not increase along `C`.
  have hΩ_inv : ∀ c, s.IsForwardInvariant (fun _ => ()) {x ∈ C | V x ≤ c} :=
    fun c a b ξ hξ hξa t ht => by
      have hξC : ∀ σ ∈ Icc a b, ξ σ ∈ C := hC a b ξ hξ hξa.1
      exact ⟨hξC t ht, ((hξ.antitoneOn_of_fderiv_nonpos (locallyLipschitzOn_of_contDiffAt hV_c1)
        hξC (.of_forall fun σ hσ =>
          (hV_c1 _ (hξC σ (Ioo_subset_Icc_self hσ))).differentiableAt one_ne_zero)
        (.of_forall fun σ hσ =>
          (congrArg _ (hF σ _)).trans_le (h_nonpos _ (hξC σ (Ioo_subset_Icc_self hσ)))))
        ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1).trans hξa.2⟩
  have hD_sub : ∀ c, D ∈ 𝓝ˢ {x ∈ C | V x ≤ c} := fun c => nhdsSet_mono (sep_subset C _) hD
  -- Stability: Barbashin's theorem on the sublevel set `{x ∈ C | V x ≤ 1}`.
  have h_stable := (locallyAsymptoticallyStableOn_of_lasalle hF hx_eq one_pos (hD_sub 1) hf
    (fun x hx => hV_c1 x hx.1) (hV_pos.mono (sep_subset C _)) (fun x hx => h_nonpos x hx.1)
    (hV_sub 1) (hΩ_inv 1) (hE 1)).stableOn
  refine ⟨h_stable, fun t₀ _ => ⟨fun t₁ x ht hx hxC =>
    isForwardCompleteOn_of_isCompact hF (hV_sub _) (hΩ_inv _) (hD_sub (V (x t₀))) hf t₀ t₁ x ht
      hx ⟨hxC, le_rfl⟩, fun x hx hxC => ?_⟩⟩
  -- Convergence: LaSalle on the sublevel set through `x(t₀)`.
  obtain ⟨b, h_lim⟩ := lasalle_invariance_principle hF
    (hf.mono (subset_of_mem_nhdsSet (hD_sub _))) (fun y hy => hV_c1 y hy.1) (hV_sub (V (x t₀)))
    (hΩ_inv _) (fun y hy => h_nonpos y hy.1) hx ⟨hxC, le_rfl⟩
  exact tendsto_equilibrium_of_lasalle (hE _) h_lim

/-- **Krasovskii's theorem**: global asymptotic stability by LaSalle.  `V` is `C¹`, positive
definite on the whole space, with compact sublevel sets and `∇V · f ≤ 0` everywhere, and for
every `c`, `{x_eq}` contains every forward invariant subset of `{V ≤ c}` on which `∇V · f`
vanishes.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), the second corollary of LaSalle's
theorem. -/
@[blueprint "thm:continuousSystem-globallyAsymptoticallyStable-of-lasalle"
  (title := "Krasovskii's theorem")
  (statement := /-- Let $\dot x = f(x)$ on $\mathbb{R}^n$ with $f$ Lipschitz, and $V \in C^1$
    positive definite on $\mathbb{R}^n$, with compact sublevel sets (equivalently, radially
    unbounded) and $\nabla V \cdot f \le 0$ everywhere.  Suppose that for every $c$,
    $\{x_{\mathrm{eq}}\}$ contains every forward invariant subset of
    $\{x : V(x) \le c,\ \nabla V(x) \cdot f(x) = 0\}$.  Then $x_{\mathrm{eq}}$ is globally
    asymptotically stable (\cref{def:continuousSystem-globallyAsymptoticallyStable}).

    Unlike Barbashin's theorem (\cref{thm:continuousSystem-locallyAsymptoticallyStable-of-lasalle})
    no forward invariant set is assumed: every sublevel set is compact, and
    $\nabla V \cdot f \le 0$ keeps a trajectory in the one through its initial state.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), the second corollary of
    LaSalle's theorem. -/)
  (proof := /-- The case $C = E$ of
    \cref{thm:continuousSystem-globallyAsymptoticallyStableOn-of-lasalle}. -/)]
theorem globallyAsymptoticallyStable_of_lasalle {s : ContinuousSystem E Unit Y}
    {f : E → E} (hF : ∀ t x, s.F t x () = f x) {K : NNReal} (hf : LipschitzWith K f)
    {V : E → ℝ} {x_eq : E} (hV_c1 : ContDiff ℝ 1 V) (hV_pos : IsPositiveDefiniteOn V x_eq univ)
    (hV_sub : ∀ c, IsCompact {x | V x ≤ c}) (h_nonpos : ∀ x, fderiv ℝ V x (f x) ≤ 0)
    (hE : ∀ c, ∀ N ⊆ {x | V x ≤ c ∧ fderiv ℝ V x (f x) = 0},
      s.IsForwardInvariant (fun _ => ()) N → N ⊆ {x_eq}) :
    s.GloballyAsymptoticallyStable x_eq :=
  globallyAsymptoticallyStableOn_of_lasalle hF (fun _ _ _ _ _ _ _ => mem_univ _) (mem_univ x_eq)
    univ_mem hf.lipschitzOnWith (fun _ _ => hV_c1.contDiffAt) hV_pos
    (fun c => by rw [sep_univ]; exact hV_sub c) (fun x _ => h_nonpos x)
    fun c N hN => hE c N fun x hx => (hN hx).2

/-! ## The invariance principle for bounded trajectories

On an open state space `D` with `f` locally Lipschitz, a bounded trajectory starting in a closed
forward invariant `W ⊆ D` on which `∇V · f ≤ 0` exists for all forward time, and approaches the
forward invariant subsets of `{x ∈ W | ∇V(x) · f(x) = 0}` on one level set of `V`. -/

/-- **The Krasovskii–LaSalle Invariance Principle: existence for all forward time.**  Let `f` be
locally Lipschitz on an open set `D`, and `W ⊆ D` closed and forward invariant, with the
trajectories from each `x₀ ∈ W` in one closed ball.  Then every solution starting in `W` extends
to `[0, ∞)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 2.17. -/
@[blueprint "ctds:thm:invariance-principle:forward-complete"
  (title := "Krasovskii--LaSalle Invariance Principle: existence for all forward time")
  (statement := /-- Let $E$ be finite-dimensional and $\dot x = f(x)$ with $f$ locally Lipschitz
    on an open set $D$, and let $W \subseteq D$ satisfy
    \begin{enumerate}
      \item[(KL1)] every trajectory starting in $W$ is bounded: for each $x_0 \in W$ there is
        $R$ such that every trajectory on $[0, t_1]$ (\cref{def:continuousSystem-isTrajectoryOn})
        with $x(0) = x_0$ stays in the closed ball $\overline{B}(0, R)$; and
      \item[(KL2)] $W$ is closed and forward invariant
        (\cref{def:continuousSystem-isForwardInvariant}).
    \end{enumerate}
    Then every solution starting in $W$ is defined for all $t \ge 0$: the system is forward
    complete from $W$ at time $0$ (\cref{def:continuousSystem-isForwardCompleteOn}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~2.17. -/)
  (proof := /-- Let $x_0 \in W$, with $R$ from (KL1).  The set $K = \overline{B}(0, R) \cap W$ is
    compact, $E$ being finite-dimensional and $W$ closed, and lies in $D$.  A trajectory segment
    from $x_0$ stays in $W$ by invariance and in $\overline{B}(0, R)$ by (KL1), hence in $K$;
    and $x_0 \in K$, by (KL1) on the one-point segment $[0, 0]$.  Continuation in a compact set
    (\cref{thm:continuousSystem-isForwardCompleteOn-of-mapsTo-isCompact} with $S = \{x_0\}$)
    makes the system forward complete from $x_0$ at time $0$; this for every $x_0 \in W$ is
    forward completeness from $W$. -/)]
theorem isForwardCompleteOn_of_trajectories_bounded {s : ContinuousSystem E Unit Y} {f : E → E}
    (hF : ∀ t x, s.F t x () = f x)
    {D W : Set E}
    (hD : IsOpen D)
    (hf : LocallyLipschitzOn D f)
    (hWD : W ⊆ D)
    (hW_bdd : ∀ x₀ ∈ W, ∃ R : ℝ, ∀ (t₁ : ℝ) (x : ℝ → E),
      s.IsTrajectoryOn (fun _ => ()) x (Icc 0 t₁) → x 0 = x₀ →
        MapsTo x (Icc 0 t₁) (closedBall 0 R))
    (hW : IsClosed W)
    (hW_inv : s.IsForwardInvariant (fun _ => ()) W) :
    s.IsForwardCompleteOn (fun _ => ()) 0 W := by
  intro t₁ x ht₁ hx hx₀
  obtain ⟨R, hR⟩ := hW_bdd (x 0) hx₀
  -- trajectory segments from `x 0` stay in `W`, by invariance, and in `B̄(0, R)`: so in `K`
  have hK : ∀ (t₁ : ℝ) (y : ℝ → E), s.IsTrajectoryOn (fun _ => ()) y (Icc 0 t₁) → y 0 = x 0 →
      MapsTo y (Icc 0 t₁) (closedBall 0 R ∩ W) := fun t₁ y hy hy₀ t ht =>
    ⟨hR t₁ y hy hy₀ ht, hW_inv 0 t₁ y hy (hy₀ ▸ hx₀) t ht⟩
  -- continuation in the compact `K = B̄(0, R) ∩ W ⊆ D`, from `S = {x 0}`
  exact isForwardCompleteOn_of_mapsTo_isCompact hF hD hf
    ((isCompact_closedBall 0 R).inter_right hW) (inter_subset_right.trans hWD)
    (singleton_subset_iff.2 (hK 0 x (hx.mono (Icc_subset_Icc_right ht₁)) rfl ⟨le_rfl, le_rfl⟩))
    (fun t₁ y hy hy₀ _ => hK t₁ y hy hy₀) t₁ x ht₁ hx rfl

/-- **The Krasovskii–LaSalle Invariance Principle.**  Let `f` be locally Lipschitz on an open set
`D`, and `W ⊆ D` closed and forward invariant, with the trajectories from each `x₀ ∈ W` in one
closed ball.  If `V` is `C¹` on `D` with `∇V · f ≤ 0` on `W`, then every solution `x` on
`[0, ∞)` starting in `W` approaches, for some level `b`, the largest forward invariant subset of
`{y ∈ W | ∇V(y) · f(y) = 0} ∩ V⁻¹(b)`, which is the union of all its forward invariant subsets.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 2.17. -/
@[blueprint "ctds:thm:invariance-principle"
  (title := "Krasovskii--LaSalle Invariance Principle")
  (statement := /-- Let $E$ be finite-dimensional and $\dot x = f(x)$ with $f$ locally Lipschitz
    on an open set $D$, and let $W \subseteq D$ satisfy
    \begin{enumerate}
      \item[(KL1)] every trajectory starting in $W$ is bounded: for each $x_0 \in W$ there is
        $R$ such that every trajectory on $[0, t_1]$ (\cref{def:continuousSystem-isTrajectoryOn})
        with $x(0) = x_0$ stays in the closed ball $\overline{B}(0, R)$;
      \item[(KL2)] $W$ is closed and forward invariant
        (\cref{def:continuousSystem-isForwardInvariant}); and
      \item[(KL3)] $V$ is continuously differentiable on $D$ with
        $\mathcal{L}_{f} V(x) = \nabla V(x) \cdot f(x) \le 0$ for all $x \in W$.
    \end{enumerate}
    Then for each solution $x$ on $[0, \infty)$ with $x(0) \in W$ there is $b \in \mathbb{R}$
    such that $x$ approaches the largest forward invariant set $L_b$ contained in
    \[
      \{y \in W : \mathcal{L}_{f} V(y) = 0\} \cap V^{-1}(b),
    \]
    that is, the union of all forward invariant subsets of that set: $x(t)$ is eventually in
    every neighbourhood of $L_b$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~2.17. -/)
  (proof := /-- Apply LaSalle's invariance principle
    (\cref{thm:continuousSystem-lasalle-invariance-principle}) to the closure
    $\Omega = \overline{\{x(t) : t \ge 0\}}$ of the trajectory, with $t_0 = 0$; its hypotheses hold.
    \begin{itemize}
      \item $\Omega$ is compact: with $R$ from (KL1) at $x(0)$, each restriction of $x$ to
        $[0, t_1]$ is a trajectory from $x(0)$, so $x(t) \in \overline{B}(0, R)$ for all
        $t \ge 0$; thus $\Omega$ is closed and bounded, in finite dimension.
      \item $\Omega \subseteq W$: $x(t) \in W$ for $t \ge 0$ by invariance, and $W$ is closed.
        In particular $\Omega \subseteq D$.
      \item $\Omega$ is forward invariant (\cref{def:continuousSystem-isForwardInvariant}), by
        \cref{lem:continuousSystem-isForwardInvariant-closure-image} with $W$ itself and
        $K = W \cap \overline{B}(0, R)$, $R$ from (KL1) at $x(0)$: $K$ is closed and bounded in
        finite dimension, hence compact, and holds $x(t)$ for $t \ge 0$ by the first two items;
        $f$ is locally Lipschitz on $W \subseteq D$.
      \item $f$ is Lipschitz on $\Omega$: it is locally Lipschitz on $D \supseteq \Omega$, and a
        function locally Lipschitz on a compact set is Lipschitz on it (a Mathlib lemma).
      \item $V$ is $C^1$ at every point of $\Omega$: it is $C^1$ on the open $D \supseteq \Omega$.
      \item $\mathcal{L}_{f} V \le 0$ on $\Omega$, by (KL3), since $\Omega \subseteq W$.
    \end{itemize}
    The principle gives $b$ such that $x$ approaches the union of the forward invariant subsets
    of $\{y \in \Omega : \mathcal{L}_{f} V(y) = 0\} \cap V^{-1}(b)$.  This set is contained in
    $\{y \in W : \mathcal{L}_{f} V(y) = 0\} \cap V^{-1}(b)$, so each of its forward invariant
    subsets lies in $L_b$.  A curve that approaches a set approaches every larger set: every
    neighbourhood of $L_b$ is a neighbourhood of the smaller union. -/)]
theorem krasovskii_lasalle {s : ContinuousSystem E Unit Y} {f : E → E}
    (hF : ∀ t x, s.F t x () = f x)
    {D W : Set E}
    (hD : IsOpen D)
    (hf : LocallyLipschitzOn D f)
    (hWD : W ⊆ D)
    (hW_bdd : ∀ x₀ ∈ W, ∃ R : ℝ, ∀ (t₁ : ℝ) (x : ℝ → E),
      s.IsTrajectoryOn (fun _ => ()) x (Icc 0 t₁) → x 0 = x₀ →
        MapsTo x (Icc 0 t₁) (closedBall 0 R))
    (hW : IsClosed W)
    (hW_inv : s.IsForwardInvariant (fun _ => ()) W)
    {V : E → ℝ}
    (hV : ContDiffOn ℝ 1 V D)
    (hV_dec : ∀ y ∈ W, fderiv ℝ V y (f y) ≤ 0)
    {x : ℝ → E}
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hx₀ : x 0 ∈ W) :
    ∃ b : ℝ, Tendsto x atTop
      (𝓝ˢ (⋃₀ {N | N ⊆ {y ∈ W | fderiv ℝ V y (f y) = 0} ∩ V ⁻¹' {b} ∧
        s.IsForwardInvariant (fun _ => ()) N})) := by
  -- The trajectory stays in `K = W ∩ B̄(0, R)`, `R` from (KL1) at `x(0)`: in `W` by invariance,
  -- in the ball by (KL1) on each segment `[0, t]`.  `K` is compact in finite dimension.
  obtain ⟨R, hR⟩ := hW_bdd (x 0) hx₀
  set K := W ∩ closedBall 0 R
  have hK : IsCompact K := (isCompact_closedBall 0 R).inter_left hW
  have hxK : ∀ t ≥ 0, x t ∈ K := fun t ht =>
    ⟨hW_inv 0 t x (hx.mono Icc_subset_Ici_self) hx₀ t ⟨ht, le_rfl⟩,
      hR t x (hx.mono Icc_subset_Ici_self) rfl ⟨ht, le_rfl⟩⟩
  -- LaSalle's invariance principle on the closure `Ω` of the trajectory, which lies in `K`.
  set Ω := closure (x '' Ici 0)
  have hΩK : Ω ⊆ K := closure_minimal (image_subset_iff.2 hxK) hK.isClosed
  have hΩD : Ω ⊆ D := fun y hy => hWD (hΩK hy).1
  have hΩ : IsCompact Ω := hK.of_isClosed_subset isClosed_closure hΩK
  obtain ⟨L, hL⟩ := (hf.mono hΩD).exists_lipschitzOnWith_of_compact hΩ
  obtain ⟨b, h_lim⟩ := lasalle_invariance_principle hF hL
    (fun y hy => hV.contDiffAt (hD.mem_nhds (hΩD hy))) hΩ
    (isForwardInvariant_closure_image hF (hf.mono hWD) hW_inv hK inter_subset_left hx hxK)
    (fun y hy => hV_dec y (hΩK hy).1) hx (subset_closure (mem_image_of_mem x self_mem_Ici))
  -- Since `Ω ⊆ W`, each set the principle allows is one `L_b` allows.
  exact ⟨b, h_lim.mono_right (nhdsSet_mono (sUnion_mono fun N hN =>
    ⟨fun y hy => ⟨⟨(hΩK (hN.1 hy).1.1).1, (hN.1 hy).1.2⟩, (hN.1 hy).2⟩, hN.2⟩))⟩

end FiniteDimensional

/-- **Trajectories from a bounded forward invariant set are bounded.**  If `W` is bounded and
forward invariant, then (KL1) of the invariance principle holds: for each `x₀ ∈ W`, every
trajectory segment from `x₀` stays in one closed ball.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remarks 2.18(i). -/
@[blueprint "ctds:sec:KS-invariance-principle:bounded-invariant"
  (title := "Trajectories from a bounded forward invariant set are bounded")
  (latexEnv := "lemma")
  (statement := /-- Let $W \subseteq E$ be bounded and forward invariant
    (\cref{def:continuousSystem-isForwardInvariant}).  Then (KL1) of
    \cref{ctds:thm:invariance-principle} holds: for each $x_0 \in W$ there is $R$ such that
    every trajectory segment (\cref{def:continuousSystem-isTrajectoryOn}) on $[0, t_1]$ with
    $x(0) = x_0$ stays in the closed ball $\overline{B}(0, R)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remarks~2.18(i). -/)
  (proof := /-- Take for $R$ a bound of $\|\cdot\|$ on $W$: a trajectory segment starting in
    $W$ stays in $W$, by forward invariance. -/)]
theorem trajectories_bounded_of_isForwardInvariant [CompleteSpace E]
    {s : ContinuousSystem E Unit Y} {W : Set E}
    (hW : Bornology.IsBounded W)
    (hW_inv : s.IsForwardInvariant (fun _ => ()) W) :
    ∀ x₀ ∈ W, ∃ R : ℝ, ∀ (t₁ : ℝ) (x : ℝ → E), s.IsTrajectoryOn (fun _ => ()) x (Icc 0 t₁) →
      x 0 = x₀ → MapsTo x (Icc 0 t₁) (closedBall 0 R) := by
  obtain ⟨R, hR⟩ := hW.subset_closedBall 0
  -- a trajectory segment starting in `W` stays in `W`, by forward invariance
  exact fun x₀ hx₀ => ⟨R, fun t₁ x hx hx0 t ht => hR (hW_inv 0 t₁ x hx (hx0 ▸ hx₀) t ht)⟩

/-! ## The negative gradient flow

For a differentiable `V` on a real inner product space, the negative gradient flow is
`ẋ = -∇V(x)`.  Along it `V` has Lie derivative `-‖∇V‖² ≤ 0`, so every sublevel set of `V` is
forward invariant and the invariance principle applies. -/

section GradientFlow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Along the negative gradient flow the Lie derivative of `V` is `-‖∇V‖²`. -/
private lemma fderiv_apply_neg_gradient [CompleteSpace H] (V : H → ℝ) (y : H) :
    fderiv ℝ V y (-gradient V y) = -‖gradient V y‖ ^ 2 := by
  rw [map_neg, ← inner_gradient_left, real_inner_self_eq_norm_sq]

/-- **Sublevel sets are invariant under the negative gradient flow**: for `V` that is `C¹`, every
sublevel set `{x | V x ≤ b}` is forward invariant for `ẋ = -∇V(x)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 2.6. -/
@[blueprint "ctds:sec:KS-invariance-principle:gradient-sublevel"
  (title := "Sublevel sets are invariant under the negative gradient flow")
  (latexEnv := "lemma")
  (statement := /-- Let $V : H \to \mathbb{R}$ be continuously differentiable on a real Hilbert
    space.  Every sublevel set $\{x : V(x) \le b\}$ is forward invariant
    (\cref{def:continuousSystem-isForwardInvariant}) for the negative gradient
    flow $\dot x = -\nabla V(x)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Section~2.6. -/)
  (proof := /-- Along a trajectory, $\frac{d}{dt} V(x(t)) = DV(x)(-\nabla V(x))
    = -\|\nabla V(x)\|^2 \le 0$ almost everywhere, so $V(x(t))$ is nonincreasing
    (\cref{lem:continuousSystem-isTrajectoryOn-antitoneOn-of-fderiv-nonpos}, $V$ being locally
    Lipschitz as a $C^1$ function). -/)]
theorem isForwardInvariant_sublevel_of_neg_gradient [CompleteSpace H]
    {s : ContinuousSystem H Unit Y} {V : H → ℝ}
    (hF : ∀ t x, s.F t x () = -gradient V x)
    (hV : ContDiff ℝ 1 V)
    (b : ℝ) :
    s.IsForwardInvariant (fun _ => ()) {x | V x ≤ b} := by
  intro t₀ t₁ x hx hx₀ t ht
  -- `V(x(t))` is nonincreasing, since `DV(x)(-∇V(x)) = -‖∇V(x)‖² ≤ 0`
  have hanti := hx.antitoneOn_of_fderiv_nonpos hV.locallyLipschitz.locallyLipschitzOn
    (fun t _ => mem_univ (x t)) (.of_forall fun t _ => hV.differentiable one_ne_zero (x t))
    (.of_forall fun τ _ => by
      simp [hF, fderiv_apply_neg_gradient])
  exact (hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1).trans hx₀

variable [FiniteDimensional ℝ H]

/-- A curve that approaches a set has distance to it tending to `0`, since `dist(·, S)` is
continuous and vanishes on `S`. -/
private lemma tendsto_infDist_of_tendsto_nhdsSet {α : Type*} [PseudoMetricSpace α] {x : ℝ → α}
    {S : Set α} (h : Tendsto x atTop (𝓝ˢ S)) :
    Tendsto (fun t => infDist (x t) S) atTop (𝓝 0) := by
  have hdist : Tendsto (fun y => infDist y S) (𝓝ˢ S) (𝓝 0) := by
    simpa using (continuous_infDist_pt S).tendsto_nhdsSet (t := {0})
      fun y hy => infDist_zero_of_mem hy
  exact hdist.comp h

/-- **Convergence of the negative gradient flow**: for `V` that is `C²` with a compact sublevel
set `{x | V x ≤ b}`, every solution of `ẋ = -∇V(x)` starting in it has `V(x(t)) → b∞ ≤ b` and
approaches the set of critical points of `V`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 2.19(i). -/
@[blueprint "ctds:thm:neg-grad-flow:i"
  (title := "Convergence of negative gradient flow: approach to the critical points")
  (statement := /-- Let $V : H \to \mathbb{R}$ be twice continuously differentiable on a
    finite-dimensional real inner product space, with compact sublevel set
    $V^{-1}_{\le}(b) = \{x : V(x) \le b\}$.  Every solution $x$ on $[0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}) of $\dot x = -\nabla V(x)$ with
    $V(x(0)) \le b$ satisfies $V(x(t)) \to b_\infty$ for some $b_\infty \le b$, and approaches
    the set of critical points of $V$:
    $\mathrm{dist}(x(t), \{y : \nabla V(y) = 0\}) \to 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~2.19(i). -/)
  (proof := /-- $W = V^{-1}_{\le}(b)$ is compact and forward invariant
    (\cref{ctds:sec:KS-invariance-principle:gradient-sublevel}), so (KL1) holds
    (\cref{ctds:sec:KS-invariance-principle:bounded-invariant}).  Since
    $\mathcal{L}_{-\nabla V} V = -\|\nabla V\|^2 \le 0$ and $x$ stays in the compact $W$,
    $V(x(t))$ converges to some $b_\infty \le V(x(0)) \le b$
    (\cref{lem:continuousSystem-exists-tendsto-comp-of-fderiv-nonpos}).  As $-\nabla V$ is
    locally Lipschitz, being $C^1$ (\cref{lem:contDiff-gradient}),
    \cref{ctds:thm:invariance-principle} applies with $D = H$ and
    $W = V^{-1}_{\le}(b)$: $x$ approaches the largest invariant set $L$ in
    $\{y \in W : -\|\nabla V(y)\|^2 = 0\} \cap V^{-1}(b')$ for some $b'$, and
    $L \subseteq M = \{y : \nabla V(y) = 0\}$.  So $x(t)$ is eventually in every neighbourhood
    of $M$, and $\mathrm{dist}(x(t), M) \to 0$, since $\mathrm{dist}(\cdot, M)$ is continuous
    and vanishes on $M$. -/)]
theorem tendsto_infDist_critical_of_neg_gradient {s : ContinuousSystem H Unit Y} {V : H → ℝ}
    (hF : ∀ t x, s.F t x () = -gradient V x)
    (hV : ContDiff ℝ 2 V)
    {b : ℝ}
    (hb : IsCompact {x | V x ≤ b})
    {x : ℝ → H}
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hx₀ : V (x 0) ≤ b) :
    ∃ b_inf ≤ b, Tendsto (fun t => V (x t)) atTop (𝓝 b_inf) ∧
      Tendsto (fun t => infDist (x t) {y | gradient V y = 0}) atTop (𝓝 0) := by
  have hV₁ : ContDiff ℝ 1 V := hV.of_le one_le_two
  -- `W = {V ≤ b}` is compact and forward invariant, and holds the trajectory.
  set W := {x | V x ≤ b}
  have hW_inv : s.IsForwardInvariant (fun _ => ()) W :=
    isForwardInvariant_sublevel_of_neg_gradient hF hV₁ b
  have hxW : ∀ t ≥ 0, x t ∈ W := fun t ht =>
    hW_inv 0 t x (hx.mono Icc_subset_Ici_self) hx₀ t ⟨ht, le_rfl⟩
  have h_nonpos : ∀ y ∈ W, fderiv ℝ V y (-gradient V y) ≤ 0 := fun y _ =>
    (fderiv_apply_neg_gradient V y).trans_le (neg_nonpos.2 (sq_nonneg _))
  -- `V(x(t))` converges, to some `b_inf ≤ V(x(0)) ≤ b`.
  obtain ⟨b_inf, hb_inf_le, hb_inf⟩ := exists_tendsto_comp_of_fderiv_nonpos
    (f := fun y => -gradient V y) hF (fun y _ => hV₁.contDiffAt) hb h_nonpos hx hxW
  refine ⟨b_inf, hb_inf_le.trans hx₀, hb_inf, ?_⟩
  -- The invariance principle on `D = H` and `W`: `-∇V` is `C¹`, hence locally Lipschitz.
  obtain ⟨b', hlim⟩ := krasovskii_lasalle (f := fun y => -gradient V y) hF isOpen_univ
    (hV.gradient le_rfl).neg.locallyLipschitz.locallyLipschitzOn (subset_univ W)
    (trajectories_bounded_of_isForwardInvariant hb.isBounded hW_inv) hb.isClosed hW_inv
    hV₁.contDiffOn h_nonpos hx hx₀
  -- Each set the principle allows lies in the critical set `M`, so `x` approaches `M`.
  set M := {y | gradient V y = 0}
  have hlimM : Tendsto x atTop (𝓝ˢ M) := hlim.mono_right (nhdsSet_mono (sUnion_subset
    fun N hN y hy => by simpa [M, fderiv_apply_neg_gradient] using (hN.1 hy).1.2))
  exact tendsto_infDist_of_tendsto_nhdsSet hlimM

/-- **Convergence of the negative gradient flow: stable minima.**  For `V` that is `C²`, a strict
local minimum point of `V` that is an isolated critical point is locally asymptotically stable
for `ẋ = -∇V(x)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 2.19(ii). -/
@[blueprint "ctds:thm:neg-grad-flow:ii"
  (title := "Convergence of negative gradient flow: isolated strict minima")
  (statement := /-- Let $V : H \to \mathbb{R}$ be twice continuously differentiable on a
    finite-dimensional real inner product space, and let $x_{\mathrm{eq}}$ be a strict local
    minimum point of $V$ ($V(x_{\mathrm{eq}}) < V(y)$ for $y \ne x_{\mathrm{eq}}$ near
    $x_{\mathrm{eq}}$) that is an isolated critical point ($\nabla V(y) \ne 0$ for
    $y \ne x_{\mathrm{eq}}$ near $x_{\mathrm{eq}}$).  Then $x_{\mathrm{eq}}$ is locally
    asymptotically stable for $\dot x = -\nabla V(x)$
    (\cref{def:continuousSystem-locallyAsymptoticallyStable}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~2.19(ii). -/)
  (proof := /-- $-\nabla V$ is $C^1$, $V$ being $C^2$, hence locally Lipschitz.  The function
    $W(x) = V(x) - V(x_{\mathrm{eq}})$ is positive definite about $x_{\mathrm{eq}}$ on a
    neighbourhood of $x_{\mathrm{eq}}$ (\cref{def:isPositiveDefiniteOn}), since
    $x_{\mathrm{eq}}$ is a strict local minimum point.  Along the flow,
    $\mathcal{L}_{-\nabla V} W(x) = DV(x)\,(-\nabla V(x)) = -\|\nabla V(x)\|^2 < 0$ for
    $x \ne x_{\mathrm{eq}}$ near $x_{\mathrm{eq}}$, since $x_{\mathrm{eq}}$ is an isolated
    critical point.  So $W$ is a local Lyapunov function, and \cref{ctds:thm:Lyapunov:las} gives
    local asymptotic stability.  The invariance principle is not needed: isolation of the
    critical point makes the decrease strict. -/)]
theorem locallyAsymptoticallyStable_of_neg_gradient {s : ContinuousSystem H Unit Y} {V : H → ℝ}
    (hF : ∀ t x, s.F t x () = -gradient V x)
    (hV : ContDiff ℝ 2 V)
    {x_eq : H}
    (hmin : ∀ᶠ y in 𝓝[≠] x_eq, V x_eq < V y)
    (hiso : ∀ᶠ y in 𝓝[≠] x_eq, gradient V y ≠ 0) :
    s.LocallyAsymptoticallyStable x_eq := by
  -- `V - V(x_eq)` is a local Lyapunov function: positive definite near the strict minimum, and
  -- strictly decreasing along the flow, `DV(x)(-∇V(x)) = -‖∇V(x)‖² < 0`, near the isolated
  -- critical point.  The field `-∇V` is `C¹`, hence locally Lipschitz.
  refine locallyAsymptoticallyStable_of_lyapunov hF (hV.gradient le_rfl).neg.locallyLipschitz
    (V := fun y => V y - V x_eq) ((hV.of_le (by norm_num)).sub contDiff_const)
    ⟨{y | y ≠ x_eq → V x_eq < V y}, eventually_nhdsWithin_iff.1 hmin,
      hV.continuous.continuousOn.sub continuousOn_const, sub_self _,
      fun y hy hne => sub_pos.2 (hy hne)⟩ ?_
  filter_upwards [eventually_nhdsWithin_iff.1 hiso] with y hy hne
  rw [fderiv_sub_const, fderiv_apply_neg_gradient]
  exact neg_neg_of_pos (pow_pos (norm_pos_iff.2 (hy hne)) 2)

/-- **Convergence of the negative gradient flow: isolated critical points.**  For `V` that is
`C²` with isolated critical points, every solution of `ẋ = -∇V(x)` that stays in a compact set
converges to a single critical point.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 2.6. -/
@[blueprint "ctds:sec:KS-invariance-principle:isolated-critical-points"
  (title := "Negative gradient flow with isolated critical points")
  (statement := /-- Let $V : H \to \mathbb{R}$ be twice continuously differentiable on a
    finite-dimensional real inner product space, with isolated critical points.  Every solution
    $x$ on $[0, \infty)$ (\cref{def:continuousSystem-isTrajectoryOn}) of
    $\dot x = -\nabla V(x)$ that stays in a compact set $K$ converges to a critical point
    of $V$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Section~2.6. -/)
  (proof := /-- Let $\Omega$ be the closure of $\{x(t) : t \ge 0\}$; it lies in the closed set
    $K$, so it is compact, and it contains $x(0)$.  The field $-\nabla V$ is $C^1$, hence locally
    Lipschitz on $H$ and Lipschitz on the compact $\Omega$.  $\Omega$ is forward invariant
    (\cref{lem:continuousSystem-isForwardInvariant-closure-image} with $W = H$, trivially forward
    invariant, and the compact $K$).  $V$ is $C^1$, and
    $\mathcal{L}_{-\nabla V} V = -\|\nabla V\|^2 \le 0$.  So LaSalle's invariance principle
    (\cref{thm:continuousSystem-lasalle-invariance-principle}) applies on $\Omega$ with $t_0 = 0$:
    it gives $b$ such that $x$ approaches the union of the forward invariant subsets of
    $\{y \in \Omega : -\|\nabla V(y)\|^2 = 0\} \cap V^{-1}(b)$, which is contained in the set
    $S = M \cap \Omega$ of critical points of $V$ in $\Omega$; so $x(t)$ is eventually in every
    neighbourhood of $S$.  In particular $S$ is nonempty, and $\mathrm{dist}(x(t), S) \to 0$,
    since $\mathrm{dist}(\cdot, S)$ is continuous and vanishes on $S$.
    $S$ is closed, $\nabla V$ being continuous, in the compact $\Omega$, and its points are
    isolated; so it is finite.  The continuous $x$ then converges to a point of $S$
    (\cref{ctds:sec:KS-invariance-principle:approach-points}). -/)]
theorem exists_tendsto_critical_of_neg_gradient {s : ContinuousSystem H Unit Y} {V : H → ℝ}
    (hF : ∀ t x, s.F t x () = -gradient V x)
    (hV : ContDiff ℝ 2 V)
    (hiso : ∀ y, gradient V y = 0 → ∀ᶠ z in 𝓝[≠] y, gradient V z ≠ 0)
    {K : Set H}
    (hK : IsCompact K)
    {x : ℝ → H}
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hxK : ∀ t ≥ 0, x t ∈ K) :
    ∃ y, gradient V y = 0 ∧ Tendsto x atTop (𝓝 y) := by
  -- `∇V` is `C¹`, so `-∇V` is locally Lipschitz.
  have h_grad : ContDiff ℝ 1 (gradient V) := hV.gradient le_rfl
  have hf : LocallyLipschitz fun y => -gradient V y := h_grad.neg.locallyLipschitz
  -- The closure `Ω` of the trajectory is compact and forward invariant; `-∇V` is Lipschitz
  -- on it.
  set Ω := closure (x '' Ici 0)
  have hΩ : IsCompact Ω :=
    hK.of_isClosed_subset isClosed_closure (closure_minimal (image_subset_iff.2 hxK) hK.isClosed)
  obtain ⟨L, hL⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hΩ
  have hΩ_inv : s.IsForwardInvariant (fun _ => ()) Ω :=
    isForwardInvariant_closure_image hF hf.locallyLipschitzOn (fun _ _ _ _ _ _ _ => mem_univ _)
      hK (subset_univ K) hx hxK
  -- LaSalle on `Ω`: `x` approaches the critical points of `V` in `Ω`.
  obtain ⟨b, hb⟩ := lasalle_invariance_principle hF hL
    (fun y _ => hV.contDiffAt.of_le (by norm_num)) hΩ hΩ_inv
    (fun y _ => by rw [fderiv_apply_neg_gradient]; exact neg_nonpos.2 (sq_nonneg _)) hx
    (subset_closure ⟨0, self_mem_Ici, rfl⟩)
  set S := {y | gradient V y = 0} ∩ Ω
  have hS : Tendsto x atTop (𝓝ˢ S) :=
    hb.mono_right (nhdsSet_mono (sUnion_subset fun N hN y hy =>
      ⟨by simpa [fderiv_apply_neg_gradient] using (hN.1 hy).1.2, (hN.1 hy).1.1⟩))
  have hS_ne : S.Nonempty := nhdsSet_neBot_iff.1 hS.neBot
  -- The critical points in the compact `Ω` are isolated, so there are finitely many.
  have hS_fin : S.Finite :=
    (hΩ.of_isClosed_subset ((isClosed_eq h_grad.continuous continuous_const).inter
      isClosed_closure) inter_subset_right).finite
      (isDiscrete_iff_nhdsNE.2 fun y hy =>
        inf_principal_eq_bot.2 ((hiso y hy.1).mono fun z hz hzS => hz hzS.1))
  -- `dist(x(t), S) → 0`, so the continuous `x` converges to a point of `S`.
  obtain ⟨p, hpS, hp⟩ := exists_tendsto_of_tendsto_infDist_finite hS_fin hS_ne
    (hx.continuousOn ordConnected_Ici) (tendsto_infDist_of_tendsto_nhdsSet hS)
  exact ⟨p, hpS.1, hp⟩

end GradientFlow

section GradientFlowLinearization

variable {n : ℕ}

/-- **Convergence of the negative gradient flow: nondegenerate minima.**  For `V` that is `C²`
on `ℝⁿ`, a critical point whose Hessian is positive definite is locally exponentially stable for
`ẋ = -∇V(x)`.  The Hessian is the matrix `H` of the derivative of `∇V` at `x_eq`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 2.19(ii). -/
@[blueprint "ctds:thm:neg-grad-flow:ii:hessian"
  (title := "Convergence of negative gradient flow: nondegenerate minima")
  (statement := /-- Let $V : \mathbb{R}^n \to \mathbb{R}$ be twice continuously differentiable
    and $x_{\mathrm{eq}}$ a critical point, $\nabla V(x_{\mathrm{eq}}) = 0$, whose Hessian
    $\mathrm{Hess}\, V(x_{\mathrm{eq}})$, the matrix of $D(\nabla V)(x_{\mathrm{eq}})$, is
    positive definite.  Then $x_{\mathrm{eq}}$ is locally exponentially stable for
    $\dot x = -\nabla V(x)$ (\cref{def:continuousSystem-locallyExponentiallyStable}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~2.19(ii). -/)
  (proof := /-- The Jacobian of $-\nabla V$ at $x_{\mathrm{eq}}$ is
    $A = -\mathrm{Hess}\, V(x_{\mathrm{eq}})$.  It is Hurwitz: with $P = I$,
    $-(PA + A^{\mathsf T}P) = 2\,\mathrm{Hess}\, V(x_{\mathrm{eq}})$ is positive definite, since
    the Hessian is symmetric (\cref{thm:isHurwitz-of-posDef-neg-lyapunovResidual}).  Apply
    \cref{thm:hurwitz-linearization-locally-exponentially-stable}; $-\nabla V$
    is $C^1$. -/)]
theorem locallyExponentiallyStable_of_neg_gradient
    {s : ContinuousSystem (EuclideanSpace ℝ (Fin n)) Unit Y} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ∀ t x, s.F t x () = -gradient V x)
    (hV : ContDiff ℝ 2 V)
    {x_eq : EuclideanSpace ℝ (Fin n)}
    (hcrit : gradient V x_eq = 0)
    (Hess : Matrix (Fin n) (Fin n) ℝ)
    (hHess : fderiv ℝ (gradient V) x_eq = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Hess)
    (hpos : Hess.PosDef) :
    s.LocallyExponentiallyStable x_eq := by
  -- The Jacobian of the field `-∇V` at `x_eq` is `-Hess`.
  refine hurwitz_linearization_locally_exponentially_stable hF (-Hess)
    (hV.gradient le_rfl).neg (by simp [hcrit]) (by rw [fderiv_fun_neg, hHess, map_neg]) ?_
  -- `-Hess` is Hurwitz: `P = 1` solves the Lyapunov inequality, `Hess + Hessᵀ = 2 Hess ≻ 0`.
  refine LinearSystems.isHurwitz_of_posDef_neg_lyapunovResidual (P := 1) Matrix.PosDef.one ?_
  have hT : Hess.transpose = Hess := by simpa using hpos.isHermitian.eq
  simpa [hT, two_smul] using hpos.add hpos

/-- **Convergence of the negative gradient flow: unstable critical points.**  For `V` that is
`C²` on `ℝⁿ`, a critical point whose Hessian has a negative eigenvalue is unstable for
`ẋ = -∇V(x)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 2.19(iii). -/
@[blueprint "ctds:thm:neg-grad-flow:iii"
  (title := "Convergence of negative gradient flow: unstable critical points")
  (statement := /-- Let $V : \mathbb{R}^n \to \mathbb{R}$ be twice continuously differentiable
    and $x_{\mathrm{eq}}$ a critical point, $\nabla V(x_{\mathrm{eq}}) = 0$, such that at least
    one eigenvalue of $\mathrm{Hess}\, V(x_{\mathrm{eq}})$, the matrix of
    $D(\nabla V)(x_{\mathrm{eq}})$, is strictly negative.  Then $x_{\mathrm{eq}}$ is unstable
    for $\dot x = -\nabla V(x)$ (\cref{def:continuousSystem-unstable}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~2.19(iii). -/)
  (proof := /-- The Jacobian of $-\nabla V$ at $x_{\mathrm{eq}}$ is
    $-\mathrm{Hess}\, V(x_{\mathrm{eq}})$, which has the positive eigenvalue $-\mu$ with a real
    eigenvector, hence a complex one.  Apply
    \cref{thm:positive-real-eigenvalue-unstable}; $-\nabla V$ is
    $C^1$. -/)]
theorem unstable_of_neg_gradient
    {s : ContinuousSystem (EuclideanSpace ℝ (Fin n)) Unit Y} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ∀ t x, s.F t x () = -gradient V x)
    (hV : ContDiff ℝ 2 V)
    {x_eq : EuclideanSpace ℝ (Fin n)}
    (hcrit : gradient V x_eq = 0)
    (Hess : Matrix (Fin n) (Fin n) ℝ)
    (hHess : fderiv ℝ (gradient V) x_eq = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Hess)
    (hneg : ∃ μ ∈ spectrum ℝ Hess, μ < 0) :
    s.Unstable x_eq := by
  -- The Jacobian of the field `-∇V` at `x_eq` is `-Hess`.
  refine unstable_of_exists_complex_eigenvalue_re_pos hF (-Hess)
    (hV.gradient le_rfl).neg (by simp [hcrit]) (by rw [fderiv_fun_neg, hHess, map_neg]) ?_
  -- A real eigenvector `w` of `Hess` for `μ < 0` is a complex eigenvector of `-Hess` for `-μ`.
  obtain ⟨μ, hμ, hμneg⟩ := hneg
  obtain ⟨w, hw, hHw⟩ := (Matrix.mem_spectrum_iff_exists_eigenpair Hess μ).1 hμ
  refine ⟨(-μ : ℝ), fun i => (w i : ℂ), ?_, ?_, by simpa using hμneg⟩
  · contrapose hw
    ext i
    simpa using congrFun hw i
  · ext i
    have := congrArg (fun u : Fin n → ℝ => ((u i : ℝ) : ℂ)) hHw
    simpa [Matrix.complexify, Matrix.mulVec, dotProduct, Matrix.neg_mulVec] using this

end GradientFlowLinearization

end ContinuousSystem
