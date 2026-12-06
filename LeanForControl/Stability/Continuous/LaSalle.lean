import LeanForControl.Analysis.OmegaLimit
import LeanForControl.Stability.Continuous.LyapunovTheorems
import Architect

/-!
# `Stability.Continuous.LaSalle` — LaSalle's invariance principle

LaSalle's invariance principle for a time-invariant system `ẋ = f(x)`, given as a
`ContinuousSystem E Unit Y` whose state equation is `s.F t x () = f x`, and its two stability
corollaries, the theorems of Barbashin and Krasovskii.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), the lemma on positive limit sets, LaSalle's
theorem and its two corollaries.

## Main results

* `isForwardInvariant_omegaLimitSet` — the ω-limit set of a trajectory in a closed forward
  invariant `Ω`, on which `f` is Lipschitz, is forward invariant (Khalil's lemma on positive
  limit sets).
* `fderiv_apply_eq_zero_of_mem_omegaLimitSet` — if `∇V · f ≤ 0` on a compact forward invariant
  `Ω` containing the trajectory, then `∇V · f = 0` on its ω-limit set.
* `lasalle_invariance_principle` — every trajectory starting in `Ω` converges to any set `M`
  containing the forward invariant subsets of `E = {x ∈ Ω | ∇V(x) · f(x) = 0}`.
* `isForwardCompleteOn_of_isCompact` — a field Lipschitz on a neighbourhood of a compact forward
  invariant set is forward complete from it.
* `locallyAsymptoticallyStableOn_of_lasalle` (Barbashin) and
  `globallyAsymptoticallyStableOn_of_lasalle` (Krasovskii), relative to a set `C`, and their cases
  `C = E`, `locallyAsymptoticallyStable_of_lasalle` and `globallyAsymptoticallyStable_of_lasalle`.

## Hypotheses

The invariance principle asks its hypotheses only on the compact forward invariant `Ω` the
trajectory lives in: `f` Lipschitz on `Ω`, which gives uniqueness in the quantitative Grönwall
form that the invariance of the ω-limit set needs, and `V` `C¹` at the points of `Ω`.  The
stability corollaries also need forward completeness, hence existence of solutions: there `f` is
Lipschitz on a neighbourhood of the sublevel set (Barbashin) or of `C` (Krasovskii), and `E` is
finite-dimensional, so that `f` extends to a globally Lipschitz field.  A neighbourhood is needed:
forward invariance only constrains the solutions that exist, and a field tame on a set but wild
outside it may have no solution through a boundary point.  With `f` continuous, the
(Carathéodory) trajectories are exactly the classical solutions
(`isTrajectoryOn_iff_isIntegralCurveOn`).

Invariance of `ω(φ)` is proved in the *forward* direction only.  Khalil's `M` is the largest
invariant subset of `E`; here `M` must absorb every *forward* invariant subset, a larger family,
so the hypothesis on `M` is correspondingly stronger.
-/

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

/-- **The ω-limit set of a trajectory is forward invariant**, for a time-invariant system whose
field is Lipschitz on a closed forward invariant `Ω` containing the trajectory.

The hypotheses are asked on `Ω` only: both trajectories that the proof compares stay in `Ω`, the
first by assumption and the second because `ω(φ) ⊆ Ω` and `Ω` is forward invariant.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), the lemma on positive limit sets. -/
@[blueprint "lem:continuousSystem-isForwardInvariant-omegaLimitSet"
  (title := "The $\\omega$-limit set is forward invariant")
  (latexEnv := "lemma")
  (statement := /-- Let $\dot x = f(x)$, let $\Omega$ be closed and forward invariant
    (\cref{def:continuousSystem-isForwardInvariant}) with $f$ Lipschitz on $\Omega$, and let
    $\varphi$ be a trajectory on $[t_0, \infty)$ with $\varphi(t_0) \in \Omega$.  Then its
    $\omega$-limit set $\omega(\varphi)$ (\cref{def:omegaLimitSet}) is forward invariant.

    Neither boundedness of $\varphi$ nor compactness of $\Omega$ is needed; those hypotheses of
    Khalil's lemma are what make $\omega(\varphi)$ nonempty and compact, not what make it
    invariant.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), the lemma on positive limit
    sets. -/)
  (proof := /-- The trajectory stays in $\Omega$, which is closed, so $\omega(\varphi) \subseteq
    \Omega$ (\cref{lem:omegaLimitSet-subset-of-eventually-mem}).  Let $\psi$ be a trajectory on
    $[a, b]$ with $p = \psi(a) \in \omega(\varphi)$; it stays in $\Omega$ by invariance.  Fix
    $t \in [a, b]$.  Given $\varepsilon > 0$, put $C = e^{K(b - a)}$ and pick, by the
    definition of the $\omega$-limit set, arbitrarily large $r$ with
    $\|\varphi(r) - p\| < \varepsilon / C$.  The equation does not depend on time, so the
    time-shifted curve $u(\cdot) = \varphi(\cdot + r - a)$ is a trajectory on $[a, b]$
    (\cref{lem:continuousSystem-isTrajectoryOn-comp-add}) with $u(a) = \varphi(r)$, and it lies
    in $\Omega$.  Grönwall on $\Omega$
    (\cref{thm:continuousSystem-isTrajectoryOn-dist-le-mul-exp}) gives
    \[
      \|\varphi(r + t - a) - \psi(t)\| = \|u(t) - \psi(t)\|
        \le \|\varphi(r) - p\|\, e^{K(t - a)} < \varepsilon .
    \]
    Since $r$ may be taken arbitrarily large, so may $r + t - a$; hence $\varphi$ is frequently
    within $\varepsilon$ of $\psi(t)$, i.e. $\psi(t) \in \omega(\varphi)$.

    Khalil argues instead with the flow map and the semigroup identity, which presumes a
    globally defined flow; comparing the two solutions directly needs only uniqueness, in its
    quantitative Grönwall form. -/)]
theorem isForwardInvariant_omegaLimitSet {s : ContinuousSystem E Unit Y} {f : E → E}
    (hF : ∀ t x, s.F t x () = f x) {K : NNReal} {Ω : Set E} (hf : LipschitzOnWith K f Ω)
    (hΩ : IsClosed Ω) (hΩ_inv : s.IsForwardInvariant (fun _ => ()) Ω) {t₀ : ℝ} {φ : ℝ → E}
    (hφ : s.IsTrajectoryOn (fun _ => ()) φ (Ici t₀)) (hφ₀ : φ t₀ ∈ Ω) :
    s.IsForwardInvariant (fun _ => ()) (omegaLimitSet φ) := by
  have hv : s.vectorField (fun _ => ()) = fun _ x => f x := funext fun t => funext fun x => hF t x
  have h_in := mem_of_isForwardInvariant hΩ_inv hφ hφ₀
  intro a b ψ hψ hψa t ht
  -- `ψ` starts in `ω(φ) ⊆ Ω`, so it stays in `Ω`.
  have hψΩ := hΩ_inv a b ψ hψ
    (omegaLimitSet_subset_of_eventually_mem hΩ ((eventually_ge_atTop t₀).mono h_in) hψa)
  rw [mem_omegaLimitSet_iff] at hψa ⊢
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  -- Shrink `ε` by the worst-case Grönwall amplification over the whole segment.
  set C : ℝ := Real.exp (K * (b - a)) with hC_def
  have hC_pos : 0 < C := Real.exp_pos _
  have h_freq := hψa (ball (ψ a) (ε / C)) (ball_mem_nhds _ (div_pos hε hC_pos))
  rw [frequently_atTop] at h_freq ⊢
  intro T
  obtain ⟨r, hr_ge, hr⟩ := h_freq (max T t₀)
  have hr₀ : t₀ ≤ r := (le_max_right T t₀).trans hr_ge
  -- The trajectory restarted at time `r`, re-anchored to `a`.
  have hu : s.IsTrajectoryOn (fun _ => ()) (fun σ => φ (σ + (r - a))) (Icc a b) := by
    refine (hφ.comp_add (fun t t' => funext fun x => funext fun _ => by rw [hF, hF])
      (r - a)).mono fun σ hσ => ?_
    simp only [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_neg, mem_Ici]
    linarith [hσ.1]
  have h_cmp := hu.dist_le_mul_exp hψ (by rw [hv]; exact fun _ _ => hf)
    (fun σ hσ => h_in _ (by linarith [hσ.1])) hψΩ t ht
  simp only [show a + (r - a) = r by ring] at h_cmp
  refine ⟨r + (t - a), by linarith [(le_max_left T t₀).trans hr_ge, ht.1], hball ?_⟩
  have h_exp : Real.exp (K * (t - a)) ≤ C :=
    Real.exp_le_exp.mpr (by nlinarith [K.coe_nonneg, ht.1, ht.2])
  have h_close : dist (φ (r + (t - a))) (ψ t) < ε :=
    calc dist (φ (r + (t - a))) (ψ t)
        = dist (φ (t + (r - a))) (ψ t) := by rw [show r + (t - a) = t + (r - a) by ring]
      _ ≤ dist (φ r) (ψ a) * Real.exp (K * (t - a)) := h_cmp
      _ ≤ dist (φ r) (ψ a) * C := mul_le_mul_of_nonneg_left h_exp dist_nonneg
      _ < (ε / C) * C := mul_lt_mul_of_pos_right (mem_ball.mp hr) hC_pos
      _ = ε := div_mul_cancel₀ ε hC_pos.ne'
  exact mem_ball.mpr h_close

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
  (proof := /-- $V(\varphi(t))$ is nonincreasing
    (\cref{lem:continuousSystem-isTrajectoryOn-antitoneOn-of-fderiv-nonpos}; a function $C^1$ at
    the points of $\Omega$ is locally Lipschitz on $\Omega$) and bounded below on the compact
    $\Omega$, so it converges (\cref{lem:antitoneOn-exists-tendsto-atTop}).  Let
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
  -- `V` is nonincreasing along `φ`, and bounded below on the compact `Ω`: `V(φ(t)) → L`.
  obtain ⟨L, hL⟩ := AntitoneOn.exists_tendsto_atTop (f := V ∘ φ) (a := t₀)
    (fun a ha b _ hab =>
      (hφ.mono (J := Icc a b) fun _ hσ => ha.trans hσ.1).antitoneOn_of_fderiv_nonpos hV_lip
        (fun t ht => h_in t (ha.trans ht.1))
        (.of_forall fun t ht =>
          (hV_c1 _ (h_in t (ha.trans ht.1.le))).differentiableAt one_ne_zero)
        (.of_forall fun t ht =>
          (congrArg _ (hF t _)).trans_le (h_nonpos _ (h_in t (ha.trans ht.1.le))))
        ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
    ((hΩ.bddBelow_image fun x hx => (hV_c1 x hx).continuousAt.continuousWithinAt).mono
      (image_comp V φ _ ▸ image_mono (image_subset_iff.2 h_in)))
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

/-- **LaSalle's invariance principle.**  Let `Ω` be compact and forward invariant for the
time-invariant system `ẋ = f(x)`, `f` Lipschitz on `Ω`, and `V` a function `C¹` at the points of
`Ω` with `∇V · f ≤ 0` on `Ω`.  Every trajectory starting in `Ω` converges to any set `M`
containing the forward invariant subsets of `E = {x ∈ Ω | ∇V(x) · f(x) = 0}`.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), LaSalle's theorem. -/
@[blueprint "thm:continuousSystem-lasalle-invariance-principle"
  (title := "LaSalle's invariance principle")
  (statement := /-- Let $\dot x = f(x)$, let $\Omega$ be compact and forward invariant
    (\cref{def:continuousSystem-isForwardInvariant}) with $f$ Lipschitz on $\Omega$, and let $V$
    be $C^1$ at every point of $\Omega$ with $\nabla V \cdot f \le 0$ on $\Omega$.  Put
    \[
      E = \{x \in \Omega : \nabla V(x) \cdot f(x) = 0\},
    \]
    and let $M$ contain every forward invariant subset of $E$.  Then every trajectory $\varphi$ on
    $[t_0, \infty)$ with $\varphi(t_0) \in \Omega$ satisfies $\varphi(t) \to M$ as
    $t \to \infty$.

    Khalil takes $M$ to be the largest \emph{invariant} subset of $E$.  Here $M$ must absorb every
    \emph{forward} invariant subset, a larger family, so the hypothesis on $M$ is correspondingly
    stronger: backward invariance of $\omega(\varphi)$ would need solutions through its points to
    extend backwards in time.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), LaSalle's theorem. -/)
  (proof := /-- The $\omega$-limit set lies in $\Omega$, which is closed and contains the
    trajectory (\cref{lem:omegaLimitSet-subset-of-eventually-mem}), and $\nabla V \cdot f$
    vanishes on it (\cref{lem:continuousSystem-fderiv-apply-eq-zero-of-mem-omegaLimitSet}), so
    $\omega(\varphi) \subseteq E$.  It is forward invariant
    (\cref{lem:continuousSystem-isForwardInvariant-omegaLimitSet}), so
    $\omega(\varphi) \subseteq M$.  A trajectory confined to a compact set converges to every set
    containing its $\omega$-limit set (\cref{lem:tendsto-nhdsSet-of-omegaLimitSet-subset}). -/)]
theorem lasalle_invariance_principle {s : ContinuousSystem E Unit Y} {f : E → E}
    (hF : ∀ t x, s.F t x () = f x) {K : NNReal} {Ω M : Set E} (hf : LipschitzOnWith K f Ω)
    {V : E → ℝ} (hV_c1 : ∀ x ∈ Ω, ContDiffAt ℝ 1 V x) (hΩ : IsCompact Ω)
    (hΩ_inv : s.IsForwardInvariant (fun _ => ()) Ω) (h_nonpos : ∀ x ∈ Ω, fderiv ℝ V x (f x) ≤ 0)
    (hM : ∀ N ⊆ {x ∈ Ω | fderiv ℝ V x (f x) = 0}, s.IsForwardInvariant (fun _ => ()) N → N ⊆ M)
    {t₀ : ℝ} {φ : ℝ → E} (hφ : s.IsTrajectoryOn (fun _ => ()) φ (Ici t₀)) (hφ₀ : φ t₀ ∈ Ω) :
    Tendsto φ atTop (𝓝ˢ M) := by
  have h_ev : ∀ᶠ t in atTop, φ t ∈ Ω :=
    (eventually_ge_atTop t₀).mono (mem_of_isForwardInvariant hΩ_inv hφ hφ₀)
  -- `ω(φ) ⊆ E`: it lies in `Ω`, and `∇V · f` vanishes on it; it is forward invariant, so `⊆ M`.
  have h_sub_E : omegaLimitSet φ ⊆ {x ∈ Ω | fderiv ℝ V x (f x) = 0} := fun y hy =>
    ⟨omegaLimitSet_subset_of_eventually_mem hΩ.isClosed h_ev hy,
      fderiv_apply_eq_zero_of_mem_omegaLimitSet hF hf hV_c1 hΩ hΩ_inv h_nonpos hφ hφ₀ y hy⟩
  exact tendsto_nhdsSet_of_omegaLimitSet_subset hΩ h_ev
    (hM _ h_sub_E (isForwardInvariant_omegaLimitSet hF hf hΩ.isClosed hΩ_inv hφ hφ₀))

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
  (proof := /-- Extend $f$ from the neighbourhood $D$ to a globally Lipschitz $g$ (possible in
    finite dimension) and let $\psi$ be the solution of $\dot x = g(x)$ from $x(t_0)$ on
    $[t_0, \infty)$ (\cref{thm:exists-isIntegralCurveOn-Ici}).  Wherever $\psi$ stays in $D$ it
    solves $\dot x = f(x)$.  The set of times $t \in [t_0, T]$ with $\psi(t) \in \Omega$ is
    closed and contains $t_0$; if it contains $t < T$, then $\psi$ stays in $D$ on some
    $[t, t + \varepsilon]$, solves $\dot x = f(x)$ there, and so stays in $\Omega$ by invariance.
    Hence $\psi$ stays in $\Omega$ for all time and is a trajectory on $[t_0, \infty)$.  The given
    segment also stays in $\Omega$, and Grönwall on $\Omega$
    (\cref{thm:continuousSystem-isTrajectoryOn-dist-le-mul-exp}) shows that it agrees with
    $\psi$. -/)]
theorem isForwardCompleteOn_of_isCompact {s : ContinuousSystem E Unit Y} {f : E → E}
    (hF : ∀ t x, s.F t x () = f x) {Ω D : Set E} (hΩ : IsCompact Ω)
    (hΩ_inv : s.IsForwardInvariant (fun _ => ()) Ω) (hD : D ∈ 𝓝ˢ Ω) {K : NNReal}
    (hf : LipschitzOnWith K f D) (t₀ : ℝ) : s.IsForwardCompleteOn (fun _ => ()) t₀ Ω := by
  have hv : s.vectorField (fun _ => ()) = fun _ x => f x := funext fun t => funext fun x => hF t x
  have hΩD : Ω ⊆ D := subset_of_mem_nhdsSet hD
  -- A globally Lipschitz `g` equal to `f` on `D`, and the solution `ψ` of `ẋ = g(x)`.
  obtain ⟨g, hg, hfg⟩ := hf.extend_finite_dimension
  intro t₁ x ht₁ hx hx₀
  obtain ⟨ψ, hψ₀, hψ, -⟩ := exists_isIntegralCurveOn_Ici (f := fun _ y => g y)
    (hg.continuous.comp continuous_snd) (fun _ => hg) t₀ (x t₀)
  -- Wherever `ψ` stays in `D`, it is a trajectory of `s`.
  have h_traj : ∀ a b, t₀ ≤ a → (∀ σ ∈ Icc a b, ψ σ ∈ D) →
      s.IsTrajectoryOn (fun _ => ()) ψ (Icc a b) := fun a b ha hψD => by
    have h_eq : EqOn (fun σ => s.vectorField (fun _ => ()) σ (ψ σ)) (fun σ => g (ψ σ))
        (Icc a b) := fun σ hσ => by
      simp only [hv]
      exact hfg (hψD σ hσ)
    have h_sub : Icc a b ⊆ Ici t₀ := fun σ hσ => ha.trans hσ.1
    refine (isTrajectoryOn_iff_isIntegralCurveOn ordConnected_Icc
      ((hg.continuous.comp_continuousOn (hψ.continuousOn.mono h_sub)).congr h_eq)).2
      fun σ hσ => ?_
    rw [show s.vectorField (fun _ => ()) σ (ψ σ) = g (ψ σ) from h_eq hσ]
    exact (hψ σ (h_sub hσ)).mono h_sub
  -- `ψ` stays in `Ω`: leaving it would mean leaving it while still in `D`.
  have h_stay : ∀ T, Icc t₀ T ⊆ {σ | ψ σ ∈ Ω} := fun T =>
    IsClosed.Icc_subset_of_forall_mem_nhdsWithin
      (inter_comm (Icc t₀ T) _ ▸ (hψ.continuousOn.mono
        Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc hΩ.isClosed)
      (show ψ t₀ ∈ Ω from hψ₀ ▸ hx₀) fun σ ⟨hσΩ, hσ⟩ => by
        obtain ⟨u, hσu, hu⟩ := mem_nhdsGE_iff_exists_Icc_subset.1
          (((hψ.continuousOn σ hσ.1).mono (Ici_subset_Ici.2 hσ.1)).preimage_mem_nhdsWithin
            (mem_nhdsSet_iff_forall.1 hD _ hσΩ))
        have h_inv := hΩ_inv σ u ψ (h_traj σ u hσ.1 hu) hσΩ
        exact mem_of_superset (Ioo_mem_nhdsGT hσu) fun τ hτ => h_inv τ ⟨hτ.1.le, hτ.2.le⟩
  have hψ_traj : s.IsTrajectoryOn (fun _ => ()) ψ (Ici t₀) :=
    isTrajectoryOn_Ici_iff.2 fun T => h_traj t₀ T le_rfl fun σ hσ => hΩD (h_stay T hσ)
  -- The segment `x` also stays in `Ω`, where Grönwall makes it agree with `ψ`.
  refine ⟨ψ, hψ_traj, fun t ht => ?_⟩
  have h_cmp := (hψ_traj.mono Icc_subset_Ici_self).dist_le_mul_exp hx
    (by rw [hv]; exact fun _ _ => hf.mono hΩD) (fun σ hσ => h_stay t₁ hσ)
    (fun σ hσ => hΩ_inv t₀ t₁ x hx hx₀ σ hσ) t ht
  rw [hψ₀, dist_self, zero_mul] at h_cmp
  exact dist_le_zero.1 h_cmp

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
    \cref{thm:continuousSystem-lasalle-invariance-principle} with $M = \{x_{\mathrm{eq}}\}$
    applies. -/)]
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
  have h_fc := isForwardCompleteOn_of_isCompact hF hΩ hΩ_inv hD hf
  refine ⟨fun ε hε t₀ ht₀ => ?_, fun t₀ _ => ⟨δ, hδ, fun t₁ x ht hx hx₀ =>
    h_fc t₀ t₁ x ht hx (h_mem _ hx₀.2 (mem_ball_iff_norm.1 hx₀.1)), fun x hx hxC hx₀ => ?_⟩⟩
  · obtain ⟨δ', hδ', h_bound⟩ := h_us ε hε
    exact ⟨min δ δ', lt_min hδ hδ', fun t₁ x hx hxC hx₀ => h_bound t₀ ht₀ t₁ x hx
      (h_mem _ hxC (hx₀.trans_le (min_le_left _ _))) (hx₀.trans_le (min_le_right _ _))⟩
  · have h_lim := lasalle_invariance_principle hF (hf.mono (subset_of_mem_nhdsSet hD)) hV_c1 hΩ
      hΩ_inv h_nonpos (fun N hN hN_inv => hE N (fun y hy => ⟨(hN hy).1.1, (hN hy).1.2, (hN hy).2⟩)
        hN_inv) hx (h_mem _ hxC hx₀)
    rwa [nhdsSet_singleton] at h_lim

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
theorem locallyAsymptoticallyStable_of_lasalle [Nontrivial E] {s : ContinuousSystem E Unit Y}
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
    $\Omega_{V(x(t_0))}$ with $M = \{x_{\mathrm{eq}}\}$. -/)]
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
  have h_lim := lasalle_invariance_principle hF (hf.mono (subset_of_mem_nhdsSet (hD_sub _)))
    (fun y hy => hV_c1 y hy.1) (hV_sub (V (x t₀))) (hΩ_inv _) (fun y hy => h_nonpos y hy.1)
    (fun N hN hN_inv => hE (V (x t₀)) N
      (fun y hy => ⟨(hN hy).1.1, (hN hy).1.2, (hN hy).2⟩) hN_inv) hx ⟨hxC, le_rfl⟩
  rwa [nhdsSet_singleton] at h_lim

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
theorem globallyAsymptoticallyStable_of_lasalle [Nontrivial E] {s : ContinuousSystem E Unit Y}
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

end FiniteDimensional

end ContinuousSystem
