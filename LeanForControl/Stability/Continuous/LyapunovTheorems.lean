module

public import LeanForControl.Stability.Continuous.LyapunovFunctions
public import LeanForControl.Stability.Continuous.KLCharacterization
public import LeanForControl.Comparison.PositiveDefiniteBounds
public import LeanForControl.Comparison.DecaySystem
public import LeanForControl.Analysis.Continuity
public import LeanForControl.Analysis.SublevelSet
public import Architect

/-!
# `Stability.Continuous.LyapunovTheorems` — what the Lyapunov certificates certify

Lyapunov's direct method for `ẋ = f(t, x)`: the certificates of
`Stability.Continuous.LyapunovFunctions` imply the stability notions of
`Stability.Continuous.Defs`, relative to a forward invariant set `C` of initial states; the
classical statements are the case `C = univ`.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), Lyapunov's uniform stability and uniform
asymptotic stability theorems for time-varying systems.

## Main results

* `uniformlyStableOn_of_antitone`, `uniformlyAsymptoticallyStableOn_of_sub_le_integral` — the two
  arguments behind the certificate theorems, from the behaviour of `V` along trajectories alone,
  with no differentiability.
* `IsUniformLyapunovFunctionOn.uniformlyStableOn`, `IsUniformLyapunovFunction.uniformlyStable` — a
  uniform Lyapunov function certifies uniform stability (Khalil's uniform stability theorem).
* `IsStrictUniformLyapunovFunctionOn.uniformlyAsymptoticallyStableOn`,
  `IsStrictUniformLyapunovFunction.uniformlyAsymptoticallyStable` — a strict uniform Lyapunov
  function certifies uniform asymptotic stability (Khalil's uniform asymptotic stability
  theorem).
* The exponential certificate (`IsExponentialLyapunovFunctionOn.locallyExponentiallyStableOn`,
  `…globallyExponentiallyStableOn`) and the time-invariant global theorem
  (`globallyUniformlyAsymptoticallyStableOn_of_lyapunov`), each with its case `C = univ`.
* `locally/globallyAsymptoticallyStableOn_of_antitone_of_exists_lt` — time-invariant systems:
  decrease along solutions and strict decrease from every other state; with them the Lyapunov
  criteria via the upper Dini derivative along the flow (`…_of_diniDerivAlong_…`), and the `C¹`
  criteria relative to a set and on the whole space (`…_of_lyapunov`).

## The two arguments

* **Trapping.**  `V` does not increase along a trajectory, and `W₁(x) ≤ V(t, x) ≤ W₂(x)` with
  `W₁, W₂` independent of `t`.  A trajectory starting where `W₂` is small therefore keeps `V`
  small, and so `W₁` small: it cannot reach a sphere on which `W₁` is bounded below by a larger
  constant.  This gives uniform stability directly: to stay in the `ε`-ball, run the argument on
  a radius below `ε`.
* **Decay.**  If moreover `V` falls at the rate `W₃`, positive definite, a trajectory kept in a
  compact set away from `x_eq` loses at least `γ > 0` of `V` per unit time; as `V` starts below
  a uniform bound and stays nonnegative, it comes close to `x_eq` within a uniform time.

Only segment trajectories are used, so no solution is assumed to exist for all time.  For these
two arguments the state space is finite-dimensional and `C` closed near `x_eq`, because the
trapping and decay constants are minima of positive definite functions over small spheres and
annuli within `C`, which must be compact.
-/

@[expose] public section

open Set Filter Topology Metric

namespace ContinuousSystem

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-! ## Lyapunov's exponential stability theorem -/

/-- **The exponential estimate** of an exponential Lyapunov function, along any trajectory segment
that stays in its region `D`: `‖x(t) - x_eq‖ ≤ K ‖x(t₀) - x_eq‖ e^{-γ(t - t₀)}` with
`K = (k₂/k₁)^{1/a}` and `γ = c/a`, where `c` is the decay rate of `V` along trajectories
(`IsExponentialLyapunovFunctionOn.exists_comp_le_mul_exp`). -/
private lemma IsExponentialLyapunovFunctionOn.exists_estimate {s : ContinuousSystem E Unit Y}
    {V : ℝ → E → ℝ} {x_eq : E} {C D : Set E} {a : ℝ}
    (hV : s.IsExponentialLyapunovFunctionOn V x_eq C D a) :
    ∃ K > 0, ∃ γ > 0, ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ (t₁ : ℝ) (x : ℝ → E),
      s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ t₁) → (∀ τ ∈ Icc t₀ t₁, x τ ∈ D) →
        ∀ t ∈ Icc t₀ t₁, ‖x t - x_eq‖ ≤ K * ‖x t₀ - x_eq‖ * Real.exp (-γ * (t - t₀)) := by
  obtain ⟨k₁, hk₁, k₂, hk₂, _, _, hb⟩ := hV.bounds
  obtain ⟨c, hc, h_decay⟩ := hV.exists_comp_le_mul_exp
  have ha := hV.exponent_pos
  refine ⟨(k₂ / k₁) ^ (1 / a), Real.rpow_pos_of_pos (div_pos hk₂ hk₁) _, c / a,
    div_pos hc ha, fun t₀ ht₀ t₁ x hx h_in t ht => ?_⟩
  -- `k₁ ‖x(t) - x_eq‖ᵃ ≤ V(t, x(t)) ≤ V(t₀, x(t₀)) e^{-c(t - t₀)}`
  -- `≤ e^{-c(t - t₀)} k₂ ‖x(t₀) - x_eq‖ᵃ`.
  obtain ⟨h_low, -, -⟩ := hb t (ht₀.trans ht.1) (x t) (h_in t ht)
  obtain ⟨-, h_up, -⟩ := hb t₀ ht₀ (x t₀) (h_in t₀ ⟨le_rfl, ht.1.trans ht.2⟩)
  have h_main : k₁ * ‖x t - x_eq‖ ^ a ≤ Real.exp (-c * (t - t₀)) * (k₂ * ‖x t₀ - x_eq‖ ^ a) :=
    h_low.trans ((h_decay t₀ ht₀ t₁ x hx h_in t ht).trans ((mul_comm _ _).trans_le
      (mul_le_mul_of_nonneg_left h_up (Real.exp_pos _).le)))
  have h_pow : ‖x t - x_eq‖ ^ a ≤ k₂ / k₁ * Real.exp (-c * (t - t₀)) * ‖x t₀ - x_eq‖ ^ a := by
    have h_eq : k₁ * (k₂ / k₁ * Real.exp (-c * (t - t₀)) * ‖x t₀ - x_eq‖ ^ a) =
        Real.exp (-c * (t - t₀)) * (k₂ * ‖x t₀ - x_eq‖ ^ a) := by
      field_simp
    exact le_of_mul_le_mul_left (h_main.trans_eq h_eq.symm) hk₁
  -- Take `a`-th roots.
  refine (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) ha).1 (h_pow.trans_eq ?_)
  rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
    Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_mul (div_pos hk₂ hk₁).le,
    one_div_mul_cancel ha.ne', Real.rpow_one, ← Real.exp_mul,
    show -(c / a) * (t - t₀) * a = -c * (t - t₀) by field_simp]
  ring

/-- **Lyapunov's exponential stability theorem, relative to a forward invariant set** `C`: an
exponential Lyapunov function on a neighbourhood `D` of `x_eq` within `C` certifies local
exponential stability relative to `C`.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), the exponential stability theorem, for
`C = E`. -/
@[blueprint "thm:continuousSystem-isExponentialLyapunovFunction-locallyExponentiallyStableOn"
  (title := "Lyapunov's exponential stability theorem, relative to a set")
  (statement := /-- Let $C \subseteq E$ be forward invariant
    (\cref{def:continuousSystem-isForwardInvariant}).  If $V$ is an exponential Lyapunov function
    for $x_{\mathrm{eq}}$ on a neighbourhood $D$ of $x_{\mathrm{eq}}$ within $C$
    (\cref{def:continuousSystem-isExponentialLyapunovFunctionOn}), then $x_{\mathrm{eq}}$ is
    locally exponentially stable relative to $C$
    (\cref{def:continuousSystem-locallyExponentiallyStableOn}): for initial states in $C$ near
    $x_{\mathrm{eq}}$,
    \[
      \|x(t) - x_{\mathrm{eq}}\| \le \Bigl(\frac{k_2}{k_1}\Bigr)^{1/a}
        \|x(t_0) - x_{\mathrm{eq}}\|\, e^{-(k_3/(a k_2))(t - t_0)}.
    \]
    The state space is any Banach space.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), the exponential stability theorem,
    for $C = E$. -/)
  (proof := /-- The bounds give $\dot V \le -(k_3/k_2) V$, so
    $V(t, x(t)) \le V(t_0, x(t_0))\, e^{-(k_3/k_2)(t - t_0)}$ while the trajectory stays in $D$
    (\cref{lem:continuousSystem-isExponentialLyapunovFunction-exists-comp-le-mul-exp}); the
    sandwich and an $a$-th root give the estimate.  To stay in $D$, start in $C$ within
    $r/(K + 1)$ of $x_{\mathrm{eq}}$, where $\overline{B}(x_{\mathrm{eq}}, r) \cap C \subseteq D$
    and $K = (k_2/k_1)^{1/a}$.  The trajectory stays in $C$, by invariance, and at the first time
    it reached the sphere of radius $r$ the estimate would put it strictly inside. -/)]
theorem IsExponentialLyapunovFunctionOn.locallyExponentiallyStableOn
    {s : ContinuousSystem E Unit Y} {V : ℝ → E → ℝ} {x_eq : E} {C D : Set E} {a : ℝ}
    (hV : s.IsExponentialLyapunovFunctionOn V x_eq C D a)
    (hC : s.IsForwardInvariant (fun _ => ()) C) :
    s.LocallyExponentiallyStableOn C x_eq := by
  obtain ⟨K, hK, γ, hγ, h_est⟩ := hV.exists_estimate
  obtain ⟨r, hr, hrD⟩ := (nhdsWithin_hasBasis nhds_basis_closedBall C).mem_iff.mp hV.nhds
  have hD : ∀ y ∈ C, ‖y - x_eq‖ ≤ r → y ∈ D := fun y hyC hy =>
    hrD ⟨mem_closedBall_iff_norm.mpr hy, hyC⟩
  have hρ : 0 < r / (K + 1) := div_pos hr (by linarith)
  have hKρ : K * (r / (K + 1)) < r := by
    calc K * (r / (K + 1)) < (K + 1) * (r / (K + 1)) := mul_lt_mul_of_pos_right (lt_add_one K) hρ
      _ = r := mul_div_cancel₀ r (by linarith)
  refine ⟨r / (K + 1), hρ, K, hK, γ, hγ, fun t₀ ht₀ t₁ x hx hx₀ h_init => ?_⟩
  -- The trajectory stays in `C`, and never reaches the sphere of radius `r`, so it stays in `D`.
  have h_inC := hC t₀ t₁ x hx hx₀
  have h_trap : ∀ t ∈ Icc t₀ t₁, ‖x t - x_eq‖ < r := by
    intro t ht
    by_contra h_out
    push Not at h_out
    have h_start : ‖x t₀ - x_eq‖ < r := h_init.trans (div_lt_self hr (by linarith))
    obtain ⟨τ, hτ, hτ_eq, h_before⟩ := exists_first_sphere_hit
      ((hx.continuousOn ordConnected_Icc).mono (Icc_subset_Icc_right ht.2)) h_start
      ⟨ht.1, le_rfl⟩ h_out
    have h_seg := h_est t₀ ht₀ τ x (hx.mono (Icc_subset_Icc_right (hτ.2.trans ht.2)))
      (fun u hu => hD _ (h_inC u ⟨hu.1, hu.2.trans (hτ.2.trans ht.2)⟩) (h_before u hu)) τ
      ⟨hτ.1, le_rfl⟩
    have h_exp : Real.exp (-γ * (τ - t₀)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hτ.1]))
    have h_inside : ‖x τ - x_eq‖ < r :=
      calc ‖x τ - x_eq‖ ≤ K * ‖x t₀ - x_eq‖ * Real.exp (-γ * (τ - t₀)) := h_seg
        _ ≤ K * ‖x t₀ - x_eq‖ := mul_le_of_le_one_right (by positivity) h_exp
        _ < K * (r / (K + 1)) := mul_lt_mul_of_pos_left h_init hK
        _ < r := hKρ
    exact h_inside.ne hτ_eq
  exact h_est t₀ ht₀ t₁ x hx (fun u hu => hD _ (h_inC u hu) (h_trap u hu).le)

/-- **Lyapunov's exponential stability theorem**: an exponential Lyapunov function certifies local
exponential stability, with
`‖x(t) - x_eq‖ ≤ (k₂/k₁)^{1/a} ‖x(t₀) - x_eq‖ e^{-(k₃/(a k₂))(t - t₀)}` near `x_eq`.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), the exponential stability theorem. -/
@[blueprint "thm:continuousSystem-isExponentialLyapunovFunction-locallyExponentiallyStable"
  (title := "Lyapunov's exponential stability theorem")
  (statement := /-- If $V$ is an exponential Lyapunov function for $x_{\mathrm{eq}}$
    (\cref{def:continuousSystem-isExponentialLyapunovFunction}), then $x_{\mathrm{eq}}$ is locally
    exponentially stable (\cref{def:continuousSystem-locallyExponentiallyStable}): near
    $x_{\mathrm{eq}}$,
    \[
      \|x(t) - x_{\mathrm{eq}}\| \le \Bigl(\frac{k_2}{k_1}\Bigr)^{1/a}
        \|x(t_0) - x_{\mathrm{eq}}\|\, e^{-(k_3/(a k_2))(t - t_0)}.
    \]
    The state space is any Banach space.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), the exponential stability theorem. -/)
  (proof := /-- The case $C = E$ of
    \cref{thm:continuousSystem-isExponentialLyapunovFunction-locallyExponentiallyStableOn}, where
    invariance is trivial. -/)]
theorem IsExponentialLyapunovFunction.locallyExponentiallyStable {s : ContinuousSystem E Unit Y}
    {V : ℝ → E → ℝ} {x_eq : E} {D : Set E} {a : ℝ}
    (hV : s.IsExponentialLyapunovFunction V x_eq D a) :
    s.LocallyExponentiallyStable x_eq :=
  hV.locallyExponentiallyStableOn fun _ _ _ _ _ _ _ => mem_univ _

omit [CompleteSpace E] in
/-- **An exponential Lyapunov function survives a quadratically small change of the field.**  Let
`V` be an exponential Lyapunov function with exponent `2` for `s` on `D`, with
`‖∂V/∂x‖ ≤ c‖x - x_eq‖`, and let the field of `s'` differ from that of `s` by at most
`L‖x - x_eq‖²` within `r` of `x_eq`.  Then `V` is an exponential Lyapunov function for `s'` near
`x_eq`, at half the decay rate: the change in `V̇` is cubic, and absorbed by `-k₃‖x - x_eq‖²` on a
small ball.

This is the step shared by both directions of Khalil's theorem that the linearization
decides exponential stability (Lyapunov's indirect method and its converse), where one field is
the linearization of the other. -/
@[blueprint "lem:continuousSystem-isExponentialLyapunovFunction-of-norm-sub-le-sq"
  (title := "Exponential Lyapunov functions under a quadratically small change of the field")
  (latexEnv := "lemma")
  (statement := /-- Let $V$ be an exponential Lyapunov function with exponent $2$ for
    $\dot x = f(t, x)$ on $D$ (\cref{def:continuousSystem-isExponentialLyapunovFunction}), with
    $\|\partial V / \partial x(t, x)\| \le c\|x - x_{\mathrm{eq}}\|$ for $t \ge 0$, $x \in D$.  If
    $\|\tilde f(t, x) - f(t, x)\| \le L\|x - x_{\mathrm{eq}}\|^2$ for $t \ge 0$, $x \in D$ and
    $\|x - x_{\mathrm{eq}}\| < r$, where $c, L \ge 0$ and $r > 0$, then $V$ is an exponential
    Lyapunov function with exponent $2$ for $\dot x = \tilde f(t, x)$ on $D \cap B_\rho$ for some
    $\rho > 0$. -/)
  (proof := /-- Along $\tilde f$,
    $\dot V \le -k_3\|x - x_{\mathrm{eq}}\|^2 + cL\|x - x_{\mathrm{eq}}\|^3$, which is at most
    $-\tfrac{k_3}{2}\|x - x_{\mathrm{eq}}\|^2$ when
    $\|x - x_{\mathrm{eq}}\| < \rho = \min\{r, k_3/(2(cL + 1))\}$; the sandwich is unchanged. -/)]
theorem IsExponentialLyapunovFunction.of_norm_sub_le_sq {Y' : Type*} {s : ContinuousSystem E Unit Y}
    {s' : ContinuousSystem E Unit Y'} {V : ℝ → E → ℝ} {x_eq : E} {D : Set E}
    (hV : s.IsExponentialLyapunovFunction V x_eq D 2) {c L r : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L)
    (hr : 0 < r) (h_grad : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ D, ‖fderiv ℝ (V t) x‖ ≤ c * ‖x - x_eq‖)
    (h_close : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ D, ‖x - x_eq‖ < r →
      ‖s'.F t x () - s.F t x ()‖ ≤ L * ‖x - x_eq‖ ^ 2) :
    ∃ ρ > 0, s'.IsExponentialLyapunovFunction V x_eq (D ∩ ball x_eq ρ) 2 := by
  obtain ⟨k₁, hk₁, k₂, hk₂, k₃, hk₃, h_bounds⟩ := hV.bounds
  have hρ : 0 < min r (k₃ / (2 * (c * L + 1))) := lt_min hr (by positivity)
  have hV' := hV.mono
    (inter_mem hV.nhds (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x_eq hρ))) inter_subset_left
  refine ⟨_, hρ, hV'.nhds, hV'.differentiableAt, hV'.locallyLipschitzOn, two_pos, k₁, hk₁, k₂,
    hk₂, k₃ / 2, by positivity, fun t ht x hx => ?_⟩
  obtain ⟨h_low, h_up, h_lie⟩ := h_bounds t ht x hx.1
  refine ⟨h_low, h_up, ?_⟩
  rw [Real.rpow_two] at h_lie ⊢
  have hx_ρ := mem_ball_iff_norm.mp hx.2
  calc s'.lieDerivative V t x ()
      ≤ s.lieDerivative V t x () + ‖fderiv ℝ (V t) x‖ * ‖s'.F t x () - s.F t x ()‖ :=
        lieDerivative_le_add_norm_fderiv_mul (hV.differentiableAt t ht x hx.1)
    _ ≤ -(k₃ * ‖x - x_eq‖ ^ 2) + (c * ‖x - x_eq‖) * (L * ‖x - x_eq‖ ^ 2) :=
        add_le_add h_lie (mul_le_mul (h_grad t ht x hx.1)
          (h_close t ht x hx.1 (hx_ρ.trans_le (min_le_left _ _))) (norm_nonneg _)
          (mul_nonneg hc (norm_nonneg _)))
    _ = -(k₃ * ‖x - x_eq‖ ^ 2) + (c * L * ‖x - x_eq‖) * ‖x - x_eq‖ ^ 2 := by ring
    _ ≤ -(k₃ * ‖x - x_eq‖ ^ 2) + k₃ / 2 * ‖x - x_eq‖ ^ 2 := by
        -- The choice of `ρ`: `cL‖x - x_eq‖ ≤ k₃/2` on the ball.
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
        calc c * L * ‖x - x_eq‖
            ≤ (c * L + 1) * (k₃ / (2 * (c * L + 1))) :=
              mul_le_mul (by linarith) (hx_ρ.le.trans (min_le_right _ _)) (norm_nonneg _)
                (by positivity)
          _ = k₃ / 2 := by field_simp
    _ = -(k₃ / 2 * ‖x - x_eq‖ ^ 2) := by ring

/-- **Lyapunov's global exponential stability theorem, relative to a forward invariant set** `C`:
an exponential Lyapunov function on all of `C` certifies global exponential stability relative
to `C`; no trapping is needed.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), the exponential stability theorem, global case,
for `C = E`. -/
@[blueprint "thm:continuousSystem-isExponentialLyapunovFunction-globallyExponentiallyStableOn"
  (title := "Lyapunov's global exponential stability theorem, relative to a set")
  (statement := /-- Let $C \subseteq E$ be forward invariant
    (\cref{def:continuousSystem-isForwardInvariant}).  If $V$ is an exponential Lyapunov function
    for $x_{\mathrm{eq}}$ on $D = C$ within $C$
    (\cref{def:continuousSystem-isExponentialLyapunovFunctionOn}), then $x_{\mathrm{eq}}$ is
    globally exponentially stable relative to $C$
    (\cref{def:continuousSystem-globallyExponentiallyStableOn}).

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), the exponential stability theorem,
    global case, for $C = E$. -/)
  (proof := /-- A trajectory starting in $C$ stays in $C = D$, by invariance, so the estimate of
    \cref{thm:continuousSystem-isExponentialLyapunovFunction-locallyExponentiallyStableOn} holds
    on all of it. -/)]
theorem IsExponentialLyapunovFunctionOn.globallyExponentiallyStableOn
    {s : ContinuousSystem E Unit Y} {V : ℝ → E → ℝ} {x_eq : E} {C : Set E} {a : ℝ}
    (hV : s.IsExponentialLyapunovFunctionOn V x_eq C C a)
    (hC : s.IsForwardInvariant (fun _ => ()) C) :
    s.GloballyExponentiallyStableOn C x_eq := by
  obtain ⟨K, hK, γ, hγ, h_est⟩ := hV.exists_estimate
  exact ⟨K, hK, γ, hγ, fun t₀ ht₀ t₁ x hx hx₀ => h_est t₀ ht₀ t₁ x hx (hC t₀ t₁ x hx hx₀)⟩

/-- **Lyapunov's global exponential stability theorem**: an exponential Lyapunov function on the
whole space certifies global exponential stability; no trapping is needed.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), the exponential stability theorem, global case. -/
@[blueprint "thm:continuousSystem-isExponentialLyapunovFunction-globallyExponentiallyStable"
  (title := "Lyapunov's global exponential stability theorem")
  (statement := /-- If $V$ is an exponential Lyapunov function for $x_{\mathrm{eq}}$ on the whole
    space (\cref{def:continuousSystem-isExponentialLyapunovFunction} with $D = E$), then
    $x_{\mathrm{eq}}$ is globally exponentially stable
    (\cref{def:continuousSystem-globallyExponentiallyStable}).

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), the exponential stability theorem,
    global case. -/)
  (proof := /-- The case $C = E$ of
    \cref{thm:continuousSystem-isExponentialLyapunovFunction-globallyExponentiallyStableOn},
    where invariance is trivial. -/)]
theorem IsExponentialLyapunovFunction.globallyExponentiallyStable {s : ContinuousSystem E Unit Y}
    {V : ℝ → E → ℝ} {x_eq : E} {a : ℝ} (hV : s.IsExponentialLyapunovFunction V x_eq univ a) :
    s.GloballyExponentiallyStable x_eq :=
  hV.globallyExponentiallyStableOn fun _ _ _ _ _ _ _ => mem_univ _

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-! ## Trapping -/

omit [FiniteDimensional ℝ E] in
/-- **Trapping by a level set.**  Let `x` be a trajectory on `[t₀, t₁]` starting strictly inside
the `ρ`-sphere about `x_c`, on which `V ≥ d`.  If `V̇ ≤ 0` wherever the trajectory is inside the
sphere and above a level `η`, and `V(t₀, x(t₀))` and `η` are both below `d`, the trajectory never
reaches the sphere.  Here `V` is locally Lipschitz and differentiable on
`[t₀, t₁] × closedBall x_c ρ`. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-trapped-in-ball"
  (title := "Trapping by a level set")
  (latexEnv := "lemma")
  (statement := /-- Let $x$ be a trajectory on $[t_0, t_1]$
    (\cref{def:continuousSystem-isTrajectoryOn}) with $\|x(t_0) - x_c\| < \rho$, and let $V$ be
    locally Lipschitz on $[t_0, t_1] \times \overline{B}(x_c, \rho)$ and differentiable at its
    points.  Suppose that along the trajectory $V \ge d$ on the sphere $\|x - x_c\| = \rho$,
    $\max\{V(t_0, x(t_0)), \eta\} < d$, and $\dot V \le 0$ at the times of $(t_0, t_1)$ at which
    $\|x - x_c\| \le \rho$ and $V > \eta$.  Then $\|x(t) - x_c\| < \rho$ for all
    $t \in [t_0, t_1]$. -/)
  (proof := /-- At the first time $\tau$ the trajectory reached the sphere, $V \ge d$.  Up to
    $\tau$, $V$ can only fall while above $\eta$
    (\cref{lem:continuousSystem-isTrajectoryOn-le-max-of-lieDerivative-nonpos}), so
    $V(\tau, x(\tau)) \le \max\{V(t_0, x(t_0)), \eta\} < d$. -/)]
lemma IsTrajectoryOn.trapped_in_ball {s : ContinuousSystem E Unit Y} {V : ℝ → E → ℝ}
    {x_c : E} {ρ d η t₀ t₁ : ℝ} {x : ℝ → E}
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ t₁))
    (hV_lip : LocallyLipschitzOn (Icc t₀ t₁ ×ˢ closedBall x_c ρ) (Function.uncurry V))
    (hV : ∀ τ ∈ Icc t₀ t₁, ∀ y ∈ closedBall x_c ρ, DifferentiableAt ℝ (Function.uncurry V) (τ, y))
    (h_start : ‖x t₀ - x_c‖ < ρ)
    (h_level : max (V t₀ (x t₀)) η < d)
    (h_sphere : ∀ τ ∈ Icc t₀ t₁, ‖x τ - x_c‖ = ρ → d ≤ V τ (x τ))
    (h_dec : ∀ τ ∈ Ioo t₀ t₁, ‖x τ - x_c‖ ≤ ρ → η < V τ (x τ) →
      s.lieDerivative V τ (x τ) () ≤ 0) :
    ∀ t ∈ Icc t₀ t₁, ‖x t - x_c‖ < ρ := by
  intro t ht
  by_contra h_out
  -- The first time `τ ∈ [t₀, t]` at which `x` reaches the `ρ`-sphere.
  obtain ⟨τ, hτ, hτ_norm, h_before⟩ := exists_first_sphere_hit
    ((hx.continuousOn ordConnected_Icc).mono (Icc_subset_Icc_right ht.2)) h_start ⟨ht.1, le_rfl⟩
    (not_lt.mp h_out)
  have hτ_mem : τ ∈ Icc t₀ t₁ := ⟨hτ.1, hτ.2.trans ht.2⟩
  -- Up to `τ`, `V` falls whenever it is above `η`, so it stays below `d`.
  have h_ball : ∀ u ∈ Icc t₀ τ, x u ∈ closedBall x_c ρ := fun u hu =>
    mem_closedBall_iff_norm.2 (h_before u hu)
  have h_le := (hx.mono (Icc_subset_Icc_right hτ_mem.2)).le_max_of_lieDerivative_nonpos hV_lip
    (fun u hu => ⟨⟨hu.1, hu.2.trans hτ_mem.2⟩, h_ball u hu⟩)
    (.of_forall fun u hu =>
      hV u ⟨hu.1.le, hu.2.le.trans hτ_mem.2⟩ _ (h_ball u (Ioo_subset_Icc_self hu)))
    (.of_forall fun u hu => h_dec u ⟨hu.1, hu.2.trans_le hτ_mem.2⟩
      (h_before u (Ioo_subset_Icc_self hu)))
    τ ⟨hτ.1, le_rfl⟩
  exact (h_le.trans_lt h_level).not_ge (h_sphere τ hτ_mem hτ_norm)

/-! ## Lyapunov's uniform stability theorem -/

/-- **A compact set meets `C` in a compact set** where `C` agrees with its closure: if
`closure C ∩ U ⊆ C` and `B ⊆ U` is compact, then `B ∩ C` is compact. -/
private lemma isCompact_inter_of_closure_inter_subset {X : Type*} [TopologicalSpace X]
    {B C U : Set X}
    (hB : IsCompact B)
    (hBU : B ⊆ U)
    (hC_closed : closure C ∩ U ⊆ C) :
    IsCompact (B ∩ C) := by
  convert hB.inter_right isClosed_closure using 1
  exact Subset.antisymm (inter_subset_inter_right _ subset_closure)
    fun y hy => ⟨hy.1, hC_closed ⟨hy.2, hBU hy.1⟩⟩

omit [FiniteDimensional ℝ E] in
/-- **Trapping by decrease along trajectories.**  Let `C` be forward invariant relative to a set
containing the closed `r`-ball about `x_eq`, and `V ≥ m` on the `r`-sphere within `C`.  A
trajectory segment from the closed `r`-ball within `C` with `V(t₀, x(t₀)) < m`, along which `V`
does not increase while it stays in `A ⊇ closedBall x_eq r ∩ C`, never reaches the sphere. -/
private lemma norm_sub_lt_of_antitoneOn {s : ContinuousSystem E Unit Y} {V : ℝ → E → ℝ}
    {x_eq : E} {r m : ℝ} {A C U : Set E}
    (hrU : closedBall x_eq r ⊆ U)
    (hC : s.IsForwardInvariantWithin (fun _ => ()) U C)
    (hrA : closedBall x_eq r ∩ C ⊆ A)
    {t₀ t₁ : ℝ} {x : ℝ → E}
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ t₁))
    (hx₀ : x t₀ ∈ closedBall x_eq r ∩ C)
    (h_dec : ∀ τ, s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ τ) → MapsTo x (Icc t₀ τ) A →
      AntitoneOn (fun t => V t (x t)) (Icc t₀ τ))
    (h_sphere : ∀ t ∈ Icc t₀ t₁, ∀ y ∈ sphere x_eq r ∩ C, m ≤ V t y)
    (h_level : V t₀ (x t₀) < m) :
    ∀ t ∈ Icc t₀ t₁, ‖x t - x_eq‖ < r := by
  intro t ht
  -- `x(t₀)` is not on the sphere, where `V ≥ m`
  have h_start : ‖x t₀ - x_eq‖ < r := (mem_closedBall_iff_norm.1 hx₀.1).lt_of_ne fun h =>
    h_level.not_ge (h_sphere t₀ ⟨le_rfl, ht.1.trans ht.2⟩ _ ⟨mem_sphere_iff_norm.2 h, hx₀.2⟩)
  -- The first time `τ ∈ [t₀, t]` at which `x` reaches the `r`-sphere.
  by_contra h_out
  obtain ⟨τ, hτ, hτ_norm, h_before⟩ := exists_first_sphere_hit
    ((hx.continuousOn ordConnected_Icc).mono (Icc_subset_Icc_right ht.2)) h_start ⟨ht.1, le_rfl⟩
    (not_lt.mp h_out)
  have hτ_mem : τ ∈ Icc t₀ t₁ := ⟨hτ.1, hτ.2.trans ht.2⟩
  have hx_τ := hx.mono (Icc_subset_Icc_right hτ_mem.2)
  -- Up to `τ` the trajectory is in the closed `r`-ball, inside `U`, so it stays in `C`.
  have h_ball : ∀ u ∈ Icc t₀ τ, x u ∈ closedBall x_eq r := fun u hu =>
    mem_closedBall_iff_norm.2 (h_before u hu)
  have h_inC : ∀ u ∈ Icc t₀ τ, x u ∈ C := hC t₀ τ x hx_τ hx₀.2 fun u hu => hrU (h_ball u hu)
  -- `m ≤ V(τ, x(τ)) ≤ V(t₀, x(t₀)) < m`.
  refine h_level.not_ge ?_
  calc m ≤ V τ (x τ) := h_sphere τ hτ_mem _ ⟨mem_sphere_iff_norm.2 hτ_norm, h_inC τ ⟨hτ.1, le_rfl⟩⟩
    _ ≤ V t₀ (x t₀) := h_dec τ hx_τ (fun u hu => hrA ⟨h_ball u hu, h_inC u hu⟩) ⟨le_rfl, hτ.1⟩
      ⟨hτ.1, le_rfl⟩ hτ.1

/-- **Uniform stability from decrease along trajectories.**  Let `C` be closed and forward
invariant near `x_eq`: for a neighbourhood `U` of `x_eq`, `closure C ∩ U ⊆ C` and `C` is forward
invariant relative to `U`.  Let `D` be a neighbourhood of `x_eq` within `C`, and
`W₁(x) ≤ V(t, x) ≤ W₂(x)` on `D` for `t ≥ 0`, with `W₁, W₂` positive definite on `D`.  If
`t ↦ V(t, x(t))` is nonincreasing along every trajectory segment that starts in `C` and stays in
`D`, then `x_eq` is uniformly stable relative to `C`.  No differentiability of `V` is assumed.

Closedness of `C` near `x_eq` keeps `W₁` away from zero on the small spheres about `x_eq` within
`C`: for an open `C`, `W₁` may tend to zero towards its boundary, and the trapping fails.  A set
closed and invariant relative to an open neighbourhood of `x_eq` qualifies.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), the proof of the uniform stability theorem. -/
@[blueprint "thm:continuousSystem-uniformlyStableOn-of-antitone"
  (title := "Uniform stability from decrease along trajectories")
  (statement := /-- Let $E$ be finite-dimensional and $C \subseteq E$ closed and forward
    invariant near $x_{\mathrm{eq}}$: for a neighbourhood $U$ of $x_{\mathrm{eq}}$,
    $\overline{C} \cap U \subseteq C$ and $C$ is forward invariant relative to $U$
    (\cref{def:continuousSystem-isForwardInvariantWithin}).  Let $D$ be a neighbourhood of
    $x_{\mathrm{eq}}$ within $C$.  Let $W_1(x) \le V(t, x) \le W_2(x)$ for all $t \ge 0$,
    $x \in D$, with $W_1, W_2$ positive definite on $D$ (\cref{def:isPositiveDefiniteOn}).  If
    $t \mapsto V(t, x(t))$ is nonincreasing on $[t_0, t_1]$ for every trajectory $x$ on a
    segment $[t_0, t_1]$, $t_0 \ge 0$ (\cref{def:continuousSystem-isTrajectoryOn}), with
    $x(t_0) \in C$ and $x(t) \in D$ for $t \in [t_0, t_1]$, then $x_{\mathrm{eq}}$ is uniformly
    stable relative to $C$ (\cref{def:continuousSystem-uniformlyStableOn}).  No
    differentiability of $V$ is assumed.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), the proof of the uniform stability
    theorem. -/)
  (proof := /-- Given $\varepsilon$, take $r \le \varepsilon$ with
    $\overline{B}(x_{\mathrm{eq}}, r) \cap C \subseteq D$ and
    $\overline{B}(x_{\mathrm{eq}}, r) \subseteq U$.  On the sphere of radius $r$ within $C$,
    which is compact (it is closed: $C$ agrees with $\overline{C}$ inside $U$),
    $W_1 \ge m$ for some $m > 0$; by continuity of $W_2$ at
    $x_{\mathrm{eq}}$ there is $\delta \le r$ with $W_2 < m$ on the points of $C$ within
    $\delta$ of $x_{\mathrm{eq}}$.  If a trajectory starting there reached the sphere of
    radius $r$, then up to the first such time $\tau$ it stayed in
    $\overline{B}(x_{\mathrm{eq}}, r) \subseteq U$, hence in $C$ by invariance relative to $U$,
    and so in $\overline{B}(x_{\mathrm{eq}}, r) \cap C \subseteq D$; then
    \[
      m \le W_1(x(\tau)) \le V(\tau, x(\tau)) \le V(t_0, x(t_0)) \le W_2(x(t_0)) < m,
    \]
    a contradiction. -/)]
theorem uniformlyStableOn_of_antitone {s : ContinuousSystem E Unit Y} {V : ℝ → E → ℝ}
    {W₁ W₂ : E → ℝ} {x_eq : E} {C D : Set E}
    (hD : D ∈ 𝓝[C] x_eq)
    {U : Set E}
    (hU : U ∈ 𝓝 x_eq)
    (hC : s.IsForwardInvariantWithin (fun _ => ()) U C)
    (hC_closed : closure C ∩ U ⊆ C)
    (hW₁ : IsPositiveDefiniteOn W₁ x_eq D)
    (hW₂ : IsPositiveDefiniteOn W₂ x_eq D)
    (hV_lb : ∀ t : ℝ, 0 ≤ t → ∀ y ∈ D, W₁ y ≤ V t y)
    (hV_ub : ∀ t : ℝ, 0 ≤ t → ∀ y ∈ D, V t y ≤ W₂ y)
    (h_dec : ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ (t₁ : ℝ) (x : ℝ → E),
      s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ t₁) → x t₀ ∈ C → (∀ t ∈ Icc t₀ t₁, x t ∈ D) →
        AntitoneOn (fun t => V t (x t)) (Icc t₀ t₁)) :
    s.UniformlyStableOn C x_eq := by
  obtain ⟨R, hR, hRD⟩ := (nhdsWithin_hasBasis nhds_basis_closedBall C).mem_iff.mp hD
  obtain ⟨R', hR', hR'U⟩ := nhds_basis_closedBall.mem_iff.mp hU
  intro ε hε
  -- Step 1. A radius `r ≤ ε` whose closed ball lies in `U`, and within `C` in `D`.
  set r := min ε (min R R')
  have hr : 0 < r := lt_min hε (lt_min hR hR')
  have hrD : closedBall x_eq r ∩ C ⊆ D := (inter_subset_inter_left C
    (closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left R R')))).trans hRD
  have hrU : closedBall x_eq r ⊆ U :=
    (closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_right R R'))).trans hR'U
  -- Step 2. `W₁ ≥ m > 0` on the `r`-sphere within `C`, which is compact: inside `U`, `C` agrees
  -- with its closure.
  have h_sphere : sphere x_eq r ∩ C ⊆ D := fun y hy => hrD ⟨sphere_subset_closedBall hy.1, hy.2⟩
  obtain ⟨m, hm, hW₁_m⟩ := (isCompact_inter_of_closure_inter_subset (isCompact_sphere x_eq r)
    (sphere_subset_closedBall.trans hrU) hC_closed).exists_forall_le' (hW₁.1.mono h_sphere) (a := 0)
      fun y hy => hW₁.2.2 y (h_sphere hy) (ne_of_mem_sphere hy.1 hr.ne')
  -- Step 3. `W₂ < m` on the points of `C` near `x_eq`.
  have h_small : ∀ᶠ y in 𝓝[C] x_eq, W₂ y < m := by
    by_cases hx_eq : x_eq ∈ C
    · exact ((hW₂.1 x_eq (mem_of_mem_nhdsWithin hx_eq hD)).mono_of_mem_nhdsWithin hD).tendsto
        |>.eventually (gt_mem_nhds (hW₂.2.1 ▸ hm))
    · -- `x_eq ∉ closure C`, so no point of `C` is near `x_eq`.
      have h_far : x_eq ∉ closure C := fun h => hx_eq (hC_closed ⟨h, mem_of_mem_nhds hU⟩)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds h_far),
        self_mem_nhdsWithin] with y hy hyC
      exact absurd (subset_closure hyC) hy
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp h_small
  -- Step 4. A trajectory starting in `C` within `δ` never reaches the `r`-sphere: it starts with
  -- `V(t₀, x(t₀)) ≤ W₂(x(t₀)) < m`, and `V ≥ W₁ ≥ m` on the sphere within `C`.
  refine ⟨min δ r, lt_min hδ hr, fun t₀ ht₀ t₁ x hx hx₀ h_init t ht => ?_⟩
  have hx₀r : x t₀ ∈ closedBall x_eq r ∩ C :=
    ⟨mem_closedBall_iff_norm.2 (h_init.le.trans (min_le_right _ _)), hx₀⟩
  refine lt_of_lt_of_le (norm_sub_lt_of_antitoneOn hrU hC hrD hx hx₀r
    (fun τ hxτ hxD => h_dec t₀ ht₀ τ x hxτ hx₀ fun _ hu => hxD hu)
    (fun τ hτ y hy => (hW₁_m y hy).trans (hV_lb τ (ht₀.trans hτ.1) y (h_sphere hy)))
    ((hV_ub t₀ ht₀ _ (hrD hx₀r)).trans_lt
      (hδ_sub ⟨mem_ball_iff_norm.2 (h_init.trans_le (min_le_left _ _)), hx₀⟩)) t ht)
    (min_le_left ε (min R R'))

/-- **Lyapunov's uniform stability theorem, relative to a closed forward invariant set** `C`: a
uniform Lyapunov function on a neighbourhood of `x_eq` within `C` certifies uniform stability
relative to `C`.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), the uniform stability theorem, for `C = E`. -/
@[blueprint "thm:continuousSystem-isUniformLyapunovFunction-uniformlyStableOn"
  (title := "Lyapunov's uniform stability theorem, relative to a set")
  (statement := /-- Let $C \subseteq E$ be closed and forward invariant
    (\cref{def:continuousSystem-isForwardInvariant}).  If $V$ is a uniform Lyapunov function for
    $x_{\mathrm{eq}}$ on a neighbourhood $D$ of $x_{\mathrm{eq}}$ within $C$
    (\cref{def:continuousSystem-isUniformLyapunovFunctionOn}) on a system with state space
    $\mathbb{R}^n$, then $x_{\mathrm{eq}}$ is uniformly stable relative to $C$
    (\cref{def:continuousSystem-uniformlyStableOn}).

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), the uniform stability theorem, for
    $C = E$. -/)
  (proof := /-- $V$ does not increase along trajectories that stay in $D$
    (\cref{lem:continuousSystem-isLyapunovFunction-antitoneOn-comp}); apply
    \cref{thm:continuousSystem-uniformlyStableOn-of-antitone}. -/)]
theorem IsUniformLyapunovFunctionOn.uniformlyStableOn {s : ContinuousSystem E Unit Y}
    {V : ℝ → E → ℝ} {x_eq : E} {C D : Set E} (hV : s.IsUniformLyapunovFunctionOn V x_eq C D)
    (hC : s.IsForwardInvariant (fun _ => ()) C) (hC_closed : IsClosed C) :
    s.UniformlyStableOn C x_eq := by
  obtain ⟨W₁, hW₁, hV_lb⟩ := hV.lower
  obtain ⟨W₂, hW₂, hV_ub⟩ := hV.upper
  exact uniformlyStableOn_of_antitone hV.nhds univ_mem hC.isForwardInvariantWithin
    (fun _ hy => hC_closed.closure_subset hy.1) hW₁ hW₂ hV_lb hV_ub
    fun t₀ ht₀ t₁ x hx _ h_in => hV.antitoneOn_comp ht₀ hx h_in

/-- **Lyapunov's uniform stability theorem**: a uniform Lyapunov function certifies uniform
stability.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), the uniform stability theorem. -/
@[blueprint "thm:continuousSystem-isUniformLyapunovFunction-uniformlyStable"
  (title := "Lyapunov's uniform stability theorem")
  (statement := /-- If $V$ is a uniform Lyapunov function for $x_{\mathrm{eq}}$
    (\cref{def:continuousSystem-isUniformLyapunovFunction}) on a system with state space
    $\mathbb{R}^n$, then $x_{\mathrm{eq}}$ is uniformly stable
    (\cref{def:continuousSystem-uniformlyStable}).

    The sandwich $W_1(x) \le V(t, x) \le W_2(x)$ is what makes the conclusion uniform in $t_0$:
    $W_1$ and $W_2$ do not depend on $t$, so neither does the $\delta(\varepsilon)$ extracted
    from them.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), the uniform stability theorem. -/)
  (proof := /-- The case $C = E$ of
    \cref{thm:continuousSystem-isUniformLyapunovFunction-uniformlyStableOn}, where $E$ is closed
    and invariance is trivial. -/)]
theorem IsUniformLyapunovFunction.uniformlyStable [Nontrivial E] {s : ContinuousSystem E Unit Y}
    {V : ℝ → E → ℝ} {x_eq : E} {D : Set E} (hV : s.IsUniformLyapunovFunction V x_eq D) :
    s.UniformlyStable x_eq :=
  hV.uniformlyStableOn (fun _ _ _ _ _ _ _ => mem_univ _) isClosed_univ

/-! ## Lyapunov's uniform asymptotic stability theorem -/

/-- **Uniform asymptotic stability from decrease at a rate along trajectories.**  In the setting
of `uniformlyStableOn_of_antitone`, let `V` decrease at the rate `W₃`, positive definite on `D`:
`V(t₁, x(t₁)) - V(t₀, x(t₀)) ≤ -∫_{t₀}^{t₁} W₃(x(t)) dt` along every trajectory segment that
starts in `C` and stays in `D`.  Then `x_eq` is uniformly asymptotically stable relative to `C`.
No differentiability of `V` is assumed.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), the uniform asymptotic stability theorem; the
convergence argument is that of the Barbashin–Krasovskii theorem. -/
@[blueprint "thm:continuousSystem-uniformlyAsymptoticallyStableOn-of-sub-le-integral"
  (title := "Uniform asymptotic stability from decrease at a rate along trajectories")
  (statement := /-- Let $E$ be finite-dimensional, $C \subseteq E$ closed and forward invariant
    (\cref{def:continuousSystem-isForwardInvariant}), and $D$ a neighbourhood of
    $x_{\mathrm{eq}}$ within $C$.  Let $W_1(x) \le V(t, x) \le W_2(x)$ for all $t \ge 0$,
    $x \in D$, with $W_1, W_2, W_3$ positive definite on $D$ (\cref{def:isPositiveDefiniteOn}).
    If
    \[
      V(t_1, x(t_1)) - V(t_0, x(t_0)) \le -\int_{t_0}^{t_1} W_3(x(t))\,\mathrm{d}t
    \]
    for every trajectory $x$ on a segment $[t_0, t_1]$, $0 \le t_0 \le t_1$
    (\cref{def:continuousSystem-isTrajectoryOn}), with $x(t_0) \in C$ and $x(t) \in D$ for
    $t \in [t_0, t_1]$, then $x_{\mathrm{eq}}$ is uniformly asymptotically stable relative to
    $C$ (\cref{def:continuousSystem-uniformlyAsymptoticallyStableOn}).  No differentiability of
    $V$ is assumed.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), the uniform asymptotic stability
    theorem. -/)
  (proof := /-- $W_3 \ge 0$, so $V$ is nonincreasing along these trajectories, on every
    sub-segment (which starts in $C$ by invariance); uniform stability is
    \cref{thm:continuousSystem-uniformlyStableOn-of-antitone}.  For convergence, take $r$ with
    $\overline{B}(x_{\mathrm{eq}}, r) \cap C \subseteq D$ and $c = \delta(r)$: trajectories
    starting in $C$ within $c$ stay in $\overline{B}(x_{\mathrm{eq}}, r) \cap C$, a compact set
    on which $W_2 \le M$.  Given $\eta$, let $\delta = \delta(\eta)$; on the points of that
    compact set at distance at least $\delta$ from $x_{\mathrm{eq}}$, $W_3 \ge \gamma > 0$.  A
    trajectory that stayed at distance at least $\delta$ on $[t_0, t_0 + T]$, $T > M/\gamma$,
    would end with $0 \le V \le M - \gamma T < 0$; so it comes within $\delta$ by time $t_0 + T$
    and stays in the $\eta$-ball from then on. -/)]
theorem uniformlyAsymptoticallyStableOn_of_sub_le_integral {s : ContinuousSystem E Unit Y}
    {V : ℝ → E → ℝ} {W₁ W₂ W₃ : E → ℝ} {x_eq : E} {C D : Set E}
    (hD : D ∈ 𝓝[C] x_eq)
    (hC : s.IsForwardInvariant (fun _ => ()) C)
    (hC_closed : IsClosed C)
    (hW₁ : IsPositiveDefiniteOn W₁ x_eq D)
    (hW₂ : IsPositiveDefiniteOn W₂ x_eq D)
    (hW₃ : IsPositiveDefiniteOn W₃ x_eq D)
    (hV_lb : ∀ t : ℝ, 0 ≤ t → ∀ y ∈ D, W₁ y ≤ V t y)
    (hV_ub : ∀ t : ℝ, 0 ≤ t → ∀ y ∈ D, V t y ≤ W₂ y)
    (h_dec : ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ (t₁ : ℝ) (x : ℝ → E), t₀ ≤ t₁ →
      s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ t₁) → x t₀ ∈ C → (∀ t ∈ Icc t₀ t₁, x t ∈ D) →
        V t₁ (x t₁) - V t₀ (x t₀) ≤ -∫ t in t₀..t₁, W₃ (x t)) :
    s.UniformlyAsymptoticallyStableOn C x_eq := by
  -- Step 1. `W₃ ≥ 0`, so `V` does not increase along these trajectories: uniform stability.
  have h_us := uniformlyStableOn_of_antitone hD univ_mem hC.isForwardInvariantWithin
    (fun _ hy => hC_closed.closure_subset hy.1) hW₁ hW₂ hV_lb hV_ub
    fun t₀ ht₀ t₁ x hx hx₀ h_in a ha b hb hab => by
      have h_sub : Icc a b ⊆ Icc t₀ t₁ := Icc_subset_Icc ha.1 hb.2
      have h_ab := h_dec a (ht₀.trans ha.1) b x hab (hx.mono h_sub) (hC t₀ t₁ x hx hx₀ a ha)
        fun u hu => h_in u (h_sub hu)
      have h_nonneg : 0 ≤ ∫ u in a..b, W₃ (x u) :=
        intervalIntegral.integral_nonneg hab fun u hu => hW₃.nonneg (h_in u (h_sub hu))
      linarith
  refine ⟨h_us, ?_⟩
  -- Step 2. Trajectories from `C` within `c = δ(r)` stay in the compact `closedBall r ∩ C ⊆ D`,
  -- on which `W₂ ≤ M`.
  obtain ⟨r, hr, hrD⟩ := (nhdsWithin_hasBasis nhds_basis_closedBall C).mem_iff.mp hD
  obtain ⟨c, hc, h_c⟩ := h_us r hr
  have hK : IsCompact (closedBall x_eq r ∩ C) :=
    (isCompact_closedBall x_eq r).inter_right hC_closed
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hW₂.1.mono hrD)
  refine ⟨c, hc, fun η hη => ?_⟩
  -- Step 3. With `δ = δ(η)`, `W₃ ≥ γ > 0` on the points of `closedBall r ∩ C` outside the
  -- `δ`-ball.
  obtain ⟨δ, hδ, h_δ⟩ := h_us η hη
  obtain ⟨γ, hγ, h_rate⟩ := (hK.inter_right (isClosed_le continuous_const
    (continuous_id.sub continuous_const).norm : IsClosed {y : E | δ ≤ ‖y - x_eq‖})
    ).exists_forall_le' (hW₃.1.mono (inter_subset_left.trans hrD)) (a := 0)
    fun y hy => hW₃.2.2 y (hrD hy.1) fun h => by
      have h_far : δ ≤ ‖y - x_eq‖ := hy.2
      rw [h, sub_self, norm_zero] at h_far
      linarith
  have hT : 0 < (|M| + 1) / γ := by positivity
  refine ⟨(|M| + 1) / γ, hT, fun t₀ ht₀ t₁ x hx hx₀ h_init t ht => ?_⟩
  set T := (|M| + 1) / γ
  have hT_le : t₀ + T ≤ t₁ := ht.1.trans ht.2
  have h_inC : ∀ u ∈ Icc t₀ t₁, x u ∈ C := hC t₀ t₁ x hx hx₀
  have h_ball : ∀ u ∈ Icc t₀ t₁, x u ∈ closedBall x_eq r ∩ C := fun u hu =>
    ⟨mem_closedBall_iff_norm.2 (h_c t₀ ht₀ t₁ x hx hx₀ h_init u hu).le, h_inC u hu⟩
  -- Step 4. The trajectory comes within `δ` of `x_eq` by time `t₀ + T` ...
  obtain ⟨τ, hτ, hτ_in⟩ : ∃ τ ∈ Icc t₀ (t₀ + T), ‖x τ - x_eq‖ < δ := by
    by_contra h_never
    push Not at h_never
    have h_sub : Icc t₀ (t₀ + T) ⊆ Icc t₀ t₁ := Icc_subset_Icc_right hT_le
    have h_inD : ∀ u ∈ Icc t₀ (t₀ + T), x u ∈ D := fun u hu => hrD (h_ball u (h_sub hu))
    -- `V` falls by at least `γ T > M` on `[t₀, t₀ + T]`, but it starts below `M` and stays `≥ 0`.
    have h_drop := h_dec t₀ ht₀ (t₀ + T) x (by linarith) (hx.mono h_sub) hx₀ h_inD
    have h_int : ∫ _ in t₀..t₀ + T, γ ≤ ∫ u in t₀..t₀ + T, W₃ (x u) :=
      intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        ((hW₃.1.comp ((hx.mono h_sub).continuousOn ordConnected_Icc)
          h_inD).intervalIntegrable_of_Icc (by linarith))
        fun u hu => h_rate _ ⟨h_ball u (h_sub hu), h_never u hu⟩
    have h_γT : ∫ _ in t₀..t₀ + T, γ = |M| + 1 := by
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
      exact div_mul_cancel₀ _ hγ.ne'
    have hx₀_mem : t₀ ∈ Icc t₀ (t₀ + T) := ⟨le_rfl, by linarith⟩
    have hxT_mem : t₀ + T ∈ Icc t₀ (t₀ + T) := ⟨by linarith, le_rfl⟩
    linarith [hV_ub t₀ ht₀ _ (h_inD t₀ hx₀_mem), (Real.le_norm_self _).trans (hM _ (h_ball t₀
      (h_sub hx₀_mem))), le_abs_self M, hW₁.nonneg (h_inD _ hxT_mem),
      hV_lb (t₀ + T) (by linarith) _ (h_inD _ hxT_mem)]
  -- Step 5. ... and from then on it stays in the `η`-ball.
  exact h_δ τ (ht₀.trans hτ.1) t₁ x (hx.mono (Icc_subset_Icc_left hτ.1))
    (h_inC τ ⟨hτ.1, hτ.2.trans hT_le⟩) hτ_in t ⟨hτ.2.trans ht.1, ht.2⟩

omit [FiniteDimensional ℝ E] in
/-- **A rate bound on `V̇` integrates along trajectories**: if `V̇ ≤ -W₃` on `D` for a Lyapunov
function `V` and `W₃` continuous on `D`, then along a trajectory segment that stays in `D`,
`V(t₁, x(t₁)) - V(t₀, x(t₀)) ≤ -∫_{t₀}^{t₁} W₃(x(t)) dt`. -/
@[blueprint "lem:continuousSystem-isLyapunovFunction-sub-le-neg-integral"
  (title := "A rate bound on the derivative of a Lyapunov function integrates")
  (latexEnv := "lemma")
  (statement := /-- Let $V$ be a Lyapunov function on $D$ within $C$
    (\cref{def:continuousSystem-isLyapunovFunctionOn}) with $\dot V(t, x) \le -W_3(x)$ for all
    $t \ge 0$, $x \in D$, where $W_3$ is continuous on $D$.  Then every trajectory $x$ on a
    segment $[t_0, t_1]$ (\cref{def:continuousSystem-isTrajectoryOn}), $0 \le t_0 \le t_1$, with
    $x(\tau) \in D$ for $\tau \in [t_0, t_1]$ satisfies
    \[
      V(t_1, x(t_1)) - V(t_0, x(t_0)) \le -\int_{t_0}^{t_1} W_3(x(t))\,\mathrm{d}t.
    \] -/)
  (proof := /-- $t \mapsto -W_3(x(t))$ is continuous on $[t_0, t_1]$, hence integrable; apply
    \cref{lem:continuousSystem-isTrajectoryOn-sub-le-integral-of-lieDerivative-le}. -/)]
theorem IsLyapunovFunctionOn.sub_le_neg_integral {s : ContinuousSystem E Unit Y}
    {V : ℝ → E → ℝ} {x_eq : E} {C D : Set E} {W₃ : E → ℝ}
    (hV : s.IsLyapunovFunctionOn V x_eq C D)
    (hW₃ : ContinuousOn W₃ D)
    (h_lie : ∀ t : ℝ, 0 ≤ t → ∀ y ∈ D, s.lieDerivative V t y () ≤ -W₃ y)
    {t₀ t₁ : ℝ} {x : ℝ → E} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t₁)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ t₁)) (h_in : ∀ τ ∈ Icc t₀ t₁, x τ ∈ D) :
    V t₁ (x t₁) - V t₀ (x t₀) ≤ -∫ t in t₀..t₁, W₃ (x t) := by
  rw [← intervalIntegral.integral_neg]
  exact hx.sub_le_integral_of_lieDerivative_le ht hV.locallyLipschitzOn
    (fun τ hτ => ⟨ht₀.trans hτ.1, h_in τ hτ⟩)
    (.of_forall fun τ hτ =>
      hV.differentiableAt τ (ht₀.trans hτ.1.le) _ (h_in τ (Ioo_subset_Icc_self hτ)))
    ((hW₃.comp (hx.continuousOn ordConnected_Icc) h_in).neg.intervalIntegrable_of_Icc ht)
    (.of_forall fun τ hτ => h_lie τ (ht₀.trans hτ.1.le) _ (h_in τ (Ioo_subset_Icc_self hτ)))

/-- **Lyapunov's uniform asymptotic stability theorem, relative to a closed forward invariant
set** `C`: a strict uniform Lyapunov function on a neighbourhood of `x_eq` within `C` certifies
uniform asymptotic stability relative to `C`.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), the uniform asymptotic stability theorem, for
`C = E`. -/
@[blueprint "thm:continuousSystem-isStrictUniformLyapunovFunction-uniformlyAsymptoticallyStableOn"
  (title := "Lyapunov's uniform asymptotic stability theorem, relative to a set")
  (statement := /-- Let $C \subseteq E$ be closed and forward invariant
    (\cref{def:continuousSystem-isForwardInvariant}).  If $V$ is a strict uniform Lyapunov
    function for $x_{\mathrm{eq}}$ on a neighbourhood $D$ of $x_{\mathrm{eq}}$ within $C$
    (\cref{def:continuousSystem-isStrictUniformLyapunovFunctionOn}) on a system with state space
    $\mathbb{R}^n$, then $x_{\mathrm{eq}}$ is uniformly asymptotically stable relative to $C$
    (\cref{def:continuousSystem-uniformlyAsymptoticallyStableOn}).

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), the uniform asymptotic stability
    theorem, for $C = E$. -/)
  (proof := /-- The bound $\dot V \le -W_3$ integrates along trajectories that stay in $D$
    (\cref{lem:continuousSystem-isLyapunovFunction-sub-le-neg-integral}); apply
    \cref{thm:continuousSystem-uniformlyAsymptoticallyStableOn-of-sub-le-integral}. -/)]
theorem IsStrictUniformLyapunovFunctionOn.uniformlyAsymptoticallyStableOn
    {s : ContinuousSystem E Unit Y} {V : ℝ → E → ℝ} {x_eq : E} {C D : Set E}
    (hV : s.IsStrictUniformLyapunovFunctionOn V x_eq C D)
    (hC : s.IsForwardInvariant (fun _ => ()) C) (hC_closed : IsClosed C) :
    s.UniformlyAsymptoticallyStableOn C x_eq := by
  obtain ⟨W₁, hW₁, hV_lb⟩ := hV.lower
  obtain ⟨W₂, hW₂, hV_ub⟩ := hV.upper
  obtain ⟨W₃, hW₃, hV_strict⟩ := hV.strict
  exact uniformlyAsymptoticallyStableOn_of_sub_le_integral hV.nhds hC hC_closed hW₁ hW₂ hW₃
    hV_lb hV_ub fun t₀ ht₀ t₁ x ht hx _ h_in =>
      hV.sub_le_neg_integral hW₃.1 hV_strict ht₀ ht hx h_in

/-- **Lyapunov's uniform asymptotic stability theorem**: a strict uniform Lyapunov function
certifies uniform asymptotic stability.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), the uniform asymptotic stability
theorem.  Khalil's two "moreover" clauses
are not part of this conclusion: the explicit class `KL` bound, and the global case, when `D` is
the whole space and `W₁` is radially unbounded. -/
@[blueprint "thm:continuousSystem-isStrictUniformLyapunovFunction-uniformlyAsymptoticallyStable"
  (title := "Lyapunov's uniform asymptotic stability theorem")
  (statement := /-- If $V$ is a strict uniform Lyapunov function for $x_{\mathrm{eq}}$
    (\cref{def:continuousSystem-isStrictUniformLyapunovFunction}) on a system with state space
    $\mathbb{R}^n$, then $x_{\mathrm{eq}}$ is uniformly asymptotically stable
    (\cref{def:continuousSystem-uniformlyAsymptoticallyStable}).

    A strictly negative $\dot V$ alone would not do: $W_3$ must be bounded away from zero on
    each annulus, which is exactly what positive definiteness of a function of $x$ alone buys.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), the uniform asymptotic
    stability theorem.  Khalil's two
    ``moreover'' clauses are not part of this conclusion: the explicit class $\mathcal{KL}$
    bound, which the proof constructs, and the global case. -/)
  (proof := /-- The case $C = E$ of
    \cref{thm:continuousSystem-isStrictUniformLyapunovFunction-uniformlyAsymptoticallyStableOn},
    where $E$ is closed and invariance is trivial. -/)]
theorem IsStrictUniformLyapunovFunction.uniformlyAsymptoticallyStable [Nontrivial E]
    {s : ContinuousSystem E Unit Y} {V : ℝ → E → ℝ} {x_eq : E} {D : Set E}
    (hV : s.IsStrictUniformLyapunovFunction V x_eq D) :
    s.UniformlyAsymptoticallyStable x_eq :=
  hV.uniformlyAsymptoticallyStableOn (fun _ _ _ _ _ _ _ => mem_univ _) isClosed_univ

/-! ## Global asymptotic stability of a time-invariant system -/

/-- **Lyapunov's global asymptotic stability theorem, relative to a forward invariant set** `C`,
for a time-invariant system `ẋ = f(x)`: a `C¹` function `V`, positive definite on `C`, with
compact sublevel sets within `C` and `∇V · f < 0` on `C` away from `x_eq`, makes `x_eq` globally
uniformly asymptotically stable relative to `C`.

No hypothesis `f(x_eq) = 0` is needed, and `C` need not be closed: along a trajectory in `C`,
`V(x(t))` is least wherever `x(t) = x_eq`, so its derivative vanishes there.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), the Barbashin–Krasovskii theorem, for
`C = E`. -/
@[blueprint "thm:continuousSystem-globallyUniformlyAsymptoticallyStableOn-of-lyapunov"
  (title := "Lyapunov's global asymptotic stability theorem, relative to a set")
  (statement := /-- Let the state equation be $\dot x = f(x)$ with $f$ continuous, on
    $\mathbb{R}^n$, and let $C \subseteq \mathbb{R}^n$ be forward invariant
    (\cref{def:continuousSystem-isForwardInvariant}).  Let
    $V : \mathbb{R}^n \to \mathbb{R}$ be $C^1$, positive definite about $x_{\mathrm{eq}}$ on $C$
    (\cref{def:isPositiveDefiniteOn}), with compact sets $\{x \in C : V(x) \le c\}$ and
    $\nabla V(x) \cdot f(x) < 0$ for $x \in C$, $x \ne x_{\mathrm{eq}}$.  Then
    $x_{\mathrm{eq}}$ is globally uniformly asymptotically stable relative to $C$
    (\cref{def:continuousSystem-globallyUniformlyAsymptoticallyStableOn}).

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), the Barbashin--Krasovskii
    theorem, for $C = \mathbb{R}^n$. -/)
  (proof := /-- Trajectories starting in $C$ stay in $C$, and $V$ does not increase along them:
    where $x(t) \ne x_{\mathrm{eq}}$, $\nabla V \cdot f < 0$, and where
    $x(t) = x_{\mathrm{eq}}$, $t \mapsto V(x(t))$ is least, since $V \ge 0 = V(x_{\mathrm{eq}})$
    on $C$, so its derivative vanishes.  So a trajectory starting below every value $V$ takes
    on $C$ outside the $\varepsilon$-ball never leaves it.  Take $\delta(\varepsilon)$ the
    supremum of the radii $\rho \le \varepsilon$ such that on the points of $C$ in the closed
    $\rho$-ball $V$ lies strictly below those values: it is positive, since $V$ is bounded below
    by a positive constant on $C$ outside the $\varepsilon$-ball and small near
    $x_{\mathrm{eq}}$, and it tends to $\infty$, since $V$ is bounded on each ball and large on
    $C$ far out.  This is global uniform stability relative to $C$.

    For convergence from the points of $C$ in the $c$-ball, trajectories stay in the compact set
    $\{x \in C : V(x) \le M\}$, $M = \max_{\overline B(x_{\mathrm{eq}}, c)} V$, on which, outside
    the $\delta(\eta)$-ball, $\nabla V \cdot f \le -\gamma < 0$.  So $V$ falls at rate $\gamma$
    while the trajectory is outside
    (\cref{lem:continuousSystem-isTrajectoryOn-sub-le-integral-of-fderiv-le}), and since
    $V \ge 0$ on $C$ it enters the $\delta(\eta)$-ball by time $t_0 + M/\gamma + 1$; from then
    on it stays in the $\eta$-ball. -/)]
theorem globallyUniformlyAsymptoticallyStableOn_of_lyapunov
    {s : ContinuousSystem E Unit Y} {f : E → E} (hF : ∀ t x, s.F t x () = f x)
    (hf : Continuous f) {V : E → ℝ} {x_eq : E} {C : Set E} (hV_c1 : ContDiff ℝ 1 V)
    (hV_pos : IsPositiveDefiniteOn V x_eq C)
    (hV_sub : ∀ c, IsCompact {x | x ∈ C ∧ V x ≤ c})
    (hV_neg : ∀ x ∈ C, x ≠ x_eq → fderiv ℝ V x (f x) < 0)
    (hC : s.IsForwardInvariant (fun _ => ()) C) :
    s.GloballyUniformlyAsymptoticallyStableOn C x_eq := by
  have hV : Differentiable ℝ V := hV_c1.differentiable one_ne_zero
  have hV_lip : LocallyLipschitzOn univ V := hV_c1.locallyLipschitz.locallyLipschitzOn
  have hV_cont : Continuous V := hV.continuous
  have h_far_closed : ∀ r : ℝ, IsClosed {y : E | r ≤ ‖y - x_eq‖} := fun r =>
    isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  -- Step 1. `V` does not increase along trajectories starting in `C`.  Away from `x_eq`,
  -- `∇V · f < 0`; where `x(τ) = x_eq`, `σ ↦ V(x(σ))` is least at `τ` (as `V ≥ 0` on `C`), so its
  -- derivative there vanishes.
  have h_dec : ∀ {a b : ℝ} {x : ℝ → E}, s.IsTrajectoryOn (fun _ => ()) x (Icc a b) → x a ∈ C →
      ∀ t ∈ Icc a b, V (x t) ≤ V (x a) := fun {a b x} hx hxa t ht => by
    have h_inC := hC a b x hx hxa
    refine hx.antitoneOn_of_fderiv_nonpos hV_lip (fun _ _ => mem_univ _)
      (.of_forall fun τ _ => hV _) ?_ ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
    filter_upwards [hx.ae_hasDerivAt] with τ hτ hmem
    rcases eq_or_ne (x τ) x_eq with h_eq | h_ne
    · have h_min : IsLocalMin (fun σ => V (x σ)) τ :=
        Filter.mem_of_superset (Icc_mem_nhds hmem.1 hmem.2) fun σ hσ => by
          change V (x τ) ≤ V (x σ)
          rw [h_eq, hV_pos.2.1]
          exact hV_pos.nonneg (h_inC σ hσ)
      exact (h_min.hasDerivAt_eq_zero ((hV (x τ)).hasFDerivAt.comp_hasDerivAt τ
        (hτ (by rwa [interior_Icc])))).le
    · rw [vectorField_apply, hF]
      exact (hV_neg _ (h_inC τ (Ioo_subset_Icc_self hmem)) h_ne).le
  -- Step 2. Trapping: a trajectory that starts in `C` below every value `V` takes on `C` outside
  -- the `ε`-ball never leaves it.
  have h_trap : ∀ {ε a b : ℝ} {x : ℝ → E}, s.IsTrajectoryOn (fun _ => ()) x (Icc a b) →
      x a ∈ C → (∀ z ∈ C, ε ≤ ‖z - x_eq‖ → V (x a) < V z) → ∀ t ∈ Icc a b, ‖x t - x_eq‖ < ε :=
    fun hx hxa h_lt t ht => not_le.mp fun h_out =>
      absurd (h_dec hx hxa t ht) (h_lt _ (hC _ _ _ hx hxa t ht) h_out).not_ge
  -- Step 3. `δ(ε)` is the supremum of the radii `ρ ≤ ε` such that on the points of `C` in the
  -- closed `ρ`-ball `V` lies strictly below every value it takes on `C` outside the `ε`-ball.
  let S : ℝ → Set ℝ := fun ε => {ρ | ρ ∈ Icc 0 ε ∧
    ∀ y ∈ C, ∀ z ∈ C, ‖y - x_eq‖ ≤ ρ → ε ≤ ‖z - x_eq‖ → V y < V z}
  have hS_bdd : ∀ ε, BddAbove (S ε) := fun ε => ⟨ε, fun _ hρ => hρ.1.2⟩
  -- On `C` outside the `ε`-ball `V` is bounded below by some `m > 0` ...
  have h_far_pos : ∀ ε > 0, ∃ m > 0, ∀ z ∈ C, ε ≤ ‖z - x_eq‖ → m ≤ V z := fun ε hε => by
    obtain ⟨m₀, hm₀, h_le⟩ := ((hV_sub 1).inter_right (h_far_closed ε)).exists_forall_le'
      hV_cont.continuousOn (a := 0) fun z hz => hV_pos.2.2 z hz.1.1 fun h => by
        have h_far : ε ≤ ‖z - x_eq‖ := hz.2
        rw [h, sub_self, norm_zero] at h_far
        linarith
    refine ⟨min m₀ 1, lt_min hm₀ one_pos, fun z hzC hz => ?_⟩
    by_cases hz₁ : V z ≤ 1
    · exact (min_le_left _ _).trans (h_le z ⟨⟨hzC, hz₁⟩, hz⟩)
    · exact (min_le_right _ _).trans (not_le.mp hz₁).le
  -- ... so small balls qualify, and `δ(ε) > 0`.
  have hS_pos : ∀ ε > 0, ∃ ρ > 0, ρ ∈ S ε := fun ε hε => by
    obtain ⟨m, hm, h_m⟩ := h_far_pos ε hε
    obtain ⟨ρ₀, hρ₀, h_near⟩ := Metric.continuousAt_iff.mp hV_cont.continuousAt m hm
    have hρ_pos : 0 < min (ρ₀ / 2) ε := lt_min (half_pos hρ₀) hε
    refine ⟨min (ρ₀ / 2) ε, hρ_pos, ⟨hρ_pos.le, min_le_right _ _⟩, fun y _ z hzC hy hz => ?_⟩
    have h_dist : dist y x_eq < ρ₀ := by
      rw [dist_eq_norm]
      linarith [min_le_left (ρ₀ / 2) ε]
    have h_small := h_near h_dist
    rw [Real.dist_eq, hV_pos.2.1, sub_zero] at h_small
    exact (le_abs_self _).trans_lt (h_small.trans_le (h_m z hzC hz))
  let δ : ℝ → ℝ := fun ε => sSup (S ε)
  have hδ_pos : ∀ ε > 0, 0 < δ ε := fun ε hε => by
    obtain ⟨ρ, hρ_pos, hρ⟩ := hS_pos ε hε
    exact hρ_pos.trans_le (le_csSup (hS_bdd ε) hρ)
  -- Starting in `C` within `δ(ε)` traps the trajectory in the `ε`-ball, from any initial time.
  have h_trap_δ : ∀ ε > 0, ∀ {a b : ℝ} {x : ℝ → E},
      s.IsTrajectoryOn (fun _ => ()) x (Icc a b) → x a ∈ C → ‖x a - x_eq‖ < δ ε →
        ∀ t ∈ Icc a b, ‖x t - x_eq‖ < ε := fun ε hε {a b x} hx hxa h_init => by
    obtain ⟨ρ, -, hρ⟩ := hS_pos ε hε
    obtain ⟨ρ', hρ', h_lt⟩ := exists_lt_of_lt_csSup ⟨ρ, hρ⟩ h_init
    exact h_trap hx hxa fun z hzC hz => hρ'.2 _ hxa z hzC h_lt.le hz
  -- `δ(ε) → ∞`: every radius `R` qualifies once `ε` is large, since `V` is bounded on the
  -- `R`-ball and exceeds that bound on `C` far out.
  have hδ_tendsto : Tendsto δ atTop atTop := by
    refine tendsto_atTop.mpr fun R => ?_
    obtain ⟨B, hB⟩ :=
      (isCompact_closedBall x_eq (max R 0)).exists_bound_of_continuousOn hV_cont.continuousOn
    obtain ⟨ρ₁, hρ₁⟩ := (hV_sub B).isBounded.subset_closedBall x_eq
    refine eventually_atTop.mpr ⟨max (max R 0) (ρ₁ + 1), fun ε hε => ?_⟩
    have hR_mem : max R 0 ∈ S ε := by
      refine ⟨⟨le_max_right _ _, (le_max_left _ _).trans hε⟩, fun y _ z hzC hy hz => ?_⟩
      have hVy : V y ≤ B := (Real.le_norm_self _).trans (hB y (mem_closedBall_iff_norm.mpr hy))
      have hVz : B < V z := by
        by_contra h
        have h_in := mem_closedBall_iff_norm.mp (hρ₁ ⟨hzC, not_lt.mp h⟩)
        linarith [(le_max_right (max R 0) (ρ₁ + 1)).trans hε]
      exact hVy.trans_lt hVz
    exact (le_max_left R 0).trans (le_csSup (hS_bdd ε) hR_mem)
  refine ⟨⟨δ, hδ_pos, hδ_tendsto, fun ε hε t₀ _ t₁ x hx hx₀ h_init =>
    h_trap_δ ε hε hx hx₀ h_init⟩, fun c hc η hη => ?_⟩
  -- Step 4. From the `c`-ball, `V ≤ M`, and trajectories stay in the compact
  -- `{x ∈ C | V x ≤ M}` ...
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall x_eq c).exists_bound_of_continuousOn hV_cont.continuousOn
  have hM_ball : ∀ y : E, ‖y - x_eq‖ ≤ c → V y ≤ M := fun y hy =>
    (Real.le_norm_self _).trans (hM y (mem_closedBall_iff_norm.mpr hy))
  have hM_nonneg : 0 ≤ M := hV_pos.2.1.symm.le.trans (hM_ball x_eq (by simpa using hc.le))
  -- ... on which, outside the `δ(η)`-ball, `∇V · f ≤ -γ < 0`.
  obtain ⟨γ, hγ, h_rate⟩ := ((hV_sub M).inter_right (h_far_closed (δ η))).exists_forall_le'
    (f := fun y => -fderiv ℝ V y (f y))
    ((hV_c1.continuous_fderiv one_ne_zero).clm_apply hf).neg.continuousOn (a := 0)
    fun y hy => neg_pos.mpr (hV_neg y hy.1.1 fun h => by
      have h_far : δ η ≤ ‖y - x_eq‖ := hy.2
      rw [h, sub_self, norm_zero] at h_far
      linarith [hδ_pos η hη])
  have hT_pos : 0 < M / γ + 1 := add_pos_of_nonneg_of_pos (div_nonneg hM_nonneg hγ.le) one_pos
  refine ⟨M / γ + 1, hT_pos, fun t₀ _ t₁ x hx hx₀ h_init t ht => ?_⟩
  have hT_le : t₀ + (M / γ + 1) ≤ t₁ := ht.1.trans ht.2
  have hx_T := hx.mono (Icc_subset_Icc_right hT_le)
  have h_inC := hC t₀ (t₀ + (M / γ + 1)) x hx_T hx₀
  -- Step 5. `V` falls at rate `γ` while the trajectory is outside the `δ(η)`-ball, so it has
  -- entered that ball by time `t₀ + M / γ + 1`.
  obtain ⟨τ, hτ, hτ_in⟩ : ∃ τ ∈ Icc t₀ (t₀ + (M / γ + 1)), ‖x τ - x_eq‖ < δ η := by
    by_contra h_never
    push Not at h_never
    have h_drop := hx_T.sub_le_integral_of_fderiv_le (h := fun _ => -γ) (by linarith) hV_lip
      (fun _ _ => mem_univ _) (.of_forall fun τ _ => hV _) intervalIntegrable_const
      (.of_forall fun τ hτ => by
        have hτ' : τ ∈ Icc t₀ (t₀ + (M / γ + 1)) := Ioo_subset_Icc_self hτ
        rw [vectorField_apply, hF]
        linarith [show γ ≤ -fderiv ℝ V (x τ) (f (x τ)) from h_rate _
          ⟨⟨h_inC τ hτ', (h_dec hx_T hx₀ τ hτ').trans (hM_ball _ h_init.le)⟩, h_never τ hτ'⟩])
    have h_eq : ∫ _ in t₀..t₀ + (M / γ + 1), -γ = -(M + γ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      field_simp
      ring
    linarith [hM_ball _ h_init.le, hV_pos.nonneg (h_inC _ ⟨by linarith, le_rfl⟩)]
  -- Step 6. From then on the trajectory stays in the `η`-ball.
  exact h_trap_δ η hη (hx.mono (Icc_subset_Icc_left hτ.1))
    (hC t₀ t₁ x hx hx₀ τ ⟨hτ.1, hτ.2.trans hT_le⟩) hτ_in t ⟨hτ.2.trans ht.1, ht.2⟩

/-- **Lyapunov's global asymptotic stability theorem** for a time-invariant system
`ẋ = f(x)`: a `C¹` function `V`, positive definite on the whole space, with compact sublevel sets
and `∇V · f < 0` away from `x_eq`, makes `x_eq` globally uniformly asymptotically stable.

In `E`, compact sublevel sets is radial unboundedness of the continuous `V`.  No hypothesis
`f(x_eq) = 0` is needed: `x_eq` minimizes `V`, so `∇V(x_eq) = 0`.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), the Barbashin–Krasovskii theorem. -/
@[blueprint "thm:continuousSystem-globallyUniformlyAsymptoticallyStable-of-lyapunov"
  (title := "Lyapunov's global asymptotic stability theorem")
  (statement := /-- Let the state equation be $\dot x = f(x)$ with $f$ continuous, on
    $\mathbb{R}^n$.  Let $V : \mathbb{R}^n \to \mathbb{R}$ be $C^1$, positive definite about
    $x_{\mathrm{eq}}$ on all of $\mathbb{R}^n$ (\cref{def:isPositiveDefiniteOn}), with compact
    sublevel sets $\{V \le c\}$ (equivalently, radially unbounded) and
    $\nabla V(x) \cdot f(x) < 0$ for $x \ne x_{\mathrm{eq}}$.  Then $x_{\mathrm{eq}}$ is
    globally uniformly asymptotically stable
    (\cref{def:continuousSystem-globallyUniformlyAsymptoticallyStable}).

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), the Barbashin--Krasovskii
    theorem. -/)
  (proof := /-- The case $C = \mathbb{R}^n$ of
    \cref{thm:continuousSystem-globallyUniformlyAsymptoticallyStableOn-of-lyapunov}, where
    invariance is trivial. -/)]
theorem globallyUniformlyAsymptoticallyStable_of_lyapunov
    {s : ContinuousSystem E Unit Y} {f : E → E} (hF : ∀ t x, s.F t x () = f x)
    (hf : Continuous f) {V : E → ℝ} {x_eq : E} (hV_c1 : ContDiff ℝ 1 V)
    (hV_pos : IsPositiveDefiniteOn V x_eq univ) (hV_sub : ∀ c, IsCompact {x | V x ≤ c})
    (hV_neg : ∀ x, x ≠ x_eq → fderiv ℝ V x (f x) < 0) :
    s.GloballyUniformlyAsymptoticallyStable x_eq :=
  globallyUniformlyAsymptoticallyStableOn_of_lyapunov hF hf hV_c1 hV_pos
    (fun c => by simpa using hV_sub c) (fun x _ hx => hV_neg x hx) fun _ _ _ _ _ _ _ => mem_univ _

/-! ## Asymptotic stability from pointwise strict decrease

For a time-invariant system the decrease of `V` need not come at a rate: it is enough that `V`
does not increase along solutions and that from each state other than `x_eq` it drops strictly
at some positive time.  Continuous dependence on the initial state turns this into convergence.
The state space is relative: `f` is locally Lipschitz on an open set `D`, and `C ⊆ D` is forward
invariant relative to `D` and, for the local theorem, closed relative to `D`.  Both hypotheses
on `V` are asked only along trajectory segments in `C`.  The convergence argument is made once,
in the global theorem; the local theorem applies it to a compact sublevel set near `x_eq`. -/

omit [FiniteDimensional ℝ E] in
/-- **Decrease from every initial time**, for a time-invariant system `ẋ = f(x)`: if `V` does not
increase along the trajectory segments in `A` that start at time `0`, it does not increase along
those that start at any time. -/
private lemma antitoneOn_of_antitoneOn_Icc_zero {s : ContinuousSystem E Unit Y} {f : E → E}
    (hF : ∀ t x, s.F t x () = f x)
    {A : Set E}
    {V : E → ℝ}
    (h_dec : ∀ (t₁ : ℝ) (x : ℝ → E), s.IsTrajectoryOn (fun _ => ()) x (Icc 0 t₁) →
      MapsTo x (Icc 0 t₁) A → AntitoneOn (fun t => V (x t)) (Icc 0 t₁))
    {t₀ t₁ : ℝ} {x : ℝ → E}
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ t₁))
    (hxA : MapsTo x (Icc t₀ t₁) A) :
    AntitoneOn (fun t => V (x t)) (Icc t₀ t₁) := by
  intro a ha b hb hab
  -- the shifted trajectory `x (· + t₀)` starts at time `0`
  have hx' : s.IsTrajectoryOn (fun _ => ()) (fun t => x (t + t₀)) (Icc 0 (t₁ - t₀)) :=
    hx.comp_add_of_mapsTo (fun _ _ => funext₂ fun y u => by rw [hF, hF]) t₀ fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  simpa using h_dec (t₁ - t₀) _ hx' (fun t ht => hxA ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (a := a - t₀) ⟨by linarith [ha.1], by linarith [ha.2]⟩
    (b := b - t₀) ⟨by linarith [hb.1], by linarith [hb.2]⟩ (by linarith)

/-- **Global asymptotic stability from decrease along solutions and pointwise strict decrease**,
for a time-invariant system `ẋ = f(x)` with `f` locally Lipschitz on an open set `D`, relative to
`C ⊆ D` forward invariant relative to `D`.  Let `V` be positive definite on `C`, with compact
sublevel sets within `C`.  If `V` does not increase along trajectory segments in `C`, and from
each `y ≠ x_eq` of `C` it drops below `V(y)` at some positive time along every trajectory segment
in `C`, then `x_eq` is globally asymptotically stable relative to `C`.  `C` need not be closed:
the compact sublevel sets do its work. -/
@[blueprint "thm:continuousSystem-globallyAsymptoticallyStableOn-of-antitone-of-exists-lt"
  (title := "Global asymptotic stability from pointwise strict decrease")
  (statement := /-- Let $E$ be finite-dimensional and $\dot x = f(x)$ with $f$ locally Lipschitz
    on an open set $D$.  Let $C \subseteq D$ be forward invariant relative to $D$
    (\cref{def:continuousSystem-isForwardInvariantWithin}), let $x_{\mathrm{eq}} \in C$, and let
    $V$ be positive definite about $x_{\mathrm{eq}}$ on $C$ (\cref{def:isPositiveDefiniteOn})
    with compact sets $\{x \in C : V(x) \le b\}$ (\cref{ctds:sec:sets+functions:proper}).
    Suppose that $t \mapsto V(x(t))$ is nonincreasing on $[0, t_1]$ for every trajectory $x$ on
    $[0, t_1]$ (\cref{def:continuousSystem-isTrajectoryOn}) with values in $C$, and that for
    every $y \in C$, $y \ne x_{\mathrm{eq}}$, there is $h > 0$ with $V(x(h)) < V(y)$ for every
    trajectory $x$ on $[0, h]$ with $x(0) = y$ and values in $C$.  Then $x_{\mathrm{eq}}$ is
    globally asymptotically stable relative to $C$
    (\cref{def:continuousSystem-globallyAsymptoticallyStableOn}). -/)
  (proof := /-- Shifting time (\cref{lem:continuousSystem-isTrajectoryOn-comp-add}) reduces every
    initial time to $0$.  Each sublevel set $K_b = \{x \in C : V(x) \le b\}$ is compact and
    forward invariant relative to $D$: a trajectory segment from $K_b$ with values in $D$ stays
    in $C$, by invariance relative to $D$, so $V$ does not increase along it.  As
    $K_b \subseteq D$ is closed, $K_b$ is forward invariant
    (\cref{lem:continuousSystem-isForwardInvariantWithin-isForwardInvariant}), and trajectories
    from $K_b$ exist for all forward time
    (\cref{thm:continuousSystem-isForwardCompleteOn-of-mapsTo-isCompact}).

    \emph{Stability}: $V$ is bounded below by some $m > 0$ on the compact set of points of $K_1$
    outside the $\varepsilon$-ball, so $K_b$ lies in the $\varepsilon$-ball for
    $0 < b < \min(1, m)$; by continuity of $V$ at $x_{\mathrm{eq}}$ the points of $C$ in some
    $\delta$-ball lie in $K_b$.

    \emph{Convergence}: a trajectory from $y \in C$ stays in the compact set $K = K_{V(y)}$, and
    $V(x(t))$ does not increase.  If $x(t) \not\to x_{\mathrm{eq}}$, there are
    $t_k \to \infty$ with $x(t_k)$ outside a neighbourhood of $x_{\mathrm{eq}}$ and, passing to
    a subsequence, $x(t_k) \to z \in K$ with $z \ne x_{\mathrm{eq}}$; as $V(x(t))$ does not
    increase, $V(z) \le V(x(t))$ for every $t$.  The strict decrease at $z$ gives $h > 0$.  The
    solution $x_z$ from $z$ exists on $[0, h]$
    (\cref{thm:continuousSystem-exists-pos-mem-existenceInterval-of-isCompact}, extended by
    forward completeness from $K$) and stays in $K$; continuous dependence
    (\cref{thm:continuousSystem-tendstoUniformlyOn-of-tendsto-initial}) applied to
    $x(t_k + \cdot)$ on $[0, h]$ gives $V(x(t_k + h)) \to V(x_z(h)) < V(z)$, contradicting
    $V(x(t_k + h)) \ge V(z)$. -/)]
theorem globallyAsymptoticallyStableOn_of_antitone_of_exists_lt
    {s : ContinuousSystem E Unit Y} {f : E → E}
    (hF : ∀ t x, s.F t x () = f x)
    {D C : Set E}
    (hD : IsOpen D)
    (hf : LocallyLipschitzOn D f)
    (hCD : C ⊆ D)
    (hC : s.IsForwardInvariantWithin (fun _ => ()) D C)
    {V : E → ℝ}
    {x_eq : E}
    (hx_eq : x_eq ∈ C)
    (hV : IsPositiveDefiniteOn V x_eq C)
    (hV_proper : HasCompactSublevelsOn V C)
    (h_dec : ∀ (t₁ : ℝ) (x : ℝ → E), s.IsTrajectoryOn (fun _ => ()) x (Icc 0 t₁) →
      MapsTo x (Icc 0 t₁) C → AntitoneOn (fun t => V (x t)) (Icc 0 t₁))
    (h_lt : ∀ y ∈ C, y ≠ x_eq → ∃ h > 0, ∀ x : ℝ → E,
      s.IsTrajectoryOn (fun _ => ()) x (Icc 0 h) → x 0 = y → MapsTo x (Icc 0 h) C →
        V (x h) < V y) :
    s.GloballyAsymptoticallyStableOn C x_eq := by
  -- The sublevel sets `K b = {x ∈ C | V x ≤ b}` are compact and forward invariant: a segment from
  -- `K b` in `D` stays in `C`, where `V` does not increase; closed in the open `D`, `K b` traps.
  set K : ℝ → Set E := fun b => {x ∈ C | V x ≤ b}
  have hKD : ∀ b, K b ⊆ D := fun b y hy => hCD hy.1
  have hK_inv : ∀ b, s.IsForwardInvariant (fun _ => ()) (K b) := fun b => by
    refine IsForwardInvariantWithin.isForwardInvariant hD (hV_proper b).isClosed (hKD b) ?_
    intro a t₁ x hx hxa hxD t ht
    have hxC : MapsTo x (Icc a t₁) C := fun τ hτ => hC a t₁ x hx hxa.1 hxD τ hτ
    exact ⟨hxC ht, (antitoneOn_of_antitoneOn_Icc_zero hF h_dec hx hxC
      ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1).trans hxa.2⟩
  -- so solutions from `K b` exist for all forward time
  have hK_complete : ∀ b t₀, s.IsForwardCompleteOn (fun _ => ()) t₀ (K b) := fun b t₀ =>
    isForwardCompleteOn_of_mapsTo_isCompact hF hD hf (hV_proper b) (hKD b) subset_rfl
      fun t₁ x hx hx₀ _ t ht => hK_inv b t₀ t₁ x hx hx₀ t ht
  -- Small sublevel sets lie in small balls: `V` is bounded below by some `m > 0` on `K 1`
  -- outside the `ε`-ball.
  have h_small : ∀ ε > 0, ∃ b > 0, K b ⊆ ball x_eq ε := fun ε hε => by
    obtain ⟨m, hm, h_le⟩ := ((hV_proper 1).diff isOpen_ball).exists_forall_le' (a := 0)
      (hV.1.mono fun y hy => hy.1.1) fun y hy =>
        hV.2.2 y hy.1.1 fun h => hy.2 (h ▸ mem_ball_self hε : y ∈ ball x_eq ε)
    refine ⟨min 1 (m / 2), lt_min one_pos (half_pos hm), fun y hy => by_contra fun hy' => ?_⟩
    have := h_le y ⟨⟨hy.1, hy.2.trans (min_le_left _ _)⟩, hy'⟩
    linarith [hy.2.trans (min_le_right _ _)]
  refine ⟨fun ε hε t₀ _ => ?_, fun t₀ _ => ⟨fun t₁ x ht₁ hx hx₀ =>
    hK_complete (V (x t₀)) t₀ t₁ x ht₁ hx ⟨hx₀, le_rfl⟩, fun x hx hx₀ => ?_⟩⟩
  -- Stability: the points of `C` near `x_eq` lie in a sublevel set inside the `ε`-ball.
  · obtain ⟨b, hb, hbε⟩ := h_small ε hε
    obtain ⟨δ, hδ, hVδ⟩ := Metric.continuousWithinAt_iff.1 (hV.1 x_eq hx_eq) b hb
    refine ⟨δ, hδ, fun t₁ x hx hx₀C hx₀ t ht => ?_⟩
    have hVx₀ := hVδ hx₀C (by rwa [dist_eq_norm])
    rw [Real.dist_eq, hV.2.1, sub_zero] at hVx₀
    have hxt := hbε (hK_inv b t₀ t₁ x hx ⟨hx₀C, ((le_abs_self _).trans hVx₀.le)⟩ t ht)
    rwa [mem_ball, dist_eq_norm] at hxt
  -- Convergence.  The trajectory stays in the compact set `K (V (x t₀))`, where `V(x(t))`
  -- does not increase.
  set b := V (x t₀)
  have hxK : ∀ t ∈ Ici t₀, x t ∈ K b := fun t ht =>
    hK_inv b t₀ t x (hx.mono Icc_subset_Ici_self) ⟨hx₀, le_rfl⟩ t ⟨ht, le_rfl⟩
  have hVx : AntitoneOn (fun t => V (x t)) (Ici t₀) := fun t ht t' ht' htt' =>
    antitoneOn_of_antitoneOn_Icc_zero hF h_dec (hx.mono Icc_subset_Ici_self)
      (fun τ hτ => (hxK τ hτ.1).1) ⟨ht, htt'⟩
      ⟨ht.trans htt', le_rfl⟩ htt'
  -- Suppose not: at times `τ n → ∞` the trajectory is outside a neighbourhood `U` of `x_eq`,
  -- and a subsequence `x (τ (φ n))` converges to some `z ∈ K b`, `z ≠ x_eq`.
  by_contra h_not
  obtain ⟨U, hU, h_freq⟩ := not_tendsto_iff_exists_frequently_notMem.1 h_not
  obtain ⟨τ, hτ, hτU⟩ := exists_seq_forall_of_frequently
    (h_freq.and_eventually (eventually_ge_atTop t₀))
  obtain ⟨z, hzK, φ, hφ, hz⟩ := (hV_proper b).tendsto_subseq fun n => hxK (τ n) (hτU n).2
  have hz_ne : z ≠ x_eq := by
    rintro rfl
    obtain ⟨n, hn⟩ := (hz.eventually hU).exists
    exact (hτU (φ n)).1 hn
  -- `V(z)` is below every value of `V` along the trajectory.
  have hVz : ∀ t ∈ Ici t₀, V z ≤ V (x t) := fun t ht => by
    refine le_of_tendsto ((hV.1 z hzK.1).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hz, .of_forall fun n => (hxK _ (hτU (φ n)).2).1⟩)) ?_
    filter_upwards [(hτ.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop t)] with n hn
    exact hVx ht (ht.trans hn) hn
  -- The solution `y` from `z` exists and stays in `K b`; `V` drops along it by time `h`.
  obtain ⟨h, hh, h_lt_z⟩ := h_lt z hzK.1 hz_ne
  obtain ⟨T, hT, h_ex⟩ := exists_existenceTime_of_isCompact hF hD hf (hV_proper b) (hKD b)
  obtain ⟨y₀, hy₀, hy₀z⟩ := h_ex z hzK
  obtain ⟨y, hy, hyy₀⟩ := hK_complete b 0 T y₀ hT.le hy₀ (hy₀z ▸ hzK)
  have hy0 : y 0 = z := by rw [hyy₀ ⟨le_rfl, hT.le⟩, hy₀z]
  have hyh : s.IsTrajectoryOn (fun _ => ()) y (Icc 0 h) := hy.mono Icc_subset_Ici_self
  have hyK : MapsTo y (Icc 0 h) (K b) := fun t ht => hK_inv b 0 h y hyh (hy0 ▸ hzK) t ht
  -- Continuous dependence: the shifted trajectories `x (τ (φ n) + ·)` on `[0, h]` start at
  -- `x (τ (φ n)) → z = y 0`, so `x (τ (φ n) + h) → y h`.
  have h_unif := tendstoUniformlyOn_of_tendsto_initial hF (hV_proper b) (hf.mono (hKD b))
    (x := fun n t => x (t + τ (φ n))) (y := y)
    (fun n => hx.comp_add_of_mapsTo (fun _ _ => funext₂ fun y u => by rw [hF, hF]) (τ (φ n))
      fun t ht => (hτU (φ n)).2.trans (by linarith [ht.1]))
    (fun n t ht => hxK _ ((hτU (φ n)).2.trans (by linarith [ht.1]))) hyh hyK
    (by simp only [zero_add, hy0]; exact hz)
  -- By continuity of `V`, `V (x (h + τ (φ n))) → V (y h)`; each term is at least `V z`, so
  -- `V z ≤ V (y h)`, against the strict decrease at `z`.
  have hτh : ∀ n, h + τ (φ n) ∈ Ici t₀ := fun n => (hτU (φ n)).2.trans (by linarith)
  have h_lim : Tendsto (fun n => V (x (h + τ (φ n)))) atTop (𝓝 (V (y h))) :=
    (hV.1 _ (hyK ⟨hh.le, le_rfl⟩).1).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨h_unif.tendsto_at ⟨hh.le, le_rfl⟩, .of_forall fun n => (hxK _ (hτh n)).1⟩)
  exact (h_lt_z y hyh hy0 fun t ht => (hyK ht).1).not_ge
    (ge_of_tendsto' h_lim fun n => hVz _ (hτh n))

/-- **Local asymptotic stability from decrease along solutions and pointwise strict decrease**,
for a time-invariant system `ẋ = f(x)` with `f` locally Lipschitz on an open set `D`, relative to
`C ⊆ D` closed relative to `D` and forward invariant relative to `D`.  Let `V` be positive
definite on `S`, a neighbourhood of `x_eq ∈ C` within `C`.  If `V` does not increase along
trajectory segments in `C ∩ S`, and from each `y ≠ x_eq` of `C ∩ S` it drops below `V(y)` at
some positive time along every trajectory segment in `C ∩ S`, then `x_eq` is locally
asymptotically stable relative to `C`.  No derivative of `V` is involved. -/
@[blueprint "thm:continuousSystem-locallyAsymptoticallyStableOn-of-antitone-of-exists-lt"
  (title := "Local asymptotic stability from pointwise strict decrease")
  (statement := /-- Let $E$ be finite-dimensional and $\dot x = f(x)$ with $f$ locally Lipschitz
    on an open set $D$.  Let $C \subseteq D$ be forward invariant relative to $D$
    (\cref{def:continuousSystem-isForwardInvariantWithin}) with
    $\overline{C} \cap D \subseteq C$, let $x_{\mathrm{eq}} \in C$, and let $V$ be positive
    definite about $x_{\mathrm{eq}}$ (\cref{def:isPositiveDefiniteOn}) on a neighbourhood $S$ of
    $x_{\mathrm{eq}}$ within $C$.  Suppose that $t \mapsto V(x(t))$ is nonincreasing on
    $[0, t_1]$ for every trajectory $x$ on $[0, t_1]$
    (\cref{def:continuousSystem-isTrajectoryOn}) with values in $C \cap S$, and that for every
    $y \in C \cap S$, $y \ne x_{\mathrm{eq}}$, there is $h > 0$ with $V(x(h)) < V(y)$ for every
    trajectory $x$ on $[0, h]$ with $x(0) = y$ and values in $C \cap S$.  Then
    $x_{\mathrm{eq}}$ is locally asymptotically stable relative to $C$
    (\cref{def:continuousSystem-locallyAsymptoticallyStableOn}). -/)
  (proof := /-- \emph{Stability}: \cref{thm:continuousSystem-uniformlyStableOn-of-antitone} with
    $W_1 = W_2 = V$ on $C \cap S$ and $U = D$, after shifting time
    (\cref{lem:continuousSystem-isTrajectoryOn-comp-add}), gives uniform stability relative to
    $C$, hence stability (\cref{lem:continuousSystem-uniformlyStable-stableOn}).

    \emph{Convergence}: take $r > 0$ with $\overline{B}(x_{\mathrm{eq}}, r) \subseteq D$ and
    $\overline{B}(x_{\mathrm{eq}}, r) \cap C \subseteq S$.  The sphere of radius $r$ within $C$
    is compact, because $\overline{C} \cap D \subseteq C$, and $V$ is positive on it, so
    $V \ge m$ there for some $m > 0$; let $b = m/2$.  The set
    $K = \{x \in \overline{B}(x_{\mathrm{eq}}, r) \cap C : V(x) \le b\}$ is forward invariant
    relative to $D$: a trajectory segment from $K$ with values in $D$ stays in $C$, by
    invariance relative to $D$; while it is in the closed $r$-ball it is in $C \cap S$, where
    $V$ does not increase, so $V$ stays below $b < m$ and the segment never reaches the sphere.
    $V$ has compact sublevel sets on $K$: they are closed subsets of the compact set
    $\overline{B}(x_{\mathrm{eq}}, r) \cap C$, on which $V$ is continuous.
    \cref{thm:continuousSystem-globallyAsymptoticallyStableOn-of-antitone-of-exists-lt} with $K$
    in place of $C$ gives forward completeness and convergence from $K$, which contains the
    points of $C$ near $x_{\mathrm{eq}}$ by continuity of $V$. -/)]
theorem locallyAsymptoticallyStableOn_of_antitone_of_exists_lt
    {s : ContinuousSystem E Unit Y} {f : E → E}
    (hF : ∀ t x, s.F t x () = f x)
    {D C S : Set E}
    (hD : IsOpen D)
    (hf : LocallyLipschitzOn D f)
    (hCD : C ⊆ D)
    (hC_closed : closure C ∩ D ⊆ C)
    (hC : s.IsForwardInvariantWithin (fun _ => ()) D C)
    {V : E → ℝ}
    {x_eq : E}
    (hx_eq : x_eq ∈ C)
    (hS : S ∈ 𝓝[C] x_eq)
    (hV : IsPositiveDefiniteOn V x_eq S)
    (h_dec : ∀ (t₁ : ℝ) (x : ℝ → E), s.IsTrajectoryOn (fun _ => ()) x (Icc 0 t₁) →
      MapsTo x (Icc 0 t₁) (C ∩ S) → AntitoneOn (fun t => V (x t)) (Icc 0 t₁))
    (h_lt : ∀ y ∈ C ∩ S, y ≠ x_eq → ∃ h > 0, ∀ x : ℝ → E,
      s.IsTrajectoryOn (fun _ => ()) x (Icc 0 h) → x 0 = y → MapsTo x (Icc 0 h) (C ∩ S) →
        V (x h) < V y) :
    s.LocallyAsymptoticallyStableOn C x_eq := by
  -- Stability: the core argument with `W₁ = W₂ = V` on `C ∩ S` and `U = D`.
  refine ⟨(uniformlyStableOn_of_antitone (V := fun _ => V) (inter_mem self_mem_nhdsWithin hS)
    (hD.mem_nhds (hCD hx_eq)) hC hC_closed (hV.mono inter_subset_right)
    (hV.mono inter_subset_right) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    fun _ _ _ _ hx _ h_in => antitoneOn_of_antitoneOn_Icc_zero hF h_dec hx h_in).stableOn,
    fun t₀ ht₀ => ?_⟩
  -- Convergence.  A radius `r` whose closed ball lies in `D`, and within `C` in `S`.
  obtain ⟨R, hR, hRS⟩ := (nhdsWithin_hasBasis nhds_basis_closedBall C).mem_iff.mp hS
  obtain ⟨R', hR', hR'D⟩ := nhds_basis_closedBall.mem_iff.mp (hD.mem_nhds (hCD hx_eq))
  set r := min R R'
  have hr : 0 < r := lt_min hR hR'
  have hrD : closedBall x_eq r ⊆ D := (closedBall_subset_closedBall (min_le_right _ _)).trans hR'D
  have hrS : closedBall x_eq r ∩ C ⊆ C ∩ S := fun y hy =>
    ⟨hy.2, hRS ⟨closedBall_subset_closedBall (min_le_left _ _) hy.1, hy.2⟩⟩
  -- `V ≥ m > 0` on the `r`-sphere within `C`, which is compact: inside `D`, `C` agrees with its
  -- closure.
  have h_sphere : sphere x_eq r ∩ C ⊆ S := fun y hy =>
    (hrS ⟨sphere_subset_closedBall hy.1, hy.2⟩).2
  obtain ⟨m, hm, hV_m⟩ := (isCompact_inter_of_closure_inter_subset (isCompact_sphere x_eq r)
    (sphere_subset_closedBall.trans hrD) hC_closed).exists_forall_le' (hV.1.mono h_sphere) (a := 0)
      fun y hy => hV.2.2 y (h_sphere hy) (ne_of_mem_sphere hy.1 hr.ne')
  -- The compact set `K` of points of `C` in the closed `r`-ball with `V ≤ m / 2`.
  set K := {y ∈ closedBall x_eq r ∩ C | V y ≤ m / 2}
  have hKCS : K ⊆ C ∩ S := fun y hy => hrS hy.1
  -- `K` is forward invariant relative to `D`: a segment from `K` stays in `C`, and while it is
  -- in the closed `r`-ball `V` does not increase, so it never reaches the sphere.
  have hK_inv : s.IsForwardInvariantWithin (fun _ => ()) D K := by
    intro t₀ t₁ x hx hx₀ hxD
    have hxC : ∀ t ∈ Icc t₀ t₁, x t ∈ C := hC t₀ t₁ x hx hx₀.1.2 hxD
    have h_inside := norm_sub_lt_of_antitoneOn (V := fun _ => V) hrD hC hrS hx hx₀.1
      (fun _ hxτ hxA => antitoneOn_of_antitoneOn_Icc_zero hF h_dec hxτ hxA) (fun _ _ => hV_m)
      (hx₀.2.trans_lt (half_lt_self hm))
    intro t ht
    have h_anti := antitoneOn_of_antitoneOn_Icc_zero hF h_dec
      (hx.mono (Icc_subset_Icc_right ht.2)) fun u hu =>
      hrS ⟨mem_closedBall_iff_norm.2 (h_inside u ⟨hu.1, hu.2.trans ht.2⟩).le,
        hxC u ⟨hu.1, hu.2.trans ht.2⟩⟩
    exact ⟨⟨mem_closedBall_iff_norm.2 (h_inside t ht).le, hxC t ht⟩,
      (h_anti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1).trans hx₀.2⟩
  -- `K` has compact sublevel sets: `V` is continuous on the compact set `closedBall x_eq r ∩ C`,
  -- so it has compact sublevel sets there, and `K` is one of them, a closed subset.
  have hK_proper : HasCompactSublevelsOn V K := by
    -- inside `D`, `C` agrees with its closure
    have hB : IsCompact (closedBall x_eq r ∩ C) :=
      isCompact_inter_of_closure_inter_subset (isCompact_closedBall x_eq r) hrD hC_closed
    have h_closed (b : ℝ) : IsClosed {y ∈ closedBall x_eq r ∩ C | V y ≤ b} :=
      (hV.1.mono fun y hy => (hrS hy).2).preimage_isClosed_of_isClosed hB.isClosed isClosed_Iic
    exact HasCompactSublevelsOn.of_isClosed_subset
      (fun b => hB.of_isClosed_subset (h_closed b) (sep_subset _ _)) (sep_subset _ _)
      (h_closed _)
  -- The global theorem on `K`.
  obtain ⟨-, h_K⟩ := globallyAsymptoticallyStableOn_of_antitone_of_exists_lt (C := K) hF hD hf
    (fun y hy => hrD hy.1.1) hK_inv
    ⟨⟨mem_closedBall_self hr.le, hx_eq⟩, hV.2.1.trans_le (half_pos hm).le⟩
    (hV.mono fun y hy => (hKCS hy).2) hK_proper
    (fun t₁ x hx h_in => h_dec t₁ x hx (h_in.mono_right hKCS))
    fun y hy hne => (h_lt y (hKCS hy) hne).imp fun h ⟨hh, hV_h⟩ =>
      ⟨hh, fun x hx hx0 h_in => hV_h x hx hx0 (h_in.mono_right hKCS)⟩
  obtain ⟨h_complete, h_conv⟩ := h_K t₀ ht₀
  -- `K` contains the points of `C` near `x_eq`, by continuity of `V` at `x_eq`.
  have hK_nhds : K ∈ 𝓝[C] x_eq := by
    have hV_cont : ContinuousWithinAt V C x_eq :=
      (hV.1 x_eq (mem_of_mem_nhdsWithin hx_eq hS)).mono_of_mem_nhdsWithin hS
    filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x_eq hr),
      self_mem_nhdsWithin, hV_cont.tendsto.eventually (ge_mem_nhds (hV.2.1 ▸ half_pos hm))]
      with y hy hyC hyV
    exact ⟨⟨hy, hyC⟩, hyV⟩
  obtain ⟨c, hc, hcK⟩ := Metric.mem_nhdsWithin_iff.mp hK_nhds
  exact ⟨c, hc, fun t₁ x ht hx hx₀ => h_complete t₁ x ht hx (hcK hx₀),
    fun x hx hx₀ hx_c => h_conv x hx (hcK ⟨mem_ball_iff_norm.2 hx_c, hx₀⟩)⟩

/-! ## Lyapunov's criteria for time-invariant systems

The upper Dini derivative along the flow, `D⁺[s] V`, is the decrease test for a continuous `V`;
for a `C¹` function it is the Lie derivative `DV(x) f(x)`.  The Dini criteria are therefore the
general ones, and the `C¹` criteria, relative to `C` and on the whole space, follow from them.
No hypothesis `f(x_eq) = 0` is needed: positive definiteness and decrease of `V` already keep
the solution from `x_eq` there (`diniDerivAlong_eq_zero_of_diniDerivAlong_neg`). -/

/-- **The Dini derivative along the flow vanishes at the equilibrium.**  For `ẋ = f(x)` with `f`
locally Lipschitz on an open set `D`, let `C ⊆ D` be forward invariant relative to `D` and
`x_eq ∈ C`.  If `V` is positive definite on a neighbourhood of `x_eq` within `C` and
`D⁺[s] V < 0` at the points of `C` near `x_eq` other than `x_eq`, then the solution from `x_eq`
stays at `x_eq` for small times, and `D⁺[s] V x_eq = 0`.  No hypothesis `f(x_eq) = 0` is
needed. -/
@[blueprint "lem:continuousSystem-diniDerivAlong-eq-zero-of-diniDerivAlong-neg"
  (title := "The Dini derivative along the flow vanishes at the equilibrium")
  (latexEnv := "lemma")
  (statement := /-- Let $\dot x = f(x)$ with $f$ locally Lipschitz on an open set $D$, let
    $C \subseteq D$ be forward invariant relative to $D$
    (\cref{def:continuousSystem-isForwardInvariantWithin}), and $x_{\mathrm{eq}} \in C$.  If $V$
    is positive definite about $x_{\mathrm{eq}}$ on a neighbourhood of $x_{\mathrm{eq}}$ within
    $C$ (\cref{def:isPositiveDefiniteOn}) and $D^{+}_{F} V(x) < 0$
    (\cref{ctds:sec:lyap-stab-criteria:dini-along}) at the points $x \ne x_{\mathrm{eq}}$ of $C$
    near $x_{\mathrm{eq}}$, then $D^{+}_{F} V(x_{\mathrm{eq}}) = 0$. -/)
  (proof := /-- Let $S$ be a neighbourhood of $x_{\mathrm{eq}}$ within $C$ on which both
    hypotheses hold.  A trajectory $x$ from $x_{\mathrm{eq}}$ exists on some $[0, T]$
    (\cref{thm:continuousSystem-exists-pos-mem-existenceInterval-of-isCompact}), and for small
    times it stays in $D$ (\cref{thm:continuousSystem-exists-time-mapsTo-of-isCompact}), hence
    in $C$ by invariance relative to $D$, and by continuity in $S$.  Suppose
    $x(h_0) \ne x_{\mathrm{eq}}$ for such a small $h_0$, and let $t^{*}$ be the last time in
    $[0, h_0]$ with $x(t^{*}) = x_{\mathrm{eq}}$.  For $t^{*} < t \le h_0$ the trajectory stays
    on $[t, h_0]$ in $S \setminus \{x_{\mathrm{eq}}\}$, where $D^{+}_{F} V < 0$, so
    $V(x(h_0)) \le V(x(t))$
    (\cref{lem:continuousSystem-isTrajectoryOn-antitoneOn-of-diniDerivAlong-nonpos}).  Letting
    $t \downarrow t^{*}$ gives $0 < V(x(h_0)) \le V(x(t^{*})) = 0$, a contradiction.  So $x$
    stays at $x_{\mathrm{eq}}$ for small times, $V \circ x$ is constant there, and
    $D^{+}_{F} V(x_{\mathrm{eq}}) = D^{+}(V \circ x)(0) = 0$
    (\cref{ctds:sec:lyap-stab-criteria:dini-along-trajectory}). -/)]
theorem diniDerivAlong_eq_zero_of_diniDerivAlong_neg
    {s : ContinuousSystem E Unit Y} {f : E → E}
    (hF : ∀ t x, s.F t x () = f x)
    {D C : Set E}
    (hD : IsOpen D)
    (hf : LocallyLipschitzOn D f)
    (hCD : C ⊆ D)
    (hC : s.IsForwardInvariantWithin (fun _ => ()) D C)
    {V : E → ℝ}
    {x_eq : E}
    (hx_eq : x_eq ∈ C)
    (hV_pos : ∃ S ∈ 𝓝[C] x_eq, IsPositiveDefiniteOn V x_eq S)
    (hV_neg : ∀ᶠ x in 𝓝[C] x_eq, x ≠ x_eq → D⁺[s] V x < 0) :
    D⁺[s] V x_eq = 0 := by
  obtain ⟨S, hS, hV⟩ := hV_pos
  -- a ball about `x_eq` within which, on `C`, `V` is positive definite and `D⁺[s] V < 0` off `x_eq`
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhdsWithin_iff.mp (inter_mem hS hV_neg)
  -- a trajectory `z` from `x_eq` on some `[0, T₁]`, in `D` up to time `T₂`
  obtain ⟨T₁, hT₁, hex⟩ := exists_existenceTime_of_isCompact hF hD hf isCompact_singleton
    (singleton_subset_iff.2 (hCD hx_eq))
  obtain ⟨T₂, hT₂, hTD⟩ := exists_time_mapsTo_of_isCompact hF hD hf.continuousOn
    isCompact_singleton (singleton_subset_iff.2 (hCD hx_eq))
  obtain ⟨z, hz, hz₀⟩ := hex x_eq rfl
  -- and within `ε` of `x_eq` for times below `δ`
  obtain ⟨δ, hδ, hzδ⟩ := Metric.continuousWithinAt_iff.mp
    (hz.continuousOn ordConnected_Icc 0 (left_mem_Icc.2 hT₁.le)) ε hε
  set T := min (min T₁ T₂) (δ / 2)
  have hT : 0 < T := lt_min (lt_min hT₁ hT₂) (half_pos hδ)
  have hTT₁ : T ≤ T₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hzT := hz.mono (Icc_subset_Icc_right hTT₁)
  -- on `[0, T]` the trajectory stays in `D`, hence in `C` by invariance, and within `ε` of `x_eq`
  have hz_ball : MapsTo z (Icc 0 T) (ball x_eq ε ∩ C) := by
    intro t ht
    refine ⟨?_, hC 0 T z hzT (hz₀ ▸ hx_eq)
      (hTD T ((min_le_left _ _).trans (min_le_right _ _)) z hzT hz₀) t ht⟩
    rw [mem_ball, ← hz₀]
    refine hzδ ⟨ht.1, ht.2.trans hTT₁⟩ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ))
  -- the trajectory stays at `x_eq` on `[0, T]`
  have hz_eq : ∀ h₀ ∈ Icc 0 T, z h₀ = x_eq := by
    intro h₀ hh₀
    by_contra hne
    -- the last time `t⋆ ∈ [0, h₀]` at which `z` is at `x_eq`
    set Z := Icc 0 h₀ ∩ z ⁻¹' {x_eq}
    have hZ_bdd : BddAbove Z := bddAbove_Icc.mono inter_subset_left
    have hZ : sSup Z ∈ Z :=
      (((hzT.continuousOn ordConnected_Icc).mono (Icc_subset_Icc_right hh₀.2))
        |>.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).csSup_mem
          ⟨0, ⟨le_rfl, hh₀.1⟩, hz₀⟩ hZ_bdd
    have h_lt : sSup Z < h₀ := hZ.1.2.lt_of_ne fun h => hne (h ▸ hZ.2)
    -- after `t⋆`, `V` does not increase along `z`, which avoids `x_eq`
    have h_le : ∀ t ∈ Ioc (sSup Z) h₀, V (z h₀) ≤ V (z t) := by
      intro t ht
      have h_sub : Icc t h₀ ⊆ Icc 0 T :=
        Icc_subset_Icc (hZ.1.1.trans ht.1.le) hh₀.2
      refine (hzT.mono h_sub).antitoneOn_of_diniDerivAlong_nonpos hF hD hf
        (S := (ball x_eq ε ∩ C) \ {x_eq}) (fun y hy => hCD hy.1.2)
        (hV.1.mono fun y hy => (hεN hy.1).1) (fun y hy => ((hεN hy.1).2 hy.2).le)
        (fun u hu => ⟨hz_ball (h_sub hu), fun h_eq => (not_le.2 (ht.1.trans_le hu.1))
          (le_csSup hZ_bdd ⟨⟨hZ.1.1.trans (ht.1.trans_le hu.1).le, hu.2⟩, h_eq⟩)⟩)
        ⟨le_rfl, ht.2⟩ ⟨ht.2, le_rfl⟩ ht.2
    -- letting `t ↓ t⋆`: `0 < V (z h₀) ≤ V (z t⋆) = V x_eq = 0`
    have h_lim : Tendsto (fun t => V (z t)) (𝓝[>] (sSup Z)) (𝓝 (V (z (sSup Z)))) :=
      ((hV.1.comp (hzT.continuousOn ordConnected_Icc) fun t ht => (hεN (hz_ball ht)).1)
        _ ⟨hZ.1.1, hZ.1.2.trans hh₀.2⟩ |>.mono_of_mem_nhdsWithin
        (mem_of_superset (Ioc_mem_nhdsGT (h_lt.trans_le hh₀.2))
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hZ.1.1)))).tendsto
    have h_zero : V (z h₀) ≤ 0 := by
      rw [← hV.2.1, ← mem_singleton_iff.mp hZ.2]
      exact ge_of_tendsto h_lim (eventually_of_mem (Ioc_mem_nhdsGT h_lt) h_le)
    exact (hV.2.2 _ (hεN (hz_ball hh₀)).1 hne).not_ge h_zero
  -- so `V ∘ z` is constant near `0⁺`, and `D⁺[s] V x_eq = D⁺ (V ∘ z) 0 = 0`
  rw [← hz₀, ← hzT.diniDerivRight_eq_diniDerivAlong hF hD hf ⟨le_rfl, hT⟩ (hz₀ ▸ hCD hx_eq)]
  refine (diniDerivRight_congr ?_).trans (diniDerivRight_const (V (z 0)) 0)
  filter_upwards [Ioc_mem_nhdsGT hT] with h hh
  rw [zero_add, hz_eq h (Ioc_subset_Icc_self hh), hz₀]

/-- **Lyapunov criteria via the upper Dini derivative: stability.**  Let `f` be locally Lipschitz
on an open set `D` and `C ⊆ D` closed and forward invariant relative to `D`, with `x_eq ∈ C`.
If `V` is positive definite on a neighbourhood of `x_eq` within `C` and `D⁺[s] V ≤ 0` near `x_eq`
within `C`, then `x_eq` is stable relative to `C`.  Continuity of `V` near `x_eq` is part of
positive definiteness.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 2.13. -/
@[blueprint "ctds:cor:Lyapunov-Dini:stable"
  (title := "Lyapunov criteria via upper Dini derivatives: stability")
  (statement := /-- Let $E$ be finite-dimensional and $\dot x = f(x)$ with $f$ locally Lipschitz
    on an open set $D$.  Let $C \subseteq D$ be forward invariant relative to $D$
    (\cref{def:continuousSystem-isForwardInvariantWithin}) and closed relative to $D$, and
    $x_{\mathrm{eq}} \in C$.  If $V$ is positive definite about $x_{\mathrm{eq}}$ on a
    neighbourhood of $x_{\mathrm{eq}}$ within $C$ (\cref{def:isPositiveDefiniteOn}) and
    $D^{+}_{F} V \le 0$ (\cref{ctds:sec:lyap-stab-criteria:dini-along}) at the points of $C$
    near $x_{\mathrm{eq}}$, then $x_{\mathrm{eq}}$ is stable relative to $C$
    (\cref{def:continuousSystem-stableOn}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~2.13. -/)
  (proof := /-- Let $S \subseteq C$ be a neighbourhood of $x_{\mathrm{eq}}$ within $C$ on which
    both hypotheses hold.  $V$ does not increase along trajectory segments in $S$
    (\cref{lem:continuousSystem-isTrajectoryOn-antitoneOn-of-diniDerivAlong-nonpos}).  So
    \cref{thm:continuousSystem-uniformlyStableOn-of-antitone}, with $W_1 = W_2 = V$ on $S$ and
    $U = D$, gives uniform stability relative to $C$, hence stability
    (\cref{lem:continuousSystem-uniformlyStable-stableOn}). -/)]
theorem stableOn_of_diniDerivAlong_nonpos
    {s : ContinuousSystem E Unit Y} {f : E → E}
    (hF : ∀ t x, s.F t x () = f x)
    {D C : Set E}
    (hD : IsOpen D)
    (hf : LocallyLipschitzOn D f)
    (hCD : C ⊆ D)
    (hC_closed : closure C ∩ D ⊆ C)
    (hC : s.IsForwardInvariantWithin (fun _ => ()) D C)
    {V : E → ℝ}
    {x_eq : E}
    (hx_eq : x_eq ∈ C)
    (hV_pos : ∃ S ∈ 𝓝[C] x_eq, IsPositiveDefiniteOn V x_eq S)
    (hV_dec : ∀ᶠ x in 𝓝[C] x_eq, D⁺[s] V x ≤ 0) :
    s.StableOn C x_eq := by
  obtain ⟨S, hS, hV⟩ := hV_pos
  -- `N ⊆ S ∩ C`: a neighbourhood of `x_eq` within `C` on which both hypotheses hold
  set N := S ∩ C ∩ {x | D⁺[s] V x ≤ 0}
  have hN : N ∈ 𝓝[C] x_eq := inter_mem (inter_mem hS self_mem_nhdsWithin) hV_dec
  have hVN : IsPositiveDefiniteOn V x_eq N := hV.mono (inter_subset_left.trans inter_subset_left)
  -- `V` does not increase along trajectory segments in `N`
  refine (uniformlyStableOn_of_antitone (V := fun _ => V) hN (hD.mem_nhds (hCD hx_eq)) hC
    hC_closed hVN hVN (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    fun t₀ _ t₁ x hx _ hxN => ?_).stableOn
  exact hx.antitoneOn_of_diniDerivAlong_nonpos hF hD hf (S := N) (fun y hy => hCD hy.1.2) hVN.1
    (fun y hy => hy.2) hxN

/-- **`D⁺[s] V ≤ 0` wherever it is negative away from `x_eq`**: under the hypotheses of
`diniDerivAlong_eq_zero_of_diniDerivAlong_neg`, `D⁺[s] V` vanishes at `x_eq`, so it is
nonpositive on every set `N` on which it is negative at the points other than `x_eq`. -/
private lemma diniDerivAlong_nonpos_of_diniDerivAlong_neg
    {s : ContinuousSystem E Unit Y} {f : E → E}
    (hF : ∀ t x, s.F t x () = f x)
    {D C : Set E}
    (hD : IsOpen D)
    (hf : LocallyLipschitzOn D f)
    (hCD : C ⊆ D)
    (hC : s.IsForwardInvariantWithin (fun _ => ()) D C)
    {V : E → ℝ}
    {x_eq : E}
    (hx_eq : x_eq ∈ C)
    (hV_pos : ∃ S ∈ 𝓝[C] x_eq, IsPositiveDefiniteOn V x_eq S)
    (hV_neg : ∀ᶠ x in 𝓝[C] x_eq, x ≠ x_eq → D⁺[s] V x < 0)
    {N : Set E}
    (hN : ∀ y ∈ N, y ≠ x_eq → D⁺[s] V y < 0) :
    ∀ y ∈ N, D⁺[s] V y ≤ 0 := by
  intro y hy
  rcases eq_or_ne y x_eq with rfl | hne
  · exact (diniDerivAlong_eq_zero_of_diniDerivAlong_neg hF hD hf hCD hC hx_eq hV_pos hV_neg).le
  · exact (hN y hy hne).le

/-- **Lyapunov criteria via the upper Dini derivative: local asymptotic stability.**  As in
`stableOn_of_diniDerivAlong_nonpos`, with `D⁺[s] V < 0` near `x_eq` within `C`, away from `x_eq`:
then `x_eq` is locally asymptotically stable relative to `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 2.13. -/
@[blueprint "ctds:cor:Lyapunov-Dini:las"
  (title := "Lyapunov criteria via upper Dini derivatives: local asymptotic stability")
  (statement := /-- Let $E$, $f$, $D$, $C$ and $x_{\mathrm{eq}}$ be as in
    \cref{ctds:cor:Lyapunov-Dini:stable}.  If $V$ is positive definite about $x_{\mathrm{eq}}$
    on a neighbourhood of $x_{\mathrm{eq}}$ within $C$ (\cref{def:isPositiveDefiniteOn}) and
    $D^{+}_{F} V(x) < 0$ (\cref{ctds:sec:lyap-stab-criteria:dini-along}) at the points
    $x \ne x_{\mathrm{eq}}$ of $C$ near $x_{\mathrm{eq}}$, then $x_{\mathrm{eq}}$ is locally
    asymptotically stable relative to $C$
    (\cref{def:continuousSystem-locallyAsymptoticallyStableOn}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~2.13. -/)
  (proof := /-- Let $S \subseteq C$ be a neighbourhood of $x_{\mathrm{eq}}$ within $C$ on which
    both hypotheses hold.  At the equilibrium $D^{+}_{F} V(x_{\mathrm{eq}}) = 0$
    (\cref{lem:continuousSystem-diniDerivAlong-eq-zero-of-diniDerivAlong-neg}), so
    $D^{+}_{F} V \le 0$ on $S$ and $V$ does not increase along trajectory segments in $S$
    (\cref{lem:continuousSystem-isTrajectoryOn-antitoneOn-of-diniDerivAlong-nonpos}); and $V$
    drops strictly from each $y \ne x_{\mathrm{eq}}$ of $S$
    (\cref{lem:continuousSystem-exists-lt-of-diniDerivAlong-neg}).  Apply
    \cref{thm:continuousSystem-locallyAsymptoticallyStableOn-of-antitone-of-exists-lt}. -/)]
theorem locallyAsymptoticallyStableOn_of_diniDerivAlong_neg
    {s : ContinuousSystem E Unit Y} {f : E → E}
    (hF : ∀ t x, s.F t x () = f x)
    {D C : Set E}
    (hD : IsOpen D)
    (hf : LocallyLipschitzOn D f)
    (hCD : C ⊆ D)
    (hC_closed : closure C ∩ D ⊆ C)
    (hC : s.IsForwardInvariantWithin (fun _ => ()) D C)
    {V : E → ℝ}
    {x_eq : E}
    (hx_eq : x_eq ∈ C)
    (hV_pos : ∃ S ∈ 𝓝[C] x_eq, IsPositiveDefiniteOn V x_eq S)
    (hV_neg : ∀ᶠ x in 𝓝[C] x_eq, x ≠ x_eq → D⁺[s] V x < 0) :
    s.LocallyAsymptoticallyStableOn C x_eq := by
  obtain ⟨S, hS, hV⟩ := hV_pos
  -- `N ⊆ S`: a neighbourhood of `x_eq` within `C` on which both hypotheses hold
  set N := S ∩ {x | x ≠ x_eq → D⁺[s] V x < 0}
  have hN : N ∈ 𝓝[C] x_eq := inter_mem hS hV_neg
  have hVN : IsPositiveDefiniteOn V x_eq N := hV.mono inter_subset_left
  -- `D⁺[s] V ≤ 0` on `N`: it vanishes at `x_eq` and is negative elsewhere
  have h_nonpos : ∀ y ∈ N, D⁺[s] V y ≤ 0 := diniDerivAlong_nonpos_of_diniDerivAlong_neg hF hD hf
    hCD hC hx_eq ⟨S, hS, hV⟩ hV_neg fun y hy => hy.2
  refine locallyAsymptoticallyStableOn_of_antitone_of_exists_lt hF hD hf hCD hC_closed hC hx_eq
    hN hVN (fun t₁ x hx hxN => hx.antitoneOn_of_diniDerivAlong_nonpos hF hD hf (S := C ∩ N)
      (fun y hy => hCD hy.1) (hVN.1.mono inter_subset_right) (fun y hy => h_nonpos y hy.2) hxN)
    fun y hy hne => ?_
  -- `V` drops strictly from every other point of `C ∩ N`
  obtain ⟨h, hh, h_lt⟩ := exists_lt_of_diniDerivAlong_neg hF hD hf (hCD hy.1) (hy.2.2 hne)
  exact ⟨h, hh, fun x hx hx₀ _ => h_lt x hx hx₀⟩

/-- **Lyapunov criteria via the upper Dini derivative: global asymptotic stability.**  Let `f` be
locally Lipschitz on an open set `D` and `C ⊆ D` forward invariant relative to `D`, with
`x_eq ∈ C`.  If `V` is positive definite on `C`, has compact sublevel sets within `C`, and
`D⁺[s] V < 0` on `C` away from `x_eq`, then `x_eq` is globally asymptotically stable relative
to `C`.  `C` need not be closed relative to `D`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 2.13. -/
@[blueprint "ctds:cor:Lyapunov-Dini:gas"
  (title := "Lyapunov criteria via upper Dini derivatives: global asymptotic stability")
  (statement := /-- Let $E$ be finite-dimensional and $\dot x = f(x)$ with $f$ locally Lipschitz
    on an open set $D$.  Let $C \subseteq D$ be forward invariant relative to $D$
    (\cref{def:continuousSystem-isForwardInvariantWithin}) and $x_{\mathrm{eq}} \in C$.  If $V$
    is positive definite about $x_{\mathrm{eq}}$ on $C$ (\cref{def:isPositiveDefiniteOn}), proper
    on $C$ (\cref{ctds:sec:sets+functions:proper}), and $D^{+}_{F} V(x) < 0$
    (\cref{ctds:sec:lyap-stab-criteria:dini-along}) for all $x \in C$, $x \ne x_{\mathrm{eq}}$,
    then $x_{\mathrm{eq}}$ is globally asymptotically stable relative to $C$
    (\cref{def:continuousSystem-globallyAsymptoticallyStableOn}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~2.13. -/)
  (proof := /-- At the equilibrium $D^{+}_{F} V(x_{\mathrm{eq}}) = 0$
    (\cref{lem:continuousSystem-diniDerivAlong-eq-zero-of-diniDerivAlong-neg}), so
    $D^{+}_{F} V \le 0$ on $C$ and $V$ does not increase along trajectory segments in $C$
    (\cref{lem:continuousSystem-isTrajectoryOn-antitoneOn-of-diniDerivAlong-nonpos}); and $V$
    drops strictly from each $y \ne x_{\mathrm{eq}}$ of $C$
    (\cref{lem:continuousSystem-exists-lt-of-diniDerivAlong-neg}).  Apply
    \cref{thm:continuousSystem-globallyAsymptoticallyStableOn-of-antitone-of-exists-lt}. -/)]
theorem globallyAsymptoticallyStableOn_of_diniDerivAlong_neg
    {s : ContinuousSystem E Unit Y} {f : E → E}
    (hF : ∀ t x, s.F t x () = f x)
    {D C : Set E}
    (hD : IsOpen D)
    (hf : LocallyLipschitzOn D f)
    (hCD : C ⊆ D)
    (hC : s.IsForwardInvariantWithin (fun _ => ()) D C)
    {V : E → ℝ}
    {x_eq : E}
    (hx_eq : x_eq ∈ C)
    (hV_pos : IsPositiveDefiniteOn V x_eq C)
    (hV_proper : HasCompactSublevelsOn V C)
    (hV_neg : ∀ x ∈ C, x ≠ x_eq → D⁺[s] V x < 0) :
    s.GloballyAsymptoticallyStableOn C x_eq := by
  -- `D⁺[s] V ≤ 0` on `C`: it vanishes at `x_eq` and is negative elsewhere
  have h_nonpos : ∀ y ∈ C, D⁺[s] V y ≤ 0 := diniDerivAlong_nonpos_of_diniDerivAlong_neg hF hD hf
    hCD hC hx_eq ⟨C, self_mem_nhdsWithin, hV_pos⟩ (eventually_nhdsWithin_of_forall hV_neg) hV_neg
  refine globallyAsymptoticallyStableOn_of_antitone_of_exists_lt hF hD hf hCD hC hx_eq hV_pos
    hV_proper (fun t₁ x hx hxC => hx.antitoneOn_of_diniDerivAlong_nonpos hF hD hf hCD hV_pos.1
      h_nonpos hxC)
    fun y hy hne => ?_
  -- `V` drops strictly from every other point of `C`
  obtain ⟨h, hh, h_lt⟩ := exists_lt_of_diniDerivAlong_neg hF hD hf (hCD hy) (hV_neg y hy hne)
  exact ⟨h, hh, fun x hx hx₀ _ => h_lt x hx hx₀⟩

omit [FiniteDimensional ℝ E] in
/-- **The Dini derivative along the flow is the Lie derivative** of a `V` that is `C¹` on the
open set `D`: `D⁺[s] V x = DV(x) f(x)` at every `x ∈ D`. -/
private lemma diniDerivAlong_eq_fderiv_of_contDiffOn
    {s : ContinuousSystem E Unit Y} {f : E → E}
    (hF : ∀ t x, s.F t x () = f x)
    {D : Set E}
    (hD : IsOpen D)
    (hf : LocallyLipschitzOn D f)
    {V : E → ℝ}
    (hV : ContDiffOn ℝ 1 V D)
    {x : E}
    (hx : x ∈ D) :
    D⁺[s] V x = ((fderiv ℝ V x (f x) : ℝ) : EReal) :=
  diniDerivAlong_eq_fderiv hF hD hf hx
    ((hV.differentiableOn one_ne_zero).differentiableAt (hD.mem_nhds hx))

/-- **Lyapunov criteria relative to an invariant state space: stability.**  Let `f` be locally
Lipschitz on an open set `D`, `C ⊆ D` closed and forward invariant relative to `D`, `x_eq ∈ C`,
and `V` that is `C¹` on `D`.  If `V` is positive definite on a neighbourhood of `x_eq` within
`C` and `DV(x) f(x) ≤ 0` at the points of `C` near `x_eq`, then `x_eq` is stable relative to
`C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 2.11. -/
@[blueprint "ctds:cor:Lyapunov-invariant-set:stable"
  (title := "Lyapunov criteria relative to an invariant state space: stability")
  (statement := /-- Let $E$ be finite-dimensional and $\dot x = f(x)$ with $f$ locally Lipschitz
    on an open set $D$.  Let $C \subseteq D$ be forward invariant relative to $D$
    (\cref{def:continuousSystem-isForwardInvariantWithin}) and closed relative to $D$,
    $x_{\mathrm{eq}} \in C$, and $V : E \to \mathbb{R}$ continuously differentiable on $D$.  If
    \begin{enumerate}
      \item[(L1)] $V$ is positive definite about $x_{\mathrm{eq}}$ on a neighbourhood of
        $x_{\mathrm{eq}}$ within $C$ (\cref{def:isPositiveDefiniteOn}), and
      \item[(L2)] the Lie derivative satisfies $\mathcal{L}_{f} V(x) = DV(x)\, f(x) \le 0$ at
        the points of $C$ near $x_{\mathrm{eq}}$,
    \end{enumerate}
    then $x_{\mathrm{eq}}$ is stable relative to $C$ (\cref{def:continuousSystem-stableOn}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~2.11. -/)
  (proof := /-- On $C \subseteq D$, $D^{+}_{F} V = \mathcal{L}_{f} V$
    (\cref{ctds:sec:lyap-stab-criteria:dini-along-lie}); apply
    \cref{ctds:cor:Lyapunov-Dini:stable}. -/)]
theorem stableOn_of_lyapunov
    {s : ContinuousSystem E Unit Y} {f : E → E}
    (hF : ∀ t x, s.F t x () = f x)
    {D C : Set E}
    (hD : IsOpen D)
    (hf : LocallyLipschitzOn D f)
    (hCD : C ⊆ D)
    (hC_closed : closure C ∩ D ⊆ C)
    (hC : s.IsForwardInvariantWithin (fun _ => ()) D C)
    {V : E → ℝ}
    {x_eq : E}
    (hx_eq : x_eq ∈ C)
    (hV : ContDiffOn ℝ 1 V D)
    (hV_pos : ∃ S ∈ 𝓝[C] x_eq, IsPositiveDefiniteOn V x_eq S)
    (hV_dec : ∀ᶠ x in 𝓝[C] x_eq, fderiv ℝ V x (f x) ≤ 0) :
    s.StableOn C x_eq := by
  -- On `C ⊆ D` the Dini derivative along the flow is the Lie derivative `DV(x) f(x)`.
  refine stableOn_of_diniDerivAlong_nonpos hF hD hf hCD hC_closed hC hx_eq hV_pos ?_
  filter_upwards [hV_dec, self_mem_nhdsWithin] with x hx hxC
  rw [diniDerivAlong_eq_fderiv_of_contDiffOn hF hD hf hV (hCD hxC)]
  exact_mod_cast hx

/-- **Lyapunov criteria relative to an invariant state space: local asymptotic stability.**  As
in `stableOn_of_lyapunov`, with `DV(x) f(x) < 0` at the points `x ≠ x_eq` of `C` near `x_eq`:
then `x_eq` is locally asymptotically stable relative to `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 2.11. -/
@[blueprint "ctds:cor:Lyapunov-invariant-set:las"
  (title := "Lyapunov criteria relative to an invariant state space: local asymptotic stability")
  (statement := /-- Let $E$, $f$, $D$, $C$, $x_{\mathrm{eq}}$ and $V$ be as in
    \cref{ctds:cor:Lyapunov-invariant-set:stable}.  If
    \begin{enumerate}
      \item[(L1)] $V$ is positive definite about $x_{\mathrm{eq}}$ on a neighbourhood of
        $x_{\mathrm{eq}}$ within $C$ (\cref{def:isPositiveDefiniteOn}), and
      \item[(L3)] $\mathcal{L}_{f} V(x) = DV(x)\, f(x) < 0$ at the points
        $x \ne x_{\mathrm{eq}}$ of $C$ near $x_{\mathrm{eq}}$,
    \end{enumerate}
    then $x_{\mathrm{eq}}$ is locally asymptotically stable relative to $C$
    (\cref{def:continuousSystem-locallyAsymptoticallyStableOn}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~2.11. -/)
  (proof := /-- On $C \subseteq D$, $D^{+}_{F} V = \mathcal{L}_{f} V$
    (\cref{ctds:sec:lyap-stab-criteria:dini-along-lie}); apply
    \cref{ctds:cor:Lyapunov-Dini:las}. -/)]
theorem locallyAsymptoticallyStableOn_of_lyapunov
    {s : ContinuousSystem E Unit Y} {f : E → E}
    (hF : ∀ t x, s.F t x () = f x)
    {D C : Set E}
    (hD : IsOpen D)
    (hf : LocallyLipschitzOn D f)
    (hCD : C ⊆ D)
    (hC_closed : closure C ∩ D ⊆ C)
    (hC : s.IsForwardInvariantWithin (fun _ => ()) D C)
    {V : E → ℝ}
    {x_eq : E}
    (hx_eq : x_eq ∈ C)
    (hV : ContDiffOn ℝ 1 V D)
    (hV_pos : ∃ S ∈ 𝓝[C] x_eq, IsPositiveDefiniteOn V x_eq S)
    (hV_neg : ∀ᶠ x in 𝓝[C] x_eq, x ≠ x_eq → fderiv ℝ V x (f x) < 0) :
    s.LocallyAsymptoticallyStableOn C x_eq := by
  -- On `C ⊆ D` the Dini derivative along the flow is the Lie derivative `DV(x) f(x)`.
  refine locallyAsymptoticallyStableOn_of_diniDerivAlong_neg hF hD hf hCD hC_closed hC hx_eq
    hV_pos ?_
  filter_upwards [hV_neg, self_mem_nhdsWithin] with x hx hxC hne
  rw [diniDerivAlong_eq_fderiv_of_contDiffOn hF hD hf hV (hCD hxC)]
  exact_mod_cast hx hne

/-- **Lyapunov criteria relative to an invariant state space: global asymptotic stability.**  Let
`f` be locally Lipschitz on an open set `D`, `C ⊆ D` forward invariant relative to `D`,
`x_eq ∈ C`, and `V` `C¹` on `D`.  If `V` is positive definite on `C`, has compact sublevel sets
within `C`, and `DV(x) f(x) < 0` on `C` away from `x_eq`, then `x_eq` is globally
asymptotically stable relative to `C`.  `C` need not be closed relative to `D`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 2.11. -/
@[blueprint "ctds:cor:Lyapunov-invariant-set:gas"
  (title := "Lyapunov criteria relative to an invariant state space: global asymptotic stability")
  (statement := /-- Let $E$ be finite-dimensional and $\dot x = f(x)$ with $f$ locally Lipschitz
    on an open set $D$.  Let $C \subseteq D$ be forward invariant relative to $D$
    (\cref{def:continuousSystem-isForwardInvariantWithin}), $x_{\mathrm{eq}} \in C$, and
    $V : E \to \mathbb{R}$ continuously differentiable on $D$.  If
    \begin{enumerate}
      \item[(L4)] $V$ is positive definite about $x_{\mathrm{eq}}$ on $C$
        (\cref{def:isPositiveDefiniteOn}),
      \item[(L5)] $\mathcal{L}_{f} V(x) = DV(x)\, f(x) < 0$ for all $x \in C$,
        $x \ne x_{\mathrm{eq}}$, and
      \item[(L6)] $V$ is proper on $C$ (\cref{ctds:sec:sets+functions:proper}),
    \end{enumerate}
    then $x_{\mathrm{eq}}$ is globally asymptotically stable relative to $C$
    (\cref{def:continuousSystem-globallyAsymptoticallyStableOn}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~2.11. -/)
  (proof := /-- On $C \subseteq D$, $D^{+}_{F} V = \mathcal{L}_{f} V$
    (\cref{ctds:sec:lyap-stab-criteria:dini-along-lie}); apply
    \cref{ctds:cor:Lyapunov-Dini:gas}. -/)]
theorem globallyAsymptoticallyStableOn_of_lyapunov
    {s : ContinuousSystem E Unit Y} {f : E → E}
    (hF : ∀ t x, s.F t x () = f x)
    {D C : Set E}
    (hD : IsOpen D)
    (hf : LocallyLipschitzOn D f)
    (hCD : C ⊆ D)
    (hC : s.IsForwardInvariantWithin (fun _ => ()) D C)
    {V : E → ℝ}
    {x_eq : E}
    (hx_eq : x_eq ∈ C)
    (hV : ContDiffOn ℝ 1 V D)
    (hV_pos : IsPositiveDefiniteOn V x_eq C)
    (hV_neg : ∀ x ∈ C, x ≠ x_eq → fderiv ℝ V x (f x) < 0)
    (hV_proper : HasCompactSublevelsOn V C) :
    s.GloballyAsymptoticallyStableOn C x_eq := by
  -- On `C ⊆ D` the Dini derivative along the flow is the Lie derivative `DV(x) f(x)`.
  refine globallyAsymptoticallyStableOn_of_diniDerivAlong_neg hF hD hf hCD hC hx_eq hV_pos
    hV_proper fun x hxC hne => ?_
  rw [diniDerivAlong_eq_fderiv_of_contDiffOn hF hD hf hV (hCD hxC)]
  exact_mod_cast hV_neg x hxC hne

/-- **Lyapunov Stability Criteria: stability.**  For `ẋ = f(x)`, a `C¹` weak Lyapunov function
`V` — positive definite on a neighbourhood of `x_eq`, with `DV(x) f(x) ≤ 0` near `x_eq` — makes
`x_eq` stable.  No regularity of `f` is needed: `V` does not increase along any trajectory near
`x_eq`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 2.7. -/
@[blueprint "ctds:thm:Lyapunov:stable"
  (title := "Lyapunov Stability Criteria: stability")
  (statement := /-- Let $E$ be finite-dimensional, $\dot x = f(x)$, and
    $V : E \to \mathbb{R}$ continuously differentiable (a \emph{weak Lyapunov function}) with
    \begin{enumerate}
      \item[(L1)] $V$ locally positive definite about $x_{\mathrm{eq}}$: positive definite on a
        neighbourhood of $x_{\mathrm{eq}}$ (\cref{def:isPositiveDefiniteOn}), and
      \item[(L2)] $\mathcal{L}_{f} V = DV\, f$ locally negative semidefinite about
        $x_{\mathrm{eq}}$: $DV(x)\, f(x) \le 0$ near $x_{\mathrm{eq}}$.
    \end{enumerate}
    Then $x_{\mathrm{eq}}$ is stable (\cref{def:continuousSystem-stable}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~2.7. -/)
  (proof := /-- Let $S$ be a neighbourhood of $x_{\mathrm{eq}}$ on which (L1) and (L2) hold.  $V$
    does not increase along trajectory segments in $S$
    (\cref{lem:continuousSystem-isTrajectoryOn-antitoneOn-of-fderiv-nonpos}).  So
    \cref{thm:continuousSystem-uniformlyStableOn-of-antitone}, with $C = U = E$ and
    $W_1 = W_2 = V$ on $S$, gives uniform stability, hence stability
    (\cref{lem:continuousSystem-uniformlyStable-stable}). -/)]
theorem stable_of_lyapunov
    {s : ContinuousSystem E Unit Y} {f : E → E}
    (hF : ∀ t x, s.F t x () = f x)
    {V : E → ℝ}
    {x_eq : E}
    (hV : ContDiff ℝ 1 V)
    (hV_pos : ∃ S ∈ 𝓝 x_eq, IsPositiveDefiniteOn V x_eq S)
    (hV_dec : ∀ᶠ x in 𝓝 x_eq, fderiv ℝ V x (f x) ≤ 0) :
    s.Stable x_eq := by
  obtain ⟨S, hS, hV_posS⟩ := hV_pos
  -- `N`: a neighbourhood of `x_eq` on which (L1) and (L2) hold
  set N := S ∩ {x | fderiv ℝ V x (f x) ≤ 0}
  have hN : N ∈ 𝓝[univ] x_eq := by rw [nhdsWithin_univ]; exact inter_mem hS hV_dec
  have hVN : IsPositiveDefiniteOn V x_eq N := hV_posS.mono inter_subset_left
  -- `V` does not increase along trajectory segments in `N`: uniform stability with
  -- `W₁ = W₂ = V`, hence stability
  refine UniformlyStable.stable (uniformlyStableOn_of_antitone (V := fun _ => V) hN univ_mem
    (fun _ _ _ _ _ _ t _ => mem_univ t) (subset_univ _) hVN hVN (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl) fun t₀ _ t₁ x hx _ hxN => ?_)
  exact hx.antitoneOn_of_fderiv_nonpos hV.locallyLipschitz.locallyLipschitzOn
    (fun t _ => mem_univ (x t)) (.of_forall fun t _ => hV.differentiable one_ne_zero (x t))
    (.of_forall fun t ht => by simpa [hF] using (hxN t (Ioo_subset_Icc_self ht)).2)

/-- **Lyapunov Stability Criteria: local asymptotic stability.**  For `ẋ = f(x)` with `f` locally
Lipschitz, a `C¹` local Lyapunov function `V` — positive definite on a neighbourhood of `x_eq`,
with `DV(x) f(x) < 0` near `x_eq`, away from `x_eq` — makes `x_eq` locally asymptotically
stable.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 2.7. -/
@[blueprint "ctds:thm:Lyapunov:las"
  (title := "Lyapunov Stability Criteria: local asymptotic stability")
  (statement := /-- Let $E$ be finite-dimensional, $\dot x = f(x)$ with $f$ locally Lipschitz,
    and $V : E \to \mathbb{R}$ continuously differentiable (a \emph{local Lyapunov function})
    with
    \begin{enumerate}
      \item[(L1)] $V$ locally positive definite about $x_{\mathrm{eq}}$
        (\cref{def:isPositiveDefiniteOn}), and
      \item[(L3)] $\mathcal{L}_{f} V = DV\, f$ locally negative definite about
        $x_{\mathrm{eq}}$: $DV(x)\, f(x) < 0$ for $x \ne x_{\mathrm{eq}}$ near $x_{\mathrm{eq}}$.
    \end{enumerate}
    Then $x_{\mathrm{eq}}$ is locally asymptotically stable
    (\cref{def:continuousSystem-locallyAsymptoticallyStable}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~2.7. -/)
  (proof := /-- \cref{ctds:cor:Lyapunov-invariant-set:las} with $C = D = E$. -/)]
theorem locallyAsymptoticallyStable_of_lyapunov
    {s : ContinuousSystem E Unit Y} {f : E → E}
    (hF : ∀ t x, s.F t x () = f x)
    (hf : LocallyLipschitz f)
    {V : E → ℝ}
    {x_eq : E}
    (hV : ContDiff ℝ 1 V)
    (hV_pos : ∃ S ∈ 𝓝 x_eq, IsPositiveDefiniteOn V x_eq S)
    (hV_neg : ∀ᶠ x in 𝓝 x_eq, x ≠ x_eq → fderiv ℝ V x (f x) < 0) :
    s.LocallyAsymptoticallyStable x_eq := by
  -- `C = D = E` in the relative criterion.
  exact locallyAsymptoticallyStableOn_of_lyapunov hF isOpen_univ hf.locallyLipschitzOn
    (subset_univ _) (subset_univ _) (fun _ _ _ _ _ _ t _ => mem_univ t) (mem_univ x_eq)
    hV.contDiffOn (by simpa only [nhdsWithin_univ] using hV_pos)
    (by simpa only [nhdsWithin_univ] using hV_neg)

/-- **Lyapunov Stability Criteria: global asymptotic stability.**  For `ẋ = f(x)` with `f` locally
Lipschitz, a `C¹` global Lyapunov function `V` — positive definite on `E`, proper, with
`DV(x) f(x) < 0` away from `x_eq` — makes `x_eq` globally asymptotically stable.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 2.7. -/
@[blueprint "ctds:thm:Lyapunov:gas"
  (title := "Lyapunov Stability Criteria: global asymptotic stability")
  (statement := /-- Let $E$ be finite-dimensional, $\dot x = f(x)$ with $f$ locally Lipschitz,
    and $V : E \to \mathbb{R}$ continuously differentiable (a \emph{global Lyapunov function})
    with
    \begin{enumerate}
      \item[(L4)] $V$ globally positive definite about $x_{\mathrm{eq}}$
        (\cref{def:isPositiveDefiniteOn}),
      \item[(L5)] $\mathcal{L}_{f} V = DV\, f$ globally negative definite about
        $x_{\mathrm{eq}}$: $DV(x)\, f(x) < 0$ for all $x \ne x_{\mathrm{eq}}$, and
      \item[(L6)] $V$ proper (\cref{ctds:sec:sets+functions:proper}).
    \end{enumerate}
    Then $x_{\mathrm{eq}}$ is globally asymptotically stable
    (\cref{def:continuousSystem-globallyAsymptoticallyStable}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~2.7. -/)
  (proof := /-- \cref{ctds:cor:Lyapunov-invariant-set:gas} with $C = D = E$. -/)]
theorem globallyAsymptoticallyStable_of_lyapunov
    {s : ContinuousSystem E Unit Y} {f : E → E}
    (hF : ∀ t x, s.F t x () = f x)
    (hf : LocallyLipschitz f)
    {V : E → ℝ}
    {x_eq : E}
    (hV : ContDiff ℝ 1 V)
    (hV_pos : IsPositiveDefiniteOn V x_eq univ)
    (hV_neg : ∀ x, x ≠ x_eq → fderiv ℝ V x (f x) < 0)
    (hV_proper : HasCompactSublevelsOn V univ) :
    s.GloballyAsymptoticallyStable x_eq := by
  -- `C = D = E` in the relative criterion.
  exact globallyAsymptoticallyStableOn_of_lyapunov hF isOpen_univ hf.locallyLipschitzOn
    (subset_univ _) (fun _ _ _ _ _ _ t _ => mem_univ t) (mem_univ x_eq) hV.contDiffOn hV_pos
    (fun x _ hx => hV_neg x hx) hV_proper

/-- **Exponential decrease along solutions gives global asymptotic stability**: let `C ⊆ D` be
forward invariant relative to the open set `D` on which `f` is locally Lipschitz.  If, for some
`c > 0`, every trajectory segment in `C` satisfies `V(x(t)) ≤ e^{-c(t - σ)} V(x(σ))` for
`t ≥ σ ≥ 0`, with `V` positive definite on `C` and with compact sublevel sets within `C`, then
`x_eq` is globally asymptotically stable relative to `C`.  No derivative of `V` is involved.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 2.14,
equation (2.6). -/
@[blueprint "ctds:eq:Lyapunov-direct-exponential"
  (title := "Global asymptotic stability from exponential decrease along solutions")
  (statement := /-- Let $E$ be finite-dimensional and $\dot x = f(x)$ with $f$ locally Lipschitz
    on an open set $D$.  Let $C \subseteq D$ be forward invariant relative to $D$
    (\cref{def:continuousSystem-isForwardInvariantWithin}), $x_{\mathrm{eq}} \in C$, and $V$
    positive definite about $x_{\mathrm{eq}}$ on $C$ (\cref{def:isPositiveDefiniteOn}) and proper
    on $C$ (\cref{ctds:sec:sets+functions:proper}).  If for some $c > 0$ every trajectory $x$ on
    $[0, t_1]$ (\cref{def:continuousSystem-isTrajectoryOn}) with values in $C$ satisfies
    \[
      V(x(t)) \le e^{-c(t - \sigma)}\, V(x(\sigma)), \qquad 0 \le \sigma \le t \le t_1,
    \]
    then $x_{\mathrm{eq}}$ is globally asymptotically stable relative to $C$
    (\cref{def:continuousSystem-globallyAsymptoticallyStableOn}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Remark~2.14,
    equation~(2.6). -/)
  (proof := /-- Along trajectory segments in $C$, $V \ge 0$, so $e^{-c(t - \sigma)} \le 1$ makes
    $V$ nonincreasing; and from $y \in C$, $y \ne x_{\mathrm{eq}}$, every trajectory on $[0, 1]$
    with values in $C$ has $V(x(1)) \le e^{-c} V(y) < V(y)$, as $V(y) > 0$.  Apply
    \cref{thm:continuousSystem-globallyAsymptoticallyStableOn-of-antitone-of-exists-lt}. -/)]
theorem globallyAsymptoticallyStableOn_of_exponential_decrease
    {s : ContinuousSystem E Unit Y} {f : E → E}
    (hF : ∀ t x, s.F t x () = f x)
    {D C : Set E}
    (hD : IsOpen D)
    (hf : LocallyLipschitzOn D f)
    (hCD : C ⊆ D)
    (hC : s.IsForwardInvariantWithin (fun _ => ()) D C)
    {V : E → ℝ}
    {x_eq : E}
    (hx_eq : x_eq ∈ C)
    (hV_pos : IsPositiveDefiniteOn V x_eq C)
    (hV_proper : HasCompactSublevelsOn V C)
    {c : ℝ}
    (hc : 0 < c)
    (hV_exp : ∀ (t₁ : ℝ) (x : ℝ → E), s.IsTrajectoryOn (fun _ => ()) x (Icc 0 t₁) →
      MapsTo x (Icc 0 t₁) C →
        ∀ t ∈ Icc 0 t₁, ∀ σ ∈ Icc 0 t, V (x t) ≤ Real.exp (-c * (t - σ)) * V (x σ)) :
    s.GloballyAsymptoticallyStableOn C x_eq := by
  refine globallyAsymptoticallyStableOn_of_antitone_of_exists_lt hF hD hf hCD hC hx_eq hV_pos
    hV_proper ?_ ?_
  · -- `V ≥ 0` on `C` and `e^{-c(t - σ)} ≤ 1`: `V` does not increase along segments in `C`
    intro t₁ x hx hxC σ hσ t ht hσt
    calc V (x t) ≤ Real.exp (-c * (t - σ)) * V (x σ) := hV_exp t₁ x hx hxC t ht σ ⟨hσ.1, hσt⟩
      _ ≤ V (x σ) := mul_le_of_le_one_left (hV_pos.nonneg (hxC hσ))
        (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
  · -- from `y ≠ x_eq`, at time `1`: `V(x(1)) ≤ e^{-c} V(y) < V(y)`, as `V(y) > 0`
    intro y hy hne
    refine ⟨1, one_pos, fun x hx hx0 hxC => ?_⟩
    calc V (x 1) ≤ Real.exp (-c * (1 - 0)) * V (x 0) :=
          hV_exp 1 x hx hxC 1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩
      _ < V y := by
        rw [hx0]
        exact mul_lt_of_lt_one_left (hV_pos.2.2 y hy hne) (Real.exp_lt_one_iff.2 (by linarith))

end FiniteDimensional

/-- **Exponential decrease along solutions gives global asymptotic stability, without regularity
of the field**: let `C` be forward invariant, with solutions from `C` complete forward from every
initial time `t₀ ≥ 0`.  If, for some `c > 0`, every trajectory segment in `C` from an initial time
`t₀ ≥ 0` satisfies `V(x(t)) ≤ e^{-c(t - σ)} V(x(σ))` for `t₀ ≤ σ ≤ t`, with `V` positive definite
about `x_eq ∈ C` and with compact sublevel sets within `C`, then `x_eq` is globally asymptotically
stable relative to `C`.  No vector field, Lipschitz or continuity hypothesis is involved. -/
@[blueprint "thm:continuousSystem-globallyAsymptoticallyStableOn-of-exponential-decrease-complete"
  (title := "Global asymptotic stability from exponential decrease, without regularity")
  (statement := /-- Let $C \subseteq E$ be forward invariant
    (\cref{def:continuousSystem-isForwardInvariant}) with solutions from $C$ forward complete
    from every initial time $t_0 \ge 0$ (\cref{def:continuousSystem-isForwardCompleteOn}), let
    $x_{\mathrm{eq}} \in C$, and let $V$ be positive definite about $x_{\mathrm{eq}}$ on $C$
    (\cref{def:isPositiveDefiniteOn}) with compact sublevel sets within $C$.  If for some $c > 0$
    every trajectory $x$ on $[t_0, t_1]$ (\cref{def:continuousSystem-isTrajectoryOn}) with
    $t_0 \ge 0$ and values in $C$ satisfies
    \[
      V(x(t)) \le e^{-c(t - \sigma)}\, V(x(\sigma)), \qquad t_0 \le \sigma \le t \le t_1,
    \]
    then $x_{\mathrm{eq}}$ is globally asymptotically stable relative to $C$
    (\cref{def:continuousSystem-globallyAsymptoticallyStableOn}). -/)
  (proof := /-- Every trajectory from $C$ stays in $C$, by forward invariance.
    \emph{Stability.}  Given $\varepsilon > 0$, the set $K = \{x \in C : V(x) \le 1\}$ is compact
    and $V$ is continuous and positive on the compact set
    $\{x \in K : \|x - x_{\mathrm{eq}}\| \ge \varepsilon\}$, so it has a positive minimum $\eta$
    there (take $\eta = 1$ if the set is empty).  By continuity of $V$ at $x_{\mathrm{eq}}$
    within $C$, pick $\delta > 0$ with $V < \min(\eta, 1)$ on $C$ within distance $\delta$ of
    $x_{\mathrm{eq}}$.  Along a trajectory from such an $x(t_0)$, $V(x(t)) \le V(x(t_0))
    < \min(\eta, 1)$, so $x(t) \in K$ and $\|x(t) - x_{\mathrm{eq}}\| < \varepsilon$.
    \emph{Convergence.}  The completeness hypothesis is the first half of the attractivity
    clause.  Along a trajectory on $[t_0, \infty)$ from $C$, $V(x(t)) \le e^{-c(t - t_0)}
    V(x(t_0)) \to 0$.  Given $\varepsilon > 0$, the points of $C$ with $V < \min(\eta, 1)$
    lie within $\varepsilon$ of $x_{\mathrm{eq}}$, as in the stability part, and $x(t)$ is
    eventually such a point; so $x(t) \to x_{\mathrm{eq}}$. -/)]
theorem globallyAsymptoticallyStableOn_of_exponential_decrease_of_isForwardCompleteOn
    {s : ContinuousSystem E Unit Y}
    {C : Set E}
    (hC : s.IsForwardInvariant (fun _ => ()) C)
    (hcomplete : ∀ t₀, 0 ≤ t₀ → s.IsForwardCompleteOn (fun _ => ()) t₀ C)
    {V : E → ℝ}
    {x_eq : E}
    (hx_eq : x_eq ∈ C)
    (hV_pos : IsPositiveDefiniteOn V x_eq C)
    (hV_proper : HasCompactSublevelsOn V C)
    {c : ℝ}
    (hc : 0 < c)
    (hV_exp : ∀ (t₀ t₁ : ℝ) (x : ℝ → E), 0 ≤ t₀ →
      s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ t₁) → MapsTo x (Icc t₀ t₁) C →
        ∀ t ∈ Icc t₀ t₁, ∀ σ ∈ Icc t₀ t, V (x t) ≤ Real.exp (-c * (t - σ)) * V (x σ)) :
    s.GloballyAsymptoticallyStableOn C x_eq := by
  -- Along a trajectory segment from `C` at `t₀ ≥ 0`, the trajectory stays in `C` and `V` decays.
  have h_decay : ∀ t₀, 0 ≤ t₀ → ∀ (t₁ : ℝ) (x : ℝ → E),
      s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ t₁) → x t₀ ∈ C →
        ∀ t ∈ Icc t₀ t₁, x t ∈ C ∧ V (x t) ≤ Real.exp (-c * (t - t₀)) * V (x t₀) :=
    fun t₀ ht₀ t₁ x hx hx₀ t ht => ⟨hC t₀ t₁ x hx hx₀ t ht,
      hV_exp t₀ t₁ x ht₀ hx (fun τ hτ => hC t₀ t₁ x hx hx₀ τ hτ) t ht t₀ ⟨le_rfl, ht.1⟩⟩
  -- Small sublevel sets lie in small balls: `V` is bounded below by some `m > 0` on the compact
  -- set of points of `{x ∈ C | V x ≤ 1}` outside the `ε`-ball.
  have h_small : ∀ ε > 0, ∃ b > 0, ∀ y ∈ C, V y < b → ‖y - x_eq‖ < ε := fun ε hε => by
    obtain ⟨m, hm, h_le⟩ := ((hV_proper 1).diff isOpen_ball).exists_forall_le' (a := 0)
      (hV_pos.1.mono fun y hy => hy.1.1) fun y hy =>
        hV_pos.2.2 y hy.1.1 fun h => hy.2 (h ▸ mem_ball_self hε : y ∈ ball x_eq ε)
    refine ⟨min 1 m, lt_min one_pos hm, fun y hy hVy => by_contra fun hy' => ?_⟩
    have := h_le y ⟨⟨hy, (hVy.trans_le (min_le_left _ _)).le⟩, by rwa [mem_ball, dist_eq_norm]⟩
    linarith [min_le_right 1 m]
  refine ⟨fun ε hε t₀ ht₀ => ?_, fun t₀ ht₀ => ⟨hcomplete t₀ ht₀, fun x hx hx₀ => ?_⟩⟩
  -- Stability: near `x_eq`, `V < b`, and `V` does not increase along trajectories.
  · obtain ⟨b, hb, hbε⟩ := h_small ε hε
    obtain ⟨δ, hδ, hVδ⟩ := Metric.continuousWithinAt_iff.1 (hV_pos.1 x_eq hx_eq) b hb
    refine ⟨δ, hδ, fun t₁ x hx hx₀C hx₀ t ht => ?_⟩
    have hVx₀ := hVδ hx₀C (by rwa [dist_eq_norm])
    rw [Real.dist_eq, hV_pos.2.1, sub_zero] at hVx₀
    obtain ⟨hxC, hVx⟩ := h_decay t₀ ht₀ t₁ x hx hx₀C t ht
    refine hbε _ hxC (hVx.trans_lt ?_)
    calc Real.exp (-c * (t - t₀)) * V (x t₀) ≤ V (x t₀) :=
          mul_le_of_le_one_left (hV_pos.nonneg hx₀C) (Real.exp_le_one_iff.2
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [ht.1])))
      _ < b := (le_abs_self _).trans_lt hVx₀
  -- Convergence: `V(x(t)) ≤ e^{-c(t - t₀)} V(x(t₀)) → 0`, so `x(t)` eventually lies in each
  -- small sublevel set, which lies in a small ball.
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨b, hb, hbε⟩ := h_small ε hε
    have h_lim : Tendsto (fun t => Real.exp (-c * (t - t₀)) * V (x t₀)) atTop (𝓝 0) := by
      simpa [neg_mul, ← sub_eq_add_neg] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_atTop_add_const_right _ (-t₀) tendsto_id).const_mul_atTop hc)).mul_const
          (V (x t₀))
    filter_upwards [h_lim.eventually (gt_mem_nhds hb), eventually_ge_atTop t₀] with t ht htt₀
    obtain ⟨hxC, hVx⟩ := h_decay t₀ ht₀ t x (hx.mono Icc_subset_Ici_self) hx₀ t ⟨htt₀, le_rfl⟩
    rw [dist_eq_norm]
    exact hbε _ hxC (hVx.trans_lt ht)

end ContinuousSystem
