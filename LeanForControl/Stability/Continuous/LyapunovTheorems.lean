import LeanForControl.Stability.Continuous.LyapunovFunctions
import LeanForControl.Stability.Continuous.KLCharacterization
import LeanForControl.Comparison.PositiveDefiniteBounds
import LeanForControl.Comparison.DecaySystem
import LeanForControl.Analysis.Continuity
import Architect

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
two arguments the state space is finite-dimensional and `C` closed, because the trapping and
decay constants are minima of positive definite functions over spheres and annuli within `C`,
which must be compact.
-/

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

/-- **Uniform stability from decrease along trajectories.**  Let `C` be closed and forward
invariant, `D` a neighbourhood of `x_eq` within `C`, and `W₁(x) ≤ V(t, x) ≤ W₂(x)` on `D` for
`t ≥ 0`, with `W₁, W₂` positive definite on `D`.  If `t ↦ V(t, x(t))` is nonincreasing along
every trajectory segment that starts in `C` and stays in `D`, then `x_eq` is uniformly stable
relative to `C`.  No differentiability of `V` is assumed.

Closedness of `C` keeps `W₁` away from zero on the spheres about `x_eq` within `C`: for an open
`C`, `W₁` may tend to zero towards its boundary, and the trapping fails.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), the proof of the uniform stability theorem. -/
@[blueprint "thm:continuousSystem-uniformlyStableOn-of-antitone"
  (title := "Uniform stability from decrease along trajectories")
  (statement := /-- Let $E$ be finite-dimensional, $C \subseteq E$ closed and forward invariant
    (\cref{def:continuousSystem-isForwardInvariant}), and $D$ a neighbourhood of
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
    $\overline{B}(x_{\mathrm{eq}}, r) \cap C \subseteq D$.  On the sphere of radius $r$ within
    $C$, which is compact, $W_1 \ge m$ for some $m > 0$; by continuity of $W_2$ at
    $x_{\mathrm{eq}}$ there is $\delta \le r$ with $W_2 < m$ on the points of $C$ within
    $\delta$ of $x_{\mathrm{eq}}$.  A trajectory starting there stays in $C$, by invariance.  If
    it reached the sphere of radius $r$, then up to the first such time $\tau$ it stayed in
    $\overline{B}(x_{\mathrm{eq}}, r) \cap C \subseteq D$, so
    \[
      m \le W_1(x(\tau)) \le V(\tau, x(\tau)) \le V(t_0, x(t_0)) \le W_2(x(t_0)) < m,
    \]
    a contradiction. -/)]
theorem uniformlyStableOn_of_antitone {s : ContinuousSystem E Unit Y} {V : ℝ → E → ℝ}
    {W₁ W₂ : E → ℝ} {x_eq : E} {C D : Set E}
    (hD : D ∈ 𝓝[C] x_eq)
    (hC : s.IsForwardInvariant (fun _ => ()) C)
    (hC_closed : IsClosed C)
    (hW₁ : IsPositiveDefiniteOn W₁ x_eq D)
    (hW₂ : IsPositiveDefiniteOn W₂ x_eq D)
    (hV_lb : ∀ t : ℝ, 0 ≤ t → ∀ y ∈ D, W₁ y ≤ V t y)
    (hV_ub : ∀ t : ℝ, 0 ≤ t → ∀ y ∈ D, V t y ≤ W₂ y)
    (h_dec : ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ (t₁ : ℝ) (x : ℝ → E),
      s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ t₁) → x t₀ ∈ C → (∀ t ∈ Icc t₀ t₁, x t ∈ D) →
        AntitoneOn (fun t => V t (x t)) (Icc t₀ t₁)) :
    s.UniformlyStableOn C x_eq := by
  obtain ⟨R, hR, hRD⟩ := (nhdsWithin_hasBasis nhds_basis_closedBall C).mem_iff.mp hD
  intro ε hε
  -- Step 1. A radius `r ≤ ε` whose closed ball, within `C`, lies in `D`.
  set r := min ε R
  have hr : 0 < r := lt_min hε hR
  have hrD : closedBall x_eq r ∩ C ⊆ D :=
    (inter_subset_inter_left C (closedBall_subset_closedBall (min_le_right ε R))).trans hRD
  have h_sphere : sphere x_eq r ∩ C ⊆ D := fun y hy => hrD ⟨sphere_subset_closedBall hy.1, hy.2⟩
  -- Step 2. `W₁ ≥ m > 0` on the `r`-sphere within `C`, which is compact.
  obtain ⟨m, hm, hW₁_m⟩ := ((isCompact_sphere x_eq r).inter_right hC_closed).exists_forall_le'
    (hW₁.1.mono h_sphere) (a := 0)
    fun y hy => hW₁.2.2 y (h_sphere hy) (ne_of_mem_sphere hy.1 hr.ne')
  -- Step 3. `W₂ < m` on the points of `C` near `x_eq`.
  have h_small : ∀ᶠ y in 𝓝[C] x_eq, W₂ y < m := by
    by_cases hx_eq : x_eq ∈ C
    · exact ((hW₂.1 x_eq (mem_of_mem_nhdsWithin hx_eq hD)).mono_of_mem_nhdsWithin hD).tendsto
        |>.eventually (gt_mem_nhds (hW₂.2.1 ▸ hm))
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (hC_closed.isOpen_compl.mem_nhds hx_eq),
        self_mem_nhdsWithin] with y hy hyC
      exact absurd hyC hy
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp h_small
  -- Step 4. A trajectory starting in `C` within `δ` never reaches the `r`-sphere.
  refine ⟨min δ r, lt_min hδ hr, fun t₀ ht₀ t₁ x hx hx₀ h_init t ht => ?_⟩
  refine lt_of_lt_of_le ?_ (min_le_left ε R)
  by_contra h_out
  obtain ⟨τ, hτ, hτ_norm, h_before⟩ := exists_first_sphere_hit
    ((hx.continuousOn ordConnected_Icc).mono (Icc_subset_Icc_right ht.2))
    (h_init.trans_le (min_le_right _ _)) ⟨ht.1, le_rfl⟩ (not_lt.mp h_out)
  have hx_τ := hx.mono (Icc_subset_Icc_right (hτ.2.trans ht.2))
  have h_inC : ∀ u ∈ Icc t₀ τ, x u ∈ C := hC t₀ τ x hx_τ hx₀
  have h_inD : ∀ u ∈ Icc t₀ τ, x u ∈ D := fun u hu =>
    hrD ⟨mem_closedBall_iff_norm.2 (h_before u hu), h_inC u hu⟩
  have hτ₀ : t₀ ∈ Icc t₀ τ := ⟨le_rfl, hτ.1⟩
  have hττ : τ ∈ Icc t₀ τ := ⟨hτ.1, le_rfl⟩
  -- `m ≤ W₁(x(τ)) ≤ V(τ, x(τ)) ≤ V(t₀, x(t₀)) ≤ W₂(x(t₀)) < m`.
  refine lt_irrefl m ?_
  calc m ≤ W₁ (x τ) := hW₁_m _ ⟨mem_sphere_iff_norm.2 hτ_norm, h_inC τ hττ⟩
    _ ≤ V τ (x τ) := hV_lb τ (ht₀.trans hτ.1) _ (h_inD τ hττ)
    _ ≤ V t₀ (x t₀) := h_dec t₀ ht₀ τ x hx_τ hx₀ h_inD hτ₀ hττ hτ.1
    _ ≤ W₂ (x t₀) := hV_ub t₀ ht₀ _ (h_inD t₀ hτ₀)
    _ < m := hδ_sub ⟨mem_ball_iff_norm.2 (h_init.trans_le (min_le_left _ _)), hx₀⟩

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
  exact uniformlyStableOn_of_antitone hV.nhds hC hC_closed hW₁ hW₂ hV_lb hV_ub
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
  have h_us := uniformlyStableOn_of_antitone hD hC hC_closed hW₁ hW₂ hV_lb hV_ub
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

end FiniteDimensional

end ContinuousSystem
