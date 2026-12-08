/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import LeanForControl.Systems.Discrete
public import LeanForControl.Stability.Discrete.ISS
public import LeanForControl.Stability.Continuous.ISS
public import LeanForControl.Contraction.Systems.Defs
public import LeanForControl.Analysis.DiniDeriv
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Architect
import LeanForControl.ODEs.GronwallBellman
import Mathlib.Algebra.Order.Field.GeomSum
import LeanForControl.Analysis.Integrals

/-!
# Incremental input-to-state stability of contracting systems

A system whose next-state maps are contractions in the state, uniformly in time and input, and
Lipschitz in the input, uniformly in time and state, responds to a difference of inputs with a
proportional difference of states.

## Continuous time

For `ẋ = F(t, x, u(t))` with `F` continuous, `osL(F(t, ·, v)) ≤ -c` and `F(t, x, ·)` `ℓ`-Lipschitz
on the input set `𝒰`, two trajectories `x`, `y` on `[t₀, T)`, `t₀ ≥ 0`, under continuous inputs
`ux`, `uy` with values in `𝒰` satisfy:

* `ContinuousSystem.IsTrajectoryOn.diniDerivRight_norm_sub_le_of_input` — the differential
  inequality `D⁺‖x(t) - y(t)‖ ≤ -c ‖x(t) - y(t)‖ + ℓ d(ux(t), uy(t))`;
* `ContinuousSystem.IsTrajectoryOn.norm_sub_le_exp_integral_input` — its integral form, a
  convolution;
* `ContinuousSystem.IsTrajectoryOn.norm_sub_le_exp_sup_input` — the incremental ISS bound with a
  bound `β` on the input difference;
* `ContinuousSystem.IsTrajectoryOn.norm_sub_le_exp_exponential_input`,
  `ContinuousSystem.IsTrajectoryOn.norm_sub_le_exp_exponential_input_resonant` — exponentially
  decaying input differences give exponentially decaying state differences;
* `ContinuousSystem.exponentiallyIncrementallyInputToStateStableWith_of_oneSidedLipschitz` — the
  system is exponentially incrementally input-to-state stable with overshoot `1`, rate `c` and
  gain `ℓ / c`, for all inputs, continuous or not;
* `ContinuousSystem.IsTrajectoryOn.mem_closedBall_of_norm_input_le`,
  `ContinuousSystem.IsTrajectoryOn.tendsto_infDist_closedBall_of_norm_input_le` — about a common
  equilibrium of the zero-input fields, the ball of radius `ℓ u_max / c` is forward invariant and
  globally attractive under inputs bounded by `u_max`;
* `ContinuousSystem.IsTrajectoryOn.eLpNorm_sub_le_input` — the incremental `L^q` gain is at most
  `ℓ / c`, signal norms being `eLpNorm · q (volume.restrict (Ici 0))`.

## Discrete time

For `x(k+1) = F(k, x(k), u(k))` with `Lip(F(k, ·, v)) ≤ ρ` and `F(k, x, ·)` `ℓ`-Lipschitz on the
input set `𝒰`, two trajectories `x`, `y` under inputs `ux`, `uy` with values in `𝒰` satisfy:

* `DiscreteSystem.IsTrajectory.dist_succ_le_of_input` — the one-step inequality
  `d(x(k+1), y(k+1)) ≤ ρ d(x(k), y(k)) + ℓ d(ux(k), uy(k))`;
* `DiscreteSystem.IsTrajectory.dist_le_pow_sum_input` — its iterate, a discrete convolution;
* `DiscreteSystem.IsTrajectory.dist_le_pow_sup_input` — the incremental ISS bound with a bound
  `β` on the input difference;
* `DiscreteSystem.IsTrajectory.dist_le_pow_geometric_input`,
  `DiscreteSystem.IsTrajectory.dist_le_pow_geometric_input_resonant` — geometrically decaying
  input differences give geometrically decaying state differences;
* `DiscreteSystem.exponentiallyIncrementallyInputToStateStableWith_of_lipschitzWith` — the
  system is exponentially incrementally input-to-state stable with overshoot `1`, rate `ρ` and
  gain `ℓ / (1 - ρ)`;
* `DiscreteSystem.IsTrajectory.mem_closedBall_of_norm_input_le`,
  `DiscreteSystem.IsTrajectory.tendsto_infDist_closedBall_of_norm_input_le` — about a common
  fixed point of the zero-input maps, the ball of radius `ℓ u_max / (1 - ρ)` is forward invariant
  and globally attractive under inputs bounded by `u_max`;
* `DiscreteSystem.IsTrajectory.eLpNorm_sub_le_input` — the incremental `ℓ^q` gain is at most
  `ℓ / (1 - ρ)`, sequence norms being `eLpNorm · q Measure.count`.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal LogNorm

/-! ## Continuous time -/

namespace ContinuousSystem

section Metric

variable {E U Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MetricSpace U] {s : ContinuousSystem E U Y} {𝒰 : Set U} {c : ℝ} {ℓ : ℝ≥0}
  {x y : ℝ → E} {ux uy : ℝ → U} {t₀ T : ℝ}

omit [CompleteSpace E] in
/-- The chain of inequalities of incremental ISS: subadditivity of the pairing through
`F(t, y, v)`, the one-sided Lipschitz bound of `F(t, ·, v)` and Cauchy–Schwarz with the Lipschitz
bound of `F(t, y, ·)` give
`⟦F(t, x, v) - F(t, y, w); x - y⟧ ≤ -c ‖x - y‖² + ℓ d(v, w) ‖x - y‖`. -/
private lemma pairing_sub_le_of_input {t : ℝ} {x y : E} {v w : U}
    (hosL : osL (fun z => s.F t z v) ≤ ((-c : ℝ) : EReal))
    (hℓ : LipschitzOnWith ℓ (fun v => s.F t y v) 𝒰)
    (hv : v ∈ 𝒰)
    (hw : w ∈ 𝒰) :
    ⟦s.F t x v - s.F t y w; x - y⟧ ≤ -c * ‖x - y‖ ^ 2 + ℓ * dist v w * ‖x - y‖ :=
  calc ⟦s.F t x v - s.F t y w; x - y⟧
      = ⟦(s.F t x v - s.F t y v) + (s.F t y v - s.F t y w); x - y⟧ := by
        rw [sub_add_sub_cancel]
    _ ≤ ⟦s.F t x v - s.F t y v; x - y⟧ + ⟦s.F t y v - s.F t y w; x - y⟧ :=
        (RegularPairing.ofNorm E).add_left_le _ _ _
    _ ≤ -c * ‖x - y‖ ^ 2 + ‖s.F t y v - s.F t y w‖ * ‖x - y‖ :=
        add_le_add ((RegularPairing.ofNorm E).pairing_le_of_oneSidedLipschitz_le hosL
          (mem_univ _) (mem_univ _)) ((RegularPairing.ofNorm E).le_norm_mul_norm _ _)
    _ ≤ -c * ‖x - y‖ ^ 2 + ℓ * dist v w * ‖x - y‖ := by
        gcongr
        rw [← dist_eq_norm]
        exact hℓ.dist_le_mul _ hv _ hw

/-- **Incremental input-to-state stability**: if `F` is continuous, every map `F(t, ·, v)`,
`t ≥ 0`, `v ∈ 𝒰`, is one-sided Lipschitz with `-c`, and every map `F(t, x, ·)` is `ℓ`-Lipschitz on
`𝒰`, two trajectories on `[t₀, T)`, `t₀ ≥ 0`, under continuous inputs with values in `𝒰` satisfy
`D⁺‖x(t) - y(t)‖ ≤ -c ‖x(t) - y(t)‖ + ℓ d(ux(t), uy(t))` at every `t ∈ [t₀, T)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.7. -/
@[blueprint "ctds:thm:ISS-contracting"
  (title := "Incremental input-to-state stability")
  (statement := /-- Let $\mathcal{U} \subseteq U$ and consider the system
    $\dot x = F(t, x, u(t))$ (\cref{def:continuousSystem}) with inputs taking values in
    $\mathcal{U}$, and $F$ continuous on $[0, \infty) \times E \times \mathcal{U}$.  Assume that
    \begin{enumerate}
    \item[(B1)] $\operatorname{osL}\bigl(F(t, \cdot, v)\bigr) \le -c$
      (\cref{def:oneSidedLipschitz}) for all $t \ge 0$ and $v \in \mathcal{U}$;
    \item[(B2)] $\|F(t, x, v) - F(t, x, w)\| \le \ell\, d(v, w)$ for all $t \ge 0$, all states
      $x$ and $v, w \in \mathcal{U}$.
    \end{enumerate}
    Let $0 \le t_0$.  Any two trajectories $x$, $y$ on $[t_0, T)$
    (\cref{def:continuousSystem-isTrajectoryOn}) under continuous inputs
    $u_x, u_y : [t_0, T) \to \mathcal{U}$ satisfy
    \[ D^{+} \|x(t) - y(t)\| \le -c\, \|x(t) - y(t)\| + \ell\, d\bigl(u_x(t), u_y(t)\bigr),
      \qquad t \in [t_0, T) \]
    (\cref{ctds:def:Dini-derivatives}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.7. -/)
  (proof := /-- Let $e = x - y$.  The vector field and the inputs are continuous, so $x$ and $y$
    are continuously differentiable on $[t_0, T)$
    (\cref{thm:continuousSystem-isTrajectoryOn-iff-isIntegralCurveOn-of-continuous}), and $e$ is
    locally Lipschitz there.  At almost every $t \in [t_0, T)$, by the curve norm derivative
    formula (\cref{ctds:eq:upper-pairing-curve}) for the regular pairing of the norm,
    subadditivity of the pairing (\cref{def:regularPairing}), (B1) with the one-sided Lipschitz
    bound (\cref{thm:oneSidedLipschitz-le-iff}), the Cauchy--Schwarz inequality of the pairing
    (\cref{lem:regularPairing-abs-le-norm-mul-norm}) and (B2),
    \begin{align*}
      \|e(t)\|\, D^{+}\|e(t)\|
      &= \pair{F(t, x(t), u_x(t)) - F(t, y(t), u_y(t))}{e(t)} \\
      &\le \pair{F(t, x(t), u_x(t)) - F(t, y(t), u_x(t))}{e(t)}
        + \pair{F(t, y(t), u_x(t)) - F(t, y(t), u_y(t))}{e(t)} \\
      &\le -c\, \|e(t)\|^2 + \ell\, d\bigl(u_x(t), u_y(t)\bigr) \|e(t)\|.
    \end{align*}
    The forcing $b(t) = \ell\, d(u_x(t), u_y(t))$ is continuous and nonnegative, and the
    Promotion Lemma (\cref{ctds:lemma:promotion:ii}) gives the inequality at every
    $t \in [t_0, T)$. -/)]
theorem IsTrajectoryOn.diniDerivRight_norm_sub_le_of_input
    (hF : ContinuousOn (fun p : ℝ × E × U => s.F p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ ×ˢ 𝒰))
    (hosL : ∀ t ≥ 0, ∀ v ∈ 𝒰, osL (fun z => s.F t z v) ≤ ((-c : ℝ) : EReal))
    (hℓ : ∀ t ≥ 0, ∀ z, LipschitzOnWith ℓ (fun v => s.F t z v) 𝒰)
    (ht₀ : 0 ≤ t₀)
    (hux : ContinuousOn ux (Ico t₀ T))
    (huy : ContinuousOn uy (Ico t₀ T))
    (hux𝒰 : MapsTo ux (Ico t₀ T) 𝒰)
    (huy𝒰 : MapsTo uy (Ico t₀ T) 𝒰)
    (hx : s.IsTrajectoryOn ux x (Ico t₀ T))
    (hy : s.IsTrajectoryOn uy y (Ico t₀ T)) :
    ∀ t ∈ Ico t₀ T, D⁺ (fun r => ‖x r - y r‖) t ≤
      ((-c * ‖x t - y t‖ + ℓ * dist (ux t) (uy t) : ℝ) : EReal) := by
  -- the field is continuous along a trajectory under a continuous input with values in `𝒰`, so
  -- the trajectory is a classical solution on `[t₀, T)`
  have hfield {u : ℝ → U} {z : ℝ → E} (hu : ContinuousOn u (Ico t₀ T))
      (hu𝒰 : MapsTo u (Ico t₀ T) 𝒰) (hz : s.IsTrajectoryOn u z (Ico t₀ T)) :
      ContinuousOn (fun τ => s.F τ (z τ) (u τ)) (Ico t₀ T) :=
    hF.comp (continuousOn_id.prodMk ((hz.continuousOn ordConnected_Ico).prodMk hu))
      fun τ hτ => ⟨ht₀.trans hτ.1, mem_univ _, hu𝒰 hτ⟩
  have hcurve : IsIntegralCurveOn (fun r => x r - y r)
      (fun τ _ => s.F τ (x τ) (ux τ) - s.F τ (y τ) (uy τ)) (Ico t₀ T) := fun t ht =>
    (hx.isIntegralCurveOn ordConnected_Ico (hfield hux hux𝒰 hx) t ht).sub
      (hy.isIntegralCurveOn ordConnected_Ico (hfield huy huy𝒰 hy) t ht)
  -- `x` and `y` are classical solutions, hence locally Lipschitz on `[t₀, T)`, and so is `‖x - y‖`
  have hlip : LocallyLipschitzOn (Ico t₀ T) fun r => ‖x r - y r‖ :=
    ((hx.locallyLipschitzOn ordConnected_Ico (hfield hux hux𝒰 hx)).sub
      (hy.locallyLipschitzOn ordConnected_Ico (hfield huy huy𝒰 hy))).norm
  refine hlip.diniDerivRight_le_of_ae_mul_diniDerivRight_le (a := fun _ => -c)
    (b := fun t => ℓ * dist (ux t) (uy t)) (fun t _ => norm_nonneg _) continuousOn_const
    (continuousOn_const.mul (continuous_dist.comp_continuousOn (hux.prodMk huy)))
    (fun t _ => by positivity)
    (Eventually.of_forall fun t ht => ?_)
  have h0 : 0 ≤ t := ht₀.trans ht.1
  -- `x - y` has right derivative `F(t, x, ux) - F(t, y, uy)` at `t`
  have hδ : HasDerivWithinAt (fun r => x r - y r)
      (s.F t (x t) (ux t) - s.F t (y t) (uy t)) (Ioi t) t :=
    (hcurve t ht).mono_of_mem_nhdsWithin (mem_of_superset (Ioo_mem_nhdsGT ht.2)
      fun r hr => ⟨ht.1.trans hr.1.le, hr.2⟩)
  -- `‖x - y‖ D⁺‖x - y‖ = ⟦F(t, x, ux) - F(t, y, uy); x - y⟧`, then the chain of inequalities
  exact (RegularPairing.norm_mul_diniDerivRight_norm_eq hδ).trans_le (EReal.coe_le_coe_iff.2
    (pairing_sub_le_of_input (hosL t h0 (ux t) (hux𝒰 ht)) (hℓ t h0 (y t)) (hux𝒰 ht) (huy𝒰 ht)))

/-- **The convolution bound**: under the hypotheses of the differential inequality,
`‖x(t) - y(t)‖ ≤ e^{-c(t-t₀)} ‖x(t₀) - y(t₀)‖ + ℓ ∫_{t₀}^t e^{-c(t-τ)} d(ux(τ), uy(τ)) dτ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 5.8 (i). -/
@[blueprint "ctds:cor:ISS-contracting:i"
  (title := "Input-state stability: convolution bound")
  (latexEnv := "corollary")
  (statement := /-- Under the assumptions (B1), (B2) of \cref{ctds:thm:ISS-contracting}, with
    $0 \le t_0$, any two trajectories $x$, $y$ on $[t_0, T)$ under continuous inputs
    $u_x, u_y : [t_0, T) \to \mathcal{U}$ satisfy, for all $t \in [t_0, T)$,
    \[ \|x(t) - y(t)\| \le e^{-c (t - t_0)} \|x(t_0) - y(t_0)\|
      + \ell \int_{t_0}^{t} e^{-c (t - \tau)}\, d\bigl(u_x(\tau), u_y(\tau)\bigr)\,
      \mathrm{d}\tau. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~5.8 (i). -/)
  (proof := /-- The function $\|x - y\|$ is continuous and, by \cref{ctds:thm:ISS-contracting},
    satisfies $D^{+}\|x - y\| \le -c \|x - y\| + \ell\, d(u_x, u_y)$ on $[t_0, T)$, with a
    continuous forcing.  The Gr\"onwall--Bellman Comparison Lemma
    (\cref{ctds:ex:comparison-lemma:i}) with the constant rate $a = -c$ gives the bound. -/)]
theorem IsTrajectoryOn.norm_sub_le_exp_integral_input
    (hF : ContinuousOn (fun p : ℝ × E × U => s.F p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ ×ˢ 𝒰))
    (hosL : ∀ t ≥ 0, ∀ v ∈ 𝒰, osL (fun z => s.F t z v) ≤ ((-c : ℝ) : EReal))
    (hℓ : ∀ t ≥ 0, ∀ z, LipschitzOnWith ℓ (fun v => s.F t z v) 𝒰)
    (ht₀ : 0 ≤ t₀)
    (hux : ContinuousOn ux (Ico t₀ T))
    (huy : ContinuousOn uy (Ico t₀ T))
    (hux𝒰 : MapsTo ux (Ico t₀ T) 𝒰)
    (huy𝒰 : MapsTo uy (Ico t₀ T) 𝒰)
    (hx : s.IsTrajectoryOn ux x (Ico t₀ T))
    (hy : s.IsTrajectoryOn uy y (Ico t₀ T)) :
    ∀ t ∈ Ico t₀ T, ‖x t - y t‖ ≤ Real.exp (-c * (t - t₀)) * ‖x t₀ - y t₀‖ +
      ℓ * ∫ τ in t₀..t, Real.exp (-c * (t - τ)) * dist (ux τ) (uy τ) := by
  intro t ht
  -- the Grönwall–Bellman Comparison Lemma at the constant rate `-c`, fed by the differential
  -- inequality
  have h := gronwall_bellman_comparison (a := fun _ => -c)
    (b := fun τ => ℓ * dist (ux τ) (uy τ)) (x := fun r => ‖x r - y r‖) continuousOn_const
    (continuousOn_const.mul (continuous_dist.comp_continuousOn (hux.prodMk huy)))
    (continuous_norm.comp_continuousOn
      ((hx.continuousOn ordConnected_Ico).sub (hy.continuousOn ordConnected_Ico)))
    (hx.diniDerivRight_norm_sub_le_of_input hF hosL hℓ ht₀ hux huy hux𝒰 huy𝒰 hy) t ht
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h
  refine h.trans_eq ?_
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  · rw [mul_comm (t - t₀), mul_comm]
  · exact intervalIntegral.integral_congr fun τ _ => by ring_nf

/-- **Incremental input-to-state stability**: for `c > 0`, if `d(ux(τ), uy(τ)) ≤ β` for every
`τ ∈ [t₀, t]`, then `‖x(t) - y(t)‖ ≤ e^{-c(t-t₀)} ‖x(t₀) - y(t₀)‖ + ℓ / c (1 - e^{-c(t-t₀)}) β`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 5.8 (ii). -/
@[blueprint "ctds:cor:ISS-contracting:ii"
  (title := "Input-state stability: incremental ISS bound")
  (latexEnv := "corollary")
  (statement := /-- Under the assumptions (B1), (B2) of \cref{ctds:thm:ISS-contracting} with
    $c > 0$ and $0 \le t_0$, let $x$, $y$ be trajectories on $[t_0, T)$ under continuous inputs
    $u_x, u_y : [t_0, T) \to \mathcal{U}$, let $t \in [t_0, T)$, and let
    $d(u_x(\tau), u_y(\tau)) \le \beta$ for all $\tau \in [t_0, t]$.  Then
    \[ \|x(t) - y(t)\| \le e^{-c (t - t_0)} \|x(t_0) - y(t_0)\|
      + \frac{\ell}{c} \bigl(1 - e^{-c (t - t_0)}\bigr) \beta. \]
    With $\beta = \sup_{\tau \in [t_0, t]} d(u_x(\tau), u_y(\tau))$ this is the incremental ISS
    bound: bounded disturbances generate bounded responses.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~5.8 (ii). -/)
  (proof := /-- Bound the input term of \cref{ctds:cor:ISS-contracting:i} by $\beta$ and
    integrate, $\int_{t_0}^{t} e^{-c (t - \tau)}\, \mathrm{d}\tau
    = (1 - e^{-c (t - t_0)})/c$. -/)]
theorem IsTrajectoryOn.norm_sub_le_exp_sup_input {β t : ℝ}
    (hF : ContinuousOn (fun p : ℝ × E × U => s.F p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ ×ˢ 𝒰))
    (hosL : ∀ t ≥ 0, ∀ v ∈ 𝒰, osL (fun z => s.F t z v) ≤ ((-c : ℝ) : EReal))
    (hℓ : ∀ t ≥ 0, ∀ z, LipschitzOnWith ℓ (fun v => s.F t z v) 𝒰)
    (hc : 0 < c)
    (ht₀ : 0 ≤ t₀)
    (hux : ContinuousOn ux (Ico t₀ T))
    (huy : ContinuousOn uy (Ico t₀ T))
    (hux𝒰 : MapsTo ux (Ico t₀ T) 𝒰)
    (huy𝒰 : MapsTo uy (Ico t₀ T) 𝒰)
    (hx : s.IsTrajectoryOn ux x (Ico t₀ T))
    (hy : s.IsTrajectoryOn uy y (Ico t₀ T))
    (ht : t ∈ Ico t₀ T)
    (hβ : ∀ τ ∈ Icc t₀ t, dist (ux τ) (uy τ) ≤ β) :
    ‖x t - y t‖ ≤
      Real.exp (-c * (t - t₀)) * ‖x t₀ - y t₀‖ + ℓ / c * (1 - Real.exp (-c * (t - t₀))) * β := by
  refine (hx.norm_sub_le_exp_integral_input hF hosL hℓ ht₀ hux huy hux𝒰 huy𝒰 hy t ht).trans
    (add_le_add le_rfl ?_)
  -- `τ ↦ e^{-c(t - τ)} / c` is a primitive of `e^{-c(t - τ)}`
  have hprim : ∀ τ, HasDerivAt (fun τ => Real.exp (-c * (t - τ)) / c)
      (Real.exp (-c * (t - τ))) τ := fun τ => by
    refine ((((hasDerivAt_id τ).const_sub t).const_mul (-c)).exp.div_const c).congr_deriv ?_
    simp only [id]
    field_simp
  calc (ℓ : ℝ) * ∫ τ in t₀..t, Real.exp (-c * (t - τ)) * dist (ux τ) (uy τ)
      ≤ ℓ * ∫ τ in t₀..t, Real.exp (-c * (t - τ)) * β := by
        refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ht.1 ?_
          ((by fun_prop : Continuous fun τ => Real.exp (-c * (t - τ)) * β).intervalIntegrable _ _)
          fun τ hτ => mul_le_mul_of_nonneg_left (hβ τ hτ) (Real.exp_pos _).le) ℓ.2
        exact ((by fun_prop : Continuous fun τ => Real.exp (-c * (t - τ))).continuousOn.mul
          ((continuous_dist.comp_continuousOn (hux.prodMk huy)).mono
            (Icc_subset_Ico_right ht.2))).intervalIntegrable_of_Icc ht.1
    _ = ℓ / c * (1 - Real.exp (-c * (t - t₀))) * β := by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun τ _ => hprim τ) ((by fun_prop : Continuous fun τ => Real.exp (-c * (t - τ)))
          |>.intervalIntegrable _ _), sub_self, mul_zero, Real.exp_zero]
        field_simp

/-- **Exponentially decaying disturbances**: if `d(ux(t), uy(t)) ≤ H e^{-h(t-t₀)}` with `h ≠ c`,
then `‖x(t) - y(t)‖ ≤ e^{-c(t-t₀)} ‖x(t₀) - y(t₀)‖ + ℓ H (e^{-h(t-t₀)} - e^{-c(t-t₀)}) / (c - h)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 5.8 (iii). -/
@[blueprint "ctds:cor:ISS-contracting:iii"
  (title := "Input-state stability: exponentially decaying disturbances")
  (latexEnv := "corollary")
  (statement := /-- Under the assumptions (B1), (B2) of \cref{ctds:thm:ISS-contracting}, with
    $0 \le t_0$, let $x$, $y$ be trajectories on $[t_0, T)$ under continuous inputs
    $u_x, u_y : [t_0, T) \to \mathcal{U}$ with
    $d(u_x(t), u_y(t)) \le H e^{-h (t - t_0)}$ for all $t \in [t_0, T)$, where $h \ne c$.  Then,
    for all $t \in [t_0, T)$,
    \[ \|x(t) - y(t)\| \le e^{-c (t - t_0)} \|x(t_0) - y(t_0)\|
      + \ell H\, \frac{e^{-h (t - t_0)} - e^{-c (t - t_0)}}{c - h}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~5.8 (iii). -/)
  (proof := /-- Bound the input term of \cref{ctds:cor:ISS-contracting:i} by
    $H e^{-h (\tau - t_0)}$ and integrate,
    $\int_{t_0}^{t} e^{-c (t - \tau)} e^{-h (\tau - t_0)}\, \mathrm{d}\tau
    = (e^{-h (t - t_0)} - e^{-c (t - t_0)})/(c - h)$. -/)]
theorem IsTrajectoryOn.norm_sub_le_exp_exponential_input {H h : ℝ}
    (hF : ContinuousOn (fun p : ℝ × E × U => s.F p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ ×ˢ 𝒰))
    (hosL : ∀ t ≥ 0, ∀ v ∈ 𝒰, osL (fun z => s.F t z v) ≤ ((-c : ℝ) : EReal))
    (hℓ : ∀ t ≥ 0, ∀ z, LipschitzOnWith ℓ (fun v => s.F t z v) 𝒰)
    (ht₀ : 0 ≤ t₀)
    (hux : ContinuousOn ux (Ico t₀ T))
    (huy : ContinuousOn uy (Ico t₀ T))
    (hux𝒰 : MapsTo ux (Ico t₀ T) 𝒰)
    (huy𝒰 : MapsTo uy (Ico t₀ T) 𝒰)
    (hx : s.IsTrajectoryOn ux x (Ico t₀ T))
    (hy : s.IsTrajectoryOn uy y (Ico t₀ T))
    (hh : h ≠ c)
    (hu : ∀ t ∈ Ico t₀ T, dist (ux t) (uy t) ≤ H * Real.exp (-h * (t - t₀))) :
    ∀ t ∈ Ico t₀ T, ‖x t - y t‖ ≤ Real.exp (-c * (t - t₀)) * ‖x t₀ - y t₀‖ +
      ℓ * H * ((Real.exp (-h * (t - t₀)) - Real.exp (-c * (t - t₀))) / (c - h)) := by
  intro t ht
  refine (hx.norm_sub_le_exp_integral_input hF hosL hℓ ht₀ hux huy hux𝒰 huy𝒰 hy t ht).trans
    (add_le_add le_rfl ?_)
  have hch : c - h ≠ 0 := sub_ne_zero.2 hh.symm
  -- a primitive of `H e^{-c(t - τ)} e^{-h(τ - t₀)}`
  have hprim : ∀ τ, HasDerivAt
      (fun τ => H * (Real.exp (-c * (t - τ)) * Real.exp (-h * (τ - t₀))) / (c - h))
      (Real.exp (-c * (t - τ)) * (H * Real.exp (-h * (τ - t₀)))) τ := fun τ => by
    refine (((((hasDerivAt_id τ).const_sub t).const_mul (-c)).exp.mul
      (((hasDerivAt_id τ).sub_const t₀).const_mul (-h)).exp).const_mul H).div_const (c - h)
      |>.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  calc (ℓ : ℝ) * ∫ τ in t₀..t, Real.exp (-c * (t - τ)) * dist (ux τ) (uy τ)
      ≤ ℓ * ∫ τ in t₀..t, Real.exp (-c * (t - τ)) * (H * Real.exp (-h * (τ - t₀))) := by
        refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ht.1 ?_
          ((by fun_prop : Continuous fun τ =>
            Real.exp (-c * (t - τ)) * (H * Real.exp (-h * (τ - t₀)))).intervalIntegrable _ _)
          fun τ hτ => mul_le_mul_of_nonneg_left (hu τ ⟨hτ.1, hτ.2.trans_lt ht.2⟩)
            (Real.exp_pos _).le) ℓ.2
        exact ((by fun_prop : Continuous fun τ => Real.exp (-c * (t - τ))).continuousOn.mul
          ((continuous_dist.comp_continuousOn (hux.prodMk huy)).mono
            (Icc_subset_Ico_right ht.2))).intervalIntegrable_of_Icc ht.1
    _ = ℓ * H * ((Real.exp (-h * (t - t₀)) - Real.exp (-c * (t - t₀))) / (c - h)) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hprim τ)
          ((by fun_prop : Continuous fun τ =>
            Real.exp (-c * (t - τ)) * (H * Real.exp (-h * (τ - t₀)))).intervalIntegrable _ _),
          sub_self, mul_zero, Real.exp_zero, sub_self, mul_zero, Real.exp_zero]
        field_simp

/-- **Exponentially decaying disturbances, resonant case**: if
`d(ux(t), uy(t)) ≤ H e^{-c(t-t₀)}`, then
`‖x(t) - y(t)‖ ≤ e^{-c(t-t₀)} ‖x(t₀) - y(t₀)‖ + ℓ H (t - t₀) e^{-c(t-t₀)}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 5.8 (iii). -/
@[blueprint "ctds:cor:ISS-contracting:iii:resonant"
  (title := "Input-state stability: exponential disturbances, resonant case")
  (latexEnv := "corollary")
  (statement := /-- Under the assumptions (B1), (B2) of \cref{ctds:thm:ISS-contracting}, with
    $0 \le t_0$, let $x$, $y$ be trajectories on $[t_0, T)$ under continuous inputs
    $u_x, u_y : [t_0, T) \to \mathcal{U}$ with $d(u_x(t), u_y(t)) \le H e^{-c (t - t_0)}$ for all
    $t \in [t_0, T)$.  Then, for all $t \in [t_0, T)$,
    \[ \|x(t) - y(t)\| \le e^{-c (t - t_0)} \|x(t_0) - y(t_0)\|
      + \ell H\, (t - t_0)\, e^{-c (t - t_0)}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~5.8 (iii). -/)
  (proof := /-- Bound the input term of \cref{ctds:cor:ISS-contracting:i} by
    $H e^{-c (\tau - t_0)}$; the integrand $e^{-c (t - \tau)} e^{-c (\tau - t_0)}$ is the
    constant $e^{-c (t - t_0)}$. -/)]
theorem IsTrajectoryOn.norm_sub_le_exp_exponential_input_resonant {H : ℝ}
    (hF : ContinuousOn (fun p : ℝ × E × U => s.F p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ ×ˢ 𝒰))
    (hosL : ∀ t ≥ 0, ∀ v ∈ 𝒰, osL (fun z => s.F t z v) ≤ ((-c : ℝ) : EReal))
    (hℓ : ∀ t ≥ 0, ∀ z, LipschitzOnWith ℓ (fun v => s.F t z v) 𝒰)
    (ht₀ : 0 ≤ t₀)
    (hux : ContinuousOn ux (Ico t₀ T))
    (huy : ContinuousOn uy (Ico t₀ T))
    (hux𝒰 : MapsTo ux (Ico t₀ T) 𝒰)
    (huy𝒰 : MapsTo uy (Ico t₀ T) 𝒰)
    (hx : s.IsTrajectoryOn ux x (Ico t₀ T))
    (hy : s.IsTrajectoryOn uy y (Ico t₀ T))
    (hu : ∀ t ∈ Ico t₀ T, dist (ux t) (uy t) ≤ H * Real.exp (-c * (t - t₀))) :
    ∀ t ∈ Ico t₀ T, ‖x t - y t‖ ≤ Real.exp (-c * (t - t₀)) * ‖x t₀ - y t₀‖ +
      ℓ * H * (t - t₀) * Real.exp (-c * (t - t₀)) := by
  intro t ht
  refine (hx.norm_sub_le_exp_integral_input hF hosL hℓ ht₀ hux huy hux𝒰 huy𝒰 hy t ht).trans
    (add_le_add le_rfl ?_)
  calc (ℓ : ℝ) * ∫ τ in t₀..t, Real.exp (-c * (t - τ)) * dist (ux τ) (uy τ)
      ≤ ℓ * ∫ τ in t₀..t, Real.exp (-c * (t - τ)) * (H * Real.exp (-c * (τ - t₀))) := by
        refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ht.1 ?_
          ((by fun_prop : Continuous fun τ =>
            Real.exp (-c * (t - τ)) * (H * Real.exp (-c * (τ - t₀)))).intervalIntegrable _ _)
          fun τ hτ => mul_le_mul_of_nonneg_left (hu τ ⟨hτ.1, hτ.2.trans_lt ht.2⟩)
            (Real.exp_pos _).le) ℓ.2
        exact ((by fun_prop : Continuous fun τ => Real.exp (-c * (t - τ))).continuousOn.mul
          ((continuous_dist.comp_continuousOn (hux.prodMk huy)).mono
            (Icc_subset_Ico_right ht.2))).intervalIntegrable_of_Icc ht.1
    -- the integrand is the constant `H e^{-c(t - t₀)}`
    _ = ℓ * ∫ _ in t₀..t, H * Real.exp (-c * (t - t₀)) := by
        congr 1
        refine intervalIntegral.integral_congr fun τ _ => ?_
        rw [mul_left_comm, ← Real.exp_add]
        ring_nf
    _ = ℓ * H * (t - t₀) * Real.exp (-c * (t - t₀)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring

end Metric

section NormedInput

variable {E U Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] {s : ContinuousSystem E U Y} {𝒰 : Set U} {c : ℝ} {ℓ : ℝ≥0}
  {x y : ℝ → E} {ux uy : ℝ → U} {xstar : E} {umax : ℝ}

/-- **Contracting systems are exponentially incrementally ISS**: if every map `F(t, ·, v)`,
`t ≥ 0`, `v ∈ 𝒰`, is one-sided Lipschitz with `-c`, `c > 0`, and every map `F(t, x, ·)` is
`ℓ`-Lipschitz on `𝒰`, the system is exponentially incrementally input-to-state stable on `𝒰` with
overshoot `1`, rate `c` and gain `ℓ / c`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 5.8 (ii). -/
@[blueprint "ctds:cor:ISS-contracting:ii:incremental"
  (title := "Input-state stability: incremental ISS")
  (latexEnv := "corollary")
  (statement := /-- Under the assumptions (B1), (B2) of \cref{ctds:thm:ISS-contracting} with
    $c > 0$, the system is exponentially incrementally input-to-state stable on $\mathcal{U}$
    with overshoot $1$, rate $c$ and gain $\ell / c$
    (\cref{def:continuousSystem-exponentiallyIncrementallyInputToStateStableWith}).  The
    continuity of $F$ and of the inputs is not needed.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~5.8 (ii). -/)
  (proof := /-- Let $x$, $y$ be trajectories on $[t_0, t_1]$, $t_0 \ge 0$, under inputs with
    values in $\mathcal{U}$, let $t \in [t_0, t_1]$ and let $M$ bound
    $\|u_x - u_y\|$ on $[t_0, t]$.  The difference $e = x - y$ is absolutely continuous on
    $[t_0, t]$, with derivative $F(\tau, x(\tau), u_x(\tau)) - F(\tau, y(\tau), u_y(\tau))$ at
    almost every $\tau$ (\cref{def:continuousSystem-isTrajectoryOn}).  The chain of inequalities
    in the proof of \cref{ctds:thm:ISS-contracting} holds at almost every $\tau$ and gives
    $\|e\|\, \tfrac{\mathrm{d}}{\mathrm{d}\tau}\|e\| \le -c \|e\|^2 + \ell M \|e\|$, so
    $\tfrac{\mathrm{d}}{\mathrm{d}\tau}\|e\| \le -c \|e\| + \ell M$ almost everywhere (where
    $e(\tau) = 0$ the nonnegative function $\|e\|$ has a minimum, and its derivative vanishes).
    The function $w(\tau) = e^{-c (\tau - t_0)} \|e(t_0)\|
    + \frac{\ell M}{c}(1 - e^{-c (\tau - t_0)})$ solves $\dot w = -c w + \ell M$ with
    $w(t_0) = \|e(t_0)\|$, and the comparison lemma for absolutely continuous functions
    (\cref{thm:absolutelyContinuousOnInterval-comparison-lemma}), which integrates
    $\tfrac{\mathrm{d}}{\mathrm{d}\tau}\bigl(e^{c \tau} (\|e(\tau)\| - w(\tau))\bigr) \le 0$,
    gives $\|e(t)\| \le w(t)
    = e^{-c (t - t_0)} \|e(t_0)\| + \frac{\ell}{c}(1 - e^{-c (t - t_0)}) M$, at most
    $e^{-c (t - t_0)} \|e(t_0)\| + \frac{\ell}{c} M$. -/)]
theorem exponentiallyIncrementallyInputToStateStableWith_of_oneSidedLipschitz
    (hosL : ∀ t ≥ 0, ∀ v ∈ 𝒰, osL (fun z => s.F t z v) ≤ ((-c : ℝ) : EReal))
    (hℓ : ∀ t ≥ 0, ∀ z, LipschitzOnWith ℓ (fun v => s.F t z v) 𝒰)
    (hc : 0 < c) :
    s.ExponentiallyIncrementallyInputToStateStableWith 𝒰 1 c (ℓ / c) := by
  intro t₀ ht₀ t₁ ux uy x y hux huy hx hy t ht M hM
  have hsub : Icc t₀ t ⊆ Icc t₀ t₁ := Icc_subset_Icc_right ht.2
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM t₀ (left_mem_Icc.2 ht.1))
  -- `‖x - y‖` is absolutely continuous on `[t₀, t]`
  have hac : AbsolutelyContinuousOnInterval (fun r => ‖x r - y r‖) t₀ t :=
    ((hx.absolutelyContinuousOnInterval (uIcc_of_le ht.1 ▸ hsub)).sub
      (hy.absolutelyContinuousOnInterval (uIcc_of_le ht.1 ▸ hsub))).norm
  -- `‖x - y‖` grows at most at the rate `-c ‖x - y‖ + ℓ M`, almost everywhere
  have hrate : ∀ᵐ r, r ∈ Ioo t₀ t →
      deriv (fun r => ‖x r - y r‖) r ≤ -c * ‖x r - y r‖ + ℓ * M := by
    filter_upwards [hx.ae_hasDerivAt, hy.ae_hasDerivAt, hac.ae_differentiableAt]
      with r hxr hyr hmr hr
    have hr₁ : r ∈ Icc t₀ t₁ := hsub (Ioo_subset_Icc_self hr)
    have h0 : 0 ≤ r := ht₀.trans hr₁.1
    have hri : r ∈ interior (Icc t₀ t₁) := by
      rw [interior_Icc]
      exact ⟨hr.1, hr.2.trans_le ht.2⟩
    -- `‖x - y‖ ṁ = ⟦F(r, x, ux) - F(r, y, uy); x - y⟧`, by the curve norm derivative formula
    have hδ : HasDerivAt (fun r => x r - y r)
        (s.F r (x r) (ux r) - s.F r (y r) (uy r)) r := (hxr hri).sub (hyr hri)
    have hpair := RegularPairing.norm_mul_diniDerivRight_norm_eq hδ.hasDerivWithinAt
    rw [diniDerivRight_of_hasDerivWithinAt
      (hmr (Icc_subset_uIcc (Ioo_subset_Icc_self hr))).hasDerivAt.hasDerivWithinAt,
      ← EReal.coe_mul, EReal.coe_eq_coe_iff] at hpair
    -- the chain of inequalities of the differential inequality, with `‖ux - uy‖ ≤ M`
    have hchain : ‖x r - y r‖ * deriv (fun r => ‖x r - y r‖) r ≤
        -c * ‖x r - y r‖ ^ 2 + ℓ * M * ‖x r - y r‖ := by
      rw [hpair]
      refine (pairing_sub_le_of_input (hosL r h0 (ux r) (hux r hr₁)) (hℓ r h0 (y r)) (hux r hr₁)
        (huy r hr₁)).trans ?_
      rw [dist_eq_norm]
      gcongr
      exact hM r (Ioo_subset_Icc_self hr)
    rcases (norm_nonneg (x r - y r)).lt_or_eq with hpos | hzero
    · -- where `x(r) ≠ y(r)`, divide by `‖x(r) - y(r)‖`
      exact le_of_mul_le_mul_left (hchain.trans_eq (by ring)) hpos
    · -- where `x(r) = y(r)`, the nonnegative `‖x - y‖` has a minimum, and its derivative vanishes
      have hmin : IsLocalMin (fun r => ‖x r - y r‖) r :=
        Eventually.of_forall fun r' => (hzero.symm.trans_le (norm_nonneg (x r' - y r')) :)
      rw [hmin.deriv_eq_zero, ← hzero, mul_zero, zero_add]
      positivity
  -- compare with the solution `w` of `ẇ = -c w + ℓ M`, `w(t₀) = ‖x(t₀) - y(t₀)‖`
  have hexp : ∀ r, HasDerivAt (fun r => Real.exp (-c * (r - t₀)))
      (Real.exp (-c * (r - t₀)) * -c) r := fun r =>
    (((hasDerivAt_id r).sub_const t₀).const_mul (-c)).exp.congr_deriv (by simp)
  have hw : ∀ r, HasDerivAt (fun r => Real.exp (-c * (r - t₀)) * ‖x t₀ - y t₀‖ +
      ℓ * M / c * (1 - Real.exp (-c * (r - t₀))))
      (-c * (Real.exp (-c * (r - t₀)) * ‖x t₀ - y t₀‖ +
        ℓ * M / c * (1 - Real.exp (-c * (r - t₀)))) + ℓ * M) r := fun r =>
    ((hexp r).mul_const _).add (((hexp r).const_sub 1).const_mul _) |>.congr_deriv (by
      field_simp
      ring)
  have hcmp := AbsolutelyContinuousOnInterval.comparison_lemma
    (f := fun _ z => -c * z + ℓ * M) (L := -c) hac
    ((ContDiff.contDiffOn (by fun_prop)).absolutelyContinuousOnInterval)
    (Eventually.of_forall fun r _ _ => by ring_nf; rfl) hrate
    (Eventually.of_forall fun r _ => (hw r).deriv.ge) (by simp) t (right_mem_Icc.2 ht.1)
  -- and `(ℓ M / c) (1 - e^{-c(t - t₀)}) ≤ (ℓ / c) M`
  have hg : 0 ≤ ℓ * M / c := by positivity
  have hE := Real.exp_pos (-c * (t - t₀))
  refine hcmp.trans ?_
  rw [one_mul, show (ℓ : ℝ) / c * M = ℓ * M / c by ring]
  nlinarith

/-- **Forward invariance of the ball of radius `ℓ u_max / c`**: under the hypotheses of the
differential inequality with `c > 0`, if `0 ∈ 𝒰` and the zero-input fields share the equilibrium
`x⋆`, a trajectory on `[t₀, t₁]`, `t₀ ≥ 0`, under a continuous input `uy` with `‖uy(t)‖ ≤ u_max`
that starts in the closed ball about `x⋆` of radius `ℓ u_max / c` stays in it.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 5.2.3. -/
@[blueprint "ctds:cor:ISS-contracting:ball:invariant"
  (title := "Bounded inputs: a forward invariant ball")
  (latexEnv := "corollary")
  (statement := /-- Under the assumptions (B1), (B2) of \cref{ctds:thm:ISS-contracting} with
    $c > 0$, suppose $0 \in \mathcal{U}$ and $F(t, x^\star, 0) = 0$ for every $t \ge 0$.  Let
    $0 \le t_0$ and let $y$ be a trajectory on $[t_0, t_1]$
    (\cref{def:continuousSystem-isTrajectoryOn}) under a continuous input
    $u_y : [t_0, t_1] \to \mathcal{U}$ with $\|u_y(t)\| \le u_{\max}$ for all
    $t \in [t_0, t_1]$.  If $y(t_0)$ lies in the closed ball about $x^\star$ of radius
    $\ell u_{\max}/c$, then so does $y(t)$ for every $t \in [t_0, t_1]$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~5.2.3. -/)
  (proof := /-- The constant map $x^\star$ is a trajectory under the zero input on
    $[0, \infty)$, where $F(t, x^\star, 0) = 0$
    (as in \cref{lem:continuousSystem-isTrajectoryOn-const}).  The incremental ISS bound
    \cref{ctds:cor:ISS-contracting:ii} for $y$ and $x^\star$ on $[t_0, t_1)$, with
    $\beta = u_{\max}$, gives, with $r = \ell u_{\max}/c$,
    $\|y(t) - x^\star\| \le e^{-c (t - t_0)} r + (1 - e^{-c (t - t_0)}) r = r$ for
    $t \in [t_0, t_1)$, and at $t_1$ by continuity of $y$. -/)]
theorem IsTrajectoryOn.mem_closedBall_of_norm_input_le {t₀ t₁ : ℝ}
    (hF : ContinuousOn (fun p : ℝ × E × U => s.F p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ ×ˢ 𝒰))
    (hosL : ∀ t ≥ 0, ∀ v ∈ 𝒰, osL (fun z => s.F t z v) ≤ ((-c : ℝ) : EReal))
    (hℓ : ∀ t ≥ 0, ∀ z, LipschitzOnWith ℓ (fun v => s.F t z v) 𝒰)
    (hc : 0 < c)
    (h𝒰 : (0 : U) ∈ 𝒰)
    (hxstar : ∀ t ≥ 0, s.F t xstar 0 = 0)
    (ht₀ : 0 ≤ t₀)
    (huy : ContinuousOn uy (Icc t₀ t₁))
    (huy𝒰 : MapsTo uy (Icc t₀ t₁) 𝒰)
    (humax : ∀ t ∈ Icc t₀ t₁, ‖uy t‖ ≤ umax)
    (hy : s.IsTrajectoryOn uy y (Icc t₀ t₁))
    (hy₀ : y t₀ ∈ closedBall xstar (ℓ * umax / c)) :
    ∀ t ∈ Icc t₀ t₁, y t ∈ closedBall xstar (ℓ * umax / c) := by
  -- the constant map `x⋆` is a trajectory under the zero input on `[0, ∞)`
  have hconst : s.IsTrajectoryOn (fun _ => (0 : U)) (fun _ => xstar) (Ici 0) :=
    fun a b hab hJ => by
      have h0 : EqOn (fun τ => s.vectorField (fun _ => (0 : U)) τ xstar) (fun _ => 0)
          (uIcc a b) := fun τ hτ => hxstar τ (hJ (uIcc_of_le hab ▸ hτ))
      exact ⟨(continuousOn_const.congr h0).intervalIntegrable, by
        rw [sub_self, intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]⟩
  -- on `[t₀, t₁)`: the incremental ISS bound for `y` and `x⋆` with `β = u_max`
  have hIco : ∀ t ∈ Ico t₀ t₁, y t ∈ closedBall xstar (ℓ * umax / c) := fun t ht => by
    have h := (hy.mono Ico_subset_Icc_self).norm_sub_le_exp_sup_input (y := fun _ => xstar)
      (uy := fun _ => 0) (β := umax) hF hosL hℓ hc ht₀ (huy.mono Ico_subset_Icc_self)
      continuousOn_const (huy𝒰.mono_left Ico_subset_Icc_self) (fun _ _ => h𝒰)
      (hconst.mono fun τ hτ => ht₀.trans hτ.1) ht fun τ hτ => by
        rw [dist_zero_right]
        exact humax τ ⟨hτ.1, hτ.2.trans ht.2.le⟩
    rw [mem_closedBall, dist_eq_norm] at hy₀ ⊢
    have hE := Real.exp_pos (-c * (t - t₀))
    calc ‖y t - xstar‖
        ≤ Real.exp (-c * (t - t₀)) * ‖y t₀ - xstar‖ +
            ℓ / c * (1 - Real.exp (-c * (t - t₀))) * umax := h
      _ ≤ Real.exp (-c * (t - t₀)) * (ℓ * umax / c) +
            ℓ / c * (1 - Real.exp (-c * (t - t₀))) * umax := by gcongr
      _ = ℓ * umax / c := by ring
  intro t ht
  rcases ht.2.lt_or_eq with ht₁ | rfl
  · exact hIco t ⟨ht.1, ht₁⟩
  rcases ht.1.eq_or_lt with rfl | ht₀t
  · exact hy₀
  -- at `t₁`, by continuity of `y`
  have := right_nhdsWithin_Ico_neBot ht₀t
  exact isClosed_closedBall.mem_of_tendsto
    (((hy.continuousOn ordConnected_Icc) t ht).mono Ico_subset_Icc_self).tendsto
    (eventually_nhdsWithin_of_forall hIco)

/-- **Global attractivity of the ball of radius `ℓ u_max / c`**: under the hypotheses of the
differential inequality with `c > 0`, if `0 ∈ 𝒰` and the zero-input fields share the equilibrium
`x⋆`, every trajectory on `[t₀, ∞)`, `t₀ ≥ 0`, under a continuous input `uy` with
`‖uy(t)‖ ≤ u_max` approaches the closed ball about `x⋆` of radius `ℓ u_max / c`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 5.2.3. -/
@[blueprint "ctds:cor:ISS-contracting:ball:attractive"
  (title := "Bounded inputs: a globally attractive ball")
  (latexEnv := "corollary")
  (statement := /-- Under the assumptions (B1), (B2) of \cref{ctds:thm:ISS-contracting} with
    $c > 0$, suppose $0 \in \mathcal{U}$ and $F(t, x^\star, 0) = 0$ for every $t \ge 0$.  Let
    $0 \le t_0$ and let $y$ be a trajectory on $[t_0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}) under a continuous input
    $u_y : [t_0, \infty) \to \mathcal{U}$ with $\|u_y(t)\| \le u_{\max}$ for all $t \ge t_0$.
    Then $y$ approaches the closed ball $B$ about $x^\star$ of radius $\ell u_{\max}/c$:
    \[ \lim_{t \to +\infty} \operatorname{dist}\bigl(y(t), B\bigr) = 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~5.2.3. -/)
  (proof := /-- The constant map $x^\star$ is a trajectory under the zero input on
    $[0, \infty)$, where $F(t, x^\star, 0) = 0$
    (as in \cref{lem:continuousSystem-isTrajectoryOn-const}).  The incremental ISS bound
    \cref{ctds:cor:ISS-contracting:ii} for $y$ and $x^\star$ from $t_0$, with
    $\beta = u_{\max}$, gives
    $\|y(t) - x^\star\| \le e^{-c (t - t_0)} \|y(t_0) - x^\star\| + \ell u_{\max}/c$, so the
    distance from $y(t)$ to $B$ is at most $e^{-c (t - t_0)} \|y(t_0) - x^\star\| \to 0$. -/)]
theorem IsTrajectoryOn.tendsto_infDist_closedBall_of_norm_input_le {t₀ : ℝ}
    (hF : ContinuousOn (fun p : ℝ × E × U => s.F p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ ×ˢ 𝒰))
    (hosL : ∀ t ≥ 0, ∀ v ∈ 𝒰, osL (fun z => s.F t z v) ≤ ((-c : ℝ) : EReal))
    (hℓ : ∀ t ≥ 0, ∀ z, LipschitzOnWith ℓ (fun v => s.F t z v) 𝒰)
    (hc : 0 < c)
    (h𝒰 : (0 : U) ∈ 𝒰)
    (hxstar : ∀ t ≥ 0, s.F t xstar 0 = 0)
    (ht₀ : 0 ≤ t₀)
    (huy : ContinuousOn uy (Ici t₀))
    (huy𝒰 : MapsTo uy (Ici t₀) 𝒰)
    (humax : ∀ t ≥ t₀, ‖uy t‖ ≤ umax)
    (hy : s.IsTrajectoryOn uy y (Ici t₀)) :
    Tendsto (fun t => infDist (y t) (closedBall xstar (ℓ * umax / c))) atTop (𝓝 0) := by
  -- the constant map `x⋆` is a trajectory under the zero input on `[0, ∞)`
  have hconst : s.IsTrajectoryOn (fun _ => (0 : U)) (fun _ => xstar) (Ici 0) :=
    fun a b hab hJ => by
      have h0 : EqOn (fun τ => s.vectorField (fun _ => (0 : U)) τ xstar) (fun _ => 0)
          (uIcc a b) := fun τ hτ => hxstar τ (hJ (uIcc_of_le hab ▸ hτ))
      exact ⟨(continuousOn_const.congr h0).intervalIntegrable, by
        rw [sub_self, intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]⟩
  have hr : 0 ≤ ℓ * umax / c := by
    have := (norm_nonneg _).trans (humax t₀ le_rfl)
    positivity
  refine squeeze_zero' (g := fun t => Real.exp (-c * (t - t₀)) * ‖y t₀ - xstar‖)
    (Eventually.of_forall fun t => infDist_nonneg)
    ((eventually_ge_atTop t₀).mono fun t ht => ?_) ?_
  · -- the incremental ISS bound for `y` and `x⋆` with `β = u_max`: `y(t)` lies within
    -- `e^{-c(t - t₀)} ‖y(t₀) - x⋆‖` of the ball
    have h := (hy.mono Ico_subset_Ici_self).norm_sub_le_exp_sup_input (T := t + 1)
      (y := fun _ => xstar) (uy := fun _ => 0) (β := umax) hF hosL hℓ hc ht₀
      (huy.mono Ico_subset_Ici_self) continuousOn_const (huy𝒰.mono_left Ico_subset_Ici_self)
      (fun _ _ => h𝒰) (hconst.mono fun τ hτ => ht₀.trans hτ.1) ⟨ht, lt_add_one t⟩
      fun τ hτ => by
        rw [dist_zero_right]
        exact humax τ hτ.1
    have hδ : 0 ≤ Real.exp (-c * (t - t₀)) * ‖y t₀ - xstar‖ := by positivity
    have hmem : y t ∈ cthickening (Real.exp (-c * (t - t₀)) * ‖y t₀ - xstar‖)
        (closedBall xstar (ℓ * umax / c)) := by
      rw [cthickening_closedBall hδ hr, mem_closedBall, dist_eq_norm]
      refine h.trans (add_le_add le_rfl ?_)
      have hE := Real.exp_pos (-c * (t - t₀))
      rw [show (ℓ : ℝ) / c * (1 - Real.exp (-c * (t - t₀))) * umax =
        ℓ * umax / c * (1 - Real.exp (-c * (t - t₀))) by ring]
      nlinarith
    exact ENNReal.toReal_le_of_le_ofReal hδ (mem_cthickening_iff.1 hmem)
  · -- `e^{-c(t - t₀)} → 0`
    have h1 : Tendsto (fun t : ℝ => -c * (t - t₀)) atTop atBot :=
      ((tendsto_atTop_add_const_right atTop (-t₀) tendsto_id).const_mul_atTop_of_neg
        (neg_lt_zero.2 hc)).congr fun t => by simp [sub_eq_add_neg]
    simpa only [zero_mul, Function.comp_def] using
      (Real.tendsto_exp_atBot.comp h1).mul_const ‖y t₀ - xstar‖

/-- **Incremental `L^q` gain**: for `c > 0` and `q ∈ [1, ∞]`, two trajectories on `[0, ∞)` under
continuous inputs with `x(0) = y(0)` satisfy `‖x - y‖_q ≤ ℓ / c ‖ux - uy‖_q`, the signal norms
being the `L^q` norms on `[0, ∞)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 5.9 (iv). -/
@[blueprint "ctds:cor:ISS-contracting-II"
  (title := "Input-state stability: incremental gain")
  (latexEnv := "corollary")
  (statement := /-- For a signal $z : [0, \infty) \to V$ in a normed space and
    $q \in [1, +\infty]$, let
    $\|z(\cdot)\|_{\cdot,q} = \bigl(\int_0^{+\infty} \|z(t)\|^q\,\mathrm{d}t\bigr)^{1/q}$ for
    $q < \infty$ and $\|z(\cdot)\|_{\cdot,\infty} = \operatorname{ess\,sup}_{t \ge 0} \|z(t)\|$,
    with value $+\infty$ allowed: the $L^q$ norm on $[0, \infty)$.  Under the assumptions (B1),
    (B2) of \cref{ctds:thm:ISS-contracting} with $c > 0$, two trajectories $x$, $y$ on
    $[0, \infty)$ under continuous inputs $u_x, u_y : [0, \infty) \to \mathcal{U}$ with
    $x(0) = y(0)$ satisfy
    \[ \|x(\cdot) - y(\cdot)\|_{\cdot,q}
      \le \frac{\ell}{c}\, \|u_x(\cdot) - u_y(\cdot)\|_{\cdot,q}: \]
    the incremental $L^q$ gain is at most $\ell / c$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~5.9 (iv). -/)
  (proof := /-- With $x(0) = y(0)$, the convolution bound \cref{ctds:cor:ISS-contracting:i}
    reads $\|x(t) - y(t)\| \le \int_0^t k(t - \tau) \|u_x(\tau) - u_y(\tau)\|\,\mathrm{d}\tau$
    with the kernel $k(s) = \ell e^{-c s}$, whose $L^1$ norm on $[0, \infty)$ is $\ell / c$.
    Young's inequality for an integrable kernel (\cref{lem:eLpNorm-convolution-Ici-le}) and
    monotonicity of the $L^q$ norm give the claim. -/)]
theorem IsTrajectoryOn.eLpNorm_sub_le_input {q : ℝ≥0∞}
    (hF : ContinuousOn (fun p : ℝ × E × U => s.F p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ ×ˢ 𝒰))
    (hosL : ∀ t ≥ 0, ∀ v ∈ 𝒰, osL (fun z => s.F t z v) ≤ ((-c : ℝ) : EReal))
    (hℓ : ∀ t ≥ 0, ∀ z, LipschitzOnWith ℓ (fun v => s.F t z v) 𝒰)
    (hc : 0 < c)
    (hux : ContinuousOn ux (Ici 0))
    (huy : ContinuousOn uy (Ici 0))
    (hux𝒰 : MapsTo ux (Ici 0) 𝒰)
    (huy𝒰 : MapsTo uy (Ici 0) 𝒰)
    (hx : s.IsTrajectoryOn ux x (Ici 0))
    (hy : s.IsTrajectoryOn uy y (Ici 0))
    (h₀ : x 0 = y 0)
    (hq : 1 ≤ q) :
    eLpNorm (fun t => x t - y t) q (volume.restrict (Ici 0)) ≤
      ENNReal.ofReal (ℓ / c) * eLpNorm (fun t => ux t - uy t) q (volume.restrict (Ici 0)) := by
  have hv : ContinuousOn (fun τ => ux τ - uy τ) (Ici 0) := hux.sub huy
  -- the kernel `k(s) = ℓ e^{-cs}` has `L¹` norm `ℓ / c` on `[0, ∞)`
  have hk : eLpNorm (fun s => ℓ * Real.exp (-c * s)) 1 (volume.restrict (Ici 0)) =
      ENNReal.ofReal (ℓ / c) := by
    have hint : IntegrableOn (fun s => (ℓ : ℝ) * Real.exp (-c * s)) (Ici 0) :=
      ((integrableOn_Ici_iff_integrableOn_Ioi).2
        (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hc) 0)).const_mul _
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      lintegral_congr fun s => Real.eNorm_of_nonneg (by positivity),
      ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun s => by positivity),
      integral_Ici_eq_integral_Ioi, integral_const_mul,
      integral_exp_mul_Ioi (neg_lt_zero.2 hc) 0]
    congr 1
    field_simp
    simp
  calc eLpNorm (fun t => x t - y t) q (volume.restrict (Ici 0))
      ≤ eLpNorm (fun t => ∫ τ in 0..t, ℓ * Real.exp (-c * (t - τ)) * ‖ux τ - uy τ‖) q
          (volume.restrict (Ici 0)) := by
        refine eLpNorm_mono_ae_real (((hx.continuousOn ordConnected_Ici).sub
          (hy.continuousOn ordConnected_Ici)).aestronglyMeasurable measurableSet_Ici) ?_
        filter_upwards [self_mem_ae_restrict measurableSet_Ici] with t ht
        -- the convolution bound from `0`, with `x(0) = y(0)`
        have h := (hx.mono Ico_subset_Ici_self).norm_sub_le_exp_integral_input (T := t + 1)
          hF hosL hℓ le_rfl (hux.mono Ico_subset_Ici_self) (huy.mono Ico_subset_Ici_self)
          (hux𝒰.mono_left Ico_subset_Ici_self) (huy𝒰.mono_left Ico_subset_Ici_self)
          (hy.mono Ico_subset_Ici_self) t ⟨ht, lt_add_one t⟩
        rw [h₀, sub_self, norm_zero, mul_zero, zero_add,
          ← intervalIntegral.integral_const_mul] at h
        refine h.trans_eq (intervalIntegral.integral_congr fun τ _ => ?_)
        simp only [dist_eq_norm]
        ring
    -- Young's inequality for the kernel `k`
    _ ≤ eLpNorm (fun s => ℓ * Real.exp (-c * s)) 1 (volume.restrict (Ici 0)) *
          eLpNorm (fun τ => ‖ux τ - uy τ‖) q (volume.restrict (Ici 0)) :=
        eLpNorm_convolution_Ici_le (k := fun s => ℓ * Real.exp (-c * s)) hq
          (by fun_prop : Continuous fun s => (ℓ : ℝ) * Real.exp (-c * s)).aestronglyMeasurable
          ((continuous_norm.comp_continuousOn hv).aestronglyMeasurable measurableSet_Ici)
    _ = ENNReal.ofReal (ℓ / c) * eLpNorm (fun t => ux t - uy t) q (volume.restrict (Ici 0)) := by
        rw [hk, eLpNorm_norm _ (hv.aestronglyMeasurable measurableSet_Ici)]

end NormedInput

end ContinuousSystem

namespace DiscreteSystem

/-! ## Discrete time -/

section Metric

variable {E U Y : Type*} [MetricSpace E] [MetricSpace U] {s : DiscreteSystem E U Y} {𝒰 : Set U}
  {ρ ℓ : ℝ≥0} {x y : ℕ → E} {ux uy : ℕ → U}

/-- **Incremental input-to-state stability, one step**: if every map `F(k, ·, v)`, `v ∈ 𝒰`, is
`ρ`-Lipschitz and every map `F(k, x, ·)` is `ℓ`-Lipschitz on `𝒰`, two trajectories under inputs
with values in `𝒰` satisfy `d(x(k+1), y(k+1)) ≤ ρ d(x(k), y(k)) + ℓ d(ux(k), uy(k))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.20. -/
@[blueprint "ctds:thm:discrete-ISS"
  (title := "Incremental input-to-state stability, discrete time")
  (statement := /-- Let $\mathcal{U} \subseteq U$ and consider the discrete-time system
    $x(k+1) = F(k, x(k), u(k))$ (\cref{def:discreteSystem}) with inputs $u : \mathbb{N} \to
    \mathcal{U}$.  Assume that
    \begin{enumerate}
    \item[(D1)] $\operatorname{Lip}\bigl(F(k, \cdot, v)\bigr) \le \rho$ for all
      $k \in \mathbb{N}$ and $v \in \mathcal{U}$;
    \item[(D2)] $d\bigl(F(k, x, v), F(k, x, w)\bigr) \le \ell\, d(v, w)$ for all
      $k \in \mathbb{N}$, all states $x$ and $v, w \in \mathcal{U}$.
    \end{enumerate}
    Then any two trajectories $x$, $y$ (\cref{def:discreteSystem-isTrajectory}) under inputs
    $u_x, u_y : \mathbb{N} \to \mathcal{U}$ satisfy, for all $k \in \mathbb{N}$,
    \[ d\bigl(x(k+1), y(k+1)\bigr) \le \rho\, d\bigl(x(k), y(k)\bigr)
      + \ell\, d\bigl(u_x(k), u_y(k)\bigr). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.20. -/)
  (proof := /-- The triangle inequality through $F(k, y(k), u_x(k))$, then (D1) on the first
    term and (D2) on the second. -/)]
theorem IsTrajectory.dist_succ_le_of_input
    (hρ : ∀ k, ∀ v ∈ 𝒰, LipschitzWith ρ (fun z => s.F k z v))
    (hℓ : ∀ k z, LipschitzOnWith ℓ (fun v => s.F k z v) 𝒰)
    (hux : ∀ k, ux k ∈ 𝒰)
    (huy : ∀ k, uy k ∈ 𝒰)
    (hx : s.IsTrajectory ux x)
    (hy : s.IsTrajectory uy y)
    (k : ℕ) :
    dist (x (k + 1)) (y (k + 1)) ≤ ρ * dist (x k) (y k) + ℓ * dist (ux k) (uy k) := by
  rw [hx k, hy k, vectorField_apply, vectorField_apply]
  calc dist (s.F k (x k) (ux k)) (s.F k (y k) (uy k))
      ≤ dist (s.F k (x k) (ux k)) (s.F k (y k) (ux k)) +
          dist (s.F k (y k) (ux k)) (s.F k (y k) (uy k)) := dist_triangle _ _ _
    _ ≤ ρ * dist (x k) (y k) + ℓ * dist (ux k) (uy k) :=
        add_le_add ((hρ k (ux k) (hux k)).dist_le_mul _ _)
          ((hℓ k (y k)).dist_le_mul _ (hux k) _ (huy k))

/-- **The convolution bound**: under the hypotheses of the one-step inequality,
`d(x(k), y(k)) ≤ ρ^k d(x(0), y(0)) + ℓ ∑_{j<k} ρ^{k-1-j} d(ux(j), uy(j))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 5.21 (i). -/
@[blueprint "ctds:cor:discrete-ISS:i"
  (title := "Input-state stability: convolution bound, discrete time")
  (latexEnv := "corollary")
  (statement := /-- Under the assumptions (D1), (D2) of
    \cref{ctds:thm:discrete-ISS}, any two trajectories $x$, $y$ under inputs
    $u_x, u_y : \mathbb{N} \to \mathcal{U}$ satisfy, for all $k \in \mathbb{N}$,
    \[ d\bigl(x(k), y(k)\bigr) \le \rho^k\, d\bigl(x(0), y(0)\bigr)
      + \ell \sum_{j=0}^{k-1} \rho^{k-1-j}\, d\bigl(u_x(j), u_y(j)\bigr). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~5.21 (i). -/)
  (proof := /-- Iterate the one-step inequality of \cref{ctds:thm:discrete-ISS}, by induction on
    $k$: the discrete Gr\"onwall inequality at the constant rate $\rho$. -/)]
theorem IsTrajectory.dist_le_pow_sum_input
    (hρ : ∀ k, ∀ v ∈ 𝒰, LipschitzWith ρ (fun z => s.F k z v))
    (hℓ : ∀ k z, LipschitzOnWith ℓ (fun v => s.F k z v) 𝒰)
    (hux : ∀ k, ux k ∈ 𝒰)
    (huy : ∀ k, uy k ∈ 𝒰)
    (hx : s.IsTrajectory ux x)
    (hy : s.IsTrajectory uy y)
    (k : ℕ) :
    dist (x k) (y k) ≤ ρ ^ k * dist (x 0) (y 0) +
      ℓ * ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * dist (ux j) (uy j) := by
  -- the discrete Grönwall trajectory bound at the constant rate `ρ`, fed by the one-step inequality
  refine (discrete_gronwall_pow_sum (p := fun k => dist (x k) (y k))
    (q := fun k => ℓ * dist (ux k) (uy k)) ρ.coe_nonneg
    fun n _ => hx.dist_succ_le_of_input hρ hℓ hux huy hy n).trans_eq ?_
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Incremental input-to-state stability**: for `ρ < 1`, if `d(ux(j), uy(j)) ≤ β` for every
`j < k`, then `d(x(k), y(k)) ≤ ρ^k d(x(0), y(0)) + (1 - ρ^k) / (1 - ρ) ℓ β`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 5.21 (ii). -/
@[blueprint "ctds:cor:discrete-ISS:ii"
  (title := "Input-state stability: incremental ISS bound, discrete time")
  (latexEnv := "corollary")
  (statement := /-- Under the assumptions (D1), (D2) of \cref{ctds:thm:discrete-ISS} with
    $\rho < 1$, let $x$, $y$ be trajectories under inputs $u_x, u_y : \mathbb{N} \to \mathcal{U}$,
    and let $d(u_x(j), u_y(j)) \le \beta$ for all $j < k$.  Then
    \[ d\bigl(x(k), y(k)\bigr) \le \rho^k\, d\bigl(x(0), y(0)\bigr)
      + \frac{1 - \rho^k}{1 - \rho}\, \ell\, \beta. \]
    With $\beta = \max_{0 \le j < k} d(u_x(j), u_y(j))$ this is the bound
    $\rho^k d(x(0), y(0)) + \frac{1 - \rho^k}{1 - \rho} \ell
    \max_{0 \le j < k} d(u_x(j), u_y(j))$ for $k \ge 1$: the system is incrementally ISS in this
    sense, and bounded disturbances generate bounded responses.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~5.21 (ii). -/)
  (proof := /-- Bound each input term of \cref{ctds:cor:discrete-ISS:i} by $\beta$ and sum the
    geometric series, $\sum_{j=0}^{k-1} \rho^{k-1-j} = (1 - \rho^k)/(1 - \rho)$. -/)]
theorem IsTrajectory.dist_le_pow_sup_input {β : ℝ} {k : ℕ}
    (hρ : ∀ k, ∀ v ∈ 𝒰, LipschitzWith ρ (fun z => s.F k z v))
    (hℓ : ∀ k z, LipschitzOnWith ℓ (fun v => s.F k z v) 𝒰)
    (hρ_lt : ρ < 1)
    (hux : ∀ k, ux k ∈ 𝒰)
    (huy : ∀ k, uy k ∈ 𝒰)
    (hx : s.IsTrajectory ux x)
    (hy : s.IsTrajectory uy y)
    (hβ : ∀ j < k, dist (ux j) (uy j) ≤ β) :
    dist (x k) (y k) ≤ ρ ^ k * dist (x 0) (y 0) + (1 - ρ ^ k) / (1 - ρ) * ℓ * β := by
  refine (hx.dist_le_pow_sum_input hρ hℓ hux huy hy k).trans (add_le_add le_rfl ?_)
  calc (ℓ : ℝ) * ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * dist (ux j) (uy j)
      ≤ ℓ * ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * β := by
        gcongr with j hj
        exact hβ j (Finset.mem_range.1 hj)
    _ = (1 - ρ ^ k) / (1 - ρ) * ℓ * β := by
        rw [← Finset.sum_mul, Finset.sum_range_reflect (fun j => (ρ : ℝ) ^ j) k,
          geom_sum_eq (by exact_mod_cast hρ_lt.ne) k, ← neg_div_neg_eq, neg_sub, neg_sub]
        ring

/-- **Geometrically decaying disturbances**: if `d(ux(k), uy(k)) ≤ H σ^k` with `σ ≠ ρ`, then
`d(x(k), y(k)) ≤ ρ^k d(x(0), y(0)) + ℓ H (σ^k - ρ^k) / (σ - ρ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 5.21 (iii). -/
@[blueprint "ctds:cor:discrete-ISS:iii"
  (title := "Input-state stability: geometrically decaying disturbances, discrete time")
  (latexEnv := "corollary")
  (statement := /-- Under the assumptions (D1), (D2) of \cref{ctds:thm:discrete-ISS}, let $x$,
    $y$ be trajectories under inputs $u_x, u_y : \mathbb{N} \to \mathcal{U}$ with
    $d(u_x(k), u_y(k)) \le H \sigma^k$ for all $k$, where $\sigma \ne \rho$.  Then, for all
    $k \in \mathbb{N}$,
    \[ d\bigl(x(k), y(k)\bigr) \le \rho^k\, d\bigl(x(0), y(0)\bigr)
      + \ell H\, \frac{\sigma^k - \rho^k}{\sigma - \rho}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~5.21 (iii). -/)
  (proof := /-- Bound each input term of \cref{ctds:cor:discrete-ISS:i} by $H \sigma^j$ and use
    $\sum_{j=0}^{k-1} \rho^{k-1-j} \sigma^j = (\sigma^k - \rho^k)/(\sigma - \rho)$. -/)]
theorem IsTrajectory.dist_le_pow_geometric_input {H σ : ℝ}
    (hρ : ∀ k, ∀ v ∈ 𝒰, LipschitzWith ρ (fun z => s.F k z v))
    (hℓ : ∀ k z, LipschitzOnWith ℓ (fun v => s.F k z v) 𝒰)
    (hux : ∀ k, ux k ∈ 𝒰)
    (huy : ∀ k, uy k ∈ 𝒰)
    (hx : s.IsTrajectory ux x)
    (hy : s.IsTrajectory uy y)
    (hσ : σ ≠ ρ)
    (hu : ∀ k, dist (ux k) (uy k) ≤ H * σ ^ k)
    (k : ℕ) :
    dist (x k) (y k) ≤ ρ ^ k * dist (x 0) (y 0) + ℓ * H * ((σ ^ k - ρ ^ k) / (σ - ρ)) := by
  have hσρ : σ - ρ ≠ 0 := sub_ne_zero.2 hσ
  refine (hx.dist_le_pow_sum_input hρ hℓ hux huy hy k).trans (add_le_add le_rfl ?_)
  calc (ℓ : ℝ) * ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * dist (ux j) (uy j)
      ≤ ℓ * ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * (H * σ ^ j) := by
        gcongr with j
        exact hu j
    _ = ℓ * H * ((σ ^ k - ρ ^ k) / (σ - ρ)) := by
        rw [← geom_sum₂_mul σ (ρ : ℝ) k, mul_div_cancel_right₀ _ hσρ, Finset.mul_sum,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

/-- **Geometrically decaying disturbances, resonant case**: if `d(ux(k), uy(k)) ≤ H ρ^k`, then
`d(x(k), y(k)) ≤ ρ^k d(x(0), y(0)) + ℓ H k ρ^{k-1}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 5.21 (iii). -/
@[blueprint "ctds:cor:discrete-ISS:iii:resonant"
  (title := "Input-state stability: geometric disturbances, resonant case, discrete time")
  (latexEnv := "corollary")
  (statement := /-- Under the assumptions (D1), (D2) of \cref{ctds:thm:discrete-ISS}, let $x$,
    $y$ be trajectories under inputs $u_x, u_y : \mathbb{N} \to \mathcal{U}$ with
    $d(u_x(k), u_y(k)) \le H \rho^k$ for all $k$.  Then, for all $k \in \mathbb{N}$,
    \[ d\bigl(x(k), y(k)\bigr) \le \rho^k\, d\bigl(x(0), y(0)\bigr) + \ell H\, k\, \rho^{k-1}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~5.21 (iii). -/)
  (proof := /-- Bound each input term of \cref{ctds:cor:discrete-ISS:i} by $H \rho^j$; each of
    the $k$ terms of $\sum_{j=0}^{k-1} \rho^{k-1-j} \rho^j$ equals $\rho^{k-1}$. -/)]
theorem IsTrajectory.dist_le_pow_geometric_input_resonant {H : ℝ}
    (hρ : ∀ k, ∀ v ∈ 𝒰, LipschitzWith ρ (fun z => s.F k z v))
    (hℓ : ∀ k z, LipschitzOnWith ℓ (fun v => s.F k z v) 𝒰)
    (hux : ∀ k, ux k ∈ 𝒰)
    (huy : ∀ k, uy k ∈ 𝒰)
    (hx : s.IsTrajectory ux x)
    (hy : s.IsTrajectory uy y)
    (hu : ∀ k, dist (ux k) (uy k) ≤ H * ρ ^ k)
    (k : ℕ) :
    dist (x k) (y k) ≤ ρ ^ k * dist (x 0) (y 0) + ℓ * H * k * ρ ^ (k - 1) := by
  refine (hx.dist_le_pow_sum_input hρ hℓ hux huy hy k).trans (add_le_add le_rfl ?_)
  calc (ℓ : ℝ) * ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * dist (ux j) (uy j)
      ≤ ℓ * ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * (H * ρ ^ j) := by
        gcongr with j
        exact hu j
    _ = ℓ * ∑ j ∈ Finset.range k, H * ρ ^ (k - 1) := by
        refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
        rw [mul_left_comm, ← pow_add,
          Nat.sub_add_cancel (by have := Finset.mem_range.1 hj; omega)]
    _ = ℓ * H * k * ρ ^ (k - 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- **Contracting systems are exponentially incrementally ISS**: under the hypotheses of the
one-step inequality with `ρ < 1`, the system is exponentially incrementally input-to-state stable
on `𝒰` with overshoot `1`, rate `ρ` and gain `ℓ / (1 - ρ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 5.21 (ii). -/
@[blueprint "ctds:cor:discrete-ISS:ii:incremental"
  (title := "Input-state stability: incremental ISS, discrete time")
  (latexEnv := "corollary")
  (statement := /-- Under the assumptions (D1), (D2) of \cref{ctds:thm:discrete-ISS} with
    $\rho < 1$, the system is exponentially incrementally input-to-state stable on $\mathcal{U}$
    with overshoot $1$, rate $\rho$ and gain $\ell / (1 - \rho)$
    (\cref{def:discreteSystem-exponentiallyIncrementallyInputToStateStableWith}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~5.21 (ii). -/)
  (proof := /-- For $j \ge k_0$ the one-step inequality of \cref{ctds:thm:discrete-ISS} holds by
    the same argument, which uses its hypotheses only at time $j$.  Iterating it from $k_0$ as in
    \cref{ctds:cor:discrete-ISS:ii} gives the factor $(1 - \rho^{k - k_0}) / (1 - \rho)$, at most
    $1 / (1 - \rho)$. -/)]
theorem exponentiallyIncrementallyInputToStateStableWith_of_lipschitzWith
    (hρ : ∀ k, ∀ v ∈ 𝒰, LipschitzWith ρ (fun z => s.F k z v))
    (hℓ : ∀ k z, LipschitzOnWith ℓ (fun v => s.F k z v) 𝒰)
    (hρ_lt : ρ < 1) :
    s.ExponentiallyIncrementallyInputToStateStableWith 𝒰 1 ρ (ℓ / (1 - ρ)) := by
  intro k₀ ux uy x y hux huy hx hy k hk M hM hu
  have hρ₁ : (0 : ℝ) < 1 - ρ := sub_pos.2 (by exact_mod_cast hρ_lt)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  -- the one-step inequality at every step `j = k₀ + n`, `n < m`, with input term at most `ℓ M`
  have step : ∀ n < m, dist (x (k₀ + n + 1)) (y (k₀ + n + 1)) ≤
      ρ * dist (x (k₀ + n)) (y (k₀ + n)) + ℓ * M := by
    intro n hn
    set j := k₀ + n
    have hj₀ : j ∈ Ici k₀ := Nat.le_add_right k₀ n
    rw [hx j hj₀, hy j hj₀, vectorField_apply, vectorField_apply]
    calc dist (s.F j (x j) (ux j)) (s.F j (y j) (uy j))
        ≤ dist (s.F j (x j) (ux j)) (s.F j (y j) (ux j)) +
            dist (s.F j (y j) (ux j)) (s.F j (y j) (uy j)) := dist_triangle _ _ _
      _ ≤ ρ * dist (x j) (y j) + ℓ * dist (ux j) (uy j) :=
          add_le_add ((hρ j (ux j) (hux j hj₀)).dist_le_mul _ _)
            ((hℓ j (y j)).dist_le_mul _ (hux j hj₀) _ (huy j hj₀))
      _ ≤ ρ * dist (x j) (y j) + ℓ * M := by gcongr; exact hu j ⟨hj₀, by omega⟩
  -- iterate from `k₀` (the discrete Grönwall trajectory bound) ...
  have h := discrete_gronwall_pow_sum (p := fun n => dist (x (k₀ + n)) (y (k₀ + n)))
    (q := fun _ => ℓ * M) ρ.coe_nonneg step
  -- ... and bound the geometric series by `1 / (1 - ρ)`
  have hgeom : ∑ s ∈ Finset.range m, (ρ : ℝ) ^ (m - 1 - s) ≤ 1 / (1 - ρ) := by
    rw [Finset.sum_range_reflect (fun s => (ρ : ℝ) ^ s) m, Finset.range_eq_Ico]
    have hρ' : (ρ : ℝ) < 1 := by exact_mod_cast hρ_lt
    exact (geom_sum_Ico_le_of_lt_one (m := 0) (n := m) ρ.coe_nonneg hρ').trans_eq (by simp)
  simp only [add_zero, Nat.add_sub_cancel_left, one_mul, ← Finset.sum_mul] at h ⊢
  refine h.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_right hgeom ?_).trans_eq ?_))
  · positivity
  · ring

end Metric

section NormedInput

variable {E U Y : Type*} [MetricSpace E] [NormedAddCommGroup U] {s : DiscreteSystem E U Y}
  {𝒰 : Set U} {ρ ℓ : ℝ≥0} {y : ℕ → E} {uy : ℕ → U} {xstar : E} {umax : ℝ}

/-- **Forward invariance of the ball of radius `ℓ u_max / (1 - ρ)`**: if `0 ∈ 𝒰`, the zero-input
maps share the fixed point `x⋆`, and `‖uy(k)‖ ≤ u_max` for all `k`, a trajectory under `uy` that
enters the closed ball about `x⋆` of radius `ℓ u_max / (1 - ρ)` stays in it.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 5.3.3. -/
@[blueprint "ctds:cor:discrete-ISS:ball:invariant"
  (title := "Bounded inputs: a forward invariant ball, discrete time")
  (latexEnv := "corollary")
  (statement := /-- Under the assumptions (D1), (D2) of \cref{ctds:thm:discrete-ISS} with
    $\rho < 1$, suppose $0 \in \mathcal{U}$ and $F(k, x^\star, 0) = x^\star$ for every
    $k \in \mathbb{N}$.  Let $y$ be a trajectory under an input $u_y : \mathbb{N} \to \mathcal{U}$
    with $\|u_y(k)\| \le u_{\max}$ for all $k$.  If $y(k_0)$ lies in the closed ball about
    $x^\star$ of radius $\ell u_{\max}/(1 - \rho)$, then so does $y(k)$ for every $k \ge k_0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~5.3.3. -/)
  (proof := /-- The constant sequence $x^\star$ is a trajectory under the zero input.  By the
    one-step inequality of \cref{ctds:thm:discrete-ISS} with $x = x^\star$, $u_x = 0$, if
    $d(y(k), x^\star) \le r = \ell u_{\max}/(1 - \rho)$ then
    $d(y(k+1), x^\star) \le \rho r + \ell u_{\max} = r$; induct on $k \ge k_0$. -/)]
theorem IsTrajectory.mem_closedBall_of_norm_input_le
    (hρ : ∀ k, ∀ v ∈ 𝒰, LipschitzWith ρ (fun z => s.F k z v))
    (hℓ : ∀ k z, LipschitzOnWith ℓ (fun v => s.F k z v) 𝒰)
    (hρ_lt : ρ < 1)
    (h𝒰 : (0 : U) ∈ 𝒰)
    (hxstar : ∀ k, s.F k xstar 0 = xstar)
    (huy : ∀ k, uy k ∈ 𝒰)
    (humax : ∀ k, ‖uy k‖ ≤ umax)
    (hy : s.IsTrajectory uy y)
    {k₀ k : ℕ}
    (hk : k₀ ≤ k)
    (hy₀ : y k₀ ∈ closedBall xstar (ℓ * umax / (1 - ρ))) :
    y k ∈ closedBall xstar (ℓ * umax / (1 - ρ)) := by
  have h1ρ : (1 - ρ : ℝ) ≠ 0 := (sub_pos.2 (by exact_mod_cast hρ_lt)).ne'
  induction k, hk using Nat.le_induction with
  | base => exact hy₀
  | succ k _ ih =>
    rw [mem_closedBall] at ih ⊢
    -- the one-step inequality against the constant trajectory `x⋆` under the zero input
    calc dist (y (k + 1)) xstar
        ≤ ρ * dist (y k) xstar + ℓ * dist (uy k) 0 :=
          hy.dist_succ_le_of_input (y := fun _ => xstar) (uy := fun _ => 0) hρ hℓ huy
            (fun _ => h𝒰) (fun k => (hxstar k).symm) k
      _ ≤ ρ * (ℓ * umax / (1 - ρ)) + ℓ * umax := by
          rw [dist_zero_right]
          exact add_le_add (mul_le_mul_of_nonneg_left ih ρ.2)
            (mul_le_mul_of_nonneg_left (humax k) ℓ.2)
      _ = ℓ * umax / (1 - ρ) := by
          field_simp
          ring

/-- **Global attractivity of the ball of radius `ℓ u_max / (1 - ρ)`**: under the hypotheses of
`IsTrajectory.mem_closedBall_of_norm_input_le`, every trajectory under `uy` approaches the closed
ball about `x⋆` of radius `ℓ u_max / (1 - ρ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 5.3.3. -/
@[blueprint "ctds:cor:discrete-ISS:ball:attractive"
  (title := "Bounded inputs: a globally attractive ball, discrete time")
  (latexEnv := "corollary")
  (statement := /-- Under the assumptions of \cref{ctds:cor:discrete-ISS:ball:invariant}, every
    trajectory $y$ under $u_y$ approaches the closed ball $B$ about $x^\star$ of radius
    $\ell u_{\max}/(1 - \rho)$:
    \[ \lim_{k \to +\infty} \operatorname{dist}\bigl(y(k), B\bigr) = 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~5.3.3. -/)
  (proof := /-- Let $w$ be the trajectory from $w(0) = x^\star$ under the same input $u_y$.  It
    stays in $B$ (\cref{ctds:cor:discrete-ISS:ball:invariant}), and, with equal inputs, the
    incremental bound \cref{ctds:cor:discrete-ISS:i} gives
    $d(y(k), w(k)) \le \rho^k d(y(0), x^\star)$.  So the distance from $y(k)$ to $B$ is at most
    $\rho^k d(y(0), x^\star) \to 0$. -/)]
theorem IsTrajectory.tendsto_infDist_closedBall_of_norm_input_le
    (hρ : ∀ k, ∀ v ∈ 𝒰, LipschitzWith ρ (fun z => s.F k z v))
    (hℓ : ∀ k z, LipschitzOnWith ℓ (fun v => s.F k z v) 𝒰)
    (hρ_lt : ρ < 1)
    (h𝒰 : (0 : U) ∈ 𝒰)
    (hxstar : ∀ k, s.F k xstar 0 = xstar)
    (huy : ∀ k, uy k ∈ 𝒰)
    (humax : ∀ k, ‖uy k‖ ≤ umax)
    (hy : s.IsTrajectory uy y) :
    Tendsto (fun k => infDist (y k) (closedBall xstar (ℓ * umax / (1 - ρ)))) atTop (𝓝 0) := by
  -- `w` is the trajectory from `x⋆` under the same input
  obtain ⟨w, hw, hw₀⟩ := s.exists_isTrajectoryOn uy 0 xstar
  replace hw : s.IsTrajectory uy w := fun k => hw k (Set.mem_Ici.2 k.zero_le)
  have hr : 0 ≤ ℓ * umax / (1 - ρ) := div_nonneg
    (mul_nonneg ℓ.2 ((norm_nonneg _).trans (humax 0))) (sub_nonneg.2 (by exact_mod_cast hρ_lt.le))
  refine squeeze_zero (fun k => infDist_nonneg) (fun k => ?_) (by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ρ.2 (by exact_mod_cast hρ_lt)).mul_const
      (dist (y 0) xstar))
  calc infDist (y k) (closedBall xstar (ℓ * umax / (1 - ρ)))
      ≤ dist (y k) (w k) := infDist_le_dist_of_mem
        (hw.mem_closedBall_of_norm_input_le hρ hℓ hρ_lt h𝒰 hxstar huy humax k.zero_le
          (by rw [hw₀]; exact mem_closedBall_self hr))
    _ ≤ ρ ^ k * dist (y 0) (w 0) +
        ℓ * ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * dist (uy j) (uy j) :=
        hy.dist_le_pow_sum_input hρ hℓ huy huy hw k
    _ = ρ ^ k * dist (y 0) xstar := by simp [hw₀]

end NormedInput

section Normed

variable {E U Y : Type*} [NormedAddCommGroup E] [NormedAddCommGroup U] {s : DiscreteSystem E U Y}
  {𝒰 : Set U} {ρ ℓ : ℝ≥0} {x y : ℕ → E} {ux uy : ℕ → U}

/-- **Incremental `ℓ^q` gain**: for `ρ < 1` and `q ∈ [1, ∞]`, two trajectories with
`x(0) = y(0)` satisfy `‖x - y‖_q ≤ ℓ / (1 - ρ) ‖ux - uy‖_q`, the sequence norms being the
`L^q` norms for the counting measure on `ℕ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 5.22 (iv). -/
@[blueprint "ctds:cor:discrete-ISS-II"
  (title := "Input-state stability: incremental gain, discrete time")
  (latexEnv := "corollary")
  (statement := /-- For a sequence $z$ in a normed space and $q \in [1, +\infty]$, let
    $\|z(\cdot)\|_{\cdot,q} = \bigl(\sum_{k=0}^{+\infty} \|z(k)\|^q\bigr)^{1/q}$ for $q < \infty$
    and $\|z(\cdot)\|_{\cdot,\infty} = \sup_{k \ge 0} \|z(k)\|$, with value $+\infty$ allowed: the
    $L^q$ norm for the counting measure on $\mathbb{N}$.  Under the assumptions (D1), (D2) of
    \cref{ctds:thm:discrete-ISS} with $\rho < 1$, two trajectories $x$, $y$ under inputs
    $u_x, u_y : \mathbb{N} \to \mathcal{U}$ with $x(0) = y(0)$ satisfy
    \[ \|x(\cdot) - y(\cdot)\|_{\cdot,q}
      \le \frac{\ell}{1 - \rho}\, \|u_x(\cdot) - u_y(\cdot)\|_{\cdot,q}: \]
    the incremental $\ell^q$ gain is at most $\ell/(1 - \rho)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~5.22 (iv). -/)
  (proof := /-- With $x(0) = y(0)$, the convolution bound \cref{ctds:cor:discrete-ISS:i} reads
    $\|x(k) - y(k)\| \le \sum_{j=0}^{k} h(k - j) \|u_x(j) - u_y(j)\|$ with the kernel $h(0) = 0$,
    $h(m) = \ell \rho^{m-1}$ for $m \ge 1$, whose $\ell^1$ norm is $\ell/(1 - \rho)$.  Young's
    inequality for an integrable kernel (\cref{lem:eLpNorm-convolution-nat-le}) and monotonicity
    of the $L^q$ norm give the claim. -/)]
theorem IsTrajectory.eLpNorm_sub_le_input {q : ℝ≥0∞}
    (hρ : ∀ k, ∀ v ∈ 𝒰, LipschitzWith ρ (fun z => s.F k z v))
    (hℓ : ∀ k z, LipschitzOnWith ℓ (fun v => s.F k z v) 𝒰)
    (hρ_lt : ρ < 1)
    (hux : ∀ k, ux k ∈ 𝒰)
    (huy : ∀ k, uy k ∈ 𝒰)
    (hx : s.IsTrajectory ux x)
    (hy : s.IsTrajectory uy y)
    (h₀ : x 0 = y 0)
    (hq : 1 ≤ q) :
    eLpNorm (fun k => x k - y k) q Measure.count ≤
      (ℓ / (1 - ρ) : ℝ≥0) * eLpNorm (fun k => ux k - uy k) q Measure.count := by
  -- the shifted kernel `h(0) = 0`, `h(m) = ℓ ρ^(m-1)`, which makes the bound a convolution
  let h : ℕ → ℝ := fun m => if m = 0 then 0 else ℓ * ρ ^ (m - 1)
  have hconv : ∀ k, ‖x k - y k‖ ≤ ∑ j ∈ Finset.range (k + 1), h (k - j) * ‖ux j - uy j‖ := by
    intro k
    have hk := hx.dist_le_pow_sum_input hρ hℓ hux huy hy k
    simp only [dist_eq_norm, h₀, sub_self, norm_zero, mul_zero, zero_add, Finset.mul_sum] at hk
    rw [Finset.sum_range_succ, Nat.sub_self]
    simp only [h, ↓reduceIte, zero_mul, add_zero]
    refine hk.trans_eq (Finset.sum_congr rfl fun j hj => ?_)
    have hj := Finset.mem_range.1 hj
    simp only [show k - j ≠ 0 by omega, ↓reduceIte, show k - j - 1 = k - 1 - j by omega]
    ring
  have hh : eLpNorm h 1 Measure.count = (ℓ / (1 - ρ) : ℝ≥0) := by
    have hterm : ∀ n : ℕ, ‖(ℓ : ℝ) * ρ ^ n‖ₑ = (ℓ : ℝ≥0∞) * (ρ : ℝ≥0∞) ^ n := fun n => by
      rw [Real.eNorm_of_nonneg (by positivity), ← NNReal.coe_pow, ← NNReal.coe_mul,
        ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul, ENNReal.coe_pow]
    rw [eLpNorm_one_eq_lintegral_eNorm .of_discrete, lintegral_count,
      tsum_eq_zero_add' CompleteLattice.summable]
    simp only [h, ↓reduceIte, eNorm_zero, zero_add, Nat.add_one_ne_zero, Nat.add_sub_cancel,
      hterm]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.coe_div (tsub_pos_of_lt hρ_lt).ne',
      ENNReal.coe_sub, ENNReal.coe_one, div_eq_mul_inv]
  calc eLpNorm (fun k => x k - y k) q Measure.count
      ≤ eLpNorm (fun k => ∑ j ∈ Finset.range (k + 1), h (k - j) * ‖ux j - uy j‖) q
          Measure.count := eLpNorm_mono_real .of_discrete hconv
    _ ≤ eLpNorm h 1 Measure.count * eLpNorm (fun j => ‖ux j - uy j‖) q Measure.count :=
        eLpNorm_convolution_nat_le hq
    _ = (ℓ / (1 - ρ) : ℝ≥0) * eLpNorm (fun k => ux k - uy k) q Measure.count := by
        rw [hh, eLpNorm_norm _ .of_discrete]

end Normed

end DiscreteSystem
