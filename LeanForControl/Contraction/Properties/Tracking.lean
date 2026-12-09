/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import LeanForControl.Systems.Discrete
public import LeanForControl.Contraction.Systems.Defs
public import LeanForControl.Analysis.DiniDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Defs
public import Architect
import LeanForControl.ODEs.GronwallBellman
import LeanForControl.ODEs.ComparisonLemma
import LeanForControl.Analysis.FixedPoint
import LeanForControl.Analysis.Lipschitz
import LeanForControl.Contraction.Norms.LipschitzAlmostEverywhere
import LeanForControl.Contraction.Norms.LogNorm
import LeanForControl.Contraction.Properties.Equilibrium
import LeanForControl.Contraction.Systems.ContractionBound

/-!
# Tracking of a moving equilibrium by a contracting system

When the parameter of a strongly contracting system varies, its equilibrium (its fixed point, in
discrete time) moves; the solutions track the moving equilibrium, with an error bounded by the
rate of change of the parameter.

## Continuous time

For the parameter-dependent system `ẋ = F(x, u(t))`, with `osL(F(·, v)) ≤ -c` for every `v ∈ 𝒰`,
an equilibrium map `x⋆ : 𝒰 → E` (`F(x⋆(v), v) = 0`), and a continuously differentiable parameter
curve `u` with values in `𝒰` and derivative `u'`:

* `lipschitzOnWith_equilibrium_of_oneSidedLipschitz_le` — if `F(x, ·)` is `ℓ`-Lipschitz on `𝒰`
  and `c > 0`, the equilibrium map is `ℓ / c`-Lipschitz on `𝒰`;
* `ContinuousSystem.IsTrajectoryOn.diniDerivRight_norm_sub_equilibrium_le`,
  `ContinuousSystem.IsTrajectoryOn.norm_sub_equilibrium_le_exp_integral`,
  `ContinuousSystem.IsTrajectoryOn.limsup_norm_sub_equilibrium_le` — if the equilibrium map is
  `L⋆`-Lipschitz on `𝒰`, the tracking error `‖x(t) - x⋆(u(t))‖` obeys the differential
  inequality `D⁺e ≤ -c e + L⋆ ‖u'‖`, its convolution bound, and the asymptotic bound
  `limsup e ≤ L⋆ / c limsup ‖u'‖`;
* `ContinuousSystem.IsTrajectoryOn.norm_residual_le_exp_integral`,
  `ContinuousSystem.IsTrajectoryOn.limsup_norm_residual_le` — if `F` is continuously
  differentiable near `E × 𝒰` and `F(x, ·)` is `ℓ`-Lipschitz on `𝒰`, the residual
  `‖F(x(t), u(t))‖` obeys the convolution bound with `ℓ` and the asymptotic bound
  `limsup ≤ ℓ / c limsup ‖u'‖`.

With the feedforward term, `ẋ = F(x, u(t)) - (∂ₓF(x, u(t)))⁻¹ ∂ᵤF(x, u(t)) u'(t)`, on a
finite-dimensional `E`:

* `ContinuousSystem.continuousOn_vectorField_of_feedforward` — the vector field is continuous, so
  solutions exist from every initial state;
* `ContinuousSystem.IsTrajectoryOn.norm_residual_le_exp_of_feedforward` — the residual decays
  exponentially, `‖F(x(t), u(t))‖ ≤ e^{-ct} ‖F(x(0), u(0))‖`;
* `ContinuousSystem.IsTrajectoryOn.norm_sub_equilibrium_le_exp_of_feedforward`,
  `ContinuousSystem.IsTrajectoryOn.norm_sub_equilibrium_le_exp_norm_sub_of_feedforward` — so does
  the tracking error, `‖x(t) - x⋆(u(t))‖ ≤ e^{-ct} ‖F(x(0), u(0))‖ / c`, and
  `≤ ℓₓ / c e^{-ct} ‖x(0) - x⋆(u(0))‖` if every `F(·, v)` is `ℓₓ`-Lipschitz;
* `ContinuousSystem.IsTrajectoryOn.eq_equilibrium_of_feedforward` — a solution starting at the
  equilibrium tracks it exactly;
* `ContinuousSystem.isForwardCompleteOn_of_feedforward` — every solution exists for all `t ≥ 0`.

## Discrete time

For the time-invariant iteration `x(k+1) = T(x(k), u(k))`, with every `T(·, v)`, `v ∈ 𝒰`, a
`ρ`-contraction with fixed point `x⋆(v)`, and a parameter sequence `u` with values in `𝒰`
(`Δu(k) = u(k+1) - u(k)`):

* `DiscreteSystem.IsTrajectory.dist_fixedPoint_succ_le`,
  `DiscreteSystem.IsTrajectory.dist_fixedPoint_le_pow_sum`,
  `DiscreteSystem.IsTrajectory.limsup_dist_fixedPoint_le` — if the fixed-point map is
  `L⋆`-Lipschitz on `𝒰`, the tracking error `d(x(k), x⋆(u(k)))` obeys the recursion
  `e(k+1) ≤ ρ e(k) + L⋆ ‖Δu(k)‖`, its convolution bound, and the asymptotic bound
  `limsup e ≤ L⋆ / (1 - ρ) limsup ‖Δu‖`;
* `DiscreteSystem.IsTrajectory.dist_residual_le_pow_sum`,
  `DiscreteSystem.IsTrajectory.limsup_dist_residual_le` — if `T(x, ·)` is `ℓ`-Lipschitz on `𝒰`,
  the residual `d(T(x(k), u(k)), x(k))` obeys the convolution bound with `ℓ` and the asymptotic
  bound `limsup ≤ ℓ / (1 - ρ) limsup ‖Δu‖`.

The fixed-point map is then `ℓ / (1 - ρ)`-Lipschitz on `𝒰` by the Parametrized Contraction
Theorem (`parametrized_contraction_lipschitzWith`), so `L⋆ = ℓ / (1 - ρ)` is always available.
-/

@[expose] public section

open Set Filter Topology

open scoped NNReal LogNorm

/-! ## Continuous time -/

section EquilibriumMap

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U]
  {F : E → U → E} {𝒰 : Set U} {xstar : U → E} {c ℓ : ℝ≥0}

/-- **The equilibrium map is Lipschitz**: if every map `F(·, v)`, `v ∈ 𝒰`, is one-sided
Lipschitz with `-c`, `c > 0`, every map `F(x, ·)` is `ℓ`-Lipschitz on `𝒰`, and `F(x⋆(v), v) = 0`
for `v ∈ 𝒰`, then the equilibrium map `x⋆` is `ℓ / c`-Lipschitz on `𝒰`:
`‖x⋆(v) - x⋆(w)‖ ≤ ℓ / c ‖v - w‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.13 (i). -/
@[blueprint "ctds:thm:equilibrium-tracking:i"
  (title := "Equilibrium tracking: the equilibrium map is Lipschitz")
  (statement := /-- Let $\mathcal{U} \subseteq U$, $c > 0$, and let $F : E \times U \to E$
    satisfy
    \begin{enumerate}
    \item[(B1)] $\operatorname{osL}\bigl(F(\cdot, v)\bigr) \le -c$
      (\cref{def:oneSidedLipschitz}) for all $v \in \mathcal{U}$;
    \item[(B2)] $\|F(x, v) - F(x, w)\| \le \ell\, \|v - w\|$ for all states $x$ and
      $v, w \in \mathcal{U}$.
    \end{enumerate}
    Let $x^\star : \mathcal{U} \to E$ be the equilibrium map, $F(x^\star(v), v) = 0$ for
    $v \in \mathcal{U}$.  Then $x^\star$ is Lipschitz on $\mathcal{U}$ with constant $\ell/c$:
    \[ \|x^\star(v) - x^\star(w)\| \le \frac{\ell}{c} \|v - w\|,
      \qquad v, w \in \mathcal{U}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.13 (i). -/)
  (proof := /-- Fix $v, w \in \mathcal{U}$ and let $e = x^\star(v) - x^\star(w)$.  By (B1) and
    the one-sided Lipschitz bound for the pairing of the norm
    (\cref{thm:oneSidedLipschitz-le-iff}), the equilibrium conditions
    $F(x^\star(v), v) = 0 = F(x^\star(w), w)$, the Cauchy--Schwarz inequality of the pairing
    (\cref{lem:regularPairing-abs-le-norm-mul-norm}) and (B2),
    \begin{align*}
      -c \|e\|^2 &\ge \pair{F(x^\star(v), v) - F(x^\star(w), v)}{e}
        = \pair{F(x^\star(w), w) - F(x^\star(w), v)}{e} \\
      &\ge -\|F(x^\star(w), w) - F(x^\star(w), v)\|\, \|e\| \ge -\ell\, \|v - w\|\, \|e\|.
    \end{align*}
    Hence $c \|e\|^2 \le \ell \|v - w\| \|e\|$; divide by $c \|e\|$ when $e \ne 0$. -/)]
theorem lipschitzOnWith_equilibrium_of_oneSidedLipschitz_le
    (hosL : ∀ v ∈ 𝒰, osL (fun z => F z v) ≤ ((-c : ℝ) : EReal))
    (hc : 0 < c)
    (hℓ : ∀ z, LipschitzOnWith ℓ (F z) 𝒰)
    (hxstar : ∀ v ∈ 𝒰, F (xstar v) v = 0) :
    LipschitzOnWith (ℓ / c) xstar 𝒰 := by
  refine LipschitzOnWith.of_dist_le_mul fun v hv w hw => ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_div]
  set e := xstar v - xstar w
  -- `c ‖e‖² ≤ ℓ ‖v - w‖ ‖e‖`: (B1) at `F(·, v)`, the equilibrium conditions, Cauchy–Schwarz, (B2)
  have hkey : c * ‖e‖ ^ 2 ≤ ℓ * ‖v - w‖ * ‖e‖ := by
    have hpair := (RegularPairing.ofNorm E).pairing_le_of_oneSidedLipschitz_le (hosL v hv)
      (mem_univ (xstar v)) (mem_univ (xstar w))
    rw [hxstar v hv, ← hxstar w hw] at hpair
    have hcs := neg_le_of_abs_le ((RegularPairing.ofNorm E).abs_le_norm_mul_norm
      (F (xstar w) w - F (xstar w) v) e)
    have hℓw : ‖F (xstar w) w - F (xstar w) v‖ ≤ ℓ * ‖v - w‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, dist_comm v]
      exact (hℓ (xstar w)).dist_le_mul w hw v hv
    nlinarith [mul_le_mul_of_nonneg_right hℓw (norm_nonneg e)]
  rcases (norm_nonneg e).eq_or_lt with he | he
  · rw [← he]
    positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast hc)]
  nlinarith

end EquilibriumMap

namespace ContinuousSystem

section ParameterDependent

variable {E U Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {s : ContinuousSystem E U Y} {F : E → U → E}
  {𝒰 : Set U} {xstar : U → E} {c ℓ : ℝ≥0} {u u' : ℝ → U} {x : ℝ → E}

/-- The hypotheses of the Promotion Lemma for the tracking error `‖e‖`, `e = x - x⋆ ∘ u`: it is
locally Lipschitz on `[0, ∞)`, and `‖e‖ D⁺‖e‖ ≤ -c ‖e‖² + L⋆ ‖u'‖ ‖e‖` at almost every `t ≥ 0`. -/
private lemma IsTrajectoryOn.ae_mul_diniDerivRight_norm_sub_equilibrium_le [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ U] {Lstar : ℝ≥0}
    (hF : ∀ t z v, s.F t z v = F z v)
    (hFc : ContinuousOn (Function.uncurry F) (univ ×ˢ 𝒰))
    (hosL : ∀ v ∈ 𝒰, osL (fun z => F z v) ≤ ((-c : ℝ) : EReal))
    (hxstar : ∀ v ∈ 𝒰, F (xstar v) v = 0)
    (hLstar : LipschitzOnWith Lstar xstar 𝒰)
    (hu : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (u' t) (Ici 0) t)
    (hu' : ContinuousOn u' (Ici 0))
    (hu𝒰 : MapsTo u (Ici 0) 𝒰)
    (hx : s.IsTrajectoryOn u x (Ici 0)) :
    LocallyLipschitzOn (Ici 0) (fun r => ‖x r - xstar (u r)‖) ∧
      ∀ᵐ t, t ∈ Ici (0 : ℝ) → ((‖x t - xstar (u t)‖ : ℝ) : EReal) *
        D⁺ (fun r => ‖x r - xstar (u r)‖) t ≤
          ((-c * ‖x t - xstar (u t)‖ ^ 2 + Lstar * ‖u' t‖ * ‖x t - xstar (u t)‖ : ℝ) : EReal) := by
  have hvf : ∀ τ, s.vectorField u τ (x τ) = F (x τ) (u τ) := fun τ => by
    rw [vectorField_apply, hF]
  -- the field along `x` is continuous, so `x` is a classical solution on `[0, ∞)`
  have hFx : ContinuousOn (fun τ => F (x τ) (u τ)) (Ici 0) :=
    hFc.comp ((hx.continuousOn ordConnected_Ici).prodMk fun t ht => (hu t ht).continuousWithinAt)
      fun τ hτ => ⟨mem_univ _, hu𝒰 hτ⟩
  have hxd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (F (x t) (u t)) (Ici 0) t := fun t ht => by
    simpa only [hvf] using
      hx.isIntegralCurveOn ordConnected_Ici (by simpa only [hvf] using hFx) t ht
  -- `x` and `u` have continuous derivatives on `[0, ∞)`, so they are locally Lipschitz there, and
  -- so is `x⋆ ∘ u`, with `‖d/dt x⋆(u(t))‖ ≤ L⋆ ‖u'(t)‖` at almost every `t ≥ 0`
  have hxL := locallyLipschitzOn_of_hasDerivWithinAt (convex_Ici 0) hxd hFx
  have huL := locallyLipschitzOn_of_hasDerivWithinAt (convex_Ici 0) hu hu'
  have hae := LipschitzOnWith.ae_norm_deriv_comp_le hLstar huL hu𝒰
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ici] at hae
  -- hence the tracking error `‖e‖` is locally Lipschitz on `[0, ∞)`
  refine ⟨(hxL.sub (hLstar.locallyLipschitzOn_comp huL hu𝒰)).norm, ?_⟩
  filter_upwards [hae, MeasureTheory.compl_mem_ae_iff.2 (MeasureTheory.measure_singleton (0 : ℝ))]
    with t ht ht0 htI
  obtain ⟨hdiff, hbound⟩ := ht htI
  -- at `t > 0`, `ė = F(x, u(t)) - d/dt x⋆(u(t))`, with `‖d/dt x⋆(u(t))‖ ≤ L⋆ ‖u'(t)‖`
  have hIci : Ici (0 : ℝ) ∈ 𝓝 t := Ici_mem_nhds (lt_of_le_of_ne htI (Ne.symm ht0))
  rw [((hu t htI).hasDerivAt hIci).deriv] at hbound
  have he := ((hxd t htI).hasDerivAt hIci).sub hdiff.hasDerivAt
  -- `‖e‖ D⁺‖e‖ = ⟦ė; e⟧`, then subadditivity, (B1) at `F(·, u(t))` with `F(x⋆(u(t)), u(t)) = 0`,
  -- and Cauchy–Schwarz
  refine (RegularPairing.norm_mul_diniDerivRight_norm_eq (x := fun r => x r - xstar (u r))
    he.hasDerivWithinAt).trans_le (EReal.coe_le_coe_iff.2 ?_)
  set e := x t - xstar (u t)
  have h1 := (RegularPairing.ofNorm E).add_left_le (F (x t) (u t)) (-deriv (xstar ∘ u) t) e
  have h2 := (RegularPairing.ofNorm E).pairing_le_of_oneSidedLipschitz_le (hosL (u t) (hu𝒰 htI))
    (mem_univ (x t)) (mem_univ (xstar (u t)))
  rw [hxstar (u t) (hu𝒰 htI), sub_zero] at h2
  have h3 := (RegularPairing.ofNorm E).le_norm_mul_norm (-deriv (xstar ∘ u) t) e
  rw [norm_neg] at h3
  rw [← sub_eq_add_neg] at h1
  nlinarith [mul_le_mul_of_nonneg_right hbound (norm_nonneg e)]

/-- **The tracking inequality**: for the parameter-dependent system `ẋ = F(x, u(t))` on
finite-dimensional `E`, `U`, with `F` continuous on `E × 𝒰`, every map `F(·, v)`, `v ∈ 𝒰`,
one-sided Lipschitz with `-c`, the equilibrium map `x⋆` `L⋆`-Lipschitz on `𝒰`, and a
continuously differentiable parameter curve `u` with values in `𝒰` and derivative `u'`, every
trajectory on `[0, ∞)` satisfies
`D⁺‖x(t) - x⋆(u(t))‖ ≤ -c ‖x(t) - x⋆(u(t))‖ + L⋆ ‖u'(t)‖` at every `t ≥ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.13 (ii). -/
@[blueprint "ctds:thm:equilibrium-tracking:ii:dini"
  (title := "Equilibrium tracking: the differential tracking inequality")
  (statement := /-- Let $E$ and $U$ be finite-dimensional, $\mathcal{U} \subseteq U$, and
    consider the parameter-dependent system $\dot x = F(x, u(t))$
    (\cref{def:continuousSystem}), with $F$ continuous on $E \times \mathcal{U}$ and
    \begin{enumerate}
    \item[(B1)] $\operatorname{osL}\bigl(F(\cdot, v)\bigr) \le -c$
      (\cref{def:oneSidedLipschitz}) for all $v \in \mathcal{U}$.
    \end{enumerate}
    Let $x^\star : \mathcal{U} \to E$ be an equilibrium map, $F(x^\star(v), v) = 0$ for
    $v \in \mathcal{U}$, Lipschitz on $\mathcal{U}$ with constant $L^\star$, and let the
    parameter curve $u : [0, \infty) \to \mathcal{U}$ be continuously differentiable, with
    derivative $\dot u$.  Each trajectory $x$ on $[0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}) satisfies
    \[ D^{+} \|x(t) - x^\star(u(t))\| \le -c\, \|x(t) - x^\star(u(t))\|
      + L^\star \|\dot u(t)\|, \qquad t \ge 0 \]
    (\cref{ctds:def:Dini-derivatives}).  If moreover (B2) of
    \cref{ctds:thm:equilibrium-tracking:i} holds and $c > 0$, then
    \cref{ctds:thm:equilibrium-tracking:i} gives $L^\star = \ell/c$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.13 (ii). -/)
  (proof := /-- The curve $t \mapsto x^\star(u(t))$ is locally Lipschitz on $[0, \infty)$ and,
    at almost every $t \ge 0$, differentiable with
    $\|\tfrac{d}{dt} x^\star(u(t))\| \le L^\star \|\dot u(t)\|$
    (\cref{ctds:ex:cts-Lip:i}, \cref{ctds:ex:cts-Lip:ii}, applied to $x^\star$ on
    $\mathcal{U}$ along the locally Lipschitz curve $u$).  The vector field is continuous along
    $x$, so $x$ is continuously differentiable
    (\cref{thm:continuousSystem-isTrajectoryOn-iff-isIntegralCurveOn-of-continuous}); $x$ and
    $u$, with continuous derivatives, are locally Lipschitz
    (\cref{lem:locallyLipschitzOn-of-hasDerivWithinAt}), and
    $e(t) = x(t) - x^\star(u(t))$ is locally Lipschitz with
    $\dot e = F(x, u(t)) - \tfrac{d}{dt} x^\star(u(t))$ at almost every $t$.  There, by the curve
    norm derivative formula (\cref{ctds:eq:upper-pairing-curve}) for the pairing of the norm,
    subadditivity of the pairing (\cref{def:regularPairing}), $F(x^\star(u(t)), u(t)) = 0$,
    (B1) with the one-sided Lipschitz bound (\cref{thm:oneSidedLipschitz-le-iff}) and the
    Cauchy--Schwarz inequality of the pairing (\cref{lem:regularPairing-abs-le-norm-mul-norm}),
    \begin{align*}
      \|e\|\, D^{+}\|e\| &= \pair{\dot e}{e}
        \le \pair{F(x, u(t)) - F(x^\star(u(t)), u(t))}{e}
        + \pair{-\tfrac{d}{dt} x^\star(u(t))}{e} \\
      &\le -c \|e\|^2 + L^\star \|\dot u(t)\|\, \|e\|.
    \end{align*}
    The forcing $L^\star \|\dot u\|$ is continuous and nonnegative, and the Promotion Lemma
    (\cref{ctds:lemma:promotion:ii:half-line}) gives the inequality at every $t \ge 0$. -/)]
theorem IsTrajectoryOn.diniDerivRight_norm_sub_equilibrium_le [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ U] {Lstar : ℝ≥0}
    (hF : ∀ t z v, s.F t z v = F z v)
    (hFc : ContinuousOn (Function.uncurry F) (univ ×ˢ 𝒰))
    (hosL : ∀ v ∈ 𝒰, osL (fun z => F z v) ≤ ((-c : ℝ) : EReal))
    (hxstar : ∀ v ∈ 𝒰, F (xstar v) v = 0)
    (hLstar : LipschitzOnWith Lstar xstar 𝒰)
    (hu : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (u' t) (Ici 0) t)
    (hu' : ContinuousOn u' (Ici 0))
    (hu𝒰 : MapsTo u (Ici 0) 𝒰)
    (hx : s.IsTrajectoryOn u x (Ici 0)) :
    ∀ t ∈ Ici (0 : ℝ), D⁺ (fun r => ‖x r - xstar (u r)‖) t ≤
      ((-c * ‖x t - xstar (u t)‖ + Lstar * ‖u' t‖ : ℝ) : EReal) := by
  obtain ⟨hm, hle⟩ :=
    hx.ae_mul_diniDerivRight_norm_sub_equilibrium_le hF hFc hosL hxstar hLstar hu hu' hu𝒰
  -- the Promotion Lemma, with the continuous forcing `L⋆ ‖u'‖`
  exact hm.diniDerivRight_le_of_ae_mul_diniDerivRight_le_Ici (a := fun _ => -c)
    (b := fun t => Lstar * ‖u' t‖) (fun _ _ => norm_nonneg _) continuousOn_const
    (continuousOn_const.mul hu'.norm) (fun _ _ => by positivity) hle

/-- **The tracking error bound**: under the hypotheses of the tracking inequality,
`‖x(t) - x⋆(u(t))‖ ≤ e^{-ct} ‖x(0) - x⋆(u(0))‖ + L⋆ ∫_0^t e^{-c(t-τ)} ‖u'(τ)‖ dτ` for `t ≥ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.13 (ii). -/
@[blueprint "ctds:thm:equilibrium-tracking:ii:integral"
  (title := "Equilibrium tracking: the tracking error bound")
  (statement := /-- Under the assumptions of \cref{ctds:thm:equilibrium-tracking:ii:dini}, each
    trajectory $x$ on $[0, \infty)$ satisfies, for all $t \ge 0$,
    \[ \|x(t) - x^\star(u(t))\| \le e^{-c t} \|x(0) - x^\star(u(0))\|
      + L^\star \int_0^t e^{-c (t - \tau)} \|\dot u(\tau)\|\,\mathrm{d}\tau. \]
    With $L^\star = \ell/c$ this is the bound with the factor $\ell/c$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.13 (ii). -/)
  (proof := /-- As in the proof of \cref{ctds:thm:equilibrium-tracking:ii:dini}, the tracking
    error $\|e\|$, $e(t) = x(t) - x^\star(u(t))$, is locally Lipschitz on $[0, \infty)$ and
    satisfies $\|e\|\, D^{+}\|e\| \le -c \|e\|^2 + L^\star \|\dot u(t)\|\, \|e\|$ at almost
    every $t \ge 0$.  The exponential estimate of the Promotion Lemma
    (\cref{ctds:lemma:promotion:iii:half-line}) with $a = -c$ and $b = L^\star \|\dot u\|$ gives
    the bound. -/)]
theorem IsTrajectoryOn.norm_sub_equilibrium_le_exp_integral [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ U] {Lstar : ℝ≥0}
    (hF : ∀ t z v, s.F t z v = F z v)
    (hFc : ContinuousOn (Function.uncurry F) (univ ×ˢ 𝒰))
    (hosL : ∀ v ∈ 𝒰, osL (fun z => F z v) ≤ ((-c : ℝ) : EReal))
    (hxstar : ∀ v ∈ 𝒰, F (xstar v) v = 0)
    (hLstar : LipschitzOnWith Lstar xstar 𝒰)
    (hu : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (u' t) (Ici 0) t)
    (hu' : ContinuousOn u' (Ici 0))
    (hu𝒰 : MapsTo u (Ici 0) 𝒰)
    (hx : s.IsTrajectoryOn u x (Ici 0)) :
    ∀ t ∈ Ici (0 : ℝ), ‖x t - xstar (u t)‖ ≤ Real.exp (-c * t) * ‖x 0 - xstar (u 0)‖ +
      Lstar * ∫ τ in (0 : ℝ)..t, Real.exp (-c * (t - τ)) * ‖u' τ‖ := by
  intro t ht
  obtain ⟨hm, hle⟩ :=
    hx.ae_mul_diniDerivRight_norm_sub_equilibrium_le hF hFc hosL hxstar hLstar hu hu' hu𝒰
  -- the exponential estimate of the Promotion Lemma, with `a = -c` and `b = L⋆ ‖u'‖`
  refine (hm.le_exp_mul_add_integral_of_ae_mul_diniDerivRight_le_Ici (a := -c)
    (b := fun τ => Lstar * ‖u' τ‖) (fun _ _ => norm_nonneg _) (continuousOn_const.mul hu'.norm)
    (fun _ _ => by positivity) hle t ht).trans_eq ?_
  rw [sub_zero, ← intervalIntegral.integral_const_mul]
  congr 2
  ext τ
  ring

omit [NormedSpace ℝ U] in
/-- The asymptotic estimate of the Promotion Lemma with the forcing `K ‖u'‖`:
`limsup m ≤ K / c · limsup ‖u'‖`. -/
private lemma limsup_le_of_ae_mul_diniDerivRight_le {m : ℝ → ℝ} {K : ℝ≥0}
    (hc : 0 < c)
    (hm : LocallyLipschitzOn (Ici 0) m)
    (hm₀ : ∀ t ∈ Ici (0 : ℝ), 0 ≤ m t)
    (hu' : ContinuousOn u' (Ici 0))
    (hu'_bdd : IsBoundedUnder (· ≤ ·) atTop (fun t => ‖u' t‖))
    (hle : ∀ᵐ t, t ∈ Ici (0 : ℝ) →
      (m t : EReal) * D⁺ m t ≤ ((-c * m t ^ 2 + K * ‖u' t‖ * m t : ℝ) : EReal)) :
    limsup m atTop ≤ K / c * limsup (fun t => ‖u' t‖) atTop := by
  have hK : Monotone fun y : ℝ => K * y := monotone_mul_left_of_nonneg K.coe_nonneg
  -- `limsup (K ‖u'‖) = K limsup ‖u'‖`
  have hlim : limsup (fun t => K * ‖u' t‖) atTop = K * limsup (fun t => ‖u' t‖) atTop :=
    (hK.map_limsup_of_continuousAt _ (by fun_prop) hu'_bdd
      (isCoboundedUnder_le_of_le atTop fun _ => norm_nonneg _)).symm
  refine (hm.limsup_le_limsup_div_of_ae_mul_diniDerivRight_le (a := -c) (b := fun t => K * ‖u' t‖)
    (neg_lt_zero.2 hc) hm₀ (continuousOn_const.mul hu'.norm) (fun _ _ => by positivity)
    (hK.isBoundedUnder_le_comp hu'_bdd) hle).trans_eq ?_
  rw [hlim, neg_neg]
  ring

/-- **The asymptotic tracking error**: under the hypotheses of the tracking inequality, with
`c > 0` and `‖u'‖` bounded above as `t → ∞`,
`limsup ‖x(t) - x⋆(u(t))‖ ≤ L⋆ / c limsup ‖u'(t)‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.13 (ii). -/
@[blueprint "ctds:thm:equilibrium-tracking:ii:limsup"
  (title := "Equilibrium tracking: the asymptotic tracking error")
  (statement := /-- Under the assumptions of \cref{ctds:thm:equilibrium-tracking:ii:dini}, with
    $c > 0$ and $\|\dot u(t)\|$ bounded above as $t \to +\infty$, each trajectory $x$ on
    $[0, \infty)$ satisfies
    \[ \limsup_{t \to +\infty} \|x(t) - x^\star(u(t))\| \le \frac{L^\star}{c}
      \limsup_{t \to +\infty} \|\dot u(t)\|. \]
    With $L^\star = \ell/c$ this is the bound with the factor $\ell/c^2$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.13 (ii). -/)
  (proof := /-- As in the proof of \cref{ctds:thm:equilibrium-tracking:ii:dini}, the tracking
    error $\|e\|$, $e(t) = x(t) - x^\star(u(t))$, is locally Lipschitz on $[0, \infty)$ and
    satisfies $\|e\|\, D^{+}\|e\| \le -c \|e\|^2 + L^\star \|\dot u(t)\|\, \|e\|$ at almost
    every $t \ge 0$.  The asymptotic estimate of the Promotion Lemma
    (\cref{ctds:lemma:promotion:iv:limsup}) with $a = -c < 0$ and the forcing
    $b = L^\star \|\dot u\|$, bounded above, gives
    $\limsup \|e\| \le \limsup_{t} L^\star \|\dot u(t)\| / c
    = (L^\star / c) \limsup_{t} \|\dot u(t)\|$. -/)]
theorem IsTrajectoryOn.limsup_norm_sub_equilibrium_le [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ U] {Lstar : ℝ≥0}
    (hF : ∀ t z v, s.F t z v = F z v)
    (hFc : ContinuousOn (Function.uncurry F) (univ ×ˢ 𝒰))
    (hosL : ∀ v ∈ 𝒰, osL (fun z => F z v) ≤ ((-c : ℝ) : EReal))
    (hc : 0 < c)
    (hxstar : ∀ v ∈ 𝒰, F (xstar v) v = 0)
    (hLstar : LipschitzOnWith Lstar xstar 𝒰)
    (hu : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (u' t) (Ici 0) t)
    (hu' : ContinuousOn u' (Ici 0))
    (hu𝒰 : MapsTo u (Ici 0) 𝒰)
    (hu'_bdd : IsBoundedUnder (· ≤ ·) atTop (fun t => ‖u' t‖))
    (hx : s.IsTrajectoryOn u x (Ici 0)) :
    limsup (fun t => ‖x t - xstar (u t)‖) atTop ≤
      Lstar / c * limsup (fun t => ‖u' t‖) atTop := by
  obtain ⟨hm, hle⟩ :=
    hx.ae_mul_diniDerivRight_norm_sub_equilibrium_le hF hFc hosL hxstar hLstar hu hu' hu𝒰
  -- the asymptotic estimate of the Promotion Lemma, with `a = -c` and `b = L⋆ ‖u'‖`
  exact limsup_le_of_ae_mul_diniDerivRight_le hc hm (fun _ _ => norm_nonneg _) hu' hu'_bdd hle

omit [CompleteSpace E] in
/-- (B1) and the Jacobian test: `μ(∂ₓF(y, v)) ≤ -c` for every state `y` and `v ∈ 𝒰`, where
`∂ₓF(y, v) = DF(y, v) ∘ inl`. -/
private lemma logNorm_fderiv_comp_inl_le [Nontrivial E] {W : Set (E × U)} {v : U}
    (hW : IsOpen W)
    (hW𝒰 : univ ×ˢ 𝒰 ⊆ W)
    (hFW : ContDiffOn ℝ 1 (Function.uncurry F) W)
    (hosL : ∀ v ∈ 𝒰, osL (fun z => F z v) ≤ ((-c : ℝ) : EReal))
    (hv : v ∈ 𝒰)
    (y : E) :
    μ ((fderiv ℝ (Function.uncurry F) (y, v)).comp (.inl ℝ E U)) ≤ -c :=
  ((RegularPairing.ofNorm E).logNorm_fderiv_le_iff isOpen_univ convex_univ
    (DF := fun y => (fderiv ℝ (Function.uncurry F) (y, v)).comp (.inl ℝ E U))
    (fun y _ => (((hFW.differentiableOn one_ne_zero _ (hW𝒰 ⟨mem_univ y, hv⟩)).differentiableAt
      (hW.mem_nhds (hW𝒰 ⟨mem_univ y, hv⟩))).hasFDerivAt).comp y (hasFDerivAt_prodMk_left y v))
    (-c)).2 (fun a _ b _ => (RegularPairing.ofNorm E).pairing_le_of_oneSidedLipschitz_le
      (hosL v hv) (mem_univ a) (mem_univ b)) y (mem_univ _)

/-- The hypotheses of the Promotion Lemma for the residual `‖v‖`, `v(t) = F(x(t), u(t))`: it is
locally Lipschitz on `[0, ∞)`, and `‖v‖ D⁺‖v‖ ≤ -c ‖v‖² + ℓ ‖u'‖ ‖v‖` at every `t ≥ 0`. -/
private lemma IsTrajectoryOn.ae_mul_diniDerivRight_norm_residual_le {W : Set (E × U)}
    (hF : ∀ t z v, s.F t z v = F z v)
    (hW : IsOpen W)
    (hW𝒰 : univ ×ˢ 𝒰 ⊆ W)
    (hFW : ContDiffOn ℝ 1 (Function.uncurry F) W)
    (hosL : ∀ v ∈ 𝒰, osL (fun z => F z v) ≤ ((-c : ℝ) : EReal))
    (hℓ : ∀ z, LipschitzOnWith ℓ (F z) 𝒰)
    (hu : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (u' t) (Ici 0) t)
    (hu' : ContinuousOn u' (Ici 0))
    (hu𝒰 : MapsTo u (Ici 0) 𝒰)
    (hx : s.IsTrajectoryOn u x (Ici 0)) :
    LocallyLipschitzOn (Ici 0) (fun r => ‖F (x r) (u r)‖) ∧
      ∀ᵐ t, t ∈ Ici (0 : ℝ) → ((‖F (x t) (u t)‖ : ℝ) : EReal) *
        D⁺ (fun r => ‖F (x r) (u r)‖) t ≤
          ((-c * ‖F (x t) (u t)‖ ^ 2 + ℓ * ‖u' t‖ * ‖F (x t) (u t)‖ : ℝ) : EReal) := by
  have hvf : ∀ τ, s.vectorField u τ (x τ) = F (x τ) (u τ) := fun τ => by
    rw [vectorField_apply, hF]
  have hW' : ∀ τ ∈ Ici (0 : ℝ), (x τ, u τ) ∈ W := fun τ hτ => hW𝒰 ⟨mem_univ _, hu𝒰 hτ⟩
  -- the field along `x` is continuous, so `x` is a classical solution on `[0, ∞)`
  have hxu : ContinuousOn (fun τ => (x τ, u τ)) (Ici 0) :=
    (hx.continuousOn ordConnected_Ici).prodMk fun t ht => (hu t ht).continuousWithinAt
  have hFx : ContinuousOn (fun τ => F (x τ) (u τ)) (Ici 0) := hFW.continuousOn.comp hxu hW'
  have hxd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (F (x t) (u t)) (Ici 0) t := fun t ht => by
    simpa only [hvf] using
      hx.isIntegralCurveOn ordConnected_Ici (by simpa only [hvf] using hFx) t ht
  -- the chain rule: the residual `v(t) = F(x(t), u(t))` has the derivative `D (v, u')`,
  -- `D = DF(x, u)`
  have hvd : ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt (fun r => F (x r) (u r))
      (fderiv ℝ (Function.uncurry F) (x τ, u τ) (F (x τ) (u τ), u' τ)) (Ici 0) τ :=
    fun τ hτ => HasFDerivAt.comp_hasDerivWithinAt (l := Function.uncurry F) τ
      ((hFW.differentiableOn one_ne_zero _ (hW' τ hτ)).differentiableAt
        (hW.mem_nhds (hW' τ hτ))).hasFDerivAt ((hxd τ hτ).prodMk (hu τ hτ))
  -- this derivative is continuous, so `‖v‖` is locally Lipschitz on `[0, ∞)`
  refine ⟨(locallyLipschitzOn_of_hasDerivWithinAt (convex_Ici 0) hvd
    (((hFW.continuousOn_fderiv_of_isOpen hW le_rfl).comp hxu hW').clm_apply
      (hFx.prodMk hu'))).norm, MeasureTheory.ae_of_all _ fun τ hτ => ?_⟩
  -- `v̇ = ∂ₓF v + w` with `∂ₓF = D ∘ inl`, `w = (D ∘ inr) u'`
  set D := fderiv ℝ (Function.uncurry F) (x τ, u τ)
  have hsplit : D (F (x τ) (u τ), u' τ) = (D.comp (.inl ℝ E U)) (F (x τ) (u τ)) +
      (D.comp (.inr ℝ E U)) (u' τ) := by
    simp [← map_add]
  refine (RegularPairing.norm_mul_diniDerivRight_norm_eq (x := fun r => F (x r) (u r))
    ((hvd τ hτ).mono fun r (hr : τ < r) => (show (0 : ℝ) ≤ r from hτ.trans hr.le))).trans_le
    (EReal.coe_le_coe_iff.2 ?_)
  rw [hsplit]
  set v := F (x τ) (u τ)
  set w := (D.comp (.inr ℝ E U)) (u' τ)
  -- Lumer's inequality with `μ(∂ₓF(x, u(τ))) ≤ -c`: `⟦∂ₓF v; v⟧ ≤ -c ‖v‖²`
  have hA : ⟦(D.comp (.inl ℝ E U)) v; v⟧ ≤ -c * ‖v‖ ^ 2 := by
    rcases subsingleton_or_nontrivial E with hE | hE
    · simp [Subsingleton.elim v 0]
    exact ((RegularPairing.ofNorm E).pairing_le_logNorm _ v).trans (mul_le_mul_of_nonneg_right
      (logNorm_fderiv_comp_inl_le hW hW𝒰 hFW hosL (hu𝒰 hτ) (x τ)) (sq_nonneg _))
  -- (B2): `‖w‖ ≤ ℓ ‖u'(τ)‖`, `w` being the right derivative of `r ↦ F(x(τ), u(r))` at `τ`
  have hw : ‖w‖ ≤ ℓ * ‖u' τ‖ := by
    have hg : HasDerivWithinAt (fun r => F (x τ) (u r)) w (Ici τ) τ :=
      (HasFDerivAt.comp_hasDerivWithinAt (l := Function.uncurry F) τ
        ((hFW.differentiableOn one_ne_zero _ (hW' τ hτ)).differentiableAt
          (hW.mem_nhds (hW' τ hτ))).hasFDerivAt
        ((hasDerivWithinAt_const τ (Ici 0) (x τ)).prodMk (hu τ hτ))).mono (Ici_subset_Ici.2 hτ)
    refine le_of_tendsto_of_tendsto hg.tendsto_slope_zero_right.norm
      (((hu τ hτ).mono (Ici_subset_Ici.2 hτ)).tendsto_slope_zero_right.norm.const_mul (ℓ : ℝ)) ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hmem : u (τ + h) ∈ 𝒰 := hu𝒰 (show (0 : ℝ) ≤ τ + h by linarith [mem_Ici.1 hτ])
    rw [norm_smul, norm_smul, mul_left_comm, ← dist_eq_norm, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left ((hℓ (x τ)).dist_le_mul _ hmem _ (hu𝒰 hτ)) (norm_nonneg _)
  -- subadditivity and Cauchy–Schwarz
  have h1 := (RegularPairing.ofNorm E).add_left_le ((D.comp (.inl ℝ E U)) v) w v
  have h2 := (RegularPairing.ofNorm E).le_norm_mul_norm w v
  nlinarith [mul_le_mul_of_nonneg_right hw (norm_nonneg v)]

/-- **The residual bound**: for the parameter-dependent system `ẋ = F(x, u(t))`, with `F`
continuously differentiable on an open set `W ⊇ E × 𝒰`, every map `F(·, v)`, `v ∈ 𝒰`, one-sided
Lipschitz with `-c`, every map `F(x, ·)` `ℓ`-Lipschitz on `𝒰`, and a continuously differentiable
parameter curve `u` with values in `𝒰` and derivative `u'`, every trajectory on `[0, ∞)`
satisfies `‖F(x(t), u(t))‖ ≤ e^{-ct} ‖F(x(0), u(0))‖ + ℓ ∫_0^t e^{-c(t-τ)} ‖u'(τ)‖ dτ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.13 (iii). -/
@[blueprint "ctds:thm:equilibrium-tracking:iii:integral"
  (title := "Equilibrium tracking: the residual bound")
  (statement := /-- Let $\mathcal{U} \subseteq U$ and consider the parameter-dependent system
    $\dot x = F(x, u(t))$ (\cref{def:continuousSystem}), with $F$ continuously differentiable
    on an open set $W \supseteq E \times \mathcal{U}$ and
    \begin{enumerate}
    \item[(B1)] $\operatorname{osL}\bigl(F(\cdot, v)\bigr) \le -c$
      (\cref{def:oneSidedLipschitz}) for all $v \in \mathcal{U}$;
    \item[(B2)] $\|F(x, v) - F(x, w)\| \le \ell\, \|v - w\|$ for all states $x$ and
      $v, w \in \mathcal{U}$.
    \end{enumerate}
    Let the parameter curve $u : [0, \infty) \to \mathcal{U}$ be continuously differentiable,
    with derivative $\dot u$.  Each trajectory $x$ on $[0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}) satisfies, for all $t \ge 0$,
    \[ \|F(x(t), u(t))\| \le e^{-c t} \|F(x(0), u(0))\|
      + \ell \int_0^t e^{-c (t - \tau)} \|\dot u(\tau)\|\,\mathrm{d}\tau. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.13 (iii). -/)
  (proof := /-- Let $v(t) = F(x(t), u(t))$.  The vector field is continuous along $x$, so $x$ is
    continuously differentiable with $\dot x = v$
    (\cref{thm:continuousSystem-isTrajectoryOn-iff-isIntegralCurveOn-of-continuous}), and by the
    chain rule
    $\dot v(t) = \partial_x F(x(t), u(t))\, v(t) + w(t)$ with
    $w(t) = \partial_u F(x(t), u(t))\, \dot u(t)$, the limit of
    $(F(x(t), u(t + h)) - F(x(t), u(t)))/h$ as $h \to 0^{+}$, so that
    $\|w(t)\| \le \ell \|\dot u(t)\|$ by (B2).  The derivative $\dot v$ is continuous, so
    $\|v\|$ is locally Lipschitz on $[0, \infty)$
    (\cref{lem:locallyLipschitzOn-of-hasDerivWithinAt}).  By (B1) and the Jacobian test
    (\cref{thm:oneSidedLipschitz-eq-iSup-logNorm}),
    $\mu(\partial_x F(x, v)) \le -c$ (\cref{def:logNorm}) for all states $x$ and
    $v \in \mathcal{U}$.  At almost every $t \ge 0$, by the curve norm derivative formula
    (\cref{ctds:eq:upper-pairing-curve}), subadditivity of the pairing
    (\cref{def:regularPairing}), the Cauchy--Schwarz inequality of the pairing
    (\cref{lem:regularPairing-abs-le-norm-mul-norm}) and Lumer's inequality
    (\cref{thm:regularPairing-pairing-le-logNorm}),
    \[ \|v\|\, D^{+}\|v\| = \pair{\dot v}{v} \le \pair{\partial_x F(x, u(t))\, v}{v}
      + \|w\|\, \|v\| \le -c \|v\|^2 + \ell \|\dot u(t)\|\, \|v\|. \]
    The exponential estimate of the Promotion Lemma (\cref{ctds:lemma:promotion:iii:half-line})
    with $a = -c$ and $b = \ell \|\dot u\|$ gives the bound. -/)]
theorem IsTrajectoryOn.norm_residual_le_exp_integral {W : Set (E × U)}
    (hF : ∀ t z v, s.F t z v = F z v)
    (hW : IsOpen W)
    (hW𝒰 : univ ×ˢ 𝒰 ⊆ W)
    (hFW : ContDiffOn ℝ 1 (Function.uncurry F) W)
    (hosL : ∀ v ∈ 𝒰, osL (fun z => F z v) ≤ ((-c : ℝ) : EReal))
    (hℓ : ∀ z, LipschitzOnWith ℓ (F z) 𝒰)
    (hu : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (u' t) (Ici 0) t)
    (hu' : ContinuousOn u' (Ici 0))
    (hu𝒰 : MapsTo u (Ici 0) 𝒰)
    (hx : s.IsTrajectoryOn u x (Ici 0)) :
    ∀ t ∈ Ici (0 : ℝ), ‖F (x t) (u t)‖ ≤ Real.exp (-c * t) * ‖F (x 0) (u 0)‖ +
      ℓ * ∫ τ in (0 : ℝ)..t, Real.exp (-c * (t - τ)) * ‖u' τ‖ := by
  intro t ht
  obtain ⟨hm, hle⟩ := hx.ae_mul_diniDerivRight_norm_residual_le hF hW hW𝒰 hFW hosL hℓ hu hu' hu𝒰
  -- the exponential estimate of the Promotion Lemma, with `a = -c` and `b = ℓ ‖u'‖`
  refine (hm.le_exp_mul_add_integral_of_ae_mul_diniDerivRight_le_Ici (a := -c)
    (b := fun τ => ℓ * ‖u' τ‖) (fun _ _ => norm_nonneg _) (continuousOn_const.mul hu'.norm)
    (fun _ _ => by positivity) hle t ht).trans_eq ?_
  rw [sub_zero, ← intervalIntegral.integral_const_mul]
  congr 2
  ext τ
  ring

/-- **The asymptotic residual**: under the hypotheses of the residual bound, with `c > 0` and
`‖u'‖` bounded above as `t → ∞`, `limsup ‖F(x(t), u(t))‖ ≤ ℓ / c limsup ‖u'(t)‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.13 (iii). -/
@[blueprint "ctds:thm:equilibrium-tracking:iii:limsup"
  (title := "Equilibrium tracking: the asymptotic residual")
  (statement := /-- Under the assumptions of \cref{ctds:thm:equilibrium-tracking:iii:integral},
    with $c > 0$ and $\|\dot u(t)\|$ bounded above as $t \to +\infty$, each trajectory $x$ on
    $[0, \infty)$ satisfies
    \[ \limsup_{t \to +\infty} \|F(x(t), u(t))\| \le \frac{\ell}{c}
      \limsup_{t \to +\infty} \|\dot u(t)\|. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.13 (iii). -/)
  (proof := /-- As in the proof of \cref{ctds:thm:equilibrium-tracking:iii:integral}, the
    residual $\|v\|$, $v(t) = F(x(t), u(t))$, is locally Lipschitz on $[0, \infty)$ and
    satisfies $\|v\|\, D^{+}\|v\| \le -c \|v\|^2 + \ell \|\dot u(t)\|\, \|v\|$ at every
    $t \ge 0$.  The asymptotic estimate of the Promotion Lemma
    (\cref{ctds:lemma:promotion:iv:limsup}) with $a = -c < 0$ and the forcing
    $b = \ell \|\dot u\|$, bounded above, gives
    $\limsup \|v\| \le (\ell / c) \limsup_{t} \|\dot u(t)\|$. -/)]
theorem IsTrajectoryOn.limsup_norm_residual_le {W : Set (E × U)}
    (hF : ∀ t z v, s.F t z v = F z v)
    (hW : IsOpen W)
    (hW𝒰 : univ ×ˢ 𝒰 ⊆ W)
    (hFW : ContDiffOn ℝ 1 (Function.uncurry F) W)
    (hosL : ∀ v ∈ 𝒰, osL (fun z => F z v) ≤ ((-c : ℝ) : EReal))
    (hc : 0 < c)
    (hℓ : ∀ z, LipschitzOnWith ℓ (F z) 𝒰)
    (hu : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (u' t) (Ici 0) t)
    (hu' : ContinuousOn u' (Ici 0))
    (hu𝒰 : MapsTo u (Ici 0) 𝒰)
    (hu'_bdd : IsBoundedUnder (· ≤ ·) atTop (fun t => ‖u' t‖))
    (hx : s.IsTrajectoryOn u x (Ici 0)) :
    limsup (fun t => ‖F (x t) (u t)‖) atTop ≤ ℓ / c * limsup (fun t => ‖u' t‖) atTop := by
  obtain ⟨hm, hle⟩ := hx.ae_mul_diniDerivRight_norm_residual_le hF hW hW𝒰 hFW hosL hℓ hu hu' hu𝒰
  -- the asymptotic estimate of the Promotion Lemma, with `a = -c` and `b = ℓ ‖u'‖`
  exact limsup_le_of_ae_mul_diniDerivRight_le hc hm (fun _ _ => norm_nonneg _) hu' hu'_bdd hle

end ParameterDependent

section Feedforward

variable {E U Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
  {s : ContinuousSystem E Unit Y} {F : E → U → E} {W : Set (E × U)} {𝒰 : Set U} {xstar : U → E}
  {c : ℝ≥0} {u u' : ℝ → U} {x : ℝ → E} {t₁ : ℝ}

/-- **The feedforward vector field is continuous**: on a finite-dimensional `E`, for `F`
continuously differentiable on an open set `W ⊇ E × 𝒰`, every map `F(·, v)`, `v ∈ 𝒰`, one-sided
Lipschitz with `-c`, `c > 0`, and a continuously differentiable parameter curve `u` with values in
`𝒰` and derivative `u'`, the vector field of the dynamics with feedforward prediction,
`F(x, u(t)) - (∂ₓF(x, u(t)))⁻¹ ∂ᵤF(x, u(t)) u'(t)`, is continuous on `[0, ∞) × E`.  So a solution
exists from every initial state (`ContinuousSystem.exists_isTrajectoryOn_Icc`).

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (5.16). -/
@[blueprint "ctds:eq:feedforward-dynamics:continuous"
  (title := "The feedforward vector field is continuous")
  (latexEnv := "lemma")
  (statement := /-- Let $E$ be finite-dimensional, $\mathcal{U} \subseteq U$, $c > 0$, and let
    $F$ be continuously differentiable on an open set $W \supseteq E \times \mathcal{U}$ with
    (B1) $\operatorname{osL}\bigl(F(\cdot, v)\bigr) \le -c$ (\cref{def:oneSidedLipschitz}) for all
    $v \in \mathcal{U}$.  Let the parameter curve $u : [0, \infty) \to \mathcal{U}$ be
    continuously differentiable, with derivative $\dot u$, and consider the
    \emph{contracting dynamics with feedforward prediction} (\cref{def:continuousSystem})
    \[ \dot x(t) = F(x(t), u(t)) - \bigl(\partial_x F(x(t), u(t))\bigr)^{-1}
      \partial_u F(x(t), u(t))\, \dot u(t). \]
    Its vector field is continuous on $[0, \infty) \times E$; so, from every initial state at
    every initial time $t_0 \ge 0$, a trajectory exists (\cref{ctds:thm:osL-well-posedness:i}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(5.16). -/)
  (proof := /-- By (B1) and the Jacobian test (\cref{thm:oneSidedLipschitz-eq-iSup-logNorm}),
    $\mu(\partial_x F(x, v)) \le -c < 0$ (\cref{def:logNorm}) for all states $x$ and
    $v \in \mathcal{U}$, so $\|\partial_x F(x, v)\, y\| \ge c \|y\|$
    (\cref{lem:neg-logNorm-mul-norm-le}): the Jacobian is injective, hence invertible on the
    finite-dimensional $E$.  The partial derivatives $\partial_x F$, $\partial_u F$ are continuous
    on $W$, the curves $u$, $\dot u$ are continuous on $[0, \infty)$ with $u(t) \in \mathcal{U}$,
    and inversion is continuous at invertible operators; so each term of the vector field is
    continuous in $(t, x)$. -/)]
theorem continuousOn_vectorField_of_feedforward
    (hF : ∀ t ≥ 0, ∀ z, s.F t z () =
      F z (u t) - (fderiv ℝ (fun y => F y (u t)) z).inverse (fderiv ℝ (F z) (u t) (u' t)))
    (hW : IsOpen W)
    (hW𝒰 : univ ×ˢ 𝒰 ⊆ W)
    (hFW : ContDiffOn ℝ 1 (Function.uncurry F) W)
    (hosL : ∀ v ∈ 𝒰, osL (fun z => F z v) ≤ ((-c : ℝ) : EReal))
    (hc : 0 < c)
    (hu : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (u' t) (Ici 0) t)
    (hu' : ContinuousOn u' (Ici 0))
    (hu𝒰 : MapsTo u (Ici 0) 𝒰) :
    ContinuousOn (Function.uncurry (s.vectorField fun _ => ())) (Ici 0 ×ˢ univ) := by
  -- `(t, z) ↦ (z, u(t))` is continuous on `[0, ∞) × E`, with values in `W`
  have huc : ContinuousOn u (Ici 0) := fun t ht => (hu t ht).continuousWithinAt
  have hp : ContinuousOn (fun q : ℝ × E => (q.2, u q.1)) (Ici 0 ×ˢ univ) :=
    continuous_snd.continuousOn.prodMk
      (huc.comp continuous_fst.continuousOn fun (q : ℝ × E) hq => hq.1)
  have hpW : MapsTo (fun q : ℝ × E => (q.2, u q.1)) (Ici 0 ×ˢ univ) W :=
    fun q hq => hW𝒰 ⟨mem_univ _, hu𝒰 hq.1⟩
  have hD : ∀ q ∈ W, HasFDerivAt (Function.uncurry F) (fderiv ℝ (Function.uncurry F) q) q :=
    fun q hq => ((hFW.differentiableOn one_ne_zero q hq).differentiableAt
      (hW.mem_nhds hq)).hasFDerivAt
  -- the partial Jacobians `∂ₓF = D ∘ inl`, `∂ᵤF = D ∘ inr`, `D = DF(z, u(t))`, are continuous
  set A := fun q : ℝ × E => (fderiv ℝ (Function.uncurry F) (q.2, u q.1)).comp (.inl ℝ E U)
  set B := fun q : ℝ × E => (fderiv ℝ (Function.uncurry F) (q.2, u q.1)).comp (.inr ℝ E U)
  have hDc := (hFW.continuousOn_fderiv_of_isOpen hW le_rfl).comp hp hpW
  -- `∂ₓF` is invertible: by (B1) and the Jacobian test, `μ(∂ₓF) ≤ -c < 0`
  have hAinv : ∀ q ∈ Ici (0 : ℝ) ×ˢ (univ : Set E), (A q).IsInvertible := fun q hq => by
    rcases subsingleton_or_nontrivial E with hE | hE
    · exact ⟨.refl ℝ E, by ext; exact Subsingleton.elim _ _⟩
    exact isInvertible_of_logNorm_neg ((logNorm_fderiv_comp_inl_le hW hW𝒰 hFW hosL (hu𝒰 hq.1)
      q.2).trans_lt (neg_lt_zero.2 (by exact_mod_cast hc)))
  -- the field agrees on `[0, ∞) × E` with `F(z, u(t)) - (∂ₓF)⁻¹ ∂ᵤF u'(t)`
  refine ContinuousOn.congr (f := fun q => F q.2 (u q.1) - (A q).inverse (B q (u' q.1))) ?_
    fun q hq => ?_
  · refine (hFW.continuousOn.comp hp hpW).sub (ContinuousOn.clm_apply ?_
      ((hDc.clm_comp continuousOn_const).clm_apply
        (hu'.comp continuous_fst.continuousOn fun (q : ℝ × E) hq => hq.1)))
    -- inversion is continuous at invertible operators
    have hAc : ContinuousOn A (Ici 0 ×ˢ univ) := hDc.clm_comp continuousOn_const
    refine fun q hq => ContinuousAt.comp_continuousWithinAt (g := ContinuousLinearMap.inverse)
      ?_ (hAc q hq)
    obtain ⟨e, he⟩ := hAinv q hq
    rw [← he, ← ContinuousLinearMap.ringInverse_eq_inverse]
    exact NormedRing.inverse_continuousAt e.toUnit
  · have hAq : fderiv ℝ (fun y => F y (u q.1)) q.2 = A q :=
      (HasFDerivAt.comp (g := Function.uncurry F) q.2 (hD _ (hpW hq))
        (hasFDerivAt_prodMk_left q.2 (u q.1))).fderiv
    have hBq : fderiv ℝ (F q.2) (u q.1) = B q :=
      (HasFDerivAt.comp (g := Function.uncurry F) (u q.1) (hD _ (hpW hq))
        (hasFDerivAt_prodMk_right q.2 (u q.1))).fderiv
    rw [Function.uncurry_apply_pair, vectorField_apply, hF q.1 hq.1, hAq, hBq]

/-- **Exponential decay of the residual**: for the dynamics with feedforward prediction, under the
hypotheses of `continuousOn_vectorField_of_feedforward`, every trajectory on `[0, t₁]` satisfies
`‖F(x(t), u(t))‖ ≤ e^{-ct} ‖F(x(0), u(0))‖` for `t ∈ [0, t₁]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.14 (ii). -/
@[blueprint "ctds:thm:feedforward-tracking:ii"
  (title := "Feedforward tracking: exponential decay of the residual")
  (statement := /-- Under the assumptions of \cref{ctds:eq:feedforward-dynamics:continuous}, each
    trajectory $x$ of the dynamics with feedforward prediction on a segment $[0, t_1]$
    (\cref{def:continuousSystem-isTrajectoryOn}) satisfies
    \[ \|F(x(t), u(t))\| \le e^{-c t} \|F(x(0), u(0))\|, \qquad t \in [0, t_1]. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.14 (ii). -/)
  (proof := /-- Let $v(t) = F(x(t), u(t))$.  The vector field is continuous
    (\cref{ctds:eq:feedforward-dynamics:continuous}), so $x$ is continuously differentiable
    (\cref{thm:continuousSystem-isTrajectoryOn-iff-isIntegralCurveOn-of-continuous}), and the
    chain rule and the feedforward term cancel the parameter drift: with $F$ and its Jacobians
    at $(x(t), u(t))$,
    \[ \dot v = \partial_x F\, \dot x + \partial_u F\, \dot u
      = \partial_x F \bigl(F - (\partial_x F)^{-1} \partial_u F\, \dot u\bigr)
      + \partial_u F\, \dot u = \partial_x F\, v, \]
    $\partial_x F$ being invertible (as in the proof of
    \cref{ctds:eq:feedforward-dynamics:continuous}).  The derivative $\dot v$ is continuous, so
    $\|v\|$ is locally Lipschitz on $[0, t_1]$
    (\cref{lem:locallyLipschitzOn-of-hasDerivWithinAt}).  At almost every $t$, by the curve norm
    derivative formula (\cref{ctds:eq:upper-pairing-curve}), Lumer's inequality
    (\cref{thm:regularPairing-pairing-le-logNorm}) and
    $\mu(\partial_x F) \le -c$ (\cref{thm:oneSidedLipschitz-eq-iSup-logNorm}),
    $\|v\|\, D^{+}\|v\| = \pair{\partial_x F\, v}{v} \le -c \|v\|^2$.  The exponential estimate
    of the Promotion Lemma (\cref{ctds:lemma:promotion:iii}) with $a = -c$ and $b = 0$ gives
    $\|v(t)\| \le e^{-c t} \|v(0)\|$ for $t \in [0, t_1)$, and at $t_1$ by continuity. -/)]
theorem IsTrajectoryOn.norm_residual_le_exp_of_feedforward
    (hF : ∀ t ≥ 0, ∀ z, s.F t z () =
      F z (u t) - (fderiv ℝ (fun y => F y (u t)) z).inverse (fderiv ℝ (F z) (u t) (u' t)))
    (hW : IsOpen W)
    (hW𝒰 : univ ×ˢ 𝒰 ⊆ W)
    (hFW : ContDiffOn ℝ 1 (Function.uncurry F) W)
    (hosL : ∀ v ∈ 𝒰, osL (fun z => F z v) ≤ ((-c : ℝ) : EReal))
    (hc : 0 < c)
    (hu : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (u' t) (Ici 0) t)
    (hu' : ContinuousOn u' (Ici 0))
    (hu𝒰 : MapsTo u (Ici 0) 𝒰)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Icc 0 t₁)) :
    ∀ t ∈ Icc 0 t₁, ‖F (x t) (u t)‖ ≤ Real.exp (-c * t) * ‖F (x 0) (u 0)‖ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · intro t _
    rw [Subsingleton.elim (F (x t) (u t)) 0, norm_zero]
    positivity
  intro t ht
  rcases (ht.1.trans ht.2).eq_or_lt with ht₁ | ht₁
  · obtain rfl : t = 0 := le_antisymm (ht₁ ▸ ht.2) ht.1
    simp
  -- the vector field is continuous, so `x` is a classical solution on `[0, t₁]`
  have hg : ContinuousOn (fun τ => s.vectorField (fun _ => ()) τ (x τ)) (Icc 0 t₁) :=
    (continuousOn_vectorField_of_feedforward hF hW hW𝒰 hFW hosL hc hu hu' hu𝒰).comp
      (continuousOn_id.prodMk (hx.continuousOn ordConnected_Icc)) fun τ hτ => ⟨hτ.1, mem_univ _⟩
  have hxd := hx.isIntegralCurveOn ordConnected_Icc hg
  have hW' : ∀ τ ∈ Icc 0 t₁, (x τ, u τ) ∈ W := fun τ hτ => hW𝒰 ⟨mem_univ _, hu𝒰 hτ.1⟩
  have hxu : ContinuousOn (fun τ => (x τ, u τ)) (Icc 0 t₁) :=
    (hx.continuousOn ordConnected_Icc).prodMk fun τ hτ =>
      ((hu τ hτ.1).continuousWithinAt).mono Icc_subset_Ici_self
  have hD : ∀ q ∈ W, HasFDerivAt (Function.uncurry F) (fderiv ℝ (Function.uncurry F) q) q :=
    fun q hq => ((hFW.differentiableOn one_ne_zero q hq).differentiableAt
      (hW.mem_nhds hq)).hasFDerivAt
  -- the partial Jacobian `∂ₓF = D ∘ inl` along the trajectory, `D = DF(x(r), u(r))`
  set A := fun r => (fderiv ℝ (Function.uncurry F) (x r, u r)).comp (.inl ℝ E U)
  -- the chain rule, and the feedforward term cancels the parameter drift: the residual
  -- `v(t) = F(x(t), u(t))` satisfies `v̇ = ∂ₓF v`
  have hvd : ∀ r ∈ Icc 0 t₁, HasDerivWithinAt (fun r => F (x r) (u r)) (A r (F (x r) (u r)))
      (Icc 0 t₁) r := by
    intro r hr
    set D := fderiv ℝ (Function.uncurry F) (x r, u r)
    have hAeq : fderiv ℝ (fun y => F y (u r)) (x r) = A r :=
      (HasFDerivAt.comp (g := Function.uncurry F) (x r) (hD _ (hW' r hr))
        (hasFDerivAt_prodMk_left (x r) (u r))).fderiv
    have hBeq : fderiv ℝ (F (x r)) (u r) = D.comp (.inr ℝ E U) :=
      (HasFDerivAt.comp (g := Function.uncurry F) (u r) (hD _ (hW' r hr))
        (hasFDerivAt_prodMk_right (x r) (u r))).fderiv
    have hcancel : D (s.vectorField (fun _ => ()) r (x r), u' r) = A r (F (x r) (u r)) := by
      have hsplit : ∀ a b, D (a, b) = A r a + (D.comp (.inr ℝ E U)) b := fun a b => by
        simp [A, D, ← map_add]
      -- `∂ₓF` is invertible, `μ(∂ₓF) ≤ -c < 0`
      have hAinv : (A r).IsInvertible := isInvertible_of_logNorm_neg ((logNorm_fderiv_comp_inl_le
        hW hW𝒰 hFW hosL (hu𝒰 hr.1) (x r)).trans_lt (neg_lt_zero.2 (by exact_mod_cast hc)))
      rw [vectorField_apply, hF r hr.1, hAeq, hBeq, hsplit, map_sub, hAinv.self_apply_inverse]
      abel
    rw [← hcancel]
    exact HasFDerivAt.comp_hasDerivWithinAt (l := Function.uncurry F) r (hD _ (hW' r hr))
      ((hxd r hr).prodMk ((hu r hr.1).mono Icc_subset_Ici_self))
  -- this derivative is continuous, so `‖v‖` is locally Lipschitz on `[0, t₁]`
  have hm : LocallyLipschitzOn (Icc 0 t₁) fun r => ‖F (x r) (u r)‖ :=
    (locallyLipschitzOn_of_hasDerivWithinAt (convex_Icc 0 t₁) hvd
      ((((hFW.continuousOn_fderiv_of_isOpen hW le_rfl).comp hxu hW').clm_comp
        continuousOn_const).clm_apply (hFW.continuousOn.comp hxu hW'))).norm
  -- `‖v‖ D⁺‖v‖ = ⟦∂ₓF v; v⟧ ≤ -c ‖v‖²` on `[0, t₁)`, by Lumer's inequality and `μ(∂ₓF) ≤ -c`
  have hle : ∀ r ∈ Ico (0 : ℝ) t₁, ((‖F (x r) (u r)‖ : ℝ) : EReal) *
      D⁺ (fun r => ‖F (x r) (u r)‖) r ≤
        ((-c * ‖F (x r) (u r)‖ ^ 2 + 0 * ‖F (x r) (u r)‖ : ℝ) : EReal) := by
    intro r hr
    refine (RegularPairing.norm_mul_diniDerivRight_norm_eq (x := fun r => F (x r) (u r))
      ((hvd r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin (mem_of_superset
        (Ioo_mem_nhdsGT hr.2) fun z hz => ⟨hr.1.trans hz.1.le, hz.2.le⟩))).trans_le
      (EReal.coe_le_coe_iff.2 ?_)
    rw [zero_mul, add_zero]
    exact ((RegularPairing.ofNorm E).pairing_le_logNorm _ _).trans (mul_le_mul_of_nonneg_right
      (logNorm_fderiv_comp_inl_le hW hW𝒰 hFW hosL (hu𝒰 hr.1) (x r)) (sq_nonneg _))
  -- the exponential estimate of the Promotion Lemma on `[0, t₁)`, then at `t₁` by continuity
  have hbound : ∀ τ ∈ Ico 0 t₁, ‖F (x τ) (u τ)‖ ≤ Real.exp (-c * τ) * ‖F (x 0) (u 0)‖ :=
    fun τ hτ => by
      simpa using (hm.mono Ico_subset_Icc_self).le_exp_mul_add_integral_of_ae_mul_diniDerivRight_le
        (a := -c) (b := fun _ => 0) (fun _ _ => norm_nonneg _) continuousOn_const
        (fun _ _ => le_rfl) (MeasureTheory.ae_of_all _ hle) τ hτ
  rw [← closure_Ico ht₁.ne] at ht
  refine le_on_closure hbound ?_ ?_ ht
  · rw [closure_Ico ht₁.ne]
    exact hm.continuousOn
  · exact (by fun_prop : Continuous fun τ => Real.exp (-c * τ) * ‖F (x 0) (u 0)‖).continuousOn

/-- **Exponential tracking**: for the dynamics with feedforward prediction, under the hypotheses
of `continuousOn_vectorField_of_feedforward` and with an equilibrium map `x⋆`
(`F(x⋆(v), v) = 0` for `v ∈ 𝒰`), every trajectory on `[0, t₁]` satisfies
`‖x(t) - x⋆(u(t))‖ ≤ e^{-ct} ‖F(x(0), u(0))‖ / c` for `t ∈ [0, t₁]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.14 (iii). -/
@[blueprint "ctds:thm:feedforward-tracking:iii"
  (title := "Feedforward tracking: exponential tracking")
  (statement := /-- Under the assumptions of \cref{ctds:eq:feedforward-dynamics:continuous}, let
    $x^\star : \mathcal{U} \to E$ be the equilibrium map, $F(x^\star(v), v) = 0$ for
    $v \in \mathcal{U}$.  Each trajectory $x$ of the dynamics with feedforward prediction on a
    segment $[0, t_1]$ (\cref{def:continuousSystem-isTrajectoryOn}) satisfies
    \[ \|x(t) - x^\star(u(t))\| \le \frac{1}{c} e^{-c t} \|F(x(0), u(0))\|,
      \qquad t \in [0, t_1]. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.14 (iii). -/)
  (proof := /-- Since $F(x^\star(v), v) = 0$ and $\operatorname{osL}(F(\cdot, v)) \le -c$, the
    commensurability bound (\cref{ctds:thm:main-contractivity-result:iii:lower}) gives
    $c \|x - x^\star(v)\| \le \|F(x, v)\|$ for all states $x$ and $v \in \mathcal{U}$.  At
    $v = u(t)$, with \cref{ctds:thm:feedforward-tracking:ii},
    $\|x(t) - x^\star(u(t))\| \le \|F(x(t), u(t))\|/c \le e^{-c t} \|F(x(0), u(0))\|/c$. -/)]
theorem IsTrajectoryOn.norm_sub_equilibrium_le_exp_of_feedforward
    (hF : ∀ t ≥ 0, ∀ z, s.F t z () =
      F z (u t) - (fderiv ℝ (fun y => F y (u t)) z).inverse (fderiv ℝ (F z) (u t) (u' t)))
    (hW : IsOpen W)
    (hW𝒰 : univ ×ˢ 𝒰 ⊆ W)
    (hFW : ContDiffOn ℝ 1 (Function.uncurry F) W)
    (hosL : ∀ v ∈ 𝒰, osL (fun z => F z v) ≤ ((-c : ℝ) : EReal))
    (hc : 0 < c)
    (hxstar : ∀ v ∈ 𝒰, F (xstar v) v = 0)
    (hu : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (u' t) (Ici 0) t)
    (hu' : ContinuousOn u' (Ici 0))
    (hu𝒰 : MapsTo u (Ici 0) 𝒰)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Icc 0 t₁)) :
    ∀ t ∈ Icc 0 t₁, ‖x t - xstar (u t)‖ ≤ Real.exp (-c * t) * ‖F (x 0) (u 0)‖ / c := by
  intro t ht
  -- the commensurability bound `c ‖x - x⋆(v)‖ ≤ ‖F(x, v)‖` at `v = u(t)`, and the residual decay
  have hlow := mul_norm_sub_le_norm_apply_of_oneSidedLipschitz_le (hosL _ (hu𝒰 ht.1))
    (mem_univ _) (hxstar _ (hu𝒰 ht.1)) (mem_univ (x t))
  have hres := hx.norm_residual_le_exp_of_feedforward hF hW hW𝒰 hFW hosL hc hu hu' hu𝒰 t ht
  rw [le_div_iff₀ (by exact_mod_cast hc)]
  linarith

/-- **Exponential tracking from the initial error**: under the hypotheses of exponential
tracking, if moreover every map `F(·, v)`, `v ∈ 𝒰`, is `ℓₓ`-Lipschitz, then every trajectory on
`[0, t₁]` satisfies `‖x(t) - x⋆(u(t))‖ ≤ ℓₓ / c e^{-ct} ‖x(0) - x⋆(u(0))‖` for `t ∈ [0, t₁]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.14 (iii). -/
@[blueprint "ctds:thm:feedforward-tracking:iii:lipschitz"
  (title := "Feedforward tracking: exponential tracking from the initial error")
  (statement := /-- Under the assumptions of \cref{ctds:thm:feedforward-tracking:iii}, let
    moreover $F(\cdot, v)$ be $\ell_x$-Lipschitz for every $v \in \mathcal{U}$.  Each trajectory
    $x$ of the dynamics with feedforward prediction on a segment $[0, t_1]$
    (\cref{def:continuousSystem-isTrajectoryOn}) satisfies
    \[ \|x(t) - x^\star(u(t))\| \le \frac{\ell_x}{c} e^{-c t} \|x(0) - x^\star(u(0))\|,
      \qquad t \in [0, t_1]. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.14 (iii). -/)
  (proof := /-- $\|F(x(0), u(0))\| = \|F(x(0), u(0)) - F(x^\star(u(0)), u(0))\|
    \le \ell_x \|x(0) - x^\star(u(0))\|$; insert this into
    \cref{ctds:thm:feedforward-tracking:iii}. -/)]
theorem IsTrajectoryOn.norm_sub_equilibrium_le_exp_norm_sub_of_feedforward {ℓₓ : ℝ≥0}
    (hF : ∀ t ≥ 0, ∀ z, s.F t z () =
      F z (u t) - (fderiv ℝ (fun y => F y (u t)) z).inverse (fderiv ℝ (F z) (u t) (u' t)))
    (hW : IsOpen W)
    (hW𝒰 : univ ×ˢ 𝒰 ⊆ W)
    (hFW : ContDiffOn ℝ 1 (Function.uncurry F) W)
    (hosL : ∀ v ∈ 𝒰, osL (fun z => F z v) ≤ ((-c : ℝ) : EReal))
    (hc : 0 < c)
    (hxstar : ∀ v ∈ 𝒰, F (xstar v) v = 0)
    (hℓₓ : ∀ v ∈ 𝒰, LipschitzWith ℓₓ (fun z => F z v))
    (hu : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (u' t) (Ici 0) t)
    (hu' : ContinuousOn u' (Ici 0))
    (hu𝒰 : MapsTo u (Ici 0) 𝒰)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Icc 0 t₁)) :
    ∀ t ∈ Icc 0 t₁, ‖x t - xstar (u t)‖ ≤ ℓₓ / c * Real.exp (-c * t) * ‖x 0 - xstar (u 0)‖ := by
  intro t ht
  have h₀ : (0 : ℝ) ∈ Ici 0 := le_rfl
  -- `‖F(x(0), u(0))‖ = ‖F(x(0), u(0)) - F(x⋆(u(0)), u(0))‖ ≤ ℓₓ ‖x(0) - x⋆(u(0))‖`
  have hF₀ : ‖F (x 0) (u 0)‖ ≤ ℓₓ * ‖x 0 - xstar (u 0)‖ := by
    rw [← sub_zero (F (x 0) (u 0)), ← hxstar _ (hu𝒰 h₀), ← dist_eq_norm, ← dist_eq_norm]
    exact (hℓₓ _ (hu𝒰 h₀)).dist_le_mul _ _
  refine (hx.norm_sub_equilibrium_le_exp_of_feedforward hF hW hW𝒰 hFW hosL hc hxstar hu hu'
    hu𝒰 t ht).trans ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_assoc, mul_left_comm]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hF₀ (Real.exp_pos _).le)
    c.coe_nonneg

/-- **Exact tracking**: for the dynamics with feedforward prediction, under the hypotheses of
exponential tracking, a trajectory on `[0, t₁]` that starts at the equilibrium,
`x(0) = x⋆(u(0))`, stays on the equilibrium curve: `x(t) = x⋆(u(t))` for `t ∈ [0, t₁]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.14 (i). -/
@[blueprint "ctds:thm:feedforward-tracking:i"
  (title := "Feedforward tracking: exact tracking")
  (statement := /-- Under the assumptions of \cref{ctds:thm:feedforward-tracking:iii}, each
    trajectory $x$ of the dynamics with feedforward prediction on a segment $[0, t_1]$
    (\cref{def:continuousSystem-isTrajectoryOn}) with $x(0) = x^\star(u(0))$ satisfies
    $x(t) = x^\star(u(t))$ for all $t \in [0, t_1]$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.14 (i). -/)
  (proof := /-- $x(0) = x^\star(u(0))$ gives $F(x(0), u(0)) = 0$, and
    \cref{ctds:thm:feedforward-tracking:iii} gives $\|x(t) - x^\star(u(t))\| \le 0$. -/)]
theorem IsTrajectoryOn.eq_equilibrium_of_feedforward
    (hF : ∀ t ≥ 0, ∀ z, s.F t z () =
      F z (u t) - (fderiv ℝ (fun y => F y (u t)) z).inverse (fderiv ℝ (F z) (u t) (u' t)))
    (hW : IsOpen W)
    (hW𝒰 : univ ×ˢ 𝒰 ⊆ W)
    (hFW : ContDiffOn ℝ 1 (Function.uncurry F) W)
    (hosL : ∀ v ∈ 𝒰, osL (fun z => F z v) ≤ ((-c : ℝ) : EReal))
    (hc : 0 < c)
    (hxstar : ∀ v ∈ 𝒰, F (xstar v) v = 0)
    (hu : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (u' t) (Ici 0) t)
    (hu' : ContinuousOn u' (Ici 0))
    (hu𝒰 : MapsTo u (Ici 0) 𝒰)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Icc 0 t₁))
    (hx₀ : x 0 = xstar (u 0)) :
    ∀ t ∈ Icc 0 t₁, x t = xstar (u t) := by
  intro t ht
  -- `F(x(0), u(0)) = F(x⋆(u(0)), u(0)) = 0`, and exponential tracking
  have h := hx.norm_sub_equilibrium_le_exp_of_feedforward hF hW hW𝒰 hFW hosL hc hxstar hu hu'
    hu𝒰 t ht
  rw [hx₀, hxstar _ (hu𝒰 (le_refl (0 : ℝ))), norm_zero, mul_zero, zero_div] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

/-- **Solutions exist for all time**: for the dynamics with feedforward prediction, under the
hypotheses of `continuousOn_vectorField_of_feedforward`, the system is forward complete from
every initial state at time `0`: every trajectory on a segment `[0, t₁]` extends to a trajectory
on `[0, ∞)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.14. -/
@[blueprint "ctds:thm:feedforward-tracking:complete"
  (title := "Feedforward tracking: solutions exist for all time")
  (statement := /-- Under the assumptions of \cref{ctds:eq:feedforward-dynamics:continuous}, the
    dynamics with feedforward prediction are forward complete from every initial state at time
    $0$ (\cref{def:continuousSystem-isForwardCompleteOn}): every trajectory on a segment
    $[0, t_1]$ agrees there with a trajectory on $[0, \infty)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.14. -/)
  (proof := /-- The vector field is continuous on $[0, \infty) \times E$
    (\cref{ctds:eq:feedforward-dynamics:continuous}), and continuation from an a priori bound
    (\cref{thm:continuousSystem-isForwardCompleteOn-of-forall-mapsTo-isCompact}) reduces the
    claim to a bound on every segment from $x_0$ up to a horizon $T$.  Let $x$ be a trajectory on
    $[0, t_1]$, $t_1 \le T$, with $x(0) = x_0$.  By the lower bound property
    (\cref{lem:mul-norm-sub-le-norm-sub-of-oneSidedLipschitz-le}) of $F(\cdot, u(t))$ and
    \cref{ctds:thm:feedforward-tracking:ii},
    \[ c \|x(t) - x_0\| \le \|F(x(t), u(t)) - F(x_0, u(t))\|
      \le \|F(x_0, u(0))\| + \max_{0 \le \tau \le T} \|F(x_0, u(\tau))\|, \]
    the maximum being finite since $\tau \mapsto F(x_0, u(\tau))$ is continuous.  So $x$ stays
    in a closed ball, compact in the finite-dimensional $E$. -/)]
theorem isForwardCompleteOn_of_feedforward
    (hF : ∀ t ≥ 0, ∀ z, s.F t z () =
      F z (u t) - (fderiv ℝ (fun y => F y (u t)) z).inverse (fderiv ℝ (F z) (u t) (u' t)))
    (hW : IsOpen W)
    (hW𝒰 : univ ×ˢ 𝒰 ⊆ W)
    (hFW : ContDiffOn ℝ 1 (Function.uncurry F) W)
    (hosL : ∀ v ∈ 𝒰, osL (fun z => F z v) ≤ ((-c : ℝ) : EReal))
    (hc : 0 < c)
    (hu : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (u' t) (Ici 0) t)
    (hu' : ContinuousOn u' (Ici 0))
    (hu𝒰 : MapsTo u (Ici 0) 𝒰) :
    s.IsForwardCompleteOn (fun _ => ()) 0 univ := by
  have hc' : (0 : ℝ) < c := hc
  -- continuation from an a priori bound: up to a horizon `T`, trajectories from `x₀` stay in
  -- the ball of radius `(‖F(x₀, u(0))‖ + M) / c`, `M` a bound of `‖F(x₀, u(τ))‖` on `[0, T]`
  refine isForwardCompleteOn_of_forall_mapsTo_isCompact
    (continuousOn_vectorField_of_feedforward hF hW hW𝒰 hFW hosL hc hu hu' hu𝒰) fun x₀ _ T => ?_
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (f := fun τ => F x₀ (u τ)) ((hFW.continuousOn.comp (continuousOn_const.prodMk
      fun t ht => (hu t ht).continuousWithinAt) fun τ hτ => hW𝒰 ⟨mem_univ _, hu𝒰 hτ⟩).mono
        Icc_subset_Ici_self)
  refine ⟨Metric.closedBall x₀ ((‖F x₀ (u 0)‖ + M) / c), isCompact_closedBall _ _,
    fun t₁ ht₁T x hx hx₀ t ht => ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm, le_div_iff₀ hc']
  -- the lower bound property of `F(·, u(t))`: `c ‖x(t) - x₀‖ ≤ ‖F(x(t), u(t)) - F(x₀, u(t))‖`
  have hlow : c * ‖x t - x₀‖ ≤ ‖F (x t) (u t) - F x₀ (u t)‖ :=
    mul_norm_sub_le_norm_sub_of_oneSidedLipschitz_le (hosL _ (hu𝒰 ht.1)) (mem_univ _)
      (mem_univ _)
  -- the residual decay: `‖F(x(t), u(t))‖ ≤ e^{-ct} ‖F(x₀, u(0))‖ ≤ ‖F(x₀, u(0))‖`
  have hres := hx.norm_residual_le_exp_of_feedforward hF hW hW𝒰 hFW hosL hc hu hu' hu𝒰 t ht
  rw [hx₀] at hres
  have hexp : Real.exp (-c * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht.1])
  have hMt := hM t ⟨ht.1, ht.2.trans ht₁T⟩
  calc ‖x t - x₀‖ * c = c * ‖x t - x₀‖ := mul_comm _ _
    _ ≤ ‖F (x t) (u t)‖ + ‖F x₀ (u t)‖ := hlow.trans (norm_sub_le _ _)
    _ ≤ ‖F x₀ (u 0)‖ + M := by nlinarith [norm_nonneg (F x₀ (u 0))]

end Feedforward

end ContinuousSystem

namespace DiscreteSystem

/-! ## Discrete time -/

variable {E U Y : Type*} [MetricSpace E] [MetricSpace U] {s : DiscreteSystem E U Y}
  {T : E → U → E} {𝒰 : Set U} {xstar : U → E} {ρ : ℝ≥0} {u : ℕ → U} {x : ℕ → E}

/-- **The tracking recursion**: for the iteration `x(k+1) = T(x(k), u(k))` with `T(·, v)`
`ρ`-Lipschitz and fixing `x⋆(v)` for `v ∈ 𝒰`, and the fixed-point map `L⋆`-Lipschitz on `𝒰`,
`d(x(k+1), x⋆(u(k+1))) ≤ ρ d(x(k), x⋆(u(k))) + L⋆ d(u(k+1), u(k))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.24 (ii). -/
@[blueprint "ctds:thm:discrete-tracking:ii:recursion"
  (title := "Fixed-point tracking: the tracking recursion")
  (statement := /-- Consider the iteration $x(k+1) = T(x(k), u(k))$ with parameter sequence
    $u : \mathbb{N} \to \mathcal{U}$, where, for each $v \in \mathcal{U}$, $T(\cdot, v)$ is
    $\rho$-Lipschitz with fixed point $x^\star(v)$, and let the fixed-point map $x^\star$ be
    Lipschitz on $\mathcal{U}$ with constant $L^\star$.  Each trajectory $x$
    (\cref{def:discreteSystem-isTrajectory}) satisfies, for all $k \in \mathbb{N}$,
    \[ d\bigl(x(k+1), x^\star(u(k+1))\bigr) \le \rho\, d\bigl(x(k), x^\star(u(k))\bigr)
      + L^\star\, d\bigl(u(k+1), u(k)\bigr). \]
    If moreover $T(x, \cdot)$ is $\ell$-Lipschitz on $\mathcal{U}$ for every $x$ and $\rho < 1$,
    the Parametrized Contraction Theorem (\cref{ctds:thm:parametrized-contraction:ii}) gives
    $L^\star = \ell/(1 - \rho)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.24 (ii). -/)
  (proof := /-- With $e(k) = d(x(k), x^\star(u(k)))$ and the fixed point condition
    $x^\star(u(k)) = T(x^\star(u(k)), u(k))$,
    $e(k+1) \le d(T(x(k), u(k)), T(x^\star(u(k)), u(k))) + d(x^\star(u(k)), x^\star(u(k+1)))
    \le \rho\, e(k) + L^\star d(u(k+1), u(k))$. -/)]
theorem IsTrajectory.dist_fixedPoint_succ_le {Lstar : ℝ≥0}
    (hF : ∀ k z v, s.F k z v = T z v)
    (hρ : ∀ v ∈ 𝒰, LipschitzWith ρ (fun z => T z v))
    (hxstar : ∀ v ∈ 𝒰, T (xstar v) v = xstar v)
    (hLstar : LipschitzOnWith Lstar xstar 𝒰)
    (hu : ∀ k, u k ∈ 𝒰)
    (hx : s.IsTrajectory u x)
    (k : ℕ) :
    dist (x (k + 1)) (xstar (u (k + 1))) ≤
      ρ * dist (x k) (xstar (u k)) + Lstar * dist (u (k + 1)) (u k) := by
  rw [hx k, vectorField_apply, hF]
  calc dist (T (x k) (u k)) (xstar (u (k + 1)))
      ≤ dist (T (x k) (u k)) (T (xstar (u k)) (u k)) + dist (xstar (u k)) (xstar (u (k + 1))) := by
        rw [hxstar (u k) (hu k)]
        exact dist_triangle _ _ _
    _ ≤ ρ * dist (x k) (xstar (u k)) + Lstar * dist (u (k + 1)) (u k) := by
        rw [dist_comm (u (k + 1))]
        exact add_le_add ((hρ (u k) (hu k)).dist_le_mul _ _)
          (hLstar.dist_le_mul _ (hu k) _ (hu (k + 1)))

/-- **The tracking error bound**: under the hypotheses of the tracking recursion,
`d(x(k), x⋆(u(k))) ≤ ρ^k d(x(0), x⋆(u(0))) + L⋆ ∑_{j<k} ρ^{k-1-j} d(u(j+1), u(j))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.24 (ii). -/
@[blueprint "ctds:thm:discrete-tracking:ii:sum"
  (title := "Fixed-point tracking: the tracking error bound")
  (statement := /-- Under the assumptions of \cref{ctds:thm:discrete-tracking:ii:recursion},
    each trajectory $x$ satisfies, for all $k \in \mathbb{N}$,
    \[ d\bigl(x(k), x^\star(u(k))\bigr) \le \rho^k\, d\bigl(x(0), x^\star(u(0))\bigr)
      + L^\star \sum_{j=0}^{k-1} \rho^{k-1-j}\, d\bigl(u(j+1), u(j)\bigr). \]
    With $L^\star = \ell/(1 - \rho)$ this is the bound with the factor $\ell/(1 - \rho)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.24 (ii). -/)
  (proof := /-- Iterate the recursion \cref{ctds:thm:discrete-tracking:ii:recursion}: the
    discrete Gr\"onwall inequality at the constant rate $\rho$. -/)]
theorem IsTrajectory.dist_fixedPoint_le_pow_sum {Lstar : ℝ≥0}
    (hF : ∀ k z v, s.F k z v = T z v)
    (hρ : ∀ v ∈ 𝒰, LipschitzWith ρ (fun z => T z v))
    (hxstar : ∀ v ∈ 𝒰, T (xstar v) v = xstar v)
    (hLstar : LipschitzOnWith Lstar xstar 𝒰)
    (hu : ∀ k, u k ∈ 𝒰)
    (hx : s.IsTrajectory u x)
    (k : ℕ) :
    dist (x k) (xstar (u k)) ≤ ρ ^ k * dist (x 0) (xstar (u 0)) +
      Lstar * ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * dist (u (j + 1)) (u j) := by
  -- the discrete Grönwall trajectory bound at the constant rate `ρ`, fed by the tracking recursion
  refine (discrete_gronwall_pow_sum (p := fun k => dist (x k) (xstar (u k)))
    (q := fun k => Lstar * dist (u (k + 1)) (u k)) ρ.coe_nonneg
    fun n _ => hx.dist_fixedPoint_succ_le hF hρ hxstar hLstar hu n).trans_eq ?_
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The asymptotic tracking error**: under the hypotheses of the tracking recursion, with
`ρ < 1` and `d(u(k+1), u(k))` bounded,
`limsup d(x(k), x⋆(u(k))) ≤ L⋆ / (1 - ρ) limsup d(u(k+1), u(k))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.24 (ii). -/
@[blueprint "ctds:thm:discrete-tracking:ii:limsup"
  (title := "Fixed-point tracking: the asymptotic tracking error")
  (statement := /-- Under the assumptions of \cref{ctds:thm:discrete-tracking:ii:recursion}, with
    $\rho < 1$ and $d(u(k+1), u(k))$ bounded above, each trajectory $x$ satisfies
    \[ \limsup_{k \to +\infty} d\bigl(x(k), x^\star(u(k))\bigr) \le \frac{L^\star}{1 - \rho}
      \limsup_{k \to +\infty} d\bigl(u(k+1), u(k)\bigr). \]
    With $L^\star = \ell/(1 - \rho)$ this is the bound with the factor $\ell/(1 - \rho)^2$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.24 (ii). -/)
  (proof := /-- The recursion \cref{ctds:thm:discrete-tracking:ii:recursion} with forcing
    $L^\star d(u(k+1), u(k))$ and the asymptotic bound for a contracting scalar recursion
    (\cref{ctds:rem:discrete-time-bounds-sequences:limsup}). -/)]
theorem IsTrajectory.limsup_dist_fixedPoint_le {Lstar : ℝ≥0}
    (hF : ∀ k z v, s.F k z v = T z v)
    (hρ : ∀ v ∈ 𝒰, LipschitzWith ρ (fun z => T z v))
    (hρ_lt : ρ < 1)
    (hxstar : ∀ v ∈ 𝒰, T (xstar v) v = xstar v)
    (hLstar : LipschitzOnWith Lstar xstar 𝒰)
    (hu : ∀ k, u k ∈ 𝒰)
    (hΔu : IsBoundedUnder (· ≤ ·) atTop (fun k => dist (u (k + 1)) (u k)))
    (hx : s.IsTrajectory u x) :
    limsup (fun k => dist (x k) (xstar (u k))) atTop ≤
      Lstar / (1 - ρ) * limsup (fun k => dist (u (k + 1)) (u k)) atTop := by
  -- multiplication by `L⋆` commutes with `limsup`
  have hmono : Monotone fun t : ℝ => Lstar * t := fun _ _ h =>
    mul_le_mul_of_nonneg_left h Lstar.coe_nonneg
  have hmap : (Lstar : ℝ) * limsup (fun k => dist (u (k + 1)) (u k)) atTop =
      limsup (fun k => Lstar * dist (u (k + 1)) (u k)) atTop :=
    hmono.map_limsup_of_continuousAt _ (continuous_const_mul _).continuousAt hΔu
      (isCoboundedUnder_le_of_le atTop fun _ => dist_nonneg)
  calc limsup (fun k => dist (x k) (xstar (u k))) atTop
      ≤ limsup (fun k => Lstar * dist (u (k + 1)) (u k)) atTop / (1 - ρ) :=
        discrete_gronwall_limsup (fun _ => dist_nonneg)
          (fun _ => mul_nonneg Lstar.coe_nonneg dist_nonneg) (hmono.isBoundedUnder_le_comp hΔu)
          ⟨ρ.coe_nonneg, by exact_mod_cast hρ_lt⟩
          (hx.dist_fixedPoint_succ_le hF hρ hxstar hLstar hu)
    _ = Lstar / (1 - ρ) * limsup (fun k => dist (u (k + 1)) (u k)) atTop := by
        rw [← hmap]
        ring

/-- The residual recursion: the residual `v(k) = d(T(x(k), u(k)), x(k))` satisfies
`v(k+1) ≤ ρ v(k) + ℓ d(u(k+1), u(k))`. -/
private lemma IsTrajectory.dist_residual_succ_le {ℓ : ℝ≥0}
    (hF : ∀ k z v, s.F k z v = T z v)
    (hρ : ∀ v ∈ 𝒰, LipschitzWith ρ (fun z => T z v))
    (hℓ : ∀ z, LipschitzOnWith ℓ (T z) 𝒰)
    (hu : ∀ k, u k ∈ 𝒰)
    (hx : s.IsTrajectory u x)
    (k : ℕ) :
    dist (T (x (k + 1)) (u (k + 1))) (x (k + 1)) ≤
      ρ * dist (T (x k) (u k)) (x k) + ℓ * dist (u (k + 1)) (u k) := by
  have hxT : x (k + 1) = T (x k) (u k) := by rw [hx k, vectorField_apply, hF]
  -- the triangle inequality through `T(x(k+1), u(k))`, then (B2) and (D1)
  calc dist (T (x (k + 1)) (u (k + 1))) (x (k + 1))
      ≤ dist (T (x (k + 1)) (u (k + 1))) (T (x (k + 1)) (u k)) +
          dist (T (x (k + 1)) (u k)) (T (x k) (u k)) := by
        rw [← hxT]
        exact dist_triangle _ _ _
    _ ≤ ℓ * dist (u (k + 1)) (u k) + ρ * dist (x (k + 1)) (x k) :=
        add_le_add ((hℓ _).dist_le_mul _ (hu _) _ (hu _)) ((hρ _ (hu k)).dist_le_mul _ _)
    _ = ρ * dist (T (x k) (u k)) (x k) + ℓ * dist (u (k + 1)) (u k) := by
        rw [hxT]
        ring

/-- **The residual bound**: for the iteration `x(k+1) = T(x(k), u(k))` with `T(·, v)`
`ρ`-Lipschitz for `v ∈ 𝒰` and `T(z, ·)` `ℓ`-Lipschitz on `𝒰`, the residual satisfies
`d(T(x(k), u(k)), x(k)) ≤ ρ^k d(T(x(0), u(0)), x(0)) + ℓ ∑_{j<k} ρ^{k-1-j} d(u(j+1), u(j))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.24 (iii). -/
@[blueprint "ctds:thm:discrete-tracking:iii:sum"
  (title := "Fixed-point tracking: the residual bound")
  (statement := /-- Consider the iteration $x(k+1) = T(x(k), u(k))$ with parameter sequence
    $u : \mathbb{N} \to \mathcal{U}$, where $T(\cdot, v)$ is $\rho$-Lipschitz for every
    $v \in \mathcal{U}$ and $T(z, \cdot)$ is $\ell$-Lipschitz on $\mathcal{U}$ for every state
    $z$.  Each trajectory $x$ (\cref{def:discreteSystem-isTrajectory}) satisfies, for all
    $k \in \mathbb{N}$,
    \[ d\bigl(T(x(k), u(k)), x(k)\bigr) \le \rho^k\, d\bigl(T(x(0), u(0)), x(0)\bigr)
      + \ell \sum_{j=0}^{k-1} \rho^{k-1-j}\, d\bigl(u(j+1), u(j)\bigr). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.24 (iii). -/)
  (proof := /-- With the residual $v(k) = d(T(x(k), u(k)), x(k)) = d(x(k+1), x(k))$,
    $v(k+1) \le d(T(x(k+1), u(k+1)), T(x(k+1), u(k))) + d(T(x(k+1), u(k)), T(x(k), u(k)))
    \le \ell\, d(u(k+1), u(k)) + \rho\, v(k)$; iterate (the discrete Gr\"onwall inequality at
    the constant rate $\rho$). -/)]
theorem IsTrajectory.dist_residual_le_pow_sum {ℓ : ℝ≥0}
    (hF : ∀ k z v, s.F k z v = T z v)
    (hρ : ∀ v ∈ 𝒰, LipschitzWith ρ (fun z => T z v))
    (hℓ : ∀ z, LipschitzOnWith ℓ (T z) 𝒰)
    (hu : ∀ k, u k ∈ 𝒰)
    (hx : s.IsTrajectory u x)
    (k : ℕ) :
    dist (T (x k) (u k)) (x k) ≤ ρ ^ k * dist (T (x 0) (u 0)) (x 0) +
      ℓ * ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * dist (u (j + 1)) (u j) := by
  -- the residual recursion, iterated: the discrete Grönwall trajectory bound at the constant
  -- rate `ρ`
  refine (discrete_gronwall_pow_sum (p := fun k => dist (T (x k) (u k)) (x k))
    (q := fun k => ℓ * dist (u (k + 1)) (u k)) ρ.coe_nonneg
    fun n _ => hx.dist_residual_succ_le hF hρ hℓ hu n).trans_eq ?_
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The asymptotic residual**: under the hypotheses of the residual bound, with `ρ < 1` and
`d(u(k+1), u(k))` bounded,
`limsup d(T(x(k), u(k)), x(k)) ≤ ℓ / (1 - ρ) limsup d(u(k+1), u(k))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.24 (iii). -/
@[blueprint "ctds:thm:discrete-tracking:iii:limsup"
  (title := "Fixed-point tracking: the asymptotic residual")
  (statement := /-- Under the assumptions of \cref{ctds:thm:discrete-tracking:iii:sum}, with
    $\rho < 1$ and $d(u(k+1), u(k))$ bounded above, each trajectory $x$ satisfies
    \[ \limsup_{k \to +\infty} d\bigl(T(x(k), u(k)), x(k)\bigr) \le \frac{\ell}{1 - \rho}
      \limsup_{k \to +\infty} d\bigl(u(k+1), u(k)\bigr). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.24 (iii). -/)
  (proof := /-- The residual recursion of \cref{ctds:thm:discrete-tracking:iii:sum} with forcing
    $\ell\, d(u(k+1), u(k))$ and the asymptotic bound for a contracting scalar recursion
    (\cref{ctds:rem:discrete-time-bounds-sequences:limsup}). -/)]
theorem IsTrajectory.limsup_dist_residual_le {ℓ : ℝ≥0}
    (hF : ∀ k z v, s.F k z v = T z v)
    (hρ : ∀ v ∈ 𝒰, LipschitzWith ρ (fun z => T z v))
    (hρ_lt : ρ < 1)
    (hℓ : ∀ z, LipschitzOnWith ℓ (T z) 𝒰)
    (hu : ∀ k, u k ∈ 𝒰)
    (hΔu : IsBoundedUnder (· ≤ ·) atTop (fun k => dist (u (k + 1)) (u k)))
    (hx : s.IsTrajectory u x) :
    limsup (fun k => dist (T (x k) (u k)) (x k)) atTop ≤
      ℓ / (1 - ρ) * limsup (fun k => dist (u (k + 1)) (u k)) atTop := by
  -- multiplication by `ℓ` commutes with `limsup`
  have hmono : Monotone fun t : ℝ => ℓ * t := fun _ _ h =>
    mul_le_mul_of_nonneg_left h ℓ.coe_nonneg
  have hmap : (ℓ : ℝ) * limsup (fun k => dist (u (k + 1)) (u k)) atTop =
      limsup (fun k => ℓ * dist (u (k + 1)) (u k)) atTop :=
    hmono.map_limsup_of_continuousAt _ (continuous_const_mul _).continuousAt hΔu
      (isCoboundedUnder_le_of_le atTop fun _ => dist_nonneg)
  calc limsup (fun k => dist (T (x k) (u k)) (x k)) atTop
      ≤ limsup (fun k => ℓ * dist (u (k + 1)) (u k)) atTop / (1 - ρ) :=
        discrete_gronwall_limsup (fun _ => dist_nonneg)
          (fun _ => mul_nonneg ℓ.coe_nonneg dist_nonneg) (hmono.isBoundedUnder_le_comp hΔu)
          ⟨ρ.coe_nonneg, by exact_mod_cast hρ_lt⟩ (hx.dist_residual_succ_le hF hρ hℓ hu)
    _ = ℓ / (1 - ρ) * limsup (fun k => dist (u (k + 1)) (u k)) atTop := by
        rw [← hmap]
        ring

end DiscreteSystem
