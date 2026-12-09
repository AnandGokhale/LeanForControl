/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import LeanForControl.Contraction.Systems.Defs
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Dynamics.FixedPoints.Basic
public import Architect
import LeanForControl.ODEs.GronwallBellman
import LeanForControl.ODEs.ComparisonLemma
import LeanForControl.Contraction.Systems.ContractionBound
import LeanForControl.Contraction.Properties.Equilibrium

/-!
# Robustness of contracting systems to unmodeled dynamics

A perturbation that is small in a Lipschitz sense keeps a strongly contracting system strongly
contracting, and moves its trajectories, equilibria and periodic solutions by an amount
proportional to its size.

## Continuous time

For a nominal system `ẋ = F(t, x)` and a perturbed system `ẋ = F(t, x) + G(t, x)`, written as two
systems `s`, `s'` with `F'(t, x, u(t)) = F(t, x, u(t)) + G(t, x)`:

* `ContinuousSystem.IsInfinitesimallyContractingOn.of_perturbation` — `osL(G_t) ≤ b_G` gives
  rate `c - b_G`;
* `ContinuousSystem.IsTrajectoryOn.norm_sub_le_of_perturbation` — nominal versus perturbed
  trajectories, when `‖G(t, x(t))‖ ≤ ε₀ + ε₁ ‖x(t) - x̂(t)‖`, for as long as both stay in a set on
  which the nominal field is contracting;
  `ContinuousSystem.isForwardCompleteOn_of_perturbation` — the perturbed solutions then exist for
  all time; `ContinuousSystem.isForwardCompleteOn_of_norm_perturbation_le`,
  `ContinuousSystem.isForwardCompleteOn_of_lipschitzWith_perturbation` — a bounded, or a
  Lipschitz, perturbation gives this from every state;
* `norm_sub_le_of_add_apply_eq_zero` — the shift of the equilibrium under a time-invariant
  perturbation;
* `ContinuousSystem.IsTrajectoryOn.norm_sub_le_of_periodic_perturbation` — the distance of the
  periodic solution under a periodic perturbation from the nominal equilibrium;
* `logNorm_add_le_logNorm_iff` — a linear perturbation `B` worsens the log norm of no matrix
  exactly when `μ(B) ≤ 0`.

## Discrete time

For a nominal system `x⁺ = T_k(x)` with `Lip(T_k) ≤ ρ` and a perturbed system
`x⁺ = T_k(x) + G_k(x)`, written as two systems `s`, `s'` with
`F'(k, x, u(k)) = F(k, x, u(k)) + G(k, x)`:

* `DiscreteSystem.IsContractingOn.of_perturbation` — `Lip(G_k) ≤ ℓ_G` gives factor `ρ + ℓ_G`;
* `DiscreteSystem.IsTrajectory.norm_sub_le_of_perturbation` — nominal versus perturbed
  trajectories, when `‖G_k(x(k))‖ ≤ ε₀ + ε₁ ‖x(k) - x̂(k)‖`;
* `LipschitzWith.norm_sub_le_of_isFixedPt_add` — the shift of the fixed point under a
  time-invariant perturbation;
* `DiscreteSystem.IsTrajectory.norm_sub_le_of_periodic_perturbation` — the distance of the
  periodic solution under a periodic perturbation from the nominal fixed point.
-/

@[expose] public section

open Set Function

open scoped NNReal LogNorm

/-! ## Continuous time -/

namespace ContinuousSystem

variable {E U Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {s s' : ContinuousSystem E U Y} {u : ℝ → U} {G : ℝ → E → E} {C : Set E} {c bG : ℝ}

omit [CompleteSpace E] in
/-- Subadditivity of `osL`: `osL(F) ≤ -c` and `osL(G) ≤ b_G` on `C` give
`osL(F + G) ≤ -(c - b_G)` on `C`. -/
private lemma oneSidedLipschitz_add_le_neg_sub {F G : E → E} {C : Set E} {c bG : ℝ}
    (hF : osL F on C ≤ ((-c : ℝ) : EReal))
    (hG : osL G on C ≤ (bG : EReal)) :
    osL (F + G) on C ≤ ((-(c - bG) : ℝ) : EReal) :=
  (RegularPairing.ofNorm E).oneSidedLipschitz_add_le.trans
    ((add_le_add hF hG).trans_eq (by rw [← EReal.coe_add]; congr 1; ring))

omit [CompleteSpace E] in
/-- **Contractivity under perturbations**: if the nominal system is infinitesimally contracting
with rate `c` on `C` and the perturbed system adds to its vector field maps `G_t` with
`osL(G_t) ≤ b_G` on `C`, the perturbed system is infinitesimally contracting with rate `c - b_G` on
`C`; strongly contracting when `b_G < c`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.10 (i). -/
@[blueprint "ctds:thm:robustness-contracting:i"
  (title := "Contractivity under perturbations")
  (statement := /-- Consider the nominal system $\dot x = F(t, x)$ and the perturbed system
    $\dot x = F(t, x) + G(t, x)$, where $F(t, \cdot)$ is the vector field of the nominal system
    (\cref{def:continuousSystem-vectorField}) and the $G(t, \cdot)$ map the state space into
    itself.  If the nominal system is infinitesimally contracting with rate $c$ on $C$
    (\cref{def:continuousSystem-isInfinitesimallyContractingOn}) and
    $\operatorname{osL}\bigl(G(t, \cdot)\bigr) \le b_G$ on $C$ (\cref{def:oneSidedLipschitz}) for
    all $t$, then the perturbed system is infinitesimally contracting with rate $c - b_G$ on $C$;
    strongly infinitesimally contracting when $b_G < c$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.10 (i). -/)
  (proof := /-- Subadditivity of the one-sided Lipschitz constant (\cref{ctds:eq:osLip:subadd})
    gives, for almost every $t$,
    $\operatorname{osL}\bigl(F(t, \cdot) + G(t, \cdot)\bigr) \le
    \operatorname{osL}\bigl(F(t, \cdot)\bigr) + \operatorname{osL}\bigl(G(t, \cdot)\bigr)
    \le -c + b_G$. -/)]
theorem IsInfinitesimallyContractingOn.of_perturbation
    (hs' : ∀ t x, s'.vectorField u t x = s.vectorField u t x + G t x)
    (hs : s.IsInfinitesimallyContractingOn u C c)
    (hG : ∀ t, osL (G t) on C ≤ (bG : EReal)) :
    s'.IsInfinitesimallyContractingOn u C (c - bG) := by
  -- subadditivity of `osL`: `osL(F_t + G_t) ≤ osL(F_t) + osL(G_t) ≤ -c + b_G`
  filter_upwards [hs] with t ht
  rw [show s'.vectorField u t = s.vectorField u t + G t from funext (hs' t)]
  exact oneSidedLipschitz_add_le_neg_sub ht (hG t)

/-- **Nominal versus perturbed trajectories**: if the nominal field and the perturbation `G` are
continuous on `[0, ∞) × C`, `osL(F_t) ≤ -c` on `C` for `t ≥ 0`, and a perturbed
trajectory `x` and a nominal one `x̂` with values in `C` satisfy
`‖G(t, x(t))‖ ≤ ε₀ + ε₁ ‖x(t) - x̂(t)‖` with `ε₁ < c`, then
`‖x(t) - x̂(t)‖ ≤ e^{-(c-ε₁)(t-t₀)} ‖x(t₀) - x̂(t₀)‖ + ε₀ / (c - ε₁) (1 - e^{-(c-ε₁)(t-t₀)})`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.10 (ii). -/
@[blueprint "ctds:thm:robustness-contracting:ii"
  (title := "Nominal versus perturbed trajectories")
  (statement := /-- In the setting of \cref{ctds:thm:robustness-contracting:i}, let
    $(t, z) \mapsto F(t, z)$ and $G$ be continuous on $[0, \infty) \times C$, with
    $\operatorname{osL}\bigl(F(t, \cdot)\bigr) \le -c$ on $C$ (\cref{def:oneSidedLipschitz}) for
    all $t \ge 0$.  Let $0 \le t_0$, let $\hat x$ be a trajectory of the nominal system and $x$
    one of the perturbed system on $[t_0, t_1]$ (\cref{def:continuousSystem-isTrajectoryOn}),
    both with values in $C$, such that
    \[ \|G(t, x(t))\| \le \varepsilon_0 + \varepsilon_1 \|x(t) - \hat x(t)\|,
      \qquad t \in [t_0, t_1], \]
    with $\varepsilon_1 < c$.  Then, for all $t \in [t_0, t_1]$,
    \[ \|x(t) - \hat x(t)\| \le e^{-(c - \varepsilon_1)(t - t_0)} \|x(t_0) - \hat x(t_0)\|
      + \frac{\varepsilon_0}{c - \varepsilon_1}\bigl(1 - e^{-(c - \varepsilon_1)(t - t_0)}\bigr).
    \]
    For $C = E$ this is the estimate along every perturbed solution; for a smaller $C$ it holds
    for as long as both trajectories remain in $C$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.10 (ii). -/)
  (proof := /-- The system $\dot z = F(t, z) + w$, with input $w \in E$, satisfies the
    assumptions (B1), (B2) of \cref{ctds:thm:ISS-contracting} at the states of $C$, with rate
    $c$ and Lipschitz constant $\ell = 1$.  On $[t_0, t_1]$, $x$ is its trajectory under the
    continuous input $w(t) = G(t, x(t))$ and $\hat x$ its trajectory under the input $0$.  The
    differential inequality of \cref{ctds:thm:ISS-contracting}, whose proof uses the one-sided
    Lipschitz bound only at the pairs $x(t)$, $\hat x(t)$, both in $C$, gives for
    $m(t) = \|x(t) - \hat x(t)\|$
    \[ D^{+} m(t) \le -c\, m(t) + \|G(t, x(t))\| \le -(c - \varepsilon_1)\, m(t) + \varepsilon_0,
      \qquad t \in [t_0, t_1), \]
    and the Gr\"onwall--Bellman Comparison Lemma (\cref{ctds:ex:comparison-lemma:i}) gives the
    estimate on $[t_0, t_1)$, and at $t_1$ by continuity. -/)]
theorem IsTrajectoryOn.norm_sub_le_of_perturbation {x xhat : ℝ → E} {t₀ t₁ ε₀ ε₁ : ℝ}
    (hs' : ∀ t x, s'.vectorField u t x = s.vectorField u t x + G t x)
    (hF : ContinuousOn (uncurry (s.vectorField u)) (Ici 0 ×ˢ C))
    (hG : ContinuousOn (uncurry G) (Ici 0 ×ˢ C))
    (hosL : ∀ t ≥ 0, osL (s.vectorField u t) on C ≤ ((-c : ℝ) : EReal))
    (ht₀ : 0 ≤ t₀)
    (hx : s'.IsTrajectoryOn u x (Icc t₀ t₁))
    (hxhat : s.IsTrajectoryOn u xhat (Icc t₀ t₁))
    (hxC : MapsTo x (Icc t₀ t₁) C)
    (hxhatC : MapsTo xhat (Icc t₀ t₁) C)
    (hε₁ : ε₁ < c)
    (hGx : ∀ t ∈ Icc t₀ t₁, ‖G t (x t)‖ ≤ ε₀ + ε₁ * ‖x t - xhat t‖) :
    ∀ t ∈ Icc t₀ t₁, ‖x t - xhat t‖ ≤ Real.exp (-(c - ε₁) * (t - t₀)) * ‖x t₀ - xhat t₀‖ +
      ε₀ / (c - ε₁) * (1 - Real.exp (-(c - ε₁) * (t - t₀))) := by
  -- the fields are continuous along `x` and `x̂`, so both are classical solutions
  have hcx : IsIntegralCurveOn x (s'.vectorField u) (Icc t₀ t₁) :=
    hx.isIntegralCurveOn ordConnected_Icc (((hF.add hG).comp (continuousOn_id.prodMk
      (hx.continuousOn ordConnected_Icc)) fun _ hr => ⟨ht₀.trans hr.1, hxC hr⟩).congr
        fun r _ => hs' r (x r))
  have hcxhat : IsIntegralCurveOn xhat (s.vectorField u) (Icc t₀ t₁) :=
    hxhat.isIntegralCurveOn ordConnected_Icc (hF.comp (continuousOn_id.prodMk
      (hxhat.continuousOn ordConnected_Icc)) fun _ hr => ⟨ht₀.trans hr.1, hxhatC hr⟩)
  -- `D⁺‖x - x̂‖ ≤ -c ‖x - x̂‖ + ‖G(t, x(t))‖ ≤ -(c - ε₁) ‖x - x̂‖ + ε₀` on `[t₀, t₁)`
  have hD : ∀ t ∈ Ico t₀ t₁, D⁺ (fun r => ‖x r - xhat r‖) t ≤
      ((-(c - ε₁) * ‖x t - xhat t‖ + ε₀ : ℝ) : EReal) := by
    intro t ht
    have hδ := (hasDerivWithinAt_Ici_of_isIntegralCurveOn hcx t ht).sub
      (hasDerivWithinAt_Ici_of_isIntegralCurveOn hcxhat t ht)
    have hGt := hGx t (Ico_subset_Icc_self ht)
    rcases eq_or_ne (x t) (xhat t) with hxy | hxy
    · -- where `x(t) = x̂(t)`, the right derivative of `x - x̂` is `G(t, x(t))`
      have hDt := diniDerivRight_le_norm_of_hasDerivWithinAt hδ (f := fun r => ‖x r - xhat r‖)
        fun r => norm_sub_norm_le _ _
      rw [hs', hxy, add_sub_cancel_left] at hDt
      rw [hxy, sub_self, norm_zero] at hGt ⊢
      exact hDt.trans (EReal.coe_le_coe_iff.2 (by linarith))
    · -- elsewhere, `‖x - x̂‖ D⁺‖x - x̂‖ = ⟦F(t, x) - F(t, x̂) + G(t, x); x - x̂⟧`
      have hle : (‖x t - xhat t‖ : EReal) * D⁺ (fun r => ‖x r - xhat r‖) t ≤
          ((-(c - ε₁) * ‖x t - xhat t‖ ^ 2 + ε₀ * ‖x t - xhat t‖ : ℝ) : EReal) := by
        refine (RegularPairing.norm_mul_diniDerivRight_norm_eq
          (hδ.mono Ioi_subset_Ici_self)).trans_le (EReal.coe_le_coe_iff.2 ?_)
        rw [hs', add_sub_right_comm, Pi.sub_apply]
        -- subadditivity of the pairing, the one-sided Lipschitz bound and Cauchy–Schwarz
        have hadd := (RegularPairing.ofNorm E).add_left_le
          (s.vectorField u t (x t) - s.vectorField u t (xhat t)) (G t (x t)) (x t - xhat t)
        have hosLt := (oneSidedLipschitz_le_iff (-c)).1 (hosL t (ht₀.trans ht.1)) _
          (hxC (Ico_subset_Icc_self ht)) _ (hxhatC (Ico_subset_Icc_self ht))
        have hCS := (RegularPairing.ofNorm E).le_norm_mul_norm (G t (x t)) (x t - xhat t)
        nlinarith [mul_le_mul_of_nonneg_right hGt (norm_nonneg (x t - xhat t))]
      -- divide by `‖x(t) - x̂(t)‖ > 0`
      have hpos : 0 < ‖x t - xhat t‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
      rw [mul_comm, ← EReal.le_div_iff_mul_le (by exact_mod_cast hpos) (EReal.coe_ne_top _),
        ← EReal.coe_div] at hle
      rwa [show (-(c - ε₁) * ‖x t - xhat t‖ ^ 2 + ε₀ * ‖x t - xhat t‖) / ‖x t - xhat t‖ =
        -(c - ε₁) * ‖x t - xhat t‖ + ε₀ by field_simp] at hle
  have hm : ContinuousOn (fun r => ‖x r - xhat r‖) (Icc t₀ t₁) :=
    ((hx.continuousOn ordConnected_Icc).sub (hxhat.continuousOn ordConnected_Icc)).norm
  -- the Grönwall–Bellman Comparison Lemma with the constant rate `-(c - ε₁)` and forcing `ε₀`
  have hIco : ∀ t ∈ Ico t₀ t₁, ‖x t - xhat t‖ ≤ Real.exp (-(c - ε₁) * (t - t₀)) *
      ‖x t₀ - xhat t₀‖ + ε₀ / (c - ε₁) * (1 - Real.exp (-(c - ε₁) * (t - t₀))) := by
    intro t ht
    have hcmp := gronwall_bellman_comparison (a := fun _ => -(c - ε₁)) (b := fun _ => ε₀)
      continuousOn_const continuousOn_const (hm.mono Ico_subset_Icc_self) hD t ht
    -- `∫_{t₀}^t e^{-(c - ε₁)(t - τ)} ε₀ dτ = ε₀ / (c - ε₁) (1 - e^{-(c - ε₁)(t - t₀)})`
    have hprim (τ : ℝ) : HasDerivAt (fun τ => ε₀ / (c - ε₁) * Real.exp (-(c - ε₁) * (t - τ)))
        (Real.exp ((t - τ) * -(c - ε₁)) * ε₀) τ := by
      convert ((((hasDerivAt_id' τ).const_sub t).const_mul (-(c - ε₁))).exp.const_mul
        (ε₀ / (c - ε₁))) using 1
      field_simp [(sub_pos.2 hε₁).ne']
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hcmp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hprim τ)
      ((by fun_prop : Continuous fun τ => Real.exp ((t - τ) * -(c - ε₁)) * ε₀).intervalIntegrable
        _ _)] at hcmp
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at hcmp
    convert hcmp using 2 <;> ring_nf
  intro t ht
  rcases eq_or_lt_of_le ht.2 with rfl | ht₁
  · rcases eq_or_lt_of_le ht.1 with rfl | ht₀t
    · simp
    -- at `t₁`, by continuity
    refine ContinuousWithinAt.closure_le (s := Ico t₀ t)
      (by rw [closure_Ico ht₀t.ne]; exact right_mem_Icc.2 ht.1)
      ((hm t ht).mono Ico_subset_Icc_self) (by fun_prop) hIco
  · exact hIco t ⟨ht.1, ht₁⟩

/-- **Perturbed solutions exist for all time**: on a finite-dimensional space, if the nominal
field and the perturbation are continuous on `[0, ∞) × E`, `osL(F_t) ≤ -c` for `t ≥ 0`, `x̂` is
a nominal trajectory on `[t₀, ∞)`, and every perturbed trajectory segment from `x₀` at time `t₀`
satisfies `‖G(t, x(t))‖ ≤ ε₀ + ε₁ ‖x(t) - x̂(t)‖` with `ε₁ < c`, then the perturbed system is
forward complete from `x₀` at time `t₀`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.10 (ii). -/
@[blueprint "ctds:thm:robustness-contracting:ii:complete"
  (title := "Nominal versus perturbed trajectories: solutions exist for all time")
  (statement := /-- In the setting of \cref{ctds:thm:robustness-contracting:i}, let $E$ be
    finite-dimensional, let $(t, z) \mapsto F(t, z)$ and $G$ be continuous on
    $[0, \infty) \times E$, with $\operatorname{osL}\bigl(F(t, \cdot)\bigr) \le -c$
    (\cref{def:oneSidedLipschitz}) for all $t \ge 0$.  Let $0 \le t_0$, $x_0 \in E$, and let
    $\hat x$ be a trajectory of the nominal system on $[t_0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}).  If every trajectory $x$ of the perturbed
    system on a segment $[t_0, t_1]$ with $x(t_0) = x_0$ satisfies
    \[ \|G(t, x(t))\| \le \varepsilon_0 + \varepsilon_1 \|x(t) - \hat x(t)\|,
      \qquad t \in [t_0, t_1], \]
    with $\varepsilon_1 < c$, then the perturbed system is forward complete from $x_0$ at time
    $t_0$ (\cref{def:continuousSystem-isForwardCompleteOn}): its solutions from $x_0$ do not
    escape in finite time.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.10 (ii). -/)
  (proof := /-- Fix $T \ge t_0$.  By \cref{ctds:thm:robustness-contracting:ii} with $C = E$,
    every perturbed trajectory $x$ on $[t_0, t_1]$, $t_1 \le T$, with $x(t_0) = x_0$ satisfies
    $\|x(t) - \hat x(t)\| \le \|x_0 - \hat x(t_0)\| + \max\{\varepsilon_0, 0\}/(c - \varepsilon_1)$,
    so it takes values in the compact set of points within that distance of the compact curve
    $\hat x([t_0, T])$.  Continuation
    (\cref{thm:continuousSystem-isForwardCompleteOn-of-forall-mapsTo-isCompact}) gives forward
    completeness. -/)]
theorem isForwardCompleteOn_of_perturbation [FiniteDimensional ℝ E] {xhat : ℝ → E} {x₀ : E}
    {t₀ ε₀ ε₁ : ℝ}
    (hs' : ∀ t x, s'.vectorField u t x = s.vectorField u t x + G t x)
    (hF : ContinuousOn (uncurry (s.vectorField u)) (Ici 0 ×ˢ univ))
    (hG : ContinuousOn (uncurry G) (Ici 0 ×ˢ univ))
    (hosL : ∀ t ≥ 0, osL (s.vectorField u t) ≤ ((-c : ℝ) : EReal))
    (ht₀ : 0 ≤ t₀)
    (hxhat : s.IsTrajectoryOn u xhat (Ici t₀))
    (hε₁ : ε₁ < c)
    (hGx : ∀ t₁ (x : ℝ → E), s'.IsTrajectoryOn u x (Icc t₀ t₁) → x t₀ = x₀ →
      ∀ t ∈ Icc t₀ t₁, ‖G t (x t)‖ ≤ ε₀ + ε₁ * ‖x t - xhat t‖) :
    s'.IsForwardCompleteOn u t₀ {x₀} := by
  have hr : 0 < c - ε₁ := sub_pos.2 hε₁
  -- continuation from an a priori bound, for the perturbed field `F + G`
  refine isForwardCompleteOn_of_forall_mapsTo_isCompact (((hF.add hG).mono
    (prod_mono (Ici_subset_Ici.2 ht₀) subset_rfl)).congr fun p _ => hs' p.1 p.2) ?_
  intro z hz T
  rw [mem_singleton_iff] at hz
  subst hz
  -- up to time `T`, the perturbed trajectories from `x₀` stay within
  -- `‖x₀ - x̂(t₀)‖ + max ε₀ 0 / (c - ε₁)` of the compact curve `x̂([t₀, max T t₀])`
  refine ⟨Metric.cthickening (‖z - xhat t₀‖ + max ε₀ 0 / (c - ε₁)) (xhat '' Icc t₀ (max T t₀)),
    (isCompact_Icc.image_of_continuousOn ((hxhat.continuousOn ordConnected_Ici).mono
      Icc_subset_Ici_self)).cthickening, fun t₁ ht₁ x hx hx₀ t ht => ?_⟩
  refine Metric.mem_cthickening_of_dist_le _ (xhat t) _ _
    (mem_image_of_mem _ ⟨ht.1, ht.2.trans (ht₁.trans (le_max_left _ _))⟩) ?_
  rw [dist_eq_norm, ← hx₀]
  -- the estimate of nominal versus perturbed trajectories, with `C = E`
  have hest := IsTrajectoryOn.norm_sub_le_of_perturbation (C := univ) hs' hF hG hosL ht₀ hx
    (hxhat.mono Icc_subset_Ici_self) (mapsTo_univ _ _) (mapsTo_univ _ _) hε₁ (hGx t₁ x hx hx₀) t ht
  have he := Real.exp_le_one_iff.2 (by nlinarith [ht.1] : -(c - ε₁) * (t - t₀) ≤ 0)
  have he₀ := Real.exp_pos (-(c - ε₁) * (t - t₀))
  have hmax : ε₀ / (c - ε₁) ≤ max ε₀ 0 / (c - ε₁) :=
    div_le_div_of_nonneg_right (le_max_left _ _) hr.le
  have hmax₀ : 0 ≤ max ε₀ 0 / (c - ε₁) := div_nonneg (le_max_right _ _) hr.le
  nlinarith [mul_le_of_le_one_left (norm_nonneg (x t₀ - xhat t₀)) he,
    mul_le_mul_of_nonneg_right hmax (sub_nonneg.2 he)]

/-- **Periodic solution under periodic perturbations**: let `F` be continuous with
`osL(F) ≤ -c`, `c > 0`, and equilibrium `x⋆`, let `G` be continuous, `T`-periodic in time for
`t ≥ 0`, with `osL(G_t) ≤ b_G < c`, and let `x̄` be a `T`-periodic trajectory on `[0, ∞)` of
`ẋ = F(x) + G(t, x)`.  If `‖G(t, x⋆)‖ ≤ β₁` and `‖G(t, x̄(t))‖ ≤ β₂` for `t ∈ [0, T]`, then
`‖x̄(t) - x⋆‖ ≤ min (β₁ / (c - b_G)) (β₂ / c)` for every `t ≥ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.10 (iv). -/
@[blueprint "ctds:thm:robustness-contracting:iv"
  (title := "Periodic solution under periodic perturbations")
  (statement := /-- Let the nominal vector field $F$ be time invariant and continuous with
    $\operatorname{osL}(F) \le -c$ (\cref{def:oneSidedLipschitz}), $c > 0$, and equilibrium
    $x^\star_F$: $F(x^\star_F) = 0$.  Let the perturbation $G$ be continuous on
    $[0, \infty) \times E$ with $\operatorname{osL}\bigl(G(t, \cdot)\bigr) \le b_G < c$ for all
    $t \ge 0$, and $T$-periodic in its first argument: $G(t + T, x) = G(t, x)$ for all $t \ge 0$
    and $x$, for some $T > 0$.  Let $\bar x$ be a $T$-periodic trajectory on $[0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}) of the perturbed system
    $\dot x = F(x) + G(t, x)$.  If $\|G(t, x^\star_F)\| \le \beta_1$ and
    $\|G(t, \bar x(t))\| \le \beta_2$ for $t \in [0, T]$, then
    \[ \sup_{t \ge 0} \|\bar x(t) - x^\star_F\| \le
      \min\Bigl\{ \frac{\beta_1}{c - b_G}, \frac{\beta_2}{c} \Bigr\}; \]
    with $\beta_1 = \max_{t \in [0, T]} \|G(t, x^\star_F)\|$ and
    $\beta_2 = \max_{t \in [0, T]} \|G(t, \bar x(t))\|$ this is the bound with the two maxima.

    On $\mathbb{R}^n$ such a $\bar x$ exists, is unique and is globally exponentially stable
    (\cref{ctds:thm:periodic-entrainment}, \cref{ctds:thm:periodic-entrainment:unique},
    \cref{ctds:thm:periodic-entrainment:bound}, with \cref{ctds:thm:robustness-contracting:i}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.10 (iv). -/)
  (proof := /-- Both terms come from \cref{ctds:thm:robustness-contracting:ii} with
    $C = E$ and $\varepsilon_1 = 0$; the error $\bar x - x^\star_F$ is $T$-periodic, and
    periodicity extends the bounds $\beta_1$, $\beta_2$ to every $t \ge 0$.  Evaluating the
    estimate over one period, from $s$ to $s + T$, gives $m \le e^{-rT} m +
    \frac{\varepsilon_0}{r}(1 - e^{-rT})$ for $m = \|\bar x(s) - x^\star_F\|$, with $r$ the rate
    of the nominal field; since $e^{-rT} < 1$, $m \le \varepsilon_0 / r$.  First term: the
    nominal field $F + G$ (rate $c - b_G$, by \cref{ctds:thm:robustness-contracting:i}) with
    nominal trajectory $\bar x$, perturbation $-G$, perturbed trajectory the constant $x^\star_F$
    (\cref{lem:continuousSystem-isTrajectoryOn-const}), and $\varepsilon_0 = \beta_1$.  Second
    term: the nominal field $F$ (rate $c$) with nominal trajectory $x^\star_F$, perturbation $G$,
    perturbed trajectory $\bar x$, and $\varepsilon_0 = \beta_2$. -/)]
theorem IsTrajectoryOn.norm_sub_le_of_periodic_perturbation {F : E → E} {T : ℝ} {xstar : E}
    {xbar : ℝ → E} {β₁ β₂ : ℝ}
    (hs' : ∀ t x, s'.vectorField u t x = F x + G t x)
    (hFc : Continuous F)
    (hGc : ContinuousOn (uncurry G) (Ici 0 ×ˢ univ))
    (hF : osL F ≤ ((-c : ℝ) : EReal))
    (hG : ∀ t ≥ 0, osL (G t) ≤ (bG : EReal))
    (hc : 0 < c)
    (hbG : bG < c)
    (hT : 0 < T)
    (hG_per : ∀ t ≥ 0, ∀ x, G (t + T) x = G t x)
    (hxstar : F xstar = 0)
    (hxbar : s'.IsTrajectoryOn u xbar (Ici 0))
    (hxbar_per : ∀ t ≥ 0, xbar (t + T) = xbar t)
    (hβ₁ : ∀ t ∈ Icc 0 T, ‖G t xstar‖ ≤ β₁)
    (hβ₂ : ∀ t ∈ Icc 0 T, ‖G t (xbar t)‖ ≤ β₂)
    {t : ℝ}
    (ht : 0 ≤ t) :
    ‖xbar t - xstar‖ ≤ min (β₁ / (c - bG)) (β₂ / c) := by
  -- every time `τ ≥ 0` is a time `r ∈ [0, T]` up to whole periods, for `G` and for `x̄`
  have hper : ∀ τ ≥ 0, ∃ r ∈ Icc 0 T, (∀ z, G τ z = G r z) ∧ xbar τ = xbar r := by
    have hn (n : ℕ) : ∀ r ≥ 0, (∀ z, G (r + n * T) z = G r z) ∧ xbar (r + n * T) = xbar r := by
      induction n with
      | zero => simp
      | succ n ih =>
        intro r hr
        have hrn : 0 ≤ r + n * T := add_nonneg hr (mul_nonneg n.cast_nonneg hT.le)
        rw [Nat.cast_succ, add_one_mul, ← add_assoc]
        exact ⟨fun z => by rw [hG_per _ hrn, (ih r hr).1], by rw [hxbar_per _ hrn, (ih r hr).2]⟩
    intro τ hτ
    have hfl := Nat.floor_le (div_nonneg hτ hT.le)
    have hlt := Nat.lt_floor_add_one (τ / T)
    rw [le_div_iff₀ hT] at hfl
    rw [div_lt_iff₀ hT] at hlt
    refine ⟨τ - ⌊τ / T⌋₊ * T, ⟨by linarith, by linarith⟩, ?_⟩
    simpa using hn ⌊τ / T⌋₊ (τ - ⌊τ / T⌋₊ * T) (by linarith)
  -- a bound `m ≤ e m + β / r (1 - e)` with `e < 1` gives `m ≤ β / r`
  have hstep {m e β r : ℝ} (he : e < 1) (h : m ≤ e * m + β / r * (1 - e)) : m ≤ β / r :=
    le_of_mul_le_mul_left (by linarith : (1 - e) * m ≤ (1 - e) * (β / r)) (sub_pos.2 he)
  have hexp {r : ℝ} (hr : 0 < r) : Real.exp (-r * T) < 1 :=
    (Real.exp_lt_exp.2 (by nlinarith : -r * T < 0)).trans_eq Real.exp_zero
  have hsub : Icc t (t + T) ⊆ Ici 0 := fun r hr => ht.trans hr.1
  have htT : t + T ∈ Icc t (t + T) := right_mem_Icc.2 (by linarith)
  -- the nominal field `F` as a system, with the constant trajectory `x⋆`
  let sF : ContinuousSystem E U Y := ⟨fun _ z _ => F z, s'.h⟩
  have hxstar' : sF.IsTrajectoryOn u (fun _ => xstar) (Icc t (t + T)) :=
    isTrajectoryOn_const fun _ => hxstar
  refine le_min ?_ ?_
  · -- nominal field `F + G` (rate `c - b_G`), trajectory `x̄`; perturbation `-G`, perturbed
    -- trajectory `x⋆`; one period of the estimate
    have hbound := IsTrajectoryOn.norm_sub_le_of_perturbation (s := s') (s' := sF)
      (G := fun t z => -G t z) (C := univ) (c := c - bG) (ε₀ := β₁) (ε₁ := 0)
      (fun t z => (add_neg_cancel_right (F z) (G t z)).symm.trans (by rw [hs']))
      (((hFc.comp continuous_snd).continuousOn.add hGc).congr fun p _ => hs' p.1 p.2) hGc.neg
      (fun τ hτ => by
        rw [show s'.vectorField u τ = F + G τ from funext (hs' τ)]
        exact oneSidedLipschitz_add_le_neg_sub hF (hG τ hτ))
      ht hxstar' (hxbar.mono hsub) (mapsTo_univ _ _) (mapsTo_univ _ _) (by linarith)
      (fun τ hτ => by
        obtain ⟨r, hr, hGr, -⟩ := hper τ (ht.trans hτ.1)
        simpa [hGr] using hβ₁ r hr) (t + T) htT
    rw [hxbar_per t ht, norm_sub_rev] at hbound
    simp only [sub_zero, add_sub_cancel_left] at hbound
    exact hstep (hexp (sub_pos.2 hbG)) hbound
  · -- nominal field `F` (rate `c`), trajectory `x⋆`; perturbation `G`, perturbed trajectory `x̄`
    have hbound := IsTrajectoryOn.norm_sub_le_of_perturbation (s := sF) (s' := s') (C := univ)
      (ε₀ := β₂) (ε₁ := 0) (fun t z => hs' t z) (hFc.comp continuous_snd).continuousOn hGc
      (fun _ _ => hF) ht (hxbar.mono hsub) hxstar' (mapsTo_univ _ _) (mapsTo_univ _ _) hc
      (fun τ hτ => by
        obtain ⟨r, hr, hGr, hxr⟩ := hper τ (ht.trans hτ.1)
        simpa [hGr, hxr] using hβ₂ r hr) (t + T) htT
    rw [hxbar_per t ht] at hbound
    simp only [sub_zero, add_sub_cancel_left] at hbound
    exact hstep (hexp hc) hbound

/-- **Perturbed solutions under a bounded perturbation**: on a finite-dimensional space, if the
nominal field and the perturbation are continuous on `[0, ∞) × E`, `osL(F_t) ≤ -c` for `t ≥ 0`,
`c > 0`, and
`‖G(t, x)‖ ≤ ε₀` for all `t ≥ 0` and `x`, then the perturbed system is forward complete from every
state at every time `t₀ ≥ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 5.11 (ii). -/
@[blueprint "ctds:rem:nominal-vs-real:ii:bounded"
  (title := "Sufficient conditions: a bounded perturbation")
  (latexEnv := "corollary")
  (statement := /-- In the setting of \cref{ctds:thm:robustness-contracting:ii:complete}, with
    $c > 0$, suppose $\|G(t, x)\| \le \varepsilon_0$ for all $t \ge 0$ and $x \in E$.  Then the
    perturbed system is forward complete from every state at every time $t_0 \ge 0$
    (\cref{def:continuousSystem-isForwardCompleteOn}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~5.11 (ii). -/)
  (proof := /-- Given $x_0$, take the nominal trajectory $\hat x$ on $[t_0, \infty)$ from $x_0$
    (\cref{ctds:thm:osL-well-posedness:iii:exists}, with the constant bound $b = -c$).  The
    bound $\|G(t, x(t))\| \le \varepsilon_0 + 0 \cdot \|x(t) - \hat x(t)\|$ of
    \cref{ctds:thm:robustness-contracting:ii} holds along every perturbed trajectory, and
    \cref{ctds:thm:robustness-contracting:ii:complete} with $\varepsilon_1 = 0 < c$ gives forward
    completeness from $x_0$. -/)]
theorem isForwardCompleteOn_of_norm_perturbation_le [FiniteDimensional ℝ E] {t₀ ε₀ : ℝ}
    (hs' : ∀ t x, s'.vectorField u t x = s.vectorField u t x + G t x)
    (hF : ContinuousOn (uncurry (s.vectorField u)) (Ici 0 ×ˢ univ))
    (hG : ContinuousOn (uncurry G) (Ici 0 ×ˢ univ))
    (hosL : ∀ t ≥ 0, osL (s.vectorField u t) ≤ ((-c : ℝ) : EReal))
    (hc : 0 < c)
    (ht₀ : 0 ≤ t₀)
    (hGε : ∀ t ≥ 0, ∀ x, ‖G t x‖ ≤ ε₀) :
    s'.IsForwardCompleteOn u t₀ univ := by
  intro t₁ x ht₁ hx _
  -- the nominal trajectory from `x(t₀)`, which exists for all time
  obtain ⟨xhat, hxhat, -⟩ := exists_isTrajectoryOn_Ici_of_oneSidedLipschitz_le hF
    (b := fun _ => -c) continuousOn_const hosL ht₀ (x t₀)
  -- the bound of nominal versus perturbed trajectories holds with `ε₁ = 0`
  exact isForwardCompleteOn_of_perturbation (x₀ := x t₀) (ε₁ := 0) hs' hF hG hosL ht₀ hxhat hc
    (fun _ y _ _ t ht => by simpa using hGε t (ht₀.trans ht.1) (y t)) t₁ x ht₁ hx rfl

/-- **Perturbed solutions under a Lipschitz perturbation**: on a finite-dimensional space, if the
nominal field and the perturbation are continuous on `[0, ∞) × E`, `osL(F_t) ≤ -c` for `t ≥ 0`,
every `G_t` is `ε₁`-Lipschitz with `ε₁ < c`, and `‖G(t, x̂(t))‖ ≤ ε₀` along a nominal trajectory
`x̂` on `[t₀, ∞)`, then the perturbed system is forward complete from every state at time `t₀`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 5.11 (ii). -/
@[blueprint "ctds:rem:nominal-vs-real:ii:lipschitz"
  (title := "Sufficient conditions: a Lipschitz perturbation")
  (latexEnv := "corollary")
  (statement := /-- In the setting of \cref{ctds:thm:robustness-contracting:ii:complete}, let
    $\hat x$ be a trajectory of the nominal system on $[t_0, \infty)$, $t_0 \ge 0$, and suppose
    that $G(t, \cdot)$ is $\varepsilon_1$-Lipschitz for all $t \ge 0$, with $\varepsilon_1 < c$,
    and $\|G(t, \hat x(t))\| \le \varepsilon_0$ for all $t \ge t_0$.  Then the perturbed system
    is forward complete from every state at time $t_0$
    (\cref{def:continuousSystem-isForwardCompleteOn}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~5.11 (ii). -/)
  (proof := /-- For every $t \ge t_0$ and every state $x$,
    $\|G(t, x)\| \le \|G(t, \hat x(t))\| + \|G(t, x) - G(t, \hat x(t))\|
    \le \varepsilon_0 + \varepsilon_1 \|x - \hat x(t)\|$, so the bound of
    \cref{ctds:thm:robustness-contracting:ii} holds along every perturbed trajectory, and
    \cref{ctds:thm:robustness-contracting:ii:complete} gives forward completeness from every
    state. -/)]
theorem isForwardCompleteOn_of_lipschitzWith_perturbation [FiniteDimensional ℝ E]
    {xhat : ℝ → E} {t₀ ε₀ : ℝ} {ε₁ : ℝ≥0}
    (hs' : ∀ t x, s'.vectorField u t x = s.vectorField u t x + G t x)
    (hF : ContinuousOn (uncurry (s.vectorField u)) (Ici 0 ×ˢ univ))
    (hG : ContinuousOn (uncurry G) (Ici 0 ×ˢ univ))
    (hosL : ∀ t ≥ 0, osL (s.vectorField u t) ≤ ((-c : ℝ) : EReal))
    (ht₀ : 0 ≤ t₀)
    (hxhat : s.IsTrajectoryOn u xhat (Ici t₀))
    (hGL : ∀ t ≥ 0, LipschitzWith ε₁ (G t))
    (hε₁ : (ε₁ : ℝ) < c)
    (hGxhat : ∀ t ≥ t₀, ‖G t (xhat t)‖ ≤ ε₀) :
    s'.IsForwardCompleteOn u t₀ univ := by
  intro t₁ x ht₁ hx _
  refine isForwardCompleteOn_of_perturbation (x₀ := x t₀) (ε₀ := ε₀) (ε₁ := ε₁) hs' hF hG hosL
    ht₀ hxhat hε₁ (fun _ y _ _ t ht => ?_) t₁ x ht₁ hx rfl
  -- `‖G(t, y)‖ ≤ ‖G(t, x̂(t))‖ + ‖G(t, y) - G(t, x̂(t))‖ ≤ ε₀ + ε₁ ‖y - x̂(t)‖`
  calc ‖G t (y t)‖ ≤ ‖G t (xhat t)‖ + ‖G t (y t) - G t (xhat t)‖ := norm_le_insert' _ _
    _ ≤ ε₀ + ε₁ * ‖y t - xhat t‖ :=
        add_le_add (hGxhat t ht.1) ((hGL t (ht₀.trans ht.1)).norm_sub_le _ _)

end ContinuousSystem

section OneSidedLipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Equilibrium under time-invariant perturbations**: if `osL(F) ≤ -c` and `osL(G) ≤ b_G` on
`C`, with `0 < c` and `b_G < c`, `x⋆_F ∈ C` is a zero of `F` and `x⋆_{F+G} ∈ C` a zero of `F + G`,
then `‖x⋆_{F+G} - x⋆_F‖ ≤ min (‖G(x⋆_F)‖ / (c - b_G)) (‖G(x⋆_{F+G})‖ / c)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.10 (iii). -/
@[blueprint "ctds:thm:robustness-contracting:iii"
  (title := "Equilibrium under time-invariant perturbations")
  (statement := /-- Let $F, G : E \to E$ with $\operatorname{osL}(F) \le -c$ and
    $\operatorname{osL}(G) \le b_G$ on $C$ (\cref{def:oneSidedLipschitz}), $0 < c$ and
    $b_G < c$, let $x^\star_F \in C$ be an equilibrium of $F$ and $x^\star_{F+G} \in C$ one of
    $F + G$.  Then
    \[ \|x^\star_{F+G} - x^\star_F\| \le
      \min\Bigl\{ \frac{\|G(x^\star_F)\|}{c - b_G}, \frac{\|G(x^\star_{F+G})\|}{c} \Bigr\}. \]
    For continuous fields on $\mathbb{R}^n$ and $C = \mathbb{R}^n$ both equilibria exist, are
    unique and are globally exponentially stable
    (\cref{ctds:thm:main-contractivity-result:ii:equilibrium:whole-space},
    \cref{ctds:thm:main-contractivity-result:ii}, \cref{ctds:thm:robustness-contracting:i}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.10 (iii). -/)
  (proof := /-- First term: $\operatorname{osL}(F + G) \le -(c - b_G)$ on $C$
    (\cref{ctds:eq:osLip:subadd}), and the lower bound property (\cref{ctds:eq:osLip:lower-bound})
    for $F + G$ at $x^\star_F$ and $x^\star_{F+G}$ gives
    $(c - b_G)\|x^\star_F - x^\star_{F+G}\| \le \|(F + G)(x^\star_F)\| = \|G(x^\star_F)\|$.
    Second term: the lower bound property for $F$ gives
    $c \|x^\star_{F+G} - x^\star_F\| \le \|F(x^\star_{F+G})\| = \|G(x^\star_{F+G})\|$.  Divide.
    This is \cref{ctds:thm:robustness-contracting:ii} with $\varepsilon_1 = 0$ for constant
    trajectories, as $t \to +\infty$. -/)]
theorem norm_sub_le_of_add_apply_eq_zero {F G : E → E} {C : Set E} {c bG : ℝ}
    {xstarF xstarFG : E}
    (hF : osL F on C ≤ ((-c : ℝ) : EReal))
    (hG : osL G on C ≤ (bG : EReal))
    (hc : 0 < c)
    (hbG : bG < c)
    (hxF : xstarF ∈ C)
    (hxFG : xstarFG ∈ C)
    (hFx : F xstarF = 0)
    (hFGx : F xstarFG + G xstarFG = 0) :
    ‖xstarFG - xstarF‖ ≤ min (‖G xstarF‖ / (c - bG)) (‖G xstarFG‖ / c) := by
  refine le_min ?_ ?_
  · -- `osL(F + G) ≤ -(c - b_G)` and the lower bound property for `F + G` at `x⋆_F`
    rw [le_div_iff₀ (sub_pos.2 hbG), mul_comm, norm_sub_rev]
    simpa [hFx, Pi.add_apply] using mul_norm_sub_le_norm_apply_of_oneSidedLipschitz_le
      (ContinuousSystem.oneSidedLipschitz_add_le_neg_sub hF hG) hxFG hFGx hxF
  · -- the lower bound property for `F` at `x⋆_{F+G}`, where `F = -G`
    rw [le_div_iff₀ hc, mul_comm]
    simpa [eq_neg_of_add_eq_zero_left hFGx] using
      mul_norm_sub_le_norm_apply_of_oneSidedLipschitz_le hF hxF hFx hxFG

/-- **Perturbations that cannot increase a log norm**: adding `B` never increases the log norm,
`μ(A + B) ≤ μ(A)` for every `A`, exactly when `μ(B) ≤ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 5.11 (i). -/
@[blueprint "ctds:rem:nominal-vs-real:i"
  (title := "Linear perturbations that never worsen the rate")
  (latexEnv := "lemma")
  (statement := /-- For every bounded linear operator $B$ on a nontrivial real normed space
    (\cref{def:logNorm}),
    \[ \mu(A + B) \le \mu(A) \ \text{ for all } A \qquad\iff\qquad \mu(B) \le 0. \]
    So a linear perturbation $G(t, x) = B x$ leaves the rate of every linear nominal field
    $F(t, x) = A x$ at least as good exactly when $\mu(B) \le 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~5.11 (i). -/)
  (proof := /-- \cref{ctds:eq:equivalence:mu-monotone-perturbation} with $-B$ in place of $B$:
    $\mu(A) \le \mu(A - B)$ for all $A$ if and only if $\mu(B) \le 0$; substitute $A + B$ for
    $A$. -/)]
theorem logNorm_add_le_logNorm_iff [Nontrivial E] (B : E →L[ℝ] E) :
    (∀ A : E →L[ℝ] E, μ (A + B) ≤ μ A) ↔ μ B ≤ 0 := by
  -- the perturbation `-B` cannot decrease a log norm exactly when `μ(B) ≤ 0`
  rw [← neg_neg B, ← logNorm_le_logNorm_add_iff (-B), neg_neg]
  exact ⟨fun h A => by simpa using h (A + -B), fun h A => by simpa using h (A + B)⟩

end OneSidedLipschitz

/-! ## Discrete time -/

namespace DiscreteSystem

variable {E U Y : Type*} [NormedAddCommGroup E] {s s' : DiscreteSystem E U Y} {u : ℕ → U}
  {G : ℕ → E → E} {ρ ℓG : ℝ≥0}

/-- **Contractivity under perturbations**: if the nominal system is contracting with factor `ρ`
and the perturbed system adds to it maps `G_k` with `Lip(G_k) ≤ ℓ_G`, the perturbed system is
contracting with factor `ρ + ℓ_G`; strongly contracting when `ρ + ℓ_G < 1`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.23 (i). -/
@[blueprint "ctds:thm:discrete-robustness:i"
  (title := "Contractivity under perturbations, discrete time")
  (statement := /-- Consider the nominal system $x(k+1) = T_k(x(k))$ and the perturbed system
    $x(k+1) = T_k(x(k)) + G_k(x(k))$, where the $T_k$ are the next-state maps of the nominal
    system (\cref{def:discreteSystem-vectorField}) and the $G_k$ map the state space into
    itself.  If $\operatorname{Lip}(T_k) \le \rho$ and $\operatorname{Lip}(G_k) \le \ell_G$ for
    all $k \in \mathbb{N}$, then the perturbed sequence $H_k = T_k + G_k$ satisfies
    \[ \|H_k(x) - H_k(y)\| \le (\rho + \ell_G)\, \|x - y\|, \qquad k \in \mathbb{N}: \]
    the perturbed system is contracting with factor $\rho + \ell_G$
    (\cref{ctds:def:discrete-contractivity}), strongly contracting when $\rho + \ell_G < 1$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.23 (i). -/)
  (proof := /-- Subadditivity of the Lipschitz constant (\cref{ctds:eq:Lip:subadditivity}):
    $\operatorname{Lip}(H_k) \le \operatorname{Lip}(T_k) + \operatorname{Lip}(G_k)
    \le \rho + \ell_G$. -/)]
theorem IsContractingOn.of_perturbation
    (hs' : ∀ k x, s'.vectorField u k x = s.vectorField u k x + G k x)
    (hs : s.IsContractingOn u univ ρ)
    (hG : ∀ k, LipschitzWith ℓG (G k)) :
    s'.IsContractingOn u univ (ρ + ℓG) := by
  intro k
  rw [show s'.vectorField u k = s.vectorField u k + G k from funext (hs' k), ENNReal.coe_add]
  exact (lipschitzConstant_add_le _ _).trans
    (add_le_add (hs k) (lipschitzConstant_le_iff.2 (hG k).lipschitzOnWith))

/-- **Nominal versus perturbed trajectories**: if a perturbed trajectory `x` and a nominal one
`x̂` satisfy `‖G_k(x(k))‖ ≤ ε₀ + ε₁ ‖x(k) - x̂(k)‖` with `ρ + ε₁ < 1`, then
`‖x(k) - x̂(k)‖ ≤ (ρ + ε₁)^k ‖x(0) - x̂(0)‖ + ε₀ / (1 - ρ - ε₁) (1 - (ρ + ε₁)^k)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.23 (ii). -/
@[blueprint "ctds:thm:discrete-robustness:ii"
  (title := "Nominal versus perturbed trajectories, discrete time")
  (statement := /-- In the setting of \cref{ctds:thm:discrete-robustness:i}, with
    $\operatorname{Lip}(T_k) \le \rho$ for all $k$, let $\hat{x}$ be a trajectory of the nominal
    system and $x$ one of the perturbed system (\cref{def:discreteSystem-isTrajectory}) such that
    \[ \|G_k(x(k))\| \le \varepsilon_0 + \varepsilon_1 \|x(k) - \hat{x}(k)\|,
      \qquad k \in \mathbb{N}, \]
    with $\varepsilon_1 \ge 0$ and $\rho + \varepsilon_1 < 1$.  Then, for all
    $k \in \mathbb{N}$,
    \[ \|x(k) - \hat{x}(k)\| \le (\rho + \varepsilon_1)^k \|x(0) - \hat{x}(0)\|
      + \frac{\varepsilon_0}{1 - \rho - \varepsilon_1}\bigl(1 - (\rho + \varepsilon_1)^k\bigr). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.23 (ii). -/)
  (proof := /-- With $e(k) = x(k) - \hat{x}(k)$, the triangle inequality, the Lipschitz bound on
    $T_k$ and the bound on $G_k$ give
    $\|e(k+1)\| \le \|T_k(x(k)) - T_k(\hat{x}(k))\| + \|G_k(x(k))\|
    \le (\rho + \varepsilon_1)\|e(k)\| + \varepsilon_0$.  By induction (the discrete Gr\"onwall
    inequality at the constant rate $\rho + \varepsilon_1$),
    $\|e(k)\| \le (\rho + \varepsilon_1)^k \|e(0)\| + \varepsilon_0 \sum_{s=0}^{k-1}
    (\rho + \varepsilon_1)^s$; sum the geometric series. -/)]
theorem IsTrajectory.norm_sub_le_of_perturbation {x xhat : ℕ → E} {ε₀ ε₁ : ℝ}
    (hs' : ∀ k x, s'.vectorField u k x = s.vectorField u k x + G k x)
    (hs : s.IsContractingOn u univ ρ)
    (hx : s'.IsTrajectory u x)
    (hxhat : s.IsTrajectory u xhat)
    (hε₁ : 0 ≤ ε₁)
    (hρε : ρ + ε₁ < 1)
    (hG : ∀ k, ‖G k (x k)‖ ≤ ε₀ + ε₁ * ‖x k - xhat k‖)
    (k : ℕ) :
    ‖x k - xhat k‖ ≤
      (ρ + ε₁) ^ k * ‖x 0 - xhat 0‖ + ε₀ / (1 - ρ - ε₁) * (1 - (ρ + ε₁) ^ k) := by
  -- the one-step bound `‖e(n+1)‖ ≤ (ρ + ε₁) ‖e(n)‖ + ε₀`
  have hstep : ∀ n, ‖x (n + 1) - xhat (n + 1)‖ ≤ (ρ + ε₁) * ‖x n - xhat n‖ + ε₀ := fun n => by
    rw [hx n, hxhat n, hs' n]
    calc ‖s.vectorField u n (x n) + G n (x n) - s.vectorField u n (xhat n)‖
        ≤ ‖s.vectorField u n (x n) - s.vectorField u n (xhat n)‖ + ‖G n (x n)‖ := by
          rw [add_sub_right_comm]
          exact norm_add_le _ _
      _ ≤ ρ * ‖x n - xhat n‖ + (ε₀ + ε₁ * ‖x n - xhat n‖) :=
          add_le_add ((lipschitzOnWith_univ.1 (lipschitzConstant_le_iff.1 (hs n))).norm_sub_le _ _)
            (hG n)
      _ = (ρ + ε₁) * ‖x n - xhat n‖ + ε₀ := by ring
  -- iterate (the discrete Grönwall trajectory bound at the constant rate `ρ + ε₁`) and sum the
  -- geometric series
  refine (discrete_gronwall_pow_sum (p := fun k => ‖x k - xhat k‖) (q := fun _ => ε₀)
    (by positivity) fun n _ => hstep n).trans_eq ?_
  rw [← Finset.sum_mul, Finset.sum_range_reflect (fun j => ((ρ : ℝ) + ε₁) ^ j) k,
    geom_sum_eq hρε.ne k]
  have h1 : (1 : ℝ) - ρ - ε₁ ≠ 0 := by linarith
  have h2 : (ρ : ℝ) + ε₁ - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- **Periodic solution under periodic perturbations**: let `T` be `ρ`-Lipschitz with fixed
point `x⋆`, the maps `G_k` be `ℓ_G`-Lipschitz and `N`-periodic in `k`, `ρ + ℓ_G < 1`, and `x̄` an
`N`-periodic trajectory of `x⁺ = T(x) + G_k(x)`.  If `‖G_k(x⋆)‖ ≤ β₁` and `‖G_k(x̄(k))‖ ≤ β₂`
for `k < N`, then `‖x̄(k) - x⋆‖ ≤ min (β₁ / (1 - ρ - ℓ_G)) (β₂ / (1 - ρ))` for every `k`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.23 (iv). -/
@[blueprint "ctds:thm:discrete-robustness:iv"
  (title := "Periodic solution under periodic perturbations, discrete time")
  (statement := /-- Let the nominal map $T$ be time invariant with
    $\operatorname{Lip}(T) \le \rho$ and fixed point $x^\star_T$, and let the perturbations
    $G_k$ satisfy $\operatorname{Lip}(G_k) \le \ell_G$, with $\rho + \ell_G < 1$, and be
    $N$-periodic: $G_{k+N} = G_k$ for all $k$, for some $N \ge 1$.  Let $\bar{x}$ be an
    $N$-periodic trajectory (\cref{def:discreteSystem-isTrajectory}) of the perturbed system
    $x(k+1) = T(x(k)) + G_k(x(k))$; on a complete space it exists, is unique and is globally
    exponentially stable
    (\cref{ctds:thm:discrete-periodic-orbits}, \cref{ctds:thm:discrete-periodic-orbits:bound},
    with \cref{ctds:thm:discrete-robustness:i}).  If $\|G_k(x^\star_T)\| \le \beta_1$ and
    $\|G_k(\bar{x}(k))\| \le \beta_2$ for $k \in \{0, \dots, N - 1\}$, then
    \[ \sup_{k \in \mathbb{N}} \|\bar{x}(k) - x^\star_T\| \le
      \min\Bigl\{ \frac{\beta_1}{1 - \rho - \ell_G}, \frac{\beta_2}{1 - \rho} \Bigr\}; \]
    with $\beta_1 = \max_{k < N} \|G_k(x^\star_T)\|$ and
    $\beta_2 = \max_{k < N} \|G_k(\bar{x}(k))\|$ this is the bound with the two maxima.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.23 (iv). -/)
  (proof := /-- Both terms come from \cref{ctds:thm:discrete-robustness:ii} with
    $\varepsilon_1 = 0$; the error is $N$-periodic, and periodicity extends the bounds $\beta_1$,
    $\beta_2$ to every $k$.  Evaluating the bound at $j + mN$ and letting $m \to +\infty$ gives
    $\|e(j)\| \le \varepsilon_0/(1 - q)$, with $q$ the factor of the nominal maps.  First term:
    the nominal maps $T + G_k$ (factor $\rho + \ell_G$ by \cref{ctds:thm:discrete-robustness:i})
    with nominal trajectory $\bar{x}$, perturbations $-G_k$, perturbed trajectory
    $x \equiv x^\star_T$, and $\varepsilon_0 = \beta_1$.  Second term: the nominal map $T$
    (factor $\rho$) with nominal trajectory $x^\star_T$, perturbations $G_k$, perturbed trajectory
    $\bar{x}$, and $\varepsilon_0 = \beta_2$. -/)]
theorem IsTrajectory.norm_sub_le_of_periodic_perturbation {T : E → E} {N : ℕ} {xstar : E}
    {xbar : ℕ → E} {β₁ β₂ : ℝ}
    (hs' : ∀ k x, s'.vectorField u k x = T x + G k x)
    (hT : LipschitzWith ρ T)
    (hG : ∀ k, LipschitzWith ℓG (G k))
    (hρG : ρ + ℓG < 1)
    (hN : 0 < N)
    (hG_per : Periodic G N)
    (hxstar : IsFixedPt T xstar)
    (hxbar : s'.IsTrajectory u xbar)
    (hxbar_per : Periodic xbar N)
    (hβ₁ : ∀ k < N, ‖G k xstar‖ ≤ β₁)
    (hβ₂ : ∀ k < N, ‖G k (xbar k)‖ ≤ β₂)
    (k : ℕ) :
    ‖xbar k - xstar‖ ≤ min (β₁ / (1 - ρ - ℓG)) (β₂ / (1 - ρ)) := by
  have hρ1 : (ρ : ℝ) + ℓG < 1 := by exact_mod_cast hρG
  have hG_mod : ∀ k z, G k z = G (k % N) z := fun k z => congrFun (hG_per.map_mod_nat k).symm z
  -- the nominal map `T` as a system, with the constant trajectory `x⋆`
  let s₀ : DiscreteSystem E U Y := ⟨fun _ z _ => T z, s'.h⟩
  have hs₀ : s₀.IsContractingOn u univ ρ := fun _ => lipschitzConstant_le_iff.2 hT.lipschitzOnWith
  have hxstar₀ : s₀.IsTrajectory u fun _ => xstar := fun _ => hxstar.symm
  -- a bound `q^n ‖x̄(0) - x⋆‖ + c (1 - q^n)` with `q ∈ [0, 1)` on the periodic error, evaluated
  -- along `k + m N` with `m → ∞`, gives `‖x̄(k) - x⋆‖ ≤ c`
  have hlim : ∀ {q c : ℝ}, 0 ≤ q → q < 1 →
      (∀ n, ‖xbar n - xstar‖ ≤ q ^ n * ‖xbar 0 - xstar‖ + c * (1 - q ^ n)) →
      ‖xbar k - xstar‖ ≤ c := by
    intro q c hq₀ hq hbound
    have h0 : Filter.Tendsto (fun m : ℕ => q ^ (k + m * N)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq).comp
        (Filter.tendsto_atTop_mono (fun m => le_add_left (Nat.le_mul_of_pos_right m hN))
          Filter.tendsto_id)
    have h1 := (h0.mul_const ‖xbar 0 - xstar‖).add ((h0.const_sub 1).const_mul c)
    simp only [zero_mul, sub_zero, mul_one, zero_add] at h1
    refine ge_of_tendsto' h1 fun m => ?_
    rw [← show xbar (k + m * N) = xbar k by simpa using (hxbar_per.nat_mul m) k]
    exact hbound _
  refine le_min ?_ ?_
  · -- nominal maps `T + G_k`, trajectory `x̄`; perturbations `-G_k`, perturbed trajectory `x⋆`
    have hs₀' : ∀ k z, s₀.vectorField u k z = s'.vectorField u k z + -G k z := fun k z => by
      rw [hs', add_neg_cancel_right]
      rfl
    have hbound := IsTrajectory.norm_sub_le_of_perturbation (ε₁ := 0) hs₀'
      (IsContractingOn.of_perturbation (fun k z => hs' k z) hs₀ hG) hxstar₀ hxbar
      le_rfl (by push_cast; linarith)
      (fun k => by simpa [hG_mod k] using hβ₁ _ (Nat.mod_lt k hN))
    refine hlim (by positivity) hρ1 fun n => ?_
    have h := hbound n
    simp only [NNReal.coe_add, add_zero, sub_zero, ← sub_sub, norm_sub_rev xstar] at h
    exact h
  · -- nominal map `T`, trajectory `x⋆`; perturbations `G_k`, perturbed trajectory `x̄`
    have hbound := IsTrajectory.norm_sub_le_of_perturbation (ε₁ := 0) (fun k z => hs' k z) hs₀
      hxbar hxstar₀ le_rfl (by linarith [NNReal.coe_nonneg ℓG])
      (fun k => by
        simpa [hG_mod k, (hxbar_per.map_mod_nat k).symm] using hβ₂ _ (Nat.mod_lt k hN))
    refine hlim ρ.coe_nonneg (by linarith [NNReal.coe_nonneg ℓG]) fun n => ?_
    have h := hbound n
    simp only [add_zero, sub_zero] at h
    exact h

end DiscreteSystem

namespace LipschitzWith

variable {E : Type*} [NormedAddCommGroup E] {ρ ℓG : ℝ≥0}

/-- **Fixed point under time-invariant perturbations**: if `T` is `ρ`-Lipschitz with fixed point
`x⋆_T`, `G` is `ℓ_G`-Lipschitz, `ρ + ℓ_G < 1`, and `x⋆_{T+G}` is a fixed point of `T + G`, then
`‖x⋆_{T+G} - x⋆_T‖ ≤ min (‖G(x⋆_T)‖ / (1 - ρ - ℓ_G)) (‖G(x⋆_{T+G})‖ / (1 - ρ))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.23 (iii). -/
@[blueprint "ctds:thm:discrete-robustness:iii"
  (title := "Fixed point under time-invariant perturbations, discrete time")
  (statement := /-- Let $\operatorname{Lip}(T) \le \rho$ and $\operatorname{Lip}(G) \le \ell_G$
    with $\rho + \ell_G < 1$, let $x^\star_T$ be a fixed point of $T$ and $x^\star_{T+G}$ a fixed
    point of $T + G$; on a complete space both exist, are unique and are globally exponentially
    stable (\cref{ctds:thm:BCT:i}, \cref{ctds:thm:discrete-main-contractivity:ii},
    \cref{ctds:thm:discrete-robustness:i}).  Then
    \[ \|x^\star_{T+G} - x^\star_T\| \le
      \min\Bigl\{ \frac{\|G(x^\star_T)\|}{1 - \rho - \ell_G},
        \frac{\|G(x^\star_{T+G})\|}{1 - \rho} \Bigr\}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.23 (iii). -/)
  (proof := /-- First term: $x^\star_T = (T + G)(x^\star_T) - G(x^\star_T)$, so
    $\|x^\star_T - x^\star_{T+G}\| \le (\rho + \ell_G)\|x^\star_T - x^\star_{T+G}\|
    + \|G(x^\star_T)\|$.  Second term: $x^\star_{T+G} = T(x^\star_{T+G}) + G(x^\star_{T+G})$, so
    $\|x^\star_{T+G} - x^\star_T\| \le \rho \|x^\star_{T+G} - x^\star_T\|
    + \|G(x^\star_{T+G})\|$.  Rearrange each.  This is
    \cref{ctds:thm:discrete-robustness:ii} with $\varepsilon_1 = 0$ for constant trajectories. -/)]
theorem norm_sub_le_of_isFixedPt_add {T G : E → E} {xstarT xstarTG : E}
    (hT : LipschitzWith ρ T)
    (hG : LipschitzWith ℓG G)
    (hρG : ρ + ℓG < 1)
    (hxT : IsFixedPt T xstarT)
    (hxTG : IsFixedPt (T + G) xstarTG) :
    ‖xstarTG - xstarT‖ ≤ min (‖G xstarT‖ / (1 - ρ - ℓG)) (‖G xstarTG‖ / (1 - ρ)) := by
  have hρ1 : (ρ : ℝ) + ℓG < 1 := by exact_mod_cast hρG
  have hxT' : T xstarT = xstarT := hxT
  have hxTG' : T xstarTG + G xstarTG = xstarTG := hxTG
  refine le_min ((le_div_iff₀ (by linarith)).2 ?_)
    ((le_div_iff₀ (by linarith [NNReal.coe_nonneg ℓG])).2 ?_)
  · -- `x⋆_T = (T + G)(x⋆_T) - G(x⋆_T)`
    have hL := (hT.add hG).norm_sub_le xstarTG xstarT
    simp only [NNReal.coe_add] at hL
    have h : ‖xstarTG - xstarT‖ ≤
        ‖T xstarTG + G xstarTG - (T xstarT + G xstarT)‖ + ‖G xstarT‖ := by
      calc ‖xstarTG - xstarT‖
          = ‖T xstarTG + G xstarTG - (T xstarT + G xstarT) + G xstarT‖ := by
            rw [hxTG', hxT', sub_add_eq_sub_sub, sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    nlinarith
  · -- `x⋆_{T+G} = T(x⋆_{T+G}) + G(x⋆_{T+G})`
    have h : ‖xstarTG - xstarT‖ ≤ ‖T xstarTG - T xstarT‖ + ‖G xstarTG‖ := by
      calc ‖xstarTG - xstarT‖ = ‖T xstarTG - T xstarT + G xstarTG‖ := by
            rw [sub_add_eq_add_sub, hxTG', hxT']
        _ ≤ _ := norm_add_le _ _
    nlinarith [hT.norm_sub_le xstarTG xstarT]

end LipschitzWith
