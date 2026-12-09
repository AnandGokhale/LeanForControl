/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import LeanForControl.Contraction.Norms.CurveNormDerivative
public import LeanForControl.Contraction.Systems.Defs
public import LeanForControl.Contraction.Norms.LogNorm
public import LeanForControl.Comparison.SaturatedDecay
public import LeanForControl.Stability.Continuous.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Convex.Function
public import Architect

import LeanForControl.Contraction.Norms.OneSidedLipschitz

/-!
# Radial moduli and radial profiles

Two conditions let the rate of convergence to an equilibrium `x⋆` of `ẋ = F(x)` vary with the
distance to it.  A *radial modulus* `G` bounds the pairing of the field with the error by a
negative function of the distance alone, `⟦F(x); x - x⋆⟧ ≤ -‖x - x⋆‖ G(‖x - x⋆‖)`.  A *radial
profile* `g` bounds the log norm of the Jacobian, `μ(DF(x)) ≤ -g(‖x - x⋆‖)`, with `g`
nonincreasing; its integral `G(r) = ∫₀ʳ g` is then a radial modulus.

## Definitions

* `RegularPairing.IsRadialModulus p F xstar G` — `G` is a radial modulus for `F` at `xstar`, for
  the regular pairing `p`.
* `IsRadialProfile F DF xstar g` — `g` is a radial profile for `F` at `xstar`, `DF` being the
  derivative of `F` away from `xstar`.

## Main results

* `RegularPairing.isRadialModulus_iff_forall` — for continuous `F`, a radial modulus for one
  regular pairing is one for every regular pairing;
  `ContinuousSystem.IsTrajectoryOn.diniDerivRight_norm_sub_le_of_isRadialModulus` — along every
  trajectory, `D⁺‖x(t) - x⋆‖ ≤ -G(‖x(t) - x⋆‖)` at every time.
* `IsRadialProfile.isRadialModulus` — the integral of a radial profile is a radial modulus; with
  `IsRadialProfile.monotoneOn_integral`, `IsRadialProfile.apply_le_integral_div`,
  `IsRadialProfile.integral_le_iSup_mul`, `IsRadialProfile.tendsto_integral_div` and
  `IsRadialProfile.logNorm_le_neg_iSup`, the properties of `G` and of `g_max = sup g`.
* `IsRadialProfile.oneSidedLipschitz_nonpos` — a field with a radial profile is infinitesimally
  nonexpansive.
* `IsRadialProfile.concaveOn_integral`, `IsRadialProfile.mul_symmetricSaturation_le_integral`,
  `le_div_of_mul_symmetricSaturation_le` — `G` is concave and lies above `c_δ sat_δ` with
  `c_δ = G(δ)/δ`, the largest such coefficient;
  `ContinuousSystem.IsTrajectoryOn.norm_sub_le_linearExponentialDecay_of_isRadialProfile`,
  `ContinuousSystem.IsTrajectoryOn.norm_sub_le_exp_mul_of_isRadialProfile` — the resulting
  linear–exponential bound on the error.

* `travelTime`, `comparisonFlow`, `linearizingCoordinate` — the travel time `T(r) = ∫₀ʳ ds/G(s)`
  in `[0, +∞]`, the comparison flow `ρ` (the inverse of `H(u) = ∫ᵤ^{r₀} ds/G(s)`, extended by
  zero), and the linearizing coordinate `Ψ`; `isTrajectoryOn_comparisonFlow` — `ρ` solves
  `ρ̇ = -G(ρ)`.
* `ContinuousSystem.IsTrajectoryOn.norm_sub_le_comparisonFlow` — `‖x(t) - x⋆‖ ≤ ρ(t)`; with
  `ContinuousSystem.globallyAsymptoticallyStable_of_isRadialModulus`,
  `ContinuousSystem.IsTrajectoryOn.eq_of_travelTime_le`,
  `ContinuousSystem.IsTrajectoryOn.linearizingCoordinate_norm_sub_le` and
  `comparisonFlow_le_linearExponentialDecay_of_mul_symmetricSaturation_le`, the consequences of
  a radial modulus.

All results hold on a real normed space `E`; the trajectory results need `E` complete.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped LogNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Radial moduli and radial profiles -/

namespace RegularPairing

/-- A **radial modulus** for `F` at `xstar`, for the regular pairing `p`: a function `G`,
continuous on `[0, ∞)` with `G(0) = 0` and `G(r) > 0` for `r > 0`, such that
`⟦F(x); x - xstar⟧_p ≤ -‖x - xstar‖ G(‖x - xstar‖)` for each `x ≠ xstar`.  The values of `G` on
negative numbers play no role.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Definition 6.19 (i). -/
@[blueprint "ctds:def:radial-modulus:i"
  (title := "Radial modulus")
  (statement := /-- Let $F : E \to E$, $x^\star \in E$, and let $\pair{\cdot}{\cdot}$ be a regular
    pairing compatible with the norm of $E$ (\cref{def:regularPairing}).  A continuous
    $G : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$ with $G(0) = 0$ and $G(r) > 0$ for $r > 0$ is
    a \emph{radial modulus} for $(F, \|\cdot\|)$ at $x^\star$ if
    \[ \pair{F(x)}{x - x^\star} \le -\|x - x^\star\| \, G\bigl(\|x - x^\star\|\bigr),
      \qquad \text{for each } x \ne x^\star. \]
    For continuous $F$ this does not depend on the pairing
    (\cref{ctds:ex:radial-pairing:i}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Definition~6.19~(i). -/)]
structure IsRadialModulus (p : RegularPairing E) (F : E → E) (xstar : E) (G : ℝ → ℝ) :
    Prop where
  /-- `G` is continuous on `[0, ∞)`. -/
  continuousOn : ContinuousOn G (Ici 0)
  /-- `G` vanishes at `0`. -/
  apply_zero : G 0 = 0
  /-- `G` is positive at every positive radius. -/
  pos : ∀ r > 0, 0 < G r
  /-- The pairing of the field with the error is at most `-‖x - xstar‖ G(‖x - xstar‖)`. -/
  pairing_le : ∀ x ≠ xstar, ⟦F x; x - xstar⟧_p ≤ -‖x - xstar‖ * G ‖x - xstar‖

end RegularPairing

/-- A **radial profile** for `F` at `xstar`: `F` has derivative `DF x` at every `x ≠ xstar`, and
`g`, nonnegative and nonincreasing on `(0, ∞)`, integrable near `0` and positive somewhere (so
that `g_max = sup_{r > 0} g(r) > 0`), bounds the log norm of the Jacobian,
`μ(DF(x)) ≤ -g(‖x - xstar‖)` for each `x ≠ xstar`.  The values of `g` on `(-∞, 0]` play no role.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Definition 6.19 (ii). -/
@[blueprint "ctds:def:radial-modulus:ii"
  (title := "Radial profile")
  (statement := /-- Let $F : E \to E$ be differentiable at every $x \ne x^\star$, with derivative
    $DF(x)$.  A nonincreasing $g : \mathbb{R}_{>0} \to \mathbb{R}_{\ge 0}$, integrable near the
    origin and with
    \[ g_{\max} := \sup_{r > 0} g(r) = \lim_{r \to 0^+} g(r) \in (0, +\infty], \]
    is a \emph{radial profile} for $(F, \|\cdot\|)$ at $x^\star$ if
    \[ \mu\bigl(DF(x)\bigr) \le -g\bigl(\|x - x^\star\|\bigr), \qquad \text{for each }
      x \ne x^\star \]
    (\cref{def:logNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Definition~6.19~(ii). -/)]
structure IsRadialProfile (F : E → E) (DF : E → E →L[ℝ] E) (xstar : E) (g : ℝ → ℝ) :
    Prop where
  /-- `F` has derivative `DF x` at every `x ≠ xstar`. -/
  hasFDerivAt : ∀ x ≠ xstar, HasFDerivAt F (DF x) x
  /-- `g` is nonincreasing on `(0, ∞)`. -/
  antitoneOn : AntitoneOn g (Ioi 0)
  /-- `g` is nonnegative on `(0, ∞)`. -/
  nonneg : ∀ r > 0, 0 ≤ g r
  /-- `g` is integrable near the origin. -/
  integrableAtFilter : IntegrableAtFilter g (𝓝[>] 0)
  /-- `g_max = sup_{r > 0} g(r)` is positive. -/
  exists_pos : ∃ r > 0, 0 < g r
  /-- The log norm of the Jacobian is at most `-g(‖x - xstar‖)`. -/
  logNorm_le : ∀ x ≠ xstar, μ (DF x) ≤ -g ‖x - xstar‖

/-! ## Independence of the pairing -/

namespace RegularPairing

variable {F : E → E} {xstar : E} {G : ℝ → ℝ}

/-- **The radial modulus inequality does not depend on the pairing**: for continuous `F`, `G` is
a radial modulus for `F` at `xstar` for one regular pairing if and only if it is one for every
regular pairing, in particular for the pairing of the norm (the upper pairing).

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.7 (i). -/
@[blueprint "ctds:ex:radial-pairing:i"
  (title := "The radial modulus inequality is independent of the pairing")
  (statement := /-- Let $F : E \to E$ be continuous, $x^\star \in E$, and
    $G : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$.  Then $G$ is a radial modulus for
    $(F, \|\cdot\|)$ at $x^\star$ (\cref{ctds:def:radial-modulus:i}) for one regular pairing
    compatible with the norm if and only if it is one for every such pairing, in particular for
    the upper pairing $\pair{\cdot}{\cdot}_+$ (\cref{def:regularPairing-ofNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.7~(i). -/)
  (proof := /-- ($\Leftarrow$) is immediate.  ($\Rightarrow$): every regular pairing lies below the
    upper pairing (\cref{thm:regularPairing-le-ofNorm}), so it suffices to prove the inequality
    for $\pair{\cdot}{\cdot}_+$.  Fix $x_0 \ne x^\star$, let $u = F(x_0)$, $v = x_0 - x^\star$,
    and $\varphi(h) = \|v + h u\|$, a convex function whose right derivative at $0$ is
    $\pair{u}{v}_+ / \|v\|$ (\cref{def:regularPairing-ofNorm}).  For $h > 0$ let
    $w_h = v + h u$.  By convexity, for $0 < s < h$ the slope $(\varphi(h) - \varphi(0))/h$ is at
    most $(\varphi(h) - \varphi(h - s))/s = -(\|w_h - s u\| - \|w_h\|)/s$; letting $s \to 0^+$
    and multiplying by $\|w_h\|$,
    \[ \|w_h\| \, \frac{\varphi(h) - \varphi(0)}{h} \le -\pair{-u}{w_h}_+ \le \pair{u}{w_h}, \]
    the last step by Deimling's inequality (\cref{thm:regularPairing-le-ofNorm}) for $-u$ and
    subadditivity.  If $w_h \ne 0$, the Lipschitz bound of the pairing in its first argument
    (\cref{lem:regularPairing-abs-sub-le}) and the hypothesis at $y_h = x^\star + w_h$ give
    \[ \pair{u}{w_h} \le -\|w_h\| \, G(\|w_h\|) + \|u - F(y_h)\| \, \|w_h\| . \]
    As $h \to 0^+$, $w_h \to v \ne 0$ and $y_h \to x_0$: the left-hand side of the first
    inequality tends to $\pair{u}{v}_+$, and the right-hand side of the second, by continuity of
    $G$ and $F$, to $-\|v\| \, G(\|v\|)$.  The other conditions on $G$ do not involve the
    pairing. -/)]
theorem isRadialModulus_iff_forall {p : RegularPairing E}
    (hF : Continuous F) :
    p.IsRadialModulus F xstar G ↔ ∀ q : RegularPairing E, q.IsRadialModulus F xstar G := by
  refine ⟨fun hp q => ⟨hp.continuousOn, hp.apply_zero, hp.pos, fun x₀ hx₀ => ?_⟩, fun h => h p⟩
  -- every regular pairing lies below the upper pairing, so it suffices to bound `⟦u; v⟧₊`
  refine (q.le_ofNorm _ _).trans ?_
  set u := F x₀
  set v := x₀ - xstar
  have hv : v ≠ 0 := sub_ne_zero.2 hx₀
  -- `φ(h) = ‖v + h u‖` is convex, with right derivative `⟦u; v⟧₊ / ‖v‖` at `0`
  set φ : ℝ → ℝ := fun h => ‖v + h • u‖ with hφdef
  have hφ : ConvexOn ℝ univ φ := by
    rw [hφdef]
    simpa [Function.comp_def, AffineMap.lineMap_apply, add_comm] using
      (convexOn_univ_norm (E := E)).comp_affineMap (AffineMap.lineMap v (v + u))
  -- for `h > 0`, with `w = v + h u`: `‖w‖ slope φ 0 h ≤ -⟦-u; w⟧₊ ≤ ⟦u; w⟧_p`, since the slopes
  -- of `φ` on `[h - s, h]`, at least `slope φ 0 h`, tend to `-⟦-u; w⟧₊ / ‖w‖` as `s → 0⁺`
  have hslope (h : ℝ) (hh : 0 < h) : ‖v + h • u‖ * slope φ 0 h ≤ p u (v + h • u) := by
    have hlim := (hasDerivWithinAt_iff_tendsto_slope' (x := (0 : ℝ)) (s := Ioi 0)
      (lt_irrefl 0)).1 (hasDerivWithinAt_norm_add_smul (-u) (v + h • u))
    have hle : slope φ 0 h ≤ -derivWithin (fun s : ℝ => ‖v + h • u + s • -u‖) (Ioi 0) 0 := by
      refine le_neg.2 (le_of_tendsto hlim ?_)
      filter_upwards [Ioo_mem_nhdsGT hh] with s hs
      have hsec := hφ.secant_mono_aux3 (mem_univ 0) (mem_univ h) (sub_pos.2 hs.2)
        (sub_lt_self h hs.1)
      simp only [hφdef, sub_zero, sub_sub_cancel, zero_smul, add_zero] at hsec
      rw [show v + (h - s) • u = v + h • u + s • -u by module] at hsec
      simp only [slope_def_field, hφdef, zero_smul, add_zero, sub_zero]
      linarith [show (‖v + h • u‖ - ‖v + h • u + s • -u‖) / s =
        -((‖v + h • u + s • -u‖ - ‖v + h • u‖) / s) by ring]
    calc ‖v + h • u‖ * slope φ 0 h
        ≤ ‖v + h • u‖ * -derivWithin (fun s : ℝ => ‖v + h • u + s • -u‖) (Ioi 0) 0 :=
          mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ = -⟦-u; v + h • u⟧ := by
          rw [show ⟦-u; v + h • u⟧ = ‖v + h • u‖ *
            derivWithin (fun s : ℝ => ‖v + h • u + s • -u‖) (Ioi 0) 0 from
            RegularPairing.ofNorm_apply _ _]
          ring
      _ ≤ p u (v + h • u) := p.neg_ofNorm_neg_le u (v + h • u)
  -- at `y = xstar + w`: `⟦u; w⟧_p ≤ ⟦F(y); w⟧_p + ‖u - F(y)‖ ‖w‖ ≤ -‖w‖ G(‖w‖) + ‖u - F(y)‖ ‖w‖`
  have hup (h : ℝ) (hw : v + h • u ≠ 0) : p u (v + h • u) ≤
      -‖v + h • u‖ * G ‖v + h • u‖ + ‖u - F (xstar + (v + h • u))‖ * ‖v + h • u‖ := by
    have h₁ := hp.pairing_le (xstar + (v + h • u)) (by simpa using hw)
    rw [add_sub_cancel_left] at h₁
    linarith [le_abs_self (p u (v + h • u) - p (F (xstar + (v + h • u))) (v + h • u)),
      p.abs_sub_le u (F (xstar + (v + h • u))) (v + h • u)]
  -- let `h → 0⁺`
  have hw : Tendsto (fun h : ℝ => v + h • u) (𝓝[>] 0) (𝓝 v) := by
    have hc : Continuous fun h : ℝ => v + h • u := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hL : Tendsto (fun h => ‖v + h • u‖ * slope φ 0 h) (𝓝[>] 0) (𝓝 ⟦u; v⟧) := by
    rw [show ⟦u; v⟧ = ‖v‖ * derivWithin φ (Ioi 0) 0 from RegularPairing.ofNorm_apply _ _]
    exact hw.norm.mul ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl 0)).1
      (hasDerivWithinAt_norm_add_smul u v))
  have hR : Tendsto (fun h : ℝ => -‖v + h • u‖ * G ‖v + h • u‖ +
      ‖u - F (xstar + (v + h • u))‖ * ‖v + h • u‖) (𝓝[>] 0)
      (𝓝 (-‖v‖ * G ‖v‖ + ‖u - F (xstar + v)‖ * ‖v‖)) := by
    have hG := (hp.continuousOn ‖v‖ (norm_nonneg v)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hw.norm, Eventually.of_forall fun h => norm_nonneg _⟩)
    have hy : Tendsto (fun h : ℝ => xstar + (v + h • u)) (𝓝[>] 0) (𝓝 (xstar + v)) :=
      tendsto_const_nhds.add hw
    have hFy := (hF.tendsto _).comp hy
    exact (hw.norm.neg.mul hG).add (((tendsto_const_nhds.sub hFy).norm).mul hw.norm)
  have h := le_of_tendsto_of_tendsto hL hR (by
    filter_upwards [hw.eventually_ne hv, self_mem_nhdsWithin] with h hw0 hh
    exact (hslope h hh).trans (hup h hw0))
  rwa [show xstar + v = x₀ from add_sub_cancel xstar x₀, show u - F x₀ = 0 from sub_self _,
    norm_zero, zero_mul, add_zero] at h

end RegularPairing

namespace ContinuousSystem

variable [CompleteSpace E] {Y : Type*} {s : ContinuousSystem E Unit Y} {F : E → E} {xstar : E}
  {p : RegularPairing E} {G : ℝ → ℝ}

/-- **The upper-Dini inequality along every trajectory**: for the time-invariant system
`ẋ = F(x)`, with `F` continuous, `F(xstar) = 0` and a radial modulus `G` at `xstar` for some
regular pairing, every trajectory on `[t₀, t₁]` satisfies `D⁺‖x(t) - xstar‖ ≤ -G(‖x(t) - xstar‖)`
at every `t ∈ [t₀, t₁)`, not merely almost everywhere.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.7 (ii). -/
@[blueprint "ctds:ex:radial-pairing:ii"
  (title := "The upper-Dini inequality of a radial modulus")
  (statement := /-- Let $E$ be complete and consider the time-invariant system $\dot x = F(x)$,
    with $F$ continuous and $F(x^\star) = \mathbf{0}$, and let $G$ be a radial modulus for
    $(F, \|\cdot\|)$ at $x^\star$ (\cref{ctds:def:radial-modulus:i}) for some compatible regular
    pairing.  Every trajectory $x$ on $[t_0, t_1]$ (\cref{def:continuousSystem-isTrajectoryOn})
    satisfies the upper-Dini inequality
    \[ D^{+} \|x(t) - x^\star\| \le -G\bigl(\|x(t) - x^\star\|\bigr) \]
    (\cref{ctds:def:Dini-derivatives}) at every $t \in [t_0, t_1)$, and not merely at almost
    every time.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.7~(ii). -/)
  (proof := /-- $F$ is continuous, so $x$ is a classical solution
    (\cref{thm:continuousSystem-isTrajectoryOn-iff-isIntegralCurveOn-of-continuous}): at every
    $t \in [t_0, t_1)$ the curve $x - x^\star$ has right derivative $F(x(t))$.  By
    \cref{ctds:ex:radial-pairing:i}, $G$ is a radial modulus for the upper pairing
    $\pair{\cdot}{\cdot}_+$.  If $x(t) \ne x^\star$, the upper pairing along a curve
    (\cref{ctds:eq:upper-pairing-curve}) and the radial modulus inequality give
    \[ \|x(t) - x^\star\| \, D^{+} \|x(t) - x^\star\| = \pair{F(x(t))}{x(t) - x^\star}_+
      \le -\|x(t) - x^\star\| \, G\bigl(\|x(t) - x^\star\|\bigr), \]
    and dividing by $\|x(t) - x^\star\| > 0$ gives the inequality.  If $x(t) = x^\star$, the right
    derivative of $x$ at $t$ is $F(x^\star) = \mathbf{0}$, so
    $\|x(t + h) - x^\star\| = o(h)$ as $h \to 0^+$ and
    $D^{+} \|x(t) - x^\star\| = 0 = -G(0)$. -/)]
theorem IsTrajectoryOn.diniDerivRight_norm_sub_le_of_isRadialModulus {x : ℝ → E} {t₀ t₁ : ℝ}
    (hF : ∀ t x, s.F t x () = F x)
    (hFc : Continuous F)
    (hFx : F xstar = 0)
    (hG : p.IsRadialModulus F xstar G)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ t₁)) :
    ∀ t ∈ Ico t₀ t₁, D⁺ (fun r => ‖x r - xstar‖) t ≤ ((-G ‖x t - xstar‖ : ℝ) : EReal) := by
  intro t ht
  -- `F` is continuous, so `x` is a classical solution: `x - xstar` has right derivative `F(x(t))`
  have hc : Continuous (Function.uncurry (s.vectorField fun _ => ())) := by
    have h : Function.uncurry (s.vectorField fun _ => ()) = fun q : ℝ × E => F q.2 := by
      funext ⟨τ, y⟩
      exact hF τ y
    rw [h]
    exact hFc.comp continuous_snd
  have hxd : HasDerivWithinAt (fun r => x r - xstar) (F (x t)) (Ioi t) t := by
    have h : HasDerivWithinAt x (F (x t)) (Icc t₀ t₁) t := by
      simpa [hF] using (isTrajectoryOn_iff_isIntegralCurveOn_of_continuous hc ordConnected_Icc).1
        hx t (Ico_subset_Icc_self ht)
    exact (h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT_of_mem ht)).sub_const xstar
  rcases eq_or_ne (x t) xstar with h | h
  · -- at the equilibrium the right derivative is `F(xstar) = 0`, so `‖x - xstar‖ = o(h)`
    rw [h, sub_self, norm_zero, hG.apply_zero, neg_zero, EReal.coe_zero]
    rw [h, hFx, hasDerivWithinAt_iff_isLittleO] at hxd
    have h0 : HasDerivWithinAt (fun r => ‖x r - xstar‖) 0 (Ioi t) t := by
      rw [hasDerivWithinAt_iff_isLittleO]
      simpa [h] using hxd.norm_left
    rw [diniDerivRight_of_hasDerivWithinAt (hasDerivWithinAt_Ioi_iff_Ici.1 h0), EReal.coe_zero]
  · -- the upper pairing along the curve, and the radial modulus inequality for the upper pairing
    have hr : 0 < ‖x t - xstar‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
    have heq : (‖x t - xstar‖ : EReal) * D⁺ (fun r => ‖x r - xstar‖) t =
        (⟦F (x t); x t - xstar⟧ : EReal) := RegularPairing.norm_mul_diniDerivRight_norm_eq hxd
    have hle := ((RegularPairing.isRadialModulus_iff_forall hFc).1 hG
      (RegularPairing.ofNorm E)).pairing_le (x t) h
    calc D⁺ (fun r => ‖x r - xstar‖) t
        = ((‖x t - xstar‖⁻¹ : ℝ) : EReal) *
            ((‖x t - xstar‖ : EReal) * D⁺ (fun r => ‖x r - xstar‖) t) := by
          rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hr.ne', EReal.coe_one, one_mul]
      _ = ((‖x t - xstar‖⁻¹ * ⟦F (x t); x t - xstar⟧ : ℝ) : EReal) := by
          rw [heq, EReal.coe_mul]
      _ ≤ ((-G ‖x t - xstar‖ : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.2 ((inv_mul_le_iff₀ hr).2 (by linarith))

end ContinuousSystem

/-! ## The radial modulus of a radial profile -/

namespace IsRadialProfile

variable {F : E → E} {DF : E → E →L[ℝ] E} {xstar : E} {g : ℝ → ℝ}

/-- A radial profile is integrable on every interval of `[0, ∞)`: near `0` by hypothesis, and on
`[e, r]` with `e > 0` because it is monotone there. -/
private lemma intervalIntegrable (hg : IsRadialProfile F DF xstar g) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    IntervalIntegrable g volume a b := by
  suffices h : ∀ r, 0 ≤ r → IntervalIntegrable g volume 0 r from (h a ha).symm.trans (h b hb)
  intro r hr
  obtain ⟨s, hs, hgs⟩ := hg.integrableAtFilter
  obtain ⟨ε, hε, hεs⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' zero_lt_one).1 hs
  have hε : (0 : ℝ) < ε := hε
  rcases hr.eq_or_lt with rfl | hr
  · exact IntervalIntegrable.refl
  -- integrable on `(0, e]` with `e < ε`, and monotone, hence integrable, on `[e, r]`
  set e := min (ε / 2) r
  have he : 0 < e := lt_min (by linarith) hr
  have h₁ : IntervalIntegrable g volume 0 e :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le he.le).2 <| hgs.mono_set fun u hu =>
      hεs ⟨hu.1, hu.2.trans_lt ((min_le_left _ _).trans_lt (by linarith))⟩
  have h₂ : IntervalIntegrable g volume e r := by
    refine AntitoneOn.intervalIntegrable (hg.antitoneOn.mono fun u hu => ?_)
    rw [uIcc_of_le (min_le_right _ _)] at hu
    exact he.trans_le hu.1
  exact h₁.trans h₂

/-- On `[y, z]` with `y > 0`, a radial profile is at most `g(y)`, so `∫_y^z g ≤ g(y) (z - y)`. -/
private lemma integral_le_mul (hg : IsRadialProfile F DF xstar g) {y z : ℝ} (hy : 0 < y)
    (hyz : y ≤ z) :
    ∫ s in y..z, g s ≤ g y * (z - y) := by
  rw [intervalIntegral.integral_of_le hyz]
  calc ∫ s in Ioc y z, g s ≤ ∫ _ in Ioc y z, g y :=
        setIntegral_mono_on (hg.intervalIntegrable hy.le (hy.trans_le hyz).le).1
          (integrableOn_const (by simp)) measurableSet_Ioc
          fun u hu => hg.antitoneOn hy (hy.trans hu.1) hu.1.le
    _ = g y * (z - y) := by simp [hyz, mul_comm]

/-- On `(x, y]` with `x ≥ 0`, a radial profile is at least `g(y)`, so `g(y) (y - x) ≤ ∫_x^y g`. -/
private lemma mul_le_integral (hg : IsRadialProfile F DF xstar g) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) :
    g y * (y - x) ≤ ∫ s in x..y, g s := by
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  rw [intervalIntegral.integral_of_le hxy.le]
  simpa [hxy.le] using setIntegral_ge_of_const_le_real measurableSet_Ioc (by simp)
    (fun u hu => hg.antitoneOn (hx.trans_lt hu.1) (hx.trans_lt hxy) hu.2)
    (hg.intervalIntegrable hx (hx.trans hxy.le)).1

/-- **The integral of a radial profile is a radial modulus**: if `g` is a radial profile for `F`
at `xstar`, `F` is continuous at `xstar` and `F(xstar) = 0`, then `G(r) = ∫₀ʳ g` is a radial
modulus for `F` at `xstar`, for every regular pairing.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 6.20. -/
@[blueprint "ctds:lemma:radial-integral"
  (title := "The integral of a radial profile is a radial modulus")
  (latexEnv := "lemma")
  (statement := /-- Let $g$ be a radial profile for $(F, \|\cdot\|)$ at $x^\star$
    (\cref{ctds:def:radial-modulus:ii}), with $F$ continuous at $x^\star$ and
    $F(x^\star) = \mathbf{0}$.  Then $G(r) = \int_0^r g(s) \, ds$ is a radial modulus for
    $(F, \|\cdot\|)$ at $x^\star$ (\cref{ctds:def:radial-modulus:i}), for every regular pairing
    compatible with the norm.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~6.20. -/)
  (proof := /-- $G$ is continuous on $[0, \infty)$ with $G(0) = 0$, $g$ being locally integrable
    there (integrable near $0$, and bounded by $g(\varepsilon)$ on each $[\varepsilon, R]$).  It
    is positive at $r > 0$: $g(r_0) > 0$ for some $r_0 > 0$, and $g \ge g(r_0)$ on
    $(0, r_0]$, so $G(r) \ge \int_0^{\min\{r, r_0\}} g > 0$.

    Fix $x \ne x^\star$, write $v = x - x^\star$ and $r = \|v\|$, and let
    $\varepsilon \in (0, 1)$.  On the segment $z_\alpha = x^\star + \alpha v$,
    $\alpha \in [\varepsilon, 1]$, $F$ is differentiable and $\|z_\alpha - x^\star\| = \alpha r$,
    so $\mu(DF(z_\alpha)) \le -g(\alpha r)$.  Let
    \[ \psi(\alpha) = \pair{F(z_\alpha) - F(z_\varepsilon)}{v}
      + r \bigl(G(\alpha r) - G(\varepsilon r)\bigr), \]
    continuous on $[\varepsilon, 1]$ with $\psi(\varepsilon) = 0$.  At
    $\alpha \in [\varepsilon, 1)$, subadditivity and homogeneity of the pairing bound the right
    difference quotient of the first term by
    $\pair{(F(z_{\alpha + h}) - F(z_\alpha))/h}{v}$, which tends to
    $\pair{DF(z_\alpha) v}{v} \le \mu(DF(z_\alpha)) \|v\|^2 \le -g(\alpha r) \, r^2$
    (\cref{thm:regularPairing-pairing-le-logNorm}; continuity of the pairing in its first
    argument, \cref{lem:regularPairing-continuous-left}); the difference quotient of the second
    term is $r/h$ times $\int_{\alpha r}^{(\alpha + h) r} g$, at most $r^2 g(\alpha r)$ since $g$
    is nonincreasing.  So the right slopes of $\psi$ are eventually below every
    positive number, and the mean value inequality gives $\psi(1) \le 0$, which reads
    \[ \pair{F(x) - F(x^\star + \varepsilon v)}{v} \le -r \int_{\varepsilon r}^{r} g(s) \, ds . \]
    This is the integral mean value formula combined with the pairing bound for an integral,
    carried out one step at a time, as in \cref{thm:regularPairing-logNorm-fderiv-le-iff}; it
    needs neither completeness of $E$ nor continuity of $DF$.  Let $\varepsilon \to 0^+$: the
    left-hand side tends to $\pair{F(x)}{v}$, by continuity of $F$ at $x^\star$, where
    $F(x^\star) = \mathbf{0}$, and of the pairing in its first argument; the right-hand side
    tends to $-r G(r)$, by integrability of $g$ near the origin. -/)]
theorem isRadialModulus (p : RegularPairing E)
    (hFc : ContinuousAt F xstar)
    (hFx : F xstar = 0)
    (hg : IsRadialProfile F DF xstar g) :
    p.IsRadialModulus F xstar (fun r => ∫ s in (0 : ℝ)..r, g s) := by
  set G : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, g s with hGdef
  -- `G` is continuous on `[0, ∞)`, as a primitive of the locally integrable `g`
  have hGc : ContinuousOn G (Ici 0) := fun r (hr : 0 ≤ r) => by
    have hc := intervalIntegral.continuousOn_primitive_interval'
      (hg.intervalIntegrable le_rfl (by linarith : (0 : ℝ) ≤ r + 1)) left_mem_uIcc
    rw [uIcc_of_le (by linarith)] at hc
    refine (hc r ⟨hr, by linarith⟩).mono_of_mem_nhdsWithin (mem_of_superset
      (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (by linarith : r < r + 1)))
      fun u hu => ⟨hu.1, hu.2.le⟩)
  have hG0 : G 0 = 0 := intervalIntegral.integral_same
  refine ⟨hGc, hG0, fun r hr => ?_, fun x hx => ?_⟩
  · -- `G(r) = ∫₀^m g + ∫_m^r g ≥ m g(m) ≥ m g(r₀) > 0` with `m = min r r₀`
    obtain ⟨r₀, hr₀, hgr₀⟩ := hg.exists_pos
    have hm : 0 < min r r₀ := lt_min hr hr₀
    change 0 < ∫ s in (0 : ℝ)..r, g s
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable le_rfl hm.le)
      (hg.intervalIntegrable hm.le hr.le)]
    nlinarith [hg.mul_le_integral le_rfl hm.le, hg.mul_le_integral hm.le (min_le_left r r₀),
      hg.antitoneOn hm hr₀ (min_le_right r r₀), hg.nonneg r hr, sub_nonneg.2 (min_le_left r r₀)]
  set v := x - xstar
  set r := ‖v‖
  have hv : v ≠ 0 := sub_ne_zero.2 hx
  have hr : 0 < r := norm_pos_iff.2 hv
  -- the segment `z(α) = xstar + α v`, along which `‖z(α) - xstar‖ = α r`
  set z : ℝ → E := fun α => xstar + α • v with hzdef
  have hzne (α : ℝ) (hα : 0 < α) : z α ≠ xstar := by
    simpa [z] using smul_ne_zero hα.ne' hv
  have hnorm (α : ℝ) (hα : 0 ≤ α) : ‖z α - xstar‖ = α * r := by
    simp [z, norm_smul, Real.norm_of_nonneg hα, r]
  have hd (α : ℝ) (hα : 0 < α) : HasDerivAt (fun s : ℝ => F (z s)) (DF (z α) v) α := by
    simpa [Function.comp_def] using (hg.hasFDerivAt _ (hzne α hα)).comp_hasDerivAt α
      (((hasDerivAt_id α).smul_const v).const_add xstar)
  -- for `ε ∈ (0, 1)`: `⟦F(x) - F(z(ε)); v⟧ ≤ -r (G(r) - G(ε r))`
  have key (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) :
      p (F x - F (z ε)) v ≤ -r * (G r - G (ε * r)) := by
    -- `ψ(α) = ⟦F(z(α)) - F(z(ε)); v⟧ + r (G(α r) - G(ε r))` starts at `0` and has right slopes
    -- eventually below every positive number, so the mean value inequality gives `ψ(1) ≤ 0`
    let ψ : ℝ → ℝ := fun α => p (F (z α) - F (z ε)) v + r * (G (α * r) - G (ε * r))
    have hψ : ∀ α ∈ Icc ε 1, ψ α ≤ 0 := by
      refine image_le_of_liminf_slope_right_le_deriv_boundary (B := fun _ => 0)
        (B' := fun _ => 0) (fun α hα => ?_) (by simp [ψ]) continuousOn_const
        (fun _ _ => hasDerivWithinAt_const _ _ _) fun α hα ρ hρ => ?_
      · have hα0 : 0 < α := hε.1.trans_le hα.1
        refine ((p.continuous_left v).continuousAt.comp
          ((hd α hα0).continuousAt.sub continuousAt_const)).continuousWithinAt.add
          (continuousWithinAt_const.mul (ContinuousWithinAt.sub ?_ continuousWithinAt_const))
        exact ContinuousWithinAt.comp (g := G) (f := fun β : ℝ => β * r)
          (hGc _ (mul_nonneg hα0.le hr.le)) (continuous_id.mul continuous_const).continuousWithinAt
          fun β (hβ : β ∈ Icc ε 1) => mul_nonneg (hε.1.le.trans hβ.1) hr.le
      · have hα0 : 0 < α := hε.1.trans_le hα.1
        -- the difference quotients of `s ↦ F(z(s))` tend to `DF(z(α)) v`, and Lumer's
        -- inequality with the profile bound gives `⟦DF(z(α)) v; v⟧ ≤ μ(DF(z(α))) r² ≤ -g(α r) r²`
        have hlim := ((p.continuous_left v).tendsto _).comp
          ((hd α hα0).tendsto_slope.mono_left (nhdsGT_le_nhdsNE α))
        have hL : p (DF (z α) v) v < -g (α * r) * r ^ 2 + ρ := by
          have hμ := hg.logNorm_le _ (hzne α hα0)
          rw [hnorm α hα0.le] at hμ
          nlinarith [p.pairing_le_logNorm (DF (z α)) v, sq_nonneg r]
        refine Filter.Eventually.frequently ?_
        filter_upwards [hlim.eventually (gt_mem_nhds hL), self_mem_nhdsWithin]
          with s hs (has : α < s)
        have has' : 0 < s - α := sub_pos.2 has
        -- subadditivity and homogeneity of the pairing in its first argument
        have hsub : p (F (z s) - F (z ε)) v ≤
            (s - α) * p (slope (fun s : ℝ => F (z s)) α s) v + p (F (z α) - F (z ε)) v := by
          rw [slope_def_module, ← p.smul_left _ has'.le, smul_inv_smul₀ has'.ne']
          simpa using p.add_left_le (F (z s) - F (z α)) (F (z α) - F (z ε)) v
        -- `g` is nonincreasing, so `G(s r) - G(α r) ≤ g(α r) (s - α) r`
        have hGs : G (s * r) - G (α * r) ≤ g (α * r) * (s * r - α * r) := by
          rw [hGdef, intervalIntegral.integral_interval_sub_left
            (hg.intervalIntegrable le_rfl (mul_nonneg (hα0.trans has).le hr.le))
            (hg.intervalIntegrable le_rfl (mul_nonneg hα0.le hr.le))]
          exact hg.integral_le_mul (mul_pos hα0 hr) (by nlinarith)
        simp only [Function.comp_apply] at hs
        rw [slope_def_field, div_lt_iff₀ has']
        simp only [ψ]
        nlinarith [mul_lt_mul_of_pos_left hs has', mul_le_mul_of_nonneg_left hGs hr.le]
    have h1 := hψ 1 ⟨hε.2.le, le_rfl⟩
    simp only [ψ, z, v, one_smul, one_mul, add_sub_cancel] at h1
    linarith
  -- let `ε → 0⁺`: `F(z(ε)) → F(xstar) = 0` and `G(ε r) → G(0) = 0`
  have hz : Tendsto z (𝓝[>] 0) (𝓝 xstar) := by
    have hc : Continuous z := by fun_prop
    simpa [z] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun ε => p (F x - F (z ε)) v) (𝓝[>] 0) (𝓝 (p (F x) v)) := by
    simpa [hFx, Function.comp_def] using ((p.continuous_left v).tendsto _).comp
      (tendsto_const_nhds.sub (hFc.tendsto.comp hz))
  have hGε : Tendsto (fun ε => G (ε * r)) (𝓝[>] 0) (𝓝 (G 0)) := by
    refine (hGc 0 le_rfl).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · simpa using ((continuous_id.mul continuous_const).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0)) (f := fun ε : ℝ => ε * r)
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact mul_nonneg hε.le hr.le
  have := le_of_tendsto_of_tendsto hl
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub hGε))
    (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε using key ε hε)
  simpa [hG0] using this

/-- **The radial modulus of a radial profile is nondecreasing**: `G(r) = ∫₀ʳ g` is nondecreasing
on `[0, ∞)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 6.20. -/
@[blueprint "ctds:lemma:radial-integral:monotone"
  (title := "The radial modulus of a radial profile is nondecreasing")
  (statement := /-- If $g$ is a radial profile for $(F, \|\cdot\|)$ at $x^\star$
    (\cref{ctds:def:radial-modulus:ii}), its radial modulus $G(r) = \int_0^r g(s) \, ds$ is
    nondecreasing on $[0, \infty)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~6.20. -/)
  (proof := /-- For $0 \le r_1 \le r_2$, $G(r_2) - G(r_1) = \int_{r_1}^{r_2} g \ge 0$, since
    $g \ge 0$ on $(0, \infty)$ and is integrable on $[r_1, r_2]$. -/)]
theorem monotoneOn_integral (hg : IsRadialProfile F DF xstar g) :
    MonotoneOn (fun r => ∫ s in (0 : ℝ)..r, g s) (Ici 0) := by
  intro a ha b hb hab
  dsimp only
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable le_rfl ha)
    (hg.intervalIntegrable ha hb), le_add_iff_nonneg_right, intervalIntegral.integral_of_le hab]
  exact setIntegral_nonneg measurableSet_Ioc fun u hu => hg.nonneg u ((mem_Ici.1 ha).trans_lt hu.1)

/-- **A radial profile is at most its mean**: `g(r) ≤ (1/r) ∫₀ʳ g` for `r > 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 6.20. -/
@[blueprint "ctds:lemma:radial-integral:average"
  (title := "A radial profile is at most its mean")
  (statement := /-- If $g$ is a radial profile for $(F, \|\cdot\|)$ at $x^\star$
    (\cref{ctds:def:radial-modulus:ii}), then for every $r > 0$
    \[ g(r) \le \frac{1}{r} \int_0^r g(s) \, ds . \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~6.20. -/)
  (proof := /-- $g$ is nonincreasing, so $g(s) \ge g(r)$ for $s \in (0, r]$, and
    $\int_0^r g \ge r g(r)$. -/)]
theorem apply_le_integral_div (hg : IsRadialProfile F DF xstar g) {r : ℝ}
    (hr : 0 < r) :
    g r ≤ (∫ s in (0 : ℝ)..r, g s) / r := by
  rw [le_div_iff₀ hr]
  simpa using hg.mul_le_integral le_rfl hr.le

/-- **The radial modulus of a radial profile grows at most linearly with rate `g_max`**:
`G(r) ≤ g_max r` for `r ≥ 0`, with `g_max = sup_{s > 0} g(s)` in `EReal`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 6.20. -/
@[blueprint "ctds:lemma:radial-integral:le-gmax"
  (title := "The radial modulus of a radial profile is at most $g_{\\max} r$")
  (statement := /-- If $g$ is a radial profile for $(F, \|\cdot\|)$ at $x^\star$
    (\cref{ctds:def:radial-modulus:ii}), with $g_{\max} = \sup_{s > 0} g(s) \in (0, +\infty]$,
    then its radial modulus satisfies $G(r) = \int_0^r g(s) \, ds \le g_{\max} \, r$ for every
    $r \ge 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~6.20. -/)
  (proof := /-- If $g_{\max} = +\infty$ there is nothing to prove at $r > 0$, and both sides
    vanish at $r = 0$.  Otherwise $g \le g_{\max}$ on $(0, r]$, so
    $\int_0^r g \le g_{\max} r$. -/)]
theorem integral_le_iSup_mul (hg : IsRadialProfile F DF xstar g) {r : ℝ}
    (hr : 0 ≤ r) :
    ((∫ s in (0 : ℝ)..r, g s : ℝ) : EReal) ≤ (⨆ s ∈ Ioi (0 : ℝ), (g s : EReal)) * r := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  by_cases htop : ⨆ s ∈ Ioi (0 : ℝ), (g s : EReal) = ⊤
  · rw [htop, EReal.top_mul_coe_of_pos hr]
    exact le_top
  -- otherwise `g_max` is a real number `m`, positive since `g` is positive somewhere
  obtain ⟨r₀, hr₀, hgr₀⟩ := hg.exists_pos
  have hbot : ⨆ s ∈ Ioi (0 : ℝ), (g s : EReal) ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot (g r₀))
      (le_iSup₂_of_le (f := fun s (_ : s ∈ Ioi (0 : ℝ)) => (g s : EReal)) r₀ hr₀ le_rfl)
  set m := (⨆ s ∈ Ioi (0 : ℝ), (g s : EReal)).toReal
  rw [← EReal.coe_toReal htop hbot, ← EReal.coe_mul, EReal.coe_le_coe_iff,
    intervalIntegral.integral_of_le hr.le]
  have hm : ∀ s ∈ Ioc 0 r, g s ≤ m := fun s hs => by
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal htop hbot]
    exact le_iSup₂_of_le (f := fun s (_ : s ∈ Ioi (0 : ℝ)) => (g s : EReal)) s hs.1 le_rfl
  calc ∫ s in Ioc 0 r, g s ≤ ∫ _ in Ioc 0 r, m :=
        setIntegral_mono_on (hg.intervalIntegrable le_rfl hr.le).1 (integrableOn_const (by simp))
          measurableSet_Ioc hm
    _ = m * r := by simp [hr.le, mul_comm]

/-- **The equilibrium rate of a radial profile**: `G(r)/r → g_max` as `r → 0⁺`, with
`g_max = sup_{s > 0} g(s)` in `EReal`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 6.20. -/
@[blueprint "ctds:lemma:radial-integral:tendsto-gmax"
  (title := "The equilibrium rate of a radial profile")
  (statement := /-- If $g$ is a radial profile for $(F, \|\cdot\|)$ at $x^\star$
    (\cref{ctds:def:radial-modulus:ii}), with $g_{\max} = \sup_{s > 0} g(s) \in (0, +\infty]$,
    then its radial modulus $G(r) = \int_0^r g(s) \, ds$ satisfies
    \[ \lim_{r \to 0^+} \frac{G(r)}{r} = g_{\max} . \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~6.20. -/)
  (proof := /-- For $r > 0$, $g(r) \le G(r)/r$ (\cref{ctds:lemma:radial-integral:average}) and
    $G(r)/r \le g_{\max}$ (\cref{ctds:lemma:radial-integral:le-gmax}).  Since $g$ is
    nonincreasing on $(0, \infty)$, $g(r) \to \sup_{s > 0} g(s) = g_{\max}$ as $r \to 0^+$, and
    the squeeze gives the limit. -/)]
theorem tendsto_integral_div (hg : IsRadialProfile F DF xstar g) :
    Tendsto (fun r => (((∫ s in (0 : ℝ)..r, g s) / r : ℝ) : EReal)) (𝓝[>] 0)
      (𝓝 (⨆ s ∈ Ioi (0 : ℝ), (g s : EReal))) := by
  -- `g` is nonincreasing, so `g(r) → g_max` as `r → 0⁺`
  have hlim : Tendsto (fun r => (g r : EReal)) (𝓝[>] 0) (𝓝 (⨆ s ∈ Ioi (0 : ℝ), (g s : EReal))) := by
    refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
    · obtain ⟨s, hs, hbs⟩ := lt_biSup_iff.1 hb
      filter_upwards [Ioo_mem_nhdsGT hs] with r hr
      exact hbs.trans_le (EReal.coe_le_coe_iff.2 (hg.antitoneOn hr.1 hs hr.2.le))
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact (le_iSup₂_of_le (f := fun s (_ : s ∈ Ioi (0 : ℝ)) => (g s : EReal)) r hr
        le_rfl).trans_lt hb
  -- squeeze: `g(r) ≤ G(r)/r ≤ g_max`
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact EReal.coe_le_coe_iff.2 (hg.apply_le_integral_div hr)
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [EReal.coe_div, EReal.div_le_iff_le_mul (EReal.coe_pos.2 hr) (EReal.coe_ne_top r), mul_comm]
    exact hg.integral_le_iSup_mul hr.le

/-- **The profile bound at the equilibrium**: if `DF` is continuous at `xstar`, then
`μ(DF(xstar)) ≤ -g_max`, with `g_max = sup_{r > 0} g(r)` in `EReal`; in particular `g_max` is
finite.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 6.20. -/
@[blueprint "ctds:lemma:radial-integral:at-equilibrium"
  (title := "The radial profile bound at the equilibrium")
  (statement := /-- Let $E$ be nontrivial and $g$ a radial profile for $(F, \|\cdot\|)$ at
    $x^\star$ (\cref{ctds:def:radial-modulus:ii}), with $g_{\max} = \sup_{r > 0} g(r)$.  If
    $DF$ is continuous at $x^\star$ (for instance, $F$ continuously differentiable on $E$), then
    the profile bound extends to $x^\star$:
    \[ \mu\bigl(DF(x^\star)\bigr) \le -g_{\max} , \]
    so that $g_{\max} < +\infty$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~6.20. -/)
  (proof := /-- The log norm is $1$-Lipschitz (\cref{lem:abs-logNorm-sub-logNorm-le}), so
    $\mu(DF(x)) \to \mu(DF(x^\star))$ as $x \to x^\star$.  Fix a unit vector $u$ ($E$ is
    nontrivial).  For $r > 0$, $\mu(DF(x^\star + r u)) \le -g(r)$, and as $r \to 0^+$ the left
    side tends to $\mu(DF(x^\star))$ and $g(r)$ to $g_{\max}$ ($g$ is nonincreasing).  Hence
    $\mu(DF(x^\star)) \le -g_{\max}$. -/)]
theorem logNorm_le_neg_iSup [Nontrivial E] (hg : IsRadialProfile F DF xstar g)
    (hDF : ContinuousAt DF xstar) :
    (μ (DF xstar) : EReal) ≤ -⨆ r ∈ Ioi (0 : ℝ), (g r : EReal) := by
  rw [EReal.le_neg]
  refine iSup₂_le fun s hs => ?_
  rw [← EReal.coe_neg, EReal.coe_le_coe_iff]
  -- along `xstar + r u`, `u` a unit vector: `μ(DF) ≤ -g(r) ≤ -g(s)` for `r ≤ s`, and
  -- `μ(DF) → μ(DF(xstar))` as `r → 0⁺`
  obtain ⟨u, hu⟩ := exists_norm_eq E zero_le_one
  have hz : Tendsto (fun r : ℝ => xstar + r • u) (𝓝[>] 0) (𝓝 xstar) := by
    have hc : Continuous fun r : ℝ => xstar + r • u := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto (((continuous_logNorm.tendsto _).comp (hDF.tendsto.comp hz)).neg) ?_
  filter_upwards [Ioo_mem_nhdsGT hs] with r hr
  have hne : xstar + r • u ≠ xstar := by
    simp [hr.1.ne', ← norm_pos_iff, hu]
  have hμ := hg.logNorm_le _ hne
  rw [add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_of_nonneg hr.1.le] at hμ
  simp only [Function.comp_apply]
  linarith [hg.antitoneOn hr.1 hs hr.2.le]

/-! ## A radial profile makes the field nonexpansive -/

/-- A field with a radial profile is continuous as soon as it is continuous at `xstar`: it is
differentiable everywhere else. -/
private lemma continuous_of_continuousAt (hg : IsRadialProfile F DF xstar g)
    (hFc : ContinuousAt F xstar) :
    Continuous F :=
  continuous_iff_continuousAt.2 fun y => by
    rcases eq_or_ne y xstar with rfl | hy
    · exact hFc
    · exact (hg.hasFDerivAt y hy).continuousAt

/-- On a segment avoiding `xstar`, the increment of a field with a radial profile has nonpositive
pairing with the increment of the argument: the segment has an open convex neighbourhood avoiding
`xstar`, on which `μ(DF) ≤ -g ≤ 0`. -/
private lemma pairing_sub_nonpos (hg : IsRadialProfile F DF xstar g) {a b : E}
    (hab : xstar ∉ segment ℝ b a) :
    ⟦F a - F b; a - b⟧ ≤ 0 := by
  rcases eq_or_ne a b with rfl | hab'
  · simp
  have : Nontrivial E := ⟨⟨a, b, hab'⟩⟩
  -- the neighbourhood: the thickening of the segment by its distance from `xstar`
  have hne : (segment ℝ b a).Nonempty := ⟨b, left_mem_segment ℝ b a⟩
  have hcl : IsClosed (segment ℝ b a) := by
    rw [segment_eq_image']
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  have hδ : 0 < Metric.infDist xstar (segment ℝ b a) := (hcl.notMem_iff_infDist_pos hne).1 hab
  have hC (z : E) (hz : z ∈ Metric.thickening (Metric.infDist xstar (segment ℝ b a))
      (segment ℝ b a)) : z ≠ xstar := by
    rintro rfl
    exact lt_irrefl _ ((Metric.mem_thickening_iff_infDist_lt hne).1 hz)
  have hmem := Metric.self_subset_thickening hδ (segment ℝ b a)
  have h := ((RegularPairing.ofNorm E).logNorm_fderiv_le_iff Metric.isOpen_thickening
    ((convex_segment b a).thickening _) (fun z hz => hg.hasFDerivAt z (hC z hz)) 0).1
    (fun z hz => (hg.logNorm_le z (hC z hz)).trans
      (neg_nonpos.2 (hg.nonneg _ (norm_pos_iff.2 (sub_ne_zero.2 (hC z hz))))))
    a (hmem (right_mem_segment ℝ b a)) b (hmem (left_mem_segment ℝ b a))
  simpa using h

/-- **A field with a radial profile is infinitesimally nonexpansive**: if `g` is a radial profile
for `F` at `xstar` and `F` is continuous at `xstar`, then `osL(F) ≤ 0` on `E`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4. -/
@[blueprint "ctds:sec:strictly-contracting:nonexpansive"
  (title := "A radial profile implies infinitesimal nonexpansivity")
  (statement := /-- Let $g$ be a radial profile for $(F, \|\cdot\|)$ at $x^\star$
    (\cref{ctds:def:radial-modulus:ii}), with $F$ continuous at $x^\star$.  Then $F$ is
    infinitesimally nonexpansive: $\operatorname{osL}(F) \le 0$ on $E$
    (\cref{def:oneSidedLipschitz}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~6.4. -/)
  (proof := /-- By \cref{thm:oneSidedLipschitz-le-iff} it suffices to show
    $\pair{F(x) - F(y)}{x - y}_+ \le 0$ for all $x, y$.  On a segment not containing $x^\star$,
    $F$ is differentiable with $\mu(DF) \le -g \le 0$; the segment has an open convex
    neighbourhood avoiding $x^\star$ (its thickening by its distance from $x^\star$), on which
    \cref{thm:regularPairing-logNorm-fderiv-le-iff} with the bound $0$ gives
    $\pair{F(a) - F(b)}{a - b}_+ \le 0$ for its endpoints $a, b$.  If the segment from $y$ to $x$
    passes through $x^\star$, write $d = x - y$, $z(t) = y + t d$ and $x^\star = z(\theta)$ with
    $\theta \in [0, 1]$.  For $\varepsilon \in (0, 1)$, split the segment at
    $a = z((1 - \varepsilon) \theta)$ and $b = z(\theta + \varepsilon (1 - \theta))$: by
    subadditivity of the pairing,
    \[ \pair{F(x) - F(y)}{d}_+ \le \pair{F(x) - F(b)}{d}_+ + \pair{F(b) - F(a)}{d}_+
      + \pair{F(a) - F(y)}{d}_+ . \]
    Each outer term is at most $0$: either its piece is a single point ($\theta = 0$, resp.
    $\theta = 1$), or the piece avoids $x^\star$ and has direction a positive multiple of $d$, so
    the segment bound applies after homogeneity of the pairing in its second argument.  The
    middle term tends to $\pair{F(x^\star) - F(x^\star)}{d}_+ = 0$ as $\varepsilon \to 0^+$, by
    continuity of $F$ (continuous at $x^\star$, differentiable elsewhere) and of the pairing in
    its first argument (\cref{lem:regularPairing-continuous-left}). -/)]
theorem oneSidedLipschitz_nonpos (hFc : ContinuousAt F xstar)
    (hg : IsRadialProfile F DF xstar g) :
    osL F ≤ 0 := by
  have hF := hg.continuous_of_continuousAt hFc
  rw [← EReal.coe_zero, oneSidedLipschitz_le_iff]
  intro x _ y _
  rw [zero_mul]
  -- a segment avoiding `xstar`
  by_cases hseg : xstar ∈ segment ℝ y x
  swap
  · exact hg.pairing_sub_nonpos hseg
  rcases eq_or_ne x y with rfl | hxy
  · simp
  -- `xstar = z(θ)` on the line `z(t) = y + t d`, `d = x - y`
  set d := x - y
  have hd : d ≠ 0 := sub_ne_zero.2 hxy
  obtain ⟨θ, hθ, hθx⟩ : ∃ θ ∈ Icc (0 : ℝ) 1, y + θ • d = xstar := by
    rwa [segment_eq_image'] at hseg
  set z : ℝ → E := fun t => y + t • d with hzdef
  -- a piece `[z(a), z(b)]` of the line avoiding `xstar` has `⟦F(z(b)) - F(z(a)); d⟧ ≤ 0`
  have hpiece (a b : ℝ) (hab : a ≤ b) (h : a = b ∨ θ ∉ Icc a b) :
      ⟦F (z b) - F (z a); d⟧ ≤ 0 := by
    rcases hab.eq_or_lt with rfl | hab
    · rw [sub_self, RegularPairing.zero_left]
    have hzs : xstar ∉ segment ℝ (z a) (z b) := by
      rw [segment_eq_image']
      rintro ⟨s, hs, hzs⟩
      have hθs : (a + s * (b - a)) • d = θ • d := by
        apply add_left_cancel (a := y)
        rw [hθx, ← hzs]
        simp only [z]
        module
      have hθs := smul_left_injective ℝ hd hθs
      refine h.resolve_left hab.ne ⟨?_, ?_⟩ <;> nlinarith [hs.1, hs.2]
    have h' := hg.pairing_sub_nonpos hzs
    rw [show z b - z a = (b - a) • d by simp only [z]; module,
      (RegularPairing.ofNorm E).smul_right _ (sub_pos.2 hab).le] at h'
    exact nonpos_of_mul_nonpos_right h' (sub_pos.2 hab)
  -- split at `z((1 - ε) θ)` and `z(θ + ε (1 - θ))`: the outer pieces avoid `xstar`
  have hsplit (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) :
      ⟦F x - F y; d⟧ ≤ ⟦F (z (θ + ε * (1 - θ))) - F (z ((1 - ε) * θ)); d⟧ := by
    set a := (1 - ε) * θ
    set b := θ + ε * (1 - θ)
    have h₁ : ⟦F (z a) - F (z 0); d⟧ ≤ 0 := by
      refine hpiece 0 a (by nlinarith [hθ.1, hε.2]) ?_
      rcases hθ.1.eq_or_lt with h | h
      · exact Or.inl (by simp [a, ← h])
      · exact Or.inr fun hm => by nlinarith [hm.2, hε.1]
    have h₃ : ⟦F (z 1) - F (z b); d⟧ ≤ 0 := by
      refine hpiece b 1 (by nlinarith [hθ.2, hε.2]) ?_
      rcases hθ.2.eq_or_lt with h | h
      · exact Or.inl (by simp [b, h])
      · exact Or.inr fun hm => by nlinarith [hm.1, hε.1]
    have hz : F x - F y = (F (z 1) - F (z b)) + ((F (z b) - F (z a)) + (F (z a) - F (z 0))) := by
      rw [show z 1 = x by simp [z, d], show z 0 = y by simp [z]]
      abel
    -- subadditivity of the pairing in its first argument, twice
    have h₂ := (RegularPairing.ofNorm E).add_left_le (F (z 1) - F (z b))
      ((F (z b) - F (z a)) + (F (z a) - F (z 0))) d
    have h₂' := (RegularPairing.ofNorm E).add_left_le (F (z b) - F (z a)) (F (z a) - F (z 0)) d
    rw [hz]
    linarith
  -- the middle piece tends to `⟦F(xstar) - F(xstar); d⟧ = 0` as `ε → 0⁺`
  have hc : Continuous fun ε : ℝ => ⟦F (z (θ + ε * (1 - θ))) - F (z ((1 - ε) * θ)); d⟧ :=
    ((RegularPairing.ofNorm E).continuous_left d).comp
      ((hF.comp (by fun_prop)).sub (hF.comp (by fun_prop)))
  refine ge_of_tendsto ?_
    (by filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε using hsplit ε hε)
  have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [zero_mul, add_zero, sub_zero, one_mul, sub_self, RegularPairing.zero_left] at h
  exact h

/-! ## The saturated bound of a radial profile -/

/-- **The radial modulus of a radial profile is concave**: `G(r) = ∫₀ʳ g` is concave on
`[0, ∞)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.25. -/
@[blueprint "ctds:rem:radial-profile:concave"
  (title := "The radial modulus of a radial profile is concave")
  (statement := /-- If $g$ is a radial profile for $(F, \|\cdot\|)$ at $x^\star$
    (\cref{ctds:def:radial-modulus:ii}), its radial modulus $G(r) = \int_0^r g(s) \, ds$ is
    concave on $[0, \infty)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~6.25. -/)
  (proof := /-- For $0 \le r_1 < r < r_2$, the slope $(G(r) - G(r_1))/(r - r_1)$ is the mean of
    $g$ over $[r_1, r]$, at least $g(r)$, and $(G(r_2) - G(r))/(r_2 - r)$ is the mean of $g$ over
    $[r, r_2]$, at most $g(r)$, since $g$ is nonincreasing.  Nonincreasing slopes characterize
    concave functions. -/)]
theorem concaveOn_integral (hg : IsRadialProfile F DF xstar g) :
    ConcaveOn ℝ (Ici 0) (fun r => ∫ s in (0 : ℝ)..r, g s) := by
  refine concaveOn_of_slope_anti_adjacent (convex_Ici 0) fun {x y z} hx hz hxy hyz => ?_
  have hx : 0 ≤ x := hx
  have hy : 0 < y := hx.trans_lt hxy
  rw [intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable le_rfl hz)
      (hg.intervalIntegrable le_rfl hy.le),
    intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable le_rfl hy.le)
      (hg.intervalIntegrable le_rfl hx)]
  -- both slopes are means of `g`, the first at most `g(y)`, the second at least `g(y)`
  calc (∫ s in y..z, g s) / (z - y) ≤ g y :=
        (div_le_iff₀ (sub_pos.2 hyz)).2 (hg.integral_le_mul hy hyz.le)
    _ ≤ (∫ s in x..y, g s) / (y - x) :=
        (le_div_iff₀ (sub_pos.2 hxy)).2 (hg.mul_le_integral hx hxy.le)

/-- **The saturated lower bound of the radial modulus of a radial profile**: for `δ > 0` and
`c_δ = G(δ)/δ`, `G(r) ≥ c_δ sat_δ(r)` for every `r ≥ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.25. -/
@[blueprint "ctds:rem:radial-profile:saturation"
  (title := "Saturated lower bound of the radial modulus of a radial profile")
  (statement := /-- Let $g$ be a radial profile for $(F, \|\cdot\|)$ at $x^\star$
    (\cref{ctds:def:radial-modulus:ii}), with radial modulus $G(r) = \int_0^r g(s) \, ds$, and
    let $\delta > 0$ and $c_\delta = G(\delta)/\delta$.  Then
    \[ G(r) \ge c_\delta \operatorname{sat}_{\delta}(r), \qquad r \ge 0 \]
    (\cref{ctds:ex:linear-exponential-decay:symmetric-saturation}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~6.25. -/)
  (proof := /-- For $r \ge 0$, $\operatorname{sat}_\delta(r) = \min\{r, \delta\}$
    (\cref{ctds:ex:linear-exponential-decay:i:saturation-nonneg}).  If $r \le \delta$, concavity
    of $G$ (\cref{ctds:rem:radial-profile:concave}) with $G(0) = 0$ gives
    $G(r) \ge (r/\delta) G(\delta) = c_\delta r$.  If $r > \delta$, monotonicity
    (\cref{ctds:lemma:radial-integral:monotone}) gives $G(r) \ge G(\delta) = c_\delta \delta$. -/)]
theorem mul_symmetricSaturation_le_integral (hg : IsRadialProfile F DF xstar g) {δ r : ℝ}
    (hδ : 0 < δ)
    (hr : 0 ≤ r) :
    (∫ s in (0 : ℝ)..δ, g s) / δ * symmetricSaturation δ r ≤ ∫ s in (0 : ℝ)..r, g s := by
  rw [symmetricSaturation_of_nonneg hr]
  rcases le_total r δ with h | h
  · -- concavity between `0` and `δ`, where `G(0) = 0`
    have hc := hg.concaveOn_integral.2 (mem_Ici.2 le_rfl) (mem_Ici.2 hδ.le)
      (sub_nonneg.2 ((div_le_one hδ).2 h)) (div_nonneg hr hδ.le) (sub_add_cancel 1 (r / δ))
    simp only [intervalIntegral.integral_same, smul_eq_mul, mul_zero, zero_add,
      div_mul_cancel₀ r hδ.ne'] at hc
    rw [min_eq_left h]
    linarith [show (∫ s in (0 : ℝ)..δ, g s) / δ * r = r / δ * ∫ s in (0 : ℝ)..δ, g s by ring]
  · rw [min_eq_right h, div_mul_cancel₀ _ hδ.ne']
    exact hg.monotoneOn_integral (mem_Ici.2 hδ.le) (mem_Ici.2 hr) h

end IsRadialProfile

/-- **`c_δ = G(δ)/δ` is the largest saturated coefficient**: if `c sat_δ(r) ≤ G(r)` for every
`r ≥ 0`, then `c ≤ G(δ)/δ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.25. -/
@[blueprint "ctds:rem:radial-profile:largest"
  (title := "The largest coefficient of a saturated lower bound")
  (statement := /-- Let $G : \mathbb{R} \to \mathbb{R}$, $\delta > 0$ and $c \in \mathbb{R}$.  If
    $c \operatorname{sat}_{\delta}(r) \le G(r)$ for every $r \ge 0$
    (\cref{ctds:ex:linear-exponential-decay:symmetric-saturation}), then
    $c \le G(\delta)/\delta$: the coefficient $c_\delta = G(\delta)/\delta$ of
    \cref{ctds:rem:radial-profile:saturation} is the largest one.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~6.25. -/)
  (proof := /-- At $r = \delta$, $\operatorname{sat}_\delta(\delta) = \delta$
    (\cref{ctds:ex:linear-exponential-decay:i:saturation-nonneg}), so $c \delta \le G(\delta)$;
    divide by $\delta > 0$. -/)]
theorem le_div_of_mul_symmetricSaturation_le {G : ℝ → ℝ} {δ c : ℝ}
    (hδ : 0 < δ)
    (hG : ∀ r ≥ 0, c * symmetricSaturation δ r ≤ G r) :
    c ≤ G δ / δ := by
  have h := hG δ hδ.le
  rw [symmetricSaturation_of_nonneg hδ.le, min_self] at h
  exact (le_div_iff₀ hδ).2 h

namespace ContinuousSystem

variable [CompleteSpace E] {Y : Type*} {s : ContinuousSystem E Unit Y} {F : E → E}
  {DF : E → E →L[ℝ] E} {xstar : E} {g : ℝ → ℝ}

/-- **Linear–exponential decay from a radial profile**: for the time-invariant system
`ẋ = F(x)` with a radial profile `g` at the equilibrium `xstar`, `F` continuous at `xstar`, and
`δ > 0`, every trajectory on `[0, ∞)` satisfies `‖x(t) - xstar‖ ≤ led(t; ‖x(0) - xstar‖, δ, c_δ)`
with `c_δ = G(δ)/δ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.25. -/
@[blueprint "ctds:rem:radial-profile:led"
  (title := "Linear--exponential decay from a radial profile")
  (statement := /-- Let $E$ be complete and consider the time-invariant system $\dot x = F(x)$,
    with $F(x^\star) = \mathbf{0}$ and $F$ continuous at $x^\star$, and let $g$ be a radial
    profile for $(F, \|\cdot\|)$ at $x^\star$ (\cref{ctds:def:radial-modulus:ii}) with radial
    modulus $G(r) = \int_0^r g(s) \, ds$.  For $\delta > 0$ and $c_\delta = G(\delta)/\delta$,
    every trajectory $x$ on $[0, \infty)$ (\cref{def:continuousSystem-isTrajectoryOn})
    satisfies
    \[ \|x(t) - x^\star\| \le \operatorname{led}\bigl(t; \|x(0) - x^\star\|, \delta,
      c_\delta\bigr), \qquad t \ge 0 \]
    (\cref{ctds:def:linear-exponential-decay}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~6.25. -/)
  (proof := /-- $F$ is continuous: differentiable away from $x^\star$ and continuous at
    $x^\star$.  By \cref{ctds:lemma:radial-integral}, $G$ is a radial modulus for $F$ at
    $x^\star$; in particular $c_\delta = G(\delta)/\delta > 0$.  By
    \cref{ctds:ex:radial-pairing:ii} on each $[0, T]$ and
    \cref{ctds:rem:radial-profile:saturation}, $z(t) = \|x(t) - x^\star\|$ satisfies
    \[ D^{+} z(t) \le -G\bigl(z(t)\bigr) \le -c_\delta \operatorname{sat}_{\delta}\bigl(z(t)\bigr)
      \]
    at every $t \ge 0$; $z$ is continuous
    (\cref{lem:continuousSystem-isTrajectoryOn-continuousOn}).  The linear--exponential
    comparison (\cref{ctds:ex:linear-exponential-decay:i:comparison}) with $h_0 = z(0)$,
    $h_1 = \delta$ and $c = c_\delta$ gives the bound. -/)]
theorem IsTrajectoryOn.norm_sub_le_linearExponentialDecay_of_isRadialProfile {x : ℝ → E}
    {δ : ℝ}
    (hF : ∀ t x, s.F t x () = F x)
    (hFc : ContinuousAt F xstar)
    (hFx : F xstar = 0)
    (hg : IsRadialProfile F DF xstar g)
    (hδ : 0 < δ)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0)) :
    ∀ t ∈ Ici (0 : ℝ), ‖x t - xstar‖ ≤
      linearExponentialDecay t ‖x 0 - xstar‖ δ ((∫ r in (0 : ℝ)..δ, g r) / δ) := by
  have hFcont := hg.continuous_of_continuousAt hFc
  have hG := hg.isRadialModulus (RegularPairing.ofNorm E) hFc hFx
  -- `D⁺‖x(t) - xstar‖ ≤ -G(‖x(t) - xstar‖) ≤ -c_δ sat_δ(‖x(t) - xstar‖)`, then the comparison
  refine le_linearExponentialDecay_of_diniDerivRight_le (norm_nonneg _) hδ
    (div_pos (hG.pos δ hδ) hδ) ((hx.continuousOn ordConnected_Ici).sub continuousOn_const).norm
    le_rfl fun t (ht : 0 ≤ t) => ?_
  refine (hx.mono (fun u hu => ht.trans hu.1 : Icc t (t + 1) ⊆ Ici 0)
    |>.diniDerivRight_norm_sub_le_of_isRadialModulus hF hFcont hFx hG t
      ⟨le_rfl, by linarith⟩).trans ?_
  exact EReal.coe_le_coe_iff.2
    (by linarith [hg.mul_symmetricSaturation_le_integral hδ (norm_nonneg (x t - xstar))])

/-- **The local exponential estimate of a radial profile**: under the hypotheses of
`IsTrajectoryOn.norm_sub_le_linearExponentialDecay_of_isRadialProfile`, a trajectory on `[0, ∞)`
starting within `δ` of `xstar` satisfies `‖x(t) - xstar‖ ≤ e^{-c_δ t} ‖x(0) - xstar‖` with
`c_δ = G(δ)/δ`: the local exponential estimate with overshoot factor `1` and rate `c_δ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.25. -/
@[blueprint "ctds:rem:radial-profile:local-exponential"
  (title := "Local exponential estimate from a radial profile")
  (statement := /-- Under the hypotheses of \cref{ctds:rem:radial-profile:led}, every trajectory
    $x$ on $[0, \infty)$ with $\|x(0) - x^\star\| \le \delta$ satisfies
    \[ \|x(t) - x^\star\| \le e^{-c_\delta t} \, \|x(0) - x^\star\|, \qquad t \ge 0, \]
    the local exponential estimate with overshoot factor $\kappa = 1$ and rate
    $c = c_\delta$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~6.25. -/)
  (proof := /-- By \cref{ctds:rem:radial-profile:led}; for $h_0 = \|x(0) - x^\star\| \le \delta$
    the linear--exponential decay function is $h_0 e^{-c_\delta t}$
    (\cref{ctds:def:linear-exponential-decay:of-le}), with $c_\delta > 0$ as there. -/)]
theorem IsTrajectoryOn.norm_sub_le_exp_mul_of_isRadialProfile {x : ℝ → E} {δ : ℝ}
    (hF : ∀ t x, s.F t x () = F x)
    (hFc : ContinuousAt F xstar)
    (hFx : F xstar = 0)
    (hg : IsRadialProfile F DF xstar g)
    (hδ : 0 < δ)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hx₀ : ‖x 0 - xstar‖ ≤ δ) :
    ∀ t ∈ Ici (0 : ℝ), ‖x t - xstar‖ ≤
      Real.exp (-((∫ r in (0 : ℝ)..δ, g r) / δ) * t) * ‖x 0 - xstar‖ := by
  intro t ht
  have hc := div_pos ((hg.isRadialModulus (RegularPairing.ofNorm E) hFc hFx).pos δ hδ) hδ
  -- below the threshold `δ` the linear–exponential decay function is the exponential
  calc ‖x t - xstar‖
      ≤ linearExponentialDecay t ‖x 0 - xstar‖ δ ((∫ r in (0 : ℝ)..δ, g r) / δ) :=
        hx.norm_sub_le_linearExponentialDecay_of_isRadialProfile hF hFc hFx hg hδ t ht
    _ = Real.exp (-((∫ r in (0 : ℝ)..δ, g r) / δ) * t) * ‖x 0 - xstar‖ := by
        rw [linearExponentialDecay_of_le hδ hc hx₀ ht, mul_comm]

end ContinuousSystem

/-! ## The comparison flow of a radial modulus -/

section ComparisonFlow

open scoped ENNReal

/-- The **travel time** of the comparison flow `ρ̇ = -G(ρ)` from the radius `r` to `0`:
`T(r) = ∫₀ʳ ds / G(s)`, an improper integral with values in `[0, +∞]` (the lower Lebesgue
integral of `1 / G` over `(0, r]`).  It is `0` for `r ≤ 0`; for `r > 0` and `G` positive and
continuous on `(0, ∞)` it lies in `(0, +∞]` (`travelTime_pos`).

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.21 (i),
equation (6.51). -/
@[blueprint "ctds:eq:radial-travel-time"
  (title := "Travel time")
  (statement := /-- Let $G : \mathbb{R} \to \mathbb{R}$.  The \emph{travel time} of $G$ at
    $r \in \mathbb{R}$ is
    \[ T(r) = \int_0^{r} \frac{ds}{G(s)} \in [0, +\infty], \]
    the lower Lebesgue integral of $s \mapsto \max\{1/G(s), 0\}$ over $(0, r]$.  It vanishes for
    $r \le 0$; for $r > 0$ and $G$ positive and continuous on $(0, \infty)$ it lies in
    $(0, +\infty]$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.21~(i), equation~(6.51). -/)]
noncomputable def travelTime (G : ℝ → ℝ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioc 0 r, ENNReal.ofReal (G s)⁻¹

open scoped Classical in
/-- The **comparison flow** of `G` from `r₀`: at time `t`, the radius `u ∈ (0, r₀]` with
`H(u) = ∫ᵤ^{r₀} ds / G(s) = t`, and `0` if there is no such radius.  When `G` is positive and
continuous on `(0, ∞)`, `H` is a strictly decreasing continuous bijection from `(0, r₀]` onto
`[0, T(r₀))`, so `ρ = H⁻¹` on `[0, T(r₀))` and `ρ = 0` from the travel time `T(r₀)` on: the
solution of `ρ̇ = -G(ρ)`, `ρ(0) = r₀`, extended by zero after it first reaches zero
(`isTrajectoryOn_comparisonFlow`, `comparisonFlow_zero`).

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.21. -/
@[blueprint "ctds:thm:radial-modulus:comparison-flow"
  (title := "Comparison flow")
  (statement := /-- Let $G : \mathbb{R} \to \mathbb{R}$ and $r_0 \in \mathbb{R}$, and for
    $0 < u \le r_0$ let
    \[ H(u) = \int_u^{r_0} \frac{ds}{G(s)} . \]
    The \emph{comparison flow} of $G$ from $r_0$ is $\rho(t) = u$ if $u \in (0, r_0]$ and
    $H(u) = t$ (a chosen such $u$; it is unique when $G$ is positive and continuous on
    $(0, \infty)$), and $\rho(t) = 0$ if there is no such $u$.  When $G$ is positive and
    continuous on $(0, \infty)$, $H$ is a strictly decreasing continuous bijection from
    $(0, r_0]$ onto $[0, T(r_0))$ (\cref{ctds:eq:radial-travel-time}), so $\rho = H^{-1}$ on
    $[0, T(r_0))$ and $\rho = 0$ afterwards: the solution of $\dot\rho = -G(\rho)$ with
    $\rho(0) = r_0$, extended by zero after it first reaches zero
    (\cref{ctds:thm:radial-modulus:comparison-flow:solution},
    \cref{ctds:thm:radial-modulus:comparison-flow:initial-value}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.21. -/)]
noncomputable def comparisonFlow (G : ℝ → ℝ) (r₀ t : ℝ) : ℝ :=
  if h : ∃ u ∈ Ioc 0 r₀, ∫ s in u..r₀, (G s)⁻¹ = t then h.choose else 0

/-- The **linearizing coordinate** of `G` with rate `lam` and base point `rbar`:
`Ψ(r) = exp(lam ∫_{rbar}^r ds / G(s))` for `r > 0`, and `Ψ(r) = 0` for `r ≤ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.21 (ii),
equation (6.53). -/
@[blueprint "ctds:eq:radial-linearizing-coordinate"
  (title := "Linearizing coordinate")
  (statement := /-- Let $G : \mathbb{R} \to \mathbb{R}$ and $\lambda, \bar r \in \mathbb{R}$.
    The \emph{linearizing coordinate} of $G$ is
    \[ \Psi(r) = e^{\lambda \int_{\bar r}^{r} \frac{ds}{G(s)}}, \quad r > 0, \qquad
      \Psi(r) = 0, \quad r \le 0 . \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.21~(ii), equation~(6.53). -/)]
noncomputable def linearizingCoordinate (G : ℝ → ℝ) (lam rbar r : ℝ) : ℝ :=
  if 0 < r then Real.exp (lam * ∫ s in rbar..r, (G s)⁻¹) else 0

variable {G : ℝ → ℝ} {r₀ : ℝ}

/-- The comparison flow starts at `r₀`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.21. -/
@[blueprint "ctds:thm:radial-modulus:comparison-flow:initial-value"
  (title := "Initial value of the comparison flow")
  (latexEnv := "lemma")
  (statement := /-- Let $G$ be positive and continuous on $(0, \infty)$ and $r_0 \ge 0$.  The
    comparison flow (\cref{ctds:thm:radial-modulus:comparison-flow}) satisfies
    $\rho(0) = r_0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.21. -/)
  (proof := /-- If $r_0 = 0$ there is no $u \in (0, r_0]$, so $\rho(0) = 0 = r_0$.  If
    $r_0 > 0$, then $H(r_0) = 0$, and $H(u) > 0$ for $u < r_0$, since $1/G$ is continuous and
    positive on $[u, r_0]$; so $r_0$ is the only $u$ with $H(u) = 0$. -/)]
theorem comparisonFlow_zero
    (hGc : ContinuousOn G (Ioi 0))
    (hG : ∀ r > 0, 0 < G r)
    (hr₀ : 0 ≤ r₀) :
    comparisonFlow G r₀ 0 = r₀ := by
  sorry

/-- **The comparison flow solves `ρ̇ = -G(ρ)`**: for `G` continuous on `[0, ∞)`, positive on
`(0, ∞)`, with `G(0) = 0`, the comparison flow from any `r₀` is a trajectory on `[0, ∞)` of the
scalar system `ρ̇ = -G(ρ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.21. -/
@[blueprint "ctds:thm:radial-modulus:comparison-flow:solution"
  (title := "The comparison flow solves the comparison equation")
  (statement := /-- Let $G$ be continuous on $[0, \infty)$, with $G(0) = 0$ and $G(r) > 0$ for
    $r > 0$, and let $r_0 \in \mathbb{R}$.  The comparison flow $\rho$ of $G$ from $r_0$
    (\cref{ctds:thm:radial-modulus:comparison-flow}) is a trajectory on $[0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}) of the scalar system
    \[ \dot\rho = -G(\rho) \]
    (\cref{def:continuousSystem-autonomous}); for $r_0 \ge 0$ its initial value is $r_0$
    (\cref{ctds:thm:radial-modulus:comparison-flow:initial-value}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.21. -/)
  (proof := /-- If $r_0 \le 0$, then $\rho = 0$, a constant solution since $G(0) = 0$.  Let
    $r_0 > 0$.  On $(0, r_0]$ the map $H(u) = \int_u^{r_0} ds/G(s)$ is continuous and strictly
    decreasing, with $H(r_0) = 0$ and derivative $H'(u) = -1/G(u)$ (fundamental theorem of
    calculus, $1/G$ being continuous there); as $u \to 0^+$, $H(u)$ increases to the travel time
    $T(r_0)$ (\cref{ctds:eq:radial-travel-time}; monotone convergence), so $H$ maps $(0, r_0]$
    onto $[0, T(r_0))$.  On $[0, T(r_0))$, $\rho = H^{-1}$ is continuous and differentiable,
    with $\dot\rho(t) = 1/H'(\rho(t)) = -G(\rho(t))$ (derivative of an inverse function).  If
    $T(r_0) < \infty$, then $\rho(t) \to 0$ as $t \to T(r_0)^-$, and $\rho = 0$ from $T(r_0)$
    on, where $\dot\rho = 0 = -G(0)$.  So $\rho$ is continuous on $[0, \infty)$, the map
    $t \mapsto -G(\rho(t))$ is continuous, and $\rho$ has right derivative $-G(\rho(t))$ at every
    $t \ge 0$ except possibly at $T(r_0)$; splitting each interval at $T(r_0)$, the fundamental
    theorem of calculus gives the integral equation of a trajectory. -/)]
theorem isTrajectoryOn_comparisonFlow
    (hGc : ContinuousOn G (Ici 0))
    (hG₀ : G 0 = 0)
    (hG : ∀ r > 0, 0 < G r) :
    (ContinuousSystem.autonomous (fun _ ρ => -G ρ) (fun _ _ => ())).IsTrajectoryOn
      (fun _ => ()) (comparisonFlow G r₀) (Ici 0) := by
  sorry

/-- **The travel time is positive**: for `G` positive and continuous on `(0, ∞)` and `r > 0`,
`T(r) ∈ (0, +∞]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.21 (i). -/
@[blueprint "ctds:thm:radial-modulus:i:travel-time-pos"
  (title := "The travel time is positive")
  (statement := /-- Let $G$ be positive and continuous on $(0, \infty)$.  For $r > 0$ the travel
    time (\cref{ctds:eq:radial-travel-time}) satisfies $T(r) \in (0, +\infty]$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.21~(i). -/)
  (proof := /-- The integrand $1/G$ is continuous, hence measurable, and positive on $(0, r]$,
    a set of positive measure. -/)]
theorem travelTime_pos
    (hGc : ContinuousOn G (Ioi 0))
    (hG : ∀ r > 0, 0 < G r)
    {r : ℝ}
    (hr : 0 < r) :
    0 < travelTime G r := by
  sorry

/-- **The comparison flow vanishes exactly from the travel time on**: for `G` positive and
continuous on `(0, ∞)` and `t ≥ 0`, `ρ(t) = 0` if and only if `T(r₀) ≤ t`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.21 (i). -/
@[blueprint "ctds:thm:radial-modulus:i:vanish"
  (title := "The comparison flow vanishes exactly after the travel time")
  (statement := /-- Let $G$ be positive and continuous on $(0, \infty)$, $r_0 \in \mathbb{R}$
    and $t \ge 0$.  The comparison flow $\rho$ of $G$ from $r_0$
    (\cref{ctds:thm:radial-modulus:comparison-flow}) satisfies $\rho(t) = 0$ if and only if
    $t \ge T(r_0)$ (\cref{ctds:eq:radial-travel-time}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.21~(i). -/)
  (proof := /-- If $r_0 \le 0$, both sides hold: there is no $u \in (0, r_0]$, and
    $T(r_0) = 0$.  Let $r_0 > 0$.  For $0 < u \le r_0$, $H(u) = \int_u^{r_0} ds/G(s)$ is the
    integral of $1/G$ over $(u, r_0]$, so the travel time is
    $T(r_0) = \lim_{u \to 0^+} H(u)$ (monotone convergence over the increasing sets
    $(u, r_0]$).  $H$ is continuous and strictly decreasing with $H(r_0) = 0$, so its image is
    $[0, T(r_0))$.  Since $\rho(t) > 0$ exactly when some $u \in (0, r_0]$ has $H(u) = t$,
    $\rho(t) = 0$ exactly when $t \notin [0, T(r_0))$, that is, $t \ge T(r_0)$. -/)]
theorem comparisonFlow_eq_zero_iff
    (hGc : ContinuousOn G (Ioi 0))
    (hG : ∀ r > 0, 0 < G r)
    {t : ℝ}
    (ht : 0 ≤ t) :
    comparisonFlow G r₀ t = 0 ↔ travelTime G r₀ ≤ ENNReal.ofReal t := by
  sorry

/-- **The comparison flow decreases strictly while positive**.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.21 (i). -/
@[blueprint "ctds:thm:radial-modulus:i:strict-anti"
  (title := "The comparison flow decreases strictly while positive")
  (statement := /-- Let $G$ be positive and continuous on $(0, \infty)$ and
    $r_0 \in \mathbb{R}$.  The comparison flow $\rho$ of $G$ from $r_0$
    (\cref{ctds:thm:radial-modulus:comparison-flow}) is strictly decreasing on
    $\{t : \rho(t) > 0\}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.21~(i). -/)
  (proof := /-- Where $\rho(t) > 0$, $\rho(t) \in (0, r_0]$ and $H(\rho(t)) = t$, with
    $H(u) = \int_u^{r_0} ds/G(s)$ strictly decreasing on $(0, r_0]$ ($1/G$ is continuous and
    positive).  If $t_1 < t_2$ in that set, then $H(\rho(t_1)) < H(\rho(t_2))$, so
    $\rho(t_1) > \rho(t_2)$. -/)]
theorem strictAntiOn_comparisonFlow
    (hGc : ContinuousOn G (Ioi 0))
    (hG : ∀ r > 0, 0 < G r) :
    StrictAntiOn (comparisonFlow G r₀) {t | 0 < comparisonFlow G r₀ t} := by
  sorry

/-- **The linearizing coordinate is strictly increasing** on `[0, ∞)`, for `G` positive and
continuous on `(0, ∞)`, `lam > 0` and `rbar > 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.21 (ii). -/
@[blueprint "ctds:thm:radial-modulus:ii:strict-mono"
  (title := "The linearizing coordinate is strictly increasing")
  (statement := /-- Let $G$ be positive and continuous on $(0, \infty)$, $\lambda > 0$ and
    $\bar r > 0$.  The linearizing coordinate $\Psi$
    (\cref{ctds:eq:radial-linearizing-coordinate}) is strictly increasing on $[0, \infty)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.21~(ii). -/)
  (proof := /-- $\Psi(0) = 0 < \Psi(r)$ for $r > 0$.  For $0 < r_1 < r_2$,
    $\int_{\bar r}^{r_2} ds/G(s) - \int_{\bar r}^{r_1} ds/G(s) = \int_{r_1}^{r_2} ds/G(s) > 0$,
    since $1/G$ is continuous and positive on $[r_1, r_2]$ and on the segments to $\bar r > 0$;
    multiply by $\lambda > 0$ and apply the increasing exponential. -/)]
theorem strictMonoOn_linearizingCoordinate {lam rbar : ℝ}
    (hGc : ContinuousOn G (Ioi 0))
    (hG : ∀ r > 0, 0 < G r)
    (hlam : 0 < lam)
    (hrbar : 0 < rbar) :
    StrictMonoOn (linearizingCoordinate G lam rbar) (Ici 0) := by
  sorry

/-- **The linearizing coordinate maps `[0, ∞)` onto itself** when both integrals of `1 / G`, at
`0` and at `∞`, diverge (6.52); with `strictMonoOn_linearizingCoordinate`, `Ψ` is an increasing
homeomorphism of `[0, ∞)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.21 (ii). -/
@[blueprint "ctds:thm:radial-modulus:ii:onto"
  (title := "The linearizing coordinate is onto")
  (statement := /-- Let $G$ be positive and continuous on $(0, \infty)$ and $\lambda > 0$, and
    let $\bar r$ satisfy the divergence condition
    \[ \int_0^{\bar r} \frac{ds}{G(s)} = \int_{\bar r}^{+\infty} \frac{ds}{G(s)} = +\infty \]
    (the first integral is the travel time $T(\bar r)$, \cref{ctds:eq:radial-travel-time}; both
    are lower Lebesgue integrals).  Then the linearizing coordinate $\Psi$
    (\cref{ctds:eq:radial-linearizing-coordinate}) maps $[0, \infty)$ onto $[0, \infty)$.  With
    \cref{ctds:thm:radial-modulus:ii:strict-mono}, $\Psi$ is an increasing homeomorphism of
    $[0, \infty)$: a strictly increasing map of $[0, \infty)$ onto itself is continuous, and so
    is its inverse.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.21~(ii). -/)
  (proof := /-- The first divergence forces $\bar r > 0$.  On $(0, \infty)$, $\Psi$ is positive
    and continuous (\cref{ctds:thm:radial-modulus:ii:strict-mono}).  As $r \to 0^+$,
    $\int_{\bar r}^{r} ds/G(s) = -\int_r^{\bar r} ds/G(s) \to -\infty$ by the first divergence,
    so $\Psi(r) \to 0$; as $r \to +\infty$, $\int_{\bar r}^{r} ds/G(s) \to +\infty$ by the
    second, so $\Psi(r) \to +\infty$ (monotone convergence turns each divergent lower integral
    into a divergent limit of interval integrals; $\lambda > 0$).  By the intermediate value
    theorem $\Psi$ maps $(0, \infty)$ onto $(0, \infty)$, and $\Psi(0) = 0$. -/)]
theorem image_linearizingCoordinate {lam rbar : ℝ}
    (hGc : ContinuousOn G (Ioi 0))
    (hG : ∀ r > 0, 0 < G r)
    (hlam : 0 < lam)
    (h₀ : travelTime G rbar = ⊤)
    (hinf : ∫⁻ s in Ioi rbar, ENNReal.ofReal (G s)⁻¹ = ⊤) :
    linearizingCoordinate G lam rbar '' Ici 0 = Ici 0 := by
  sorry

/-- **The linearizing coordinate linearizes the comparison flow**: if the travel time is
infinite, then `Ψ(ρ(t)) = Ψ(r₀) e^{-lam t}` for `t ≥ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.21 (ii). -/
@[blueprint "ctds:thm:radial-modulus:ii:flow"
  (title := "The linearizing coordinate along the comparison flow")
  (statement := /-- Let $G$ be positive and continuous on $(0, \infty)$, let
    $\lambda, r_0 \in \mathbb{R}$, and let $\bar r$ satisfy
    $\int_0^{\bar r} ds/G(s) = +\infty$, that is, $T(\bar r) = +\infty$
    (\cref{ctds:eq:radial-travel-time}).  The comparison flow $\rho$ of $G$ from $r_0$
    (\cref{ctds:thm:radial-modulus:comparison-flow}) and the linearizing coordinate $\Psi$
    (\cref{ctds:eq:radial-linearizing-coordinate}) satisfy
    \[ \Psi\bigl(\rho(t)\bigr) = \Psi(r_0) \, e^{-\lambda t}, \qquad t \ge 0 . \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.21~(ii). -/)
  (proof := /-- If $r_0 \le 0$, then $\rho(t) = 0$ and both sides vanish.  Let $r_0 > 0$.  The
    travel time $T(r_0)$ is infinite (\cref{ctds:thm:radial-modulus:travel-time-top}), so
    $\rho(t) > 0$ for every $t \ge 0$ (\cref{ctds:thm:radial-modulus:i:vanish}), and
    $\rho(t) \in (0, r_0]$ with $\int_{\rho(t)}^{r_0} ds/G(s) = t$.  Hence
    \[ \lambda \int_{\bar r}^{\rho(t)} \frac{ds}{G(s)}
      = \lambda \int_{\bar r}^{r_0} \frac{ds}{G(s)} - \lambda t \]
    ($1/G$ being continuous on the segments between $\bar r$, $\rho(t)$ and $r_0$, all
    positive), and exponentiating gives the claim.  Equivalently,
    $\frac{d}{dt} \Psi(\rho) = -\Psi'(\rho) G(\rho) = -\lambda \Psi(\rho)$ while $\rho > 0$. -/)]
theorem linearizingCoordinate_comparisonFlow {lam rbar t : ℝ}
    (hGc : ContinuousOn G (Ioi 0))
    (hG : ∀ r > 0, 0 < G r)
    (h₀ : travelTime G rbar = ⊤)
    (ht : 0 ≤ t) :
    linearizingCoordinate G lam rbar (comparisonFlow G r₀ t) =
      linearizingCoordinate G lam rbar r₀ * Real.exp (-lam * t) := by
  sorry

/-- **The linear–exponential envelope of the comparison flow**: if `G ≥ c sat_δ` on `[0, ∞)`
with `c, δ > 0`, then the comparison flow from `r₀ ≥ 0` satisfies `ρ(t) ≤ led(t; r₀, δ, c)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.21 (iii). -/
@[blueprint "ctds:thm:radial-modulus:iii"
  (title := "Linear--exponential envelope of the comparison flow")
  (statement := /-- Let $G$ be continuous on $(0, \infty)$, let $c, \delta > 0$ with
    $G(r) \ge c \operatorname{sat}_{\delta}(r)$ for $r \ge 0$
    (\cref{ctds:ex:linear-exponential-decay:symmetric-saturation}), and let $r_0 \ge 0$.  The
    comparison flow $\rho$ of $G$ from $r_0$ (\cref{ctds:thm:radial-modulus:comparison-flow})
    satisfies
    \[ \rho(t) \le \operatorname{led}(t; r_0, \delta, c), \qquad t \ge 0 \]
    (\cref{ctds:def:linear-exponential-decay}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.21~(iii). -/)
  (proof := /-- $G$ is positive on $(0, \infty)$, since $c \operatorname{sat}_\delta(r) > 0$
    there.  The comparison flow is continuous on $[0, \infty)$ with $\rho(0) = r_0$
    (\cref{ctds:thm:radial-modulus:comparison-flow:initial-value}), and
    $D^{+} \rho(t) \le -G(\rho(t)) \le -c \operatorname{sat}_\delta(\rho(t))$ at every $t \ge 0$
    (\cref{ctds:def:Dini-derivatives}): while $\rho > 0$ it is differentiable with
    $\dot\rho = -G(\rho)$, as in \cref{ctds:thm:radial-modulus:comparison-flow:solution}, and
    from the travel time on $\rho = 0$, so $D^{+} \rho = 0 = -c \operatorname{sat}_\delta(0)$
    (at the travel time itself, $\rho(t + h) = 0$ for $h > 0$).  The function $\operatorname{led}$
    solves $\dot s = -c \operatorname{sat}_\delta(s)$, whose right-hand side is Lipschitz and
    dominates $-G$, and the linear--exponential comparison
    (\cref{ctds:ex:linear-exponential-decay:i:comparison}) gives the envelope. -/)]
theorem comparisonFlow_le_linearExponentialDecay_of_mul_symmetricSaturation_le {c δ : ℝ}
    (hGc : ContinuousOn G (Ioi 0))
    (hc : 0 < c)
    (hδ : 0 < δ)
    (hG : ∀ r ≥ 0, c * symmetricSaturation δ r ≤ G r)
    (hr₀ : 0 ≤ r₀) :
    ∀ t ∈ Ici (0 : ℝ), comparisonFlow G r₀ t ≤ linearExponentialDecay t r₀ δ c := by
  sorry

/-- **The travel time is infinite at one radius if and only if at every radius**: for `G`
positive and continuous on `(0, ∞)` and `r > 0`, `T(r) = +∞` if and only if `T(r') = +∞` for
every `r' > 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.21. -/
@[blueprint "ctds:thm:radial-modulus:travel-time-top"
  (title := "Infinite travel time at one radius or at all")
  (statement := /-- Let $G$ be positive and continuous on $(0, \infty)$ and $\bar r > 0$.  Then
    $\int_0^{\bar r} ds/G(s) = +\infty$ if and only if the travel time
    (\cref{ctds:eq:radial-travel-time}) is infinite at every radius: $T(r) = +\infty$ for every
    $r > 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.21. -/)
  (proof := /-- ($\Leftarrow$) is the case $r = \bar r$.  ($\Rightarrow$): for $r > 0$ the two
    travel times differ by the integral of $1/G$ over the segment between $r$ and $\bar r$,
    which is finite, $1/G$ being continuous on that compact segment of $(0, \infty)$
    (additivity of the lower integral over the disjoint intervals $(0, \min\{r, \bar r\}]$ and
    $(\min\{r, \bar r\}, \max\{r, \bar r\}]$). -/)]
theorem travelTime_eq_top_iff {rbar : ℝ}
    (hGc : ContinuousOn G (Ioi 0))
    (hG : ∀ r > 0, 0 < G r)
    (hrbar : 0 < rbar) :
    travelTime G rbar = ⊤ ↔ ∀ r > 0, travelTime G r = ⊤ := by
  sorry

/-- **Changing the base point multiplies the linearizing coordinate by a positive constant**:
`Ψ_{rbar'}(r) = exp(lam ∫_{rbar'}^{rbar} ds / G(s)) Ψ_{rbar}(r)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.21. -/
@[blueprint "ctds:thm:radial-modulus:change-of-base"
  (title := "Changing the base point of the linearizing coordinate")
  (statement := /-- Let $G$ be positive and continuous on $(0, \infty)$, $\lambda \in \mathbb{R}$
    and $\bar r, \bar r' > 0$.  The linearizing coordinates
    (\cref{ctds:eq:radial-linearizing-coordinate}) with base points $\bar r'$ and $\bar r$
    satisfy, for every $r$,
    \[ \Psi_{\bar r'}(r) = e^{\lambda \int_{\bar r'}^{\bar r} \frac{ds}{G(s)}} \,
      \Psi_{\bar r}(r) . \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.21. -/)
  (proof := /-- For $r \le 0$ both sides vanish.  For $r > 0$,
    $\int_{\bar r'}^{r} ds/G(s) = \int_{\bar r'}^{\bar r} ds/G(s) + \int_{\bar r}^{r} ds/G(s)$,
    $1/G$ being continuous on the segments between the three positive points; multiply by
    $\lambda$ and exponentiate. -/)]
theorem linearizingCoordinate_eq_exp_mul {lam rbar rbar' : ℝ}
    (hGc : ContinuousOn G (Ioi 0))
    (hG : ∀ r > 0, 0 < G r)
    (hrbar : 0 < rbar)
    (hrbar' : 0 < rbar')
    (r : ℝ) :
    linearizingCoordinate G lam rbar' r =
      Real.exp (lam * ∫ s in rbar'..rbar, (G s)⁻¹) * linearizingCoordinate G lam rbar r := by
  sorry

end ComparisonFlow

/-! ## Radial moduli: comparison, travel time, linearization -/

namespace RegularPairing

/-- **A field with a radial modulus has no equilibrium other than `xstar`**.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.21 (i). -/
@[blueprint "ctds:thm:radial-modulus:i:unique"
  (title := "Uniqueness of the equilibrium under a radial modulus")
  (statement := /-- Let $G$ be a radial modulus for $(F, \|\cdot\|)$ at $x^\star$
    (\cref{ctds:def:radial-modulus:i}).  If $F(z) = \mathbf{0}$, then $z = x^\star$: $x^\star$
    is the only possible equilibrium of $\dot x = F(x)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.21~(i). -/)
  (proof := /-- Suppose $F(z) = \mathbf{0}$ and $z \ne x^\star$.  The pairing vanishes when its
    first argument is zero, so the radial modulus inequality gives
    $0 = \pair{F(z)}{z - x^\star} \le -\|z - x^\star\| \, G(\|z - x^\star\|) < 0$, since
    $\|z - x^\star\| > 0$ and $G$ is positive there; a contradiction.  (This is the upper-Dini
    inequality along the constant solution $z$, whose distance to $x^\star$ is constant and
    positive.) -/)]
theorem IsRadialModulus.eq_of_apply_eq_zero {p : RegularPairing E} {F : E → E} {xstar z : E}
    {G : ℝ → ℝ}
    (hG : p.IsRadialModulus F xstar G)
    (hz : F z = 0) :
    z = xstar := by
  sorry

end RegularPairing

namespace ContinuousSystem

section Comparison

open scoped ENNReal

variable [CompleteSpace E] {Y : Type*} {s : ContinuousSystem E Unit Y} {F : E → E} {xstar : E}
  {p : RegularPairing E} {G : ℝ → ℝ}

/-- **Radial modulus and comparison flow**: for the time-invariant system `ẋ = F(x)`, with `F`
continuous, `F(xstar) = 0` and a radial modulus `G` at `xstar`, every trajectory on `[0, t₁]`
stays below the comparison flow of `G` from `‖x(0) - xstar‖`:
`‖x(t) - xstar‖ ≤ ρ(t)` for `t ∈ [0, t₁]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.21. -/
@[blueprint "ctds:thm:radial-modulus"
  (title := "Radial modulus and comparison flow")
  (statement := /-- Let $E$ be complete and consider the time-invariant system
    $\dot x = F(x)$, with $F$ continuous and $F(x^\star) = \mathbf{0}$, and let $G$ be a radial
    modulus for $(F, \|\cdot\|)$ at $x^\star$ (\cref{ctds:def:radial-modulus:i}).  Every
    trajectory $x$ on $[0, t_1]$ (\cref{def:continuousSystem-isTrajectoryOn}) satisfies
    \[ \|x(t) - x^\star\| \le \rho(t), \qquad t \in [0, t_1], \]
    where $\rho$ is the comparison flow of $G$ from $\|x(0) - x^\star\|$
    (\cref{ctds:thm:radial-modulus:comparison-flow}), the solution of $\dot\rho = -G(\rho)$ with
    $\rho(0) = \|x(0) - x^\star\|$ extended by zero
    (\cref{ctds:thm:radial-modulus:comparison-flow:solution}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.21. -/)
  (proof := /-- Write $r(t) = \|x(t) - x^\star\|$ and $r_0 = r(0)$.  By
    \cref{ctds:ex:radial-pairing:ii}, $D^{+} r(t) \le -G(r(t)) \le 0$ at every
    $t \in [0, t_1)$, and $r$ is continuous, so $r$ is nonincreasing.  If $r_0 = 0$, then
    $r = 0 = \rho$.  Let $r_0 > 0$ and, for $0 < u \le r_0$, $H(u) = \int_u^{r_0} ds/G(s)$,
    finite, strictly decreasing and continuously differentiable with $H'(u) = -1/G(u)$.  While
    $r > 0$, $0 < r(t) \le r_0$, and $H \circ r$ is defined; $x$ is a classical solution
    ($F$ continuous), so $r$ is locally Lipschitz, and $(H \circ r)' = -\dot r / G(r) \ge 1$ at
    almost every time, so that $H(r(t)) \ge t$ (equivalently, by the Dini chain rule for the
    decreasing map $H$, the lower right Dini derivative of $H \circ r$ is at least $1$
    everywhere).  While $\rho > 0$, $H(\rho(t)) = t$ by definition of $\rho$; since $H$ is
    decreasing, $r(t) \le \rho(t)$.  Once $\rho$ has reached zero, at the travel time $T(r_0)$
    (\cref{ctds:thm:radial-modulus:i:vanish}), so has $r$: otherwise
    $t \le H(r(t)) < T(r_0) \le t$, because $H(u) < T(r_0)$ for $u \in (0, r_0]$
    (\cref{ctds:thm:radial-modulus:i:travel-time-pos} at $u$).  No Lipschitz or monotonicity
    property of $G$ is used. -/)]
theorem IsTrajectoryOn.norm_sub_le_comparisonFlow {x : ℝ → E} {t₁ : ℝ}
    (hF : ∀ t x, s.F t x () = F x)
    (hFc : Continuous F)
    (hFx : F xstar = 0)
    (hG : p.IsRadialModulus F xstar G)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Icc 0 t₁)) :
    ∀ t ∈ Icc 0 t₁, ‖x t - xstar‖ ≤ comparisonFlow G ‖x 0 - xstar‖ t := by
  sorry

/-- **Arrival in finite time**: under the hypotheses of
`IsTrajectoryOn.norm_sub_le_comparisonFlow`, a trajectory on `[0, t₁]` is at `xstar` at every
time `t ≥ T(‖x(0) - xstar‖)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.21 (i). -/
@[blueprint "ctds:thm:radial-modulus:i:arrival"
  (title := "Finite-time arrival under a radial modulus")
  (statement := /-- Under the hypotheses of \cref{ctds:thm:radial-modulus}, every trajectory
    $x$ on $[0, t_1]$ (\cref{def:continuousSystem-isTrajectoryOn}) satisfies $x(t) = x^\star$
    for every $t \in [0, t_1]$ with $t \ge T(\|x(0) - x^\star\|)$
    (\cref{ctds:eq:radial-travel-time}).  In particular, if
    $T(\|x(0) - x^\star\|) < +\infty$, the trajectory reaches $x^\star$ at that time and stays
    there.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.21~(i). -/)
  (proof := /-- By \cref{ctds:thm:radial-modulus}, $\|x(t) - x^\star\| \le \rho(t)$, and
    $\rho(t) = 0$ for $t \ge T(\|x(0) - x^\star\|)$ (\cref{ctds:thm:radial-modulus:i:vanish}),
    $G$ being positive and continuous on $(0, \infty)$ as a radial modulus. -/)]
theorem IsTrajectoryOn.eq_of_travelTime_le {x : ℝ → E} {t₁ : ℝ}
    (hF : ∀ t x, s.F t x () = F x)
    (hFc : Continuous F)
    (hFx : F xstar = 0)
    (hG : p.IsRadialModulus F xstar G)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Icc 0 t₁)) :
    ∀ t ∈ Icc 0 t₁, travelTime G ‖x 0 - xstar‖ ≤ ENNReal.ofReal t → x t = xstar := by
  sorry

/-- **Exponential decay in the linearizing coordinate**: under the hypotheses of
`IsTrajectoryOn.norm_sub_le_comparisonFlow`, if `lam > 0` and `∫₀^{rbar} ds / G(s) = +∞`, every
trajectory on `[0, t₁]` satisfies `Ψ(‖x(t) - xstar‖) ≤ Ψ(‖x(0) - xstar‖) e^{-lam t}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.21 (ii). -/
@[blueprint "ctds:thm:radial-modulus:ii"
  (title := "Exponential decay in the linearizing coordinate")
  (statement := /-- Under the hypotheses of \cref{ctds:thm:radial-modulus}, let $\lambda > 0$
    and let $\bar r$ satisfy $\int_0^{\bar r} ds/G(s) = +\infty$, that is, $T(\bar r) = +\infty$
    (\cref{ctds:eq:radial-travel-time}).  Every trajectory $x$ on $[0, t_1]$
    (\cref{def:continuousSystem-isTrajectoryOn}) satisfies
    \[ \Psi\bigl(\|x(t) - x^\star\|\bigr) \le \Psi\bigl(\|x(0) - x^\star\|\bigr) \,
      e^{-\lambda t}, \qquad t \in [0, t_1], \]
    where $\Psi$ is the linearizing coordinate of $G$ with rate $\lambda$ and base point
    $\bar r$ (\cref{ctds:eq:radial-linearizing-coordinate}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.21~(ii). -/)
  (proof := /-- The divergence forces $\bar r > 0$.  By \cref{ctds:thm:radial-modulus},
    $\|x(t) - x^\star\| \le \rho(t)$, where $\rho$ is the comparison flow from
    $\|x(0) - x^\star\|$; $\Psi$ is increasing on $[0, \infty)$
    (\cref{ctds:thm:radial-modulus:ii:strict-mono}) and $\rho(t) \ge 0$, so
    $\Psi(\|x(t) - x^\star\|) \le \Psi(\rho(t)) = \Psi(\|x(0) - x^\star\|) e^{-\lambda t}$
    (\cref{ctds:thm:radial-modulus:ii:flow}). -/)]
theorem IsTrajectoryOn.linearizingCoordinate_norm_sub_le {x : ℝ → E} {t₁ lam rbar : ℝ}
    (hF : ∀ t x, s.F t x () = F x)
    (hFc : Continuous F)
    (hFx : F xstar = 0)
    (hG : p.IsRadialModulus F xstar G)
    (hlam : 0 < lam)
    (h₀ : travelTime G rbar = ⊤)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Icc 0 t₁)) :
    ∀ t ∈ Icc 0 t₁, linearizingCoordinate G lam rbar ‖x t - xstar‖ ≤
      linearizingCoordinate G lam rbar ‖x 0 - xstar‖ * Real.exp (-lam * t) := by
  sorry

end Comparison

/-- **A radial modulus makes the equilibrium globally asymptotically stable**: for the
time-invariant system `ẋ = F(x)` on a finite-dimensional space, with `F` continuous,
`F(xstar) = 0` and a radial modulus `G` at `xstar`, the equilibrium `xstar` is globally
asymptotically stable.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.21 (i). -/
@[blueprint "ctds:thm:radial-modulus:i:gas"
  (title := "Global asymptotic stability under a radial modulus")
  (statement := /-- Let $E$ be finite-dimensional and consider the time-invariant system
    $\dot x = F(x)$, with $F$ continuous and $F(x^\star) = \mathbf{0}$, and let $G$ be a radial
    modulus for $(F, \|\cdot\|)$ at $x^\star$ (\cref{ctds:def:radial-modulus:i}).  Then
    $x^\star$ is globally asymptotically stable
    (\cref{def:continuousSystem-globallyAsymptoticallyStable}); it is the only equilibrium
    (\cref{ctds:thm:radial-modulus:i:unique}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.21~(i). -/)
  (proof := /-- The system is time-invariant, so a trajectory on $[t_0, t_1]$ shifted by $t_0$
    is a trajectory on $[0, t_1 - t_0]$ (\cref{lem:continuousSystem-isTrajectoryOn-comp-add}),
    and \cref{ctds:thm:radial-modulus} applies to it.  The comparison flow from $r_0$ takes
    values in $[0, r_0]$, so every trajectory segment from $x_0$ stays in
    $\overline{B}(x^\star, \|x_0 - x^\star\|)$.  Stability: take $\delta = \varepsilon$.
    Forward completeness: the closed ball is compact ($E$ finite-dimensional) and $F$ is
    continuous, so \cref{thm:continuousSystem-isForwardCompleteOn-of-forall-mapsTo-isCompact}
    applies.  Attractivity: $\rho(t) \to 0$ as $t \to +\infty$.  Indeed, for
    $0 < \varepsilon < r_0$, the time $H(\varepsilon) = \int_\varepsilon^{r_0} ds/G(s)$ is
    finite, and for $t > H(\varepsilon)$ either $\rho(t) = 0$ or $H(\rho(t)) = t > H(\varepsilon)$,
    so $\rho(t) < \varepsilon$ ($H$ decreasing).  Hence $\|x(t) - x^\star\| \to 0$ along every
    trajectory on $[t_0, \infty)$. -/)]
theorem globallyAsymptoticallyStable_of_isRadialModulus [FiniteDimensional ℝ E] {Y : Type*}
    {s : ContinuousSystem E Unit Y} {F : E → E} {xstar : E} {p : RegularPairing E}
    {G : ℝ → ℝ}
    (hF : ∀ t x, s.F t x () = F x)
    (hFc : Continuous F)
    (hFx : F xstar = 0)
    (hG : p.IsRadialModulus F xstar G) :
    s.GloballyAsymptoticallyStable xstar := by
  sorry

end ContinuousSystem

namespace IsRadialProfile

open scoped ENNReal

variable {F : E → E} {DF : E → E →L[ℝ] E} {xstar : E} {g : ℝ → ℝ}

/-- **A bounded radial profile has infinite travel time**: if `g` is a radial profile with
`g_max < ∞`, its radial modulus `G(r) = ∫₀ʳ g` has `∫₀ʳ ds / G(s) = +∞` for every `r > 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.21. -/
@[blueprint "ctds:thm:radial-modulus:profile-divergence-zero"
  (title := "A bounded radial profile has infinite travel time")
  (statement := /-- Let $g$ be a radial profile for $(F, \|\cdot\|)$ at $x^\star$
    (\cref{ctds:def:radial-modulus:ii}) with $g_{\max} = \sup_{s > 0} g(s) < +\infty$, and
    $G(r) = \int_0^r g(s) \, ds$.  Then for every $r > 0$ the travel time
    (\cref{ctds:eq:radial-travel-time}) is infinite:
    \[ T(r) = \int_0^{r} \frac{ds}{G(s)} = +\infty . \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.21. -/)
  (proof := /-- $G$ is positive on $(0, \infty)$ ($g$ is nonnegative, nonincreasing and
    positive somewhere) and $G(s) \le g_{\max} s$
    (\cref{ctds:lemma:radial-integral:le-gmax}), so $1/G(s) \ge 1/(g_{\max} s)$ on $(0, r]$,
    whose integral diverges at $0$. -/)]
theorem travelTime_eq_top (hg : IsRadialProfile F DF xstar g)
    (hgmax : ⨆ r ∈ Ioi (0 : ℝ), (g r : EReal) < ⊤)
    {r : ℝ}
    (hr : 0 < r) :
    travelTime (fun r => ∫ s in (0 : ℝ)..r, g s) r = ⊤ := by
  sorry

/-- **A bounded radial profile diverges at infinity**: if `g` is a radial profile with
`g_max < ∞`, its radial modulus `G(r) = ∫₀ʳ g` has `∫_{rbar}^∞ ds / G(s) = +∞` for every
`rbar`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.21. -/
@[blueprint "ctds:thm:radial-modulus:profile-divergence-infinity"
  (title := "A bounded radial profile diverges at infinity")
  (statement := /-- Let $g$ be a radial profile for $(F, \|\cdot\|)$ at $x^\star$
    (\cref{ctds:def:radial-modulus:ii}) with $g_{\max} = \sup_{s > 0} g(s) < +\infty$, and
    $G(r) = \int_0^r g(s) \, ds$.  Then for every $\bar r$
    \[ \int_{\bar r}^{+\infty} \frac{ds}{G(s)} = +\infty \]
    (a lower Lebesgue integral).  With \cref{ctds:thm:radial-modulus:profile-divergence-zero},
    $G$ satisfies the divergence condition of \cref{ctds:thm:radial-modulus:ii:onto} at every
    $\bar r > 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.21. -/)
  (proof := /-- The integral over $(\bar r, \infty)$ is at least the integral over
    $(\max\{\bar r, 1\}, \infty)$, where $G$ is positive and $G(s) \le g_{\max} s$
    (\cref{ctds:lemma:radial-integral:le-gmax}), so $1/G(s) \ge 1/(g_{\max} s)$, whose integral
    diverges at $+\infty$. -/)]
theorem lintegral_Ioi_eq_top (hg : IsRadialProfile F DF xstar g)
    (hgmax : ⨆ r ∈ Ioi (0 : ℝ), (g r : EReal) < ⊤)
    (rbar : ℝ) :
    ∫⁻ s in Ioi rbar, ENNReal.ofReal (∫ t in (0 : ℝ)..s, g t)⁻¹ = ⊤ := by
  sorry

/-- **The comparison flow of a radial profile below the saturated envelope**: for a radial
profile `g`, `δ > 0` and `c_δ = G(δ)/δ`, the comparison flow of `G(r) = ∫₀ʳ g` from `r₀ ≥ 0`
satisfies `ρ(t) ≤ led(t; r₀, δ, c_δ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.25. -/
@[blueprint "ctds:rem:radial-profile:comparison-flow"
  (title := "The comparison flow of a radial profile and the saturated envelope")
  (statement := /-- Let $g$ be a radial profile for $(F, \|\cdot\|)$ at $x^\star$
    (\cref{ctds:def:radial-modulus:ii}) with radial modulus $G(r) = \int_0^r g(s) \, ds$, let
    $\delta > 0$, $c_\delta = G(\delta)/\delta$ and $r_0 \ge 0$.  The comparison flow $\rho$
    of $G$ from $r_0$ (\cref{ctds:thm:radial-modulus:comparison-flow}) satisfies
    \[ \rho(t) \le \operatorname{led}(t; r_0, \delta, c_\delta), \qquad t \ge 0 \]
    (\cref{ctds:def:linear-exponential-decay}).  With $r_0 = \|x(0) - x^\star\|$ and
    \cref{ctds:thm:radial-modulus}, this is the middle term of
    $\|x(t) - x^\star\| \le \rho(t) \le \operatorname{led}(t; \|x(0) - x^\star\|, \delta,
    c_\delta)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~6.25. -/)
  (proof := /-- $G$ is continuous on $(0, \infty)$ ($g$ is integrable near $0$ and bounded by
    $g(\varepsilon)$ on each $[\varepsilon, R]$), and $c_\delta > 0$ ($g$ is nonnegative,
    nonincreasing and positive somewhere).  By \cref{ctds:rem:radial-profile:saturation},
    $G(r) \ge c_\delta \operatorname{sat}_\delta(r)$ for $r \ge 0$, and
    \cref{ctds:thm:radial-modulus:iii} with $c = c_\delta$ gives the bound. -/)]
theorem comparisonFlow_le_linearExponentialDecay (hg : IsRadialProfile F DF xstar g)
    {r₀ δ : ℝ}
    (hδ : 0 < δ)
    (hr₀ : 0 ≤ r₀) :
    ∀ t ∈ Ici (0 : ℝ), comparisonFlow (fun r => ∫ s in (0 : ℝ)..r, g s) r₀ t ≤
      linearExponentialDecay t r₀ δ ((∫ r in (0 : ℝ)..δ, g r) / δ) := by
  sorry

end IsRadialProfile

/-! ## Radial profiles: strict contraction and reduction to a local rate -/

namespace ContinuousSystem

variable {Y : Type*} {s : ContinuousSystem E Unit Y} {F : E → E} {DF : E → E →L[ℝ] E}
  {xstar : E} {g : ℝ → ℝ}

/-- **Radial profile and strict contraction**: for the time-invariant system `ẋ = F(x)` with a
radial profile `g` at `xstar` that is positive on `(0, ∞)`, `F` continuous at `xstar`, and a norm
differentiable at every nonzero point, the system is strictly infinitesimally contracting on `E`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.23 (i). -/
@[blueprint "ctds:thm:radial-contraction:i"
  (title := "Radial profile and strict contraction")
  (statement := /-- Consider the time-invariant system $\dot x = F(x)$, with $F$ continuous at
    $x^\star$, and let $g$ be a radial profile for $(F, \|\cdot\|)$ at $x^\star$
    (\cref{ctds:def:radial-modulus:ii}) with $g(r) > 0$ for every $r > 0$.  If the norm is
    differentiable at every nonzero point, the system is strictly infinitesimally contracting on
    $E$ (\cref{ctds:fact:strong-contractivity:strict}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.23~(i). -/)
  (proof := /-- The norm is differentiable away from $\mathbf{0}$ by hypothesis.  Fix distinct
    $x, y \in E$ and let $R = \max\{\|x - x^\star\|, \|y - x^\star\|\}$, positive since $x$ and
    $y$ are not both $x^\star$, and $m = g(R) > 0$.  The closed ball
    $\overline{B}(x^\star, R)$ is convex and contains $x$ and $y$.  At every $z \ne x^\star$ in it,
    $F$ is differentiable and $0 < \|z - x^\star\| \le R$, so, $g$ being nonincreasing,
    $\mu(DF(z)) \le -g(\|z - x^\star\|) \le -m$.  $F$ is continuous at $x^\star$, and
    \cref{thm:regularPairing-pairing-le-of-logNorm-le} on the ball with $b = -m$ gives
    \[ \pair{F(x) - F(y)}{x - y} \le -m \, \|x - y\|^2 < 0 . \]
    The vector field at every time is $F$. -/)]
theorem isStrictlyInfinitesimallyContractingOn_of_isRadialProfile
    (hF : ∀ t x, s.F t x () = F x)
    (hFc : ContinuousAt F xstar)
    (hg : IsRadialProfile F DF xstar g)
    (hgpos : ∀ r > 0, 0 < g r)
    (hnorm : ∀ x : E, x ≠ 0 → DifferentiableAt ℝ (fun y => ‖y‖) x) :
    s.IsStrictlyInfinitesimallyContractingOn (fun _ => ()) univ := by
  sorry

/-- **Radial profile and a local rate of contraction**: for the time-invariant system
`ẋ = F(x)` with a radial profile `g` at `xstar` and `F` continuous at `xstar`, the system is
infinitesimally contracting with rate `g(δ)` on the closed ball `B̄(xstar, δ)`, for every `δ`:
strongly so when `g(δ) > 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.23 (ii). -/
@[blueprint "ctds:thm:radial-contraction:ii"
  (title := "Radial profile and a local rate of contraction")
  (statement := /-- Consider the time-invariant system $\dot x = F(x)$, with $F$ continuous at
    $x^\star$, and let $g$ be a radial profile for $(F, \|\cdot\|)$ at $x^\star$
    (\cref{ctds:def:radial-modulus:ii}).  For every $\delta$, the system is infinitesimally
    contracting with rate $g(\delta)$ on the closed ball $\overline{B}(x^\star, \delta)$
    (\cref{def:continuousSystem-isInfinitesimallyContractingOn}): strongly infinitesimally
    contracting when $g(\delta) > 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.23~(ii). -/)
  (proof := /-- The vector field at every time is $F$, so it suffices to show
    $\operatorname{osL}(F) \le -g(\delta)$ on $\overline{B}(x^\star, \delta)$, that is,
    $\pair{F(x) - F(y)}{x - y} \le -g(\delta) \|x - y\|^2$ for $x, y$ in the ball
    (\cref{thm:oneSidedLipschitz-le-iff}).  If $\delta \le 0$ the ball has at most one point and
    there is nothing to prove.  Let $\delta > 0$.  The ball is convex; at every $z \ne x^\star$ in
    it, $F$ is differentiable and $0 < \|z - x^\star\| \le \delta$, so, $g$ being nonincreasing,
    $\mu(DF(z)) \le -g(\|z - x^\star\|) \le -g(\delta)$.  $F$ is continuous at $x^\star$, and
    \cref{thm:regularPairing-pairing-le-of-logNorm-le} on the ball with $b = -g(\delta)$ gives the
    bound, whether or not $F$ is differentiable at $x^\star$. -/)]
theorem isInfinitesimallyContractingOn_closedBall_of_isRadialProfile {δ : ℝ}
    (hF : ∀ t x, s.F t x () = F x)
    (hFc : ContinuousAt F xstar)
    (hg : IsRadialProfile F DF xstar g) :
    s.IsInfinitesimallyContractingOn (fun _ => ()) (Metric.closedBall xstar δ) (g δ) := by
  sorry

end ContinuousSystem

namespace ContinuousSystem

variable [CompleteSpace E] {Y : Type*} {s : ContinuousSystem E Unit Y} {F : E → E} {xstar : E}
  {p : RegularPairing E} {G : ℝ → ℝ}

/-- **The closed balls around the equilibrium are forward invariant under a radial modulus**:
for the time-invariant system `ẋ = F(x)`, with `F` continuous, `F(xstar) = 0` and a radial
modulus `G` at `xstar`, every closed ball `B̄(xstar, δ)` is forward invariant.  In particular
this holds for a radial profile, whose integral is a radial modulus.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.23 (ii). -/
@[blueprint "ctds:thm:radial-contraction:ii:invariant"
  (title := "Forward invariant balls under a radial modulus")
  (statement := /-- Let $E$ be complete and consider the time-invariant system
    $\dot x = F(x)$, with $F$ continuous and $F(x^\star) = \mathbf{0}$, and let $G$ be a radial
    modulus for $(F, \|\cdot\|)$ at $x^\star$ (\cref{ctds:def:radial-modulus:i}).  For every
    $\delta$, the closed ball $\overline{B}(x^\star, \delta)$ is forward invariant
    (\cref{def:continuousSystem-isForwardInvariant}).  By \cref{ctds:lemma:radial-integral},
    this applies to a radial profile $g$ with $G(r) = \int_0^r g(s) \, ds$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.23~(ii). -/)
  (proof := /-- Let $x$ be a trajectory on $[t_0, t_1]$ with $\|x(t_0) - x^\star\| \le \delta$.
    The system is time-invariant, so $t \mapsto x(t + t_0)$ is a trajectory on
    $[0, t_1 - t_0]$ (\cref{lem:continuousSystem-isTrajectoryOn-comp-add}).  By
    \cref{ctds:thm:radial-modulus}, $\|x(t + t_0) - x^\star\| \le \rho(t)$, where $\rho$ is the
    comparison flow of $G$ from $r_0 = \|x(t_0) - x^\star\|$; and $\rho(t) \le r_0$, since
    $\rho(0) = r_0$ (\cref{ctds:thm:radial-modulus:comparison-flow:initial-value}), $\rho$ is
    nonincreasing while positive (\cref{ctds:thm:radial-modulus:i:strict-anti}) and vanishes
    afterwards (\cref{ctds:thm:radial-modulus:i:vanish}).  Hence
    $\|x(t) - x^\star\| \le r_0 \le \delta$ on $[t_0, t_1]$. -/)]
theorem isForwardInvariant_closedBall_of_isRadialModulus {δ : ℝ}
    (hF : ∀ t x, s.F t x () = F x)
    (hFc : Continuous F)
    (hFx : F xstar = 0)
    (hG : p.IsRadialModulus F xstar G) :
    s.IsForwardInvariant (fun _ => ()) (Metric.closedBall xstar δ) := by
  sorry

end ContinuousSystem

namespace IsRadialProfile

variable {F : E → E} {DF : E → E →L[ℝ] E} {xstar : E} {g : ℝ → ℝ}

/-- **The comparison flow of a radial profile below the envelope with the local rate**: for a
radial profile `g` and `δ > 0` with `g(δ) > 0`, the comparison flow of `G(r) = ∫₀ʳ g` from
`r₀ ≥ 0` satisfies `ρ(t) ≤ led(t; r₀, δ, g(δ))`.  With `r₀ = ‖x(0) - xstar‖`, this is the right
inequality of `‖x(t) - xstar‖ ≤ ρ(t) ≤ led(t; ‖x(0) - xstar‖, δ, g(δ))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.23 (ii),
equation (6.54). -/
@[blueprint "ctds:eq:radial-profile-led"
  (title := "The comparison flow of a radial profile and the local rate")
  (statement := /-- Let $g$ be a radial profile for $(F, \|\cdot\|)$ at $x^\star$
    (\cref{ctds:def:radial-modulus:ii}) with radial modulus $G(r) = \int_0^r g(s) \, ds$, let
    $\delta > 0$ with $g(\delta) > 0$, and let $r_0 \ge 0$.  The comparison flow $\rho$ of $G$
    from $r_0$ (\cref{ctds:thm:radial-modulus:comparison-flow}) satisfies
    \[ \rho(t) \le \operatorname{led}\bigl(t; r_0, \delta, g(\delta)\bigr), \qquad t \ge 0 \]
    (\cref{ctds:def:linear-exponential-decay}).  With $r_0 = \|x(0) - x^\star\|$ and
    \cref{ctds:thm:radial-modulus}, this is the right inequality of
    $\|x(t) - x^\star\| \le \rho(t) \le \operatorname{led}\bigl(t; \|x(0) - x^\star\|, \delta,
    g(\delta)\bigr)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.23~(ii), equation~(6.54). -/)
  (proof := /-- $G$ is continuous on $(0, \infty)$ ($g$ is integrable near $0$ and bounded by
    $g(\varepsilon)$ on each $[\varepsilon, R]$).  Monotonicity of $g$ gives
    $G(r) \ge g(\delta) \operatorname{sat}_\delta(r)$ for every $r \ge 0$: if $r \le \delta$, then
    $\operatorname{sat}_\delta(r) = r$ and $G(r) \ge r g(r) \ge r g(\delta)$
    (\cref{ctds:lemma:radial-integral:average}); if $r > \delta$, then
    $\operatorname{sat}_\delta(r) = \delta$ and $G(r) \ge G(\delta) \ge \delta g(\delta)$
    (\cref{ctds:lemma:radial-integral:monotone}).  Then \cref{ctds:thm:radial-modulus:iii} with
    $c = g(\delta) > 0$ gives the bound. -/)]
theorem comparisonFlow_le_linearExponentialDecay_of_pos (hg : IsRadialProfile F DF xstar g)
    {r₀ δ : ℝ}
    (hδ : 0 < δ)
    (hgδ : 0 < g δ)
    (hr₀ : 0 ≤ r₀) :
    ∀ t ∈ Ici (0 : ℝ), comparisonFlow (fun r => ∫ s in (0 : ℝ)..r, g s) r₀ t ≤
      linearExponentialDecay t r₀ δ (g δ) := by
  sorry

end IsRadialProfile
