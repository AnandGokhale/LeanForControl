/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Analysis.SpecialFunctions.Exp
public import ControlLib.Contraction.Properties.Tracking
public import ControlLib.Stability.Continuous.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Architect
import ControlLib.Contraction.Properties.Equilibrium
import ControlLib.Contraction.Norms.LogNorm
import ControlLib.ODEs.ComparisonLemma

/-!
# Sensitivity conditioning

The interconnection of a slow system `ẋ = F(x, z)` with a fast system `ż = G(x, z)` that is
strongly contracting in `z`, uniformly in `x`, is *sensitivity conditioned* when the fast dynamics
feed forward the sensitivity of the slow manifold `G(x, z) = 0` to the slow state:
`ż = G(x, z) - (∂_z G(x, z))⁻¹ ∂_x G(x, z) ẋ`.  Along its trajectories the residual `G(x, z)`
evolves autonomously, `d/dt G(x, z) = ∂_z G(x, z) G(x, z)`: the cross-coupling cancels exactly.

Throughout, `F : X → Z → X` is continuous, `G : X → Z → Z` is continuously differentiable, `Z` is
finite-dimensional, and (C1) `osL(G(x, ·)) ≤ -c_g` for every `x`, with `c_g > 0`.  The
equilibrium map `z⋆` of the fast system, `G(x, z⋆(x)) = 0`, is then continuously differentiable
(`contDiff_equilibrium_of_oneSidedLipschitz_le`, in `Contraction/Properties/Tracking.lean`).

## Main definitions

* `sensitivityConditionedField` — the vector field `(x, z) ↦ (F(x, z), G(x, z) -
  (∂_z G(x, z))⁻¹ ∂_x G(x, z) F(x, z))` of the sensitivity-conditioned interconnection.

## Main results

* `isInvertible_fderiv_of_oneSidedLipschitz_le` — the Jacobian of a strongly contracting map is
  invertible; so `∂_z G(x, z)` is, and the correction term is well defined;
* `continuous_sensitivityConditionedField` — the vector field is continuous, so trajectories exist
  from every initial state and are continuously differentiable;
* `ContinuousSystem.IsTrajectoryOn.hasDerivWithinAt_residual_of_sensitivityConditioning` — the
  exact cancellation `d/dt G(x, z) = ∂_z G(x, z) G(x, z)` along trajectories.

Theorem 7.15, along every trajectory on a segment `[0, t₁]` (so on `[0, ∞)` by restriction), with
the reduced vector field `f_r(x) = F(x, z⋆(x))`, `osL(f_r) ≤ -c_fred`, `f_r(x⋆) = 0`, and the
Lipschitz constants `ℓ_fz`, `ℓ_fred`, `ℓ_gz` of `F(x, ·)`, `f_r`, `G(x, ·)`:

* `ContinuousSystem.IsTrajectoryOn.norm_residual_le_exp_of_sensitivityConditioning` — the residual
  decays, `‖G(x(t), z(t))‖ ≤ e^{-c_g t} ‖G(x(0), z(0))‖`;
* `ContinuousSystem.IsTrajectoryOn.norm_sub_zstar_le_of_sensitivityConditioning` — (i), the
  tracking error decays, `‖z(t) - z⋆(x(t))‖ ≤ ℓ_gz / c_g ‖z(0) - z⋆(x(0))‖ e^{-c_g t}`;
* `ContinuousSystem.IsTrajectoryOn.diniDerivRight_norm_reducedField_le_of_sensitivityConditioning`
  — the reduced speed satisfies
  `D⁺‖f_r(x)‖ ≤ -c_fred ‖f_r(x)‖ + ℓ_fred ℓ_fz ‖z - z⋆(x)‖`;
* `ContinuousSystem.IsTrajectoryOn.norm_sub_xstar_le_of_sensitivityConditioning` — (ii), the
  bound on the reduced-state error `‖x(t) - x⋆‖`, with the kernel `Real.expConvolutionKernel`;
* `ContinuousSystem.isForwardComplete_of_sensitivityConditioning` — every solution exists for
  all forward time;
* `ContinuousSystem.globallyExponentiallyStableWithRate_of_sensitivityConditioning`,
  `ContinuousSystem.globallyExponentiallyStableWithRate_of_lt_min_of_sensitivityConditioning` —
  (iii), for `z⋆` Lipschitz, `(x⋆, z⋆(x⋆))` is globally exponentially stable with rate
  `min(c_fred, c_g)` if `c_fred ≠ c_g`, and with every rate below `min(c_fred, c_g)`.
-/

@[expose] public section

open Set

open scoped NNReal LogNorm

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z] {F : X → Z → X} {G : X → Z → Z} {c_g : ℝ≥0}

/-- The **sensitivity-conditioned interconnection** of the slow system `ẋ = F(x, z)` with the fast
system `ż = G(x, z) - (∂_z G(x, z))⁻¹ ∂_x G(x, z) ẋ`, with `ẋ = F(x, z)` substituted in the fast
equation: the vector field on `X × Z`
`(x, z) ↦ (F(x, z), G(x, z) - (∂_z G(x, z))⁻¹ ∂_x G(x, z) F(x, z))`.  The partial derivatives
are the derivatives of `G(x, ·)` and `G(·, z)`.  Under (C1) the inverse exists
(`isInvertible_fderiv_of_oneSidedLipschitz_le`).

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (7.32). -/
@[blueprint "ctds:eq:sc-system"
  (title := "Sensitivity-conditioned interconnection")
  (statement := /-- For $F : X \times Z \to X$ and $G : X \times Z \to Z$, the
    \emph{sensitivity-conditioned interconnection} is
    \begin{align*}
      \dot x &= F(x, z), \\
      \dot z &= G(x, z) - \bigl(\partial_z G(x, z)\bigr)^{-1} \partial_x G(x, z)\, \dot x,
    \end{align*}
    that is, after substituting $\dot x = F(x, z)$ into the second equation, the system on
    $X \times Z$ (\cref{def:continuousSystem}) with the vector field
    \[ (x, z) \mapsto \Bigl(F(x, z),\; G(x, z) - \bigl(\partial_z G(x, z)\bigr)^{-1}
      \partial_x G(x, z)\, F(x, z)\Bigr). \]
    Here $\partial_z G(x, z)$ and $\partial_x G(x, z)$ are the derivatives of $G(x, \cdot)$ at
    $z$ and of $G(\cdot, z)$ at $x$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(7.32). -/)]
noncomputable def sensitivityConditionedField (F : X → Z → X) (G : X → Z → Z) (p : X × Z) :
    X × Z :=
  (F p.1 p.2, G p.1 p.2 -
    (fderiv ℝ (G p.1) p.2).inverse (fderiv ℝ (fun x => G x p.2) p.1 (F p.1 p.2)))

/-- **The Jacobian of a strongly contracting map is invertible**: on a finite-dimensional `Z`, if
`osL f ≤ -c` with `c > 0` and `f` is differentiable at `z`, then `Df(z)` is invertible.  For
`f = G(x, ·)` under (C1): `∂_z G(x, z)` is invertible, so the correction term of the
sensitivity-conditioned interconnection is well defined.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (7.32). -/
@[blueprint "ctds:eq:sc-system:invertible"
  (title := "The fast Jacobian is invertible")
  (latexEnv := "lemma")
  (statement := /-- Let $Z$ be finite-dimensional, $c > 0$, and $f : Z \to Z$ with
    $\operatorname{osL}(f) \le -c$ (\cref{def:oneSidedLipschitz}), differentiable at $z$.  Then
    $Df(z)$ is invertible.  In particular, if
    $\operatorname{osL}\bigl(G(x, \cdot)\bigr) \le -c_g < 0$, then $\partial_z G(x, z)$ is
    invertible and the sensitivity-conditioned interconnection (\cref{ctds:eq:sc-system}) is
    well defined.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(7.32). -/)
  (proof := /-- On the zero space every linear map is invertible.  Otherwise the one-sided
    Lipschitz bound gives $\mu(Df(z)) \le -c < 0$
    (\cref{lem:logNorm-le-of-oneSidedLipschitz-le}), and an operator with negative log norm is
    invertible (\cref{lem:isInvertible-of-logNorm-neg}). -/)]
theorem isInvertible_fderiv_of_oneSidedLipschitz_le [FiniteDimensional ℝ Z] {f : Z → Z} {z : Z}
    {c : ℝ≥0}
    (hf : DifferentiableAt ℝ f z)
    (hosL : osL f ≤ ((-c : ℝ) : EReal))
    (hc : 0 < c) :
    (fderiv ℝ f z).IsInvertible := by
  rcases subsingleton_or_nontrivial Z with hZ | hZ
  · exact .of_inverse (g := 0) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  -- `μ(Df(z)) ≤ osL f ≤ -c < 0`
  have hμ := (RegularPairing.ofNorm Z).logNorm_le_of_oneSidedLipschitz_le hosL Filter.univ_mem
    hf.hasFDerivAt
  exact isInvertible_of_logNorm_neg (hμ.trans_lt (neg_lt_zero.2 (by exact_mod_cast hc)))

/-- **The sensitivity-conditioned vector field is continuous**: on a finite-dimensional `Z`, for
`F` continuous, `G` continuously differentiable and (C1) `osL(G(x, ·)) ≤ -c_g` for every `x`, with
`c_g > 0`, the vector field `sensitivityConditionedField F G` is continuous.

Consequences, not part of this statement: every trajectory is continuously differentiable, and,
if `X` is finite-dimensional as well, by Peano trajectories exist from every initial state
(`ContinuousSystem.exists_isTrajectoryOn_Icc`).

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (7.32). -/
@[blueprint "ctds:eq:sc-system:continuous"
  (title := "The sensitivity-conditioned vector field is continuous")
  (latexEnv := "lemma")
  (statement := /-- Let $Z$ be finite-dimensional, $c_g > 0$, $F : X \times Z \to X$ continuous
    and $G : X \times Z \to Z$ continuously differentiable, with
    \begin{enumerate}
    \item[(C1)] $\operatorname{osL}\bigl(G(x, \cdot)\bigr) \le -c_g$
      (\cref{def:oneSidedLipschitz}) for every $x \in X$.
    \end{enumerate}
    Then the vector field of the sensitivity-conditioned interconnection
    (\cref{ctds:eq:sc-system}) is continuous on $X \times Z$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(7.32). -/)
  (proof := /-- The first component $F$ is continuous.  Since $G$ is continuously
    differentiable, its derivative $DG$ is continuous on $X \times Z$, and so are the partial
    derivatives $\partial_x G = DG \circ \iota_X$ and $\partial_z G = DG \circ \iota_Z$, where
    $\iota_X$, $\iota_Z$ are the inclusions of $X$ and $Z$ into $X \times Z$ (by the chain rule
    they are the derivatives of $G(\cdot, z)$ and $G(x, \cdot)$).  By (C1),
    $\partial_z G(x, z)$ is invertible at every point (\cref{ctds:eq:sc-system:invertible}), and
    inversion is continuous at invertible operators of the finite-dimensional, hence complete,
    space $Z$.  So $(x, z) \mapsto (\partial_z G(x, z))^{-1} \partial_x G(x, z) F(x, z)$ is a
    composition of continuous maps, and so is the second component. -/)]
theorem continuous_sensitivityConditionedField [FiniteDimensional ℝ Z]
    (hF : Continuous (Function.uncurry F))
    (hG : ContDiff ℝ 1 (Function.uncurry G))
    (hosL : ∀ x, osL (G x) ≤ ((-c_g : ℝ) : EReal))
    (hc : 0 < c_g) :
    Continuous (sensitivityConditionedField F G) := by
  have hdiff := hG.differentiable one_ne_zero
  -- `∂_z G = DG ∘ ι_Z` and `∂_x G = DG ∘ ι_X`, both continuous in `(x, z)`
  have hpart : sensitivityConditionedField F G = fun p =>
      (F p.1 p.2, G p.1 p.2 - (fderiv ℝ (Function.uncurry G) p ∘L .inr ℝ X Z).inverse
        ((fderiv ℝ (Function.uncurry G) p ∘L .inl ℝ X Z) (F p.1 p.2))) := by
    ext1 p
    rw [sensitivityConditionedField, fderiv_eq_fderiv_uncurry_comp_inr (hdiff p),
      fderiv_eq_fderiv_uncurry_comp_inl (hdiff p)]
  have hDG := hG.continuous_fderiv one_ne_zero
  -- inversion is continuous at the invertible `∂_z G(x, z)`
  have hinv : Continuous fun p => (fderiv ℝ (Function.uncurry G) p ∘L .inr ℝ X Z).inverse := by
    refine continuous_iff_continuousAt.2 fun p =>
      ContinuousAt.comp (g := ContinuousLinearMap.inverse) ?_
        (hDG.clm_comp continuous_const).continuousAt
    refine (ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse (n := 0) ?_).continuousAt
    rw [← fderiv_eq_fderiv_uncurry_comp_inr (hdiff p)]
    exact isInvertible_fderiv_of_oneSidedLipschitz_le
      ((hG.comp (contDiff_prodMk_right p.1)).differentiable one_ne_zero p.2) (hosL p.1) hc
  rw [hpart]
  exact hF.prodMk
    (hG.continuous.sub (hinv.clm_apply ((hDG.clm_comp continuous_const).clm_apply hF)))

namespace ContinuousSystem

variable {Y : Type*} {s : ContinuousSystem (X × Z) Unit Y} {x : ℝ → X} {z : ℝ → Z} {I : Set ℝ}

/-- **Exact cancellation**: along every trajectory `(x, z)` of the sensitivity-conditioned
interconnection on an interval `I`, the residual `G(x(t), z(t))` evolves autonomously,
`d/dt G(x, z) = ∂_z G(x, z) G(x, z)`: the cross-coupling `∂_x G(x, z) ẋ` cancels.  Hypotheses as
in `continuous_sensitivityConditionedField`, with `X` complete.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 7.5.4. -/
@[blueprint "ctds:eq:sc-system:cancellation"
  (title := "Sensitivity conditioning: exact cancellation")
  (latexEnv := "lemma")
  (statement := /-- Under the assumptions of \cref{ctds:eq:sc-system:continuous}, with $X$
    complete, let $(x, z)$ be a trajectory of the sensitivity-conditioned interconnection
    (\cref{ctds:eq:sc-system}) on an interval $I$
    (\cref{def:continuousSystem-isTrajectoryOn}).  Then, for every $t \in I$,
    \[ \frac{d}{dt} G(x(t), z(t)) = \partial_z G(x(t), z(t))\, G(x(t), z(t)), \]
    the derivative taken within $I$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~7.5.4. -/)
  (proof := /-- The vector field is continuous (\cref{ctds:eq:sc-system:continuous}), so the
    trajectory is differentiable within $I$ with derivative the vector field along it
    (\cref{lem:continuousSystem-isTrajectoryOn-isIntegralCurveOn}):
    $\dot x = F$ and $\dot z = G - (\partial_z G)^{-1} \partial_x G\, F$, all evaluated at
    $(x(t), z(t))$.  By the chain rule, with $DG = \partial_x G \circ \pi_X + \partial_z G \circ
    \pi_Z$,
    \[ \frac{d}{dt} G(x, z) = \partial_x G\, \dot x + \partial_z G\, \dot z
      = \partial_x G\, F + \partial_z G \Bigl(G - (\partial_z G)^{-1} \partial_x G\, F\Bigr)
      = \partial_z G\, G, \]
    since $\partial_z G\, (\partial_z G)^{-1} = I$ (\cref{ctds:eq:sc-system:invertible}). -/)]
theorem IsTrajectoryOn.hasDerivWithinAt_residual_of_sensitivityConditioning [CompleteSpace X]
    [FiniteDimensional ℝ Z]
    (hs : ∀ t p, s.F t p () = sensitivityConditionedField F G p)
    (hF : Continuous (Function.uncurry F))
    (hG : ContDiff ℝ 1 (Function.uncurry G))
    (hosL : ∀ x, osL (G x) ≤ ((-c_g : ℝ) : EReal))
    (hc : 0 < c_g)
    (hI : I.OrdConnected)
    (hxz : s.IsTrajectoryOn (fun _ => ()) (fun t => (x t, z t)) I) :
    ∀ t ∈ I, HasDerivWithinAt (fun τ => G (x τ) (z τ))
      (fderiv ℝ (G (x t)) (z t) (G (x t) (z t))) I t := by
  intro t ht
  -- the field is continuous along the trajectory, so `(ẋ, ż)` is the field
  have hcont : ContinuousOn (fun τ => s.vectorField (fun _ => ()) τ (x τ, z τ)) I := by
    simp only [vectorField_apply, hs]
    exact (continuous_sensitivityConditionedField hF hG hosL hc).comp_continuousOn
      (hxz.continuousOn hI)
  have hxzd := hxz.isIntegralCurveOn hI hcont t ht
  simp only [vectorField_apply, hs] at hxzd
  -- the chain rule, with `DG = ∂_x G ∘ π_X + ∂_z G ∘ π_Z` and `∂_x G = DG ∘ ι_X`,
  -- `∂_z G = DG ∘ ι_Z` at `(x(t), z(t))`
  have hdiff := hG.differentiable one_ne_zero (x t, z t)
  refine (hdiff.hasFDerivAt.comp_hasDerivWithinAt (l := Function.uncurry G) t hxzd).congr_deriv ?_
  rw [← ContinuousLinearMap.comp_inl_add_comp_inr, sensitivityConditionedField,
    fderiv_eq_fderiv_uncurry_comp_inr hdiff, fderiv_eq_fderiv_uncurry_comp_inl hdiff]
  -- the cross-coupling cancels through `∂_z G (∂_z G)⁻¹ = I`
  have hinv : (fderiv ℝ (G (x t)) (z t)).IsInvertible := isInvertible_fderiv_of_oneSidedLipschitz_le
    ((hG.comp (contDiff_prodMk_right (x t))).differentiable one_ne_zero (z t)) (hosL (x t)) hc
  rw [fderiv_eq_fderiv_uncurry_comp_inr hdiff] at hinv
  rw [map_sub, hinv.self_apply_inverse, add_sub_cancel]

/-! ### Tracking and stability -/

variable {zstar : X → Z} {xstar : X} {c_fred ℓ_fz ℓ_gz ℓ_fred ℓ_zstar : ℝ≥0} {t₁ : ℝ}

/-- **The residual decays exponentially**: along every trajectory `(x, z)` of the
sensitivity-conditioned interconnection on a segment `[0, t₁]`, under the hypotheses of
`continuous_sensitivityConditionedField` with `X` complete,
`‖G(x(t), z(t))‖ ≤ e^{-c_g t} ‖G(x(0), z(0))‖` for `t ∈ [0, t₁]`.  A trajectory on `[0, ∞)` is
covered by restriction to `[0, t]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 7.15 (i). -/
@[blueprint "ctds:thm:sensitivity-conditioning:i:residual"
  (title := "Sensitivity conditioning: the residual decays exponentially")
  (latexEnv := "lemma")
  (statement := /-- Under the assumptions of \cref{ctds:eq:sc-system:continuous}, with $X$
    complete, let $(x, z)$ be a trajectory of the sensitivity-conditioned interconnection
    (\cref{ctds:eq:sc-system}) on a segment $[0, t_1]$
    (\cref{def:continuousSystem-isTrajectoryOn}).  Then
    \[ \|G(x(t), z(t))\| \le e^{-c_g t}\, \|G(x(0), z(0))\|, \qquad t \in [0, t_1]. \]
    A trajectory on $[0, \infty)$ is covered by restriction to $[0, t]$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~7.15~(i). -/)
  (proof := /-- If $Z = \{0\}$ both sides vanish; let $Z$ be nontrivial.  Write
    $v(t) = G(x(t), z(t))$ and $J(t) = \partial_z G(x(t), z(t))$.  By the exact cancellation
    (\cref{ctds:eq:sc-system:cancellation}) on $[0, t_1]$, $v$ is differentiable within
    $[0, t_1]$ with $\dot v = J v$; this derivative is continuous, since $DG$, $G$, $x$ and $z$
    are.  By (C1) and the Jacobian test
    (\cref{thm:oneSidedLipschitz-eq-iSup-logNorm}, with $C = Z$),
    $\mu(J(t)) \le -c_g$ (\cref{def:logNorm}).  Coppel's inequality along a curve
    (\cref{lem:norm-le-exp-mul-of-hasDerivWithinAt-of-logNorm-le}) gives
    $\|v(t)\| \le e^{-c_g t} \|v(0)\|$ for $t \in [0, t_1]$. -/)]
theorem IsTrajectoryOn.norm_residual_le_exp_of_sensitivityConditioning [CompleteSpace X]
    [FiniteDimensional ℝ Z]
    (hs : ∀ t p, s.F t p () = sensitivityConditionedField F G p)
    (hF : Continuous (Function.uncurry F))
    (hG : ContDiff ℝ 1 (Function.uncurry G))
    (hosL : ∀ x, osL (G x) ≤ ((-c_g : ℝ) : EReal))
    (hc_g : 0 < c_g)
    (hxz : s.IsTrajectoryOn (fun _ => ()) (fun t => (x t, z t)) (Icc 0 t₁)) :
    ∀ t ∈ Icc 0 t₁, ‖G (x t) (z t)‖ ≤ Real.exp (-c_g * t) * ‖G (x 0) (z 0)‖ := by
  rcases subsingleton_or_nontrivial Z with hZ | hZ
  · intro t _
    rw [Subsingleton.elim (G (x t) (z t)) 0, norm_zero]
    positivity
  have hdiff := hG.differentiable one_ne_zero
  -- the exact cancellation: `v = G(x, z)` satisfies `v̇ = J v`, `J(t) = ∂_z G(x(t), z(t))`
  have hvd := hxz.hasDerivWithinAt_residual_of_sensitivityConditioning hs hF hG hosL hc_g
    ordConnected_Icc
  -- `J v` is continuous, as `∂_z G = DG ∘ ι_Z`
  have hJv : ContinuousOn (fun τ => fderiv ℝ (G (x τ)) (z τ) (G (x τ) (z τ))) (Icc 0 t₁) := by
    have hxzc := hxz.continuousOn ordConnected_Icc
    refine ContinuousOn.congr (f := fun τ => (fderiv ℝ (Function.uncurry G) (x τ, z τ) ∘L
      .inr ℝ X Z) (G (x τ) (z τ))) ?_ fun τ _ => by
        rw [fderiv_eq_fderiv_uncurry_comp_inr (hdiff _)]
    exact (((hG.continuous_fderiv one_ne_zero).comp_continuousOn hxzc).clm_comp
      continuousOn_const).clm_apply (hG.continuous.comp_continuousOn hxzc)
  -- (C1) and the Jacobian test: `μ(J(t)) ≤ -c_g`
  have hμ : ∀ τ ∈ Ico (0 : ℝ) t₁, μ (fderiv ℝ (G (x τ)) (z τ)) ≤ -c_g := fun τ _ =>
    (oneSidedLipschitz_le_iff_logNorm_le isOpen_univ convex_univ
      (DF := fun w => fderiv ℝ (G (x τ)) w) (fun w _ =>
        ((hG.comp (contDiff_prodMk_right (x τ))).differentiable one_ne_zero w).hasFDerivAt)
      (-c_g)).1 (hosL (x τ)) (z τ) (mem_univ _)
  intro t ht
  simpa using norm_le_exp_mul_of_hasDerivWithinAt_of_logNorm_le hvd hJv hμ t ht

/-- **Sensitivity-conditioned tracking**: along every trajectory `(x, z)` of the
sensitivity-conditioned interconnection on a segment `[0, t₁]`, with `X` complete and `Z`
finite-dimensional, `F` continuous, `G` continuously differentiable, (C1) `osL(G(x, ·)) ≤ -c_g`
for every `x`, `c_g > 0`, every `G(x, ·)` `ℓ_gz`-Lipschitz, and `z⋆` the equilibrium map
(`G(x, z⋆(x)) = 0`), the tracking error satisfies
`‖z(t) - z⋆(x(t))‖ ≤ ℓ_gz / c_g ‖z(0) - z⋆(x(0))‖ e^{-c_g t}` for `t ∈ [0, t₁]`.  A trajectory
on `[0, ∞)` is covered by restriction to `[0, t]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 7.15 (i). -/
@[blueprint "ctds:thm:sensitivity-conditioning:i"
  (title := "Sensitivity-conditioned tracking and stability: tracking bound")
  (statement := /-- Let $X$ be complete and $Z$ finite-dimensional, $F : X \times Z \to X$
    continuous and $G : X \times Z \to Z$ continuously differentiable, $c_g > 0$ and
    $\ell_{G,z} \ge 0$, with
    \begin{enumerate}
    \item[(C1)] $\operatorname{osL}\bigl(G(x, \cdot)\bigr) \le -c_g$
      (\cref{def:oneSidedLipschitz}) for every $x \in X$;
    \item[(C3)] $\|G(x, z) - G(x, z')\| \le \ell_{G,z} \|z - z'\|$ for all $x \in X$ and
      $z, z' \in Z$,
    \end{enumerate}
    and let $z^\star : X \to Z$ satisfy $G(x, z^\star(x)) = 0$ for every $x$.  Then every
    trajectory $(x, z)$ of the sensitivity-conditioned interconnection
    (\cref{ctds:eq:sc-system}) on a segment $[0, t_1]$
    (\cref{def:continuousSystem-isTrajectoryOn}) satisfies
    \[ \|z(t) - z^\star(x(t))\| \le \frac{\ell_{G,z}}{c_g}\, \|z(0) - z^\star(x(0))\|\,
      e^{-c_g t}, \qquad t \in [0, t_1]. \]
    A trajectory on $[0, \infty)$ is covered by restriction to $[0, t]$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~7.15~(i). -/)
  (proof := /-- Let $v(t) = G(x(t), z(t))$.  The residual decays,
    $\|v(t)\| \le e^{-c_g t} \|v(0)\|$ (\cref{ctds:thm:sensitivity-conditioning:i:residual}).
    By the lower bound property of $G(x(t), \cdot)$
    (\cref{lem:mul-norm-sub-le-norm-sub-of-oneSidedLipschitz-le}) and
    $G(x, z^\star(x)) = 0$,
    \[ c_g \|z(t) - z^\star(x(t))\| \le \|G(x(t), z(t)) - G(x(t), z^\star(x(t)))\|
      = \|v(t)\| , \]
    and by (C3) at $t = 0$,
    $\|v(0)\| = \|G(x(0), z(0)) - G(x(0), z^\star(x(0)))\| \le \ell_{G,z} \|z(0) -
    z^\star(x(0))\|$.  Chain the three inequalities and divide by $c_g > 0$. -/)]
theorem IsTrajectoryOn.norm_sub_zstar_le_of_sensitivityConditioning [CompleteSpace X]
    [FiniteDimensional ℝ Z]
    (hs : ∀ t p, s.F t p () = sensitivityConditionedField F G p)
    (hF : Continuous (Function.uncurry F))
    (hG : ContDiff ℝ 1 (Function.uncurry G))
    (hosL : ∀ x, osL (G x) ≤ ((-c_g : ℝ) : EReal))
    (hc_g : 0 < c_g)
    (hzstar : ∀ x, G x (zstar x) = 0)
    (hℓ_gz : ∀ x, LipschitzWith ℓ_gz (G x))
    (hxz : s.IsTrajectoryOn (fun _ => ()) (fun t => (x t, z t)) (Icc 0 t₁)) :
    ∀ t ∈ Icc 0 t₁,
      ‖z t - zstar (x t)‖ ≤ ℓ_gz / c_g * ‖z 0 - zstar (x 0)‖ * Real.exp (-c_g * t) := by
  intro t ht
  have hc : (0 : ℝ) < c_g := hc_g
  calc ‖z t - zstar (x t)‖ = (c_g : ℝ)⁻¹ * (c_g * ‖z t - zstar (x t)‖) := by field_simp
    -- the lower bound property of `G(x(t), ·)`, with `G(x(t), z⋆(x(t))) = 0`
    _ ≤ (c_g : ℝ)⁻¹ * ‖G (x t) (z t)‖ := by
        gcongr
        simpa [hzstar] using
          mul_norm_sub_le_norm_sub_of_oneSidedLipschitz_le (hosL (x t)) (mem_univ (z t))
            (mem_univ (zstar (x t)))
    -- the residual decays
    _ ≤ (c_g : ℝ)⁻¹ * (Real.exp (-c_g * t) * ‖G (x 0) (z 0)‖) := by
        gcongr
        exact hxz.norm_residual_le_exp_of_sensitivityConditioning hs hF hG hosL hc_g t ht
    -- (C3) at `t = 0`, with `G(x(0), z⋆(x(0))) = 0`
    _ ≤ (c_g : ℝ)⁻¹ * (Real.exp (-c_g * t) * (ℓ_gz * ‖z 0 - zstar (x 0)‖)) := by
        gcongr
        simpa [hzstar] using (hℓ_gz (x 0)).norm_sub_le (z 0) (zstar (x 0))
    _ = ℓ_gz / c_g * ‖z 0 - zstar (x 0)‖ * Real.exp (-c_g * t) := by ring

/-- The slow state of a trajectory of the sensitivity-conditioned interconnection is
differentiable, with `ẋ = F(x, z)`: the first component of the trajectory equation has the
continuous integrand `F(x, z)`. -/
private lemma IsTrajectoryOn.hasDerivWithinAt_slow_of_sensitivityConditioning [CompleteSpace X]
    [CompleteSpace Z] {a b : ℝ}
    (hs : ∀ t p, s.F t p () = sensitivityConditionedField F G p)
    (hF : Continuous (Function.uncurry F))
    (hxz : s.IsTrajectoryOn (fun _ => ()) (fun t => (x t, z t)) (Icc a b)) :
    ∀ t ∈ Icc a b, HasDerivWithinAt x (F (x t) (z t)) (Icc a b) t := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  have hxzc := hxz.continuousOn ordConnected_Icc
  have hFc : ContinuousOn (fun τ => F (x τ) (z τ)) (Icc a b) :=
    hF.comp_continuousOn (f := fun τ => (x τ, z τ)) hxzc
  -- the first component of `(x, z)(τ) - (x, z)(a) = ∫_a^τ field`
  refine (isIntegralSolution_iff_isIntegralCurveOn_Icc (F := fun τ y => F y (z τ)) hab hFc).1
    (fun τ hτ => ?_) t ht
  rw [uIcc_of_le hab] at hτ
  obtain ⟨hint, heq⟩ := hxz a τ hτ.1 (Icc_subset_Icc_right hτ.2)
  refine ⟨(hFc.mono (Icc_subset_Icc_right hτ.2)).intervalIntegrable_of_Icc hτ.1, ?_⟩
  have h1 := congrArg Prod.fst heq
  simp only [vectorField_apply, hs, Prod.fst_sub] at h1 hint
  have hfst := (ContinuousLinearMap.fst ℝ X Z).intervalIntegral_comp_comm hint
  simp only [ContinuousLinearMap.coe_fst'] at hfst
  rw [← hfst] at h1
  simp only [sensitivityConditionedField] at h1
  rw [← h1, add_sub_cancel]

/-- **The reduced speed along the slow state**: along every trajectory `(x, z)` of the
sensitivity-conditioned interconnection on a segment `[0, t₁]`, with `X`, `Z` complete, `F`
continuous, every `F(x, ·)` `ℓ_fz`-Lipschitz, and the reduced vector field
`f_r = fun x => F x (zstar x)` one-sided Lipschitz with `-c_fred` and `ℓ_fred`-Lipschitz, the
reduced speed `‖f_r(x)‖` satisfies
`D⁺‖f_r(x)‖(t) ≤ -c_fred ‖f_r(x(t))‖ + ℓ_fred ℓ_fz ‖z(t) - zstar(x(t))‖` for `t ∈ [0, t₁)`.
A trajectory on `[0, ∞)` is covered by restriction to `[0, t]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 7.15 (ii). -/
@[blueprint "ctds:thm:sensitivity-conditioning:ii:dini"
  (title := "Sensitivity conditioning: Dini bound on the reduced speed")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ and $Z$ be complete, $F : X \times Z \to X$ continuous and
    $G : X \times Z \to Z$, $c_{F_{\mathrm{red}}}, \ell_{F,z}, \ell_{F_{\mathrm{red}}} \ge 0$,
    and $z^\star : X \to Z$.  Assume that
    $\|F(x, z) - F(x, z')\| \le \ell_{F,z} \|z - z'\|$ for all $x \in X$ and $z, z' \in Z$, and
    that the reduced vector field $F_{\mathrm{red}}(x) := F(x, z^\star(x))$ satisfies
    $\operatorname{osL}(F_{\mathrm{red}}) \le -c_{F_{\mathrm{red}}}$
    (\cref{def:oneSidedLipschitz}) and is $\ell_{F_{\mathrm{red}}}$-Lipschitz.  Let $(x, z)$ be
    a trajectory of the sensitivity-conditioned interconnection (\cref{ctds:eq:sc-system}) on a
    segment $[0, t_1]$ (\cref{def:continuousSystem-isTrajectoryOn}).  Then
    $v_1(t) := \|F_{\mathrm{red}}(x(t))\|$ satisfies
    \[ D^{+} v_1(t) \le -c_{F_{\mathrm{red}}}\, v_1(t)
      + \ell_{F_{\mathrm{red}}}\, \ell_{F,z}\, \|z(t) - z^\star(x(t))\|,
      \qquad t \in [0, t_1) \]
    (\cref{def:diniDerivRight}).  A trajectory on $[0, \infty)$ is covered by restriction to
    $[0, t]$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~7.15~(ii). -/)
  (proof := /-- The first component of the trajectory equation is
    $x(b) - x(a) = \int_a^b F(x(\tau), z(\tau))\,\mathrm{d}\tau$, with continuous integrand, so
    $x$ is differentiable within $[0, t_1]$ with $\dot x = F(x, z)$.  Write
    $\dot x = F_{\mathrm{red}}(x) + d$ with $d(t) := F(x(t), z(t)) - F_{\mathrm{red}}(x(t))$;
    then $\|d(t)\| \le \ell_{F,z} \|z(t) - z^\star(x(t))\|$.

    Fix $t \in [0, t_1)$.  The field $F_{\mathrm{red}}$ is Lipschitz and $X$ is complete, so the
    flow $\phi_h(x(t))$ of $\dot y = F_{\mathrm{red}}(y)$ from $x(t)$ exists for all $h \ge 0$
    (\cref{thm:exists-isIntegralCurveOn-Ici}).  The two curves $h \mapsto x(t + h)$ and
    $h \mapsto \phi_h(x(t))$ start at $x(t)$ with right derivatives $F(x(t), z(t))$ and
    $F_{\mathrm{red}}(x(t))$, so $x(t + h) - \phi_h(x(t)) = h\, d(t) + o(h)$ as $h \to 0^{+}$.
    The speed of the flow decays,
    $\|F_{\mathrm{red}}(\phi_h(x(t)))\| \le e^{-c_{F_{\mathrm{red}}} h} v_1(t)$
    (\cref{ctds:thm:main-contractivity-result:ii:speed-decay}), and $F_{\mathrm{red}}$ is
    $\ell_{F_{\mathrm{red}}}$-Lipschitz, so
    \[ v_1(t + h) \le \|F_{\mathrm{red}}(\phi_h(x(t)))\|
      + \ell_{F_{\mathrm{red}}} \|x(t + h) - \phi_h(x(t))\|
      \le e^{-c_{F_{\mathrm{red}}} h} v_1(t) + h\, \ell_{F_{\mathrm{red}}} \|d(t)\| + o(h). \]
    Subtract $v_1(t)$, divide by $h$ and take the $\limsup$ as $h \to 0^{+}$:
    $D^{+} v_1(t) \le -c_{F_{\mathrm{red}}} v_1(t) + \ell_{F_{\mathrm{red}}} \|d(t)\|$. -/)]
theorem IsTrajectoryOn.diniDerivRight_norm_reducedField_le_of_sensitivityConditioning
    [CompleteSpace X] [CompleteSpace Z]
    (hs : ∀ t p, s.F t p () = sensitivityConditionedField F G p)
    (hF : Continuous (Function.uncurry F))
    (hf_r : osL (fun x => F x (zstar x)) ≤ ((-c_fred : ℝ) : EReal))
    (hℓ_fz : ∀ x, LipschitzWith ℓ_fz (F x))
    (hℓ_fred : LipschitzWith ℓ_fred (fun x => F x (zstar x)))
    (hxz : s.IsTrajectoryOn (fun _ => ()) (fun t => (x t, z t)) (Icc 0 t₁)) :
    ∀ t ∈ Ico 0 t₁, D⁺ (fun τ => ‖F (x τ) (zstar (x τ))‖) t ≤
      ((-c_fred * ‖F (x t) (zstar (x t))‖ + ℓ_fred * ℓ_fz * ‖z t - zstar (x t)‖ : ℝ) : EReal) := by
  intro t ht
  set f_r : X → X := fun y => F y (zstar y)
  set d := F (x t) (z t) - f_r (x t)
  -- `x` has right derivative `F(x(t), z(t)) = f_r(x(t)) + d` at `t`
  have hxd : HasDerivWithinAt x (F (x t) (z t)) (Ici t) t :=
    (hxz.hasDerivWithinAt_slow_of_sensitivityConditioning hs hF t (Ico_subset_Icc_self ht))
      |>.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  -- the flow `φ` of `ẏ = f_r(y)` from `x(t)` at time `t`
  obtain ⟨φ, hφ₀, hφ, -⟩ := exists_isIntegralCurveOn_Ici (f := fun _ => f_r)
    (hℓ_fred.continuous.comp continuous_snd) (fun _ => hℓ_fred) t (x t)
  -- its speed decays: `‖f_r(φ(t + h))‖ ≤ e^{-c_fred h} ‖f_r(x(t))‖` for `h ≥ 0`
  have hdecay : ∀ h, 0 ≤ h → ‖f_r (φ (t + h))‖ ≤ Real.exp (-c_fred * h) * ‖f_r (x t)‖ := by
    intro h hh
    have hφtraj : (ContinuousSystem.timeInvariant (fun y (_ : Unit) => f_r y)
        (fun y _ => y)).IsTrajectoryOn (fun _ => ()) φ (Icc t (t + h)) :=
      (isTrajectoryOn_iff_isIntegralCurveOn_of_continuous
        (s := ContinuousSystem.timeInvariant (fun y (_ : Unit) => f_r y) (fun y _ => y))
        (hℓ_fred.continuous.comp continuous_snd) ordConnected_Icc).2
        (hφ.mono Icc_subset_Ici_self)
    simpa [hφ₀] using hφtraj.norm_apply_le_of_oneSidedLipschitz_le (C := univ) (fun _ _ => rfl)
      hℓ_fred.continuous.continuousOn hf_r (mapsTo_univ _ _) (t + h)
      ⟨by linarith, le_rfl⟩ t ⟨le_rfl, by linarith⟩
  -- `D⁺‖f_r(x)‖(t) ≤ -c_fred ‖f_r(x(t))‖ + ℓ_fred ‖d‖`
  have hD : D⁺ (fun τ => ‖f_r (x τ)‖) t ≤
      ((-c_fred * ‖f_r (x t)‖ + ℓ_fred * ‖d‖ : ℝ) : EReal) := by
    -- `(e^{-c_fred h} - 1) / h → -c_fred` and `(x - φ)(t + h) / h → d` as `h → 0⁺`
    have hexp : Filter.Tendsto (fun h : ℝ => h⁻¹ • (Real.exp (-c_fred * (0 + h)) -
        Real.exp (-c_fred * 0))) (nhdsWithin 0 (Ioi 0)) (nhds (-c_fred)) := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).const_mul (-(c_fred : ℝ))).exp).hasDerivWithinAt
        (s := Ici 0)).tendsto_slope_zero_right
    have hdiff := (hxd.sub (hφ t le_rfl)).tendsto_slope_zero_right
    rw [hφ₀] at hdiff
    have hlim := (hexp.mul_const ‖f_r (x t)‖).add (hdiff.norm.const_mul (ℓ_fred : ℝ))
    rw [diniDerivRight_le_iff]
    intro ε hε
    filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)),
      self_mem_nhdsWithin] with h hh (hpos : 0 < h)
    simp only [zero_add, mul_zero, Real.exp_zero, smul_eq_mul, norm_smul, norm_inv,
      Real.norm_of_nonneg hpos.le] at hh
    rw [Pi.sub_apply, Pi.sub_apply, hφ₀, sub_self, sub_zero] at hh
    -- `‖f_r(x(t + h))‖ ≤ ‖f_r(φ(t + h))‖ + ℓ_fred ‖x(t + h) - φ(t + h)‖`
    have hstep : ‖f_r (x (t + h))‖ ≤
        Real.exp (-c_fred * h) * ‖f_r (x t)‖ + ℓ_fred * ‖x (t + h) - φ (t + h)‖ :=
      (norm_le_norm_add_norm_sub' _ (f_r (φ (t + h)))).trans
        (add_le_add (hdecay h hpos.le) (hℓ_fred.norm_sub_le _ _))
    rw [div_le_iff₀ hpos]
    calc ‖f_r (x (t + h))‖ - ‖f_r (x t)‖
        ≤ (Real.exp (-c_fred * h) - 1) * ‖f_r (x t)‖ + ℓ_fred * ‖x (t + h) - φ (t + h)‖ := by
          linarith
      _ = (h⁻¹ * (Real.exp (-c_fred * h) - 1) * ‖f_r (x t)‖ +
            ℓ_fred * (h⁻¹ * ‖x (t + h) - φ (t + h)‖)) * h := by
          field_simp
      _ ≤ (-c_fred * ‖f_r (x t)‖ + ℓ_fred * ‖d‖ + ε) * h := by gcongr
  refine hD.trans (EReal.coe_le_coe_iff.2 ?_)
  rw [mul_assoc (ℓ_fred : ℝ)]
  gcongr
  simpa [d, f_r] using (hℓ_fz (x t)).norm_sub_le (z t) (zstar (x t))

/-- **Sensitivity-conditioned stability of the reduced state**: along every trajectory `(x, z)`
of the sensitivity-conditioned interconnection on a segment `[0, t₁]`, under the hypotheses of
`IsTrajectoryOn.norm_sub_zstar_le_of_sensitivityConditioning`, if moreover every `F(x, ·)` is
`ℓ_fz`-Lipschitz and the reduced vector field `f_r = fun x => F x (zstar x)` is one-sided
Lipschitz with `-c_fred`, `c_fred > 0`, and `ℓ_fred`-Lipschitz, with zero `x⋆`, then for
`t ∈ [0, t₁]`
`‖x(t) - x⋆‖ ≤ ℓ_fred / c_fred ‖x(0) - x⋆‖ e^{-c_fred t}
  + ℓ_fred ℓ_fz ℓ_gz / (c_fred c_g) ‖z(0) - z⋆(x(0))‖ Φ(c_fred, c_g, t)`,
with the kernel `Φ = Real.expConvolutionKernel`.  A trajectory on `[0, ∞)` is covered by
restriction to `[0, t]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 7.15 (ii). -/
@[blueprint "ctds:thm:sensitivity-conditioning:ii"
  (title := "Sensitivity-conditioned tracking and stability: reduced-state bound")
  (statement := /-- Under the assumptions of \cref{ctds:thm:sensitivity-conditioning:i}, let
    $c_{F_{\mathrm{red}}} > 0$ and $\ell_{F,z}, \ell_{F_{\mathrm{red}}} \ge 0$, and assume
    \begin{enumerate}
    \item[(C2)] the reduced vector field $F_{\mathrm{red}}(x) := F(x, z^\star(x))$ satisfies
      $\operatorname{osL}(F_{\mathrm{red}}) \le -c_{F_{\mathrm{red}}}$
      (\cref{def:oneSidedLipschitz}), and $F_{\mathrm{red}}(x^\star) = 0$;
    \item[(C3)] $\|F(x, z) - F(x, z')\| \le \ell_{F,z} \|z - z'\|$ for all $x \in X$ and
      $z, z' \in Z$, and $F_{\mathrm{red}}$ is $\ell_{F_{\mathrm{red}}}$-Lipschitz.
    \end{enumerate}
    Then every trajectory $(x, z)$ of the sensitivity-conditioned interconnection
    (\cref{ctds:eq:sc-system}) on a segment $[0, t_1]$
    (\cref{def:continuousSystem-isTrajectoryOn}) satisfies, for $t \in [0, t_1]$,
    \[ \|x(t) - x^\star\| \le \frac{\ell_{F_{\mathrm{red}}}}{c_{F_{\mathrm{red}}}}
      \|x(0) - x^\star\|\, e^{-c_{F_{\mathrm{red}}} t}
      + \frac{\ell_{F_{\mathrm{red}}}\, \ell_{F,z}\, \ell_{G,z}}{c_{F_{\mathrm{red}}}\, c_g}
      \|z(0) - z^\star(x(0))\|\, \Phi(c_{F_{\mathrm{red}}}, c_g, t), \]
    with the exponential convolution kernel $\Phi$ (\cref{def:real-expConvolutionKernel}).  A
    trajectory on $[0, \infty)$ is covered by restriction to $[0, t]$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~7.15~(ii). -/)
  (proof := /-- Let $v_1(t) = \|F_{\mathrm{red}}(x(t))\|$, continuous on $[0, t_1]$.  By
    \cref{ctds:thm:sensitivity-conditioning:ii:dini} and the tracking bound
    (\cref{ctds:thm:sensitivity-conditioning:i}), for $t \in [0, t_1)$,
    \[ D^{+} v_1(t) \le -c_{F_{\mathrm{red}}} v_1(t) + \beta\, e^{-c_g t}, \qquad
      \beta := \frac{\ell_{F_{\mathrm{red}}}\, \ell_{F,z}\, \ell_{G,z}}{c_g}
        \|z(0) - z^\star(x(0))\| . \]
    The Gr\"onwall--Bellman Comparison Lemma (\cref{ctds:ex:comparison-lemma:i}) with
    $a = -c_{F_{\mathrm{red}}}$ and $b(\tau) = \beta e^{-c_g \tau}$, and the convolution formula
    (\cref{lem:real-integral-exp-mul-exp-eq-expConvolutionKernel}), give
    \[ v_1(t) \le e^{-c_{F_{\mathrm{red}}} t} v_1(0)
      + \beta \int_0^t e^{-c_{F_{\mathrm{red}}} (t - \tau)} e^{-c_g \tau}\,\mathrm{d}\tau
      = e^{-c_{F_{\mathrm{red}}} t} v_1(0) + \beta\, \Phi(c_{F_{\mathrm{red}}}, c_g, t) \]
    for $t \in [0, t_1)$, and at $t_1$ by continuity.  Since $F_{\mathrm{red}}(x^\star) = 0$,
    the lower bound (\cref{ctds:thm:main-contractivity-result:iii:lower}) gives
    $c_{F_{\mathrm{red}}} \|x(t) - x^\star\| \le v_1(t)$, and the Lipschitz bound gives
    $v_1(0) \le \ell_{F_{\mathrm{red}}} \|x(0) - x^\star\|$.  Substitute and divide by
    $c_{F_{\mathrm{red}}} > 0$. -/)]
theorem IsTrajectoryOn.norm_sub_xstar_le_of_sensitivityConditioning [CompleteSpace X]
    [FiniteDimensional ℝ Z]
    (hs : ∀ t p, s.F t p () = sensitivityConditionedField F G p)
    (hF : Continuous (Function.uncurry F))
    (hG : ContDiff ℝ 1 (Function.uncurry G))
    (hosL : ∀ x, osL (G x) ≤ ((-c_g : ℝ) : EReal))
    (hc_g : 0 < c_g)
    (hzstar : ∀ x, G x (zstar x) = 0)
    (hf_r : osL (fun x => F x (zstar x)) ≤ ((-c_fred : ℝ) : EReal))
    (hc_fred : 0 < c_fred)
    (hxstar : F xstar (zstar xstar) = 0)
    (hℓ_fz : ∀ x, LipschitzWith ℓ_fz (F x))
    (hℓ_fred : LipschitzWith ℓ_fred (fun x => F x (zstar x)))
    (hℓ_gz : ∀ x, LipschitzWith ℓ_gz (G x))
    (hxz : s.IsTrajectoryOn (fun _ => ()) (fun t => (x t, z t)) (Icc 0 t₁)) :
    ∀ t ∈ Icc 0 t₁, ‖x t - xstar‖ ≤
      ℓ_fred / c_fred * ‖x 0 - xstar‖ * Real.exp (-c_fred * t) +
        ℓ_fred * ℓ_fz * ℓ_gz / (c_fred * c_g) * ‖z 0 - zstar (x 0)‖ *
          Real.expConvolutionKernel c_fred c_g t := by
  set f_r : X → X := fun y => F y (zstar y)
  set β : ℝ := ℓ_fred * ℓ_fz * ℓ_gz / c_g * ‖z 0 - zstar (x 0)‖
  have hv₁ : ContinuousOn (fun τ => ‖f_r (x τ)‖) (Icc 0 t₁) :=
    (hℓ_fred.continuous.comp_continuousOn (hxz.continuousOn ordConnected_Icc).fst).norm
  -- the comparison lemma on `[0, t₁)`, with `a = -c_fred` and `b(τ) = β e^{-c_g τ}`
  have hcomp : ∀ τ ∈ Ico 0 t₁, ‖f_r (x τ)‖ ≤
      Real.exp (-c_fred * τ) * ‖f_r (x 0)‖ + β * Real.expConvolutionKernel c_fred c_g τ := by
    intro τ hτ
    have h := gronwall_bellman_comparison (a := fun _ => -(c_fred : ℝ))
      (b := fun r => β * Real.exp (-c_g * r)) continuousOn_const (by fun_prop)
      (hv₁.mono Ico_subset_Icc_self) (fun r hr => ?_) τ hτ
    · -- the convolution formula
      have hint : ∫ r in 0..τ, Real.exp ((τ - r) * -c_fred) * (β * Real.exp (-c_g * r)) =
          β * Real.expConvolutionKernel c_fred c_g τ :=
        calc _ = ∫ r in 0..τ, β * (Real.exp (-c_fred * (τ - r)) * Real.exp (-c_g * (r - 0))) :=
              intervalIntegral.integral_congr fun r _ => by
                simp only [sub_zero]
                rw [mul_comm (τ - r)]
                ring
          _ = _ := by
              rw [intervalIntegral.integral_const_mul,
                Real.integral_exp_mul_exp_eq_expConvolutionKernel, sub_zero]
      simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm τ, hint] using h
    -- the Dini bound, with the tracking bound (i) on `‖z - z⋆(x)‖`
    refine (hxz.diniDerivRight_norm_reducedField_le_of_sensitivityConditioning hs hF hf_r hℓ_fz
      hℓ_fred r hr).trans (EReal.coe_le_coe_iff.2 (add_le_add le_rfl ?_))
    calc (ℓ_fred : ℝ) * ℓ_fz * ‖z r - zstar (x r)‖
        ≤ ℓ_fred * ℓ_fz * (ℓ_gz / c_g * ‖z 0 - zstar (x 0)‖ * Real.exp (-c_g * r)) := by
          gcongr
          exact hxz.norm_sub_zstar_le_of_sensitivityConditioning hs hF hG hosL hc_g hzstar hℓ_gz r
            (Ico_subset_Icc_self hr)
      _ = β * Real.exp (-c_g * r) := by ring
  -- at `t₁` by continuity
  have hall : ∀ τ ∈ Icc 0 t₁, ‖f_r (x τ)‖ ≤
      Real.exp (-c_fred * τ) * ‖f_r (x 0)‖ + β * Real.expConvolutionKernel c_fred c_g τ := by
    intro τ hτ
    rcases hτ.2.lt_or_eq with hτ₁ | rfl
    · exact hcomp τ ⟨hτ.1, hτ₁⟩
    rcases hτ.1.eq_or_lt with rfl | hτ₀
    · simp [Real.expConvolutionKernel]
    have hΦ : Continuous (Real.expConvolutionKernel c_fred c_g) := by
      unfold Real.expConvolutionKernel
      split_ifs <;> fun_prop
    rw [← closure_Ico hτ₀.ne] at hτ
    refine le_on_closure hcomp ?_ (by fun_prop) hτ
    rw [closure_Ico hτ₀.ne]
    exact hv₁
  -- the lower bound `c_fred ‖x - x⋆‖ ≤ ‖f_r(x)‖` and the Lipschitz bound at `t = 0`
  intro t ht
  have hc : (0 : ℝ) < c_fred := hc_fred
  calc ‖x t - xstar‖ = (c_fred : ℝ)⁻¹ * (c_fred * ‖x t - xstar‖) := by field_simp
    _ ≤ (c_fred : ℝ)⁻¹ * ‖f_r (x t)‖ := by
        gcongr
        exact mul_norm_sub_le_norm_apply_of_oneSidedLipschitz_le hf_r (mem_univ _) hxstar
          (mem_univ _)
    _ ≤ (c_fred : ℝ)⁻¹ * (Real.exp (-c_fred * t) * ‖f_r (x 0)‖ +
          β * Real.expConvolutionKernel c_fred c_g t) := by
        gcongr
        exact hall t ht
    _ ≤ (c_fred : ℝ)⁻¹ * (Real.exp (-c_fred * t) * (ℓ_fred * ‖x 0 - xstar‖) +
          β * Real.expConvolutionKernel c_fred c_g t) := by
        gcongr
        simpa [f_r, hxstar] using hℓ_fred.norm_sub_le (x 0) xstar
    _ = _ := by
        simp only [β]
        field_simp

/-- **The sensitivity-conditioned interconnection is forward complete**: on finite-dimensional
`X` and `Z`, with `F` continuous, `G` continuously differentiable, (C1) `osL(G(x, ·)) ≤ -c_g`
for every `x`, `c_g > 0`, `z⋆` the equilibrium map, every `F(x, ·)` `ℓ_fz`-Lipschitz and the
reduced vector field `f_r = fun x => F x (zstar x)` `ℓ_fred`-Lipschitz, every solution exists for
all forward time.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 7.15. -/
@[blueprint "ctds:thm:sensitivity-conditioning:forward-complete"
  (title := "Sensitivity conditioning: solutions exist for all time")
  (statement := /-- Let $X$ and $Z$ be finite-dimensional, $F : X \times Z \to X$ continuous
    and $G : X \times Z \to Z$ continuously differentiable, $c_g > 0$ and
    $\ell_{F,z}, \ell_{F_{\mathrm{red}}} \ge 0$, with
    \begin{enumerate}
    \item[(C1)] $\operatorname{osL}\bigl(G(x, \cdot)\bigr) \le -c_g$
      (\cref{def:oneSidedLipschitz}) for every $x \in X$;
    \item[(C3)] $\|F(x, z) - F(x, z')\| \le \ell_{F,z} \|z - z'\|$ for all $x \in X$ and
      $z, z' \in Z$,
    \end{enumerate}
    let $z^\star : X \to Z$ satisfy $G(x, z^\star(x)) = 0$ for every $x$, and let the reduced
    vector field $F_{\mathrm{red}}(x) := F(x, z^\star(x))$ be
    $\ell_{F_{\mathrm{red}}}$-Lipschitz.  Then the sensitivity-conditioned interconnection
    (\cref{ctds:eq:sc-system}) is forward complete
    (\cref{def:continuousSystem-isForwardComplete}): every trajectory on a segment
    $[t_0, t_1]$ extends to a trajectory on $[t_0, \infty)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~7.15. -/)
  (proof := /-- The vector field is continuous (\cref{ctds:eq:sc-system:continuous}) and
    $X \times Z$ is finite-dimensional, so by
    \cref{thm:continuousSystem-isForwardCompleteOn-of-forall-mapsTo-isCompact} it suffices that,
    for every initial time $t_0$, initial state $p_0 = (x_0, z_0)$ and horizon $T$, all
    trajectory segments from $p_0$ at $t_0$ ending before $T$ lie in one compact set.  Let
    $(x, z)$ be such a segment on $[t_0, t_1]$.  The field does not depend on time, so
    $\tau \mapsto (x, z)(\tau + t_0)$ is a trajectory on $[0, t_1 - t_0]$
    (\cref{lem:continuousSystem-isTrajectoryOn-comp-add-of-mapsTo}).

    \emph{Fast state.}  The residual does not grow
    (\cref{ctds:thm:sensitivity-conditioning:i:residual}):
    $\|G(x(t), z(t))\| \le g_0 := \|G(x_0, z_0)\|$.  By the lower bound property of
    $G(x(t), \cdot)$ (\cref{lem:mul-norm-sub-le-norm-sub-of-oneSidedLipschitz-le}) and
    $G(x, z^\star(x)) = 0$, $\|z(t) - z^\star(x(t))\| \le g_0 / c_g$.

    \emph{Slow state.}  As in the proof of \cref{ctds:thm:sensitivity-conditioning:ii:dini},
    $x$ is differentiable with $\dot x = F(x, z)$, so
    \[ \|\dot x\| \le \|F_{\mathrm{red}}(x)\| + \ell_{F,z} \|z - z^\star(x)\|
      \le \|F_{\mathrm{red}}(x_0)\| + \ell_{F_{\mathrm{red}}} \|x - x_0\|
        + \ell_{F,z}\, g_0 / c_g , \]
    and Gr\"onwall's inequality bounds $\|x(t) - x_0\|$ on $[t_0, t_1]$ by a constant $R$ that
    depends only on $p_0$ and $T - t_0$.

    The map $z^\star$ is continuous (\cref{ctds:eq:sc-system:zstar-contDiff}), so it is bounded
    on the compact ball $\bar B(x_0, R)$, say by $M$; then
    $\|z(t)\| \le M + g_0 / c_g$.  The segment lies in the compact set
    $\bar B(x_0, R) \times \bar B(0, M + g_0 / c_g)$. -/)]
theorem isForwardComplete_of_sensitivityConditioning [FiniteDimensional ℝ X]
    [FiniteDimensional ℝ Z]
    (hs : ∀ t p, s.F t p () = sensitivityConditionedField F G p)
    (hF : Continuous (Function.uncurry F))
    (hG : ContDiff ℝ 1 (Function.uncurry G))
    (hosL : ∀ x, osL (G x) ≤ ((-c_g : ℝ) : EReal))
    (hc_g : 0 < c_g)
    (hzstar : ∀ x, G x (zstar x) = 0)
    (hℓ_fz : ∀ x, LipschitzWith ℓ_fz (F x))
    (hℓ_fred : LipschitzWith ℓ_fred (fun x => F x (zstar x))) :
    s.IsForwardComplete (fun _ => ()) := by
  intro t₀
  refine isForwardCompleteOn_of_forall_mapsTo_isCompact
    (((continuous_sensitivityConditionedField hF hG hosL hc_g).comp continuous_snd).congr
      fun q => (hs q.1 q.2).symm).continuousOn fun p₀ _ T => ?_
  have hc : (0 : ℝ) < c_g := hc_g
  set f_r : X → X := fun y => F y (zstar y)
  -- the fast error stays below `ρ = ‖G(p₀)‖ / c_g`; the slow state stays within `R` of `x₀`
  set ρ : ℝ := ‖G p₀.1 p₀.2‖ / c_g
  set R : ℝ := gronwallBound 0 ℓ_fred (‖f_r p₀.1‖ + ℓ_fz * ρ) (T - t₀)
  -- `z⋆` is continuous, so it is bounded on the compact ball `B̄(x₀, R)`
  obtain ⟨M, hM⟩ := (isCompact_closedBall p₀.1 R).exists_bound_of_continuousOn
    (contDiff_equilibrium_of_oneSidedLipschitz_le hG hosL hc_g hzstar).continuous.continuousOn
  refine ⟨Metric.closedBall p₀.1 R ×ˢ Metric.closedBall 0 (M + ρ),
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _), fun t₁ ht₁ p hp hp₀ t ht => ?_⟩
  -- the fast error: the residual does not grow, after the shift `σ ↦ p(σ + t₀)`
  have hp' : s.IsTrajectoryOn (fun _ => ())
      (fun σ => ((p (σ + t₀)).1, (p (σ + t₀)).2)) (Icc 0 (t₁ - t₀)) :=
    hp.comp_add_of_mapsTo (fun τ τ' => funext fun q => funext fun ⟨⟩ =>
      (hs τ q).trans (hs τ' q).symm) t₀ fun σ hσ => ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hρ : ∀ τ ∈ Icc t₀ t₁, ‖(p τ).2 - zstar (p τ).1‖ ≤ ρ := by
    intro τ hτ
    have hres := hp'.norm_residual_le_exp_of_sensitivityConditioning hs hF hG hosL hc_g (τ - t₀)
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    simp only [sub_add_cancel, zero_add, hp₀] at hres
    rw [le_div_iff₀ hc, mul_comm]
    calc (c_g : ℝ) * ‖(p τ).2 - zstar (p τ).1‖
        ≤ ‖G (p τ).1 (p τ).2 - G (p τ).1 (zstar (p τ).1)‖ :=
          mul_norm_sub_le_norm_sub_of_oneSidedLipschitz_le (hosL _) (mem_univ _) (mem_univ _)
      _ = ‖G (p τ).1 (p τ).2‖ := by rw [hzstar, sub_zero]
      _ ≤ Real.exp (-c_g * (τ - t₀)) * ‖G p₀.1 p₀.2‖ := hres
      _ ≤ ‖G p₀.1 p₀.2‖ := mul_le_of_le_one_left (norm_nonneg _)
          (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by simp) (by linarith [hτ.1])))
  -- the slow state: `‖ẋ‖ ≤ ‖f_r(x₀)‖ + ℓ_fred ‖x - x₀‖ + ℓ_fz ρ`, and Grönwall's inequality
  have hR : ‖(p t).1 - p₀.1‖ ≤ R := by
    have hxd := hp.hasDerivWithinAt_slow_of_sensitivityConditioning (x := fun τ => (p τ).1)
      (z := fun τ => (p τ).2) hs hF
    refine (norm_le_gronwallBound_of_norm_deriv_right_le (f := fun τ => (p τ).1 - p₀.1)
      (f' := fun τ => F (p τ).1 (p τ).2)
      ((hp.continuousOn ordConnected_Icc).fst.sub continuousOn_const) (fun τ hτ => ?_)
      (by simp [hp₀])
      (fun τ hτ => ?_) t ht).trans (gronwallBound_mono le_rfl (by positivity) ℓ_fred.2
        (by linarith [ht.2]))
    · exact ((hxd τ (Ico_subset_Icc_self hτ)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hτ)).sub_const _
    · calc ‖F (p τ).1 (p τ).2‖
          ≤ ‖f_r p₀.1‖ + ‖f_r (p τ).1 - f_r p₀.1‖ + ‖F (p τ).1 (p τ).2 - f_r (p τ).1‖ := by
            have h₁ := norm_le_norm_add_norm_sub' (F (p τ).1 (p τ).2) (f_r (p τ).1)
            have h₂ := norm_le_norm_add_norm_sub' (f_r (p τ).1) (f_r p₀.1)
            linarith
        _ ≤ ‖f_r p₀.1‖ + ℓ_fred * ‖(p τ).1 - p₀.1‖ + ℓ_fz * ρ := by
            gcongr
            · exact hℓ_fred.norm_sub_le _ _
            · exact ((hℓ_fz _).norm_sub_le _ _).trans
                (by gcongr; exact hρ τ (Ico_subset_Icc_self hτ))
        _ = ℓ_fred * ‖(p τ).1 - p₀.1‖ + (‖f_r p₀.1‖ + ℓ_fz * ρ) := by ring
  -- `‖z‖ ≤ ‖z⋆(x)‖ + ‖z - z⋆(x)‖ ≤ M + ρ`
  refine ⟨mem_closedBall_iff_norm.2 hR, mem_closedBall_iff_norm.2 ?_⟩
  rw [sub_zero]
  calc ‖(p t).2‖ ≤ ‖zstar (p t).1‖ + ‖(p t).2 - zstar (p t).1‖ := norm_le_norm_add_norm_sub' _ _
    _ ≤ M + ρ := add_le_add (hM _ (mem_closedBall_iff_norm.2 hR)) (hρ t ht)

/-- The step shared by `globallyExponentiallyStableWithRate_of_sensitivityConditioning` and
`globallyExponentiallyStableWithRate_of_lt_min_of_sensitivityConditioning`: a bound
`Φ(c_fred, c_g, σ) ≤ K e^{-m σ}` on the kernel, for a rate `m ≤ min(c_fred, c_g)`, makes
`(x⋆, z⋆(x⋆))` globally exponentially stable with rate `m`. -/
private lemma globallyExponentiallyStableWithRate_of_expConvolutionKernel_le [CompleteSpace X]
    [FiniteDimensional ℝ Z] {m K : ℝ}
    (hs : ∀ t p, s.F t p () = sensitivityConditionedField F G p)
    (hF : Continuous (Function.uncurry F))
    (hG : ContDiff ℝ 1 (Function.uncurry G))
    (hosL : ∀ x, osL (G x) ≤ ((-c_g : ℝ) : EReal))
    (hc_g : 0 < c_g)
    (hzstar : ∀ x, G x (zstar x) = 0)
    (hf_r : osL (fun x => F x (zstar x)) ≤ ((-c_fred : ℝ) : EReal))
    (hc_fred : 0 < c_fred)
    (hxstar : F xstar (zstar xstar) = 0)
    (hℓ_fz : ∀ x, LipschitzWith ℓ_fz (F x))
    (hℓ_fred : LipschitzWith ℓ_fred (fun x => F x (zstar x)))
    (hℓ_gz : ∀ x, LipschitzWith ℓ_gz (G x))
    (hℓ_zstar : LipschitzWith ℓ_zstar zstar)
    (hm_fred : m ≤ c_fred)
    (hm_g : m ≤ c_g)
    (hK : 0 ≤ K)
    (hΦ : ∀ σ, 0 ≤ σ → Real.expConvolutionKernel c_fred c_g σ ≤ K * Real.exp (-m * σ)) :
    s.GloballyExponentiallyStableWithRate (xstar, zstar xstar) m := by
  set L : ℝ := (ℓ_zstar : ℝ)
  set A : ℝ := ℓ_fred / c_fred
  set B : ℝ := ℓ_fred * ℓ_fz * ℓ_gz / (c_fred * c_g)
  set C : ℝ := ℓ_gz / c_g
  refine ⟨(1 + L) * (A + B * (1 + L) * K) + C * (1 + L) + 1, by positivity,
    fun t₀ ht₀ t₁ p hp _ t ht => ?_⟩
  -- `σ ↦ p(σ + t₀)` is a trajectory on `[0, t₁ - t₀]`: the field does not depend on time
  have hp' : s.IsTrajectoryOn (fun _ => ())
      (fun σ => ((p (σ + t₀)).1, (p (σ + t₀)).2)) (Icc 0 (t₁ - t₀)) :=
    hp.comp_add_of_mapsTo (fun τ τ' => funext fun q => funext fun ⟨⟩ =>
      (hs τ q).trans (hs τ' q).symm) t₀ fun σ hσ => ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hσ : t - t₀ ∈ Icc 0 (t₁ - t₀) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- the tracking bound (i) and the reduced-state bound (ii), at `σ = t - t₀`
  have hi := hp'.norm_sub_zstar_le_of_sensitivityConditioning hs hF hG hosL hc_g hzstar hℓ_gz
    (t - t₀) hσ
  have hii := hp'.norm_sub_xstar_le_of_sensitivityConditioning hs hF hG hosL hc_g hzstar hf_r
    hc_fred hxstar hℓ_fz hℓ_fred hℓ_gz (t - t₀) hσ
  simp only [sub_add_cancel, zero_add] at hi hii
  -- every exponential is at most `e^{-m (t - t₀)}`
  have he_fred : Real.exp (-c_fred * (t - t₀)) ≤ Real.exp (-m * (t - t₀)) := by
    gcongr
    linarith [hσ.1]
  have he_g : Real.exp (-c_g * (t - t₀)) ≤ Real.exp (-m * (t - t₀)) := by
    gcongr
    linarith [hσ.1]
  -- the initial errors are at most `D₀ = ‖p(t₀) - (x⋆, z⋆(x⋆))‖`
  set D₀ := ‖p t₀ - (xstar, zstar xstar)‖
  have hX₀ : ‖(p t₀).1 - xstar‖ ≤ D₀ := norm_fst_le (p t₀ - (xstar, zstar xstar))
  have hE₀ : ‖(p t₀).2 - zstar (p t₀).1‖ ≤ (1 + L) * D₀ :=
    calc ‖(p t₀).2 - zstar (p t₀).1‖
        ≤ ‖(p t₀).2 - zstar xstar‖ + ‖zstar xstar - zstar (p t₀).1‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      -- `z⋆` is `ℓ_zstar`-Lipschitz
      _ ≤ D₀ + L * ‖xstar - (p t₀).1‖ :=
          add_le_add (norm_snd_le (p t₀ - (xstar, zstar xstar))) (hℓ_zstar.norm_sub_le _ _)
      _ ≤ D₀ + L * D₀ := by
          rw [norm_sub_rev]
          gcongr
      _ = (1 + L) * D₀ := by ring
  -- so each error at `t` is at most a constant times `D₀ e^{-m (t - t₀)}`
  have hXt : ‖(p t).1 - xstar‖ ≤ (A + B * (1 + L) * K) * D₀ * Real.exp (-m * (t - t₀)) :=
    calc ‖(p t).1 - xstar‖
        ≤ A * ‖(p t₀).1 - xstar‖ * Real.exp (-c_fred * (t - t₀)) +
            B * ‖(p t₀).2 - zstar (p t₀).1‖ * Real.expConvolutionKernel c_fred c_g (t - t₀) := hii
      _ ≤ A * D₀ * Real.exp (-m * (t - t₀)) +
            B * ‖(p t₀).2 - zstar (p t₀).1‖ * (K * Real.exp (-m * (t - t₀))) := by
          gcongr
          exact hΦ _ hσ.1
      _ ≤ A * D₀ * Real.exp (-m * (t - t₀)) +
            B * ((1 + L) * D₀) * (K * Real.exp (-m * (t - t₀))) := by gcongr
      _ = _ := by ring
  have hEt : ‖(p t).2 - zstar (p t).1‖ ≤ C * (1 + L) * D₀ * Real.exp (-m * (t - t₀)) :=
    calc ‖(p t).2 - zstar (p t).1‖
        ≤ C * ‖(p t₀).2 - zstar (p t₀).1‖ * Real.exp (-c_g * (t - t₀)) := hi
      _ ≤ C * ((1 + L) * D₀) * Real.exp (-m * (t - t₀)) := by gcongr
      _ = _ := by ring
  -- `‖p(t) - (x⋆, z⋆(x⋆))‖ ≤ ‖x - x⋆‖ + ‖z - z⋆(x)‖ + ℓ_zstar ‖x - x⋆‖`
  have hZt : ‖(p t).2 - zstar xstar‖ ≤ ‖(p t).2 - zstar (p t).1‖ + L * ‖(p t).1 - xstar‖ :=
    (norm_sub_le_norm_sub_add_norm_sub _ (zstar (p t).1) _).trans
      (add_le_add le_rfl (hℓ_zstar.norm_sub_le _ _))
  calc ‖p t - (xstar, zstar xstar)‖
      ≤ ‖(p t).1 - xstar‖ + ‖(p t).2 - zstar xstar‖ := by
        rw [Prod.norm_def]
        exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
    _ ≤ (1 + L) * ‖(p t).1 - xstar‖ + ‖(p t).2 - zstar (p t).1‖ := by linarith
    _ ≤ (1 + L) * ((A + B * (1 + L) * K) * D₀ * Real.exp (-m * (t - t₀))) +
          C * (1 + L) * D₀ * Real.exp (-m * (t - t₀)) := by gcongr
    -- the extra `D₀ e^{-m (t - t₀)}` keeps the constant positive
    _ ≤ (1 + L) * ((A + B * (1 + L) * K) * D₀ * Real.exp (-m * (t - t₀))) +
          C * (1 + L) * D₀ * Real.exp (-m * (t - t₀)) + D₀ * Real.exp (-m * (t - t₀)) :=
        le_add_of_nonneg_right (by positivity)
    _ = _ := by ring

/-- **Sensitivity-conditioned global exponential stability**: under the hypotheses of
`IsTrajectoryOn.norm_sub_xstar_le_of_sensitivityConditioning`, if moreover `z⋆` is
`ℓ_zstar`-Lipschitz and `c_fred ≠ c_g`, the equilibrium `(x⋆, z⋆(x⋆))` is globally exponentially
stable with rate `min(c_fred, c_g)`.  The Lipschitz hypothesis on `z⋆` holds with
`ℓ_zstar = ℓ_gx / c_g` if every `G(·, z)` is `ℓ_gx`-Lipschitz
(`parametrized_infinitesimal_contraction`).

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 7.15 (iii). -/
@[blueprint "ctds:thm:sensitivity-conditioning:iii"
  (title := "Sensitivity-conditioned tracking and stability: global exponential stability")
  (statement := /-- Under the assumptions of \cref{ctds:thm:sensitivity-conditioning:ii}, let
    $z^\star$ be $\ell_{z^\star}$-Lipschitz, $\ell_{z^\star} \ge 0$, and
    $c_{F_{\mathrm{red}}} \ne c_g$.  Then $(x^\star, z^\star(x^\star))$ is globally
    exponentially stable with rate $\min(c_{F_{\mathrm{red}}}, c_g)$
    (\cref{def:continuousSystem-globallyExponentiallyStableWithRate}).  The assumption on
    $z^\star$ holds with $\ell_{z^\star} = \ell_{G,x} / c_g$ if
    $\|G(x, z) - G(x', z)\| \le \ell_{G,x} \|x - x'\|$ for all $x, x' \in X$ and $z \in Z$
    (\cref{ctds:ex:parametrized-contractions-ct}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~7.15~(iii). -/)
  (proof := /-- Write $p^\star = (x^\star, z^\star(x^\star))$,
    $m = \min(c_{F_{\mathrm{red}}}, c_g)$, and let $(x, z)$ be a trajectory on a segment
    $[t_0, t_1]$, $t_0 \ge 0$.  The field does not depend on time, so
    $\tau \mapsto (x, z)(\tau + t_0)$ is a trajectory on $[0, t_1 - t_0]$
    (\cref{lem:continuousSystem-isTrajectoryOn-comp-add-of-mapsTo}), and the tracking bound
    (\cref{ctds:thm:sensitivity-conditioning:i}) and the reduced-state bound
    (\cref{ctds:thm:sensitivity-conditioning:ii}) hold for it.  With $s = t - t_0$,
    $e_x(t) = \|x(t) - x^\star\|$ and $e_z(t) = \|z(t) - z^\star(x(t))\|$ they read
    \[ e_z(t) \le \frac{\ell_{G,z}}{c_g} e_z(t_0)\, e^{-c_g s}, \qquad
      e_x(t) \le \frac{\ell_{F_{\mathrm{red}}}}{c_{F_{\mathrm{red}}}} e_x(t_0)\,
        e^{-c_{F_{\mathrm{red}}} s} + K e_z(t_0)\, \Phi(c_{F_{\mathrm{red}}}, c_g, s), \]
    with $K$ the constant of \cref{ctds:thm:sensitivity-conditioning:ii}.  Since
    $c_{F_{\mathrm{red}}} \ne c_g$,
    $\Phi(c_{F_{\mathrm{red}}}, c_g, s) \le e^{-m s} / |c_{F_{\mathrm{red}}} - c_g|$
    (\cref{lem:real-expConvolutionKernel-le-of-ne}), and
    $e^{-c_{F_{\mathrm{red}}} s}, e^{-c_g s} \le e^{-m s}$.  As $z^\star$ is
    $\ell_{z^\star}$-Lipschitz,
    \[ \|z(t) - z^\star(x^\star)\| \le e_z(t) + \ell_{z^\star} e_x(t), \qquad
      e_z(t_0) \le \|z(t_0) - z^\star(x^\star)\| + \ell_{z^\star} e_x(t_0) . \]
    With the max norm of $X \times Z$, $e_x(t_0)$ and $\|z(t_0) - z^\star(x^\star)\|$ are at
    most $\|(x(t_0), z(t_0)) - p^\star\|$, and combining gives
    $\|(x(t), z(t)) - p^\star\| \le k\, e^{-m s} \|(x(t_0), z(t_0)) - p^\star\|$ with a constant
    $k > 0$ built from the constants of the statement only, independent of $t_0$ and of the
    trajectory. -/)]
theorem globallyExponentiallyStableWithRate_of_sensitivityConditioning [CompleteSpace X]
    [FiniteDimensional ℝ Z]
    (hs : ∀ t p, s.F t p () = sensitivityConditionedField F G p)
    (hF : Continuous (Function.uncurry F))
    (hG : ContDiff ℝ 1 (Function.uncurry G))
    (hosL : ∀ x, osL (G x) ≤ ((-c_g : ℝ) : EReal))
    (hc_g : 0 < c_g)
    (hzstar : ∀ x, G x (zstar x) = 0)
    (hf_r : osL (fun x => F x (zstar x)) ≤ ((-c_fred : ℝ) : EReal))
    (hc_fred : 0 < c_fred)
    (hxstar : F xstar (zstar xstar) = 0)
    (hℓ_fz : ∀ x, LipschitzWith ℓ_fz (F x))
    (hℓ_fred : LipschitzWith ℓ_fred (fun x => F x (zstar x)))
    (hℓ_gz : ∀ x, LipschitzWith ℓ_gz (G x))
    (hℓ_zstar : LipschitzWith ℓ_zstar zstar)
    (hne : c_fred ≠ c_g) :
    s.GloballyExponentiallyStableWithRate (xstar, zstar xstar) (min c_fred c_g) := by
  -- the kernel bound `Φ(c_fred, c_g, σ) ≤ e^{-min(c_fred, c_g) σ} / |c_fred - c_g|`
  refine globallyExponentiallyStableWithRate_of_expConvolutionKernel_le hs hF hG hosL hc_g hzstar
    hf_r hc_fred hxstar hℓ_fz hℓ_fred hℓ_gz hℓ_zstar (by simp) (by simp) (K := |c_fred - c_g|⁻¹)
    (by positivity) fun σ hσ => ?_
  rw [← div_eq_inv_mul]
  exact Real.expConvolutionKernel_le_of_ne (by exact_mod_cast hne) hσ

/-- **Sensitivity-conditioned global exponential stability, every slower rate**: under the
hypotheses of `globallyExponentiallyStableWithRate_of_sensitivityConditioning` without
`c_fred ≠ c_g`, the equilibrium `(x⋆, z⋆(x⋆))` is globally exponentially stable with every rate
`c < min(c_fred, c_g)`.  For `c_fred = c_g` this is the best the bounds give: the kernel
`t e^{-c_fred t}` is not bounded by a multiple of `e^{-c_fred t}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 7.15 (iii). -/
@[blueprint "ctds:thm:sensitivity-conditioning:iii:resonant"
  (title := "Sensitivity-conditioned global exponential stability: every slower rate")
  (statement := /-- Under the assumptions of \cref{ctds:thm:sensitivity-conditioning:ii}, let
    $z^\star$ be $\ell_{z^\star}$-Lipschitz, $\ell_{z^\star} \ge 0$.  Then
    $(x^\star, z^\star(x^\star))$ is globally exponentially stable with rate $c$
    (\cref{def:continuousSystem-globallyExponentiallyStableWithRate}) for every
    $c < \min(c_{F_{\mathrm{red}}}, c_g)$; in particular, if $c_{F_{\mathrm{red}}} = c_g$,
    with every rate smaller than their common value.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~7.15~(iii). -/)
  (proof := /-- Argue as in the proof of \cref{ctds:thm:sensitivity-conditioning:iii}, with
    the rate $c$ in place of $\min(c_{F_{\mathrm{red}}}, c_g)$: since $c < c_{F_{\mathrm{red}}}$
    and $c < c_g$, $e^{-c_{F_{\mathrm{red}}} s}, e^{-c_g s} \le e^{-c s}$ for $s \ge 0$, and the
    kernel is at most a constant times $e^{-c s}$.  If $c_{F_{\mathrm{red}}} \ne c_g$,
    $\Phi(c_{F_{\mathrm{red}}}, c_g, s) \le e^{-\min(c_{F_{\mathrm{red}}}, c_g) s} /
    |c_{F_{\mathrm{red}}} - c_g| \le e^{-c s} / |c_{F_{\mathrm{red}}} - c_g|$
    (\cref{lem:real-expConvolutionKernel-le-of-ne}).  If $c_{F_{\mathrm{red}}} = c_g$,
    $\Phi(c_g, c_g, s) = s\, e^{-c_g s} \le (\delta e)^{-1} e^{-c s}$ for
    $\delta = c_g - c > 0$ (\cref{lem:real-expConvolutionKernel-self-le}). -/)]
theorem globallyExponentiallyStableWithRate_of_lt_min_of_sensitivityConditioning [CompleteSpace X]
    [FiniteDimensional ℝ Z] {c : ℝ}
    (hs : ∀ t p, s.F t p () = sensitivityConditionedField F G p)
    (hF : Continuous (Function.uncurry F))
    (hG : ContDiff ℝ 1 (Function.uncurry G))
    (hosL : ∀ x, osL (G x) ≤ ((-c_g : ℝ) : EReal))
    (hc_g : 0 < c_g)
    (hzstar : ∀ x, G x (zstar x) = 0)
    (hf_r : osL (fun x => F x (zstar x)) ≤ ((-c_fred : ℝ) : EReal))
    (hc_fred : 0 < c_fred)
    (hxstar : F xstar (zstar xstar) = 0)
    (hℓ_fz : ∀ x, LipschitzWith ℓ_fz (F x))
    (hℓ_fred : LipschitzWith ℓ_fred (fun x => F x (zstar x)))
    (hℓ_gz : ∀ x, LipschitzWith ℓ_gz (G x))
    (hℓ_zstar : LipschitzWith ℓ_zstar zstar)
    (hc : c < min c_fred c_g) :
    s.GloballyExponentiallyStableWithRate (xstar, zstar xstar) c := by
  rw [NNReal.coe_min, lt_min_iff] at hc
  by_cases hne : c_fred = c_g
  · -- `Φ(c_g, c_g, σ) = σ e^{-c_g σ} ≤ e^{-c σ} / ((c_g - c) e)`
    subst hne
    refine globallyExponentiallyStableWithRate_of_expConvolutionKernel_le hs hF hG hosL hc_g
      hzstar hf_r hc_fred hxstar hℓ_fz hℓ_fred hℓ_gz hℓ_zstar hc.1.le hc.2.le
      (K := ((c_fred - c) * Real.exp 1)⁻¹) (by have := sub_pos.2 hc.1; positivity)
      fun σ _ => ?_
    rw [← div_eq_inv_mul]
    simpa using Real.expConvolutionKernel_self_le (a := c_fred) (sub_pos.2 hc.1) σ
  -- `Φ(c_fred, c_g, σ) ≤ e^{-min(c_fred, c_g) σ} / |c_fred - c_g| ≤ e^{-c σ} / |c_fred - c_g|`
  refine globallyExponentiallyStableWithRate_of_expConvolutionKernel_le hs hF hG hosL hc_g hzstar
    hf_r hc_fred hxstar hℓ_fz hℓ_fred hℓ_gz hℓ_zstar hc.1.le hc.2.le (K := |c_fred - c_g|⁻¹)
    (by positivity) fun σ hσ => ?_
  rw [← div_eq_inv_mul]
  refine (Real.expConvolutionKernel_le_of_ne (by exact_mod_cast hne) hσ).trans ?_
  gcongr
  exact le_min hc.1.le hc.2.le

end ContinuousSystem
