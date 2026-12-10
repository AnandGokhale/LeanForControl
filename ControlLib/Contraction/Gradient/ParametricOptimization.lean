/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Contraction.Gradient.PrimalDual
public import ControlLib.Contraction.Gradient.ProximalAugmentedLagrangian
public import ControlLib.Contraction.Gradient.ProximalGradient
public import ControlLib.Contraction.Gradient.SaddleFlow
public import ControlLib.Contraction.Properties.Tracking
public import Architect
import ControlLib.Contraction.Properties.Equilibrium
import ControlLib.Contraction.Systems.ContractionBound

/-!
# Parametric optimization and equilibrium tracking

When the data of an optimization problem depend on a parameter `u ∈ 𝒰`, the equilibrium of the
dynamics that solve it, the optimizer together with its multipliers, depends on `u`.  Write
`F : Z → U → Z` for the vector field in the full state `z`.  If every `F(·, v)`, `v ∈ 𝒰`,
contracts with rate `c > 0` in a fixed norm `N` and `F` satisfies the uniform parameter
Lipschitz bound `N(F(z, v) - F(z, w)) ≤ ℓᵤ ‖v - w‖`, the equilibrium tracking theorem gives the
equilibrium sensitivity `ℓᵤ / c` and the asymptotic tracking coefficient `ℓᵤ / c²`.

The generic statement holds for any such family; one lemma per optimization problem supplies its
parameter Lipschitz bound in the norm in which its dynamics contract:

* unconstrained minimization `min E(x, u)`, gradient flow, Euclidean norm: `ℓᵤ = ℓ_{E,u}`;
* composite minimization `min E(x, u) + R_u(x)`, proximal gradient dynamics, Euclidean norm:
  `ℓᵤ = ℓ_prox + γ ℓ_{E,u}`;
* saddle problems `min_x max_y L(x, y, u)`, saddle-point dynamics, Euclidean norm on `X × Λ`:
  `ℓᵤ = ℓ_{L,u}`;
* equality constraints `A x = b(u)`, primal-dual dynamics, the weighted norm of the saddle weight:
  `ℓᵤ² = ℓ_{E,u}² + ℓ_b²/τ + 2ζ ‖A⁺‖ ℓ_{E,u} ℓ_b`;
* composite costs `min E(x, u) + R_u(A x)`, proximal augmented Lagrangian dynamics, the weighted
  norm of the common weight: `ℓᵤ² = 3/2 ((ℓ_{E,u} + ‖A‖ ℓ_prox / γ)² + ℓ_prox² / τ)`.

The contraction of each row is the contraction theorem of its dynamics.  For the Euclidean rows,
`N` is the norm of the space, `VectorNorm.induced (LinearEquiv.refl ℝ Z)`, in which the one-sided
Lipschitz constant is `osL` (`VectorNorm.oneSidedLipschitz_induced_refl`).  The assumptions on
the problem data are hypotheses of the lemmas that use them.

This file holds:

* `ParametricOptimization.continuousOn_uncurry`,
  `ParametricOptimization.exists_isTrajectoryOn`,
  `ParametricOptimization.vectorNorm_sub_equilibrium_le_exp_integral`,
  `ParametricOptimization.limsup_vectorNorm_sub_equilibrium_le` — equilibrium tracking for a
  uniformly contracting family (the unique equilibrium and its sensitivity `ℓᵤ / c` are
  `existsUnique_eq_zero_of_vectorNorm_oneSidedLipschitz_le` and
  `vectorNorm_equilibrium_sub_le_of_vectorNorm_oneSidedLipschitz_le`);
* `ParametricOptimization.norm_neg_gradient_sub_le`,
  `ParametricOptimization.norm_proximalGradientField_sub_le`,
  `ParametricOptimization.norm_saddleField_sub_le`,
  `ParametricOptimization.weightedInner_primalDualField_sub_le`,
  `ParametricOptimization.weightedInner_proximalAugmentedLagrangianField_sub_le` — the parameter
  Lipschitz bounds of the five problems;
* `ParametricOptimization.norm_fst_le_sqrt_two_mul_weightedInner` — in a weight above
  `½ diag(I, τI)`, the primal error is at most `√2` times the full-state error.
-/

@[expose] public section

open Set Filter Topology ContinuousLinearMap

open scoped NNReal RealInnerProductSpace Gradient

namespace ParametricOptimization

/-! ## Parameter sensitivity and equilibrium tracking -/

section Generic

variable {Z U : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup U] {N : VectorNorm ℝ Z} {F : Z → U → Z} {𝒰 : Set U} {c ℓ : ℝ≥0}

/-- **A uniformly parameter-Lipschitz field is jointly continuous**: if every `F(·, v)`,
`v ∈ 𝒰`, is continuous and `N(F(z, v) - F(z, w)) ≤ ℓ ‖v - w‖` for all `z` and `v, w ∈ 𝒰`, then
`F` is continuous on `Z × 𝒰`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.38 (i). -/
@[blueprint "ctds:cor:parametric-optimization:i:continuous"
  (title := "A uniformly parameter-Lipschitz field is jointly continuous")
  (latexEnv := "lemma")
  (statement := /-- Let $Z$ be a finite-dimensional real normed space with a norm $N$
    (\cref{def:vectorNorm}), $U$ a normed space, $\mathcal{U} \subseteq U$, and
    $\mathsf{F} : Z \times U \to Z$ such that $z \mapsto \mathsf{F}(z, v)$ is continuous for every
    $v \in \mathcal{U}$ and, for some $\ell_u \ge 0$,
    \[ N\bigl(\mathsf{F}(z, v) - \mathsf{F}(z, w)\bigr) \le \ell_u \|v - w\|
      \qquad \text{for all } z \text{ and } v, w \in \mathcal{U}. \]
    Then $\mathsf{F}$ is continuous on $Z \times \mathcal{U}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~8.38~(i). -/)
  (proof := /-- On the finite-dimensional space $Z$ the norm $N$ is bounded by a multiple of the
    norm of $Z$, so $v \mapsto \mathsf{F}(z, v)$ is Lipschitz on $\mathcal{U}$ in the norm of $Z$
    with a constant independent of $z$.  A map continuous in the first variable and Lipschitz in
    the second, uniformly in the first, is jointly continuous. -/)]
theorem continuousOn_uncurry
    (hFz : ∀ v ∈ 𝒰, Continuous fun z => F z v)
    (hℓ : ∀ z, ∀ v ∈ 𝒰, ∀ w ∈ 𝒰, N (F z v - F z w) ≤ ℓ * ‖v - w‖) :
    ContinuousOn (Function.uncurry F) (univ ×ˢ 𝒰) := by
  -- the norm of `Z` is at most `C N`, with `C` the norm of the identity from `Z` carrying `N`
  set C := ‖((WithVectorNorm.continuousLinearEquiv N).symm : WithVectorNorm N →L[ℝ] Z)‖₊
  have hN (y : Z) : ‖y‖ ≤ C * N y :=
    calc ‖y‖
        = ‖((WithVectorNorm.continuousLinearEquiv N).symm : WithVectorNorm N →L[ℝ] Z)
            (WithVectorNorm.continuousLinearEquiv N y)‖ := by
          rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
      _ ≤ C * N y := le_opNorm _ _
  -- so `v ↦ F(z, v)` is `C ℓ`-Lipschitz on `𝒰` in the norm of `Z`, uniformly in `z`
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith' (Function.uncurry F) (C * ℓ)
    (fun z _ => LipschitzOnWith.of_dist_le_mul fun v hv w hw => ?_)
    fun v hv => (hFz v hv).continuousOn
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mul, mul_assoc]
  exact (hN _).trans (mul_le_mul_of_nonneg_left (hℓ z v hv w hw) C.coe_nonneg)

variable [NormedSpace ℝ U] {Y : Type*} {s : ContinuousSystem Z U Y} {zstar : U → Z}
  {u u' : ℝ → U} {z : ℝ → Z}

omit [NormedSpace ℝ U] in
/-- **Solutions along a parameter curve are forward complete**: if every `F(·, v)`, `v ∈ 𝒰`, is
continuous with `osL ≤ -c` in `N` and `N(F(z, v) - F(z, w)) ≤ ℓ ‖v - w‖`, then for every
continuous parameter curve `u` in `𝒰`, the system `ż = F(z, u(t))` has a trajectory on `[0, ∞)`
from every initial state.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.38 (iii). -/
@[blueprint "ctds:cor:parametric-optimization:iii:complete"
  (title := "Solutions along a parameter curve are forward complete")
  (latexEnv := "lemma")
  (statement := /-- Let $Z$, $N$, $\mathcal{U}$, $\ell_u$ and $\mathsf{F}$ be as in
    \cref{ctds:cor:parametric-optimization:i:continuous}, with $U$ a real normed space, let
    $c \ge 0$ with $\operatorname{osL}_N\bigl(\mathsf{F}(\cdot, v)\bigr) \le -c$
    (\cref{def:vectorNorm-oneSidedLipschitz}) for every $v \in \mathcal{U}$, and let
    $u : [0, \infty) \to \mathcal{U}$ be continuous.  Then, from every initial state $z_0$, the
    system $\dot z = \mathsf{F}(z, u(t))$ (\cref{def:continuousSystem}) has a trajectory on
    $[0, \infty)$ (\cref{def:continuousSystem-isTrajectoryOn}) with $z(0) = z_0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~8.38~(iii). -/)
  (proof := /-- $\mathsf{F}$ is continuous on $Z \times \mathcal{U}$
    (\cref{ctds:cor:parametric-optimization:i:continuous}), so $(t, z) \mapsto
    \mathsf{F}(z, u(t))$ is continuous on $[0, \infty) \times Z$.  Read the system on $Z$ carrying
    $N$ (\cref{def:withVectorNorm-continuousLinearEquiv},
    \cref{lem:continuousSystem-isTrajectoryOn-semiconj}): there the one-sided Lipschitz constant
    of $z \mapsto \mathsf{F}(z, u(t))$ is at most $-c$ for every $t$, and
    \cref{ctds:thm:osL-well-posedness:iii:exists} gives a trajectory on $[0, \infty)$.  Map it
    back. -/)]
theorem exists_isTrajectoryOn
    (hF : ∀ t z v, s.F t z v = F z v)
    (hFz : ∀ v ∈ 𝒰, Continuous fun z => F z v)
    (hosL : ∀ v ∈ 𝒰, N.oneSidedLipschitz univ (fun z => F z v) ≤ ((-c : ℝ) : EReal))
    (hℓ : ∀ z, ∀ v ∈ 𝒰, ∀ w ∈ 𝒰, N (F z v - F z w) ≤ ℓ * ‖v - w‖)
    (hu : ContinuousOn u (Ici 0))
    (hu𝒰 : MapsTo u (Ici 0) 𝒰)
    (z₀ : Z) :
    ∃ z : ℝ → Z, s.IsTrajectoryOn u z (Ici 0) ∧ z 0 = z₀ := by
  let e := WithVectorNorm.continuousLinearEquiv N
  -- the system read on `Z` carrying `N`, with a field continuous on `[0, ∞) × Z`
  let S : ContinuousSystem (WithVectorNorm N) U Unit :=
    ContinuousSystem.timeInvariant (fun z v => WithVectorNorm.of N (F z.vec v)) fun _ _ => ()
  have hSc : ContinuousOn (Function.uncurry (S.vectorField u)) (Ici 0 ×ˢ univ) :=
    e.continuous.comp_continuousOn ((continuousOn_uncurry hFz hℓ).comp
      ((e.symm.continuous.comp continuous_snd).continuousOn.prodMk
        (hu.comp continuousOn_fst fun _ hp => (mem_prod.1 hp).1))
      fun _ hp => ⟨mem_univ _, hu𝒰 (mem_prod.1 hp).1⟩)
  -- there the one-sided Lipschitz constant is at most `-c` at every time
  obtain ⟨y, hy, hy₀⟩ := ContinuousSystem.exists_isTrajectoryOn_Ici_of_oneSidedLipschitz_le
    (s := S) (u := u) (b := fun _ => -c) hSc continuousOn_const
    (fun t ht => (N.oneSidedLipschitz_univ fun z => F z (u t)).symm.trans_le (hosL _ (hu𝒰 ht)))
    le_rfl (WithVectorNorm.of N z₀)
  -- map the trajectory back
  exact ⟨fun t => (y t).vec, (ContinuousSystem.isTrajectoryOn_withVectorNorm_iff
    fun t x v => (hF t x.vec v).symm).1 hy, by simp only [hy₀]⟩

/-- **The tracking error bound**: under the hypotheses of `exists_isTrajectoryOn`, with `c > 0`,
`U` finite-dimensional and `zstar` an equilibrium map, `F (zstar v) v = 0` on `𝒰`, along every
continuously differentiable parameter curve `u` in `𝒰`, every trajectory on `[0, ∞)` satisfies
`N(z(t) - zstar(u(t))) ≤ e^{-ct} N(z(0) - zstar(u(0))) + ℓ / c ∫_0^t e^{-c(t-τ)} ‖u'(τ)‖ dτ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.38 (iii). -/
@[blueprint "ctds:cor:parametric-optimization:iii"
  (title := "Parametric optimization: the tracking error bound")
  (statement := /-- Under the hypotheses of \cref{ctds:cor:parametric-optimization:iii:complete},
    with $c > 0$ and $U$ finite-dimensional, let $z^\star : \mathcal{U} \to Z$ satisfy
    $\mathsf{F}(z^\star(v), v) = 0$ for $v \in \mathcal{U}$, and let
    $u : [0, \infty) \to \mathcal{U}$ be continuously differentiable.  Every trajectory $z$ of
    $\dot z = \mathsf{F}(z, u(t))$ on $[0, \infty)$ (\cref{def:continuousSystem-isTrajectoryOn})
    satisfies, for $t \ge 0$,
    \[ N\bigl(z(t) - z^\star(u(t))\bigr) \le e^{-c t} N\bigl(z(0) - z^\star(u(0))\bigr)
      + \frac{\ell_u}{c} \int_0^t e^{-c (t - s)} \|\dot u(s)\|\,\mathrm{d}s. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~8.38~(iii). -/)
  (proof := /-- $\mathsf{F}$ is continuous on $Z \times \mathcal{U}$
    (\cref{ctds:cor:parametric-optimization:i:continuous}) and the equilibrium map is
    $(\ell_u / c)$-Lipschitz in $N$ (\cref{ctds:thm:equilibrium-tracking:i:vectorNorm}).
    \Cref{ctds:thm:equilibrium-tracking:ii:integral:vectorNorm} with $L^\star = \ell_u / c$ gives
    the bound. -/)]
theorem vectorNorm_sub_equilibrium_le_exp_integral [FiniteDimensional ℝ U]
    (hF : ∀ t z v, s.F t z v = F z v)
    (hFz : ∀ v ∈ 𝒰, Continuous fun z => F z v)
    (hosL : ∀ v ∈ 𝒰, N.oneSidedLipschitz univ (fun z => F z v) ≤ ((-c : ℝ) : EReal))
    (hc : 0 < c)
    (hℓ : ∀ z, ∀ v ∈ 𝒰, ∀ w ∈ 𝒰, N (F z v - F z w) ≤ ℓ * ‖v - w‖)
    (hzstar : ∀ v ∈ 𝒰, F (zstar v) v = 0)
    (hu : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (u' t) (Ici 0) t)
    (hu' : ContinuousOn u' (Ici 0))
    (hu𝒰 : MapsTo u (Ici 0) 𝒰)
    (hz : s.IsTrajectoryOn u z (Ici 0)) :
    ∀ t ∈ Ici (0 : ℝ), N (z t - zstar (u t)) ≤ Real.exp (-c * t) * N (z 0 - zstar (u 0)) +
      ℓ / c * ∫ τ in (0 : ℝ)..t, Real.exp (-c * (t - τ)) * ‖u' τ‖ := by
  -- the equilibrium map is `(ℓ / c)`-Lipschitz in `N`
  have h := hz.vectorNorm_sub_equilibrium_le_exp_integral (Lstar := ℓ / c) hF
    (continuousOn_uncurry hFz hℓ) hosL hzstar (fun v hv w hw => by
      rw [NNReal.coe_div]
      exact vectorNorm_equilibrium_sub_le_of_vectorNorm_oneSidedLipschitz_le hosL hc hℓ hzstar
        v hv w hw) hu hu' hu𝒰
  simpa only [NNReal.coe_div] using h

/-- **The asymptotic tracking error**: under the hypotheses of
`vectorNorm_sub_equilibrium_le_exp_integral`, with `‖u'‖` bounded above as `t → ∞`,
`limsup N(z(t) - zstar(u(t))) ≤ ℓ / c² limsup ‖u'(t)‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.38 (iii). -/
@[blueprint "ctds:cor:parametric-optimization:iii:limsup"
  (title := "Parametric optimization: the asymptotic tracking error")
  (statement := /-- Under the assumptions of \cref{ctds:cor:parametric-optimization:iii}, with
    $\|\dot u(t)\|$ bounded above as $t \to +\infty$, every trajectory $z$ on $[0, \infty)$
    satisfies
    \[ \limsup_{t \to +\infty} N\bigl(z(t) - z^\star(u(t))\bigr) \le \frac{\ell_u}{c^2}
      \limsup_{t \to +\infty} \|\dot u(t)\|. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~8.38~(iii). -/)
  (proof := /-- As in \cref{ctds:cor:parametric-optimization:iii}, $\mathsf{F}$ is continuous on
    $Z \times \mathcal{U}$ and the equilibrium map is $(\ell_u / c)$-Lipschitz in $N$.
    \Cref{ctds:thm:equilibrium-tracking:ii:limsup:vectorNorm} with $L^\star = \ell_u / c$ gives
    the coefficient $(\ell_u / c) / c = \ell_u / c^2$. -/)]
theorem limsup_vectorNorm_sub_equilibrium_le [FiniteDimensional ℝ U]
    (hF : ∀ t z v, s.F t z v = F z v)
    (hFz : ∀ v ∈ 𝒰, Continuous fun z => F z v)
    (hosL : ∀ v ∈ 𝒰, N.oneSidedLipschitz univ (fun z => F z v) ≤ ((-c : ℝ) : EReal))
    (hc : 0 < c)
    (hℓ : ∀ z, ∀ v ∈ 𝒰, ∀ w ∈ 𝒰, N (F z v - F z w) ≤ ℓ * ‖v - w‖)
    (hzstar : ∀ v ∈ 𝒰, F (zstar v) v = 0)
    (hu : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (u' t) (Ici 0) t)
    (hu' : ContinuousOn u' (Ici 0))
    (hu𝒰 : MapsTo u (Ici 0) 𝒰)
    (hu'_bdd : IsBoundedUnder (· ≤ ·) atTop (fun t => ‖u' t‖))
    (hz : s.IsTrajectoryOn u z (Ici 0)) :
    limsup (fun t => N (z t - zstar (u t))) atTop ≤
      ℓ / c ^ 2 * limsup (fun t => ‖u' t‖) atTop := by
  -- the equilibrium map is `(ℓ / c)`-Lipschitz in `N`, and `(ℓ / c) / c = ℓ / c²`
  have h := hz.limsup_vectorNorm_sub_equilibrium_le (Lstar := ℓ / c) hF
    (continuousOn_uncurry hFz hℓ) hosL hc hzstar (fun v hv w hw => by
      rw [NNReal.coe_div]
      exact vectorNorm_equilibrium_sub_le_of_vectorNorm_oneSidedLipschitz_le hosL hc hℓ hzstar
        v hv w hw) hu hu' hu𝒰 hu'_bdd
  rwa [NNReal.coe_div, div_div, ← sq] at h

end Generic

/-! ## Parameter Lipschitz bounds -/

section Rows

variable {X Λ U : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup U]
  {𝒰 : Set U} {E : X → U → ℝ} {ℓEu : ℝ≥0}

/-- **Unconstrained minimization: the parameter bound**: if `v ↦ ∇ₓE(x, v)` is `ℓ_{E,u}`-Lipschitz
on `𝒰` for every `x`, the gradient flow `ẋ = -∇ₓE(x, u)` satisfies the parameter Lipschitz bound
with `ℓᵤ = ℓ_{E,u}` in the Euclidean norm.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.38 (i). -/
@[blueprint "ctds:cor:parametric-optimization:i:unconstrained"
  (title := "Unconstrained minimization: the parameter bound")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space,
    $\mathcal{U} \subseteq U$, and $\mathcal{E} : X \times U \to \mathbb{R}$ with
    $\|\nabla_x \mathcal{E}(x, v) - \nabla_x \mathcal{E}(x, w)\| \le \ell_{\mathcal{E},u}
    \|v - w\|$ for all $x$ and $v, w \in \mathcal{U}$.  Then the gradient flow
    $\dot x = -\nabla_x \mathcal{E}(x, u)$ satisfies
    \[ \bigl\|-\nabla_x \mathcal{E}(x, v) - \bigl(-\nabla_x \mathcal{E}(x, w)\bigr)\bigr\| \le
      \ell_{\mathcal{E},u} \|v - w\| \qquad \text{for all } x \text{ and } v, w \in \mathcal{U}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~8.38~(i). -/)
  (proof := /-- The two negations cancel: the difference has the norm of
    $\nabla_x \mathcal{E}(x, v) - \nabla_x \mathcal{E}(x, w)$.  With $N$ the norm of $X$
    (\cref{def:vectorNorm-induced}), this is the parameter bound of
    \cref{ctds:cor:parametric-optimization:i:continuous}, and the one-sided Lipschitz constant in
    $N$ is $\operatorname{osL}$ (\cref{lem:vectorNorm-oneSidedLipschitz-induced-refl}), so the
    contraction of the gradient flow is the contraction in $N$. -/)]
theorem norm_neg_gradient_sub_le
    (hEu : ∀ x, LipschitzOnWith ℓEu (fun v => ∇ (fun y => E y v) x) 𝒰) :
    ∀ x, ∀ v ∈ 𝒰, ∀ w ∈ 𝒰,
      ‖-∇ (fun y => E y v) x - -∇ (fun y => E y w) x‖ ≤ ℓEu * ‖v - w‖ := by
  intro x v hv w hw
  rw [neg_sub_neg, norm_sub_rev, ← dist_eq_norm, ← dist_eq_norm]
  exact (hEu x).dist_le_mul v hv w hw

/-- **Composite minimization: the parameter bound**: for closed convex proper regularizers
`R v`, `γ > 0`, `v ↦ ∇ₓE(x, v)` `ℓ_{E,u}`-Lipschitz on `𝒰` and `v ↦ prox_{γR_v}(w)`
`ℓ_prox`-Lipschitz on `𝒰`, the proximal gradient dynamics satisfy the parameter Lipschitz bound
with `ℓᵤ = ℓ_prox + γ ℓ_{E,u}` in the Euclidean norm.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.38 (i). -/
@[blueprint "ctds:cor:parametric-optimization:i:composite"
  (title := "Composite minimization: the parameter bound")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space,
    $\mathcal{U} \subseteq U$, $\gamma > 0$, $\mathcal{E} : X \times U \to \mathbb{R}$, and for each
    $v \in \mathcal{U}$ let $R_v : X \to \mathbb{R} \cup \{+\infty\}$ be proper, lower
    semicontinuous and convex.  Assume that, for all $x$, $w$ and $v, v' \in \mathcal{U}$,
    \[ \|\nabla_x \mathcal{E}(x, v) - \nabla_x \mathcal{E}(x, v')\| \le \ell_{\mathcal{E},u}
      \|v - v'\|, \qquad
      \|\operatorname{prox}_{\gamma R_v}(w) - \operatorname{prox}_{\gamma R_{v'}}(w)\| \le
      \ell_{\mathrm{prox}} \|v - v'\|. \]
    Then the proximal gradient fields $F_v(x) = -x + \operatorname{prox}_{\gamma R_v}(x - \gamma
    \nabla_x \mathcal{E}(x, v))$ (\cref{ctds:eq:proximal-gradient-dynamics}) satisfy
    \[ \|F_v(x) - F_{v'}(x)\| \le (\ell_{\mathrm{prox}} + \gamma \ell_{\mathcal{E},u}) \|v - v'\|
      \qquad \text{for all } x \text{ and } v, v' \in \mathcal{U}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~8.38~(i). -/)
  (proof := /-- Fix $x$, $v, v' \in \mathcal{U}$, and let
    $w_v = x - \gamma \nabla_x \mathcal{E}(x, v)$, $w_{v'} = x - \gamma \nabla_x
    \mathcal{E}(x, v')$.  The terms $-x$ cancel; adding and subtracting
    $\operatorname{prox}_{\gamma R_v}(w_{v'})$, nonexpansiveness of the proximal operator
    (\cref{ctds:lemma:prox:iii:lipschitz}) and the proximal sensitivity bound give
    \[ \|F_v(x) - F_{v'}(x)\| \le \|w_v - w_{v'}\| + \ell_{\mathrm{prox}} \|v - v'\| \le
      (\gamma \ell_{\mathcal{E},u} + \ell_{\mathrm{prox}}) \|v - v'\|. \]
    With $N$ the norm of $X$ (\cref{def:vectorNorm-induced}), this is the parameter bound of
    \cref{ctds:cor:parametric-optimization:i:continuous}, and the one-sided Lipschitz constant in
    $N$ is $\operatorname{osL}$ (\cref{lem:vectorNorm-oneSidedLipschitz-induced-refl}), so the
    contraction of the proximal gradient dynamics is the contraction in $N$. -/)]
theorem norm_proximalGradientField_sub_le {R : U → X → EReal} {γ : ℝ} {ℓprox : ℝ≥0}
    (hR : ∀ v ∈ 𝒰, IsClosedConvexProper (R v))
    (hγ : 0 < γ)
    (hEu : ∀ x, LipschitzOnWith ℓEu (fun v => ∇ (fun y => E y v) x) 𝒰)
    (hprox : ∀ w, LipschitzOnWith ℓprox (fun v => prox γ (R v) w) 𝒰) :
    ∀ x, ∀ v ∈ 𝒰, ∀ w ∈ 𝒰,
      ‖proximalGradientField γ (fun y => E y v) (R v) x -
          proximalGradientField γ (fun y => E y w) (R w) x‖ ≤
        (ℓprox + γ * ℓEu) * ‖v - w‖ := by
  intro x v hv w hw
  -- the terms `-x` cancel
  rw [proximalGradientField, proximalGradientField, add_sub_add_left_eq_sub]
  set a := x - γ • ∇ (fun y => E y v) x with ha
  set a' := x - γ • ∇ (fun y => E y w) x with ha'
  -- add and subtract `prox_{γR_v}(a')`
  calc ‖prox γ (R v) a - prox γ (R w) a'‖
      ≤ ‖prox γ (R v) a - prox γ (R v) a'‖ + ‖prox γ (R v) a' - prox γ (R w) a'‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖a - a'‖ + ℓprox * ‖v - w‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]
        gcongr
        · simpa using (lipschitzWith_prox (hR v hv) hγ).dist_le_mul a a'
        · exact (hprox a').dist_le_mul v hv w hw
    _ = γ * ‖∇ (fun y => E y v) x - ∇ (fun y => E y w) x‖ + ℓprox * ‖v - w‖ := by
        rw [ha, ha', sub_sub_sub_cancel_left, ← smul_sub, norm_smul, Real.norm_of_nonneg hγ.le,
          norm_sub_rev]
    _ ≤ γ * (ℓEu * ‖v - w‖) + ℓprox * ‖v - w‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm]
        gcongr
        exact (hEu x).dist_le_mul v hv w hw
    _ = (ℓprox + γ * ℓEu) * ‖v - w‖ := by ring

/-- **Saddle problems: the parameter bound**: if the partial gradients of `L` satisfy
`‖∇ₓL(z, v) - ∇ₓL(z, w)‖² + ‖∇_yL(z, v) - ∇_yL(z, w)‖² ≤ ℓ_{L,u}² ‖v - w‖²`, the saddle-point
dynamics satisfy the parameter Lipschitz bound with `ℓᵤ = ℓ_{L,u}` in the Euclidean norm on
`X × Λ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.38 (i). -/
@[blueprint "ctds:cor:parametric-optimization:i:saddle"
  (title := "Saddle problems: the parameter bound")
  (latexEnv := "lemma")
  (statement := /-- Let $X$, $\Lambda$ be finite-dimensional real inner product spaces,
    $\mathcal{U} \subseteq U$, and $\mathcal{L} : X \times \Lambda \times U \to \mathbb{R}$ with,
    for all $z = (x, y)$ and $v, w \in \mathcal{U}$,
    \[ \|\nabla_x \mathcal{L}(z, v) - \nabla_x \mathcal{L}(z, w)\|^2 +
      \|\nabla_y \mathcal{L}(z, v) - \nabla_y \mathcal{L}(z, w)\|^2 \le
      \ell_{\mathcal{L},u}^2 \|v - w\|^2. \]
    Then the saddle fields $F_v$ of $\mathcal{L}(\cdot, \cdot, v)$ (\cref{ctds:eq:saddle-flow}),
    in the $\ell^2$ product norm on $X \times \Lambda$, satisfy
    $\|F_v(z) - F_w(z)\| \le \ell_{\mathcal{L},u} \|v - w\|$ for all $z$ and
    $v, w \in \mathcal{U}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~8.38~(i). -/)
  (proof := /-- The squared $\ell^2$ product norm of $F_v(z) - F_w(z) = \bigl(-(\nabla_x
    \mathcal{L}(z, v) - \nabla_x \mathcal{L}(z, w)), \nabla_y \mathcal{L}(z, v) - \nabla_y
    \mathcal{L}(z, w)\bigr)$ is the left side of the assumption; take square roots.  With $N$
    the $\ell^2$ product norm of $X \times \Lambda$ (\cref{def:vectorNorm-induced}), this is the
    parameter bound of \cref{ctds:cor:parametric-optimization:i:continuous}, and the one-sided
    Lipschitz constant in $N$ is $\operatorname{osL}$
    (\cref{lem:vectorNorm-oneSidedLipschitz-induced-refl}), so the contraction of the saddle-point
    dynamics is the contraction in $N$. -/)]
theorem norm_saddleField_sub_le {L : X → Λ → U → ℝ} {ℓLu : ℝ≥0}
    (hLu : ∀ (z : WithLp 2 (X × Λ)), ∀ v ∈ 𝒰, ∀ w ∈ 𝒰,
      ‖∇ (fun x => L x z.snd v) z.fst - ∇ (fun x => L x z.snd w) z.fst‖ ^ 2 +
          ‖∇ (fun y => L z.fst y v) z.snd - ∇ (fun y => L z.fst y w) z.snd‖ ^ 2 ≤
        ℓLu ^ 2 * ‖v - w‖ ^ 2) :
    ∀ (z : WithLp 2 (X × Λ)), ∀ v ∈ 𝒰, ∀ w ∈ 𝒰,
      ‖saddleField (fun x y => L x y v) z - saddleField (fun x y => L x y w) z‖ ≤
        ℓLu * ‖v - w‖ := by
  intro z v hv w hw
  -- the squared `ℓ²` norm of the difference is the left side of the assumption
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [saddleField, saddleField, ← WithLp.toLp_sub, Prod.mk_sub_mk, WithLp.prod_norm_sq_eq_of_L2,
    WithLp.toLp_fst, WithLp.toLp_snd, neg_sub_neg, norm_sub_rev, mul_pow]
  exact hLu z v hv w hw

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Λ] in
/-- The quadratic form of the base weight: `⟪diag(I, τI) z, z⟫ = ‖x‖² + τ ‖λ‖²`. -/
private lemma inner_baseWeight_apply_self (τ : ℝ) (z : WithLp 2 (X × Λ)) :
    ⟪PrimalDual.baseWeight τ z, z⟫ = ‖z.fst‖ ^ 2 + τ * ‖z.snd‖ ^ 2 := by
  simp [PrimalDual.baseWeight, WithLp.prod_inner_apply, inner_smul_left]

/-- **Equality constraints: the parameter bound**: for the primal-dual dynamics of
`min E(x, u)` subject to `A x = b(u)`, with `v ↦ ∇ₓE(x, v)` `ℓ_{E,u}`-Lipschitz and `b`
`ℓ_b`-Lipschitz on `𝒰`, the parameter Lipschitz bound holds in the weighted norm of the saddle
weight `P` with `ℓᵤ² = ℓ_{E,u}² + ℓ_b²/τ + 2ζ ‖A⁺‖ ℓ_{E,u} ℓ_b`,
`ζ = 2ν a_min / (τνℓ + 4a_min)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E8.17 (i). -/
@[blueprint "ctds:ex:optimization-parameter-bounds:i"
  (title := "Equality constraints: the parameter bound")
  (latexEnv := "lemma")
  (statement := /-- Let $X$, $\Lambda$ be finite-dimensional real inner product spaces,
    $\mathcal{U} \subseteq U$, $A : X \to \Lambda$ linear with $A A^\top \succeq a_{\min} I$,
    $a_{\min} > 0$, $\tau > 0$, $0 < \nu \le \ell$, $\mathcal{E} : X \times U \to \mathbb{R}$ and
    $b : U \to \Lambda$ with
    $\|\nabla_x \mathcal{E}(x, v) - \nabla_x \mathcal{E}(x, w)\| \le \ell_{\mathcal{E},u}
    \|v - w\|$ and $\|b(v) - b(w)\| \le \ell_b \|v - w\|$ for all $x$ and $v, w \in \mathcal{U}$.
    Let $P$ be the saddle weight (\cref{ctds:ex:lognorm-saddle-pinv:weight}) with
    $\zeta = 2\nu a_{\min} / (\tau\nu\ell + 4 a_{\min})$ and $A^+ = A^\top (A A^\top)^{-1}$.
    Then the primal-dual fields $F_v$ of $\mathcal{E}(\cdot, v)$, $A$, $b(v)$ and $\tau$
    (\cref{ctds:eq:pd-flow}) satisfy, in the weighted norm
    $\|z\|_{P^{1/2}} = \sqrt{\langle P z, z \rangle}$ (\cref{def:vectorNorm-weightedInner}),
    \[ \|F_v(z) - F_w(z)\|_{P^{1/2}} \le \ell_u \|v - w\|, \qquad
      \ell_u^2 = \ell_{\mathcal{E},u}^2 + \frac{\ell_b^2}{\tau} +
      2\zeta \|A^+\| \ell_{\mathcal{E},u} \ell_b, \]
    for all $z$ and $v, w \in \mathcal{U}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E8.17~(i). -/)
  (proof := /-- Fix $z = (x, \lambda)$ and $v, w$; let
    $g = \nabla_x \mathcal{E}(x, v) - \nabla_x \mathcal{E}(x, w)$ and $h = b(v) - b(w)$.  The terms
    in $\lambda$ and $A x$ cancel, so $F_v(z) - F_w(z) = (-g, -h/\tau)$, and with
    $P = \begin{bmatrix} I & \tau\zeta A^+ \\ \tau\zeta (A^+)^\top & \tau I \end{bmatrix}$,
    \[ \|F_v(z) - F_w(z)\|_{P^{1/2}}^2 = \|g\|^2 + \frac{\|h\|^2}{\tau} +
      2\zeta \langle g, A^+ h \rangle. \]
    Bound $\langle g, A^+ h \rangle \le \|A^+\| \|g\| \|h\|$, use $\zeta \ge 0$,
    $\|g\| \le \ell_{\mathcal{E},u} \|v - w\|$ and $\|h\| \le \ell_b \|v - w\|$, and take square
    roots. -/)]
theorem weightedInner_primalDualField_sub_le {A : X →L[ℝ] Λ} {b : U → Λ}
    {τ ν ℓ amin : ℝ} {ℓb : ℝ≥0}
    (hτ : 0 < τ)
    (hν : 0 < ν)
    (hνℓ : ν ≤ ℓ)
    (hamin : 0 < amin)
    (hA : amin • (1 : Λ →L[ℝ] Λ) ≤ A ∘L adjoint A)
    (hEu : ∀ x, LipschitzOnWith ℓEu (fun v => ∇ (fun y => E y v) x) 𝒰)
    (hb : LipschitzOnWith ℓb b 𝒰) :
    ∀ (z : WithLp 2 (X × Λ)), ∀ v ∈ 𝒰, ∀ w ∈ 𝒰,
      VectorNorm.weightedInner (PrimalDual.isStrictlyPositive_saddleWeight hτ hν hνℓ hamin hA)
          (primalDualField (fun x => E x v) A (b v) τ z -
            primalDualField (fun x => E x w) A (b w) τ z) ≤
        √(ℓEu ^ 2 + ℓb ^ 2 / τ + 2 * (2 * ν * amin / (τ * ν * ℓ + 4 * amin)) *
          ‖adjoint A ∘L Ring.inverse (A ∘L adjoint A)‖ * ℓEu * ℓb) * ‖v - w‖ := by
  intro z v hv w hw
  set ζ := 2 * ν * amin / (τ * ν * ℓ + 4 * amin)
  set K := adjoint A ∘L Ring.inverse (A ∘L adjoint A) with hK
  set g := ∇ (fun x => E x v) z.fst - ∇ (fun x => E x w) z.fst with hg_def
  set h := b v - b w with hh_def
  have hζ : 0 ≤ ζ := by
    have := hν.trans_le hνℓ
    positivity
  have hg : ‖g‖ ≤ ℓEu * ‖v - w‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact (hEu z.fst).dist_le_mul v hv w hw
  have hh : ‖h‖ ≤ ℓb * ‖v - w‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact hb.dist_le_mul v hv w hw
  -- the terms in `λ` and `A x` cancel: the difference is `(-g, -h/τ)`
  have hd : primalDualField (fun x => E x v) A (b v) τ z -
      primalDualField (fun x => E x w) A (b w) τ z = WithLp.toLp 2 (-g, -(τ⁻¹ • h)) := by
    rw [primalDualField, primalDualField, ← WithLp.toLp_sub, Prod.mk_sub_mk, hg_def, hh_def]
    congr 2
    · abel
    · rw [smul_sub, smul_sub, smul_sub]
      abel
  -- its squared weighted norm is `‖g‖² + ‖h‖²/τ + 2ζ ⟪g, A⁺ h⟫`
  have hP : ⟪PrimalDual.saddleWeight τ ζ A (WithLp.toLp 2 (-g, -(τ⁻¹ • h))),
      WithLp.toLp 2 (-g, -(τ⁻¹ • h))⟫ = ‖g‖ ^ 2 + ‖h‖ ^ 2 / τ + 2 * ζ * ⟪g, K h⟫ := by
    simp only [PrimalDual.saddleWeight, fromBlocks_apply, WithLp.prod_inner_apply,
      WithLp.toLp_fst, WithLp.toLp_snd, one_apply_eq_self, smul_apply, map_neg, map_smul,
      inner_add_left, inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right,
      adjoint_inner_left, real_inner_self_eq_norm_sq, conj_trivial, ← hK]
    rw [real_inner_comm (K h) g]
    field_simp
    ring
  -- `⟪g, A⁺ h⟫ ≤ ‖A⁺‖ ‖g‖ ‖h‖`
  have hKgh : ⟪g, K h⟫ ≤ ‖K‖ * (ℓEu * ‖v - w‖) * (ℓb * ‖v - w‖) :=
    calc ⟪g, K h⟫ ≤ ‖g‖ * ‖K h‖ := real_inner_le_norm _ _
      _ ≤ ‖g‖ * (‖K‖ * ‖h‖) := by
          gcongr
          exact le_opNorm _ _
      _ ≤ (ℓEu * ‖v - w‖) * (‖K‖ * (ℓb * ‖v - w‖)) := by gcongr
      _ = ‖K‖ * (ℓEu * ‖v - w‖) * (ℓb * ‖v - w‖) := by ring
  rw [hd, VectorNorm.weightedInner_apply, hP]
  calc √(‖g‖ ^ 2 + ‖h‖ ^ 2 / τ + 2 * ζ * ⟪g, K h⟫)
      ≤ √((ℓEu ^ 2 + ℓb ^ 2 / τ + 2 * ζ * ‖K‖ * ℓEu * ℓb) * ‖v - w‖ ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        calc ‖g‖ ^ 2 + ‖h‖ ^ 2 / τ + 2 * ζ * ⟪g, K h⟫
            ≤ (ℓEu * ‖v - w‖) ^ 2 + (ℓb * ‖v - w‖) ^ 2 / τ +
                2 * ζ * (‖K‖ * (ℓEu * ‖v - w‖) * (ℓb * ‖v - w‖)) := by gcongr
          _ = (ℓEu ^ 2 + ℓb ^ 2 / τ + 2 * ζ * ‖K‖ * ℓEu * ℓb) * ‖v - w‖ ^ 2 := by ring
    _ = √(ℓEu ^ 2 + ℓb ^ 2 / τ + 2 * ζ * ‖K‖ * ℓEu * ℓb) * ‖v - w‖ := by
        rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- **Composite costs with a linear map: the parameter bound**: for the proximal augmented
Lagrangian dynamics of `min E(x, u) + R_u(A x)`, with closed convex proper `R_v`,
`v ↦ ∇ₓE(x, v)` `ℓ_{E,u}`-Lipschitz and `v ↦ prox_{γR_v}(w)` `ℓ_prox`-Lipschitz on `𝒰`, the
parameter Lipschitz bound holds in the weighted norm of the common weight `P_γ` with
`ℓᵤ² = 3/2 ((ℓ_{E,u} + ‖A‖ ℓ_prox / γ)² + ℓ_prox² / τ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E8.17 (ii). -/
@[blueprint "ctds:ex:optimization-parameter-bounds:ii"
  (title := "Composite costs with a linear map: the parameter bound")
  (latexEnv := "lemma")
  (statement := /-- Let $X$, $\Lambda$ be finite-dimensional real inner product spaces,
    $\mathcal{U} \subseteq U$, $A : X \to \Lambda$ linear with $A A^\top \succeq a_{\min} I$,
    $a_{\min} > 0$, $\gamma, \tau > 0$, $0 < \nu \le \ell$, $\mathcal{E} : X \times U \to
    \mathbb{R}$, and for each $v \in \mathcal{U}$ let $R_v : \Lambda \to \mathbb{R} \cup
    \{+\infty\}$ be proper, lower semicontinuous and convex.  Assume that, for all $x$, $w$ and
    $v, v' \in \mathcal{U}$,
    \[ \|\nabla_x \mathcal{E}(x, v) - \nabla_x \mathcal{E}(x, v')\| \le \ell_{\mathcal{E},u}
      \|v - v'\|, \qquad
      \|\operatorname{prox}_{\gamma R_v}(w) - \operatorname{prox}_{\gamma R_{v'}}(w)\| \le
      \ell_{\mathrm{prox}} \|v - v'\|. \]
    Let $P_\gamma$ be the common weight (\cref{ctds:ex:lognorm-proximal-saddle:i:lower}) with
    $c = \min\{\nu/4, a_{\min}/(8\tau\ell), \gamma/(5\tau), \sqrt{\nu a_{\min}/\gamma}/2\}$.  Then
    the proximal augmented Lagrangian fields $F_v$ of $\mathcal{E}(\cdot, v)$, $R_v$ and $A$
    (\cref{ctds:eq:pal-dynamics}) satisfy, in the weighted norm
    $\|z\|_{P_\gamma^{1/2}} = \sqrt{\langle P_\gamma z, z \rangle}$
    (\cref{def:vectorNorm-weightedInner}),
    \[ \|F_v(z) - F_{v'}(z)\|_{P_\gamma^{1/2}} \le \ell_u \|v - v'\|, \qquad
      \ell_u^2 = \frac32 \biggl(\Bigl(\ell_{\mathcal{E},u} +
      \frac{\|A\| \ell_{\mathrm{prox}}}{\gamma}\Bigr)^2 +
      \frac{\ell_{\mathrm{prox}}^2}{\tau}\biggr), \]
    for all $z$ and $v, v' \in \mathcal{U}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E8.17~(ii). -/)
  (proof := /-- Fix $z = (x, \lambda)$ and $v, v'$; let $w = A x + \gamma \lambda$,
    $g = \nabla_x \mathcal{E}(x, v) - \nabla_x \mathcal{E}(x, v')$ and
    $p = \operatorname{prox}_{\gamma R_v}(w) - \operatorname{prox}_{\gamma R_{v'}}(w)$.  The
    gradient of the Moreau envelope is $(w - \operatorname{prox}_{\gamma R}(w))/\gamma$
    (\cref{ctds:eq:Moreau-gradient}), so
    $F_v(z) - F_{v'}(z) = (-g + A^\top p / \gamma, -p/\tau)$.  The upper sandwich bound
    $P_\gamma \preceq \frac32 \operatorname{diag}(I, \tau I)$
    (\cref{ctds:ex:lognorm-proximal-saddle:i:upper}) gives
    \[ \|F_v(z) - F_{v'}(z)\|_{P_\gamma^{1/2}}^2 \le \frac32 \Bigl(\|{-g} + A^\top p/\gamma\|^2 +
      \frac{\|p\|^2}{\tau}\Bigr) \le \frac32 \Bigl(\bigl(\|g\| + \|A\| \|p\|/\gamma\bigr)^2 +
      \frac{\|p\|^2}{\tau}\Bigr). \]
    Bound $\|g\| \le \ell_{\mathcal{E},u} \|v - v'\|$ and $\|p\| \le \ell_{\mathrm{prox}}
    \|v - v'\|$, and take square roots. -/)]
theorem weightedInner_proximalAugmentedLagrangianField_sub_le {A : X →L[ℝ] Λ}
    {R : U → Λ → EReal} {γ τ ν ℓ amin c : ℝ} {ℓprox : ℝ≥0}
    (hR : ∀ v ∈ 𝒰, IsClosedConvexProper (R v))
    (hγ : 0 < γ)
    (hτ : 0 < τ)
    (hν : 0 < ν)
    (hνℓ : ν ≤ ℓ)
    (hamin : 0 < amin)
    (hA : amin • 1 ≤ A ∘L adjoint A)
    (hc : c = min (min (min (ν / 4) (amin / (8 * τ * ℓ))) (γ / (5 * τ)))
      (√(ν * amin / γ) / 2))
    (hEu : ∀ x, LipschitzOnWith ℓEu (fun v => ∇ (fun y => E y v) x) 𝒰)
    (hprox : ∀ w, LipschitzOnWith ℓprox (fun v => prox γ (R v) w) 𝒰) :
    ∀ (z : WithLp 2 (X × Λ)), ∀ v ∈ 𝒰, ∀ w ∈ 𝒰,
      VectorNorm.weightedInner
          (isStrictlyPositive_saddleWeight_augmented hγ hτ hν hνℓ hamin hA hc)
          (proximalAugmentedLagrangianField γ τ (fun x => E x v) (R v) A z -
            proximalAugmentedLagrangianField γ τ (fun x => E x w) (R w) A z) ≤
        √(3 / 2 * ((ℓEu + ‖A‖ * ℓprox / γ) ^ 2 + ℓprox ^ 2 / τ)) * ‖v - w‖ := by
  intro z v hv w hw
  set g := ∇ (fun x => E x v) z.fst - ∇ (fun x => E x w) z.fst with hg_def
  set p := prox γ (R v) (A z.fst + γ • z.snd) - prox γ (R w) (A z.fst + γ • z.snd) with hp_def
  have hg : ‖g‖ ≤ ℓEu * ‖v - w‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact (hEu z.fst).dist_le_mul v hv w hw
  have hp : ‖p‖ ≤ ℓprox * ‖v - w‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact (hprox _).dist_le_mul v hv w hw
  -- `∇M_{γR}(ω) = (ω - prox ω)/γ`: the difference is `(-g + A† p/γ, -p/τ)`
  have hd : proximalAugmentedLagrangianField γ τ (fun x => E x v) (R v) A z -
      proximalAugmentedLagrangianField γ τ (fun x => E x w) (R w) A z =
        WithLp.toLp 2 (-g + γ⁻¹ • adjoint A p, -(τ⁻¹ • p)) := by
    rw [proximalAugmentedLagrangianField, proximalAugmentedLagrangianField,
      (hasGradientAt_moreauEnvelope (hR v hv) hγ _).gradient,
      (hasGradientAt_moreauEnvelope (hR w hw) hγ _).gradient, ← WithLp.toLp_sub, Prod.mk_sub_mk,
      hg_def, hp_def]
    congr 2
    · simp only [map_smul, map_sub, smul_sub]
      abel
    · simp only [smul_smul, mul_inv_cancel₀ hγ.ne', one_smul, smul_sub]
      abel
  -- the upper sandwich `P_γ ⪯ 3/2 diag(I, τI)`
  have hup := (ContinuousLinearMap.le_def.1 (saddleWeight_le_smul_baseWeight_augmented hγ hτ hν
    hνℓ hamin hA hc)).inner_nonneg_left (WithLp.toLp 2 (-g + γ⁻¹ • adjoint A p, -(τ⁻¹ • p)))
  rw [sub_apply, smul_apply, inner_sub_left, inner_smul_left, conj_trivial, sub_nonneg,
    inner_baseWeight_apply_self, WithLp.toLp_fst, WithLp.toLp_snd] at hup
  -- the primal block: `‖-g + A† p/γ‖ ≤ ‖g‖ + ‖A‖ ‖p‖/γ`
  have hd₁ : ‖-g + γ⁻¹ • adjoint A p‖ ≤ (ℓEu + ‖A‖ * ℓprox / γ) * ‖v - w‖ :=
    calc ‖-g + γ⁻¹ • adjoint A p‖ ≤ ‖g‖ + γ⁻¹ * (‖A‖ * ‖p‖) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_neg, norm_smul, norm_inv, Real.norm_of_nonneg hγ.le]
          gcongr
          exact (le_opNorm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
      _ ≤ ℓEu * ‖v - w‖ + γ⁻¹ * (‖A‖ * (ℓprox * ‖v - w‖)) := by gcongr
      _ = (ℓEu + ‖A‖ * ℓprox / γ) * ‖v - w‖ := by ring
  rw [hd, VectorNorm.weightedInner_apply]
  calc √⟪PrimalDual.saddleWeight τ (2 * c) A (WithLp.toLp 2 (-g + γ⁻¹ • adjoint A p,
        -(τ⁻¹ • p))), WithLp.toLp 2 (-g + γ⁻¹ • adjoint A p, -(τ⁻¹ • p))⟫
      ≤ √(3 / 2 * ((ℓEu + ‖A‖ * ℓprox / γ) ^ 2 + ℓprox ^ 2 / τ) * ‖v - w‖ ^ 2) := by
        refine Real.sqrt_le_sqrt (hup.trans ?_)
        calc 3 / 2 * (‖-g + γ⁻¹ • adjoint A p‖ ^ 2 + τ * ‖-(τ⁻¹ • p)‖ ^ 2)
            = 3 / 2 * (‖-g + γ⁻¹ • adjoint A p‖ ^ 2 + ‖p‖ ^ 2 / τ) := by
              rw [norm_neg, norm_smul, norm_inv, Real.norm_of_nonneg hτ.le]
              field_simp
          _ ≤ 3 / 2 * (((ℓEu + ‖A‖ * ℓprox / γ) * ‖v - w‖) ^ 2 + (ℓprox * ‖v - w‖) ^ 2 / τ) := by
              gcongr
          _ = 3 / 2 * ((ℓEu + ‖A‖ * ℓprox / γ) ^ 2 + ℓprox ^ 2 / τ) * ‖v - w‖ ^ 2 := by ring
    _ = √(3 / 2 * ((ℓEu + ‖A‖ * ℓprox / γ) ^ 2 + ℓprox ^ 2 / τ)) * ‖v - w‖ := by
        rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Λ] in
/-- **The primal error is at most `√2` times the full-state error**: for a weight `P` with
`½ diag(I, τI) ⪯ P` (`PrimalDual.baseWeight τ`), `τ ≥ 0`, the primal block of `z` satisfies
`‖z.fst‖ ≤ √2 ‖z‖_P`.  Both the saddle weight of the primal-dual dynamics and the common weight
of the proximal augmented Lagrangian dynamics satisfy the lower bound.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 8.6. -/
@[blueprint "ctds:cor:parametric-optimization:primal-bound"
  (title := "The primal error is at most the square root of two times the full-state error")
  (latexEnv := "lemma")
  (statement := /-- Let $X$, $\Lambda$ be real inner product spaces,
    $\tau \ge 0$, and $P$ a strictly positive operator on $X \times \Lambda$ with
    $P \succeq \frac12 P_0$, where $P_0 = \operatorname{diag}(I, \tau I)$ is the base weight
    (\cref{def:primalDual-baseWeight}).  Then every $z = (x, \lambda)$ satisfies
    $\|x\| \le \sqrt2 \|z\|_{P^{1/2}}$ (\cref{def:vectorNorm-weightedInner}).  In particular,
    with $z - z^\star(u)$ in place of $z$, $\|x - x^\star(u)\| \le \sqrt2
    \|z - z^\star(u)\|_{P^{1/2}}$ for the weights of \cref{ctds:ex:lognorm-saddle-pinv:i:lower}
    and \cref{ctds:ex:lognorm-proximal-saddle:i:lower}.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~8.6. -/)
  (proof := /-- $\|z\|_{P^{1/2}}^2 = \langle P z, z \rangle \ge \frac12 \bigl(\|x\|^2 +
    \tau \|\lambda\|^2\bigr) \ge \frac12 \|x\|^2$; take square roots. -/)]
theorem norm_fst_le_sqrt_two_mul_weightedInner {P : WithLp 2 (X × Λ) →L[ℝ] WithLp 2 (X × Λ)}
    (hP : IsStrictlyPositive P)
    {τ : ℝ}
    (hτ : 0 ≤ τ)
    (hlow : (1 / 2 : ℝ) • PrimalDual.baseWeight τ ≤ P)
    (z : WithLp 2 (X × Λ)) :
    ‖z.fst‖ ≤ √2 * VectorNorm.weightedInner hP z := by
  -- `⟪P z, z⟫ ≥ ½ (‖x‖² + τ ‖λ‖²) ≥ ½ ‖x‖²`
  have h := (ContinuousLinearMap.le_def.1 hlow).inner_nonneg_left z
  rw [sub_apply, smul_apply, inner_sub_left, inner_smul_left, conj_trivial, sub_nonneg,
    inner_baseWeight_apply_self] at h
  rw [VectorNorm.weightedInner_apply, ← Real.sqrt_mul zero_le_two]
  exact Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg hτ (sq_nonneg ‖z.snd‖)])

end Rows

end ParametricOptimization
