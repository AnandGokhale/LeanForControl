/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Contraction.Interconnection.TwoTimescale
public import ControlLib.Analysis.FrechetDerivative
public import ControlLib.Comparison.SaturatedDecay
public import ControlLib.Contraction.Norms.WeightedNorm
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Order.SaddlePoint
public import Architect
import ControlLib.Analysis.ConvexAnalysis.Subdifferential
import ControlLib.Contraction.Norms.OneSidedLipschitz
import ControlLib.Contraction.Properties.Equilibrium
import ControlLib.Contraction.Nonexpansive.Convergence
import ControlLib.Contraction.Systems.ContractionBound
import ControlLib.LinearSystems.Stability.Continuous.HurwitzLogNorm

/-!
# Primal-dual dynamics

For `L : X × Λ → ℝ` on finite-dimensional real inner product spaces, the primal-dual dynamics
`λ̇ = ∇_λ L(x, λ)`, `ε ẋ = -∇_x L(x, λ)`, `ε > 0`, on `Λ × X` is a two-time-scale interconnection
(`Contraction.Interconnection.TwoTimescale`) with the dual variable `λ` slow and the primal
variable `x` fast.

* `TwoTimescale.PrimalDual.gradient_eq_zero_iff` — the primal-dual equilibrium is unique;
* `TwoTimescale.PrimalDual.globallyExponentiallyStable` — it is globally exponentially stable for
  small `ε`;
* `TwoTimescale.PrimalDual.isSaddlePointOn_iff` — for convex–concave `L` it is the unique saddle
  point.

For `min E(x)` subject to `A x = b`, the primal-dual vector field `primalDualField E A b τ` on
`WithLp 2 (X × Λ)`, with dual time constant `τ`:

* `PrimalDual.primalDualField_eq_zero_iff` — its equilibria are the KKT pairs;
* `PrimalDual.saddleOperator`, `PrimalDual.baseWeight`, `PrimalDual.saddleWeight` — the saddle
  operator, the base weight `diag(I, τ I)` and a common weight for all saddle operators, with the
  sandwich and contractivity LMI (`PrimalDual.saddleOperator_lmi`);
* `PrimalDual.oneSidedLipschitz_baseWeight_le_zero`,
  `PrimalDual.exists_weightedInner_sub_le_mul_exp_mul`,
  `PrimalDual.weightedInner_sub_le_linearExponentialDecay`,
  `PrimalDual.globallyAsymptoticallyStable_of_kkt` — convex `E` with positive curvature at the
  KKT pair: nonexpansive in `diag(I, τ I)`, local exponential and global linear–exponential
  convergence;
* `PrimalDual.oneSidedLipschitz_saddleWeight_le`, `PrimalDual.globallyExponentiallyStableWithRate`
  — strongly convex, smooth `E`: strongly infinitesimally contracting in the weight
  `saddleWeight`.
-/

@[expose] public section

open Set

open scoped NNReal LogNorm

namespace TwoTimescale.PrimalDual

open scoped Gradient

variable {X Λ Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ] [FiniteDimensional ℝ Λ] {L : X → Λ → ℝ}
  {xstar : Λ → X} {lamstar : Λ} {c_g c_fred : ℝ≥0}

/-- **The unique primal-dual equilibrium**: if every `-∇_x L(·, λ)` is one-sided Lipschitz with
`-c_g < 0`, `x⋆(λ)` is its zero, the reduced field `λ ↦ ∇_λ L(x⋆(λ), λ)` is one-sided Lipschitz
with `-c_fred < 0` and `λ⋆` is its zero, then `(x⋆(λ⋆), λ⋆)` is the only primal-dual equilibrium:
`∇_x L(x, λ) = 0` and `∇_λ L(x, λ) = 0` exactly at `(x, λ) = (x⋆(λ⋆), λ⋆)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 7.13. -/
@[blueprint "ctds:cor:pd-re:unique"
  (title := "Primal-dual dynamics: the unique primal-dual equilibrium")
  (latexEnv := "lemma")
  (statement := /-- Let $X$, $\Lambda$ be finite-dimensional real inner product spaces,
    $\mathcal{L} : X \times \Lambda \to \mathbb{R}$, and $c_{\mathsf{G}},
    c_{\mathsf{F}_{\mathrm{red}}} > 0$.  Assume
    $\operatorname{osL}\bigl(-\nabla_x \mathcal{L}(\cdot, \lambda)\bigr) \le -c_{\mathsf{G}}$
    for every $\lambda$ (\cref{def:oneSidedLipschitz}), let $x^\star : \Lambda \to X$ satisfy
    $\nabla_x \mathcal{L}(x^\star(\lambda), \lambda) = 0$ for every $\lambda$, assume the reduced
    vector field $\mathsf{F}_{\mathrm{red}}(\lambda) = \nabla_\lambda \mathcal{L}(x^\star(\lambda),
    \lambda)$ satisfies $\operatorname{osL}(\mathsf{F}_{\mathrm{red}}) \le
    -c_{\mathsf{F}_{\mathrm{red}}}$, and let $\mathsf{F}_{\mathrm{red}}(\lambda^\star) = 0$.  Then
    for all $(x, \lambda)$,
    \[
      \nabla_x \mathcal{L}(x, \lambda) = 0 \text{ and } \nabla_\lambda \mathcal{L}(x, \lambda) = 0
      \iff (x, \lambda) = \bigl(x^\star(\lambda^\star), \lambda^\star\bigr).
    \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~7.13. -/)
  (proof := /-- \cref{ctds:sec:two-timescale:equilibrium} with slow state $\lambda$, fast state
    $x$, $\mathsf{F}(\lambda, x) = \nabla_\lambda \mathcal{L}(x, \lambda)$,
    $\mathsf{G}(\lambda, x) = -\nabla_x \mathcal{L}(x, \lambda)$ and slow manifold $x^\star$;
    $\mathsf{G}(\lambda, x) = 0$ if and only if $\nabla_x \mathcal{L}(x, \lambda) = 0$. -/)]
theorem gradient_eq_zero_iff
    (hosL : ∀ lam, osL (fun x => -∇ (fun y => L y lam) x) ≤ ((-c_g : ℝ) : EReal))
    (hc_g : 0 < c_g)
    (hxstar : ∀ lam, ∇ (fun x => L x lam) (xstar lam) = 0)
    (hf_r : osL (fun lam => ∇ (L (xstar lam)) lam) ≤ ((-c_fred : ℝ) : EReal))
    (hc_fred : 0 < c_fred)
    (hlamstar : ∇ (L (xstar lamstar)) lamstar = 0)
    (x : X) (lam : Λ) :
    ∇ (fun y => L y lam) x = 0 ∧ ∇ (L x) lam = 0 ↔ (x, lam) = (xstar lamstar, lamstar) := by
  -- the unique equilibrium of the interconnection with slow state `λ` and fast state `x`
  have h := TwoTimescale.equilibrium_iff (F := fun lam x => ∇ (L x) lam)
    (G := fun lam x => -∇ (fun y => L y lam) x) hosL hc_g (fun lam => by simp [hxstar lam])
    hf_r hc_fred hlamstar lam x
  simp only [neg_eq_zero, Prod.mk.injEq] at h ⊢
  rw [and_comm, h, and_comm]

/-- **Global exponential stability of primal-dual dynamics**: consider
`λ̇ = ∇_λ L(x, λ)`, `ε ẋ = -∇_x L(x, λ)`, `ε > 0`, with `L` continuously differentiable.  Assume
that every `-∇_x L(·, λ)` is one-sided Lipschitz with `-c_g < 0`, that every
`x ↦ ∇_λ L(x, λ)` is `ℓ_fz`-Lipschitz and every `λ ↦ -∇_x L(x, λ)` is `ℓ_gx`-Lipschitz, that
`x⋆(λ)` is the zero of `∇_x L(·, λ)`, and that the reduced field `λ ↦ ∇_λ L(x⋆(λ), λ)` is
one-sided Lipschitz with `-c_fred < 0`, `ℓ_fred`-Lipschitz, with zero `λ⋆`.  If
`ε ℓ_gx ℓ_fz (ℓ_fred + c_fred) < c_fred c_g²`, then `(λ⋆, x⋆(λ⋆))` is globally exponentially
stable.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 7.13. -/
@[blueprint "ctds:cor:pd-re"
  (title := "Global exponential stability of primal-dual dynamics")
  (statement := /-- Let $X$, $\Lambda$ be finite-dimensional real inner product spaces,
    $\mathcal{L} : X \times \Lambda \to \mathbb{R}$ continuously differentiable,
    $\varepsilon > 0$, and consider the primal-dual dynamics
    \[
      \dot\lambda = \nabla_\lambda \mathcal{L}(x, \lambda), \qquad
      \varepsilon \dot x = -\nabla_x \mathcal{L}(x, \lambda)
    \]
    on $\Lambda \times X$.  Let $c_{\mathsf{G}}, c_{\mathsf{F}_{\mathrm{red}}} > 0$ and
    $\ell_{\mathsf{F},z}, \ell_{\mathsf{G},x}, \ell_{\mathsf{F}_{\mathrm{red}}} \ge 0$, and
    assume
    \begin{enumerate}
    \item $\operatorname{osL}\bigl(-\nabla_x \mathcal{L}(\cdot, \lambda)\bigr) \le
      -c_{\mathsf{G}}$ for every $\lambda$ (\cref{def:oneSidedLipschitz});
    \item $x \mapsto \nabla_\lambda \mathcal{L}(x, \lambda)$ is $\ell_{\mathsf{F},z}$-Lipschitz
      for every $\lambda$, and $\lambda \mapsto -\nabla_x \mathcal{L}(x, \lambda)$ is
      $\ell_{\mathsf{G},x}$-Lipschitz for every $x$;
    \item with $x^\star : \Lambda \to X$, $\nabla_x \mathcal{L}(x^\star(\lambda), \lambda) = 0$
      for every $\lambda$, the reduced vector field $\mathsf{F}_{\mathrm{red}}(\lambda) =
      \nabla_\lambda \mathcal{L}(x^\star(\lambda), \lambda)$ satisfies
      $\operatorname{osL}(\mathsf{F}_{\mathrm{red}}) \le -c_{\mathsf{F}_{\mathrm{red}}}$ and is
      $\ell_{\mathsf{F}_{\mathrm{red}}}$-Lipschitz.
    \end{enumerate}
    Let $\mathsf{F}_{\mathrm{red}}(\lambda^\star) = 0$.  If
    \[
      \varepsilon\, \ell_{\mathsf{G},x}\, \ell_{\mathsf{F},z}
        \bigl(\ell_{\mathsf{F}_{\mathrm{red}}} + c_{\mathsf{F}_{\mathrm{red}}}\bigr)
        < c_{\mathsf{F}_{\mathrm{red}}}\, c_{\mathsf{G}}^2,
    \]
    that is, $\varepsilon < \varepsilon^\star_{\mathrm{pd}}$ when
    $\ell_{\mathsf{G},x} \ell_{\mathsf{F},z} > 0$, then the primal-dual equilibrium
    $(\lambda^\star, x^\star(\lambda^\star))$, the only one by \cref{ctds:cor:pd-re:unique}, is
    globally exponentially stable (\cref{def:continuousSystem-globallyExponentiallyStable}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~7.13. -/)
  (proof := /-- Apply the Two-Time-Scale Interconnection Theorem with slow state $\lambda$, fast
    state $x$, $\mathsf{F}(\lambda, x) = \nabla_\lambda \mathcal{L}(x, \lambda)$,
    $\mathsf{G}(\lambda, x) = -\nabla_x \mathcal{L}(x, \lambda)$ and slow manifold $x^\star$.  Both
    fields are continuous, since $\mathcal{L}$ is continuously differentiable.  (B1), (B2) and
    (B3) are (i), (ii) and (iii).  The slow manifold is $\ell_{\mathsf{G},x} /
    c_{\mathsf{G}}$-Lipschitz by \cref{ctds:thm:equilibrium-tracking:i}, by (i) and (ii).  So the
    gain matrix $M_\varepsilon$ (\cref{ctds:eq:ct-gain-matrix}) with $\ell_{z^\star} =
    \ell_{\mathsf{G},x} / c_{\mathsf{G}}$ is Hurwitz by \cref{ctds:thm:ct-two-timescale:ii}.  With
    $c = -\alpha(M_\varepsilon)/2 > 0$, \cref{ctds:thm:ct-two-timescale:i} gives global
    exponential stability with rate $c$
    (\cref{lem:continuousSystem-globallyExponentiallyStableOn-iff-exists-withRateOn}). -/)]
theorem globallyExponentiallyStable {s : ContinuousSystem (Λ × X) Unit Y} {ε : ℝ}
    {ℓ_fz ℓ_gx ℓ_fred : ℝ≥0}
    (hs : ∀ t p, s.F t p () = (∇ (L p.2) p.1, ε⁻¹ • -∇ (fun x => L x p.1) p.2))
    (hε : 0 < ε)
    (hL : ContDiff ℝ 1 (Function.uncurry L))
    (hosL : ∀ lam, osL (fun x => -∇ (fun y => L y lam) x) ≤ ((-c_g : ℝ) : EReal))
    (hc_g : 0 < c_g)
    (hℓ_fz : ∀ lam, LipschitzWith ℓ_fz fun x => ∇ (L x) lam)
    (hℓ_gx : ∀ x, LipschitzWith ℓ_gx fun lam => -∇ (fun y => L y lam) x)
    (hxstar : ∀ lam, ∇ (fun x => L x lam) (xstar lam) = 0)
    (hf_r : osL (fun lam => ∇ (L (xstar lam)) lam) ≤ ((-c_fred : ℝ) : EReal))
    (hc_fred : 0 < c_fred)
    (hℓ_fred : LipschitzWith ℓ_fred fun lam => ∇ (L (xstar lam)) lam)
    (hlamstar : ∇ (L (xstar lamstar)) lamstar = 0)
    (hεstar : ε * ℓ_gx * ℓ_fz * (ℓ_fred + c_fred) < c_fred * c_g ^ 2) :
    s.GloballyExponentiallyStable (lamstar, xstar lamstar) := by
  -- the partial gradients are continuous, as `L` is continuously differentiable
  have hd := hL.differentiable one_ne_zero
  have hc := hL.continuous_fderiv one_ne_zero
  have hF : Continuous fun p : Λ × X => ∇ (L p.2) p.1 := by
    have h : (fun p : Λ × X => ∇ (L p.2) p.1) = fun p => (InnerProductSpace.toDual ℝ Λ).symm
        ((fderiv ℝ (Function.uncurry L) p.swap).comp (ContinuousLinearMap.inr ℝ X Λ)) := by
      funext p
      rw [gradient, fderiv_eq_fderiv_uncurry_comp_inr (hd _)]
      rfl
    rw [h]
    exact (InnerProductSpace.toDual ℝ Λ).symm.continuous.comp
      ((hc.comp continuous_swap).clm_comp continuous_const)
  have hG : Continuous fun p : Λ × X => -∇ (fun x => L x p.1) p.2 := by
    have h : (fun p : Λ × X => -∇ (fun x => L x p.1) p.2) = fun p =>
        -(InnerProductSpace.toDual ℝ X).symm
          ((fderiv ℝ (Function.uncurry L) p.swap).comp (ContinuousLinearMap.inl ℝ X Λ)) := by
      funext p
      rw [gradient, fderiv_eq_fderiv_uncurry_comp_inl (hd _)]
      rfl
    rw [h]
    exact ((InnerProductSpace.toDual ℝ X).symm.continuous.comp
      ((hc.comp continuous_swap).clm_comp continuous_const)).neg
  -- Theorem 7.6 with slow state `λ`, fast state `x`, `F(λ, x) = ∇_λ L(x, λ)`,
  -- `G(λ, x) = -∇_x L(x, λ)`, slow manifold `x⋆`, and the constants `c_g`, `ℓ_fz`, `ℓ_gx`,
  -- `c_fred`, `ℓ_fred`
  obtain ⟨c, hc, k, hk, hest⟩ := exists_pos_globallyExponentiallyStableWithRate (s := s)
    (F := fun lam x => ∇ (L x) lam) (G := fun lam x => -∇ (fun y => L y lam) x) hs hε hF hG
    -- (B1) is (i), (B2) is (ii)
    hosL hc_g hℓ_fz hℓ_gx
    -- slow manifold `x⋆`, and (B3) is (iii)
    (fun lam => by simp [hxstar lam]) hf_r hc_fred hℓ_fred
    -- equilibrium `λ⋆`, and the threshold
    hlamstar hεstar
  exact ⟨k, hk, c, hc, hest⟩

/-- **The primal-dual equilibrium is the unique saddle point**: under the hypotheses of
`PrimalDual.gradient_eq_zero_iff`, if `L` is differentiable, convex in `x` and concave in `λ`,
then `(x⋆(λ⋆), λ⋆)` is the unique saddle point of `min_x max_λ L(x, λ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 7.13. -/
@[blueprint "ctds:cor:pd-re:saddle"
  (title := "Primal-dual dynamics: the unique saddle point")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:cor:pd-re:unique}, let moreover $\mathcal{L}$ be
    differentiable, $x \mapsto \mathcal{L}(x, \lambda)$ convex for every $\lambda$ and
    $\lambda \mapsto \mathcal{L}(x, \lambda)$ concave for every $x$.  Then
    $(x^\star(\lambda^\star), \lambda^\star)$ is the unique saddle point of
    $\min_{x \in X} \max_{\lambda \in \Lambda} \mathcal{L}(x, \lambda)$: for all $(x, \lambda)$,
    \[
      \mathcal{L}(x, \lambda') \le \mathcal{L}(x, \lambda) \le \mathcal{L}(x', \lambda)
      \text{ for all } x' \in X,\ \lambda' \in \Lambda
      \iff (x, \lambda) = \bigl(x^\star(\lambda^\star), \lambda^\star\bigr).
    \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~7.13. -/)
  (proof := /-- By \cref{thm:isSaddlePointOn-univ-iff-gradient-eq-zero}, $(x, \lambda)$ is a
    saddle point if and only if $\nabla_x \mathcal{L}(x, \lambda) = 0$ and
    $\nabla_\lambda \mathcal{L}(x, \lambda) = 0$, which by \cref{ctds:cor:pd-re:unique} holds
    exactly at $(x^\star(\lambda^\star), \lambda^\star)$. -/)]
theorem isSaddlePointOn_iff
    (hL : Differentiable ℝ (Function.uncurry L))
    (hconv : ∀ lam, ConvexOn ℝ univ fun x => L x lam)
    (hconc : ∀ x, ConcaveOn ℝ univ (L x))
    (hosL : ∀ lam, osL (fun x => -∇ (fun y => L y lam) x) ≤ ((-c_g : ℝ) : EReal))
    (hc_g : 0 < c_g)
    (hxstar : ∀ lam, ∇ (fun x => L x lam) (xstar lam) = 0)
    (hf_r : osL (fun lam => ∇ (L (xstar lam)) lam) ≤ ((-c_fred : ℝ) : EReal))
    (hc_fred : 0 < c_fred)
    (hlamstar : ∇ (L (xstar lamstar)) lamstar = 0)
    (x : X) (lam : Λ) :
    IsSaddlePointOn univ univ L x lam ↔ (x, lam) = (xstar lamstar, lamstar) := by
  -- saddle points are the stationary points, and the stationary point is unique
  rw [isSaddlePointOn_univ_iff_gradient_eq_zero (hconv lam) (hconc x)
    ((hL _).comp x (differentiableAt_id.prodMk (differentiableAt_const lam)))
    ((hL _).comp lam ((differentiableAt_const x).prodMk differentiableAt_id))]
  exact gradient_eq_zero_iff hosL hc_g hxstar hf_r hc_fred hlamstar x lam

end TwoTimescale.PrimalDual

/-! ## Primal-dual gradient dynamics of an equality-constrained problem

For `min E(x)` subject to `A x = b`, with `A : X →L[ℝ] Λ`, the primal-dual gradient dynamics on
`WithLp 2 (X × Λ)` with dual time constant `τ > 0` are `ẋ = -∇E(x) - A† λ`, `τ λ̇ = A x - b`
(`primalDualField E A b τ`).  The block operators of the analysis are
`PrimalDual.saddleOperator` and the weights `PrimalDual.baseWeight`, `PrimalDual.saddleWeight`. -/

open scoped Gradient in
/-- **The primal-dual vector field** of `min E(x)` subject to `A x = b`, with dual time constant
`τ`: on `z = (x, λ)`, `F_PD(x, λ) = (-∇E(x) - A† λ, τ⁻¹ (A x - b))`, the saddle-point dynamics of
the Lagrangian `L(x, λ) = E(x) + ⟪λ, A x - b⟫` with the dual variable slowed by `τ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 8.3.3,
equation (8.19). -/
@[blueprint "ctds:eq:pd-flow"
  (title := "Primal-dual vector field")
  (statement := /-- Let $X$, $\Lambda$ be real Hilbert spaces, $\mathcal{E} : X \to \mathbb{R}$,
    $A : X \to \Lambda$ bounded linear, $b \in \Lambda$ and $\tau > 0$.  For the problem
    $\min_x \mathcal{E}(x)$ subject to $A x = b$, with Lagrangian
    $\mathcal{L}(x, \lambda) = \mathcal{E}(x) + \langle \lambda, A x - b \rangle$, the
    \emph{primal-dual gradient dynamics} on $X \times \Lambda$ (Euclidean product norm) are
    \[ \dot x = -\nabla_x \mathcal{L}(x, \lambda) = -\nabla \mathcal{E}(x) - A^{\dagger} \lambda,
      \qquad \tau \dot \lambda = \nabla_\lambda \mathcal{L}(x, \lambda) = A x - b, \]
    with vector field $\mathsf{F}_{\mathrm{PD}}(x, \lambda) = \bigl(-\nabla \mathcal{E}(x)
    - A^{\dagger} \lambda,\ \tau^{-1} (A x - b)\bigr)$, $A^{\dagger}$ the adjoint of $A$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Section~8.3.3,
    equation~(8.19). -/)]
noncomputable def primalDualField {X Λ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ] [CompleteSpace Λ]
    (E : X → ℝ) (A : X →L[ℝ] Λ) (b : Λ) (τ : ℝ) (z : WithLp 2 (X × Λ)) : WithLp 2 (X × Λ) :=
  WithLp.toLp 2 (-∇ E z.fst - ContinuousLinearMap.adjoint A z.snd, τ⁻¹ • (A z.fst - b))

namespace PrimalDual

open ContinuousLinearMap VectorNorm
open scoped Gradient RealInnerProductSpace

variable {X Λ Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ] [CompleteSpace Λ]
  {s : ContinuousSystem (WithLp 2 (X × Λ)) Unit Y} {E : X → ℝ} {A : X →L[ℝ] Λ} {b : Λ} {τ : ℝ}

/-- **The saddle operator** `S = [[-B, -A†], [τ⁻¹ A, 0]]` on `WithLp 2 (X × Λ)`, for `τ`,
`A : X →L[ℝ] Λ` and `B : X →L[ℝ] X`.  With `B = ∇²E(x)` it is the Jacobian of the primal-dual
vector field.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E8.8. -/
@[blueprint "ctds:ex:lognorm-saddle-pinv:saddle-matrix"
  (title := "Saddle matrix")
  (statement := /-- For $\tau \in \mathbb{R}$ and bounded linear $A : X \to \Lambda$,
    $B : X \to X$, the \emph{saddle matrix} is the block operator
    (\cref{def:continuousLinearMap-fromBlocks}) on $X \times \Lambda$
    \[ \mathcal{S} = \begin{bmatrix} -B & -A^{\dagger} \\ \tau^{-1} A & 0 \end{bmatrix}, \]
    with $0^{-1} = 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E8.8. -/)]
noncomputable def saddleOperator (τ : ℝ) (A : X →L[ℝ] Λ) (B : X →L[ℝ] X) :
    WithLp 2 (X × Λ) →L[ℝ] WithLp 2 (X × Λ) :=
  fromBlocks (-B) (-adjoint A) (τ⁻¹ • A) 0

/-- **The base weight** `P₀ = diag(I, τ I)` on `WithLp 2 (X × Λ)`: the weight of the norm
`‖z‖₀ = √⟪P₀ z, z⟫` of the primal-dual analysis, and the saddle weight at `ζ = 0`. -/
@[blueprint "def:primalDual-baseWeight"
  (title := "Base weight of the primal-dual analysis")
  (statement := /-- For $\tau \in \mathbb{R}$, the \emph{base weight} is the block operator
    (\cref{def:continuousLinearMap-fromBlocks}) on $X \times \Lambda$
    \[ P_0 = \operatorname{diag}(I, \tau I) = \begin{bmatrix} I & 0 \\ 0 & \tau I
      \end{bmatrix}. \] -/)]
noncomputable def baseWeight (τ : ℝ) : WithLp 2 (X × Λ) →L[ℝ] WithLp 2 (X × Λ) :=
  fromBlocks 1 0 0 (τ • 1)

omit [CompleteSpace X] [CompleteSpace Λ] in
/-- **The base weight `diag(I, τ I)` is strictly positive** for `τ > 0`. -/
@[blueprint "lem:primalDual-isStrictlyPositive-baseWeight"
  (title := "The base weight is strictly positive")
  (latexEnv := "lemma")
  (statement := /-- For $\tau > 0$, the base weight $P_0 = \operatorname{diag}(I, \tau I)$
    (\cref{def:primalDual-baseWeight}) is strictly positive: $P_0 \succeq 0$ and $P_0$ is
    invertible. -/)
  (proof := /-- $\langle P_0 (x, \lambda), (x, \lambda) \rangle = \|x\|^2 + \tau \|\lambda\|^2
    \ge 0$, and $\operatorname{diag}(I, \tau^{-1} I)$ is its inverse. -/)]
theorem isStrictlyPositive_baseWeight (hτ : 0 < τ) :
    IsStrictlyPositive (baseWeight (X := X) (Λ := Λ) τ) := by
  refine ⟨nonneg_iff_isPositive.2 ((isPositive_iff _).2 ⟨fun z w => ?_, fun z => ?_⟩), ?_⟩
  · -- `P₀` is symmetric
    simp only [baseWeight, WithLp.prod_inner_apply]
    simp [real_inner_smul_left, real_inner_smul_right]
  · -- `⟪P₀ (x, λ), (x, λ)⟫ = ‖x‖² + τ ‖λ‖²`
    change 0 ≤ ⟪z.fst + 0, z.fst⟫ + ⟪0 + τ • z.snd, z.snd⟫
    rw [add_zero, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    positivity
  · -- `diag(I, τ⁻¹ I)` is the inverse
    refine isUnit_iff_exists.2 ⟨fromBlocks 1 0 0 (τ⁻¹ • 1), ?_, ?_⟩ <;>
      ext z <;> simp [baseWeight, hτ.ne'] <;> rfl

/-- **The common weight of the saddle operators**
`P = [[I, τ ζ A⁺], [τ ζ (A⁺)†, τ I]]` on `WithLp 2 (X × Λ)`, with `A⁺ = A† (A A†)⁻¹` the
Moore–Penrose pseudoinverse of a full-row-rank `A`.  At `ζ = 0` it is the base weight
`diag(I, τ I)`; at `ζ = 2c` it is the common weight `P_γ` of the augmented saddle operators.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E8.8,
equation (8.96). -/
@[blueprint "ctds:ex:lognorm-saddle-pinv:weight"
  (title := "Common weight of the saddle matrices")
  (statement := /-- For $\tau, \zeta \in \mathbb{R}$ and bounded linear $A : X \to \Lambda$ with
    $A A^{\dagger}$ invertible, let $A^{+} = A^{\dagger} (A A^{\dagger})^{-1}$ and define the
    block operator (\cref{def:continuousLinearMap-fromBlocks})
    \[ P = \begin{bmatrix} I & \tau \zeta A^{+} \\ \tau \zeta (A^{+})^{\dagger} & \tau I
      \end{bmatrix}. \]
    (When $A A^{\dagger}$ is not invertible, $(A A^{\dagger})^{-1}$ is read as $0$.)  At
    $\zeta = 0$ it is the base weight (\cref{def:primalDual-baseWeight}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Exercise~E8.8,
    equation~(8.96). -/)]
noncomputable def saddleWeight (τ ζ : ℝ) (A : X →L[ℝ] Λ) :
    WithLp 2 (X × Λ) →L[ℝ] WithLp 2 (X × Λ) :=
  fromBlocks 1 ((τ * ζ) • (adjoint A ∘L Ring.inverse (A ∘L adjoint A)))
    ((τ * ζ) • adjoint (adjoint A ∘L Ring.inverse (A ∘L adjoint A))) (τ • 1)

/-- **The quadratic form of the saddle weight**:
`⟪P (x, λ), (x, λ)⟫ = ‖x‖² + 2 τ ζ ⟪x, A⁺ λ⟫ + τ ‖λ‖²`, with `A⁺ = A† (A A†)⁻¹`. -/
@[blueprint "lem:primalDual-inner-saddleWeight-apply-self"
  (title := "Quadratic form of the saddle weight")
  (latexEnv := "lemma")
  (statement := /-- For $\tau, \zeta \in \mathbb{R}$, $A : X \to \Lambda$ bounded linear,
    $A^{+} = A^{\dagger} (A A^{\dagger})^{-1}$ and $P$ the weight of
    \cref{ctds:ex:lognorm-saddle-pinv:weight}, every $z = (x, \lambda)$ satisfies
    \[ \langle P z, z \rangle = \|x\|^2 + 2 \tau \zeta \langle x, A^{+} \lambda \rangle
      + \tau \|\lambda\|^2. \] -/)
  (proof := /-- Expand the blocks; the two off-diagonal terms are
    $\tau \zeta \langle A^{+} \lambda, x \rangle$ and
    $\tau \zeta \langle (A^{+})^{\dagger} x, \lambda \rangle = \tau \zeta \langle x, A^{+} \lambda
    \rangle$. -/)]
theorem inner_saddleWeight_apply_self (ζ : ℝ) (z : WithLp 2 (X × Λ)) :
    ⟪saddleWeight τ ζ A z, z⟫ = ‖z.fst‖ ^ 2 +
      2 * (τ * ζ) * ⟪z.fst, (adjoint A ∘L Ring.inverse (A ∘L adjoint A)) z.snd⟫ +
      τ * ‖z.snd‖ ^ 2 := by
  simp only [saddleWeight, fromBlocks_apply, WithLp.prod_inner_apply, WithLp.ofLp_fst,
    WithLp.ofLp_snd, one_apply_eq_self, smul_apply, inner_add_left, inner_smul_left,
    adjoint_inner_left, real_inner_self_eq_norm_sq, conj_trivial]
  rw [real_inner_comm z.fst]
  ring

omit [CompleteSpace X] [CompleteSpace Λ] in
/-- The quadratic form of the base weight: `⟪P₀ (x, λ), (x, λ)⟫ = ‖x‖² + τ ‖λ‖²`. -/
private lemma inner_baseWeight_apply_self (z : WithLp 2 (X × Λ)) :
    ⟪baseWeight τ z, z⟫ = ‖z.fst‖ ^ 2 + τ * ‖z.snd‖ ^ 2 := by
  simp [baseWeight, WithLp.prod_inner_apply, real_inner_smul_left]

/-- The saddle weight is self-adjoint. -/
private lemma isSelfAdjoint_saddleWeight (ζ : ℝ) : IsSelfAdjoint (saddleWeight τ ζ A) := by
  rw [IsSelfAdjoint, star_eq_adjoint, saddleWeight, adjoint_fromBlocks,
    ← star_eq_adjoint (1 : X →L[ℝ] X), star_one]
  simp only [map_smulₛₗ, adjoint_comp, adjoint_adjoint, conj_trivial]
  rw [← star_eq_adjoint (1 : Λ →L[ℝ] Λ), star_one]

/-- **`A A†` is invertible** when `a_min I ⪯ A A†` with `a_min > 0`, in finite dimension. -/
@[blueprint "lem:primalDual-isUnit-comp-adjoint"
  (title := "A uniformly positive Gram operator is invertible")
  (latexEnv := "lemma")
  (statement := /-- Let $\Lambda$ be finite-dimensional, $a_{\min} > 0$ and $A : X \to \Lambda$
    bounded linear with $a_{\min} I \preceq A A^{\dagger}$.  Then $A A^{\dagger}$ is
    invertible. -/)
  (proof := /-- If $A A^{\dagger} m = 0$, then
    $a_{\min} \|m\|^2 \le \langle A A^{\dagger} m, m \rangle = 0$, so $m = 0$: $A A^{\dagger}$ is
    injective, hence bijective on the finite-dimensional space $\Lambda$. -/)]
theorem isUnit_comp_adjoint [FiniteDimensional ℝ Λ] {a_min : ℝ}
    (ha_min : 0 < a_min)
    (hA : a_min • (1 : Λ →L[ℝ] Λ) ≤ A ∘L adjoint A) :
    IsUnit (A ∘L adjoint A) := by
  -- `A A†` is injective: `A A† m = 0` gives `a_min ‖m‖² ≤ ⟪A A† m, m⟫ = 0`
  have hinj : Function.Injective (A ∘L adjoint A) := by
    refine (injective_iff_map_eq_zero _).2 fun m hm => ?_
    have h := (le_def.1 hA).inner_nonneg_left m
    rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, real_inner_smul_left, hm,
      inner_zero_left, real_inner_self_eq_norm_sq, zero_sub, neg_nonneg] at h
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (by nlinarith [sq_nonneg ‖m‖]) (sq_nonneg _)))
  exact ContinuousLinearMap.isUnit_iff_bijective.2
    ⟨hinj, (LinearMap.injective_iff_surjective (f := ((A ∘L adjoint A) : Λ →ₗ[ℝ] Λ))).1 hinj⟩

/-- **The pseudoinverse is a right inverse**: `A (A⁺ λ) = λ` for `A⁺ = A† (A A†)⁻¹`, when
`a_min I ⪯ A A†` with `a_min > 0`, in finite dimension. -/
@[blueprint "lem:primalDual-apply-pinv-apply"
  (title := "The pseudoinverse is a right inverse")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of \cref{lem:primalDual-isUnit-comp-adjoint},
    $A^{+} = A^{\dagger} (A A^{\dagger})^{-1}$ satisfies $A A^{+} \lambda = \lambda$ for every
    $\lambda \in \Lambda$. -/)
  (proof := /-- $A A^{+} = (A A^{\dagger}) (A A^{\dagger})^{-1} = I$, $A A^{\dagger}$ being
    invertible (\cref{lem:primalDual-isUnit-comp-adjoint}). -/)]
theorem apply_pinv_apply [FiniteDimensional ℝ Λ] {a_min : ℝ}
    (ha_min : 0 < a_min)
    (hA : a_min • (1 : Λ →L[ℝ] Λ) ≤ A ∘L adjoint A)
    (lam : Λ) :
    A ((adjoint A ∘L Ring.inverse (A ∘L adjoint A)) lam) = lam := by
  change ((A ∘L adjoint A) * Ring.inverse (A ∘L adjoint A)) lam = lam
  rw [Ring.mul_inverse_cancel _ (isUnit_comp_adjoint ha_min hA), one_apply_eq_self]

/-- **The pseudoinverse is bounded by `a_min^{-1/2}`**: `a_min ‖A⁺ λ‖² ≤ ‖λ‖²` for
`A⁺ = A† (A A†)⁻¹`, when `a_min I ⪯ A A†`, `a_min > 0`, in finite dimension. -/
@[blueprint "lem:primalDual-mul-norm-pinv-apply-sq-le"
  (title := "Norm bound for the pseudoinverse")
  (latexEnv := "lemma")
  (statement := /-- Let $\Lambda$ be finite-dimensional, $a_{\min} > 0$ and $A : X \to \Lambda$
    bounded linear with $a_{\min} I \preceq A A^{\dagger}$.  Then $A A^{\dagger}$ is invertible
    and $A^{+} = A^{\dagger} (A A^{\dagger})^{-1}$ satisfies
    $a_{\min} \|A^{+} \lambda\|^2 \le \|\lambda\|^2$ for all $\lambda \in \Lambda$. -/)
  (proof := /-- $A A^{\dagger} \succeq a_{\min} I$ is injective, hence invertible (finite
    dimension).  For $\lambda \in \Lambda$ let $m = (A A^{\dagger})^{-1} \lambda$; then
    $\|A^{+} \lambda\|^2 = \langle A A^{\dagger} m, m \rangle = \langle \lambda, m \rangle$ and
    $a_{\min} \|m\|^2 \le \langle A A^{\dagger} m, m \rangle = \langle \lambda, m \rangle
    \le \|\lambda\| \|m\|$, so $a_{\min} \|m\| \le \|\lambda\|$ and
    $a_{\min} \|A^{+} \lambda\|^2 = a_{\min} \langle \lambda, m \rangle
    \le a_{\min} \|\lambda\| \|m\| \le \|\lambda\|^2$. -/)]
theorem mul_norm_pinv_apply_sq_le [FiniteDimensional ℝ Λ] {a_min : ℝ}
    (ha_min : 0 < a_min)
    (hA : a_min • (1 : Λ →L[ℝ] Λ) ≤ A ∘L adjoint A)
    (lam : Λ) :
    a_min * ‖(adjoint A ∘L Ring.inverse (A ∘L adjoint A)) lam‖ ^ 2 ≤ ‖lam‖ ^ 2 := by
  -- with `m = (A A†)⁻¹ λ`: `‖A⁺ λ‖² = ⟪λ, m⟫` and `a_min ‖m‖² ≤ ⟪λ, m⟫ ≤ ‖λ‖ ‖m‖`
  set m := Ring.inverse (A ∘L adjoint A) lam
  have hm : (A ∘L adjoint A) m = lam := apply_pinv_apply ha_min hA lam
  have hsq : ‖(adjoint A ∘L Ring.inverse (A ∘L adjoint A)) lam‖ ^ 2 = ⟪lam, m⟫ := by
    rw [comp_apply, ← real_inner_self_eq_norm_sq, adjoint_inner_left, real_inner_comm]
    exact congrArg (fun y => ⟪y, m⟫) hm
  have h1 := (le_def.1 hA).inner_nonneg_left m
  rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, sub_nonneg, hm] at h1
  have h2 := real_inner_le_norm lam m
  rw [hsq]
  nlinarith [sq_nonneg (‖lam‖ - a_min * ‖m‖), mul_le_mul_of_nonneg_left h2 ha_min.le,
    mul_le_mul_of_nonneg_left h1 ha_min.le, norm_nonneg m, norm_nonneg lam]

/-- **Weight sandwich from a small coupling, lower bound**: for `τ > 0`, `a_min > 0`,
`a_min I ⪯ A A†` and `4 τ ζ² ≤ a_min`, the weight `P` satisfies `½ diag(I, τ I) ⪯ P`. -/
@[blueprint "lem:primalDual-smul-baseWeight-le-saddleWeight-of-sq-le"
  (title := "Saddle weight with a small coupling: lower Loewner bound")
  (latexEnv := "lemma")
  (statement := /-- Let $\Lambda$ be finite-dimensional, $\tau > 0$, $a_{\min} > 0$,
    $A : X \to \Lambda$ with $a_{\min} I \preceq A A^{\dagger}$, and $\zeta \in \mathbb{R}$ with
    $4 \tau \zeta^2 \le a_{\min}$.  The weight $P$ of \cref{ctds:ex:lognorm-saddle-pinv:weight}
    satisfies $\frac12 P_0 \preceq P$, with $P_0 = \operatorname{diag}(I, \tau I)$ the base
    weight (\cref{def:primalDual-baseWeight}). -/)
  (proof := /-- By \cref{lem:primalDual-mul-norm-pinv-apply-sq-le},
    $a_{\min} \|A^{+} \lambda\|^2 \le \|\lambda\|^2$.  For $z = (x, \lambda)$,
    $\langle (P - \frac12 P_0) z, z \rangle = \frac12 \|x\|^2
    + 2 \tau \zeta \langle x, A^{+} \lambda \rangle + \frac{\tau}{2} \|\lambda\|^2$, and
    Young's inequality $0 \le \frac12 \|x + 2 \tau \zeta A^{+} \lambda\|^2$ gives
    $-2 \tau \zeta \langle x, A^{+} \lambda \rangle \le \frac12 \|x\|^2
    + 2 \tau^2 \zeta^2 \|A^{+} \lambda\|^2 \le \frac12 \|x\|^2
    + \frac{\tau}{2} \|\lambda\|^2$, using $4 \tau \zeta^2 \le a_{\min}$.  Both sides are
    self-adjoint, so the quadratic-form bound is the Loewner inequality. -/)]
theorem smul_baseWeight_le_saddleWeight_of_sq_le [FiniteDimensional ℝ Λ] {a_min ζ : ℝ}
    (hτ : 0 < τ)
    (ha_min : 0 < a_min)
    (hA : a_min • (1 : Λ →L[ℝ] Λ) ≤ A ∘L adjoint A)
    (hζ : 4 * τ * ζ ^ 2 ≤ a_min) :
    (1 / 2 : ℝ) • baseWeight τ ≤ saddleWeight τ ζ A := by
  have hP₀ := (nonneg_iff_isPositive.1 (isStrictlyPositive_baseWeight (X := X) (Λ := Λ)
    hτ).nonneg).isSelfAdjoint
  refine le_def.2 ((isPositive_iff' _).2 ⟨(isSelfAdjoint_saddleWeight ζ).sub
    ((IsSelfAdjoint.all _).smul hP₀), fun z => ?_⟩)
  set K := adjoint A ∘L Ring.inverse (A ∘L adjoint A)
  -- Young: `0 ≤ ‖x + 2 τ ζ A⁺ λ‖²`, and `4 τ ζ² ‖A⁺ λ‖² ≤ a_min ‖A⁺ λ‖² ≤ ‖λ‖²`
  have hY := norm_add_sq_real z.fst ((2 * τ * ζ) • K z.snd)
  rw [inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hY
  have hK := mul_norm_pinv_apply_sq_le ha_min hA z.snd
  rw [sub_apply, smul_apply, inner_sub_left, real_inner_smul_left, inner_saddleWeight_apply_self,
    inner_baseWeight_apply_self]
  nlinarith [sq_nonneg ‖z.fst + (2 * τ * ζ) • K z.snd‖, mul_le_mul_of_nonneg_left hK hτ.le,
    mul_le_mul_of_nonneg_left hζ (mul_nonneg hτ.le (sq_nonneg ‖K z.snd‖))]

/-- **Weight sandwich from a small coupling, upper bound**: under the hypotheses of
`smul_baseWeight_le_saddleWeight_of_sq_le`, `P ⪯ 3/2 diag(I, τ I)`. -/
@[blueprint "lem:primalDual-saddleWeight-le-smul-baseWeight-of-sq-le"
  (title := "Saddle weight with a small coupling: upper Loewner bound")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of
    \cref{lem:primalDual-smul-baseWeight-le-saddleWeight-of-sq-le},
    $P \preceq \frac32 P_0$, with $P_0 = \operatorname{diag}(I, \tau I)$. -/)
  (proof := /-- As in \cref{lem:primalDual-smul-baseWeight-le-saddleWeight-of-sq-le}:
    $\langle (\frac32 P_0 - P) z, z \rangle = \frac12 \|x\|^2
    - 2 \tau \zeta \langle x, A^{+} \lambda \rangle + \frac{\tau}{2} \|\lambda\|^2 \ge 0$ by the
    same bound on $A^{+}$ and Young's inequality
    $0 \le \frac12 \|x - 2 \tau \zeta A^{+} \lambda\|^2$. -/)]
theorem saddleWeight_le_smul_baseWeight_of_sq_le [FiniteDimensional ℝ Λ] {a_min ζ : ℝ}
    (hτ : 0 < τ)
    (ha_min : 0 < a_min)
    (hA : a_min • (1 : Λ →L[ℝ] Λ) ≤ A ∘L adjoint A)
    (hζ : 4 * τ * ζ ^ 2 ≤ a_min) :
    saddleWeight τ ζ A ≤ (3 / 2 : ℝ) • baseWeight τ := by
  have hP₀ := (nonneg_iff_isPositive.1 (isStrictlyPositive_baseWeight (X := X) (Λ := Λ)
    hτ).nonneg).isSelfAdjoint
  refine le_def.2 ((isPositive_iff' _).2 ⟨((IsSelfAdjoint.all _).smul hP₀).sub
    (isSelfAdjoint_saddleWeight ζ), fun z => ?_⟩)
  set K := adjoint A ∘L Ring.inverse (A ∘L adjoint A)
  -- Young: `0 ≤ ‖x - 2 τ ζ A⁺ λ‖²`, and `4 τ ζ² ‖A⁺ λ‖² ≤ a_min ‖A⁺ λ‖² ≤ ‖λ‖²`
  have hY := norm_sub_sq_real z.fst ((2 * τ * ζ) • K z.snd)
  rw [inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hY
  have hK := mul_norm_pinv_apply_sq_le ha_min hA z.snd
  rw [sub_apply, smul_apply, inner_sub_left, real_inner_smul_left, inner_saddleWeight_apply_self,
    inner_baseWeight_apply_self]
  nlinarith [sq_nonneg ‖z.fst - (2 * τ * ζ) • K z.snd‖, mul_le_mul_of_nonneg_left hK hτ.le,
    mul_le_mul_of_nonneg_left hζ (mul_nonneg hτ.le (sq_nonneg ‖K z.snd‖))]

/-- The coupling `ζ = 2 b_min a_min / (τ b_min b_max + 4 a_min)` satisfies `4 τ ζ² ≤ a_min`:
`(τ b_min b_max + 4 a_min)² ≥ 16 τ b_min b_max a_min ≥ 16 τ b_min² a_min`. -/
private lemma four_mul_sq_saddleCoupling_le {b_min b_max a_min : ℝ}
    (hτ : 0 < τ)
    (hb_min : 0 < b_min)
    (hb : b_min ≤ b_max)
    (ha_min : 0 < a_min) :
    4 * τ * (2 * b_min * a_min / (τ * b_min * b_max + 4 * a_min)) ^ 2 ≤ a_min := by
  have hb_max : 0 < b_max := hb_min.trans_le hb
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg ha_min.le (sq_nonneg (τ * b_min * b_max - 4 * a_min)),
    mul_nonneg (by positivity : (0 : ℝ) ≤ 16 * τ * b_min * a_min ^ 2) (sub_nonneg.2 hb)]

/-- **Weight sandwich, lower bound**: for `τ > 0`, `0 < b_min ≤ b_max`, `a_min > 0` and
`a_min I ⪯ A A†`, the weight `P` with `ζ = 2 b_min a_min / (τ b_min b_max + 4 a_min)` satisfies
`½ diag(I, τ I) ⪯ P`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E8.8 (i). -/
@[blueprint "ctds:ex:lognorm-saddle-pinv:i:lower"
  (title := "Saddle weight: lower Loewner bound")
  (statement := /-- Let $\Lambda$ be finite-dimensional, $\tau > 0$,
    $0 < b_{\min} \le b_{\max}$, $a_{\min} > 0$ and $A : X \to \Lambda$ with
    $a_{\min} I \preceq A A^{\dagger}$.  With
    \[ \zeta = \frac{2 b_{\min} a_{\min}}{\tau b_{\min} b_{\max} + 4 a_{\min}}, \]
    the weight $P$ of \cref{ctds:ex:lognorm-saddle-pinv:weight} satisfies
    $\frac12 P_0 \preceq P$, with $P_0 = \operatorname{diag}(I, \tau I)$ the base weight
    (\cref{def:primalDual-baseWeight}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E8.8~(i). -/)
  (proof := /-- By \cref{lem:primalDual-smul-baseWeight-le-saddleWeight-of-sq-le} it remains
    that $4 \tau \zeta^2 \le a_{\min}$, that is,
    $16 \tau b_{\min}^2 a_{\min} \le (\tau b_{\min} b_{\max} + 4 a_{\min})^2$, which follows from
    $(\tau b_{\min} b_{\max} + 4 a_{\min})^2 \ge 16 \tau b_{\min} b_{\max} a_{\min}$ (AM--GM) and
    $b_{\max} \ge b_{\min}$. -/)]
theorem smul_baseWeight_le_saddleWeight [FiniteDimensional ℝ Λ]
    {b_min b_max a_min : ℝ}
    (hτ : 0 < τ)
    (hb_min : 0 < b_min)
    (hb : b_min ≤ b_max)
    (ha_min : 0 < a_min)
    (hA : a_min • (1 : Λ →L[ℝ] Λ) ≤ A ∘L adjoint A) :
    (1 / 2 : ℝ) • baseWeight τ ≤
      saddleWeight τ (2 * b_min * a_min / (τ * b_min * b_max + 4 * a_min)) A :=
  smul_baseWeight_le_saddleWeight_of_sq_le hτ ha_min hA
    (four_mul_sq_saddleCoupling_le hτ hb_min hb ha_min)

/-- **Weight sandwich, upper bound**: under the hypotheses of `smul_baseWeight_le_saddleWeight`,
`P ⪯ 3/2 diag(I, τ I)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E8.8 (i). -/
@[blueprint "ctds:ex:lognorm-saddle-pinv:i:upper"
  (title := "Saddle weight: upper Loewner bound")
  (statement := /-- Under the hypotheses of \cref{ctds:ex:lognorm-saddle-pinv:i:lower},
    $P \preceq \frac32 P_0$, with $P_0 = \operatorname{diag}(I, \tau I)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E8.8~(i). -/)
  (proof := /-- \cref{lem:primalDual-saddleWeight-le-smul-baseWeight-of-sq-le}, with
    $4 \tau \zeta^2 \le a_{\min}$ as in \cref{ctds:ex:lognorm-saddle-pinv:i:lower}. -/)]
theorem saddleWeight_le_smul_baseWeight [FiniteDimensional ℝ Λ]
    {b_min b_max a_min : ℝ}
    (hτ : 0 < τ)
    (hb_min : 0 < b_min)
    (hb : b_min ≤ b_max)
    (ha_min : 0 < a_min)
    (hA : a_min • (1 : Λ →L[ℝ] Λ) ≤ A ∘L adjoint A) :
    saddleWeight τ (2 * b_min * a_min / (τ * b_min * b_max + 4 * a_min)) A ≤
      (3 / 2 : ℝ) • baseWeight τ :=
  saddleWeight_le_smul_baseWeight_of_sq_le hτ ha_min hA
    (four_mul_sq_saddleCoupling_le hτ hb_min hb ha_min)

/-- **The saddle weight is strictly positive**: under the hypotheses of
`smul_baseWeight_le_saddleWeight`, `P ≻ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E8.8 (i). -/
@[blueprint "ctds:ex:lognorm-saddle-pinv:i"
  (title := "The saddle weight is positive definite")
  (statement := /-- Under the hypotheses of \cref{ctds:ex:lognorm-saddle-pinv:i:lower}, the weight
    $P$ is strictly positive: $P \succeq 0$ and $P$ is invertible.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E8.8~(i). -/)
  (proof := /-- $P \succeq \frac12 P_0$ (\cref{ctds:ex:lognorm-saddle-pinv:i:lower}) and $P_0$ is
    strictly positive (\cref{lem:primalDual-isStrictlyPositive-baseWeight}), so $P \succeq 0$.
    If $P z = 0$, then $\langle P_0 z, z \rangle \le 2 \langle P z, z \rangle = 0$, so
    $\|z\|_0 = 0$ and $z = 0$ (\cref{def:vectorNorm-weightedInner}): $P$ is injective, hence
    invertible on the finite-dimensional space $X \times \Lambda$. -/)]
theorem isStrictlyPositive_saddleWeight [FiniteDimensional ℝ X] [FiniteDimensional ℝ Λ]
    {b_min b_max a_min : ℝ}
    (hτ : 0 < τ)
    (hb_min : 0 < b_min)
    (hb : b_min ≤ b_max)
    (ha_min : 0 < a_min)
    (hA : a_min • (1 : Λ →L[ℝ] Λ) ≤ A ∘L adjoint A) :
    IsStrictlyPositive
      (saddleWeight τ (2 * b_min * a_min / (τ * b_min * b_max + 4 * a_min)) A) := by
  set P := saddleWeight τ (2 * b_min * a_min / (τ * b_min * b_max + 4 * a_min)) A
  have hlow : (1 / 2 : ℝ) • baseWeight τ ≤ P :=
    smul_baseWeight_le_saddleWeight hτ hb_min hb ha_min hA
  have hP₀ := isStrictlyPositive_baseWeight (X := X) (Λ := Λ) hτ
  -- `P ⪰ ½ P₀ ⪰ 0`
  refine ⟨(smul_nonneg (by norm_num) hP₀.nonneg).trans hlow, isUnit_iff_bijective.2 ?_⟩
  -- `P` is injective: `P z = 0` gives `⟪P₀ z, z⟫ ≤ 2 ⟪P z, z⟫ = 0`, so `‖z‖₀ = 0`
  have hinj : Function.Injective P := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    have h := (le_def.1 hlow).inner_nonneg_left z
    rw [sub_apply, smul_apply, inner_sub_left, real_inner_smul_left, hz, inner_zero_left] at h
    refine (weightedInner hP₀).eq_zero_of_map_eq_zero' z ?_
    change √⟪baseWeight τ z, z⟫ = 0
    exact Real.sqrt_eq_zero'.2 (by linarith)
  -- and invertible in finite dimension
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (P : WithLp 2 (X × Λ) →ₗ[ℝ] WithLp 2 (X × Λ)))).1 hinj⟩

/-- **`A⁺ A` is bounded by the identity in the quadratic form**: `⟪A⁺ A x, x⟫ ≤ ‖x‖²` for
`A⁺ = A† (A A†)⁻¹`, when `a_min I ⪯ A A†` with `a_min > 0`, in finite dimension. -/
@[blueprint "lem:primalDual-inner-pinv-apply-apply-le"
  (title := "The projection onto the row space is bounded by the identity")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of \cref{lem:primalDual-isUnit-comp-adjoint},
    $A^{+} = A^{\dagger} (A A^{\dagger})^{-1}$ satisfies
    $\langle A^{+} A x, x \rangle \le \|x\|^2$ for every $x \in X$. -/)
  (proof := /-- Let $y = A^{+} A x$ and $m = (A A^{\dagger})^{-1} A x$.  Since $A A^{+} = I$
    (\cref{lem:primalDual-apply-pinv-apply}),
    $\|y\|^2 = \langle m, A A^{\dagger} m \rangle = \langle m, A x \rangle
    = \langle y, x \rangle \le \|y\| \|x\|$, so $\|y\| \le \|x\|$ and
    $\langle y, x \rangle = \|y\|^2 \le \|x\|^2$. -/)]
theorem inner_pinv_apply_apply_le [FiniteDimensional ℝ Λ] {a_min : ℝ}
    (ha_min : 0 < a_min)
    (hA : a_min • (1 : Λ →L[ℝ] Λ) ≤ A ∘L adjoint A)
    (x : X) :
    ⟪(adjoint A ∘L Ring.inverse (A ∘L adjoint A)) (A x), x⟫ ≤ ‖x‖ ^ 2 := by
  -- `y = A⁺ A x` has `‖y‖² = ⟪(A A†)⁻¹ A x, A A⁺ A x⟫ = ⟪y, x⟫ ≤ ‖y‖ ‖x‖`
  set y := (adjoint A ∘L Ring.inverse (A ∘L adjoint A)) (A x)
  have hy : ‖y‖ ^ 2 = ⟪y, x⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪adjoint A (Ring.inverse (A ∘L adjoint A) (A x)),
      adjoint A (Ring.inverse (A ∘L adjoint A) (A x))⟫ =
      ⟪adjoint A (Ring.inverse (A ∘L adjoint A) (A x)), x⟫
    rw [adjoint_inner_left, adjoint_inner_left,
      show A (adjoint A (Ring.inverse (A ∘L adjoint A) (A x))) = A x from
        apply_pinv_apply ha_min hA (A x)]
  have h := real_inner_le_norm y x
  rw [← hy] at h ⊢
  nlinarith [norm_nonneg y, norm_nonneg x]

/-- **Uniform contractivity of the saddle operators**: under the hypotheses of
`smul_baseWeight_le_saddleWeight`, for every `B` with `b_min I ⪯ B ⪯ b_max I`, the saddle
operator `S` and the common weight `P` satisfy `S† P + P S ⪯ -2c P` with
`c = b_min a_min / (τ b_min b_max + 2 a_min)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E8.8 (ii). -/
@[blueprint "ctds:ex:lognorm-saddle-pinv:ii"
  (title := "Uniform contractivity of the saddle matrices")
  (statement := /-- Under the hypotheses of \cref{ctds:ex:lognorm-saddle-pinv:i:lower}, let
    $B : X \to X$ be linear with $b_{\min} I \preceq B \preceq b_{\max} I$ (so $B$ is
    self-adjoint), $\mathcal{S}$ the saddle matrix
    (\cref{ctds:ex:lognorm-saddle-pinv:saddle-matrix}) and $P$ the weight
    (\cref{ctds:ex:lognorm-saddle-pinv:weight}).  With
    \[ c = \frac{b_{\min} a_{\min}}{\tau b_{\min} b_{\max} + 2 a_{\min}}
      = \Bigl(\frac{2}{b_{\min}} + \frac{\tau b_{\max}}{a_{\min}}\Bigr)^{-1}, \]
    the contractivity LMI holds:
    \[ \mathcal{S}^{\dagger} P + P \mathcal{S} \preceq -2 c P, \]
    equivalently $\mu_{P}(\mathcal{S}) \le -c$ in the norm $\|z\|_P = \langle P z, z
    \rangle^{1/2}$ (\cref{thm:logNorm-weightedInner-le-iff-lmi}).  The weight $P$ does not depend
    on $B$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E8.8~(ii). -/)
  (proof := /-- Write $a = a_{\min}$, $K = A^{+}$ and $\zeta$ for the coupling of $P$.  As in
    \cref{lem:primalDual-mul-norm-pinv-apply-sq-le}, $A A^{\dagger}$ is invertible, so
    $A K = I$, and $a \|K \lambda\|^2 \le \|\lambda\|^2$.  Moreover
    $\|K A x\|^2 = \langle (A A^{\dagger})^{-1} A x, A K A x \rangle = \langle K A x, x \rangle$,
    so $\langle K A x, x \rangle \le \|x\|^2$.  Both sides of the LMI are self-adjoint, so it
    suffices to show $\langle P z, \mathcal{S} z \rangle + c \langle P z, z \rangle \le 0$ for
    $z = (x, \lambda)$.  Expanding the blocks, with $A K = I$,
    $\langle P z, \mathcal{S} z \rangle = -\langle B x, x \rangle
    - \tau \zeta \langle B x, K \lambda \rangle - \tau \zeta \|\lambda\|^2
    + \zeta \langle K A x, x \rangle$, so the claim is $Q \ge 0$ for
    \[ Q = \langle B x, x \rangle - \zeta \langle K A x, x \rangle - c \|x\|^2
      + \tau \zeta \langle C x, K \lambda \rangle + \tau (\zeta - c) \|\lambda\|^2, \qquad
      C = B - 2 c I. \]
    The constants satisfy $0 < 2 c < b_{\min}$ and $c < \zeta$, so
    $0 \preceq C \preceq \beta I$ with $\beta = b_{\max} - 2 c > 0$, and
    $\|C x\|^2 \le \beta \langle C x, x \rangle$
    (\cref{lem:continuousLinearMap-norm-apply-sq-le-mul-inner}).  Completing the square in
    $\|K \lambda\|$, with $|\langle C x, K \lambda \rangle| \le \|C x\| \|K \lambda\|$ and
    $\|\lambda\|^2 \ge a \|K \lambda\|^2$, gives
    $4 (\zeta - c) a \bigl(\tau \zeta \langle C x, K \lambda \rangle
    + \tau (\zeta - c) \|\lambda\|^2\bigr) \ge -\tau \zeta^2 \|C x\|^2$.  Hence, with
    $\alpha = 4 (\zeta - c) a - \tau \zeta^2 \beta$ and
    $\gamma = 4 (\zeta - c) a (\zeta + c) - 2 c \tau \zeta^2 \beta$,
    \[ 4 (\zeta - c) a \, Q \ge \alpha \langle B x, x \rangle - \gamma \|x\|^2
      \ge (\alpha b_{\min} - \gamma) \|x\|^2. \]
    With $D = \tau b_{\min} b_{\max}$ one computes
    $\alpha = 8 \tau a^3 b_{\min}^2 (b_{\max} + b_{\min}) / ((D + 4 a)^2 (D + 2 a)) \ge 0$ and
    $\alpha b_{\min} - \gamma = 4 \tau^2 a^3 b_{\min}^4 b_{\max} (b_{\max} + 2 b_{\min})
    / ((D + 4 a)^2 (D + 2 a)^2) \ge 0$, so $Q \ge 0$. -/)]
theorem saddleOperator_lmi [FiniteDimensional ℝ X] [FiniteDimensional ℝ Λ]
    {b_min b_max a_min : ℝ} {B : X →L[ℝ] X}
    (hτ : 0 < τ)
    (hb_min : 0 < b_min)
    (hb : b_min ≤ b_max)
    (ha_min : 0 < a_min)
    (hA : a_min • (1 : Λ →L[ℝ] Λ) ≤ A ∘L adjoint A)
    (hB_min : b_min • (1 : X →L[ℝ] X) ≤ B)
    (hB_max : B ≤ b_max • (1 : X →L[ℝ] X)) :
    adjoint (saddleOperator τ A B) ∘L
          saddleWeight τ (2 * b_min * a_min / (τ * b_min * b_max + 4 * a_min)) A +
        saddleWeight τ (2 * b_min * a_min / (τ * b_min * b_max + 4 * a_min)) A ∘L
          saddleOperator τ A B ≤
      (2 * -(b_min * a_min / (τ * b_min * b_max + 2 * a_min))) •
        saddleWeight τ (2 * b_min * a_min / (τ * b_min * b_max + 4 * a_min)) A := by
  obtain ⟨c, hc⟩ : ∃ c, c = b_min * a_min / (τ * b_min * b_max + 2 * a_min) := ⟨_, rfl⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = 2 * b_min * a_min / (τ * b_min * b_max + 4 * a_min) := ⟨_, rfl⟩
  rw [← hc, ← hζ]
  set P := saddleWeight τ ζ A
  set S := saddleOperator τ A B
  obtain ⟨K, hK⟩ : ∃ K, K = adjoint A ∘L Ring.inverse (A ∘L adjoint A) := ⟨_, rfl⟩
  have hP : IsSelfAdjoint P := isSelfAdjoint_saddleWeight ζ
  refine le_def.2 ((isPositive_iff' _).2 ⟨?_, fun z => ?_⟩)
  · -- both sides are self-adjoint
    have hL : adjoint S ∘L P + P ∘L S = adjoint S ∘L P + star (adjoint S ∘L P) := by
      rw [star_eq_adjoint, adjoint_comp, adjoint_adjoint, hP.adjoint_eq]
    exact ((IsSelfAdjoint.all _).smul hP).sub (hL ▸ IsSelfAdjoint.add_star_self _)
  have hAK : ∀ l, A (K l) = l := hK ▸ apply_pinv_apply ha_min hA
  -- `⟪P z, S z⟫ = -⟪B x, x⟫ - τ ζ ⟪B x, A⁺ λ⟫ - τ ζ ‖λ‖² + ζ ⟪A⁺ A x, x⟫`
  have hPS : ⟪P z, S z⟫ = -⟪B z.fst, z.fst⟫ - τ * ζ * ⟪B z.fst, K z.snd⟫ -
      τ * ζ * ‖z.snd‖ ^ 2 + ζ * ⟪K (A z.fst), z.fst⟫ := by
    simp only [P, S, saddleWeight, saddleOperator, fromBlocks_apply, WithLp.prod_inner_apply,
      one_apply_eq_self, smul_apply, zero_apply, add_zero,
      neg_apply, inner_add_left, inner_add_right, inner_neg_right, inner_smul_left,
      inner_smul_right, conj_trivial, adjoint_inner_left, adjoint_inner_right]
    rw [← hK, map_add, map_smul, hAK, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm (B z.fst) z.fst,
      real_inner_comm (B z.fst) (K z.snd), real_inner_comm (A z.fst) z.snd,
      real_inner_comm z.fst (K (A z.fst))]
    field_simp
    ring
  have hPz := inner_saddleWeight_apply_self (A := A) (τ := τ) ζ z
  rw [← hK] at hPz
  -- the quadratic form: `⟪(-2c P - S† P - P S) z, z⟫ = -2c ⟪P z, z⟫ - 2 ⟪P z, S z⟫`
  rw [sub_apply, smul_apply, add_apply, comp_apply, comp_apply, inner_sub_left, inner_add_left,
    real_inner_smul_left, adjoint_inner_left, ← adjoint_inner_right P (S z) z, hP.adjoint_eq,
    real_inner_comm (P z) (S z), hPS, hPz]
  -- the constants: `D = τ b_min b_max`, `0 < 2c < b_min`, `c < ζ`, and the two combinations
  -- `α = 4 (ζ - c) a_min - τ ζ² (b_max - 2c) ≥ 0`, `α b_min - γ ≥ 0` of the final estimate
  have hb_max : 0 < b_max := hb_min.trans_le hb
  have hD₂ : τ * b_min * b_max + 2 * a_min ≠ 0 := by positivity
  have hD₄ : τ * b_min * b_max + 4 * a_min ≠ 0 := by positivity
  have hc₀ : 0 < c := by rw [hc]; positivity
  have h2c : 0 < b_min - 2 * c := by
    rw [show b_min - 2 * c = b_min * (τ * b_min * b_max) / (τ * b_min * b_max + 2 * a_min) by
      rw [hc]; field_simp; ring]
    positivity
  have hζc : 0 < ζ - c := by
    rw [show ζ - c = b_min * a_min * (τ * b_min * b_max) /
        ((τ * b_min * b_max + 4 * a_min) * (τ * b_min * b_max + 2 * a_min)) by
      rw [hc, hζ]; field_simp; ring]
    positivity
  have hα : 0 ≤ 4 * (ζ - c) * a_min - τ * ζ ^ 2 * (b_max - 2 * c) := by
    rw [show 4 * (ζ - c) * a_min - τ * ζ ^ 2 * (b_max - 2 * c) =
        8 * τ * a_min ^ 3 * b_min ^ 2 * (b_max + b_min) /
          ((τ * b_min * b_max + 4 * a_min) ^ 2 * (τ * b_min * b_max + 2 * a_min)) by
      rw [hc, hζ]; field_simp; ring]
    positivity
  have hγ : 0 ≤ (4 * (ζ - c) * a_min - τ * ζ ^ 2 * (b_max - 2 * c)) * b_min -
      (4 * (ζ - c) * a_min * (ζ + c) - 2 * c * τ * ζ ^ 2 * (b_max - 2 * c)) := by
    rw [show (4 * (ζ - c) * a_min - τ * ζ ^ 2 * (b_max - 2 * c)) * b_min -
        (4 * (ζ - c) * a_min * (ζ + c) - 2 * c * τ * ζ ^ 2 * (b_max - 2 * c)) =
        4 * τ ^ 2 * a_min ^ 3 * b_min ^ 4 * b_max * (b_max + 2 * b_min) /
          ((τ * b_min * b_max + 4 * a_min) ^ 2 * (τ * b_min * b_max + 2 * a_min) ^ 2) by
      rw [hc, hζ]; field_simp; ring]
    positivity
  -- `C = B - 2c I` has `0 ⪯ C ⪯ (b_max - 2c) I`, so `‖C x‖² ≤ (b_max - 2c) ⟪C x, x⟫`
  have hC₀ : 0 ≤ B - (2 * c) • (1 : X →L[ℝ] X) :=
    (smul_nonneg h2c.le zero_le_one).trans (by rw [sub_smul]; exact sub_le_sub_right hB_min _)
  have hCβ : B - (2 * c) • (1 : X →L[ℝ] X) ≤ (b_max - 2 * c) • 1 := by
    rw [sub_smul]; exact sub_le_sub_right hB_max _
  have hy2 := ContinuousLinearMap.norm_apply_sq_le_mul_inner (β := b_max - 2 * c)
    (by linarith) hC₀ hCβ z.fst
  have hyk := neg_le_of_abs_le (abs_real_inner_le_norm
    ((B - (2 * c) • (1 : X →L[ℝ] X)) z.fst) (K z.snd))
  simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, RCLike.re_to_real] at hy2 hyk
  -- `b_min ‖x‖² ≤ ⟪B x, x⟫`, `⟪A⁺ A x, x⟫ ≤ ‖x‖²`, `a_min ‖A⁺ λ‖² ≤ ‖λ‖²`
  have hq := (le_def.1 hB_min).inner_nonneg_left z.fst
  rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, sub_nonneg] at hq
  have hr := inner_pinv_apply_apply_le ha_min hA z.fst
  have hk := mul_norm_pinv_apply_sq_le ha_min hA z.snd
  rw [← hK] at hr hk
  -- Young on the cross term: `τ ζ ⟪C x, A⁺ λ⟫ + τ (ζ - c) ‖λ‖² ≥ -τ ζ² ‖C x‖² / (4 (ζ - c) a_min)`
  have hw : 0 < 4 * (ζ - c) * a_min := mul_pos (mul_pos four_pos hζc) ha_min
  have hζ₀ : 0 < ζ := hc₀.trans (sub_pos.1 hζc)
  have key : 0 ≤ 4 * (ζ - c) * a_min * (⟪B z.fst, z.fst⟫ - ζ * ⟪K (A z.fst), z.fst⟫ -
      c * ‖z.fst‖ ^ 2 + τ * ζ * (⟪B z.fst, K z.snd⟫ - 2 * c * ⟪z.fst, K z.snd⟫) +
      τ * (ζ - c) * ‖z.snd‖ ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hyk (mul_pos (mul_pos hw hτ) hζ₀).le,
      mul_le_mul_of_nonneg_left hk (mul_pos (mul_pos hw hτ) hζc).le,
      mul_nonneg hτ.le (sq_nonneg (2 * (ζ - c) * a_min * ‖K z.snd‖ -
        ζ * ‖B z.fst - (2 * c) • z.fst‖)),
      mul_le_mul_of_nonneg_left hr (mul_pos hw hζ₀).le,
      mul_le_mul_of_nonneg_left hy2 (by positivity : 0 ≤ τ * ζ ^ 2),
      mul_le_mul_of_nonneg_left hq hα, mul_nonneg hγ (sq_nonneg ‖z.fst‖)]
  have := (mul_nonneg_iff_of_pos_left hw).1 key
  linarith

/-! ### Equilibria and the Jacobian -/

/-- **The equilibria of the primal-dual dynamics are the KKT pairs**: for `τ ≠ 0`,
`F_PD(x, λ) = 0` iff `∇E(x) + A† λ = 0` and `A x = b`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 8.3.3,
equation (8.20). -/
@[blueprint "ctds:eq:pd-KKT:equilibria"
  (title := "The primal-dual equilibria are the KKT pairs")
  (latexEnv := "lemma")
  (statement := /-- For $\tau \ne 0$, $(x, \lambda)$ is an equilibrium of the primal-dual
    vector field (\cref{ctds:eq:pd-flow}) if and only if it is a \emph{KKT pair} of
    $\min \mathcal{E}(x)$ subject to $A x = b$:
    \[ \nabla \mathcal{E}(x) + A^{\dagger} \lambda = 0 \quad \text{and} \quad A x = b. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Section~8.3.3,
    equation~(8.20). -/)
  (proof := /-- The two components of $\mathsf{F}_{\mathrm{PD}}(x, \lambda)$ are
    $-(\nabla \mathcal{E}(x) + A^{\dagger} \lambda)$ and $\tau^{-1} (A x - b)$, and
    $\tau^{-1} \ne 0$. -/)]
theorem primalDualField_eq_zero_iff (hτ : τ ≠ 0) (x : X) (lam : Λ) :
    primalDualField E A b τ (WithLp.toLp 2 (x, lam)) = 0 ↔
      ∇ E x + adjoint A lam = 0 ∧ A x = b := by
  rw [primalDualField, WithLp.toLp_eq_zero, Prod.mk_eq_zero, smul_eq_zero_iff_right
    (inv_ne_zero hτ), sub_eq_zero, sub_eq_zero, neg_eq_iff_add_eq_zero]
  rfl

/-- **The Jacobian of the primal-dual vector field is a saddle matrix**: if `∇E` is
differentiable at `x`, then `F_PD` has derivative `S = [[-∇²E(x), -A†], [τ⁻¹ A, 0]]` at
`(x, λ)`. -/
@[blueprint "lem:primalDual-hasFDerivAt-primalDualField"
  (title := "The Jacobian of the primal-dual vector field")
  (latexEnv := "lemma")
  (statement := /-- If $\nabla \mathcal{E}$ is differentiable at $x$, the primal-dual vector
    field (\cref{ctds:eq:pd-flow}) is differentiable at $(x, \lambda)$ with derivative the saddle
    matrix (\cref{ctds:ex:lognorm-saddle-pinv:saddle-matrix}) with
    $B = D \nabla \mathcal{E}(x)$:
    \[ D \mathsf{F}_{\mathrm{PD}}(x, \lambda) = \begin{bmatrix} -D \nabla \mathcal{E}(x) &
      -A^{\dagger} \\ \tau^{-1} A & 0 \end{bmatrix}. \] -/)
  (proof := /-- The field is $w \mapsto \bigl(f(w_1, w_2), g(w_1, w_2)\bigr)$ with
    $f(x, \lambda) = -\nabla \mathcal{E}(x) - A^{\dagger} \lambda$ and
    $g(x, \lambda) = \tau^{-1} (A x - b)$, read on the $\ell^2$ product through the linear
    coordinate maps $w \mapsto w_1$, $w \mapsto w_2$.  By the chain rule, $f$ has derivative
    $(v, w) \mapsto -D \nabla \mathcal{E}(x) v - A^{\dagger} w$ and $g$ has derivative
    $(v, w) \mapsto \tau^{-1} A v$ at $(x, \lambda)$; together they are the saddle matrix
    applied to $(v, w)$. -/)]
theorem hasFDerivAt_primalDualField {x : X}
    (hE : DifferentiableAt ℝ (∇ E) x)
    (lam : Λ) :
    HasFDerivAt (primalDualField E A b τ) (saddleOperator τ A (fderiv ℝ (∇ E) x))
      (WithLp.toLp 2 (x, lam)) := by
  -- the field is `(f, g)` with `f(x, λ) = -∇E(x) - A† λ`, `g(x, λ) = τ⁻¹ (A x - b)`, read on
  -- the `ℓ²` product through the coordinate maps
  set e := WithLp.prodContinuousLinearEquiv 2 ℝ X Λ
  have h₁ : HasFDerivAt (fun w : WithLp 2 (X × Λ) => w.fst)
      (fst ℝ X Λ ∘L (e : WithLp 2 (X × Λ) →L[ℝ] X × Λ)) (WithLp.toLp 2 (x, lam)) :=
    (fst ℝ X Λ ∘L (e : WithLp 2 (X × Λ) →L[ℝ] X × Λ)).hasFDerivAt
  have h₂ : HasFDerivAt (fun w : WithLp 2 (X × Λ) => w.snd)
      (snd ℝ X Λ ∘L (e : WithLp 2 (X × Λ) →L[ℝ] X × Λ)) (WithLp.toLp 2 (x, lam)) :=
    (snd ℝ X Λ ∘L (e : WithLp 2 (X × Λ) →L[ℝ] X × Λ)).hasFDerivAt
  have hf := (hE.hasFDerivAt.comp (WithLp.toLp 2 (x, lam)) h₁).neg.sub
    ((adjoint A).hasFDerivAt.comp (WithLp.toLp 2 (x, lam)) h₂)
  have hg := ((A.hasFDerivAt.comp (WithLp.toLp 2 (x, lam)) h₁).sub_const b).const_smul τ⁻¹
  -- the derivative of `(f, g)` is the saddle matrix
  refine (e.symm.hasFDerivAt.comp (WithLp.toLp 2 (x, lam)) (hf.prodMk hg)).congr_fderiv ?_
  ext w : 1
  simp [saddleOperator, e, sub_eq_add_neg]

/-- If the primal-dual field is differentiable at `z`, then `∇E` is differentiable at `z.fst`:
`∇E(x') = -(F_PD(x', λ)).fst - A† λ`. -/
private lemma differentiableAt_gradient_of_differentiableAt {z : WithLp 2 (X × Λ)}
    (hF : DifferentiableAt ℝ (primalDualField E A b τ) z) :
    DifferentiableAt ℝ (∇ E) z.fst := by
  set e := WithLp.prodContinuousLinearEquiv 2 ℝ X Λ
  have h := (e.differentiableAt.comp z.fst (hF.comp z.fst (e.symm.differentiableAt.comp z.fst
    (differentiableAt_id.prodMk (differentiableAt_const z.snd))))).fst.neg.sub_const
    (adjoint A z.snd)
  convert h using 1
  funext x'
  simp [primalDualField, e]

/-- **The Euclidean log norm of the primal-dual Jacobian is nonnegative**: for nontrivial `Λ`,
`μ₂(DF_PD(z)) ≥ 0` at every `z`, whatever `E`, `A`, `b`, `τ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 8.3.3. -/
@[blueprint "ctds:sec:primal-dual:lognorm-nonneg"
  (title := "The Euclidean log norm of the primal-dual Jacobian is nonnegative")
  (latexEnv := "lemma")
  (statement := /-- Let $\Lambda \ne \{0\}$.  For every $z \in X \times \Lambda$, the log norm
    (\cref{def:logNorm}) of the derivative of the primal-dual vector field
    (\cref{ctds:eq:pd-flow}) in the Euclidean product norm is nonnegative:
    $\mu_2\bigl(D \mathsf{F}_{\mathrm{PD}}(z)\bigr) \ge 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~8.3.3. -/)
  (proof := /-- Let $z = (x, \lambda)$.  If $\nabla \mathcal{E}$ is not differentiable at $x$,
    neither is the field at $z$ (its first component is $-\nabla \mathcal{E}(x) -
    A^{\dagger} \lambda$), so the derivative is $0$ and so is its log norm.  Otherwise the
    derivative $J = D \mathsf{F}_{\mathrm{PD}}(z)$ is the saddle matrix
    (\cref{lem:primalDual-hasFDerivAt-primalDualField}), whose lower right block is $0$: it maps
    $(0, w)$ to $(-A^{\dagger} w, 0)$, so $\langle J (0, w), (0, w) \rangle = 0$.  By
    \cref{thm:logNorm-le-iff-inner-le},
    $0 = \langle J (0, w), (0, w) \rangle \le \mu_2(J) \|w\|^2$, and $\mu_2(J) \ge 0$ taking
    $w \ne 0$. -/)]
theorem logNorm_fderiv_primalDualField_nonneg [Nontrivial Λ] (z : WithLp 2 (X × Λ)) :
    0 ≤ μ (fderiv ℝ (primalDualField E A b τ) z) := by
  -- if `∇E` is not differentiable at `x`, neither is the field, and its derivative is `0`
  by_cases hE : DifferentiableAt ℝ (∇ E) z.fst
  swap
  · rw [fderiv_zero_of_not_differentiableAt fun hF =>
      hE (differentiableAt_gradient_of_differentiableAt hF), logNorm_zero]
  -- otherwise the derivative is the saddle matrix `S`
  have h := hasFDerivAt_primalDualField (A := A) (b := b) (τ := τ) hE z.snd
  rw [show WithLp.toLp 2 (z.fst, z.snd) = z from rfl] at h
  rw [h.fderiv]
  obtain ⟨w, hw⟩ := exists_ne (0 : Λ)
  set S := saddleOperator τ A (fderiv ℝ (∇ E) z.fst)
  -- `S (0, w) = (-A† w, 0)` has zero dual component, so `⟪S (0, w), (0, w)⟫ = 0`
  have h1 := (logNorm_le_iff_inner_le S _).1 le_rfl (WithLp.toLp 2 (0, w))
  rw [show ⟪S (WithLp.toLp 2 (0, w)), WithLp.toLp 2 (0, w)⟫ = 0 by
    simp [S, saddleOperator, WithLp.prod_inner_apply]] at h1
  exact nonneg_of_mul_nonneg_left h1 (pow_pos (norm_pos_iff.2 (by simp [hw])) 2)

/-! ### Convex objective, local curvature at the KKT pair -/

/-- **The primal-dual flow is nonexpansive in `‖·‖₀`**: for convex differentiable `E` and
`τ > 0`, the primal-dual vector field has `osL ≤ 0` in the norm `‖z‖₀ = √⟪diag(I, τ I) z, z⟫`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.14. -/
@[blueprint "ctds:thm:primal-dual-local-curvature:nonexpansive"
  (title := "Primal-dual dynamics: global nonexpansivity")
  (statement := /-- Let $\mathcal{E} : X \to \mathbb{R}$ be differentiable and convex and
    $\tau > 0$, and let $\|z\|_0 = \langle P_0 z, z \rangle^{1/2}$ with
    $P_0 = \operatorname{diag}(I, \tau I)$ the base weight (\cref{def:primalDual-baseWeight},
    \cref{lem:primalDual-isStrictlyPositive-baseWeight}, \cref{def:vectorNorm-weightedInner}).
    The primal-dual vector field
    (\cref{ctds:eq:pd-flow}) is nonexpansive in $\|\cdot\|_0$:
    $\operatorname{osL}_0(\mathsf{F}_{\mathrm{PD}}) \le 0$ on $X \times \Lambda$
    (\cref{def:vectorNorm-oneSidedLipschitz}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.14. -/)
  (proof := /-- By \cref{thm:oneSidedLipschitz-weightedInner-le-iff} it suffices that
    $\langle P_0 (\mathsf{F}_{\mathrm{PD}}(z) - \mathsf{F}_{\mathrm{PD}}(z')), z - z' \rangle
    \le 0$.
    With $z - z' = (u, w)$ this is
    $-\langle \nabla \mathcal{E}(x) - \nabla \mathcal{E}(x'), u \rangle
    - \langle A^{\dagger} w, u \rangle + \tau \tau^{-1} \langle A u, w \rangle
    = -\langle \nabla \mathcal{E}(x) - \nabla \mathcal{E}(x'), u \rangle$, which is
    $\le 0$ because the gradient of a convex differentiable function is monotone
    (\cref{ctds:lemma:convexity+Demidovich:C1-iff-C4} with $\nu = 0$). -/)]
theorem oneSidedLipschitz_baseWeight_le_zero
    (hτ : 0 < τ)
    (hE : Differentiable ℝ E)
    (hconv : ConvexOn ℝ univ E) :
    (weightedInner (isStrictlyPositive_baseWeight (X := X) (Λ := Λ) hτ)).oneSidedLipschitz
      univ (primalDualField E A b τ) ≤ 0 := by
  rw [← EReal.coe_zero, oneSidedLipschitz_weightedInner_le_iff]
  intro z _ z' _
  -- the gradient of a convex function is monotone
  have h := (strongConvexOn_iff_mul_norm_sub_sq_le_inner_gradient_sub convex_univ
    fun x _ => hE x).1 (strongConvexOn_zero.2 hconv) z.fst (mem_univ _) z'.fst (mem_univ _)
  -- and the dual cross terms `-⟪A† w, u⟫ + τ τ⁻¹ ⟪A u, w⟫` cancel
  simp only [baseWeight, primalDualField, fromBlocks_apply, WithLp.prod_inner_apply]
  simp [inner_sub_left, inner_sub_right, real_inner_smul_left, adjoint_inner_left, mul_sub,
    ← mul_assoc, mul_inv_cancel₀ hτ.ne'] at h ⊢
  linarith [real_inner_comm (A z.fst) z.snd, real_inner_comm (A z.fst) z'.snd,
    real_inner_comm (A z'.fst) z.snd, real_inner_comm (A z'.fst) z'.snd]

/-- The adjoint of a surjective operator is injective: `A† m = 0` gives
`‖m‖² = ⟪A x, A x⟫ = ⟪x, A† m⟫ = 0` for `A x = m`. -/
private lemma adjoint_injective (hA : Function.Surjective A) :
    Function.Injective (adjoint A) := by
  refine (injective_iff_map_eq_zero _).2 fun m hm => ?_
  obtain ⟨x, rfl⟩ := hA m
  rw [← inner_self_eq_zero (𝕜 := ℝ), ← adjoint_inner_right, hm, inner_zero_right]

/-- The primal part of a KKT pair of a convex differentiable `E` minimizes `E` on the feasible
set: for feasible `y`, `E y ≥ E x + ⟪∇E x, y - x⟫ = E x - ⟪λ, A (y - x)⟫ = E x`. -/
private lemma isMinOn_of_kkt {x : X} {lam : Λ}
    (hE : Differentiable ℝ E)
    (hconv : ConvexOn ℝ univ E)
    (hkkt : ∇ E x + adjoint A lam = 0)
    (hfeas : A x = b) :
    IsMinOn E {y | A y = b} x := by
  refine isMinOn_iff.2 fun y hy => ?_
  have h := (strongConvexOn_iff_add_inner_gradient_add_le convex_univ fun x _ => hE x).1
    (strongConvexOn_zero.2 hconv) x (mem_univ _) y (mem_univ _)
  rw [eq_neg_of_add_eq_zero_left hkkt, inner_neg_left, adjoint_inner_left, map_sub,
    show A y = b from hy, hfeas, sub_self, inner_zero_right] at h
  simpa using h

/-- **The KKT pair is unique**: for convex differentiable `E`, `A` surjective (full row rank),
and a KKT pair `(x⋆, λ⋆)` at which `∇²E(x⋆)` is positive definite, every KKT pair equals
`(x⋆, λ⋆)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.14. -/
@[blueprint "ctds:thm:primal-dual-local-curvature:unique"
  (title := "Primal-dual dynamics: the KKT pair is unique")
  (statement := /-- Let $\mathcal{E} : X \to \mathbb{R}$ be differentiable and convex, $A$
    surjective, and $(x^\star, \lambda^\star)$ a KKT pair
    (\cref{ctds:eq:pd-KKT:equilibria}) with
    $\langle D \nabla \mathcal{E}(x^\star) u, u \rangle > 0$ for every $u \ne 0$.  Then every
    KKT pair $(x, \lambda)$ equals $(x^\star, \lambda^\star)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.14. -/)
  (proof := /-- Let $(x, \lambda)$ be a KKT pair and suppose $v = x - x^\star \ne 0$; then
    $v \in \ker A$, and $\nabla \mathcal{E}$ is differentiable at $x^\star$ (otherwise its
    derivative there is $0$, against the hypothesis at $v$).  Both $x$ and
    $x^\star$ minimize $\mathcal{E}$ on the affine set $\{A y = b\}$: for feasible $y$,
    convexity gives $\mathcal{E}(y) \ge \mathcal{E}(x) + \langle \nabla \mathcal{E}(x), y - x
    \rangle = \mathcal{E}(x) - \langle \lambda, A (y - x) \rangle = \mathcal{E}(x)$
    (\cref{ctds:lemma:convexity+Demidovich:C1-iff-C3} with $\nu = 0$).  So
    $\mathcal{E}(x) = \mathcal{E}(x^\star)$, and for $s \in (0, 1)$ convexity gives
    $\mathcal{E}(x^\star + s v) \le \mathcal{E}(x^\star)$, while $x^\star + t v$ is feasible for
    every $t$: $t \mapsto \mathcal{E}(x^\star + t v)$ is minimal at $s$, so
    $\langle \nabla \mathcal{E}(x^\star + s v), v \rangle = 0$; also
    $\langle \nabla \mathcal{E}(x^\star), v \rangle = -\langle \lambda^\star, A v \rangle = 0$.
    The slopes $\langle (\nabla \mathcal{E}(x^\star + s v) - \nabla \mathcal{E}(x^\star)) / s,
    v \rangle$ thus vanish on $(0, 1)$ and tend to
    $\langle D \nabla \mathcal{E}(x^\star) v, v \rangle > 0$ as $s \to 0^{+}$, a contradiction;
    hence $x = x^\star$.  Then $A^{\dagger} (\lambda - \lambda^\star) = 0$, and $A^{\dagger}$ is
    injective because $A$ is surjective, so $\lambda = \lambda^\star$. -/)]
theorem eq_of_kkt {xstar : X} {lamstar : Λ}
    (hE : Differentiable ℝ E)
    (hconv : ConvexOn ℝ univ E)
    (hA : Function.Surjective A)
    (hkkt : ∇ E xstar + adjoint A lamstar = 0)
    (hfeas : A xstar = b)
    (hH : ∀ u ≠ 0, 0 < ⟪fderiv ℝ (∇ E) xstar u, u⟫)
    {x : X} {lam : Λ}
    (hkkt' : ∇ E x + adjoint A lam = 0)
    (hfeas' : A x = b) :
    x = xstar ∧ lam = lamstar := by
  have hx : x = xstar := by
    by_contra hne
    set v := x - xstar
    have hv : v ≠ 0 := sub_ne_zero.2 hne
    -- `∇E` is differentiable at `x⋆`: otherwise `D∇E(x⋆) = 0`, against `hH`
    have hd2 : DifferentiableAt ℝ (∇ E) xstar := by
      by_contra h
      have := hH v hv
      rw [fderiv_zero_of_not_differentiableAt h] at this
      simp at this
    -- both `x` and `x⋆` minimize `E` on the feasible set, which contains the line `x⋆ + t v`
    have hmin := isMinOn_of_kkt hE hconv hkkt hfeas
    have hline : ∀ t : ℝ, A (xstar + t • v) = b := fun t => by simp [v, hfeas, hfeas']
    have hEq : E x = E xstar :=
      le_antisymm (isMinOn_iff.1 (isMinOn_of_kkt hE hconv hkkt' hfeas') xstar hfeas)
        (isMinOn_iff.1 hmin x hfeas')
    -- on `(0, 1)`, `E(x⋆ + s v) ≤ E(x⋆)` by convexity, so `s` minimizes `t ↦ E(x⋆ + t v)` and
    -- `⟪∇E(x⋆ + s v), v⟫ = 0`
    have hzero : ∀ s ∈ Ioo (0 : ℝ) 1, ⟪∇ E (xstar + s • v), v⟫ = 0 := fun s hs => by
      have hle : E (xstar + s • v) ≤ E xstar := by
        have h := hconv.2 (mem_univ xstar) (mem_univ x) (by linarith [hs.2] : 0 ≤ 1 - s)
          hs.1.le (by ring)
        rw [show (1 - s) • xstar + s • x = xstar + s • v by simp only [v]; module, smul_eq_mul,
          smul_eq_mul, hEq] at h
        linarith
      have hloc : IsLocalMin (fun t : ℝ => E (xstar + t • v)) s :=
        Filter.Eventually.of_forall fun t => hle.trans (isMinOn_iff.1 hmin _ (hline t))
      have hderiv := (hE _).hasFDerivAt.comp_hasDerivAt s
        (((hasDerivAt_id s).smul_const v).const_add xstar)
      rw [inner_gradient_left]
      simpa using hloc.hasDerivAt_eq_zero hderiv
    -- the slopes `⟪(∇E(x⋆ + t v) - ∇E(x⋆)) / t, v⟫` vanish on `(0, 1)` and tend to
    -- `⟪D∇E(x⋆) v, v⟫ > 0`
    have hlim := (hd2.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right.inner
      (𝕜 := ℝ) (tendsto_const_nhds (x := v))
    have hzero0 : ⟪∇ E xstar, v⟫ = 0 := by
      rw [eq_neg_of_add_eq_zero_left hkkt, inner_neg_left, adjoint_inner_left]
      simp [v, hfeas, hfeas']
    refine (hH v hv).ne' (tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_))
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    rw [real_inner_smul_left, inner_sub_left, hzero t ht, hzero0, sub_zero, mul_zero]
  -- `A† (λ - λ⋆) = 0`, and `A†` is injective
  subst hx
  refine ⟨rfl, adjoint_injective hA ?_⟩
  rw [← add_right_inj (∇ E x), hkkt, hkkt']

/-- The base-weight quadratic form of a saddle operator: `⟪P₀ S z, z⟫ = -⟪B x, x⟫`, the dual
cross terms cancelling. -/
private lemma inner_baseWeight_saddleOperator_apply_self (hτ : τ ≠ 0) (B : X →L[ℝ] X)
    (z : WithLp 2 (X × Λ)) :
    ⟪baseWeight τ (saddleOperator τ A B z), z⟫ = -⟪B z.fst, z.fst⟫ := by
  simp only [baseWeight, saddleOperator, fromBlocks_apply, WithLp.prod_inner_apply,
    one_apply_eq_self, smul_apply, zero_apply, add_zero, zero_add, neg_apply, WithLp.toLp_fst,
    WithLp.toLp_snd, WithLp.ofLp_fst, WithLp.ofLp_snd, inner_add_left, inner_neg_left,
    real_inner_smul_left, adjoint_inner_left]
  rw [real_inner_comm (A z.fst), mul_inv_cancel_left₀ hτ]
  ring

/-- Solutions of the primal-dual dynamics are forward complete from time `0`, for `E` convex and
`C²`: the field is continuous and nonexpansive in `‖·‖₀`. -/
private lemma isForwardCompleteOn_univ [FiniteDimensional ℝ X] [FiniteDimensional ℝ Λ]
    (hF : ∀ t z, s.F t z () = primalDualField E A b τ z)
    (hτ : 0 < τ)
    (hE : ContDiff ℝ 2 E)
    (hconv : ConvexOn ℝ univ E) :
    s.IsForwardCompleteOn (fun _ => ()) 0 univ := by
  set N := weightedInner (isStrictlyPositive_baseWeight (X := X) (Λ := Λ) hτ)
  let e := WithVectorNorm.continuousLinearEquiv N
  have hFc : Continuous (primalDualField E A b τ) := by
    have hgc : Continuous (∇ E) := (hE.gradient (m := 1) (by norm_num)).continuous
    unfold primalDualField
    fun_prop
  -- the system read on `X × Λ` carrying `‖·‖₀`, where the field is nonexpansive
  let s' : ContinuousSystem (WithVectorNorm N) Unit Unit :=
    ContinuousSystem.timeInvariant
      (fun z _ => WithVectorNorm.of N (primalDualField E A b τ z.vec)) fun _ _ => ()
  have hF' : ∀ t z v, (s'.F t z v).vec = s.F t z.vec v := fun t z _ => (hF t z.vec).symm
  have hosL : ∀ t, osL (s'.vectorField (fun _ => ()) t) ≤ ((0 : ℝ) : EReal) := fun t =>
    (N.oneSidedLipschitz_univ _).symm.trans_le (by
      exact_mod_cast oneSidedLipschitz_baseWeight_le_zero (A := A) (b := b) hτ
        (hE.differentiable (by norm_num)) hconv)
  -- from every state a trajectory on `[0, ∞)`, which extends every segment from that state
  refine (ContinuousSystem.isForwardCompleteOn_withVectorNorm_iff hF' (C := univ)).1 ?_
  intro t₁ x ht₁ hx _
  obtain ⟨y, hy, hy₀⟩ := ContinuousSystem.exists_isTrajectoryOn_Ici_of_oneSidedLipschitz_le
    (s := s') (u := fun _ => ()) (b := fun _ => 0)
    (ContinuousSystem.continuous_uncurry_vectorField_of_timeInvariant (fun _ _ => rfl)
      (e.continuous.comp (hFc.comp e.symm.continuous))).continuousOn
    continuousOn_const (fun t _ => hosL t) le_rfl (x 0)
  exact ⟨y, hy, ContinuousSystem.IsTrajectoryOn.eqOn_of_oneSidedLipschitz_le
    (p := RegularPairing.ofNorm _) (b := fun _ => 0) continuousOn_const (fun r _ => hosL r)
    (hy.mono Icc_subset_Ici_self) hx hy₀⟩

/-- **Local exponential convergence from local curvature**: for `C²` convex `E`, `A`
surjective, `τ > 0` and a KKT pair `z⋆ = (x⋆, λ⋆)` with `∇²E(x⋆)` positive definite, there are a
strictly positive `P`, a rate `c > 0` and a radius `δ > 0` such that, for every sandwich
`a P₀ ⪯ P ⪯ b P₀` with `a > 0` and `κ = √(b/a)`, every trajectory on `[0, ∞)` with
`‖z(0) - z⋆‖₀ ≤ δ` satisfies `‖z(t) - z⋆‖₀ ≤ κ e^{-ct} ‖z(0) - z⋆‖₀`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.14,
equations (8.21) and (8.22). -/
@[blueprint "ctds:thm:primal-dual-local-curvature:local"
  (title := "Primal-dual dynamics: local exponential convergence")
  (statement := /-- Let $X$, $\Lambda$ be finite-dimensional, $\mathcal{E} : X \to \mathbb{R}$
    twice continuously differentiable and convex, $A$ surjective, $\tau > 0$, and
    $z^\star = (x^\star, \lambda^\star)$ a KKT pair (\cref{ctds:eq:pd-KKT:equilibria}) with
    $\langle D \nabla \mathcal{E}(x^\star) u, u \rangle > 0$ for every $u \ne 0$.  Let
    $P_0 = \operatorname{diag}(I, \tau I)$ be the base weight and
    $\|z\|_0 = \langle P_0 z, z \rangle^{1/2}$ (\cref{def:primalDual-baseWeight},
    \cref{lem:primalDual-isStrictlyPositive-baseWeight}, \cref{def:vectorNorm-weightedInner}).
    Then there exist a strictly positive operator $P$, a
    rate $c > 0$ and a radius $\delta > 0$ such that, whenever $a > 0$ and
    $a P_0 \preceq P \preceq b P_0$, with $\kappa = \sqrt{b / a}$, every trajectory $z$ of the
    primal-dual dynamics (\cref{ctds:eq:pd-flow}) on $[0, \infty)$ with
    $\|z(0) - z^\star\|_0 \le \delta$ satisfies
    \[ \|z(t) - z^\star\|_0 \le \kappa e^{-c t} \|z(0) - z^\star\|_0, \qquad t \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~8.14,
    equations~(8.21) and~(8.22). -/)
  (proof := /-- At $z^\star$ the Jacobian is the saddle matrix
    $J_\star = \bigl[\begin{smallmatrix} -H_\star & -A^{\dagger} \\ \tau^{-1} A & 0
    \end{smallmatrix}\bigr]$, $H_\star = D \nabla \mathcal{E}(x^\star)$
    (\cref{lem:primalDual-hasFDerivAt-primalDualField}).  It is Hurwitz
    (\cref{thm:continuousLinearMap-isHurwitz-toMatrix-of-lyapunov-nonpos}, with $P_0$):
    $Q = J_\star^{\dagger} P_0 + P_0 J_\star$ has
    $\langle Q v, v \rangle = 2 \langle P_0 J_\star v, v \rangle = -2 \langle H_\star v_1, v_1
    \rangle \le 0$, the dual cross terms cancelling, and
    if $Q v = 0$ and $Q J_\star v = 0$ for $v = (v_1, w)$, then $\langle H_\star v_1, v_1 \rangle
    = 0$, so $v_1 = 0$; then $J_\star v = (-A^{\dagger} w, 0)$ and
    $\langle H_\star A^{\dagger} w, A^{\dagger} w \rangle = 0$, so $A^{\dagger} w = 0$
    and $w = 0$, $A$ being surjective.  A Lyapunov inequality
    (\cref{thm:continuousLinearMap-exists-isStrictlyPositive-lyapunovRate-of-isHurwitz})
    gives $P$ strictly positive and $c_1 > 0$ with
    $J_\star^{\dagger} P + P J_\star \preceq -2 c_1 P$, and $p I \preceq P$ for some $p > 0$
    (\cref{lem:isStrictlyPositive-exists-pos-smul-le}).  Let
    $\eta = c_1 p / (2 (\|P\| + 1))$.  The Hessian is continuous, so there is $\varepsilon > 0$
    with $\|D \nabla \mathcal{E}(x) - H_\star\| < \eta$ for $\|x - x^\star\| < \varepsilon$.  On
    $U = \{z : \|z - z^\star\|_0 < \varepsilon\}$, open and convex, $\|z_1 - x^\star\| \le
    \|z - z^\star\|_0 < \varepsilon$, and the Jacobian $D \mathsf{F}_{\mathrm{PD}}(z)$ differs
    from $J_\star$ only in the block $-(D \nabla \mathcal{E}(z_1) - H_\star)$, so
    $2 |\langle P w, (D \mathsf{F}_{\mathrm{PD}}(z) - J_\star) w \rangle|
    \le 2 \|P\| \eta \|w\|^2 \le c_1 p \|w\|^2 \le c_1 \langle P w, w \rangle$, which gives
    $D \mathsf{F}_{\mathrm{PD}}(z)^{\dagger} P + P D \mathsf{F}_{\mathrm{PD}}(z) \preceq -c_1 P$:
    with $c = c_1 / 2$, $\operatorname{osL}_P(\mathsf{F}_{\mathrm{PD}}) \le -c$ on $U$
    (\cref{thm:oneSidedLipschitz-weightedInner-le-iff-lmi}).  Let $\delta = \varepsilon / 2$.
    A trajectory with $\|z(0) - z^\star\|_0 \le \delta$ stays in $U$, since
    $\|z(t) - z^\star\|_0$ is nonincreasing by global nonexpansivity
    (\cref{ctds:thm:primal-dual-local-curvature:nonexpansive},
    \cref{ctds:thm:monotonicity:iii:vectorNorm}).  The contraction bound in $\|\cdot\|_P$
    on $U$ (\cref{ctds:thm:main-contractivity-result:i:vectorNorm}) with the constant trajectory
    $z^\star$ gives $\|z(t) - z^\star\|_P \le e^{-c t} \|z(0) - z^\star\|_P$, and the sandwich
    $\sqrt{a} \|\cdot\|_0 \le \|\cdot\|_P \le \sqrt{b} \|\cdot\|_0$
    (\cref{lem:vectorNorm-sqrt-mul-weightedInner-le-of-smul-le},
    \cref{lem:vectorNorm-weightedInner-le-sqrt-mul-of-le-smul}) gives the bound. -/)]
theorem exists_weightedInner_sub_le_mul_exp_mul [FiniteDimensional ℝ X] [FiniteDimensional ℝ Λ]
    {xstar : X} {lamstar : Λ}
    (hF : ∀ t z, s.F t z () = primalDualField E A b τ z)
    (hτ : 0 < τ)
    (hE : ContDiff ℝ 2 E)
    (hconv : ConvexOn ℝ univ E)
    (hA : Function.Surjective A)
    (hkkt : ∇ E xstar + adjoint A lamstar = 0)
    (hfeas : A xstar = b)
    (hH : ∀ u ≠ 0, 0 < ⟪fderiv ℝ (∇ E) xstar u, u⟫) :
    ∃ (P : WithLp 2 (X × Λ) →L[ℝ] WithLp 2 (X × Λ)) (_ : IsStrictlyPositive P),
      ∃ c > 0, ∃ δ > 0, ∀ a b' : ℝ, 0 < a →
        a • baseWeight τ ≤ P → P ≤ b' • baseWeight τ →
        ∀ z : ℝ → WithLp 2 (X × Λ), s.IsTrajectoryOn (fun _ => ()) z (Ici 0) →
          weightedInner (isStrictlyPositive_baseWeight hτ)
              (z 0 - WithLp.toLp 2 (xstar, lamstar)) ≤ δ →
          ∀ t ∈ Ici (0 : ℝ),
            weightedInner (isStrictlyPositive_baseWeight hτ)
                (z t - WithLp.toLp 2 (xstar, lamstar)) ≤
              √(b' / a) * Real.exp (-c * t) *
                weightedInner (isStrictlyPositive_baseWeight hτ)
                  (z 0 - WithLp.toLp 2 (xstar, lamstar)) := by
  set zstar := WithLp.toLp 2 (xstar, lamstar)
  set H := fderiv ℝ (∇ E) xstar
  set J := saddleOperator τ A H
  have hP₀ := isStrictlyPositive_baseWeight (X := X) (Λ := Λ) hτ
  have hP₀pos := nonneg_iff_isPositive.1 hP₀.nonneg
  have hE₁ : ContDiff ℝ 1 (∇ E) := hE.gradient (m := 1) (by norm_num)
  -- `⟪H u, u⟫ ≥ 0`, with equality only at `u = 0`
  have hH0 (u : X) : 0 ≤ ⟪H u, u⟫ := by
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · exact (hH u hu).le
  have hHeq (u : X) (h : ⟪H u, u⟫ = 0) : u = 0 := by
    by_contra hu
    exact (hH u hu).ne' h
  -- `J` is Hurwitz: `Q = J† P₀ + P₀ J` has `⟪Q v, v⟫ = -2 ⟪H v₁, v₁⟫ ≤ 0`, and its kernel
  -- contains no `J`-invariant direction
  have hQ (v : WithLp 2 (X × Λ)) :
      ⟪(adjoint J ∘L baseWeight τ + baseWeight τ ∘L J) v, v⟫ = -2 * ⟪H v.fst, v.fst⟫ := by
    rw [add_apply, comp_apply, comp_apply, inner_add_left, adjoint_inner_left,
      hP₀pos.inner_left_eq_inner_right, real_inner_comm,
      inner_baseWeight_saddleOperator_apply_self hτ.ne']
    ring
  have hQle : adjoint J ∘L baseWeight τ + baseWeight τ ∘L J ≤ 0 := by
    have hL : adjoint J ∘L baseWeight τ + baseWeight τ ∘L J =
        adjoint J ∘L baseWeight τ + star (adjoint J ∘L baseWeight τ) := by
      rw [star_eq_adjoint, adjoint_comp, adjoint_adjoint, hP₀pos.isSelfAdjoint.adjoint_eq]
    refine le_def.2 ((isPositive_iff' _).2 ⟨(IsSelfAdjoint.zero _).sub
      (hL ▸ IsSelfAdjoint.add_star_self _), fun v => ?_⟩)
    rw [zero_sub, neg_apply, inner_neg_left, hQ]
    linarith [hH0 v.fst]
  have hker (v : WithLp 2 (X × Λ))
      (hv : ∀ k : ℕ, (adjoint J ∘L baseWeight τ + baseWeight τ ∘L J) ((J ^ k) v) = 0) :
      v = 0 := by
    have h0 := hQ v
    have h1 := hQ (J v)
    rw [show (adjoint J ∘L baseWeight τ + baseWeight τ ∘L J) v = 0 from hv 0,
      inner_zero_left] at h0
    rw [show (adjoint J ∘L baseWeight τ + baseWeight τ ∘L J) (J v) = 0 from hv 1,
      inner_zero_left] at h1
    -- `Q v = 0` gives `v₁ = 0`; then `(J v)₁ = -A† v₂`, and `Q J v = 0` gives `A† v₂ = 0`
    have hx : v.fst = 0 := hHeq _ (by linarith)
    have hx' : (J v).fst = 0 := hHeq _ (by linarith)
    have hl : v.snd = 0 := adjoint_injective hA (by simpa [J, saddleOperator, hx] using hx')
    calc v = WithLp.toLp 2 (v.fst, v.snd) := rfl
      _ = 0 := by rw [hx, hl]; rfl
  -- a Lyapunov certificate for `J`: `J† P + P J ⪯ -2 c₁ P`, and `p I ⪯ P`
  obtain ⟨P, hP, c₁, hc₁, hlyap⟩ := exists_isStrictlyPositive_lyapunovRate_of_isHurwitz
    (Module.finBasis ℝ _)
    (isHurwitz_toMatrix_of_lyapunov_nonpos (Module.finBasis ℝ _) hP₀ hQle hker)
  have hPpos := nonneg_iff_isPositive.1 hP.nonneg
  obtain ⟨p, hp, hpP⟩ := IsStrictlyPositive.exists_pos_smul_le hP
    (IsSelfAdjoint.one (WithLp 2 (X × Λ) →L[ℝ] WithLp 2 (X × Λ)))
  -- the Hessian is within `η = c₁ p / (2 (‖P‖ + 1))` of `H` on `‖x - x⋆‖ < ε`
  set η := c₁ * p / (2 * (‖P‖ + 1)) with hη_def
  have hη : 0 < η := by positivity
  obtain ⟨ε, hε, hHε⟩ := Metric.continuousAt_iff.1
    ((hE₁.continuous_fderiv one_ne_zero).continuousAt (x := xstar)) η hη
  -- on `U = {z : ‖z - z⋆‖₀ < ε}`, open and convex, `‖z₁ - x⋆‖ ≤ ‖z - z⋆‖₀ < ε`
  set N₀ := weightedInner hP₀
  set U := {z : WithLp 2 (X × Λ) | N₀ (z - zstar) < ε}
  have hfst (w : WithLp 2 (X × Λ)) : ‖w.fst‖ ≤ N₀ w := by
    rw [weightedInner_apply, inner_baseWeight_apply_self]
    exact (le_abs_self _).trans
      (Real.abs_le_sqrt (by nlinarith [mul_nonneg hτ.le (sq_nonneg ‖w.snd‖)]))
  have hUo : IsOpen U := by
    have h := ((WithVectorNorm.continuousLinearEquiv N₀).continuous.comp
      (continuous_id.sub (continuous_const : Continuous fun _ : WithLp 2 (X × Λ) => zstar))).norm
    simp only [Function.comp_def, WithVectorNorm.norm_continuousLinearEquiv] at h
    exact isOpen_lt h continuous_const
  have hUc : Convex ℝ U := N₀.toSeminorm.convex_ball zstar ε
  -- the LMI with rate `c₁ / 2` on `U`: the Jacobian differs from `J` by `‖D∇E(z₁) - H‖ < η`
  have hLMI (z : WithLp 2 (X × Λ)) (hz : z ∈ U) :
      adjoint (saddleOperator τ A (fderiv ℝ (∇ E) z.fst)) ∘L P +
        P ∘L saddleOperator τ A (fderiv ℝ (∇ E) z.fst) ≤ (2 * -(c₁ / 2)) • P := by
    set D := saddleOperator τ A (fderiv ℝ (∇ E) z.fst)
    have hHz : ‖fderiv ℝ (∇ E) z.fst - H‖ < η := by
      rw [← dist_eq_norm]
      exact hHε (by rw [dist_eq_norm]; exact (hfst (z - zstar)).trans_lt hz)
    have hL : adjoint D ∘L P + P ∘L D = adjoint D ∘L P + star (adjoint D ∘L P) := by
      rw [star_eq_adjoint, adjoint_comp, adjoint_adjoint, hPpos.isSelfAdjoint.adjoint_eq]
    refine le_def.2 ((isPositive_iff' _).2 ⟨((IsSelfAdjoint.all _).smul hPpos.isSelfAdjoint).sub
      (hL ▸ IsSelfAdjoint.add_star_self _), fun w => ?_⟩)
    -- `⟪(r P - (T† P + P T)) w, w⟫ = r ⟪P w, w⟫ - 2 ⟪P w, T w⟫`
    have hform (T : WithLp 2 (X × Λ) →L[ℝ] WithLp 2 (X × Λ)) (r : ℝ) :
        ⟪(r • P - (adjoint T ∘L P + P ∘L T)) w, w⟫ = r * ⟪P w, w⟫ - 2 * ⟪P w, T w⟫ := by
      rw [sub_apply, smul_apply, add_apply, comp_apply, comp_apply, inner_sub_left,
        inner_add_left, real_inner_smul_left, adjoint_inner_left,
        hPpos.inner_left_eq_inner_right (T w) w, real_inner_comm (P w) (T w)]
      ring
    have hl := (le_def.1 hlyap).inner_nonneg_left w
    rw [hform] at hl ⊢
    -- `⟪P w, D w⟫ = ⟪P w, J w⟫ - ⟪(P w)₁, (D∇E(z₁) - H) w₁⟫`
    have hDJ : ⟪P w, D w⟫ = ⟪P w, J w⟫ - ⟪(P w).fst, (fderiv ℝ (∇ E) z.fst - H) w.fst⟫ := by
      simp only [D, J, saddleOperator, fromBlocks_apply, WithLp.prod_inner_apply,
        WithLp.ofLp_fst, WithLp.ofLp_snd, neg_apply, sub_apply,
        inner_add_right, inner_neg_right, inner_sub_right]
      ring
    have hbd : |⟪(P w).fst, (fderiv ℝ (∇ E) z.fst - H) w.fst⟫| ≤ ‖P‖ * η * ‖w‖ ^ 2 :=
      calc _ ≤ ‖(P w).fst‖ * ‖(fderiv ℝ (∇ E) z.fst - H) w.fst‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖P‖ * ‖w‖) * (η * ‖w‖) := mul_le_mul ((WithLp.norm_fst_le _ _).trans (P.le_opNorm w))
            (((fderiv ℝ (∇ E) z.fst - H).le_opNorm _).trans
              (mul_le_mul hHz.le (WithLp.norm_fst_le _ _) (norm_nonneg _) hη.le))
            (norm_nonneg _) (by positivity)
        _ = ‖P‖ * η * ‖w‖ ^ 2 := by ring
    have hpw := (le_def.1 hpP).inner_nonneg_left w
    rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, sub_nonneg] at hpw
    have hηP : 2 * ‖P‖ * η ≤ c₁ * p := by
      rw [show 2 * ‖P‖ * η = c₁ * p * (‖P‖ / (‖P‖ + 1)) by rw [hη_def]; field_simp]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    nlinarith [neg_abs_le ⟪(P w).fst, (fderiv ℝ (∇ E) z.fst - H) w.fst⟫,
      mul_le_mul_of_nonneg_right hηP (sq_nonneg ‖w‖), mul_le_mul_of_nonneg_left hpw hc₁.le]
  -- Demidovich in `‖·‖_P`: `osL_P ≤ -c₁ / 2` on `U`, so the system contracts there
  have hcontr := ContinuousSystem.IsContractingOn.of_vectorNorm_oneSidedLipschitz_le (s := s)
    (u := fun _ => ()) (C := U) (.of_forall fun t => by
      rw [ContinuousSystem.vectorField_eq_of_timeInvariant hF]
      exact (oneSidedLipschitz_weightedInner_le_iff_lmi
        (DF := fun z => saddleOperator τ A (fderiv ℝ (∇ E) z.fst)) hP _ hUo hUc
        fun z _ => hasFDerivAt_primalDualField ((hE₁.differentiable one_ne_zero) z.fst)
          z.snd).1 hLMI)
  have hFz : primalDualField E A b τ zstar = 0 :=
    (primalDualField_eq_zero_iff hτ.ne' xstar lamstar).2 ⟨hkkt, hfeas⟩
  have hosL₀ := oneSidedLipschitz_baseWeight_le_zero (A := A) (b := b) hτ
    (hE.differentiable (by norm_num)) hconv
  refine ⟨P, hP, c₁ / 2, by positivity, ε / 2, by positivity,
    fun a b' ha haP hPb z hz hzδ t ht => ?_⟩
  -- the error in `‖·‖₀` does not increase (nonexpansivity), so `z` stays in `U` on `[0, t]`
  have hzt := hz.mono (show Icc 0 t ⊆ Ici 0 from Icc_subset_Ici_self)
  have hdec := hzt.antitoneOn_vectorNorm_sub_of_oneSidedLipschitz_nonpos hF hosL₀ (mem_univ _)
    hFz fun _ _ => mem_univ _
  have hzU : MapsTo z (Icc 0 t) U := fun r hr =>
    (hdec ⟨le_rfl, ht⟩ hr hr.1).trans_lt (hzδ.trans_lt (half_lt_self hε))
  -- contraction in `‖·‖_P` against the constant trajectory at `z⋆`
  have hNP : weightedInner hP (z t - zstar) ≤
      Real.exp (-(c₁ / 2) * t) * weightedInner hP (z 0 - zstar) := by
    rcases (mem_Ici.1 ht).eq_or_lt with h0 | ht₀
    · rw [← h0, mul_zero, Real.exp_zero, one_mul]
    simpa using hcontr 0 t ht₀ z _ (hz.mono Icc_subset_Ici_self)
      (ContinuousSystem.isTrajectoryOn_const fun t => by
        rw [ContinuousSystem.vectorField_eq_of_timeInvariant hF, hFz])
      hzU (fun _ _ => show N₀ (zstar - zstar) < ε by rw [sub_self, map_zero]; exact hε)
      t ⟨ht, le_rfl⟩
  -- the sandwich `√a ‖·‖₀ ≤ ‖·‖_P ≤ √b' ‖·‖₀`
  have h1 := sqrt_mul_weightedInner_le_of_smul_le hP hP₀ haP (z t - zstar)
  have h2 := weightedInner_le_sqrt_mul_of_le_smul hP hP₀ hPb (z 0 - zstar)
  rw [Real.sqrt_div' _ ha.le, div_mul_eq_mul_div, div_mul_eq_mul_div,
    le_div_iff₀ (Real.sqrt_pos.2 ha)]
  calc N₀ (z t - zstar) * √a ≤ weightedInner hP (z t - zstar) := by linarith
    _ ≤ Real.exp (-(c₁ / 2) * t) * weightedInner hP (z 0 - zstar) := hNP
    _ ≤ Real.exp (-(c₁ / 2) * t) * (√b' * N₀ (z 0 - zstar)) := by gcongr
    _ = √b' * Real.exp (-(c₁ / 2) * t) * N₀ (z 0 - zstar) := by ring

/-- **Linear–exponential convergence from local curvature**: for convex `C²` `E` and `τ > 0`,
if a strictly positive `P` with `a P₀ ⪯ P ⪯ b P₀`, `a > 0`, a rate `c > 0` and a radius `δ > 0`
give the local estimate `‖z(t) - z⋆‖₀ ≤ κ e^{-ct} ‖z(0) - z⋆‖₀` of
`exists_weightedInner_sub_le_mul_exp_mul` for trajectories with `‖z(0) - z⋆‖₀ ≤ δ`,
`κ = √(b/a)`, then for every `ϑ ∈ (0, 1)` every trajectory on `[0, ∞)` satisfies
`‖z(t) - z⋆‖₀ ≤ led((t - t_κ)₊; ‖z(0) - z⋆‖₀, δ_ϑ, c)`, with `t_κ = log κ / c` and
`δ_ϑ = δ (1 - ϑ) / log(κ/ϑ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.14,
equation (8.23). -/
@[blueprint "ctds:thm:primal-dual-local-curvature:linear-exponential"
  (title := "Primal-dual dynamics: linear--exponential convergence from local curvature")
  (statement := /-- Let $X$, $\Lambda$ be finite-dimensional with $\Lambda \ne \{0\}$,
    $\mathcal{E} : X \to \mathbb{R}$ twice continuously differentiable and convex, $\tau > 0$,
    $z^\star = (x^\star, \lambda^\star)$, and $P_0$, $\|\cdot\|_0$ as in
    \cref{ctds:thm:primal-dual-local-curvature:local}.  Let $P$ be an operator with
    $a P_0 \preceq P \preceq b P_0$, $a > 0$, $\kappa = \sqrt{b / a}$, and $c, \delta > 0$ such
    that the local estimate holds: every trajectory $y$ of the primal-dual dynamics
    (\cref{ctds:eq:pd-flow}) on $[0, \infty)$ with $\|y(0) - z^\star\|_0 \le \delta$ satisfies
    $\|y(t) - z^\star\|_0 \le \kappa e^{-c t} \|y(0) - z^\star\|_0$ for $t \ge 0$ (as given by
    \cref{ctds:thm:primal-dual-local-curvature:local}).  Then for every
    $\vartheta \in (0, 1)$ every trajectory $z$ on $[0, \infty)$ satisfies
    \[ \|z(t) - z^\star\|_0 \le \operatorname{led}\bigl((t - t_\kappa)_{+};
      \|z(0) - z^\star\|_0, \delta_\vartheta, c\bigr), \qquad t \ge 0, \]
    with $t_\kappa = \log \kappa / c$ and $\delta_\vartheta = \delta (1 - \vartheta) /
    \log(\kappa / \vartheta)$ (\cref{ctds:def:linear-exponential-decay}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~8.14,
    equation~(8.23). -/)
  (proof := /-- The field is nonexpansive in $\|\cdot\|_0$
    (\cref{ctds:thm:primal-dual-local-curvature:nonexpansive}), and the system is forward
    complete: the field is continuous, $\nabla \mathcal{E}$ being $C^1$, and read on
    $X \times \Lambda$ carrying $\|\cdot\|_0$
    (\cref{lem:continuousSystem-isForwardCompleteOn-withVectorNorm-iff}) it has
    $\operatorname{osL} \le 0$, so from every state there is a trajectory on $[0, \infty)$
    (\cref{ctds:thm:osL-well-posedness:iii:exists}) which extends every trajectory segment
    from that state (\cref{ctds:thm:osL-well-posedness:ii:unique}).  Since
    $\Lambda \ne \{0\}$, testing $a P_0 \preceq b P_0$ at $(0, \lambda)$, $\lambda \ne 0$,
    gives $a \tau \|\lambda\|^2 \le b \tau \|\lambda\|^2$, so $a \le b$ and $\kappa \ge 1$.
    Local-to-global linear--exponential convergence in
    $\|\cdot\|_0$ (\cref{ctds:thm:convergence:iii:vectorNorm}, with $C$ the whole space and
    the local estimate as hypothesis) gives the bound. -/)]
theorem weightedInner_sub_le_linearExponentialDecay [FiniteDimensional ℝ X]
    [FiniteDimensional ℝ Λ] [Nontrivial Λ] {xstar : X} {lamstar : Λ}
    {P : WithLp 2 (X × Λ) →L[ℝ] WithLp 2 (X × Λ)} {c δ a b' ϑ : ℝ}
    {z : ℝ → WithLp 2 (X × Λ)}
    (hF : ∀ t z, s.F t z () = primalDualField E A b τ z)
    (hτ : 0 < τ)
    (hE : ContDiff ℝ 2 E)
    (hconv : ConvexOn ℝ univ E)
    (hc : 0 < c)
    (hδ : 0 < δ)
    (ha : 0 < a)
    (haP : a • baseWeight τ ≤ P)
    (hPb : P ≤ b' • baseWeight τ)
    (hlocal : ∀ y : ℝ → WithLp 2 (X × Λ), s.IsTrajectoryOn (fun _ => ()) y (Ici 0) →
      weightedInner (isStrictlyPositive_baseWeight hτ)
          (y 0 - WithLp.toLp 2 (xstar, lamstar)) ≤ δ →
      ∀ t ∈ Ici (0 : ℝ),
        weightedInner (isStrictlyPositive_baseWeight hτ)
            (y t - WithLp.toLp 2 (xstar, lamstar)) ≤
          √(b' / a) * Real.exp (-c * t) *
            weightedInner (isStrictlyPositive_baseWeight hτ)
              (y 0 - WithLp.toLp 2 (xstar, lamstar)))
    (hϑ : ϑ ∈ Ioo (0 : ℝ) 1)
    (hz : s.IsTrajectoryOn (fun _ => ()) z (Ici 0)) :
    ∀ t ∈ Ici (0 : ℝ),
      weightedInner (isStrictlyPositive_baseWeight hτ) (z t - WithLp.toLp 2 (xstar, lamstar)) ≤
        linearExponentialDecay (max (t - Real.log √(b' / a) / c) 0)
          (weightedInner (isStrictlyPositive_baseWeight hτ)
            (z 0 - WithLp.toLp 2 (xstar, lamstar)))
          (δ * (1 - ϑ) / Real.log (√(b' / a) / ϑ)) c := by
  -- `a P₀ ⪯ b' P₀` at `(0, λ)`, `λ ≠ 0`, gives `a ≤ b'`, so `κ = √(b'/a) ≥ 1`
  obtain ⟨l, hl⟩ := exists_ne (0 : Λ)
  have h := (le_def.1 (haP.trans hPb)).inner_nonneg_left (WithLp.toLp 2 ((0 : X), l))
  rw [sub_apply, smul_apply, smul_apply, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, inner_baseWeight_apply_self] at h
  have hl' : 0 < τ * ‖l‖ ^ 2 := by positivity
  have hκ : 1 ≤ √(b' / a) := Real.one_le_sqrt.2 ((one_le_div ha).2 (by
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_zero] at h
    nlinarith))
  exact hz.vectorNorm_sub_le_linearExponentialDecay_of_vectorNorm_sub_le_mul_exp_mul hF
    (oneSidedLipschitz_baseWeight_le_zero hτ (hE.differentiable (by norm_num)) hconv)
    convex_univ (fun _ _ _ _ _ _ _ => mem_univ _) (isForwardCompleteOn_univ hF hτ hE hconv)
    (mem_univ _) hc hδ hκ (fun y hy _ => hlocal y hy) hϑ (mem_univ _)

/-- **Global asymptotic stability of the KKT pair**: under the hypotheses of
`exists_weightedInner_sub_le_mul_exp_mul`, `(x⋆, λ⋆)` is globally asymptotically stable.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.14. -/
@[blueprint "ctds:thm:primal-dual-local-curvature:gas"
  (title := "Primal-dual dynamics: global asymptotic stability from local curvature")
  (statement := /-- Under the hypotheses of \cref{ctds:thm:primal-dual-local-curvature:local},
    the KKT pair $z^\star = (x^\star, \lambda^\star)$ is a globally asymptotically stable
    equilibrium of the primal-dual dynamics
    (\cref{def:continuousSystem-globallyAsymptoticallyStable}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.14. -/)
  (proof := /-- Take $P$, $c$, $\delta$ from \cref{ctds:thm:primal-dual-local-curvature:local}.
    Both $P$ and $P_0$ are strictly positive on the finite-dimensional space $X \times \Lambda$
    (\cref{lem:primalDual-isStrictlyPositive-baseWeight}), so there are $a, b > 0$ with
    $a P_0 \preceq P \preceq b P_0$ (\cref{lem:isStrictlyPositive-exists-pos-smul-le},
    \cref{lem:isStrictlyPositive-exists-le-smul}).  Every trajectory starting in the
    $\|\cdot\|_0$-ball of radius $\delta$ then satisfies the local estimate with
    $\kappa = \sqrt{b / a}$, hence with $\max\{\kappa, 1\} \ge 1$.  The field is
    nonexpansive in $\|\cdot\|_0$
    (\cref{ctds:thm:primal-dual-local-curvature:nonexpansive}) and the system is forward
    complete (as in \cref{ctds:thm:primal-dual-local-curvature:linear-exponential}), so
    \cref{ctds:thm:convergence:iii:gas:vectorNorm} with $C$ the whole space gives
    global asymptotic stability. -/)]
theorem globallyAsymptoticallyStable_of_kkt [FiniteDimensional ℝ X] [FiniteDimensional ℝ Λ]
    {xstar : X} {lamstar : Λ}
    (hF : ∀ t z, s.F t z () = primalDualField E A b τ z)
    (hτ : 0 < τ)
    (hE : ContDiff ℝ 2 E)
    (hconv : ConvexOn ℝ univ E)
    (hA : Function.Surjective A)
    (hkkt : ∇ E xstar + adjoint A lamstar = 0)
    (hfeas : A xstar = b)
    (hH : ∀ u ≠ 0, 0 < ⟪fderiv ℝ (∇ E) xstar u, u⟫) :
    s.GloballyAsymptoticallyStable (WithLp.toLp 2 (xstar, lamstar)) := by
  obtain ⟨P, hP, c, hc, δ, hδ, hloc⟩ :=
    exists_weightedInner_sub_le_mul_exp_mul hF hτ hE hconv hA hkkt hfeas hH
  -- `a P₀ ⪯ P ⪯ b' P₀` for some `a, b' > 0`
  have hP₀ := isStrictlyPositive_baseWeight (X := X) (Λ := Λ) hτ
  obtain ⟨a, ha, haP⟩ := IsStrictlyPositive.exists_pos_smul_le hP
    (nonneg_iff_isPositive.1 hP₀.nonneg).isSelfAdjoint
  obtain ⟨b', -, hPb⟩ := IsStrictlyPositive.exists_le_smul hP₀
    (nonneg_iff_isPositive.1 hP.nonneg).isSelfAdjoint
  -- the local estimate holds with the factor `max κ 1 ≥ 1`
  exact ContinuousSystem.globallyAsymptoticallyStableOn_of_vectorNorm_sub_le_mul_exp_mul
    (κ := max √(b' / a) 1) hF
    (oneSidedLipschitz_baseWeight_le_zero hτ (hE.differentiable (by norm_num)) hconv) convex_univ
    (fun _ _ _ _ _ _ _ => mem_univ _) (isForwardCompleteOn_univ hF hτ hE hconv) (mem_univ _) hc
    hδ (le_max_right _ _) fun y hy _ hyδ t ht => (hloc a b' ha haP hPb y hy hyδ t ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.exp_pos _).le) (apply_nonneg _ _))

/-- **The log norm of the primal-dual Jacobian in `‖·‖₀` is zero**: for convex differentiable
`E`, `τ > 0` and nontrivial `Λ`, `μ₀(DF_PD(z)) = 0` at every `z`, so no positive bound on the
contraction rate in `‖·‖₀` holds anywhere.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 8.3.3. -/
@[blueprint "ctds:thm:primal-dual-local-curvature:lognorm-zero"
  (title := "The primal-dual Jacobian has zero log norm in the block-diagonal norm")
  (latexEnv := "lemma")
  (statement := /-- Let $\Lambda \ne \{0\}$, $X$ and $\Lambda$ finite-dimensional,
    $\mathcal{E} : X \to \mathbb{R}$ differentiable and convex, $\tau > 0$, and $\|\cdot\|_0$
    the norm of the base weight $P_0 = \operatorname{diag}(I, \tau I)$
    (\cref{def:primalDual-baseWeight}, \cref{lem:primalDual-isStrictlyPositive-baseWeight},
    \cref{def:vectorNorm-weightedInner}).  For every $z$, the log norm of
    $D \mathsf{F}_{\mathrm{PD}}(z)$ (\cref{ctds:eq:pd-flow}) in $\|\cdot\|_0$ is zero:
    $\mu_0\bigl(D \mathsf{F}_{\mathrm{PD}}(z)\bigr) = 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~8.3.3. -/)
  (proof := /-- If $\nabla \mathcal{E}$ is not differentiable at $x$, neither is the field, so
    the derivative is $0$ and so is its log norm.  Otherwise $J = D \mathsf{F}_{\mathrm{PD}}(z)$
    is the saddle matrix with $B = D \nabla \mathcal{E}(x)$
    (\cref{lem:primalDual-hasFDerivAt-primalDualField}), and for $v = (u, w)$ the dual cross
    terms cancel: $\langle P_0 J v, v \rangle = -\langle B u, u \rangle$.  Convexity gives
    $\langle B u, u \rangle \ge 0$: the gradient is monotone
    (\cref{ctds:lemma:convexity+Demidovich:C1-iff-C4} with $\nu = 0$), so the slopes
    $\langle (\nabla \mathcal{E}(x + t u) - \nabla \mathcal{E}(x)) / t, u \rangle$, $t > 0$,
    are nonnegative, and they tend to $\langle B u, u \rangle$.  In the inner product
    $\langle P_0 z, z' \rangle$ of $\|\cdot\|_0$
    (\cref{def:withVectorNorm-innerProductSpaceWeightedInner}),
    \cref{thm:logNorm-le-iff-inner-le} then gives $\mu_0(J) \le 0$.  For $w \ne 0$, the
    quadratic form at $(0, w)$ is $0 \le \mu_0(J) \|(0, w)\|_0^2$, so $\mu_0(J) \ge 0$ by the
    same lemma. -/)]
theorem logNorm_fderiv_primalDualField_eq_zero [FiniteDimensional ℝ X] [FiniteDimensional ℝ Λ]
    [Nontrivial Λ]
    (hτ : 0 < τ)
    (hE : Differentiable ℝ E)
    (hconv : ConvexOn ℝ univ E)
    (z : WithLp 2 (X × Λ)) :
    μ ((WithVectorNorm.continuousLinearEquiv
          (weightedInner (isStrictlyPositive_baseWeight (X := X) (Λ := Λ) hτ)) :
          WithLp 2 (X × Λ) →L[ℝ] WithVectorNorm
            (weightedInner (isStrictlyPositive_baseWeight (X := X) (Λ := Λ) hτ))) ∘L
        fderiv ℝ (primalDualField E A b τ) z ∘L
        ((WithVectorNorm.continuousLinearEquiv
          (weightedInner (isStrictlyPositive_baseWeight (X := X) (Λ := Λ) hτ))).symm :
          WithVectorNorm (weightedInner (isStrictlyPositive_baseWeight (X := X) (Λ := Λ) hτ))
            →L[ℝ] WithLp 2 (X × Λ))) = 0 := by
  -- if `∇E` is not differentiable at `x`, neither is the field, and its derivative is `0`
  by_cases hd : DifferentiableAt ℝ (∇ E) z.fst
  swap
  · rw [fderiv_zero_of_not_differentiableAt fun hF =>
      hd (differentiableAt_gradient_of_differentiableAt hF)]
    simp
  -- otherwise the derivative is the saddle matrix with `B = D∇E(x)`
  have h := hasFDerivAt_primalDualField (A := A) (b := b) (τ := τ) hd z.snd
  rw [show WithLp.toLp 2 (z.fst, z.snd) = z from rfl] at h
  rw [h.fderiv]
  set B := fderiv ℝ (∇ E) z.fst
  -- `⟪B u, u⟫ ≥ 0`: the slopes `⟪(∇E(x + t u) - ∇E(x)) / t, u⟫` are nonnegative, the gradient
  -- being monotone
  have hB (u : X) : 0 ≤ ⟪B u, u⟫ := by
    have hlim := (hd.hasFDerivAt.hasLineDerivAt u).tendsto_slope_zero_right.inner
      (𝕜 := ℝ) (tendsto_const_nhds (x := u))
    refine ge_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => ?_)
    have hmono := (strongConvexOn_iff_mul_norm_sub_sq_le_inner_gradient_sub convex_univ
      fun x _ => hE x).1 (strongConvexOn_zero.2 hconv) (z.fst + t • u) (mem_univ _) z.fst
      (mem_univ _)
    rw [add_sub_cancel_left, inner_smul_right, zero_mul] at hmono
    rw [real_inner_smul_left]
    exact mul_nonneg (inv_nonneg.2 (le_of_lt ht)) ((mul_nonneg_iff_of_pos_left ht).1 hmono)
  set P₀ := baseWeight (X := X) (Λ := Λ) τ
  set e := WithVectorNorm.continuousLinearEquiv
    (weightedInner (isStrictlyPositive_baseWeight (X := X) (Λ := Λ) hτ))
  set K := (e : WithLp 2 (X × Λ) →L[ℝ]
      WithVectorNorm (weightedInner (isStrictlyPositive_baseWeight (X := X) (Λ := Λ) hτ))) ∘L
    saddleOperator τ A B ∘L
    (e.symm : WithVectorNorm (weightedInner (isStrictlyPositive_baseWeight (X := X) (Λ := Λ) hτ))
      →L[ℝ] WithLp 2 (X × Λ))
  -- `⟪P₀ S v, v⟫ = -⟪B u, u⟫` for `v = (u, w)`: the dual cross terms cancel
  have hq (v : WithLp 2 (X × Λ)) : ⟪P₀ (saddleOperator τ A B v), v⟫ = -⟪B v.fst, v.fst⟫ := by
    simp [P₀, baseWeight, saddleOperator, WithLp.prod_inner_apply, inner_add_left,
      real_inner_smul_left, adjoint_inner_left, ← mul_assoc, inv_mul_cancel₀ hτ.ne',
      real_inner_comm (A v.fst) v.snd]
  refine le_antisymm ((logNorm_le_iff_inner_le K 0).2 fun y => ?_) ?_
  · -- `⟪K y, y⟫_{P₀} = -⟪B u, u⟫ ≤ 0`
    change ⟪P₀ (saddleOperator τ A B y.vec), y.vec⟫ ≤ 0 * ‖y‖ ^ 2
    rw [hq, zero_mul, neg_nonpos]
    exact hB _
  · -- at `y = (0, w)`, `w ≠ 0`, the quadratic form vanishes
    obtain ⟨w, hw⟩ := exists_ne (0 : Λ)
    have h1 := (logNorm_le_iff_inner_le K _).1 le_rfl (e (WithLp.toLp 2 (0, w)))
    rw [show ⟪K (e (WithLp.toLp 2 (0, w))), e (WithLp.toLp 2 (0, w))⟫ = 0 by
      change ⟪P₀ (saddleOperator τ A B (WithLp.toLp 2 (0, w))), WithLp.toLp 2 (0, w)⟫ = 0
      rw [hq]
      simp] at h1
    exact nonneg_of_mul_nonneg_left h1
      (pow_pos (norm_pos_iff.2 ((map_ne_zero_iff e e.injective).2 (by simp [hw]))) 2)

/-! ### Strongly convex, smooth objective -/

omit [CompleteSpace Λ] in
/-- **The problem has a unique minimizer**: for `E` with differentiable gradient and
`ν ‖u‖² ≤ ⟪∇²E(x) u, u⟫`, `ν > 0`, and `A` surjective, `E` has a unique minimizer on the
feasible set `{x | A x = b}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.15 (i). -/
@[blueprint "ctds:thm:primal-dual-contractivity:i:minimizer"
  (title := "Primal-dual dynamics: the unique minimizer")
  (statement := /-- Let $X$ be finite-dimensional, $\mathcal{E} : X \to \mathbb{R}$
    differentiable with $\nabla \mathcal{E}$ differentiable and
    $\nu \|u\|^2 \le \langle D \nabla \mathcal{E}(x) u, u \rangle$ for all $x$, $u$, with
    $\nu > 0$, and $A$ surjective.  Then $\min \mathcal{E}(x)$ subject to $A x = b$ has a unique
    minimizer $x^\star$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.15~(i). -/)
  (proof := /-- $\mathcal{E}$ is $\nu$-strongly convex
    (\cref{ctds:lemma:convexity+Demidovich:C1-iff-C5}) and continuous.  The feasible set is
    closed, convex and, since $A$ is surjective, nonempty, so a strongly convex function has a
    unique minimizer on it (\cref{thm:strongConvexOn-existsUnique-isMinOn-of-isClosed}). -/)]
theorem existsUnique_isMinOn [FiniteDimensional ℝ X] {ν : ℝ}
    (hE : Differentiable ℝ E)
    (hE₂ : Differentiable ℝ (∇ E))
    (hν : 0 < ν)
    (hν_hess : ∀ x u, ν * ‖u‖ ^ 2 ≤ ⟪fderiv ℝ (∇ E) x u, u⟫)
    (hA : Function.Surjective A) :
    ∃! xstar, A xstar = b ∧ IsMinOn E {x | A x = b} xstar := by
  -- `E` is `ν`-strongly convex, and the feasible set is closed, convex and nonempty
  have hconv := (strongConvexOn_iff_mul_norm_sq_le_inner_fderiv_gradient isOpen_univ convex_univ
    (fun x _ => hE x) fun x _ => hE₂ x).2 fun x _ u => hν_hess x u
  exact StrongConvexOn.existsUnique_isMinOn_of_isClosed
    ⟨(convex_singleton b).linear_preimage (A : X →ₗ[ℝ] Λ),
      fun x _ y _ => hconv.2 (mem_univ x) (mem_univ y)⟩
    hν (isClosed_eq A.continuous continuous_const) (hA b) fun x _ => hE x

/-- **The minimizer has a unique multiplier**: for `A` surjective and `x⋆` a minimizer of `E`
on `{x | A x = b}` at which `E` is differentiable, there is a unique `λ⋆` with
`∇E(x⋆) + A† λ⋆ = 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.15 (i). -/
@[blueprint "ctds:thm:primal-dual-contractivity:i:multiplier"
  (title := "Primal-dual dynamics: the unique multiplier")
  (statement := /-- Let $X$, $\Lambda$ be finite-dimensional, $A$ surjective, and $x^\star$ a
    minimizer of $\mathcal{E}$ on $\{x : A x = b\}$ at which $\mathcal{E}$ is differentiable.
    Then there is a unique $\lambda^\star \in \Lambda$ with
    $\nabla \mathcal{E}(x^\star) + A^{\dagger} \lambda^\star = 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.15~(i). -/)
  (proof := /-- For $v \in \ker A$, $x^\star + s v$ is feasible for every $s$, so
    $s \mapsto \mathcal{E}(x^\star + s v)$ has a minimum at $s = 0$ and
    $\langle \nabla \mathcal{E}(x^\star), v \rangle = 0$.  Hence $\nabla \mathcal{E}(x^\star) \in
    (\ker A)^{\perp} = \operatorname{range} A^{\dagger}$ (finite dimension), which gives
    $\lambda^\star$.  It is unique: $A^{\dagger}$ is injective because $A$ is surjective. -/)]
theorem existsUnique_gradient_add_adjoint_eq_zero [FiniteDimensional ℝ X]
    [FiniteDimensional ℝ Λ] {xstar : X}
    (hE : DifferentiableAt ℝ E xstar)
    (hA : Function.Surjective A)
    (hfeas : A xstar = b)
    (hmin : IsMinOn E {x | A x = b} xstar) :
    ∃! lamstar, ∇ E xstar + adjoint A lamstar = 0 := by
  -- `⟪∇E(x⋆), v⟫ = 0` on `ker A`: `t ↦ E(x⋆ + t v)` is minimal at `0`
  have hker : ∇ E xstar ∈ (LinearMap.ker (A : X →ₗ[ℝ] Λ))ᗮ := by
    refine (Submodule.mem_orthogonal' _ _).2 fun v hv => ?_
    have hv' : A v = 0 := hv
    have hloc : IsLocalMin (fun t : ℝ => E (xstar + t • v)) 0 :=
      Filter.Eventually.of_forall fun t => by
        simpa using isMinOn_iff.1 hmin _ (show A (xstar + t • v) = b by simp [hfeas, hv'])
    have hderiv := (zero_smul ℝ v ▸ (add_zero xstar).symm ▸ hE).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add xstar)
    rw [inner_gradient_left]
    simpa using hloc.hasDerivAt_eq_zero hderiv
  -- `(ker A)ᗮ = range A†` in finite dimension
  rw [orthogonal_ker,
    (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq] at hker
  obtain ⟨m, hm⟩ := hker
  change adjoint A m = ∇ E xstar at hm
  -- `λ⋆ = -m`, unique as `A†` is injective
  refine ⟨-m, ?_, fun lam (hlam : ∇ E xstar + adjoint A lam = 0) => adjoint_injective hA ?_⟩
  · simp [← hm]
  · rw [map_neg, hm]
    exact eq_neg_of_add_eq_zero_right hlam

/-- **The KKT pair is the unique equilibrium**: under the hypotheses of `existsUnique_isMinOn`,
with `τ ≠ 0` and a KKT pair `(x⋆, λ⋆)`, the zeros of the primal-dual vector field are exactly
`(x⋆, λ⋆)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.15 (i). -/
@[blueprint "ctds:thm:primal-dual-contractivity:i:kkt"
  (title := "Primal-dual dynamics: the unique equilibrium")
  (statement := /-- Under the hypotheses of \cref{ctds:thm:primal-dual-contractivity:i:minimizer},
    let $\tau \ne 0$ and $(x^\star, \lambda^\star)$ a KKT pair
    (\cref{ctds:eq:pd-KKT:equilibria}).  Then $(x^\star, \lambda^\star)$ is the unique
    equilibrium of the primal-dual vector field (\cref{ctds:eq:pd-flow}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.15~(i). -/)
  (proof := /-- Equilibria are KKT pairs (\cref{ctds:eq:pd-KKT:equilibria}).  If $(x, \lambda)$ is
    a KKT pair, $x$ is feasible and convexity gives, for feasible $y$,
    $\mathcal{E}(y) \ge \mathcal{E}(x) + \langle \nabla \mathcal{E}(x), y - x \rangle
    = \mathcal{E}(x) - \langle \lambda, A (y - x) \rangle = \mathcal{E}(x)$
    (\cref{ctds:lemma:convexity+Demidovich:C1-iff-C5},
    \cref{ctds:lemma:convexity+Demidovich:C1-iff-C3}), so $x$ minimizes $\mathcal{E}$ on the
    feasible set; the same holds for $x^\star$, and the minimizer is unique
    (\cref{ctds:thm:primal-dual-contractivity:i:minimizer}), so $x = x^\star$.  Then
    $A^{\dagger} (\lambda - \lambda^\star) = 0$, and $\lambda = \lambda^\star$ since
    $A^{\dagger}$ is injective, $A$ being surjective. -/)]
theorem primalDualField_eq_zero_iff_eq [FiniteDimensional ℝ X] {ν : ℝ} {xstar : X}
    {lamstar : Λ}
    (hτ : τ ≠ 0)
    (hE : Differentiable ℝ E)
    (hE₂ : Differentiable ℝ (∇ E))
    (hν : 0 < ν)
    (hν_hess : ∀ x u, ν * ‖u‖ ^ 2 ≤ ⟪fderiv ℝ (∇ E) x u, u⟫)
    (hA : Function.Surjective A)
    (hkkt : ∇ E xstar + adjoint A lamstar = 0)
    (hfeas : A xstar = b)
    (z : WithLp 2 (X × Λ)) :
    primalDualField E A b τ z = 0 ↔ z = WithLp.toLp 2 (xstar, lamstar) := by
  rcases z with ⟨⟨x, lam⟩⟩
  -- the equilibria are the KKT pairs
  rw [primalDualField_eq_zero_iff hτ, (WithLp.toLp_injective 2).eq_iff, Prod.mk.injEq]
  refine ⟨fun ⟨hkkt', hfeas'⟩ => ?_, fun ⟨hx, hlam⟩ => hx ▸ hlam ▸ ⟨hkkt, hfeas⟩⟩
  -- `E` is convex, so the primal part of a KKT pair minimizes `E` on the feasible set
  have hconv : ConvexOn ℝ univ E := strongConvexOn_zero.1
    ((strongConvexOn_iff_mul_norm_sq_le_inner_fderiv_gradient isOpen_univ convex_univ
      (fun x _ => hE x) fun x _ => hE₂ x).2 fun x _ u =>
        (mul_le_mul_of_nonneg_right hν.le (sq_nonneg ‖u‖)).trans (hν_hess x u))
  -- the minimizer is unique
  obtain rfl := (existsUnique_isMinOn (b := b) hE hE₂ hν hν_hess hA).unique
    ⟨hfeas', isMinOn_of_kkt hE hconv hkkt' hfeas'⟩ ⟨hfeas, isMinOn_of_kkt hE hconv hkkt hfeas⟩
  -- and `A†` is injective
  exact ⟨rfl, adjoint_injective hA (add_left_cancel (hkkt'.trans hkkt.symm))⟩

/-- **Strong infinitesimal contractivity of the primal-dual flow**: for `τ > 0`,
`ν ‖u‖² ≤ ⟪∇²E(x) u, u⟫ ≤ ℓ ‖u‖²` with `0 < ν ≤ ℓ`, and `a_min I ⪯ A A†` with `a_min > 0`, the
primal-dual vector field has `osL ≤ -c` in the norm of the weight `P` with
`ζ = 2 ν a_min / (τ ν ℓ + 4 a_min)`, where `c = ν a_min / (τ ν ℓ + 2 a_min)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.15 (ii). -/
@[blueprint "ctds:thm:primal-dual-contractivity:ii:contracting"
  (title := "Contractivity of primal-dual dynamics")
  (statement := /-- Let $X$, $\Lambda$ be finite-dimensional, $\tau > 0$,
    $\mathcal{E} : X \to \mathbb{R}$ differentiable with $\nabla \mathcal{E}$ differentiable and
    $\nu \|u\|^2 \le \langle D \nabla \mathcal{E}(x) u, u \rangle \le \ell \|u\|^2$ for all $x$,
    $u$, with $0 < \nu \le \ell$, and $A$ with $a_{\min} I \preceq A A^{\dagger}$,
    $a_{\min} > 0$.  Let
    \[ \zeta = \frac{2 \nu a_{\min}}{\tau \nu \ell + 4 a_{\min}}, \qquad
      c = \frac{\nu a_{\min}}{\tau \nu \ell + 2 a_{\min}}, \]
    and $P$ the weight of \cref{ctds:ex:lognorm-saddle-pinv:weight}, strictly positive by
    \cref{ctds:ex:lognorm-saddle-pinv:i}.  The primal-dual vector field (\cref{ctds:eq:pd-flow})
    is strongly infinitesimally contracting with rate $c$ in
    $\|z\|_P = \langle P z, z \rangle^{1/2}$ (\cref{def:vectorNorm-weightedInner}):
    $\operatorname{osL}_P(\mathsf{F}_{\mathrm{PD}}) \le -c$ on $X \times \Lambda$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.15~(ii). -/)
  (proof := /-- The Jacobian at $(x, \lambda)$ is the saddle matrix with
    $B = D \nabla \mathcal{E}(x)$ (\cref{lem:primalDual-hasFDerivAt-primalDualField}).  $B$ is
    self-adjoint (\cref{lem:differentiableAt-isSelfAdjoint-fderiv-gradient}), and the curvature
    bounds are $\nu I \preceq B \preceq \ell I$, uniformly in $x$.  With $b_{\min} = \nu$ and
    $b_{\max} = \ell$, \cref{ctds:ex:lognorm-saddle-pinv:ii} gives
    $D \mathsf{F}_{\mathrm{PD}}(z)^{\dagger} P + P D \mathsf{F}_{\mathrm{PD}}(z) \preceq -2 c P$
    for every $z$, and Demidovich in $\|\cdot\|_P$
    (\cref{thm:oneSidedLipschitz-weightedInner-le-iff-lmi}, with $C$ the whole space) gives
    $\operatorname{osL}_P(\mathsf{F}_{\mathrm{PD}}) \le -c$. -/)]
theorem oneSidedLipschitz_saddleWeight_le [FiniteDimensional ℝ X] [FiniteDimensional ℝ Λ]
    {ν ℓ a_min : ℝ}
    (hτ : 0 < τ)
    (hE : Differentiable ℝ E)
    (hE₂ : Differentiable ℝ (∇ E))
    (hν : 0 < ν)
    (hνℓ : ν ≤ ℓ)
    (hν_hess : ∀ x u, ν * ‖u‖ ^ 2 ≤ ⟪fderiv ℝ (∇ E) x u, u⟫)
    (hℓ_hess : ∀ x u, ⟪fderiv ℝ (∇ E) x u, u⟫ ≤ ℓ * ‖u‖ ^ 2)
    (ha_min : 0 < a_min)
    (hA : a_min • (1 : Λ →L[ℝ] Λ) ≤ A ∘L adjoint A) :
    (weightedInner (isStrictlyPositive_saddleWeight hτ hν hνℓ ha_min hA)).oneSidedLipschitz
      univ (primalDualField E A b τ) ≤ ((-(ν * a_min / (τ * ν * ℓ + 2 * a_min)) : ℝ) : EReal) := by
  -- Demidovich in `‖·‖_P`: the Jacobian at `(x, λ)` is the saddle matrix with `B = D∇E(x)`
  refine (oneSidedLipschitz_weightedInner_le_iff_lmi
    (DF := fun z => saddleOperator τ A (fderiv ℝ (∇ E) z.fst)) _ _ isOpen_univ convex_univ
    fun z _ => hasFDerivAt_primalDualField (hE₂ z.fst) z.snd).1 fun z _ => ?_
  -- `ν I ⪯ B ⪯ ℓ I`: `B` is self-adjoint and the curvature bounds are its quadratic form
  have hB := (hE₂ z.fst).isSelfAdjoint_fderiv_gradient (.of_forall hE)
  refine saddleOperator_lmi hτ hν hνℓ ha_min hA
    (le_def.2 ((isPositive_iff' _).2
      ⟨hB.sub ((IsSelfAdjoint.all ν).smul (.one _)), fun u => ?_⟩))
    (le_def.2 ((isPositive_iff' _).2
      ⟨((IsSelfAdjoint.all ℓ).smul (.one _)).sub hB, fun u => ?_⟩))
  · rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    linarith [hν_hess z.fst u]
  · rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    linarith [hℓ_hess z.fst u]

/-- **Global exponential stability of the KKT pair**: under the hypotheses of
`oneSidedLipschitz_saddleWeight_le`, a KKT pair `(x⋆, λ⋆)` is globally exponentially stable
with rate `c = ν a_min / (τ ν ℓ + 2 a_min)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.15 (ii). -/
@[blueprint "ctds:thm:primal-dual-contractivity:ii:ges"
  (title := "Primal-dual dynamics: global exponential stability")
  (statement := /-- Under the hypotheses of
    \cref{ctds:thm:primal-dual-contractivity:ii:contracting}, a KKT pair
    $z^\star = (x^\star, \lambda^\star)$ (\cref{ctds:eq:pd-KKT:equilibria}) is globally
    exponentially stable with rate $c$ for the primal-dual dynamics
    (\cref{def:continuousSystem-globallyExponentiallyStableWithRate}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.15~(ii). -/)
  (proof := /-- $z^\star$ is an equilibrium (\cref{ctds:eq:pd-KKT:equilibria}), the whole space
    is forward invariant, and $\operatorname{osL}_P(\mathsf{F}_{\mathrm{PD}}) \le -c$
    (\cref{ctds:thm:primal-dual-contractivity:ii:contracting}); apply
    \cref{ctds:thm:main-contractivity-result:ii:vectorNorm} with $C$ the whole space. -/)]
theorem globallyExponentiallyStableWithRate [FiniteDimensional ℝ X] [FiniteDimensional ℝ Λ]
    {ν ℓ a_min : ℝ} {xstar : X} {lamstar : Λ}
    (hF : ∀ t z, s.F t z () = primalDualField E A b τ z)
    (hτ : 0 < τ)
    (hE : Differentiable ℝ E)
    (hE₂ : Differentiable ℝ (∇ E))
    (hν : 0 < ν)
    (hνℓ : ν ≤ ℓ)
    (hν_hess : ∀ x u, ν * ‖u‖ ^ 2 ≤ ⟪fderiv ℝ (∇ E) x u, u⟫)
    (hℓ_hess : ∀ x u, ⟪fderiv ℝ (∇ E) x u, u⟫ ≤ ℓ * ‖u‖ ^ 2)
    (ha_min : 0 < a_min)
    (hA : a_min • (1 : Λ →L[ℝ] Λ) ≤ A ∘L adjoint A)
    (hkkt : ∇ E xstar + adjoint A lamstar = 0)
    (hfeas : A xstar = b) :
    s.GloballyExponentiallyStableWithRate (WithLp.toLp 2 (xstar, lamstar))
      (ν * a_min / (τ * ν * ℓ + 2 * a_min)) :=
  ContinuousSystem.globallyExponentiallyStableWithRateOn_of_vectorNorm_oneSidedLipschitz_le hF
    (oneSidedLipschitz_saddleWeight_le hτ hE hE₂ hν hνℓ hν_hess hℓ_hess ha_min hA)
    (fun _ _ _ _ _ _ _ => mem_univ _) (mem_univ _)
    ((primalDualField_eq_zero_iff (hτ.ne') xstar lamstar).2 ⟨hkkt, hfeas⟩)

/-- **Exponential convergence in the weighted norm**: under the hypotheses of
`globallyExponentiallyStableWithRate`, every trajectory on `[0, ∞)` satisfies
`‖z(t) - z⋆‖_P ≤ e^{-ct} ‖z(0) - z⋆‖_P`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.15 (ii). -/
@[blueprint "ctds:thm:primal-dual-contractivity:ii:estimate"
  (title := "Primal-dual dynamics: exponential convergence in the weighted norm")
  (statement := /-- Under the hypotheses of \cref{ctds:thm:primal-dual-contractivity:ii:ges},
    every trajectory $z$ of the primal-dual dynamics on $[0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}) satisfies
    \[ \|z(t) - z^\star\|_P \le e^{-c t} \|z(0) - z^\star\|_P, \qquad t \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.15~(ii). -/)
  (proof := /-- The constant curve at $z^\star$ is a trajectory
    (\cref{lem:continuousSystem-isTrajectoryOn-const}), since $z^\star$ is an equilibrium
    (\cref{ctds:eq:pd-KKT:equilibria}).  The contraction bound in $\|\cdot\|_P$
    (\cref{ctds:thm:main-contractivity-result:i:vectorNorm}), with
    $\operatorname{osL}_P(\mathsf{F}_{\mathrm{PD}}) \le -c$
    (\cref{ctds:thm:primal-dual-contractivity:ii:contracting}), applied to $z$ and the constant
    trajectory on $[0, t]$ gives the bound. -/)]
theorem weightedInner_sub_le_exp_mul [FiniteDimensional ℝ X] [FiniteDimensional ℝ Λ]
    {ν ℓ a_min : ℝ} {xstar : X} {lamstar : Λ} {z : ℝ → WithLp 2 (X × Λ)}
    (hF : ∀ t z, s.F t z () = primalDualField E A b τ z)
    (hτ : 0 < τ)
    (hE : Differentiable ℝ E)
    (hE₂ : Differentiable ℝ (∇ E))
    (hν : 0 < ν)
    (hνℓ : ν ≤ ℓ)
    (hν_hess : ∀ x u, ν * ‖u‖ ^ 2 ≤ ⟪fderiv ℝ (∇ E) x u, u⟫)
    (hℓ_hess : ∀ x u, ⟪fderiv ℝ (∇ E) x u, u⟫ ≤ ℓ * ‖u‖ ^ 2)
    (ha_min : 0 < a_min)
    (hA : a_min • (1 : Λ →L[ℝ] Λ) ≤ A ∘L adjoint A)
    (hkkt : ∇ E xstar + adjoint A lamstar = 0)
    (hfeas : A xstar = b)
    (hz : s.IsTrajectoryOn (fun _ => ()) z (Ici 0)) :
    ∀ t ∈ Ici (0 : ℝ),
      weightedInner (isStrictlyPositive_saddleWeight hτ hν hνℓ ha_min hA)
          (z t - WithLp.toLp 2 (xstar, lamstar)) ≤
        Real.exp (-(ν * a_min / (τ * ν * ℓ + 2 * a_min)) * t) *
          weightedInner (isStrictlyPositive_saddleWeight hτ hν hνℓ ha_min hA)
            (z 0 - WithLp.toLp 2 (xstar, lamstar)) := by
  intro t ht
  rcases (mem_Ici.1 ht).eq_or_lt with rfl | ht₀
  · rw [mul_zero, Real.exp_zero, one_mul]
  -- the contraction bound in `‖·‖_P`, for `z` and the constant trajectory at the KKT pair
  have hcontr := ContinuousSystem.IsContractingOn.of_vectorNorm_oneSidedLipschitz_le (s := s)
    (u := fun _ => ()) (C := univ) (.of_forall fun t => by
      rw [ContinuousSystem.vectorField_eq_of_timeInvariant hF]
      exact oneSidedLipschitz_saddleWeight_le hτ hE hE₂ hν hνℓ hν_hess hℓ_hess ha_min hA)
  have h := hcontr 0 t ht₀ z _ (hz.mono Icc_subset_Ici_self)
    (ContinuousSystem.isTrajectoryOn_const fun t => by
      rw [ContinuousSystem.vectorField_eq_of_timeInvariant hF,
        (primalDualField_eq_zero_iff (hτ.ne') xstar lamstar).2 ⟨hkkt, hfeas⟩])
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) t ⟨ht, le_rfl⟩
  simpa using h

end PrimalDual
