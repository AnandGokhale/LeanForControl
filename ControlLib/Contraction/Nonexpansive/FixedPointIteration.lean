/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Analysis.ConvexAnalysis.Prox
public import ControlLib.Comparison.SaturatedDecay
public import ControlLib.Contraction.Norms.OneSidedLipschitz
public import ControlLib.Contraction.Systems.Defs
public import ControlLib.MatrixAlgebra.SingularValues
public import ControlLib.Stability.Continuous.LyapunovFunctions
public import ControlLib.Stability.Discrete.LyapunovTheorems
public import ControlLib.Systems.Continuous
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Architect
import ControlLib.Analysis.DiniDeriv
import ControlLib.Analysis.OmegaLimit
import ControlLib.Contraction.Nonexpansive.Monotonicity
import ControlLib.MatrixAlgebra.PerronFrobenius
import ControlLib.ODEs.ComparisonLemma

/-!
# Fixed-point flows and iterations

A map `T : E → E` defines dynamical systems whose equilibria are its fixed points.  In continuous
time this is the fixed-point flow `ẋ = T(x) - x`; in discrete time the averaged iteration
`x⁺ = (1 - α) x + α T(x)`.

## Continuous time

* `ContinuousSystem.fixedPointFlow T` — the fixed-point flow `ẋ = T(x) - x` of a map `T`, an
  input-free time-invariant system.
* `ContinuousSystem.isFixedPt_iff_fixedPointFlow_vectorField_eq_zero` — its equilibria are the
  fixed points of `T`.
* `RegularPairing.oneSidedLipschitz_fixedPointFlow_le` — its vector field `F = T - id` has
  `osL(F) ≤ -(1 - Lip(T))`, for every regular pairing.
* `LipschitzWith.norm_apply_sub_le_two_mul_infDist` — for a nonexpansive `T` with a fixed point,
  the residual `‖T(x) - x‖` is at most twice the distance from `x` to the fixed-point set.

### Convergence of the fixed-point flow of a nonexpansive map

For `T` nonexpansive (`LipschitzWith 1 T`), with fixed-point set `E_T = fixedPoints T`, residual
`V_T(x) = ‖T x - x‖` and distance `V_{E_T}(x) = infDist x E_T`:

* `ContinuousSystem.isInfinitesimallyContractingOn_fixedPointFlow` — the fixed-point flow is
  infinitesimally nonexpansive (any real Banach space);
* `ContinuousSystem.isWeakLyapunovFunctionOn_fixedPointFlow_infDist`,
  `ContinuousSystem.isWeakLyapunovFunctionOn_fixedPointFlow_norm_apply_sub` — `V_{E_T}` and `V_T`
  are weak Lyapunov functions for `E_T` (any real Banach space).

In a real Hilbert space (a weighted Euclidean norm is the norm of an inner product), along a
trajectory `x` on `[0, ∞)`:

* `ContinuousSystem.IsTrajectoryOn.norm_sub_sq_add_integral_le`,
  `ContinuousSystem.IsTrajectoryOn.infDist_sq_add_integral_le` — the energy estimate
  `‖x(t) - p‖² + ∫ₛᵗ V_T(x(u))² du ≤ ‖x(s) - p‖²`, and its infimum over `p ∈ E_T`;
* `ContinuousSystem.IsTrajectoryOn.exists_mem_fixedPoints_tendsto` — convergence to a limiting
  fixed point (finite dimension);
  `ContinuousSystem.IsTrajectoryOn.strictAntiOn_norm_sub_of_mem_fixedPoints`,
  `ContinuousSystem.IsTrajectoryOn.strictAntiOn_infDist_fixedPoints` — strict decrease of the
  distance to each fixed point and to `E_T`, unless the trajectory is stationary;
* `ContinuousSystem.IsTrajectoryOn.norm_apply_sub_le_two_mul_infDist_div_sqrt` — residual decay
  `V_T(x(t)) ≤ 2 V_{E_T}(x(0)) / √(1 + 4t)`;
  `ContinuousSystem.IsTrajectoryOn.tendsto_norm_apply_sub`,
  `ContinuousSystem.IsTrajectoryOn.tendsto_infDist_fixedPoints` — both functions tend to zero;
* `ContinuousSystem.IsTrajectoryOn.infDist_fixedPoints_le_exp`,
  `ContinuousSystem.IsTrajectoryOn.norm_sub_le_two_mul_exp`,
  `ContinuousSystem.IsTrajectoryOn.norm_apply_sub_le_two_mul_exp` — under a linear error bound
  `σ V_{E_T} ≤ V_T` on a set containing the trajectory, exponential convergence at rate `σ²/2`.

## Discrete time

* `norm_one_sub_smul_add_smul_sq` — the convex-combination identity
  `‖(1 - α) u + α v‖² = (1 - α) ‖u‖² + α ‖v‖² - α (1 - α) ‖u - v‖²` in a real inner product space.
* `DiscreteSystem.averagedIteration T α` — the averaged (Krasnosel'skii–Mann) iteration
  `x⁺ = (1 - α) x + α T(x)` with relaxation parameter `α`, an input-free time-invariant system.

### Convergence of the averaged iteration of a nonexpansive map

For `T` nonexpansive and `0 ≤ α ≤ 1` (any real normed space):

* `DiscreteSystem.isContractingOn_averagedIteration` — the averaged iteration is nonexpansive;
  `DiscreteSystem.fixedPoints_averagedIteration_vectorField` — for `α ≠ 0` the averaged map has
  the fixed points of `T`;
* `DiscreteSystem.IsTrajectory.norm_succ_sub_eq` — the step size is `α V_T(x(k))`;
  `DiscreteSystem.IsTrajectory.antitone_norm_sub_of_mem_fixedPoints` — the distance to each fixed
  point does not increase;
* `DiscreteSystem.isWeakLyapunovFunctionOn_averagedIteration_infDist`,
  `DiscreteSystem.isWeakLyapunovFunctionOn_averagedIteration_norm_apply_sub` — `V_{E_T}` and `V_T`
  are weak Lyapunov functions for `E_T`.

In a real inner product space, along a trajectory `x`:

* `DiscreteSystem.IsTrajectory.norm_sub_sq_add_mul_sq_le`,
  `DiscreteSystem.IsTrajectory.infDist_sq_add_mul_sq_le` — the energy estimate
  `‖x(k+1) - p‖² + α (1 - α) V_T(x(k))² ≤ ‖x(k) - p‖²`, and its infimum over `p ∈ E_T`;
* `DiscreteSystem.IsTrajectory.norm_apply_sub_le_two_mul_infDist_div_sqrt` — residual decay
  `V_T(x(k)) ≤ 2 V_{E_T}(x(0)) / √(1 + 4kα(1 - α))`;
  `DiscreteSystem.IsTrajectory.tendsto_norm_apply_sub`,
  `DiscreteSystem.IsTrajectory.tendsto_infDist_fixedPoints` — both functions tend to zero for
  `0 < α < 1` (the second in finite dimension);
* `DiscreteSystem.IsTrajectory.exists_mem_fixedPoints_tendsto` — convergence to a limiting fixed
  point for `0 < α < 1` (finite dimension);
* `DiscreteSystem.IsTrajectory.infDist_fixedPoints_le_pow`,
  `DiscreteSystem.IsTrajectory.norm_sub_le_two_mul_pow`,
  `DiscreteSystem.IsTrajectory.norm_apply_sub_le_two_mul_pow` — under a linear error bound
  `σ V_{E_T} ≤ V_T` on a set containing the trajectory, geometric convergence with ratio
  `√(1 - α (1 - α) σ²)`.

## Linear error bounds

Maps satisfying the linear error bound `σ V_{E_T} ≤ V_T` of the exponential and geometric
estimates, with their constants `σ`:

* `LipschitzWith.one_sub_mul_infDist_le_norm_apply_sub` — an `ℓ`-Lipschitz map, `σ = 1 - ℓ`;
* `norm_prox_convexIndicator_sub_eq_infDist`, `norm_reflection_sub_eq_two_mul_infDist` — the
  projection onto a closed convex set `C` and the reflection `2 proj_C - id` (nonexpansive by
  `lipschitzWith_prox`, `lipschitzWith_reflection`, fixed-point set `C`), with `V_T = V_{E_T}`
  and `V_T = 2 V_{E_T}`; their fixed-point flows move on straight segments and the distance to
  `C` decays at the rates `1` and `2`
  (`ContinuousSystem.IsTrajectoryOn.infDist_eq_exp_mul_prox`, `…_reflection`);
* `norm_rotation_sub_eq_mul_infDist` — the rotation of the plane by `θ ∈ (0, 2π)`, with
  `V_T = 2 sin(θ/2) V_{E_T}`; its fixed-point flow and averaged iterations attain the exponential
  and geometric estimates (`ContinuousSystem.IsTrajectoryOn.infDist_fixedPoints_eq_exp_rotation`,
  `DiscreteSystem.IsTrajectory.infDist_fixedPoints_eq_pow_rotation`);
* `Matrix.smallestNonzeroSingularValue_mul_infDist_fixedPoints_le` — an affine map `A x + b` in
  `‖·‖_{2,P^{1/2}}`, `σ` the smallest nonzero singular value of `P^{1/2} (A - I) P^{-1/2}`, sharp
  (`Matrix.exists_norm_sub_eq_smallestNonzeroSingularValue_mul_infDist`); the affine averaging
  maps `W x + d` are nonexpansive in `‖·‖_{2,D^{1/2}}`, `D = diag(v)`
  (`Matrix.lipschitzWith_affineAveraging_weightedEuclidean`), with a fixed point and a positive
  constant when `W` is irreducible and `vᵀ d = 0`;
* `div_mul_infDist_fixedPoints_le_norm_symmetricSaturation` — the soft-thresholding map
  `x - sat_δ(x)`, `σ = δ / R` on `[-R, R]`, and no global bound
  (`not_forall_mul_infDist_fixedPoints_le_norm_symmetricSaturation`).
-/

@[expose] public section

open Set Function Metric
open scoped ENNReal LogNorm Lipschitz

/-! ## Continuous time -/

namespace ContinuousSystem

section FixedPointFlow

variable {E : Type*} [NormedAddCommGroup E]

/-- **The fixed-point flow** of a map `T : E → E`: the input-free time-invariant system
`ẋ = T(x) - x`, whose vector field is the fixed-point vector field `T - id`. -/
@[blueprint "def:continuousSystem-fixedPointFlow"
  (title := "Fixed-point flow")
  (statement := /-- The \emph{fixed-point flow} of a map $T : E \to E$ is the time-invariant
    continuous-time system without input (\cref{def:continuousSystem-timeInvariant})
    \[ \dot x = T(x) - x, \]
    whose vector field is the \emph{fixed-point vector field} $T - \mathrm{id}$. -/)]
def fixedPointFlow (T : E → E) : ContinuousSystem E Unit Unit :=
  timeInvariant (fun x _ => T x - x) (fun _ _ => ())

/-- **Fixed points are equilibria**: `T x = x` iff the vector field of the fixed-point flow
vanishes at `x`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E5.15 (i). -/
@[blueprint "ctds:ex:discrete-to-continuous-contraction:i"
  (title := "Fixed points are equilibria of the fixed-point flow")
  (statement := /-- For a map $T : E \to E$ and $x \in E$, $T(x) = x$ if and only if the vector
    field $F = T - \mathrm{id}$ of the fixed-point flow
    (\cref{def:continuousSystem-fixedPointFlow}) vanishes at $x$:
    $F(x) = 0$ (\cref{def:continuousSystem-vectorField}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E5.15~(i). -/)
  (proof := /-- $F(x) = T(x) - x$ vanishes exactly when $T(x) = x$. -/)]
theorem isFixedPt_iff_fixedPointFlow_vectorField_eq_zero {T : E → E} {u : ℝ → Unit} {t : ℝ}
    {x : E} :
    IsFixedPt T x ↔ (fixedPointFlow T).vectorField u t x = 0 := by
  exact sub_eq_zero.symm

end FixedPointFlow

end ContinuousSystem

section OneSidedLipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {T : E → E}
  {u : ℝ → Unit} {t : ℝ}

/-- **The fixed-point flow of a Lipschitz map**: the vector field `F = T - id` of the
fixed-point flow has `osL(F) ≤ -(1 - Lip(T))` on `C`, for every regular pairing.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E5.15 (ii). -/
@[blueprint "ctds:ex:discrete-to-continuous-contraction:ii"
  (title := "One-sided Lipschitz bound for the fixed-point vector field")
  (statement := /-- For a regular pairing (\cref{def:regularPairing}), a map $T : E \to E$ and
    $C \subseteq E$, the vector field $F = T - \mathrm{id}$ of the fixed-point flow
    (\cref{def:continuousSystem-fixedPointFlow}) satisfies, on $C$,
    \[ \operatorname{osL}(F) \le -\bigl(1 - \operatorname{Lip}(T)\bigr) \]
    (\cref{ctds:eq:osLip} and \cref{def:lipschitzConstant}), in
    $\mathbb{R} \cup \{\pm\infty\}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E5.15~(ii). -/)
  (proof := /-- $F = T + (-1)\,\mathrm{id}$, so the translation property
    (\cref{ctds:eq:osLip:translation}) with $a = -1$ gives
    $\operatorname{osL}(F) = -1 + \operatorname{osL}(T)$.  On a set with two points or more,
    $\operatorname{osL}(T) \le \operatorname{Lip}(T)$ (\cref{ctds:eq:osLip:product}), which gives
    the bound; on a smaller set $\operatorname{osL}(F) = -\infty$. -/)]
theorem RegularPairing.oneSidedLipschitz_fixedPointFlow_le (p : RegularPairing E) :
    p.oneSidedLipschitz C ((ContinuousSystem.fixedPointFlow T).vectorField u t) ≤
      -(1 - ((Lip T on C : ℝ≥0∞) : EReal)) := by
  rcases C.subsingleton_or_nontrivial with hC | hC
  · -- fewer than two points: `osL(F) = -∞`
    exact iSup₂_le fun x hx => iSup₂_le fun y hy => iSup_le fun hxy => absurd (hC hx hy) hxy
  rcases eq_or_ne (Lip T on C) ⊤ with hL | hL
  · simp [hL]
  -- a finite `Lip(T) = K`
  set K := (Lip T on C).toNNReal
  have hK : ((Lip T on C : ℝ≥0∞) : EReal) = ((K : ℝ) : EReal) := by
    rw [← ENNReal.coe_toNNReal hL]; rfl
  -- `F = T + (-1) id`: the translation property, then `osL(T) ≤ Lip(T)`
  have hF : (ContinuousSystem.fixedPointFlow T).vectorField u t =
      fun x => T x + (-1 : ℝ) • x := by
    ext x; simp [ContinuousSystem.fixedPointFlow, sub_eq_add_neg]
  rw [hF, p.oneSidedLipschitz_add_smul_id, hK]
  calc p.oneSidedLipschitz C T + ((-1 : ℝ) : EReal)
      ≤ ((K : ℝ) : EReal) + ((-1 : ℝ) : EReal) :=
        add_le_add (hK ▸ (p.oneSidedLipschitz_mem_Icc_lipschitzConstant hC).2) le_rfl
    _ = -(1 - ((K : ℝ) : EReal)) := by
        rw [← EReal.coe_one, ← EReal.coe_sub, ← EReal.coe_neg, ← EReal.coe_add]
        congr 1
        ring

end OneSidedLipschitz

section Residual

variable {E : Type*} [NormedAddCommGroup E]

/-- **The residual is at most twice the distance to the fixed points**: for a nonexpansive `T`
with a fixed point, `‖T x - x‖ ≤ 2 dist(x, E_T)` for every `x`, where `E_T` is the fixed-point
set of `T`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.9 (iii). -/
@[blueprint "ctds:thm:fixed-point-flow:iii:residual-le"
  (title := "The residual is at most twice the distance to the fixed points")
  (statement := /-- Let $T : E \to E$ be nonexpansive,
    $\|T(x) - T(y)\| \le \|x - y\|$ for all $x, y$, with nonempty fixed-point set
    $E_T = \{x : T(x) = x\}$.  Then the residual $V_T(x) = \|T(x) - x\|$ and the distance
    $V_{E_T}(x) = \operatorname{dist}(x, E_T)$ to the fixed-point set satisfy
    \[ V_T(x) \le 2\, V_{E_T}(x), \qquad x \in E. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.9~(iii). -/)
  (proof := /-- For $p \in E_T$, nonexpansivity and the triangle inequality give
    $\|T(x) - x\| \le \|T(x) - T(p)\| + \|p - x\| \le 2 \|x - p\|$.  Taking the infimum over
    $p \in E_T$, which is nonempty, gives the bound. -/)]
theorem LipschitzWith.norm_apply_sub_le_two_mul_infDist {T : E → E}
    (hT : LipschitzWith 1 T)
    (hE : (fixedPoints T).Nonempty)
    (x : E) :
    ‖T x - x‖ ≤ 2 * infDist x (fixedPoints T) := by
  -- for every `p ∈ E_T`, `‖T(x) - x‖ ≤ 2 ‖x - p‖`; take the infimum over `p`
  refine (div_le_iff₀' two_pos).1 ((le_infDist hE).2 fun p hp => (div_le_iff₀' two_pos).2 ?_)
  calc ‖T x - x‖ = ‖(T x - T p) + (p - x)‖ := by rw [hp.eq, sub_add_sub_cancel]
    _ ≤ ‖T x - T p‖ + ‖p - x‖ := norm_add_le _ _
    _ ≤ ‖x - p‖ + ‖x - p‖ := by
        rw [norm_sub_rev p]
        gcongr
        simpa using hT.norm_sub_le x p
    _ = 2 * dist x p := by rw [dist_eq_norm]; ring

end Residual

/-! ### Convergence of the fixed-point flow of a nonexpansive map -/

namespace ContinuousSystem

section Nonexpansive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {T : E → E}

omit [CompleteSpace E] in
/-- **The fixed-point flow of a nonexpansive map is infinitesimally nonexpansive**: if `T` is
nonexpansive on `C`, the fixed-point flow `ẋ = T(x) - x` is infinitesimally contracting with
rate `0` on `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.9 (i). -/
@[blueprint "ctds:thm:fixed-point-flow:i"
  (title := "The fixed-point flow of a nonexpansive map is infinitesimally nonexpansive")
  (statement := /-- Let $T : E \to E$ be nonexpansive on $C \subseteq E$,
    $\|T(x) - T(y)\| \le \|x - y\|$ for all $x, y \in C$.  Then the fixed-point flow
    $\dot x = T(x) - x$ (\cref{def:continuousSystem-fixedPointFlow}) is infinitesimally
    nonexpansive on $C$, that is, infinitesimally contracting with rate $0$ on $C$
    (\cref{def:continuousSystem-isInfinitesimallyContractingOn}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.9~(i). -/)
  (proof := /-- At every time, the vector field $F = T - \mathrm{id}$ of the fixed-point flow
    satisfies $\operatorname{osL}(F) \le -(1 - \operatorname{Lip}(T)) \le 0$ on $C$
    (\cref{ctds:ex:discrete-to-continuous-contraction:ii}, for the pairing of the norm), since
    $\operatorname{Lip}(T) \le 1$ on $C$. -/)]
theorem isInfinitesimallyContractingOn_fixedPointFlow {C : Set E} {u : ℝ → Unit}
    (hT : LipschitzOnWith 1 T C) :
    (fixedPointFlow T).IsInfinitesimallyContractingOn u C 0 := by
  refine .of_forall fun t => ?_
  -- `Lip(T) = K ≤ 1` on `C`
  obtain ⟨K, hK, hK1⟩ : ∃ K : NNReal, Lip T on C = K ∧ K ≤ 1 := by
    have hL : Lip T on C ≤ 1 := by simpa using lipschitzConstant_le_iff.2 hT
    exact ⟨_, (ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.one_ne_top hL)).symm,
      by simpa using ENNReal.toNNReal_mono ENNReal.one_ne_top hL⟩
  -- `osL(F) ≤ -(1 - Lip(T)) ≤ 0`, for the pairing of the norm
  refine ((RegularPairing.ofNorm E).oneSidedLipschitz_fixedPointFlow_le).trans ?_
  rw [hK, show ((K : ENNReal) : EReal) = ((K : ℝ) : EReal) from rfl, ← EReal.coe_one,
    ← EReal.coe_sub, ← EReal.coe_neg, EReal.coe_le_coe_iff]
  have hK1' : (K : ℝ) ≤ 1 := hK1
  linarith

omit [CompleteSpace E] in
/-- The fixed-point vector field `T - id` of a nonexpansive `T` has `osL ≤ 0` on `E`. -/
private lemma oneSidedLipschitz_sub_id_nonpos (hT : LipschitzWith 1 T) :
    osL (fun x => T x - x) on univ ≤ 0 := by
  -- the fixed-point flow is infinitesimally nonexpansive: read off the bound at one time
  obtain ⟨t, ht⟩ := (isInfinitesimallyContractingOn_fixedPointFlow (u := fun _ => ())
    (C := univ) hT.lipschitzOnWith).exists
  have ht' : osL (fun x => T x - x) on univ ≤ ((-0 : ℝ) : EReal) := ht
  simpa using ht'

/-- **The distance to the fixed points is a weak Lyapunov function**: for a nonexpansive `T`
with a fixed point, the distance `infDist x (fixedPoints T)` to the fixed-point set is a weak
Lyapunov function for `fixedPoints T` for the fixed-point flow.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.9 (iii). -/
@[blueprint "ctds:thm:fixed-point-flow:iii:weak-lyapunov-distance"
  (title := "The distance to the fixed points is a weak Lyapunov function")
  (statement := /-- Let $T : E \to E$ be nonexpansive with nonempty fixed-point set
    $E_T = \{x : T(x) = x\}$.  Then the distance function
    $V_{E_T}(x) = \operatorname{dist}(x, E_T)$ is a weak Lyapunov function for $E_T$ within $E$
    (\cref{ctds:sec:weakly-contracting:intro:weak-lyapunov}) for the fixed-point flow
    $\dot x = T(x) - x$ (\cref{def:continuousSystem-fixedPointFlow}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.9~(iii). -/)
  (proof := /-- The fixed-point flow is infinitesimally nonexpansive
    (\cref{ctds:thm:fixed-point-flow:i}), its vector field $T - \mathrm{id}$ is continuous, and
    its equilibrium set is $E_T$ (\cref{ctds:ex:discrete-to-continuous-contraction:i}).  So the
    distance to the equilibrium set is a weak Lyapunov function for it
    (\cref{ctds:thm:monotonicity:iii:weak-lyapunov-distance}, with $C = E$). -/)]
theorem isWeakLyapunovFunctionOn_fixedPointFlow_infDist
    (hT : LipschitzWith 1 T)
    (hE : (fixedPoints T).Nonempty) :
    (fixedPointFlow T).IsWeakLyapunovFunctionOn (fun x => infDist x (fixedPoints T))
      (fixedPoints T) univ := by
  obtain ⟨p, hp⟩ := hE
  -- the distance to the equilibrium set `{z | T z - z = 0} = E_T`, with `C = E`
  have h := isWeakLyapunovFunctionOn_infDist_of_oneSidedLipschitz_nonpos (s := fixedPointFlow T)
    (F := fun x => T x - x) (fun _ _ => rfl) (hT.continuous.sub continuous_id).continuousOn
    (oneSidedLipschitz_sub_id_nonpos hT) (mem_univ p) (sub_eq_zero.2 hp)
  have hset : {z ∈ univ | T z - z = 0} = fixedPoints T := by
    ext z
    simp [sub_eq_zero, IsFixedPt]
  rwa [hset] at h

/-- **The residual is a weak Lyapunov function**: for a nonexpansive `T`, the residual
`‖T x - x‖` is a weak Lyapunov function for `fixedPoints T` for the fixed-point flow.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.9 (iii). -/
@[blueprint "ctds:thm:fixed-point-flow:iii:weak-lyapunov-residual"
  (title := "The residual is a weak Lyapunov function")
  (statement := /-- Let $T : E \to E$ be nonexpansive, with fixed-point set
    $E_T = \{x : T(x) = x\}$.  Then the residual $V_T(x) = \|T(x) - x\|$ is a weak Lyapunov
    function for $E_T$ within $E$ (\cref{ctds:sec:weakly-contracting:intro:weak-lyapunov}) for
    the fixed-point flow $\dot x = T(x) - x$ (\cref{def:continuousSystem-fixedPointFlow}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.9~(iii). -/)
  (proof := /-- $V_T$ is continuous, as $T$ is, and nonnegative; it vanishes exactly on $E_T$.
    It is the speed $\|F(x)\|$ of the fixed-point flow, whose vector field $F = T - \mathrm{id}$
    is continuous with $\operatorname{osL}(F) \le 0$ (\cref{ctds:thm:fixed-point-flow:i}), so it
    does not increase along trajectories (\cref{ctds:thm:monotonicity:ii}). -/)]
theorem isWeakLyapunovFunctionOn_fixedPointFlow_norm_apply_sub
    (hT : LipschitzWith 1 T) :
    (fixedPointFlow T).IsWeakLyapunovFunctionOn (fun x => ‖T x - x‖) (fixedPoints T) univ := by
  refine ⟨(hT.continuous.sub continuous_id).norm.continuousOn, fun _ _ => norm_nonneg _, ?_,
    fun t₀ _ t₁ x hx hxC => ?_⟩
  · ext z
    simp [sub_eq_zero, IsFixedPt]
  · -- the speed `‖F(x)‖` of the fixed-point flow, with `F = T - id`, does not increase
    exact IsTrajectoryOn.antitoneOn_norm_apply_of_oneSidedLipschitz_nonpos
      (F := fun x => T x - x) (fun _ _ => rfl) (hT.continuous.sub continuous_id).continuousOn
      (oneSidedLipschitz_sub_id_nonpos hT) hx hxC

end Nonexpansive

section InnerProduct

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {T : E → E} {x : ℝ → E}

/-- Along a trajectory of the fixed-point flow of a nonexpansive `T` on `[0, ∞)`, the distance
`‖x(t) - p‖` to a fixed point `p` does not increase. -/
private lemma IsTrajectoryOn.antitoneOn_norm_sub_of_mem_fixedPoints {x : ℝ → E} {p : E}
    (hT : LipschitzWith 1 T)
    (hp : p ∈ fixedPoints T)
    (hx : (fixedPointFlow T).IsTrajectoryOn (fun _ => ()) x (Ici 0)) :
    AntitoneOn (fun t => ‖x t - p‖) (Ici 0) := fun _ ha b hb hab =>
  IsTrajectoryOn.antitoneOn_norm_sub_of_oneSidedLipschitz_nonpos (F := fun x => T x - x)
    (t₁ := b) (fun _ _ => rfl) (oneSidedLipschitz_sub_id_nonpos hT) (mem_univ p)
    (sub_eq_zero.2 hp) (hx.mono Icc_subset_Ici_self) (mapsTo_univ _ _) ⟨ha, hab⟩ ⟨hb, le_rfl⟩ hab

/-- Along a trajectory of the fixed-point flow of a nonexpansive `T` on `[0, ∞)` that does not
start at a fixed point, `∫ₐᵇ ‖T(x(u)) - x(u)‖² du > 0` for `0 ≤ a < b`: by uniqueness backward in
time, the trajectory never reaches a fixed point. -/
private lemma IsTrajectoryOn.integral_norm_apply_sub_sq_pos {x : ℝ → E} {a b : ℝ}
    (hT : LipschitzWith 1 T)
    (hx : (fixedPointFlow T).IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hx₀ : x 0 ∉ fixedPoints T)
    (ha : 0 ≤ a)
    (hab : a < b) :
    0 < ∫ u in a..b, ‖T (x u) - x u‖ ^ 2 := by
  have hTc : Continuous fun y => T y - y := hT.continuous.sub continuous_id
  have hxc : ContinuousOn x (Ici 0) := hx.continuousOn ordConnected_Ici
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((((hTc.norm.pow 2).comp_continuousOn hxc).mono (Icc_subset_Ici_iff hab.le |>.2 ha))
      |>.intervalIntegrable_of_Icc hab.le) (fun r hr => pow_pos (norm_pos_iff.2 fun hxr => ?_) 2)
    hab
  -- if `x(r)` is a fixed point, then `x` agrees on `[0, r]` with the constant trajectory at it
  have hcurve := (isTrajectoryOn_iff_isIntegralCurveOn_of_continuous (s := fixedPointFlow T)
    (u := fun _ => ()) (by exact hTc.comp continuous_snd) ordConnected_Ici).1 hx
  have heq : EqOn x (fun _ => x r) (Icc 0 r) :=
    ODE_solution_unique_of_mem_Icc_left (v := fun _ y => T y - y) (s := fun _ => univ)
      (fun _ _ => (hT.sub LipschitzWith.id).lipschitzOnWith) (hxc.mono Icc_subset_Ici_self)
      (fun u hu => (hcurve u hu.1.le).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hu.1)))
      (fun _ _ => mem_univ _) continuousOn_const
      (fun u _ => by simpa [hxr] using hasDerivWithinAt_const u (Iic u) (x r))
      (fun _ _ => mem_univ _) rfl
  exact hx₀ (by
    rw [mem_fixedPoints, IsFixedPt, heq ⟨le_rfl, ha.trans hr.1.le⟩]
    exact sub_eq_zero.1 hxr)

/-- **Energy estimate**: along a trajectory segment of the fixed-point flow of a nonexpansive
`T` on `[s, t]`, for every fixed point `p`,
`‖x(t) - p‖² + ∫ₛᵗ ‖T(x(u)) - x(u)‖² du ≤ ‖x(s) - p‖²`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (6.29). -/
@[blueprint "ctds:eq:fixed-point-flow-residual-energy"
  (title := "Energy estimate for the fixed-point flow")
  (statement := /-- Let $E$ be a real Hilbert space, $T : E \to E$ nonexpansive and $p \in E$ a
    fixed point of $T$.  Every trajectory $x$ on $[s, t]$, $s \le t$
    (\cref{def:continuousSystem-isTrajectoryOn}), of the fixed-point flow
    $\dot x = T(x) - x$ (\cref{def:continuousSystem-fixedPointFlow}) satisfies, with the residual
    $V_T(x) = \|T(x) - x\|$,
    \[ \|x(t) - p\|^2 + \int_s^t V_T\bigl(x(u)\bigr)^2\,\mathrm{d}u \le \|x(s) - p\|^2. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(6.29). -/)
  (proof := /-- The vector field $T - \mathrm{id}$ is continuous, so $x$ is a classical
    solution.  Since $T(p) = p$, the polarization identity and nonexpansivity give
    \[ \frac{\mathrm{d}}{\mathrm{d}u}\|x(u) - p\|^2 = 2\langle x(u) - p, T(x(u)) - x(u)\rangle
      = \|T(x(u)) - p\|^2 - \|x(u) - p\|^2 - V_T\bigl(x(u)\bigr)^2
      \le -V_T\bigl(x(u)\bigr)^2. \]
    Integrate from $s$ to $t$; the integrand $V_T(x(u))^2$ is continuous. -/)]
theorem IsTrajectoryOn.norm_sub_sq_add_integral_le {p : E} {s t : ℝ}
    (hT : LipschitzWith 1 T)
    (hp : p ∈ fixedPoints T)
    (hx : (fixedPointFlow T).IsTrajectoryOn (fun _ => ()) x (Icc s t))
    (hst : s ≤ t) :
    ‖x t - p‖ ^ 2 + ∫ u in s..t, ‖T (x u) - x u‖ ^ 2 ≤ ‖x s - p‖ ^ 2 := by
  -- `x` is a classical solution on `[s, t]`, as the field `T - id` is continuous
  have hTc : Continuous fun y => T y - y := hT.continuous.sub continuous_id
  have hxc : ContinuousOn x (Icc s t) := hx.continuousOn ordConnected_Icc
  have hcurve := (isTrajectoryOn_iff_isIntegralCurveOn_of_continuous (s := fixedPointFlow T)
    (u := fun _ => ()) (by exact hTc.comp continuous_snd) ordConnected_Icc).1 hx
  have hint : ∀ g : E → ℝ, Continuous g →
      IntervalIntegrable (fun u => g (x u)) MeasureTheory.volume s t :=
    fun g hg => (hg.comp_continuousOn hxc).intervalIntegrable_of_Icc hst
  -- `d/du ‖x(u) - p‖² = 2⟪x(u) - p, T(x(u)) - x(u)⟫`
  have hderiv : ∀ u ∈ Ioo s t,
      HasDerivAt (fun u => ‖x u - p‖ ^ 2) (2 * inner ℝ (x u - p) (T (x u) - x u)) u :=
    fun u hu => (((hcurve u (Ioo_subset_Icc_self hu)).hasDerivAt
      (Icc_mem_nhds hu.1 hu.2)).sub_const p).norm_sq
  -- polarization and `‖T(y) - p‖ = ‖T(y) - T(p)‖ ≤ ‖y - p‖`
  have hle : ∀ y : E, 2 * inner ℝ (y - p) (T y - y) ≤ -‖T y - y‖ ^ 2 := by
    intro y
    have h := norm_add_sq_real (T y - y) (y - p)
    rw [show T y - y + (y - p) = T y - T p by rw [hp.eq]; abel, real_inner_comm] at h
    have hTyp : ‖T y - T p‖ ≤ ‖y - p‖ := by simpa using hT.norm_sub_le y p
    nlinarith [norm_nonneg (T y - T p)]
  -- integrate from `s` to `t`
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
    (f := fun u => ‖x u - p‖ ^ 2)
    ((continuous_norm.comp_continuousOn (hxc.sub continuousOn_const)).pow 2) hderiv
    (hint (fun y => 2 * inner ℝ (y - p) (T y - y)) (by fun_prop))
  have hmono := intervalIntegral.integral_mono_on hst
    (hint (fun y => 2 * inner ℝ (y - p) (T y - y)) (by fun_prop))
    (hint (fun y => -‖T y - y‖ ^ 2) (by fun_prop)) fun u _ => hle (x u)
  rw [hFTC, intervalIntegral.integral_neg] at hmono
  linarith

/-- **Energy estimate for the distance to the fixed points**: along a trajectory segment of the
fixed-point flow of a nonexpansive `T` with a fixed point, on `[s, t]`,
`dist(x(t), E_T)² + ∫ₛᵗ ‖T(x(u)) - x(u)‖² du ≤ dist(x(s), E_T)²`, where `E_T` is the fixed-point
set.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), proof of Theorem 6.9. -/
@[blueprint "ctds:thm:fixed-point-flow:iii:energy-distance"
  (title := "Energy estimate for the distance to the fixed points")
  (statement := /-- Let $E$ be a real Hilbert space and $T : E \to E$ nonexpansive with
    nonempty fixed-point set $E_T = \{x : T(x) = x\}$.  Every trajectory $x$ on $[s, t]$,
    $s \le t$ (\cref{def:continuousSystem-isTrajectoryOn}), of the fixed-point flow
    $\dot x = T(x) - x$ (\cref{def:continuousSystem-fixedPointFlow}) satisfies, with the residual
    $V_T(x) = \|T(x) - x\|$ and the distance $V_{E_T}(x) = \operatorname{dist}(x, E_T)$,
    \[ V_{E_T}\bigl(x(t)\bigr)^2 + \int_s^t V_T\bigl(x(u)\bigr)^2\,\mathrm{d}u
      \le V_{E_T}\bigl(x(s)\bigr)^2. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    proof of Theorem~6.9. -/)
  (proof := /-- For $p \in E_T$, the energy estimate
    (\cref{ctds:eq:fixed-point-flow-residual-energy}) and
    $V_{E_T}(x(t)) \le \|x(t) - p\|$ give
    $V_{E_T}(x(t))^2 + \int_s^t V_T(x(u))^2\,\mathrm{d}u \le \|x(s) - p\|^2$.  The left side is
    nonnegative; take square roots and the infimum over $p \in E_T$. -/)]
theorem IsTrajectoryOn.infDist_sq_add_integral_le {s t : ℝ}
    (hT : LipschitzWith 1 T)
    (hE : (fixedPoints T).Nonempty)
    (hx : (fixedPointFlow T).IsTrajectoryOn (fun _ => ()) x (Icc s t))
    (hst : s ≤ t) :
    infDist (x t) (fixedPoints T) ^ 2 + ∫ u in s..t, ‖T (x u) - x u‖ ^ 2 ≤
      infDist (x s) (fixedPoints T) ^ 2 := by
  -- for every `p ∈ E_T`, the energy estimate and `dist(x(t), E_T) ≤ ‖x(t) - p‖`; take the
  -- infimum over `p` (of the square roots)
  refine (Real.sqrt_le_left infDist_nonneg).1
    ((le_infDist hE).2 fun p hp => (Real.sqrt_le_left dist_nonneg).2 ?_)
  calc infDist (x t) (fixedPoints T) ^ 2 + ∫ u in s..t, ‖T (x u) - x u‖ ^ 2
      ≤ ‖x t - p‖ ^ 2 + ∫ u in s..t, ‖T (x u) - x u‖ ^ 2 := by
        gcongr
        · exact infDist_nonneg
        · rw [← dist_eq_norm]; exact infDist_le_dist_of_mem hp
    _ ≤ ‖x s - p‖ ^ 2 := hx.norm_sub_sq_add_integral_le hT hp hst
    _ = dist (x s) p ^ 2 := by rw [dist_eq_norm]

/-- **Strict decrease of the distance to a fixed point**: along a trajectory of the fixed-point
flow of a nonexpansive `T` on `[0, ∞)` that does not start at a fixed point (equivalently, is
not stationary), the distance `‖x(t) - p‖` to every fixed point `p` is strictly decreasing; in
particular the distance to the limiting fixed point.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.9 (ii). -/
@[blueprint "ctds:thm:fixed-point-flow:ii:strict-anti"
  (title := "Strict decrease of the distance to a fixed point")
  (statement := /-- Let $E$ be a real Hilbert space, $T : E \to E$ nonexpansive and $p \in E$ a
    fixed point of $T$.  Let $x$ be a trajectory on $[0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}) of the fixed-point flow
    $\dot x = T(x) - x$ (\cref{def:continuousSystem-fixedPointFlow}) that is not stationary,
    that is, $x(0)$ is not a fixed point of $T$.  Then $t \mapsto \|x(t) - p\|$ is strictly
    decreasing on $[0, \infty)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.9~(ii). -/)
  (proof := /-- The vector field $T - \mathrm{id}$ is $2$-Lipschitz, so solutions are unique
    backward in time as well (Gr\"onwall's uniqueness estimate, run backward in time): a
    trajectory at a fixed point at some time $r \ge 0$ was there at
    time $0$.  Hence $V_T(x(u)) > 0$ for every $u \ge 0$, and for $0 \le s < t$ the integral
    $\int_s^t V_T(x(u))^2\,\mathrm{d}u$ of this continuous positive function is positive.  The
    energy estimate on $[s, t]$ (\cref{ctds:eq:fixed-point-flow-residual-energy}) gives
    $\|x(t) - p\|^2 < \|x(s) - p\|^2$. -/)]
theorem IsTrajectoryOn.strictAntiOn_norm_sub_of_mem_fixedPoints {p : E}
    (hT : LipschitzWith 1 T)
    (hp : p ∈ fixedPoints T)
    (hx : (fixedPointFlow T).IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hx₀ : x 0 ∉ fixedPoints T) :
    StrictAntiOn (fun t => ‖x t - p‖) (Ici 0) := by
  intro a ha b hb hab
  -- the energy estimate on `[a, b]`, with a positive integral
  have h := (hx.mono (Icc_subset_Ici_iff hab.le |>.2 ha)).norm_sub_sq_add_integral_le hT hp
    hab.le
  have hpos := hx.integral_norm_apply_sub_sq_pos hT hx₀ ha hab
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith)

/-- **Residual decay**: along a trajectory of the fixed-point flow of a nonexpansive `T` with a
fixed point, on `[0, ∞)`, `‖T(x(t)) - x(t)‖ ≤ 2 dist(x(0), E_T) / √(1 + 4t)`, where `E_T` is the
fixed-point set.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.9 (ii). -/
@[blueprint "ctds:thm:fixed-point-flow:ii:residual-decay"
  (title := "Residual decay along the fixed-point flow")
  (statement := /-- Let $E$ be a real Hilbert space and $T : E \to E$ nonexpansive with
    nonempty fixed-point set $E_T = \{x : T(x) = x\}$.  Every trajectory $x$ on $[0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}) of the fixed-point flow
    $\dot x = T(x) - x$ (\cref{def:continuousSystem-fixedPointFlow}) satisfies, with the residual
    $V_T(x) = \|T(x) - x\|$ and the distance $V_{E_T}(x) = \operatorname{dist}(x, E_T)$,
    \[ V_T\bigl(x(t)\bigr) \le \frac{2\, V_{E_T}\bigl(x(0)\bigr)}{\sqrt{1 + 4t}},
      \qquad t \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.9~(ii). -/)
  (proof := /-- $V_T$ does not increase along the trajectory
    (\cref{ctds:thm:fixed-point-flow:iii:weak-lyapunov-residual}), so
    $t\, V_T(x(t))^2 \le \int_0^t V_T(x(u))^2\,\mathrm{d}u$, and the energy estimate for the
    distance (\cref{ctds:thm:fixed-point-flow:iii:energy-distance}) on $[0, t]$ gives
    $t\, V_T(x(t))^2 + V_{E_T}(x(t))^2 \le V_{E_T}(x(0))^2$.  With
    $V_T \le 2 V_{E_T}$ (\cref{ctds:thm:fixed-point-flow:iii:residual-le}),
    \[ (1 + 4t)\, V_T\bigl(x(t)\bigr)^2 \le 4 V_{E_T}\bigl(x(t)\bigr)^2
      + 4t\, V_T\bigl(x(t)\bigr)^2 \le 4 V_{E_T}\bigl(x(0)\bigr)^2. \] -/)]
theorem IsTrajectoryOn.norm_apply_sub_le_two_mul_infDist_div_sqrt {t : ℝ}
    (hT : LipschitzWith 1 T)
    (hE : (fixedPoints T).Nonempty)
    (hx : (fixedPointFlow T).IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (ht : 0 ≤ t) :
    ‖T (x t) - x t‖ ≤ 2 * infDist (x 0) (fixedPoints T) / √(1 + 4 * t) := by
  have hx₀t := hx.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)
  -- `V_T(x(·))` does not increase: `t V_T(x(t))² ≤ ∫₀ᵗ V_T(x(u))² du`
  have hint : t * ‖T (x t) - x t‖ ^ 2 ≤ ∫ u in (0 : ℝ)..t, ‖T (x u) - x u‖ ^ 2 := by
    have hanti := (isWeakLyapunovFunctionOn_fixedPointFlow_norm_apply_sub hT).antitoneOn 0 le_rfl
      t x hx₀t (mapsTo_univ _ _)
    simpa using intervalIntegral.integral_mono_on ht
      (intervalIntegrable_const :
        IntervalIntegrable (fun _ => ‖T (x t) - x t‖ ^ 2) MeasureTheory.volume 0 t)
      (((hT.continuous.sub continuous_id).norm.pow 2).comp_continuousOn
        (hx₀t.continuousOn ordConnected_Icc) |>.intervalIntegrable_of_Icc ht)
      fun u hu => pow_le_pow_left₀ (norm_nonneg _) (hanti hu ⟨ht, le_rfl⟩ hu.2) 2
  -- `V_T ≤ 2 V_{E_T}` at `x(t)`, then the energy estimate for the distance on `[0, t]`
  have hsq : (1 + 4 * t) * ‖T (x t) - x t‖ ^ 2 ≤ (2 * infDist (x 0) (fixedPoints T)) ^ 2 :=
    calc (1 + 4 * t) * ‖T (x t) - x t‖ ^ 2
        = ‖T (x t) - x t‖ ^ 2 + 4 * (t * ‖T (x t) - x t‖ ^ 2) := by ring
      _ ≤ (2 * infDist (x t) (fixedPoints T)) ^ 2 +
            4 * ∫ u in (0 : ℝ)..t, ‖T (x u) - x u‖ ^ 2 := by
          gcongr
          exact hT.norm_apply_sub_le_two_mul_infDist hE (x t)
      _ ≤ (2 * infDist (x 0) (fixedPoints T)) ^ 2 := by
          linarith [hx₀t.infDist_sq_add_integral_le hT hE ht]
  -- take square roots
  have h14 : 0 < 1 + 4 * t := by linarith
  calc ‖T (x t) - x t‖ ≤ √((2 * infDist (x 0) (fixedPoints T)) ^ 2 / (1 + 4 * t)) :=
        Real.le_sqrt_of_sq_le ((le_div_iff₀' h14).2 hsq)
    _ = 2 * infDist (x 0) (fixedPoints T) / √(1 + 4 * t) := by
        rw [Real.sqrt_div' _ h14.le, Real.sqrt_sq (mul_nonneg zero_le_two infDist_nonneg)]

/-- **The residual tends to zero**: along a trajectory of the fixed-point flow of a nonexpansive
`T` with a fixed point, on `[0, ∞)`, `‖T(x(t)) - x(t)‖ → 0`; the trajectory is asymptotically
regular.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.9 (iii). -/
@[blueprint "ctds:thm:fixed-point-flow:iii:tendsto-residual"
  (title := "The residual tends to zero along the fixed-point flow")
  (statement := /-- Let $E$ be a real Hilbert space and $T : E \to E$ nonexpansive with
    nonempty fixed-point set.  Along every trajectory $x$ on $[0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}) of the fixed-point flow
    $\dot x = T(x) - x$ (\cref{def:continuousSystem-fixedPointFlow}), the residual
    $V_T(x) = \|T(x) - x\|$ satisfies $V_T(x(t)) \to 0$ as $t \to \infty$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.9~(iii). -/)
  (proof := /-- Squeeze $V_T(x(t))$ between $0$ and the bound
    $2 V_{E_T}(x(0)) / \sqrt{1 + 4t}$ of \cref{ctds:thm:fixed-point-flow:ii:residual-decay},
    which tends to $0$. -/)]
theorem IsTrajectoryOn.tendsto_norm_apply_sub
    (hT : LipschitzWith 1 T)
    (hE : (fixedPoints T).Nonempty)
    (hx : (fixedPointFlow T).IsTrajectoryOn (fun _ => ()) x (Ici 0)) :
    Tendsto (fun t => ‖T (x t) - x t‖) atTop (𝓝 0) := by
  -- squeeze between `0` and `2 V_{E_T}(x(0)) / √(1 + 4t) → 0`
  have hlim : Tendsto (fun t : ℝ => 2 * infDist (x 0) (fixedPoints T) / √(1 + 4 * t)) atTop
      (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop four_pos)))
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact hx.norm_apply_sub_le_two_mul_infDist_div_sqrt hT hE ht

/-- **Strict decrease of the distance to the fixed points**: along a trajectory of the
fixed-point flow of a nonexpansive `T` with a fixed point, on `[0, ∞)`, that does not start at a
fixed point (equivalently, is not stationary), the distance `dist(x(t), E_T)` to the fixed-point
set is strictly decreasing.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.9 (iii). -/
@[blueprint "ctds:thm:fixed-point-flow:iii:strict-anti"
  (title := "Strict decrease of the distance to the fixed points")
  (statement := /-- Let $E$ be a real Hilbert space and $T : E \to E$ nonexpansive with
    nonempty fixed-point set $E_T = \{x : T(x) = x\}$.  Let $x$ be a trajectory on
    $[0, \infty)$ (\cref{def:continuousSystem-isTrajectoryOn}) of the fixed-point flow
    $\dot x = T(x) - x$ (\cref{def:continuousSystem-fixedPointFlow}) that is not stationary, that
    is, $x(0) \notin E_T$.  Then $t \mapsto V_{E_T}(x(t)) = \operatorname{dist}(x(t), E_T)$ is
    strictly decreasing on $[0, \infty)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.9~(iii). -/)
  (proof := /-- As in \cref{ctds:thm:fixed-point-flow:ii:strict-anti}, backward uniqueness
    gives $\int_s^t V_T(x(u))^2\,\mathrm{d}u > 0$ for $0 \le s < t$; the energy estimate for the
    distance on $[s, t]$ (\cref{ctds:thm:fixed-point-flow:iii:energy-distance}) gives
    $V_{E_T}(x(t))^2 < V_{E_T}(x(s))^2$. -/)]
theorem IsTrajectoryOn.strictAntiOn_infDist_fixedPoints
    (hT : LipschitzWith 1 T)
    (hE : (fixedPoints T).Nonempty)
    (hx : (fixedPointFlow T).IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hx₀ : x 0 ∉ fixedPoints T) :
    StrictAntiOn (fun t => infDist (x t) (fixedPoints T)) (Ici 0) := by
  intro a ha b hb hab
  -- the energy estimate for the distance on `[a, b]`, with a positive integral
  have h := (hx.mono (Icc_subset_Ici_iff hab.le |>.2 ha)).infDist_sq_add_integral_le hT hE
    hab.le
  have hpos := hx.integral_norm_apply_sub_sq_pos hT hx₀ ha hab
  exact (pow_lt_pow_iff_left₀ infDist_nonneg infDist_nonneg two_ne_zero).1 (by linarith)

/-- **Exponential decay of the distance to the fixed points under a linear error bound**: let `T`
be nonexpansive and satisfy the linear error bound `σ dist(y, E_T) ≤ ‖T y - y‖` on a set `K`,
with `σ ≥ 0`.  Along a trajectory of the fixed-point flow on `[0, ∞)` with values in `K`,
`dist(x(t), E_T) ≤ e^{-σ²t/2} dist(x(0), E_T)`.  `K = univ` is the global error bound; a
forward invariant `K` containing `x(0)` gives the bound for the trajectories starting there.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.9 (iv). -/
@[blueprint "ctds:thm:fixed-point-flow:iv"
  (title := "Linear error bound: exponential decay of the distance to the fixed points")
  (statement := /-- Let $E$ be a real Hilbert space, $T : E \to E$ nonexpansive with
    fixed-point set $E_T = \{x : T(x) = x\}$, residual $V_T(x) = \|T(x) - x\|$ and distance
    $V_{E_T}(x) = \operatorname{dist}(x, E_T)$, and assume the linear error bound
    \[ \sigma\, V_{E_T}(y) \le V_T(y), \qquad y \in K, \]
    on a set $K \subseteq E$, for some $\sigma \ge 0$ ($K = E$ is the global error bound).
    Every trajectory $x$ on $[0, \infty)$ (\cref{def:continuousSystem-isTrajectoryOn}) of the
    fixed-point flow $\dot x = T(x) - x$ (\cref{def:continuousSystem-fixedPointFlow}) with
    values in $K$ satisfies
    \[ V_{E_T}\bigl(x(t)\bigr) \le e^{-\sigma^2 t/2}\, V_{E_T}\bigl(x(0)\bigr),
      \qquad t \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.9~(iv). -/)
  (proof := /-- If $E_T$ is empty both sides vanish.  Otherwise let
    $d(t) = V_{E_T}(x(t))$, continuous since $V_{E_T}$ is $1$-Lipschitz.  The energy estimate
    for the distance on $[s, s + h]$ (\cref{ctds:thm:fixed-point-flow:iii:energy-distance}),
    divided by $h$, with $h \to 0^{+}$, continuity of $V_T(x(\cdot))$ and the error bound at
    $x(s) \in K$, gives
    \[ D^{+}(d^2)(s) \le -V_T\bigl(x(s)\bigr)^2 \le -\sigma^2 d(s)^2, \qquad s \ge 0. \]
    The Gr\"onwall--Bellman comparison lemma (\cref{ctds:ex:comparison-lemma:i}) gives
    $d(t)^2 \le e^{-\sigma^2 t} d(0)^2$; take square roots. -/)]
theorem IsTrajectoryOn.infDist_fixedPoints_le_exp {K : Set E} {σ t : ℝ}
    (hT : LipschitzWith 1 T)
    (hσ : 0 ≤ σ)
    (hbound : ∀ y ∈ K, σ * infDist y (fixedPoints T) ≤ ‖T y - y‖)
    (hx : (fixedPointFlow T).IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hxK : MapsTo x (Ici 0) K)
    (ht : 0 ≤ t) :
    infDist (x t) (fixedPoints T) ≤ Real.exp (-σ ^ 2 * t / 2) * infDist (x 0) (fixedPoints T) := by
  rcases (fixedPoints T).eq_empty_or_nonempty with hE | hE
  · simp [hE]
  have hxc : ContinuousOn x (Ici 0) := hx.continuousOn ordConnected_Ici
  -- `D⁺ (d²)(τ) ≤ -V_T(x(τ))² ≤ -σ² d(τ)²`, with `d(τ) = dist(x(τ), E_T)`
  have hD : ∀ τ ∈ Ico 0 (t + 1), D⁺ (fun τ => infDist (x τ) (fixedPoints T) ^ 2) τ ≤
      ((-σ ^ 2) * infDist (x τ) (fixedPoints T) ^ 2 + 0 : ℝ) := by
    intro τ hτ
    refine (diniDerivRight_le_of_add_integral_le
      ((((hT.continuous.sub continuous_id).norm.pow 2).comp_continuousOn hxc).mono
        (Ici_subset_Ici.2 hτ.1)) ?_).trans (EReal.coe_le_coe_iff.2 ?_)
    · filter_upwards [self_mem_nhdsWithin] with z (hz : τ < z)
      exact (hx.mono (Icc_subset_Ici_iff hz.le |>.2 hτ.1)).infDist_sq_add_integral_le hT hE hz.le
    · -- the error bound at `x(τ) ∈ K`: `σ d(τ) ≤ V_T(x(τ))`
      change -‖T (x τ) - x τ‖ ^ 2 ≤ -σ ^ 2 * infDist (x τ) (fixedPoints T) ^ 2 + 0
      rw [add_zero, neg_mul, ← mul_pow, neg_le_neg_iff]
      exact pow_le_pow_left₀ (mul_nonneg hσ infDist_nonneg) (hbound (x τ) (hxK hτ.1)) 2
  -- the comparison lemma: `d(t)² ≤ e^{-σ² t} d(0)²`; take square roots
  have h := gronwall_bellman_comparison (a := fun _ => -σ ^ 2) (b := fun _ => 0) continuousOn_const
    continuousOn_const (((continuous_infDist_pt _).comp_continuousOn hxc).pow 2 |>.mono
      Ico_subset_Ici_self) hD t ⟨ht, by linarith⟩
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_zero,
    intervalIntegral.integral_zero, add_zero] at h
  refine (pow_le_pow_iff_left₀ infDist_nonneg
    (mul_nonneg (Real.exp_pos _).le infDist_nonneg) two_ne_zero).1 ?_
  calc infDist (x t) (fixedPoints T) ^ 2
      ≤ Real.exp (t * -σ ^ 2) * infDist (x 0) (fixedPoints T) ^ 2 := h
    _ = (Real.exp (-σ ^ 2 * t / 2) * infDist (x 0) (fixedPoints T)) ^ 2 := by
        rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
        ring_nf

/-- **Exponential convergence to the limiting fixed point under a linear error bound**: under
the hypotheses of `IsTrajectoryOn.infDist_fixedPoints_le_exp`, with a fixed point, if
`x(t) → x^∞` then `‖x(t) - x^∞‖ ≤ 2 e^{-σ²t/2} dist(x(0), E_T)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.9 (iv). -/
@[blueprint "ctds:thm:fixed-point-flow:iv:limit"
  (title := "Linear error bound: exponential convergence to the limiting fixed point")
  (statement := /-- Let $E$ be a real Hilbert space, $T : E \to E$ nonexpansive with nonempty
    fixed-point set $E_T = \{x : T(x) = x\}$, residual $V_T(x) = \|T(x) - x\|$ and distance
    $V_{E_T}(x) = \operatorname{dist}(x, E_T)$, and assume the linear error bound
    $\sigma V_{E_T}(y) \le V_T(y)$ for $y \in K$, for some $\sigma \ge 0$.  Every trajectory $x$
    on $[0, \infty)$ (\cref{def:continuousSystem-isTrajectoryOn}) of the fixed-point flow
    $\dot x = T(x) - x$ (\cref{def:continuousSystem-fixedPointFlow}) with values in $K$ and
    with $x(t) \to x^{\infty}$ as $t \to \infty$ satisfies
    \[ \|x(t) - x^{\infty}\| \le 2 e^{-\sigma^2 t/2}\, V_{E_T}\bigl(x(0)\bigr),
      \qquad t \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.9~(iv). -/)
  (proof := /-- Fix $t \ge 0$ and $p \in E_T$.  The distance $\tau \mapsto \|x(\tau) - p\|$
    does not increase (\cref{ctds:thm:monotonicity:iii}, with
    \cref{ctds:thm:fixed-point-flow:i}) and $x(\tau) \to x^{\infty}$, so
    $\|x^{\infty} - p\| \le \|x(t) - p\|$ and
    $\|x(t) - x^{\infty}\| \le \|x(t) - p\| + \|x^{\infty} - p\| \le 2 \|x(t) - p\|$.  Take the
    infimum over $p \in E_T$, $\|x(t) - x^{\infty}\| \le 2 V_{E_T}(x(t))$, and use
    \cref{ctds:thm:fixed-point-flow:iv}. -/)]
theorem IsTrajectoryOn.norm_sub_le_two_mul_exp {K : Set E} {σ t : ℝ} {xinf : E}
    (hT : LipschitzWith 1 T)
    (hE : (fixedPoints T).Nonempty)
    (hσ : 0 ≤ σ)
    (hbound : ∀ y ∈ K, σ * infDist y (fixedPoints T) ≤ ‖T y - y‖)
    (hx : (fixedPointFlow T).IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hxK : MapsTo x (Ici 0) K)
    (hlim : Tendsto x atTop (𝓝 xinf))
    (ht : 0 ≤ t) :
    ‖x t - xinf‖ ≤ 2 * Real.exp (-σ ^ 2 * t / 2) * infDist (x 0) (fixedPoints T) := by
  -- for every `p ∈ E_T`, `‖x(t) - x^∞‖ ≤ ‖x(t) - p‖ + ‖x^∞ - p‖ ≤ 2 ‖x(t) - p‖`, as `‖x(τ) - p‖`
  -- does not increase; take the infimum over `p`
  have h : ‖x t - xinf‖ ≤ 2 * infDist (x t) (fixedPoints T) := by
    refine (div_le_iff₀' two_pos).1 ((le_infDist hE).2 fun p hp => (div_le_iff₀' two_pos).2 ?_)
    have hlimp : ‖xinf - p‖ ≤ ‖x t - p‖ :=
      le_of_tendsto ((hlim.sub_const p).norm) (by
        filter_upwards [eventually_ge_atTop t] with τ hτ
        exact hx.antitoneOn_norm_sub_of_mem_fixedPoints hT hp ht (ht.trans hτ) hτ)
    calc ‖x t - xinf‖ ≤ ‖x t - p‖ + ‖xinf - p‖ := by
          simpa only [dist_eq_norm] using dist_triangle_right (x t) xinf p
      _ ≤ 2 * dist (x t) p := by rw [dist_eq_norm]; linarith
  calc ‖x t - xinf‖ ≤ 2 * infDist (x t) (fixedPoints T) := h
    _ ≤ 2 * (Real.exp (-σ ^ 2 * t / 2) * infDist (x 0) (fixedPoints T)) := by
        gcongr; exact hx.infDist_fixedPoints_le_exp hT hσ hbound hxK ht
    _ = 2 * Real.exp (-σ ^ 2 * t / 2) * infDist (x 0) (fixedPoints T) := by ring

/-- **Exponential decay of the residual under a linear error bound**: under the hypotheses of
`IsTrajectoryOn.infDist_fixedPoints_le_exp`, with a fixed point,
`‖T(x(t)) - x(t)‖ ≤ 2 e^{-σ²t/2} dist(x(0), E_T)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.9 (iv). -/
@[blueprint "ctds:thm:fixed-point-flow:iv:residual"
  (title := "Linear error bound: exponential decay of the residual")
  (statement := /-- Let $E$ be a real Hilbert space, $T : E \to E$ nonexpansive with nonempty
    fixed-point set $E_T = \{x : T(x) = x\}$, residual $V_T(x) = \|T(x) - x\|$ and distance
    $V_{E_T}(x) = \operatorname{dist}(x, E_T)$, and assume the linear error bound
    $\sigma V_{E_T}(y) \le V_T(y)$ for $y \in K$, for some $\sigma \ge 0$.  Every trajectory $x$
    on $[0, \infty)$ (\cref{def:continuousSystem-isTrajectoryOn}) of the fixed-point flow
    $\dot x = T(x) - x$ (\cref{def:continuousSystem-fixedPointFlow}) with values in $K$
    satisfies
    \[ V_T\bigl(x(t)\bigr) \le 2 e^{-\sigma^2 t/2}\, V_{E_T}\bigl(x(0)\bigr),
      \qquad t \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.9~(iv). -/)
  (proof := /-- $V_T(x(t)) \le 2 V_{E_T}(x(t))$
    (\cref{ctds:thm:fixed-point-flow:iii:residual-le}) and
    \cref{ctds:thm:fixed-point-flow:iv}. -/)]
theorem IsTrajectoryOn.norm_apply_sub_le_two_mul_exp {K : Set E} {σ t : ℝ}
    (hT : LipschitzWith 1 T)
    (hE : (fixedPoints T).Nonempty)
    (hσ : 0 ≤ σ)
    (hbound : ∀ y ∈ K, σ * infDist y (fixedPoints T) ≤ ‖T y - y‖)
    (hx : (fixedPointFlow T).IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hxK : MapsTo x (Ici 0) K)
    (ht : 0 ≤ t) :
    ‖T (x t) - x t‖ ≤ 2 * Real.exp (-σ ^ 2 * t / 2) * infDist (x 0) (fixedPoints T) := by
  calc ‖T (x t) - x t‖ ≤ 2 * infDist (x t) (fixedPoints T) :=
        hT.norm_apply_sub_le_two_mul_infDist hE (x t)
    _ ≤ 2 * (Real.exp (-σ ^ 2 * t / 2) * infDist (x 0) (fixedPoints T)) := by
        gcongr; exact hx.infDist_fixedPoints_le_exp hT hσ hbound hxK ht
    _ = 2 * Real.exp (-σ ^ 2 * t / 2) * infDist (x 0) (fixedPoints T) := by ring

end InnerProduct

section FiniteDimensional

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {T : E → E} {x : ℝ → E}

/-- **Convergence of the fixed-point flow**: in a finite-dimensional real inner product space,
every trajectory of the fixed-point flow of a nonexpansive `T` with a fixed point, on `[0, ∞)`,
converges to a fixed point of `T` (its limiting fixed point).

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.9 (ii). -/
@[blueprint "ctds:thm:fixed-point-flow:ii"
  (title := "Convergence of continuous-time fixed-point flows")
  (statement := /-- Let $E$ be a finite-dimensional real inner product space (for instance
    $\mathbb{R}^n$ with a weighted Euclidean norm) and $T : E \to E$ nonexpansive with nonempty
    fixed-point set $E_T = \{x : T(x) = x\}$.  Every trajectory $x$ on $[0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}) of the fixed-point flow
    $\dot x = T(x) - x$ (\cref{def:continuousSystem-fixedPointFlow}) converges to a limiting
    fixed point $x^{\infty} \in E_T$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.9~(ii). -/)
  (proof := /-- For each $p \in E_T$, $t \mapsto \|x(t) - p\|$ does not increase
    (\cref{ctds:thm:monotonicity:iii}, with \cref{ctds:thm:fixed-point-flow:i}), so $x$ is
    bounded and $E_T$, closed by continuity of $T$, attracts it in the following sense.
    Boundedness gives $t_j \to \infty$ with $x(t_j) \to x^{\infty}$; continuity of $T$ and
    $V_T(x(t)) \to 0$ (\cref{ctds:thm:fixed-point-flow:iii:tendsto-residual}) give
    $T(x^{\infty}) = x^{\infty}$.  The distance $\|x(t) - x^{\infty}\|$ does not increase and
    tends to $0$ along $t_j$, so it tends to $0$.  (Equivalently: the Fej\'er-monotone curve
    $x$ has an $\omega$-limit point in $E_T$, and
    \cref{lem:exists-tendsto-of-antitoneOn-dist} applies.) -/)]
theorem IsTrajectoryOn.exists_mem_fixedPoints_tendsto
    (hT : LipschitzWith 1 T)
    (hE : (fixedPoints T).Nonempty)
    (hx : (fixedPointFlow T).IsTrajectoryOn (fun _ => ()) x (Ici 0)) :
    ∃ xinf ∈ fixedPoints T, Tendsto x atTop (𝓝 xinf) := by
  obtain ⟨p, hp⟩ := hE
  -- `x` is bounded, as `‖x(t) - p‖` does not increase, so it has an ω-limit point `q`
  have hbdd : Bornology.IsBounded (x '' Ici 0) := by
    refine (isBounded_closedBall (x := p) (r := ‖x 0 - p‖)).subset ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [mem_closedBall, dist_eq_norm]
    exact hx.antitoneOn_norm_sub_of_mem_fixedPoints hT hp self_mem_Ici ht ht
  obtain ⟨q, hq⟩ := nonempty_omegaLimitSet_of_isBounded hbdd
  -- `q` is a fixed point: `V_T` is continuous and `V_T(x(t)) → 0`
  have hqfix : q ∈ fixedPoints T := sub_eq_zero.1 <| norm_eq_zero.1 <|
    eq_of_tendsto_of_mem_omegaLimitSet (g := fun y => ‖T y - y‖)
      (hT.continuous.sub continuous_id).norm.continuousAt
      (hx.tendsto_norm_apply_sub hT ⟨p, hp⟩) hq
  -- `‖x(t) - q‖` does not increase and is frequently small, so it tends to `0`
  refine ⟨q, hqfix, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  have h := tendsto_infDist_of_antitoneOn (S := {q}) (t₀ := 0) (fun a ha b hb hab => by
    simpa [infDist_singleton, dist_eq_norm] using
      hx.antitoneOn_norm_sub_of_mem_fixedPoints hT hqfix ha hb hab) ⟨q, hq, rfl⟩
  simpa [infDist_singleton] using h

/-- **The distance to the fixed points tends to zero**: in a finite-dimensional real inner
product space, along every trajectory of the fixed-point flow of a nonexpansive `T` on
`[0, ∞)`, `dist(x(t), E_T) → 0`, where `E_T` is the fixed-point set.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.9 (iii). -/
@[blueprint "ctds:thm:fixed-point-flow:iii:tendsto-distance"
  (title := "The distance to the fixed points tends to zero along the fixed-point flow")
  (statement := /-- Let $E$ be a finite-dimensional real inner product space and $T : E \to E$
    nonexpansive with fixed-point set $E_T = \{x : T(x) = x\}$.  Along every trajectory $x$ on
    $[0, \infty)$ (\cref{def:continuousSystem-isTrajectoryOn}) of the fixed-point flow
    $\dot x = T(x) - x$ (\cref{def:continuousSystem-fixedPointFlow}), the distance
    $V_{E_T}(x) = \operatorname{dist}(x, E_T)$ satisfies $V_{E_T}(x(t)) \to 0$ as
    $t \to \infty$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.9~(iii). -/)
  (proof := /-- If $E_T$ is empty, $V_{E_T}$ vanishes identically.  Otherwise $x(t) \to
    x^{\infty} \in E_T$ (\cref{ctds:thm:fixed-point-flow:ii}) and
    $0 \le V_{E_T}(x(t)) \le \|x(t) - x^{\infty}\| \to 0$. -/)]
theorem IsTrajectoryOn.tendsto_infDist_fixedPoints
    (hT : LipschitzWith 1 T)
    (hx : (fixedPointFlow T).IsTrajectoryOn (fun _ => ()) x (Ici 0)) :
    Tendsto (fun t => infDist (x t) (fixedPoints T)) atTop (𝓝 0) := by
  rcases (fixedPoints T).eq_empty_or_nonempty with hE | hE
  · simp [hE]
  -- `0 ≤ V_{E_T}(x(t)) ≤ ‖x(t) - x^∞‖ → 0`
  obtain ⟨xinf, hxinf, hlim⟩ := hx.exists_mem_fixedPoints_tendsto hT hE
  exact squeeze_zero (fun _ => infDist_nonneg) (fun _ => infDist_le_dist_of_mem hxinf)
    (tendsto_iff_dist_tendsto_zero.1 hlim)

end FiniteDimensional

end ContinuousSystem

/-! ## Discrete time -/

section ConvexCombination

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The convex-combination identity**: in a real inner product space,
`‖(1 - α) u + α v‖² = (1 - α) ‖u‖² + α ‖v‖² - α (1 - α) ‖u - v‖²`.  At `α = 1/2` it is the
parallelogram identity.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (6.44). -/
@[blueprint "ctds:eq:convex-combination-identity"
  (title := "Convex-combination identity")
  (statement := /-- Let $E$ be a real inner product space.  For all $u, v \in E$ and
    $\alpha \in \mathbb{R}$,
    \[ \|(1 - \alpha) u + \alpha v\|^2
      = (1 - \alpha) \|u\|^2 + \alpha \|v\|^2 - \alpha (1 - \alpha) \|u - v\|^2. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(6.44). -/)
  (proof := /-- Expand $\|u + \alpha (v - u)\|^2 = \|u\|^2 + 2\alpha \langle u, v - u\rangle
    + \alpha^2 \|v - u\|^2$ and write
    $2 \langle u, v - u\rangle = \|v\|^2 - \|u\|^2 - \|v - u\|^2$ by the polarization identity;
    collect terms. -/)]
theorem norm_one_sub_smul_add_smul_sq (u v : E) (α : ℝ) :
    ‖(1 - α) • u + α • v‖ ^ 2 =
      (1 - α) * ‖u‖ ^ 2 + α * ‖v‖ ^ 2 - α * (1 - α) * ‖u - v‖ ^ 2 := by
  -- `‖u + α (v - u)‖² = ‖u‖² + 2α ⟪u, v - u⟫ + α² ‖v - u‖²`
  rw [show (1 - α) • u + α • v = u + α • (v - u) by module, norm_add_sq_real, norm_smul,
    inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_rev u v]
  -- `2 ⟪u, v - u⟫ = ‖v‖² - ‖u‖² - ‖v - u‖²`
  have h := norm_add_sq_real u (v - u)
  rw [add_sub_cancel] at h
  linear_combination (-α) * h

end ConvexCombination

namespace DiscreteSystem

section AveragedIteration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The averaged iteration** of a map `T : E → E` with relaxation parameter `α`: the input-free
time-invariant system `x⁺ = (1 - α) x + α T(x)`, whose next-state map is the averaged map
`T_α = (1 - α) id + α T`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (6.40). -/
@[blueprint "ctds:eq:averaged-weak-iteration"
  (title := "Averaged iteration")
  (statement := /-- Let $T : E \to E$ and $\alpha \in \mathbb{R}$, the \emph{relaxation
    parameter}.  The \emph{averaged map} is $T_\alpha = (1 - \alpha)\,\mathrm{id} + \alpha T$, and
    the \emph{averaged iteration} is the time-invariant discrete-time system without input
    (\cref{def:discreteSystem-timeInvariant})
    \[ x(k+1) = T_\alpha\bigl(x(k)\bigr) = (1 - \alpha)\, x(k) + \alpha\, T\bigl(x(k)\bigr). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(6.40). -/)]
def averagedIteration (T : E → E) (α : ℝ) : DiscreteSystem E Unit Unit :=
  timeInvariant (fun x _ => (1 - α) • x + α • T x) (fun _ _ => ())

end AveragedIteration

section Nonexpansive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E → E} {α : ℝ}
  {x : ℕ → E}

/-- The averaged map moves a point by `α` times the residual: `T_α(y) - y = α (T(y) - y)`. -/
private lemma averagedIteration_vectorField_sub (u : ℕ → Unit) (k : ℕ) (y : E) :
    (averagedIteration T α).vectorField u k y - y = α • (T y - y) := by
  simp only [averagedIteration, vectorField_apply, timeInvariant_F]
  module

/-- For `α = 0` the averaged iteration is `x⁺ = x`: every function of the state is constant, hence
nonincreasing, along a trajectory segment. -/
private lemma antitoneOn_of_averagedIteration_zero {V : E → ℝ} {k₀ k₁ : ℕ}
    (hx : (averagedIteration T 0).IsTrajectoryOn (fun _ => ()) x (Ico k₀ k₁)) :
    AntitoneOn (fun k => V (x k)) (Icc k₀ k₁) := by
  refine antitoneOn_of_add_one_le ordConnected_Icc fun k _ hk hk' => ?_
  rw [hx k ⟨hk.1, hk'.2⟩]
  simp [averagedIteration]

/-- **The averaged iteration of a nonexpansive map is nonexpansive**: if `T` is nonexpansive on
`C` and `0 ≤ α ≤ 1`, the averaged iteration `x⁺ = (1 - α) x + α T(x)` is contracting with factor
`1` on `C`: the averaged map is nonexpansive on `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.18 (i). -/
@[blueprint "ctds:thm:averaged-iteration:i"
  (title := "The averaged map of a nonexpansive map is nonexpansive")
  (statement := /-- Let $T : E \to E$ be nonexpansive on $C \subseteq E$,
    $\|T(x) - T(y)\| \le \|x - y\|$ for all $x, y \in C$, and $0 \le \alpha \le 1$.  Then the
    averaged iteration $x(k+1) = T_\alpha(x(k))$ (\cref{ctds:eq:averaged-weak-iteration}) is
    nonexpansive on $C$, that is, contracting with factor $1$ on $C$
    (\cref{ctds:def:discrete-contractivity}): the averaged map
    $T_\alpha = (1 - \alpha)\,\mathrm{id} + \alpha T$ is nonexpansive on $C$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.18~(i). -/)
  (proof := /-- For $x, y \in C$, the triangle inequality, $1 - \alpha \ge 0$, $\alpha \ge 0$ and
    nonexpansivity of $T$ give
    \[ \|T_\alpha(x) - T_\alpha(y)\| \le (1 - \alpha) \|x - y\| + \alpha \|T(x) - T(y)\|
      \le \|x - y\|. \]
    So the next-state map has Lipschitz constant at most $1$ on $C$
    (\cref{lem:lipschitzConstant-le-iff}). -/)]
theorem isContractingOn_averagedIteration {C : Set E} {u : ℕ → Unit}
    (hT : LipschitzOnWith 1 T C)
    (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) :
    (averagedIteration T α).IsContractingOn u C 1 := by
  refine fun k => lipschitzConstant_le_iff.2 (LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_)
  -- `‖T_α(y) - T_α(z)‖ ≤ (1 - α) ‖y - z‖ + α ‖T(y) - T(z)‖ ≤ ‖y - z‖`
  have hTyz : ‖T y - T z‖ ≤ ‖y - z‖ := by simpa using hT.norm_sub_le hy hz
  simp only [averagedIteration, vectorField_apply, timeInvariant_F, dist_eq_norm, NNReal.coe_one,
    one_mul]
  calc ‖(1 - α) • y + α • T y - ((1 - α) • z + α • T z)‖
      = ‖(1 - α) • (y - z) + α • (T y - T z)‖ := by congr 1; module
    _ ≤ (1 - α) * ‖y - z‖ + α * ‖T y - T z‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hα₁), Real.norm_of_nonneg hα₀]
    _ ≤ (1 - α) * ‖y - z‖ + α * ‖y - z‖ := by gcongr
    _ = ‖y - z‖ := by ring

/-- **The averaged map has the fixed points of `T`**: for `α ≠ 0`, the fixed points of the
next-state map `T_α = (1 - α) id + α T` of the averaged iteration are those of `T`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.18 (i). -/
@[blueprint "ctds:thm:averaged-iteration:i:fixed-points"
  (title := "The averaged map has the same fixed points")
  (statement := /-- Let $T : E \to E$ and $\alpha \neq 0$.  The averaged map
    $T_\alpha = (1 - \alpha)\,\mathrm{id} + \alpha T$, the next-state map of the averaged
    iteration (\cref{ctds:eq:averaged-weak-iteration}), has the same fixed points as $T$:
    $E_{T_\alpha} = E_T$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.18~(i). -/)
  (proof := /-- $T_\alpha(x) - x = \alpha \bigl(T(x) - x\bigr)$, which vanishes exactly when
    $T(x) = x$, since $\alpha \neq 0$. -/)]
theorem fixedPoints_averagedIteration_vectorField {u : ℕ → Unit} {k : ℕ}
    (hα : α ≠ 0) :
    fixedPoints ((averagedIteration T α).vectorField u k) = fixedPoints T := by
  -- `T_α(y) - y = α (T(y) - y)` vanishes exactly when `T(y) = y`
  ext y
  rw [mem_fixedPoints, mem_fixedPoints, IsFixedPt, IsFixedPt, ← sub_eq_zero,
    averagedIteration_vectorField_sub, smul_eq_zero, sub_eq_zero, or_iff_right hα]

/-- **Step size of the averaged iteration**: along a trajectory of the averaged iteration with
`α ≥ 0`, `‖x(k+1) - x(k)‖ = α ‖T(x(k)) - x(k)‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.18 (ii). -/
@[blueprint "ctds:thm:averaged-iteration:ii:step-size"
  (title := "Step size of the averaged iteration")
  (statement := /-- Let $T : E \to E$ and $\alpha \ge 0$.  Every trajectory $x$
    (\cref{def:discreteSystem-isTrajectory}) of the averaged iteration
    $x(k+1) = T_\alpha(x(k))$ (\cref{ctds:eq:averaged-weak-iteration}) satisfies, with the
    residual $V_T(x) = \|T(x) - x\|$,
    \[ \|x(k+1) - x(k)\| = \alpha\, V_T\bigl(x(k)\bigr), \qquad k \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.18~(ii). -/)
  (proof := /-- $x(k+1) - x(k) = T_\alpha(x(k)) - x(k) = \alpha \bigl(T(x(k)) - x(k)\bigr)$;
    take norms, with $\alpha \ge 0$. -/)]
theorem IsTrajectory.norm_succ_sub_eq
    (hα₀ : 0 ≤ α)
    (hx : (averagedIteration T α).IsTrajectory (fun _ => ()) x)
    (k : ℕ) :
    ‖x (k + 1) - x k‖ = α * ‖T (x k) - x k‖ := by
  rw [hx k, averagedIteration_vectorField_sub, norm_smul, Real.norm_of_nonneg hα₀]

/-- **The distance to a fixed point does not increase**: along a trajectory of the averaged
iteration of a nonexpansive `T`, with `0 ≤ α ≤ 1`, the distance `‖x(k) - p‖` to every fixed point
`p` of `T` is nonincreasing; in particular the distance to the limiting fixed point.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.18 (ii). -/
@[blueprint "ctds:thm:averaged-iteration:ii:antitone"
  (title := "The distance to a fixed point does not increase along the averaged iteration")
  (statement := /-- Let $T : E \to E$ be nonexpansive, $p \in E$ a fixed point of $T$ and
    $0 \le \alpha \le 1$.  Along every trajectory $x$ (\cref{def:discreteSystem-isTrajectory})
    of the averaged iteration $x(k+1) = T_\alpha(x(k))$
    (\cref{ctds:eq:averaged-weak-iteration}), the sequence $k \mapsto \|x(k) - p\|$ is
    nonincreasing.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.18~(ii). -/)
  (proof := /-- $p$ is a fixed point of $T_\alpha = (1 - \alpha)\,\mathrm{id} + \alpha T$, and
    $T_\alpha$ is nonexpansive (\cref{ctds:thm:averaged-iteration:i}).  Apply
    \cref{ctds:thm:discrete-monotonicity:iii} to $T_\alpha$, with $C = E$, on each segment
    $[0, k]$. -/)]
theorem IsTrajectory.antitone_norm_sub_of_mem_fixedPoints {p : E}
    (hT : LipschitzWith 1 T)
    (hp : p ∈ fixedPoints T)
    (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1)
    (hx : (averagedIteration T α).IsTrajectory (fun _ => ()) x) :
    Antitone (fun k => ‖x k - p‖) := by
  intro a b hab
  -- the averaged map `T_α` is nonexpansive and fixes `p`: the error to `p` does not increase on
  -- `[a, b]`
  refine IsTrajectoryOn.antitoneOn_norm_sub_of_lipschitzOnWith
    (T := (averagedIteration T α).vectorField (fun _ => ()) 0) (C := univ) (fun _ _ => rfl)
    (lipschitzConstant_le_iff.1 (isContractingOn_averagedIteration hT.lipschitzOnWith hα₀ hα₁ 0))
    (mem_univ p) ?_ (hx.isTrajectoryOn _) (mapsTo_univ _ _) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  rw [IsFixedPt, ← sub_eq_zero, averagedIteration_vectorField_sub, hp.eq, sub_self, smul_zero]

/-- **The distance to the fixed points is a weak Lyapunov function**: for a nonexpansive `T`
with a fixed point and `0 ≤ α ≤ 1`, the distance `infDist x (fixedPoints T)` to the fixed-point
set is a weak Lyapunov function for `fixedPoints T` for the averaged iteration.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.18 (iii). -/
@[blueprint "ctds:thm:averaged-iteration:iii:weak-lyapunov-distance"
  (title := "The distance to the fixed points is a weak Lyapunov function, averaged iteration")
  (statement := /-- Let $T : E \to E$ be nonexpansive with nonempty fixed-point set
    $E_T = \{x : T(x) = x\}$, and $0 \le \alpha \le 1$.  Then the distance function
    $V_{E_T}(x) = \operatorname{dist}(x, E_T)$ is a weak Lyapunov function for $E_T$ within $E$
    (\cref{ctds:sec:weakly-contracting:intro:weak-lyapunov:discrete}) for the averaged iteration
    $x(k+1) = T_\alpha(x(k))$ (\cref{ctds:eq:averaged-weak-iteration}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.18~(iii). -/)
  (proof := /-- For $\alpha > 0$: the averaged iteration is the time-invariant system
    $x(k+1) = T_\alpha(x(k))$ with $T_\alpha$ nonexpansive on $E$
    (\cref{ctds:thm:averaged-iteration:i}), and $E_{T_\alpha} = E_T$
    (\cref{ctds:thm:averaged-iteration:i:fixed-points}) contains a point.  So
    \cref{ctds:thm:discrete-monotonicity:iii:weak-lyapunov-distance}, applied to $T_\alpha$ with
    $C = E$, is the claim.  For $\alpha = 0$: $T_0$ is the identity, so trajectory segments are
    constant and $V_{E_T}$ does not increase along them; continuity, nonnegativity and the zero
    set do not involve the system, and they are those of the case $\alpha = 1$. -/)]
theorem isWeakLyapunovFunctionOn_averagedIteration_infDist
    (hT : LipschitzWith 1 T)
    (hE : (fixedPoints T).Nonempty)
    (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) :
    (averagedIteration T α).IsWeakLyapunovFunctionOn (fun x => infDist x (fixedPoints T))
      (fixedPoints T) univ := by
  obtain ⟨p, hp⟩ := hE
  -- for `β > 0`: the distance to the fixed points of the nonexpansive averaged map `T_β`, which
  -- are those of `T`
  have hpos : ∀ β : ℝ, 0 < β → β ≤ 1 → (averagedIteration T β).IsWeakLyapunovFunctionOn
      (fun x => infDist x (fixedPoints T)) (fixedPoints T) univ := by
    intro β hβ₀ hβ₁
    have hfix : {z ∈ univ | IsFixedPt ((averagedIteration T β).vectorField (fun _ => ()) 0) z} =
        fixedPoints T := by
      rw [sep_univ]
      exact fixedPoints_averagedIteration_vectorField hβ₀.ne'
    have h := isWeakLyapunovFunctionOn_infDist_of_lipschitzOnWith (s := averagedIteration T β)
      (T := (averagedIteration T β).vectorField (fun _ => ()) 0) (C := univ) (fun _ _ => rfl)
      (lipschitzConstant_le_iff.1 (isContractingOn_averagedIteration hT.lipschitzOnWith hβ₀.le
        hβ₁ 0)) (mem_univ p)
      (show p ∈ fixedPoints _ by rw [fixedPoints_averagedIteration_vectorField hβ₀.ne']; exact hp)
    rwa [hfix] at h
  rcases hα₀.eq_or_lt with rfl | hα
  · -- `α = 0`: trajectory segments are constant; the rest is as for `α = 1`
    have h1 := hpos 1 one_pos le_rfl
    exact ⟨h1.continuousOn, h1.nonneg, h1.zero_set,
      fun _ _ _ hx _ => antitoneOn_of_averagedIteration_zero (V := (infDist · _)) hx⟩
  · exact hpos α hα hα₁

/-- **The residual is a weak Lyapunov function**: for a nonexpansive `T` and `0 ≤ α ≤ 1`, the
residual `‖T x - x‖` is a weak Lyapunov function for `fixedPoints T` for the averaged iteration.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.18 (iii). -/
@[blueprint "ctds:thm:averaged-iteration:iii:weak-lyapunov-residual"
  (title := "The residual is a weak Lyapunov function, averaged iteration")
  (statement := /-- Let $T : E \to E$ be nonexpansive, with fixed-point set
    $E_T = \{x : T(x) = x\}$, and $0 \le \alpha \le 1$.  Then the residual
    $V_T(x) = \|T(x) - x\|$ is a weak Lyapunov function for $E_T$ within $E$
    (\cref{ctds:sec:weakly-contracting:intro:weak-lyapunov:discrete}) for the averaged iteration
    $x(k+1) = T_\alpha(x(k))$ (\cref{ctds:eq:averaged-weak-iteration}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.18~(iii). -/)
  (proof := /-- $V_T$ is continuous, as $T$ is, and nonnegative; it vanishes exactly on $E_T$.
    For $\alpha = 0$ every trajectory is constant.  For $\alpha > 0$, the residual of $T_\alpha$
    is $\|T_\alpha(x) - x\| = \alpha V_T(x)$, and it does not increase along trajectory segments
    (\cref{ctds:thm:discrete-monotonicity:ii} for the nonexpansive map $T_\alpha$,
    \cref{ctds:thm:averaged-iteration:i}); divide by $\alpha$. -/)]
theorem isWeakLyapunovFunctionOn_averagedIteration_norm_apply_sub
    (hT : LipschitzWith 1 T)
    (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) :
    (averagedIteration T α).IsWeakLyapunovFunctionOn (fun x => ‖T x - x‖) (fixedPoints T)
      univ := by
  refine ⟨(hT.continuous.sub continuous_id).norm.continuousOn, fun _ _ => norm_nonneg _, ?_,
    fun k₀ k₁ x hx _ => ?_⟩
  · ext z
    simp [sub_eq_zero, IsFixedPt]
  rcases hα₀.eq_or_lt with rfl | hα
  · -- `α = 0`: trajectory segments are constant
    exact antitoneOn_of_averagedIteration_zero (V := fun y => ‖T y - y‖) hx
  -- the residual `‖T_α(x) - x‖ = α ‖T(x) - x‖` of the nonexpansive averaged map does not increase
  intro a ha b hb hab
  have h := IsTrajectoryOn.antitoneOn_norm_apply_sub_of_lipschitzOnWith
    (T := (averagedIteration T α).vectorField (fun _ => ()) 0) (C := univ) (fun _ _ => rfl)
    (lipschitzConstant_le_iff.1 (isContractingOn_averagedIteration hT.lipschitzOnWith hα₀ hα₁ 0))
    hx (mapsTo_univ _ _) ha hb hab
  simp only [averagedIteration_vectorField_sub, norm_smul, Real.norm_of_nonneg hα₀] at h
  exact le_of_mul_le_mul_left h hα

end Nonexpansive

section InnerProduct

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {T : E → E} {α : ℝ}
  {x : ℕ → E}

/-- **Energy estimate for the averaged iteration**: along a trajectory of the averaged iteration
of a nonexpansive `T`, with `α ≥ 0`, for every fixed point `p`,
`‖x(k+1) - p‖² + α (1 - α) ‖T(x(k)) - x(k)‖² ≤ ‖x(k) - p‖²`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (6.45). -/
@[blueprint "ctds:eq:averaged-iteration-residual-energy"
  (title := "Energy estimate for the averaged iteration")
  (statement := /-- Let $E$ be a real inner product space, $T : E \to E$ nonexpansive,
    $p \in E$ a fixed point of $T$ and $\alpha \ge 0$.  Every trajectory $x$
    (\cref{def:discreteSystem-isTrajectory}) of the averaged iteration
    $x(k+1) = T_\alpha(x(k))$ (\cref{ctds:eq:averaged-weak-iteration}) satisfies, with the
    residual $V_T(x) = \|T(x) - x\|$,
    \[ \|x(k+1) - p\|^2 + \alpha (1 - \alpha)\, V_T\bigl(x(k)\bigr)^2 \le \|x(k) - p\|^2,
      \qquad k \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(6.45). -/)
  (proof := /-- Since $T(p) = p$,
    $x(k+1) - p = (1 - \alpha)(x(k) - p) + \alpha (T(x(k)) - p)$.  The convex-combination
    identity (\cref{ctds:eq:convex-combination-identity}) gives
    \[ \|x(k+1) - p\|^2 = (1 - \alpha) \|x(k) - p\|^2 + \alpha \|T(x(k)) - T(p)\|^2
      - \alpha (1 - \alpha) V_T\bigl(x(k)\bigr)^2, \]
    and $\alpha \|T(x(k)) - T(p)\|^2 \le \alpha \|x(k) - p\|^2$ by nonexpansivity and
    $\alpha \ge 0$. -/)]
theorem IsTrajectory.norm_sub_sq_add_mul_sq_le {p : E}
    (hT : LipschitzWith 1 T)
    (hp : p ∈ fixedPoints T)
    (hα₀ : 0 ≤ α)
    (hx : (averagedIteration T α).IsTrajectory (fun _ => ()) x)
    (k : ℕ) :
    ‖x (k + 1) - p‖ ^ 2 + α * (1 - α) * ‖T (x k) - x k‖ ^ 2 ≤ ‖x k - p‖ ^ 2 := by
  -- `x(k+1) - p = (1 - α)(x(k) - p) + α (T(x(k)) - p)` and the convex-combination identity
  have h := norm_one_sub_smul_add_smul_sq (x k - p) (T (x k) - p) α
  rw [show (1 - α) • (x k - p) + α • (T (x k) - p) = x (k + 1) - p by
      rw [hx k]; simp only [averagedIteration, vectorField_apply, timeInvariant_F]; module,
    sub_sub_sub_cancel_right, norm_sub_rev (x k) (T (x k))] at h
  calc ‖x (k + 1) - p‖ ^ 2 + α * (1 - α) * ‖T (x k) - x k‖ ^ 2
      = (1 - α) * ‖x k - p‖ ^ 2 + α * ‖T (x k) - T p‖ ^ 2 := by rw [h, hp.eq]; ring
    -- `α ‖T(x(k)) - T(p)‖² ≤ α ‖x(k) - p‖²`
    _ ≤ (1 - α) * ‖x k - p‖ ^ 2 + α * ‖x k - p‖ ^ 2 := by
        gcongr
        simpa using hT.norm_sub_le (x k) p
    _ = ‖x k - p‖ ^ 2 := by ring

/-- **Energy estimate for the distance to the fixed points, averaged iteration**: along a
trajectory of the averaged iteration of a nonexpansive `T` with a fixed point, with `α ≥ 0`,
`dist(x(k+1), E_T)² + α (1 - α) ‖T(x(k)) - x(k)‖² ≤ dist(x(k), E_T)²`, where `E_T` is the
fixed-point set.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), proof of Theorem 6.18. -/
@[blueprint "ctds:thm:averaged-iteration:iii:energy-distance"
  (title := "Energy estimate for the distance to the fixed points, averaged iteration")
  (statement := /-- Let $E$ be a real inner product space, $T : E \to E$ nonexpansive with
    nonempty fixed-point set $E_T = \{x : T(x) = x\}$, and $\alpha \ge 0$.  Every trajectory $x$
    (\cref{def:discreteSystem-isTrajectory}) of the averaged iteration
    $x(k+1) = T_\alpha(x(k))$ (\cref{ctds:eq:averaged-weak-iteration}) satisfies, with the
    residual $V_T(x) = \|T(x) - x\|$ and the distance
    $V_{E_T}(x) = \operatorname{dist}(x, E_T)$,
    \[ V_{E_T}\bigl(x(k+1)\bigr)^2 + \alpha (1 - \alpha)\, V_T\bigl(x(k)\bigr)^2
      \le V_{E_T}\bigl(x(k)\bigr)^2, \qquad k \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    proof of Theorem~6.18. -/)
  (proof := /-- For $p \in E_T$, the energy estimate
    (\cref{ctds:eq:averaged-iteration-residual-energy}) and
    $V_{E_T}(x(k+1)) \le \|x(k+1) - p\|$ give
    $V_{E_T}(x(k+1))^2 + \alpha (1 - \alpha) V_T(x(k))^2 \le \|x(k) - p\|^2$.  Take the infimum
    over $p \in E_T$, which is nonempty. -/)]
theorem IsTrajectory.infDist_sq_add_mul_sq_le
    (hT : LipschitzWith 1 T)
    (hE : (fixedPoints T).Nonempty)
    (hα₀ : 0 ≤ α)
    (hx : (averagedIteration T α).IsTrajectory (fun _ => ()) x)
    (k : ℕ) :
    infDist (x (k + 1)) (fixedPoints T) ^ 2 + α * (1 - α) * ‖T (x k) - x k‖ ^ 2 ≤
      infDist (x k) (fixedPoints T) ^ 2 := by
  -- for every `p ∈ E_T`, the energy estimate and `dist(x(k+1), E_T) ≤ ‖x(k+1) - p‖`; take the
  -- infimum over `p` (of the square roots)
  refine (Real.sqrt_le_left infDist_nonneg).1
    ((le_infDist hE).2 fun p hp => (Real.sqrt_le_left dist_nonneg).2 ?_)
  calc infDist (x (k + 1)) (fixedPoints T) ^ 2 + α * (1 - α) * ‖T (x k) - x k‖ ^ 2
      ≤ ‖x (k + 1) - p‖ ^ 2 + α * (1 - α) * ‖T (x k) - x k‖ ^ 2 := by
        gcongr
        · exact infDist_nonneg
        · rw [← dist_eq_norm]; exact infDist_le_dist_of_mem hp
    _ ≤ ‖x k - p‖ ^ 2 := hx.norm_sub_sq_add_mul_sq_le hT hp hα₀ k
    _ = dist (x k) p ^ 2 := by rw [dist_eq_norm]

/-- **Residual decay along the averaged iteration**: along a trajectory of the averaged iteration
of a nonexpansive `T` with a fixed point, with `0 ≤ α ≤ 1`,
`‖T(x(k)) - x(k)‖ ≤ 2 dist(x(0), E_T) / √(1 + 4 k α (1 - α))`, where `E_T` is the fixed-point
set.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.18 (ii). -/
@[blueprint "ctds:thm:averaged-iteration:ii:residual-decay"
  (title := "Residual decay along the averaged iteration")
  (statement := /-- Let $E$ be a real inner product space, $T : E \to E$ nonexpansive with
    nonempty fixed-point set $E_T = \{x : T(x) = x\}$, and $0 \le \alpha \le 1$.  Every
    trajectory $x$ (\cref{def:discreteSystem-isTrajectory}) of the averaged iteration
    $x(k+1) = T_\alpha(x(k))$ (\cref{ctds:eq:averaged-weak-iteration}) satisfies, with the
    residual $V_T(x) = \|T(x) - x\|$ and the distance
    $V_{E_T}(x) = \operatorname{dist}(x, E_T)$,
    \[ V_T\bigl(x(k)\bigr) \le
      \frac{2\, V_{E_T}\bigl(x(0)\bigr)}{\sqrt{1 + 4k\alpha(1 - \alpha)}}, \qquad k \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.18~(ii). -/)
  (proof := /-- $V_T$ does not increase along the trajectory
    (\cref{ctds:thm:averaged-iteration:iii:weak-lyapunov-residual}) and
    $\alpha (1 - \alpha) \ge 0$, so the energy estimate for the distance
    (\cref{ctds:thm:averaged-iteration:iii:energy-distance}) at each step $j$ gives, by
    induction on $k$ (the energy estimate summed from $j = 0$ to $k - 1$),
    $k \alpha (1 - \alpha) V_T(x(k))^2 + V_{E_T}(x(k))^2 \le V_{E_T}(x(0))^2$.  With
    $V_T \le 2 V_{E_T}$ (\cref{ctds:thm:fixed-point-flow:iii:residual-le}),
    \[ \bigl(1 + 4k\alpha(1 - \alpha)\bigr) V_T\bigl(x(k)\bigr)^2
      \le 4 V_{E_T}\bigl(x(k)\bigr)^2 + 4k\alpha(1 - \alpha) V_T\bigl(x(k)\bigr)^2
      \le 4 V_{E_T}\bigl(x(0)\bigr)^2. \] -/)]
theorem IsTrajectory.norm_apply_sub_le_two_mul_infDist_div_sqrt
    (hT : LipschitzWith 1 T)
    (hE : (fixedPoints T).Nonempty)
    (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1)
    (hx : (averagedIteration T α).IsTrajectory (fun _ => ()) x)
    (k : ℕ) :
    ‖T (x k) - x k‖ ≤ 2 * infDist (x 0) (fixedPoints T) / √(1 + 4 * k * α * (1 - α)) := by
  have hc : 0 ≤ α * (1 - α) := mul_nonneg hα₀ (sub_nonneg.2 hα₁)
  -- `k α (1 - α) V_T(x(k))² + V_{E_T}(x(k))² ≤ V_{E_T}(x(0))²`, by induction on `k`: the energy
  -- estimate for the distance, and `V_T(x(k+1)) ≤ V_T(x(k))`
  have hsum : ∀ k : ℕ, infDist (x k) (fixedPoints T) ^ 2 + k * (α * (1 - α)) * ‖T (x k) - x k‖ ^ 2
      ≤ infDist (x 0) (fixedPoints T) ^ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hanti : ‖T (x (k + 1)) - x (k + 1)‖ ≤ ‖T (x k) - x k‖ :=
        (isWeakLyapunovFunctionOn_averagedIteration_norm_apply_sub hT hα₀ hα₁).antitoneOn k (k + 1)
          x (hx.isTrajectoryOn _) (mapsTo_univ _ _) ⟨le_rfl, k.le_succ⟩ ⟨k.le_succ, le_rfl⟩
          k.le_succ
      calc infDist (x (k + 1)) (fixedPoints T) ^ 2 +
            ↑(k + 1) * (α * (1 - α)) * ‖T (x (k + 1)) - x (k + 1)‖ ^ 2
          ≤ infDist (x (k + 1)) (fixedPoints T) ^ 2 +
              ↑(k + 1) * (α * (1 - α)) * ‖T (x k) - x k‖ ^ 2 := by gcongr
        _ = (infDist (x (k + 1)) (fixedPoints T) ^ 2 + α * (1 - α) * ‖T (x k) - x k‖ ^ 2) +
              k * (α * (1 - α)) * ‖T (x k) - x k‖ ^ 2 := by
            push_cast
            ring
        _ ≤ infDist (x k) (fixedPoints T) ^ 2 + k * (α * (1 - α)) * ‖T (x k) - x k‖ ^ 2 := by
            gcongr
            exact hx.infDist_sq_add_mul_sq_le hT hE hα₀ k
        _ ≤ infDist (x 0) (fixedPoints T) ^ 2 := ih
  -- `V_T ≤ 2 V_{E_T}` at `x(k)`, then the summed energy estimate
  have hsq : (1 + 4 * k * α * (1 - α)) * ‖T (x k) - x k‖ ^ 2 ≤
      (2 * infDist (x 0) (fixedPoints T)) ^ 2 :=
    calc (1 + 4 * k * α * (1 - α)) * ‖T (x k) - x k‖ ^ 2
        = ‖T (x k) - x k‖ ^ 2 + 4 * (k * (α * (1 - α)) * ‖T (x k) - x k‖ ^ 2) := by ring
      _ ≤ (2 * infDist (x k) (fixedPoints T)) ^ 2 +
            4 * (k * (α * (1 - α)) * ‖T (x k) - x k‖ ^ 2) := by
          gcongr
          exact hT.norm_apply_sub_le_two_mul_infDist hE (x k)
      _ ≤ (2 * infDist (x 0) (fixedPoints T)) ^ 2 := by linarith [hsum k]
  -- take square roots
  have h14 : 0 < 1 + 4 * k * α * (1 - α) := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hc
    nlinarith
  calc ‖T (x k) - x k‖ ≤ √((2 * infDist (x 0) (fixedPoints T)) ^ 2 / (1 + 4 * k * α * (1 - α))) :=
        Real.le_sqrt_of_sq_le ((le_div_iff₀' h14).2 hsq)
    _ = 2 * infDist (x 0) (fixedPoints T) / √(1 + 4 * k * α * (1 - α)) := by
        rw [Real.sqrt_div' _ h14.le, Real.sqrt_sq (mul_nonneg zero_le_two infDist_nonneg)]

/-- **The residual tends to zero along the averaged iteration**: along a trajectory of the
averaged iteration of a nonexpansive `T` with a fixed point, with `0 < α < 1`,
`‖T(x(k)) - x(k)‖ → 0`; the trajectory is asymptotically regular.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.18 (iii). -/
@[blueprint "ctds:thm:averaged-iteration:iii:tendsto-residual"
  (title := "The residual tends to zero along the averaged iteration")
  (statement := /-- Let $E$ be a real inner product space, $T : E \to E$ nonexpansive with
    nonempty fixed-point set, and $0 < \alpha < 1$.  Along every trajectory $x$
    (\cref{def:discreteSystem-isTrajectory}) of the averaged iteration
    $x(k+1) = T_\alpha(x(k))$ (\cref{ctds:eq:averaged-weak-iteration}), the residual
    $V_T(x) = \|T(x) - x\|$ satisfies $V_T(x(k)) \to 0$ as $k \to \infty$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.18~(iii). -/)
  (proof := /-- Squeeze $V_T(x(k))$ between $0$ and the bound
    $2 V_{E_T}(x(0)) / \sqrt{1 + 4k\alpha(1 - \alpha)}$ of
    \cref{ctds:thm:averaged-iteration:ii:residual-decay}, which tends to $0$ since
    $\alpha (1 - \alpha) > 0$. -/)]
theorem IsTrajectory.tendsto_norm_apply_sub
    (hT : LipschitzWith 1 T)
    (hE : (fixedPoints T).Nonempty)
    (hα₀ : 0 < α)
    (hα₁ : α < 1)
    (hx : (averagedIteration T α).IsTrajectory (fun _ => ()) x) :
    Tendsto (fun k => ‖T (x k) - x k‖) atTop (𝓝 0) := by
  -- squeeze between `0` and `2 V_{E_T}(x(0)) / √(1 + 4kα(1 - α)) → 0`
  have hlim : Tendsto (fun k : ℕ => 2 * infDist (x 0) (fixedPoints T) /
      √(1 + 4 * k * α * (1 - α))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_left _ _
        (((tendsto_natCast_atTop_atTop.const_mul_atTop four_pos).atTop_mul_const
          hα₀).atTop_mul_const (sub_pos.2 hα₁))))
  exact squeeze_zero (fun _ => norm_nonneg _)
    (hx.norm_apply_sub_le_two_mul_infDist_div_sqrt hT hE hα₀.le hα₁.le) hlim

/-- **Geometric decay of the distance to the fixed points under a linear error bound**: let `T`
be nonexpansive and satisfy the linear error bound `σ dist(y, E_T) ≤ ‖T y - y‖` on a set `K`,
with `σ ≥ 0`, and let `0 ≤ α ≤ 1`.  Along a trajectory of the averaged iteration with values in
`K`, `dist(x(k), E_T) ≤ qᵏ dist(x(0), E_T)` with `q = √(1 - α (1 - α) σ²)`.  `K = univ` is the
global error bound; a forward invariant `K` containing `x(0)`, such as a sublevel set of the
distance, gives the bound for the trajectories starting there.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.18 (iv). -/
@[blueprint "ctds:thm:averaged-iteration:iv"
  (title := "Linear error bound: geometric decay of the distance to the fixed points")
  (statement := /-- Let $E$ be a real inner product space, $T : E \to E$ nonexpansive with
    fixed-point set $E_T = \{x : T(x) = x\}$, residual $V_T(x) = \|T(x) - x\|$ and distance
    $V_{E_T}(x) = \operatorname{dist}(x, E_T)$, and assume the linear error bound
    \[ \sigma\, V_{E_T}(y) \le V_T(y), \qquad y \in K, \]
    on a set $K \subseteq E$, for some $\sigma \ge 0$ ($K = E$ is the global error bound).  Let
    $0 \le \alpha \le 1$ and $q = \sqrt{1 - \alpha (1 - \alpha) \sigma^2}$.  Every trajectory
    $x$ (\cref{def:discreteSystem-isTrajectory}) of the averaged iteration
    $x(k+1) = T_\alpha(x(k))$ (\cref{ctds:eq:averaged-weak-iteration}) with values in $K$
    satisfies
    \[ V_{E_T}\bigl(x(k)\bigr) \le q^k\, V_{E_T}\bigl(x(0)\bigr), \qquad k \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.18~(iv). -/)
  (proof := /-- If $E_T$ is empty both sides vanish.  Otherwise, the energy estimate for the
    distance (\cref{ctds:thm:averaged-iteration:iii:energy-distance}), the error bound at
    $x(k) \in K$ and $\alpha (1 - \alpha) \ge 0$ give
    \[ V_{E_T}\bigl(x(k+1)\bigr)^2 \le V_{E_T}\bigl(x(k)\bigr)^2
      - \alpha (1 - \alpha) V_T\bigl(x(k)\bigr)^2
      \le \bigl(1 - \alpha (1 - \alpha) \sigma^2\bigr) V_{E_T}\bigl(x(k)\bigr)^2
      \le q^2\, V_{E_T}\bigl(x(k)\bigr)^2, \]
    as $q^2 = \max\{0, 1 - \alpha(1 - \alpha)\sigma^2\}$.  Take square roots and induct on
    $k$. -/)]
theorem IsTrajectory.infDist_fixedPoints_le_pow {K : Set E} {σ : ℝ}
    (hT : LipschitzWith 1 T)
    (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1)
    (hσ : 0 ≤ σ)
    (hbound : ∀ y ∈ K, σ * infDist y (fixedPoints T) ≤ ‖T y - y‖)
    (hx : (averagedIteration T α).IsTrajectory (fun _ => ()) x)
    (hxK : ∀ k, x k ∈ K)
    (k : ℕ) :
    infDist (x k) (fixedPoints T) ≤
      √(1 - α * (1 - α) * σ ^ 2) ^ k * infDist (x 0) (fixedPoints T) := by
  rcases (fixedPoints T).eq_empty_or_nonempty with hE | hE
  · simp [hE]
  have hc : 0 ≤ α * (1 - α) := mul_nonneg hα₀ (sub_nonneg.2 hα₁)
  -- one step, then induction on `k`
  refine le_geom (u := fun k => infDist (x k) (fixedPoints T)) (Real.sqrt_nonneg _) k
    fun j _ => ?_
  calc infDist (x (j + 1)) (fixedPoints T)
      ≤ √((1 - α * (1 - α) * σ ^ 2) * infDist (x j) (fixedPoints T) ^ 2) := by
        refine Real.le_sqrt_of_sq_le ?_
        -- the energy estimate for the distance, then the error bound at `x(j) ∈ K`
        calc infDist (x (j + 1)) (fixedPoints T) ^ 2
            ≤ infDist (x j) (fixedPoints T) ^ 2 - α * (1 - α) * ‖T (x j) - x j‖ ^ 2 := by
              linarith [hx.infDist_sq_add_mul_sq_le hT hE hα₀ j]
          _ ≤ infDist (x j) (fixedPoints T) ^ 2 -
                α * (1 - α) * (σ * infDist (x j) (fixedPoints T)) ^ 2 := by
              gcongr
              · exact mul_nonneg hσ infDist_nonneg
              · exact hbound (x j) (hxK j)
          _ = (1 - α * (1 - α) * σ ^ 2) * infDist (x j) (fixedPoints T) ^ 2 := by ring
    -- take square roots
    _ = √(1 - α * (1 - α) * σ ^ 2) * infDist (x j) (fixedPoints T) := by
        rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq infDist_nonneg]

/-- **Geometric convergence to the limiting fixed point under a linear error bound**: under the
hypotheses of `IsTrajectory.infDist_fixedPoints_le_pow`, with a fixed point, if `x(k) → x^∞`
then `‖x(k) - x^∞‖ ≤ 2 qᵏ dist(x(0), E_T)` with `q = √(1 - α (1 - α) σ²)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.18 (iv). -/
@[blueprint "ctds:thm:averaged-iteration:iv:limit"
  (title := "Linear error bound: geometric convergence to the limiting fixed point")
  (statement := /-- Let $E$ be a real inner product space, $T : E \to E$ nonexpansive with
    nonempty fixed-point set $E_T = \{x : T(x) = x\}$, residual $V_T(x) = \|T(x) - x\|$ and
    distance $V_{E_T}(x) = \operatorname{dist}(x, E_T)$, and assume the linear error bound
    $\sigma V_{E_T}(y) \le V_T(y)$ for $y \in K$, for some $\sigma \ge 0$.  Let
    $0 \le \alpha \le 1$ and $q = \sqrt{1 - \alpha (1 - \alpha) \sigma^2}$.  Every trajectory
    $x$ (\cref{def:discreteSystem-isTrajectory}) of the averaged iteration
    $x(k+1) = T_\alpha(x(k))$ (\cref{ctds:eq:averaged-weak-iteration}) with values in $K$ and
    with $x(k) \to x^{\infty}$ as $k \to \infty$ satisfies
    \[ \|x(k) - x^{\infty}\| \le 2 q^k\, V_{E_T}\bigl(x(0)\bigr), \qquad k \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.18~(iv). -/)
  (proof := /-- Fix $k \ge 0$ and $p \in E_T$.  The distance $j \mapsto \|x(j) - p\|$ does
    not increase (\cref{ctds:thm:averaged-iteration:ii:antitone}) and $x(j) \to x^{\infty}$, so
    $\|x^{\infty} - p\| \le \|x(k) - p\|$ and
    $\|x(k) - x^{\infty}\| \le \|x(k) - p\| + \|x^{\infty} - p\| \le 2 \|x(k) - p\|$.  Take the
    infimum over $p \in E_T$, $\|x(k) - x^{\infty}\| \le 2 V_{E_T}(x(k))$, and use
    \cref{ctds:thm:averaged-iteration:iv}. -/)]
theorem IsTrajectory.norm_sub_le_two_mul_pow {K : Set E} {σ : ℝ} {xinf : E}
    (hT : LipschitzWith 1 T)
    (hE : (fixedPoints T).Nonempty)
    (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1)
    (hσ : 0 ≤ σ)
    (hbound : ∀ y ∈ K, σ * infDist y (fixedPoints T) ≤ ‖T y - y‖)
    (hx : (averagedIteration T α).IsTrajectory (fun _ => ()) x)
    (hxK : ∀ k, x k ∈ K)
    (hlim : Tendsto x atTop (𝓝 xinf))
    (k : ℕ) :
    ‖x k - xinf‖ ≤ 2 * √(1 - α * (1 - α) * σ ^ 2) ^ k * infDist (x 0) (fixedPoints T) := by
  -- for every `p ∈ E_T`, `‖x(k) - x^∞‖ ≤ ‖x(k) - p‖ + ‖x^∞ - p‖ ≤ 2 ‖x(k) - p‖`, as `‖x(j) - p‖`
  -- does not increase; take the infimum over `p`
  have h : ‖x k - xinf‖ ≤ 2 * infDist (x k) (fixedPoints T) := by
    refine (div_le_iff₀' two_pos).1 ((le_infDist hE).2 fun p hp => (div_le_iff₀' two_pos).2 ?_)
    have hlimp : ‖xinf - p‖ ≤ ‖x k - p‖ :=
      le_of_tendsto ((hlim.sub_const p).norm) (by
        filter_upwards [eventually_ge_atTop k] with j hj
        exact hx.antitone_norm_sub_of_mem_fixedPoints hT hp hα₀ hα₁ hj)
    calc ‖x k - xinf‖ ≤ ‖x k - p‖ + ‖xinf - p‖ := by
          simpa only [dist_eq_norm] using dist_triangle_right (x k) xinf p
      _ ≤ 2 * dist (x k) p := by rw [dist_eq_norm]; linarith
  calc ‖x k - xinf‖ ≤ 2 * infDist (x k) (fixedPoints T) := h
    _ ≤ 2 * (√(1 - α * (1 - α) * σ ^ 2) ^ k * infDist (x 0) (fixedPoints T)) := by
        gcongr; exact hx.infDist_fixedPoints_le_pow hT hα₀ hα₁ hσ hbound hxK k
    _ = 2 * √(1 - α * (1 - α) * σ ^ 2) ^ k * infDist (x 0) (fixedPoints T) := by ring

/-- **Geometric decay of the residual under a linear error bound**: under the hypotheses of
`IsTrajectory.infDist_fixedPoints_le_pow`, with a fixed point,
`‖T(x(k)) - x(k)‖ ≤ 2 qᵏ dist(x(0), E_T)` with `q = √(1 - α (1 - α) σ²)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.18 (iv). -/
@[blueprint "ctds:thm:averaged-iteration:iv:residual"
  (title := "Linear error bound: geometric decay of the residual")
  (statement := /-- Let $E$ be a real inner product space, $T : E \to E$ nonexpansive with
    nonempty fixed-point set $E_T = \{x : T(x) = x\}$, residual $V_T(x) = \|T(x) - x\|$ and
    distance $V_{E_T}(x) = \operatorname{dist}(x, E_T)$, and assume the linear error bound
    $\sigma V_{E_T}(y) \le V_T(y)$ for $y \in K$, for some $\sigma \ge 0$.  Let
    $0 \le \alpha \le 1$ and $q = \sqrt{1 - \alpha (1 - \alpha) \sigma^2}$.  Every trajectory
    $x$ (\cref{def:discreteSystem-isTrajectory}) of the averaged iteration
    $x(k+1) = T_\alpha(x(k))$ (\cref{ctds:eq:averaged-weak-iteration}) with values in $K$
    satisfies
    \[ V_T\bigl(x(k)\bigr) \le 2 q^k\, V_{E_T}\bigl(x(0)\bigr), \qquad k \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.18~(iv). -/)
  (proof := /-- $V_T(x(k)) \le 2 V_{E_T}(x(k))$
    (\cref{ctds:thm:fixed-point-flow:iii:residual-le}) and
    \cref{ctds:thm:averaged-iteration:iv}. -/)]
theorem IsTrajectory.norm_apply_sub_le_two_mul_pow {K : Set E} {σ : ℝ}
    (hT : LipschitzWith 1 T)
    (hE : (fixedPoints T).Nonempty)
    (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1)
    (hσ : 0 ≤ σ)
    (hbound : ∀ y ∈ K, σ * infDist y (fixedPoints T) ≤ ‖T y - y‖)
    (hx : (averagedIteration T α).IsTrajectory (fun _ => ()) x)
    (hxK : ∀ k, x k ∈ K)
    (k : ℕ) :
    ‖T (x k) - x k‖ ≤ 2 * √(1 - α * (1 - α) * σ ^ 2) ^ k * infDist (x 0) (fixedPoints T) := by
  calc ‖T (x k) - x k‖ ≤ 2 * infDist (x k) (fixedPoints T) :=
        hT.norm_apply_sub_le_two_mul_infDist hE (x k)
    _ ≤ 2 * (√(1 - α * (1 - α) * σ ^ 2) ^ k * infDist (x 0) (fixedPoints T)) := by
        gcongr; exact hx.infDist_fixedPoints_le_pow hT hα₀ hα₁ hσ hbound hxK k
    _ = 2 * √(1 - α * (1 - α) * σ ^ 2) ^ k * infDist (x 0) (fixedPoints T) := by ring

end InnerProduct

section FiniteDimensional

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {T : E → E} {α : ℝ} {x : ℕ → E}

/-- **Convergence of the averaged iteration** (Krasnosel'skii–Mann): in a finite-dimensional real
inner product space, every trajectory of the averaged iteration of a nonexpansive `T` with a
fixed point, with `0 < α < 1`, converges to a fixed point of `T` (its limiting fixed point).

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.18 (ii). -/
@[blueprint "ctds:thm:averaged-iteration:ii"
  (title := "Convergence of averaged nonexpansive iterations")
  (statement := /-- Let $E$ be a finite-dimensional real inner product space (for instance
    $\mathbb{R}^n$ with a weighted Euclidean norm), $T : E \to E$ nonexpansive with nonempty
    fixed-point set $E_T = \{x : T(x) = x\}$, and $0 < \alpha < 1$.  Every trajectory $x$
    (\cref{def:discreteSystem-isTrajectory}) of the averaged iteration
    $x(k+1) = T_\alpha(x(k))$ (\cref{ctds:eq:averaged-weak-iteration}) converges to a limiting
    fixed point $x^{\infty} \in E_T$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.18~(ii). -/)
  (proof := /-- Opial's lemma (\cref{lem:exists-tendsto-of-tendsto-dist}), with $S = E_T$;
    $E$ is proper, being finite-dimensional.  For each $p \in E_T$, $k \mapsto \|x(k) - p\|$
    does not increase (\cref{ctds:thm:averaged-iteration:ii:antitone}) and is nonnegative, so it
    converges.  Every $\omega$-limit point $q$ of $x$ is a fixed point: continuity of $V_T$ and
    $V_T(x(k)) \to 0$ (\cref{ctds:thm:averaged-iteration:iii:tendsto-residual}) give
    $V_T(q) = 0$. -/)]
theorem IsTrajectory.exists_mem_fixedPoints_tendsto
    (hT : LipschitzWith 1 T)
    (hE : (fixedPoints T).Nonempty)
    (hα₀ : 0 < α)
    (hα₁ : α < 1)
    (hx : (averagedIteration T α).IsTrajectory (fun _ => ()) x) :
    ∃ xinf ∈ fixedPoints T, Tendsto x atTop (𝓝 xinf) := by
  -- Opial's lemma: the distance to each fixed point converges, being nonincreasing and
  -- nonnegative, and every ω-limit point `q` is a fixed point, as `V_T` is continuous and
  -- `V_T(x(k)) → 0`
  refine exists_tendsto_of_tendsto_dist hE (fun p hp => ⟨_, tendsto_atTop_ciInf ?_ ?_⟩)
    fun q hq => ?_
  · simpa only [dist_eq_norm] using hx.antitone_norm_sub_of_mem_fixedPoints hT hp hα₀.le hα₁.le
  · exact ⟨0, forall_mem_range.2 fun _ => dist_nonneg⟩
  · exact sub_eq_zero.1 <| norm_eq_zero.1 <|
      eq_of_tendsto_of_mem_omegaLimitSet (g := fun y => ‖T y - y‖)
        (hT.continuous.sub continuous_id).norm.continuousAt
        (hx.tendsto_norm_apply_sub hT hE hα₀ hα₁) hq

/-- **The distance to the fixed points tends to zero along the averaged iteration**: in a
finite-dimensional real inner product space, along every trajectory of the averaged iteration of
a nonexpansive `T`, with `0 < α < 1`, `dist(x(k), E_T) → 0`, where `E_T` is the fixed-point set.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.18 (iii). -/
@[blueprint "ctds:thm:averaged-iteration:iii:tendsto-distance"
  (title := "The distance to the fixed points tends to zero along the averaged iteration")
  (statement := /-- Let $E$ be a finite-dimensional real inner product space, $T : E \to E$
    nonexpansive with fixed-point set $E_T = \{x : T(x) = x\}$, and $0 < \alpha < 1$.  Along
    every trajectory $x$ (\cref{def:discreteSystem-isTrajectory}) of the averaged iteration
    $x(k+1) = T_\alpha(x(k))$ (\cref{ctds:eq:averaged-weak-iteration}), the distance
    $V_{E_T}(x) = \operatorname{dist}(x, E_T)$ satisfies $V_{E_T}(x(k)) \to 0$ as
    $k \to \infty$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.18~(iii). -/)
  (proof := /-- If $E_T$ is empty, $V_{E_T}$ vanishes identically.  Otherwise
    $x(k) \to x^{\infty} \in E_T$ (\cref{ctds:thm:averaged-iteration:ii}) and
    $0 \le V_{E_T}(x(k)) \le \|x(k) - x^{\infty}\| \to 0$. -/)]
theorem IsTrajectory.tendsto_infDist_fixedPoints
    (hT : LipschitzWith 1 T)
    (hα₀ : 0 < α)
    (hα₁ : α < 1)
    (hx : (averagedIteration T α).IsTrajectory (fun _ => ()) x) :
    Tendsto (fun k => infDist (x k) (fixedPoints T)) atTop (𝓝 0) := by
  rcases (fixedPoints T).eq_empty_or_nonempty with hE | hE
  · simp [hE]
  -- `0 ≤ V_{E_T}(x(k)) ≤ ‖x(k) - x^∞‖ → 0`
  obtain ⟨xinf, hxinf, hlim⟩ := hx.exists_mem_fixedPoints_tendsto hT hE hα₀ hα₁
  exact squeeze_zero (fun _ => infDist_nonneg) (fun _ => infDist_le_dist_of_mem hxinf)
    (tendsto_iff_dist_tendsto_zero.1 hlim)

end FiniteDimensional

end DiscreteSystem

/-! ## Linear error bounds -/

section ErrorBoundContraction

open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E → E}

omit [NormedSpace ℝ E] in
/-- **Linear error bound of a Lipschitz map**: if `T` is `ℓ`-Lipschitz, then
`(1 - ℓ) dist(y, E_T) ≤ ‖T y - y‖` for every `y`.  For `ℓ < 1` this is the linear error bound
with `σ = 1 - ℓ`; there is no fixed point to assume, as `dist(y, ∅) = 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.26 (iii). -/
@[blueprint "ctds:rem:fixed-point-flow-comments:iii:contraction"
  (title := "Linear error bound of a strongly contracting map")
  (statement := /-- Let $E$ be a real normed space and $T : E \to E$ Lipschitz with constant
    $\ell$, with fixed-point set $E_T = \{x : T(x) = x\}$.  Then
    \[ (1 - \ell) \operatorname{dist}(y, E_T) \le \|T(y) - y\|, \qquad y \in E. \]
    For $\ell < 1$ this is the linear error bound of
    \cref{ctds:thm:fixed-point-flow:iv} and \cref{ctds:thm:averaged-iteration:iv} with
    $\sigma = 1 - \ell$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~6.26~(iii). -/)
  (proof := /-- If $E_T$ is empty, the left side is $0$.  Otherwise, for $x^\star \in E_T$,
    \[ \|T(y) - y\| \ge \|y - x^\star\| - \|T(y) - T(x^\star)\| \ge (1 - \ell) \|y - x^\star\|
      \ge (1 - \ell) \operatorname{dist}(y, E_T) \]
    when $\ell \le 1$ (for $\ell < 1$ this is Mathlib's distance bound to the fixed point of a
    contraction); when $\ell > 1$ the left side is nonpositive. -/)]
theorem LipschitzWith.one_sub_mul_infDist_le_norm_apply_sub {ℓ : ℝ≥0}
    (hT : LipschitzWith ℓ T)
    (y : E) :
    (1 - ℓ) * infDist y (fixedPoints T) ≤ ‖T y - y‖ := by
  rcases le_or_gt 1 ℓ with hℓ | hℓ
  · -- `ℓ ≥ 1`: the left side is nonpositive
    exact (mul_nonpos_of_nonpos_of_nonneg (by simpa using hℓ) infDist_nonneg).trans
      (norm_nonneg _)
  rcases (fixedPoints T).eq_empty_or_nonempty with hE | ⟨xstar, hxstar⟩
  · simp [hE]
  -- `ℓ < 1`: the distance bound to the fixed point `xstar` of a contraction
  have hℓ' : 0 < 1 - (ℓ : ℝ) := sub_pos.2 hℓ
  calc (1 - ℓ) * infDist y (fixedPoints T) ≤ (1 - ℓ) * dist y xstar := by
        gcongr
        exact infDist_le_dist_of_mem hxstar
    _ ≤ (1 - ℓ) * (dist y (T y) / (1 - ℓ)) := by
        gcongr
        exact ContractingWith.dist_le_of_fixedPoint ⟨hℓ, hT⟩ y hxstar
    _ = ‖T y - y‖ := by rw [mul_div_cancel₀ _ hℓ'.ne', dist_comm, dist_eq_norm]

end ErrorBoundContraction

section ErrorBoundProjection

open scoped ConvexAnalysis

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {C : Set X}

/-- **The reflection through a closed convex set is nonexpansive**: for a nonempty closed convex
`C`, the reflection `2 proj_C - id` is `1`-Lipschitz.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.8 (i). -/
@[blueprint "ctds:ex:error-bound-examples:i:reflection"
  (title := "The reflection through a closed convex set is nonexpansive")
  (statement := /-- Let $C$ be a nonempty closed convex subset of a finite-dimensional real
    inner product space and $\operatorname{proj}_C$ the projection onto $C$
    (\cref{lem:eq-prox-convexIndicator-iff-isMinOn}).  The \emph{reflection}
    $2 \operatorname{proj}_C - \mathrm{id}$ is nonexpansive.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.8~(i). -/)
  (proof := /-- Write $p_x = \operatorname{proj}_C(x)$, $p_z = \operatorname{proj}_C(z)$.
    Expanding the square,
    \[ \|(2p_x - x) - (2p_z - z)\|^2 = 4\|p_x - p_z\|^2 - 4\langle x - z, p_x - p_z\rangle
      + \|x - z\|^2 \le \|x - z\|^2, \]
    by firm nonexpansivity $\|p_x - p_z\|^2 \le \langle p_x - p_z, x - z\rangle$ of the
    proximal operator. -/)]
theorem lipschitzWith_reflection
    (hne : C.Nonempty)
    (hconv : Convex ℝ C)
    (hcl : IsClosed C) :
    LipschitzWith 1 fun x => (2 : ℝ) • proj[C] x - x := by
  have hR := isClosedConvexProper_convexIndicator hne hconv hcl
  refine LipschitzWith.of_dist_le_mul fun x z => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  -- firm nonexpansivity of the projection
  have h := norm_prox_sub_prox_sq_le hR one_pos x z
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  calc ‖(2 : ℝ) • proj[C] x - x - ((2 : ℝ) • proj[C] z - z)‖ ^ 2
      = 4 * ‖proj[C] x - proj[C] z‖ ^ 2 - 4 * inner ℝ (proj[C] x - proj[C] z) (x - z) +
          ‖x - z‖ ^ 2 := by
        rw [show (2 : ℝ) • proj[C] x - x - ((2 : ℝ) • proj[C] z - z) =
          (2 : ℝ) • (proj[C] x - proj[C] z) - (x - z) by module, norm_sub_sq_real, norm_smul,
          real_inner_smul_left]
        norm_num
        ring
    _ ≤ ‖x - z‖ ^ 2 := by linarith

/-- **The fixed points of the projection**: for a nonempty closed convex `C`, the fixed-point set
of `proj_C` is `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.8 (i). -/
@[blueprint "ctds:ex:error-bound-examples:i:fixed-points"
  (title := "The fixed points of the projection")
  (statement := /-- Let $C$ be a nonempty closed convex subset of a finite-dimensional real
    inner product space.  The fixed-point set of the projection $\operatorname{proj}_C$
    (\cref{lem:eq-prox-convexIndicator-iff-isMinOn}) is $C$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.8~(i). -/)
  (proof := /-- $\operatorname{proj}_C(x) \in C$, and for $x \in C$ the nearest point of $C$
    to $x$ is $x$ itself (\cref{lem:eq-prox-convexIndicator-iff-isMinOn}). -/)]
theorem fixedPoints_prox_convexIndicator
    (hne : C.Nonempty)
    (hconv : Convex ℝ C)
    (hcl : IsClosed C) :
    fixedPoints proj[C] = C := by
  ext x
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · -- `proj_C(x) ∈ C`
    rw [← hx.eq]
    exact ((eq_prox_convexIndicator_iff_isMinOn hne hconv hcl one_pos).1 rfl).1
  · -- `x ∈ C` is its own nearest point
    exact ((eq_prox_convexIndicator_iff_isMinOn hne hconv hcl one_pos).2
      ⟨hx, isMinOn_iff.2 fun y _ => by simp⟩).symm

/-- **The fixed points of the reflection**: for a nonempty closed convex `C`, the fixed-point set
of `2 proj_C - id` is `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.8 (i). -/
@[blueprint "ctds:ex:error-bound-examples:i:fixed-points-reflection"
  (title := "The fixed points of the reflection")
  (statement := /-- Let $C$ be a nonempty closed convex subset of a finite-dimensional real
    inner product space.  The fixed-point set of the reflection
    $2 \operatorname{proj}_C - \mathrm{id}$ is $C$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.8~(i). -/)
  (proof := /-- $2 \operatorname{proj}_C(x) - x = x$ if and only if
    $\operatorname{proj}_C(x) = x$; apply \cref{ctds:ex:error-bound-examples:i:fixed-points}. -/)]
theorem fixedPoints_reflection
    (hne : C.Nonempty)
    (hconv : Convex ℝ C)
    (hcl : IsClosed C) :
    fixedPoints (fun x => (2 : ℝ) • proj[C] x - x) = C := by
  ext x
  rw [← (Set.ext_iff.1 (fixedPoints_prox_convexIndicator hne hconv hcl) x), mem_fixedPoints,
    mem_fixedPoints, IsFixedPt, IsFixedPt, sub_eq_iff_eq_add, ← two_smul ℝ x,
    smul_right_inj two_ne_zero]

/-- **The residual of the projection is the distance to its fixed points**: for a nonempty
closed convex `C`, `‖proj_C(y) - y‖ = dist(y, E_T)` with `T = proj_C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.8 (i). -/
@[blueprint "ctds:ex:error-bound-examples:i"
  (title := "Projection: the residual equals the distance to the fixed points")
  (statement := /-- Let $C$ be a nonempty closed convex subset of a finite-dimensional real
    inner product space and $T = \operatorname{proj}_C$
    (\cref{lem:eq-prox-convexIndicator-iff-isMinOn}), with fixed-point set $E_T$.  Then
    $V_T = V_{E_T}$:
    \[ \|T(y) - y\| = \operatorname{dist}(y, E_T), \qquad y \in E. \]
    In particular $T$ satisfies the linear error bound of \cref{ctds:thm:fixed-point-flow:iv}
    with $\sigma = 1$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.8~(i). -/)
  (proof := /-- $E_T = C$ (\cref{ctds:ex:error-bound-examples:i:fixed-points}), and
    $\operatorname{proj}_C(y)$ is a nearest point of $C$ to $y$
    (\cref{lem:eq-prox-convexIndicator-iff-isMinOn}), so
    $\|\operatorname{proj}_C(y) - y\| = \operatorname{dist}(y, C)$. -/)]
theorem norm_prox_convexIndicator_sub_eq_infDist
    (hne : C.Nonempty)
    (hconv : Convex ℝ C)
    (hcl : IsClosed C)
    (y : X) :
    ‖proj[C] y - y‖ = infDist y (fixedPoints proj[C]) := by
  rw [fixedPoints_prox_convexIndicator hne hconv hcl]
  -- `proj_C(y)` is a nearest point of `C` to `y`
  obtain ⟨hp, hmin⟩ := (eq_prox_convexIndicator_iff_isMinOn hne hconv hcl one_pos).1 rfl
  refine le_antisymm ((le_infDist hne).2 fun z hz => ?_) ?_
  · rw [norm_sub_rev, dist_eq_norm]
    exact hmin hz
  · rw [norm_sub_rev, ← dist_eq_norm]
    exact infDist_le_dist_of_mem hp

/-- **The residual of the reflection is twice the distance to its fixed points**: for a nonempty
closed convex `C`, `‖T y - y‖ = 2 dist(y, E_T)` with `T = 2 proj_C - id`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.8 (i). -/
@[blueprint "ctds:ex:error-bound-examples:i:reflection-residual"
  (title := "Reflection: the residual is twice the distance to the fixed points")
  (statement := /-- Let $C$ be a nonempty closed convex subset of a finite-dimensional real
    inner product space and $T = 2 \operatorname{proj}_C - \mathrm{id}$, with fixed-point set
    $E_T$.  Then $V_T = 2 V_{E_T}$:
    \[ \|T(y) - y\| = 2 \operatorname{dist}(y, E_T), \qquad y \in E. \]
    In particular $T$ satisfies the linear error bound of \cref{ctds:thm:fixed-point-flow:iv}
    with $\sigma = 2$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.8~(i). -/)
  (proof := /-- $T(y) - y = 2(\operatorname{proj}_C(y) - y)$ and $E_T = C$
    (\cref{ctds:ex:error-bound-examples:i:fixed-points-reflection}); apply
    \cref{ctds:ex:error-bound-examples:i}. -/)]
theorem norm_reflection_sub_eq_two_mul_infDist
    (hne : C.Nonempty)
    (hconv : Convex ℝ C)
    (hcl : IsClosed C)
    (y : X) :
    ‖((2 : ℝ) • proj[C] y - y) - y‖ =
      2 * infDist y (fixedPoints fun x => (2 : ℝ) • proj[C] x - x) := by
  have h := norm_prox_convexIndicator_sub_eq_infDist hne hconv hcl y
  rw [fixedPoints_prox_convexIndicator hne hconv hcl] at h
  rw [fixedPoints_reflection hne hconv hcl, ← h,
    show (2 : ℝ) • proj[C] y - y - y = (2 : ℝ) • (proj[C] y - y) by module, norm_smul]
  norm_num

namespace ContinuousSystem

variable {x : ℝ → X} {t : ℝ}

/-- The projection is constant on the ray from `p = proj_C(y)` through `y`:
`proj_C(p + s (y - p)) = p` for `s ≥ 0`. -/
private lemma prox_convexIndicator_add_smul_sub
    (hne : C.Nonempty)
    (hconv : Convex ℝ C)
    (hcl : IsClosed C)
    (y : X)
    {s : ℝ}
    (hs : 0 ≤ s) :
    proj[C] (proj[C] y + s • (y - proj[C] y)) = proj[C] y := by
  -- the projection characterization at `y`, scaled by `s`
  obtain ⟨hp, h⟩ := (eq_prox_convexIndicator_iff (x := y) hne hconv hcl one_pos).1 rfl
  refine ((eq_prox_convexIndicator_iff hne hconv hcl one_pos).2 ⟨hp, fun z hz => ?_⟩).symm
  rw [add_sub_cancel_left, real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos hs (h z hz)

/-- The distance to `C` scales along the ray from `p = proj_C(y)` through `y`:
`dist(p + s (y - p), C) = s dist(y, C)` for `s ≥ 0`. -/
private lemma infDist_prox_convexIndicator_add_smul_sub
    (hne : C.Nonempty)
    (hconv : Convex ℝ C)
    (hcl : IsClosed C)
    (y : X)
    {s : ℝ}
    (hs : 0 ≤ s) :
    infDist (proj[C] y + s • (y - proj[C] y)) C = s * infDist y C := by
  -- `dist(z, C) = ‖proj_C(z) - z‖`
  have h (z : X) : infDist z C = ‖proj[C] z - z‖ := by
    rw [norm_prox_convexIndicator_sub_eq_infDist hne hconv hcl,
      fixedPoints_prox_convexIndicator hne hconv hcl]
  rw [h, h, prox_convexIndicator_add_smul_sub hne hconv hcl y hs, sub_add_cancel_left, norm_neg,
    norm_smul, Real.norm_of_nonneg hs, norm_sub_rev]

/-- **Fixed-point flows that move towards the projection**: if `T(y) - y = r (proj_C(y) - y)` and
`T` is Lipschitz, every trajectory of `ẋ = T(x) - x` on `[0, ∞)` is
`x(t) = p + e^{-rt} (x(0) - p)`, with `p = proj_C(x(0))`. -/
private lemma IsTrajectoryOn.eq_add_exp_smul_of_sub_eq {T : X → X} {K : NNReal} {r : ℝ}
    (hne : C.Nonempty)
    (hconv : Convex ℝ C)
    (hcl : IsClosed C)
    (hT : LipschitzWith K T)
    (hTr : ∀ y, T y - y = r • (proj[C] y - y))
    (hx : (fixedPointFlow T).IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (ht : 0 ≤ t) :
    x t = proj[C] (x 0) + Real.exp (-r * t) • (x 0 - proj[C] (x 0)) := by
  set p := proj[C] (x 0)
  -- `x` is a classical solution of `ẋ = T(x) - x`
  have hF : Continuous (uncurry ((fixedPointFlow T).vectorField fun _ => ())) :=
    (hT.continuous.sub continuous_id).comp continuous_snd
  have hcurve := (isTrajectoryOn_iff_isIntegralCurveOn_of_continuous hF ordConnected_Ici).1 hx
  -- so is `c(s) = p + e^{-rs} (x(0) - p)`: `proj_C(c(s)) = p`, so
  -- `ċ(s) = -r e^{-rs} (x(0) - p) = r (proj_C(c(s)) - c(s))`
  have hc (s : ℝ) : HasDerivAt (fun s => p + Real.exp (-r * s) • (x 0 - p))
      (T (p + Real.exp (-r * s) • (x 0 - p)) - (p + Real.exp (-r * s) • (x 0 - p))) s := by
    rw [hTr, prox_convexIndicator_add_smul_sub hne hconv hcl (x 0) (Real.exp_pos _).le,
      sub_add_cancel_left, smul_neg, ← mul_smul]
    convert ((((hasDerivAt_id' s).const_mul (-r)).exp).smul_const (x 0 - p)).const_add p using 1
    rw [← neg_smul]
    congr 1
    ring
  -- uniqueness of solutions of the Lipschitz field `T - id`
  refine ODE_solution_unique_of_mem_Icc_right (v := fun _ y => T y - y) (s := fun _ => univ)
    (fun _ _ => (hT.sub LipschitzWith.id).lipschitzOnWith)
    ((hx.continuousOn ordConnected_Ici).mono Icc_subset_Ici_self)
    (fun s hs => (hcurve s hs.1).mono (Ici_subset_Ici.2 hs.1)) (fun _ _ => mem_univ _)
    (fun s _ => (hc s).continuousAt.continuousWithinAt) (fun s _ => (hc s).hasDerivWithinAt)
    (fun _ _ => mem_univ _) (by simp) ⟨ht, le_rfl⟩

/-- **The fixed-point flow of the projection moves on a straight segment**: for a nonempty closed
convex `C`, every trajectory of `ẋ = proj_C(x) - x` on `[0, ∞)` is
`x(t) = p + e^{-t} (x(0) - p)`, with `p = proj_C(x(0))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.8 (i). -/
@[blueprint "ctds:ex:error-bound-examples:i:flow"
  (title := "The fixed-point flow of the projection")
  (statement := /-- Let $C$ be a nonempty closed convex subset of a finite-dimensional real
    inner product space.  Every trajectory $x$ on $[0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}) of the fixed-point flow
    $\dot x = \operatorname{proj}_C(x) - x$ (\cref{def:continuousSystem-fixedPointFlow}) is,
    with $p = \operatorname{proj}_C(x(0))$,
    \[ x(t) = p + e^{-t} \bigl(x(0) - p\bigr), \qquad t \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.8~(i). -/)
  (proof := /-- For $s \ge 0$ and $y \in C$, the projection characterization
    (\cref{lem:eq-prox-convexIndicator-iff}) at $x(0)$ gives
    $\langle p + s(x(0) - p) - p, y - p\rangle = s \langle x(0) - p, y - p\rangle \le 0$, hence,
    again by the characterization, $\operatorname{proj}_C(p + s(x(0) - p)) = p$.  So the curve
    $c(t) = p + e^{-t}(x(0) - p)$ satisfies
    $\dot c(t) = -e^{-t}(x(0) - p) = \operatorname{proj}_C(c(t)) - c(t)$, and $c(0) = x(0)$.
    The vector field is Lipschitz (\cref{lem:eq-prox-convexIndicator-iff-isMinOn} and
    nonexpansivity of the proximal operator), so solutions are unique and $x = c$. -/)]
theorem IsTrajectoryOn.eq_add_exp_smul_prox
    (hne : C.Nonempty)
    (hconv : Convex ℝ C)
    (hcl : IsClosed C)
    (hx : (fixedPointFlow proj[C]).IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (ht : 0 ≤ t) :
    x t = proj[C] (x 0) + Real.exp (-t) • (x 0 - proj[C] (x 0)) := by
  simpa using IsTrajectoryOn.eq_add_exp_smul_of_sub_eq hne hconv hcl
    (lipschitzWith_prox (isClosedConvexProper_convexIndicator hne hconv hcl) one_pos)
    (fun y => (one_smul ℝ _).symm) hx ht

/-- **The fixed-point flow of the reflection moves on a straight segment**: for a nonempty closed
convex `C`, every trajectory of `ẋ = 2 proj_C(x) - 2x` on `[0, ∞)` is
`x(t) = p + e^{-2t} (x(0) - p)`, with `p = proj_C(x(0))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.8 (i). -/
@[blueprint "ctds:ex:error-bound-examples:i:flow-reflection"
  (title := "The fixed-point flow of the reflection")
  (statement := /-- Let $C$ be a nonempty closed convex subset of a finite-dimensional real
    inner product space.  Every trajectory $x$ on $[0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}) of the fixed-point flow
    $\dot x = (2 \operatorname{proj}_C(x) - x) - x$ (\cref{def:continuousSystem-fixedPointFlow})
    of the reflection is, with $p = \operatorname{proj}_C(x(0))$,
    \[ x(t) = p + e^{-2t} \bigl(x(0) - p\bigr), \qquad t \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.8~(i). -/)
  (proof := /-- As in \cref{ctds:ex:error-bound-examples:i:flow},
    $\operatorname{proj}_C(c(t)) = p$ along $c(t) = p + e^{-2t}(x(0) - p)$, so
    $\dot c(t) = -2e^{-2t}(x(0) - p) = 2 \operatorname{proj}_C(c(t)) - 2c(t)$, and $c(0) = x(0)$;
    the vector field is Lipschitz, so $x = c$. -/)]
theorem IsTrajectoryOn.eq_add_exp_smul_reflection
    (hne : C.Nonempty)
    (hconv : Convex ℝ C)
    (hcl : IsClosed C)
    (hx : (fixedPointFlow fun y => (2 : ℝ) • proj[C] y - y).IsTrajectoryOn (fun _ => ()) x
      (Ici 0))
    (ht : 0 ≤ t) :
    x t = proj[C] (x 0) + Real.exp (-2 * t) • (x 0 - proj[C] (x 0)) := by
  exact IsTrajectoryOn.eq_add_exp_smul_of_sub_eq hne hconv hcl
    (lipschitzWith_reflection hne hconv hcl) (fun y => by module) hx ht

/-- **The distance to `C` along the fixed-point flow of the projection decays at rate `1`**: for
a nonempty closed convex `C`, every trajectory of `ẋ = proj_C(x) - x` on `[0, ∞)` has
`dist(x(t), C) = e^{-t} dist(x(0), C)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.8 (i). -/
@[blueprint "ctds:ex:error-bound-examples:i:distance"
  (title := "Projection: exponential decay of the distance at rate one")
  (statement := /-- Let $C$ be a nonempty closed convex subset of a finite-dimensional real
    inner product space.  Every trajectory $x$ on $[0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}) of the fixed-point flow
    $\dot x = \operatorname{proj}_C(x) - x$ (\cref{def:continuousSystem-fixedPointFlow})
    satisfies
    \[ \operatorname{dist}\bigl(x(t), C\bigr) = e^{-t} \operatorname{dist}\bigl(x(0), C\bigr),
      \qquad t \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.8~(i). -/)
  (proof := /-- By \cref{ctds:ex:error-bound-examples:i:flow}, $x(t) = p + e^{-t}(x(0) - p)$
    with $\operatorname{proj}_C(x(t)) = p = \operatorname{proj}_C(x(0))$, so
    $\operatorname{dist}(x(t), C) = \|x(t) - p\| = e^{-t}\|x(0) - p\|
    = e^{-t}\operatorname{dist}(x(0), C)$ (\cref{ctds:ex:error-bound-examples:i}). -/)]
theorem IsTrajectoryOn.infDist_eq_exp_mul_prox
    (hne : C.Nonempty)
    (hconv : Convex ℝ C)
    (hcl : IsClosed C)
    (hx : (fixedPointFlow proj[C]).IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (ht : 0 ≤ t) :
    infDist (x t) C = Real.exp (-t) * infDist (x 0) C := by
  rw [hx.eq_add_exp_smul_prox hne hconv hcl ht,
    infDist_prox_convexIndicator_add_smul_sub hne hconv hcl _ (Real.exp_pos _).le]

/-- **The distance to `C` along the fixed-point flow of the reflection decays at rate `2`**: for
a nonempty closed convex `C`, every trajectory of `ẋ = 2 proj_C(x) - 2x` on `[0, ∞)` has
`dist(x(t), C) = e^{-2t} dist(x(0), C)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.8 (i). -/
@[blueprint "ctds:ex:error-bound-examples:i:distance-reflection"
  (title := "Reflection: exponential decay of the distance at rate two")
  (statement := /-- Let $C$ be a nonempty closed convex subset of a finite-dimensional real
    inner product space.  Every trajectory $x$ on $[0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}) of the fixed-point flow
    $\dot x = (2 \operatorname{proj}_C(x) - x) - x$ (\cref{def:continuousSystem-fixedPointFlow})
    of the reflection satisfies
    \[ \operatorname{dist}\bigl(x(t), C\bigr) = e^{-2t} \operatorname{dist}\bigl(x(0), C\bigr),
      \qquad t \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.8~(i). -/)
  (proof := /-- By \cref{ctds:ex:error-bound-examples:i:flow-reflection},
    $x(t) = p + e^{-2t}(x(0) - p)$ with $\operatorname{proj}_C(x(t)) = p$; as in
    \cref{ctds:ex:error-bound-examples:i:distance}. -/)]
theorem IsTrajectoryOn.infDist_eq_exp_mul_reflection
    (hne : C.Nonempty)
    (hconv : Convex ℝ C)
    (hcl : IsClosed C)
    (hx : (fixedPointFlow fun y => (2 : ℝ) • proj[C] y - y).IsTrajectoryOn (fun _ => ()) x
      (Ici 0))
    (ht : 0 ≤ t) :
    infDist (x t) C = Real.exp (-2 * t) * infDist (x 0) C := by
  rw [hx.eq_add_exp_smul_reflection hne hconv hcl ht,
    infDist_prox_convexIndicator_add_smul_sub hne hconv hcl _ (Real.exp_pos _).le]

end ContinuousSystem

end ErrorBoundProjection

section ErrorBoundRotation

open Real Matrix

variable {θ : ℝ}

/-- The rotation `R_θ` preserves the Euclidean norm: `‖R_θ y‖ = ‖y‖`. -/
private lemma norm_rotation_apply (θ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    ‖toEuclideanLin !![cos θ, -sin θ; sin θ, cos θ] y‖ = ‖y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mulVec, dotProduct]
  linear_combination (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2) * sin_sq_add_cos_sq θ

/-- The rotation `R_θ` turns every vector by the angle `θ`: `⟪y, R_θ y⟫ = cos θ ‖y‖²`. -/
private lemma inner_rotation_apply (θ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ y (toEuclideanLin !![cos θ, -sin θ; sin θ, cos θ] y) = cos θ * ‖y‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_two, mulVec, dotProduct]
  ring

/-- The residual of the rotation: `‖R_θ y - y‖² = 2 (1 - cos θ) ‖y‖²`. -/
private lemma norm_rotation_apply_sub_sq (θ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    ‖toEuclideanLin !![cos θ, -sin θ; sin θ, cos θ] y - y‖ ^ 2 = 2 * (1 - cos θ) * ‖y‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_rotation_apply, real_inner_comm, inner_rotation_apply]
  ring

/-- The constant `σ = 2 sin(θ/2)` of the rotation: `σ² = 2 (1 - cos θ)`. -/
private lemma two_mul_sin_half_sq (θ : ℝ) : (2 * sin (θ / 2)) ^ 2 = 2 * (1 - cos θ) := by
  rw [mul_pow, sin_sq, cos_sq, show 2 * (θ / 2) = θ by ring]
  ring

/-- **Rotations are nonexpansive**: the rotation `x ↦ R_θ x` of the Euclidean plane is
`1`-Lipschitz.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.8 (ii). -/
@[blueprint "ctds:ex:error-bound-examples:ii:nonexpansive"
  (title := "Rotations are nonexpansive")
  (statement := /-- For $\theta \in \mathbb{R}$ and
    $R_\theta = \begin{bmatrix} \cos\theta & -\sin\theta \\ \sin\theta & \cos\theta
    \end{bmatrix}$, the rotation $x \mapsto R_\theta x$ of $\mathbb{R}^2$ is nonexpansive in
    the Euclidean norm.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.8~(ii). -/)
  (proof := /-- $R_\theta^{\mathsf T} R_\theta = I_2$, so $\|R_\theta x\|_2 = \|x\|_2$ and the
    rotation is an isometry. -/)]
theorem lipschitzWith_rotation :
    LipschitzWith 1 (toEuclideanLin !![cos θ, -sin θ; sin θ, cos θ]) := by
  exact ((AddMonoidHomClass.isometry_iff_norm _).2 (norm_rotation_apply θ)).lipschitzWith

/-- **The fixed point of a rotation**: for `θ ∈ (0, 2π)`, the only fixed point of `x ↦ R_θ x` is
the origin.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.8 (ii). -/
@[blueprint "ctds:ex:error-bound-examples:ii:fixed-points"
  (title := "The fixed point of a rotation")
  (statement := /-- For $\theta \in (0, 2\pi)$, the fixed-point set of the rotation
    $x \mapsto R_\theta x$ of $\mathbb{R}^2$ is $\{\mathbb{0}_2\}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.8~(ii). -/)
  (proof := /-- $R_\theta^{\mathsf T} R_\theta = I_2$ and $R_\theta + R_\theta^{\mathsf T} =
    2 \cos\theta \, I_2$, so $\|R_\theta x - x\|_2^2 = 2(1 - \cos\theta)\|x\|_2^2$, which vanishes
    only at $x = \mathbb{0}_2$ since $\cos\theta < 1$ for $\theta \in (0, 2\pi)$. -/)]
theorem fixedPoints_rotation
    (hθ : θ ∈ Ioo 0 (2 * π)) :
    fixedPoints (toEuclideanLin !![cos θ, -sin θ; sin θ, cos θ]) = {0} := by
  -- `cos θ < 1` for `θ ∈ (0, 2π)`
  have hcos : cos θ < 1 := (cos_le_one θ).lt_of_ne fun h =>
    hθ.1.ne' ((cos_eq_one_iff_of_lt_of_lt (by linarith [hθ.1, pi_pos]) hθ.2).1 h)
  ext y
  rw [mem_fixedPoints, IsFixedPt, mem_singleton_iff]
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  -- `0 = ‖R_θ y - y‖² = 2 (1 - cos θ) ‖y‖²`
  have h0 := norm_rotation_apply_sub_sq θ y
  rw [h, sub_self, norm_zero] at h0
  have hy : ‖y‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖y‖]
  simpa using hy

/-- **The residual of a rotation**: for `θ ∈ (0, 2π)`, the rotation `T(x) = R_θ x` has
`‖T y - y‖ = σ dist(y, E_T)` with `σ = 2 sin(θ/2)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.8 (ii). -/
@[blueprint "ctds:ex:error-bound-examples:ii"
  (title := "Rotation: the residual is a multiple of the distance to the fixed points")
  (statement := /-- For $\theta \in (0, 2\pi)$, the rotation $T(x) = R_\theta x$ of
    $\mathbb{R}^2$, with fixed-point set $E_T$, satisfies $V_T = \sigma V_{E_T}$ with
    $\sigma = 2 \sin(\theta/2)$:
    \[ \|T(y) - y\|_2 = 2 \sin(\theta/2) \operatorname{dist}(y, E_T), \qquad y \in \mathbb{R}^2. \]
    In particular $T$ satisfies the linear error bound of \cref{ctds:thm:fixed-point-flow:iv}
    with $\sigma = 2 \sin(\theta/2)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.8~(ii). -/)
  (proof := /-- $y^{\mathsf T} R_\theta y = \cos\theta \|y\|_2^2$, so
    $\|R_\theta y - y\|_2^2 = 2(1 - \cos\theta)\|y\|_2^2 = 4 \sin^2(\theta/2) \|y\|_2^2$, and
    $E_T = \{\mathbb{0}_2\}$ (\cref{ctds:ex:error-bound-examples:ii:fixed-points}) gives
    $\operatorname{dist}(y, E_T) = \|y\|_2$; $\sin(\theta/2) > 0$. -/)]
theorem norm_rotation_sub_eq_mul_infDist
    (hθ : θ ∈ Ioo 0 (2 * π))
    (y : EuclideanSpace ℝ (Fin 2)) :
    ‖toEuclideanLin !![cos θ, -sin θ; sin θ, cos θ] y - y‖ =
      2 * sin (θ / 2) *
        infDist y (fixedPoints (toEuclideanLin !![cos θ, -sin θ; sin θ, cos θ])) := by
  rw [fixedPoints_rotation hθ, infDist_singleton, dist_zero_right]
  have hsin : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [norm_rotation_apply_sub_sq, mul_pow, two_mul_sin_half_sq]

/-- **The fixed-point flow of a rotation attains the exponential estimate**: for `θ ∈ (0, 2π)`
and `σ = 2 sin(θ/2)`, every trajectory of `ẋ = R_θ x - x` on `[0, ∞)` has
`dist(x(t), E_T) = e^{-σ²t/2} dist(x(0), E_T)`: equality in
`IsTrajectoryOn.infDist_fixedPoints_le_exp`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.8 (ii). -/
@[blueprint "ctds:ex:error-bound-examples:ii:flow"
  (title := "Rotation: equality in the exponential estimate of the fixed-point flow")
  (statement := /-- For $\theta \in (0, 2\pi)$ and $\sigma = 2 \sin(\theta/2)$, every
    trajectory $x$ on $[0, \infty)$ (\cref{def:continuousSystem-isTrajectoryOn}) of the
    fixed-point flow $\dot x = R_\theta x - x$ (\cref{def:continuousSystem-fixedPointFlow}) of
    the rotation $T(x) = R_\theta x$, with fixed-point set $E_T$, satisfies
    \[ V_{E_T}\bigl(x(t)\bigr) = e^{-\sigma^2 t/2}\, V_{E_T}\bigl(x(0)\bigr), \qquad t \ge 0: \]
    the first estimate of \cref{ctds:thm:fixed-point-flow:iv} holds with equality.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.8~(ii). -/)
  (proof := /-- $V_{E_T}(x) = \|x\|_2$ (\cref{ctds:ex:error-bound-examples:ii:fixed-points}),
    and along the flow
    $\frac{d}{dt}\|x(t)\|_2^2 = 2x(t)^{\mathsf T}(R_\theta x(t) - x(t))
    = -2(1 - \cos\theta)\|x(t)\|_2^2 = -\sigma^2 \|x(t)\|_2^2$, so
    $\|x(t)\|_2 = e^{-\sigma^2 t/2}\|x(0)\|_2$. -/)]
theorem ContinuousSystem.IsTrajectoryOn.infDist_fixedPoints_eq_exp_rotation
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hθ : θ ∈ Ioo 0 (2 * π))
    (hx : (fixedPointFlow (toEuclideanLin !![cos θ, -sin θ; sin θ, cos θ])).IsTrajectoryOn
      (fun _ => ()) x (Ici 0))
    (ht : 0 ≤ t) :
    infDist (x t) (fixedPoints (toEuclideanLin !![cos θ, -sin θ; sin θ, cos θ])) =
      Real.exp (-(2 * sin (θ / 2)) ^ 2 * t / 2) *
        infDist (x 0) (fixedPoints (toEuclideanLin !![cos θ, -sin θ; sin θ, cos θ])) := by
  rw [fixedPoints_rotation hθ, infDist_singleton, infDist_singleton, dist_zero_right,
    dist_zero_right]
  set R := toEuclideanLin !![cos θ, -sin θ; sin θ, cos θ]
  -- `x` is a classical solution of `ẋ = R_θ x - x`
  have hF : Continuous (uncurry ((fixedPointFlow R).vectorField fun _ => ())) :=
    (lipschitzWith_rotation.continuous.sub continuous_id).comp continuous_snd
  have hcurve := (isTrajectoryOn_iff_isIntegralCurveOn_of_continuous hF ordConnected_Ici).1 hx
  have hxc : ContinuousOn x (Icc 0 t) := (hx.continuousOn ordConnected_Ici).mono Icc_subset_Ici_self
  -- `e^{2(1 - cos θ) s} ‖x(s)‖²` is constant, as `d/ds ‖x(s)‖² = 2⟪x(s), R_θ x(s) - x(s)⟫`
  -- `= -2(1 - cos θ) ‖x(s)‖²`
  have hconst := constant_of_has_deriv_right_zero
    (f := fun s => exp (2 * (1 - cos θ) * s) * ‖x s‖ ^ 2)
    ((by fun_prop : Continuous fun s => exp (2 * (1 - cos θ) * s)).continuousOn.mul
      (hxc.norm.pow 2))
    (fun s hs => by
      refine (((hasDerivAt_id s).const_mul (2 * (1 - cos θ))).exp.hasDerivWithinAt.mul
        ((hcurve s hs.1).mono (Ici_subset_Ici.2 hs.1)).norm_sq).congr_deriv ?_
      simp only [fixedPointFlow, ContinuousSystem.vectorField_apply,
        ContinuousSystem.timeInvariant_F, inner_sub_right, inner_rotation_apply,
        real_inner_self_eq_norm_sq, R, id]
      ring) t ⟨ht, le_rfl⟩
  simp only [mul_zero, exp_zero, one_mul] at hconst
  -- square both sides: `σ² = 2(1 - cos θ)` and `(e^{-σ²t/2})² e^{σ²t} = 1`
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, two_mul_sin_half_sq, ← hconst, sq (exp _), ← mul_assoc, ← exp_add, ← exp_add,
    show -(2 * (1 - cos θ)) * t / 2 + -(2 * (1 - cos θ)) * t / 2 + 2 * (1 - cos θ) * t = 0 by ring,
    exp_zero, one_mul]

/-- **The averaged iteration of a rotation attains the geometric estimate**: for `θ ∈ (0, 2π)`,
`σ = 2 sin(θ/2)` and every `α`, every trajectory of `x⁺ = (1 - α) x + α R_θ x` has
`dist(x(k), E_T) = qᵏ dist(x(0), E_T)` with `q = √(1 - α (1 - α) σ²)`: equality in
`IsTrajectory.infDist_fixedPoints_le_pow`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.8 (ii). -/
@[blueprint "ctds:ex:error-bound-examples:ii:averaged"
  (title := "Rotation: equality in the geometric estimate of the averaged iteration")
  (statement := /-- For $\theta \in (0, 2\pi)$, $\sigma = 2 \sin(\theta/2)$ and
    $\alpha \in \mathbb{R}$, with $q = \sqrt{1 - \alpha (1 - \alpha) \sigma^2}$, every trajectory
    $x$ (\cref{def:discreteSystem-isTrajectory}) of the averaged iteration
    $x(k+1) = (1 - \alpha) x(k) + \alpha R_\theta x(k)$
    (\cref{ctds:eq:averaged-weak-iteration}) of the rotation $T(x) = R_\theta x$, with
    fixed-point set $E_T$, satisfies
    \[ V_{E_T}\bigl(x(k)\bigr) = q^k\, V_{E_T}\bigl(x(0)\bigr), \qquad k \ge 0: \]
    the first estimate of \cref{ctds:thm:averaged-iteration:iv} holds with equality.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.8~(ii). -/)
  (proof := /-- $V_{E_T}(x) = \|x\|_2$ (\cref{ctds:ex:error-bound-examples:ii:fixed-points}),
    and $\|(1 - \alpha)x + \alpha R_\theta x\|_2^2
    = ((1 - \alpha)^2 + 2\alpha(1 - \alpha)\cos\theta + \alpha^2)\|x\|_2^2
    = (1 - \alpha(1 - \alpha)\sigma^2)\|x\|_2^2$, the factor being nonnegative; take square roots
    and induct on $k$. -/)]
theorem DiscreteSystem.IsTrajectory.infDist_fixedPoints_eq_pow_rotation
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} {α : ℝ}
    (hθ : θ ∈ Ioo 0 (2 * π))
    (hx : (averagedIteration (toEuclideanLin !![cos θ, -sin θ; sin θ, cos θ]) α).IsTrajectory
      (fun _ => ()) x)
    (k : ℕ) :
    infDist (x k) (fixedPoints (toEuclideanLin !![cos θ, -sin θ; sin θ, cos θ])) =
      √(1 - α * (1 - α) * (2 * sin (θ / 2)) ^ 2) ^ k *
        infDist (x 0) (fixedPoints (toEuclideanLin !![cos θ, -sin θ; sin θ, cos θ])) := by
  rw [fixedPoints_rotation hθ, infDist_singleton, infDist_singleton, dist_zero_right,
    dist_zero_right]
  induction k with
  | zero => simp
  | succ k ih =>
    -- `‖(1 - α) y + α R_θ y‖² = (1 - α (1 - α) σ²) ‖y‖²`, by the convex-combination identity
    have hstep : ‖x (k + 1)‖ ^ 2 = (1 - α * (1 - α) * (2 * sin (θ / 2)) ^ 2) * ‖x k‖ ^ 2 := by
      rw [hx k]
      simp only [averagedIteration, DiscreteSystem.vectorField_apply,
        DiscreteSystem.timeInvariant_F]
      rw [norm_one_sub_smul_add_smul_sq, norm_rotation_apply, norm_sub_rev,
        norm_rotation_apply_sub_sq, two_mul_sin_half_sq]
      ring
    rw [← Real.sqrt_sq (norm_nonneg (x (k + 1))), hstep, Real.sqrt_mul' _ (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _), ih, pow_succ]
    ring

end ErrorBoundRotation

section ErrorBoundAffine

open Matrix
open VectorNorm (weightedEuclidean)
open scoped MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The square root of `P ≻ 0` is invertible. -/
private lemma isUnit_det_sqrt {P : Matrix n n ℝ}
    (hP : P.PosDef) :
    IsUnit (CFC.sqrt P).det :=
  (isUnit_iff_isUnit_det _).1 ((CFC.isUnit_sqrt_iff P hP.posSemidef.nonneg).2 hP.isUnit)

set_option linter.unusedDecidableInType false in
/-- The weighted Euclidean norm of `P ≻ 0` is the Euclidean norm of `P^{1/2} z`. -/
private lemma norm_of_weightedEuclidean {P : Matrix n n ℝ}
    (hP : P.PosDef)
    (z : n → ℝ) :
    ‖WithVectorNorm.of (weightedEuclidean hP) z‖ = ‖WithLp.toLp 2 (CFC.sqrt P *ᵥ z)‖ := by
  rw [WithVectorNorm.norm_of, VectorNorm.weightedEuclidean_eq_weighted_sqrt hP]
  rfl

/-- For `P ≻ 0`, `M = P^{1/2} (A - I) P^{-1/2}` vanishes only for `A = I`. -/
private lemma toEuclideanLin_sqrt_mul_sub_one_mul_inv_sqrt_ne_zero {P : Matrix n n ℝ}
    (hP : P.PosDef)
    {A : Matrix n n ℝ}
    (hA : A ≠ 1) :
    toEuclideanLin (CFC.sqrt P * (A - 1) * (CFC.sqrt P)⁻¹) ≠ 0 := by
  rw [Ne, LinearEquiv.map_eq_zero_iff]
  intro h
  have hS := isUnit_det_sqrt hP
  -- `A - I = P^{-1/2} M P^{1/2} = 0`
  refine hA (sub_eq_zero.1 ?_)
  calc A - 1 = (CFC.sqrt P)⁻¹ * (CFC.sqrt P * (A - 1) * (CFC.sqrt P)⁻¹) * CFC.sqrt P := by
        simp only [Matrix.mul_assoc, nonsing_inv_mul _ hS, Matrix.mul_one]
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ hS, Matrix.one_mul]
    _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]

/-- Around a fixed point `xstar` of `T(x) = A x + b`, the residual of `T` in `‖·‖_{2,P^{1/2}}` is
`‖M ζ‖₂`, with `M = P^{1/2} (A - I) P^{-1/2}` and `ζ = P^{1/2} (y - xstar)`. -/
private lemma norm_affine_sub_eq {P : Matrix n n ℝ}
    (hP : P.PosDef)
    {A : Matrix n n ℝ}
    {b : n → ℝ}
    {xstar : WithVectorNorm (weightedEuclidean hP)}
    (hxstar : xstar ∈ fixedPoints fun x : WithVectorNorm (weightedEuclidean hP) =>
      WithVectorNorm.of _ (A *ᵥ x.vec + b))
    (y : WithVectorNorm (weightedEuclidean hP)) :
    ‖WithVectorNorm.of _ (A *ᵥ y.vec + b) - y‖ =
      ‖toEuclideanLin (CFC.sqrt P * (A - 1) * (CFC.sqrt P)⁻¹)
        (WithLp.toLp 2 (CFC.sqrt P *ᵥ (y - xstar).vec))‖ := by
  have hx : A *ᵥ xstar.vec + b = xstar.vec := congrArg WithVectorNorm.vec hxstar
  -- `T(y) - y = (A - I)(y - xstar)`, and `P^{1/2} (A - I) = M P^{1/2}`
  have h : WithVectorNorm.of _ (A *ᵥ y.vec + b) - y =
      WithVectorNorm.of (weightedEuclidean hP) ((A - 1) *ᵥ (y - xstar).vec) := by
    ext1
    have hb : b = xstar.vec - A *ᵥ xstar.vec := eq_sub_iff_add_eq'.2 hx
    simp only [WithVectorNorm.vec_sub, sub_mulVec, mulVec_sub, one_mulVec, hb]
    abel
  rw [h, norm_of_weightedEuclidean, toLpLin_apply, WithLp.ofLp_toLp]
  congr 2
  rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc _ (CFC.sqrt P)⁻¹,
    nonsing_inv_mul _ (isUnit_det_sqrt hP), Matrix.mul_one]

/-- Around a fixed point `xstar` of `T(x) = A x + b`, `y` is a fixed point of `T` iff
`ζ = P^{1/2} (y - xstar)` lies in the kernel of `M = P^{1/2} (A - I) P^{-1/2}`. -/
private lemma mem_fixedPoints_affine_iff {P : Matrix n n ℝ}
    (hP : P.PosDef)
    {A : Matrix n n ℝ}
    {b : n → ℝ}
    {xstar : WithVectorNorm (weightedEuclidean hP)}
    (hxstar : xstar ∈ fixedPoints fun x : WithVectorNorm (weightedEuclidean hP) =>
      WithVectorNorm.of _ (A *ᵥ x.vec + b))
    (y : WithVectorNorm (weightedEuclidean hP)) :
    y ∈ (fixedPoints fun x : WithVectorNorm (weightedEuclidean hP) =>
        WithVectorNorm.of _ (A *ᵥ x.vec + b)) ↔
      WithLp.toLp 2 (CFC.sqrt P *ᵥ (y - xstar).vec) ∈
        LinearMap.ker (toEuclideanLin (CFC.sqrt P * (A - 1) * (CFC.sqrt P)⁻¹)) := by
  rw [LinearMap.mem_ker, ← norm_eq_zero, ← norm_affine_sub_eq hP hxstar, norm_eq_zero,
    sub_eq_zero]
  rfl

/-- Around a fixed point `xstar` of `T(x) = A x + b`, the distance to the fixed points of `T` in
`‖·‖_{2,P^{1/2}}` is the Euclidean distance from `ζ = P^{1/2} (y - xstar)` to the kernel of
`M = P^{1/2} (A - I) P^{-1/2}`: `y ↦ ζ` is an isometry carrying `E_T` onto `ker M`. -/
private lemma infDist_affine_fixedPoints_eq {P : Matrix n n ℝ}
    (hP : P.PosDef)
    {A : Matrix n n ℝ}
    {b : n → ℝ}
    {xstar : WithVectorNorm (weightedEuclidean hP)}
    (hxstar : xstar ∈ fixedPoints fun x : WithVectorNorm (weightedEuclidean hP) =>
      WithVectorNorm.of _ (A *ᵥ x.vec + b))
    (y : WithVectorNorm (weightedEuclidean hP)) :
    infDist y (fixedPoints fun x : WithVectorNorm (weightedEuclidean hP) =>
        WithVectorNorm.of _ (A *ᵥ x.vec + b)) =
      infDist (WithLp.toLp 2 (CFC.sqrt P *ᵥ (y - xstar).vec))
        (LinearMap.ker (toEuclideanLin (CFC.sqrt P * (A - 1) * (CFC.sqrt P)⁻¹))) := by
  set φ := fun e : WithVectorNorm (weightedEuclidean hP) =>
    WithLp.toLp 2 (CFC.sqrt P *ᵥ (e - xstar).vec)
  have hφ : Isometry φ := Isometry.of_dist_eq fun e e' => by
    rw [dist_eq_norm, dist_eq_norm, show e - e' = WithVectorNorm.of (weightedEuclidean hP)
      ((e - xstar).vec - (e' - xstar).vec) by ext1; simp, norm_of_weightedEuclidean, mulVec_sub,
      WithLp.toLp_sub]
  -- `φ` carries `E_T` onto `ker M`, with inverse `ζ ↦ xstar + P^{-1/2} ζ`
  have himage : φ '' (fixedPoints fun x : WithVectorNorm (weightedEuclidean hP) =>
      WithVectorNorm.of _ (A *ᵥ x.vec + b)) =
      LinearMap.ker (toEuclideanLin (CFC.sqrt P * (A - 1) * (CFC.sqrt P)⁻¹)) := by
    ext ζ
    have hφζ : φ (xstar + WithVectorNorm.of _ ((CFC.sqrt P)⁻¹ *ᵥ ζ.ofLp)) = ζ := by
      simp [φ, mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_sqrt hP)]
    refine ⟨?_, fun hζ => ⟨_, (mem_fixedPoints_affine_iff hP hxstar _).2 ?_, hφζ⟩⟩
    · rintro ⟨e, he, rfl⟩
      exact (mem_fixedPoints_affine_iff hP hxstar e).1 he
    · change φ _ ∈ _
      rwa [hφζ]
  rw [← himage]
  exact (infDist_image hφ).symm

/-- **Linear error bound of an affine map**: for `P ≻ 0`, the affine map `T(x) = A x + b` of
`ℝⁿ` carrying the weighted Euclidean norm `‖·‖_{2,P^{1/2}}` satisfies
`σ dist(y, E_T) ≤ ‖T y - y‖`, with `σ` the smallest nonzero singular value of
`P^{1/2} (A - I) P^{-1/2}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.8 (iii). -/
@[blueprint "ctds:ex:error-bound-examples:iii"
  (title := "Linear error bound of an affine map")
  (statement := /-- Let $P \in \mathbb{R}^{n \times n}$ be positive definite,
    $A \in \mathbb{R}^{n \times n}$, $b \in \mathbb{R}^n$, and $T(x) = Ax + b$ on $\mathbb{R}^n$
    with the weighted Euclidean norm $\|\cdot\|_{2,P^{1/2}}$
    (\cref{def:vectorNorm-weightedEuclidean}, \cref{def:withVectorNorm-innerProductSpace}), with
    fixed-point set $E_T$.  Let $\sigma$ be the smallest nonzero singular value
    (\cref{def:smallestNonzeroSingularValue}) of $P^{1/2}(A - I_n)P^{-1/2}$.  Then
    \[ \sigma \operatorname{dist}(y, E_T) \le \|T(y) - y\|_{2,P^{1/2}}, \qquad
      y \in \mathbb{R}^n. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.8~(iii). -/)
  (proof := /-- If $E_T$ is empty, the left side is $0$.  Otherwise let $x^\star \in E_T$, so
    that $T(x) - x = (A - I_n)(x - x^\star)$ and $E_T = x^\star + \ker(A - I_n)$.  Set
    $M = P^{1/2}(A - I_n)P^{-1/2}$ and $z = P^{1/2}(x - x^\star)$; the map
    $x \mapsto P^{1/2}(x - x^\star)$ is an isometry from $\|\cdot\|_{2,P^{1/2}}$ onto the
    Euclidean norm (\cref{thm:vectorNorm-weightedEuclidean-eq-weighted-sqrt}) carrying $E_T$
    onto $\ker M$.  So $V_T(x) = \|Mz\|_2$ and $V_{E_T}(x) = \operatorname{dist}(z, \ker M)$, and
    \cref{lem:smallestNonzeroSingularValue-mul-infDist-ker-le} gives
    $\|Mz\|_2 \ge \sigma \operatorname{dist}(z, \ker M)$. -/)]
theorem Matrix.smallestNonzeroSingularValue_mul_infDist_fixedPoints_le
    {P : Matrix n n ℝ}
    (hP : P.PosDef)
    (A : Matrix n n ℝ)
    (b : n → ℝ)
    (y : WithVectorNorm (weightedEuclidean hP)) :
    (toEuclideanLin (CFC.sqrt P * (A - 1) * (CFC.sqrt P)⁻¹)).smallestNonzeroSingularValue *
        infDist y (fixedPoints fun x => WithVectorNorm.of _ (A *ᵥ x.vec + b)) ≤
      ‖WithVectorNorm.of _ (A *ᵥ y.vec + b) - y‖ := by
  rcases (fixedPoints fun x : WithVectorNorm (weightedEuclidean hP) =>
    WithVectorNorm.of _ (A *ᵥ x.vec + b)).eq_empty_or_nonempty with hE | ⟨xstar, hxstar⟩
  · rw [hE, infDist_empty, mul_zero]
    exact norm_nonneg _
  -- in the coordinates `ζ = P^{1/2} (y - xstar)`: `σ dist(ζ, ker M) ≤ ‖M ζ‖₂`
  rw [norm_affine_sub_eq hP hxstar, infDist_affine_fixedPoints_eq hP hxstar]
  exact LinearMap.smallestNonzeroSingularValue_mul_infDist_ker_le _ _

/-- **The error-bound constant of an affine map is positive**: for `P ≻ 0` and `A ≠ I`, the
smallest nonzero singular value of `P^{1/2} (A - I) P^{-1/2}` is positive.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.8 (iii). -/
@[blueprint "ctds:ex:error-bound-examples:iii:pos"
  (title := "The error-bound constant of an affine map is positive")
  (statement := /-- Let $P \in \mathbb{R}^{n \times n}$ be positive definite and
    $A \in \mathbb{R}^{n \times n}$ with $A \ne I_n$.  The smallest nonzero singular value
    $\sigma$ (\cref{def:smallestNonzeroSingularValue}) of $P^{1/2}(A - I_n)P^{-1/2}$, the constant
    of \cref{ctds:ex:error-bound-examples:iii}, is positive.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.8~(iii). -/)
  (proof := /-- $P^{1/2}$ is invertible, so $P^{1/2}(A - I_n)P^{-1/2} \ne 0$ as $A \ne I_n$;
    apply \cref{lem:smallestNonzeroSingularValue-pos}. -/)]
theorem Matrix.smallestNonzeroSingularValue_sqrt_mul_sub_one_mul_inv_sqrt_pos
    {P : Matrix n n ℝ}
    (hP : P.PosDef)
    {A : Matrix n n ℝ}
    (hA : A ≠ 1) :
    0 < (toEuclideanLin (CFC.sqrt P * (A - 1) * (CFC.sqrt P)⁻¹)).smallestNonzeroSingularValue := by
  exact LinearMap.smallestNonzeroSingularValue_pos _
    (toEuclideanLin_sqrt_mul_sub_one_mul_inv_sqrt_ne_zero hP hA)

/-- **The linear error bound of an affine map is sharp**: under the hypotheses of
`Matrix.smallestNonzeroSingularValue_mul_infDist_fixedPoints_le`, if `A ≠ I` and `T` has a fixed
point, the bound holds with equality at some point outside `E_T`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.8 (iii). -/
@[blueprint "ctds:ex:error-bound-examples:iii:sharp"
  (title := "The linear error bound of an affine map is sharp")
  (statement := /-- Let $P$, $A$, $b$, $T$, $E_T$ and $\sigma$ be as in
    \cref{ctds:ex:error-bound-examples:iii}, and assume $A \ne I_n$ and $E_T \ne \emptyset$.
    Then there is $y \notin E_T$ with
    \[ \|T(y) - y\|_{2,P^{1/2}} = \sigma \operatorname{dist}(y, E_T). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.8~(iii). -/)
  (proof := /-- In the coordinates $z = P^{1/2}(x - x^\star)$ of
    \cref{ctds:ex:error-bound-examples:iii}, $M = P^{1/2}(A - I_n)P^{-1/2} \ne 0$ since
    $A \ne I_n$ and $P^{1/2}$ is invertible, and
    \cref{lem:exists-norm-eq-smallestNonzeroSingularValue-mul-infDist-ker} gives
    $z \notin \ker M$ with $\|Mz\|_2 = \sigma \operatorname{dist}(z, \ker M)$; take
    $y = x^\star + P^{-1/2} z$. -/)]
theorem Matrix.exists_norm_sub_eq_smallestNonzeroSingularValue_mul_infDist
    {P : Matrix n n ℝ}
    (hP : P.PosDef)
    {A : Matrix n n ℝ}
    {b : n → ℝ}
    (hA : A ≠ 1)
    (hE : (fixedPoints fun x : WithVectorNorm (weightedEuclidean hP) =>
      WithVectorNorm.of _ (A *ᵥ x.vec + b)).Nonempty) :
    ∃ y ∉ fixedPoints fun x : WithVectorNorm (weightedEuclidean hP) =>
        WithVectorNorm.of _ (A *ᵥ x.vec + b),
      ‖WithVectorNorm.of _ (A *ᵥ y.vec + b) - y‖ =
        (toEuclideanLin (CFC.sqrt P * (A - 1) * (CFC.sqrt P)⁻¹)).smallestNonzeroSingularValue *
          infDist y (fixedPoints fun x => WithVectorNorm.of _ (A *ᵥ x.vec + b)) := by
  obtain ⟨xstar, hxstar⟩ := hE
  -- a point `ζ ∉ ker M` with `‖M ζ‖₂ = σ dist(ζ, ker M)`, and `y = xstar + P^{-1/2} ζ`
  obtain ⟨ζ, hζ, heq⟩ := LinearMap.exists_norm_eq_smallestNonzeroSingularValue_mul_infDist_ker _
    (toEuclideanLin_sqrt_mul_sub_one_mul_inv_sqrt_ne_zero hP hA)
  have hy : WithLp.toLp 2 (CFC.sqrt P *ᵥ
      (xstar + WithVectorNorm.of (weightedEuclidean hP) ((CFC.sqrt P)⁻¹ *ᵥ ζ.ofLp) - xstar).vec) =
      ζ := by
    simp [mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_sqrt hP)]
  refine ⟨xstar + WithVectorNorm.of _ ((CFC.sqrt P)⁻¹ *ᵥ ζ.ofLp), fun h => hζ ?_, ?_⟩
  · rw [← hy]
    exact (mem_fixedPoints_affine_iff hP hxstar _).1 h
  · rw [norm_affine_sub_eq hP hxstar, infDist_affine_fixedPoints_eq hP hxstar, hy, heq]

variable {W : Matrix n n ℝ} {v d : n → ℝ}

/-- **The left eigenvectors of an irreducible row-stochastic matrix for `1`** are the multiples of
a positive vector: the spectral radius of `W` is `1`, and the Perron–Frobenius theorem applies. -/
private lemma Matrix.IsIrreducible.exists_pos_vecMul_eq_iff
    (hirr : W.IsIrreducible)
    (hW : W ∈ rowStochastic ℝ n) :
    ∃ w : n → ℝ, (∀ i, 0 < w i) ∧ ∀ u : n → ℝ, u ᵥ* W = u ↔ ∃ c : ℝ, c • w = u := by
  obtain ⟨w, hw, h⟩ := perron_frobenius_eigenspace_transpose hirr
  refine ⟨w, hw, fun u => ?_⟩
  rcases isEmpty_or_nonempty n with hn | hn
  · exact iff_of_true (Subsingleton.elim _ _) ⟨0, Subsingleton.elim _ _⟩
  -- `wᵀ W = ρ(W) wᵀ` and `W 1 = 1` give `ρ(W) wᵀ 1 = wᵀ 1 > 0`, so `ρ(W) = 1`
  have hwW : w ᵥ* W = W.realSpectralRadius • w := by
    have hmem : w ∈ Module.End.eigenspace (toLin' Wᵀ) W.realSpectralRadius :=
      h ▸ Submodule.mem_span_singleton_self w
    rwa [Module.End.mem_eigenspace_iff, toLin'_apply, mulVec_transpose] at hmem
  have hρ : W.realSpectralRadius = 1 := by
    have h1 : (w ᵥ* W) ⬝ᵥ 1 = w ⬝ᵥ 1 := by
      rw [← dotProduct_mulVec, (mem_rowStochastic.1 hW).2]
    rw [hwW, smul_dotProduct, smul_eq_mul] at h1
    have hpos : 0 < w ⬝ᵥ 1 := by
      rw [dotProduct_one]
      exact Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
    exact mul_right_cancel₀ hpos.ne' (h1.trans (one_mul _).symm)
  rw [← Submodule.mem_span_singleton, ← h, Module.End.mem_eigenspace_iff, toLin'_apply,
    mulVec_transpose, hρ, one_smul]

/-- **The left Perron vector of a strongly connected row-stochastic matrix is positive**: if `W`
is row stochastic and irreducible, `vᵀ W = vᵀ` and `vᵀ 1 = 1`, then `v > 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.8 (iv). -/
@[blueprint "ctds:ex:error-bound-examples:iv:pos"
  (title := "The left dominant eigenvector of an irreducible row-stochastic matrix is positive")
  (statement := /-- Let $W \in \mathbb{R}^{n \times n}$ be row stochastic with strongly
    connected digraph (irreducible), and let $v \in \mathbb{R}^n$ with
    $v^{\mathsf T} W = v^{\mathsf T}$ and $v^{\mathsf T} \mathbb{1}_n = 1$.  Then $v_i > 0$ for
    every $i$, so $D = \operatorname{diag}(v)$ is positive definite.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.8~(iv). -/)
  (proof := /-- By the Perron--Frobenius theorem for irreducible matrices
    (\cref{ctds:thm:pf:iv:left}), the left eigenspace of $W$ for $\rho(W)$ is the line spanned by
    a positive vector $w$.  Since $W \mathbb{1}_n = \mathbb{1}_n$,
    $\rho(W)\, w^{\mathsf T} \mathbb{1}_n = w^{\mathsf T} W \mathbb{1}_n = w^{\mathsf T}
    \mathbb{1}_n > 0$, so $\rho(W) = 1$.  So $v = cw$, and $c\, w^{\mathsf T} \mathbb{1}_n = 1$
    with $w^{\mathsf T} \mathbb{1}_n > 0$ gives $c > 0$. -/)]
theorem Matrix.IsIrreducible.pos_of_vecMul_eq
    (hirr : W.IsIrreducible)
    (hW : W ∈ rowStochastic ℝ n)
    (hv : v ᵥ* W = v)
    (hv1 : v ⬝ᵥ 1 = 1)
    (i : n) :
    0 < v i := by
  obtain ⟨w, hw, h⟩ := exists_pos_vecMul_eq_iff hirr hW
  obtain ⟨c, rfl⟩ := (h v).1 hv
  -- `c (wᵀ 1) = 1` with `wᵀ 1 > 0`, so `c > 0`
  have hpos : 0 < w ⬝ᵥ 1 := by
    rw [dotProduct_one]
    exact Finset.sum_pos (fun j _ => hw j) ⟨i, Finset.mem_univ i⟩
  rw [smul_dotProduct, smul_eq_mul] at hv1
  have hc : 0 < c := by nlinarith
  simpa using mul_pos hc (hw i)

/-- **The affine averaging map is nonexpansive in the weighted Euclidean norm of its left
eigenvector**: if `W` is row stochastic, `vᵀ W = vᵀ` and `D = diag(v) ≻ 0`, then
`x ↦ W x + d` is `1`-Lipschitz in `‖·‖_{2,D^{1/2}}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.8 (iv). -/
@[blueprint "ctds:ex:error-bound-examples:iv"
  (title := "The affine averaging map is nonexpansive in a diagonally weighted Euclidean norm")
  (statement := /-- Let $W \in \mathbb{R}^{n \times n}$ be row stochastic, $d \in \mathbb{R}^n$,
    and $v \in \mathbb{R}^n$ with $v^{\mathsf T} W = v^{\mathsf T}$ and
    $D = \operatorname{diag}(v)$ positive definite.  The map $\mathsf{T}_{W,d}(x) = Wx + d$ is
    nonexpansive with respect to $\|\cdot\|_{2,D^{1/2}}$
    (\cref{def:vectorNorm-weightedEuclidean}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.8~(iv). -/)
  (proof := /-- With entries $w_{ij}$, convexity of $s \mapsto s^2$ and the unit row sums give
    $(Wx)_i^2 \le \sum_j w_{ij} x_j^2$.  Hence, since $v^{\mathsf T} W = v^{\mathsf T}$,
    \[ \|Wx\|_{2,D^{1/2}}^2 = \sum_i v_i (Wx)_i^2 \le \sum_{i,j} v_i w_{ij} x_j^2
      = \sum_j v_j x_j^2 = \|x\|_{2,D^{1/2}}^2, \]
    and $\mathsf{T}_{W,d}(x) - \mathsf{T}_{W,d}(y) = W(x - y)$. -/)]
theorem Matrix.lipschitzWith_affineAveraging_weightedEuclidean
    (hW : W ∈ rowStochastic ℝ n)
    (hv : v ᵥ* W = v)
    (hD : (diagonal v).PosDef)
    (d : n → ℝ) :
    LipschitzWith 1 fun x : WithVectorNorm (weightedEuclidean hD) =>
      WithVectorNorm.of (weightedEuclidean hD) (W *ᵥ x.vec + d) := by
  obtain ⟨hW0, hW1⟩ := mem_rowStochastic_iff_sum.1 hW
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    show WithVectorNorm.of (weightedEuclidean hD) (W *ᵥ x.vec + d) -
      WithVectorNorm.of (weightedEuclidean hD) (W *ᵥ y.vec + d) =
      WithVectorNorm.of (weightedEuclidean hD) (W *ᵥ (x - y).vec) by ext1; simp [mulVec_sub],
    WithVectorNorm.norm_of, WithVectorNorm.norm_def,
    VectorNorm.weightedEuclidean_diagonal_apply, VectorNorm.weightedEuclidean_diagonal_apply]
  refine Real.sqrt_le_sqrt ?_
  set z := (x - y).vec
  calc ∑ i, v i * (W *ᵥ z) i ^ 2 ≤ ∑ i, v i * ∑ j, W i j * z j ^ 2 := by
        gcongr with i
        · exact (posDef_diagonal_iff.1 hD i).le
        -- `(W z)ᵢ² ≤ ∑ⱼ wᵢⱼ zⱼ²`: convexity of `s ↦ s²`, with unit row sums
        simpa [mulVec, dotProduct] using (even_two.convexOn_pow (𝕜 := ℝ)).map_sum_le
          (t := Finset.univ) (w := W i) (p := z) (fun j _ => hW0 i j) (hW1 i)
          (fun j _ => mem_univ _)
    _ = ∑ j, (∑ i, v i * W i j) * z j ^ 2 := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    -- `vᵀ W = vᵀ`
    _ = ∑ j, v j * z j ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← congrFun hv j]
        rfl

/-- **The affine averaging map has a fixed point when `vᵀ d = 0`**: if `W` is row stochastic and
irreducible, `vᵀ W = vᵀ`, `vᵀ 1 = 1` and `vᵀ d = 0`, then `x ↦ W x + d` has a fixed point.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.8 (iv). -/
@[blueprint "ctds:ex:error-bound-examples:iv:fixed-point"
  (title := "The affine averaging map has a fixed point")
  (statement := /-- Let $W \in \mathbb{R}^{n \times n}$ be row stochastic with strongly
    connected digraph (irreducible), and let $v, d \in \mathbb{R}^n$ with
    $v^{\mathsf T} W = v^{\mathsf T}$, $v^{\mathsf T} \mathbb{1}_n = 1$ and
    $v^{\mathsf T} d = 0$.  Then $\mathsf{T}_{W,d}(x) = Wx + d$ has a fixed point.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.8~(iv). -/)
  (proof := /-- By the Perron--Frobenius theorem (\cref{ctds:thm:pf:iv:left}), as in
    \cref{ctds:ex:error-bound-examples:iv:pos},
    $\ker\bigl((I_n - W)^{\mathsf T}\bigr) = \operatorname{span}\{v\}$.  Since
    $v^{\mathsf T} d = 0$, $d$ is orthogonal to $\ker\bigl((I_n - W)^{\mathsf T}\bigr)$, so it
    lies in the range of $I_n - W$: $(I_n - W)x = d$ for some $x$, a fixed point. -/)]
theorem Matrix.IsIrreducible.fixedPoints_affineAveraging_nonempty
    (hirr : W.IsIrreducible)
    (hW : W ∈ rowStochastic ℝ n)
    (hv : v ᵥ* W = v)
    (hv1 : v ⬝ᵥ 1 = 1)
    (hvd : v ⬝ᵥ d = 0) :
    (fixedPoints fun x => W *ᵥ x + d).Nonempty := by
  obtain ⟨w, hw, h⟩ := exists_pos_vecMul_eq_iff hirr hW
  -- `v = c w` with `c ≠ 0`, so `wᵀ d = 0`
  obtain ⟨c, rfl⟩ := (h v).1 hv
  have hc : c ≠ 0 := by
    rintro rfl
    simp at hv1
  have hwd : w ⬝ᵥ d = 0 := by
    rw [smul_dotProduct, smul_eq_mul] at hvd
    exact (mul_eq_zero.1 hvd).resolve_left hc
  -- `d` is orthogonal to `ker((I - W)ᵀ)`, the left eigenvectors of `W` for `1`, so it lies in
  -- the range of `I - W`
  obtain ⟨x, hx⟩ : WithLp.toLp 2 d ∈ LinearMap.range (toEuclideanLin (1 - W)) := by
    have hrange : LinearMap.range (toEuclideanLin (1 - W)) =
        (LinearMap.ker (toEuclideanLin (1 - W)ᴴ))ᗮ := by
      rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.orthogonal_ker,
        LinearMap.adjoint_adjoint]
    rw [hrange, Submodule.mem_orthogonal]
    intro u hu
    -- `u ∈ ker((I - W)ᵀ)`: `uᵀ W = uᵀ`, so `u = a w` and `⟪u, d⟫ = a wᵀ d = 0`
    rw [LinearMap.mem_ker, toLpLin_apply, WithLp.toLp_eq_zero,
      conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_one, sub_mulVec,
      one_mulVec, mulVec_transpose, sub_eq_zero] at hu
    obtain ⟨a, ha⟩ := (h u.ofLp).1 hu.symm
    rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, ← ha, star_trivial,
      dotProduct_smul, dotProduct_comm, hwd, smul_zero]
  refine ⟨x.ofLp, ?_⟩
  have hx' : (1 - W) *ᵥ x.ofLp = d := congrArg WithLp.ofLp hx
  rw [sub_mulVec, one_mulVec, sub_eq_iff_eq_add] at hx'
  exact (hx'.trans (add_comm _ _)).symm

/-- **The error-bound constant of an affine averaging map is positive**: if `n ≥ 2`, `W` is
irreducible and `D = diag(v) ≻ 0`, the smallest nonzero singular value of
`D^{1/2} (W - I) D^{-1/2}` is positive.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.8 (iv). -/
@[blueprint "ctds:ex:error-bound-examples:iv:sigma-pos"
  (title := "The error-bound constant of an affine averaging map is positive")
  (statement := /-- Let $n \ge 2$, $W \in \mathbb{R}^{n \times n}$ with strongly connected
    digraph (irreducible), and $v \in \mathbb{R}^n$ with $D = \operatorname{diag}(v)$ positive
    definite.  The smallest nonzero singular value $\sigma$
    (\cref{def:smallestNonzeroSingularValue}) of $D^{1/2}(W - I_n)D^{-1/2}$ is positive.
    With \cref{ctds:ex:error-bound-examples:iii} at $P = D$, $A = W$, $b = d$, the map
    $\mathsf{T}_{W,d}(x) = Wx + d$ satisfies the linear error bound of
    \cref{ctds:thm:fixed-point-flow:iv} in $\|\cdot\|_{2,D^{1/2}}$ with this $\sigma$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.8~(iv). -/)
  (proof := /-- Since $n \ge 2$ and the digraph is strongly connected, some row of $W$ has a
    positive off-diagonal entry, so $W \ne I_n$; apply
    \cref{ctds:ex:error-bound-examples:iii:pos} at $P = D$. -/)]
theorem Matrix.IsIrreducible.smallestNonzeroSingularValue_pos [Nontrivial n]
    (hirr : W.IsIrreducible)
    (hD : (diagonal v).PosDef) :
    0 < (toEuclideanLin (CFC.sqrt (diagonal v) * (W - 1) *
      (CFC.sqrt (diagonal v))⁻¹)).smallestNonzeroSingularValue := by
  refine smallestNonzeroSingularValue_sqrt_mul_sub_one_mul_inv_sqrt_pos hD fun hW1 => ?_
  -- on two indices or more, an irreducible matrix has a path `i → j` with `i ≠ j`: `W ≠ I`
  obtain ⟨i, j, hij⟩ := exists_pair_ne n
  obtain ⟨k, -, hk⟩ := (isIrreducible_iff_exists_pow_pos hirr.nonneg).1 hirr i j
  rw [hW1, one_pow, one_apply_ne hij] at hk
  exact lt_irrefl _ hk

end ErrorBoundAffine

section ErrorBoundSaturation

variable {δ : ℝ}

/-- **The soft-thresholding map is nonexpansive**: `x ↦ x - sat_δ(x)` is `1`-Lipschitz.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.8 (v). -/
@[blueprint "ctds:ex:error-bound-examples:v:nonexpansive"
  (title := "The soft-thresholding map is nonexpansive")
  (statement := /-- For $\delta \in \mathbb{R}$, the \emph{soft-thresholding} map
    $T(x) = x - \operatorname{sat}_\delta(x)$ on $\mathbb{R}$
    (\cref{ctds:ex:linear-exponential-decay:symmetric-saturation}) is nonexpansive.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.8~(v). -/)
  (proof := /-- $T$ vanishes on $[-\delta, \delta]$ and equals $x \mp \delta$ for
    $\pm x > \delta$: it is continuous and piecewise affine with slopes $0$ and $1$, hence
    nonexpansive. -/)]
theorem lipschitzWith_sub_symmetricSaturation (δ : ℝ) :
    LipschitzWith 1 fun x => x - symmetricSaturation δ x := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [symmetricSaturation_eq_min_max, NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total x y with h | h <;>
  · rw [abs_le]
    constructor <;>
    · simp only [min_def, max_def]
      split_ifs <;> cases abs_cases (x - y) <;> linarith

/-- **The fixed point of the soft-thresholding map**: for `δ > 0`, the only fixed point of
`x ↦ x - sat_δ(x)` is `0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.8 (v). -/
@[blueprint "ctds:ex:error-bound-examples:v:fixed-points"
  (title := "The fixed point of the soft-thresholding map")
  (statement := /-- For $\delta > 0$, the fixed-point set of the soft-thresholding map
    $T(x) = x - \operatorname{sat}_\delta(x)$ is $\{0\}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.8~(v). -/)
  (proof := /-- $T(x) = x$ if and only if $\operatorname{sat}_\delta(x) = 0$, that is,
    $x = 0$. -/)]
theorem fixedPoints_sub_symmetricSaturation
    (hδ : 0 < δ) :
    fixedPoints (fun x => x - symmetricSaturation δ x) = {0} := by
  ext x
  simp only [mem_fixedPoints, IsFixedPt, sub_eq_self, symmetricSaturation_eq_min_max,
    mem_singleton_iff, min_def, max_def]
  split_ifs <;> constructor <;> intro h <;> linarith

/-- **Local linear error bound of the soft-thresholding map**: for `0 < δ ≤ R`, the map
`T(x) = x - sat_δ(x)` satisfies `(δ / R) dist(y, E_T) ≤ ‖T y - y‖` on `[-R, R]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.8 (v). -/
@[blueprint "ctds:ex:error-bound-examples:v"
  (title := "Local linear error bound of the soft-thresholding map")
  (statement := /-- For $0 < \delta \le R$, the soft-thresholding map
    $T(x) = x - \operatorname{sat}_\delta(x)$, with fixed-point set $E_T$, satisfies the linear
    error bound of \cref{ctds:thm:fixed-point-flow:iv} on $K = [-R, R]$ with
    $\sigma = \delta / R$:
    \[ \frac{\delta}{R} \operatorname{dist}(y, E_T) \le |T(y) - y|, \qquad y \in [-R, R]. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.8~(v). -/)
  (proof := /-- $E_T = \{0\}$ (\cref{ctds:ex:error-bound-examples:v:fixed-points}), so
    $V_{E_T}(y) = |y|$, and $V_T(y) = |\operatorname{sat}_\delta(y)| = \min\{|y|, \delta\}$.  If
    $|y| \le \delta$, $V_T(y) = |y| \ge (\delta/R)|y|$; if $\delta < |y| \le R$,
    $V_T(y) = \delta \ge (\delta/R)|y|$. -/)]
theorem div_mul_infDist_fixedPoints_le_norm_symmetricSaturation {R : ℝ}
    (hδ : 0 < δ)
    (hR : δ ≤ R) :
    ∀ y ∈ Icc (-R) R, δ / R * infDist y (fixedPoints fun x => x - symmetricSaturation δ x) ≤
      ‖(y - symmetricSaturation δ y) - y‖ := by
  intro y hy
  have hR0 : 0 < R := hδ.trans_le hR
  -- `V_{E_T}(y) = |y|` and `V_T(y) = |sat_δ(y)| = min {|y|, δ}`
  rw [fixedPoints_sub_symmetricSaturation hδ, infDist_singleton, sub_sub_cancel_left, norm_neg,
    Real.dist_eq, sub_zero, Real.norm_eq_abs, symmetricSaturation_eq_min_max,
    div_mul_eq_mul_div, div_le_iff₀ hR0]
  have hyR : |y| ≤ R := abs_le.2 hy
  simp only [min_def, max_def]
  split_ifs <;> cases abs_cases y <;> cases abs_cases (-δ) <;> cases abs_cases δ <;>
    nlinarith

/-- **No global linear error bound for the soft-thresholding map**: for `δ > 0` and every
`σ > 0`, the bound `σ dist(y, E_T) ≤ ‖T y - y‖` fails at some `y ∈ ℝ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.8 (v). -/
@[blueprint "ctds:ex:error-bound-examples:v:not-global"
  (title := "No global linear error bound for the soft-thresholding map")
  (statement := /-- For $\delta > 0$, the soft-thresholding map
    $T(x) = x - \operatorname{sat}_\delta(x)$, with fixed-point set $E_T$, satisfies the linear
    error bound $\sigma \operatorname{dist}(y, E_T) \le |T(y) - y|$ on all of $\mathbb{R}$ for no
    $\sigma > 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.8~(v). -/)
  (proof := /-- For $|y| > \delta$, $V_T(y) / V_{E_T}(y) = \delta / |y|$
    (\cref{ctds:ex:error-bound-examples:v:fixed-points}), which is less than $\sigma$ for
    $|y| > \max\{\delta, \delta/\sigma\}$. -/)]
theorem not_forall_mul_infDist_fixedPoints_le_norm_symmetricSaturation {σ : ℝ}
    (hδ : 0 < δ)
    (hσ : 0 < σ) :
    ¬ ∀ y, σ * infDist y (fixedPoints fun x => x - symmetricSaturation δ x) ≤
      ‖(y - symmetricSaturation δ y) - y‖ := by
  intro h
  -- at `y = δ + δ / σ > δ`: `V_T(y) = δ < σ y = σ V_{E_T}(y)`
  have hy : 0 < δ / σ := div_pos hδ hσ
  have h' := h (δ + δ / σ)
  rw [fixedPoints_sub_symmetricSaturation hδ, infDist_singleton, sub_sub_cancel_left, norm_neg,
    Real.dist_eq, sub_zero, Real.norm_eq_abs, symmetricSaturation_eq_min_max,
    max_eq_right (by linarith), min_eq_left (by linarith), abs_of_pos (by linarith),
    abs_of_pos hδ, mul_add, mul_div_cancel₀ _ hσ.ne'] at h'
  nlinarith

end ErrorBoundSaturation
