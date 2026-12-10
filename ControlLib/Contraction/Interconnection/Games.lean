/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Contraction.Interconnection.Network
public import ControlLib.MatrixAlgebra.PerronFrobenius
public import ControlLib.Stability.Continuous.Defs
public import ControlLib.Stability.Discrete.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Architect
import ControlLib.Analysis.ConvexAnalysis.Subdifferential
import ControlLib.Contraction.Norms.OneSidedLipschitz
import ControlLib.Contraction.Properties.Equilibrium

/-!
# Games: Nash equilibria and Nash-seeking dynamics

Players `i ∈ ι` choose actions `xᵢ ∈ Eᵢ`, each `Eᵢ` a real inner product space, and player `i`
minimizes a cost `J i : (Π j, E j) → ℝ` of the joint action.  A joint action `xstar` is a Nash
equilibrium when no player lowers its cost by deviating alone.  Three dynamics seek a Nash
equilibrium: pseudogradient play `ẋᵢ = -∇ₓᵢ Jᵢ(x)`, best-response play `ẋᵢ = BRᵢ(x₋ᵢ) - xᵢ`, and
its synchronous discrete-time version `x⁺ = BR(x)`.  Their contractivity is the Network
Contraction Theorem of `Network.lean`: each player contracts in its own action, the players are
Lipschitz-coupled, and the gain matrix is Hurwitz (in discrete time, Schur).

As in `Network.lean`, the joint action with block `i` replaced by `z` is
`Function.update x i z`, so player `i`'s cost as a function of its own action is
`fun z => J i (Function.update x i z)`.  The standing assumptions are hypotheses of the theorems
that use them:

* (G1) `J i` is continuously differentiable and
  `StrongConvexOn univ (ν i) fun z => J i (Function.update x i z)` for every `x`;
* (G2) `LipschitzWith (ℓ i j) fun w => pseudogradient J (Function.update x j w) i` for `j ≠ i`
  and every `x`.

The gain matrices are those of `Network.lean`: `Γ_PG = gainMatrix ν ℓ`,
`Γ_BR = gainMatrix 1 (ℓ / ν)` and `Γ_BR,d = discreteGainMatrix 0 (ℓ / ν)`.

This file holds:

* `IsNashEquilibrium`, `pseudogradient`, `bestResponse` — the Nash equilibrium, the
  pseudogradient and the best-response map of a game;
* `pseudogradient_eq_zero_iff_isNashEquilibrium`, `PseudogradientPlay.contraction`,
  `PseudogradientPlay.existsUnique_isNashEquilibrium`,
  `PseudogradientPlay.globallyExponentiallyStableWithRate` — contraction of pseudogradient play;
* `isMinOn_iff_eq_bestResponse`, `lipschitzWith_bestResponse_update`,
  `bestResponse_eq_self_iff_isNashEquilibrium`, `BestResponsePlay.contraction`,
  `BestResponsePlay.existsUnique_isNashEquilibrium`,
  `BestResponsePlay.globallyExponentiallyStableWithRate` — contraction of best-response play;
* `BestResponsePlay.discrete_contraction`,
  `BestResponsePlay.existsUnique_isNashEquilibrium_of_isSchur`,
  `BestResponsePlay.globallyExponentiallyStableWithFactor` — the discrete-time best-response
  iteration;
* `Network.isHurwitz_gainMatrix_iff_isHurwitz_gainMatrix_div`,
  `Network.isHurwitz_gainMatrix_one_iff_isSchur_discreteGainMatrix_zero` — the three contraction
  conditions coincide;
* `AggregativeGame.*` — aggregative games: rates larger than the aggregate gains make
  pseudogradient play contracting.
-/

@[expose] public section

open Set Matrix Filter Topology LinearSystems Network

open scoped NNReal LogNorm Gradient RealInnerProductSpace

variable {ι : Type*} [DecidableEq ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)]

/-! ## Nash equilibria, the pseudogradient and the best response -/

section Defs

variable [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]

/-- **Nash equilibrium**: a joint action `xstar` at which no player lowers its cost by deviating
alone, `J i xstar ≤ J i (Function.update xstar i z)` for every player `i` and action `z`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (8.73). -/
@[blueprint "ctds:eq:Nash-equilibrium"
  (title := "Nash equilibrium")
  (statement := /-- Consider a game in which player $i \in \{1, \dots, N\}$ chooses an action
    $x_i \in E_i$ and has cost $\mathcal{J}_i(x_i, x_{-i})$, where $x_{-i}$ collects the other
    players' actions.  A joint action $x^\star$ is a \emph{Nash equilibrium} if
    \[ \mathcal{J}_i(x_i^\star, x_{-i}^\star) \le \mathcal{J}_i(x_i, x_{-i}^\star)
      \qquad \text{for all } x_i \in E_i \text{ and all } i. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(8.73). -/)]
def IsNashEquilibrium (J : ι → (Π j, E j) → ℝ) (xstar : Π j, E j) : Prop :=
  ∀ i (z : E i), J i xstar ≤ J i (Function.update xstar i z)

/-- **The pseudogradient of a game**: the joint map of the players' own-action gradients,
`(pseudogradient J x)ᵢ = ∇ₓᵢ Jᵢ(xᵢ, x₋ᵢ)`.  Pseudogradient play is `ẋ = -pseudogradient J x`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (8.74). -/
@[blueprint "ctds:eq:pseudogradient"
  (title := "Pseudogradient of a game")
  (statement := /-- The \emph{pseudogradient} of the game with costs $\mathcal{J}_i$
    (\cref{ctds:eq:Nash-equilibrium}) is the map
    \[ x \mapsto \bigl(\nabla_{x_1} \mathcal{J}_1(x_1, x_{-1}), \dots,
      \nabla_{x_N} \mathcal{J}_N(x_N, x_{-N})\bigr), \]
    and \emph{pseudogradient play} is the dynamics
    $\dot x_i = -\nabla_{x_i} \mathcal{J}_i(x_i, x_{-i})$, $i \in \{1, \dots, N\}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(8.74). -/)]
noncomputable def pseudogradient (J : ι → (Π j, E j) → ℝ) (x : Π j, E j) : Π i, E i :=
  fun i => ∇ (fun z => J i (Function.update x i z)) (x i)

open scoped Classical in
/-- **The best response of a game**: `(bestResponse J x)ᵢ` is a minimizer of player `i`'s cost
`z ↦ Jᵢ(z, x₋ᵢ)` against the others' actions, and `0` when there is none.  It depends on `x` only
through `x₋ᵢ`.  Best-response play is `ẋ = bestResponse J x - x`, and discrete-time best-response
play is `x⁺ = bestResponse J x`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (8.76). -/
@[blueprint "ctds:eq:best-response"
  (title := "Best response of a game")
  (statement := /-- The \emph{best response} of player $i$ to the others' actions $x_{-i}$ is
    a minimizer $\mathrm{BR}_i(x_{-i}) \in \operatorname{argmin}_{x_i} \mathcal{J}_i(x_i, x_{-i})$
    (\cref{ctds:eq:Nash-equilibrium}), read as $0$ when there is none, and
    $\mathrm{BR}(x) = \bigl(\mathrm{BR}_1(x_{-1}), \dots, \mathrm{BR}_N(x_{-N})\bigr)$.
    \emph{Best-response play} is the dynamics
    \[ \dot x_i = \mathrm{BR}_i(x_{-i}) - x_i, \qquad i \in \{1, \dots, N\}, \]
    and \emph{discrete-time best-response play} is $x^+ = \mathrm{BR}(x)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(8.76). -/)]
noncomputable def bestResponse (J : ι → (Π j, E j) → ℝ) (x : Π j, E j) : Π i, E i :=
  fun i => if h : ∃ z, IsMinOn (fun z => J i (Function.update x i z)) univ z then h.choose else 0

/-- Player `i`'s pseudogradient at `(z, x₋ᵢ)` is the gradient of its own-action cost at `z`. -/
private lemma pseudogradient_update_self (J : ι → (Π j, E j) → ℝ) (x : Π j, E j) (i : ι)
    (z : E i) :
    pseudogradient J (Function.update x i z) i = ∇ (fun w => J i (Function.update x i w)) z := by
  simp [pseudogradient]

omit [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)] in
/-- Player `i`'s best response does not depend on its own action. -/
@[blueprint "lem:bestResponse-update-self"
  (title := "The best response does not depend on the own action")
  (latexEnv := "lemma")
  (statement := /-- Player $i$'s best response (\cref{ctds:eq:best-response}) does not depend on
    its own action: for every joint action $x$ and every $z \in E_i$, the best response of
    player $i$ at the joint action $(z, x_{-i})$ equals its best response at $x$. -/)
  (proof := /-- Replacing $x_i$ by $z$ and then by $w$ gives the same joint action as replacing
    $x_i$ by $w$.  So player $i$'s own-action cost $w \mapsto \mathcal{J}_i(w, x_{-i})$ is the
    same function at $(z, x_{-i})$ and at $x$, and so is the minimizer chosen. -/)]
theorem bestResponse_update_self (J : ι → (Π j, E j) → ℝ) (x : Π j, E j) (i : ι)
    (z : E i) :
    bestResponse J (Function.update x i z) i = bestResponse J x i := by
  have h : (fun w => J i (Function.update (Function.update x i z) i w)) =
      fun w => J i (Function.update x i w) := by simp
  simp only [bestResponse]
  rw [h]

/-- **Zeros of the pseudogradient are the Nash equilibria**: if every cost is differentiable and
convex in the player's own action, then `pseudogradient J x = 0` if and only if `x` is a Nash
equilibrium.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.32. -/
@[blueprint "ctds:thm:pseudogradient-contraction:nash"
  (title := "Zeros of the pseudogradient are the Nash equilibria")
  (latexEnv := "lemma")
  (statement := /-- Let each cost $\mathcal{J}_i$ be differentiable and convex in the own action
    $x_i$ for every $x_{-i}$.  Then a joint action $x$ is a zero of the pseudogradient
    (\cref{ctds:eq:pseudogradient}), $\nabla_{x_i} \mathcal{J}_i(x_i, x_{-i}) = 0$ for every $i$,
    if and only if it is a Nash equilibrium (\cref{ctds:eq:Nash-equilibrium}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.32. -/)
  (proof := /-- For each $i$, the function $z \mapsto \mathcal{J}_i(z, x_{-i})$ is convex and
    differentiable, so it is minimized at $x_i$ if and only if its gradient vanishes there
    (\cref{thm:convexOn-isMinOn-iff-gradient-eq-zero}).  Being minimized at $x_i$ for every $i$
    is the definition of a Nash equilibrium. -/)]
theorem pseudogradient_eq_zero_iff_isNashEquilibrium {J : ι → (Π j, E j) → ℝ} {x : Π j, E j}
    (hJ : ∀ i, Differentiable ℝ (J i))
    (hconv : ∀ i x, ConvexOn ℝ univ fun z => J i (Function.update x i z)) :
    pseudogradient J x = 0 ↔ IsNashEquilibrium J x := by
  simp only [funext_iff, Pi.zero_apply, IsNashEquilibrium]
  refine forall_congr' fun i => ?_
  -- `x i` minimizes the convex own-action cost iff its gradient vanishes there
  rw [pseudogradient, ← (hconv i x).isMinOn_iff_gradient_eq_zero (by simp)
    ((hJ i).comp_update x i _), isMinOn_univ_iff, Function.update_eq_self]

end Defs

variable [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  {J : ι → (Π j, E j) → ℝ} {Y : Type*}

/-! ## Pseudogradient play -/

namespace PseudogradientPlay

variable [Fintype ι] {s : ContinuousSystem (Π i, E i) Unit Y} {ν : ι → ℝ≥0}
  {ℓ : ι → ι → ℝ≥0}

/-- The pseudogradient of continuously differentiable costs is continuous: `∇ₓᵢ Jᵢ(x)` is the
Riesz representative of `DJᵢ(x)` restricted to block `i`. -/
@[blueprint "lem:pseudogradientPlay-continuous-pseudogradient"
  (title := "The pseudogradient of continuously differentiable costs is continuous")
  (latexEnv := "lemma")
  (statement := /-- Let the action spaces $E_i$ be finite-dimensional and every cost
    $\mathcal{J}_i$ continuously differentiable.  Then the pseudogradient
    (\cref{ctds:eq:pseudogradient}) is continuous. -/)
  (proof := /-- $\nabla_{x_i} \mathcal{J}_i(x)$ is the Riesz representative of the derivative
    $D\mathcal{J}_i(x)$ restricted to the block $E_i$.  The derivative is continuous in $x$, and
    the restriction to a block and the Riesz isomorphism are continuous linear maps. -/)]
theorem continuous_pseudogradient (hJ : ∀ i, ContDiff ℝ 1 (J i)) :
    Continuous (pseudogradient J) := by
  have h (x : Π j, E j) (i : ι) : pseudogradient J x i = (InnerProductSpace.toDual ℝ (E i)).symm
      ((fderiv ℝ (J i) x).comp (ContinuousLinearMap.single ℝ E i)) := by
    have := HasFDerivAt.comp_update (x := x) (i := i) (z₀ := x i)
      (((hJ i).differentiable one_ne_zero) (Function.update x i (x i))).hasFDerivAt
    rw [Function.update_eq_self] at this
    rw [pseudogradient, gradient, this.fderiv]
  refine continuous_pi fun i => ?_
  simp only [h]
  exact (InnerProductSpace.toDual ℝ (E i)).symm.continuous.comp
    (((hJ i).continuous_fderiv one_ne_zero).clm_comp continuous_const)

/-- Under (G1), the zeros of the pseudogradient are the Nash equilibria. -/
private lemma pseudogradient_eq_zero_iff_of_strongConvexOn (hJ : ∀ i, ContDiff ℝ 1 (J i))
    (hconv : ∀ i x, StrongConvexOn univ (ν i : ℝ) fun z => J i (Function.update x i z))
    (x : Π j, E j) :
    pseudogradient J x = 0 ↔ IsNashEquilibrium J x :=
  pseudogradient_eq_zero_iff_isNashEquilibrium (fun i => (hJ i).differentiable one_ne_zero)
    fun i x => (hconv i x).convexOn (ν i).coe_nonneg

/-- **Contraction of pseudogradient play**: under (G1) and (G2), for every rate `c` below
`-α(Γ_PG)`, with `Γ_PG = gainMatrix ν ℓ` the pseudogradient gain matrix, some diagonally weighted
ℓ₂ composite norm gives `osL ≤ -c` for pseudogradient play.  When `Γ_PG` is Hurwitz and
`0 < c`, the dynamics are strongly infinitesimally contracting with rate `c`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.32. -/
@[blueprint "ctds:thm:pseudogradient-contraction:contracting"
  (title := "Contraction of pseudogradient play")
  (statement := /-- Consider a game with finite-dimensional action spaces $E_i$ and costs
    $\mathcal{J}_i$ (\cref{ctds:eq:Nash-equilibrium}) such that, for each $i$,
    \begin{enumerate}
    \item[(G1)] $\mathcal{J}_i$ is continuously differentiable and
      $x_i \mapsto \mathcal{J}_i(x_i, x_{-i})$ is $\nu_i$-strongly convex, uniformly in $x_{-i}$;
    \item[(G2)] for each $j \ne i$, the partial gradient
      $x_j \mapsto \nabla_{x_i} \mathcal{J}_i(x_i, x_{-i})$ is $\ell_{ij}$-Lipschitz, uniformly
      in the remaining actions.
    \end{enumerate}
    Let $\Gamma_{\mathrm{PG}}$ be the \emph{pseudogradient gain matrix}, the gain matrix
    (\cref{ctds:eq:gain-matrix}) with $(\Gamma_{\mathrm{PG}})_{ii} = -\nu_i$ and
    $(\Gamma_{\mathrm{PG}})_{ij} = \ell_{ij}$ for $j \ne i$.  Then, for every
    $c < -\alpha(\Gamma_{\mathrm{PG}})$, there are weights $\eta \in \mathbb{R}^N_{>0}$ such
    that, in the weighted $\ell_2$ composite norm
    $\|x\|_\eta = \bigl(\sum_i \eta_i \|x_i\|^2\bigr)^{1/2}$, the pseudogradient play
    (\cref{ctds:eq:pseudogradient}) satisfies
    $\operatorname{osL}_\eta \le -c$ (\cref{def:vectorNorm-oneSidedLipschitz}).  In particular,
    if $\Gamma_{\mathrm{PG}}$ is Hurwitz, then for every rate
    $c \in (0, |\alpha(\Gamma_{\mathrm{PG}})|)$ pseudogradient play is strongly infinitesimally
    contracting with rate $c$ in a composite norm whose weights depend on $c$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.32. -/)
  (proof := /-- The $i$-th component of the field is
    $\mathsf{F}_i(x) = -\nabla_{x_i} \mathcal{J}_i(x_i, x_{-i})$, continuous by (G1).  By (G1)
    and the first-order characterization of strong convexity
    (\cref{ctds:lemma:convexity+Demidovich:C1-iff-C4:osL}), the node map
    $x_i \mapsto \mathsf{F}_i(x_i, x_{-i})$ has $\operatorname{osL} \le -\nu_i$ for every
    $x_{-i}$: contractivity at each node with $c_i = \nu_i$.  By (G2) and
    \cref{lem:network-norm-sub-update-le-sum-of-lipschitzWith}, the interconnections are
    Lipschitz with gains $\ell_{ij}$.  The gain matrix of the network is
    $\Gamma_{\mathrm{PG}}$, and the Network Contraction Theorem
    (\cref{ctds:thm:contractivity-interconnected}) with
    $\varepsilon = -\alpha(\Gamma_{\mathrm{PG}}) - c > 0$ gives the weights. -/)]
theorem contraction
    (hF : ∀ t x, s.F t x () = -pseudogradient J x)
    (hJ : ∀ i, ContDiff ℝ 1 (J i))
    (hconv : ∀ i x, StrongConvexOn univ (ν i : ℝ) fun z => J i (Function.update x i z))
    (hℓ : ∀ i j, j ≠ i → ∀ x,
      LipschitzWith (ℓ i j) fun w => pseudogradient J (Function.update x j w) i)
    {c : ℝ}
    (hc : c < -(gainMatrix (fun i => (ν i : ℝ)) ℓ).spectralAbscissa) :
    ∃ (η : ι → ℝ) (hη : (diagonal η).PosDef), ∀ t,
      (VectorNorm.composite (fun i => VectorNorm.induced (LinearEquiv.refl ℝ (E i)))
          (VectorNorm.isMonotone_weightedEuclidean_diagonal hη)).oneSidedLipschitz univ
          (s.vectorField (fun _ => ()) t) ≤ ((-c : ℝ) : EReal) := by
  have hd (i : ι) (x : Π j, E j) : Differentiable ℝ fun z => J i (Function.update x i z) :=
    ((hJ i).differentiable one_ne_zero).comp_update x i
  -- the Network Contraction Theorem with `Fᵢ(x) = -∇ₓᵢ Jᵢ(x)`, `cᵢ = νᵢ` and `ε = -α(Γ_PG) - c`
  obtain ⟨η, hη, h⟩ := network_contraction (F := fun i _ x => -pseudogradient J x i)
    (fun t x => by rw [hF]; rfl)
    (fun i _ => ((continuous_apply i).comp (continuous_pseudogradient hJ)).neg)
    (c := fun i => ν i)
    -- contractivity at each node: `-∇ₓᵢ Jᵢ(·, x₋ᵢ)` has `osL ≤ -νᵢ` by (G1)
    (fun i _ x => by
      simp only [pseudogradient_update_self]
      exact (hconv i x).oneSidedLipschitz_neg_gradient_le fun z _ => hd i x z)
    -- Lipschitz interconnections with gains `ℓᵢⱼ`, by (G2)
    (fun i _ x y => by
      rw [neg_sub_neg, norm_sub_rev]
      exact norm_sub_update_le_sum_of_lipschitzWith (F := fun x => pseudogradient J x i) (hℓ i)
        x y)
    (ε := -(gainMatrix (fun i => (ν i : ℝ)) ℓ).spectralAbscissa - c) (by linarith)
  exact ⟨η, hη, fun t => (h t).trans_eq (by congr 1; ring)⟩

/-- **Pseudogradient play contracts under a Hurwitz gain matrix**: under (G1) and (G2), if
`Γ_PG = gainMatrix ν ℓ` is Hurwitz, pseudogradient play is strongly infinitesimally contracting
with some rate `c > 0` in some diagonally weighted ℓ₂ composite norm. -/
@[blueprint "lem:pseudogradientPlay-exists-pos-contraction-of-isHurwitz"
  (title := "Pseudogradient play contracts under a Hurwitz gain matrix")
  (latexEnv := "lemma")
  (statement := /-- Under (G1) and (G2) of
    \cref{ctds:thm:pseudogradient-contraction:contracting}, if the pseudogradient gain matrix
    $\Gamma_{\mathrm{PG}}$ is Hurwitz (\cref{def:stability-isHurwitz}), there are a rate $c > 0$
    and weights $\eta \in \mathbb{R}^N_{>0}$ such that, in the weighted $\ell_2$ composite norm
    $\|x\|_\eta = \bigl(\sum_i \eta_i \|x_i\|^2\bigr)^{1/2}$, pseudogradient play
    (\cref{ctds:eq:pseudogradient}) satisfies $\operatorname{osL}_\eta \le -c$
    (\cref{def:vectorNorm-oneSidedLipschitz}). -/)
  (proof := /-- With no players the state space is a point, where every one-sided Lipschitz
    bound holds (\cref{lem:vectorNorm-oneSidedLipschitz-le-of-subsingleton}).  Otherwise
    Hurwitz means $\alpha(\Gamma_{\mathrm{PG}}) < 0$ (\cref{ctds:sec:spectral:isHurwitz-iff});
    take $c = -\alpha(\Gamma_{\mathrm{PG}})/2$ in
    \cref{ctds:thm:pseudogradient-contraction:contracting}. -/)]
theorem exists_pos_contraction_of_isHurwitz
    (hF : ∀ t x, s.F t x () = -pseudogradient J x)
    (hJ : ∀ i, ContDiff ℝ 1 (J i))
    (hconv : ∀ i x, StrongConvexOn univ (ν i : ℝ) fun z => J i (Function.update x i z))
    (hℓ : ∀ i j, j ≠ i → ∀ x,
      LipschitzWith (ℓ i j) fun w => pseudogradient J (Function.update x j w) i)
    (hH : IsHurwitz (gainMatrix (fun i => (ν i : ℝ)) ℓ)) :
    ∃ c > 0, ∃ (η : ι → ℝ) (hη : (diagonal η).PosDef), ∀ t,
      (VectorNorm.composite (fun i => VectorNorm.induced (LinearEquiv.refl ℝ (E i)))
          (VectorNorm.isMonotone_weightedEuclidean_diagonal hη)).oneSidedLipschitz univ
          (s.vectorField (fun _ => ()) t) ≤ ((-c : ℝ) : EReal) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- no players: the state space is a point, where every one-sided Lipschitz bound holds
    exact ⟨1, one_pos, fun _ => 1, posDef_diagonal_iff.2 fun _ => one_pos,
      fun _ => VectorNorm.oneSidedLipschitz_le_of_subsingleton _⟩
  -- Hurwitz: `α(Γ_PG) < 0`; take `c = -α(Γ_PG) / 2`
  have hα := (isHurwitz_iff_spectralAbscissa_neg _).1 hH
  obtain ⟨η, hη, h⟩ := contraction hF hJ hconv hℓ
    (c := -(gainMatrix (fun i => (ν i : ℝ)) ℓ).spectralAbscissa / 2) (by linarith)
  exact ⟨_, by linarith, η, hη, h⟩

/-- **Unique Nash equilibrium under a Hurwitz pseudogradient gain matrix**: under (G1) and (G2),
if `Γ_PG = gainMatrix ν ℓ` is Hurwitz, the game has exactly one Nash equilibrium.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.32. -/
@[blueprint "ctds:thm:pseudogradient-contraction:unique"
  (title := "Unique Nash equilibrium under a Hurwitz pseudogradient gain matrix")
  (statement := /-- Under (G1) and (G2) of
    \cref{ctds:thm:pseudogradient-contraction:contracting}, if the pseudogradient gain matrix
    $\Gamma_{\mathrm{PG}}$ is Hurwitz (\cref{def:stability-isHurwitz}), the game has a unique
    Nash equilibrium (\cref{ctds:eq:Nash-equilibrium}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.32. -/)
  (proof := /-- By \cref{lem:pseudogradientPlay-exists-pos-contraction-of-isHurwitz}, the field
    $x \mapsto -\nabla \mathcal{J}(x)$, continuous by
    \cref{lem:pseudogradientPlay-continuous-pseudogradient}, has $\operatorname{osL} \le -c$ in a
    composite norm for some $c > 0$, so it has exactly one zero
    (\cref{ctds:thm:main-contractivity-result:ii:equilibrium:whole-space:vectorNorm}).  Strong
    convexity makes each own-action cost convex, so the zeros of the pseudogradient are the Nash
    equilibria (\cref{ctds:thm:pseudogradient-contraction:nash}). -/)]
theorem existsUnique_isNashEquilibrium
    (hJ : ∀ i, ContDiff ℝ 1 (J i))
    (hconv : ∀ i x, StrongConvexOn univ (ν i : ℝ) fun z => J i (Function.update x i z))
    (hℓ : ∀ i j, j ≠ i → ∀ x,
      LipschitzWith (ℓ i j) fun w => pseudogradient J (Function.update x j w) i)
    (hH : IsHurwitz (gainMatrix (fun i => (ν i : ℝ)) ℓ)) :
    ∃! xstar, IsNashEquilibrium J xstar := by
  -- pseudogradient play contracts with some rate `c > 0` in a composite norm
  let s : ContinuousSystem (Π i, E i) Unit Unit :=
    ⟨fun _ x _ => -pseudogradient J x, fun _ _ _ => ()⟩
  obtain ⟨c, hc, η, hη, h⟩ :=
    exists_pos_contraction_of_isHurwitz (s := s) (fun _ _ => rfl) hJ hconv hℓ hH
  -- so the continuous field `-∇𝒥` has exactly one zero
  obtain ⟨xstar, hxstar, huniq⟩ := existsUnique_eq_zero_of_vectorNorm_oneSidedLipschitz_le
    (F := fun x => -pseudogradient J x) (continuous_pseudogradient hJ).neg (h 0) hc
  -- the zeros of the pseudogradient are the Nash equilibria
  have hnash := pseudogradient_eq_zero_iff_of_strongConvexOn hJ hconv
  refine ⟨xstar, (hnash xstar).1 (neg_eq_zero.1 hxstar), fun y hy => huniq y ?_⟩
  simp only [(hnash y).2 hy, neg_zero]

/-- **Pseudogradient play converges exponentially to the Nash equilibrium**: under (G1) and (G2),
every Nash equilibrium is globally exponentially stable for pseudogradient play with every rate
`c < -α(Γ_PG)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.32. -/
@[blueprint "ctds:thm:pseudogradient-contraction:ges"
  (title := "Pseudogradient play converges exponentially to the Nash equilibrium")
  (statement := /-- Under (G1) and (G2) of
    \cref{ctds:thm:pseudogradient-contraction:contracting}, let $x^\star$ be a Nash equilibrium
    (\cref{ctds:eq:Nash-equilibrium}) and $c < -\alpha(\Gamma_{\mathrm{PG}})$.  Then $x^\star$ is
    globally exponentially stable with rate $c$
    (\cref{def:continuousSystem-globallyExponentiallyStableWithRate}) for pseudogradient play
    (\cref{ctds:eq:pseudogradient}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.32. -/)
  (proof := /-- Strong convexity makes each own-action cost convex, so $x^\star$ is a zero of the
    pseudogradient (\cref{ctds:thm:pseudogradient-contraction:nash}), an equilibrium of
    pseudogradient play.  By \cref{ctds:thm:pseudogradient-contraction:contracting} the field
    has $\operatorname{osL} \le -c$ in a composite norm, and
    \cref{ctds:thm:main-contractivity-result:ii:vectorNorm} gives global exponential stability
    with rate $c$. -/)]
theorem globallyExponentiallyStableWithRate {xstar : Π j, E j}
    (hF : ∀ t x, s.F t x () = -pseudogradient J x)
    (hJ : ∀ i, ContDiff ℝ 1 (J i))
    (hconv : ∀ i x, StrongConvexOn univ (ν i : ℝ) fun z => J i (Function.update x i z))
    (hℓ : ∀ i j, j ≠ i → ∀ x,
      LipschitzWith (ℓ i j) fun w => pseudogradient J (Function.update x j w) i)
    {c : ℝ}
    (hc : c < -(gainMatrix (fun i => (ν i : ℝ)) ℓ).spectralAbscissa)
    (hxstar : IsNashEquilibrium J xstar) :
    s.GloballyExponentiallyStableWithRate xstar c := by
  -- `x⋆` is a zero of the pseudogradient, an equilibrium of pseudogradient play
  have hzero := (pseudogradient_eq_zero_iff_of_strongConvexOn hJ hconv xstar).2 hxstar
  -- the field is `-∇𝒥` at every time, with `osL ≤ -c` in a composite norm
  obtain ⟨η, hη, h⟩ := contraction hF hJ hconv hℓ hc
  have h0 := h 0
  rw [ContinuousSystem.vectorField_eq_of_timeInvariant hF] at h0
  exact ContinuousSystem.globallyExponentiallyStableWithRateOn_of_vectorNorm_oneSidedLipschitz_le
    hF h0 (fun _ _ _ _ _ _ _ => mem_univ _) (mem_univ xstar) (by rw [hzero, neg_zero])

end PseudogradientPlay

/-! ## Best-response play -/

/-- **The best response is the unique minimizer**: if player `i`'s cost is differentiable and
`ν`-strongly convex in its own action, `ν > 0`, then `z` minimizes it if and only if
`z = (bestResponse J x)ᵢ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (8.76). -/
@[blueprint "ctds:eq:best-response:isMinOn"
  (title := "The best response is the unique minimizer")
  (latexEnv := "lemma")
  (statement := /-- Let $E_i$ be finite-dimensional, $\nu > 0$, and let
    $z \mapsto \mathcal{J}_i(z, x_{-i})$ be differentiable and $\nu$-strongly convex.  Then
    $z$ minimizes $\mathcal{J}_i(\cdot, x_{-i})$ if and only if $z = \mathrm{BR}_i(x_{-i})$
    (\cref{ctds:eq:best-response}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(8.76). -/)
  (proof := /-- A differentiable $\nu$-strongly convex function with $\nu > 0$ on a
    finite-dimensional space has exactly one minimizer
    (\cref{lem:strongConvexOn-existsUnique-isMinOn}).  So a minimizer exists, the best response
    is a minimizer, and every minimizer equals it. -/)]
theorem isMinOn_iff_eq_bestResponse {i : ι} {x : Π j, E j} {ν : ℝ}
    (hd : Differentiable ℝ fun z => J i (Function.update x i z))
    (hconv : StrongConvexOn univ ν fun z => J i (Function.update x i z))
    (hν : 0 < ν)
    (z : E i) :
    IsMinOn (fun z => J i (Function.update x i z)) univ z ↔ z = bestResponse J x i := by
  obtain ⟨m, hm, huniq⟩ := hconv.existsUnique_isMinOn hν hd
  have hex : ∃ z, IsMinOn (fun z => J i (Function.update x i z)) univ z := ⟨m, hm⟩
  -- a minimizer exists, so the best response is one, and every minimizer is `m`
  have hBR : bestResponse J x i = hex.choose := by simp [bestResponse, hex]
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · rw [hBR, huniq z hz, huniq _ hex.choose_spec]
  · rw [hz, hBR]
    exact hex.choose_spec

/-- **The best response is Lipschitz in the others' actions**: if player `i`'s cost is
differentiable and `ν`-strongly convex in its own action, `ν > 0`, uniformly in the others, and
its partial gradient is `ℓ`-Lipschitz in `xⱼ`, `j ≠ i`, uniformly in the remaining actions, then
`BRᵢ` is `ℓ / ν`-Lipschitz in `xⱼ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.33. -/
@[blueprint "ctds:thm:best-response-contraction:lipschitz"
  (title := "The best response is Lipschitz in the others' actions")
  (latexEnv := "lemma")
  (statement := /-- Let $E_i$ be finite-dimensional, $\nu > 0$, $j \ne i$, and let
    $\mathcal{J}_i$ be differentiable, $x_i \mapsto \mathcal{J}_i(x_i, x_{-i})$ $\nu$-strongly
    convex for every $x_{-i}$, and $x_j \mapsto \nabla_{x_i} \mathcal{J}_i(x_i, x_{-i})$
    $\ell$-Lipschitz, uniformly in the remaining actions.  Then the best response
    (\cref{ctds:eq:best-response}) $x_j \mapsto \mathrm{BR}_i(x_{-i})$ is
    $(\ell / \nu)$-Lipschitz, uniformly in the remaining actions.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.33. -/)
  (proof := /-- Fix action profiles $x_{-i}$, $y_{-i}$ that differ only in block $j$, and let
    $p = \mathrm{BR}_i(x_{-i})$, $q = \mathrm{BR}_i(y_{-i})$.  Both are minimizers
    (\cref{ctds:eq:best-response:isMinOn}), so $\nabla_{x_i} \mathcal{J}_i(p, x_{-i}) = 0 =
    \nabla_{x_i} \mathcal{J}_i(q, y_{-i})$ (\cref{thm:convexOn-isMinOn-iff-gradient-eq-zero}).
    Strong monotonicity of the gradient (\cref{ctds:lemma:convexity+Demidovich:C1-iff-C4}) and
    the Lipschitz bound give
    \[ \nu \|p - q\|^2 \le \langle \nabla_{x_i} \mathcal{J}_i(p, x_{-i}) -
      \nabla_{x_i} \mathcal{J}_i(q, x_{-i}), p - q \rangle =
      \langle \nabla_{x_i} \mathcal{J}_i(q, y_{-i}) - \nabla_{x_i} \mathcal{J}_i(q, x_{-i}),
      p - q \rangle \le \ell \|x_j - y_j\| \|p - q\|. \]
    Divide by $\nu \|p - q\|$ when $p \ne q$. -/)]
theorem lipschitzWith_bestResponse_update {i j : ι} {ν ℓ : ℝ≥0}
    (hJ : Differentiable ℝ (J i))
    (hconv : ∀ x, StrongConvexOn univ (ν : ℝ) fun z => J i (Function.update x i z))
    (hν : 0 < ν)
    (hℓ : ∀ x, LipschitzWith ℓ fun w => pseudogradient J (Function.update x j w) i)
    (hji : j ≠ i)
    (x : Π k, E k) :
    LipschitzWith (ℓ / ν) fun w => bestResponse J (Function.update x j w) i := by
  have hd (y : Π k, E k) : Differentiable ℝ fun z => J i (Function.update y i z) :=
    hJ.comp_update y i
  have hν' : (0 : ℝ) < ν := hν
  -- the best response minimizes the own-action cost, so the own-action gradient vanishes there
  have hgrad (y : Π k, E k) :
      ∇ (fun z => J i (Function.update y i z)) (bestResponse J y i) = 0 :=
    (((hconv y).convexOn ν.coe_nonneg).isMinOn_iff_gradient_eq_zero (by simp) (hd y _)).1
      ((isMinOn_iff_eq_bestResponse (hd y) (hconv y) hν' _).2 rfl)
  refine LipschitzWith.of_dist_le_mul fun w w' => ?_
  set p := bestResponse J (Function.update x j w) i
  set q := bestResponse J (Function.update x j w') i
  -- the partial gradients at `q` against `x₋ᵢ` and `y₋ᵢ` differ by at most `ℓ ‖xⱼ - yⱼ‖`
  have hlip : ‖∇ (fun z => J i (Function.update (Function.update x j w') i z)) q -
      ∇ (fun z => J i (Function.update (Function.update x j w) i z)) q‖ ≤ ℓ * dist w' w := by
    rw [← pseudogradient_update_self, ← pseudogradient_update_self, Function.update_comm hji,
      Function.update_comm hji, ← dist_eq_norm]
    exact (hℓ (Function.update x i q)).dist_le_mul w' w
  -- strong monotonicity of the gradient, with `∇ Jᵢ(p, x₋ᵢ) = 0 = ∇ Jᵢ(q, y₋ᵢ)`
  have key : ν * ‖p - q‖ ^ 2 ≤ ℓ * dist w w' * ‖p - q‖ :=
    calc ν * ‖p - q‖ ^ 2
        ≤ ⟪∇ (fun z => J i (Function.update (Function.update x j w) i z)) p -
          ∇ (fun z => J i (Function.update (Function.update x j w) i z)) q, p - q⟫ :=
          (hconv _).mul_norm_sub_sq_le_inner_gradient_sub (hd _ p) (hd _ q) (mem_univ p)
            (mem_univ q)
      _ = ⟪∇ (fun z => J i (Function.update (Function.update x j w') i z)) q -
          ∇ (fun z => J i (Function.update (Function.update x j w) i z)) q, p - q⟫ := by
          have hp : ∇ (fun z => J i (Function.update (Function.update x j w) i z)) p = 0 :=
            hgrad _
          have hq : ∇ (fun z => J i (Function.update (Function.update x j w') i z)) q = 0 :=
            hgrad _
          rw [hp, hq]
      _ ≤ ‖∇ (fun z => J i (Function.update (Function.update x j w') i z)) q -
          ∇ (fun z => J i (Function.update (Function.update x j w) i z)) q‖ * ‖p - q‖ :=
          real_inner_le_norm _ _
      _ ≤ ℓ * dist w w' * ‖p - q‖ := by
          rw [dist_comm w]
          gcongr
  -- divide by `ν ‖p - q‖` when `p ≠ q`
  rw [dist_eq_norm p q, NNReal.coe_div, div_mul_eq_mul_div, le_div_iff₀ hν']
  rcases (norm_nonneg (p - q)).eq_or_lt with h | h
  · rw [← h, zero_mul]
    positivity
  · exact le_of_mul_le_mul_right (by nlinarith [key]) h

/-- **Fixed points of the best response are the Nash equilibria**: if every cost is
differentiable and `νᵢ`-strongly convex in the own action, `νᵢ > 0`, then
`bestResponse J x = x` if and only if `x` is a Nash equilibrium.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (8.78). -/
@[blueprint "ctds:eq:discrete-best-response:nash"
  (title := "Fixed points of the best response are the Nash equilibria")
  (latexEnv := "lemma")
  (statement := /-- Let the action spaces be finite-dimensional, and let each $\mathcal{J}_i$ be
    differentiable with $x_i \mapsto \mathcal{J}_i(x_i, x_{-i})$ $\nu_i$-strongly convex for
    every $x_{-i}$, $\nu_i > 0$.  Then $\mathrm{BR}(x) = x$ (\cref{ctds:eq:best-response}) if
    and only if $x$ is a Nash equilibrium (\cref{ctds:eq:Nash-equilibrium}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(8.78). -/)
  (proof := /-- $\mathrm{BR}_i(x_{-i}) = x_i$ for every $i$ says, by
    \cref{ctds:eq:best-response:isMinOn}, that $x_i$ minimizes
    $\mathcal{J}_i(\cdot, x_{-i})$ for every $i$, which is the definition of a Nash
    equilibrium. -/)]
theorem bestResponse_eq_self_iff_isNashEquilibrium {x : Π j, E j} {ν : ι → ℝ≥0}
    (hJ : ∀ i, Differentiable ℝ (J i))
    (hconv : ∀ i x, StrongConvexOn univ (ν i : ℝ) fun z => J i (Function.update x i z))
    (hν : ∀ i, 0 < ν i) :
    bestResponse J x = x ↔ IsNashEquilibrium J x := by
  simp only [funext_iff, IsNashEquilibrium]
  refine forall_congr' fun i => ?_
  -- `BRᵢ(x₋ᵢ) = xᵢ` says that `xᵢ` minimizes `Jᵢ(·, x₋ᵢ)`
  rw [eq_comm, ← isMinOn_iff_eq_bestResponse ((hJ i).comp_update x i) (hconv i x)
    (NNReal.coe_pos.2 (hν i)), isMinOn_univ_iff, Function.update_eq_self]

namespace BestResponsePlay

variable [Fintype ι] {ν : ι → ℝ≥0} {ℓ : ι → ι → ℝ≥0}

section Continuous

variable {s : ContinuousSystem (Π i, E i) Unit Y}

/-- Under (G1) with `νᵢ > 0` and (G2), player `i`'s best response depends on the others' actions
with the gains `ℓᵢⱼ / νᵢ`. -/
private lemma norm_bestResponse_sub_update_le (hJ : ∀ i, Differentiable ℝ (J i))
    (hconv : ∀ i x, StrongConvexOn univ (ν i : ℝ) fun z => J i (Function.update x i z))
    (hν : ∀ i, 0 < ν i)
    (hℓ : ∀ i j, j ≠ i → ∀ x,
      LipschitzWith (ℓ i j) fun w => pseudogradient J (Function.update x j w) i)
    (i : ι) (x y : Π j, E j) :
    ‖bestResponse J x i - bestResponse J (Function.update y i (x i)) i‖ ≤
      ∑ j ∈ Finset.univ.erase i, (ℓ i j / ν i : ℝ≥0) * ‖x j - y j‖ :=
  norm_sub_update_le_sum_of_lipschitzWith (F := fun x => bestResponse J x i)
    (fun j hj x => lipschitzWith_bestResponse_update (hJ i) (hconv i) (hν i) (hℓ i j hj) hj x) x y

/-- Under (G1) with `νᵢ > 0` and (G2), each best response is Lipschitz: it depends on the others'
actions with the gains `ℓᵢⱼ / νᵢ` and not on the own action. -/
@[blueprint "lem:bestResponsePlay-lipschitzWith-bestResponse"
  (title := "Each best response is Lipschitz")
  (latexEnv := "lemma")
  (statement := /-- Under (G1) and (G2) of
    \cref{ctds:thm:pseudogradient-contraction:contracting}, with $\nu_i > 0$, player $i$'s best
    response (\cref{ctds:eq:best-response}) is Lipschitz on $E_1 \times \dots \times E_N$ with
    the max norm $\max_j \|x_j\|$:
    \[ \|\mathrm{BR}_i(x_{-i}) - \mathrm{BR}_i(y_{-i})\| \le
      \Bigl(\sum_j \frac{\ell_{ij}}{\nu_i}\Bigr) \max_j \|x_j - y_j\|
      \qquad \text{for all } x, y. \] -/)
  (proof := /-- The best response does not depend on the own action
    (\cref{lem:bestResponse-update-self}), so $\mathrm{BR}_i(y_{-i})$ is the best response at
    $(x_i, y_{-i})$.  By \cref{ctds:thm:best-response-contraction:lipschitz} and
    \cref{lem:network-norm-sub-update-le-sum-of-lipschitzWith},
    $\|\mathrm{BR}_i(x_{-i}) - \mathrm{BR}_i(y_{-i})\| \le
    \sum_{j \ne i} (\ell_{ij}/\nu_i) \|x_j - y_j\|$, and each $\|x_j - y_j\|$ is at most the
    max norm of $x - y$. -/)]
theorem lipschitzWith_bestResponse (hJ : ∀ i, Differentiable ℝ (J i))
    (hconv : ∀ i x, StrongConvexOn univ (ν i : ℝ) fun z => J i (Function.update x i z))
    (hν : ∀ i, 0 < ν i)
    (hℓ : ∀ i j, j ≠ i → ∀ x,
      LipschitzWith (ℓ i j) fun w => pseudogradient J (Function.update x j w) i)
    (i : ι) :
    LipschitzWith (∑ j, ℓ i j / ν i) fun x => bestResponse J x i := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, ← bestResponse_update_self J y i (x i), NNReal.coe_sum, Finset.sum_mul]
  calc ‖bestResponse J x i - bestResponse J (Function.update y i (x i)) i‖
      ≤ ∑ j ∈ Finset.univ.erase i, (ℓ i j / ν i : ℝ≥0) * ‖x j - y j‖ :=
        norm_bestResponse_sub_update_le hJ hconv hν hℓ i x y
    _ ≤ ∑ j ∈ Finset.univ.erase i, (ℓ i j / ν i : ℝ≥0) * dist x y := by
        gcongr with j
        rw [← dist_eq_norm]
        exact dist_le_pi_dist x y j
    _ ≤ ∑ j, (ℓ i j / ν i : ℝ≥0) * dist x y :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => by
          positivity

/-- **Contraction of best-response play**: under (G1) with `νᵢ > 0` and (G2), for every rate `c`
below `-α(Γ_BR)`, with `Γ_BR = gainMatrix 1 (ℓ / ν)` the best-response gain matrix, some
diagonally weighted ℓ₂ composite norm gives `osL ≤ -c` for best-response play.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.33. -/
@[blueprint "ctds:thm:best-response-contraction:contracting"
  (title := "Contraction of best-response play")
  (statement := /-- Under (G1) and (G2) of
    \cref{ctds:thm:pseudogradient-contraction:contracting}, with $\nu_i > 0$, let
    $\Gamma_{\mathrm{BR}}$ be the \emph{best-response gain matrix}, the gain matrix
    (\cref{ctds:eq:gain-matrix}) with $(\Gamma_{\mathrm{BR}})_{ii} = -1$ and
    $(\Gamma_{\mathrm{BR}})_{ij} = \ell_{ij} / \nu_i$ for $j \ne i$.  Then, for every
    $c < -\alpha(\Gamma_{\mathrm{BR}})$, there are weights $\eta \in \mathbb{R}^N_{>0}$ such
    that, in the weighted $\ell_2$ composite norm
    $\|x\|_\eta = \bigl(\sum_i \eta_i \|x_i\|^2\bigr)^{1/2}$, best-response play
    (\cref{ctds:eq:best-response}) satisfies $\operatorname{osL}_\eta \le -c$
    (\cref{def:vectorNorm-oneSidedLipschitz}).  In particular, if $\Gamma_{\mathrm{BR}}$ is
    Hurwitz, then for every rate $c \in (0, |\alpha(\Gamma_{\mathrm{BR}})|)$ best-response play
    is strongly infinitesimally contracting with rate $c$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.33. -/)
  (proof := /-- The $i$-th component of the field is
    $\mathsf{F}_i(x) = \mathrm{BR}_i(x_{-i}) - x_i$.  Its node map
    $x_i \mapsto \mathrm{BR}_i(x_{-i}) - x_i$ is a constant minus the identity, so
    $\operatorname{osL} \le -1$: contractivity at each node with $c_i = 1$.  By
    \cref{ctds:thm:best-response-contraction:lipschitz}, $\mathrm{BR}_i$ is
    $(\ell_{ij}/\nu_i)$-Lipschitz in each $x_j$, $j \ne i$; in particular each component is
    continuous, and \cref{lem:network-norm-sub-update-le-sum-of-lipschitzWith} gives
    Lipschitz interconnections with gains $\ell_{ij}/\nu_i$.  The gain matrix of the network is
    $\Gamma_{\mathrm{BR}}$, and the Network Contraction Theorem
    (\cref{ctds:thm:contractivity-interconnected}) with
    $\varepsilon = -\alpha(\Gamma_{\mathrm{BR}}) - c > 0$ gives the weights. -/)]
theorem contraction
    (hF : ∀ t x, s.F t x () = bestResponse J x - x)
    (hJ : ∀ i, Differentiable ℝ (J i))
    (hconv : ∀ i x, StrongConvexOn univ (ν i : ℝ) fun z => J i (Function.update x i z))
    (hν : ∀ i, 0 < ν i)
    (hℓ : ∀ i j, j ≠ i → ∀ x,
      LipschitzWith (ℓ i j) fun w => pseudogradient J (Function.update x j w) i)
    {c : ℝ}
    (hc : c < -(gainMatrix (fun _ => 1) fun i j => ℓ i j / ν i).spectralAbscissa) :
    ∃ (η : ι → ℝ) (hη : (diagonal η).PosDef), ∀ t,
      (VectorNorm.composite (fun i => VectorNorm.induced (LinearEquiv.refl ℝ (E i)))
          (VectorNorm.isMonotone_weightedEuclidean_diagonal hη)).oneSidedLipschitz univ
          (s.vectorField (fun _ => ()) t) ≤ ((-c : ℝ) : EReal) := by
  -- the Network Contraction Theorem with `Fᵢ(x) = BRᵢ(x₋ᵢ) - xᵢ`, `cᵢ = 1`,
  -- gains `ℓᵢⱼ / νᵢ` and `ε = -α(Γ_BR) - c`
  obtain ⟨η, hη, h⟩ := network_contraction (F := fun i _ x => bestResponse J x i - x i)
    (fun t x => by rw [hF]; rfl)
    (fun i _ => (lipschitzWith_bestResponse hJ hconv hν hℓ i).continuous.sub
      (continuous_apply i))
    (c := fun _ => 1)
    -- contractivity at each node: `z ↦ BRᵢ(x₋ᵢ) - z` is a constant minus the identity
    (fun i _ x => by
      simp only [bestResponse_update_self, Function.update_self]
      refine (oneSidedLipschitz_le_iff_inner _).2 fun a _ b _ => ?_
      rw [sub_sub_sub_cancel_left, show b - a = -(a - b) from (neg_sub a b).symm,
        inner_neg_left, real_inner_self_eq_norm_sq]
      linarith)
    -- Lipschitz interconnections: the own blocks cancel, and `BRᵢ` has the gains `ℓᵢⱼ / νᵢ`
    (fun i _ x y => by
      rw [Function.update_self, sub_sub_sub_cancel_right]
      exact norm_bestResponse_sub_update_le hJ hconv hν hℓ i x y)
    (ε := -(gainMatrix (fun _ => 1) fun i j => ℓ i j / ν i).spectralAbscissa - c) (by linarith)
  exact ⟨η, hη, fun t => (h t).trans_eq (by congr 1; ring)⟩

/-- **Best-response play contracts under a Hurwitz gain matrix**: under (G1) with `νᵢ > 0` and
(G2), if `Γ_BR = gainMatrix 1 (ℓ / ν)` is Hurwitz, best-response play is strongly infinitesimally
contracting with some rate `c > 0` in some diagonally weighted ℓ₂ composite norm. -/
@[blueprint "lem:bestResponsePlay-exists-pos-contraction-of-isHurwitz"
  (title := "Best-response play contracts under a Hurwitz gain matrix")
  (latexEnv := "lemma")
  (statement := /-- Under (G1) and (G2) of
    \cref{ctds:thm:pseudogradient-contraction:contracting}, with $\nu_i > 0$, if the
    best-response gain matrix $\Gamma_{\mathrm{BR}}$ is Hurwitz (\cref{def:stability-isHurwitz}),
    there are a rate $c > 0$ and weights $\eta \in \mathbb{R}^N_{>0}$ such that, in the weighted
    $\ell_2$ composite norm $\|x\|_\eta = \bigl(\sum_i \eta_i \|x_i\|^2\bigr)^{1/2}$,
    best-response play (\cref{ctds:eq:best-response}) satisfies
    $\operatorname{osL}_\eta \le -c$ (\cref{def:vectorNorm-oneSidedLipschitz}). -/)
  (proof := /-- With no players the state space is a point, where every one-sided Lipschitz
    bound holds (\cref{lem:vectorNorm-oneSidedLipschitz-le-of-subsingleton}).  Otherwise
    Hurwitz means $\alpha(\Gamma_{\mathrm{BR}}) < 0$ (\cref{ctds:sec:spectral:isHurwitz-iff});
    take $c = -\alpha(\Gamma_{\mathrm{BR}})/2$ in
    \cref{ctds:thm:best-response-contraction:contracting}. -/)]
theorem exists_pos_contraction_of_isHurwitz
    (hF : ∀ t x, s.F t x () = bestResponse J x - x)
    (hJ : ∀ i, Differentiable ℝ (J i))
    (hconv : ∀ i x, StrongConvexOn univ (ν i : ℝ) fun z => J i (Function.update x i z))
    (hν : ∀ i, 0 < ν i)
    (hℓ : ∀ i j, j ≠ i → ∀ x,
      LipschitzWith (ℓ i j) fun w => pseudogradient J (Function.update x j w) i)
    (hH : IsHurwitz (gainMatrix (fun _ => 1) fun i j => ℓ i j / ν i)) :
    ∃ c > 0, ∃ (η : ι → ℝ) (hη : (diagonal η).PosDef), ∀ t,
      (VectorNorm.composite (fun i => VectorNorm.induced (LinearEquiv.refl ℝ (E i)))
          (VectorNorm.isMonotone_weightedEuclidean_diagonal hη)).oneSidedLipschitz univ
          (s.vectorField (fun _ => ()) t) ≤ ((-c : ℝ) : EReal) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- no players: the state space is a point, where every one-sided Lipschitz bound holds
    exact ⟨1, one_pos, fun _ => 1, posDef_diagonal_iff.2 fun _ => one_pos,
      fun _ => VectorNorm.oneSidedLipschitz_le_of_subsingleton _⟩
  -- Hurwitz: `α(Γ_BR) < 0`; take `c = -α(Γ_BR) / 2`
  have hα := (isHurwitz_iff_spectralAbscissa_neg _).1 hH
  obtain ⟨η, hη, h⟩ := contraction hF hJ hconv hν hℓ
    (c := -(gainMatrix (fun _ => 1) fun i j => ℓ i j / ν i).spectralAbscissa / 2) (by linarith)
  exact ⟨_, by linarith, η, hη, h⟩

/-- **Unique Nash equilibrium under a Hurwitz best-response gain matrix**: under (G1) with
`νᵢ > 0` and (G2), if `Γ_BR = gainMatrix 1 (ℓ / ν)` is Hurwitz, the game has exactly one Nash
equilibrium.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.33. -/
@[blueprint "ctds:thm:best-response-contraction:unique"
  (title := "Unique Nash equilibrium under a Hurwitz best-response gain matrix")
  (statement := /-- Under (G1) and (G2) of
    \cref{ctds:thm:pseudogradient-contraction:contracting}, with $\nu_i > 0$, if the
    best-response gain matrix $\Gamma_{\mathrm{BR}}$ is Hurwitz (\cref{def:stability-isHurwitz}),
    the game has a unique Nash equilibrium (\cref{ctds:eq:Nash-equilibrium}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.33. -/)
  (proof := /-- By \cref{lem:bestResponsePlay-exists-pos-contraction-of-isHurwitz}, the field
    $x \mapsto \mathrm{BR}(x) - x$, continuous by
    \cref{lem:bestResponsePlay-lipschitzWith-bestResponse}, has $\operatorname{osL} \le -c$ in a
    composite norm for some $c > 0$, so it has exactly one zero
    (\cref{ctds:thm:main-contractivity-result:ii:equilibrium:whole-space:vectorNorm}).  Its zeros
    are the fixed points of $\mathrm{BR}$, which are the Nash equilibria
    (\cref{ctds:eq:discrete-best-response:nash}). -/)]
theorem existsUnique_isNashEquilibrium
    (hJ : ∀ i, Differentiable ℝ (J i))
    (hconv : ∀ i x, StrongConvexOn univ (ν i : ℝ) fun z => J i (Function.update x i z))
    (hν : ∀ i, 0 < ν i)
    (hℓ : ∀ i j, j ≠ i → ∀ x,
      LipschitzWith (ℓ i j) fun w => pseudogradient J (Function.update x j w) i)
    (hH : IsHurwitz (gainMatrix (fun _ => 1) fun i j => ℓ i j / ν i)) :
    ∃! xstar, IsNashEquilibrium J xstar := by
  -- the zeros of `BR(x) - x` are the fixed points of `BR`, which are the Nash equilibria
  have hnash (x : Π j, E j) : bestResponse J x - x = 0 ↔ IsNashEquilibrium J x := by
    rw [sub_eq_zero, bestResponse_eq_self_iff_isNashEquilibrium hJ hconv hν]
  -- best-response play contracts with some rate `c > 0` in a composite norm
  let s : ContinuousSystem (Π i, E i) Unit Unit :=
    ⟨fun _ x _ => bestResponse J x - x, fun _ _ _ => ()⟩
  obtain ⟨c, hc, η, hη, h⟩ :=
    exists_pos_contraction_of_isHurwitz (s := s) (fun _ _ => rfl) hJ hconv hν hℓ hH
  -- so the continuous field `BR(x) - x` has exactly one zero
  obtain ⟨xstar, hxstar, huniq⟩ := existsUnique_eq_zero_of_vectorNorm_oneSidedLipschitz_le
    (F := fun x => bestResponse J x - x)
    ((continuous_pi fun i => (lipschitzWith_bestResponse hJ hconv hν hℓ i).continuous).sub
      continuous_id)
    (h 0) hc
  exact ⟨xstar, (hnash xstar).1 hxstar, fun y hy => huniq y ((hnash y).2 hy)⟩

/-- **Best-response play converges exponentially to the Nash equilibrium**: under (G1) with
`νᵢ > 0` and (G2), every Nash equilibrium is globally exponentially stable for best-response play
with every rate `c < -α(Γ_BR)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.33. -/
@[blueprint "ctds:thm:best-response-contraction:ges"
  (title := "Best-response play converges exponentially to the Nash equilibrium")
  (statement := /-- Under (G1) and (G2) of
    \cref{ctds:thm:pseudogradient-contraction:contracting}, with $\nu_i > 0$, let $x^\star$ be a
    Nash equilibrium (\cref{ctds:eq:Nash-equilibrium}) and
    $c < -\alpha(\Gamma_{\mathrm{BR}})$.  Then $x^\star$ is globally exponentially stable with
    rate $c$ (\cref{def:continuousSystem-globallyExponentiallyStableWithRate}) for best-response
    play (\cref{ctds:eq:best-response}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.33. -/)
  (proof := /-- $x^\star$ is a fixed point of $\mathrm{BR}$
    (\cref{ctds:eq:discrete-best-response:nash}), an equilibrium of best-response play.  By
    \cref{ctds:thm:best-response-contraction:contracting} the field has
    $\operatorname{osL} \le -c$ in a composite norm, and
    \cref{ctds:thm:main-contractivity-result:ii:vectorNorm} gives global exponential stability
    with rate $c$. -/)]
theorem globallyExponentiallyStableWithRate {xstar : Π j, E j}
    (hF : ∀ t x, s.F t x () = bestResponse J x - x)
    (hJ : ∀ i, Differentiable ℝ (J i))
    (hconv : ∀ i x, StrongConvexOn univ (ν i : ℝ) fun z => J i (Function.update x i z))
    (hν : ∀ i, 0 < ν i)
    (hℓ : ∀ i j, j ≠ i → ∀ x,
      LipschitzWith (ℓ i j) fun w => pseudogradient J (Function.update x j w) i)
    {c : ℝ}
    (hc : c < -(gainMatrix (fun _ => 1) fun i j => ℓ i j / ν i).spectralAbscissa)
    (hxstar : IsNashEquilibrium J xstar) :
    s.GloballyExponentiallyStableWithRate xstar c := by
  -- `x⋆` is a fixed point of the best response, an equilibrium of best-response play
  have hfix := (bestResponse_eq_self_iff_isNashEquilibrium hJ hconv hν).2 hxstar
  -- the field is `BR(x) - x` at every time, with `osL ≤ -c` in a composite norm
  obtain ⟨η, hη, h⟩ := contraction hF hJ hconv hν hℓ hc
  have h0 := h 0
  rw [ContinuousSystem.vectorField_eq_of_timeInvariant hF] at h0
  exact ContinuousSystem.globallyExponentiallyStableWithRateOn_of_vectorNorm_oneSidedLipschitz_le
    hF h0 (fun _ _ _ _ _ _ _ => mem_univ _) (mem_univ xstar) (by rw [hfix, sub_self])

end Continuous

section Discrete

variable {s : DiscreteSystem (Π i, E i) Unit Y}

/-- **Contraction of discrete-time best-response play**: under (G1) with `νᵢ > 0` and (G2), for
every factor `q` above `ρ(Γ_BR,d)`, with `Γ_BR,d = discreteGainMatrix 0 (ℓ / ν)`, some composite
norm makes the best response `q`-Lipschitz.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.34. -/
@[blueprint "ctds:thm:discrete-best-response:contraction"
  (title := "Contraction of discrete-time best-response play")
  (statement := /-- Under (G1) and (G2) of
    \cref{ctds:thm:pseudogradient-contraction:contracting}, with $\nu_i > 0$, let
    $\Gamma_{\mathrm{BR,d}}$ be the nonnegative matrix with $(\Gamma_{\mathrm{BR,d}})_{ii} = 0$
    and $(\Gamma_{\mathrm{BR,d}})_{ij} = \ell_{ij}/\nu_i$ for $j \ne i$
    (\cref{ctds:eq:interconnected-dt:gain-matrix}).  Then, for every
    $q > \rho(\Gamma_{\mathrm{BR,d}})$, there is a composite norm $\|\cdot\|_{\mathrm{agg}}$,
    depending on $q$, in which the best response (\cref{ctds:eq:best-response}) satisfies
    \[ \|\mathrm{BR}(x) - \mathrm{BR}(y)\|_{\mathrm{agg}} \le q \|x - y\|_{\mathrm{agg}}
      \qquad \text{for all } x, y. \]
    In particular, if $\Gamma_{\mathrm{BR,d}}$ is Schur, then for every factor
    $q \in (\rho(\Gamma_{\mathrm{BR,d}}), 1)$ the best response is a contraction with factor $q$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.34. -/)
  (proof := /-- The $i$-th component $\mathrm{BR}_i(x_{-i})$ of the map does not depend on
    $x_i$, so it is $0$-Lipschitz in the own block: contractivity at each node with
    $\gamma_i = 0$.  By \cref{ctds:thm:best-response-contraction:lipschitz} and
    \cref{lem:network-norm-sub-update-le-sum-of-lipschitzWith}, the interconnections are
    Lipschitz with gains $\ell_{ij}/\nu_i$.  The discrete-time gain matrix of the network is
    $\Gamma_{\mathrm{BR,d}}$, and the discrete-time Network Contraction Theorem
    (\cref{ctds:thm:contractivity-interconnected-dt}) gives the norm. -/)]
theorem discrete_contraction
    (hF : ∀ k x, s.F k x () = bestResponse J x)
    (hJ : ∀ i, Differentiable ℝ (J i))
    (hconv : ∀ i x, StrongConvexOn univ (ν i : ℝ) fun z => J i (Function.update x i z))
    (hν : ∀ i, 0 < ν i)
    (hℓ : ∀ i j, j ≠ i → ∀ x,
      LipschitzWith (ℓ i j) fun w => pseudogradient J (Function.update x j w) i)
    {q : ℝ}
    (hq : (discreteGainMatrix 0 fun i j => ℓ i j / ν i).realSpectralRadius < q) :
    ∃ (Nagg : VectorNorm ℝ (ι → ℝ)) (hagg : Nagg.IsMonotone), ∀ k x y,
      VectorNorm.composite (fun i => VectorNorm.induced (LinearEquiv.refl ℝ (E i))) hagg
          (s.F k x () - s.F k y ()) ≤
        q * VectorNorm.composite (fun i => VectorNorm.induced (LinearEquiv.refl ℝ (E i))) hagg
          (x - y) := by
  -- the discrete-time Network Contraction Theorem with `Fᵢ(x) = BRᵢ(x₋ᵢ)`, `γᵢ = 0` and gains
  -- `ℓᵢⱼ / νᵢ`
  exact discrete_network_contraction (F := fun i _ x => bestResponse J x i) (fun k x => hF k x)
    (γ := 0)
    -- `BRᵢ` does not depend on the own block: `0`-Lipschitz there
    (fun i _ x => by
      simp only [bestResponse_update_self]
      exact LipschitzWith.const _)
    (fun i _ x y => norm_bestResponse_sub_update_le hJ hconv hν hℓ i x y) hq

/-- **Unique Nash equilibrium under a Schur discrete best-response gain matrix**: under (G1)
with `νᵢ > 0` and (G2), if `Γ_BR,d = discreteGainMatrix 0 (ℓ / ν)` is Schur, the game has
exactly one Nash equilibrium.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.34. -/
@[blueprint "ctds:thm:discrete-best-response:unique"
  (title := "Unique Nash equilibrium under a Schur discrete best-response gain matrix")
  (statement := /-- Under (G1) and (G2) of
    \cref{ctds:thm:pseudogradient-contraction:contracting}, with $\nu_i > 0$, if
    $\Gamma_{\mathrm{BR,d}}$ is Schur (\cref{def:stability-isSchur}), the game has a unique Nash
    equilibrium (\cref{ctds:eq:Nash-equilibrium}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.34. -/)
  (proof := /-- Schur means $\rho(\Gamma_{\mathrm{BR,d}}) < 1$
    (\cref{ctds:sec:spectral:isSchur-iff}); take $q$ strictly between.  By
    \cref{ctds:thm:discrete-best-response:contraction}, $\mathrm{BR}$ is a contraction with
    factor $q$ in a composite norm, which is equivalent to the norm of the complete space
    $E_1 \times \dots \times E_N$.  By the Banach fixed-point theorem it has exactly one fixed
    point, and the fixed points are the Nash equilibria
    (\cref{ctds:eq:discrete-best-response:nash}). -/)]
theorem existsUnique_isNashEquilibrium_of_isSchur
    (hJ : ∀ i, Differentiable ℝ (J i))
    (hconv : ∀ i x, StrongConvexOn univ (ν i : ℝ) fun z => J i (Function.update x i z))
    (hν : ∀ i, 0 < ν i)
    (hℓ : ∀ i j, j ≠ i → ∀ x,
      LipschitzWith (ℓ i j) fun w => pseudogradient J (Function.update x j w) i)
    (hS : IsSchur (discreteGainMatrix 0 fun i j => ℓ i j / ν i)) :
    ∃! xstar, IsNashEquilibrium J xstar := by
  have hnash (x : Π j, E j) : bestResponse J x = x ↔ IsNashEquilibrium J x :=
    bestResponse_eq_self_iff_isNashEquilibrium hJ hconv hν
  -- Schur: `ρ(Γ_BR,d) < 1`; take `q` strictly between
  obtain ⟨q, hρq, hq1⟩ := exists_between ((isSchur_iff_realSpectralRadius_lt_one _).1 hS)
  have hq0 : 0 ≤ q := (realSpectralRadius_nonneg _).trans hρq.le
  let s : DiscreteSystem (Π i, E i) Unit Unit := ⟨fun _ x _ => bestResponse J x, fun _ _ _ => ()⟩
  obtain ⟨Nagg, hagg, hN⟩ := discrete_contraction (s := s) (fun _ _ => rfl) hJ hconv hν hℓ hρq
  -- `BR` read on the complete space carrying the composite norm is a contraction
  set N := VectorNorm.composite (fun i => VectorNorm.induced (LinearEquiv.refl ℝ (E i))) hagg
  let T : WithVectorNorm N → WithVectorNorm N := fun z => WithVectorNorm.of N (bestResponse J z.vec)
  have hT : ContractingWith q.toNNReal T := by
    refine ⟨Real.toNNReal_lt_one.2 hq1, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hq0]
    exact hN 0 a.vec b.vec
  have : CompleteSpace (WithVectorNorm N) := FiniteDimensional.completeSpace ℝ _
  -- by the Banach fixed-point theorem, `BR` has exactly one fixed point
  refine ⟨(ContractingWith.fixedPoint T hT).vec,
    (hnash _).1 (congrArg WithVectorNorm.vec hT.fixedPoint_isFixedPt), fun y hy => ?_⟩
  exact congrArg WithVectorNorm.vec (hT.fixedPoint_unique (x := WithVectorNorm.of N y)
    (congrArg (WithVectorNorm.of N) ((hnash y).2 hy)))

/-- **Discrete-time best-response play converges geometrically to the Nash equilibrium**: under
(G1) with `νᵢ > 0` and (G2), every Nash equilibrium is globally exponentially stable for
`x⁺ = bestResponse J x` with every factor `q > ρ(Γ_BR,d)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.34. -/
@[blueprint "ctds:thm:discrete-best-response:convergence"
  (title := "Discrete-time best-response play converges geometrically")
  (statement := /-- Under (G1) and (G2) of
    \cref{ctds:thm:pseudogradient-contraction:contracting}, with $\nu_i > 0$, let $x^\star$ be a
    Nash equilibrium (\cref{ctds:eq:Nash-equilibrium}) and $q > \rho(\Gamma_{\mathrm{BR,d}})$.
    Then $x^\star$ is globally exponentially stable with factor $q$
    (\cref{def:discreteSystem-globallyExponentiallyStableWithFactor}) for discrete-time
    best-response play $x^+ = \mathrm{BR}(x)$ (\cref{ctds:eq:best-response}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.34. -/)
  (proof := /-- $x^\star$ is a fixed point of $\mathrm{BR}$
    (\cref{ctds:eq:discrete-best-response:nash}).  By
    \cref{ctds:thm:discrete-best-response:contraction}, along every trajectory
    $\|x(k+1) - x^\star\|_{\mathrm{agg}} =
    \|\mathrm{BR}(x(k)) - \mathrm{BR}(x^\star)\|_{\mathrm{agg}} \le
    q \|x(k) - x^\star\|_{\mathrm{agg}}$, so
    $\|x(k) - x^\star\|_{\mathrm{agg}} \le q^{k - k_0} \|x(k_0) - x^\star\|_{\mathrm{agg}}$ by
    induction.  The composite norm is equivalent to the norm of the state space, which gives the
    constant. -/)]
theorem globallyExponentiallyStableWithFactor {xstar : Π j, E j}
    (hF : ∀ k x, s.F k x () = bestResponse J x)
    (hJ : ∀ i, Differentiable ℝ (J i))
    (hconv : ∀ i x, StrongConvexOn univ (ν i : ℝ) fun z => J i (Function.update x i z))
    (hν : ∀ i, 0 < ν i)
    (hℓ : ∀ i j, j ≠ i → ∀ x,
      LipschitzWith (ℓ i j) fun w => pseudogradient J (Function.update x j w) i)
    {q : ℝ}
    (hq : (discreteGainMatrix 0 fun i j => ℓ i j / ν i).realSpectralRadius < q)
    (hxstar : IsNashEquilibrium J xstar) :
    s.GloballyExponentiallyStableWithFactor xstar q := by
  -- `x⋆` is a fixed point of `BR`
  have hfix := (bestResponse_eq_self_iff_isNashEquilibrium hJ hconv hν).2 hxstar
  have hq0 : 0 ≤ q := (realSpectralRadius_nonneg _).trans hq.le
  obtain ⟨Nagg, hagg, hN⟩ := discrete_contraction hF hJ hconv hν hℓ hq
  set N := VectorNorm.composite (fun i => VectorNorm.induced (LinearEquiv.refl ℝ (E i))) hagg
  -- `N` and the norm are equivalent: `‖z‖ ≤ a N(z)` and `N(z) ≤ b ‖z‖`
  set e := WithVectorNorm.continuousLinearEquiv N
  set a := ‖(e.symm : WithVectorNorm N →L[ℝ] Π i, E i)‖
  set b := ‖(e : (Π i, E i) →L[ℝ] WithVectorNorm N)‖
  refine ⟨max (a * b) 1, lt_max_of_lt_right one_pos, fun k₀ x hx _ k hk => ?_⟩
  -- along the trajectory, `N(x(k) - x⋆) ≤ q^{k - k₀} N(x(k₀) - x⋆)`
  have hgeom : N (x k - xstar) ≤ q ^ (k - k₀) * N (x k₀ - xstar) := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hstep : x (k + 1) - xstar = s.F k (x k) () - s.F k xstar () := by
        rw [hx k hk, hF k xstar, hfix]
        rfl
      calc N (x (k + 1) - xstar)
          ≤ q * N (x k - xstar) := by
            rw [hstep]
            exact hN k _ _
        _ ≤ q * (q ^ (k - k₀) * N (x k₀ - xstar)) := mul_le_mul_of_nonneg_left ih hq0
        _ = q ^ (k + 1 - k₀) * N (x k₀ - xstar) := by
            rw [Nat.sub_add_comm hk, pow_succ]
            ring
  calc ‖x k - xstar‖
      ≤ a * N (x k - xstar) := N.norm_le_mul _
    _ ≤ a * (q ^ (k - k₀) * (b * ‖x k₀ - xstar‖)) := by
        gcongr
        exact hgeom.trans (mul_le_mul_of_nonneg_left (N.le_mul_norm _) (pow_nonneg hq0 _))
    _ = a * b * ‖x k₀ - xstar‖ * q ^ (k - k₀) := by ring
    _ ≤ max (a * b) 1 * ‖x k₀ - xstar‖ * q ^ (k - k₀) := by
        gcongr
        exact le_max_left _ _

end Discrete

end BestResponsePlay

/-! ## Equivalent contraction conditions -/

/-- **The pseudogradient and best-response conditions coincide**: for rates `νᵢ > 0`,
`gainMatrix ν ℓ` is Hurwitz if and only if `gainMatrix 1 (ℓ / ν)` is.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.35. -/
@[blueprint "ctds:thm:Nash-equivalence:i-iff-ii"
  (title := "The pseudogradient and best-response conditions coincide")
  (statement := /-- Let $\nu_i > 0$ and $\ell_{ij} \ge 0$.  The pseudogradient gain matrix
    $\Gamma_{\mathrm{PG}}$, with $(\Gamma_{\mathrm{PG}})_{ii} = -\nu_i$ and
    $(\Gamma_{\mathrm{PG}})_{ij} = \ell_{ij}$, is Hurwitz (\cref{def:stability-isHurwitz}) if and
    only if the best-response gain matrix $\Gamma_{\mathrm{BR}}$, with
    $(\Gamma_{\mathrm{BR}})_{ii} = -1$ and $(\Gamma_{\mathrm{BR}})_{ij} = \ell_{ij}/\nu_i$, is
    Hurwitz (\cref{ctds:eq:gain-matrix}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.35. -/)
  (proof := /-- Both matrices are Metzler (\cref{ctds:eq:gain-matrix:metzler}), and
    $\Gamma_{\mathrm{PG}} = \operatorname{diag}(\nu_1, \dots, \nu_N) \, \Gamma_{\mathrm{BR}}$,
    $\Gamma_{\mathrm{BR}} = \operatorname{diag}(\nu_1^{-1}, \dots, \nu_N^{-1}) \,
    \Gamma_{\mathrm{PG}}$, with positive diagonal factors.  Left scaling by a positive diagonal
    matrix preserves Hurwitz Metzler matrices (\cref{ctds:thm:Metzler-Schur:scaling:left}), which
    gives both directions. -/)]
theorem Network.isHurwitz_gainMatrix_iff_isHurwitz_gainMatrix_div [Fintype ι] {ν : ι → ℝ≥0}
    (hν : ∀ i, 0 < ν i)
    (ℓ : ι → ι → ℝ≥0) :
    IsHurwitz (gainMatrix (fun i => (ν i : ℝ)) ℓ) ↔
      IsHurwitz (gainMatrix (fun _ => 1) fun i j => ℓ i j / ν i) := by
  have hν' (i : ι) : (0 : ℝ) < ν i := hν i
  -- `Γ_PG = diag(ν) Γ_BR` and `Γ_BR = diag(ν)⁻¹ Γ_PG`
  have hPG : gainMatrix (fun i => (ν i : ℝ)) ℓ =
      diagonal (fun i => (ν i : ℝ)) * gainMatrix (fun _ => 1) fun i j => ℓ i j / ν i := by
    ext i j
    simp only [diagonal_mul, gainMatrix, of_apply, NNReal.coe_div]
    split_ifs <;> field_simp [(hν' i).ne']
  have hBR : gainMatrix (fun _ => 1) (fun i j => ℓ i j / ν i) =
      diagonal (fun i => (ν i : ℝ)⁻¹) * gainMatrix (fun i => (ν i : ℝ)) ℓ := by
    ext i j
    simp only [diagonal_mul, gainMatrix, of_apply, NNReal.coe_div]
    split_ifs <;> field_simp [(hν' i).ne']
  -- left scaling by a positive diagonal matrix preserves Hurwitz Metzler matrices
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [hBR]
    exact (isMetzler_gainMatrix _ _).isHurwitz_diagonal_mul h fun i => inv_pos.2 (hν' i)
  · rw [hPG]
    exact (isMetzler_gainMatrix _ _).isHurwitz_diagonal_mul h hν'

/-- **The best-response and discrete best-response conditions coincide**: `gainMatrix 1 ℓ` is
Hurwitz if and only if `discreteGainMatrix 0 ℓ = gainMatrix 1 ℓ + I` is Schur.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.35. -/
@[blueprint "ctds:thm:Nash-equivalence:ii-iff-iii"
  (title := "The best-response and discrete best-response conditions coincide")
  (statement := /-- Let $\ell_{ij} \ge 0$, let $\Gamma$ be the gain matrix with
    $\Gamma_{ii} = -1$ and $\Gamma_{ij} = \ell_{ij}$ (\cref{ctds:eq:gain-matrix}), and let
    $\Gamma_{\mathrm{d}} = \Gamma + I$ be the nonnegative matrix with zero diagonal and
    off-diagonal entries $\ell_{ij}$ (\cref{ctds:eq:interconnected-dt:gain-matrix}).  Then
    $\Gamma$ is Hurwitz (\cref{def:stability-isHurwitz}) if and only if $\Gamma_{\mathrm{d}}$ is
    Schur (\cref{def:stability-isSchur}).  With $\ell_{ij}/\nu_i$ in place of $\ell_{ij}$:
    $\Gamma_{\mathrm{BR}}$ is Hurwitz if and only if $\Gamma_{\mathrm{BR,d}}$ is Schur.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.35. -/)
  (proof := /-- $\Gamma = -I + \Gamma_{\mathrm{d}}$ with $\Gamma_{\mathrm{d}} \ge 0$.  By the
    Metzler--Schur theorem with $D = I$ (\cref{ctds:thm:Metzler-Schur:ii}), $\Gamma$ is Hurwitz
    if and only if $I^{-1} \Gamma_{\mathrm{d}} = \Gamma_{\mathrm{d}}$ is Schur. -/)]
theorem Network.isHurwitz_gainMatrix_one_iff_isSchur_discreteGainMatrix_zero [Fintype ι]
    (ℓ : ι → ι → ℝ≥0) :
    IsHurwitz (gainMatrix (fun _ => 1) ℓ) ↔ IsSchur (discreteGainMatrix 0 ℓ) := by
  -- `Γ = -I + Γ_d`, and the Metzler–Schur theorem with `D = I`
  have h : gainMatrix (fun _ => 1) ℓ = -diagonal (fun _ => (1 : ℝ)) + discreteGainMatrix 0 ℓ := by
    ext i j
    by_cases hij : i = j <;> simp [gainMatrix, discreteGainMatrix, hij]
  rw [h, isHurwitz_neg_diagonal_add_iff_isSchur_diagonal_inv_mul (fun _ => one_pos)
    (isNonnegative_discreteGainMatrix 0 ℓ),
    show (fun _ : ι => (1 : ℝ))⁻¹ = fun _ => 1 from inv_one, diagonal_one, one_mul]

/-! ## Aggregative games -/

namespace AggregativeGame

variable [Fintype ι] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
  {J : ι → (ι → V) → ℝ} {G : ι → V → V → V} {νbar : ι → ℝ} {ℓ : ι → ℝ≥0}

omit [FiniteDimensional ℝ V] in
/-- Changing one action from `w'` to `w` moves the aggregate by `(w - w') / N`. -/
private lemma dist_average_update (x : ι → V) (j : ι) (w w' : V) :
    dist ((Fintype.card ι : ℝ)⁻¹ • ∑ k, Function.update x j w k)
        ((Fintype.card ι : ℝ)⁻¹ • ∑ k, Function.update x j w' k) =
      (Fintype.card ι : ℝ)⁻¹ * dist w w' := by
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, Finset.sum_update_of_mem (Finset.mem_univ j),
    Finset.sum_update_of_mem (Finset.mem_univ j), add_sub_add_right_eq_sub, norm_smul, norm_inv,
    Real.norm_natCast]

/-- **Aggregative games: the own-action rates**: if the pseudogradient of an aggregative game is
`Gᵢ(xᵢ, avg x)`, with `u ↦ -Gᵢ(u, s)` having `osL ≤ -ν̄ᵢ` and `Gᵢ(u, ·)` `ℓᵢ`-Lipschitz, then
each own-action cost is `(ν̄ᵢ - ℓᵢ / N)`-strongly convex, uniformly in the others' actions.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.36. -/
@[blueprint "ctds:prop:aggregative:G1"
  (title := "Aggregative games: the own-action rates")
  (latexEnv := "lemma")
  (statement := /-- Consider a game with $N$ players whose actions lie in a common
    finite-dimensional real inner product space $V$, with aggregate
    $\operatorname{avg}(x) = \frac{1}{N} \sum_{j=1}^N x_j$, and differentiable costs
    $\mathcal{J}_i$ whose pseudogradient (\cref{ctds:eq:pseudogradient}) satisfies
    $\nabla_{x_i} \mathcal{J}_i(x) = \mathsf{G}_i(x_i, \operatorname{avg}(x))$ for maps
    $\mathsf{G}_i : V \times V \to V$ such that
    \begin{enumerate}
    \item[(G3)] $\operatorname{osL}\bigl(-\mathsf{G}_i(\cdot, s)\bigr) \le -\bar\nu_i$
      (\cref{def:oneSidedLipschitz}) for every $s$;
    \item[(G4)] $\mathsf{G}_i(u, \cdot)$ is $\ell_i$-Lipschitz for every $u$.
    \end{enumerate}
    Then $x_i \mapsto \mathcal{J}_i(x_i, x_{-i})$ is $(\bar\nu_i - \ell_i/N)$-strongly convex for
    every $x_{-i}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.36. -/)
  (proof := /-- Fix $x_{-i}$, two own actions $x_i, y_i$, and let $x = (x_i, x_{-i})$,
    $y = (y_i, x_{-i})$, so $\operatorname{avg}(x) - \operatorname{avg}(y) = (x_i - y_i)/N$.
    Adding and subtracting $\mathsf{G}_i(y_i, \operatorname{avg}(x))$, (G3) on the first
    difference and (G4) with the Cauchy--Schwarz inequality on the second give
    \[ \langle \mathsf{G}_i(x_i, \operatorname{avg}(x)) - \mathsf{G}_i(y_i, \operatorname{avg}(y)),
      x_i - y_i \rangle \ge \Bigl(\bar\nu_i - \frac{\ell_i}{N}\Bigr) \|x_i - y_i\|^2. \]
    The left side is the inner product of the gradient difference of
    $\mathcal{J}_i(\cdot, x_{-i})$ with $x_i - y_i$, so the first-order characterization of
    strong convexity (\cref{ctds:lemma:convexity+Demidovich:C1-iff-C4}) gives the claim. -/)]
theorem strongConvexOn_update
    (hJ : ∀ i, Differentiable ℝ (J i))
    (hG : ∀ i x, pseudogradient J x i = G i (x i) ((Fintype.card ι : ℝ)⁻¹ • ∑ j, x j))
    (hνbar : ∀ i s, osL (fun u => -G i u s) ≤ ((-νbar i : ℝ) : EReal))
    (hℓ : ∀ i u, LipschitzWith (ℓ i) (G i u))
    (i : ι)
    (x : ι → V) :
    StrongConvexOn univ (νbar i - ℓ i / Fintype.card ι) fun z => J i (Function.update x i z) := by
  rw [strongConvexOn_iff_mul_norm_sub_sq_le_inner_gradient_sub convex_univ
    fun z _ => (hJ i).comp_update x i z]
  intro a _ b _
  -- the own-action gradient at `a` is `Gᵢ(a, avg(a, x₋ᵢ))`
  rw [← pseudogradient_update_self J x i a, ← pseudogradient_update_self J x i b, hG, hG,
    Function.update_self, Function.update_self]
  set sa := (Fintype.card ι : ℝ)⁻¹ • ∑ k, Function.update x i a k
  set sb := (Fintype.card ι : ℝ)⁻¹ • ∑ k, Function.update x i b k
  -- (G3) at the common aggregate `avg(a, x₋ᵢ)`
  have h3 := (oneSidedLipschitz_le_iff_inner _).1 (hνbar i sa) a (mem_univ _) b (mem_univ _)
  -- (G4) with the Cauchy–Schwarz inequality, the aggregates being `‖a - b‖ / N` apart
  have h4 : ⟪G i b sb - G i b sa, a - b⟫ ≤ ℓ i * ((Fintype.card ι : ℝ)⁻¹ * ‖a - b‖) * ‖a - b‖ :=
    calc ⟪G i b sb - G i b sa, a - b⟫
        ≤ ‖G i b sb - G i b sa‖ * ‖a - b‖ := real_inner_le_norm _ _
      _ ≤ ℓ i * ((Fintype.card ι : ℝ)⁻¹ * ‖a - b‖) * ‖a - b‖ := by
        have hs : dist sb sa = (Fintype.card ι : ℝ)⁻¹ * ‖a - b‖ := by
          rw [dist_comm, ← dist_eq_norm]
          exact dist_average_update x i a b
        gcongr
        rw [← dist_eq_norm, ← hs]
        exact (hℓ i b).dist_le_mul _ _
  rw [neg_sub_neg, inner_sub_left] at h3
  rw [inner_sub_left] at h4 ⊢
  rw [div_eq_mul_inv]
  nlinarith [h3, h4]

/-- **Aggregative games: the coupling gains**: under the hypotheses of
`AggregativeGame.strongConvexOn_update`, player `i`'s partial gradient is `ℓᵢ / N`-Lipschitz in
each other action.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.36. -/
@[blueprint "ctds:prop:aggregative:G2"
  (title := "Aggregative games: the coupling gains")
  (latexEnv := "lemma")
  (statement := /-- Under the pseudogradient structure and (G4) of
    \cref{ctds:prop:aggregative:G1}, for each $j \ne i$ the map
    $x_j \mapsto \nabla_{x_i} \mathcal{J}_i(x)$ is $(\ell_i/N)$-Lipschitz, uniformly in the
    remaining actions.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.36. -/)
  (proof := /-- Changing only $x_j$ changes the aggregate by $(x_j - y_j)/N$ and leaves $x_i$
    fixed, so (G4) gives
    $\|\mathsf{G}_i(x_i, \operatorname{avg}(x)) - \mathsf{G}_i(x_i, \operatorname{avg}(y))\| \le
    \ell_i \|x_j - y_j\| / N$. -/)]
theorem lipschitzWith_pseudogradient_update
    (hG : ∀ i x, pseudogradient J x i = G i (x i) ((Fintype.card ι : ℝ)⁻¹ • ∑ j, x j))
    (hℓ : ∀ i u, LipschitzWith (ℓ i) (G i u))
    {i j : ι}
    (hji : j ≠ i)
    (x : ι → V) :
    LipschitzWith (ℓ i / Fintype.card ι) fun w => pseudogradient J (Function.update x j w) i := by
  refine LipschitzWith.of_dist_le_mul fun w w' => ?_
  -- changing `xⱼ` leaves `xᵢ` fixed and moves the aggregate by `(xⱼ - yⱼ) / N`
  rw [hG, hG, Function.update_of_ne hji.symm, Function.update_of_ne hji.symm, NNReal.coe_div,
    NNReal.coe_natCast]
  calc dist (G i (x i) ((Fintype.card ι : ℝ)⁻¹ • ∑ k, Function.update x j w k))
        (G i (x i) ((Fintype.card ι : ℝ)⁻¹ • ∑ k, Function.update x j w' k))
      ≤ ℓ i * ((Fintype.card ι : ℝ)⁻¹ * dist w w') := by
        rw [← dist_average_update x j w w']
        exact (hℓ i (x i)).dist_le_mul _ _
    _ = ℓ i / Fintype.card ι * dist w w' := by ring

/-- **Aggregative games: the gain matrix is Hurwitz**: if `ℓᵢ < ν̄ᵢ` for every `i`, the gain
matrix with rates `ν̄ᵢ - ℓᵢ / N` and gains `ℓᵢ / N` is Hurwitz.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.36. -/
@[blueprint "ctds:prop:aggregative:hurwitz"
  (title := "Aggregative games: the gain matrix is Hurwitz")
  (latexEnv := "lemma")
  (statement := /-- Let $N$ be the number of players, $\bar\nu_i \in \mathbb{R}$ and
    $\ell_i \ge 0$ with $\bar\nu_i > \ell_i$ for every $i$.  The gain matrix
    (\cref{ctds:eq:gain-matrix}) $\Gamma_{\mathrm{Agg}}$ with
    $(\Gamma_{\mathrm{Agg}})_{ii} = -(\bar\nu_i - \ell_i/N)$ and
    $(\Gamma_{\mathrm{Agg}})_{ij} = \ell_i/N$ for $j \ne i$ is Hurwitz
    (\cref{def:stability-isHurwitz}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.36. -/)
  (proof := /-- $\Gamma_{\mathrm{Agg}}$ is Metzler (\cref{ctds:eq:gain-matrix:metzler}), and its
    $i$-th row sum is $-(\bar\nu_i - \ell_i/N) + (N - 1)\ell_i/N = -\bar\nu_i + \ell_i < 0$, that
    is, $\Gamma_{\mathrm{Agg}} \mathbb{1} < 0$ with $\mathbb{1} > 0$.  A Metzler matrix with a
    positive vector mapped to a negative one is Hurwitz
    (\cref{ctds:thm:Hurwitz-Metzler:iv}). -/)]
theorem isHurwitz_gainMatrix
    (hνℓ : ∀ i, ℓ i < νbar i) :
    IsHurwitz (gainMatrix (fun i => νbar i - ℓ i / Fintype.card ι)
      fun i _ => ℓ i / Fintype.card ι) := by
  -- the Metzler gain matrix maps `𝟙 > 0` to a negative vector
  refine (isMetzler_gainMatrix _ _).isHurwitz_iff_exists_pos_mulVec_neg.2
    ⟨1, fun _ => one_pos, fun i => ?_⟩
  have hN : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  -- the `i`-th row sum is `-(ν̄ᵢ - ℓᵢ/N) + (N - 1) ℓᵢ/N = -ν̄ᵢ + ℓᵢ`
  have hoff : ∑ j ∈ Finset.univ.erase i,
      gainMatrix (fun i => νbar i - ℓ i / Fintype.card ι) (fun i _ => ℓ i / Fintype.card ι) i j *
        (1 : ι → ℝ) j = ∑ _j ∈ Finset.univ.erase i, (ℓ i : ℝ) / Fintype.card ι :=
    Finset.sum_congr rfl fun j hj => by
      simp [gainMatrix, (Finset.ne_of_mem_erase hj).symm]
  rw [mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hoff,
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    nsmul_eq_mul, Nat.cast_sub hN]
  have hN' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  simp only [gainMatrix, of_apply, ↓reduceIte, Pi.one_apply, mul_one, Nat.cast_one]
  field_simp
  nlinarith [hνℓ i]

/-- Under (G3), (G4) and `ℓᵢ < ν̄ᵢ`, (G1) holds with the positive rates `νᵢ = ν̄ᵢ - ℓᵢ/N`, and the
pseudogradient gain matrix with these rates and the gains `ℓᵢ/N` is Hurwitz. -/
private lemma exists_strongConvexOn_isHurwitz (hJ : ∀ i, Differentiable ℝ (J i))
    (hG : ∀ i x, pseudogradient J x i = G i (x i) ((Fintype.card ι : ℝ)⁻¹ • ∑ j, x j))
    (hνbar : ∀ i s, osL (fun u => -G i u s) ≤ ((-νbar i : ℝ) : EReal))
    (hℓ : ∀ i u, LipschitzWith (ℓ i) (G i u))
    (hνℓ : ∀ i, ℓ i < νbar i) :
    ∃ ν : ι → ℝ≥0, (∀ i x, StrongConvexOn univ (ν i : ℝ) fun z => J i (Function.update x i z)) ∧
      IsHurwitz (gainMatrix (fun i => (ν i : ℝ)) fun i _ => ℓ i / Fintype.card ι) := by
  -- `ℓᵢ/N ≤ ℓᵢ < ν̄ᵢ`, so `νᵢ = ν̄ᵢ - ℓᵢ/N > 0`
  have hpos (i : ι) : 0 ≤ νbar i - ℓ i / Fintype.card ι := by
    have : (ℓ i : ℝ) / Fintype.card ι ≤ ℓ i :=
      div_le_self (ℓ i).coe_nonneg (by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩)
    linarith [hνℓ i]
  have hν (i : ι) : ((νbar i - ℓ i / Fintype.card ι).toNNReal : ℝ) =
      νbar i - ℓ i / Fintype.card ι := Real.coe_toNNReal _ (hpos i)
  refine ⟨fun i => (νbar i - ℓ i / Fintype.card ι).toNNReal, fun i x => ?_, ?_⟩
  · rw [hν]
    exact strongConvexOn_update hJ hG hνbar hℓ i x
  · simp only [hν]
    exact isHurwitz_gainMatrix hνℓ

/-- **Contraction in aggregative games**: under (G3), (G4) and `ℓᵢ < ν̄ᵢ`, pseudogradient play
is strongly infinitesimally contracting in some diagonally weighted ℓ₂ composite norm.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.36. -/
@[blueprint "ctds:prop:aggregative:contracting"
  (title := "Contraction in aggregative games")
  (statement := /-- Under the hypotheses of \cref{ctds:prop:aggregative:G1}, with continuously
    differentiable costs, if
    $\bar\nu_i > \ell_i$ for every $i$, then there are $c > 0$ and weights
    $\eta \in \mathbb{R}^N_{>0}$ such that, in the weighted $\ell_2$ composite norm
    $\|x\|_\eta = \bigl(\sum_i \eta_i \|x_i\|^2\bigr)^{1/2}$, pseudogradient play
    (\cref{ctds:eq:pseudogradient}) satisfies $\operatorname{osL}_\eta \le -c$
    (\cref{def:vectorNorm-oneSidedLipschitz}): it is strongly infinitesimally contracting.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.36. -/)
  (proof := /-- By \cref{ctds:prop:aggregative:G1} and \cref{ctds:prop:aggregative:G2}, (G1)
    and (G2) of \cref{ctds:thm:pseudogradient-contraction:contracting} hold with
    $\nu_i = \bar\nu_i - \ell_i/N > 0$ and $\ell_{ij} = \ell_i/N$, so the pseudogradient gain
    matrix is $\Gamma_{\mathrm{Agg}}$, which is Hurwitz (\cref{ctds:prop:aggregative:hurwitz}).
    Apply \cref{lem:pseudogradientPlay-exists-pos-contraction-of-isHurwitz}. -/)]
theorem contraction {s : ContinuousSystem (ι → V) Unit Y}
    (hF : ∀ t x, s.F t x () = -pseudogradient J x)
    (hJ : ∀ i, ContDiff ℝ 1 (J i))
    (hG : ∀ i x, pseudogradient J x i = G i (x i) ((Fintype.card ι : ℝ)⁻¹ • ∑ j, x j))
    (hνbar : ∀ i s, osL (fun u => -G i u s) ≤ ((-νbar i : ℝ) : EReal))
    (hℓ : ∀ i u, LipschitzWith (ℓ i) (G i u))
    (hνℓ : ∀ i, ℓ i < νbar i) :
    ∃ c > 0, ∃ (η : ι → ℝ) (hη : (diagonal η).PosDef), ∀ t,
      (VectorNorm.composite (fun _ => VectorNorm.induced (LinearEquiv.refl ℝ V))
          (VectorNorm.isMonotone_weightedEuclidean_diagonal hη)).oneSidedLipschitz univ
          (s.vectorField (fun _ => ()) t) ≤ ((-c : ℝ) : EReal) := by
  -- (G1) and (G2) hold with `νᵢ = ν̄ᵢ - ℓᵢ/N` and `ℓᵢⱼ = ℓᵢ/N`, and `Γ_Agg` is Hurwitz
  obtain ⟨ν, hconv, hH⟩ := exists_strongConvexOn_isHurwitz
    (fun i => (hJ i).differentiable one_ne_zero) hG hνbar hℓ hνℓ
  exact PseudogradientPlay.exists_pos_contraction_of_isHurwitz hF hJ hconv
    (fun i j hji x => lipschitzWith_pseudogradient_update hG hℓ hji x) hH

/-- **Aggregative games have a unique Nash equilibrium**: under (G3), (G4) and `ℓᵢ < ν̄ᵢ`, the
game has exactly one Nash equilibrium.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.36. -/
@[blueprint "ctds:prop:aggregative:unique"
  (title := "Aggregative games have a unique Nash equilibrium")
  (statement := /-- Under the hypotheses of \cref{ctds:prop:aggregative:G1}, with continuously
    differentiable costs, if
    $\bar\nu_i > \ell_i$ for every $i$, the game has a unique Nash equilibrium
    (\cref{ctds:eq:Nash-equilibrium}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.36. -/)
  (proof := /-- As in \cref{ctds:prop:aggregative:contracting}, (G1) and (G2) hold with
    $\nu_i = \bar\nu_i - \ell_i/N$ and $\ell_{ij} = \ell_i/N$, and the pseudogradient gain matrix
    is Hurwitz (\cref{ctds:prop:aggregative:hurwitz}).  Apply
    \cref{ctds:thm:pseudogradient-contraction:unique}. -/)]
theorem existsUnique_isNashEquilibrium
    (hJ : ∀ i, ContDiff ℝ 1 (J i))
    (hG : ∀ i x, pseudogradient J x i = G i (x i) ((Fintype.card ι : ℝ)⁻¹ • ∑ j, x j))
    (hνbar : ∀ i s, osL (fun u => -G i u s) ≤ ((-νbar i : ℝ) : EReal))
    (hℓ : ∀ i u, LipschitzWith (ℓ i) (G i u))
    (hνℓ : ∀ i, ℓ i < νbar i) :
    ∃! xstar, IsNashEquilibrium J xstar := by
  -- (G1) and (G2) hold with `νᵢ = ν̄ᵢ - ℓᵢ/N` and `ℓᵢⱼ = ℓᵢ/N`, and `Γ_Agg` is Hurwitz
  obtain ⟨ν, hconv, hH⟩ := exists_strongConvexOn_isHurwitz
    (fun i => (hJ i).differentiable one_ne_zero) hG hνbar hℓ hνℓ
  exact PseudogradientPlay.existsUnique_isNashEquilibrium hJ hconv
    (fun i j hji x => lipschitzWith_pseudogradient_update hG hℓ hji x) hH

/-- **The Nash equilibrium of an aggregative game is globally exponentially stable**: under (G3),
(G4) and `ℓᵢ < ν̄ᵢ`, the Nash equilibrium is globally exponentially stable for pseudogradient
play with some rate `c > 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.36. -/
@[blueprint "ctds:prop:aggregative:ges"
  (title := "The Nash equilibrium of an aggregative game is globally exponentially stable")
  (statement := /-- Under the hypotheses of \cref{ctds:prop:aggregative:G1}, with continuously
    differentiable costs, if
    $\bar\nu_i > \ell_i$ for every $i$, every Nash equilibrium $x^\star$
    (\cref{ctds:eq:Nash-equilibrium}) is globally exponentially stable with some rate $c > 0$
    (\cref{def:continuousSystem-globallyExponentiallyStableWithRate}) for pseudogradient play
    (\cref{ctds:eq:pseudogradient}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.36. -/)
  (proof := /-- As in \cref{ctds:prop:aggregative:contracting}, (G1) and (G2) hold and the
    pseudogradient gain matrix is Hurwitz (\cref{ctds:prop:aggregative:hurwitz}), so by
    \cref{lem:pseudogradientPlay-exists-pos-contraction-of-isHurwitz} the field has
    $\operatorname{osL} \le -c$ in a composite norm for some $c > 0$.  Strong convexity makes
    each own-action cost convex, so $x^\star$ is a zero of the pseudogradient
    (\cref{ctds:thm:pseudogradient-contraction:nash}), an equilibrium of pseudogradient play, and
    \cref{ctds:thm:main-contractivity-result:ii:vectorNorm} gives global exponential stability
    with rate $c$. -/)]
theorem globallyExponentiallyStableWithRate {s : ContinuousSystem (ι → V) Unit Y}
    {xstar : ι → V}
    (hF : ∀ t x, s.F t x () = -pseudogradient J x)
    (hJ : ∀ i, ContDiff ℝ 1 (J i))
    (hG : ∀ i x, pseudogradient J x i = G i (x i) ((Fintype.card ι : ℝ)⁻¹ • ∑ j, x j))
    (hνbar : ∀ i s, osL (fun u => -G i u s) ≤ ((-νbar i : ℝ) : EReal))
    (hℓ : ∀ i u, LipschitzWith (ℓ i) (G i u))
    (hνℓ : ∀ i, ℓ i < νbar i)
    (hxstar : IsNashEquilibrium J xstar) :
    ∃ c > 0, s.GloballyExponentiallyStableWithRate xstar c := by
  -- (G1) and (G2) hold with `νᵢ = ν̄ᵢ - ℓᵢ/N` and `ℓᵢⱼ = ℓᵢ/N`, and `Γ_Agg` is Hurwitz
  obtain ⟨ν, hconv, hH⟩ := exists_strongConvexOn_isHurwitz
    (fun i => (hJ i).differentiable one_ne_zero) hG hνbar hℓ hνℓ
  -- so the field `-∇𝒥` has `osL ≤ -c` in a composite norm for some `c > 0`
  obtain ⟨c, hc, η, hη, h⟩ := PseudogradientPlay.exists_pos_contraction_of_isHurwitz hF hJ hconv
    (fun i j hji x => lipschitzWith_pseudogradient_update hG hℓ hji x) hH
  have h0 := h 0
  rw [ContinuousSystem.vectorField_eq_of_timeInvariant hF] at h0
  -- `x⋆` is a zero of the pseudogradient, an equilibrium of pseudogradient play
  have hzero := (PseudogradientPlay.pseudogradient_eq_zero_iff_of_strongConvexOn hJ hconv xstar).2
    hxstar
  exact ⟨c, hc,
    ContinuousSystem.globallyExponentiallyStableWithRateOn_of_vectorNorm_oneSidedLipschitz_le
      hF h0 (fun _ _ _ _ _ _ _ => mem_univ _) (mem_univ xstar) (by rw [hzero, neg_zero])⟩

end AggregativeGame
