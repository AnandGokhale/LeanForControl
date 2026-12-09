/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import LeanForControl.Analysis.OmegaLimit
public import LeanForControl.Contraction.Systems.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Architect
import LeanForControl.Analysis.Brouwer
import LeanForControl.Contraction.Systems.ContractionBound
import LeanForControl.Contraction.Properties.Equilibrium
import LeanForControl.Contraction.Nonexpansive.Monotonicity
import LeanForControl.Stability.Continuous.LaSalle

/-!
# The dichotomy of nonexpansive systems

A system that is infinitesimally nonexpansive on a closed invariant set `C` either has an
equilibrium in `C`, and then all its trajectories in `C` are bounded, or has none, and then all of
them are unbounded.  The argument runs through the ω-limit set of a bounded trajectory, which the
flow maps onto itself.

## Continuous time

For a time-invariant system `ẋ = F(x)` with `osL(F) ≤ 0` on a closed forward invariant set `C`,
solutions from `C` forward complete:

* `ContinuousSystem.image_stateTransitionMap_omegaLimitSet` — the flow map `φ_τ`, `τ ≥ 0`, maps
  the ω-limit set of a bounded trajectory in `C` onto itself, `φ_τ(Ω) = Ω`.

The other parts of the description of `Ω` hold for every bounded curve: it is nonempty and
compact (`nonempty_omegaLimitSet_of_isBounded`, `isCompact_omegaLimitSet_of_isBounded`), contained
in `C` (`omegaLimitSet_subset_of_eventually_mem`), and approached by the curve
(`tendsto_infDist_omegaLimitSet_of_isBounded`).

The dichotomy, for `C` forward invariant, with equilibrium set `E_F = {z ∈ C | F z = 0}`:

* `ContinuousSystem.IsTrajectoryOn.isBounded_image_of_equilibria_nonempty` — if `E_F` is
  nonempty, every trajectory starting in `C` is bounded;
* `ContinuousSystem.IsTrajectoryOn.not_isBounded_image_of_equilibria_eq_empty` — if `E_F` is
  empty, with `E` finite-dimensional, `C` closed and convex, `F` continuous on an open
  neighbourhood of `C` and solutions from `C` forward complete, every trajectory starting in `C`
  is unbounded.

## Discrete time

For a time-invariant system `x⁺ = T(x)` with `T` nonexpansive on a set `C` that it maps into
itself, with fixed-point set `E_T = {z ∈ C | T z = z}`:

* `DiscreteSystem.image_omegaLimitSet` — for `T` continuous on a closed `C`, in a proper space,
  `T` maps the ω-limit set of a bounded trajectory in `C` onto itself, `T(Ω) = Ω`;
* `DiscreteSystem.IsTrajectoryOn.isBounded_image_of_fixedPoints_nonempty` — if `E_T` is
  nonempty, every trajectory starting in `C` is bounded;
* `DiscreteSystem.IsTrajectoryOn.not_isBounded_image_of_fixedPoints_eq_empty` — if `E_T` is
  empty, with `E` finite-dimensional and `C` closed and convex, every trajectory starting in `C`
  is unbounded.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped LogNorm

/-! ## Continuous time -/

namespace ContinuousSystem

section OmegaLimit

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {s : ContinuousSystem E Unit Y} {F : E → E} {C : Set E}

/-- From `p ∈ C`, with `C` forward invariant, solutions unique in `C` and forward complete, the
solution exists on `[0, ∞)`, and its value at `τ ≥ 0` is `φ_τ(p)`. -/
private lemma exists_isTrajectoryOn_Ici_eq_stateTransitionMap
    (hu : s.HasUniqueSolutionsOn (fun _ => ()) C)
    (hC_inv : s.IsForwardInvariant (fun _ => ()) C)
    (hcomplete : s.IsForwardCompleteOn (fun _ => ()) 0 C)
    {p : E}
    (hp : p ∈ C)
    {τ : ℝ}
    (hτ : 0 ≤ τ) :
    ∃ y : ℝ → E, s.IsTrajectoryOn (fun _ => ()) y (Ici 0) ∧
      y 0 = p ∧ y τ = s.stateTransitionMap (fun _ => ()) τ 0 p := by
  obtain ⟨y, hy, hyp⟩ := hcomplete 0 (fun _ => p) le_rfl
    (isTrajectoryOn_of_subsingleton (subsingleton_Icc_of_ge le_rfl)) hp
  have hy₀ : y 0 = p := hyp ⟨le_rfl, le_rfl⟩
  refine ⟨y, hy, hy₀, ?_⟩
  rw [eq_stateTransitionMap_of_isForwardInvariant hu hC_inv (hy.mono Icc_subset_Ici_self)
    (hy₀ ▸ hp) τ ⟨hτ, le_rfl⟩, hy₀]

/-- **The flow maps the ω-limit set onto itself**: for the time-invariant system `ẋ = F(x)` on a
finite-dimensional space, with `osL(F) ≤ 0` on a closed forward invariant set `C` and solutions
from `C` forward complete, the ω-limit set `Ω` of a bounded trajectory on `[t₀, ∞)` starting in
`C` satisfies `φ_τ(Ω) = Ω` for every `τ ≥ 0`, where `φ_τ(p) = φ(τ; 0, p)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.1 (ii). -/
@[blueprint "ctds:ex:omegalimit-weakly-contracting:ii"
  (title := "The flow maps the $\\omega$-limit set onto itself")
  (statement := /-- Let $E$ be finite-dimensional and consider the time-invariant system
    $\dot x = F(x)$, infinitesimally nonexpansive on $C$: $\operatorname{osL}(F) \le 0$ on $C$
    (\cref{def:oneSidedLipschitz}).  Let $C$ be closed and forward invariant
    (\cref{def:continuousSystem-isForwardInvariant}), with solutions from $C$ forward complete
    from time $0$ (\cref{def:continuousSystem-isForwardCompleteOn}).  Let $x$ be a trajectory on
    $[t_0, \infty)$ (\cref{def:continuousSystem-isTrajectoryOn}) with $x(t_0) \in C$ and
    $\{x(t) : t \ge t_0\}$ bounded, and let $\Omega = \omega(x)$ (\cref{def:omegaLimitSet}).  Then
    for every $\tau \ge 0$ the flow map $\varphi_\tau = \varphi(\tau; 0, \cdot)$
    (\cref{def:continuousSystem-stateTransitionMap}) satisfies $\varphi_\tau(\Omega) = \Omega$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.1~(ii). -/)
  (proof := /-- The trajectory stays in $C$, which is closed, so $\Omega \subseteq C$
    (\cref{lem:omegaLimitSet-subset-of-eventually-mem}).  Solutions are unique in $C$
    (\cref{thm:continuousSystem-isInfinitesimallyContractingOn-hasUniqueSolutionsOn}), and from
    every $p \in C$ the solution exists on $[0, \infty)$ by forward completeness (extend the
    trivial trajectory on $[0, 0]$); it stays in $C$ and is $t \mapsto \varphi_t(p)$
    (\cref{lem:continuousSystem-eq-stateTransitionMap-of-isForwardInvariant}).

    $\varphi_\tau(\Omega) \subseteq \Omega$: $\Omega$ is forward invariant
    (\cref{lem:continuousSystem-isForwardInvariant-omegaLimitSet}, with the bound
    $\operatorname{osL}(F) \le 0$ on $C$), and $\varphi_\tau(p)$ is the value at $\tau$ of the
    trajectory from $p \in \Omega$.

    $\Omega \subseteq \varphi_\tau(\Omega)$: let $p \in \Omega$, say $x(t_k) \to p$ with
    $t_k \to \infty$ and $t_k \ge t_0 + \tau$.  The points $q_k = x(t_k - \tau)$ lie in the
    bounded set $\{x(t) : t \ge t_0\}$, so along a subsequence $q_k \to q$, and $q \in \Omega$
    since $t_k - \tau \to \infty$.  The equation does not depend on time, so
    $t \mapsto x(t + t_k - \tau)$ is a trajectory from $q_k$
    (\cref{lem:continuousSystem-isTrajectoryOn-comp-add}), and by uniqueness
    $\varphi_\tau(q_k) = x(t_k)$.  The flow map is nonexpansive on $C$
    (\cref{ctds:thm:main-contractivity-result:i} with rate $0$), so
    \[
      \|\varphi_\tau(q) - x(t_k)\| = \|\varphi_\tau(q) - \varphi_\tau(q_k)\| \le \|q - q_k\|
        \to 0 ,
    \]
    and $\varphi_\tau(q) = p$. -/)]
theorem image_stateTransitionMap_omegaLimitSet [FiniteDimensional ℝ E]
    (hF : ∀ t x, s.F t x () = F x)
    (hosL : osL F on C ≤ 0)
    (hC : IsClosed C)
    (hC_inv : s.IsForwardInvariant (fun _ => ()) C)
    (hcomplete : s.IsForwardCompleteOn (fun _ => ()) 0 C)
    {t₀ : ℝ}
    {x : ℝ → E}
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici t₀))
    (hx₀ : x t₀ ∈ C)
    (hbdd : Bornology.IsBounded (x '' Ici t₀))
    {τ : ℝ}
    (hτ : 0 ≤ τ) :
    s.stateTransitionMap (fun _ => ()) τ 0 '' omegaLimitSet x = omegaLimitSet x := by
  have hxC : ∀ t ≥ t₀, x t ∈ C := fun t ht =>
    hC_inv t₀ t x (hx.mono Icc_subset_Ici_self) hx₀ t ⟨ht, le_rfl⟩
  have hΩC : omegaLimitSet x ⊆ C :=
    omegaLimitSet_subset_of_eventually_mem hC ((eventually_ge_atTop t₀).mono hxC)
  -- `osL(F) ≤ 0` on `C`: the system is infinitesimally contracting with rate `0` on `C`
  have hosL' : osL F on C ≤ ((0 : ℝ) : EReal) := by simpa using hosL
  have hcontr : s.IsInfinitesimallyContractingOn (fun _ => ()) C 0 :=
    .of_forall fun t => by
      simpa [show s.vectorField (fun _ => ()) t = F from funext (hF t)] using hosL'
  refine Subset.antisymm ?_ fun p hp => ?_
  · -- `φ_τ(Ω) ⊆ Ω`: `Ω` is forward invariant
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨y, hy, hy₀, hyτ⟩ :=
      exists_isTrajectoryOn_Ici_eq_stateTransitionMap hcontr.hasUniqueSolutionsOn hC_inv hcomplete
        (hΩC hq) hτ
    rw [← hyτ]
    exact isForwardInvariant_omegaLimitSet hF hosL' hC hC_inv hx hx₀ 0 τ y
      (hy.mono Icc_subset_Ici_self) (hy₀ ▸ hq) τ ⟨hτ, le_rfl⟩
  -- `Ω ⊆ φ_τ(Ω)`: along an ultrafilter `𝒰` on times, `x(t) → p`, and `x(t - τ) → q` by
  -- compactness of the closure of the bounded trajectory
  obtain ⟨𝒰, h𝒰, hxp⟩ := mapClusterPt_iff_ultrafilter.1 hp
  have hshift : Tendsto (· - τ) atTop atTop := tendsto_atTop_add_const_right atTop (-τ) tendsto_id
  obtain ⟨q, -, hxq⟩ := hbdd.isCompact_closure.ultrafilter_le_nhds' (𝒰.map (fun t => x (t - τ)))
    (Ultrafilter.mem_map.2 (h𝒰 ((hshift.eventually (eventually_ge_atTop t₀)).mono
      fun t ht => subset_closure (mem_image_of_mem x ht))))
  have hq : q ∈ omegaLimitSet x :=
    mapClusterPt_iff_ultrafilter.2 ⟨𝒰.map (· - τ), (hshift.mono_left h𝒰 :), hxq⟩
  refine ⟨q, hq, ?_⟩
  obtain ⟨y, hy, hy₀, hyτ⟩ := exists_isTrajectoryOn_Ici_eq_stateTransitionMap
    hcontr.hasUniqueSolutionsOn hC_inv hcomplete (hΩC hq) hτ
  -- the flow is nonexpansive on `C`: `‖φ_τ(q) - x(t)‖ ≤ ‖q - x(t - τ)‖` for `t ≥ t₀ + τ`
  have hle : ∀ᶠ t in (𝒰 : Filter ℝ), ‖y τ - x t‖ ≤ ‖q - x (t - τ)‖ := by
    filter_upwards [h𝒰 (eventually_ge_atTop (t₀ + τ))] with t ht
    have hw : s.IsTrajectoryOn (fun _ => ()) (fun σ => x (σ + (t - τ))) (Icc 0 τ) :=
      hx.comp_add_of_mapsTo (fun t t' => funext fun y => funext fun _ => by rw [hF, hF]) (t - τ)
        fun σ hσ => mem_Ici.2 (by linarith [hσ.1])
    have hwC : ∀ σ ∈ Icc 0 τ, x (σ + (t - τ)) ∈ C := fun σ hσ => hxC _ (by linarith [hσ.1])
    rcases hτ.eq_or_lt with rfl | hτ₀
    · simp [hy₀]
    have h := hcontr.isContractingOn 0 τ hτ₀ y _ (hy.mono Icc_subset_Ici_self) hw
      (fun σ hσ => hC_inv 0 τ y (hy.mono Icc_subset_Ici_self) (hy₀ ▸ hΩC hq) σ hσ) hwC τ
      ⟨hτ, le_rfl⟩
    simpa [hy₀] using h
  have hlim := le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub hxp).norm)
    ((tendsto_const_nhds.sub hxq).norm) hle
  rw [sub_self, norm_zero] at hlim
  rw [← hyτ]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 hlim)

end OmegaLimit

section Dichotomy

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {s : ContinuousSystem E Unit Y} {F : E → E} {C : Set E}

/-- **Dichotomy, bounded branch**: for the time-invariant system `ẋ = F(x)`, with `osL(F) ≤ 0`
on a forward invariant set `C` whose equilibrium set `E_F = {z ∈ C | F z = 0}` is nonempty,
every trajectory on `[t₀, ∞)` starting in `C` is bounded.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.2 (C2). -/
@[blueprint "ctds:thm:dichotomy:C2"
  (title := "Dichotomy: with an equilibrium, every trajectory is bounded")
  (statement := /-- Consider the time-invariant system $\dot x = F(x)$, with
    $\operatorname{osL}(F) \le 0$ on $C$ (\cref{def:oneSidedLipschitz}) and $C$ forward
    invariant (\cref{def:continuousSystem-isForwardInvariant}).  If the equilibrium set
    $E_F = \{z \in C : F(z) = 0\}$ is nonempty, then every trajectory $x$ on $[t_0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}) with $x(t_0) \in C$ is bounded.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.2~(C2). -/)
  (proof := /-- For $t \ge t_0$, the restriction of $x$ to $[t_0, t]$ is a trajectory starting
    in $C$, so $x(t) \in C$ by forward invariance; thus $x$ takes values in $C$ on
    $[t_0, \infty)$.  With $x^\star \in E_F$, \cref{ctds:thm:monotonicity:iii:bounded} shows
    that $x$ is bounded. -/)]
theorem IsTrajectoryOn.isBounded_image_of_equilibria_nonempty {x : ℝ → E} {t₀ : ℝ}
    (hF : ∀ t x, s.F t x () = F x)
    (hosL : osL F on C ≤ 0)
    (hC_inv : s.IsForwardInvariant (fun _ => ()) C)
    (hE : {z ∈ C | F z = 0}.Nonempty)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici t₀))
    (hx₀ : x t₀ ∈ C) :
    Bornology.IsBounded (x '' Ici t₀) := by
  obtain ⟨xstar, hxstar, hFxstar⟩ := hE
  exact hx.isBounded_image_of_oneSidedLipschitz_nonpos hF hosL hxstar hFxstar fun t ht =>
    hC_inv t₀ t x (hx.mono Icc_subset_Ici_self) hx₀ t ⟨ht, le_rfl⟩

/-- **Dichotomy, unbounded branch**: for the time-invariant system `ẋ = F(x)` on a
finite-dimensional space, with `F` continuous on an open set `U ⊇ C`, `osL(F) ≤ 0` on a closed,
convex, forward invariant set `C` with empty equilibrium set `E_F = {z ∈ C | F z = 0}`, and
solutions from `C` forward complete, every trajectory on `[t₀, ∞)` starting in `C` is
unbounded.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.2 (C1). -/
@[blueprint "ctds:thm:dichotomy:C1"
  (title := "Dichotomy: without an equilibrium, every trajectory is unbounded")
  (statement := /-- Let $E$ be finite-dimensional and consider the time-invariant system
    $\dot x = F(x)$, with $F$ continuous on an open set $U \supseteq C$ and
    $\operatorname{osL}(F) \le 0$ on $C$ (\cref{def:oneSidedLipschitz}).  Let $C$ be closed,
    convex and forward invariant (\cref{def:continuousSystem-isForwardInvariant}), with solutions
    from $C$ forward complete from time $0$
    (\cref{def:continuousSystem-isForwardCompleteOn}).  If the equilibrium set
    $E_F = \{z \in C : F(z) = 0\}$ is empty, then every trajectory $x$ on $[t_0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}) with $x(t_0) \in C$ is unbounded.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.2~(C1). -/)
  (proof := /-- We show the contrapositive: if $x$ is bounded, $F$ has a zero in $C$.  The
    trajectory stays in $C$ by forward invariance, and $C$ is closed, so its $\omega$-limit set
    $\Omega = \omega(x)$ (\cref{def:omegaLimitSet}) is contained in $C$
    (\cref{lem:omegaLimitSet-subset-of-eventually-mem}); it is nonempty and compact
    (\cref{ctds:ex:omegalimit-weakly-contracting:i:nonempty},
    \cref{ctds:ex:omegalimit-weakly-contracting:i:compact}), and
    $\varphi_\tau(\Omega) = \Omega$ for every $\tau \ge 0$
    (\cref{ctds:ex:omegalimit-weakly-contracting:ii}).  Let $\delta_\Omega$ be the diameter of
    $\Omega$, finite by compactness, and
    \[
      W = C \cap \bigcap_{p \in \Omega} \bar B(p, \delta_\Omega) .
    \]
    $W$ is closed and convex, as an intersection of closed convex sets, and bounded, being
    inside each ball; so it is compact.  It contains $\Omega$, since $\Omega \subseteq C$ and
    any two points of $\Omega$ are at distance at most $\delta_\Omega$; so it is nonempty.

    $W$ is forward invariant: let $y$ be a trajectory on $[a, b]$ with $y(a) \in W$, and
    $t \in [a, b]$.  Then $y(t) \in C$ by forward invariance of $C$.  For $p \in \Omega$, the
    equality $\varphi_{t-a}(\Omega) = \Omega$ gives $q \in \Omega$ with $\varphi_{t-a}(q) = p$.
    The solution from $q$ exists on $[0, \infty)$ by forward completeness and stays in $C$; it
    is $\tau \mapsto \varphi_\tau(q)$
    (\cref{lem:continuousSystem-eq-stateTransitionMap-of-isForwardInvariant}), and since the
    equation does not depend on time, $\tau \mapsto \varphi_{\tau - a}(q)$ is a trajectory on
    $[a, b]$ (\cref{lem:continuousSystem-isTrajectoryOn-comp-add}) with values in $C$.  The
    distance between the two trajectories does not increase
    (\cref{ctds:thm:monotonicity:i}, the system being infinitesimally nonexpansive on $C$), so
    \[
      \|y(t) - p\| = \|y(t) - \varphi_{t-a}(q)\| \le \|y(a) - q\| \le \delta_\Omega .
    \]
    Hence $y(t) \in W$.

    $W \subseteq C \subseteq U$ is nonempty, compact, convex and forward invariant, and $F$ is
    continuous on the open set $U$, so the Halpern--Bergman theorem
    (\cref{ctds:thm:Halpern-Bergman}) gives $x^\star \in W \subseteq C$ with
    $F(x^\star) = 0$. -/)]
theorem IsTrajectoryOn.not_isBounded_image_of_equilibria_eq_empty [FiniteDimensional ℝ E]
    {U : Set E} {x : ℝ → E} {t₀ : ℝ}
    (hF : ∀ t x, s.F t x () = F x)
    (hU : IsOpen U)
    (hFU : ContinuousOn F U)
    (hCU : C ⊆ U)
    (hosL : osL F on C ≤ 0)
    (hC : IsClosed C)
    (hC_conv : Convex ℝ C)
    (hC_inv : s.IsForwardInvariant (fun _ => ()) C)
    (hcomplete : s.IsForwardCompleteOn (fun _ => ()) 0 C)
    (hE : {z ∈ C | F z = 0} = ∅)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici t₀))
    (hx₀ : x t₀ ∈ C) :
    ¬ Bornology.IsBounded (x '' Ici t₀) := by
  intro hbdd
  have hxC : ∀ t ≥ t₀, x t ∈ C := fun t ht =>
    hC_inv t₀ t x (hx.mono Icc_subset_Ici_self) hx₀ t ⟨ht, le_rfl⟩
  have hΩC : omegaLimitSet x ⊆ C :=
    omegaLimitSet_subset_of_eventually_mem hC ((eventually_ge_atTop t₀).mono hxC)
  have hΩ : IsCompact (omegaLimitSet x) := isCompact_omegaLimitSet_of_isBounded hbdd
  obtain ⟨p₀, hp₀⟩ := nonempty_omegaLimitSet_of_isBounded hbdd
  -- `osL(F) ≤ 0` on `C`: the system is infinitesimally contracting with rate `0` on `C`
  have hosL' : osL F on C ≤ ((0 : ℝ) : EReal) := by simpa using hosL
  have hcontr : s.IsInfinitesimallyContractingOn (fun _ => ()) C 0 :=
    .of_forall fun t => by
      simpa [show s.vectorField (fun _ => ()) t = F from funext (hF t)] using hosL'
  -- `W = C ∩ ⋂_{p ∈ Ω} B̄(p, diam Ω)` contains `Ω`
  set W := C ∩ ⋂ p ∈ omegaLimitSet x, closedBall p (diam (omegaLimitSet x))
  have hΩW : omegaLimitSet x ⊆ W := fun q hq =>
    ⟨hΩC hq, mem_iInter₂.2 fun p hp => dist_le_diam_of_mem hΩ.isBounded hq hp⟩
  -- `W` is forward invariant: the trajectory from a preimage `q ∈ Ω` of `p` under `φ_{t-a}`
  -- stays at distance at most `diam Ω` from `y`
  have hW_inv : s.IsForwardInvariant (fun _ => ()) W := by
    intro a b y hy hya t ht
    refine ⟨hC_inv a b y hy hya.1 t ht, mem_iInter₂.2 fun p hp => ?_⟩
    obtain ⟨q, hq, rfl⟩ : p ∈ s.stateTransitionMap (fun _ => ()) (t - a) 0 '' omegaLimitSet x := by
      rwa [image_stateTransitionMap_omegaLimitSet hF hosL hC hC_inv hcomplete hx hx₀ hbdd
        (sub_nonneg.2 ht.1)]
    obtain ⟨z, hz, hz₀, hzφ⟩ := exists_isTrajectoryOn_Ici_eq_stateTransitionMap
      hcontr.hasUniqueSolutionsOn hC_inv hcomplete (hΩC hq) (sub_nonneg.2 ht.1)
    have hw : s.IsTrajectoryOn (fun _ => ()) (fun σ => z (σ + -a)) (Icc a b) :=
      hz.comp_add_of_mapsTo (fun t t' => funext fun y => funext fun _ => by rw [hF, hF]) (-a)
        fun σ hσ => mem_Ici.2 (by linarith [hσ.1])
    have hwa : z (a + -a) = q := by rw [add_neg_cancel, hz₀]
    rw [mem_closedBall, dist_eq_norm]
    calc ‖y t - s.stateTransitionMap (fun _ => ()) (t - a) 0 q‖ = ‖y t - z (t + -a)‖ := by
          rw [← sub_eq_add_neg, hzφ]
      _ ≤ ‖y a - z (a + -a)‖ :=
          hcontr.antitoneOn_norm_sub hy hw (fun σ hσ => hC_inv a b y hy hya.1 σ hσ)
            (fun σ hσ => hC_inv a b _ hw (show z (a + -a) ∈ C from hwa ▸ hΩC hq) σ hσ)
            ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
      _ = dist (y a) q := by rw [hwa, dist_eq_norm]
      _ ≤ diam (omegaLimitSet x) := mem_iInter₂.1 hya.2 q hq
  -- Halpern–Bergman on the nonempty compact convex forward invariant set `W ⊆ C ⊆ U`
  obtain ⟨xstar, hxstar, hFxstar⟩ := halpern_bergman hF hU hFU (inter_subset_left.trans hCU)
    ⟨p₀, hΩW hp₀⟩ (hC_conv.inter (convex_iInter₂ fun p _ => convex_closedBall p _))
    (isCompact_of_isClosed_isBounded (hC.inter (isClosed_biInter fun p _ => isClosed_closedBall))
      (isBounded_closedBall.subset (inter_subset_right.trans (biInter_subset_of_mem hp₀))))
    hW_inv
  exact hE.subset ⟨hxstar.1, hFxstar⟩

end Dichotomy

end ContinuousSystem

/-! ## Discrete time -/

namespace DiscreteSystem

open Function

section OmegaLimit

variable {E Y : Type*} [MetricSpace E] {s : DiscreteSystem E Unit Y} {T : E → E} {C : Set E}

/-- **The map sends the ω-limit set onto itself**: for the time-invariant system `x⁺ = T(x)` on a
proper metric space, with `T` continuous on a closed set `C`, the ω-limit set `Ω` of a bounded
trajectory on `[k₀, ∞)` with values in `C` satisfies `T(Ω) = Ω`. -/
@[blueprint "lem:discreteSystem-image-omegaLimitSet"
  (title := "A map sends the $\\omega$-limit set of a bounded orbit onto itself")
  (latexEnv := "lemma")
  (statement := /-- Let $E$ be a proper metric space (closed balls are compact) and consider the
    time-invariant system $x(k+1) = T(x(k))$, with $T$ continuous on a closed set $C$.  Let $x$
    be a trajectory on $[k_0, \infty)$ (\cref{def:discreteSystem-isTrajectoryOn}) with values in
    $C$ and $\{x(k) : k \ge k_0\}$ bounded, and let $\Omega = \omega(x)$
    (\cref{def:omegaLimitSet}).  Then $T(\Omega) = \Omega$. -/)
  (proof := /-- The trajectory stays in the closed set $C$, so $\Omega \subseteq C$
    (\cref{lem:omegaLimitSet-subset-of-eventually-mem}).

    $T(\Omega) \subseteq \Omega$: let $q \in \Omega$, say $x(k_j) \to q$ with $k_j \to \infty$.
    Then $x(k_j + 1) = T(x(k_j)) \to T(q)$ by continuity of $T$ on $C$ at $q \in C$, and
    $k_j + 1 \to \infty$, so $T(q) \in \Omega$.

    $\Omega \subseteq T(\Omega)$: let $p \in \Omega$, say $x(k_j) \to p$ with $k_j \to \infty$
    and $k_j \ge k_0 + 1$.  The points $x(k_j - 1)$ lie in the bounded set
    $\{x(k) : k \ge k_0\}$, whose closure is compact, so along a subsequence
    $x(k_j - 1) \to q$, and $q \in \Omega$ since $k_j - 1 \to \infty$.  By continuity of $T$ on
    $C$ at $q$, $x(k_j) = T(x(k_j - 1)) \to T(q)$, so $T(q) = p$. -/)]
theorem image_omegaLimitSet [ProperSpace E] {x : ℕ → E} {k₀ : ℕ}
    (hF : ∀ k x, s.F k x () = T x)
    (hTc : ContinuousOn T C)
    (hC : IsClosed C)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici k₀))
    (hxC : MapsTo x (Ici k₀) C)
    (hbdd : Bornology.IsBounded (x '' Ici k₀)) :
    T '' omegaLimitSet x = omegaLimitSet x := by
  have hΩC : omegaLimitSet x ⊆ C :=
    omegaLimitSet_subset_of_eventually_mem hC ((eventually_ge_atTop k₀).mono hxC)
  -- along `l`, if `x ∘ g → q ∈ Ω` with `g → ∞`, then `T ∘ x ∘ g → T(q)`
  have hTx {l : Filter ℕ} {g : ℕ → ℕ} (hg : Tendsto g l atTop) {q : E} (hq : q ∈ omegaLimitSet x)
      (hxq : Tendsto (x ∘ g) l (𝓝 q)) : Tendsto (T ∘ x ∘ g) l (𝓝 (T q)) :=
    (hTc q (hΩC hq)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hxq, (hg.eventually (eventually_ge_atTop k₀)).mono fun k hk => hxC hk⟩)
  refine Subset.antisymm ?_ fun p hp => ?_
  · -- `T(Ω) ⊆ Ω`: if `x(k) → q` along `𝒰`, then `x(k + 1) = T(x(k)) → T(q)`
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨𝒰, h𝒰, hxq⟩ := mapClusterPt_iff_ultrafilter.1 hq
    have hshift : Tendsto (· + 1) atTop atTop := tendsto_add_atTop_nat 1
    refine mapClusterPt_iff_ultrafilter.2 ⟨𝒰.map (· + 1), (hshift.mono_left h𝒰 :), ?_⟩
    refine (hTx (g := id) h𝒰 hq hxq).congr' ?_
    filter_upwards [h𝒰 (eventually_ge_atTop k₀)] with k hk
    simp [hx k hk, hF]
  -- `Ω ⊆ T(Ω)`: along an ultrafilter `𝒰`, `x(k) → p`, and `x(k - 1) → q` by compactness of the
  -- closure of the bounded trajectory; then `x(k) = T(x(k - 1)) → T(q)`
  obtain ⟨𝒰, h𝒰, hxp⟩ := mapClusterPt_iff_ultrafilter.1 hp
  have hshift : Tendsto (· - 1) atTop atTop := tendsto_sub_atTop_nat 1
  obtain ⟨q, -, hxq⟩ := hbdd.isCompact_closure.ultrafilter_le_nhds' (𝒰.map (fun k => x (k - 1)))
    (Ultrafilter.mem_map.2 (h𝒰 ((hshift.eventually (eventually_ge_atTop k₀)).mono
      fun k hk => subset_closure (mem_image_of_mem x hk))))
  have hq : q ∈ omegaLimitSet x :=
    mapClusterPt_iff_ultrafilter.2 ⟨𝒰.map (· - 1), (hshift.mono_left h𝒰 :), hxq⟩
  refine ⟨q, hq, tendsto_nhds_unique ((hTx (hshift.mono_left h𝒰) hq hxq).congr' ?_) hxp⟩
  filter_upwards [h𝒰 (eventually_ge_atTop (k₀ + 1))] with k hk
  have h := hx (k - 1) (mem_Ici.2 (by omega))
  rw [Nat.sub_add_cancel (by omega)] at h
  simp [h, hF]

end OmegaLimit

section Dichotomy

variable {E Y : Type*} [NormedAddCommGroup E] {s : DiscreteSystem E Unit Y} {T : E → E}
  {C : Set E}

omit [NormedAddCommGroup E] in
/-- A trajectory of `x⁺ = T(x)` starting in a set that `T` maps into itself stays in it. -/
private lemma IsTrajectoryOn.mapsTo_Ici {x : ℕ → E} {k₀ : ℕ}
    (hF : ∀ k x, s.F k x () = T x)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici k₀))
    (hTC : MapsTo T C C)
    (hx₀ : x k₀ ∈ C) :
    MapsTo x (Ici k₀) C := fun k (hk : k₀ ≤ k) => by
  induction k, hk using Nat.le_induction with
  | base => exact hx₀
  | succ k hk ih => simpa [hx k hk, hF] using hTC ih

/-- **Discrete dichotomy, bounded branch**: for the time-invariant system `x⁺ = T(x)`, with `T`
nonexpansive on a set `C` that it maps into itself and whose fixed-point set
`E_T = {z ∈ C | T z = z}` is nonempty, every trajectory on `[k₀, ∞)` starting in `C` is bounded.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.13 (C2). -/
@[blueprint "ctds:thm:discrete-dichotomy:C2"
  (title := "Discrete dichotomy: with a fixed point, every trajectory is bounded")
  (statement := /-- Consider the time-invariant system $x(k+1) = T(x(k))$, with
    $T(C) \subseteq C$ and $T$ nonexpansive on $C$: $\|T(x) - T(y)\| \le \|x - y\|$ for
    $x, y \in C$.  If the fixed-point set $E_T = \{z \in C : T(z) = z\}$ is nonempty, then every
    trajectory $x$ on $[k_0, \infty)$ (\cref{def:discreteSystem-isTrajectoryOn}) with
    $x(k_0) \in C$ is bounded.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.13~(C2). -/)
  (proof := /-- Since $T(C) \subseteq C$ and $x(k+1) = T(x(k))$, induction on $k$ gives
    $x(k) \in C$ for every $k \ge k_0$.  With $x^\star \in E_T$,
    \cref{ctds:thm:discrete-monotonicity:iii:bounded} shows that $x$ is bounded. -/)]
theorem IsTrajectoryOn.isBounded_image_of_fixedPoints_nonempty {x : ℕ → E} {k₀ : ℕ}
    (hF : ∀ k x, s.F k x () = T x)
    (hT : LipschitzOnWith 1 T C)
    (hTC : MapsTo T C C)
    (hE : {z ∈ C | IsFixedPt T z}.Nonempty)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici k₀))
    (hx₀ : x k₀ ∈ C) :
    Bornology.IsBounded (x '' Ici k₀) := by
  obtain ⟨xstar, hxstar, hfix⟩ := hE
  exact hx.isBounded_image_of_lipschitzOnWith hF hT hxstar hfix (hx.mapsTo_Ici hF hTC hx₀)

/-- **Discrete dichotomy, unbounded branch**: for the time-invariant system `x⁺ = T(x)` on a
finite-dimensional space, with `T` nonexpansive on a closed convex set `C` that it maps into
itself and whose fixed-point set `E_T = {z ∈ C | T z = z}` is empty, every trajectory on
`[k₀, ∞)` starting in `C` is unbounded.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.13 (C1). -/
@[blueprint "ctds:thm:discrete-dichotomy:C1"
  (title := "Discrete dichotomy: without a fixed point, every trajectory is unbounded")
  (statement := /-- Let $E$ be finite-dimensional and consider the time-invariant system
    $x(k+1) = T(x(k))$, with $C$ closed and convex, $T(C) \subseteq C$ and $T$ nonexpansive on
    $C$: $\|T(x) - T(y)\| \le \|x - y\|$ for $x, y \in C$.  If the fixed-point set
    $E_T = \{z \in C : T(z) = z\}$ is empty, then every trajectory $x$ on $[k_0, \infty)$
    (\cref{def:discreteSystem-isTrajectoryOn}) with $x(k_0) \in C$ is unbounded.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.13~(C1). -/)
  (proof := /-- We show the contrapositive: if $x$ is bounded, $T$ has a fixed point in $C$.
    The trajectory stays in $C$, since $T(C) \subseteq C$, and $C$ is closed, so its
    $\omega$-limit set $\Omega = \omega(x)$ (\cref{def:omegaLimitSet}) is contained in $C$
    (\cref{lem:omegaLimitSet-subset-of-eventually-mem}); it is nonempty and compact
    (\cref{ctds:ex:omegalimit-weakly-contracting:i:nonempty},
    \cref{ctds:ex:omegalimit-weakly-contracting:i:compact}), and $T(\Omega) = \Omega$
    (\cref{lem:discreteSystem-image-omegaLimitSet}, $T$ being Lipschitz, hence continuous, on
    $C$).  Let $d_\Omega$ be the diameter of $\Omega$, finite by compactness, and
    \[
      W = C \cap \bigcap_{p \in \Omega} \bar B(p, d_\Omega) .
    \]
    $W$ is closed and convex, as an intersection of closed convex sets, and bounded, being
    inside each ball; so it is compact.  It contains $\Omega$, since $\Omega \subseteq C$ and
    any two points of $\Omega$ are at distance at most $d_\Omega$; so it is nonempty.

    $T(W) \subseteq W$: let $y \in W$ and $p \in \Omega$.  Then $T(y) \in C$, and
    $T(\Omega) = \Omega$ gives $q \in \Omega$ with $T(q) = p$, so
    \[
      \|T(y) - p\| = \|T(y) - T(q)\| \le \|y - q\| \le d_\Omega .
    \]
    Hence $T(y) \in W$.

    $T$ is continuous on the nonempty, compact, convex set $W$ and maps it into itself, so the
    Brouwer fixed point theorem (\cref{thm:brouwer}) gives $x^\star \in W \subseteq C$ with
    $T(x^\star) = x^\star$, contradicting $E_T = \emptyset$. -/)]
theorem IsTrajectoryOn.not_isBounded_image_of_fixedPoints_eq_empty [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {x : ℕ → E} {k₀ : ℕ}
    (hF : ∀ k x, s.F k x () = T x)
    (hT : LipschitzOnWith 1 T C)
    (hC : IsClosed C)
    (hC_conv : Convex ℝ C)
    (hTC : MapsTo T C C)
    (hE : {z ∈ C | IsFixedPt T z} = ∅)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici k₀))
    (hx₀ : x k₀ ∈ C) :
    ¬ Bornology.IsBounded (x '' Ici k₀) := by
  intro hbdd
  have hxC := hx.mapsTo_Ici hF hTC hx₀
  have hΩC : omegaLimitSet x ⊆ C :=
    omegaLimitSet_subset_of_eventually_mem hC ((eventually_ge_atTop k₀).mono hxC)
  have hΩ : IsCompact (omegaLimitSet x) := isCompact_omegaLimitSet_of_isBounded hbdd
  obtain ⟨p₀, hp₀⟩ := nonempty_omegaLimitSet_of_isBounded hbdd
  have himg : T '' omegaLimitSet x = omegaLimitSet x :=
    image_omegaLimitSet hF hT.continuousOn hC hx hxC hbdd
  -- `W = C ∩ ⋂_{p ∈ Ω} B̄(p, diam Ω)` contains `Ω`
  set W := C ∩ ⋂ p ∈ omegaLimitSet x, closedBall p (diam (omegaLimitSet x))
  have hΩW : omegaLimitSet x ⊆ W := fun q hq =>
    ⟨hΩC hq, mem_iInter₂.2 fun p hp => dist_le_diam_of_mem hΩ.isBounded hq hp⟩
  -- `T(W) ⊆ W`: for `p = T(q)` with `q ∈ Ω`, `‖T(y) - p‖ ≤ ‖y - q‖ ≤ diam Ω`
  have hTW : MapsTo T W W := by
    intro y hy
    refine ⟨hTC hy.1, mem_iInter₂.2 fun p hp => ?_⟩
    obtain ⟨q, hq, rfl⟩ : p ∈ T '' omegaLimitSet x := himg.symm ▸ hp
    calc dist (T y) (T q) ≤ dist y q := by simpa using hT.dist_le_mul y hy.1 q (hΩC hq)
      _ ≤ diam (omegaLimitSet x) := mem_iInter₂.1 hy.2 q hq
  -- Brouwer on the nonempty compact convex set `W`
  obtain ⟨xstar, hxstar, hfix⟩ := brouwer ⟨p₀, hΩW hp₀⟩
    (hC_conv.inter (convex_iInter₂ fun p _ => convex_closedBall p _))
    (isCompact_of_isClosed_isBounded (hC.inter (isClosed_biInter fun p _ => isClosed_closedBall))
      (isBounded_closedBall.subset (inter_subset_right.trans (biInter_subset_of_mem hp₀))))
    (hT.continuousOn.mono inter_subset_left) hTW
  exact hE.subset ⟨hxstar.1, hfix⟩

end Dichotomy

end DiscreteSystem
