/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import LeanForControl.Contraction.Nonexpansive.Monotonicity
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Connected.PathConnected
public import Architect
import LeanForControl.Analysis.Brouwer
import LeanForControl.Analysis.Metric.Geodesic
import Mathlib.Analysis.Convex.StrictConvexBetween

/-!
# Geometry of the equilibrium set of a nonexpansive system

For a time-invariant system `ẋ = F(x)` that is infinitesimally nonexpansive on a closed convex
forward invariant set `C`, with `F` continuous on an open neighborhood of `C`, the equilibrium set
`E_F = {z ∈ C | F z = 0}` is closed and path-connected, any two equilibria are joined by a
geodesic of equilibria, and `E_F` is convex when the norm is strictly convex.

The key step is a metric midpoint: between two equilibria `x⋆`, `y⋆` at distance `d` there is an
equilibrium at distance `d / 2` from both.  The set of points of `C` within `d / 2` of both is
compact, convex and forward invariant, so it contains an equilibrium by the Halpern–Bergman
theorem.

In discrete time the same holds for the fixed-point set `E_T = {z ∈ C | T z = z}` of a map `T`
that is nonexpansive on a closed convex set `C` and maps it into itself: the set of points of `C`
within `d / 2` of two fixed points is mapped into itself, so it contains a fixed point by the
Brouwer fixed point theorem.

## Continuous time

* `ContinuousSystem.exists_midpoint_equilibrium_of_oneSidedLipschitz_nonpos` — the midpoint
  equilibrium;
* `ContinuousSystem.exists_equilibrium_geodesic_of_oneSidedLipschitz_nonpos` — two equilibria are
  joined by a path of equilibria `γ` with `‖γ(t₁) - γ(t₂)‖ = |t₁ - t₂| ‖x⋆ - y⋆‖`;
* `ContinuousSystem.isPathConnected_equilibria_of_oneSidedLipschitz_nonpos` — a nonempty
  equilibrium set is path-connected;
* `ContinuousSystem.convex_equilibria_of_oneSidedLipschitz_nonpos` — in a strictly convex norm
  (for instance a weighted Euclidean norm) the equilibrium set is convex.

Closedness of `E_F = C ∩ F⁻¹(0)` is Mathlib's `ContinuousOn.preimage_isClosed_of_isClosed`.

## Discrete time

* `exists_midpoint_fixedPoint_of_lipschitzOnWith` — the midpoint fixed point;
* `exists_fixedPoint_geodesic_of_lipschitzOnWith` — two fixed points are joined by a path of
  fixed points `γ` with `‖γ(t₁) - γ(t₂)‖ = |t₁ - t₂| ‖x⋆ - y⋆‖`;
* `isPathConnected_fixedPoints_of_lipschitzOnWith` — a nonempty fixed-point set is
  path-connected;
* `convex_fixedPoints_of_lipschitzOnWith` — in a strictly convex norm the fixed-point set is
  convex.

Closedness of `E_T` is Mathlib's `IsClosed.isClosed_eq`.
-/

@[expose] public section

open Set Function Metric
open scoped LogNorm

/-! ## Continuous time -/

namespace ContinuousSystem

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {s : ContinuousSystem E Unit Y} {F : E → E} {U C : Set E}

/-- **Midpoint equilibria**: for the time-invariant system `ẋ = F(x)` on a finite-dimensional
space, with `F` continuous on an open set `U ⊇ C`, `C` closed, convex and forward invariant, and
`osL(F) ≤ 0` on `C`, between two equilibria `x⋆, y⋆ ∈ C` there is an equilibrium `z⋆ ∈ C` with
`‖z⋆ - x⋆‖ = ‖z⋆ - y⋆‖ = ‖x⋆ - y⋆‖ / 2`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.3. -/
@[blueprint "ctds:thm:equilibrium-geometry:midpoint"
  (title := "Midpoint equilibria of a nonexpansive system")
  (statement := /-- Let $E$ be finite-dimensional and consider the time-invariant system
    $\dot x = F(x)$, with $F$ continuous on an open set $U \supseteq C$, $C$ closed, convex and
    forward invariant (\cref{def:continuousSystem-isForwardInvariant}), and
    $\operatorname{osL}(F) \le 0$ on $C$ (\cref{def:oneSidedLipschitz}).  For
    $x^\star, y^\star \in E_F = \{z \in C : F(z) = 0\}$ there is $z^\star \in E_F$ with
    \[ \|z^\star - x^\star\| = \|z^\star - y^\star\| = \tfrac12 \|x^\star - y^\star\|. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.3. -/)
  (proof := /-- Let $d = \|x^\star - y^\star\|$ and
    \[ M = \{z \in C : \|z - x^\star\| \le d/2 \text{ and } \|z - y^\star\| \le d/2\}. \]
    $M$ contains the midpoint $(x^\star + y^\star)/2$, which lies in $C$ by convexity; it is
    convex and compact, the intersection of the closed convex set $C$ with two closed balls in a
    finite-dimensional space.  $M$ is forward invariant: a trajectory segment starting in $M$
    stays in $C$ by invariance of $C$, and by \cref{ctds:thm:monotonicity:iii} at the equilibria
    $x^\star$ and $y^\star$ its distances to them do not increase, so they stay at most $d/2$.
    Since $F$ is continuous on the open set $U \supseteq M$, the Halpern--Bergman theorem
    (\cref{ctds:thm:Halpern-Bergman}) gives an equilibrium $z^\star \in M$.  Finally
    $d \le \|x^\star - z^\star\| + \|z^\star - y^\star\| \le d$ holds with equality, so both
    distances equal $d/2$. -/)]
theorem exists_midpoint_equilibrium_of_oneSidedLipschitz_nonpos {xstar ystar : E}
    (hF : ∀ t x, s.F t x () = F x)
    (hU : IsOpen U)
    (hFU : ContinuousOn F U)
    (hCU : C ⊆ U)
    (hosL : osL F on C ≤ 0)
    (hC : IsClosed C)
    (hC_conv : Convex ℝ C)
    (hC_inv : s.IsForwardInvariant (fun _ => ()) C)
    (hxstar : xstar ∈ C)
    (hFxstar : F xstar = 0)
    (hystar : ystar ∈ C)
    (hFystar : F ystar = 0) :
    ∃ zstar ∈ {z ∈ C | F z = 0},
      ‖zstar - xstar‖ = ‖xstar - ystar‖ / 2 ∧ ‖zstar - ystar‖ = ‖xstar - ystar‖ / 2 := by
  -- `M`: the points of `C` within `d / 2` of both equilibria
  set d := ‖xstar - ystar‖
  set M := C ∩ closedBall xstar (d / 2) ∩ closedBall ystar (d / 2)
  have hM : M.Nonempty := by
    refine ⟨midpoint ℝ xstar ystar, ⟨hC_conv.midpoint_mem hxstar hystar, ?_⟩, ?_⟩
    · rw [mem_closedBall, dist_midpoint_left, Real.norm_two, dist_eq_norm, div_eq_inv_mul]
    · rw [mem_closedBall, dist_midpoint_right, Real.norm_two, dist_eq_norm, div_eq_inv_mul]
  -- `M` is forward invariant: along trajectories in `C` the distances to the equilibria do not
  -- increase
  have hM_inv : s.IsForwardInvariant (fun _ => ()) M := by
    rintro t₀ t₁ x hx ⟨⟨hx₀C, hx₀x⟩, hx₀y⟩ t ht
    have hxC : MapsTo x (Icc t₀ t₁) C := fun τ hτ => hC_inv t₀ t₁ x hx hx₀C τ hτ
    have hle {zstar : E} (hz : zstar ∈ C) (hFz : F zstar = 0)
        (h₀ : x t₀ ∈ closedBall zstar (d / 2)) : x t ∈ closedBall zstar (d / 2) := by
      rw [mem_closedBall, dist_eq_norm] at h₀ ⊢
      exact (IsTrajectoryOn.antitoneOn_norm_sub_of_oneSidedLipschitz_nonpos hF hosL hz hFz hx hxC
        (left_mem_Icc.2 (ht.1.trans ht.2)) ht ht.1).trans h₀
    exact ⟨⟨hxC ht, hle hxstar hFxstar hx₀x⟩, hle hystar hFystar hx₀y⟩
  -- Halpern–Bergman: an equilibrium `z⋆ ∈ M`
  obtain ⟨zstar, ⟨⟨hzC, hzx⟩, hzy⟩, hFz⟩ := halpern_bergman hF hU hFU
    (inter_subset_left.trans (inter_subset_left.trans hCU)) hM
    ((hC_conv.inter (convex_closedBall _ _)).inter (convex_closedBall _ _))
    (((isCompact_closedBall _ _).inter_left hC).inter_right isClosed_closedBall) hM_inv
  rw [mem_closedBall, dist_eq_norm] at hzx hzy
  -- the triangle inequality `d ≤ ‖z⋆ - x⋆‖ + ‖z⋆ - y⋆‖ ≤ d` holds with equality
  have htri : d ≤ ‖zstar - xstar‖ + ‖zstar - ystar‖ := by
    simpa only [d, norm_sub_rev zstar xstar] using
      norm_sub_le_norm_sub_add_norm_sub xstar zstar ystar
  exact ⟨zstar, ⟨hzC, hFz⟩, by linarith, by linarith⟩

/-- **Equilibria are joined by geodesics**: under the hypotheses of the midpoint theorem, any two
equilibria `x⋆, y⋆ ∈ C` are joined by a path `γ` of equilibria with
`‖γ(t₁) - γ(t₂)‖ = |t₁ - t₂| ‖x⋆ - y⋆‖` for all `t₁, t₂ ∈ [0, 1]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.3. -/
@[blueprint "ctds:thm:equilibrium-geometry:geodesic"
  (title := "Equilibria of a nonexpansive system are joined by geodesics")
  (statement := /-- Let $E$ be finite-dimensional and consider the time-invariant system
    $\dot x = F(x)$, with $F$ continuous on an open set $U \supseteq C$, $C$ closed, convex and
    forward invariant (\cref{def:continuousSystem-isForwardInvariant}), and
    $\operatorname{osL}(F) \le 0$ on $C$ (\cref{def:oneSidedLipschitz}).  For
    $x^\star, y^\star \in E_F = \{z \in C : F(z) = 0\}$ there is a continuous
    $p : [0, 1] \to E_F$ with $p(0) = x^\star$, $p(1) = y^\star$ and
    \[ \|p(\lambda) - p(\nu)\| = |\lambda - \nu| \, \|x^\star - y^\star\|,
      \qquad \lambda, \nu \in [0, 1]. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.3. -/)
  (proof := /-- $E_F = C \cap F^{-1}(0)$ is closed, since $F$ is continuous on the closed set
    $C$, hence complete.  By \cref{ctds:thm:equilibrium-geometry:midpoint} it contains, with any
    two of its points, a point at half their distance from both.  The geodesic is given by
    \cref{lem:isComplete-exists-geodesic-of-exists-midpoint}: repeated midpoints at the dyadic
    parameters, extended to $[0, 1]$ by continuity. -/)]
theorem exists_equilibrium_geodesic_of_oneSidedLipschitz_nonpos {xstar ystar : E}
    (hF : ∀ t x, s.F t x () = F x)
    (hU : IsOpen U)
    (hFU : ContinuousOn F U)
    (hCU : C ⊆ U)
    (hosL : osL F on C ≤ 0)
    (hC : IsClosed C)
    (hC_conv : Convex ℝ C)
    (hC_inv : s.IsForwardInvariant (fun _ => ()) C)
    (hxstar : xstar ∈ C)
    (hFxstar : F xstar = 0)
    (hystar : ystar ∈ C)
    (hFystar : F ystar = 0) :
    ∃ γ : Path xstar ystar, (∀ t, γ t ∈ {z ∈ C | F z = 0}) ∧
      ∀ t₁ t₂, ‖γ t₁ - γ t₂‖ = |(t₁ : ℝ) - t₂| * ‖xstar - ystar‖ := by
  -- `E_F` is closed in `E`, hence complete, and contains metric midpoints
  have hE : IsComplete {z ∈ C | F z = 0} :=
    ((hFU.mono hCU).preimage_isClosed_of_isClosed hC isClosed_singleton).isComplete
  obtain ⟨γ, hγ⟩ := hE.exists_geodesic_of_exists_midpoint (fun x ⟨hx, hFx⟩ y ⟨hy, hFy⟩ => by
    simpa only [dist_eq_norm] using exists_midpoint_equilibrium_of_oneSidedLipschitz_nonpos hF hU
      hFU hCU hosL hC hC_conv hC_inv hx hFx hy hFy) ⟨hxstar, hFxstar⟩ ⟨hystar, hFystar⟩
  refine ⟨γ.map continuous_subtype_val, fun t => (γ t).2, fun t₁ t₂ => ?_⟩
  have h := hγ t₁ t₂
  rwa [Subtype.dist_eq, dist_eq_norm, dist_eq_norm] at h

/-- **The equilibrium set is path-connected**: for the time-invariant system `ẋ = F(x)` on a
finite-dimensional space, with `F` continuous on an open set `U ⊇ C`, `C` closed, convex and
forward invariant, and `osL(F) ≤ 0` on `C`, a nonempty equilibrium set `{z ∈ C | F z = 0}` is
path-connected.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.3. -/
@[blueprint "ctds:thm:equilibrium-geometry:path-connected"
  (title := "The equilibrium set of a nonexpansive system is path-connected")
  (statement := /-- Let $E$ be finite-dimensional and consider the time-invariant system
    $\dot x = F(x)$, with $F$ continuous on an open set $U \supseteq C$, $C$ closed, convex and
    forward invariant (\cref{def:continuousSystem-isForwardInvariant}), and
    $\operatorname{osL}(F) \le 0$ on $C$ (\cref{def:oneSidedLipschitz}).  If the equilibrium set
    $E_F = \{z \in C : F(z) = 0\}$ is nonempty, it is path-connected.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.3. -/)
  (proof := /-- Any two equilibria are joined by a path in $E_F$, by
    \cref{ctds:thm:equilibrium-geometry:geodesic}. -/)]
theorem isPathConnected_equilibria_of_oneSidedLipschitz_nonpos
    (hF : ∀ t x, s.F t x () = F x)
    (hU : IsOpen U)
    (hFU : ContinuousOn F U)
    (hCU : C ⊆ U)
    (hosL : osL F on C ≤ 0)
    (hC : IsClosed C)
    (hC_conv : Convex ℝ C)
    (hC_inv : s.IsForwardInvariant (fun _ => ()) C)
    (hE : {z ∈ C | F z = 0}.Nonempty) :
    IsPathConnected {z ∈ C | F z = 0} := by
  refine isPathConnected_iff.2 ⟨hE, fun x ⟨hx, hFx⟩ y ⟨hy, hFy⟩ => ?_⟩
  obtain ⟨γ, hγ, -⟩ := exists_equilibrium_geodesic_of_oneSidedLipschitz_nonpos hF hU hFU hCU hosL
    hC hC_conv hC_inv hx hFx hy hFy
  exact ⟨γ, hγ⟩

/-- **The equilibrium set is convex in a strictly convex norm**: for the time-invariant system
`ẋ = F(x)` on a finite-dimensional strictly convex space (for instance a weighted Euclidean norm),
with `F` continuous on an open set `U ⊇ C`, `C` closed, convex and forward invariant, and
`osL(F) ≤ 0` on `C`, the equilibrium set `{z ∈ C | F z = 0}` is convex.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.3. -/
@[blueprint "ctds:thm:equilibrium-geometry:convex"
  (title := "The equilibrium set of a nonexpansive system is convex in a strictly convex norm")
  (statement := /-- Let $E$ be finite-dimensional with a strictly convex norm, for instance a
    weighted Euclidean norm $\|\cdot\|_{2,P^{1/2}}$, and consider the time-invariant system
    $\dot x = F(x)$, with $F$ continuous on an open set $U \supseteq C$, $C$ closed, convex and
    forward invariant (\cref{def:continuousSystem-isForwardInvariant}), and
    $\operatorname{osL}(F) \le 0$ on $C$ (\cref{def:oneSidedLipschitz}).  Then the equilibrium
    set $E_F = \{z \in C : F(z) = 0\}$ is convex.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.3. -/)
  (proof := /-- Let $x^\star, y^\star \in E_F$, $d = \|x^\star - y^\star\|$, and let $p$ be the
    geodesic of \cref{ctds:thm:equilibrium-geometry:geodesic}: it is built from the midpoint
    equilibria of \cref{ctds:thm:equilibrium-geometry:midpoint} at the dyadic parameters and
    extended by continuity to the closed set $E_F$.  For $\lambda \in [0, 1]$,
    $\|p(\lambda) - x^\star\| = \lambda d$ and $\|y^\star - p(\lambda)\| = (1 - \lambda) d$, so
    the triangle inequality $d \le \|p(\lambda) - x^\star\| + \|y^\star - p(\lambda)\|$ holds with
    equality.  In a strictly convex norm this forces
    $p(\lambda) = (1 - \lambda) x^\star + \lambda y^\star$ (at $\lambda = 1/2$, for the weighted
    Euclidean norm, this is the parallelogram identity applied to $p(\lambda) - x^\star$ and
    $p(\lambda) - y^\star$).  So the segment from $x^\star$ to $y^\star$ lies in $E_F$. -/)]
theorem convex_equilibria_of_oneSidedLipschitz_nonpos [StrictConvexSpace ℝ E]
    (hF : ∀ t x, s.F t x () = F x)
    (hU : IsOpen U)
    (hFU : ContinuousOn F U)
    (hCU : C ⊆ U)
    (hosL : osL F on C ≤ 0)
    (hC : IsClosed C)
    (hC_conv : Convex ℝ C)
    (hC_inv : s.IsForwardInvariant (fun _ => ()) C) :
    Convex ℝ {z ∈ C | F z = 0} := by
  -- the geodesic between two equilibria is the segment between them
  intro xstar ⟨hxstar, hFxstar⟩ ystar ⟨hystar, hFystar⟩ a b ha hb hab
  obtain ⟨γ, hγ, hγd⟩ := exists_equilibrium_geodesic_of_oneSidedLipschitz_nonpos hF hU hFU hCU
    hosL hC hC_conv hC_inv hxstar hFxstar hystar hFystar
  set t : unitInterval := ⟨b, hb, hab ▸ le_add_of_nonneg_left ha⟩
  have hγt : γ t = AffineMap.lineMap xstar ystar b := by
    refine eq_lineMap_of_dist_eq_mul_of_dist_eq_mul ?_ ?_
    · simpa [t, abs_of_nonneg hb, dist_eq_norm, norm_sub_rev xstar] using hγd t 0
    · simpa [t, abs_of_nonneg (sub_nonneg.2 (hab ▸ le_add_of_nonneg_left ha)), dist_eq_norm,
        abs_sub_comm (b : ℝ)] using hγd t 1
  rw [eq_sub_of_add_eq hab, ← AffineMap.lineMap_apply_module, ← hγt]
  exact hγ t

end ContinuousSystem

/-! ## Discrete time -/

section Discrete

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {T : E → E} {C : Set E}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A map nonexpansive on `C` does not increase the distance of a point of `C` to a fixed point
in `C`. -/
private lemma dist_map_le_of_isFixedPt {z wstar : E}
    (hT : LipschitzOnWith 1 T C)
    (hz : z ∈ C)
    (hw : wstar ∈ C)
    (hTw : IsFixedPt T wstar) :
    dist (T z) wstar ≤ dist z wstar :=
  calc dist (T z) wstar = dist (T z) (T wstar) := by rw [hTw.eq]
    _ ≤ dist z wstar := by simpa using hT.dist_le_mul z hz wstar hw

/-- **Midpoint fixed points**: for a map `T` on a finite-dimensional space, nonexpansive on a
closed convex set `C` that it maps into itself, between two fixed points `x⋆, y⋆ ∈ C` there is a
fixed point `z⋆ ∈ C` with `‖z⋆ - x⋆‖ = ‖z⋆ - y⋆‖ = ‖x⋆ - y⋆‖ / 2`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.14. -/
@[blueprint "ctds:thm:fixed-point-geometry:midpoint"
  (title := "Midpoint fixed points of a nonexpansive map")
  (statement := /-- Let $E$ be finite-dimensional, $C$ closed and convex, and $T$ a map with
    $T(C) \subseteq C$, nonexpansive on $C$: $\|T(x) - T(y)\| \le \|x - y\|$ for $x, y \in C$.
    For $x^\star, y^\star \in E_T = \{z \in C : T(z) = z\}$ there is $z^\star \in E_T$ with
    \[ \|z^\star - x^\star\| = \|z^\star - y^\star\| = \tfrac12 \|x^\star - y^\star\|. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.14. -/)
  (proof := /-- Let $d = \|x^\star - y^\star\|$ and
    \[ M = \{z \in C : \|z - x^\star\| \le d/2 \text{ and } \|z - y^\star\| \le d/2\}. \]
    $M$ contains the midpoint $(x^\star + y^\star)/2$, which lies in $C$ by convexity; it is
    convex and compact, the intersection of the closed convex set $C$ with two closed balls in a
    finite-dimensional space.  $T$ maps $M$ into itself: for $z \in M$, $T(z) \in C$, and since
    $x^\star$ and $y^\star$ are fixed,
    \[ \|T(z) - x^\star\| = \|T(z) - T(x^\star)\| \le \|z - x^\star\| \le d/2, \]
    and likewise $\|T(z) - y^\star\| \le d/2$.  $T$ is Lipschitz, hence continuous, on $M$, so
    the Brouwer fixed point theorem (\cref{thm:brouwer}) gives $z^\star \in M$ with
    $T(z^\star) = z^\star$.  Finally
    $d \le \|x^\star - z^\star\| + \|z^\star - y^\star\| \le d$ holds with equality, so both
    distances equal $d/2$. -/)]
theorem exists_midpoint_fixedPoint_of_lipschitzOnWith {xstar ystar : E}
    (hT : LipschitzOnWith 1 T C)
    (hC : IsClosed C)
    (hC_conv : Convex ℝ C)
    (hTC : MapsTo T C C)
    (hxstar : xstar ∈ C)
    (hTxstar : IsFixedPt T xstar)
    (hystar : ystar ∈ C)
    (hTystar : IsFixedPt T ystar) :
    ∃ zstar ∈ {z ∈ C | IsFixedPt T z},
      ‖zstar - xstar‖ = ‖xstar - ystar‖ / 2 ∧ ‖zstar - ystar‖ = ‖xstar - ystar‖ / 2 := by
  -- `M`: the points of `C` within `d / 2` of both fixed points
  set d := ‖xstar - ystar‖
  set M := C ∩ closedBall xstar (d / 2) ∩ closedBall ystar (d / 2)
  have hM : M.Nonempty := by
    refine ⟨midpoint ℝ xstar ystar, ⟨hC_conv.midpoint_mem hxstar hystar, ?_⟩, ?_⟩
    · rw [mem_closedBall, dist_midpoint_left, Real.norm_two, dist_eq_norm, div_eq_inv_mul]
    · rw [mem_closedBall, dist_midpoint_right, Real.norm_two, dist_eq_norm, div_eq_inv_mul]
  -- `T` maps `M` into itself: it does not increase the distances to the fixed points
  have hTM : MapsTo T M M := by
    rintro z ⟨⟨hzC, hzx⟩, hzy⟩
    exact ⟨⟨hTC hzC, (dist_map_le_of_isFixedPt hT hzC hxstar hTxstar).trans hzx⟩,
      (dist_map_le_of_isFixedPt hT hzC hystar hTystar).trans hzy⟩
  -- Brouwer: a fixed point `z⋆ ∈ M`
  obtain ⟨zstar, ⟨⟨hzC, hzx⟩, hzy⟩, hTz⟩ := brouwer hM
    ((hC_conv.inter (convex_closedBall _ _)).inter (convex_closedBall _ _))
    (((isCompact_closedBall _ _).inter_left hC).inter_right isClosed_closedBall)
    (hT.continuousOn.mono (inter_subset_left.trans inter_subset_left)) hTM
  rw [mem_closedBall, dist_eq_norm] at hzx hzy
  -- the triangle inequality `d ≤ ‖z⋆ - x⋆‖ + ‖z⋆ - y⋆‖ ≤ d` holds with equality
  have htri : d ≤ ‖zstar - xstar‖ + ‖zstar - ystar‖ := by
    simpa only [d, norm_sub_rev zstar xstar] using
      norm_sub_le_norm_sub_add_norm_sub xstar zstar ystar
  exact ⟨zstar, ⟨hzC, hTz⟩, by linarith, by linarith⟩

/-- **Fixed points are joined by geodesics**: under the hypotheses of the midpoint theorem, any
two fixed points `x⋆, y⋆ ∈ C` are joined by a path `γ` of fixed points with
`‖γ(t₁) - γ(t₂)‖ = |t₁ - t₂| ‖x⋆ - y⋆‖` for all `t₁, t₂ ∈ [0, 1]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.14. -/
@[blueprint "ctds:thm:fixed-point-geometry:geodesic"
  (title := "Fixed points of a nonexpansive map are joined by geodesics")
  (statement := /-- Let $E$ be finite-dimensional, $C$ closed and convex, and $T$ a map with
    $T(C) \subseteq C$, nonexpansive on $C$: $\|T(x) - T(y)\| \le \|x - y\|$ for $x, y \in C$.
    For $x^\star, y^\star \in E_T = \{z \in C : T(z) = z\}$ there is a continuous
    $p : [0, 1] \to E_T$ with $p(0) = x^\star$, $p(1) = y^\star$ and
    \[ \|p(\lambda) - p(\nu)\| = |\lambda - \nu| \, \|x^\star - y^\star\|,
      \qquad \lambda, \nu \in [0, 1]. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.14. -/)
  (proof := /-- $E_T = \{z \in C : T(z) = z\}$ is closed, since $T$ is continuous on the closed
    set $C$, hence complete.  By \cref{ctds:thm:fixed-point-geometry:midpoint} it contains, with
    any two of its points, a point at half their distance from both.  The geodesic is given by
    \cref{lem:isComplete-exists-geodesic-of-exists-midpoint}: repeated midpoints at the dyadic
    parameters, extended to $[0, 1]$ by continuity. -/)]
theorem exists_fixedPoint_geodesic_of_lipschitzOnWith {xstar ystar : E}
    (hT : LipschitzOnWith 1 T C)
    (hC : IsClosed C)
    (hC_conv : Convex ℝ C)
    (hTC : MapsTo T C C)
    (hxstar : xstar ∈ C)
    (hTxstar : IsFixedPt T xstar)
    (hystar : ystar ∈ C)
    (hTystar : IsFixedPt T ystar) :
    ∃ γ : Path xstar ystar, (∀ t, γ t ∈ {z ∈ C | IsFixedPt T z}) ∧
      ∀ t₁ t₂, ‖γ t₁ - γ t₂‖ = |(t₁ : ℝ) - t₂| * ‖xstar - ystar‖ := by
  -- `E_T` is closed in `E`, hence complete, and contains metric midpoints
  have hE : IsComplete {z ∈ C | IsFixedPt T z} :=
    (hC.isClosed_eq hT.continuousOn continuousOn_id).isComplete
  obtain ⟨γ, hγ⟩ := hE.exists_geodesic_of_exists_midpoint (fun x ⟨hx, hTx⟩ y ⟨hy, hTy⟩ => by
    simpa only [dist_eq_norm] using exists_midpoint_fixedPoint_of_lipschitzOnWith hT hC hC_conv
      hTC hx hTx hy hTy) ⟨hxstar, hTxstar⟩ ⟨hystar, hTystar⟩
  refine ⟨γ.map continuous_subtype_val, fun t => (γ t).2, fun t₁ t₂ => ?_⟩
  have h := hγ t₁ t₂
  rwa [Subtype.dist_eq, dist_eq_norm, dist_eq_norm] at h

/-- **The fixed-point set is path-connected**: for a map `T` on a finite-dimensional space,
nonexpansive on a closed convex set `C` that it maps into itself, a nonempty fixed-point set
`{z ∈ C | T z = z}` is path-connected.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.14. -/
@[blueprint "ctds:thm:fixed-point-geometry:path-connected"
  (title := "The fixed-point set of a nonexpansive map is path-connected")
  (statement := /-- Let $E$ be finite-dimensional, $C$ closed and convex, and $T$ a map with
    $T(C) \subseteq C$, nonexpansive on $C$: $\|T(x) - T(y)\| \le \|x - y\|$ for $x, y \in C$.
    If the fixed-point set $E_T = \{z \in C : T(z) = z\}$ is nonempty, it is path-connected.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.14. -/)
  (proof := /-- Any two fixed points are joined by a path in $E_T$, by
    \cref{ctds:thm:fixed-point-geometry:geodesic}. -/)]
theorem isPathConnected_fixedPoints_of_lipschitzOnWith
    (hT : LipschitzOnWith 1 T C)
    (hC : IsClosed C)
    (hC_conv : Convex ℝ C)
    (hTC : MapsTo T C C)
    (hE : {z ∈ C | IsFixedPt T z}.Nonempty) :
    IsPathConnected {z ∈ C | IsFixedPt T z} := by
  refine isPathConnected_iff.2 ⟨hE, fun x ⟨hx, hTx⟩ y ⟨hy, hTy⟩ => ?_⟩
  obtain ⟨γ, hγ, -⟩ := exists_fixedPoint_geodesic_of_lipschitzOnWith hT hC hC_conv hTC hx hTx hy hTy
  exact ⟨γ, hγ⟩

omit [FiniteDimensional ℝ E] in
/-- **The fixed-point set is convex in a strictly convex norm**: for a map `T` on a strictly
convex real normed space (for instance a weighted Euclidean norm), nonexpansive on a convex set
`C`, the fixed-point set `{z ∈ C | T z = z}` is convex.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 6.14. -/
@[blueprint "ctds:thm:fixed-point-geometry:convex"
  (title := "The fixed-point set of a nonexpansive map is convex in a strictly convex norm")
  (statement := /-- Let $E$ carry a strictly convex norm, for instance a weighted Euclidean norm
    $\|\cdot\|_{2,P^{1/2}}$, $C$ be convex, and $T$ be nonexpansive on $C$:
    $\|T(x) - T(y)\| \le \|x - y\|$ for $x, y \in C$.  Then the fixed-point set
    $E_T = \{z \in C : T(z) = z\}$ is convex.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~6.14. -/)
  (proof := /-- Let $x^\star, y^\star \in E_T$, $d = \|x^\star - y^\star\|$, $\lambda \in [0, 1]$
    and $z = (1 - \lambda) x^\star + \lambda y^\star$, which lies in $C$ by convexity.  Since
    $x^\star$ and $y^\star$ are fixed, nonexpansivity gives
    \[ \|T(z) - x^\star\| \le \|z - x^\star\| = \lambda d, \qquad
      \|T(z) - y^\star\| \le \|z - y^\star\| = (1 - \lambda) d. \]
    The triangle inequality $d \le \|T(z) - x^\star\| + \|T(z) - y^\star\| \le d$ therefore holds
    with equality, and both bounds are equalities.  In a strictly convex norm the only point at
    distance $\lambda d$ from $x^\star$ and $(1 - \lambda) d$ from $y^\star$ is
    $(1 - \lambda) x^\star + \lambda y^\star$, so $T(z) = z$ and $z \in E_T$. -/)]
theorem convex_fixedPoints_of_lipschitzOnWith [StrictConvexSpace ℝ E]
    (hT : LipschitzOnWith 1 T C)
    (hC_conv : Convex ℝ C) :
    Convex ℝ {z ∈ C | IsFixedPt T z} := by
  intro xstar ⟨hxstar, hTxstar⟩ ystar ⟨hystar, hTystar⟩ a b ha hb hab
  rw [eq_sub_of_add_eq hab, ← AffineMap.lineMap_apply_module]
  set z := AffineMap.lineMap xstar ystar b
  have hzC : z ∈ C := hC_conv.lineMap_mem hxstar hystar ⟨hb, hab ▸ le_add_of_nonneg_left ha⟩
  -- nonexpansivity at the fixed points: `‖T z - x⋆‖ ≤ b d` and `‖T z - y⋆‖ ≤ (1 - b) d`
  have hx := dist_map_le_of_isFixedPt hT hzC hxstar hTxstar
  have hy := dist_map_le_of_isFixedPt hT hzC hystar hTystar
  rw [dist_lineMap_left, Real.norm_of_nonneg hb, dist_comm] at hx
  rw [dist_lineMap_right, Real.norm_of_nonneg (by linarith)] at hy
  -- the triangle inequality `d ≤ ‖T z - x⋆‖ + ‖T z - y⋆‖ ≤ d` holds with equality, and in a
  -- strictly convex norm this forces `T z = z`
  have htri := dist_triangle xstar (T z) ystar
  exact ⟨hzC, eq_lineMap_of_dist_eq_mul_of_dist_eq_mul (by linarith) (by linarith)⟩

end Discrete
