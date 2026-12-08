module

public import LeanForControl.Contraction.Systems.Defs
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Topology.MetricSpace.Contracting
public import Architect
import LeanForControl.Analysis.FixedPoint
import LeanForControl.Contraction.Properties.Equilibrium

/-!
# Entrainment of contracting systems to periodic forcing

A strongly contracting system driven periodically has exactly one periodic solution, and every
solution converges to it exponentially.

## Discrete time

For a system contracting with factor `ρ < 1` on a closed nonempty set `C` that its next-state
maps send into itself, with next-state maps `T`-periodic in time on `C`:

* `DiscreteSystem.IsContractingOn.existsUnique_periodic_isTrajectory` — exactly one initial
  state `x̄ ∈ C` at time `0` starts a `T`-periodic solution `x⋆(k) = ψ_{0,k}(x̄)`;
* `DiscreteSystem.IsContractingOn.dist_trajectoryFrom_trajectoryFrom_le` — every solution from
  `C` approaches it geometrically, `d(ψ_{k₀,k}(x₀), x⋆(k)) ≤ ρ^{k-k₀} d(x₀, x⋆(k₀))`.
-/

@[expose] public section

open Set Function

open scoped NNReal

namespace DiscreteSystem

/-! ## Discrete time -/

variable {E U Y : Type*} [MetricSpace E] {s : DiscreteSystem E U Y} {u : ℕ → U} {C : Set E}
  {ρ : ℝ≥0}

/-- **Entrainment to periodic forcing**: in a complete space, if `C` is closed and nonempty, the
next-state maps send `C` into itself and are `T`-periodic in time on `C`, and the system is
contracting with factor `ρ < 1` on `C`, then the system has a unique `T`-periodic solution with
values in `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.19. -/
@[blueprint "ctds:thm:discrete-periodic-orbits"
  (title := "Discrete contractivity implies entrainment to periodic forcing")
  (statement := /-- Given a period $T \in \mathbb{N}$, $T \ge 1$, assume that
    \begin{enumerate}
    \item[(P1)] $C$ is a closed nonempty subset of the complete space $E$, and
      $F(k, C, u(k)) \subseteq C$ for every $k \in \mathbb{N}$;
    \item[(P2)] the system is strongly contracting with factor $\rho < 1$ on $C$
      (\cref{ctds:def:discrete-contractivity}); and
    \item[(P3)] the next-state maps are $T$-periodic on $C$:
      $F(k + T, x, u(k + T)) = F(k, x, u(k))$ for all $k \in \mathbb{N}$ and $x \in C$.
    \end{enumerate}
    Then there is exactly one $T$-periodic solution $x^\star : \mathbb{N} \to C$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.19. -/)
  (proof := /-- Let $\Phi = \psi_{0,T}$, a map of $C$ into itself
    (\cref{lem:discreteSystem-mapsTo-trajectoryFrom}).  By (P3),
    $\psi_{jT,(j+1)T} = \Phi$ for every $j$: the two compositions have the same factors in the
    same order.  By \cref{ctds:thm:discrete-main-contractivity:i:contraction}, $\Phi$ is a
    contraction of $C$ with factor $\rho^T < 1$, and $C$ is complete, being closed in the
    complete $E$; Banach's theorem (\cref{ctds:thm:BCT:i}) gives a unique fixed point
    $\bar{x} \in C$ of $\Phi$.  Let $x^\star(k) = \psi_{0,k}(\bar{x})$
    (\cref{def:discreteSystem-trajectoryFrom}), a trajectory with values in $C$
    (\cref{lem:discreteSystem-isTrajectoryOn-trajectoryFrom},
    \cref{lem:discreteSystem-mapsTo-trajectoryFrom}).  By (P3), $k \mapsto x^\star(k + T)$ is
    again a trajectory on $\mathbb{N}$, with value $\Phi(\bar{x}) = \bar{x}$ at time $0$, so it
    equals $x^\star$ (\cref{lem:discreteSystem-isTrajectoryOn-eq-trajectoryFrom}): $x^\star$ is
    $T$-periodic.  Conversely, a $T$-periodic solution $x$ with values in $C$ is the trajectory
    from $x(0)$ (\cref{lem:discreteSystem-isTrajectoryOn-eq-trajectoryFrom}), so
    $\Phi(x(0)) = x(T) = x(0)$, hence $x(0) = \bar{x}$ and $x = x^\star$. -/)]
theorem IsContractingOn.existsUnique_periodic_isTrajectory [CompleteSpace E] {T : ℕ}
    (hC_closed : IsClosed C)
    (hC_ne : C.Nonempty)
    (hC : ∀ k, MapsTo (s.vectorField u k) C C)
    (hs : s.IsContractingOn u C ρ)
    (hρ : ρ < 1)
    (hT : 0 < T)
    (hper : ∀ k, ∀ x ∈ C, s.vectorField u (k + T) x = s.vectorField u k x) :
    ∃! x : ℕ → C, s.IsTrajectory u (fun k => (x k : E)) ∧ Periodic x T := by
  have := hC_closed.completeSpace_coe
  have := hC_ne.to_subtype
  -- `Φ = ψ_{0,T}` is a contraction of the complete space `C`; Banach gives its fixed point `x̄`
  obtain ⟨xbar, hxbar, huniq⟩ := ContractingWith.banach_existsUniqueFixedPt
    (hs.contractingWith_trajectoryFrom hρ hC hT)
  have htraj (x₀ : E) : s.IsTrajectoryOn u (s.trajectoryFrom u 0 x₀) (Ici 0) :=
    s.isTrajectoryOn_trajectoryFrom u 0 x₀
  -- a solution from `C` at time `0` is `T`-periodic exactly when its initial state is a fixed
  -- point of `Φ`
  refine ⟨fun k => ⟨s.trajectoryFrom u 0 xbar k, mapsTo_trajectoryFrom hC 0 k xbar.2⟩,
    ⟨fun k => htraj xbar k (Nat.zero_le k), fun k => Subtype.ext ?_⟩, fun y ⟨hy, hyper⟩ => ?_⟩
  · -- `k ↦ x⋆(k + T)` is a trajectory with the value `Φ(x̄) = x̄` at time `0`
    have hshift : s.IsTrajectoryOn u (fun k => s.trajectoryFrom u 0 xbar (k + T)) (Ici 0) :=
      fun k _ => by
        change s.trajectoryFrom u 0 xbar (k + 1 + T) =
          s.vectorField u k (s.trajectoryFrom u 0 xbar (k + T))
        rw [show k + 1 + T = k + T + 1 by omega, htraj xbar (k + T) (Nat.zero_le _),
          hper k _ (mapsTo_trajectoryFrom hC 0 (k + T) xbar.2)]
    change s.trajectoryFrom u 0 xbar (k + T) = s.trajectoryFrom u 0 xbar k
    have := hshift.eq_trajectoryFrom (Nat.zero_le k)
    simp only [zero_add] at this
    rw [this]
    exact congrArg (fun x₀ => s.trajectoryFrom u 0 x₀ k) (congrArg Subtype.val hxbar)
  · -- a `T`-periodic solution is the trajectory from `y(0)`, a fixed point of `Φ`
    have hy_eq (k : ℕ) : (y k : E) = s.trajectoryFrom u 0 (y 0) k :=
      (hy.isTrajectoryOn (Ici 0)).eq_trajectoryFrom (Nat.zero_le k)
    have hfix : IsFixedPt ((mapsTo_trajectoryFrom hC 0 T).restrict
        (fun x₀ => s.trajectoryFrom u 0 x₀ T) C C) (y 0) :=
      Subtype.ext ((hy_eq T).symm.trans (by rw [← zero_add T, hyper 0]))
    funext k
    exact Subtype.ext ((hy_eq k).trans (by rw [huniq _ hfix]))

/-- **Geometric convergence to the periodic solution**: for `x₀, x̄ ∈ C` and `k ≥ k₀`,
`d(ψ_{k₀,k}(x₀), ψ_{0,k}(x̄)) ≤ ρ^{k-k₀} d(x₀, ψ_{0,k₀}(x̄))`; in particular every solution from
`C` converges geometrically to the periodic solution `x⋆(k) = ψ_{0,k}(x̄)` of
`IsContractingOn.existsUnique_periodic_isTrajectory`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.19. -/
@[blueprint "ctds:thm:discrete-periodic-orbits:bound"
  (title := "Geometric convergence to the periodic solution, discrete time")
  (statement := /-- Let $F(k, C, u(k)) \subseteq C$ for every $k$, and let the system be
    contracting with factor $\rho$ on $C$ (\cref{ctds:def:discrete-contractivity}).  For
    $\bar{x} \in C$, let $x^\star(k) = \psi_{0,k}(\bar{x})$
    (\cref{def:discreteSystem-trajectoryFrom}).  Then, for every initial condition $x_0 \in C$ at
    time $k_0 \in \mathbb{N}$ and all $k \ge k_0$,
    \[ d\bigl(\psi_{k_0,k}(x_0), x^\star(k)\bigr) \le \rho^{\,k - k_0}\,
      d\bigl(x_0, x^\star(k_0)\bigr). \]
    In particular, under the assumptions of \cref{ctds:thm:discrete-periodic-orbits}, every
    solution from $C$ converges geometrically to the unique $T$-periodic solution.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.19. -/)
  (proof := /-- By the composition property (\cref{ctds:eq:discrete-transition-map:composition}),
    $x^\star(k) = \psi_{k_0,k}(x^\star(k_0))$ for $k \ge k_0$, and $x^\star(k_0) \in C$
    (\cref{lem:discreteSystem-mapsTo-trajectoryFrom}); apply
    \cref{ctds:thm:discrete-main-contractivity:i} to the two solutions from time $k_0$. -/)]
theorem IsContractingOn.dist_trajectoryFrom_trajectoryFrom_le {xbar x₀ : E} {k₀ k : ℕ}
    (hs : s.IsContractingOn u C ρ)
    (hC : ∀ k, MapsTo (s.vectorField u k) C C)
    (hxbar : xbar ∈ C)
    (hx₀ : x₀ ∈ C)
    (hk : k₀ ≤ k) :
    dist (s.trajectoryFrom u k₀ x₀ k) (s.trajectoryFrom u 0 xbar k) ≤
      ρ ^ (k - k₀) * dist x₀ (s.trajectoryFrom u 0 xbar k₀) := by
  -- `x⋆(k) = ψ_{k₀,k}(x⋆(k₀))`, with `x⋆(k₀) ∈ C`
  rw [← s.trajectoryFrom_trajectoryFrom u xbar (Nat.zero_le k₀) hk]
  exact hs.dist_trajectoryFrom_le hC hx₀ (mapsTo_trajectoryFrom hC 0 k₀ hxbar) hk

end DiscreteSystem
