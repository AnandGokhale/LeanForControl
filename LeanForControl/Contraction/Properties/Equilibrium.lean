module

public import LeanForControl.Contraction.Systems.Defs
public import LeanForControl.Stability.Discrete.Defs
public import LeanForControl.Analysis.PositiveDefinite
public import LeanForControl.Analysis.SublevelSet
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Architect
import LeanForControl.Analysis.FixedPoint

/-!
# Globally exponentially stable equilibria of contracting systems

A strongly contracting system has a unique equilibrium (a fixed point, in discrete time) on a
closed invariant set, globally exponentially stable relative to that set, with two canonical
Lyapunov functions: the distance to the equilibrium and the size of the vector field (the
residual, in discrete time).

## Discrete time

For a system contracting with factor `ρ` on a set `C` that its next-state maps send into itself:

* `DiscreteSystem.IsContractingOn.dist_trajectoryFrom_le` — the transition map satisfies
  `d(ψ_{k₀,k}(x₀), ψ_{k₀,k}(y₀)) ≤ ρ^{k-k₀} d(x₀, y₀)`;
  `DiscreteSystem.IsContractingOn.contractingWith_trajectoryFrom` — for `ρ < 1` and `k > k₀` it
  is a contraction of `C` with factor `ρ^{k-k₀}`.

For a time-invariant map `T`, `ρ`-Lipschitz on a set `C` that it sends into itself, with a fixed
point `x⋆ ∈ C` (which exists and is unique when `E` is complete and `C` is closed and nonempty,
by Banach's theorem):

* `DiscreteSystem.globallyExponentiallyStableOn_of_lipschitzOnWith` — `x⋆` is globally
  exponentially stable relative to `C`;
* `LipschitzOnWith.norm_apply_sub_lt`, `LipschitzOnWith.norm_apply_apply_sub_apply_lt` — both
  strictly decrease off `x⋆`, the decrease condition of Lyapunov's theorem;
* `LipschitzOnWith.one_sub_mul_norm_sub_le`, `LipschitzOnWith.norm_apply_sub_self_le` — the two
  are commensurate, `(1 - ρ) ‖x - x⋆‖ ≤ ‖T x - x‖ ≤ (1 + ρ) ‖x - x⋆‖`;
  `LipschitzOnWith.isPositiveDefiniteOn_norm_apply_sub`,
  `LipschitzOnWith.hasCompactSublevelsOn_norm_apply_sub` — so the residual is positive definite
  and proper relative to `C`;
* `LipschitzOnWith.summable_norm_iterate_succ_sub`, `LipschitzOnWith.tsum_norm_iterate_succ_sub_le`
  — orbits have finite length; `LipschitzOnWith.norm_iterate_sub_le_of_log_div_le` — an a-priori
  number of iterations reaching a tolerance; `LipschitzOnWith.apply_eq_of_lipschitzOnWith_zero`
  — at `ρ = 0` one iteration reaches `x⋆`.
-/

@[expose] public section

open Set Function Filter Topology Metric
open scoped NNReal

/-! ## Discrete time -/

namespace DiscreteSystem

section TransitionMap

variable {E U Y : Type*} [MetricSpace E] {s : DiscreteSystem E U Y} {u : ℕ → U} {C : Set E}
  {ρ : ℝ≥0}

/-- **The transition map of a contracting system**: if the system is contracting with factor `ρ`
on `C` and its next-state maps send `C` into itself, then
`d(ψ_{k₀,k}(x₀), ψ_{k₀,k}(y₀)) ≤ ρ^{k-k₀} d(x₀, y₀)` for `x₀, y₀ ∈ C` and `k ≥ k₀`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.17 (i). -/
@[blueprint "ctds:thm:discrete-main-contractivity:i"
  (title := "From strong contraction to transition map contractivity")
  (statement := /-- Let $C$ be a set of states with $F(k, C, u(k)) \subseteq C$ for every
    $k \in \mathbb{N}$, and let the system be contracting with factor $\rho$ on $C$
    (\cref{ctds:def:discrete-contractivity}).  Then, for all $k \ge k_0 \ge 0$ and
    $x_0, y_0 \in C$, the transition map (\cref{def:discreteSystem-trajectoryFrom}) satisfies
    \[ d\bigl(\psi_{k_0,k}(x_0), \psi_{k_0,k}(y_0)\bigr) \le \rho^{\,k - k_0}\, d(x_0, y_0). \]
    At $k = k_0$ the transition map is the identity and the estimate holds with equality.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.17 (i). -/)
  (proof := /-- Equality at $k = k_0$ (\cref{lem:discreteSystem-trajectoryFrom-self}).  For
    $k > k_0$, $\psi_{k_0,k} = F(k - 1, \cdot, u(k - 1)) \circ \psi_{k_0,k-1}$, both
    $\psi_{k_0,k-1}(x_0)$ and $\psi_{k_0,k-1}(y_0)$ lie in $C$
    (\cref{lem:discreteSystem-mapsTo-trajectoryFrom}), and the Lipschitz bound of
    $F(k - 1, \cdot, u(k - 1))$ on $C$ (\cref{lem:lipschitzConstant-le-iff}) multiplies the
    distance by at most $\rho$; induct on $k$. -/)]
theorem IsContractingOn.dist_trajectoryFrom_le {x₀ y₀ : E} {k₀ k : ℕ}
    (hs : s.IsContractingOn u C ρ)
    (hC : ∀ k, MapsTo (s.vectorField u k) C C)
    (hx₀ : x₀ ∈ C)
    (hy₀ : y₀ ∈ C)
    (hk : k₀ ≤ k) :
    dist (s.trajectoryFrom u k₀ x₀ k) (s.trajectoryFrom u k₀ y₀ k) ≤
      ρ ^ (k - k₀) * dist x₀ y₀ := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    -- one more step applies `F(k, ·, u(k))`, `ρ`-Lipschitz on `C`, to two states of `C`
    rw [s.isTrajectoryOn_trajectoryFrom u k₀ x₀ k hk, s.isTrajectoryOn_trajectoryFrom u k₀ y₀ k hk,
      Nat.sub_add_comm hk, pow_succ']
    calc dist (s.vectorField u k (s.trajectoryFrom u k₀ x₀ k))
          (s.vectorField u k (s.trajectoryFrom u k₀ y₀ k))
        ≤ ρ * dist (s.trajectoryFrom u k₀ x₀ k) (s.trajectoryFrom u k₀ y₀ k) :=
          (lipschitzConstant_le_iff.1 (hs k)).dist_le_mul _ (mapsTo_trajectoryFrom hC k₀ k hx₀) _
            (mapsTo_trajectoryFrom hC k₀ k hy₀)
      _ ≤ ρ * (ρ ^ (k - k₀) * dist x₀ y₀) := by gcongr
      _ = ρ * ρ ^ (k - k₀) * dist x₀ y₀ := (mul_assoc _ _ _).symm

/-- **The transition map is a contraction**: for `ρ < 1` and `k > k₀`, the transition map
`ψ_{k₀,k}`, restricted to `C`, is a contraction of `C` with factor `ρ^{k-k₀}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.17 (i). -/
@[blueprint "ctds:thm:discrete-main-contractivity:i:contraction"
  (title := "The transition map of a strongly contracting system is a contraction")
  (statement := /-- Let $C$ be a set of states with $F(k, C, u(k)) \subseteq C$ for every
    $k \in \mathbb{N}$, and let the system be strongly contracting with factor $\rho < 1$ on $C$
    (\cref{ctds:def:discrete-contractivity}).  For every $k > k_0$, the transition map
    $\psi_{k_0,k}$ (\cref{def:discreteSystem-trajectoryFrom}), as a map of the metric space $C$
    into itself (\cref{lem:discreteSystem-mapsTo-trajectoryFrom}), is a contraction with
    contraction factor $\rho^{\,k - k_0}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.17 (i). -/)
  (proof := /-- The estimate \cref{ctds:thm:discrete-main-contractivity:i} is the Lipschitz
    bound with constant $\rho^{\,k - k_0}$, and $\rho^{\,k - k_0} < 1$ since $\rho < 1$ and
    $k - k_0 \ge 1$. -/)]
theorem IsContractingOn.contractingWith_trajectoryFrom {k₀ k : ℕ}
    (hs : s.IsContractingOn u C ρ)
    (hρ : ρ < 1)
    (hC : ∀ k, MapsTo (s.vectorField u k) C C)
    (hk : k₀ < k) :
    ContractingWith (ρ ^ (k - k₀))
      ((mapsTo_trajectoryFrom hC k₀ k).restrict (fun x₀ => s.trajectoryFrom u k₀ x₀ k) C C) := by
  refine ⟨pow_lt_one₀ zero_le hρ (by omega), LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, NNReal.coe_pow]
  exact hs.dist_trajectoryFrom_le hC x.2 y.2 hk.le

end TransitionMap

section TimeInvariant

variable {E Y : Type*} [NormedAddCommGroup E] {s : DiscreteSystem E Unit Y} {T : E → E}
  {C : Set E} {ρ : ℝ≥0} {xstar : E}

/-- **Global exponential stability of the fixed point**: for the time-invariant system
`x⁺ = T(x)`, with `T` `ρ`-Lipschitz on `C`, `ρ < 1`, `T(C) ⊆ C` and a fixed point `x⋆ ∈ C`, the
fixed point is globally exponentially stable relative to `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.17 (ii). -/
@[blueprint "ctds:thm:discrete-main-contractivity:ii"
  (title := "From strong contraction to global exponential stability, discrete time")
  (statement := /-- Consider the time-invariant system $x(k+1) = T(x(k))$, with
    $T(C) \subseteq C$ and $T$ strongly contracting with factor $\rho < 1$ on $C$, that is,
    $\|T(x) - T(y)\| \le \rho \|x - y\|$ for $x, y \in C$.  If $x^\star \in C$ is a fixed point
    of $T$, then $x^\star$ is globally exponentially stable relative to $C$
    (\cref{def:discreteSystem-globallyExponentiallyStableOn}).  When $E$ is complete and $C$ is
    closed and nonempty, such a fixed point exists and is unique (\cref{ctds:thm:BCT:i}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.17 (ii). -/)
  (proof := /-- The system is contracting with factor $\rho$ on $C$, its next-state maps all
    being $T$.  A trajectory from $x(k_0) \in C$ is $x(k) = \psi_{k_0,k}(x(k_0))$
    (\cref{lem:discreteSystem-isTrajectoryOn-eq-trajectoryFrom}), and so is the constant
    trajectory at $x^\star$: $\psi_{k_0,k}(x^\star) = x^\star$.
    \cref{ctds:thm:discrete-main-contractivity:i}, applied to these two trajectories, gives
    $\|x(k) - x^\star\| \le \rho^{\,k - k_0} \|x(k_0) - x^\star\|$: the geometric estimate with
    constant $1$ and factor $\rho$. -/)]
theorem globallyExponentiallyStableOn_of_lipschitzOnWith
    (hF : ∀ k x, s.F k x () = T x)
    (hT : LipschitzOnWith ρ T C)
    (hρ : ρ < 1)
    (hTC : MapsTo T C C)
    (hxstar : xstar ∈ C)
    (hfix : IsFixedPt T xstar) :
    s.GloballyExponentiallyStableOn C xstar := by
  have hfield : s.vectorField (fun _ => ()) = fun _ => T := funext₂ fun k x => hF k x
  have hC : ∀ k, MapsTo (s.vectorField (fun _ => ()) k) C C := fun _ => by rw [hfield]; exact hTC
  have hs : s.IsContractingOn (fun _ => ()) C ρ := fun _ => by
    rw [hfield]; exact lipschitzConstant_le_iff.2 hT
  refine ⟨1, one_pos, ρ, ρ.coe_nonneg, hρ, fun k₀ x hx hxk₀ k hk => ?_⟩
  -- the constant trajectory at the fixed point is the trajectory from `x⋆`
  have hconst : s.trajectoryFrom (fun _ => ()) k₀ xstar k = xstar :=
    (IsTrajectoryOn.eq_trajectoryFrom (x := fun _ => xstar)
      (fun _ _ => by rw [hfield]; exact hfix.symm) hk).symm
  have := hs.dist_trajectoryFrom_le hC hxk₀ hxstar hk
  rw [← hx.eq_trajectoryFrom hk, hconst, dist_eq_norm, dist_eq_norm] at this
  simpa [mul_comm] using this

end TimeInvariant

end DiscreteSystem

namespace LipschitzOnWith

variable {E : Type*} [NormedAddCommGroup E] {T : E → E} {C : Set E} {ρ : ℝ≥0} {xstar x x₀ : E}

/-- **The error function is a Lyapunov function**: for `ρ < 1`, the error `‖x - x⋆‖` strictly
decreases along `T` at every `x ∈ C` other than `x⋆`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.17 (ii). -/
@[blueprint "ctds:thm:discrete-main-contractivity:ii:error-lyapunov"
  (title := "The error function is a global Lyapunov function, discrete time")
  (latexEnv := "lemma")
  (statement := /-- Let $T(C) \subseteq C$, let $T$ be strongly contracting with factor
    $\rho < 1$ on $C$, and let $x^\star \in C$ be a fixed point of $T$.  The error function
    $V_{x^\star}(x) = \|x - x^\star\|$ has a globally negative-definite increment relative to $C$:
    \[ \Delta_T V_{x^\star}(x) = V_{x^\star}\bigl(T(x)\bigr) - V_{x^\star}(x) < 0,
      \qquad x \in C \setminus \{x^\star\}. \]
    Together with positive definiteness (\cref{lem:isPositiveDefiniteOn-norm-sub}) and, for
    closed $C$ in a proper space, properness relative to $C$, $V_{x^\star}$ is a global Lyapunov
    function relative to $C$ (\cref{thm:discreteSystem-globallyAsymptoticallyStableOn-of-lyapunov}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.17 (ii). -/)
  (proof := /-- $V_{x^\star}(T(x)) = \|T(x) - T(x^\star)\| \le \rho V_{x^\star}(x)
    < V_{x^\star}(x)$,
    since $V_{x^\star}(x) > 0$ for $x \ne x^\star$. -/)]
theorem norm_apply_sub_lt
    (hT : LipschitzOnWith ρ T C)
    (hρ : ρ < 1)
    (hxstar : xstar ∈ C)
    (hfix : IsFixedPt T xstar)
    (hx : x ∈ C)
    (hne : x ≠ xstar) :
    ‖T x - xstar‖ < ‖x - xstar‖ := by
  calc ‖T x - xstar‖ = dist (T x) (T xstar) := by rw [hfix.eq, dist_eq_norm]
    _ ≤ ρ * dist x xstar := hT.dist_le_mul x hx xstar hxstar
    _ < ‖x - xstar‖ := by
      rw [dist_eq_norm]; exact mul_lt_of_lt_one_left (norm_pos_iff.2 (sub_ne_zero.2 hne)) hρ

/-- **The residual is a Lyapunov function**: for `ρ < 1`, the residual `‖T(x) - x‖` strictly
decreases along `T` at every `x ∈ C` other than the fixed point `x⋆`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.17 (ii). -/
@[blueprint "ctds:thm:discrete-main-contractivity:ii:residual-lyapunov"
  (title := "The residual is a global Lyapunov function, discrete time")
  (latexEnv := "lemma")
  (statement := /-- Let $T(C) \subseteq C$, let $T$ be strongly contracting with factor
    $\rho < 1$ on $C$, and let $x^\star \in C$ be a fixed point of $T$.  The residual
    $V_T(x) = \|T(x) - x\|$ has a globally negative-definite increment relative to $C$:
    \[ \Delta_T V_T(x) = V_T\bigl(T(x)\bigr) - V_T(x) < 0,
      \qquad x \in C \setminus \{x^\star\}. \]
    Together with positive definiteness and properness relative to $C$
    (\cref{ctds:thm:discrete-main-contractivity:iii:positive-definite},
    \cref{ctds:thm:discrete-main-contractivity:iii:proper}), $V_T$ is a global Lyapunov function
    relative to $C$ (\cref{thm:discreteSystem-globallyAsymptoticallyStableOn-of-lyapunov}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.17 (ii). -/)
  (proof := /-- $V_T(T(x)) = \|T(T(x)) - T(x)\| \le \rho V_T(x)$, as $T(x) \in C$, and
    $V_T(x) > 0$ for $x \ne x^\star$: a fixed point $x \ne x^\star$ in $C$ would contradict the
    strict decrease of $V_{x^\star}$
    (\cref{ctds:thm:discrete-main-contractivity:ii:error-lyapunov}). -/)]
theorem norm_apply_apply_sub_apply_lt
    (hT : LipschitzOnWith ρ T C)
    (hρ : ρ < 1)
    (hTC : MapsTo T C C)
    (hxstar : xstar ∈ C)
    (hfix : IsFixedPt T xstar)
    (hx : x ∈ C)
    (hne : x ≠ xstar) :
    ‖T (T x) - T x‖ < ‖T x - x‖ := by
  calc ‖T (T x) - T x‖ = dist (T (T x)) (T x) := (dist_eq_norm _ _).symm
    _ ≤ ρ * dist (T x) x := hT.dist_le_mul (T x) (hTC hx) x hx
    _ < ‖T x - x‖ := by
      rw [dist_eq_norm]
      -- the residual is positive off the fixed point: `x` is not a fixed point
      refine mul_lt_of_lt_one_left (norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)) hρ
      have := norm_apply_sub_lt hT hρ hxstar hfix hx hne
      rw [h] at this
      exact lt_irrefl _ this

/-- **The residual bounds the error from above**: `(1 - ρ) ‖x - x⋆‖ ≤ ‖T(x) - x‖` for `x ∈ C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.17 (iii). -/
@[blueprint "ctds:thm:discrete-main-contractivity:iii:lower"
  (title := "Commensurate canonical functions: lower bound, discrete time")
  (latexEnv := "lemma")
  (statement := /-- Let $T$ be strongly contracting with factor $\rho$ on $C$ and let
    $x^\star \in C$ be a fixed point of $T$.  Then
    \[ (1 - \rho)\, V_{x^\star}(x) \le V_T(x), \qquad x \in C. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.17 (iii). -/)
  (proof := /-- $V_{x^\star}(x) \le \|x - T(x)\| + \|T(x) - T(x^\star)\|
    \le V_T(x) + \rho V_{x^\star}(x)$. -/)]
theorem one_sub_mul_norm_sub_le
    (hT : LipschitzOnWith ρ T C)
    (hxstar : xstar ∈ C)
    (hfix : IsFixedPt T xstar)
    (hx : x ∈ C) :
    (1 - ρ) * ‖x - xstar‖ ≤ ‖T x - x‖ := by
  have h := hT.dist_le_mul x hx xstar hxstar
  rw [hfix.eq, dist_eq_norm, dist_eq_norm] at h
  have := norm_sub_le_norm_sub_add_norm_sub x (T x) xstar
  rw [norm_sub_rev x (T x)] at this
  linarith

/-- **The error bounds the residual**: `‖T(x) - x‖ ≤ (1 + ρ) ‖x - x⋆‖` for `x ∈ C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.17 (iii). -/
@[blueprint "ctds:thm:discrete-main-contractivity:iii:upper"
  (title := "Commensurate canonical functions: upper bound, discrete time")
  (latexEnv := "lemma")
  (statement := /-- Let $T$ be strongly contracting with factor $\rho$ on $C$ and let
    $x^\star \in C$ be a fixed point of $T$.  Then
    \[ V_T(x) \le (1 + \rho)\, V_{x^\star}(x), \qquad x \in C. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.17 (iii). -/)
  (proof := /-- $V_T(x) \le \|T(x) - T(x^\star)\| + \|x^\star - x\|
    \le (1 + \rho) V_{x^\star}(x)$. -/)]
theorem norm_apply_sub_self_le
    (hT : LipschitzOnWith ρ T C)
    (hxstar : xstar ∈ C)
    (hfix : IsFixedPt T xstar)
    (hx : x ∈ C) :
    ‖T x - x‖ ≤ (1 + ρ) * ‖x - xstar‖ := by
  have h := hT.dist_le_mul x hx xstar hxstar
  rw [hfix.eq, dist_eq_norm, dist_eq_norm] at h
  have := norm_sub_le_norm_sub_add_norm_sub (T x) xstar x
  rw [norm_sub_rev xstar x] at this
  linarith

/-- **The residual is positive definite**: for `ρ < 1`, `x ↦ ‖T(x) - x‖` is positive definite on
`C` about the fixed point `x⋆`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.17 (iii). -/
@[blueprint "ctds:thm:discrete-main-contractivity:iii:positive-definite"
  (title := "The residual is positive definite, discrete time")
  (latexEnv := "lemma")
  (statement := /-- Let $T$ be strongly contracting with factor $\rho < 1$ on $C$ and let
    $x^\star \in C$ be a fixed point of $T$.  The residual $V_T(x) = \|T(x) - x\|$ is positive
    definite on $C$ about $x^\star$ (\cref{def:isPositiveDefiniteOn}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.17 (iii). -/)
  (proof := /-- $V_T$ is continuous on $C$, $T$ being Lipschitz there; $V_T(x^\star) = 0$; and
    $V_T(x) \ge (1 - \rho) \|x - x^\star\| > 0$ for $x \ne x^\star$
    (\cref{ctds:thm:discrete-main-contractivity:iii:lower}). -/)]
theorem isPositiveDefiniteOn_norm_apply_sub
    (hT : LipschitzOnWith ρ T C)
    (hρ : ρ < 1)
    (hxstar : xstar ∈ C)
    (hfix : IsFixedPt T xstar) :
    IsPositiveDefiniteOn (fun x => ‖T x - x‖) xstar C := by
  refine ⟨(hT.continuousOn.sub continuousOn_id).norm, by simp [hfix.eq], fun x hx hne => ?_⟩
  exact lt_of_lt_of_le
    (mul_pos (sub_pos.2 (by exact_mod_cast hρ)) (norm_pos_iff.2 (sub_ne_zero.2 hne)))
    (one_sub_mul_norm_sub_le hT hxstar hfix hx)

/-- **The residual is proper**: in a proper space, for `ρ < 1` and `C` closed with a fixed point
`x⋆ ∈ C`, `x ↦ ‖T(x) - x‖` has compact sublevel sets on `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.17 (iii). -/
@[blueprint "ctds:thm:discrete-main-contractivity:iii:proper"
  (title := "The residual is proper, discrete time")
  (latexEnv := "lemma")
  (statement := /-- Let $E$ be proper, $C \subseteq E$ closed, $T$ strongly contracting with
    factor $\rho < 1$ on $C$, and $x^\star \in C$ a fixed point of $T$.  The residual
    $V_T(x) = \|T(x) - x\|$ is proper on $C$ (\cref{ctds:sec:sets+functions:proper}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.17 (iii). -/)
  (proof := /-- The sublevel set $\{x \in C : V_T(x) \le b\}$ is closed, $V_T$ being continuous
    on the closed set $C$, and contained in the closed ball about $x^\star$ of radius
    $b/(1 - \rho)$ (\cref{ctds:thm:discrete-main-contractivity:iii:lower}); closed and bounded
    sets of a proper space are compact. -/)]
theorem hasCompactSublevelsOn_norm_apply_sub [ProperSpace E]
    (hT : LipschitzOnWith ρ T C)
    (hρ : ρ < 1)
    (hC : IsClosed C)
    (hxstar : xstar ∈ C)
    (hfix : IsFixedPt T xstar) :
    HasCompactSublevelsOn (fun x => ‖T x - x‖) C := by
  intro b
  have hρ' : (0 : ℝ) < 1 - ρ := sub_pos.2 (by exact_mod_cast hρ)
  refine Metric.isCompact_of_isClosed_isBounded
    (((hT.continuousOn.sub continuousOn_id).norm).preimage_isClosed_of_isClosed hC isClosed_Iic)
    ((Metric.isBounded_closedBall (x := xstar) (r := b / (1 - ρ))).subset fun x hx => ?_)
  rw [Metric.mem_closedBall, dist_eq_norm, le_div_iff₀ hρ', mul_comm]
  exact (one_sub_mul_norm_sub_le hT hxstar hfix hx.1).trans hx.2

/-- **Finite length**: for `ρ < 1`, the orbit of `x₀ ∈ C` has finite length,
`∑_j ‖T^{j+1}(x₀) - T^j(x₀)‖ < ∞`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 5.18 (i). -/
@[blueprint "ctds:rem:discrete-error-estimates:i:finite-length"
  (title := "Orbits of a strongly contracting map have finite length")
  (latexEnv := "lemma")
  (statement := /-- Let $T(C) \subseteq C$, let $T$ be strongly contracting with factor
    $\rho < 1$ on $C$, and let $x(k) = T^k(x_0)$ with $x_0 \in C$.  Then the orbit has finite
    length: $\sum_{j \ge 0} \|x(j+1) - x(j)\| < +\infty$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~5.18 (i). -/)
  (proof := /-- $\|x(j+1) - x(j)\| = V_T(x(j)) \le \rho^j V_T(x_0)$ (Mathlib's geometric
    bound for the iterates of a Lipschitz map, applied to $T$ restricted to $C$), a summable
    geometric sequence. -/)]
theorem summable_norm_iterate_succ_sub
    (hT : LipschitzOnWith ρ T C)
    (hρ : ρ < 1)
    (hTC : MapsTo T C C)
    (hx₀ : x₀ ∈ C) :
    Summable (fun j => ‖T^[j + 1] x₀ - T^[j] x₀‖) := by
  -- the residual decay, Mathlib's geometric bound for the Lipschitz map `T` restricted to `C`
  have hdecay (j : ℕ) : ‖T^[j + 1] x₀ - T^[j] x₀‖ ≤ ‖T x₀ - x₀‖ * ρ ^ j := by
    have := (hT.mapsToRestrict hTC).dist_iterate_succ_le_geometric ⟨x₀, hx₀⟩ j
    rwa [Subtype.dist_eq, Subtype.dist_eq, hTC.coe_iterate_restrict, hTC.coe_iterate_restrict,
      dist_comm, dist_eq_norm, dist_comm, dist_eq_norm] at this
  have hρ' : (ρ : ℝ) < 1 := by exact_mod_cast hρ
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdecay
    ((summable_geometric_of_lt_one ρ.coe_nonneg hρ').mul_left _)

/-- **Length of the tail of an orbit**: for `ρ < 1` and `x₀ ∈ C`,
`∑_{j ≥ k} ‖T^{j+1}(x₀) - T^j(x₀)‖ ≤ ρ^k / (1 - ρ) ‖T(x₀) - x₀‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 5.18 (i). -/
@[blueprint "ctds:rem:discrete-error-estimates:i"
  (title := "Length of the tail of an orbit of a strongly contracting map")
  (latexEnv := "lemma")
  (statement := /-- Let $T(C) \subseteq C$, let $T$ be strongly contracting with factor
    $\rho < 1$ on $C$, and let $x(k) = T^k(x_0)$ with $x_0 \in C$.  Then, for every
    $k \in \mathbb{N}$,
    \[ \sum_{j \ge k} \|x(j+1) - x(j)\| = \sum_{j \ge k} V_T\bigl(x(j)\bigr)
      \le \frac{\rho^k}{1 - \rho}\, V_T(x_0). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~5.18 (i). -/)
  (proof := /-- Sum the residual decay
    $V_T(x(j)) \le \rho^j V_T(x_0)$ (Mathlib, for $T$ restricted to $C$) over $j \ge k$, a geometric
    series with sum $\rho^k/(1 - \rho)$. -/)]
theorem tsum_norm_iterate_succ_sub_le
    (hT : LipschitzOnWith ρ T C)
    (hρ : ρ < 1)
    (hTC : MapsTo T C C)
    (hx₀ : x₀ ∈ C)
    (k : ℕ) :
    ∑' j, ‖T^[k + j + 1] x₀ - T^[k + j] x₀‖ ≤ ρ ^ k / (1 - ρ) * ‖T x₀ - x₀‖ := by
  -- the residual decay, Mathlib's geometric bound for the Lipschitz map `T` restricted to `C`
  have hdecay (j : ℕ) : ‖T^[j + 1] x₀ - T^[j] x₀‖ ≤ ‖T x₀ - x₀‖ * ρ ^ j := by
    have := (hT.mapsToRestrict hTC).dist_iterate_succ_le_geometric ⟨x₀, hx₀⟩ j
    rwa [Subtype.dist_eq, Subtype.dist_eq, hTC.coe_iterate_restrict, hTC.coe_iterate_restrict,
      dist_comm, dist_eq_norm, dist_comm, dist_eq_norm] at this
  have hρ' : (ρ : ℝ) < 1 := by exact_mod_cast hρ
  have hgeom := (summable_geometric_of_lt_one ρ.coe_nonneg hρ').mul_left (ρ ^ k * ‖T x₀ - x₀‖)
  calc ∑' j, ‖T^[k + j + 1] x₀ - T^[k + j] x₀‖
      ≤ ∑' j, ρ ^ k * ‖T x₀ - x₀‖ * ρ ^ j := by
        refine Summable.tsum_le_tsum (fun j => ?_)
          (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hgeom) hgeom <;>
        · rw [mul_comm _ ‖T x₀ - x₀‖, mul_assoc, ← pow_add]; exact hdecay (k + j)
    _ = ρ ^ k / (1 - ρ) * ‖T x₀ - x₀‖ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one ρ.coe_nonneg hρ']
        field_simp

/-- **An a-priori stopping criterion**: for `0 < ρ < 1` and a tolerance `ε > 0`, the error
`‖T^k(x₀) - x⋆‖` is at most `ε` as soon as
`k ≥ log (‖T(x₀) - x₀‖ / ((1 - ρ) ε)) / log (1 / ρ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 5.18 (ii). -/
@[blueprint "ctds:rem:discrete-error-estimates:ii"
  (title := "An a-priori stopping criterion for a strongly contracting map")
  (latexEnv := "lemma")
  (statement := /-- Let $T(C) \subseteq C$, let $T$ be strongly contracting with factor
    $\rho \in (0, 1)$ on $C$, let $x^\star \in C$ be a fixed point of $T$, and let
    $x(k) = T^k(x_0)$ with $x_0 \in C$.  Given a tolerance $\varepsilon > 0$, the estimate
    $V_{x^\star}(x(k)) \le \varepsilon$ holds for every
    \[ k \ge \frac{1}{\log(1/\rho)} \log \frac{V_T(x_0)}{(1 - \rho)\, \varepsilon}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~5.18 (ii). -/)
  (proof := /-- $T$ is a contraction of $C$ with factor $\rho$, so the a-priori bound of Banach's
    theorem (\cref{ctds:thm:BCT:iii:a-priori}) gives
    $V_{x^\star}(x(k)) \le \rho^k V_T(x_0)/(1 - \rho)$, which is at most $\varepsilon$ when
    $k \log(1/\rho) \ge \log(V_T(x_0)/((1 - \rho)\varepsilon))$.  If $V_T(x_0) = 0$, the bound
    is $0$ and every $k$ works. -/)]
theorem norm_iterate_sub_le_of_log_div_le {ε : ℝ} {k : ℕ}
    (hT : LipschitzOnWith ρ T C)
    (hρ₀ : 0 < ρ)
    (hρ : ρ < 1)
    (hTC : MapsTo T C C)
    (hxstar : xstar ∈ C)
    (hfix : IsFixedPt T xstar)
    (hx₀ : x₀ ∈ C)
    (hε : 0 < ε)
    (hk : Real.log (‖T x₀ - x₀‖ / ((1 - ρ) * ε)) / Real.log (1 / ρ) ≤ k) :
    ‖T^[k] x₀ - xstar‖ ≤ ε := by
  have hρ' : (0 : ℝ) < 1 - ρ := sub_pos.2 (by exact_mod_cast hρ)
  have hρ₀' : (0 : ℝ) < ρ := by exact_mod_cast hρ₀
  -- the a-priori bound of Banach's theorem for `T` restricted to `C`:
  -- `‖x(k) - x⋆‖ ≤ ρ^k / (1 - ρ) V_T(x₀)`
  have hapriori := ContractingWith.banach_apriori (T := hTC.restrict T C C)
    ⟨hρ, hT.mapsToRestrict hTC⟩ (xstar := ⟨xstar, hxstar⟩) (Subtype.ext hfix) ⟨x₀, hx₀⟩ k
  rw [Subtype.dist_eq, Subtype.dist_eq, hTC.coe_iterate_restrict, MapsTo.val_restrict_apply,
    dist_eq_norm, dist_comm, dist_eq_norm] at hapriori
  refine hapriori.trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hρ', mul_comm ε]
  rcases (norm_nonneg (T x₀ - x₀)).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; positivity
  -- `k log(1/ρ) ≥ log(V_T(x₀) / ((1 - ρ) ε))`, so `ρ^{-k} ≥ V_T(x₀) / ((1 - ρ) ε)`
  have hlog : 0 < Real.log (1 / ρ) :=
    Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨hρ₀', by exact_mod_cast hρ⟩)
  rw [div_le_iff₀ hlog, ← Real.log_pow,
    Real.log_le_log_iff (by positivity) (by positivity), div_le_iff₀ (by positivity),
    one_div, inv_pow] at hk
  calc (ρ : ℝ) ^ k * ‖T x₀ - x₀‖ ≤ (ρ : ℝ) ^ k * (((ρ : ℝ) ^ k)⁻¹ * ((1 - ρ) * ε)) := by gcongr
    _ = (1 - ρ) * ε := by field_simp

/-- **Contraction factor zero**: if `T` is `0`-Lipschitz on `C`, it is constant on `C`, and one
iteration from any `x₀ ∈ C` reaches the fixed point `x⋆ ∈ C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 5.18. -/
@[blueprint "ctds:rem:discrete-error-estimates:rho-zero"
  (title := "A map with contraction factor zero reaches its fixed point in one step")
  (latexEnv := "lemma")
  (statement := /-- If $T$ is strongly contracting with factor $\rho = 0$ on $C$ and
    $x^\star \in C$ is a fixed point of $T$, then $T$ is constant on $C$ and $x(1) = T(x_0)
    = x^\star$ for every $x_0 \in C$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~5.18. -/)
  (proof := /-- $\|T(x_0) - x^\star\| = \|T(x_0) - T(x^\star)\| \le 0 \cdot \|x_0 - x^\star\|$. -/)]
theorem apply_eq_of_lipschitzOnWith_zero
    (hT : LipschitzOnWith 0 T C)
    (hxstar : xstar ∈ C)
    (hfix : IsFixedPt T xstar)
    (hx₀ : x₀ ∈ C) :
    T x₀ = xstar := by
  have := hT.dist_le_mul x₀ hx₀ xstar hxstar
  rwa [hfix.eq, NNReal.coe_zero, zero_mul, dist_le_zero] at this

end LipschitzOnWith
