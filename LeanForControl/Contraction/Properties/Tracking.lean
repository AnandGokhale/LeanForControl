module

public import LeanForControl.Systems.Discrete
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Defs
public import Architect
import LeanForControl.ODEs.GronwallBellman
import LeanForControl.Analysis.FixedPoint
import Mathlib.Analysis.ODE.DiscreteGronwall

/-!
# Tracking of a moving equilibrium by a contracting system

When the parameter of a strongly contracting system varies, its equilibrium (its fixed point, in
discrete time) moves; the solutions track the moving equilibrium, with an error bounded by the
rate of change of the parameter.

## Discrete time

For the time-invariant iteration `x(k+1) = T(x(k), u(k))`, with every `T(·, v)`, `v ∈ 𝒰`, a
`ρ`-contraction with fixed point `x⋆(v)`, and a parameter sequence `u` with values in `𝒰`
(`Δu(k) = u(k+1) - u(k)`):

* `DiscreteSystem.IsTrajectory.dist_fixedPoint_succ_le`,
  `DiscreteSystem.IsTrajectory.dist_fixedPoint_le_pow_sum`,
  `DiscreteSystem.IsTrajectory.limsup_dist_fixedPoint_le` — if the fixed-point map is
  `L⋆`-Lipschitz on `𝒰`, the tracking error `d(x(k), x⋆(u(k)))` obeys the recursion
  `e(k+1) ≤ ρ e(k) + L⋆ ‖Δu(k)‖`, its convolution bound, and the asymptotic bound
  `limsup e ≤ L⋆ / (1 - ρ) limsup ‖Δu‖`;
* `DiscreteSystem.IsTrajectory.dist_residual_le_pow_sum`,
  `DiscreteSystem.IsTrajectory.limsup_dist_residual_le` — if `T(x, ·)` is `ℓ`-Lipschitz on `𝒰`,
  the residual `d(T(x(k), u(k)), x(k))` obeys the convolution bound with `ℓ` and the asymptotic
  bound `limsup ≤ ℓ / (1 - ρ) limsup ‖Δu‖`.

The fixed-point map is then `ℓ / (1 - ρ)`-Lipschitz on `𝒰` by the Parametrized Contraction
Theorem (`parametrized_contraction_lipschitzWith`), so `L⋆ = ℓ / (1 - ρ)` is always available.
-/

@[expose] public section

open Set Filter

open scoped NNReal

namespace DiscreteSystem

/-! ## Discrete time -/

variable {E U Y : Type*} [MetricSpace E] [MetricSpace U] {s : DiscreteSystem E U Y}
  {T : E → U → E} {𝒰 : Set U} {xstar : U → E} {ρ : ℝ≥0} {u : ℕ → U} {x : ℕ → E}

/-- **The tracking recursion**: for the iteration `x(k+1) = T(x(k), u(k))` with `T(·, v)`
`ρ`-Lipschitz and fixing `x⋆(v)` for `v ∈ 𝒰`, and the fixed-point map `L⋆`-Lipschitz on `𝒰`,
`d(x(k+1), x⋆(u(k+1))) ≤ ρ d(x(k), x⋆(u(k))) + L⋆ d(u(k+1), u(k))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.24 (ii). -/
@[blueprint "ctds:thm:discrete-tracking:ii:recursion"
  (title := "Fixed-point tracking: the tracking recursion")
  (statement := /-- Consider the iteration $x(k+1) = T(x(k), u(k))$ with parameter sequence
    $u : \mathbb{N} \to \mathcal{U}$, where, for each $v \in \mathcal{U}$, $T(\cdot, v)$ is
    $\rho$-Lipschitz with fixed point $x^\star(v)$, and let the fixed-point map $x^\star$ be
    Lipschitz on $\mathcal{U}$ with constant $L^\star$.  Each trajectory $x$
    (\cref{def:discreteSystem-isTrajectory}) satisfies, for all $k \in \mathbb{N}$,
    \[ d\bigl(x(k+1), x^\star(u(k+1))\bigr) \le \rho\, d\bigl(x(k), x^\star(u(k))\bigr)
      + L^\star\, d\bigl(u(k+1), u(k)\bigr). \]
    If moreover $T(x, \cdot)$ is $\ell$-Lipschitz on $\mathcal{U}$ for every $x$ and $\rho < 1$,
    the Parametrized Contraction Theorem (\cref{ctds:thm:parametrized-contraction:ii}) gives
    $L^\star = \ell/(1 - \rho)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.24 (ii). -/)
  (proof := /-- With $e(k) = d(x(k), x^\star(u(k)))$ and the fixed point condition
    $x^\star(u(k)) = T(x^\star(u(k)), u(k))$,
    $e(k+1) \le d(T(x(k), u(k)), T(x^\star(u(k)), u(k))) + d(x^\star(u(k)), x^\star(u(k+1)))
    \le \rho\, e(k) + L^\star d(u(k+1), u(k))$. -/)]
theorem IsTrajectory.dist_fixedPoint_succ_le {Lstar : ℝ≥0}
    (hF : ∀ k z v, s.F k z v = T z v)
    (hρ : ∀ v ∈ 𝒰, LipschitzWith ρ (fun z => T z v))
    (hxstar : ∀ v ∈ 𝒰, T (xstar v) v = xstar v)
    (hLstar : LipschitzOnWith Lstar xstar 𝒰)
    (hu : ∀ k, u k ∈ 𝒰)
    (hx : s.IsTrajectory u x)
    (k : ℕ) :
    dist (x (k + 1)) (xstar (u (k + 1))) ≤
      ρ * dist (x k) (xstar (u k)) + Lstar * dist (u (k + 1)) (u k) := by
  rw [hx k, vectorField_apply, hF]
  calc dist (T (x k) (u k)) (xstar (u (k + 1)))
      ≤ dist (T (x k) (u k)) (T (xstar (u k)) (u k)) + dist (xstar (u k)) (xstar (u (k + 1))) := by
        rw [hxstar (u k) (hu k)]
        exact dist_triangle _ _ _
    _ ≤ ρ * dist (x k) (xstar (u k)) + Lstar * dist (u (k + 1)) (u k) := by
        rw [dist_comm (u (k + 1))]
        exact add_le_add ((hρ (u k) (hu k)).dist_le_mul _ _)
          (hLstar.dist_le_mul _ (hu k) _ (hu (k + 1)))

/-- **The tracking error bound**: under the hypotheses of the tracking recursion,
`d(x(k), x⋆(u(k))) ≤ ρ^k d(x(0), x⋆(u(0))) + L⋆ ∑_{j<k} ρ^{k-1-j} d(u(j+1), u(j))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.24 (ii). -/
@[blueprint "ctds:thm:discrete-tracking:ii:sum"
  (title := "Fixed-point tracking: the tracking error bound")
  (statement := /-- Under the assumptions of \cref{ctds:thm:discrete-tracking:ii:recursion},
    each trajectory $x$ satisfies, for all $k \in \mathbb{N}$,
    \[ d\bigl(x(k), x^\star(u(k))\bigr) \le \rho^k\, d\bigl(x(0), x^\star(u(0))\bigr)
      + L^\star \sum_{j=0}^{k-1} \rho^{k-1-j}\, d\bigl(u(j+1), u(j)\bigr). \]
    With $L^\star = \ell/(1 - \rho)$ this is the bound with the factor $\ell/(1 - \rho)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.24 (ii). -/)
  (proof := /-- Iterate the recursion \cref{ctds:thm:discrete-tracking:ii:recursion}: the
    discrete Gr\"onwall inequality at the constant rate $\rho$. -/)]
theorem IsTrajectory.dist_fixedPoint_le_pow_sum {Lstar : ℝ≥0}
    (hF : ∀ k z v, s.F k z v = T z v)
    (hρ : ∀ v ∈ 𝒰, LipschitzWith ρ (fun z => T z v))
    (hxstar : ∀ v ∈ 𝒰, T (xstar v) v = xstar v)
    (hLstar : LipschitzOnWith Lstar xstar 𝒰)
    (hu : ∀ k, u k ∈ 𝒰)
    (hx : s.IsTrajectory u x)
    (k : ℕ) :
    dist (x k) (xstar (u k)) ≤ ρ ^ k * dist (x 0) (xstar (u 0)) +
      Lstar * ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * dist (u (j + 1)) (u j) := by
  -- Mathlib's discrete Grönwall at the constant rate `ρ`, fed by the tracking recursion
  have h := discrete_gronwall_prod_general (u := fun k => dist (x k) (xstar (u k)))
    (c := fun _ => ρ) (b := fun k => Lstar * dist (u (k + 1)) (u k)) (n₀ := 0)
    (fun n _ => hx.dist_fixedPoint_succ_le hF hρ hxstar hLstar hu n) (fun _ _ => ρ.2)
    (Nat.zero_le k)
  simp only [Finset.prod_const, Nat.card_Ico, ← Finset.range_eq_Ico, Finset.card_range] at h
  refine h.trans_eq ?_
  rw [mul_comm, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [show k - (j + 1) = k - 1 - j by omega]
  ring

/-- **The asymptotic tracking error**: under the hypotheses of the tracking recursion, with
`ρ < 1` and `d(u(k+1), u(k))` bounded,
`limsup d(x(k), x⋆(u(k))) ≤ L⋆ / (1 - ρ) limsup d(u(k+1), u(k))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.24 (ii). -/
@[blueprint "ctds:thm:discrete-tracking:ii:limsup"
  (title := "Fixed-point tracking: the asymptotic tracking error")
  (statement := /-- Under the assumptions of \cref{ctds:thm:discrete-tracking:ii:recursion}, with
    $\rho < 1$ and $d(u(k+1), u(k))$ bounded above, each trajectory $x$ satisfies
    \[ \limsup_{k \to +\infty} d\bigl(x(k), x^\star(u(k))\bigr) \le \frac{L^\star}{1 - \rho}
      \limsup_{k \to +\infty} d\bigl(u(k+1), u(k)\bigr). \]
    With $L^\star = \ell/(1 - \rho)$ this is the bound with the factor $\ell/(1 - \rho)^2$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.24 (ii). -/)
  (proof := /-- The recursion \cref{ctds:thm:discrete-tracking:ii:recursion} with forcing
    $L^\star d(u(k+1), u(k))$ and the asymptotic bound for a contracting scalar recursion
    (\cref{ctds:rem:discrete-time-bounds-sequences:limsup}). -/)]
theorem IsTrajectory.limsup_dist_fixedPoint_le {Lstar : ℝ≥0}
    (hF : ∀ k z v, s.F k z v = T z v)
    (hρ : ∀ v ∈ 𝒰, LipschitzWith ρ (fun z => T z v))
    (hρ_lt : ρ < 1)
    (hxstar : ∀ v ∈ 𝒰, T (xstar v) v = xstar v)
    (hLstar : LipschitzOnWith Lstar xstar 𝒰)
    (hu : ∀ k, u k ∈ 𝒰)
    (hΔu : IsBoundedUnder (· ≤ ·) atTop (fun k => dist (u (k + 1)) (u k)))
    (hx : s.IsTrajectory u x) :
    limsup (fun k => dist (x k) (xstar (u k))) atTop ≤
      Lstar / (1 - ρ) * limsup (fun k => dist (u (k + 1)) (u k)) atTop := by
  -- multiplication by `L⋆` commutes with `limsup`
  have hmono : Monotone fun t : ℝ => Lstar * t := fun _ _ h =>
    mul_le_mul_of_nonneg_left h Lstar.coe_nonneg
  have hmap : (Lstar : ℝ) * limsup (fun k => dist (u (k + 1)) (u k)) atTop =
      limsup (fun k => Lstar * dist (u (k + 1)) (u k)) atTop :=
    hmono.map_limsup_of_continuousAt _ (continuous_const_mul _).continuousAt hΔu
      (isCoboundedUnder_le_of_le atTop fun _ => dist_nonneg)
  calc limsup (fun k => dist (x k) (xstar (u k))) atTop
      ≤ limsup (fun k => Lstar * dist (u (k + 1)) (u k)) atTop / (1 - ρ) :=
        discrete_gronwall_limsup (fun _ => dist_nonneg)
          (fun _ => mul_nonneg Lstar.coe_nonneg dist_nonneg) (hmono.isBoundedUnder_le_comp hΔu)
          ⟨ρ.coe_nonneg, by exact_mod_cast hρ_lt⟩
          (hx.dist_fixedPoint_succ_le hF hρ hxstar hLstar hu)
    _ = Lstar / (1 - ρ) * limsup (fun k => dist (u (k + 1)) (u k)) atTop := by
        rw [← hmap]
        ring

/-- **The residual bound**: for the iteration `x(k+1) = T(x(k), u(k))` with `T(·, v)`
`ρ`-Lipschitz for `v ∈ 𝒰` and `T(z, ·)` `ℓ`-Lipschitz on `𝒰`, the residual satisfies
`d(T(x(k), u(k)), x(k)) ≤ ρ^k d(T(x(0), u(0)), x(0)) + ℓ ∑_{j<k} ρ^{k-1-j} d(u(j+1), u(j))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.24 (iii). -/
@[blueprint "ctds:thm:discrete-tracking:iii:sum"
  (title := "Fixed-point tracking: the residual bound")
  (statement := /-- Consider the iteration $x(k+1) = T(x(k), u(k))$ with parameter sequence
    $u : \mathbb{N} \to \mathcal{U}$, where $T(\cdot, v)$ is $\rho$-Lipschitz for every
    $v \in \mathcal{U}$ and $T(z, \cdot)$ is $\ell$-Lipschitz on $\mathcal{U}$ for every state
    $z$.  Each trajectory $x$ (\cref{def:discreteSystem-isTrajectory}) satisfies, for all
    $k \in \mathbb{N}$,
    \[ d\bigl(T(x(k), u(k)), x(k)\bigr) \le \rho^k\, d\bigl(T(x(0), u(0)), x(0)\bigr)
      + \ell \sum_{j=0}^{k-1} \rho^{k-1-j}\, d\bigl(u(j+1), u(j)\bigr). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.24 (iii). -/)
  (proof := /-- With the residual $v(k) = d(T(x(k), u(k)), x(k)) = d(x(k+1), x(k))$,
    $v(k+1) \le d(T(x(k+1), u(k+1)), T(x(k+1), u(k))) + d(T(x(k+1), u(k)), T(x(k), u(k)))
    \le \ell\, d(u(k+1), u(k)) + \rho\, v(k)$; iterate (the discrete Gr\"onwall inequality at
    the constant rate $\rho$). -/)]
theorem IsTrajectory.dist_residual_le_pow_sum {ℓ : ℝ≥0}
    (hF : ∀ k z v, s.F k z v = T z v)
    (hρ : ∀ v ∈ 𝒰, LipschitzWith ρ (fun z => T z v))
    (hℓ : ∀ z, LipschitzOnWith ℓ (T z) 𝒰)
    (hu : ∀ k, u k ∈ 𝒰)
    (hx : s.IsTrajectory u x)
    (k : ℕ) :
    dist (T (x k) (u k)) (x k) ≤ ρ ^ k * dist (T (x 0) (u 0)) (x 0) +
      ℓ * ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * dist (u (j + 1)) (u j) := by
  have hxT : ∀ n, x (n + 1) = T (x n) (u n) := fun n => by rw [hx n, vectorField_apply, hF]
  -- the residual recursion `v(n+1) ≤ ρ v(n) + ℓ d(u(n+1), u(n))`
  have hstep : ∀ n, dist (T (x (n + 1)) (u (n + 1))) (x (n + 1)) ≤
      ρ * dist (T (x n) (u n)) (x n) + ℓ * dist (u (n + 1)) (u n) := fun n => by
    calc dist (T (x (n + 1)) (u (n + 1))) (x (n + 1))
        ≤ dist (T (x (n + 1)) (u (n + 1))) (T (x (n + 1)) (u n)) +
            dist (T (x (n + 1)) (u n)) (T (x n) (u n)) := by
          rw [← hxT n]
          exact dist_triangle _ _ _
      _ ≤ ℓ * dist (u (n + 1)) (u n) + ρ * dist (x (n + 1)) (x n) :=
          add_le_add ((hℓ _).dist_le_mul _ (hu _) _ (hu _)) ((hρ _ (hu n)).dist_le_mul _ _)
      _ = ρ * dist (T (x n) (u n)) (x n) + ℓ * dist (u (n + 1)) (u n) := by
          rw [hxT n]
          ring
  -- Mathlib's discrete Grönwall at the constant rate `ρ`
  have h := discrete_gronwall_prod_general (u := fun k => dist (T (x k) (u k)) (x k))
    (c := fun _ => ρ) (b := fun k => ℓ * dist (u (k + 1)) (u k)) (n₀ := 0)
    (fun n _ => hstep n) (fun _ _ => ρ.2) (Nat.zero_le k)
  simp only [Finset.prod_const, Nat.card_Ico, ← Finset.range_eq_Ico, Finset.card_range] at h
  refine h.trans_eq ?_
  rw [mul_comm, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [show k - (j + 1) = k - 1 - j by omega]
  ring

/-- **The asymptotic residual**: under the hypotheses of the residual bound, with `ρ < 1` and
`d(u(k+1), u(k))` bounded,
`limsup d(T(x(k), u(k)), x(k)) ≤ ℓ / (1 - ρ) limsup d(u(k+1), u(k))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.24 (iii). -/
@[blueprint "ctds:thm:discrete-tracking:iii:limsup"
  (title := "Fixed-point tracking: the asymptotic residual")
  (statement := /-- Under the assumptions of \cref{ctds:thm:discrete-tracking:iii:sum}, with
    $\rho < 1$ and $d(u(k+1), u(k))$ bounded above, each trajectory $x$ satisfies
    \[ \limsup_{k \to +\infty} d\bigl(T(x(k), u(k)), x(k)\bigr) \le \frac{\ell}{1 - \rho}
      \limsup_{k \to +\infty} d\bigl(u(k+1), u(k)\bigr). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.24 (iii). -/)
  (proof := /-- The residual recursion of \cref{ctds:thm:discrete-tracking:iii:sum} with forcing
    $\ell\, d(u(k+1), u(k))$ and the asymptotic bound for a contracting scalar recursion
    (\cref{ctds:rem:discrete-time-bounds-sequences:limsup}). -/)]
theorem IsTrajectory.limsup_dist_residual_le {ℓ : ℝ≥0}
    (hF : ∀ k z v, s.F k z v = T z v)
    (hρ : ∀ v ∈ 𝒰, LipschitzWith ρ (fun z => T z v))
    (hρ_lt : ρ < 1)
    (hℓ : ∀ z, LipschitzOnWith ℓ (T z) 𝒰)
    (hu : ∀ k, u k ∈ 𝒰)
    (hΔu : IsBoundedUnder (· ≤ ·) atTop (fun k => dist (u (k + 1)) (u k)))
    (hx : s.IsTrajectory u x) :
    limsup (fun k => dist (T (x k) (u k)) (x k)) atTop ≤
      ℓ / (1 - ρ) * limsup (fun k => dist (u (k + 1)) (u k)) atTop := by
  -- the residual recursion: the residual bound over one step, from time `n`
  have hstep : ∀ n, dist (T (x (n + 1)) (u (n + 1))) (x (n + 1)) ≤
      ρ * dist (T (x n) (u n)) (x n) + ℓ * dist (u (n + 1)) (u n) := fun n => by
    have h := IsTrajectory.dist_residual_le_pow_sum (s := s) (x := fun k => x (k + n))
      (u := fun k => u (k + n)) hF hρ hℓ (fun k => hu (k + n))
      (fun k => by
        change x (k + 1 + n) = s.F k (x (k + n)) (u (k + n))
        rw [hF, add_right_comm, hx, vectorField_apply, hF]) 1
    simpa [add_comm 1 n] using h
  -- multiplication by `ℓ` commutes with `limsup`
  have hmono : Monotone fun t : ℝ => ℓ * t := fun _ _ h =>
    mul_le_mul_of_nonneg_left h ℓ.coe_nonneg
  have hmap : (ℓ : ℝ) * limsup (fun k => dist (u (k + 1)) (u k)) atTop =
      limsup (fun k => ℓ * dist (u (k + 1)) (u k)) atTop :=
    hmono.map_limsup_of_continuousAt _ (continuous_const_mul _).continuousAt hΔu
      (isCoboundedUnder_le_of_le atTop fun _ => dist_nonneg)
  calc limsup (fun k => dist (T (x k) (u k)) (x k)) atTop
      ≤ limsup (fun k => ℓ * dist (u (k + 1)) (u k)) atTop / (1 - ρ) :=
        discrete_gronwall_limsup (fun _ => dist_nonneg)
          (fun _ => mul_nonneg ℓ.coe_nonneg dist_nonneg) (hmono.isBoundedUnder_le_comp hΔu)
          ⟨ρ.coe_nonneg, by exact_mod_cast hρ_lt⟩ hstep
    _ = ℓ / (1 - ρ) * limsup (fun k => dist (u (k + 1)) (u k)) atTop := by
        rw [← hmap]
        ring

end DiscreteSystem
