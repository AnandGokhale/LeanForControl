module

public import LeanForControl.Systems.Discrete
public import LeanForControl.Stability.Discrete.ISS
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Architect
import Mathlib.Analysis.ODE.DiscreteGronwall
import LeanForControl.Analysis.Integrals

/-!
# Incremental input-to-state stability of contracting systems

A system whose next-state maps are contractions in the state, uniformly in time and input, and
Lipschitz in the input, uniformly in time and state, responds to a difference of inputs with a
proportional difference of states.

## Discrete time

For `x(k+1) = F(k, x(k), u(k))` with `Lip(F(k, ·, v)) ≤ ρ` and `F(k, x, ·)` `ℓ`-Lipschitz on the
input set `𝒰`, two trajectories `x`, `y` under inputs `ux`, `uy` with values in `𝒰` satisfy:

* `DiscreteSystem.IsTrajectory.dist_succ_le_of_input` — the one-step inequality
  `d(x(k+1), y(k+1)) ≤ ρ d(x(k), y(k)) + ℓ d(ux(k), uy(k))`;
* `DiscreteSystem.IsTrajectory.dist_le_pow_sum_input` — its iterate, a discrete convolution;
* `DiscreteSystem.IsTrajectory.dist_le_pow_sup_input` — the incremental ISS bound with a bound
  `β` on the input difference;
* `DiscreteSystem.IsTrajectory.dist_le_pow_geometric_input`,
  `DiscreteSystem.IsTrajectory.dist_le_pow_geometric_input_resonant` — geometrically decaying
  input differences give geometrically decaying state differences;
* `DiscreteSystem.exponentiallyIncrementallyInputToStateStableWith_of_lipschitzWith` — the
  system is exponentially incrementally input-to-state stable with overshoot `1`, rate `ρ` and
  gain `ℓ / (1 - ρ)`;
* `DiscreteSystem.IsTrajectory.mem_closedBall_of_norm_input_le`,
  `DiscreteSystem.IsTrajectory.tendsto_infDist_closedBall_of_norm_input_le` — about a common
  fixed point of the zero-input maps, the ball of radius `ℓ u_max / (1 - ρ)` is forward invariant
  and globally attractive under inputs bounded by `u_max`;
* `DiscreteSystem.IsTrajectory.eLpNorm_sub_le_input` — the incremental `ℓ^q` gain is at most
  `ℓ / (1 - ρ)`, sequence norms being `eLpNorm · q Measure.count`.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal

namespace DiscreteSystem

/-! ## Discrete time -/

section Metric

variable {E U Y : Type*} [MetricSpace E] [MetricSpace U] {s : DiscreteSystem E U Y} {𝒰 : Set U}
  {ρ ℓ : ℝ≥0} {x y : ℕ → E} {ux uy : ℕ → U}

/-- **Incremental input-to-state stability, one step**: if every map `F(k, ·, v)`, `v ∈ 𝒰`, is
`ρ`-Lipschitz and every map `F(k, x, ·)` is `ℓ`-Lipschitz on `𝒰`, two trajectories under inputs
with values in `𝒰` satisfy `d(x(k+1), y(k+1)) ≤ ρ d(x(k), y(k)) + ℓ d(ux(k), uy(k))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.20. -/
@[blueprint "ctds:thm:discrete-ISS"
  (title := "Incremental input-to-state stability, discrete time")
  (statement := /-- Let $\mathcal{U} \subseteq U$ and consider the discrete-time system
    $x(k+1) = F(k, x(k), u(k))$ (\cref{def:discreteSystem}) with inputs $u : \mathbb{N} \to
    \mathcal{U}$.  Assume that
    \begin{enumerate}
    \item[(D1)] $\operatorname{Lip}\bigl(F(k, \cdot, v)\bigr) \le \rho$ for all
      $k \in \mathbb{N}$ and $v \in \mathcal{U}$;
    \item[(D2)] $d\bigl(F(k, x, v), F(k, x, w)\bigr) \le \ell\, d(v, w)$ for all
      $k \in \mathbb{N}$, all states $x$ and $v, w \in \mathcal{U}$.
    \end{enumerate}
    Then any two trajectories $x$, $y$ (\cref{def:discreteSystem-isTrajectory}) under inputs
    $u_x, u_y : \mathbb{N} \to \mathcal{U}$ satisfy, for all $k \in \mathbb{N}$,
    \[ d\bigl(x(k+1), y(k+1)\bigr) \le \rho\, d\bigl(x(k), y(k)\bigr)
      + \ell\, d\bigl(u_x(k), u_y(k)\bigr). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.20. -/)
  (proof := /-- The triangle inequality through $F(k, y(k), u_x(k))$, then (D1) on the first
    term and (D2) on the second. -/)]
theorem IsTrajectory.dist_succ_le_of_input
    (hρ : ∀ k, ∀ v ∈ 𝒰, LipschitzWith ρ (fun z => s.F k z v))
    (hℓ : ∀ k z, LipschitzOnWith ℓ (fun v => s.F k z v) 𝒰)
    (hux : ∀ k, ux k ∈ 𝒰)
    (huy : ∀ k, uy k ∈ 𝒰)
    (hx : s.IsTrajectory ux x)
    (hy : s.IsTrajectory uy y)
    (k : ℕ) :
    dist (x (k + 1)) (y (k + 1)) ≤ ρ * dist (x k) (y k) + ℓ * dist (ux k) (uy k) := by
  rw [hx k, hy k, vectorField_apply, vectorField_apply]
  calc dist (s.F k (x k) (ux k)) (s.F k (y k) (uy k))
      ≤ dist (s.F k (x k) (ux k)) (s.F k (y k) (ux k)) +
          dist (s.F k (y k) (ux k)) (s.F k (y k) (uy k)) := dist_triangle _ _ _
    _ ≤ ρ * dist (x k) (y k) + ℓ * dist (ux k) (uy k) :=
        add_le_add ((hρ k (ux k) (hux k)).dist_le_mul _ _)
          ((hℓ k (y k)).dist_le_mul _ (hux k) _ (huy k))

/-- **The convolution bound**: under the hypotheses of the one-step inequality,
`d(x(k), y(k)) ≤ ρ^k d(x(0), y(0)) + ℓ ∑_{j<k} ρ^{k-1-j} d(ux(j), uy(j))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 5.21 (i). -/
@[blueprint "ctds:cor:discrete-ISS:i"
  (title := "Input-state stability: convolution bound, discrete time")
  (latexEnv := "corollary")
  (statement := /-- Under the assumptions (D1), (D2) of
    \cref{ctds:thm:discrete-ISS}, any two trajectories $x$, $y$ under inputs
    $u_x, u_y : \mathbb{N} \to \mathcal{U}$ satisfy, for all $k \in \mathbb{N}$,
    \[ d\bigl(x(k), y(k)\bigr) \le \rho^k\, d\bigl(x(0), y(0)\bigr)
      + \ell \sum_{j=0}^{k-1} \rho^{k-1-j}\, d\bigl(u_x(j), u_y(j)\bigr). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~5.21 (i). -/)
  (proof := /-- Iterate the one-step inequality of \cref{ctds:thm:discrete-ISS}, by induction on
    $k$: the discrete Gr\"onwall inequality at the constant rate $\rho$. -/)]
theorem IsTrajectory.dist_le_pow_sum_input
    (hρ : ∀ k, ∀ v ∈ 𝒰, LipschitzWith ρ (fun z => s.F k z v))
    (hℓ : ∀ k z, LipschitzOnWith ℓ (fun v => s.F k z v) 𝒰)
    (hux : ∀ k, ux k ∈ 𝒰)
    (huy : ∀ k, uy k ∈ 𝒰)
    (hx : s.IsTrajectory ux x)
    (hy : s.IsTrajectory uy y)
    (k : ℕ) :
    dist (x k) (y k) ≤ ρ ^ k * dist (x 0) (y 0) +
      ℓ * ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * dist (ux j) (uy j) := by
  -- Mathlib's discrete Grönwall at the constant rate `ρ`, fed by the one-step inequality
  have h := discrete_gronwall_prod_general (u := fun k => dist (x k) (y k)) (c := fun _ => ρ)
    (b := fun k => ℓ * dist (ux k) (uy k)) (n₀ := 0)
    (fun n _ => hx.dist_succ_le_of_input hρ hℓ hux huy hy n) (fun _ _ => ρ.2) (Nat.zero_le k)
  simp only [Finset.prod_const, Nat.card_Ico, ← Finset.range_eq_Ico, Finset.card_range] at h
  refine h.trans_eq ?_
  rw [mul_comm, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [show k - (j + 1) = k - 1 - j by omega]
  ring

/-- **Incremental input-to-state stability**: for `ρ < 1`, if `d(ux(j), uy(j)) ≤ β` for every
`j < k`, then `d(x(k), y(k)) ≤ ρ^k d(x(0), y(0)) + (1 - ρ^k) / (1 - ρ) ℓ β`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 5.21 (ii). -/
@[blueprint "ctds:cor:discrete-ISS:ii"
  (title := "Input-state stability: incremental ISS bound, discrete time")
  (latexEnv := "corollary")
  (statement := /-- Under the assumptions (D1), (D2) of \cref{ctds:thm:discrete-ISS} with
    $\rho < 1$, let $x$, $y$ be trajectories under inputs $u_x, u_y : \mathbb{N} \to \mathcal{U}$,
    and let $d(u_x(j), u_y(j)) \le \beta$ for all $j < k$.  Then
    \[ d\bigl(x(k), y(k)\bigr) \le \rho^k\, d\bigl(x(0), y(0)\bigr)
      + \frac{1 - \rho^k}{1 - \rho}\, \ell\, \beta. \]
    With $\beta = \max_{0 \le j < k} d(u_x(j), u_y(j))$ this is the bound
    $\rho^k d(x(0), y(0)) + \frac{1 - \rho^k}{1 - \rho} \ell
    \max_{0 \le j < k} d(u_x(j), u_y(j))$ for $k \ge 1$: the system is incrementally ISS in this
    sense, and bounded disturbances generate bounded responses.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~5.21 (ii). -/)
  (proof := /-- Bound each input term of \cref{ctds:cor:discrete-ISS:i} by $\beta$ and sum the
    geometric series, $\sum_{j=0}^{k-1} \rho^{k-1-j} = (1 - \rho^k)/(1 - \rho)$. -/)]
theorem IsTrajectory.dist_le_pow_sup_input {β : ℝ} {k : ℕ}
    (hρ : ∀ k, ∀ v ∈ 𝒰, LipschitzWith ρ (fun z => s.F k z v))
    (hℓ : ∀ k z, LipschitzOnWith ℓ (fun v => s.F k z v) 𝒰)
    (hρ_lt : ρ < 1)
    (hux : ∀ k, ux k ∈ 𝒰)
    (huy : ∀ k, uy k ∈ 𝒰)
    (hx : s.IsTrajectory ux x)
    (hy : s.IsTrajectory uy y)
    (hβ : ∀ j < k, dist (ux j) (uy j) ≤ β) :
    dist (x k) (y k) ≤ ρ ^ k * dist (x 0) (y 0) + (1 - ρ ^ k) / (1 - ρ) * ℓ * β := by
  refine (hx.dist_le_pow_sum_input hρ hℓ hux huy hy k).trans (add_le_add le_rfl ?_)
  calc (ℓ : ℝ) * ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * dist (ux j) (uy j)
      ≤ ℓ * ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * β := by
        gcongr with j hj
        exact hβ j (Finset.mem_range.1 hj)
    _ = (1 - ρ ^ k) / (1 - ρ) * ℓ * β := by
        rw [← Finset.sum_mul, Finset.sum_range_reflect (fun j => (ρ : ℝ) ^ j) k,
          geom_sum_eq (by exact_mod_cast hρ_lt.ne) k, ← neg_div_neg_eq, neg_sub, neg_sub]
        ring

/-- **Geometrically decaying disturbances**: if `d(ux(k), uy(k)) ≤ H σ^k` with `σ ≠ ρ`, then
`d(x(k), y(k)) ≤ ρ^k d(x(0), y(0)) + ℓ H (σ^k - ρ^k) / (σ - ρ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 5.21 (iii). -/
@[blueprint "ctds:cor:discrete-ISS:iii"
  (title := "Input-state stability: geometrically decaying disturbances, discrete time")
  (latexEnv := "corollary")
  (statement := /-- Under the assumptions (D1), (D2) of \cref{ctds:thm:discrete-ISS}, let $x$,
    $y$ be trajectories under inputs $u_x, u_y : \mathbb{N} \to \mathcal{U}$ with
    $d(u_x(k), u_y(k)) \le H \sigma^k$ for all $k$, where $\sigma \ne \rho$.  Then, for all
    $k \in \mathbb{N}$,
    \[ d\bigl(x(k), y(k)\bigr) \le \rho^k\, d\bigl(x(0), y(0)\bigr)
      + \ell H\, \frac{\sigma^k - \rho^k}{\sigma - \rho}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~5.21 (iii). -/)
  (proof := /-- Bound each input term of \cref{ctds:cor:discrete-ISS:i} by $H \sigma^j$ and use
    $\sum_{j=0}^{k-1} \rho^{k-1-j} \sigma^j = (\sigma^k - \rho^k)/(\sigma - \rho)$. -/)]
theorem IsTrajectory.dist_le_pow_geometric_input {H σ : ℝ}
    (hρ : ∀ k, ∀ v ∈ 𝒰, LipschitzWith ρ (fun z => s.F k z v))
    (hℓ : ∀ k z, LipschitzOnWith ℓ (fun v => s.F k z v) 𝒰)
    (hux : ∀ k, ux k ∈ 𝒰)
    (huy : ∀ k, uy k ∈ 𝒰)
    (hx : s.IsTrajectory ux x)
    (hy : s.IsTrajectory uy y)
    (hσ : σ ≠ ρ)
    (hu : ∀ k, dist (ux k) (uy k) ≤ H * σ ^ k)
    (k : ℕ) :
    dist (x k) (y k) ≤ ρ ^ k * dist (x 0) (y 0) + ℓ * H * ((σ ^ k - ρ ^ k) / (σ - ρ)) := by
  have hσρ : σ - ρ ≠ 0 := sub_ne_zero.2 hσ
  refine (hx.dist_le_pow_sum_input hρ hℓ hux huy hy k).trans (add_le_add le_rfl ?_)
  calc (ℓ : ℝ) * ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * dist (ux j) (uy j)
      ≤ ℓ * ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * (H * σ ^ j) := by
        gcongr with j
        exact hu j
    _ = ℓ * H * ((σ ^ k - ρ ^ k) / (σ - ρ)) := by
        rw [← geom_sum₂_mul σ (ρ : ℝ) k, mul_div_cancel_right₀ _ hσρ, Finset.mul_sum,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

/-- **Geometrically decaying disturbances, resonant case**: if `d(ux(k), uy(k)) ≤ H ρ^k`, then
`d(x(k), y(k)) ≤ ρ^k d(x(0), y(0)) + ℓ H k ρ^{k-1}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 5.21 (iii). -/
@[blueprint "ctds:cor:discrete-ISS:iii:resonant"
  (title := "Input-state stability: geometric disturbances, resonant case, discrete time")
  (latexEnv := "corollary")
  (statement := /-- Under the assumptions (D1), (D2) of \cref{ctds:thm:discrete-ISS}, let $x$,
    $y$ be trajectories under inputs $u_x, u_y : \mathbb{N} \to \mathcal{U}$ with
    $d(u_x(k), u_y(k)) \le H \rho^k$ for all $k$.  Then, for all $k \in \mathbb{N}$,
    \[ d\bigl(x(k), y(k)\bigr) \le \rho^k\, d\bigl(x(0), y(0)\bigr) + \ell H\, k\, \rho^{k-1}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~5.21 (iii). -/)
  (proof := /-- Bound each input term of \cref{ctds:cor:discrete-ISS:i} by $H \rho^j$; each of
    the $k$ terms of $\sum_{j=0}^{k-1} \rho^{k-1-j} \rho^j$ equals $\rho^{k-1}$. -/)]
theorem IsTrajectory.dist_le_pow_geometric_input_resonant {H : ℝ}
    (hρ : ∀ k, ∀ v ∈ 𝒰, LipschitzWith ρ (fun z => s.F k z v))
    (hℓ : ∀ k z, LipschitzOnWith ℓ (fun v => s.F k z v) 𝒰)
    (hux : ∀ k, ux k ∈ 𝒰)
    (huy : ∀ k, uy k ∈ 𝒰)
    (hx : s.IsTrajectory ux x)
    (hy : s.IsTrajectory uy y)
    (hu : ∀ k, dist (ux k) (uy k) ≤ H * ρ ^ k)
    (k : ℕ) :
    dist (x k) (y k) ≤ ρ ^ k * dist (x 0) (y 0) + ℓ * H * k * ρ ^ (k - 1) := by
  refine (hx.dist_le_pow_sum_input hρ hℓ hux huy hy k).trans (add_le_add le_rfl ?_)
  calc (ℓ : ℝ) * ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * dist (ux j) (uy j)
      ≤ ℓ * ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * (H * ρ ^ j) := by
        gcongr with j
        exact hu j
    _ = ℓ * ∑ j ∈ Finset.range k, H * ρ ^ (k - 1) := by
        refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
        rw [mul_left_comm, ← pow_add,
          Nat.sub_add_cancel (by have := Finset.mem_range.1 hj; omega)]
    _ = ℓ * H * k * ρ ^ (k - 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- **Contracting systems are exponentially incrementally ISS**: under the hypotheses of the
one-step inequality with `ρ < 1`, the system is exponentially incrementally input-to-state stable
on `𝒰` with overshoot `1`, rate `ρ` and gain `ℓ / (1 - ρ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 5.21 (ii). -/
@[blueprint "ctds:cor:discrete-ISS:ii:incremental"
  (title := "Input-state stability: incremental ISS, discrete time")
  (latexEnv := "corollary")
  (statement := /-- Under the assumptions (D1), (D2) of \cref{ctds:thm:discrete-ISS} with
    $\rho < 1$, the system is exponentially incrementally input-to-state stable on $\mathcal{U}$
    with overshoot $1$, rate $\rho$ and gain $\ell / (1 - \rho)$
    (\cref{def:discreteSystem-exponentiallyIncrementallyInputToStateStableWith}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~5.21 (ii). -/)
  (proof := /-- For $j \ge k_0$ the one-step inequality of \cref{ctds:thm:discrete-ISS} holds by
    the same argument, which uses its hypotheses only at time $j$.  Iterating it from $k_0$ as in
    \cref{ctds:cor:discrete-ISS:ii} gives the factor $(1 - \rho^{k - k_0}) / (1 - \rho)$, at most
    $1 / (1 - \rho)$. -/)]
theorem exponentiallyIncrementallyInputToStateStableWith_of_lipschitzWith
    (hρ : ∀ k, ∀ v ∈ 𝒰, LipschitzWith ρ (fun z => s.F k z v))
    (hℓ : ∀ k z, LipschitzOnWith ℓ (fun v => s.F k z v) 𝒰)
    (hρ_lt : ρ < 1) :
    s.ExponentiallyIncrementallyInputToStateStableWith 𝒰 1 ρ (ℓ / (1 - ρ)) := by
  intro k₀ ux uy x y hux huy hx hy k hk M hM hu
  have hρ₁ : (0 : ℝ) < 1 - ρ := sub_pos.2 (by exact_mod_cast hρ_lt)
  -- The one-step inequality at every step `j ∈ [k₀, k)`, with the input term bounded by `ℓ M`.
  have step : ∀ j ∈ Ico k₀ k,
      dist (x (j + 1)) (y (j + 1)) ≤ ρ * dist (x j) (y j) + ℓ * M := by
    intro j hj
    have hj₀ : j ∈ Ici k₀ := hj.1
    rw [hx j hj₀, hy j hj₀, vectorField_apply, vectorField_apply]
    calc dist (s.F j (x j) (ux j)) (s.F j (y j) (uy j))
        ≤ dist (s.F j (x j) (ux j)) (s.F j (y j) (ux j)) +
            dist (s.F j (y j) (ux j)) (s.F j (y j) (uy j)) := dist_triangle _ _ _
      _ ≤ ρ * dist (x j) (y j) + ℓ * dist (ux j) (uy j) :=
          add_le_add ((hρ j (ux j) (hux j hj₀)).dist_le_mul _ _)
            ((hℓ j (y j)).dist_le_mul _ (hux j hj₀) _ (huy j hj₀))
      _ ≤ ρ * dist (x j) (y j) + ℓ * M := by gcongr; exact hu j hj
  -- Iterating: `d(k₀ + n) ≤ ρⁿ d(k₀) + (1 - ρⁿ) (ℓ / (1 - ρ)) M`.
  have iter : ∀ n, k₀ + n ≤ k → dist (x (k₀ + n)) (y (k₀ + n)) ≤
      ρ ^ n * dist (x k₀) (y k₀) + (1 - ρ ^ n) * (ℓ / (1 - ρ) * M) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h := step (k₀ + n) ⟨by omega, by omega⟩
      have hℓ_eq : (ℓ : ℝ) * M = (1 - ρ) * (ℓ / (1 - ρ) * M) := by field_simp
      calc dist (x (k₀ + (n + 1))) (y (k₀ + (n + 1)))
          ≤ ρ * dist (x (k₀ + n)) (y (k₀ + n)) + ℓ * M := h
        _ ≤ ρ * (ρ ^ n * dist (x k₀) (y k₀) + (1 - ρ ^ n) * (ℓ / (1 - ρ) * M)) + ℓ * M := by
            gcongr; exact ih (by omega)
        _ = ρ ^ (n + 1) * dist (x k₀) (y k₀) + (1 - ρ ^ (n + 1)) * (ℓ / (1 - ρ) * M) := by
            rw [hℓ_eq]; ring
  have hk' : k₀ + (k - k₀) = k := Nat.add_sub_cancel' hk
  have h := iter (k - k₀) hk'.le
  rw [hk'] at h
  have hgM : 0 ≤ (ℓ : ℝ) / (1 - ρ) * M := by positivity
  calc dist (x k) (y k)
      ≤ ρ ^ (k - k₀) * dist (x k₀) (y k₀) + (1 - ρ ^ (k - k₀)) * (ℓ / (1 - ρ) * M) := h
    _ ≤ 1 * ρ ^ (k - k₀) * dist (x k₀) (y k₀) + ℓ / (1 - ρ) * M := by
        rw [one_mul]
        exact add_le_add le_rfl
          (mul_le_of_le_one_left hgM (by linarith [pow_nonneg ρ.coe_nonneg (k - k₀)]))

end Metric

section NormedInput

variable {E U Y : Type*} [MetricSpace E] [NormedAddCommGroup U] {s : DiscreteSystem E U Y}
  {𝒰 : Set U} {ρ ℓ : ℝ≥0} {y : ℕ → E} {uy : ℕ → U} {xstar : E} {umax : ℝ}

/-- **Forward invariance of the ball of radius `ℓ u_max / (1 - ρ)`**: if `0 ∈ 𝒰`, the zero-input
maps share the fixed point `x⋆`, and `‖uy(k)‖ ≤ u_max` for all `k`, a trajectory under `uy` that
enters the closed ball about `x⋆` of radius `ℓ u_max / (1 - ρ)` stays in it.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 5.3.3. -/
@[blueprint "ctds:cor:discrete-ISS:ball:invariant"
  (title := "Bounded inputs: a forward invariant ball, discrete time")
  (latexEnv := "corollary")
  (statement := /-- Under the assumptions (D1), (D2) of \cref{ctds:thm:discrete-ISS} with
    $\rho < 1$, suppose $0 \in \mathcal{U}$ and $F(k, x^\star, 0) = x^\star$ for every
    $k \in \mathbb{N}$.  Let $y$ be a trajectory under an input $u_y : \mathbb{N} \to \mathcal{U}$
    with $\|u_y(k)\| \le u_{\max}$ for all $k$.  If $y(k_0)$ lies in the closed ball about
    $x^\star$ of radius $\ell u_{\max}/(1 - \rho)$, then so does $y(k)$ for every $k \ge k_0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~5.3.3. -/)
  (proof := /-- The constant sequence $x^\star$ is a trajectory under the zero input.  By the
    one-step inequality of \cref{ctds:thm:discrete-ISS} with $x = x^\star$, $u_x = 0$, if
    $d(y(k), x^\star) \le r = \ell u_{\max}/(1 - \rho)$ then
    $d(y(k+1), x^\star) \le \rho r + \ell u_{\max} = r$; induct on $k \ge k_0$. -/)]
theorem IsTrajectory.mem_closedBall_of_norm_input_le
    (hρ : ∀ k, ∀ v ∈ 𝒰, LipschitzWith ρ (fun z => s.F k z v))
    (hℓ : ∀ k z, LipschitzOnWith ℓ (fun v => s.F k z v) 𝒰)
    (hρ_lt : ρ < 1)
    (h𝒰 : (0 : U) ∈ 𝒰)
    (hxstar : ∀ k, s.F k xstar 0 = xstar)
    (huy : ∀ k, uy k ∈ 𝒰)
    (humax : ∀ k, ‖uy k‖ ≤ umax)
    (hy : s.IsTrajectory uy y)
    {k₀ k : ℕ}
    (hk : k₀ ≤ k)
    (hy₀ : y k₀ ∈ closedBall xstar (ℓ * umax / (1 - ρ))) :
    y k ∈ closedBall xstar (ℓ * umax / (1 - ρ)) := by
  have h1ρ : (1 - ρ : ℝ) ≠ 0 := (sub_pos.2 (by exact_mod_cast hρ_lt)).ne'
  induction k, hk using Nat.le_induction with
  | base => exact hy₀
  | succ k _ ih =>
    rw [mem_closedBall] at ih ⊢
    -- the one-step inequality against the constant trajectory `x⋆` under the zero input
    calc dist (y (k + 1)) xstar
        ≤ ρ * dist (y k) xstar + ℓ * dist (uy k) 0 :=
          hy.dist_succ_le_of_input (y := fun _ => xstar) (uy := fun _ => 0) hρ hℓ huy
            (fun _ => h𝒰) (fun k => (hxstar k).symm) k
      _ ≤ ρ * (ℓ * umax / (1 - ρ)) + ℓ * umax := by
          rw [dist_zero_right]
          exact add_le_add (mul_le_mul_of_nonneg_left ih ρ.2)
            (mul_le_mul_of_nonneg_left (humax k) ℓ.2)
      _ = ℓ * umax / (1 - ρ) := by
          field_simp
          ring

/-- **Global attractivity of the ball of radius `ℓ u_max / (1 - ρ)`**: under the hypotheses of
`IsTrajectory.mem_closedBall_of_norm_input_le`, every trajectory under `uy` approaches the closed
ball about `x⋆` of radius `ℓ u_max / (1 - ρ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 5.3.3. -/
@[blueprint "ctds:cor:discrete-ISS:ball:attractive"
  (title := "Bounded inputs: a globally attractive ball, discrete time")
  (latexEnv := "corollary")
  (statement := /-- Under the assumptions of \cref{ctds:cor:discrete-ISS:ball:invariant}, every
    trajectory $y$ under $u_y$ approaches the closed ball $B$ about $x^\star$ of radius
    $\ell u_{\max}/(1 - \rho)$:
    \[ \lim_{k \to +\infty} \operatorname{dist}\bigl(y(k), B\bigr) = 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~5.3.3. -/)
  (proof := /-- Let $w$ be the trajectory from $w(0) = x^\star$ under the same input $u_y$.  It
    stays in $B$ (\cref{ctds:cor:discrete-ISS:ball:invariant}), and, with equal inputs, the
    incremental bound \cref{ctds:cor:discrete-ISS:i} gives
    $d(y(k), w(k)) \le \rho^k d(y(0), x^\star)$.  So the distance from $y(k)$ to $B$ is at most
    $\rho^k d(y(0), x^\star) \to 0$. -/)]
theorem IsTrajectory.tendsto_infDist_closedBall_of_norm_input_le
    (hρ : ∀ k, ∀ v ∈ 𝒰, LipschitzWith ρ (fun z => s.F k z v))
    (hℓ : ∀ k z, LipschitzOnWith ℓ (fun v => s.F k z v) 𝒰)
    (hρ_lt : ρ < 1)
    (h𝒰 : (0 : U) ∈ 𝒰)
    (hxstar : ∀ k, s.F k xstar 0 = xstar)
    (huy : ∀ k, uy k ∈ 𝒰)
    (humax : ∀ k, ‖uy k‖ ≤ umax)
    (hy : s.IsTrajectory uy y) :
    Tendsto (fun k => infDist (y k) (closedBall xstar (ℓ * umax / (1 - ρ)))) atTop (𝓝 0) := by
  -- `w` is the trajectory from `x⋆` under the same input
  obtain ⟨w, hw, hw₀⟩ := s.exists_isTrajectoryOn uy 0 xstar
  replace hw : s.IsTrajectory uy w := fun k => hw k (Set.mem_Ici.2 k.zero_le)
  have hr : 0 ≤ ℓ * umax / (1 - ρ) := div_nonneg
    (mul_nonneg ℓ.2 ((norm_nonneg _).trans (humax 0))) (sub_nonneg.2 (by exact_mod_cast hρ_lt.le))
  refine squeeze_zero (fun k => infDist_nonneg) (fun k => ?_) (by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ρ.2 (by exact_mod_cast hρ_lt)).mul_const
      (dist (y 0) xstar))
  calc infDist (y k) (closedBall xstar (ℓ * umax / (1 - ρ)))
      ≤ dist (y k) (w k) := infDist_le_dist_of_mem
        (hw.mem_closedBall_of_norm_input_le hρ hℓ hρ_lt h𝒰 hxstar huy humax k.zero_le
          (by rw [hw₀]; exact mem_closedBall_self hr))
    _ ≤ ρ ^ k * dist (y 0) (w 0) +
        ℓ * ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * dist (uy j) (uy j) :=
        hy.dist_le_pow_sum_input hρ hℓ huy huy hw k
    _ = ρ ^ k * dist (y 0) xstar := by simp [hw₀]

end NormedInput

section Normed

variable {E U Y : Type*} [NormedAddCommGroup E] [NormedAddCommGroup U] {s : DiscreteSystem E U Y}
  {𝒰 : Set U} {ρ ℓ : ℝ≥0} {x y : ℕ → E} {ux uy : ℕ → U}

/-- **Incremental `ℓ^q` gain**: for `ρ < 1` and `q ∈ [1, ∞]`, two trajectories with
`x(0) = y(0)` satisfy `‖x - y‖_q ≤ ℓ / (1 - ρ) ‖ux - uy‖_q`, the sequence norms being the
`L^q` norms for the counting measure on `ℕ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 5.22 (iv). -/
@[blueprint "ctds:cor:discrete-ISS-II"
  (title := "Input-state stability: incremental gain, discrete time")
  (latexEnv := "corollary")
  (statement := /-- For a sequence $z$ in a normed space and $q \in [1, +\infty]$, let
    $\|z(\cdot)\|_{\cdot,q} = \bigl(\sum_{k=0}^{+\infty} \|z(k)\|^q\bigr)^{1/q}$ for $q < \infty$
    and $\|z(\cdot)\|_{\cdot,\infty} = \sup_{k \ge 0} \|z(k)\|$, with value $+\infty$ allowed: the
    $L^q$ norm for the counting measure on $\mathbb{N}$.  Under the assumptions (D1), (D2) of
    \cref{ctds:thm:discrete-ISS} with $\rho < 1$, two trajectories $x$, $y$ under inputs
    $u_x, u_y : \mathbb{N} \to \mathcal{U}$ with $x(0) = y(0)$ satisfy
    \[ \|x(\cdot) - y(\cdot)\|_{\cdot,q}
      \le \frac{\ell}{1 - \rho}\, \|u_x(\cdot) - u_y(\cdot)\|_{\cdot,q}: \]
    the incremental $\ell^q$ gain is at most $\ell/(1 - \rho)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~5.22 (iv). -/)
  (proof := /-- With $x(0) = y(0)$, the convolution bound \cref{ctds:cor:discrete-ISS:i} reads
    $\|x(k) - y(k)\| \le \sum_{j=0}^{k} h(k - j) \|u_x(j) - u_y(j)\|$ with the kernel $h(0) = 0$,
    $h(m) = \ell \rho^{m-1}$ for $m \ge 1$, whose $\ell^1$ norm is $\ell/(1 - \rho)$.  Young's
    inequality for an integrable kernel (\cref{lem:eLpNorm-convolution-nat-le}) and monotonicity
    of the $L^q$ norm give the claim. -/)]
theorem IsTrajectory.eLpNorm_sub_le_input {q : ℝ≥0∞}
    (hρ : ∀ k, ∀ v ∈ 𝒰, LipschitzWith ρ (fun z => s.F k z v))
    (hℓ : ∀ k z, LipschitzOnWith ℓ (fun v => s.F k z v) 𝒰)
    (hρ_lt : ρ < 1)
    (hux : ∀ k, ux k ∈ 𝒰)
    (huy : ∀ k, uy k ∈ 𝒰)
    (hx : s.IsTrajectory ux x)
    (hy : s.IsTrajectory uy y)
    (h₀ : x 0 = y 0)
    (hq : 1 ≤ q) :
    eLpNorm (fun k => x k - y k) q Measure.count ≤
      (ℓ / (1 - ρ) : ℝ≥0) * eLpNorm (fun k => ux k - uy k) q Measure.count := by
  -- the shifted kernel `h(0) = 0`, `h(m) = ℓ ρ^(m-1)`, which makes the bound a convolution
  let h : ℕ → ℝ := fun m => if m = 0 then 0 else ℓ * ρ ^ (m - 1)
  have hconv : ∀ k, ‖x k - y k‖ ≤ ∑ j ∈ Finset.range (k + 1), h (k - j) * ‖ux j - uy j‖ := by
    intro k
    have hk := hx.dist_le_pow_sum_input hρ hℓ hux huy hy k
    simp only [dist_eq_norm, h₀, sub_self, norm_zero, mul_zero, zero_add, Finset.mul_sum] at hk
    rw [Finset.sum_range_succ, Nat.sub_self]
    simp only [h, ↓reduceIte, zero_mul, add_zero]
    refine hk.trans_eq (Finset.sum_congr rfl fun j hj => ?_)
    have hj := Finset.mem_range.1 hj
    simp only [show k - j ≠ 0 by omega, ↓reduceIte, show k - j - 1 = k - 1 - j by omega]
    ring
  have hh : eLpNorm h 1 Measure.count = (ℓ / (1 - ρ) : ℝ≥0) := by
    have hterm : ∀ n : ℕ, ‖(ℓ : ℝ) * ρ ^ n‖ₑ = (ℓ : ℝ≥0∞) * (ρ : ℝ≥0∞) ^ n := fun n => by
      rw [Real.eNorm_of_nonneg (by positivity), ← NNReal.coe_pow, ← NNReal.coe_mul,
        ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul, ENNReal.coe_pow]
    rw [eLpNorm_one_eq_lintegral_eNorm .of_discrete, lintegral_count,
      tsum_eq_zero_add' CompleteLattice.summable]
    simp only [h, ↓reduceIte, eNorm_zero, zero_add, Nat.add_one_ne_zero, Nat.add_sub_cancel,
      hterm]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.coe_div (tsub_pos_of_lt hρ_lt).ne',
      ENNReal.coe_sub, ENNReal.coe_one, div_eq_mul_inv]
  calc eLpNorm (fun k => x k - y k) q Measure.count
      ≤ eLpNorm (fun k => ∑ j ∈ Finset.range (k + 1), h (k - j) * ‖ux j - uy j‖) q
          Measure.count := eLpNorm_mono_real .of_discrete hconv
    _ ≤ eLpNorm h 1 Measure.count * eLpNorm (fun j => ‖ux j - uy j‖) q Measure.count :=
        eLpNorm_convolution_nat_le hq
    _ = (ℓ / (1 - ρ) : ℝ≥0) * eLpNorm (fun k => ux k - uy k) q Measure.count := by
        rw [hh, eLpNorm_norm _ .of_discrete]

end Normed

end DiscreteSystem
