/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Architect
public import LeanForControl.Analysis.Lipschitz
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Fixed points

Banach's contraction theorem is Mathlib's `ContractingWith` API (`ContractingWith.fixedPoint`,
`fixedPoint_unique`, `tendsto_iterate_fixedPoint`, `apriori_dist_iterate_fixedPoint_le`,
`fixedPoint_lipschitz_in_map`, `exists_fixedPoint'`).  This file adds what Mathlib lacks:

* `PseudocontractingWith` — contraction towards a given fixed point;

and theorems built on these and Mathlib: Banach's theorem with its error estimates, parametrized
and local contractions, strict contractions on compact spaces, pseudocontractions and the
incremental small gain theorem.  Picard iterates are `T^[k] x₀`.
-/

@[expose] public section

open Set Filter Topology Metric Function
open scoped NNReal ENNReal Pointwise Lipschitz

/-! ## Banach's contraction theorem -/

namespace ContractingWith

variable {X : Type*} [MetricSpace X] {T : X → X} {ℓ : ℝ≥0}

/-- **Banach Contraction Theorem**, existence and uniqueness: a contraction of a nonempty complete
metric space has exactly one fixed point.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 1.8(i). -/
@[blueprint "ctds:thm:BCT:i"
  (title := "Banach Contraction Theorem: existence and uniqueness")
  (statement := /-- Let $(\mathcal{X}, d)$ be a nonempty complete metric space and
    $T : \mathcal{X} \to \mathcal{X}$ a contraction with factor $\ell$.  Then $T$ has a unique
    fixed point $x^\star$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~1.8(i). -/)
  (proof := /-- Two fixed points satisfy $d(x^\star, y^\star) \le \ell d(x^\star, y^\star)$, so
    they agree.  For existence, $d(x_k, x_{k+1}) \le \ell^k d(x_0, x_1)$ by induction, so the
    triangle inequality and the geometric series give
    $d(x_k, x_{k+h}) \le \frac{\ell^k}{1 - \ell} d(x_0, x_1)$: the Picard iteration is Cauchy and
    converges to some $x^\star$, and
    $d(T(x^\star), x^\star) \le \ell d(x_k, x^\star) + d(x_{k+1}, x^\star) \to 0$. -/)]
theorem banach_existsUniqueFixedPt [CompleteSpace X] [Nonempty X]
    (hT : ContractingWith ℓ T) :
    ∃! x, IsFixedPt T x :=
  -- Mathlib's fixed point, the limit of the Picard iteration, and its uniqueness
  ⟨fixedPoint T hT, hT.fixedPoint_isFixedPt, fun _ hy => hT.fixedPoint_unique hy⟩

/-- **Banach Contraction Theorem**, geometric convergence: `d(x_k, x⋆) ≤ ℓ^k d(x₀, x⋆)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 1.8(iii). -/
@[blueprint "ctds:thm:BCT:iii:geometric"
  (title := "Banach Contraction Theorem: geometric convergence")
  (statement := /-- If $T$ is a contraction with factor $\ell$ and fixed point $x^\star$, then
    $d(x_k, x^\star) \le \ell^k d(x_0, x^\star)$ for all $k \in \mathbb{N}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~1.8(iii). -/)
  (proof := /-- $d(x_{k+1}, x^\star) = d(T(x_k), T(x^\star)) \le \ell d(x_k, x^\star)$; induct
    on $k$. -/)]
theorem banach_geometricConvergence {xstar : X}
    (hT : ContractingWith ℓ T)
    (hxstar : IsFixedPt T xstar)
    (x₀ : X)
    (k : ℕ) :
    dist (T^[k] x₀) xstar ≤ ℓ ^ k * dist x₀ xstar := by
  -- `T^[k]` is `ℓ^k`-Lipschitz and fixes `x⋆`
  simpa [(hxstar.iterate k).eq] using (hT.2.iterate k).dist_le_mul x₀ xstar

/-- **Banach Contraction Theorem**, convergence: every Picard iteration of a contraction converges
to its fixed point.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 1.8(ii). -/
@[blueprint "ctds:thm:BCT:ii"
  (title := "Banach Contraction Theorem: convergence of the Picard iteration")
  (statement := /-- If $T$ is a contraction with fixed point $x^\star$, then the Picard iteration
    $x_{k+1} = T(x_k)$ converges to $x^\star$ for every $x_0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~1.8(ii). -/)
  (proof := /-- By the geometric estimate \cref{ctds:thm:BCT:iii:geometric} and
    $\ell^k \to 0$. -/)]
theorem banach_tendstoFixedPt {xstar : X}
    (hT : ContractingWith ℓ T)
    (hxstar : IsFixedPt T xstar)
    (x₀ : X) :
    Tendsto (fun k => T^[k] x₀) atTop (𝓝 xstar) := by
  -- squeeze `d(x_k, x⋆)` between `0` and `ℓ^k d(x₀, x⋆) → 0`
  refine tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg)
    (banach_geometricConvergence hT hxstar x₀) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ℓ.2 hT.1).mul_const (dist x₀ xstar)

/-- **Banach Contraction Theorem**, a-priori bound: `d(x_k, x⋆) ≤ ℓ^k / (1 - ℓ) d(x₀, x₁)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 1.8(iii). -/
@[blueprint "ctds:thm:BCT:iii:a-priori"
  (title := "Banach Contraction Theorem: a-priori bound")
  (statement := /-- If $T$ is a contraction with factor $\ell$ and fixed point $x^\star$, then
    $d(x_k, x^\star) \le \frac{\ell^k}{1 - \ell} d(x_0, x_1)$ for all $k \in \mathbb{N}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~1.8(iii). -/)
  (proof := /-- Let $h \to \infty$ in $d(x_k, x_{k+h}) \le \frac{\ell^k}{1 - \ell} d(x_0, x_1)$,
    using $x_{k+h} \to x^\star$ (\cref{ctds:thm:BCT:ii}). -/)]
theorem banach_apriori {xstar : X}
    (hT : ContractingWith ℓ T)
    (hxstar : IsFixedPt T xstar)
    (x₀ : X)
    (k : ℕ) :
    dist (T^[k] x₀) xstar ≤ ℓ ^ k / (1 - ℓ) * dist x₀ (T x₀) := by
  -- the geometric bound on `d(x_k, x_{k+1})`, summed to the limit `x⋆`
  have := dist_le_of_le_geometric_of_tendsto _ _ hT.1 (hT.2.dist_iterate_succ_le_geometric x₀)
    (banach_tendstoFixedPt hT hxstar x₀) k
  rwa [mul_comm, mul_div_right_comm] at this

/-- **Banach Contraction Theorem**, a-posteriori bound: `d(x_k, x⋆) ≤ ℓ / (1 - ℓ) d(x_{k-1}, x_k)`
for `k ≥ 1`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 1.8(iii). -/
@[blueprint "ctds:thm:BCT:iii:a-posteriori"
  (title := "Banach Contraction Theorem: a-posteriori bound")
  (statement := /-- If $T$ is a contraction with factor $\ell$ and fixed point $x^\star$, then
    $d(x_k, x^\star) \le \frac{\ell}{1 - \ell} d(x_{k-1}, x_k)$ for all $k \ge 1$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~1.8(iii). -/)
  (proof := /-- The a-priori bound \cref{ctds:thm:BCT:iii:a-priori} with one step, started at
    $x_{k-1}$. -/)]
theorem banach_aposteriori {xstar : X} {k : ℕ}
    (hT : ContractingWith ℓ T)
    (hxstar : IsFixedPt T xstar)
    (x₀ : X)
    (hk : 1 ≤ k) :
    dist (T^[k] x₀) xstar ≤ ℓ / (1 - ℓ) * dist (T^[k - 1] x₀) (T^[k] x₀) := by
  -- the a-priori bound with one step from `x_{k-1}`
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa [iterate_succ_apply'] using banach_apriori hT hxstar (T^[k] x₀) 1

end ContractingWith

/-! ## Parametrized contractions -/

/-- Continuity of `T(x, u)` in `u` uniformly in `x`, in sequential form (the supremum of distances
taken in `[0, ∞]`), is Mathlib's uniform convergence `T(·, v) → T(·, u)` as `v → u`.  Uniform
Lipschitz continuity in either argument is `LipschitzWith` of every partial map.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Definition 1.10(ii). -/
@[blueprint "ctds:def:uniform-Lipschitz:ii"
  (title := "Uniform continuity: sequence form and TendstoUniformly")
  (statement := /-- Let $T : \mathcal{X} \times \mathcal{U} \to \mathcal{X}$ and
    $u \in \mathcal{U}$.  Then $\sup_{x} d_{\mathcal{X}}(T(x, u_n), T(x, u)) \to 0$ for every
    sequence $u_n \to u$ if and only if $T(\cdot, v) \to T(\cdot, u)$ uniformly as $v \to u$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Definition~1.10(ii). -/)
  (proof := /-- The neighbourhoods of $u$ have a countable basis, so uniform convergence as
    $v \to u$ is uniform convergence along every sequence $u_n \to u$; for a sequence, uniform
    convergence is the convergence to $0$ of the supremum of the distances. -/)]
theorem tendstoUniformly_nhds_iff_seq_iSup_edist {X U : Type*} [MetricSpace X] [MetricSpace U]
    (T : X × U → X)
    (u : U) :
    (∀ us : ℕ → U, Tendsto us atTop (𝓝 u) →
        Tendsto (fun n => ⨆ x, edist (T (x, us n)) (T (x, u))) atTop (𝓝 0)) ↔
      TendstoUniformly (fun v x => T (x, v)) (fun x => T (x, u)) (𝓝 u) := by
  -- `𝓝 u` is countably generated: uniform convergence along every sequence `us n → u`
  rw [tendstoUniformly_iff_seq_tendstoUniformly]
  refine forall_congr' fun us => imp_congr_right fun _ => ?_
  -- for a sequence, uniform convergence is the convergence of the supremum to `0`
  simp only [EMetric.tendstoUniformly_iff, ENNReal.tendsto_nhds_zero, iSup_le_iff,
    edist_comm (T (_, u))]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hδε⟩ := exists_between hε
    filter_upwards [h δ hδ] with n hn x using (hn x).trans_lt hδε
  · intro h ε hε
    filter_upwards [h ε hε] with n hn x using (hn x).le

/-- **Parametrized Contraction Theorem**, continuity: the fixed-point map is continuous when `T`
is continuous in `u` uniformly in `x`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 1.11(i). -/
@[blueprint "ctds:thm:parametrized-contraction:i"
  (title := "Parametrized Contraction Theorem: continuity")
  (statement := /-- Let $T : \mathcal{X} \times \mathcal{U} \to \mathcal{X}$ be uniformly
    contracting in its first argument, with factor $\ell_{\mathcal{X}} < 1$, and let
    $x^\star(u)$ be the fixed point of $T(\cdot, u)$ for each $u$.  If $T$ is continuous in its
    second argument uniformly over its first
    (\cref{ctds:def:uniform-Lipschitz:ii}), then $x^\star : \mathcal{U} \to \mathcal{X}$ is
    continuous.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~1.11(i). -/)
  (proof := /-- $d(x^\star(u_n), x^\star(u)) \le d(T(x^\star(u_n), u_n), T(x^\star(u_n), u)) +
    \ell_{\mathcal{X}} d(x^\star(u_n), x^\star(u))$, so
    $(1 - \ell_{\mathcal{X}}) d(x^\star(u_n), x^\star(u)) \le
    \sup_x d(T(x, u_n), T(x, u)) \to 0$. -/)]
theorem parametrized_contraction_continuous {X U : Type*} [MetricSpace X] [MetricSpace U]
    {T : X × U → X} {ℓₓ : ℝ≥0} {xstar : U → X}
    (hT : ∀ u, ContractingWith ℓₓ fun x => T (x, u))
    (hxstar : ∀ u, T (xstar u, u) = xstar u)
    (hcont : ∀ u, TendstoUniformly (fun v x => T (x, v)) (fun x => T (x, u)) (𝓝 u)) :
    Continuous xstar := by
  refine continuous_iff_continuousAt.2 fun u => Metric.tendsto_nhds.2 fun ε hε => ?_
  have hℓ := (hT u).one_sub_K_pos
  -- uniformly in `x`, `d(T(x, u), T(x, v)) < ε (1 - ℓₓ)` for `v` near `u`
  filter_upwards [Metric.tendstoUniformly_iff.1 (hcont u) _ (mul_pos hε hℓ)] with v hv
  -- `d(x⋆(v), x⋆(u)) ≤ d(T(x⋆(v), v), T(x⋆(v), u)) / (1 - ℓₓ)`, as `x⋆(u)` is fixed by `T(·, u)`
  calc dist (xstar v) (xstar u)
      ≤ dist (T (xstar v, v)) (T (xstar v, u)) / (1 - ℓₓ) := by
        simpa only [hxstar v] using (hT u).dist_le_of_fixedPoint (xstar v) (hxstar u)
    _ < ε := by rw [div_lt_iff₀ hℓ, dist_comm]; exact hv _

/-- **Parametrized Contraction Theorem**, Lipschitz continuity: the fixed-point map is
`ℓ_U / (1 - ℓ_X)`-Lipschitz when `T` is `ℓ_U`-Lipschitz in `u` uniformly in `x`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 1.11(ii). -/
@[blueprint "ctds:thm:parametrized-contraction:ii"
  (title := "Parametrized Contraction Theorem: Lipschitz continuity")
  (statement := /-- Let $T : \mathcal{X} \times \mathcal{U} \to \mathcal{X}$ be uniformly
    contracting in its first argument, with factor $\ell_{\mathcal{X}} < 1$, and let
    $x^\star(u)$ be the fixed point of $T(\cdot, u)$ for each $u$.  If $T$ is uniformly Lipschitz
    in its second argument with constant $\ell_{\mathcal{U}}$, then
    $d_{\mathcal{X}}(x^\star(u), x^\star(v)) \le
    \frac{\ell_{\mathcal{U}}}{1 - \ell_{\mathcal{X}}} d_{\mathcal{U}}(u, v)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~1.11(ii). -/)
  (proof := /-- $d(x^\star(u), x^\star(v)) \le \ell_{\mathcal{X}} d(x^\star(u), x^\star(v)) +
    \ell_{\mathcal{U}} d(u, v)$; rearrange. -/)]
theorem parametrized_contraction_lipschitzWith {X U : Type*} [MetricSpace X] [MetricSpace U]
    {T : X × U → X} {ℓₓ ℓᵤ : ℝ≥0} {xstar : U → X}
    (hT : ∀ u, ContractingWith ℓₓ fun x => T (x, u))
    (hxstar : ∀ u, T (xstar u, u) = xstar u)
    (hU : ∀ x, LipschitzWith ℓᵤ fun u => T (x, u)) :
    LipschitzWith (ℓᵤ / (1 - ℓₓ)) xstar := by
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  -- `T(·, u)` and `T(·, v)` are uniformly `ℓᵤ d(u, v)`-close, so their fixed points are
  -- `ℓᵤ d(u, v) / (1 - ℓₓ)`-close (Mathlib, given fixed points, no completeness)
  have := (hT u).dist_fixedPoint_fixedPoint_of_dist_le' (fun x => T (x, v)) (hxstar u)
    (hxstar v) fun x => (hU x).dist_le_mul u v
  rwa [NNReal.coe_div, NNReal.coe_sub (hT u).1.le, NNReal.coe_one, div_mul_eq_mul_div]

/-! ## Local contractions and invariance -/

/-- A closed ball on which `f` is `K`-Lipschitz is invariant under `f` when the centre is displaced
by at most `r (1 - K)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 1.12. -/
@[blueprint "ctds:lemma:local-BCT:invariant"
  (title := "Local contractions: invariance of the ball")
  (latexEnv := "lemma")
  (statement := /-- Let $f : \mathcal{X} \to \mathcal{X}$ be $K$-Lipschitz on the closed ball
    $\bar B(z, r)$ of a metric space, with $d(f(z), z) \le r (1 - K)$.  Then $f$ maps
    $\bar B(z, r)$ into itself.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~1.12. -/)
  (proof := /-- For $x \in \bar B(z, r)$, $d(f(x), z) \le d(f(x), f(z)) + d(f(z), z) \le
    K d(x, z) + (1 - K) r = r - K (r - d(x, z)) \le r$, since $K \ge 0$ and
    $d(x, z) \le r$. -/)]
theorem LipschitzOnWith.mapsTo_closedBall {X : Type*} [MetricSpace X] {f : X → X}
    {K : ℝ≥0} {z : X} {r : ℝ}
    (hf : LipschitzOnWith K f (closedBall z r))
    (hz : dist (f z) z ≤ r * (1 - K)) :
    MapsTo f (closedBall z r) (closedBall z r) := by
  intro x hx
  rw [mem_closedBall] at hx ⊢
  -- triangle inequality through `f z`, then the Lipschitz bound and the displacement of `z`
  calc dist (f x) z ≤ dist (f x) (f z) + dist (f z) z := dist_triangle _ _ _
    _ ≤ K * dist x z + r * (1 - K) :=
      add_le_add (hf.dist_le_mul x hx z (mem_closedBall_self (dist_nonneg.trans hx))) hz
    -- `= r - K (r - d(x, z)) ≤ r`
    _ ≤ r := by linarith [mul_le_mul_of_nonneg_left hx K.coe_nonneg]

/-- A local contraction on a closed ball with small displacement of the centre has exactly one
fixed point in the ball.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 1.12. -/
@[blueprint "ctds:lemma:local-BCT:fixed-point"
  (title := "Local contractions: the fixed point")
  (latexEnv := "lemma")
  (statement := /-- Let $(\mathcal{X}, d)$ be complete, $r \in \mathbb{R}$, $\ell \in [0, 1)$,
    and $T$ an $\ell$-contraction on $\bar B(z, r)$ with $d(T(z), z) \le r (1 - \ell)$.  Then $T$
    has exactly one fixed point in $\bar B(z, r)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~1.12. -/)
  (proof := /-- The ball is invariant (\cref{ctds:lemma:local-BCT:invariant}) and closed in a
    complete space, hence complete; the restriction of $T$ is a contraction
    (its Lipschitz bound on the ball is its contraction bound); apply \cref{ctds:thm:BCT:i}. -/)]
theorem banach_closedBall_existsUnique {X : Type*} [MetricSpace X] [CompleteSpace X] {T : X → X}
    {z : X} {r : ℝ} {ℓ : ℝ≥0}
    (hℓ : ℓ < 1)
    (hT : LipschitzOnWith ℓ T (closedBall z r))
    (hz : dist (T z) z ≤ r * (1 - ℓ)) :
    ∃! x, x ∈ closedBall z r ∧ IsFixedPt T x := by
  -- the ball is nonempty: `0 ≤ d(T z, z) ≤ r (1 - ℓ)` with `1 - ℓ > 0`
  have hr : 0 ≤ r :=
    nonneg_of_mul_nonneg_left (dist_nonneg.trans hz) (sub_pos.2 (by exact_mod_cast hℓ))
  have hmaps := hT.mapsTo_closedBall hz
  -- the ball is closed, hence complete
  have := (isClosed_closedBall : IsClosed (closedBall z r)).completeSpace_coe
  have : Nonempty (closedBall z r) := ⟨⟨z, mem_closedBall_self hr⟩⟩
  -- Banach's theorem for the restriction of `T` to the ball, an `ℓ`-contraction
  obtain ⟨⟨x, hx⟩, hfix, huniq⟩ := ContractingWith.banach_existsUniqueFixedPt
    (⟨hℓ, hT.mapsToRestrict hmaps⟩ : ContractingWith ℓ (hmaps.restrict T _ _))
  exact ⟨x, ⟨hx, congrArg Subtype.val hfix⟩,
    fun y ⟨hy, hfy⟩ => congrArg Subtype.val (huniq ⟨y, hy⟩ (Subtype.ext hfy))⟩

/-- For a local contraction, the Picard iteration from any point of the ball converges to the
fixed point in the ball.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 1.12. -/
@[blueprint "ctds:lemma:local-BCT:convergence"
  (title := "Local contractions: convergence")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:lemma:local-BCT:fixed-point}, with $x^\star$ the
    fixed point in $\bar B(z, r)$, the Picard iteration converges to $x^\star$ from every
    $x_0 \in \bar B(z, r)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~1.12. -/)
  (proof := /-- \Cref{ctds:thm:BCT:ii} for the restriction of $T$ to the invariant ball
    (\cref{ctds:lemma:local-BCT:invariant}), which is a contraction with factor $\ell$. -/)]
theorem banach_closedBall_tendsto {X : Type*} [MetricSpace X] {T : X → X} {z xstar x₀ : X}
    {r : ℝ} {ℓ : ℝ≥0}
    (hℓ : ℓ < 1)
    (hT : LipschitzOnWith ℓ T (closedBall z r))
    (hz : dist (T z) z ≤ r * (1 - ℓ))
    (hxstar : xstar ∈ closedBall z r)
    (hfix : IsFixedPt T xstar)
    (hx₀ : x₀ ∈ closedBall z r) :
    Tendsto (fun k => T^[k] x₀) atTop (𝓝 xstar) := by
  have hmaps := hT.mapsTo_closedBall hz
  -- Banach's convergence for the restriction of `T` to the ball, an `ℓ`-contraction
  have := (continuous_subtype_val.tendsto _).comp (ContractingWith.banach_tendstoFixedPt
    (⟨hℓ, hT.mapsToRestrict hmaps⟩ : ContractingWith ℓ (hmaps.restrict T _ _))
    (Subtype.ext hfix : IsFixedPt (hmaps.restrict T _ _) ⟨xstar, hxstar⟩) ⟨x₀, hx₀⟩)
  simpa [comp_def, MapsTo.iterate_restrict] using this

/-! ## Strict, but not uniformly strict, contractions -/

/-- A strictly contracting map is continuous.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 1.13(i). -/
@[blueprint "ctds:lemma:strict-contractions:i:continuous"
  (title := "Strict contractions are continuous")
  (latexEnv := "lemma")
  (statement := /-- If $d(T(x), T(y)) < d(x, y)$ for all distinct $x, y$
    (\cref{def:strictlyContractingOn}), then $T$ is continuous.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~1.13(i). -/)
  (proof := /-- $T$ is $1$-Lipschitz. -/)]
theorem StrictlyContractingOn.continuous {X : Type*} [MetricSpace X] {T : X → X}
    (hT : StrictlyContractingOn T univ) :
    Continuous T := by
  -- `T` is `1`-Lipschitz: equal points have equal images, distinct ones move closer
  refine (LipschitzWith.of_dist_le_mul fun x y => ?_ : LipschitzWith 1 T).continuous
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · simpa using (hT x trivial y trivial hxy).le

/-- A strictly contracting map has at most one fixed point.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 1.13(i). -/
@[blueprint "ctds:lemma:strict-contractions:i:unique"
  (title := "Strict contractions have at most one fixed point")
  (latexEnv := "lemma")
  (statement := /-- A strictly contracting $T$ (\cref{def:strictlyContractingOn}) has at most
    one fixed point.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~1.13(i). -/)
  (proof := /-- Distinct fixed points would satisfy
    $d(x^\star, y^\star) = d(T(x^\star), T(y^\star)) < d(x^\star, y^\star)$. -/)]
theorem StrictlyContractingOn.eq_of_isFixedPt {X : Type*} [MetricSpace X] {T : X → X} {x y : X}
    (hT : StrictlyContractingOn T univ)
    (hx : IsFixedPt T x)
    (hy : IsFixedPt T y) :
    x = y := by
  -- `d(x, y) = d(T x, T y) < d(x, y)` if `x ≠ y`
  by_contra hxy
  exact (hT x trivial y trivial hxy).ne (by rw [hx.eq, hy.eq])

/-- **Strict contractions on compact spaces**: a strictly contracting self-map of a nonempty
compact metric space has a unique fixed point.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 1.13(ii). -/
@[blueprint "ctds:lemma:strict-contractions:ii"
  (title := "Strict contractions on compact spaces: the fixed point")
  (latexEnv := "lemma")
  (statement := /-- If $\mathcal{X}$ is compact and $T$ is strictly contracting
    (\cref{def:strictlyContractingOn}), then $T$ has a unique fixed point.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~1.13(ii). -/)
  (proof := /-- $g(x) = d(x, T(x))$ is continuous on the compact $\mathcal{X}$ and attains its
    minimum at some $x^\star$; if $T(x^\star) \ne x^\star$ then $g(T(x^\star)) < g(x^\star)$.
    Uniqueness is \cref{ctds:lemma:strict-contractions:i:unique}. -/)]
theorem StrictlyContractingOn.existsUniqueFixedPt {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] {T : X → X}
    (hT : StrictlyContractingOn T univ) :
    ∃! x, IsFixedPt T x := by
  -- `x ↦ d(x, T x)` attains its minimum at some `x⋆`
  obtain ⟨xstar, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (continuous_id.dist hT.continuous).continuousOn
  -- if `T x⋆ ≠ x⋆`, then `d(T x⋆, T² x⋆) < d(x⋆, T x⋆)`, below the minimum
  have hfix : IsFixedPt T xstar := by
    by_contra hne
    exact (isMinOn_univ_iff.1 hmin (T xstar)).not_gt
      (hT xstar trivial (T xstar) trivial (Ne.symm hne))
  -- uniqueness is part (i)
  exact ⟨xstar, hfix, fun y hy => hT.eq_of_isFixedPt hy hfix⟩

/-- If a Picard iteration of a strictly contracting map has a subsequence converging to `z`, then
`z` is a fixed point and the whole iteration converges to it.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 1.13(iii). -/
@[blueprint "ctds:lemma:strict-contractions:iii"
  (title := "Strict contractions: convergent subsequences")
  (latexEnv := "lemma")
  (statement := /-- Let $T$ be strictly contracting.  If, for some $x_0$, a subsequence
    $T^{k_j}(x_0)$ converges to $z$, then $z$ is a fixed point of $T$ (hence the unique one) and
    $T^k(x_0) \to z$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~1.13(iii). -/)
  (proof := /-- $b_k = d(T^k(x_0), T^{k+1}(x_0))$ decreases to some $c$; along the subsequence,
    $d(z, T(z)) = c = d(T(z), T^2(z))$, so $c = 0$ and $z$ is fixed.  Then
    $a_k = d(T^k(x_0), z)$ is nonincreasing with a subsequence tending to $0$. -/)]
theorem StrictlyContractingOn.tendstoFixedPt_of_subseq {X : Type*} [MetricSpace X] {T : X → X}
    {x₀ z : X} {φ : ℕ → ℕ}
    (hT : StrictlyContractingOn T univ)
    (hφ : StrictMono φ)
    (hz : Tendsto (fun j => T^[φ j] x₀) atTop (𝓝 z)) :
    IsFixedPt T z ∧ Tendsto (fun k => T^[k] x₀) atTop (𝓝 z) := by
  -- `T` does not increase distances
  have hle : ∀ a b, dist (T a) (T b) ≤ dist a b := fun a b =>
    (eq_or_ne a b).elim (fun h => by simp [h]) fun h => (hT a trivial b trivial h).le
  -- a nonincreasing sequence of distances converges to its infimum
  have hanti : ∀ u : ℕ → ℝ, (∀ k, u (k + 1) ≤ u k) → (∀ k, 0 ≤ u k) →
      Tendsto u atTop (𝓝 (⨅ k, u k)) := fun u hu h0 =>
    tendsto_atTop_ciInf (antitone_nat_of_succ_le hu) ⟨0, forall_mem_range.2 h0⟩
  -- `b_k = d(x_k, x_{k+1})` decreases to `c`; along `φ` and `φ + 1` its limits are `d(z, T z)` and
  -- `d(T z, T² z)`, as `T` is continuous
  have hb := hanti (fun k => dist (T^[k] x₀) (T (T^[k] x₀)))
    (fun k => by simpa only [iterate_succ_apply'] using hle _ _) fun _ => dist_nonneg
  have hTz := (hT.continuous.tendsto z).comp hz
  have hTTz := (hT.continuous.tendsto (T z)).comp hTz
  have h₁ := tendsto_nhds_unique (hb.comp hφ.tendsto_atTop) (hz.dist hTz)
  have h₂ := tendsto_nhds_unique (hb.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop))
    (by simpa only [comp_def, iterate_succ_apply'] using hTz.dist hTTz)
  -- so `d(z, T z) = d(T z, T² z)`, which strictness forbids unless `z` is fixed
  have hfix : IsFixedPt T z := by
    by_contra hne
    exact (hT z trivial (T z) trivial (Ne.symm hne)).ne (h₂.symm.trans h₁)
  refine ⟨hfix, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  -- `a_k = d(x_k, z)` decreases, and tends to `0` along `φ`, so its infimum is `0`
  have ha := hanti (fun k => dist (T^[k] x₀) z)
    (fun k => by simpa only [iterate_succ_apply', hfix.eq] using hle (T^[k] x₀) z)
    fun _ => dist_nonneg
  rwa [tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.1 hz) (ha.comp hφ.tendsto_atTop)]

/-- On a compact space, every Picard iteration of a strictly contracting map converges to its fixed
point.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 1.13(ii). -/
@[blueprint "ctds:lemma:strict-contractions:ii:convergence"
  (title := "Strict contractions on compact spaces: convergence")
  (latexEnv := "lemma")
  (statement := /-- If $\mathcal{X}$ is compact and $T$ is strictly contracting with fixed point
    $x^\star$, then $T^k(x_0) \to x^\star$ for every $x_0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~1.13(ii). -/)
  (proof := /-- By compactness a subsequence $T^{k_j}(x_0)$ converges to some $z$.  By
    \cref{ctds:lemma:strict-contractions:iii}, $z$ is a fixed point and $T^k(x_0) \to z$; by
    uniqueness (\cref{ctds:lemma:strict-contractions:i:unique}), $z = x^\star$. -/)]
theorem StrictlyContractingOn.tendstoFixedPt {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : X → X} {xstar : X}
    (hT : StrictlyContractingOn T univ)
    (hxstar : IsFixedPt T xstar)
    (x₀ : X) :
    Tendsto (fun k => T^[k] x₀) atTop (𝓝 xstar) := by
  -- a subsequence converges to some `z`, by compactness
  obtain ⟨z, φ, hφ, hz⟩ := CompactSpace.tendsto_subseq fun k => T^[k] x₀
  -- `z` is fixed and the whole iteration converges to it (part (iii)); `z = x⋆` by part (i)
  obtain ⟨hfix, hlim⟩ := hT.tendstoFixedPt_of_subseq hφ hz
  rwa [hT.eq_of_isFixedPt hxstar hfix]

/-- On a closed subset of a finite-dimensional normed space, a strictly contracting self-map with a
fixed point attracts every Picard iteration.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 1.4.3. -/
@[blueprint "ctds:lemma:strict-contractions:finite-dim"
  (title := "Strict contractions in finite dimensions")
  (statement := /-- Let $\mathcal{X}$ be a closed subset of a finite-dimensional normed space and
    $T : \mathcal{X} \to \mathcal{X}$ strictly contracting with a fixed point $x^\star$.  Then
    $T^k(x_0) \to x^\star$ for every $x_0 \in \mathcal{X}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Section~1.4.3. -/)
  (proof := /-- $d(T^k(x_0), x^\star)$ is nonincreasing, so the orbit is bounded; by
    Bolzano--Weierstrass it has a subsequence converging in the closed set $\mathcal{X}$, and
    \cref{ctds:lemma:strict-contractions:iii} applies to the restriction of $T$ to
    $\mathcal{X}$. -/)]
theorem StrictlyContractingOn.tendsto_iterate_of_finiteDimensional {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} {T : E → E}
    {xstar x₀ : E}
    (hS : IsClosed S)
    (hTS : MapsTo T S S)
    (hT : StrictlyContractingOn T S)
    (hxstar : xstar ∈ S)
    (hfix : IsFixedPt T xstar)
    (hx₀ : x₀ ∈ S) :
    Tendsto (fun k => T^[k] x₀) atTop (𝓝 xstar) := by
  -- the restriction `R` of `T` to `S` is strictly contracting on all of `S` and fixes `x⋆`
  set R := hTS.restrict T S S
  have hR : StrictlyContractingOn R univ := fun a _ b _ hab =>
    hT a a.2 b b.2 (Subtype.coe_ne_coe.2 hab)
  have hRfix : IsFixedPt R ⟨xstar, hxstar⟩ := Subtype.ext hfix
  -- `R` is `1`-Lipschitz, so the orbit stays in the ball of radius `d(x₀, x⋆)` about `x⋆`
  have hball : ∀ k, R^[k] ⟨x₀, hx₀⟩ ∈ closedBall ⟨xstar, hxstar⟩ (dist x₀ xstar) := fun k => by
    have hR1 : LipschitzWith 1 R := LipschitzWith.of_dist_le_mul fun a b =>
      (eq_or_ne a b).elim (fun h => by simp [h]) fun h => by
        simpa using (hR a trivial b trivial h).le
    simpa [(hRfix.iterate k).eq, Subtype.dist_eq] using
      (hR1.iterate k).dist_le_mul ⟨x₀, hx₀⟩ ⟨xstar, hxstar⟩
  -- `S` is closed in a finite-dimensional space, so its closed balls are compact
  -- (Bolzano–Weierstrass): a subsequence converges to some `z ∈ S`
  have := ProperSpace.of_isClosed hS
  obtain ⟨z, -, φ, hφ, hz⟩ := (isCompact_closedBall _ _).tendsto_subseq hball
  -- part (iii) for `R`: `z` is fixed, hence `z = x⋆` (part (i)), and the orbit converges to it
  obtain ⟨hzfix, hlim⟩ := hR.tendstoFixedPt_of_subseq hφ hz
  obtain rfl := hR.eq_of_isFixedPt hRfix hzfix
  simpa [R, comp_def, MapsTo.iterate_restrict] using (continuous_subtype_val.tendsto _).comp hlim

/-! ## Pseudocontractions -/

section Pseudocontraction

variable {X : Type*} [MetricSpace X]

/-- `f` is a **pseudocontraction** with factor `K` towards `x`: `x` is a fixed point of `f`,
`K < 1`, and `d(f y, x) ≤ K d(y, x)` for every `y`.  The fixed point is part of the data, not
deduced; no completeness is involved. -/
@[blueprint "def:pseudocontractingWith"
  (title := "Pseudocontractions")
  (statement := /-- A map $T : \mathcal{X} \to \mathcal{X}$ of a metric space is a
    \emph{pseudocontraction} with factor $\ell \in [0, 1)$ towards $x^\star \in \mathcal{X}$ if
    $T(x^\star) = x^\star$ and $d(T(x), x^\star) \le \ell d(x, x^\star)$ for all
    $x \in \mathcal{X}$. -/)]
structure PseudocontractingWith (K : ℝ≥0) (f : X → X) (x : X) : Prop where
  /-- The point `x` is a fixed point of `f`. -/
  isFixedPt : IsFixedPt f x
  /-- The factor is below `1`. -/
  lt_one : K < 1
  /-- Every point moves at least by the factor `K` closer to `x`. -/
  dist_le : ∀ y, dist (f y) x ≤ K * dist y x

end Pseudocontraction

/-- A contraction with a fixed point is a pseudocontraction towards it, with the same factor.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 1.4.4. -/
@[blueprint "ctds:lemma:pseudocontractions:contraction"
  (title := "Contractions are pseudocontractions")
  (latexEnv := "lemma")
  (statement := /-- If $T$ is a contraction with factor $\ell$ and $T(x^\star) = x^\star$, then $T$
    is a pseudocontraction with factor $\ell$ towards $x^\star$
    (\cref{def:pseudocontractingWith}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Section~1.4.4. -/)
  (proof := /-- Evaluate the Lipschitz inequality at $y = x^\star$. -/)]
theorem ContractingWith.pseudocontractingWith {X : Type*} [MetricSpace X] {K : ℝ≥0} {f : X → X}
    {x : X}
    (hf : ContractingWith K f)
    (hx : IsFixedPt f x) :
    PseudocontractingWith K f x :=
  -- the Lipschitz inequality at the fixed point
  ⟨hx, hf.1, fun y => by simpa only [hx.eq] using hf.2.dist_le_mul y x⟩

/-- A pseudocontraction towards `x⋆` has no other fixed point.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 1.14(i). -/
@[blueprint "ctds:lemma:pseudocontractions:i"
  (title := "Pseudocontractions: uniqueness")
  (latexEnv := "lemma")
  (statement := /-- A pseudocontraction towards $x^\star$ (\cref{def:pseudocontractingWith}) has
    no fixed point other than $x^\star$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~1.14(i). -/)
  (proof := /-- A fixed point $y^\star$ satisfies $d(y^\star, x^\star) = d(T(y^\star), x^\star)
    \le \ell d(y^\star, x^\star)$, so $d(y^\star, x^\star) = 0$. -/)]
theorem PseudocontractingWith.eq_of_isFixedPt {X : Type*} [MetricSpace X] {T : X → X} {ℓ : ℝ≥0}
    {xstar y : X}
    (hT : PseudocontractingWith ℓ T xstar)
    (hy : IsFixedPt T y) :
    y = xstar := by
  -- `d(y, x⋆) = d(T y, x⋆) ≤ ℓ d(y, x⋆)` with `ℓ < 1`
  have h := hT.dist_le y
  rw [hy.eq] at h
  exact dist_le_zero.1 <| by
    nlinarith [dist_nonneg (x := y) (y := xstar), NNReal.coe_lt_one.2 hT.lt_one]

/-- Picard iterations of a pseudocontraction approach `x⋆` geometrically.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 1.14(iii). -/
@[blueprint "ctds:lemma:pseudocontractions:iii"
  (title := "Pseudocontractions: geometric estimate")
  (latexEnv := "lemma")
  (statement := /-- For a pseudocontraction with factor $\ell$ towards $x^\star$,
    $d(x_k, x^\star) \le \ell^k d(x_0, x^\star)$ for all $k \in \mathbb{N}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~1.14(iii). -/)
  (proof := /-- Induction: $d(x_{k+1}, x^\star) = d(T(x_k), x^\star) \le
    \ell d(x_k, x^\star)$. -/)]
theorem PseudocontractingWith.dist_iterate_le {X : Type*} [MetricSpace X] {T : X → X} {ℓ : ℝ≥0}
    {xstar : X}
    (hT : PseudocontractingWith ℓ T xstar)
    (x₀ : X)
    (k : ℕ) :
    dist (T^[k] x₀) xstar ≤ ℓ ^ k * dist x₀ xstar := by
  induction k with
  | zero => simp
  | succ k ih =>
    -- one step: `d(x_{k+1}, x⋆) = d(T x_k, x⋆) ≤ ℓ d(x_k, x⋆)`
    rw [iterate_succ_apply', pow_succ', mul_assoc]
    exact (hT.dist_le _).trans (by gcongr)

/-- Every Picard iteration of a pseudocontraction towards `x⋆` converges to `x⋆`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 1.14(ii). -/
@[blueprint "ctds:lemma:pseudocontractions:ii"
  (title := "Pseudocontractions: convergence")
  (latexEnv := "lemma")
  (statement := /-- For a pseudocontraction towards $x^\star$, the Picard iteration converges to
    $x^\star$ from every $x_0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~1.14(ii). -/)
  (proof := /-- \Cref{ctds:lemma:pseudocontractions:iii} and $\ell^k \to 0$. -/)]
theorem PseudocontractingWith.tendsto_iterate {X : Type*} [MetricSpace X] {T : X → X} {ℓ : ℝ≥0}
    {xstar : X}
    (hT : PseudocontractingWith ℓ T xstar)
    (x₀ : X) :
    Tendsto (fun k => T^[k] x₀) atTop (𝓝 xstar) := by
  -- squeeze `d(x_k, x⋆)` between `0` and `ℓ^k d(x₀, x⋆) → 0`
  refine tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg)
    (hT.dist_iterate_le x₀) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ℓ.2 hT.lt_one).mul_const (dist x₀ xstar)

/-! ## Brouwer's fixed-point theorem -/

/-- The largest value `ℓ` of `|f'|` on `[0, 1]` exists and is `< 1` when `|f'| < 1` there.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 1.15. -/
@[blueprint "ctds:thm:Brouwer:derivative-bound:max"
  (title := "Contractivity from a derivative bound: the factor")
  (latexEnv := "example")
  (statement := /-- Let $f$ be continuously differentiable on $[0, 1]$ with $|f'(x)| < 1$ for
    each $x \in [0, 1]$.  Then $\ell = \max_{x \in [0,1]} |f'(x)|$ exists and $\ell < 1$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Example~1.15. -/)
  (proof := /-- $|f'|$ is continuous on the compact $[0, 1]$, so its maximum is attained, at a
    point where $|f'| < 1$. -/)]
theorem exists_isGreatest_abs_derivWithin_lt_one {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hf' : ∀ x ∈ Icc (0 : ℝ) 1, |derivWithin f (Icc 0 1) x| < 1) :
    ∃ ℓ : ℝ≥0, IsGreatest ((fun x => |derivWithin f (Icc 0 1) x|) '' Icc 0 1) ℓ ∧ ℓ < 1 := by
  -- `|f'|` is continuous on the compact `[0, 1]`, so it attains its maximum at some `c`
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
    (hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).abs
  -- the maximum is `|f'(c)| < 1`
  refine ⟨⟨_, abs_nonneg _⟩, ⟨mem_image_of_mem _ hc, ?_⟩, hf' c hc⟩
  rintro _ ⟨x, hx, rfl⟩
  exact isMaxOn_iff.1 hmax x hx

/-- A `C¹` self-map of `[0, 1]` with `|f'| < 1` has a unique fixed point.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 1.15. -/
@[blueprint "ctds:thm:Brouwer:derivative-bound:fixed-point"
  (title := "Contractivity from a derivative bound: the fixed point")
  (latexEnv := "example")
  (statement := /-- Let $f$ map $[0, 1]$ into itself, be continuously differentiable on $[0, 1]$
    and satisfy $|f'(x)| < 1$ for each $x \in [0, 1]$.  Then $f$ has a unique fixed point in
    $[0, 1]$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Example~1.15. -/)
  (proof := /-- $[0, 1]$ is closed in $\mathbb{R}$, hence complete; $f$ is a contraction
    with factor $\ell = \max |f'| < 1$ (\cref{ctds:thm:Brouwer:derivative-bound:max}) by the mean
    value theorem; apply \cref{ctds:thm:BCT:i}. -/)]
theorem existsUnique_fixedPoint_of_abs_derivWithin_lt_one {f : ℝ → ℝ}
    (hmaps : MapsTo f (Icc 0 1) (Icc 0 1))
    (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hf' : ∀ x ∈ Icc (0 : ℝ) 1, |derivWithin f (Icc 0 1) x| < 1) :
    ∃! x, x ∈ Icc (0 : ℝ) 1 ∧ IsFixedPt f x := by
  obtain ⟨ℓ, ⟨-, hℓmax⟩, hℓ⟩ := exists_isGreatest_abs_derivWithin_lt_one hf hf'
  -- mean value theorem: `f` is `ℓ`-Lipschitz on the convex `[0, 1]`
  have hlip : LipschitzOnWith ℓ f (Icc 0 1) :=
    (convex_Icc 0 1).lipschitzOnWith_of_nnNorm_derivWithin_le (hf.differentiableOn one_ne_zero)
      fun x hx => by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
        exact hℓmax (mem_image_of_mem _ hx)
  -- `[0, 1]` is closed, hence complete
  have := (isClosed_Icc : IsClosed (Icc (0 : ℝ) 1)).completeSpace_coe
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.2 zero_le_one⟩⟩
  -- Banach's theorem for the restriction of `f` to `[0, 1]`, an `ℓ`-contraction
  obtain ⟨⟨x, hx⟩, hfix, huniq⟩ := ContractingWith.banach_existsUniqueFixedPt
    (⟨hℓ, hlip.mapsToRestrict hmaps⟩ : ContractingWith ℓ (hmaps.restrict f _ _))
  exact ⟨x, ⟨hx, congrArg Subtype.val hfix⟩,
    fun y ⟨hy, hfy⟩ => congrArg Subtype.val (huniq ⟨y, hy⟩ (Subtype.ext hfy))⟩

/-! ## The incremental small gain theorem -/

section SmallGain

open Matrix

variable {X : Type*} [NormedAddCommGroup X]

/-- The loop map `x ↦ u₁ - T₂ (u₂ + T₁ x)` of two maps with gains `γ₁`, `γ₂` has minimal Lipschitz
constant at most `γ₁ γ₂`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 1.18(i)
(Exercise E1.6). -/
@[blueprint "ctds:thm:incremental-small-gain:i"
  (title := "Incremental small gain: contractivity of the loop")
  (statement := /-- Let $T_1, T_2 : \mathcal{X} \to \mathcal{X}$ on a Banach space with
    $\operatorname{Lip}(T_1) \le \gamma_1$ and $\operatorname{Lip}(T_2) \le \gamma_2$
    (\cref{def:lipschitzConstant}).  For all inputs $u_1, u_2$, the loop map
    $T_{u_1, u_2}(x) = u_1 - T_2(u_2 + T_1(x))$ has
    $\operatorname{Lip}(T_{u_1,u_2}) \le \gamma_1 \gamma_2$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~1.18(i)
    (Exercise~E1.6). -/)
  (proof := /-- $\|T_{u_1,u_2}(x) - T_{u_1,u_2}(\hat x)\| \le \gamma_2 \|T_1(x) - T_1(\hat x)\|
    \le \gamma_1 \gamma_2 \|x - \hat x\|$. -/)]
theorem smallGain_lipschitzConstant_le {T₁ T₂ : X → X} {γ₁ γ₂ : ℝ≥0}
    (hT₁ : Lip T₁ ≤ γ₁)
    (hT₂ : Lip T₂ ≤ γ₂)
    (u₁ u₂ : X) :
    Lip (fun x => u₁ - T₂ (u₂ + T₁ x)) ≤ γ₁ * γ₂ := by
  simp only [← ENNReal.coe_mul, lipschitzConstant_le_iff, lipschitzOnWith_univ] at hT₁ hT₂ ⊢
  -- `u₁ - T₂ (u₂ + T₁ x)`: constants are `0`-Lipschitz, and gains add and multiply
  simpa [mul_comm] using
    (LipschitzWith.const u₁).sub (hT₂.comp ((LipschitzWith.const u₂).add hT₁))

/-- Under the small gain condition the feedback interconnection `e₁ = u₁ - T₂ e₂`,
`e₂ = u₂ + T₁ e₁` has exactly one solution.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 1.18(i)
(Exercise E1.6). -/
@[blueprint "ctds:thm:incremental-small-gain:i:well-posed"
  (title := "Incremental small gain: well-posedness")
  (statement := /-- If moreover $\gamma_1 \gamma_2 < 1$, then for all inputs $u_1, u_2$ the
    interconnection $e_1 = u_1 - T_2(e_2)$, $e_2 = u_2 + T_1(e_1)$ has a unique solution
    $(e_1, e_2)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~1.18(i)
    (Exercise~E1.6). -/)
  (proof := /-- Substituting $e_2 = u_2 + T_1(e_1)$, the solutions are exactly the pairs
    $(e_1, u_2 + T_1(e_1))$ with $e_1 = T_{u_1,u_2}(e_1)$.  $T_{u_1,u_2}$ is a contraction
    (\cref{ctds:thm:incremental-small-gain:i}), so \cref{ctds:thm:BCT:i} gives its unique fixed
    point $e_1$. -/)]
theorem smallGain_existsUnique [CompleteSpace X] {T₁ T₂ : X → X} {γ₁ γ₂ : ℝ≥0}
    (hT₁ : Lip T₁ ≤ γ₁)
    (hT₂ : Lip T₂ ≤ γ₂)
    (hγ : γ₁ * γ₂ < 1)
    (u₁ u₂ : X) :
    ∃! e : X × X, e.1 = u₁ - T₂ e.2 ∧ e.2 = u₂ + T₁ e.1 := by
  -- the loop map `T_{u₁,u₂}` is a contraction with factor `γ₁ γ₂` (the previous result)
  have hcontr : ContractingWith (γ₁ * γ₂) fun x => u₁ - T₂ (u₂ + T₁ x) :=
    ⟨hγ, lipschitzOnWith_univ.1 (lipschitzConstant_le_iff.1
      (smallGain_lipschitzConstant_le hT₁ hT₂ u₁ u₂))⟩
  -- Banach's theorem gives its unique fixed point `e₁`
  obtain ⟨e₁, he₁, huniq⟩ := hcontr.banach_existsUniqueFixedPt
  -- the solutions are the pairs `(e₁, u₂ + T₁ e₁)` with `e₁` fixed by `T_{u₁,u₂}`
  refine ⟨(e₁, u₂ + T₁ e₁), ⟨he₁.symm, rfl⟩, fun e ⟨h₁, h₂⟩ => ?_⟩
  obtain rfl : e.1 = e₁ := huniq e.1 (by simp only [IsFixedPt, ← h₂, ← h₁])
  exact Prod.ext rfl h₂

/-- The feedback iteration `e₁(k+1) = T_{u₁,u₂}(e₁(k))`, `e₂(k) = u₂ + T₁(e₁(k))` converges to the
solution of the interconnection.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 1.18(ii)
(Exercise E1.6). -/
@[blueprint "ctds:thm:incremental-small-gain:ii"
  (title := "Incremental small gain: convergence of the feedback iteration")
  (statement := /-- Under the small gain condition, for fixed inputs and every $e_1(0)$, the
    iteration $e_1(k+1) = T_{u_1,u_2}(e_1(k))$, $e_2(k) = u_2 + T_1(e_1(k))$ converges to the
    solution $(e_1, e_2)$ of the interconnection.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~1.18(ii)
    (Exercise~E1.6). -/)
  (proof := /-- \Cref{ctds:thm:BCT:ii} for $T_{u_1,u_2}$ gives $e_1(k) \to e_1$; $T_1$ is
    continuous, so $e_2(k) \to e_2$. -/)]
theorem smallGain_tendsto {T₁ T₂ T : X → X} {γ₁ γ₂ : ℝ≥0} {u₁ u₂ e₁ e₂ : X}
    (hT₁ : Lip T₁ ≤ γ₁)
    (hT₂ : Lip T₂ ≤ γ₂)
    (hγ : γ₁ * γ₂ < 1)
    (hT : ∀ x, T x = u₁ - T₂ (u₂ + T₁ x))
    (he₁ : e₁ = u₁ - T₂ e₂)
    (he₂ : e₂ = u₂ + T₁ e₁)
    (e₁₀ : X) :
    Tendsto (fun k => (T^[k] e₁₀, u₂ + T₁ (T^[k] e₁₀))) atTop (𝓝 (e₁, e₂)) := by
  obtain rfl : T = fun x => u₁ - T₂ (u₂ + T₁ x) := funext hT
  -- `T_{u₁,u₂}` is a contraction, and fixes `e₁` (substitute `he₂` into `he₁`)
  have hcontr : ContractingWith (γ₁ * γ₂) fun x => u₁ - T₂ (u₂ + T₁ x) :=
    ⟨hγ, lipschitzOnWith_univ.1 (lipschitzConstant_le_iff.1
      (smallGain_lipschitzConstant_le hT₁ hT₂ u₁ u₂))⟩
  have hfix : IsFixedPt (fun x => u₁ - T₂ (u₂ + T₁ x)) e₁ := by
    simp only [IsFixedPt, ← he₂, ← he₁]
  -- `e₁(k) → e₁` by Banach's theorem
  have he₁k := hcontr.banach_tendstoFixedPt hfix e₁₀
  -- `T₁` is continuous, so `e₂(k) = u₂ + T₁ (e₁(k)) → u₂ + T₁ e₁ = e₂`
  have hT₁c : Continuous T₁ := (lipschitzOnWith_univ.1 (lipschitzConstant_le_iff.1 hT₁)).continuous
  rw [he₂]
  exact he₁k.prodMk_nhds (((hT₁c.tendsto e₁).comp he₁k).const_add u₂)

/-- The feedback iteration converges geometrically with rate `γ₁ γ₂`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 1.18(ii)
(Exercise E1.6). -/
@[blueprint "ctds:thm:incremental-small-gain:ii:rate"
  (title := "Incremental small gain: rate of the feedback iteration")
  (statement := /-- In the setting of \cref{ctds:thm:incremental-small-gain:ii},
    $\|e_1(k) - e_1\| \le (\gamma_1 \gamma_2)^k \|e_1(0) - e_1\|$ for every $k$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~1.18(ii)
    (Exercise~E1.6). -/)
  (proof := /-- \Cref{ctds:thm:BCT:iii:geometric} for $T_{u_1,u_2}$ with factor
    $\gamma_1 \gamma_2$ (\cref{ctds:thm:incremental-small-gain:i}). -/)]
theorem smallGain_norm_iterate_sub_le {T₁ T₂ T : X → X} {γ₁ γ₂ : ℝ≥0} {u₁ u₂ e₁ e₂ : X}
    (hT₁ : Lip T₁ ≤ γ₁)
    (hT₂ : Lip T₂ ≤ γ₂)
    (hγ : γ₁ * γ₂ < 1)
    (hT : ∀ x, T x = u₁ - T₂ (u₂ + T₁ x))
    (he₁ : e₁ = u₁ - T₂ e₂)
    (he₂ : e₂ = u₂ + T₁ e₁)
    (e₁₀ : X)
    (k : ℕ) :
    ‖T^[k] e₁₀ - e₁‖ ≤ (γ₁ * γ₂) ^ k * ‖e₁₀ - e₁‖ := by
  obtain rfl : T = fun x => u₁ - T₂ (u₂ + T₁ x) := funext hT
  -- `T_{u₁,u₂}` is a contraction, and fixes `e₁` (substitute `he₂` into `he₁`)
  have hcontr : ContractingWith (γ₁ * γ₂) fun x => u₁ - T₂ (u₂ + T₁ x) :=
    ⟨hγ, lipschitzOnWith_univ.1 (lipschitzConstant_le_iff.1
      (smallGain_lipschitzConstant_le hT₁ hT₂ u₁ u₂))⟩
  have hfix : IsFixedPt (fun x => u₁ - T₂ (u₂ + T₁ x)) e₁ := by
    simp only [IsFixedPt, ← he₂, ← he₁]
  -- Banach's geometric estimate
  simpa [dist_eq_norm] using hcontr.banach_geometricConvergence hfix e₁₀ k

/-- The outputs of the feedback iteration converge to the outputs of the interconnection.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 1.18(ii)
(Exercise E1.6). -/
@[blueprint "ctds:thm:incremental-small-gain:ii:outputs"
  (title := "Incremental small gain: convergence of the outputs")
  (statement := /-- In the setting of \cref{ctds:thm:incremental-small-gain:ii}, the outputs
    $T_1(e_1(k))$ and $T_2(e_2(k))$ converge to $y_1 = T_1(e_1)$ and $y_2 = T_2(e_2)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~1.18(ii)
    (Exercise~E1.6). -/)
  (proof := /-- $T_1$ and $T_2$ are continuous; apply \cref{ctds:thm:incremental-small-gain:ii}.
    -/)]
theorem smallGain_tendsto_outputs {T₁ T₂ T : X → X} {γ₁ γ₂ : ℝ≥0} {u₁ u₂ e₁ e₂ : X}
    (hT₁ : Lip T₁ ≤ γ₁)
    (hT₂ : Lip T₂ ≤ γ₂)
    (hγ : γ₁ * γ₂ < 1)
    (hT : ∀ x, T x = u₁ - T₂ (u₂ + T₁ x))
    (he₁ : e₁ = u₁ - T₂ e₂)
    (he₂ : e₂ = u₂ + T₁ e₁)
    (e₁₀ : X) :
    Tendsto (fun k => (T₁ (T^[k] e₁₀), T₂ (u₂ + T₁ (T^[k] e₁₀)))) atTop
      (𝓝 (T₁ e₁, T₂ e₂)) := by
  -- `T₁` and `T₂` are continuous; compose with the convergence of the feedback iteration
  have hT₁c : Continuous T₁ := (lipschitzOnWith_univ.1 (lipschitzConstant_le_iff.1 hT₁)).continuous
  have hT₂c : Continuous T₂ := (lipschitzOnWith_univ.1 (lipschitzConstant_le_iff.1 hT₂)).continuous
  exact ((hT₁c.prodMap hT₂c).tendsto (e₁, e₂)).comp (smallGain_tendsto hT₁ hT₂ hγ hT he₁ he₂ e₁₀)

/-- Incremental bound on the internal signals: the solutions for two input pairs differ by at most
`1 / (1 - γ₁ γ₂) [[1, γ₂], [γ₁, 1]]` times the input differences, entrywise.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 1.18(iii)
(Exercise E1.6). -/
@[blueprint "ctds:thm:incremental-small-gain:iii"
  (title := "Incremental small gain: bound on the internal signals")
  (statement := /-- Under the small gain condition, for two input pairs with solutions
    $e^{(1)}, e^{(2)}$, entrywise
    \[ \begin{bmatrix} \|e_1^{(1)} - e_1^{(2)}\| \\ \|e_2^{(1)} - e_2^{(2)}\| \end{bmatrix}
      \le \frac{1}{1 - \gamma_1 \gamma_2}
      \begin{bmatrix} 1 & \gamma_2 \\ \gamma_1 & 1 \end{bmatrix}
      \begin{bmatrix} \|u_1^{(1)} - u_1^{(2)}\| \\ \|u_2^{(1)} - u_2^{(2)}\| \end{bmatrix}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~1.18(iii)
    (Exercise~E1.6). -/)
  (proof := /-- Subtract the fixed-point equations: $\|e_1^{(1)} - e_1^{(2)}\| \le
    \|u_1^{(1)} - u_1^{(2)}\| + \gamma_2 \|u_2^{(1)} - u_2^{(2)}\| + \gamma_1 \gamma_2
    \|e_1^{(1)} - e_1^{(2)}\|$ and rearrange; the same argument on
    $e_2 = u_2 + T_1(u_1 - T_2(e_2))$ bounds $e_2$. -/)]
theorem smallGain_internal_le {T₁ T₂ : X → X} {γ₁ γ₂ : ℝ≥0} {u₁ u₂ e₁ e₂ u₁' u₂' e₁' e₂' : X}
    (hT₁ : Lip T₁ ≤ γ₁)
    (hT₂ : Lip T₂ ≤ γ₂)
    (hγ : γ₁ * γ₂ < 1)
    (he₁ : e₁ = u₁ - T₂ e₂)
    (he₂ : e₂ = u₂ + T₁ e₁)
    (he₁' : e₁' = u₁' - T₂ e₂')
    (he₂' : e₂' = u₂' + T₁ e₁') :
    ![‖e₁ - e₁'‖, ‖e₂ - e₂'‖] ≤
      (1 - γ₁ * γ₂ : ℝ)⁻¹ • (!![1, (γ₂ : ℝ); γ₁, 1] *ᵥ ![‖u₁ - u₁'‖, ‖u₂ - u₂'‖]) := by
  rw [lipschitzConstant_le_iff, lipschitzOnWith_univ] at hT₁ hT₂
  -- subtracting the loop equations: `‖Δe₁‖ ≤ ‖Δu₁‖ + γ₂ ‖Δe₂‖` and `‖Δe₂‖ ≤ ‖Δu₂‖ + γ₁ ‖Δe₁‖`
  have h₁ : ‖e₁ - e₁'‖ ≤ ‖u₁ - u₁'‖ + γ₂ * ‖e₂ - e₂'‖ := by
    simpa only [← dist_eq_norm, he₁, he₁'] using
      (dist_sub_sub_le _ _ _ _).trans (add_le_add le_rfl (hT₂.dist_le_mul e₂ e₂'))
  have h₂ : ‖e₂ - e₂'‖ ≤ ‖u₂ - u₂'‖ + γ₁ * ‖e₁ - e₁'‖ := by
    simpa only [← dist_eq_norm, he₂, he₂'] using
      (dist_add_add_le _ _ _ _).trans (add_le_add le_rfl (hT₁.dist_le_mul e₁ e₁'))
  -- substituting each bound into the other
  have h₁' : ‖e₁ - e₁'‖ ≤ ‖u₁ - u₁'‖ + γ₂ * ‖u₂ - u₂'‖ + γ₁ * γ₂ * ‖e₁ - e₁'‖ := by
    linarith [mul_le_mul_of_nonneg_left h₂ γ₂.coe_nonneg]
  have h₂' : ‖e₂ - e₂'‖ ≤ γ₁ * ‖u₁ - u₁'‖ + ‖u₂ - u₂'‖ + γ₁ * γ₂ * ‖e₂ - e₂'‖ := by
    linarith [mul_le_mul_of_nonneg_left h₁ γ₁.coe_nonneg]
  -- the two rows of the matrix inequality
  suffices ‖e₁ - e₁'‖ ≤ (1 - (γ₁ : ℝ) * γ₂)⁻¹ * (‖u₁ - u₁'‖ + ‖u₂ - u₂'‖ * γ₂) ∧
      ‖e₂ - e₂'‖ ≤ (1 - (γ₁ : ℝ) * γ₂)⁻¹ * (‖u₁ - u₁'‖ * γ₁ + ‖u₂ - u₂'‖) by
    simpa [Pi.le_def, Fin.forall_fin_two, mul_add] using this
  -- rearranging, since `1 - γ₁ γ₂ > 0`
  have hpos : 0 < 1 - (γ₁ : ℝ) * γ₂ := sub_pos.2 (mod_cast hγ)
  refine ⟨?_, ?_⟩ <;> rw [inv_mul_eq_div, le_div_iff₀ hpos] <;> linarith

/-- Incremental bound on the outputs: the outputs for two input pairs differ by at most
`1 / (1 - γ₁ γ₂) [[γ₁, γ₁ γ₂], [γ₁ γ₂, γ₂]]` times the input differences, entrywise.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 1.18(iii)
(Exercise E1.6). -/
@[blueprint "ctds:thm:incremental-small-gain:iii:outputs"
  (title := "Incremental small gain: bound on the outputs")
  (statement := /-- Under the small gain condition, for two input pairs with outputs
    $y^{(1)}, y^{(2)}$, entrywise
    \[ \begin{bmatrix} \|y_1^{(1)} - y_1^{(2)}\| \\ \|y_2^{(1)} - y_2^{(2)}\| \end{bmatrix}
      \le \frac{1}{1 - \gamma_1 \gamma_2}
      \begin{bmatrix} \gamma_1 & \gamma_1 \gamma_2 \\ \gamma_1 \gamma_2 & \gamma_2 \end{bmatrix}
      \begin{bmatrix} \|u_1^{(1)} - u_1^{(2)}\| \\ \|u_2^{(1)} - u_2^{(2)}\| \end{bmatrix}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~1.18(iii)
    (Exercise~E1.6). -/)
  (proof := /-- $\|y_i^{(1)} - y_i^{(2)}\| \le \gamma_i \|e_i^{(1)} - e_i^{(2)}\|$; apply
    \cref{ctds:thm:incremental-small-gain:iii}. -/)]
theorem smallGain_output_le {T₁ T₂ : X → X} {γ₁ γ₂ : ℝ≥0} {u₁ u₂ e₁ e₂ u₁' u₂' e₁' e₂' : X}
    (hT₁ : Lip T₁ ≤ γ₁)
    (hT₂ : Lip T₂ ≤ γ₂)
    (hγ : γ₁ * γ₂ < 1)
    (he₁ : e₁ = u₁ - T₂ e₂)
    (he₂ : e₂ = u₂ + T₁ e₁)
    (he₁' : e₁' = u₁' - T₂ e₂')
    (he₂' : e₂' = u₂' + T₁ e₁') :
    ![‖T₁ e₁ - T₁ e₁'‖, ‖T₂ e₂ - T₂ e₂'‖] ≤
      (1 - γ₁ * γ₂ : ℝ)⁻¹ •
        (!![(γ₁ : ℝ), γ₁ * γ₂; γ₁ * γ₂, γ₂] *ᵥ ![‖u₁ - u₁'‖, ‖u₂ - u₂'‖]) := by
  -- the two rows of the bound on the internal signals
  obtain ⟨hΔe₁, hΔe₂⟩ : ‖e₁ - e₁'‖ ≤ (1 - (γ₁ : ℝ) * γ₂)⁻¹ * (‖u₁ - u₁'‖ + ‖u₂ - u₂'‖ * γ₂) ∧
      ‖e₂ - e₂'‖ ≤ (1 - (γ₁ : ℝ) * γ₂)⁻¹ * (‖u₁ - u₁'‖ * γ₁ + ‖u₂ - u₂'‖) := by
    simpa [Pi.le_def, Fin.forall_fin_two, mul_add] using
      smallGain_internal_le hT₁ hT₂ hγ he₁ he₂ he₁' he₂'
  -- the two rows of the bound on the outputs
  suffices ‖T₁ e₁ - T₁ e₁'‖ ≤ (1 - (γ₁ : ℝ) * γ₂)⁻¹ * (‖u₁ - u₁'‖ * γ₁ + ‖u₂ - u₂'‖ * (γ₁ * γ₂)) ∧
      ‖T₂ e₂ - T₂ e₂'‖ ≤ (1 - (γ₁ : ℝ) * γ₂)⁻¹ * (‖u₁ - u₁'‖ * (γ₁ * γ₂) + ‖u₂ - u₂'‖ * γ₂) by
    simpa [Pi.le_def, Fin.forall_fin_two, mul_add] using this
  -- `‖Δyᵢ‖ ≤ γᵢ ‖Δeᵢ‖`, then the bound on `Δeᵢ`
  rw [lipschitzConstant_le_iff, lipschitzOnWith_univ] at hT₁ hT₂
  exact ⟨(hT₁.norm_sub_le e₁ e₁').trans
      ((mul_le_mul_of_nonneg_left hΔe₁ γ₁.coe_nonneg).trans_eq (by ring)),
    (hT₂.norm_sub_le e₂ e₂').trans
      ((mul_le_mul_of_nonneg_left hΔe₂ γ₂.coe_nonneg).trans_eq (by ring))⟩

end SmallGain
