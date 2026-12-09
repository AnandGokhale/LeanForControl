/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.MetricSpace.Basic
public import Architect
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Geodesics from metric midpoints

A set `S` of a metric space *has metric midpoints* if, with any two of its points `x, y`, it
contains a point `z` at distance `dist x y / 2` from both.  If `S` is moreover complete, any two
points of `S` are joined by a geodesic in `S`: a path `γ` in the subspace `S` from `x` to `y` with
`dist (γ s) (γ t) = |s - t| * dist x y`.  It is built at the dyadic parameters by repeated
midpoints; its value at `t` is the limit of the dyadic points just below `t`.

* `IsComplete.exists_geodesic_of_exists_midpoint` — the geodesic.
* `IsComplete.isPathConnected_of_exists_midpoint` — a nonempty complete set with metric midpoints
  is path-connected.

A closed set of a complete space is complete (`IsClosed.isComplete`).
-/

@[expose] public section

variable {X : Type*} [MetricSpace X] {S : Set X}

/-- The point with parameter `j / 2 ^ k` of the geodesic from `x` to `y`: level `0` is `x, y`; at
level `k + 1` the even points are those of level `k` and each odd point is the midpoint `m` of its
two neighbours. -/
private def dyadicPoint {T : Type*} (m : T → T → T) (x y : T) : ℕ → ℕ → T
  | 0, j => if j = 0 then x else y
  | k + 1, j => if Even j then dyadicPoint m x y k (j / 2)
      else m (dyadicPoint m x y k (j / 2)) (dyadicPoint m x y k (j / 2 + 1))

private lemma dyadicPoint_two_mul {T : Type*} {m : T → T → T} {x y : T} (k j : ℕ) :
    dyadicPoint m x y (k + 1) (2 * j) = dyadicPoint m x y k j := by
  simp [dyadicPoint]

private lemma dyadicPoint_two_mul_add_one {T : Type*} {m : T → T → T} {x y : T} (k j : ℕ) :
    dyadicPoint m x y (k + 1) (2 * j + 1) =
      m (dyadicPoint m x y k j) (dyadicPoint m x y k (j + 1)) := by
  rw [dyadicPoint, show (2 * j + 1) / 2 = j by omega]
  simp

private lemma dyadicPoint_zero {T : Type*} {m : T → T → T} {x y : T} (k : ℕ) :
    dyadicPoint m x y k 0 = x := by
  induction k with
  | zero => simp [dyadicPoint]
  | succ k ih => simpa [ih] using dyadicPoint_two_mul (m := m) (x := x) (y := y) k 0

private lemma dyadicPoint_two_pow {T : Type*} {m : T → T → T} {x y : T} (k : ℕ) :
    dyadicPoint m x y k (2 ^ k) = y := by
  induction k with
  | zero => simp [dyadicPoint]
  | succ k ih => rw [pow_succ', dyadicPoint_two_mul, ih]

/-- Consecutive points of level `k` are `dist x y / 2 ^ k` apart. -/
private lemma dist_dyadicPoint_succ {T : Type*} [MetricSpace T] {m : T → T → T} {x y : T}
    (hm : ∀ a b, dist (m a b) a = dist a b / 2 ∧ dist (m a b) b = dist a b / 2) :
    ∀ k j, j < 2 ^ k →
      dist (dyadicPoint m x y k j) (dyadicPoint m x y k (j + 1)) = dist x y / 2 ^ k
  | 0, j, hj => by
    obtain rfl : j = 0 := by simpa using hj
    simp [dyadicPoint]
  | k + 1, j, hj => by
    rw [pow_succ'] at hj
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
    · rw [dyadicPoint_two_mul, dyadicPoint_two_mul_add_one, dist_comm, (hm _ _).1,
        dist_dyadicPoint_succ hm k i (by omega), pow_succ]
      ring
    · rw [dyadicPoint_two_mul_add_one, show 2 * i + 1 + 1 = 2 * (i + 1) by ring,
        dyadicPoint_two_mul, (hm _ _).2, dist_dyadicPoint_succ hm k i (by omega), pow_succ]
      ring

/-- The triangle inequality along the chain of consecutive points of level `k`. -/
private lemma dist_dyadicPoint_le {T : Type*} [MetricSpace T] {m : T → T → T} {x y : T}
    (hm : ∀ a b, dist (m a b) a = dist a b / 2 ∧ dist (m a b) b = dist a b / 2)
    (k : ℕ) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 2 ^ k) :
    dist (dyadicPoint m x y k i) (dyadicPoint m x y k j) ≤ ((j : ℝ) - i) * (dist x y / 2 ^ k) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    calc _ ≤ dist (dyadicPoint m x y k i) (dyadicPoint m x y k j)
          + dist (dyadicPoint m x y k j) (dyadicPoint m x y k (j + 1)) := dist_triangle _ _ _
      _ ≤ ((j : ℝ) - i) * (dist x y / 2 ^ k) + dist x y / 2 ^ k :=
          add_le_add (ih (by omega)) (dist_dyadicPoint_succ hm k j (by omega)).le
      _ = _ := by push_cast; ring

/-- The distance identity at level `k`. -/
private lemma dist_dyadicPoint {T : Type*} [MetricSpace T] {m : T → T → T} {x y : T}
    (hm : ∀ a b, dist (m a b) a = dist a b / 2 ∧ dist (m a b) b = dist a b / 2)
    (k : ℕ) {i j : ℕ} (hi : i ≤ 2 ^ k) (hj : j ≤ 2 ^ k) :
    dist (dyadicPoint m x y k i) (dyadicPoint m x y k j) = |(i : ℝ) - j| * (dist x y / 2 ^ k) := by
  wlog hij : i ≤ j generalizing i j
  · rw [dist_comm, abs_sub_comm]
    exact this hj hi (by omega)
  rw [abs_of_nonpos (by simpa using hij), neg_sub]
  refine le_antisymm (dist_dyadicPoint_le hm k hij hj) ?_
  have h0 := dist_dyadicPoint_le (x := x) (y := y) hm k (Nat.zero_le i) hi
  have h1 := dist_dyadicPoint_le (x := x) (y := y) hm k hj le_rfl
  have h := dist_triangle4 (dyadicPoint m x y k 0) (dyadicPoint m x y k i)
    (dyadicPoint m x y k j) (dyadicPoint m x y k (2 ^ k))
  rw [dyadicPoint_zero] at h0 h
  rw [dyadicPoint_two_pow] at h1 h
  have hδ : dist x y = (2 : ℝ) ^ k * (dist x y / 2 ^ k) := by field_simp
  push_cast at h0 h1
  linarith

open Filter Topology in
/-- The geodesic in a complete space with metric midpoints: the limit, as `k → ∞`, of the dyadic
point of level `k` just below the parameter. -/
private lemma exists_geodesic_of_midpoint {T : Type*} [MetricSpace T] [CompleteSpace T]
    {m : T → T → T}
    (hm : ∀ a b, dist (m a b) a = dist a b / 2 ∧ dist (m a b) b = dist a b / 2) (x y : T) :
    ∃ γ : Path x y, ∀ s t, dist (γ s) (γ t) = |(s : ℝ) - t| * dist x y := by
  -- `a k t`: the index of the point of level `k` just below `t`
  set a : ℕ → unitInterval → ℕ := fun k t => ⌊(t : ℝ) * 2 ^ k⌋₊ with ha
  have ha_le (k : ℕ) (t : unitInterval) : a k t ≤ 2 ^ k :=
    (Nat.floor_le_floor (mul_le_of_le_one_left (by positivity) t.2.2)).trans
      (by exact_mod_cast (Nat.floor_natCast (R := ℝ) (2 ^ k)).le)
  have hcauchy (t : unitInterval) : CauchySeq fun k => dyadicPoint m x y k (a k t) := by
    refine cauchySeq_of_le_geometric_two (C := dist x y) fun k => ?_
    -- the index of level `k + 1` is `2 * a k t` or `2 * a k t + 1`
    have h1 : |((2 * a k t : ℕ) : ℝ) - a (k + 1) t| ≤ 1 := by
      have h : a k t = a (k + 1) t / 2 := by
        simp only [ha]
        rw [← Nat.floor_div_ofNat]
        congr 1
        ring
      rcases (by omega : a (k + 1) t = 2 * a k t ∨ a (k + 1) t = 2 * a k t + 1) with h | h <;>
        rw [h] <;> norm_num
    rw [← dyadicPoint_two_mul, dist_dyadicPoint hm (k + 1)
      (by rw [pow_succ']; exact Nat.mul_le_mul_left 2 (ha_le k t)) (ha_le (k + 1) t)]
    calc _ ≤ 1 * (dist x y / 2 ^ (k + 1)) := by gcongr
      _ = dist x y / 2 / 2 ^ k := by rw [pow_succ]; ring
  choose g hg using fun t => cauchySeq_tendsto_of_complete (hcauchy t)
  have hdist (s t : unitInterval) : dist (g s) (g t) = |(s : ℝ) - t| * dist x y := by
    refine tendsto_nhds_unique ((hg s).dist (hg t)) ?_
    simp_rw [dist_dyadicPoint hm _ (ha_le _ s) (ha_le _ t)]
    have hlim (t : unitInterval) : Tendsto (fun k => (a k t : ℝ) / 2 ^ k) atTop (𝓝 t) :=
      (tendsto_nat_floor_mul_div_atTop t.2.1).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    refine ((((hlim s).sub (hlim t)).abs).mul_const (dist x y)).congr fun k => ?_
    rw [← sub_div, abs_div, abs_of_pos (a := (2 : ℝ) ^ k) (by positivity)]
    ring
  refine ⟨{ toFun := g, continuous_toFun := ?_, source' := ?_, target' := ?_ }, hdist⟩
  · refine (LipschitzWith.of_dist_le_mul (K := ⟨dist x y, dist_nonneg⟩) fun s t => ?_).continuous
    rw [hdist, Subtype.dist_eq, Real.dist_eq, mul_comm]
    exact le_rfl
  · exact tendsto_nhds_unique (hg 0) (by simp [ha, dyadicPoint_zero])
  · refine tendsto_nhds_unique (hg 1) ?_
    have h (k : ℕ) : a k 1 = 2 ^ k := by simpa [ha] using Nat.floor_natCast (R := ℝ) (2 ^ k)
    simp [h, dyadicPoint_two_pow]

/-- **Metric midpoints give geodesics.**  If a complete set `S` of a metric space contains,
with any two of its points `x, y`, a point `z` with `dist z x = dist z y = dist x y / 2`, then any
two points `x, y ∈ S` are joined by a path `γ` in `S` (a path in the subspace `S`) with
`dist (γ s) (γ t) = |s - t| * dist x y` for all `s, t ∈ [0, 1]`. -/
@[blueprint "lem:isComplete-exists-geodesic-of-exists-midpoint"
  (title := "Metric midpoints give geodesics")
  (latexEnv := "lemma")
  (statement := /-- Let $S$ be a complete subset of a metric space $(X, d)$ such that for
    all $x, y \in S$ there is $z \in S$ with $d(z, x) = d(z, y) = d(x, y)/2$.  Then for all
    $x, y \in S$ there is a continuous $p : [0, 1] \to S$ with $p(0) = x$, $p(1) = y$ and
    \[
      d\bigl(p(\lambda), p(\nu)\bigr) = |\lambda - \nu| \, d(x, y)
      \qquad \text{for all } \lambda, \nu \in [0, 1].
    \]
    -/)
  (proof := /-- Let $\delta = d(x, y)$.  Set $p_0 = x$, $p_1 = y$ and, for $k \ge 1$ and odd
    $j < 2^k$, let $p_{j/2^k} \in S$ be a midpoint of $p_{(j-1)/2^k}$ and $p_{(j+1)/2^k}$ (both
    defined at level $k - 1$).  By induction on $k$, consecutive points satisfy
    $d(p_{j/2^k}, p_{(j+1)/2^k}) = \delta / 2^k$.  For dyadic $\lambda \le \nu$ in $[0, 1]$ with
    common denominator $2^k$, the triangle inequality along the chain of consecutive points
    gives $d(p_\lambda, p_\nu) \le (\nu - \lambda)\delta$; conversely
    $\delta \le d(p_0, p_\lambda) + d(p_\lambda, p_\nu) + d(p_\nu, p_1)
    \le \lambda\delta + d(p_\lambda, p_\nu) + (1 - \nu)\delta$ gives
    $d(p_\lambda, p_\nu) \ge (\nu - \lambda)\delta$.  For $\lambda \in [0, 1]$ let
    $j_k = \lfloor 2^k \lambda \rfloor$.  Then $j_{k+1} \in \{2 j_k, 2 j_k + 1\}$, so
    $d(p_{j_k/2^k}, p_{j_{k+1}/2^{k+1}}) \le \delta / 2^{k+1}$ and the sequence
    $(p_{j_k/2^k})_k$ is Cauchy in the complete set $S$; let $p(\lambda)$ be its limit.  Since
    $j_k / 2^k \to \lambda$, the distance identity at the dyadic points passes to the limit:
    $d(p(\lambda), p(\nu)) = |\lambda - \nu| \, \delta$.  In particular $p$ is continuous, and
    $p(0) = x$, $p(1) = y$ since $j_k = 0$ for $\lambda = 0$ and $j_k = 2^k$ for $\lambda = 1$.
    -/)]
theorem IsComplete.exists_geodesic_of_exists_midpoint
    (hS : IsComplete S)
    (hmid : ∀ x ∈ S, ∀ y ∈ S, ∃ z ∈ S, dist z x = dist x y / 2 ∧ dist z y = dist x y / 2)
    {x y : X}
    (hx : x ∈ S)
    (hy : y ∈ S) :
    ∃ γ : Path (⟨x, hx⟩ : S) ⟨y, hy⟩, ∀ s t, dist (γ s) (γ t) = |(s : ℝ) - t| * dist x y := by
  have := hS.completeSpace_coe
  choose m hmS hm using fun a b : S => hmid a a.2 b b.2
  exact exists_geodesic_of_midpoint (m := fun a b => ⟨m a b, hmS a b⟩) (fun a b => hm a b) _ _

/-- **A complete set with metric midpoints is path-connected**: a nonempty complete set `S` of a
metric space that contains, with any two of its points `x, y`, a point `z` with
`dist z x = dist z y = dist x y / 2`. -/
@[blueprint "lem:isComplete-isPathConnected-of-exists-midpoint"
  (title := "A complete set with metric midpoints is path-connected")
  (latexEnv := "lemma")
  (statement := /-- Let $S$ be a nonempty complete subset of a metric space $(X, d)$ such
    that for all $x, y \in S$ there is $z \in S$ with $d(z, x) = d(z, y) = d(x, y)/2$.  Then $S$
    is path-connected. -/)
  (proof := /-- Any two points of $S$ are joined by a path in $S$, by
    \cref{lem:isComplete-exists-geodesic-of-exists-midpoint}. -/)]
theorem IsComplete.isPathConnected_of_exists_midpoint
    (hS : IsComplete S)
    (hne : S.Nonempty)
    (hmid : ∀ x ∈ S, ∀ y ∈ S, ∃ z ∈ S, dist z x = dist x y / 2 ∧ dist z y = dist x y / 2) :
    IsPathConnected S := by
  rw [isPathConnected_iff_pathConnectedSpace]
  exact ⟨hne.to_subtype, fun a b => ⟨(hS.exists_geodesic_of_exists_midpoint hmid a.2 b.2).choose⟩⟩

end
