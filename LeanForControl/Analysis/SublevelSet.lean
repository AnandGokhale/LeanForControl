/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Order.Filter.AtTopBot.Basic
public import LeanForControl.Analysis.PositiveDefinite
public import Architect

/-!
# Sublevel sets of radially unbounded functions

A continuous function on a proper normed space that tends to `∞` as `‖x‖ → ∞` has compact
sublevel sets `{x | V x ≤ c}`.  Theorems that need compact sublevel sets take them as a
hypothesis; this lemma supplies it from radial unboundedness.

`HasCompactSublevelsOn V C` says that every sublevel set `{x ∈ C | V x ≤ b}` is compact: `V` is
*proper on `C`*.  Radial unboundedness is Mathlib's `Tendsto V (cobounded E) atTop`.
-/

@[expose] public section

open Set Filter Bornology

/-- **Sublevel sets of a radially unbounded function are compact.** -/
@[blueprint "lem:isCompact-sublevel-set"
  (title := "Sublevel sets of a radially unbounded function are compact")
  (latexEnv := "lemma")
  (statement := /-- Let $E$ be a proper normed space.  If $V : E \to \mathbb{R}$ is continuous
    and radially unbounded ($V(x) \to \infty$ as $\|x\| \to \infty$), then every sublevel set
    $\{x \mid V(x) \le c\}$ is compact. -/)
  (proof := /-- Closed: it is $V^{-1}((-\infty, c])$, with $V$ continuous.  Bounded: radial
    unboundedness gives a compact $K$ off which $V > c$, so the sublevel set lies in $K$.
    Compact: closed and bounded in a proper space. -/)]
lemma isCompact_sublevel_set {E : Type*} [NormedAddCommGroup E] [ProperSpace E] {V : E → ℝ}
    (hcont : Continuous V) (hradial : Tendsto V (cobounded E) atTop) (c : ℝ) :
    IsCompact {x | V x ≤ c} := by
  apply Metric.isCompact_of_isClosed_isBounded (isClosed_Iic.preimage hcont)
  rw [Metric.cobounded_eq_cocompact] at hradial
  obtain ⟨K, hK_compact, hK⟩ := mem_cocompact.mp (hradial (eventually_gt_atTop c))
  exact hK_compact.isBounded.subset fun x (hx : V x ≤ c) =>
    by_contra fun hxK => (hK hxK).not_ge hx

/-- `V` has **compact sublevel sets on `C`**, or is *proper on `C`*: for every `b`, the sublevel
set `{x ∈ C | V x ≤ b}` is compact.  `C = univ` is properness on the whole space.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 2.2.1. -/
@[blueprint "ctds:sec:sets+functions:proper"
  (title := "Proper functions")
  (statement := /-- A function $V : E \to \mathbb{R}$ is \emph{proper on} a set
    $C \subseteq E$ if, for every $b \in \mathbb{R}$, the $b$-sublevel set
    $\{x \in C : V(x) \le b\}$ is compact.  It is \emph{proper} if it is proper on $E$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~2.2.1. -/)]
def HasCompactSublevelsOn {E : Type*} [TopologicalSpace E] (V : E → ℝ) (C : Set E) : Prop :=
  ∀ b : ℝ, IsCompact {x ∈ C | V x ≤ b}

/-- A function proper on `D` is proper on every closed subset of `D`. -/
@[blueprint "lem:hasCompactSublevelsOn-of-isClosed-subset"
  (title := "Properness on a closed subset")
  (latexEnv := "lemma")
  (statement := /-- If $V$ is proper on $D$ (\cref{ctds:sec:sets+functions:proper}) and
    $C \subseteq D$ is closed, then $V$ is proper on $C$. -/)
  (proof := /-- $\{x \in C : V(x) \le b\}$ is the intersection of the compact set
    $\{x \in D : V(x) \le b\}$ with the closed set $C$. -/)]
lemma HasCompactSublevelsOn.of_isClosed_subset {E : Type*} [TopologicalSpace E] {V : E → ℝ}
    {C D : Set E}
    (hV : HasCompactSublevelsOn V D)
    (hCD : C ⊆ D)
    (hC : IsClosed C) :
    HasCompactSublevelsOn V C := by
  intro b
  have : {x ∈ C | V x ≤ b} = {x ∈ D | V x ≤ b} ∩ C := by
    ext x
    exact ⟨fun h => ⟨⟨hCD h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  rw [this]
  exact (hV b).inter_right hC

/-- **Small sublevel sets lie in small balls**: if `V` has compact sublevel sets on `C` and is
positive definite about `x₀` on `C`, then every ball about `x₀` contains a sublevel set
`{x ∈ C | V x ≤ b}` with `b > 0`. -/
@[blueprint "lem:hasCompactSublevelsOn-exists-pos-sublevel-subset-ball"
  (title := "Small sublevel sets lie in small balls")
  (latexEnv := "lemma")
  (statement := /-- Let $V$ be proper on $C$ (\cref{ctds:sec:sets+functions:proper}) and
    positive definite about $x_0$ on $C$ (\cref{def:isPositiveDefiniteOn}).  For every
    $\varepsilon > 0$ there is $b > 0$ such that $\{x \in C : V(x) \le b\}$ lies in the open
    ball of radius $\varepsilon$ about $x_0$. -/)
  (proof := /-- The points of the compact set $\{x \in C : V(x) \le 1\}$ outside the open
    $\varepsilon$-ball form a compact set on which $V$ is continuous and positive, so $V \ge m$
    there for some $m > 0$.  Take $b = \min(1, m/2)$. -/)]
lemma HasCompactSublevelsOn.exists_pos_sublevel_subset_ball {E : Type*} [MetricSpace E]
    {V : E → ℝ}
    {C : Set E}
    {x₀ : E}
    (hV_proper : HasCompactSublevelsOn V C)
    (hV : IsPositiveDefiniteOn V x₀ C)
    {ε : ℝ}
    (hε : 0 < ε) :
    ∃ b > 0, {x ∈ C | V x ≤ b} ⊆ Metric.ball x₀ ε := by
  obtain ⟨m, hm, h_le⟩ := ((hV_proper 1).diff Metric.isOpen_ball).exists_forall_le' (a := 0)
    (hV.1.mono fun y hy => hy.1.1) fun y hy =>
      hV.2.2 y hy.1.1 fun h => hy.2 (h ▸ Metric.mem_ball_self hε : y ∈ Metric.ball x₀ ε)
  refine ⟨min 1 (m / 2), lt_min one_pos (half_pos hm), fun y hy => by_contra fun hy' => ?_⟩
  have := h_le y ⟨⟨hy.1, hy.2.trans (min_le_left _ _)⟩, hy'⟩
  linarith [hy.2.trans (min_le_right _ _)]

/-- **Proper and radially unbounded functions.**  On a proper normed space, a continuous function
is proper exactly when it is radially unbounded.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 2.1. -/
@[blueprint "ctds:lemma:proper+radially-unbounded"
  (title := "Proper and radially unbounded functions")
  (latexEnv := "lemma")
  (statement := /-- Let $E$ be a proper normed space, for instance $\mathbb{R}^n$.  A continuous
    function $V : E \to \mathbb{R}$ is proper (\cref{ctds:sec:sets+functions:proper}) if and
    only if it is radially unbounded: $V(x) \to \infty$ as $\|x\| \to \infty$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~2.1. -/)
  (proof := /-- Each sublevel set is closed, because $V$ is continuous, so $V$ is proper if and
    only if each sublevel set is bounded.  If $V$ is radially unbounded, its sublevel sets are
    compact by \cref{lem:isCompact-sublevel-set}.  Conversely, if every sublevel set
    $\{V \le b\}$ is bounded, then $V > b$ outside a bounded set, for every $b$: this is
    $V(x) \to +\infty$ as $x$ leaves every bounded set. -/)]
theorem hasCompactSublevelsOn_univ_iff_tendsto_cobounded {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {V : E → ℝ}
    (hV : Continuous V) :
    HasCompactSublevelsOn V univ ↔ Tendsto V (cobounded E) atTop := by
  refine ⟨fun h => ?_, fun h b => ?_⟩
  · refine tendsto_atTop.2 fun b => ?_
    have hb : IsBounded {x | V x ≤ b} := (h b).isBounded.subset fun x hx => ⟨mem_univ x, hx⟩
    filter_upwards [isBounded_def.1 hb] with x hx using (not_le.1 (show ¬ V x ≤ b from hx)).le
  · simpa using isCompact_sublevel_set hV h b
