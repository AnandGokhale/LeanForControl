/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Architect

/-!
# Set-valued maps

A set-valued map is a function `F : α → Set β`, so Mathlib's `UpperHemicontinuous` and
`LowerHemicontinuous` apply to it.  This file adds the regularity notions that the right-hand sides
of differential inclusions `ẋ ∈ F(x)` need:

* `IsLocallyBounded F`: every point has a neighborhood over which the values of `F` lie in one
  bounded set.  The values over a compact set then lie in one bounded set
  (`IsLocallyBounded.isBounded_biUnion_of_isCompact`).
* `upperHemicontinuousAt_iff_forall_thickening`: at a point with a compact value, upper
  hemicontinuity is the condition that `F y` lies in every open `ε`-neighborhood of `F x` for `y`
  near `x`.
* `HausdorffLocallyLipschitz F`: `F` is locally Lipschitz for the Hausdorff distance.  Such a map
  is upper hemicontinuous at every point with a compact value
  (`HausdorffLocallyLipschitz.upperHemicontinuousAt`).
* `SetValuedOneSidedLipschitzOn L F C`: `⟪v - v', y - y'⟫ ≤ L ‖y - y'‖²` for all `y, y' ∈ C`,
  `v ∈ F y` and `v' ∈ F y'`, the condition that makes solutions of `ẋ ∈ F(x)` unique forward in
  time.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped NNReal ENNReal

variable {α β : Type*}

/-! ## Local boundedness -/

/-- A set-valued map `F` is **locally bounded** when every point `x` has a neighborhood `U` such
that the values `F y`, `y ∈ U`, all lie in one bounded set. -/
@[blueprint "def:isLocallyBounded"
  (title := "Locally bounded set-valued map")
  (statement := /-- Let $X$ be a topological space and $Y$ a metric space.  A map $F$ from $X$ to
    the subsets of $Y$ is \emph{locally bounded} when every $x \in X$ has a neighborhood $U$ such
    that $\bigcup_{y \in U} F(y)$ is bounded. -/)]
def IsLocallyBounded [TopologicalSpace α] [Bornology β] (F : α → Set β) : Prop :=
  ∀ x, ∃ U ∈ 𝓝 x, Bornology.IsBounded (⋃ y ∈ U, F y)

/-- The values of a locally bounded set-valued map over a compact set lie in one bounded set. -/
@[blueprint "lem:isLocallyBounded-isBounded-biUnion-of-isCompact"
  (title := "Locally bounded maps are bounded on compact sets")
  (latexEnv := "lemma")
  (statement := /-- If $F$ is locally bounded (\cref{def:isLocallyBounded}) and $K \subseteq X$
    is compact, then $\bigcup_{y \in K} F(y)$ is bounded. -/)
  (proof := /-- Finitely many of the neighborhoods $U$ of the definition cover $K$, and a finite
    union of bounded sets is bounded. -/)]
lemma IsLocallyBounded.isBounded_biUnion_of_isCompact [TopologicalSpace α] [Bornology β]
    {F : α → Set β} (hF : IsLocallyBounded F) {K : Set α} (hK : IsCompact K) :
    Bornology.IsBounded (⋃ y ∈ K, F y) := by
  choose U hU hUb using hF
  obtain ⟨t, -, htK⟩ := hK.elim_nhds_subcover U fun x _ => hU x
  refine ((Bornology.isBounded_biUnion_finset t).2 fun x _ => hUb x).subset ?_
  intro z hz
  obtain ⟨y, hyK, hzy⟩ := mem_iUnion₂.1 hz
  obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (htK hyK)
  exact mem_iUnion₂.2 ⟨x, hxt, mem_iUnion₂.2 ⟨y, hyx, hzy⟩⟩

/-! ## Upper hemicontinuity in `ε`-`δ` form -/

/-- **Upper hemicontinuity at a point with a compact value, in `ε`-`δ` form.**  If `F x` is
compact, `F` is upper hemicontinuous at `x` if and only if, for every `ε > 0`, `F y` lies in the
open `ε`-neighborhood of `F x` for all `y` near `x`.  In a normed space that neighborhood is
`F x + B(0, ε)`. -/
@[blueprint "lem:upperHemicontinuousAt-iff-forall-thickening"
  (title := "Upper hemicontinuity in epsilon-delta form")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a topological space, $Y$ a metric space, $F$ a map from $X$ to the
    subsets of $Y$, and $x \in X$ with $F(x)$ compact.  Then $F$ is upper hemicontinuous at $x$
    (for every open $W \supseteq F(x)$, $F(y) \subseteq W$ for all $y$ near $x$) if and only if,
    for every $\varepsilon > 0$, $F(y)$ lies in the open $\varepsilon$-neighborhood of $F(x)$ for
    all $y$ near $x$. -/)
  (proof := /-- The open $\varepsilon$-neighborhood of $F(x)$ is open and contains $F(x)$.
    Conversely, an open set containing the compact set $F(x)$ contains one of its open
    $\varepsilon$-neighborhoods. -/)]
lemma upperHemicontinuousAt_iff_forall_thickening [TopologicalSpace α] [PseudoMetricSpace β]
    {F : α → Set β} {x : α} (hx : IsCompact (F x)) :
    UpperHemicontinuousAt F x ↔ ∀ ε > 0, ∀ᶠ y in 𝓝 x, F y ⊆ thickening ε (F x) := by
  rw [upperHemicontinuousAt_iff_forall_isOpen]
  refine ⟨fun h ε hε => h _ isOpen_thickening (self_subset_thickening hε _), fun h u hu hxu => ?_⟩
  obtain ⟨δ, hδ, hδu⟩ := hx.exists_thickening_subset_open hu hxu
  filter_upwards [h δ hδ] with y hy using hy.trans hδu

/-! ## Lipschitz set-valued maps -/

/-- A set-valued map `F` is **locally Lipschitz for the Hausdorff distance** when every point has
a neighborhood `U` and a constant `K` with `hausdorffEDist (F y) (F y') ≤ K * edist y y'` for all
`y, y' ∈ U`.  For closed values this is the inclusion `F y ⊆ F y' + K ‖y - y'‖ B̄(0, 1)` for all
`y, y' ∈ U`. -/
@[blueprint "def:hausdorffLocallyLipschitz"
  (title := "Locally Lipschitz set-valued map")
  (statement := /-- Let $X$ and $Y$ be metric spaces.  A map $F$ from $X$ to the subsets of $Y$ is
    \emph{locally Lipschitz} when every $x \in X$ has a neighborhood $U$ and a constant
    $K \ge 0$ such that
    \[ d_H\bigl(F(y), F(y')\bigr) \le K\, d(y, y'), \qquad y, y' \in U, \]
    where $d_H$ is the Hausdorff distance, with values in $[0, +\infty]$.  For closed values this
    is the inclusion $F(y) \subseteq F(y') + K\, d(y, y')\, \bar B(0, 1)$ in a normed space. -/)]
def HausdorffLocallyLipschitz [PseudoEMetricSpace α] [PseudoEMetricSpace β] (F : α → Set β) :
    Prop :=
  ∀ x, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ y' ∈ U,
    hausdorffEDist (F y) (F y') ≤ K * edist y y'

/-- **A locally Lipschitz set-valued map is upper hemicontinuous** at every point where its value
is compact. -/
@[blueprint "lem:hausdorffLocallyLipschitz-upperHemicontinuousAt"
  (title := "Locally Lipschitz set-valued maps are upper hemicontinuous")
  (latexEnv := "lemma")
  (statement := /-- If $F$ is locally Lipschitz (\cref{def:hausdorffLocallyLipschitz}) and
    $F(x)$ is compact, then $F$ is upper hemicontinuous at $x$. -/)
  (proof := /-- For $y$ near $x$ every point of $F(y)$ is within $K\, d(y, x)$ of $F(x)$, which is
    less than any given $\varepsilon > 0$ once $y$ is close enough to $x$.  Conclude with
    \cref{lem:upperHemicontinuousAt-iff-forall-thickening}. -/)]
lemma HausdorffLocallyLipschitz.upperHemicontinuousAt [PseudoMetricSpace α] [PseudoMetricSpace β]
    {F : α → Set β} (hF : HausdorffLocallyLipschitz F) {x : α} (hx : IsCompact (F x)) :
    UpperHemicontinuousAt F x := by
  rw [upperHemicontinuousAt_iff_forall_thickening hx]
  intro ε hε
  obtain ⟨K, U, hU, hK⟩ := hF x
  have hlim : Tendsto (fun y => (K : ℝ≥0∞) * edist y x) (𝓝 x) (𝓝 ((K : ℝ≥0∞) * 0)) := by
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.coe_ne_top)
    simpa using (tendsto_id (x := 𝓝 x)).edist (tendsto_const_nhds (x := x))
  rw [mul_zero] at hlim
  filter_upwards [hU, (tendsto_order.1 hlim).2 _ (ENNReal.ofReal_pos.2 hε)] with y hyU hy z hz
  have hH := hK y hyU x (mem_of_mem_nhds hU)
  rw [mem_thickening_iff_infEDist_lt]
  exact (infEDist_le_hausdorffEDist_of_mem hz).trans_lt (hH.trans_lt hy)

/-- A set-valued map `F` on a real inner product space is **one-sided Lipschitz on `C` with
constant `L`** when `⟪v - v', y - y'⟫ ≤ L ‖y - y'‖²` for all `y, y' ∈ C`, `v ∈ F y` and
`v' ∈ F y'`.  The constant `L` may be negative. -/
@[blueprint "def:setValuedOneSidedLipschitzOn"
  (title := "One-sided Lipschitz set-valued map")
  (statement := /-- Let $E$ be a real inner product space, $C \subseteq E$ and $L \in \mathbb{R}$.
    A map $F$ from $E$ to the subsets of $E$ is \emph{one-sided Lipschitz on $C$ with constant
    $L$} when
    \[ \langle v - v', y - y' \rangle \le L \|y - y'\|^2 \]
    for all $y, y' \in C$, $v \in F(y)$ and $v' \in F(y')$.  The constant $L$ may be negative. -/)]
def SetValuedOneSidedLipschitzOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (F : E → Set E) (C : Set E) : Prop :=
  ∀ y ∈ C, ∀ y' ∈ C, ∀ v ∈ F y, ∀ v' ∈ F y', inner ℝ (v - v') (y - y') ≤ L * ‖y - y'‖ ^ 2

end
