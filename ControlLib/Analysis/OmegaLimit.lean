/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Architect

/-!
# The ω-limit set of a curve or sequence

The ω-limit set `ω(φ)` of `φ : τ → X` is the set of points `φ` returns arbitrarily close to,
arbitrarily late: the cluster points of `φ` along `atTop`.  The index `τ` is any preorder, so the
same set serves a curve (`τ = ℝ`, continuous time) and a sequence (`τ = ℕ`, discrete time).  It is
Mathlib's `omegaLimit` for the one-element family (`omegaLimitSet_eq_omegaLimit`); stated as a set
of cluster points it reads as what it is.

Nothing here is about differential or difference equations; these are the topological facts
LaSalle's invariance principle and the convergence theorems for nonexpansive systems use.

## Main declarations

* `omegaLimitSet` and `mem_omegaLimitSet_iff` — the ω-limit set and its membership criterion.
* `omegaLimitSet_eq_omegaLimit` — it is Mathlib's `omegaLimit` of the one-element family.
* `eq_of_tendsto_of_mem_omegaLimitSet` — if `g(φ(t)) → L`, then `g = L` at every point of
  `ω(φ)` where `g` is continuous.
* `omegaLimitSet_subset_of_eventually_mem` — if `φ` is eventually in a closed set, so is its
  ω-limit set.
* `tendsto_nhdsSet_of_omegaLimitSet_subset` — `φ` eventually in a compact set converges to every
  set containing its ω-limit set.
* `Filter.tendsto_add_atTop_iff` — a time shift does not change a limit at `+∞`.
* `nonempty_omegaLimitSet_of_isBounded`, `isCompact_omegaLimitSet_of_isBounded`,
  `tendsto_infDist_omegaLimitSet_of_isBounded` — in a proper metric space, a bounded curve or
  sequence has a nonempty compact ω-limit set, which it approaches.
* `exists_tendsto_infDist_of_tendsto_infDist_iUnion`, `exists_tendsto_of_tendsto_infDist_finite` —
  a continuous curve approaching finitely many disjoint compact sets approaches one of them, and
  one approaching a finite set converges to one of its points.
* `exists_tendsto_of_tendsto_dist` — **Opial's lemma**: if the distance from `φ(t)` to every
  point of a nonempty set `S` converges and `ω(φ) ⊆ S`, then `φ` converges to a point of `S`.
* `tendsto_infDist_of_antitoneOn`, `exists_tendsto_of_antitoneOn_dist` — a curve whose distance
  to `S` does not increase approaches `S` as soon as `ω(φ)` meets `S`; one whose distance to every
  point of a closed `S` does not increase (Fejér monotone) and which approaches `S` converges to a
  point of `S`.
-/

@[expose] public section

open Filter Set Topology

variable {τ X : Type*} [Preorder τ] [TopologicalSpace X]

/-- The ω-limit set of `φ : τ → X`: the cluster points of `φ` as `t → ∞`, the points `φ`
returns arbitrarily close to, arbitrarily late. -/
@[blueprint "def:omegaLimitSet"
  (title := "$\\omega$-limit set")
  (statement := /-- The \emph{$\omega$-limit set} of $\varphi : \tau \to X$, for $\tau$ a
    preordered index set such as $\mathbb{R}$ or $\mathbb{N}$, is the set of cluster points of
    $\varphi$ as $t \to \infty$: the points $y$ such that $\varphi(t)$ is frequently in every
    neighbourhood of $y$ as $t \to \infty$.  When the index set is nonempty and directed, as
    $\mathbb{R}$ and $\mathbb{N}$ are,
    \[
      \omega(\varphi) = \bigcap_{T \in \tau} \overline{\{\varphi(t) : t \ge T\}}.
    \] -/)]
def omegaLimitSet (φ : τ → X) : Set X :=
  {y | MapClusterPt y atTop φ}

/-- Membership unfolded: `y` is an ω-limit point of `φ` exactly when `φ` is frequently in every
neighbourhood of `y`. -/
@[blueprint "lem:mem-omegaLimitSet-iff"
  (title := "Membership in the $\\omega$-limit set")
  (latexEnv := "lemma")
  (statement := /-- $y \in \omega(\varphi)$ (\cref{def:omegaLimitSet}) if and only if for every
    neighbourhood $U$ of $y$ there are arbitrarily large $t$ with $\varphi(t) \in U$. -/)]
lemma mem_omegaLimitSet_iff {φ : τ → X} {y : X} :
    y ∈ omegaLimitSet φ ↔ ∀ U ∈ 𝓝 y, ∃ᶠ t in atTop, φ t ∈ U :=
  mapClusterPt_iff_frequently

/-- The ω-limit set of `φ` is Mathlib's `omegaLimit` of the family with one member, `φ`, indexed
by `Unit`. -/
@[blueprint "lem:omegaLimitSet-eq-omegaLimit"
  (title := "The $\\omega$-limit set as Mathlib's $\\omega$-limit")
  (latexEnv := "lemma")
  (statement := /-- \cref{def:omegaLimitSet} is the $\omega$-limit, in the sense of topological
    dynamics, of the one-member family $\{\varphi\}$. -/)]
lemma omegaLimitSet_eq_omegaLimit (φ : τ → X) :
    omegaLimitSet φ = omegaLimit atTop (fun (t : τ) (_ : Unit) => φ t) univ := by
  ext y
  rw [mem_omegaLimitSet_iff, mem_omegaLimit_iff_frequently]
  refine forall₂_congr fun U _ => ⟨fun h => h.mono fun t ht => ⟨(), by simpa using ht⟩,
    fun h => h.mono fun t ht => ?_⟩
  obtain ⟨_, -, ht⟩ := ht
  exact ht

/-- If `g(φ(t)) → L` and `g` is continuous at a point `y` of `ω(φ)`, then `g(y) = L`: `g(y)` is a
cluster point of `g ∘ φ`, which converges to `L`. -/
@[blueprint "lem:eq-of-tendsto-of-mem-omegaLimitSet"
  (title := "A limit of $g \\circ \\varphi$ is the value of $g$ on $\\omega(\\varphi)$")
  (latexEnv := "lemma")
  (statement := /-- Let $Y$ be Hausdorff, $g : X \to Y$, and
    $g(\varphi(t)) \to L$ as $t \to \infty$.  Then $g(y) = L$ for every
    $y \in \omega(\varphi)$ (\cref{def:omegaLimitSet}) at which $g$ is continuous. -/)
  (proof := /-- $g(y)$ is a cluster point of $g \circ \varphi$, which converges to $L$; in a
    Hausdorff space the two coincide. -/)]
lemma eq_of_tendsto_of_mem_omegaLimitSet {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {φ : τ → X} {g : X → Y} {L : Y} {y : X} (hg : ContinuousAt g y)
    (h_lim : Tendsto (g ∘ φ) atTop (𝓝 L)) (hy : y ∈ omegaLimitSet φ) : g y = L :=
  eq_of_nhds_neBot ((hy.continuousAt_comp hg).clusterPt.neBot.mono
    (inf_le_inf_left _ h_lim))

/-- If `φ` is eventually in a closed set `Ω`, so is its ω-limit set. -/
@[blueprint "lem:omegaLimitSet-subset-of-eventually-mem"
  (title := "The $\\omega$-limit set of a curve trapped in a closed set")
  (latexEnv := "lemma")
  (statement := /-- If $\Omega$ is closed and $\varphi(t) \in \Omega$ for all large $t$, then
    $\omega(\varphi) \subseteq \Omega$. -/)
  (proof := /-- A point outside $\Omega$ has the open neighbourhood $X \setminus \Omega$, which
    $\varphi$ eventually avoids. -/)]
lemma omegaLimitSet_subset_of_eventually_mem {φ : τ → X} {Ω : Set X} (hΩ : IsClosed Ω)
    (h_ev : ∀ᶠ t in atTop, φ t ∈ Ω) : omegaLimitSet φ ⊆ Ω := fun y hy => by
  by_contra hyΩ
  obtain ⟨t, h_out, h_in⟩ :=
    ((mem_omegaLimitSet_iff.mp hy _ (hΩ.isOpen_compl.mem_nhds hyΩ)).and_eventually h_ev).exists
  exact h_out h_in

/-- **A time shift does not change a limit at `+∞`**: in an ordered additive group such as `ℝ`,
`t ↦ φ(t + k)` tends to `l` as `t → ∞` exactly when `φ` does.  Mathlib's
`Filter.tendsto_add_atTop_iff_nat` is the case of `ℕ`. -/
@[blueprint "lem:filter-tendsto-add-atTop-iff"
  (title := "A time shift does not change a limit at infinity")
  (latexEnv := "lemma")
  (statement := /-- Let $\alpha$ be an ordered additive group, for instance $\mathbb{R}$, let
    $\varphi$ be a function on $\alpha$ and $k \in \alpha$.  Then $\varphi(t + k) \to l$ as
    $t \to \infty$ if and only if $\varphi(t) \to l$ as $t \to \infty$. -/)
  (proof := /-- The map $t \mapsto t + k$ sends the filter at $+\infty$ onto itself. -/)]
theorem Filter.tendsto_add_atTop_iff {α β : Type*} [AddCommGroup α] [PartialOrder α]
    [IsOrderedAddMonoid α] [IsDirectedOrder α] {φ : α → β} {l : Filter β} (k : α) :
    Tendsto (fun t => φ (t + k)) atTop l ↔ Tendsto φ atTop l :=
  show Tendsto (φ ∘ fun t => t + k) atTop l ↔ Tendsto φ atTop l by
    rw [← tendsto_map'_iff, map_add_atTop_eq]

/-- If `φ` is eventually in a compact set, it converges to every set `M` containing its ω-limit
set: it is eventually inside each open neighbourhood of `M`. -/
@[blueprint "lem:tendsto-nhdsSet-of-omegaLimitSet-subset"
  (title := "Convergence to a set containing the $\\omega$-limit set")
  (latexEnv := "lemma")
  (statement := /-- If $\varphi(t)$ lies in a compact set for all large $t$ and
    $\omega(\varphi) \subseteq M$, then $\varphi(t) \to M$: for every open $W \supseteq M$,
    $\varphi(t) \in W$ for all large $t$. -/)
  (proof := /-- Mathlib's
    \texttt{eventually\_mapsTo\_of\_isCompact\_absorbing\_of\_isOpen\_of\_omegaLimit\_subset}
    (\cref{lem:omegaLimitSet-eq-omegaLimit}): a family eventually absorbed by a compact set is
    eventually inside every open set containing its $\omega$-limit set. -/)]
lemma tendsto_nhdsSet_of_omegaLimitSet_subset [T2Space X] {φ : τ → X} {K M : Set X}
    (hK : IsCompact K) (h_ev : ∀ᶠ t in atTop, φ t ∈ K) (hM : omegaLimitSet φ ⊆ M) :
    Tendsto φ atTop (𝓝ˢ M) := by
  rw [tendsto_def]
  intro U hU
  obtain ⟨W, hW_open, hMW, hWU⟩ := mem_nhdsSet_iff_exists.mp hU
  have h_W : ∀ᶠ t in atTop, MapsTo (fun (_ : Unit) => φ t) univ W :=
    eventually_mapsTo_of_isCompact_absorbing_of_isOpen_of_omegaLimit_subset atTop
      (fun (t : τ) (_ : Unit) => φ t) univ hK (h_ev.mono fun t ht _ _ => ht) hW_open
      (omegaLimitSet_eq_omegaLimit φ ▸ hM.trans hMW)
  exact h_W.mono fun t ht => hWU (ht (mem_univ ()))

/-! ## Bounded curves

In a proper metric space (closed balls are compact, as in a finite-dimensional normed space) a
curve or sequence that is bounded from some time on has a nonempty compact ω-limit set, and it
approaches that set. -/

section Bounded

open Metric

variable {X : Type*} [MetricSpace X] [ProperSpace X]

/-- **The ω-limit set of a bounded curve is nonempty**: in a proper metric space, a curve or
sequence bounded on `[t₀, ∞)` has a point in its ω-limit set.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.1 (i). -/
@[blueprint "ctds:ex:omegalimit-weakly-contracting:i:nonempty"
  (title := "The $\\omega$-limit set of a bounded curve is nonempty")
  (statement := /-- Let $X$ be a proper metric space (closed balls are compact), let the index
    set $\tau$ be directed, as $\mathbb{R}$ and $\mathbb{N}$ are, and let $x : \tau \to X$ with
    $\{x(t) : t \ge t_0\}$ bounded.  Then the $\omega$-limit set $\omega(x)$
    (\cref{def:omegaLimitSet}) is nonempty.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.1~(i). -/)
  (proof := /-- The closure $K$ of $\{x(t) : t \ge t_0\}$ is compact, being closed and bounded in
    a proper space, and contains $x(t)$ for every $t \ge t_0$.  The index set being nonempty and
    directed, $t \to \infty$ is a proper filter, and $x(t)$ is frequently in $K$; by
    compactness of $K$, $x$ has a cluster point in $K$, which is a point of $\omega(x)$. -/)]
theorem nonempty_omegaLimitSet_of_isBounded [IsDirectedOrder τ] {x : τ → X} {t₀ : τ}
    (hbdd : Bornology.IsBounded (x '' Ici t₀)) :
    (omegaLimitSet x).Nonempty := by
  have : Nonempty τ := ⟨t₀⟩
  obtain ⟨y, -, hy⟩ := hbdd.isCompact_closure.exists_mapClusterPt_of_frequently
    ((eventually_ge_atTop t₀).mono fun _ ht => subset_closure (mem_image_of_mem x ht)).frequently
  exact ⟨y, hy⟩

/-- **The ω-limit set of a bounded curve is compact**: in a proper metric space, a curve or
sequence bounded on `[t₀, ∞)` has a compact ω-limit set.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.1 (i). -/
@[blueprint "ctds:ex:omegalimit-weakly-contracting:i:compact"
  (title := "The $\\omega$-limit set of a bounded curve is compact")
  (statement := /-- Let $X$ be a proper metric space (closed balls are compact) and
    $x : \tau \to X$ with $\{x(t) : t \ge t_0\}$ bounded.  Then the $\omega$-limit set $\omega(x)$
    (\cref{def:omegaLimitSet}) is compact.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.1~(i). -/)
  (proof := /-- The closure $K$ of $\{x(t) : t \ge t_0\}$ is compact, being closed and bounded in
    a proper space, and $x(t) \in K$ for every $t \ge t_0$, so $\omega(x) \subseteq K$
    (\cref{lem:omegaLimitSet-subset-of-eventually-mem}).  The $\omega$-limit set is closed,
    as an $\omega$-limit in the sense of topological dynamics
    (\cref{lem:omegaLimitSet-eq-omegaLimit}); a closed subset of a compact set is compact. -/)]
theorem isCompact_omegaLimitSet_of_isBounded {x : τ → X} {t₀ : τ}
    (hbdd : Bornology.IsBounded (x '' Ici t₀)) :
    IsCompact (omegaLimitSet x) :=
  hbdd.isCompact_closure.of_isClosed_subset
    (omegaLimitSet_eq_omegaLimit x ▸ isClosed_omegaLimit _ _ _)
    (omegaLimitSet_subset_of_eventually_mem isClosed_closure
      ((eventually_ge_atTop t₀).mono fun _ ht => subset_closure (mem_image_of_mem x ht)))

/-- **A bounded curve approaches its ω-limit set**: in a proper metric space, a curve or sequence
bounded on `[t₀, ∞)` satisfies `infDist (x t) (ω(x)) → 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.1 (iii). -/
@[blueprint "ctds:ex:omegalimit-weakly-contracting:iii"
  (title := "A bounded curve approaches its $\\omega$-limit set")
  (statement := /-- Let $X$ be a proper metric space (closed balls are compact) and
    $x : \tau \to X$ with $\{x(t) : t \ge t_0\}$ bounded.  Then $x$ approaches its
    $\omega$-limit set (\cref{def:omegaLimitSet}):
    \[ \operatorname{dist}\bigl(x(t), \omega(x)\bigr) \to 0 \quad \text{as } t \to \infty. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.1~(iii). -/)
  (proof := /-- The closure $K$ of $\{x(t) : t \ge t_0\}$ is compact, being closed and bounded in
    a proper space, and contains $x(t)$ for every $t \ge t_0$.  So $x$ is eventually inside
    every open set containing $\omega(x)$
    (\cref{lem:tendsto-nhdsSet-of-omegaLimitSet-subset}), in particular inside the open
    $\varepsilon$-neighbourhood $\{y : \operatorname{dist}(y, \omega(x)) < \varepsilon\}$ for
    every $\varepsilon > 0$.  (If $\omega(x)$ is empty, the distance to it is $0$ by
    convention.) -/)]
theorem tendsto_infDist_omegaLimitSet_of_isBounded {x : τ → X} {t₀ : τ}
    (hbdd : Bornology.IsBounded (x '' Ici t₀)) :
    Tendsto (fun t => infDist (x t) (omegaLimitSet x)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun t => ha.trans_le infDist_nonneg,
    fun ε hε => ?_⟩
  -- `x` is eventually in the open `ε`-neighbourhood of `ω(x)`
  refine (tendsto_nhdsSet_of_omegaLimitSet_subset hbdd.isCompact_closure
    ((eventually_ge_atTop t₀).mono fun _ ht => subset_closure (mem_image_of_mem x ht))
    subset_rfl).eventually
    (p := fun y => infDist y (omegaLimitSet x) < ε) ?_
  exact (isOpen_lt (continuous_infDist_pt _) continuous_const).mem_nhdsSet.2
    fun y hy => by simpa [infDist_zero_of_mem hy] using hε

end Bounded

/-! ## Approaching a set

A curve `x` *approaches* a set `S` when `infDist (x t) S → 0` as `t → ∞`.  Approaching a single
point is converging to it (`Metric.infDist_singleton`).  A continuous curve cannot oscillate
between sets a positive distance apart, so a curve approaching finitely many disjoint compact
sets approaches one of them. -/

section Approach

open Metric Function

variable {X : Type*} [MetricSpace X]

/-- **A continuous curve approaching finitely many disjoint compact sets approaches one of
them.**

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 2.6. -/
@[blueprint "ctds:sec:KS-invariance-principle:approach-components"
  (title := "Approaching finitely many disjoint compact sets")
  (latexEnv := "lemma")
  (statement := /-- Let $K_1, \dots, K_m$, $m \ge 1$, be pairwise disjoint compact subsets of a
    metric space and $x$ a curve continuous on $[a, \infty)$.  If
    $\mathrm{dist}(x(t), K_1 \cup \dots \cup K_m) \to 0$ as $t \to \infty$, then
    $\mathrm{dist}(x(t), K_i) \to 0$ for some $i$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Section~2.6. -/)
  (proof := /-- Discard the empty $K_i$ (if one is empty, it is approached trivially, as the
    distance to the empty set is $0$ by convention).  Disjoint compact sets have disjoint open
    $\delta$-neighbourhoods $U_i = \{y : \mathrm{dist}(y, K_i) < \delta\}$ for some $\delta > 0$.
    For $t \ge T$ the curve is within $\delta$ of the union, that is, in the union of the $U_i$.
    So $x([T, \infty))$, which is connected, lies in one of them, $U_i$.  There the distance to
    the union is the distance to $K_i$: a point of another $K_j$ is at least $\delta$ away, as
    the curve is not in $U_j$. -/)]
theorem exists_tendsto_infDist_of_tendsto_infDist_iUnion
    {ι : Type*} [Finite ι] [Nonempty ι]
    {K : ι → Set X}
    (hK : ∀ i, IsCompact (K i))
    (hdisj : Pairwise (Disjoint on K))
    {x : ℝ → X}
    {a : ℝ}
    (hx : ContinuousOn x (Ici a))
    (h : Tendsto (fun t => infDist (x t) (⋃ i, K i)) atTop (𝓝 0)) :
    ∃ i, Tendsto (fun t => infDist (x t) (K i)) atTop (𝓝 0) := by
  -- an empty `K i` is approached trivially: the distance to `∅` is `0`
  by_cases h_empty : ∃ i, K i = ∅
  · obtain ⟨i, hi⟩ := h_empty
    exact ⟨i, by simp [hi]⟩
  have hne : ∀ i, (K i).Nonempty := by simpa [nonempty_iff_ne_empty] using h_empty
  have hne_union : (⋃ i, K i).Nonempty :=
    (hne (Classical.arbitrary ι)).mono (subset_iUnion K _)
  -- disjoint compact sets have disjoint open `δ`-neighbourhoods `U i`, for one `δ > 0`
  obtain ⟨δ, hδ, hU_disj⟩ :
      ∃ δ > 0, Pairwise (Disjoint on fun i => thickening δ (K i)) := by
    have h_ev : ∀ i j, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        i ≠ j → Disjoint (thickening δ (K i)) (thickening δ (K j)) := by
      intro i j
      by_cases hij : i = j
      · exact .of_forall fun _ h => absurd hij h
      obtain ⟨δ, hδ, h_disj⟩ := (hdisj hij).exists_thickenings (hK i) (hK j).isClosed
      filter_upwards [Ioc_mem_nhdsGT hδ] with δ' hδ' _
      exact h_disj.mono (thickening_mono hδ'.2 _) (thickening_mono hδ'.2 _)
    simp_rw [← eventually_all] at h_ev
    exact (h_ev.and self_mem_nhdsWithin).exists.imp fun δ hδ => ⟨hδ.2, fun i j => hδ.1 i j⟩
  set U : ι → Set X := fun i => thickening δ (K i)
  -- from some time `T ≥ a` on, the curve is within `δ` of the union, so in the union of the
  -- `U i`
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((h.eventually (gt_mem_nhds hδ)).and (eventually_ge_atTop a))
  have h_mem : MapsTo x (Ici T) (⋃ i, U i) := fun t ht => by
    rw [← thickening_iUnion]
    exact (mem_thickening_iff_infDist_lt hne_union).2 (hT t ht).1
  -- `x([T, ∞))` is connected, so it lies in the `U i` containing `x(T)`
  obtain ⟨i, hi⟩ := mem_iUnion.1 (h_mem self_mem_Ici)
  have h_sub : x '' Ici T ⊆ U i :=
    (isPreconnected_Ici.image x (hx.mono fun t ht => (hT T le_rfl).2.trans ht))
      |>.subset_left_of_subset_union (v := ⋃ (j) (_ : j ≠ i), U j) isOpen_thickening
        (isOpen_iUnion fun j => isOpen_iUnion fun _ => isOpen_thickening)
        (disjoint_iUnion₂_right.2 fun j hj => hU_disj (Ne.symm hj))
        (h_mem.image_subset.trans (iSup_split_single U i).le)
        ⟨x T, mem_image_of_mem x self_mem_Ici, hi⟩
  -- there the distance to the union is the distance to `K i`
  refine ⟨i, h.congr' ((eventually_ge_atTop T).mono fun t ht => ?_)⟩
  have hxt : x t ∈ U i := h_sub (mem_image_of_mem x ht)
  refine le_antisymm (infDist_le_infDist_of_subset (subset_iUnion K i) (hne i))
    ((le_infDist hne_union).2 fun q hq => ?_)
  obtain ⟨j, hj⟩ := mem_iUnion.1 hq
  by_cases hji : j = i
  · exact infDist_le_dist_of_mem (hji ▸ hj)
  · -- a point of another `K j` is at least `δ` away, as `x(t)` is not in `U j`
    refine ((mem_thickening_iff_infDist_lt (hne i)).1 hxt).le.trans (not_lt.1 fun hxq => ?_)
    exact disjoint_left.1 (hU_disj (Ne.symm hji)) hxt (mem_thickening_iff.2 ⟨q, hj, hxq⟩)

/-- **A continuous curve approaching a finite set converges to one of its points.**

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 2.6. -/
@[blueprint "ctds:sec:KS-invariance-principle:approach-points"
  (title := "Approaching a finite set")
  (latexEnv := "lemma")
  (statement := /-- Let $S$ be a finite nonempty subset of a metric space and $x$ a curve
    continuous on $[a, \infty)$.  If $\mathrm{dist}(x(t), S) \to 0$ as $t \to \infty$, then
    $x(t) \to p$ for some $p \in S$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Section~2.6. -/)
  (proof := /-- \cref{ctds:sec:KS-invariance-principle:approach-components} with the singletons
    of $S$, and $\mathrm{dist}(x(t), \{p\}) = \mathrm{dist}(x(t), p)$. -/)]
theorem exists_tendsto_of_tendsto_infDist_finite
    {S : Set X}
    (hS : S.Finite)
    (hne : S.Nonempty)
    {x : ℝ → X}
    {a : ℝ}
    (hx : ContinuousOn x (Ici a))
    (h : Tendsto (fun t => infDist (x t) S) atTop (𝓝 0)) :
    ∃ p ∈ S, Tendsto x atTop (𝓝 p) := by
  -- the singletons of the points of `S`
  have : Finite S := hS.to_subtype
  have : Nonempty S := hne.to_subtype
  obtain ⟨p, hp⟩ :=
    exists_tendsto_infDist_of_tendsto_infDist_iUnion (K := fun p : S => {(p : X)})
    (fun _ => isCompact_singleton)
    (fun p q hpq => disjoint_singleton.2 (Subtype.coe_injective.ne hpq))
    hx (by rwa [iUnion_singleton_eq_range, Subtype.range_coe])
  exact ⟨p, p.2, tendsto_iff_dist_tendsto_zero.2 (by simpa [infDist_singleton] using hp)⟩

end Approach

/-! ## Convergence from distances

A curve or sequence `x` converges to a point of a set `S` when its distance to every point of `S`
converges and every ω-limit point lies in `S` (Opial's lemma).  The distances are typically
nonincreasing: `x` is *Fejér monotone* with respect to `S`. -/

section Opial

open Metric

variable {X : Type*} [MetricSpace X]

/-- **Opial's lemma**: in a proper metric space, if `S` is nonempty, the distance from `x(t)` to
every point of `S` converges as `t → ∞`, and every ω-limit point of `x` lies in `S`, then `x(t)`
converges to a point of `S`. -/
@[blueprint "lem:exists-tendsto-of-tendsto-dist"
  (title := "Opial's lemma")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a proper metric space (closed balls are compact), $S \subseteq X$
    nonempty, and $x : \tau \to X$ such that $\operatorname{dist}(x(t), p)$ converges as
    $t \to \infty$ for every $p \in S$, and $\omega(x) \subseteq S$
    (\cref{def:omegaLimitSet}).  Then $x(t) \to p$ for some $p \in S$. -/)
  (proof := /-- If $t \to \infty$ is the trivial filter there is nothing to prove; pick any
    $p \in S$.  Otherwise fix $p_0 \in S$; $\operatorname{dist}(x(t), p_0)$ converges, so it is
    eventually bounded, and $x(t)$ eventually lies in a closed ball, which is compact.  So $x$
    has an $\omega$-limit point $p$, and $p \in S$.  Then $\operatorname{dist}(x(t), p)$
    converges, to some $r \ge 0$, and it is frequently less than every $\varepsilon > 0$ since
    $p$ is an $\omega$-limit point; so $r = \operatorname{dist}(p, p) = 0$
    (\cref{lem:eq-of-tendsto-of-mem-omegaLimitSet}) and $x(t) \to p$. -/)]
theorem exists_tendsto_of_tendsto_dist [ProperSpace X] {x : τ → X} {S : Set X}
    (hS : S.Nonempty)
    (hdist : ∀ p ∈ S, ∃ r, Tendsto (fun t => dist (x t) p) atTop (𝓝 r))
    (hω : omegaLimitSet x ⊆ S) :
    ∃ p ∈ S, Tendsto x atTop (𝓝 p) := by
  rcases (atTop : Filter τ).eq_or_neBot with h_bot | h_ne
  · obtain ⟨p, hp⟩ := hS
    exact ⟨p, hp, h_bot ▸ tendsto_bot⟩
  -- `x(t)` eventually lies in a closed ball about `p₀ ∈ S`, so it has an ω-limit point `p ∈ S`
  obtain ⟨p₀, hp₀⟩ := hS
  obtain ⟨r₀, hr₀⟩ := hdist p₀ hp₀
  obtain ⟨p, -, hp⟩ := (isCompact_closedBall p₀ (r₀ + 1)).exists_mapClusterPt_of_frequently
    ((hr₀.eventually (gt_mem_nhds (lt_add_one r₀))).mono fun t ht =>
      mem_closedBall.2 ht.le).frequently
  -- `dist (x t) p` converges, and its limit is `dist p p = 0`
  obtain ⟨r, hr⟩ := hdist p (hω hp)
  have hr0 : dist p p = r :=
    eq_of_tendsto_of_mem_omegaLimitSet (g := (dist · p))
      (continuous_id.dist continuous_const).continuousAt hr hp
  exact ⟨p, hω hp, tendsto_iff_dist_tendsto_zero.2 (by rwa [← hr0, dist_self] at hr)⟩

/-- **A nonincreasing distance to a set tends to zero** once an ω-limit point lies in the set: if
`t ↦ infDist (x t) S` is nonincreasing on `[t₀, ∞)` and `ω(x)` meets `S`, then
`infDist (x t) S → 0`. -/
@[blueprint "lem:tendsto-infDist-of-antitoneOn"
  (title := "A nonincreasing distance to a set tends to zero")
  (latexEnv := "lemma")
  (statement := /-- Let $x : \tau \to X$ and $S \subseteq X$.  If
    $t \mapsto \operatorname{dist}(x(t), S)$ is nonincreasing on $\{t : t \ge t_0\}$ and some
    point of $S$ lies in $\omega(x)$ (\cref{def:omegaLimitSet}), then
    $\operatorname{dist}(x(t), S) \to 0$ as $t \to \infty$. -/)
  (proof := /-- Let $p \in S \cap \omega(x)$ and $\varepsilon > 0$.  As $p$ is an
    $\omega$-limit point, there is $t_1 \ge t_0$ with $\operatorname{dist}(x(t_1), p) <
    \varepsilon$, so $\operatorname{dist}(x(t_1), S) < \varepsilon$, and for $t \ge t_1$ the
    distance to $S$ is at most its value at $t_1$. -/)]
theorem tendsto_infDist_of_antitoneOn {x : τ → X} {S : Set X} {t₀ : τ}
    (hanti : AntitoneOn (fun t => infDist (x t) S) (Ici t₀))
    (hω : (omegaLimitSet x ∩ S).Nonempty) :
    Tendsto (fun t => infDist (x t) S) atTop (𝓝 0) := by
  obtain ⟨p, hpω, hpS⟩ := hω
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun t => ha.trans_le infDist_nonneg,
    fun ε hε => ?_⟩
  -- a time `t₁ ≥ t₀` with `x(t₁)` within `ε` of `p`
  obtain ⟨t₁, ht₁, ht₁₀⟩ :=
    ((mem_omegaLimitSet_iff.1 hpω _ (ball_mem_nhds p hε)).and_eventually
      (eventually_ge_atTop t₀)).exists
  filter_upwards [eventually_ge_atTop t₁] with t ht
  calc infDist (x t) S ≤ infDist (x t₁) S := hanti ht₁₀ (ht₁₀.trans ht) ht
    _ ≤ dist (x t₁) p := infDist_le_dist_of_mem hpS
    _ < ε := ht₁

/-- **A Fejér monotone curve approaching a closed set converges to one of its points**: in a
proper metric space, if `S` is nonempty and closed, `t ↦ dist (x t) p` is nonincreasing on
`[t₀, ∞)` for every `p ∈ S`, and `infDist (x t) S → 0`, then `x(t)` converges to a point
of `S`. -/
@[blueprint "lem:exists-tendsto-of-antitoneOn-dist"
  (title := "A Fejér monotone curve approaching a closed set converges")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a proper metric space (closed balls are compact), $S \subseteq X$
    nonempty and closed, and $x : \tau \to X$ such that $t \mapsto \operatorname{dist}(x(t), p)$
    is nonincreasing on $\{t : t \ge t_0\}$ for every $p \in S$, and
    $\operatorname{dist}(x(t), S) \to 0$ as $t \to \infty$.  Then $x(t) \to p$ for some
    $p \in S$. -/)
  (proof := /-- Opial's lemma (\cref{lem:exists-tendsto-of-tendsto-dist}).  For $p \in S$,
    $\operatorname{dist}(x(t), p)$ is nonincreasing for $t \ge t_0$ and bounded below by $0$, so
    it converges, to its infimum.  An $\omega$-limit point $q$ of $x$ is at distance $0$ from
    $S$, the limit of $\operatorname{dist}(x(t), S)$, as the distance to $S$ is continuous
    (\cref{lem:eq-of-tendsto-of-mem-omegaLimitSet}).  As $S$ is closed, $q \in S$. -/)]
theorem exists_tendsto_of_antitoneOn_dist [ProperSpace X] {x : τ → X} {S : Set X} {t₀ : τ}
    (hS : S.Nonempty)
    (hS_closed : IsClosed S)
    (hanti : ∀ p ∈ S, AntitoneOn (fun t => dist (x t) p) (Ici t₀))
    (hlim : Tendsto (fun t => infDist (x t) S) atTop (𝓝 0)) :
    ∃ p ∈ S, Tendsto x atTop (𝓝 p) := by
  refine exists_tendsto_of_tendsto_dist hS (fun p hp => ?_) fun q hq => ?_
  · -- `dist (x t) p` is nonincreasing on `[t₀, ∞)` and nonnegative: it tends to its infimum
    refine ⟨⨅ t : Ici t₀, dist (x t) p, tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩⟩
    · filter_upwards [eventually_ge_atTop t₀] with t ht
      have h_bdd : BddBelow (range fun s : Ici t₀ => dist (x s) p) :=
        ⟨0, forall_mem_range.2 fun _ => dist_nonneg⟩
      exact ha.trans_le (ciInf_le h_bdd ⟨t, ht⟩)
    · have : Nonempty (Ici t₀) := ⟨⟨t₀, self_mem_Ici⟩⟩
      obtain ⟨⟨t₁, ht₁⟩, hb₁⟩ := exists_lt_of_ciInf_lt hb
      filter_upwards [eventually_ge_atTop t₁] with t ht
      exact (hanti p hp ht₁ (mem_Ici.2 (le_trans ht₁ ht)) ht).trans_lt hb₁
  · -- an ω-limit point is at distance `0` from `S`, so it lies in `S`
    exact (hS_closed.mem_iff_infDist_zero hS).2
      (eq_of_tendsto_of_mem_omegaLimitSet (g := (infDist · S))
        (continuous_infDist_pt S).continuousAt hlim hq)

end Opial
