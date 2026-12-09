/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.MetricSpace.Thickening
public import Architect

/-!
# The ω-limit set of a curve or sequence

The ω-limit set `ω(φ)` of `φ : τ → X` is the set of points `φ` returns arbitrarily close to,
arbitrarily late: the cluster points of `φ` along `atTop`.  The index `τ` is any preorder, so the
same set serves a curve (`τ = ℝ`, continuous time) and a sequence (`τ = ℕ`, discrete time).  It is
Mathlib's `omegaLimit` for the one-element family (`omegaLimitSet_eq_omegaLimit`); stated as a set
of cluster points it reads as what it is.

Nothing here is about differential or difference equations; these are the topological facts
LaSalle's invariance principle uses.

## Main declarations

* `omegaLimitSet` and `mem_omegaLimitSet_iff` — the ω-limit set and its membership criterion.
* `omegaLimitSet_eq_omegaLimit` — it is Mathlib's `omegaLimit` of the one-element family.
* `eq_of_tendsto_of_mem_omegaLimitSet` — if `g(φ(t)) → L`, then `g = L` at every point of
  `ω(φ)` where `g` is continuous.
* `omegaLimitSet_subset_of_eventually_mem` — if `φ` is eventually in a closed set, so is its
  ω-limit set.
* `tendsto_nhdsSet_of_omegaLimitSet_subset` — `φ` eventually in a compact set converges to every
  set containing its ω-limit set.
* `exists_tendsto_infDist_of_tendsto_infDist_iUnion`, `exists_tendsto_of_tendsto_infDist_finite` —
  a continuous curve approaching finitely many disjoint compact sets approaches one of them, and
  one approaching a finite set converges to one of its points.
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
    $\varphi$ as $t \to \infty$:
    \[
      \omega(\varphi) = \bigcap_{T} \overline{\{\varphi(t) : t \ge T\}},
    \]
    the points $y$ such that $\varphi(t)$ is frequently in every neighbourhood of $y$ as
    $t \to \infty$. -/)]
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
