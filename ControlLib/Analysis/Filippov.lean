/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import ControlLib.Analysis.SetValued
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Architect

/-!
# The Filippov set-valued map

For a map `X : E → F` from a space with a measure to a real normed space, the Filippov set-valued
map `filippovMap X` assigns to `x` the closed convex hulls of the values of `X` near `x`, with
every null set discarded:

  `filippovMap X x = ⋂ A ∈ 𝓝 x ⊓ ae volume, closedConvexHull ℝ (X '' A)`.

The sets `A ∈ 𝓝 x ⊓ ae volume` are those containing `U \ S` for a neighborhood `U` of `x` and a
null set `S`.  In a metric space this is the classical formula with balls
(`filippovMap_eq_iInter_ball_diff`).  The value at `x` ignores `X` on null sets
(`filippovMap_congr_ae`), and in particular ignores `X x`.

## Main results

* Values: convex (`convex_filippovMap`) and closed (`isClosed_filippovMap`).  If `X` is
  essentially bounded near `x` and `F` is proper, the value is compact (`isCompact_filippovMap`)
  and, when nonempty open sets have positive measure, nonempty (`nonempty_filippovMap`).
* Regularity in `x`: for locally essentially bounded `X` the map is locally bounded
  (`isLocallyBounded_filippovMap`) and upper hemicontinuous (`upperHemicontinuousAt_filippovMap`).
* Calculus: constants (`filippovMap_const`), consistency `filippovMap X x = {X x}` at points of
  continuity (`filippovMap_eq_singleton_of_continuousAt`), perturbations vanishing at `x`
  (`filippovMap_add_of_tendsto_zero`), translations (`filippovMap_const_add`), continuous linear
  images (`image_filippovMap_subset`, `filippovMap_clm_comp`), the product rule
  (`filippovMap_prod_subset`), the sum rule (`filippovMap_add_subset`,
  `filippovMap_add_eq_of_continuousAt`) and the matrix transformation rule
  (`filippovMap_clm_apply`).
* The field `-sign` on `ℝ`: its Filippov map is `[-1, 1]` at `0` (`filippovMap_neg_sign_zero`)
  and `{-sign x}` elsewhere (`filippovMap_neg_sign_of_ne_zero`).

## Implementation notes

The definition intersects over the filter `𝓝 x ⊓ ae volume` rather than over pairs `(δ, S)`.  The
two agree (`filippovMap_eq_iInter_ball_diff`), and the filter form needs only a topology on `E`
and makes the proofs about shrinking neighborhoods one-line filter manipulations.  The compactness
arguments use the directed family `A ↦ closedConvexHull ℝ (X '' A)`, `A ∈ 𝓝 x ⊓ ae volume`.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory
open scoped Pointwise

variable {E F G : Type*}

/-! ## The filter `𝓝 x ⊓ ae μ` -/

/-- A property that holds near `x` off a null set holds, for every `y` near `x`, near `y` off a
null set. -/
@[blueprint "lem:eventually-nhds-inf-ae"
  (title := "Almost everywhere near a point, near nearby points")
  (latexEnv := "lemma")
  (statement := /-- Let $\mu$ be a measure on a topological space $X$, and let a property $P$ hold
    at almost every point of some neighborhood of $x$.  Then for every $y$ in some neighborhood of
    $x$, $P$ holds at almost every point of some neighborhood of $y$. -/)
  (proof := /-- If $P$ holds on $U \setminus S$ with $U$ a neighborhood of $x$ and $S$ null, then
    $U$ is a neighborhood of every point of its interior, and $P$ holds on $U \setminus S$. -/)]
theorem Filter.Eventually.eventually_nhds_inf_ae [TopologicalSpace E] [MeasurableSpace E]
    {μ : Measure E} {p : E → Prop} {x : E} (h : ∀ᶠ y in 𝓝 x ⊓ ae μ, p y) :
    ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y ⊓ ae μ, p z := by
  obtain ⟨U, hU, T, hT, hUT⟩ := mem_inf_iff.1 h
  filter_upwards [eventually_eventually_nhds.2 hU] with y hy
  exact mem_of_superset (inter_mem_inf hy hT) hUT.symm.subset

/-- If nonempty open sets have positive measure, the filter `𝓝 x ⊓ ae μ` is nontrivial: every
neighborhood of `x` keeps points after a null set is removed. -/
@[blueprint "lem:nhds-inf-ae-neBot"
  (title := "Neighborhoods minus null sets are nonempty")
  (latexEnv := "lemma")
  (statement := /-- Let $\mu$ be a measure on a topological space $X$ that is positive on nonempty
    open sets.  For every $x \in X$, every neighborhood $U$ of $x$ and every $\mu$-null set $S$,
    the set $U \setminus S$ is nonempty. -/)
  (proof := /-- If $U \subseteq S$, then $\mu(U) \le \mu(S) = 0$, while $U$ contains a nonempty open
    set. -/)]
theorem nhds_inf_ae_neBot [TopologicalSpace E] [MeasurableSpace E] (μ : Measure E)
    [μ.IsOpenPosMeasure] (x : E) : (𝓝 x ⊓ ae μ).NeBot := by
  refine inf_neBot_iff.2 fun U hU T hT => ?_
  by_contra hne
  rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hne
  exact (μ.measure_pos_of_mem_nhds hU).ne' (measure_mono_null hne.subset_compl_right hT)

/-! ## Definitions -/

section Defs

variable [TopologicalSpace E] [MeasureSpace E] [NormedAddCommGroup F]

/-- A map `X` is **locally essentially bounded** when every point `x` has a neighborhood on which
`‖X‖` is bounded off a null set. -/
@[blueprint "def:isLocallyEssBounded"
  (title := "Locally essentially bounded map")
  (statement := /-- Let $E$ be a topological space with a measure and $F$ a normed space.  A map
    $X : E \to F$ is \emph{locally essentially bounded} when every $x \in E$ has a neighborhood
    $U$ and a constant $M$ such that $\|X(y)\| \le M$ for almost every $y \in U$.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Proposition 3. -/)]
def IsLocallyEssBounded (X : E → F) : Prop :=
  ∀ x, ∃ M : ℝ, ∀ᶠ y in 𝓝 x ⊓ ae volume, ‖X y‖ ≤ M

variable [NormedSpace ℝ F]

/-- The **Filippov set-valued map** of `X : E → F`: the value at `x` is the intersection of the
closed convex hulls `closedConvexHull ℝ (X '' A)` over the sets `A` that contain a neighborhood of
`x` minus a null set.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
equation (19). -/
@[blueprint "def:filippovMap"
  (title := "Filippov set-valued map")
  (statement := /-- Let $E$ be a topological space with a measure $\mu$ and $F$ a real normed
    space.  The \emph{Filippov set-valued map} of $X : E \to F$ is
    \[ \mathcal F[X](x) = \bigcap_{A} \overline{\mathrm{co}}\, X(A), \qquad x \in E, \]
    where $A$ ranges over the sets containing $U \setminus S$ for some neighborhood $U$ of $x$ and
    some $\mu$-null set $S$, and $\overline{\mathrm{co}}$ is the closed convex hull.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), equation (19). -/)]
def filippovMap (X : E → F) (x : E) : Set F :=
  ⋂ A ∈ 𝓝 x ⊓ ae volume, closedConvexHull ℝ (X '' A)

end Defs

/-! ## Basic properties -/

section Basic

variable [TopologicalSpace E] [MeasureSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {X Y : E → F} {x : E} {v : F} {M : ℝ}

/-- Membership in the Filippov map: `v` lies in every closed convex hull
`closedConvexHull ℝ (X '' A)` with `A ∈ 𝓝 x ⊓ ae volume`. -/
@[blueprint "lem:mem-filippovMap-iff"
  (title := "Membership in the Filippov map")
  (latexEnv := "lemma")
  (statement := /-- $v \in \mathcal F[X](x)$ (\cref{def:filippovMap}) if and only if
    $v \in \overline{\mathrm{co}}\, X(A)$ for every set $A$ containing a neighborhood of $x$ minus
    a null set. -/)
  (proof := /-- This is the definition. -/)]
lemma mem_filippovMap_iff :
    v ∈ filippovMap X x ↔ ∀ A ∈ 𝓝 x ⊓ ae volume, v ∈ closedConvexHull ℝ (X '' A) := by
  simp only [filippovMap, mem_iInter₂]

/-- The Filippov map at `x` lies in the closed convex hull of `X '' A` for every
`A ∈ 𝓝 x ⊓ ae volume`. -/
@[blueprint "lem:filippovMap-subset-closedConvexHull"
  (title := "The Filippov map lies in each closed convex hull")
  (latexEnv := "lemma")
  (statement := /-- If $A$ contains a neighborhood of $x$ minus a null set, then
    $\mathcal F[X](x) \subseteq \overline{\mathrm{co}}\, X(A)$ (\cref{def:filippovMap}). -/)
  (proof := /-- $\overline{\mathrm{co}}\, X(A)$ is one of the sets in the intersection. -/)]
lemma filippovMap_subset_closedConvexHull {A : Set E} (hA : A ∈ 𝓝 x ⊓ ae volume) :
    filippovMap X x ⊆ closedConvexHull ℝ (X '' A) :=
  iInter₂_subset A hA

/-- The values of the Filippov map are convex. -/
@[blueprint "lem:convex-filippovMap"
  (title := "The Filippov map has convex values")
  (latexEnv := "lemma")
  (statement := /-- $\mathcal F[X](x)$ (\cref{def:filippovMap}) is convex. -/)
  (proof := /-- An intersection of convex sets is convex. -/)]
lemma convex_filippovMap : Convex ℝ (filippovMap X x) :=
  convex_iInter₂ fun _ _ => convex_closedConvexHull

/-- The values of the Filippov map are closed. -/
@[blueprint "lem:isClosed-filippovMap"
  (title := "The Filippov map has closed values")
  (latexEnv := "lemma")
  (statement := /-- $\mathcal F[X](x)$ (\cref{def:filippovMap}) is closed. -/)
  (proof := /-- An intersection of closed sets is closed. -/)]
lemma isClosed_filippovMap : IsClosed (filippovMap X x) :=
  isClosed_biInter fun _ _ => isClosed_closedConvexHull

/-- **Null sets do not matter**: maps that agree almost everywhere have the same Filippov map.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Filippov set-valued map. -/
@[blueprint "lem:filippovMap-congr-ae"
  (title := "The Filippov map ignores null sets")
  (latexEnv := "lemma")
  (statement := /-- If $X = Y$ almost everywhere, then $\mathcal F[X] = \mathcal F[Y]$
    (\cref{def:filippovMap}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Filippov set-valued map. -/)
  (proof := /-- Removing the null set $\{X \ne Y\}$ from each set $A$ in the intersection gives a
    smaller closed convex hull, on which $X$ and $Y$ have the same image. -/)]
lemma filippovMap_congr_ae (h : X =ᵐ[volume] Y) : filippovMap X = filippovMap Y := by
  have key : ∀ {X Y : E → F}, X =ᵐ[volume] Y → ∀ x, filippovMap X x ⊆ filippovMap Y x := by
    intro X Y h x v hv
    rw [mem_filippovMap_iff] at hv ⊢
    intro A hA
    have hB : A ∩ {y | X y = Y y} ∈ 𝓝 x ⊓ ae volume := inter_mem hA (mem_inf_of_right h)
    have himage : X '' (A ∩ {y | X y = Y y}) = Y '' (A ∩ {y | X y = Y y}) :=
      image_congr fun y hy => hy.2
    exact (closedConvexHull ℝ).monotone (image_mono inter_subset_left) (himage ▸ hv _ hB)
  exact funext fun x => (key h x).antisymm (key h.symm x)

/-- If `‖X‖ ≤ M` near `x` off a null set, the Filippov map at `x` lies in the closed ball of
radius `M`. -/
@[blueprint "lem:filippovMap-subset-closedBall"
  (title := "Bounds on the Filippov map")
  (latexEnv := "lemma")
  (statement := /-- If $\|X(y)\| \le M$ for almost every $y$ in a neighborhood of $x$, then
    $\mathcal F[X](x) \subseteq \bar B(0, M)$ (\cref{def:filippovMap}). -/)
  (proof := /-- The closed ball is closed and convex and contains the image of the set where the
    bound holds. -/)]
lemma filippovMap_subset_closedBall (hX : ∀ᶠ y in 𝓝 x ⊓ ae volume, ‖X y‖ ≤ M) :
    filippovMap X x ⊆ closedBall 0 M :=
  (filippovMap_subset_closedConvexHull hX).trans <| closedConvexHull_min
    (by rintro _ ⟨y, hy, rfl⟩; exact mem_closedBall_zero_iff.2 hy) (convex_closedBall 0 M)
    isClosed_closedBall

/-- If `X` is essentially bounded near `x` and `F` is proper, the Filippov map at `x` is
compact. -/
@[blueprint "lem:isCompact-filippovMap"
  (title := "The Filippov map has compact values")
  (latexEnv := "lemma")
  (statement := /-- Let $F$ be a proper space.  If $\|X(y)\| \le M$ for almost every $y$ in a
    neighborhood of $x$, then $\mathcal F[X](x)$ (\cref{def:filippovMap}) is compact. -/)
  (proof := /-- It is closed (\cref{lem:isClosed-filippovMap}) and bounded
    (\cref{lem:filippovMap-subset-closedBall}). -/)]
lemma isCompact_filippovMap [ProperSpace F] (hX : ∀ᶠ y in 𝓝 x ⊓ ae volume, ‖X y‖ ≤ M) :
    IsCompact (filippovMap X x) :=
  (isCompact_closedBall 0 M).of_isClosed_subset isClosed_filippovMap
    (filippovMap_subset_closedBall hX)

/-- If `X` is essentially bounded near `x`, `F` is proper, and nonempty open sets have positive
measure, the Filippov map at `x` is nonempty. -/
@[blueprint "lem:nonempty-filippovMap"
  (title := "The Filippov map has nonempty values")
  (latexEnv := "lemma")
  (statement := /-- Let $F$ be a proper space and let the measure on $E$ be positive on nonempty
    open sets.  If $\|X(y)\| \le M$ for almost every $y$ in a neighborhood of $x$, then
    $\mathcal F[X](x)$ (\cref{def:filippovMap}) is nonempty. -/)
  (proof := /-- The closed convex hulls $\overline{\mathrm{co}}\, X(A)$, with $A$ inside the set
    where the bound holds, are nonempty (\cref{lem:nhds-inf-ae-neBot}), compact, and directed by
    inclusion.  Their intersection is nonempty and lies in $\mathcal F[X](x)$. -/)]
lemma nonempty_filippovMap [ProperSpace F] [(volume : Measure E).IsOpenPosMeasure]
    (hX : ∀ᶠ y in 𝓝 x ⊓ ae volume, ‖X y‖ ≤ M) : (filippovMap X x).Nonempty := by
  have := nhds_inf_ae_neBot (volume : Measure E) x
  have : Nonempty {A : Set E // A ∈ 𝓝 x ⊓ ae volume} := ⟨⟨univ, univ_mem⟩⟩
  let K : {A : Set E // A ∈ 𝓝 x ⊓ ae volume} → Set F :=
    fun A => closedConvexHull ℝ (X '' (A.1 ∩ {y | ‖X y‖ ≤ M}))
  have hKb : ∀ A, K A ⊆ closedBall 0 M := fun A => closedConvexHull_min
    (by rintro _ ⟨y, hy, rfl⟩; exact mem_closedBall_zero_iff.2 hy.2) (convex_closedBall 0 M)
    isClosed_closedBall
  obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K
    (fun A B => ⟨⟨A.1 ∩ B.1, inter_mem A.2 B.2⟩,
      (closedConvexHull ℝ).monotone (image_mono (inter_subset_inter_left _ inter_subset_left)),
      (closedConvexHull ℝ).monotone (image_mono (inter_subset_inter_left _ inter_subset_right))⟩)
    (fun A => ((Filter.nonempty_of_mem (inter_mem A.2 hX)).image X).mono subset_closedConvexHull)
    (fun A => (isCompact_closedBall 0 M).of_isClosed_subset isClosed_closedConvexHull (hKb A))
    (fun _ => isClosed_closedConvexHull)
  exact ⟨v, mem_filippovMap_iff.2 fun A hA =>
    (closedConvexHull ℝ).monotone (image_mono inter_subset_left) (mem_iInter.1 hv ⟨A, hA⟩)⟩

/-- The Filippov map of a locally essentially bounded map is locally bounded. -/
@[blueprint "lem:isLocallyBounded-filippovMap"
  (title := "The Filippov map is locally bounded")
  (latexEnv := "lemma")
  (statement := /-- If $X$ is locally essentially bounded (\cref{def:isLocallyEssBounded}), then
    $\mathcal F[X]$ (\cref{def:filippovMap}) is locally bounded (\cref{def:isLocallyBounded}). -/)
  (proof := /-- If $\|X\| \le M$ almost everywhere near $x$, the same bound holds almost everywhere
    near every $y$ close to $x$ (\cref{lem:eventually-nhds-inf-ae}), so
    $\mathcal F[X](y) \subseteq \bar B(0, M)$ for those $y$
    (\cref{lem:filippovMap-subset-closedBall}). -/)]
lemma isLocallyBounded_filippovMap (hX : IsLocallyEssBounded X) :
    IsLocallyBounded (filippovMap X) := by
  intro x
  obtain ⟨M, hM⟩ := hX x
  exact ⟨_, hM.eventually_nhds_inf_ae, isBounded_closedBall.subset
    (iUnion₂_subset fun _ hy => filippovMap_subset_closedBall hy)⟩

/-- **Upper hemicontinuity.**  If `X` is essentially bounded near `x` and `F` is proper, the
Filippov map is upper hemicontinuous at `x`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Proposition 3. -/
@[blueprint "lem:upperHemicontinuousAt-filippovMap"
  (title := "The Filippov map is upper hemicontinuous")
  (latexEnv := "lemma")
  (statement := /-- Let $F$ be a proper space.  If $\|X(y)\| \le M$ for almost every $y$ in a
    neighborhood of $x$, then $\mathcal F[X]$ (\cref{def:filippovMap}) is upper hemicontinuous at
    $x$: for every open $W \supseteq \mathcal F[X](x)$, $\mathcal F[X](y) \subseteq W$ for all $y$
    near $x$.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Proposition 3. -/)
  (proof := /-- The compact sets $\overline{\mathrm{co}}\, X(A)$, with $A$ inside the set where the
    bound holds, are directed by inclusion and their intersection lies in $W$, so one of them,
    $\overline{\mathrm{co}}\, X(A)$, lies in $W$.  For $y$ near $x$ the set $A$ contains a
    neighborhood of $y$ minus a null set (\cref{lem:eventually-nhds-inf-ae}), so
    $\mathcal F[X](y) \subseteq \overline{\mathrm{co}}\, X(A) \subseteq W$. -/)]
lemma upperHemicontinuousAt_filippovMap [ProperSpace F]
    (hX : ∀ᶠ y in 𝓝 x ⊓ ae volume, ‖X y‖ ≤ M) : UpperHemicontinuousAt (filippovMap X) x := by
  rw [upperHemicontinuousAt_iff_forall_isOpen]
  intro u hu hxu
  have : Nonempty {A : Set E // A ∈ 𝓝 x ⊓ ae volume} := ⟨⟨univ, univ_mem⟩⟩
  let K : {A : Set E // A ∈ 𝓝 x ⊓ ae volume} → Set F :=
    fun A => closedConvexHull ℝ (X '' (A.1 ∩ {y | ‖X y‖ ≤ M}))
  have hKb : ∀ A, K A ⊆ closedBall 0 M := fun A => closedConvexHull_min
    (by rintro _ ⟨y, hy, rfl⟩; exact mem_closedBall_zero_iff.2 hy.2) (convex_closedBall 0 M)
    isClosed_closedBall
  have hdisj : Disjoint (closedBall (0 : F) M \ u) (⋂ A, K A) := by
    refine disjoint_left.2 fun v hv hvK => hv.2 (hxu (mem_filippovMap_iff.2 fun A hA => ?_))
    exact (closedConvexHull ℝ).monotone (image_mono inter_subset_left) (mem_iInter.1 hvK ⟨A, hA⟩)
  obtain ⟨A, hA⟩ := ((isCompact_closedBall (0 : F) M).diff hu).elim_directed_family_closed K
    (fun _ => isClosed_closedConvexHull) hdisj
    (fun A B => ⟨⟨A.1 ∩ B.1, inter_mem A.2 B.2⟩,
      (closedConvexHull ℝ).monotone (image_mono (inter_subset_inter_left _ inter_subset_left)),
      (closedConvexHull ℝ).monotone (image_mono (inter_subset_inter_left _ inter_subset_right))⟩)
  have hKu : K A ⊆ u := fun v hv => by
    by_contra hvu
    exact disjoint_left.1 hA ⟨hKb A hv, hvu⟩ hv
  filter_upwards [Filter.Eventually.eventually_nhds_inf_ae
    (p := fun y => y ∈ A.1 ∩ {y | ‖X y‖ ≤ M}) (inter_mem A.2 hX)] with y hy
  exact (filippovMap_subset_closedConvexHull hy).trans hKu

end Basic

/-! ## Calculus -/

section Calculus

variable [TopologicalSpace E] [MeasureSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {X Y : E → F} {x : E} {M : ℝ}

/-- The Filippov map of a constant map is the constant, when nonempty open sets have positive
measure. -/
@[blueprint "lem:filippovMap-const"
  (title := "Filippov map of a constant")
  (latexEnv := "lemma")
  (statement := /-- Let the measure on $E$ be positive on nonempty open sets.  For a constant
    $c \in F$, $\mathcal F[c](x) = \{c\}$ (\cref{def:filippovMap}). -/)
  (proof := /-- Every set in the intersection is nonempty (\cref{lem:nhds-inf-ae-neBot}), so its
    image is $\{c\}$, a closed convex set. -/)]
lemma filippovMap_const [(volume : Measure E).IsOpenPosMeasure] (c : F) (x : E) :
    filippovMap (fun _ => c) x = {c} := by
  have := nhds_inf_ae_neBot (volume : Measure E) x
  ext v
  rw [mem_filippovMap_iff, mem_singleton_iff]
  constructor
  · intro h
    exact closedConvexHull_min (by rintro _ ⟨_, _, rfl⟩; rfl) (convex_singleton c)
      isClosed_singleton (h univ univ_mem)
  · rintro rfl A hA
    obtain ⟨y, hy⟩ := Filter.nonempty_of_mem hA
    exact subset_closedConvexHull ⟨y, hy, rfl⟩

/-- **Vanishing perturbations.**  Adding a map that tends to `0` near `x`, off null sets, does not
change the Filippov map at `x`. -/
@[blueprint "lem:filippovMap-add-of-tendsto-zero"
  (title := "Perturbations vanishing at a point")
  (latexEnv := "lemma")
  (statement := /-- If $Y(y) \to 0$ as $y \to x$ outside null sets, then
    $\mathcal F[X + Y](x) = \mathcal F[X](x)$ (\cref{def:filippovMap}). -/)
  (proof := /-- Let $v \in \mathcal F[X + Y](x)$, let $A$ be a set in the intersection, and let
    $\varepsilon > 0$.  On the part $B$ of $A$ where $\|Y\| < \varepsilon/2$, the convex hull of
    $(X + Y)(B)$ lies in $\mathrm{co}\, X(B) + B(0, \varepsilon/2)$, so $v$ lies within
    $\varepsilon$ of $\mathrm{co}\, X(A)$.  Hence $v \in \overline{\mathrm{co}}\, X(A)$.  The
    reverse inclusion is the same argument for $X + Y$ and $-Y$. -/)]
lemma filippovMap_add_of_tendsto_zero (hY : Tendsto Y (𝓝 x ⊓ ae volume) (𝓝 0)) :
    filippovMap (X + Y) x = filippovMap X x := by
  have key : ∀ X Y : E → F, Tendsto Y (𝓝 x ⊓ ae volume) (𝓝 0) →
      filippovMap (X + Y) x ⊆ filippovMap X x := by
    intro X Y hY v hv
    rw [mem_filippovMap_iff] at hv ⊢
    intro A hA
    rw [← isClosed_closedConvexHull.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    set B := A ∩ Y ⁻¹' ball 0 (ε / 2)
    have hB : B ∈ 𝓝 x ⊓ ae volume := inter_mem hA (hY (ball_mem_nhds 0 (half_pos hε)))
    have hv' := hv B hB
    rw [closedConvexHull_eq_closure_convexHull, Metric.mem_closure_iff] at hv'
    obtain ⟨u, hu, huv⟩ := hv' (ε / 2) (half_pos hε)
    have hsub : convexHull ℝ ((X + Y) '' B) ⊆ convexHull ℝ (X '' B) + ball 0 (ε / 2) :=
      convexHull_min (by
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨X y, subset_convexHull ℝ _ ⟨y, hy, rfl⟩, Y y, hy.2, rfl⟩)
        ((convex_convexHull ℝ _).add (convex_ball 0 _))
    obtain ⟨w, hw, e, he, rfl⟩ := hsub hu
    refine ⟨w, convexHull_subset_closedConvexHull
      (convexHull_mono (image_mono inter_subset_left) hw), ?_⟩
    calc dist v w ≤ dist v (w + e) + dist (w + e) w := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
        refine add_lt_add huv ?_
        simpa [dist_eq_norm] using he
      _ = ε := add_halves ε
  refine (key X Y hY).antisymm ?_
  have hY' : Tendsto (fun y => -Y y) (𝓝 x ⊓ ae volume) (𝓝 0) := by simpa using hY.neg
  simpa using key (X + Y) (-Y) hY'

/-- **Consistency.**  At a point of continuity, the Filippov map is the value of the map, when
nonempty open sets have positive measure.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
equation (25). -/
@[blueprint "lem:filippovMap-eq-singleton-of-continuousAt"
  (title := "Consistency of the Filippov map")
  (latexEnv := "lemma")
  (statement := /-- Let the measure on $E$ be positive on nonempty open sets.  If $X$ is continuous
    at $x$, then $\mathcal F[X](x) = \{X(x)\}$ (\cref{def:filippovMap}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), equation (25). -/)
  (proof := /-- Write $X$ as the constant $X(x)$ plus $X - X(x)$, which tends to $0$ at $x$, and
    apply \cref{lem:filippovMap-add-of-tendsto-zero} and \cref{lem:filippovMap-const}. -/)]
theorem filippovMap_eq_singleton_of_continuousAt [(volume : Measure E).IsOpenPosMeasure]
    (hX : ContinuousAt X x) : filippovMap X x = {X x} := by
  have hlim : Tendsto (fun y => X y - X x) (𝓝 x ⊓ ae volume) (𝓝 0) := by
    have h := (Filter.Tendsto.sub (hX : Tendsto X (𝓝 x) (𝓝 (X x)))
      (tendsto_const_nhds (x := X x))).mono_left (inf_le_left (b := ae volume))
    rwa [sub_self] at h
  have h := filippovMap_add_of_tendsto_zero (X := fun _ => X x) hlim
  rwa [filippovMap_const, show ((fun _ => X x) + fun y => X y - X x) = X by ext; simp] at h

/-- **Translations.**  Adding a constant translates the Filippov map. -/
@[blueprint "lem:filippovMap-const-add"
  (title := "Filippov map of a translate")
  (latexEnv := "lemma")
  (statement := /-- For a constant $c \in F$, $\mathcal F[c + X](x) = c + \mathcal F[X](x)$
    (\cref{def:filippovMap}). -/)
  (proof := /-- Translation commutes with convex hulls and closures, hence with closed convex
    hulls, and with intersections. -/)]
lemma filippovMap_const_add (c : F) (X : E → F) (x : E) :
    filippovMap (fun y => c + X y) x = c +ᵥ filippovMap X x := by
  have hK : ∀ A : Set E,
      closedConvexHull ℝ ((fun y => c + X y) '' A) = c +ᵥ closedConvexHull ℝ (X '' A) := by
    intro A
    have himage : (fun y => c + X y) '' A = c +ᵥ X '' A := by
      rw [← image_vadd, image_image]
      rfl
    rw [himage, closedConvexHull_eq_closure_convexHull, closedConvexHull_eq_closure_convexHull,
      convexHull_vadd, closure_vadd]
  ext v
  simp only [mem_filippovMap_iff, hK, mem_vadd_set_iff_neg_vadd_mem]

/-- The image of the Filippov map under a continuous linear map lies in the Filippov map of the
composition. -/
@[blueprint "lem:image-filippovMap-subset"
  (title := "Linear images of the Filippov map")
  (latexEnv := "lemma")
  (statement := /-- For a continuous linear map $T : F \to G$,
    $T\,\mathcal F[X](x) \subseteq \mathcal F[T \circ X](x)$ (\cref{def:filippovMap}). -/)
  (proof := /-- $T$ maps $\mathrm{co}\, X(A)$ onto $\mathrm{co}\, T(X(A))$ and, being
    continuous, maps the closure into the closure. -/)]
lemma image_filippovMap_subset (T : F →L[ℝ] G) (X : E → F) (x : E) :
    T '' filippovMap X x ⊆ filippovMap (fun y => T (X y)) x := by
  rintro _ ⟨v, hv, rfl⟩
  rw [mem_filippovMap_iff] at hv ⊢
  intro A hA
  have hlin := LinearMap.image_convexHull (T : F →ₗ[ℝ] G) (X '' A)
  rw [ContinuousLinearMap.coe_coe, image_image] at hlin
  have hT : T '' closedConvexHull ℝ (X '' A) ⊆ closedConvexHull ℝ ((fun y => T (X y)) '' A) := by
    rw [closedConvexHull_eq_closure_convexHull, closedConvexHull_eq_closure_convexHull, ← hlin]
    exact image_closure_subset_closure_image T.continuous
  exact hT ⟨v, hv A hA, rfl⟩

/-- **Linear images.**  If `X` is essentially bounded near `x` and `F` is proper, the Filippov
map of `T ∘ X` is the image of the Filippov map of `X` under the continuous linear map `T`. -/
@[blueprint "lem:filippovMap-clm-comp"
  (title := "Filippov map of a linear image")
  (latexEnv := "lemma")
  (statement := /-- Let $F$ be a proper space and $T : F \to G$ a continuous linear map.  If
    $\|X(y)\| \le M$ for almost every $y$ in a neighborhood of $x$, then
    $\mathcal F[T \circ X](x) = T\,\mathcal F[X](x)$ (\cref{def:filippovMap}). -/)
  (proof := /-- One inclusion is \cref{lem:image-filippovMap-subset}.  Conversely, let
    $v \in \mathcal F[T \circ X](x)$.  For $A$ inside the set where the bound holds, the set
    $K_A = \overline{\mathrm{co}}\, X(A)$ is compact, so $T K_A$ is closed and convex and contains
    $v$.  The compact sets $K_A \cap T^{-1}(v)$ are nonempty and directed by inclusion, and a
    point of their intersection lies in $\mathcal F[X](x)$ and maps to $v$. -/)]
lemma filippovMap_clm_comp [ProperSpace F] (T : F →L[ℝ] G)
    (hX : ∀ᶠ y in 𝓝 x ⊓ ae volume, ‖X y‖ ≤ M) :
    filippovMap (fun y => T (X y)) x = T '' filippovMap X x := by
  refine Subset.antisymm (fun v hv => ?_) (image_filippovMap_subset T X x)
  have : Nonempty {A : Set E // A ∈ 𝓝 x ⊓ ae volume} := ⟨⟨univ, univ_mem⟩⟩
  let K : {A : Set E // A ∈ 𝓝 x ⊓ ae volume} → Set F :=
    fun A => closedConvexHull ℝ (X '' (A.1 ∩ {y | ‖X y‖ ≤ M}))
  have hKc : ∀ A, IsCompact (K A) := fun A =>
    (isCompact_closedBall 0 M).of_isClosed_subset isClosed_closedConvexHull <| closedConvexHull_min
      (by rintro _ ⟨y, hy, rfl⟩; exact mem_closedBall_zero_iff.2 hy.2) (convex_closedBall 0 M)
      isClosed_closedBall
  have hvK : ∀ A, v ∈ T '' K A := by
    intro A
    refine closedConvexHull_min ?_ ?_ ((hKc A).image T.continuous).isClosed
      (mem_filippovMap_iff.1 hv _ (inter_mem A.2 hX))
    · rw [← image_image]
      exact image_mono subset_closedConvexHull
    · simpa using convex_closedConvexHull.linear_image (T : F →ₗ[ℝ] G)
  have hcl : IsClosed (T ⁻¹' {v}) := isClosed_singleton.preimage T.continuous
  obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun A => K A ∩ T ⁻¹' {v})
    (fun A B => ⟨⟨A.1 ∩ B.1, inter_mem A.2 B.2⟩,
      inter_subset_inter_left _ <|
        (closedConvexHull ℝ).monotone (image_mono (inter_subset_inter_left _ inter_subset_left)),
      inter_subset_inter_left _ <|
        (closedConvexHull ℝ).monotone (image_mono (inter_subset_inter_left _ inter_subset_right))⟩)
    (fun A => by
      obtain ⟨w, hw, hwv⟩ := hvK A
      exact ⟨w, hw, hwv⟩)
    (fun A => (hKc A).inter_right hcl)
    (fun A => (hKc A).isClosed.inter hcl)
  have hw' := mem_iInter.1 hw
  refine ⟨w, mem_filippovMap_iff.2 fun A hA => ?_, (hw' ⟨univ, univ_mem⟩).2⟩
  exact (closedConvexHull ℝ).monotone (image_mono inter_subset_left) (hw' ⟨A, hA⟩).1

/-- **Product rule.**  The Filippov map of a pair of maps lies in the product of their Filippov
maps.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
equation (27). -/
@[blueprint "lem:filippovMap-prod-subset"
  (title := "Product rule for the Filippov map")
  (latexEnv := "lemma")
  (statement := /-- For $X : E \to F$ and $Y : E \to G$,
    $\mathcal F[(X, Y)](x) \subseteq \mathcal F[X](x) \times \mathcal F[Y](x)$
    (\cref{def:filippovMap}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), equation (27). -/)
  (proof := /-- Apply \cref{lem:image-filippovMap-subset} to the two coordinate projections. -/)]
lemma filippovMap_prod_subset (X : E → F) (Y : E → G) (x : E) :
    filippovMap (fun y => (X y, Y y)) x ⊆ filippovMap X x ×ˢ filippovMap Y x := fun v hv =>
  ⟨by simpa using image_filippovMap_subset (ContinuousLinearMap.fst ℝ F G) _ x ⟨v, hv, rfl⟩,
    by simpa using image_filippovMap_subset (ContinuousLinearMap.snd ℝ F G) _ x ⟨v, hv, rfl⟩⟩

/-- **Sum rule.**  If `X` and `Y` are essentially bounded near `x` and `F` is proper, the Filippov
map of `X + Y` lies in the sum of their Filippov maps.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
equation (26). -/
@[blueprint "lem:filippovMap-add-subset"
  (title := "Sum rule for the Filippov map")
  (latexEnv := "lemma")
  (statement := /-- Let $F$ be a proper space.  If $\|X(y)\| \le M$ and $\|Y(y)\| \le N$ for almost
    every $y$ in a neighborhood of $x$, then
    $\mathcal F[X + Y](x) \subseteq \mathcal F[X](x) + \mathcal F[Y](x)$
    (\cref{def:filippovMap}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), equation (26). -/)
  (proof := /-- $X + Y$ is the image of $(X, Y)$ under the addition map $F \times F \to F$.  Apply
    \cref{lem:filippovMap-clm-comp} and then \cref{lem:filippovMap-prod-subset}. -/)]
lemma filippovMap_add_subset [ProperSpace F] {N : ℝ} (hX : ∀ᶠ y in 𝓝 x ⊓ ae volume, ‖X y‖ ≤ M)
    (hY : ∀ᶠ y in 𝓝 x ⊓ ae volume, ‖Y y‖ ≤ N) :
    filippovMap (X + Y) x ⊆ filippovMap X x + filippovMap Y x := by
  have hXY : ∀ᶠ y in 𝓝 x ⊓ ae volume, ‖(X y, Y y)‖ ≤ max M N :=
    (hX.and hY).mono fun y h => by rw [Prod.norm_def]; exact max_le_max h.1 h.2
  have hfun : (fun y => (ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F)
      (X y, Y y)) = X + Y := by
    ext y
    simp
  have h := filippovMap_clm_comp (ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F)
    hXY
  rw [hfun] at h
  rw [h]
  rintro _ ⟨⟨a, b⟩, hab, rfl⟩
  obtain ⟨ha, hb⟩ := filippovMap_prod_subset X Y x hab
  exact ⟨a, ha, b, hb, by simp⟩

/-- **Sum rule, equality case.**  If `Y` is continuous at `x` and nonempty open sets have positive
measure, the Filippov map of `X + Y` at `x` is the sum of the Filippov maps.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
equation (26). -/
@[blueprint "lem:filippovMap-add-eq-of-continuousAt"
  (title := "Sum rule with a continuous summand")
  (latexEnv := "lemma")
  (statement := /-- Let the measure on $E$ be positive on nonempty open sets.  If $Y$ is continuous
    at $x$, then $\mathcal F[X + Y](x) = \mathcal F[X](x) + \mathcal F[Y](x)$
    (\cref{def:filippovMap}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), equation (26). -/)
  (proof := /-- Write $X + Y$ as $Y(x) + X$ plus $Y - Y(x)$, which tends to $0$ at $x$.  Apply
    \cref{lem:filippovMap-add-of-tendsto-zero}, \cref{lem:filippovMap-const-add} and
    \cref{lem:filippovMap-eq-singleton-of-continuousAt}. -/)]
theorem filippovMap_add_eq_of_continuousAt [(volume : Measure E).IsOpenPosMeasure] (X : E → F)
    (hY : ContinuousAt Y x) : filippovMap (X + Y) x = filippovMap X x + filippovMap Y x := by
  have hlim : Tendsto (fun y => Y y - Y x) (𝓝 x ⊓ ae volume) (𝓝 0) := by
    have h := (Filter.Tendsto.sub (hY : Tendsto Y (𝓝 x) (𝓝 (Y x)))
      (tendsto_const_nhds (x := Y x))).mono_left (inf_le_left (b := ae volume))
    rwa [sub_self] at h
  have h := filippovMap_add_of_tendsto_zero (X := fun y => Y x + X y) hlim
  rw [show ((fun y => Y x + X y) + fun y => Y y - Y x) = X + Y by ext y; simp; abel] at h
  rw [h, filippovMap_const_add, filippovMap_eq_singleton_of_continuousAt hY, add_comm,
    singleton_add]
  rfl

/-- **Matrix transformation rule.**  If `Z` is continuous at `x`, `X` is essentially bounded near
`x`, and `F` is proper, the Filippov map of `y ↦ Z y (X y)` at `x` is the image of the Filippov
map of `X` under `Z x`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
equation (29). -/
@[blueprint "lem:filippovMap-clm-apply"
  (title := "Matrix transformation rule for the Filippov map")
  (latexEnv := "lemma")
  (statement := /-- Let $F$ be a proper space and $Z : E \to L(F, G)$ continuous at $x$.  If
    $\|X(y)\| \le M$ for almost every $y$ in a neighborhood of $x$, then
    $\mathcal F[Z X](x) = Z(x)\,\mathcal F[X](x)$ (\cref{def:filippovMap}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), equation (29). -/)
  (proof := /-- Write $Z X$ as $Z(x) X$ plus $(Z - Z(x)) X$.  The second term is bounded by
    $\|Z(y) - Z(x)\| M$, which tends to $0$, so
    \cref{lem:filippovMap-add-of-tendsto-zero} removes it, and \cref{lem:filippovMap-clm-comp}
    handles the first. -/)]
theorem filippovMap_clm_apply [ProperSpace F] {Z : E → F →L[ℝ] G} (hZ : ContinuousAt Z x)
    (hX : ∀ᶠ y in 𝓝 x ⊓ ae volume, ‖X y‖ ≤ M) :
    filippovMap (fun y => Z y (X y)) x = Z x '' filippovMap X x := by
  have hlim : Tendsto (fun y => (Z y - Z x) (X y)) (𝓝 x ⊓ ae volume) (𝓝 0) := by
    have hZ0 : Tendsto (fun y => ‖Z y - Z x‖) (𝓝 x) (𝓝 0) := by
      have h := (Filter.Tendsto.sub (hZ : Tendsto Z (𝓝 x) (𝓝 (Z x)))
        (tendsto_const_nhds (x := Z x))).norm
      rwa [sub_self, norm_zero] at h
    have h0 : Tendsto (fun y => ‖Z y - Z x‖ * M) (𝓝 x ⊓ ae volume) (𝓝 0) := by
      simpa using (hZ0.mono_left inf_le_left).mul_const M
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [hX] with y hy
    exact ((Z y - Z x).le_opNorm (X y)).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  have hfun : (fun y => Z y (X y)) = (fun y => Z x (X y)) + fun y => (Z y - Z x) (X y) := by
    ext y
    simp
  rw [hfun, filippovMap_add_of_tendsto_zero hlim, filippovMap_clm_comp (Z x) hX]

end Calculus

/-! ## Metric form and the sign function -/

/-- **The defining formula with balls.**  In a metric space, the Filippov map is the intersection
of the closed convex hulls of `X '' (ball x δ \ S)` over `δ > 0` and null sets `S`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
equation (19). -/
@[blueprint "lem:filippovMap-eq-iInter-ball-diff"
  (title := "The Filippov map with balls")
  (latexEnv := "lemma")
  (statement := /-- If $E$ is a metric space with a measure $\mu$, then
    \[ \mathcal F[X](x) = \bigcap_{\delta > 0} \bigcap_{\mu(S) = 0}
       \overline{\mathrm{co}}\, X\bigl(B(x, \delta) \setminus S\bigr) \]
    (\cref{def:filippovMap}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), equation (19). -/)
  (proof := /-- Each set $B(x, \delta) \setminus S$ contains a neighborhood of $x$ minus a null
    set.  Conversely, a set containing $U \setminus S$, with $U$ a neighborhood of $x$, contains
    some $B(x, \delta) \setminus S$, and closed convex hulls are monotone. -/)]
theorem filippovMap_eq_iInter_ball_diff [PseudoMetricSpace E] [MeasureSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (X : E → F) (x : E) :
    filippovMap X x = ⋂ δ > (0 : ℝ), ⋂ (S : Set E) (_ : volume S = 0),
      closedConvexHull ℝ (X '' (ball x δ \ S)) := by
  ext v
  simp only [mem_filippovMap_iff, mem_iInter]
  constructor
  · intro h δ hδ S hS
    exact h _ (inter_mem_inf (ball_mem_nhds x hδ) (compl_mem_ae_iff.2 hS))
  · intro h A hA
    obtain ⟨U, hU, T, hT, rfl⟩ := mem_inf_iff.1 hA
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
    have hsub : ball x δ \ Tᶜ ⊆ U ∩ T := fun y hy => ⟨hδU hy.1, by simpa using hy.2⟩
    exact (closedConvexHull ℝ).monotone (image_mono hsub) (h δ hδ Tᶜ (mem_ae_iff.1 hT))

/-- The Filippov map of `-sign` at `0` is `[-1, 1]`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
equation (20). -/
@[blueprint "lem:filippovMap-neg-sign-zero"
  (title := "Filippov map of the sign function at zero")
  (latexEnv := "lemma")
  (statement := /-- With Lebesgue measure on $\mathbb{R}$,
    $\mathcal F[-\mathrm{sign}](0) = [-1, 1]$ (\cref{def:filippovMap}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), equation (20). -/)
  (proof := /-- Since $|\mathrm{sign}| \le 1$, the map lies in $[-1, 1]$
    (\cref{lem:filippovMap-subset-closedBall}).  Every neighborhood of $0$ minus a null set
    contains positive and negative points, so $-1$ and $1$ lie in every closed convex hull, and
    the values are convex (\cref{lem:convex-filippovMap}). -/)]
theorem filippovMap_neg_sign_zero : filippovMap (fun y : ℝ => -Real.sign y) 0 = Icc (-1) 1 := by
  apply Subset.antisymm
  · have h : filippovMap (fun y : ℝ => -Real.sign y) 0 ⊆ closedBall 0 1 :=
      filippovMap_subset_closedBall (Eventually.of_forall fun y => by
        rcases Real.sign_apply_eq y with h | h | h <;> simp [h])
    simpa [Real.closedBall_eq_Icc] using h
  have hside : ∀ A ∈ 𝓝 (0 : ℝ) ⊓ ae volume, (∃ y ∈ A, 0 < y) ∧ ∃ y ∈ A, y < 0 := by
    intro A hA
    obtain ⟨U, hU, T, hT, rfl⟩ := mem_inf_iff.1 hA
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    have hball : ∀ y : ℝ, -ε < y → y < ε → y ∈ U := fun y h1 h2 =>
      hεU (by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]; exact ⟨h1, h2⟩)
    have := nhds_inf_ae_neBot (volume : Measure ℝ) (ε / 2)
    have := nhds_inf_ae_neBot (volume : Measure ℝ) (-(ε / 2))
    obtain ⟨y, hy, hyT⟩ := Filter.nonempty_of_mem
      (inter_mem_inf (Ioo_mem_nhds (half_pos hε) (half_lt_self hε)) hT :
        Ioo 0 ε ∩ T ∈ 𝓝 (ε / 2) ⊓ ae volume)
    obtain ⟨z, hz, hzT⟩ := Filter.nonempty_of_mem
      (inter_mem_inf (Ioo_mem_nhds (neg_lt_neg (half_lt_self hε)) (neg_neg_of_pos (half_pos hε)))
        hT : Ioo (-ε) 0 ∩ T ∈ 𝓝 (-(ε / 2)) ⊓ ae volume)
    exact ⟨⟨y, ⟨hball y (by linarith [hy.1]) hy.2, hyT⟩, hy.1⟩,
      ⟨z, ⟨hball z hz.1 (by linarith [hz.2]), hzT⟩, hz.2⟩⟩
  have h1 : (1 : ℝ) ∈ filippovMap (fun y : ℝ => -Real.sign y) 0 :=
    mem_filippovMap_iff.2 fun A hA => by
      obtain ⟨y, hyA, hy⟩ := (hside A hA).2
      exact subset_closedConvexHull ⟨y, hyA, by simp [Real.sign_of_neg hy]⟩
  have h2 : (-1 : ℝ) ∈ filippovMap (fun y : ℝ => -Real.sign y) 0 :=
    mem_filippovMap_iff.2 fun A hA => by
      obtain ⟨y, hyA, hy⟩ := (hside A hA).1
      exact subset_closedConvexHull ⟨y, hyA, by simp [Real.sign_of_pos hy]⟩
  rw [← segment_eq_Icc (by norm_num)]
  exact convex_filippovMap.segment_subset h2 h1

/-- Away from `0`, the Filippov map of `-sign` is `{-sign x}`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
equation (20). -/
@[blueprint "lem:filippovMap-neg-sign-of-ne-zero"
  (title := "Filippov map of the sign function away from zero")
  (latexEnv := "lemma")
  (statement := /-- With Lebesgue measure on $\mathbb{R}$,
    $\mathcal F[-\mathrm{sign}](x) = \{-\mathrm{sign}(x)\}$ for $x \ne 0$
    (\cref{def:filippovMap}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), equation (20). -/)
  (proof := /-- $\mathrm{sign}$ is constant near $x \ne 0$, hence continuous at $x$.  Apply
    \cref{lem:filippovMap-eq-singleton-of-continuousAt}. -/)]
theorem filippovMap_neg_sign_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    filippovMap (fun y : ℝ => -Real.sign y) x = {-Real.sign x} := by
  refine filippovMap_eq_singleton_of_continuousAt ?_
  refine (continuousAt_const (y := -Real.sign x)).congr ?_
  rcases hx.lt_or_gt with h | h
  · filter_upwards [Iio_mem_nhds h] with y hy
    rw [Real.sign_of_neg h, Real.sign_of_neg hy]
  · filter_upwards [Ioi_mem_nhds h] with y hy
    rw [Real.sign_of_pos h, Real.sign_of_pos hy]
