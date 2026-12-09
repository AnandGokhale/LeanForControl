/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Architect

/-!
# The minimal Lipschitz constant

`Lip f on C` (`lipschitzConstant C f`) is the smallest Lipschitz constant of `f` on `C`, in
`[0, +∞]`.  It is tied to Mathlib's `LipschitzOnWith` by `lipschitzConstant_le_iff`.  Its basic
properties are those of an operator norm: it
vanishes exactly on constant maps, is homogeneous and subadditive for maps into a normed space, and
is submultiplicative under composition.  After `open scoped Lipschitz`:

| Notation | Definition | Meaning |
|---|---|---|
| `Lip f on C` | `lipschitzConstant C f` | minimal Lipschitz constant of `f` on `C` |
| `Lip f` | `lipschitzConstant Set.univ f` | minimal Lipschitz constant of `f` |

The file also holds a Lipschitz map along a locally Lipschitz curve
(`LipschitzOnWith.locallyLipschitzOn_comp`; the speed bound, which needs Rademacher's theorem, is
in `Contraction/Norms/LipschitzAlmostEverywhere.lean`) and the strict grade between nonexpansive
and contraction (`StrictlyContractingOn`).
-/

@[expose] public section

open Set
open scoped NNReal ENNReal

variable {α β : Type*} [MetricSpace α] [MetricSpace β]

/-- **The minimal Lipschitz constant** of `f` on `C`,
`Lip f on C = sup_{x ≠ y ∈ C} d(f x, f y) / d(x, y)`, in `[0, +∞]`.  On a set with fewer than two
points the supremum is empty and the constant is `0`. -/
@[blueprint "def:lipschitzConstant"
  (title := "Minimal Lipschitz constant")
  (statement := /-- For metric spaces $(\mathcal{X}, d_{\mathcal{X}})$ and
    $(\mathcal{Y}, d_{\mathcal{Y}})$, a map $T : \mathcal{X} \to \mathcal{Y}$ and
    $C \subseteq \mathcal{X}$, the \emph{minimal Lipschitz constant} of $T$ on $C$ is
    \[ \operatorname{Lip}(T) = \sup_{x \ne y \in C}
      \frac{d_{\mathcal{Y}}(T(x), T(y))}{d_{\mathcal{X}}(x, y)} \in [0, +\infty], \]
    which is $0$ when $C$ has fewer than two points. -/)]
noncomputable def lipschitzConstant (C : Set α) (f : α → β) : ℝ≥0∞ :=
  ⨆ (x ∈ C) (y ∈ C) (_ : x ≠ y), edist (f x) (f y) / edist x y

namespace Lipschitz

/-- `Lip f` and `Lip f on C`: the minimal Lipschitz constant. -/
scoped syntax:max "Lip " term:max (" on " term:max)? : term

scoped macro_rules
  | `(Lip $f on $C) => `(lipschitzConstant $C $f)
  | `(Lip $f) => `(lipschitzConstant Set.univ $f)

end Lipschitz

open scoped Lipschitz

/-- `Lip f on C ≤ K` exactly when `K` is a Lipschitz constant of `f` on `C`. -/
@[blueprint "lem:lipschitzConstant-le-iff"
  (title := "Bounds on the minimal Lipschitz constant")
  (latexEnv := "lemma")
  (statement := /-- For $\ell \ge 0$, $\operatorname{Lip}(T) \le \ell$ on $C$
    (\cref{def:lipschitzConstant}) if and only if
    $d_{\mathcal{Y}}(T(x), T(y)) \le \ell \, d_{\mathcal{X}}(x, y)$ for all $x, y \in C$. -/)
  (proof := /-- $\operatorname{Lip}(T) \le \ell$ means that every quotient is at most $\ell$;
    multiply through by $d_{\mathcal{X}}(x, y)$, which is finite.  The case $x = y$ holds trivially
    on both sides. -/)]
theorem lipschitzConstant_le_iff {C : Set α} {f : α → β} {K : ℝ≥0} :
    Lip f on C ≤ K ↔ LipschitzOnWith K f C := by
  simp only [lipschitzConstant, iSup_le_iff, LipschitzOnWith]
  refine forall₂_congr fun x _ => forall₂_congr fun y _ => ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inr ENNReal.coe_ne_top) (Or.inl (edist_ne_top x y))]
  refine ⟨fun h => ?_, fun h _ => h⟩
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · exact h hxy

/-- The minimal Lipschitz constant, when finite, is itself a Lipschitz constant. -/
@[blueprint "lem:lipschitzOnWith-lipschitzConstant"
  (title := "The minimal Lipschitz constant is a Lipschitz constant")
  (latexEnv := "lemma")
  (statement := /-- If $\operatorname{Lip}(T) < +\infty$ on $C$ (\cref{def:lipschitzConstant}),
    then $d_{\mathcal{Y}}(T(x), T(y)) \le \operatorname{Lip}(T) \, d_{\mathcal{X}}(x, y)$ for all
    $x, y \in C$. -/)
  (proof := /-- Take $\ell = \operatorname{Lip}(T)$ in \cref{lem:lipschitzConstant-le-iff}. -/)]
theorem lipschitzOnWith_lipschitzConstant {C : Set α} {f : α → β} (h : Lip f on C ≠ ⊤) :
    LipschitzOnWith (Lip f on C).toNNReal f C :=
  lipschitzConstant_le_iff.1 (ENNReal.coe_toNNReal h).ge

/-! ## Basic properties -/

/-- Each quotient `d(f x, f y) / d(x, y)`, `x ≠ y` in `C`, is at most `Lip f on C`. -/
private lemma edist_div_edist_le_lipschitzConstant {C : Set α} {f : α → β} {x y : α} (hx : x ∈ C)
    (hy : y ∈ C) (hxy : x ≠ y) :
    edist (f x) (f y) / edist x y ≤ Lip f on C :=
  le_iSup₂_of_le x hx <| le_iSup₂_of_le y hy <| le_iSup_of_le hxy le_rfl

/-- `Lip f on C ≤ K` as soon as every quotient `d(f x, f y) / d(x, y)`, `x ≠ y` in `C`, is. -/
private lemma lipschitzConstant_le_of_edist_div_edist_le {C : Set α} {f : α → β} {K : ℝ≥0∞}
    (h : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → edist (f x) (f y) / edist x y ≤ K) :
    Lip f on C ≤ K :=
  iSup₂_le fun x hx => iSup₂_le fun y hy => iSup_le (h x hx y hy)

/-- **Positive definiteness of `Lip`**: `Lip f on C = 0` exactly when `f` is constant on `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 4.7 (LI1). -/
@[blueprint "ctds:eq:Lip:positive-definite"
  (title := "Positive definiteness of the minimal Lipschitz constant")
  (latexEnv := "lemma")
  (statement := /-- For metric spaces $\mathcal{X}$, $\mathcal{Y}$, a map
    $T : \mathcal{X} \to \mathcal{Y}$ and $C \subseteq \mathcal{X}$,
    $\operatorname{Lip}(T) = 0$ on $C$ (\cref{def:lipschitzConstant}) if and only if $T$ is
    constant on $C$: $T(x) = T(y)$ for all $x, y \in C$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~4.7
    (LI1). -/)
  (proof := /-- By \cref{lem:lipschitzConstant-le-iff} with $\ell = 0$,
    $\operatorname{Lip}(T) = 0$ if and only if $d_{\mathcal{Y}}(T(x), T(y)) \le 0$ for all
    $x, y \in C$, that is, $T(x) = T(y)$. -/)]
theorem lipschitzConstant_eq_zero_iff {C : Set α} {f : α → β} :
    Lip f on C = 0 ↔ ∀ x ∈ C, ∀ y ∈ C, f x = f y := by
  rw [← nonpos_iff_eq_zero, ← ENNReal.coe_zero, lipschitzConstant_le_iff,
    LipschitzOnWith.zero_iff]

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set α}

/-- **Homogeneity of `Lip`**: `Lip (a f) on C = |a| Lip f on C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 4.7 (LI2). -/
@[blueprint "ctds:eq:Lip:homogeneity"
  (title := "Homogeneity of the minimal Lipschitz constant")
  (latexEnv := "lemma")
  (statement := /-- For a metric space $\mathcal{X}$, a real normed space $E$, a map
    $F : \mathcal{X} \to E$, $C \subseteq \mathcal{X}$ and $a \in \mathbb{R}$, the minimal
    Lipschitz constants on $C$ (\cref{def:lipschitzConstant}) satisfy
    $\operatorname{Lip}(a F) = |a| \operatorname{Lip}(F)$, in $[0, +\infty]$ with
    $0 \cdot (+\infty) = 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~4.7
    (LI2). -/)
  (proof := /-- Each quotient scales by $|a|$:
    $\|a F(x) - a F(y)\| = |a| \, \|F(x) - F(y)\|$; take the supremum over $x \ne y$ in $C$. -/)]
theorem lipschitzConstant_smul (a : ℝ) (f : α → E) :
    Lip (a • f) on C = ENNReal.ofReal |a| * Lip f on C := by
  simp only [lipschitzConstant, Pi.smul_apply, edist_smul₀, ENNReal.smul_def, smul_eq_mul,
    mul_div_assoc, ENNReal.mul_iSup, ← eNorm_eq_nnNorm, Real.eNorm_eq_ofReal_abs]

omit [NormedSpace ℝ E] in
/-- **Subadditivity of `Lip`**: `Lip (f + g) on C ≤ Lip f on C + Lip g on C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 4.7 (LI3). -/
@[blueprint "ctds:eq:Lip:subadditivity"
  (title := "Subadditivity of the minimal Lipschitz constant")
  (latexEnv := "lemma")
  (statement := /-- For a metric space $\mathcal{X}$, a normed additive group $E$, maps
    $F, G : \mathcal{X} \to E$ and $C \subseteq \mathcal{X}$, the minimal Lipschitz constants
    on $C$ (\cref{def:lipschitzConstant}) satisfy
    $\operatorname{Lip}(F + G) \le \operatorname{Lip}(F) + \operatorname{Lip}(G)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~4.7
    (LI3). -/)
  (proof := /-- By the triangle inequality,
    $\|(F + G)(x) - (F + G)(y)\| \le \|F(x) - F(y)\| + \|G(x) - G(y)\|$, and each quotient on
    the right is at most the corresponding minimal constant. -/)]
theorem lipschitzConstant_add_le (f g : α → E) :
    Lip (f + g) on C ≤ Lip f on C + Lip g on C := by
  refine lipschitzConstant_le_of_edist_div_edist_le fun x hx y hy hxy => ?_
  calc edist ((f + g) x) ((f + g) y) / edist x y
      ≤ (edist (f x) (f y) + edist (g x) (g y)) / edist x y :=
        ENNReal.div_le_div_right (edist_add_add_le _ _ _ _) _
    _ = edist (f x) (f y) / edist x y + edist (g x) (g y) / edist x y := ENNReal.add_div
    _ ≤ Lip f on C + Lip g on C :=
        add_le_add (edist_div_edist_le_lipschitzConstant hx hy hxy)
          (edist_div_edist_le_lipschitzConstant hx hy hxy)

omit [NormedSpace ℝ E] in
/-- **`Lip` ignores constant offsets**: `Lip (fun x => f x + d) on C = Lip f on C`. -/
@[blueprint "lem:lipschitzConstant-add-const"
  (title := "The minimal Lipschitz constant ignores constant offsets")
  (latexEnv := "lemma")
  (statement := /-- For a metric space $\mathcal{X}$, a normed additive group $E$, a map
    $F : \mathcal{X} \to E$, $d \in E$ and $C \subseteq \mathcal{X}$, the minimal Lipschitz
    constants on $C$ (\cref{def:lipschitzConstant}) satisfy
    $\operatorname{Lip}(F + d) = \operatorname{Lip}(F)$. -/)
  (proof := /-- The offset cancels from every increment:
    $\|(F(x) + d) - (F(y) + d)\| = \|F(x) - F(y)\|$. -/)]
theorem lipschitzConstant_add_const (f : α → E) (d : E) :
    Lip (fun x => f x + d) on C = Lip f on C := by
  simp only [lipschitzConstant, edist_add_right]

end Normed

/-- **Submultiplicativity of `Lip`**: if `g` maps `C` into `D`, then
`Lip (f ∘ g) on C ≤ Lip f on D * Lip g on C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 4.7 (LI4). -/
@[blueprint "ctds:eq:Lip:sub-multiplicativity"
  (title := "Submultiplicativity of the minimal Lipschitz constant")
  (latexEnv := "lemma")
  (statement := /-- For metric spaces $\mathcal{X}$, $\mathcal{Y}$, $\mathcal{Z}$, maps
    $G : \mathcal{X} \to \mathcal{Y}$ and $F : \mathcal{Y} \to \mathcal{Z}$, and sets
    $C \subseteq \mathcal{X}$, $D \subseteq \mathcal{Y}$ with $G(C) \subseteq D$, the minimal
    Lipschitz constants (\cref{def:lipschitzConstant}) satisfy
    $\operatorname{Lip}(F \circ G) \le \operatorname{Lip}(F) \operatorname{Lip}(G)$, with
    $\operatorname{Lip}(F \circ G)$ and $\operatorname{Lip}(G)$ on $C$ and
    $\operatorname{Lip}(F)$ on $D$, in $[0, +\infty]$ with $0 \cdot (+\infty) = 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~4.7
    (LI4). -/)
  (proof := /-- Let $x \ne y$ in $C$.  If $G(x) = G(y)$, the quotient of $F \circ G$ at $x, y$
    is $0$.  Otherwise $G(x) \ne G(y)$ lie in $D$, and the quotient factors through
    $d(G(x), G(y))$, which is positive and finite:
    \[ \frac{d(F(G(x)), F(G(y)))}{d(x, y)}
      = \frac{d(F(G(x)), F(G(y)))}{d(G(x), G(y))} \cdot \frac{d(G(x), G(y))}{d(x, y)}
      \le \operatorname{Lip}(F) \operatorname{Lip}(G). \]
    Take the supremum over $x \ne y$ in $C$. -/)]
theorem lipschitzConstant_comp_le {γ : Type*} [MetricSpace γ] {C : Set α} {D : Set β}
    {f : β → γ} {g : α → β}
    (hg : MapsTo g C D) :
    Lip (f ∘ g) on C ≤ Lip f on D * Lip g on C := by
  refine lipschitzConstant_le_of_edist_div_edist_le fun x hx y hy hxy => ?_
  rcases eq_or_ne (g x) (g y) with hgxy | hgxy
  · simp [hgxy]
  -- the quotient factors through `d(g x, g y)`, which is positive and finite
  rw [Function.comp_apply, Function.comp_apply,
    ← ENNReal.div_mul_div_cancel (edist_pos.2 hgxy).ne' (edist_ne_top (g x) (g y))]
  exact mul_le_mul' (edist_div_edist_le_lipschitzConstant (hg hx) (hg hy) hgxy)
    (edist_div_edist_le_lipschitzConstant hx hy hxy)

/-! ## Lipschitz maps along curves -/

section Curves

/-- **A Lipschitz map along a locally Lipschitz curve**: if `T` is `ℓ`-Lipschitz on `𝒰` and the
curve `x` is locally Lipschitz on `[0, ∞)` with values in `𝒰`, then `T ∘ x` is locally Lipschitz
on `[0, ∞)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.2 (i). -/
@[blueprint "ctds:ex:cts-Lip:i"
  (title := "A Lipschitz map along a locally Lipschitz curve")
  (latexEnv := "lemma")
  (statement := /-- Let $T : \mathcal{X} \to \mathcal{Y}$ be $\ell$-Lipschitz on
    $\mathcal{U} \subseteq \mathcal{X}$, and let $x : [0, \infty) \to \mathcal{U}$ be locally
    Lipschitz, that is, Lipschitz on a neighbourhood in $[0, \infty)$ of each time.  Then
    $y = T \circ x$ is locally Lipschitz on $[0, \infty)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E1.2~(i). -/)
  (proof := /-- If $x$ is $L$-Lipschitz on a neighbourhood $V$ of $t$ in $[0, \infty)$, then
    $d(y(t_1), y(t_2)) \le \ell\, d(x(t_1), x(t_2)) \le \ell L |t_1 - t_2|$ for
    $t_1, t_2 \in V$, as $x(t_1), x(t_2) \in \mathcal{U}$. -/)]
theorem LipschitzOnWith.locallyLipschitzOn_comp {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {T : X → Y} {ℓ : ℝ≥0} {𝒰 : Set X} {x : ℝ → X}
    (hT : LipschitzOnWith ℓ T 𝒰)
    (hx : LocallyLipschitzOn (Ici 0) x)
    (hx𝒰 : MapsTo x (Ici 0) 𝒰) :
    LocallyLipschitzOn (Ici 0) (T ∘ x) := by
  intro t ht
  obtain ⟨L, V, hV, hxV⟩ := hx ht
  -- on `V ∩ [0, ∞)` the curve is `L`-Lipschitz with values in `𝒰`, where `T` is `ℓ`-Lipschitz
  exact ⟨ℓ * L, V ∩ Ici 0, Filter.inter_mem hV self_mem_nhdsWithin,
    hT.comp (hxV.mono inter_subset_left) (hx𝒰.mono_left inter_subset_right)⟩

end Curves

/-! ## Strictly contracting maps -/

section StrictlyContracting

variable {α β : Type*} [MetricSpace α] [MetricSpace β]

/-- A map `f` is **strictly contracting** on `s` if it strictly decreases the distance between any
two distinct points of `s`.  No uniform factor below `1` is asked for (compare Mathlib's
`ContractingWith`); the global notion is `s = univ`. -/
@[blueprint "def:strictlyContractingOn"
  (title := "Strictly contracting maps")
  (statement := /-- A map $T : \mathcal{X} \to \mathcal{Y}$ between metric spaces is
    \emph{strictly contracting} on $S \subseteq \mathcal{X}$ if
    $d_{\mathcal{Y}}(T(x), T(y)) < d_{\mathcal{X}}(x, y)$ for all distinct $x, y \in S$. -/)]
def StrictlyContractingOn (f : α → β) (s : Set α) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → dist (f x) (f y) < dist x y

end StrictlyContracting
