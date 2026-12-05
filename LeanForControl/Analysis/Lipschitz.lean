import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Contracting
import Architect

/-!
# The minimal Lipschitz constant

`Lip f on C` (`lipschitzConstant C f`) is the smallest Lipschitz constant of `f` on `C`, in
`[0, +∞]`.  It is tied to Mathlib's `LipschitzOnWith` by `lipschitzConstant_le_iff`: every other
fact about it goes through that lemma.  After `open scoped Lipschitz`:

| Notation | Definition | Meaning |
|---|---|---|
| `Lip f on C` | `lipschitzConstant C f` | minimal Lipschitz constant of `f` on `C` |
| `Lip f` | `lipschitzConstant Set.univ f` | minimal Lipschitz constant of `f` |
-/

open Set
open scoped NNReal ENNReal

variable {α β : Type*} [PseudoMetricSpace α] [PseudoEMetricSpace β]

/-- **The minimal Lipschitz constant** of `f` on `C`,
`Lip f on C = sup_{x ≠ y ∈ C} d(f x, f y) / d(x, y)`, in `[0, +∞]`.  On a set with fewer than two
points the supremum is empty and the constant is `0`.  The domain is a pseudo-metric space so that
the distances `d(x, y)` are finite. -/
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

/-- The three facts after the book's definition of Lipschitz maps: `T` is Lipschitz iff
`Lip T < ∞`, nonexpansive (`LipschitzWith 1`) iff `Lip T ≤ 1`, and a contraction (Mathlib's
`ContractingWith`) iff `Lip T < 1`. -/
@[blueprint "ctds:def:Lipschitz"
  (title := "Lipschitz maps, nonexpansive maps and contractions")
  (statement := /-- Let $T : \mathcal{X} \to \mathcal{X}$ be a self-map of a metric space
    $(\mathcal{X}, d)$, with minimal Lipschitz constant $\operatorname{Lip}(T)$
    (\cref{def:lipschitzConstant}).  Then $T$ is Lipschitz (there is $\ell \ge 0$ with
    $d(T(x), T(y)) \le \ell \, d(x, y)$ for all $x, y$) if and only if
    $\operatorname{Lip}(T) < +\infty$; nonexpansive (Lipschitz with $\ell = 1$) if and only if
    $\operatorname{Lip}(T) \le 1$; and a contraction (Lipschitz with some $\ell < 1$) if and only
    if $\operatorname{Lip}(T) < 1$. -/)
  (proof := /-- Each direction is \cref{lem:lipschitzConstant-le-iff}, together with
    \cref{lem:lipschitzOnWith-lipschitzConstant} for the converses of the first and the
    third. -/)]
theorem lipschitzConstant_characterizations {X : Type*} [MetricSpace X] (T : X → X) :
    ((∃ ℓ, LipschitzWith ℓ T) ↔ Lip T < ⊤) ∧
    (LipschitzWith 1 T ↔ Lip T ≤ 1) ∧
    ((∃ ℓ, ContractingWith ℓ T) ↔ Lip T < 1) := by
  simp only [← lipschitzOnWith_univ, ContractingWith]
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · -- a Lipschitz constant `ℓ` bounds `Lip T`
    rintro ⟨ℓ, h⟩
    exact (lipschitzConstant_le_iff.2 h).trans_lt ENNReal.coe_lt_top
  · -- a finite `Lip T` is itself a Lipschitz constant
    intro h
    exact ⟨_, lipschitzOnWith_lipschitzConstant h.ne⟩
  · -- nonexpansive is the case `ℓ = 1`
    rw [← ENNReal.coe_one, lipschitzConstant_le_iff]
  · -- a contraction factor `ℓ < 1` bounds `Lip T`
    rintro ⟨ℓ, hℓ, h⟩
    exact (lipschitzConstant_le_iff.2 h).trans_lt (by exact_mod_cast hℓ)
  · -- `Lip T < 1` is itself a contraction factor
    intro h
    have hfin : Lip T ≠ ⊤ := (h.trans ENNReal.one_lt_top).ne
    refine ⟨(Lip T).toNNReal, ?_, lipschitzOnWith_lipschitzConstant hfin⟩
    rwa [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hfin, ENNReal.coe_one]
