/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Architect
import Mathlib.Tactic.Linarith

/-!
# Nonnegative, positive and Metzler matrices; the Metzler majorant

* `Matrix.IsNonnegative`, `Matrix.IsPositive` — every entry is nonnegative, respectively positive.
  Mathlib's only order on matrices (scoped `MatrixOrder`) is the Loewner order, so `0 ≤ A` does
  not mean this.
* `Matrix.IsMetzler` — a real square matrix whose off-diagonal entries are nonnegative.
* `Matrix.metzlerMajorant` — the Metzler majorant `|A|_M`, which keeps the diagonal of `A` and
  replaces each off-diagonal entry by its absolute value.  It is Metzler, and it is what the
  diagonally weighted ℓ¹ and ℓ∞ log norms of `A` see.
* Basic facts: a nonnegative matrix preserves the entrywise order of vectors
  (`Matrix.IsNonnegative.mulVec_mono`), hence `e(k + 1) ≤ M e(k)` gives `e(k) ≤ Mᵏ e(0)`
  (`Matrix.IsNonnegative.le_pow_mulVec_of_succ_le_mulVec`), and is its own absolute value; a
  Metzler matrix has a nonnegative shift `M + γ I` (`Matrix.exists_add_smul_one_nonneg`).

Mathlib has no Metzler notion.

Reference: F. Bullo, *Contraction Theory for Dynamical Systems* (ed. 1.0, 2022), Section 2.4.3.
-/

@[expose] public section

namespace Matrix

variable {m n : Type*}

/-- **Nonnegative matrix**: every entry is nonnegative. -/
@[blueprint "def:isNonnegative"
  (title := "Nonnegative matrix")
  (statement := /-- A matrix $A \in \mathbb{R}^{m \times n}$ is \emph{nonnegative} if
    $a_{ij} \ge 0$ for all $i$ and $j$. -/)]
def IsNonnegative (A : Matrix m n ℝ) : Prop := ∀ i j, 0 ≤ A i j

/-- **Positive matrix**: every entry is positive. -/
@[blueprint "def:isPositive"
  (title := "Positive matrix")
  (statement := /-- A matrix $A \in \mathbb{R}^{m \times n}$ is \emph{positive} if $a_{ij} > 0$
    for all $i$ and $j$. -/)]
def IsPositive (A : Matrix m n ℝ) : Prop := ∀ i j, 0 < A i j

/-- A positive matrix maps positive vectors to positive vectors. -/
theorem IsPositive.mulVec_pos [Fintype n] [Nonempty n] {A : Matrix m n ℝ} (hA : A.IsPositive)
    {x : n → ℝ} (hx : ∀ j, 0 < x j) (i : m) : 0 < (A *ᵥ x) i :=
  Finset.sum_pos (fun j _ => mul_pos (hA i j) (hx j)) Finset.univ_nonempty

/-- **A nonnegative matrix is order preserving**: `x ≤ y` entrywise gives `A x ≤ A y`
entrywise. -/
@[blueprint "lem:isNonnegative-mulVec-mono"
  (title := "Nonnegative matrices preserve the entrywise order")
  (latexEnv := "lemma")
  (statement := /-- If $A \in \mathbb{R}^{m \times n}$ is nonnegative (\cref{def:isNonnegative})
    and $x, y \in \mathbb{R}^n$ satisfy $x \le y$ entrywise, then $A x \le A y$ entrywise. -/)
  (proof := /-- $(A y)_i - (A x)_i = \sum_j a_{ij} (y_j - x_j)$ is a sum of products of
    nonnegative numbers. -/)]
theorem IsNonnegative.mulVec_mono [Fintype n] {A : Matrix m n ℝ} (hA : A.IsNonnegative)
    {x y : n → ℝ} (hxy : x ≤ y) :
    A *ᵥ x ≤ A *ᵥ y :=
  fun i => Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxy j) (hA i j)

/-- **Discrete comparison for nonnegative matrices**: if `M` is nonnegative and
`e(k + 1) ≤ M e(k)` componentwise for every `k`, then `e(k) ≤ Mᵏ e(0)` componentwise for every
`k`. -/
@[blueprint "lem:isNonnegative-le-pow-mulVec"
  (title := "Discrete comparison for nonnegative matrices")
  (latexEnv := "lemma")
  (statement := /-- Let $M \in \mathbb{R}^{n \times n}$ be nonnegative (\cref{def:isNonnegative})
    and let $e : \mathbb{N} \to \mathbb{R}^n$ satisfy $e(k + 1) \le M e(k)$ componentwise for
    every $k$.  Then $e(k) \le M^k e(0)$ componentwise for every $k$. -/)
  (proof := /-- Induction on $k$; $k = 0$ is equality.  Multiplication by the nonnegative $M$
    preserves the componentwise order, so $e(k) \le M^k e(0)$ gives
    $e(k + 1) \le M e(k) \le M M^k e(0) = M^{k + 1} e(0)$. -/)]
theorem IsNonnegative.le_pow_mulVec_of_succ_le_mulVec [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {e : ℕ → n → ℝ}
    (hM : M.IsNonnegative)
    (he : ∀ k, e (k + 1) ≤ M *ᵥ e k) :
    ∀ k, e k ≤ (M ^ k) *ᵥ e 0 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    calc e (k + 1) ≤ M *ᵥ e k := he k
      _ ≤ M *ᵥ ((M ^ k) *ᵥ e 0) := hM.mulVec_mono ih
      _ = (M ^ (k + 1)) *ᵥ e 0 := by rw [mulVec_mulVec, ← pow_succ']

/-- A nonnegative matrix is its own entrywise absolute value. -/
@[blueprint "lem:isNonnegative-map-abs-eq-self"
  (title := "A nonnegative matrix is its own absolute value")
  (latexEnv := "lemma")
  (statement := /-- If $A \in \mathbb{R}^{m \times n}$ is nonnegative (\cref{def:isNonnegative}),
    then $|A| = A$, where $|A| = (|a_{ij}|)$ is the entrywise absolute value. -/)
  (proof := /-- $|a_{ij}| = a_{ij}$ for each entry, since $a_{ij} \ge 0$. -/)]
theorem IsNonnegative.map_abs_eq_self {A : Matrix m n ℝ} (hA : A.IsNonnegative) :
    A.map (fun a => |a|) = A :=
  ext fun i j => abs_of_nonneg (hA i j)

/-- For `δ ≥ 0` the matrix `δ 𝟙 𝟙ᵀ` is nonnegative. -/
@[blueprint "lem:isNonnegative-smul-vecMulVec-one"
  (title := "The matrix $\\delta \\mathbb{1}_n \\mathbb{1}_n^\\top$ is nonnegative")
  (latexEnv := "lemma")
  (statement := /-- For $\delta \ge 0$, the matrix $\delta \mathbb{1}_n \mathbb{1}_n^\top$, all of
    whose entries equal $\delta$, is nonnegative (\cref{def:isNonnegative}). -/)
  (proof := /-- Each entry equals $\delta \cdot 1 \cdot 1 = \delta \ge 0$. -/)]
theorem isNonnegative_smul_vecMulVec_one {δ : ℝ} (hδ : 0 ≤ δ) :
    (δ • vecMulVec 1 1 : Matrix n n ℝ).IsNonnegative := fun i j => by
  simpa [vecMulVec] using hδ

variable [DecidableEq n]

/-- **Metzler matrix**: every off-diagonal entry is nonnegative. -/
@[blueprint "def:isMetzler"
  (title := "Metzler matrix")
  (statement := /-- A matrix $A \in \mathbb{R}^{n \times n}$ is \emph{Metzler} if
    $a_{ij} \ge 0$ for all $i \ne j$. -/)]
def IsMetzler (A : Matrix n n ℝ) : Prop := ∀ i j, i ≠ j → 0 ≤ A i j

/-- **The Metzler majorant** `|A|_M`: the diagonal of `A`, and `|aᵢⱼ|` off the diagonal. -/
@[blueprint "def:metzlerMajorant"
  (title := "Metzler majorant")
  (statement := /-- The \emph{Metzler majorant} of $A \in \mathbb{R}^{n \times n}$ is the matrix
    $|A|_{\mathrm{M}}$ with entries $a_{ii}$ on the diagonal and $|a_{ij}|$ for $i \ne j$.  It is
    Metzler (\cref{def:isMetzler}). -/)]
def metzlerMajorant (A : Matrix n n ℝ) : Matrix n n ℝ := fun i j => if i = j then A i i else |A i j|

/-- The entries of the Metzler majorant: `aᵢᵢ` on the diagonal and `|aᵢⱼ|` off it. -/
theorem metzlerMajorant_apply (A : Matrix n n ℝ) (i j : n) :
    metzlerMajorant A i j = if i = j then A i i else |A i j| :=
  rfl

/-- The Metzler majorant keeps the diagonal entries. -/
@[simp]
theorem metzlerMajorant_apply_eq (A : Matrix n n ℝ) (i : n) : metzlerMajorant A i i = A i i :=
  ite_eq_left rfl

/-- Off the diagonal, the Metzler majorant has the absolute values of the entries. -/
@[simp]
theorem metzlerMajorant_apply_ne (A : Matrix n n ℝ) {i j : n} (h : i ≠ j) :
    metzlerMajorant A i j = |A i j| :=
  ite_eq_right h

/-- The Metzler majorant of the transpose is the transpose of the Metzler majorant. -/
@[simp]
theorem metzlerMajorant_transpose (A : Matrix n n ℝ) :
    metzlerMajorant Aᵀ = (metzlerMajorant A)ᵀ := by
  ext i j
  rcases eq_or_ne i j with rfl | h
  · simp
  · simp [h, h.symm]

/-- The Metzler majorant is Metzler. -/
theorem isMetzler_metzlerMajorant (A : Matrix n n ℝ) : (metzlerMajorant A).IsMetzler :=
  fun i j h => by simp [h]

/-- A shift `|A|_M + c I` of the Metzler majorant is Metzler. -/
@[blueprint "lem:isMetzler-metzlerMajorant-add-smul-one"
  (title := "Shifts of the Metzler majorant are Metzler")
  (latexEnv := "lemma")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$ and $c \in \mathbb{R}$, the matrix
    $|A|_{\mathrm{M}} + c I_n$ is Metzler (\cref{def:isMetzler},
    \cref{def:metzlerMajorant}). -/)
  (proof := /-- Off the diagonal its entries are those of $|A|_{\mathrm{M}}$, namely
    $|a_{ij}| \ge 0$. -/)]
theorem isMetzler_metzlerMajorant_add_smul_one (A : Matrix n n ℝ) (c : ℝ) :
    (metzlerMajorant A + c • 1).IsMetzler :=
  fun i j hij => by simp [hij]

/-- **A Metzler matrix has a nonnegative shift**: `M + γ I` is nonnegative, with a positive
diagonal, for some `γ` (for instance `γ = ∑ₖ |mₖₖ| + 1`). -/
@[blueprint "lem:exists-add-smul-one-nonneg"
  (title := "A Metzler matrix has a nonnegative shift")
  (latexEnv := "lemma")
  (statement := /-- If $M \in \mathbb{R}^{n \times n}$ is Metzler (\cref{def:isMetzler}), then
    for some $\gamma \in \mathbb{R}$ the matrix $M + \gamma I_n$ is nonnegative
    (\cref{def:isNonnegative}) and has positive diagonal entries. -/)
  (proof := /-- Take $\gamma = \sum_k |m_{kk}| + 1$.  The diagonal entries
    $m_{ii} + \gamma \ge m_{ii} + |m_{ii}| + 1 \ge 1$ are positive, and the off-diagonal entries
    are those of $M$, nonnegative because $M$ is Metzler. -/)]
theorem exists_add_smul_one_nonneg [Finite n] {M : Matrix n n ℝ} (hM : M.IsMetzler) :
    ∃ γ : ℝ, (M + γ • (1 : Matrix n n ℝ)).IsNonnegative ∧
      ∀ i, 0 < (M + γ • (1 : Matrix n n ℝ)) i i := by
  cases nonempty_fintype n
  have hdiag : ∀ i, 0 < M i i + (∑ k, |M k k| + 1) := fun i => by
    have := Finset.single_le_sum (f := fun k => |M k k|) (fun k _ => abs_nonneg _)
      (Finset.mem_univ i)
    linarith [neg_abs_le (M i i)]
  refine ⟨∑ k, |M k k| + 1, fun i j => ?_, fun i => by simpa using hdiag i⟩
  by_cases hij : i = j
  · subst hij; simpa using (hdiag i).le
  · simpa [hij] using hM i j hij

/-- A matrix with nonnegative off-diagonal entries (a Metzler matrix) is its own Metzler majorant,
so its weighted ℓ¹ and ℓ∞ log norms are `maxⱼ (ηᵀ A)ⱼ / ηⱼ` and `maxᵢ (A η)ᵢ / ηᵢ`. -/
theorem metzlerMajorant_eq_self {A : Matrix n n ℝ} (hA : A.IsMetzler) :
    metzlerMajorant A = A := by
  ext i j
  rcases eq_or_ne i j with rfl | h
  · exact metzlerMajorant_apply_eq A i
  · rw [metzlerMajorant_apply_ne A h, abs_of_nonneg (hA i j h)]

end Matrix
