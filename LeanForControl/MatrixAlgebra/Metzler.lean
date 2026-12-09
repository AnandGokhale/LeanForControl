/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Architect

/-!
# Nonnegative, positive and Metzler matrices; the Metzler majorant

* `Matrix.IsNonnegative`, `Matrix.IsPositive` — every entry is nonnegative, respectively positive.
  Mathlib's only order on matrices (scoped `MatrixOrder`) is the Loewner order, so `0 ≤ A` does
  not mean this.
* `Matrix.IsMetzler` — a real square matrix whose off-diagonal entries are nonnegative.
* `Matrix.metzlerMajorant` — the Metzler majorant `|A|_M`, which keeps the diagonal of `A` and
  replaces each off-diagonal entry by its absolute value.  It is Metzler, and it is what the
  diagonally weighted ℓ¹ and ℓ∞ log norms of `A` see.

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

/-- A matrix with nonnegative off-diagonal entries (a Metzler matrix) is its own Metzler majorant,
so its weighted ℓ¹ and ℓ∞ log norms are `maxⱼ (ηᵀ A)ⱼ / ηⱼ` and `maxᵢ (A η)ᵢ / ηᵢ`. -/
theorem metzlerMajorant_eq_self {A : Matrix n n ℝ} (hA : A.IsMetzler) :
    metzlerMajorant A = A := by
  ext i j
  rcases eq_or_ne i j with rfl | h
  · exact metzlerMajorant_apply_eq A i
  · rw [metzlerMajorant_apply_ne A h, abs_of_nonneg (hA i j h)]

end Matrix
