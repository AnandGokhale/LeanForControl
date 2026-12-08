import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Architect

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

/-- A matrix with nonnegative off-diagonal entries (a Metzler matrix) is its own Metzler majorant,
so its weighted ℓ¹ and ℓ∞ log norms are `maxⱼ (ηᵀ A)ⱼ / ηⱼ` and `maxᵢ (A η)ᵢ / ηᵢ`. -/
theorem metzlerMajorant_eq_self {A : Matrix n n ℝ} (hA : A.IsMetzler) :
    metzlerMajorant A = A := by
  ext i j
  unfold metzlerMajorant
  split_ifs with h
  · rw [h]
  · exact abs_of_nonneg (hA i j h)

end Matrix
