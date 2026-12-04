import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Architect

/-!
# Metzler matrices and the Metzler majorant

* `Matrix.IsMetzler` — a real square matrix whose off-diagonal entries are nonnegative.
* `Matrix.metzlerMajorant` — the Metzler majorant `|A|_M`, which keeps the diagonal of `A` and
  replaces each off-diagonal entry by its absolute value.  It is Metzler, and it is what the
  diagonally weighted ℓ¹ and ℓ∞ log norms of `A` see.

Mathlib has no Metzler notion.

Reference: F. Bullo, *Contraction Theory for Dynamical Systems* (ed. 1.0, 2022), Section 2.4.3.
-/

namespace Matrix

variable {n : Type*} [DecidableEq n]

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

end Matrix
