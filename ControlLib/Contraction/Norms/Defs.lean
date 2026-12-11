/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import ControlLib.Analysis.Jacobian
public import ControlLib.Analysis.Lipschitz
public import Architect

/-!
# `Contraction.Norms.Defs` — definitions and notation

The definitions of `Contraction/Norms`, with their notation; the results about them are in the other
files.  After `open scoped LogNorm`:

| Notation | Definition | Meaning |
|---|---|---|
| `⟦x; y⟧_p` | `RegularPairing` | a regular pairing |
| `μ A` | `logNorm` | log norm of a bounded operator |

`p.oneSidedLipschitz C F` is the one-sided Lipschitz constant for a regular pairing `p`.  The
regular pairing of the norm, `RegularPairing.ofNorm` (notation `⟦x; y⟧`), is defined in
`RegularPairing.lean`, where its axioms are proved, and so are the definitions built on it: the
one-sided Lipschitz constant for it, `oneSidedLipschitz` (notation `osL F on C`; without `on C`,
`C` is the whole space), and `N.oneSidedLipschitz` in a norm `N` on `ℝⁿ`.  The Metzler majorant
`|A|_M` is in `MatrixAlgebra/Metzler.lean`.

The last section, "Norms as data", is the norm API: a norm is a value `N : VectorNorm 𝕜 V`,
`WithVectorNorm N` is `V` carrying it, and `lpNorm 𝕜 p`, `N.weighted hR`, `N.toContinuousLinearMap`,
`N.opNorm`, `N.logNorm` and `N.lipschitzConstant` are defined once for every norm, as is the
property `N.IsMonotone` of a norm on `𝕜ⁿ`.  The norm of a matrix induced by two norms,
`VectorNorm.opNormFromTo`, comes with its basic bounds (`le_opNormFromTo`,
`opNormFromTo_le_bound`) and its value `|b₁₁|` on `1 × 1` matrices between absolute values
(`opNormFromTo_eq_abs`).  The named weighted norms of `ℝⁿ` (`weightedEuclidean`,
`weightedL1`, `weightedLinfty`) are in `WeightedNorm.lean`.

## Regular pairings

A *regular pairing* on a normed space replaces the inner product in contraction analysis for norms
that come from no inner product (`ℓ¹`, `ℓ∞`, weighted and polyhedral norms).  Every contraction
result is stated for an arbitrary regular pairing; a norm then needs only its pairing.

* `RegularPairing E` — a real-valued `⟦x; y⟧` on `E`, compatible with the norm (`⟦x; x⟧ = ‖x‖²`),
  subadditive and nonnegatively homogeneous, bounded by `‖x‖ ‖y‖`, and with the straight-angle
  property `⟦-x; x⟧ = -‖x‖²`.  The last condition is what makes the pairing measure how the norm
  changes: it is equivalent to the curve norm derivative formula
  `½ d/dt ‖x(t)‖² = ⟦ẋ(t); x(t)⟧`, to Lumer's equality `μ(A) = sup_{‖x‖ = 1} ⟦A x; x⟧`, and to
  Deimling's inequality (Proskurnikov and Bullo, Theorem 3.5).

Without the straight-angle property the axioms are those of a *weak pairing*; weak pairings appear
only in the characterization of regularity, not elsewhere in the library.

Differences from the references: a regular pairing is one structure rather than a weak pairing
with an extra property; the norm of `E` is given and the pairing compatible with it, so positive
definiteness is not an axiom; the Cauchy–Schwarz inequality is one-sided, as in
Proskurnikov and Bullo, the two-sided form following from subadditivity; continuity in the first
argument is not assumed (Proskurnikov and Bullo, Lemma 2.6, show that it follows).

Reference: A. V. Proskurnikov and F. Bullo, *Regular Pairings for Nonquadratic Lyapunov Functions
and Contraction Analysis*, SIAM J. Control Optim. 64(1):496–521 (2026), doi:10.1137/24M1689685,
Definitions 2.5 and 3.8 and Theorem 3.5.
-/

@[expose] public section

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A **regular pairing** on a normed space `E`, compatible with its norm: a real-valued
`⟦x; y⟧`, subadditive and nonnegatively homogeneous in its first argument, with `⟦x; x⟧ = ‖x‖²`,
`⟦x; y⟧ ≤ ‖x‖ ‖y‖`, and the straight-angle property `⟦-x; x⟧ = -‖x‖²`.

Reference: Proskurnikov and Bullo, SIAM J. Control Optim. (2026), Definitions 2.5 and 3.8. -/
@[blueprint "def:regularPairing"
  (title := "Regular pairing")
  (statement := /-- A \emph{regular pairing} on a real normed space $E$, compatible with its norm,
    is a map $\pair{\cdot}{\cdot} : E \times E \to \mathbb{R}$ such that, for all
    $x, x_1, x_2, y \in E$ and $\alpha \ge 0$,
    \begin{itemize}
      \item $\pair{x_1 + x_2}{y} \le \pair{x_1}{y} + \pair{x_2}{y}$ (subadditivity);
      \item $\pair{\alpha x}{y} = \pair{x}{\alpha y} = \alpha \pair{x}{y}$ and
        $\pair{-x}{-y} = \pair{x}{y}$ (weak homogeneity);
      \item $\pair{x}{x} = \|x\|^2$ (compatibility with the norm);
      \item $\pair{x}{y} \le \|x\| \, \|y\|$ (Cauchy--Schwarz);
      \item $\pair{-x}{x} = -\|x\|^2$ (straight angle).
    \end{itemize}
    The first four make $\pair{\cdot}{\cdot}$ a \emph{weak pairing}.  For a weak pairing, the
    straight-angle property is equivalent to the curve norm derivative formula
    $\tfrac12 \tfrac{d}{dt} \|x(t)\|^2 = \pair{\dot x(t)}{x(t)}$, to Lumer's equality
    $\mu(A) = \sup_{\|x\| = 1} \pair{A x}{x}$, and to Deimling's inequality.

    Reference: Proskurnikov and Bullo, SIAM J. Control Optim. (2026),
    Definitions 2.5 and 3.8 and Theorem 3.5.  Differences: one structure rather than a weak
    pairing with an extra property; the norm is given and the pairing compatible with it, so
    positive definiteness is not an axiom; Cauchy--Schwarz is one-sided; continuity in the first
    argument is not assumed. -/)]
structure RegularPairing where
  /-- The pairing `⟦x; y⟧`. -/
  toFun : E → E → ℝ
  /-- Subadditivity in the first argument. -/
  add_left_le : ∀ x₁ x₂ y, toFun (x₁ + x₂) y ≤ toFun x₁ y + toFun x₂ y
  /-- Homogeneity in the first argument, for nonnegative scalars. -/
  smul_left : ∀ a : ℝ, 0 ≤ a → ∀ x y, toFun (a • x) y = a * toFun x y
  /-- Homogeneity in the second argument, for nonnegative scalars. -/
  smul_right : ∀ a : ℝ, 0 ≤ a → ∀ x y, toFun x (a • y) = a * toFun x y
  /-- Negating both arguments changes nothing. -/
  neg_neg : ∀ x y, toFun (-x) (-y) = toFun x y
  /-- Compatibility with the norm. -/
  self : ∀ x, toFun x x = ‖x‖ ^ 2
  /-- The Cauchy–Schwarz inequality. -/
  le_norm_mul_norm : ∀ x y, toFun x y ≤ ‖x‖ * ‖y‖
  /-- The straight-angle property. -/
  neg_self : ∀ x, toFun (-x) x = -‖x‖ ^ 2

namespace RegularPairing

variable {E}

instance : CoeFun (RegularPairing E) (fun _ => E → E → ℝ) := ⟨RegularPairing.toFun⟩

/-- Two regular pairings with the same values are equal. -/
@[ext] lemma ext {p q : RegularPairing E} (h : ∀ x y, p x y = q x y) : p = q := by
  cases p
  cases q
  congr
  funext x y
  exact h x y

end RegularPairing

namespace LogNorm

/-- `⟦x; y⟧_p` for the regular pairing `p` at `x, y`; available after `open scoped LogNorm`.
Without the subscript, `⟦x; y⟧` is the pairing of the norm, `RegularPairing.ofNorm`. -/
scoped syntax:max "⟦" term "; " term "⟧_" term:max : term

scoped macro_rules
  | `(⟦$x; $y⟧_$p) => `(RegularPairing.toFun $p $x $y)

end LogNorm

/-! ### The logarithmic norm -/

section LogNorm

open Set

variable {E}

/-- **The logarithmic norm** of a bounded operator, `μ(A) = lim_{h → 0⁺} (‖I + h A‖ - 1) / h`: the
right derivative of the operator norm at the identity in the direction `A`. -/
@[blueprint "def:logNorm"
  (title := "Logarithmic norm")
  (statement := /-- The \emph{logarithmic norm} of a bounded linear operator $A$ on a real normed
    space is
    \[ \mu(A) = \lim_{h \to 0^+} \frac{\|I + h A\| - 1}{h}, \]
    the right derivative of the induced norm at $I$ in the direction $A$; the limit exists by
    \cref{lem:hasDerivWithinAt-norm-add-smul}. -/)]
noncomputable def logNorm (A : E →L[ℝ] E) : ℝ :=
  derivWithin (fun h : ℝ => ‖(1 : E →L[ℝ] E) + h • A‖) (Ioi 0) 0

/-- `μ A` for the log norm of `A`; available after `open scoped LogNorm`. -/
scoped[LogNorm] notation "μ" => logNorm

end LogNorm

open scoped LogNorm NNReal ENNReal

/-! ### One-sided Lipschitz maps -/

section OneSidedLipschitz

open Set

variable {E}

/-- **The pairing of the norm**, `⟦x; y⟧ = ‖y‖ · d⁺/dh ‖y + h x‖ |_{h = 0}`, as a function.  It is
a regular pairing, `RegularPairing.ofNorm`, whose axioms are proved in `RegularPairing.lean`. -/
noncomputable def normPairing (x y : E) : ℝ :=
  ‖y‖ * derivWithin (fun h : ℝ => ‖y + h • x‖) (Ioi 0) 0

/-- The pairing of the norm vanishes at `y = 0`: `⟦x; 0⟧ = 0`. -/
@[simp] lemma normPairing_zero_right (x : E) : normPairing x 0 = 0 := by
  simp [normPairing]

/-- **The one-sided Lipschitz constant for a regular pairing** `p` of `F` on `C`,
`osL(F) = sup_{x ≠ y ∈ C} ⟦F x - F y; x - y⟧_p / ‖x - y‖²`, in `EReal`; on a set with fewer than
two points the supremum is empty and the constant is `⊥`.  For the norm's own pairing it is
`osL F on C` (`oneSidedLipschitz`, in `RegularPairing.lean`).

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Definition 4.3,
equation (4.13). -/
@[blueprint "ctds:eq:osLip"
  (title := "One-sided Lipschitz constant for a regular pairing")
  (statement := /-- Let $E$ be a real normed space and $\pair{\cdot}{\cdot}$ a regular pairing
    compatible with its norm (\cref{def:regularPairing}).  The \emph{minimal one-sided Lipschitz
    constant} of $F : E \to E$ on $C \subseteq E$ is
    \[ \operatorname{osL}(F) = \sup_{x \ne y \in C}
      \frac{\pair{F(x) - F(y)}{x - y}}{\|x - y\|^2} \in \mathbb{R} \cup \{\pm\infty\}, \]
    which is $-\infty$ when $C$ has fewer than two points.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Definition~4.3,
    equation~(4.13). -/)]
noncomputable def RegularPairing.oneSidedLipschitz (p : RegularPairing E) (C : Set E)
    (F : E → E) : EReal :=
  ⨆ (x ∈ C) (y ∈ C) (_ : x ≠ y), ((p (F x - F y) (x - y) / ‖x - y‖ ^ 2 : ℝ) : EReal)

end OneSidedLipschitz

/-! ### Norms as data

A norm on a vector space is a value `N : VectorNorm 𝕜 V`, so several norms on the same space
(`ℝⁿ` with the ℓ¹, ℓ∞ and weighted norms) are terms of one type, and relations between them are
equalities.  `WithVectorNorm N` is `V` carrying `N`: a normed space like any other, on which every
result about normed spaces applies. -/

/-- **A norm on a vector space, as data**: a seminorm that vanishes only at `0`. -/
@[blueprint "def:vectorNorm"
  (title := "Norm, as data")
  (statement := /-- A \emph{norm} on a vector space $V$ over $\mathbb{K} \in \{\mathbb{R},
    \mathbb{C}\}$ is a seminorm $N : V \to \mathbb{R}$ with $N(x) = 0$ only for $x = 0$.
    $V$ carrying $N$ is a normed space (\cref{def:withVectorNorm}). -/)]
structure VectorNorm (𝕜 : Type*) (V : Type*) [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
    extends Seminorm 𝕜 V where
  /-- Only `0` has norm `0`. -/
  eq_zero_of_map_eq_zero' : ∀ x, toFun x = 0 → x = 0

namespace VectorNorm

variable {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]

instance : FunLike (VectorNorm 𝕜 V) V ℝ where
  coe N := N.toFun
  coe_injective N₁ N₂ h := by
    obtain ⟨p₁, _⟩ := N₁
    obtain ⟨p₂, _⟩ := N₂
    congr
    exact DFunLike.coe_injective h

instance : SeminormClass (VectorNorm 𝕜 V) 𝕜 V where
  map_zero N := N.map_zero'
  map_add_le_add N := N.add_le'
  map_neg_eq_map N := N.neg'
  map_smul_eq_mul N := N.smul'

instance : AddGroupNormClass (VectorNorm 𝕜 V) V ℝ where
  map_zero N := N.map_zero'
  map_add_le_add N := N.add_le'
  map_neg_eq_map N := N.neg'
  eq_zero_of_map_eq_zero N := N.eq_zero_of_map_eq_zero' _

@[ext] lemma ext {N₁ N₂ : VectorNorm 𝕜 V} (h : ∀ x, N₁ x = N₂ x) : N₁ = N₂ := DFunLike.ext _ _ h

/-- **The norm of a normed space `F`, read on `V` through a linear equivalence**: `x ↦ ‖f x‖`. -/
@[blueprint "def:vectorNorm-induced"
  (title := "Induced norm of a normed space")
  (statement := /-- For a normed space $F$ and a linear isomorphism $f : V \to F$, the map
    $x \mapsto \|f x\|$ is a norm on $V$ (\cref{def:vectorNorm}). -/)]
noncomputable def induced {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : V ≃ₗ[𝕜] F) : VectorNorm 𝕜 V where
  toSeminorm := (normSeminorm 𝕜 F).comp f.toLinearMap
  eq_zero_of_map_eq_zero' x h := f.injective <| by
    rw [map_zero]
    exact norm_eq_zero.1 h

@[simp] lemma induced_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : V ≃ₗ[𝕜] F) (x : V) : induced f x = ‖f x‖ := rfl

/-- **The norm pulled back along an injective linear map** `f : V → W`: `x ↦ N (f x)`.  With `f`
an isomorphism this is a change of coordinates (`weighted`); with `f = W` a full column rank
matrix and `N` the ℓ∞ norm it is the polyhedral norm `‖W x‖∞`. -/
@[blueprint "def:vectorNorm-comap"
  (title := "Pullback of a norm")
  (statement := /-- For a norm $N$ on $W$ (\cref{def:vectorNorm}) and an injective linear map
    $f : V \to W$, the map $x \mapsto N(f x)$ is a norm on $V$.  For example, for a matrix
    $W \in \mathbb{R}^{m \times n}$ with full column rank, $x \mapsto \|W x\|_\infty$ is the
    polyhedral max norm. -/)]
def comap {W : Type*} [AddCommGroup W] [Module 𝕜 W] (N : VectorNorm 𝕜 W) (f : V →ₗ[𝕜] W)
    (hf : Function.Injective f) : VectorNorm 𝕜 V where
  toSeminorm := N.toSeminorm.comp f
  eq_zero_of_map_eq_zero' x h := hf <| by
    rw [map_zero]
    exact N.eq_zero_of_map_eq_zero' _ h

@[simp] lemma comap_apply {W : Type*} [AddCommGroup W] [Module 𝕜 W] (N : VectorNorm 𝕜 W)
    (f : V →ₗ[𝕜] W) (hf : Function.Injective f) (x : V) : N.comap f hf x = N (f x) :=
  rfl

end VectorNorm

/-- **`V` carrying the norm `N`**: a normed space whose norm is `N`. -/
@[ext, blueprint "def:withVectorNorm"
  (title := "The space carrying a norm")
  (statement := /-- Given a norm $N$ on $V$ (\cref{def:vectorNorm}), $V$ with $\|x\| = N(x)$ is a
    normed space; every result about normed spaces applies to it. -/)]
structure WithVectorNorm {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (N : VectorNorm 𝕜 V) where
  /-- A vector of `V`, as a vector of `WithVectorNorm N`. -/
  of (N) ::
  /-- The vector of `V` underlying a vector of `WithVectorNorm N`. -/
  vec : V

namespace WithVectorNorm

variable {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V] (N : VectorNorm 𝕜 V)

/-- `vec` and `of` as an equivalence. -/
@[simps]
protected def equivE : WithVectorNorm N ≃ V where
  toFun := vec
  invFun := of N
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup (WithVectorNorm N) := (WithVectorNorm.equivE N).addCommGroup

/-- `WithVectorNorm.equivE` as an additive equivalence. -/
protected def addEquivE : WithVectorNorm N ≃+ V :=
  { WithVectorNorm.equivE N with map_add' := fun _ _ => rfl }

instance : Module 𝕜 (WithVectorNorm N) := (WithVectorNorm.addEquivE N).module 𝕜

/-- **The identity of `V`, onto `WithVectorNorm N`.** -/
def equiv : V ≃ₗ[𝕜] WithVectorNorm N := ((WithVectorNorm.addEquivE N).linearEquiv 𝕜).symm

@[simp] lemma equiv_apply (x : V) : equiv N x = of N x := rfl

@[simp] lemma equiv_symm_apply (x : WithVectorNorm N) : (equiv N).symm x = x.vec := rfl

noncomputable instance : NormedAddCommGroup (WithVectorNorm N) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun x => N x.vec
      map_zero' := map_zero N
      add_le' := fun x y => map_add_le_add N x.vec y.vec
      neg' := fun x => map_neg_eq_map N x.vec
      eq_zero_of_map_eq_zero' := fun _ h => congrArg (of N) (eq_zero_of_map_eq_zero N h) }

noncomputable instance : NormedSpace 𝕜 (WithVectorNorm N) where
  norm_smul_le a x := (map_smul_eq_mul N a x.vec).le

/-- **The norm of `WithVectorNorm N` is `N`.** -/
@[simp] lemma norm_of (x : V) : ‖of N x‖ = N x := rfl

lemma norm_def (x : WithVectorNorm N) : ‖x‖ = N x.vec := rfl

instance [FiniteDimensional 𝕜 V] : FiniteDimensional 𝕜 (WithVectorNorm N) :=
  LinearEquiv.finiteDimensional (equiv N)

instance [Nontrivial V] : Nontrivial (WithVectorNorm N) := (WithVectorNorm.equivE N).nontrivial

variable {N}

@[simp] lemma vec_zero : (0 : WithVectorNorm N).vec = 0 := rfl

@[simp] lemma vec_add (x y : WithVectorNorm N) : (x + y).vec = x.vec + y.vec := rfl

@[simp] lemma vec_neg (x : WithVectorNorm N) : (-x).vec = -x.vec := rfl

@[simp] lemma vec_sub (x y : WithVectorNorm N) : (x - y).vec = x.vec - y.vec := rfl

@[simp] lemma vec_smul (a : 𝕜) (x : WithVectorNorm N) : (a • x).vec = a • x.vec := rfl

@[simp] lemma of_zero : of N 0 = 0 := rfl

@[simp] lemma of_add (x y : V) : of N (x + y) = of N x + of N y := rfl

@[simp] lemma of_neg (x : V) : of N (-x) = -of N x := rfl

@[simp] lemma of_sub (x y : V) : of N (x - y) = of N x - of N y := rfl

@[simp] lemma of_smul (a : 𝕜) (x : V) : of N (a • x) = a • of N x := rfl

/-- **A set read in the space carrying a norm**: `x` lies in the copy `of N '' C` of `C` exactly
when its underlying vector lies in `C`. -/
@[blueprint "lem:withVectorNorm-mem-image-of-iff"
  (title := "A set read in the space carrying a norm")
  (latexEnv := "lemma")
  (statement := /-- Let $N$ be a norm on $V$ (\cref{def:vectorNorm}) and $C \subseteq V$.  A
    vector $x$ of $V$ carrying $N$ (\cref{def:withVectorNorm}) lies in the copy of $C$ there if
    and only if its underlying vector lies in $C$. -/)
  (proof := /-- A vector of $V$ carrying $N$ is the copy of exactly one vector of $V$, its
    underlying vector. -/)]
lemma mem_image_of_iff {C : Set V} {x : WithVectorNorm N} :
    x ∈ of N '' C ↔ x.vec ∈ C :=
  ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun h => ⟨x.vec, h, rfl⟩⟩

end WithVectorNorm

namespace WithVectorNorm

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  (N : VectorNorm 𝕜 V)

/-- **The identity of a finite-dimensional normed space `V`, onto `WithVectorNorm N`**, as a
continuous linear equivalence: in finite dimension all norms are equivalent. -/
@[blueprint "def:withVectorNorm-continuousLinearEquiv"
  (title := "The identity onto the space carrying a norm")
  (statement := /-- For a finite-dimensional normed space $V$ and a norm $N$ on $V$
    (\cref{def:vectorNorm}), the identity $x \mapsto x$ from $V$ to $V$ carrying $N$
    (\cref{def:withVectorNorm}) is a linear homeomorphism, and the norm of its value at $x$ is
    $N(x)$. -/)]
noncomputable def continuousLinearEquiv : V ≃L[𝕜] WithVectorNorm N :=
  (equiv N).toContinuousLinearEquiv

@[simp] lemma continuousLinearEquiv_apply (x : V) : continuousLinearEquiv N x = of N x := rfl

lemma norm_continuousLinearEquiv (x : V) : ‖continuousLinearEquiv N x‖ = N x := rfl

/-- **The norm of a finite-dimensional space is bounded by any norm**: `‖x‖ ≤ ‖e⁻¹‖ N(x)`, for
`e = WithVectorNorm.continuousLinearEquiv N` the identity of `V` onto `V` carrying `N`. -/
@[blueprint "lem:vectorNorm-norm-le-mul"
  (title := "The norm of a finite-dimensional space is bounded by any norm")
  (latexEnv := "lemma")
  (statement := /-- Let $V$ be a finite-dimensional normed space, $N$ a norm on $V$
    (\cref{def:vectorNorm}) and $e$ the identity of $V$ onto $V$ carrying $N$
    (\cref{def:withVectorNorm-continuousLinearEquiv}).  Then $\|x\| \le \|e^{-1}\| \, N(x)$ for
    every $x \in V$. -/)
  (proof := /-- $x = e^{-1}(e x)$ and $\|e x\| = N(x)$: the bound of the operator norm of
    $e^{-1}$ at $e x$. -/)]
theorem _root_.VectorNorm.norm_le_mul (x : V) :
    ‖x‖ ≤ ‖((continuousLinearEquiv N).symm : WithVectorNorm N →L[𝕜] V)‖ * N x :=
  ((continuousLinearEquiv N).symm : WithVectorNorm N →L[𝕜] V).le_opNorm (of N x)

/-- **Any norm of a finite-dimensional space is bounded by its norm**: `N(x) ≤ ‖e‖ ‖x‖`, for
`e = WithVectorNorm.continuousLinearEquiv N` the identity of `V` onto `V` carrying `N`. -/
@[blueprint "lem:vectorNorm-le-mul-norm"
  (title := "Any norm of a finite-dimensional space is bounded by its norm")
  (latexEnv := "lemma")
  (statement := /-- Let $V$ be a finite-dimensional normed space, $N$ a norm on $V$
    (\cref{def:vectorNorm}) and $e$ the identity of $V$ onto $V$ carrying $N$
    (\cref{def:withVectorNorm-continuousLinearEquiv}).  Then $N(x) \le \|e\| \, \|x\|$ for every
    $x \in V$. -/)
  (proof := /-- $N(x) = \|e x\|$: the bound of the operator norm of $e$ at $x$. -/)]
theorem _root_.VectorNorm.le_mul_norm (x : V) :
    N x ≤ ‖(continuousLinearEquiv N : V →L[𝕜] WithVectorNorm N)‖ * ‖x‖ :=
  (continuousLinearEquiv N : V →L[𝕜] WithVectorNorm N).le_opNorm x

end WithVectorNorm

namespace VectorNorm

open Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

variable (𝕜) in
omit [DecidableEq n] in
/-- **The ℓᵖ norm** on `𝕜ⁿ`. -/
@[blueprint "def:vectorNorm-lpNorm"
  (title := "The $\\ell_p$ norm")
  (statement := /-- For $p \in [1, \infty]$, the $\ell_p$ norm on $\mathbb{K}^n$ as a norm
    (\cref{def:vectorNorm}). -/)]
noncomputable def lpNorm (p : ENNReal) [Fact (1 ≤ p)] : VectorNorm 𝕜 (n → 𝕜) :=
  induced (WithLp.linearEquiv p 𝕜 (n → 𝕜)).symm

omit [DecidableEq n] in
@[simp] lemma lpNorm_apply (p : ENNReal) [Fact (1 ≤ p)] (x : n → 𝕜) :
    lpNorm 𝕜 p x = ‖WithLp.toLp p x‖ := rfl

omit [DecidableEq n] in
/-- The ℓ¹ norm is the sum of the moduli of the entries. -/
lemma lpNorm_one_apply (x : n → 𝕜) : lpNorm 𝕜 1 x = ∑ i, ‖x i‖ := by
  simp [PiLp.norm_eq_of_L1]

omit [DecidableEq n] in
/-- The ℓ∞ norm is the largest modulus of an entry. -/
lemma lpNorm_top_apply (x : n → 𝕜) : lpNorm 𝕜 ⊤ x = ⨆ i, ‖x i‖ := by
  simp [PiLp.norm_eq_ciSup]

omit [DecidableEq n] in
/-- The `ℓ_∞` norm is at most every bound on the entries. -/
@[blueprint "lem:vectorNorm-lpNorm-top-le"
  (title := "Bounding the $\\ell_\\infty$ norm entrywise")
  (latexEnv := "lemma")
  (statement := /-- For $n \ge 1$, $v \in \mathbb{R}^n$ and $b \in \mathbb{R}$, if $|v_i| \le b$
    for every $i$, then $\|v\|_\infty \le b$ (\cref{def:vectorNorm-lpNorm}). -/)
  (proof := /-- The $\ell_\infty$ norm is the largest $|v_i|$. -/)]
theorem lpNorm_top_le
    [Nonempty n]
    {v : n → ℝ} {b : ℝ}
    (h : ∀ i, |v i| ≤ b) :
    lpNorm ℝ ⊤ v ≤ b := by
  rw [lpNorm_top_apply]
  exact ciSup_le fun i ↦ by simpa [Real.norm_eq_abs] using h i

omit [DecidableEq n] in
/-- The ℓ² norm is the square root of the sum of the squared moduli of the entries. -/
lemma lpNorm_two_apply (x : n → 𝕜) : lpNorm 𝕜 2 x = √(∑ i, ‖x i‖ ^ 2) := by
  simp [EuclideanSpace.norm_eq]

omit [DecidableEq n] in
/-- The square of the ℓ² norm is the sum of the squared moduli of the entries. -/
lemma lpNorm_two_sq (x : n → 𝕜) : lpNorm 𝕜 2 x ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  simp [PiLp.norm_sq_eq_of_L2]

omit [DecidableEq n] in
/-- The squared Euclidean norm is the dot product with itself: `‖u‖₂² = uᵀ u`. -/
@[blueprint "lem:vectorNorm-lpNorm-two-sq-eq-dotProduct-self"
  (title := "Squared Euclidean norm as a dot product")
  (latexEnv := "lemma")
  (statement := /-- For $u \in \mathbb{R}^d$, $\|u\|_2^2 = u^\top u$. -/)
  (proof := /-- Both sides are $\sum_a u_a^2$. -/)]
theorem lpNorm_two_sq_eq_dotProduct_self (u : n → ℝ) : lpNorm ℝ 2 u ^ 2 = u ⬝ᵥ u := by
  rw [lpNorm_two_sq]
  simp [dotProduct, sq]

/-- **The weighted norm** `x ↦ N (R x)`, for an invertible matrix `R`. -/
@[blueprint "def:vectorNorm-weighted"
  (title := "Weighted norm")
  (statement := /-- Given a norm $N$ on $\mathbb{K}^n$ (\cref{def:vectorNorm}) and an invertible
    $R \in \mathbb{K}^{n \times n}$, the \emph{weighted norm} is $x \mapsto N(R x)$. -/)]
noncomputable def weighted (N : VectorNorm 𝕜 (n → 𝕜)) {R : Matrix n n 𝕜} (hR : IsUnit R) :
    VectorNorm 𝕜 (n → 𝕜) :=
  N.comap (R.toLinearEquiv' hR.invertible).toLinearMap (R.toLinearEquiv' hR.invertible).injective

@[simp] lemma weighted_apply (N : VectorNorm 𝕜 (n → 𝕜)) {R : Matrix n n 𝕜} (hR : IsUnit R)
    (x : n → 𝕜) : N.weighted hR x = N (R *ᵥ x) := rfl

omit [DecidableEq n] in
/-- **A monotonic norm** on `𝕜ⁿ`: if every entry of `v` has modulus at most that of the same entry
of `w`, then `N v ≤ N w`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.2.2. -/
@[blueprint "ctds:fact:weighted-norm:monotonic"
  (title := "Monotonic norm")
  (statement := /-- A norm $N$ on $\mathbb{K}^n$ (\cref{def:vectorNorm}) is \emph{monotonic} if,
    for all $v, w \in \mathbb{K}^n$, $|v_i| \le |w_i|$ for each $i \in \{1, \dots, n\}$ implies
    $N(v) \le N(w)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.2.2. -/)]
def IsMonotone (N : VectorNorm 𝕜 (n → 𝕜)) : Prop :=
  ∀ v w : n → 𝕜, (∀ i, ‖v i‖ ≤ ‖w i‖) → N v ≤ N w

/-- **A matrix as an operator** on `𝕜ⁿ` carrying the norm `N`, as an algebra homomorphism: sums,
scalar multiples, products and the identity matrix go to the same operations on operators. -/
@[blueprint "def:vectorNorm-toContinuousLinearMap"
  (title := "A matrix as an operator")
  (statement := /-- Given a norm $N$ on $\mathbb{K}^n$ (\cref{def:vectorNorm}), a matrix
    $A \in \mathbb{K}^{n \times n}$ acts on $\mathbb{K}^n$ carrying $N$
    (\cref{def:withVectorNorm}) as the bounded linear operator $x \mapsto A x$.  The map from
    matrices to operators is an algebra homomorphism: it sends $A + B$, $c A$, $A B$ and $I_n$ to
    the sum, scalar multiple, composition and identity of operators. -/)]
noncomputable def toContinuousLinearMap (N : VectorNorm 𝕜 (n → 𝕜)) :
    Matrix n n 𝕜 →ₐ[𝕜] (WithVectorNorm N →L[𝕜] WithVectorNorm N) :=
  ((Matrix.toLinAlgEquiv'.trans ((WithVectorNorm.equiv N).conjAlgEquiv 𝕜)).trans
    (Module.End.toContinuousLinearMap (WithVectorNorm N))).toAlgHom

@[simp] lemma toContinuousLinearMap_apply (N : VectorNorm 𝕜 (n → 𝕜)) (A : Matrix n n 𝕜)
    (x : WithVectorNorm N) : N.toContinuousLinearMap A x = WithVectorNorm.of N (A *ᵥ x.vec) :=
  rfl

/-- **The norm of a matrix induced by two norms**, `‖B‖_{N₁→N₂}`: for `B ∈ 𝕜^{k×m}`, the
operator norm of `y ↦ B y` from `𝕜ᵐ` carrying `N₁` to `𝕜ᵏ` carrying `N₂`, that is
`sup {N₂ (B y) | N₁ y = 1}`.  With `N₁ = N₂ = N` it is the induced norm `N.opNorm`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (7.3). -/
@[blueprint "ctds:eq:j-to-i-induced-norm"
  (title := "Norm induced by two norms")
  (statement := /-- Given norms $N_1$ on $\mathbb{K}^m$ and $N_2$ on $\mathbb{K}^k$
    (\cref{def:vectorNorm}), the norm of $B \in \mathbb{K}^{k \times m}$ induced by $N_1$ and
    $N_2$ is the operator norm of $y \mapsto B y$ from $\mathbb{K}^m$ carrying $N_1$ to
    $\mathbb{K}^k$ carrying $N_2$ (\cref{def:withVectorNorm}):
    \[ \|B\|_{N_1 \to N_2} = \sup \{ N_2(B y) : y \in \mathbb{K}^m,\ N_1(y) = 1 \}, \]
    which is $0$ for $m = 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(7.3). -/)]
noncomputable def opNormFromTo {m k : Type*} [Fintype m] [DecidableEq m]
    (N₁ : VectorNorm 𝕜 (m → 𝕜)) (N₂ : VectorNorm 𝕜 (k → 𝕜)) (B : Matrix k m 𝕜) : ℝ :=
  ‖LinearMap.toContinuousLinearMap ((WithVectorNorm.equiv N₂).toLinearMap ∘ₗ B.toLin' ∘ₗ
    (WithVectorNorm.equiv N₁).symm.toLinearMap)‖

/-- **The norm induced by two norms is a maximum over the unit sphere**: for `m` nonempty,
`‖B‖_{N₁→N₂} = max {N₂ (B y) | N₁ y = 1}`, and the maximum is attained.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (7.3). -/
@[blueprint "ctds:eq:j-to-i-induced-norm:max"
  (title := "The norm induced by two norms as a maximum")
  (statement := /-- Given norms $N_1$ on $\mathbb{K}^m$, $m \ge 1$, and $N_2$ on $\mathbb{K}^k$
    (\cref{def:vectorNorm}) and $B \in \mathbb{K}^{k \times m}$, the norm induced by $N_1$ and
    $N_2$ (\cref{ctds:eq:j-to-i-induced-norm}) is
    \[ \|B\|_{N_1 \to N_2} = \max \{ N_2(B y) : y \in \mathbb{K}^m \text{ s.t. } N_1(y) = 1 \}, \]
    a maximum that is attained.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(7.3). -/)
  (proof := /-- The operator norm of $y \mapsto B y$ is the supremum of $N_2(B y)$ over the unit
    sphere $\{y : N_1(y) = 1\}$ of $\mathbb{K}^m$ carrying $N_1$; it is an upper bound by
    \cref{lem:vectorNorm-le-opNormFromTo}.  In finite dimension that sphere is compact, and it is
    nonempty since $m \ge 1$.  The function $y \mapsto N_2(B y)$ is a seminorm on the
    finite-dimensional $\mathbb{K}^m$, hence continuous, so it attains its supremum on the
    sphere. -/)]
theorem isGreatest_opNormFromTo {m k : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    (N₁ : VectorNorm 𝕜 (m → 𝕜)) (N₂ : VectorNorm 𝕜 (k → 𝕜)) (B : Matrix k m 𝕜) :
    IsGreatest ((fun y => N₂ (B *ᵥ y)) '' {y | N₁ y = 1}) (opNormFromTo N₁ N₂ B) := by
  -- the unit sphere of `N₁` is that of `𝕜ᵐ` carrying `N₁`
  have hS : {y | N₁ y = 1} = WithVectorNorm.vec '' Metric.sphere (0 : WithVectorNorm N₁) 1 := by
    ext y
    exact ⟨fun hy => ⟨WithVectorNorm.of N₁ y, by simpa using hy, rfl⟩,
      by rintro ⟨x, hx, rfl⟩; simpa [WithVectorNorm.norm_def] using hx⟩
  -- `opNormFromTo` is the operator norm of `T : y ↦ B y`, with `‖T y‖ = N₂ (B y)`
  obtain ⟨T, hT, hTx⟩ : ∃ T : WithVectorNorm N₁ →L[𝕜] WithVectorNorm N₂,
      opNormFromTo N₁ N₂ B = ‖T‖ ∧ ∀ x, N₂ (B *ᵥ x.vec) = ‖T x‖ := ⟨_, rfl, fun _ => rfl⟩
  have := FiniteDimensional.proper_rclike 𝕜 (WithVectorNorm N₁)
  rw [hS, Set.image_image, hT, ← T.sSup_sphere_eq_norm]
  simp_rw [hTx]
  exact ((isCompact_sphere 0 1).image T.continuous.norm).isGreatest_sSup
    ((Set.nonempty_coe_sort.1 (NormedSpace.sphere_nonempty_rclike 𝕜 zero_le_one)).image _)

/-- The norm induced by two norms is nonnegative. -/
@[blueprint "lem:vectorNorm-opNormFromTo-nonneg"
  (title := "The norm induced by two norms is nonnegative")
  (latexEnv := "lemma")
  (statement := /-- For norms $N_1$ on $\mathbb{K}^m$ and $N_2$ on $\mathbb{K}^k$ and
    $B \in \mathbb{K}^{k \times m}$, $\|B\|_{N_1 \to N_2} \ge 0$
    (\cref{ctds:eq:j-to-i-induced-norm}). -/)
  (proof := /-- It is the norm of an operator. -/)]
theorem opNormFromTo_nonneg {m k : Type*} [Fintype m] [DecidableEq m]
    (N₁ : VectorNorm 𝕜 (m → 𝕜)) (N₂ : VectorNorm 𝕜 (k → 𝕜)) (B : Matrix k m 𝕜) :
    0 ≤ opNormFromTo N₁ N₂ B :=
  norm_nonneg _

/-- The norm induced by two norms bounds the matrix: `N₂ (B y) ≤ ‖B‖_{N₁→N₂} N₁ y`. -/
@[blueprint "lem:vectorNorm-le-opNormFromTo"
  (title := "The norm induced by two norms bounds the matrix")
  (latexEnv := "lemma")
  (statement := /-- For norms $N_1$ on $\mathbb{K}^m$ and $N_2$ on $\mathbb{K}^k$,
    $B \in \mathbb{K}^{k \times m}$ and $y \in \mathbb{K}^m$,
    $N_2(B y) \le \|B\|_{N_1 \to N_2} \, N_1(y)$ (\cref{ctds:eq:j-to-i-induced-norm}). -/)
  (proof := /-- The bound of an operator by its operator norm, at $y$ in $\mathbb{K}^m$ carrying
    $N_1$; the image $B y$ carries $N_2$. -/)]
theorem le_opNormFromTo {m k : Type*} [Fintype m] [DecidableEq m]
    (N₁ : VectorNorm 𝕜 (m → 𝕜)) (N₂ : VectorNorm 𝕜 (k → 𝕜)) (B : Matrix k m 𝕜) (y : m → 𝕜) :
    N₂ (B *ᵥ y) ≤ opNormFromTo N₁ N₂ B * N₁ y := by
  -- `opNormFromTo` is the operator norm of `T : y ↦ B y`, with `‖T y‖ = N₂ (B y)`
  obtain ⟨T, hT, hTx⟩ : ∃ T : WithVectorNorm N₁ →L[𝕜] WithVectorNorm N₂,
      opNormFromTo N₁ N₂ B = ‖T‖ ∧ ∀ x, N₂ (B *ᵥ x.vec) = ‖T x‖ := ⟨_, rfl, fun _ => rfl⟩
  rw [hT, hTx (WithVectorNorm.of N₁ y)]
  exact T.le_opNorm (WithVectorNorm.of N₁ y)

/-- If `N₂ (B y) ≤ C N₁ y` for all `y`, with `C ≥ 0`, then `‖B‖_{N₁→N₂} ≤ C`. -/
@[blueprint "lem:vectorNorm-opNormFromTo-le-bound"
  (title := "Upper bound on the norm induced by two norms")
  (latexEnv := "lemma")
  (statement := /-- For norms $N_1$ on $\mathbb{K}^m$ and $N_2$ on $\mathbb{K}^k$,
    $B \in \mathbb{K}^{k \times m}$ and $C \ge 0$, if $N_2(B y) \le C \, N_1(y)$ for all
    $y \in \mathbb{K}^m$, then $\|B\|_{N_1 \to N_2} \le C$
    (\cref{ctds:eq:j-to-i-induced-norm}). -/)
  (proof := /-- The operator norm is the least nonnegative bound: apply this to
    $y \mapsto B y$ from $\mathbb{K}^m$ carrying $N_1$ to $\mathbb{K}^k$ carrying $N_2$. -/)]
theorem opNormFromTo_le_bound {m k : Type*} [Fintype m] [DecidableEq m]
    (N₁ : VectorNorm 𝕜 (m → 𝕜)) (N₂ : VectorNorm 𝕜 (k → 𝕜)) (B : Matrix k m 𝕜) {C : ℝ}
    (hC : 0 ≤ C)
    (h : ∀ y, N₂ (B *ᵥ y) ≤ C * N₁ y) :
    opNormFromTo N₁ N₂ B ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun y => h y.vec

/-- **The norm of a `1 × 1` matrix between absolute values**: with the norms `|·|` on `ℝ¹`,
`‖B‖_{N₁→N₂} = |B₀₀|`, the absolute value of the one entry. -/
@[blueprint "lem:vectorNorm-opNormFromTo-eq-abs"
  (title := "The norm of a 1 by 1 matrix between absolute values")
  (latexEnv := "lemma")
  (statement := /-- Let $N_1$ and $N_2$ be norms on $\mathbb{R}^1$ (\cref{def:vectorNorm}) with
    $N_1(y) = N_2(y) = |y_1|$.  For $B = (b_{11}) \in \mathbb{R}^{1 \times 1}$,
    $\|B\|_{N_1 \to N_2} = |b_{11}|$ (\cref{ctds:eq:j-to-i-induced-norm}). -/)
  (proof := /-- For every $y$, $N_2(B y) = |b_{11} y_1| = |b_{11}|\, N_1(y)$.  So $|b_{11}|$ is a
    bound (\cref{lem:vectorNorm-opNormFromTo-le-bound}), and it is attained at $y = 1$
    (\cref{lem:vectorNorm-le-opNormFromTo}). -/)]
theorem opNormFromTo_eq_abs {N₁ N₂ : VectorNorm ℝ (Fin 1 → ℝ)}
    (h₁ : ∀ y, N₁ y = |y 0|)
    (h₂ : ∀ y, N₂ y = |y 0|)
    (B : Matrix (Fin 1) (Fin 1) ℝ) :
    opNormFromTo N₁ N₂ B = |B 0 0| := by
  have hB : ∀ y : Fin 1 → ℝ, N₂ (B *ᵥ y) = |B 0 0| * N₁ y := fun y => by
    rw [h₁, h₂, ← abs_mul]
    simp [mulVec, dotProduct]
  refine le_antisymm (opNormFromTo_le_bound _ _ _ (abs_nonneg _) fun y => (hB y).le) ?_
  have := le_opNormFromTo N₁ N₂ B 1
  rwa [hB, h₁, Pi.one_apply, abs_one, mul_one, mul_one] at this

/-- **The induced norm** of a matrix in the norm `N`: the norm induced by `N` and `N`. -/
@[blueprint "def:vectorNorm-opNorm"
  (title := "Induced norm")
  (statement := /-- The induced norm of $A \in \mathbb{K}^{n \times n}$ in a norm $N$: the
    operator norm of $x \mapsto A x$ on $\mathbb{K}^n$ carrying $N$
    (\cref{def:vectorNorm-toContinuousLinearMap}). -/)]
noncomputable def opNorm (N : VectorNorm 𝕜 (n → 𝕜)) (A : Matrix n n 𝕜) : ℝ :=
  opNormFromTo N N A

/-- The induced norm is the operator norm of the matrix as an operator on `𝕜ⁿ` carrying `N`. -/
lemma opNorm_def (N : VectorNorm 𝕜 (n → 𝕜)) (A : Matrix n n 𝕜) :
    N.opNorm A = ‖N.toContinuousLinearMap A‖ :=
  rfl

/-- The induced norm is nonnegative. -/
lemma opNorm_nonneg (N : VectorNorm 𝕜 (n → 𝕜)) (A : Matrix n n 𝕜) : 0 ≤ N.opNorm A :=
  norm_nonneg _

/-- The induced norm of the identity matrix is `1`. -/
@[simp]
lemma opNorm_one [Nonempty n] (N : VectorNorm 𝕜 (n → 𝕜)) : N.opNorm 1 = 1 := by
  rw [opNorm_def, map_one, norm_one]

/-- The induced norm bounds the matrix: `N (A x) ≤ ‖A‖ N x`. -/
lemma le_opNorm (N : VectorNorm 𝕜 (n → 𝕜)) (A : Matrix n n 𝕜) (x : n → 𝕜) :
    N (A *ᵥ x) ≤ N.opNorm A * N x :=
  (N.toContinuousLinearMap A).le_opNorm (WithVectorNorm.of N x)

/-- If `N (A x) ≤ b N x` for all `x`, with `b ≥ 0`, then the induced norm of `A` is at most `b`. -/
lemma opNorm_le_bound (N : VectorNorm 𝕜 (n → 𝕜)) (A : Matrix n n 𝕜) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x, N (A *ᵥ x) ≤ b * N x) : N.opNorm A ≤ b :=
  ContinuousLinearMap.opNorm_le_bound _ hb fun x => h x.vec

/-- For `b ≥ 0`, the induced norm of `A` is at most `b` iff `N (A x) ≤ b N x` for all `x`. -/
lemma opNorm_le_iff (N : VectorNorm 𝕜 (n → 𝕜)) (A : Matrix n n 𝕜) {b : ℝ} (hb : 0 ≤ b) :
    N.opNorm A ≤ b ↔ ∀ x, N (A *ᵥ x) ≤ b * N x :=
  ⟨fun h x => (N.le_opNorm A x).trans (by gcongr), N.opNorm_le_bound A hb⟩

/-- The induced norm is absolutely homogeneous: `‖c A‖ = |c| ‖A‖`. -/
lemma opNorm_smul (N : VectorNorm 𝕜 (n → 𝕜)) (c : 𝕜) (A : Matrix n n 𝕜) :
    N.opNorm (c • A) = ‖c‖ * N.opNorm A := by
  rw [opNorm_def, opNorm_def, map_smul, norm_smul]

/-- The triangle inequality for the induced norm. -/
lemma opNorm_add_le (N : VectorNorm 𝕜 (n → 𝕜)) (A B : Matrix n n 𝕜) :
    N.opNorm (A + B) ≤ N.opNorm A + N.opNorm B := by
  rw [opNorm_def, opNorm_def, opNorm_def, map_add]
  exact norm_add_le _ _

/-- The induced norm is submultiplicative. -/
lemma opNorm_mul_le (N : VectorNorm 𝕜 (n → 𝕜)) (A B : Matrix n n 𝕜) :
    N.opNorm (A * B) ≤ N.opNorm A * N.opNorm B := by
  rw [opNorm_def, opNorm_def, opNorm_def, map_mul]
  exact norm_mul_le _ _

/-- The induced norm of a power is at most the power of the induced norm. -/
lemma opNorm_pow_le (N : VectorNorm 𝕜 (n → 𝕜)) (A : Matrix n n 𝕜) (k : ℕ) :
    N.opNorm (A ^ k) ≤ N.opNorm A ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, opNorm_def, map_one]
    exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (N.opNorm_mul_le _ _).trans (by gcongr; exact N.opNorm_nonneg A)

/-- On `𝕜⁰` every induced norm is `0`. -/
@[simp] lemma opNorm_of_isEmpty [IsEmpty n] (N : VectorNorm 𝕜 (n → 𝕜)) (A : Matrix n n 𝕜) :
    N.opNorm A = 0 :=
  le_antisymm (N.opNorm_le_bound A le_rfl fun x => by simp [Subsingleton.elim x 0])
    (N.opNorm_nonneg A)

/-- **The log norm** of a real matrix in the norm `N`. -/
@[blueprint "def:vectorNorm-logNorm"
  (title := "Log norm")
  (statement := /-- The log norm of $A \in \mathbb{R}^{n \times n}$ in a norm $N$: the log norm
    (\cref{def:logNorm}) of $A$ on $\mathbb{R}^n$ carrying $N$. -/)]
noncomputable def logNorm (N : VectorNorm ℝ (n → ℝ)) (A : Matrix n n ℝ) : ℝ :=
  _root_.logNorm (N.toContinuousLinearMap A)

/-- The log norm in `N` is the right derivative at `0` of `h ↦ ‖I + h A‖`, the induced norm. -/
lemma logNorm_eq_derivWithin (N : VectorNorm ℝ (n → ℝ)) (A : Matrix n n ℝ) :
    N.logNorm A = derivWithin (fun h : ℝ => N.opNorm (1 + h • A)) (Set.Ioi 0) 0 := by
  simp only [logNorm, _root_.logNorm, opNorm_def, map_add, map_one, map_smul]

/-- On `ℝ⁰` every log norm is `0`. -/
@[simp] lemma logNorm_of_isEmpty [IsEmpty n] (N : VectorNorm ℝ (n → ℝ)) (A : Matrix n n ℝ) :
    N.logNorm A = 0 := by
  simp [logNorm_eq_derivWithin]

/-- **The minimal Lipschitz constant** on `C` of a map `F` of `ℝⁿ`, in the norm `N`. -/
@[blueprint "def:vectorNorm-lipschitzConstant"
  (title := "Minimal Lipschitz constant in a norm")
  (statement := /-- The minimal Lipschitz constant (\cref{def:lipschitzConstant}) of
    $F : \mathbb{R}^n \to \mathbb{R}^n$ on $C$, in a norm $N$ (\cref{def:vectorNorm}): that of
    $F$ on $C$ as a map of $\mathbb{R}^n$ carrying $N$ (\cref{def:withVectorNorm}). -/)]
noncomputable def lipschitzConstant (N : VectorNorm ℝ (n → ℝ)) (C : Set (n → ℝ))
    (F : (n → ℝ) → n → ℝ) : ℝ≥0∞ :=
  _root_.lipschitzConstant (WithVectorNorm.equiv N '' C)
    fun x => WithVectorNorm.equiv N (F x.vec)

omit [Fintype n] [DecidableEq n] in
/-- **Bounds on the minimal Lipschitz constant in a norm**: `N.lipschitzConstant C F ≤ ℓ` iff
`N (F x - F y) ≤ ℓ N (x - y)` for all `x, y ∈ C`. -/
@[blueprint "lem:vectorNorm-lipschitzConstant-le-iff"
  (title := "Bounds on the minimal Lipschitz constant in a norm")
  (latexEnv := "lemma")
  (statement := /-- For a norm $N$ on $\mathbb{R}^n$ (\cref{def:vectorNorm}) and $\ell \ge 0$,
    the minimal Lipschitz constant of $F$ on $C$ in $N$
    (\cref{def:vectorNorm-lipschitzConstant}) is at most $\ell$ if and only if
    $N(F(x) - F(y)) \le \ell \, N(x - y)$ for all $x, y \in C$. -/)
  (proof := /-- \cref{lem:lipschitzConstant-le-iff} on $\mathbb{R}^n$ carrying $N$, where the
    distance between $x$ and $y$ is $N(x - y)$. -/)]
theorem lipschitzConstant_le_iff (N : VectorNorm ℝ (n → ℝ)) {C : Set (n → ℝ)}
    {F : (n → ℝ) → n → ℝ} {ℓ : ℝ≥0} :
    N.lipschitzConstant C F ≤ ℓ ↔ ∀ x ∈ C, ∀ y ∈ C, N (F x - F y) ≤ ℓ * N (x - y) := by
  rw [VectorNorm.lipschitzConstant, _root_.lipschitzConstant_le_iff,
    lipschitzOnWith_iff_dist_le_mul, Set.forall_mem_image]
  refine forall₂_congr fun x _ => ?_
  rw [Set.forall_mem_image]
  -- the distance between `x` and `y` in `ℝⁿ` carrying `N` is `N (x - y)`
  simp [dist_eq_norm, ← WithVectorNorm.of_sub]

end VectorNorm

/-! ### The invariance property of a pairing on `ℝⁿ` -/

namespace RegularPairing

open WithVectorNorm

variable {n : Type*}

/-- **The invariance property** of a regular pairing on `ℝⁿ` carrying a norm `N`: changing the
signs of the same entries of both arguments does not change the pairing,
`⟦s x; s y⟧ = ⟦x; y⟧` for every `s` with entries in `{-1, +1}`, the products taken entrywise.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 4.2.4 (RP9). -/
@[blueprint "ctds:fact:RPmon:invariance"
  (title := "The invariance property")
  (statement := /-- A regular pairing $\pair{\cdot}{\cdot}$ (\cref{def:regularPairing}) on
    $\mathbb{R}^n$ carrying a norm $N$ (\cref{def:vectorNorm}, \cref{def:withVectorNorm}) has the
    \emph{invariance property} if, for every diagonal matrix $\Pi$ with diagonal entries in
    $\{-1, +1\}$,
    \[ \pair{x}{y} = \pair{\Pi x}{\Pi y} \quad \text{for all } x, y \in \mathbb{R}^n. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Section~4.2.4
    (RP9). -/)]
def IsSignInvariant {N : VectorNorm ℝ (n → ℝ)} (p : RegularPairing (WithVectorNorm N)) : Prop :=
  ∀ s : n → ℝ, (∀ i, s i = 1 ∨ s i = -1) →
    ∀ x y : WithVectorNorm N, ⟦of N (s * x.vec); of N (s * y.vec)⟧_p = ⟦x; y⟧_p

end RegularPairing
