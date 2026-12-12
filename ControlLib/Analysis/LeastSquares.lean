/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Order.Filter.Extr
public import Architect
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Least squares and minimum-norm solutions

Let `A : E → F` be a linear map between finite-dimensional inner product spaces over `ℝ` or `ℂ`,
and `A* = LinearMap.adjoint A : F → E` its adjoint (Mathlib's), so that `⟪A* y, x⟫ = ⟪y, A x⟫` for
all `x`, `y`.

* `LinearMap.isMinOn_norm_sub_apply_iff` — the **normal equations**: `x` minimizes `‖y - A x‖` if
  and only if `A* A x = A* y`. No assumption on the rank of `A`.
* `LinearMap.isUnit_adjoint_comp_self_iff_injective`,
  `LinearMap.isUnit_self_comp_adjoint_iff_surjective` — `A* A` is invertible if and only if `A` is
  injective, and `A A*` is invertible if and only if `A` is surjective.
* `LinearMap.isMinOn_norm_sub_apply_iff_eq` — the **least-squares solution**: if `A` is
  injective, `x* = (A* A)⁻¹ A* y` is the unique minimizer of `‖y - A x‖`, and
  `LinearMap.apply_leastSquares_eq_starProjection` says that `A x*` is the orthogonal projection of
  `y` onto the range of `A`.
* `LinearMap.apply_minNorm`, `LinearMap.norm_minNorm_lt` — the **minimum-norm solution**: if `A`
  is surjective, `x* = A* (A A*)⁻¹ y` solves `A x = y`, and every other solution has a larger
  norm.

The inverse `T⁻¹` of an endomorphism `T` is `LeastSquares.instInvLinearMap`, a scoped instance
(`open scoped LeastSquares`) that is Mathlib's `Ring.inverse T`: the inverse when `T` is a unit,
and `0` otherwise (`LeastSquares.inv_def`).
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace LeastSquares

/-- The inverse `T⁻¹` of a linear endomorphism `T`: Mathlib's `Ring.inverse T`, the inverse when
`T` is a unit and `0` otherwise. Scoped, so that `(adjoint A ∘ₗ A)⁻¹` can be written as in the
book: `open scoped LeastSquares`. -/
noncomputable scoped instance instInvLinearMap {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] : Inv (M →ₗ[R] M) :=
  ⟨Ring.inverse⟩

/-- The inverse of an endomorphism is `Ring.inverse`. -/
theorem inv_def {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (T : M →ₗ[R] M) :
    T⁻¹ = Ring.inverse T :=
  rfl

end LeastSquares

open scoped LeastSquares

namespace LinearMap

/-- **The normal equations**: `x` minimizes `‖y - A x‖` if and only if `A* A x = A* y`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 3.4. -/
@[blueprint "thm:isMinOn-norm-sub-apply-iff"
  (title := "Normal equations")
  (statement := /-- Let $A : E \to F$ be a linear map between finite-dimensional inner product
    spaces, with adjoint $A^* : F \to E$. For $y \in F$, a vector $x \in E$ minimizes
    $\|y - Ax\|$ over $E$ if and only if $A^*A x = A^* y$.

    Reference: Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter}
    (1st ed.), Theorem 3.4.
  -/)
  (proof := /-- The point $Ax$ of $\operatorname{range}(A)$ is closest to $y$ if and only if the
    residual $y - Ax$ is orthogonal to $\operatorname{range}(A)$, that is,
    $\langle A^*(y - Ax), z \rangle = \langle y - Ax, Az \rangle = 0$ for every $z \in E$, that
    is, $A^*(y - Ax) = 0$. -/)]
theorem isMinOn_norm_sub_apply_iff {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    {A : E →ₗ[𝕜] F}
    (y : F) (x : E) :
    IsMinOn (fun x ↦ ‖y - A x‖) univ x ↔ adjoint A (A x) = adjoint A y := by
  set K := range A
  have hbdd : BddBelow (Set.range fun w : K ↦ ‖y - w‖) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
  have hmin : IsMinOn (fun x ↦ ‖y - A x‖) univ x ↔ ‖y - A x‖ = ⨅ w : K, ‖y - w‖ := by
    rw [isMinOn_univ_iff]
    constructor
    · intro h
      refine le_antisymm (le_ciInf fun w ↦ ?_) (ciInf_le hbdd ⟨A x, mem_range_self _ x⟩)
      obtain ⟨z, hz⟩ := mem_range.1 w.2
      rw [← hz]
      exact h z
    · intro h z
      rw [h]
      exact ciInf_le hbdd ⟨A z, mem_range_self _ z⟩
  rw [hmin, Submodule.norm_eq_iInf_iff_inner_eq_zero _ (mem_range_self _ x), eq_comm,
    ← sub_eq_zero, ← map_sub]
  constructor
  · intro h
    refine ext_inner_right 𝕜 fun z ↦ ?_
    rw [adjoint_inner_left, inner_zero_left]
    exact h _ (mem_range_self _ z)
  · intro h w hw
    obtain ⟨z, rfl⟩ := mem_range.1 hw
    rw [← adjoint_inner_left, h, inner_zero_left]

/-- `A* A` is invertible if and only if `A` is injective.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 3.1. -/
@[blueprint "lem:isUnit-adjoint-comp-self-iff-injective"
  (title := "Invertibility of the Gram map and injectivity")
  (latexEnv := "lemma")
  (statement := /-- Let $A : E \to F$ be a linear map between finite-dimensional inner product
    spaces, with adjoint $A^* : F \to E$. Then $A^*A : E \to E$ is invertible if and only if $A$
    is injective.

    Reference: Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter}
    (1st ed.), Corollary 3.1.
  -/)
  (proof := /-- The maps $A^*A$ and $A$ have the same kernel: if $A^*Ax = 0$ then
    $\|Ax\|^2 = \langle A^*Ax, x \rangle = 0$, so $Ax = 0$. A linear map of a finite-dimensional
    space to itself is invertible if and only if its kernel is zero. -/)]
theorem isUnit_adjoint_comp_self_iff_injective {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    {A : E →ₗ[𝕜] F} :
    IsUnit (adjoint A ∘ₗ A) ↔ Function.Injective A := by
  rw [isUnit_iff_ker_eq_bot, ker_adjoint_comp_self, ker_eq_bot]

/-- `A A*` is invertible if and only if `A` is surjective.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 3.1. -/
@[blueprint "lem:isUnit-self-comp-adjoint-iff-surjective"
  (title := "Invertibility of the Gram map and surjectivity")
  (latexEnv := "lemma")
  (statement := /-- Let $A : E \to F$ be a linear map between finite-dimensional inner product
    spaces, with adjoint $A^* : F \to E$. Then $A A^* : F \to F$ is invertible if and only if $A$
    is surjective.

    Reference: Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter}
    (1st ed.), Corollary 3.1.
  -/)
  (proof := /-- The maps $A A^*$ and $A$ have the same range: $\operatorname{range}(A A^*)$ is the
    orthogonal complement of $\ker(A A^*) = \ker(A^*)$, which is $\operatorname{range}(A)$. A
    linear map of a finite-dimensional space to itself is invertible if and only if it is
    onto. -/)]
theorem isUnit_self_comp_adjoint_iff_surjective {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    {A : E →ₗ[𝕜] F} :
    IsUnit (A ∘ₗ adjoint A) ↔ Function.Surjective A := by
  rw [isUnit_iff_range_eq_top, range_self_comp_adjoint, range_eq_top]

/-- **The least-squares solution**: if `A` is injective, `x* = (A* A)⁻¹ A* y` is the unique
minimizer of `‖y - A x‖`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 3.4. -/
@[blueprint "thm:isMinOn-norm-sub-apply-iff-eq"
  (title := "Least-squares solution")
  (statement := /-- Let $A : E \to F$ be an injective linear map between finite-dimensional
    inner product spaces, with adjoint $A^* : F \to E$. Then for every $y \in F$, the vector
    $x^{*} = (A^*A)^{-1} A^* y$ is the unique minimizer of $\|y - Ax\|$ over $x \in E$.

    Reference: Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter}
    (1st ed.), Theorem 3.4.
  -/)
  (proof := /-- By the normal equations (\cref{thm:isMinOn-norm-sub-apply-iff}), $x$ is a
    minimizer if and only if $A^*A x = A^* y$. As $A$ is injective, $A^*A$ is invertible
    (\cref{lem:isUnit-adjoint-comp-self-iff-injective}), so this holds if and only if
    $x = (A^*A)^{-1} A^* y$. -/)]
theorem isMinOn_norm_sub_apply_iff_eq {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    {A : E →ₗ[𝕜] F}
    (hA : Function.Injective A) (y : F) (x : E) :
    IsMinOn (fun x ↦ ‖y - A x‖) univ x ↔ x = (adjoint A ∘ₗ A)⁻¹ (adjoint A y) := by
  have hunit := isUnit_adjoint_comp_self_iff_injective.2 hA
  rw [isMinOn_norm_sub_apply_iff, ← comp_apply (f := adjoint A)]
  constructor
  · intro h
    rw [← h]
    change x = (Ring.inverse (adjoint A ∘ₗ A) * (adjoint A ∘ₗ A)) x
    rw [Ring.inverse_mul_cancel _ hunit, one_apply_eq_self]
  · rintro rfl
    change ((adjoint A ∘ₗ A) * Ring.inverse (adjoint A ∘ₗ A)) (adjoint A y) = adjoint A y
    rw [Ring.mul_inverse_cancel _ hunit, one_apply_eq_self]

/-- At the least-squares solution `x* = (A* A)⁻¹ A* y` of an injective `A`, the point `A x*` is
the orthogonal projection of `y` onto the range of `A`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 3.4. -/
@[blueprint "lem:apply-leastSquares-eq-starProjection"
  (title := "The least-squares fit is the orthogonal projection")
  (latexEnv := "lemma")
  (statement := /-- Let $A : E \to F$ be an injective linear map between finite-dimensional
    inner product spaces, with adjoint $A^* : F \to E$, and let $\Pi$ be the orthogonal projection
    of $F$ onto $\operatorname{range}(A)$. For $y \in F$ and $x^{*} = (A^*A)^{-1} A^* y$, the
    point $Ax^{*}$ is $\Pi y$.

    Reference: Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter}
    (1st ed.), Theorem 3.4.
  -/)
  (proof := /-- The point $Ax^{*}$ lies in $\operatorname{range}(A)$, and the residual
    $y - Ax^{*}$ is orthogonal to it: $\langle y - Ax^{*}, Az \rangle
    = \langle A^*y - A^*A x^{*}, z \rangle = 0$, since $A^*A x^{*} = A^*y$, as $A^*A$ is
    invertible (\cref{lem:isUnit-adjoint-comp-self-iff-injective}). These two properties
    characterize $\Pi y$. -/)]
theorem apply_leastSquares_eq_starProjection {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    {A : E →ₗ[𝕜] F}
    (hA : Function.Injective A) (y : F) :
    A ((adjoint A ∘ₗ A)⁻¹ (adjoint A y)) = (range A).starProjection y := by
  have hunit := isUnit_adjoint_comp_self_iff_injective.2 hA
  have hnormal : (adjoint A ∘ₗ A) ((adjoint A ∘ₗ A)⁻¹ (adjoint A y)) = adjoint A y := by
    change ((adjoint A ∘ₗ A) * Ring.inverse (adjoint A ∘ₗ A)) (adjoint A y) = adjoint A y
    rw [Ring.mul_inverse_cancel _ hunit, one_apply_eq_self]
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (mem_range_self _ _) ?_
  intro w hw
  obtain ⟨z, rfl⟩ := mem_range.1 hw
  rw [← adjoint_inner_left, map_sub, ← comp_apply (f := adjoint A), hnormal, sub_self,
    inner_zero_left]

/-- **The minimum-norm solution solves the equation**: if `A` is surjective,
`A (A* (A A*)⁻¹ y) = y`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 3.2. -/
@[blueprint "lem:apply-minNorm"
  (title := "The minimum-norm candidate is a solution")
  (latexEnv := "lemma")
  (statement := /-- Let $A : E \to F$ be a surjective linear map between finite-dimensional
    inner product spaces, with adjoint $A^* : F \to E$. Then $x^{*} = A^*(A A^*)^{-1} y$ satisfies
    $Ax^{*} = y$ for every $y \in F$.

    Reference: Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter}
    (1st ed.), Theorem 3.2.
  -/)
  (proof := /-- As $A$ is surjective, $A A^*$ is invertible
    (\cref{lem:isUnit-self-comp-adjoint-iff-surjective}), so
    $Ax^{*} = (A A^*)(A A^*)^{-1} y = y$. -/)]
theorem apply_minNorm {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    {A : E →ₗ[𝕜] F}
    (hA : Function.Surjective A) (y : F) :
    A (adjoint A ((A ∘ₗ adjoint A)⁻¹ y)) = y := by
  change ((A ∘ₗ adjoint A) * Ring.inverse (A ∘ₗ adjoint A)) y = y
  rw [Ring.mul_inverse_cancel _ (isUnit_self_comp_adjoint_iff_surjective.2 hA),
    one_apply_eq_self]

/-- **The minimum-norm solution**: if `A` is surjective, every solution of `A x = y` other than
`x* = A* (A A*)⁻¹ y` has a larger norm than `x*`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 3.2. -/
@[blueprint "thm:norm-minNorm-lt"
  (title := "Minimum-norm solution")
  (statement := /-- Let $A : E \to F$ be a surjective linear map between finite-dimensional
    inner product spaces, with adjoint $A^* : F \to E$. For $y \in F$, the vector
    $x^{*} = A^*(A A^*)^{-1} y$ solves $Ax = y$ (\cref{lem:apply-minNorm}), and every other
    solution $x$ satisfies $\|x^{*}\| < \|x\|$.

    Reference: Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter}
    (1st ed.), Theorem 3.2.
  -/)
  (proof := /-- The difference $x - x^{*}$ lies in $\ker(A)$, and $x^{*} = A^*z$ with
    $z = (A A^*)^{-1} y$, so $\langle x^{*}, x - x^{*} \rangle = \langle z, A(x - x^{*}) \rangle
    = 0$. By the Pythagorean theorem $\|x\|^2 = \|x^{*}\|^2 + \|x - x^{*}\|^2$, and
    $\|x - x^{*}\| > 0$ as $x \neq x^{*}$. -/)]
theorem norm_minNorm_lt {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    {A : E →ₗ[𝕜] F}
    (hA : Function.Surjective A) {x : E} {y : F} (hx : A x = y)
    (hne : x ≠ adjoint A ((A ∘ₗ adjoint A)⁻¹ y)) :
    ‖adjoint A ((A ∘ₗ adjoint A)⁻¹ y)‖ < ‖x‖ := by
  set z := (A ∘ₗ adjoint A)⁻¹ y
  have horth : ⟪adjoint A z, x - adjoint A z⟫_𝕜 = 0 := by
    rw [adjoint_inner_left, map_sub, hx, apply_minNorm hA y, sub_self, inner_zero_right]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [add_sub_cancel] at hpyth
  have hpos : 0 < ‖x - adjoint A z‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  nlinarith [norm_nonneg x, norm_nonneg (adjoint A z)]

end LinearMap
