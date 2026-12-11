/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import ControlLib.Contraction.Norms.Defs

/-!
# Dual norms

The dual norm `N*(y) = sup_{N(x) ≤ 1} xᵀ y` of a norm `N` on `ℝⁿ`, as the operator norm of the
functional `x ↦ xᵀ y` on `ℝⁿ` with the norm `N`, the Hölder inequality `|xᵀ y| ≤ N(x) N*(y)`, and
upper bounds on `N*(y)` from bounds on `xᵀ y`.
-/

@[expose] public section

namespace VectorNorm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The functional `x ↦ xᵀ y` on `ℝⁿ` with the norm `N`, as a continuous linear functional, linear
in `y`. -/
@[blueprint "def:vectorNorm-dotFunctional"
  (title := "Dot-product functionals")
  (statement := /-- For a norm $N$ on $\mathbb{R}^n$ (\cref{def:vectorNorm}), the linear map
    sending $y$ to the continuous functional $x \mapsto x^\top y$ on $\mathbb{R}^n$ with the norm
    $N$ (\cref{def:withVectorNorm}). -/)]
noncomputable def dotFunctional (N : VectorNorm ℝ (ι → ℝ)) :
    (ι → ℝ) →ₗ[ℝ] StrongDual ℝ (WithVectorNorm N) where
  toFun y := LinearMap.toContinuousLinearMap
    ((dotProductBilin ℝ ℝ).flip y ∘ₗ (WithVectorNorm.equiv N).symm.toLinearMap)
  map_add' y z := by ext x; simp
  map_smul' a y := by ext x; simp

omit [DecidableEq ι] in
/-- `y ↦ (x ↦ xᵀ y)` is injective. -/
@[blueprint "lem:vectorNorm-dotFunctional-injective"
  (title := "Dot-product functionals are injective")
  (latexEnv := "lemma")
  (statement := /-- The map $y \mapsto (x \mapsto x^\top y)$ of \cref{def:vectorNorm-dotFunctional}
    is injective. -/)
  (proof := /-- Evaluate at the basis vectors: $e_i^\top y = y_i$. -/)]
theorem dotFunctional_injective (N : VectorNorm ℝ (ι → ℝ)) :
    Function.Injective (dotFunctional N) := by
  classical
  intro y z h
  funext i
  have := congrArg (fun f => f (WithVectorNorm.of N (Pi.single i 1))) h
  simpa [dotFunctional] using this

/-- **The dual norm** `N*(y) = sup_{N(x) ≤ 1} xᵀ y`: the operator norm of `x ↦ xᵀ y`. -/
@[blueprint "def:vectorNorm-dual"
  (title := "Dual norm")
  (statement := /-- The \emph{dual norm} of a norm $N$ on $\mathbb{R}^n$ is
    $N^*(y) = \sup_{N(x) \le 1} x^\top y$, the operator norm of the functional
    $x \mapsto x^\top y$ (\cref{def:vectorNorm-dotFunctional}). -/)]
noncomputable def dual (N : VectorNorm ℝ (ι → ℝ)) : VectorNorm ℝ (ι → ℝ) :=
  (induced (LinearEquiv.refl ℝ (StrongDual ℝ (WithVectorNorm N)))).comap (dotFunctional N)
    (dotFunctional_injective N)

omit [DecidableEq ι] in
/-- `|xᵀ y| ≤ N(x) N*(y)`. -/
@[blueprint "lem:vectorNorm-abs-dotProduct-le-mul-dual"
  (title := "Hölder inequality for a norm and its dual")
  (latexEnv := "lemma")
  (statement := /-- For every norm $N$ on $\mathbb{R}^n$ and all $x, y$,
    $|x^\top y| \le N(x)\, N^*(y)$ (\cref{def:vectorNorm-dual}). -/)
  (proof := /-- $N^*(y)$ is the operator norm of $x \mapsto x^\top y$. -/)]
theorem abs_dotProduct_le_mul_dual (N : VectorNorm ℝ (ι → ℝ)) (x y : ι → ℝ) :
    |x ⬝ᵥ y| ≤ N x * N.dual y := by
  have h := (VectorNorm.dotFunctional N y).le_opNorm (WithVectorNorm.of N x)
  have e : VectorNorm.dotFunctional N y (WithVectorNorm.of N x) = x ⬝ᵥ y := by
    simp [VectorNorm.dotFunctional]
  rw [e, Real.norm_eq_abs, WithVectorNorm.norm_of, mul_comm] at h
  exact h

omit [DecidableEq ι] in
/-- If `b ≥ 0` and `xᵀ y ≤ b N(x)` for all `x`, then `N*(y) ≤ b`. -/
@[blueprint "lem:vectorNorm-dual-le-of-dotProduct-le"
  (title := "Upper bounds on a dual norm")
  (latexEnv := "lemma")
  (statement := /-- Let $N$ be a norm on $\mathbb{R}^n$, $y \in \mathbb{R}^n$ and $b \ge 0$.  If
    $x^\top y \le b\, N(x)$ for all $x$, then $N^*(y) \le b$ (\cref{def:vectorNorm-dual}). -/)
  (proof := /-- Apply the bound to $x$ and $-x$ to get $|x^\top y| \le b\, N(x)$, a bound on the
    operator norm of $x \mapsto x^\top y$. -/)]
theorem dual_le_of_dotProduct_le (N : VectorNorm ℝ (ι → ℝ)) {y : ι → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x, x ⬝ᵥ y ≤ b * N x) : N.dual y ≤ b := by
  change ‖VectorNorm.dotFunctional N y‖ ≤ b
  refine ContinuousLinearMap.opNorm_le_bound _ hb fun z => ?_
  have e : VectorNorm.dotFunctional N y z = z.vec ⬝ᵥ y := by
    simp [VectorNorm.dotFunctional]
  rw [e, Real.norm_eq_abs, abs_le, WithVectorNorm.norm_def]
  constructor
  · have := h (-z.vec)
    rw [neg_dotProduct, map_neg_eq_map] at this
    linarith
  · exact h z.vec

end VectorNorm
