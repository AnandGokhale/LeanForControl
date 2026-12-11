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
functional `x ↦ xᵀ y` on `ℝⁿ` with the norm `N`.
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

end VectorNorm
