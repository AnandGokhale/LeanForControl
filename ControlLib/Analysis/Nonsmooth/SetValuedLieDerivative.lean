/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import ControlLib.Analysis.Nonsmooth.ClarkeGradient
public import Architect

/-!
# The set-valued Lie derivative

For a set-valued map `F : E → Set E` and a function `f : E → ℝ`, the set-valued Lie derivative of
`f` along `F` at `x` is the set of numbers `a` for which some `v ∈ F x` satisfies `⟪ζ, v⟫ = a`
for every `ζ` in the generalized gradient of `f` at `x`.  It is the set of values that the
derivative of `f` along a solution of `ẋ ∈ F(x)` can take, and it replaces the Lie derivative
`⟪∇f(x), X(x)⟫` of a smooth function along a vector field.
-/

@[expose] public section

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **set-valued Lie derivative** of `f` along `F` at `x`: the numbers `a` for which some
`v ∈ F x` satisfies `⟪ζ, v⟫ = a` for every `ζ` in the generalized gradient of `f` at `x`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
equation (64). -/
@[blueprint "def:setValuedLieDerivative"
  (title := "Set-valued Lie derivative")
  (statement := /-- Let $E$ be a real inner product space, $F : E \rightrightarrows E$ and
    $f : E \to \mathbb{R}$.  The \emph{set-valued Lie derivative} of $f$ along $F$ at $x$ is
    \[ \widetilde{\mathcal{L}}_F f(x) = \{a \in \mathbb{R} : \exists v \in F(x)
       \text{ with } \langle \zeta, v \rangle = a \text{ for all } \zeta \in \partial f(x)\}, \]
    with $\partial f(x)$ the generalized gradient (\cref{def:clarkeGradient}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), equation (64). -/)]
def setValuedLieDerivative (F : E → Set E) (f : E → ℝ) (x : E) : Set ℝ :=
  {a | ∃ v ∈ F x, ∀ ζ ∈ clarkeGradient f x, inner ℝ ζ v = a}

/-- Membership in the set-valued Lie derivative. -/
@[blueprint "lem:mem-setValuedLieDerivative-iff"
  (title := "Membership in the set-valued Lie derivative")
  (latexEnv := "lemma")
  (statement := /-- $a \in \widetilde{\mathcal{L}}_F f(x)$ (\cref{def:setValuedLieDerivative}) if
    and only if some $v \in F(x)$ satisfies $\langle \zeta, v \rangle = a$ for every
    $\zeta \in \partial f(x)$. -/)
  (proof := /-- This is the definition. -/)]
lemma mem_setValuedLieDerivative_iff {F : E → Set E} {f : E → ℝ} {x : E} {a : ℝ} :
    a ∈ setValuedLieDerivative F f x ↔ ∃ v ∈ F x, ∀ ζ ∈ clarkeGradient f x, inner ℝ ζ v = a :=
  Iff.rfl

/-- **The smooth case.**  For a function strictly differentiable at `x`, the set-valued Lie
derivative is the image of `F x` under the derivative: the values `f' v` of the ordinary Lie
derivative along the admissible velocities. -/
@[blueprint "lem:setValuedLieDerivative-eq-image-of-hasStrictFDerivAt"
  (title := "Set-valued Lie derivative of a strictly differentiable function")
  (latexEnv := "lemma")
  (statement := /-- Let $E$ be a real Hilbert space.  If $f$ is strictly differentiable at $x$
    with derivative $f'$, then $\widetilde{\mathcal{L}}_F f(x) = \{f'(v) : v \in F(x)\}$
    (\cref{def:setValuedLieDerivative}). -/)
  (proof := /-- The generalized gradient is $\{\nabla f(x)\}$
    (\cref{thm:clarkeGradient-eq-singleton-of-hasStrictFDerivAt}) and
    $\langle \nabla f(x), v \rangle = f'(v)$. -/)]
lemma setValuedLieDerivative_eq_image_of_hasStrictFDerivAt [CompleteSpace E] {F : E → Set E}
    {f : E → ℝ} {x : E} {f' : E →L[ℝ] ℝ} (hf : HasStrictFDerivAt f f' x) :
    setValuedLieDerivative F f x = (fun v => f' v) '' F x := by
  ext a
  simp only [mem_setValuedLieDerivative_iff, clarkeGradient_eq_singleton_of_hasStrictFDerivAt hf,
    forall_eq, InnerProductSpace.toDual_symm_apply, mem_image, mem_singleton_iff]
