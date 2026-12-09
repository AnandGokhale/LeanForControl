/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
import ControlLib.Analysis.ConvexAnalysis.CocoerciveGradient
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# `Analysis.ConvexAnalysis.StrongConvex` — gradients of strongly convex functions

The gradient of a differentiable `ν`-strongly convex function is `ν`-strongly monotone, and, when
it is also `ℓ`-Lipschitz, it satisfies the interpolation inequality

    ‖∇E(x) - ∇E(y)‖² + νℓ ‖x - y‖² ≤ (ν + ℓ) ⟪∇E(x) - ∇E(y), x - y⟫.

Both follow from the convex case applied to `E - (ν/2)‖·‖²`, whose gradient is `∇E - ν id`: the
first-order inequality `ConvexOn.add_inner_gradient_le` and the Baillon–Haddad theorem
`ConvexOn.cocoercive_gradient_of_inner_le`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 8.1 and Remark 8.3.
-/

@[expose] public section

open scoped RealInnerProductSpace Gradient

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- The gradient of `E - (ν/2)‖·‖²` is `∇E - ν id`. -/
private theorem hasGradientAt_sub_half_mul_norm_sq {E : X → ℝ} (ν : ℝ) (hd : Differentiable ℝ E)
    (z : X) : HasGradientAt (fun w : X ↦ E w - ν / 2 * ‖w‖ ^ 2) (∇ E z - ν • z) z := by
  have hn : HasFDerivAt (fun w : X ↦ ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z := by
    refine (hasStrictFDerivAt_norm_sq z).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp
  refine hasGradientAt_iff_hasFDerivAt.2
    (((hd z).hasGradientAt.hasFDerivAt.sub (hn.const_mul (ν / 2))).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_))
  change ⟪∇ E z, v⟫ - ν / 2 * (2 * ⟪z, v⟫) = ⟪∇ E z - ν • z, v⟫
  rw [inner_sub_left, real_inner_smul_left]
  ring

/-- **Strong monotonicity of the gradient.**  The gradient of a differentiable `ν`-strongly convex
function is `ν`-strongly monotone: `ν ‖x - y‖² ≤ ⟪∇E x - ∇E y, x - y⟫`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 8.1 (iv). -/
@[blueprint "ctds:lemma:convexity+Demidovich:one-sided-Lipschitz"
  (title := "Strong monotonicity of the gradient of a strongly convex function")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real Hilbert space, $\nu \in \mathbb{R}$, and let
    $E : X \to \mathbb{R}$ be differentiable and $\nu$-strongly convex.  Then
    \[ \nu \|x - y\|^2 \le \langle \nabla E(x) - \nabla E(y), x - y \rangle
      \qquad \text{for all } x, y \in X. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~8.1 (iv). -/)]
theorem StrongConvexOn.mul_norm_sq_le_inner_gradient_sub {E : X → ℝ} {ν : ℝ}
    (hE : StrongConvexOn Set.univ ν E) (hd : Differentiable ℝ E) (x y : X) :
    ν * ‖x - y‖ ^ 2 ≤ ⟪∇ E x - ∇ E y, x - y⟫ := by
  -- first-order inequality for the convex function `E - (ν/2)‖·‖²`, at `(x, y)` and `(y, x)`
  have hconv := strongConvexOn_iff_convex.1 hE
  have hG := hasGradientAt_sub_half_mul_norm_sq ν hd
  have h₁ := hconv.add_inner_gradient_le (Set.mem_univ x) (hG x).differentiableAt
    (Set.mem_univ y)
  have h₂ := hconv.add_inner_gradient_le (Set.mem_univ y) (hG y).differentiableAt
    (Set.mem_univ x)
  rw [(hG x).gradient] at h₁
  rw [(hG y).gradient] at h₂
  -- the two gradient terms add up to `ν ‖x - y‖² - ⟪∇E x - ∇E y, x - y⟫`
  have e : ⟪∇ E x - ν • x, y - x⟫ + ⟪∇ E y - ν • y, x - y⟫ =
      ν * ‖x - y‖ ^ 2 - ⟪∇ E x - ∇ E y, x - y⟫ := by
    rw [← neg_sub x y, inner_neg_right, neg_add_eq_sub, ← inner_sub_left,
      show ∇ E y - ν • y - (∇ E x - ν • x) = ν • (x - y) - (∇ E x - ∇ E y) by module,
      inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  linarith

/-- **Interpolation inequality.**  If `E` is differentiable and `ν`-strongly convex with
`ℓ`-Lipschitz gradient and `ν < ℓ`, then
`‖∇E x - ∇E y‖² + νℓ ‖x - y‖² ≤ (ν + ℓ) ⟪∇E x - ∇E y, x - y⟫`.  The book also assumes `ν > 0`,
which is not needed.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 8.3. -/
@[blueprint "ctds:rem:interpolation-inequality"
  (title := "Interpolation inequality")
  (statement := /-- Let $X$ be a real Hilbert space, $\nu < \ell$, and let
    $E : X \to \mathbb{R}$ be differentiable and $\nu$-strongly convex with
    $\|\nabla E(x) - \nabla E(y)\| \le \ell \|x - y\|$ for all $x, y \in X$.  Then, for all
    $x, y \in X$,
    \[ \|\nabla E(x) - \nabla E(y)\|^2 + \nu \ell \|x - y\|^2
      \le (\nu + \ell) \langle \nabla E(x) - \nabla E(y), x - y \rangle. \]
    The book also assumes $\nu > 0$, which is not needed.  The proof applies
    \cref{ctds:lemma:smoothness:cocoercive} to $E - \tfrac{\nu}{2} \|\cdot\|^2$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Remark~8.3. -/)]
theorem StrongConvexOn.interpolation_inequality {E : X → ℝ} {ν ℓ : ℝ} (hνℓ : ν < ℓ)
    (hE : StrongConvexOn Set.univ ν E) (hd : Differentiable ℝ E)
    (hℓ : ∀ x y, ‖∇ E x - ∇ E y‖ ≤ ℓ * ‖x - y‖) (x y : X) :
    ‖∇ E x - ∇ E y‖ ^ 2 + ν * ℓ * ‖x - y‖ ^ 2 ≤ (ν + ℓ) * ⟪∇ E x - ∇ E y, x - y⟫ := by
  -- `E - (ν/2)‖·‖²` is convex and differentiable with gradient `∇E - ν id`
  have hG := hasGradientAt_sub_half_mul_norm_sq ν hd
  have hdF : Differentiable ℝ (fun w : X ↦ E w - ν / 2 * ‖w‖ ^ 2) :=
    fun z ↦ (hG z).differentiableAt
  have hgrad : ∀ z, ∇ (fun w : X ↦ E w - ν / 2 * ‖w‖ ^ 2) z = ∇ E z - ν • z :=
    fun z ↦ (hG z).gradient
  have hshift : ∀ a b : X, (∇ E a - ν • a) - (∇ E b - ν • b) = (∇ E a - ∇ E b) - ν • (a - b) :=
    fun a b ↦ by module
  -- its gradient satisfies the one-sided bound with constant `ℓ - ν`, by Cauchy–Schwarz
  have hL' : ∀ a b : X, ⟪∇ (fun w : X ↦ E w - ν / 2 * ‖w‖ ^ 2) a -
      ∇ (fun w : X ↦ E w - ν / 2 * ‖w‖ ^ 2) b, a - b⟫ ≤ (ℓ - ν) * ‖a - b‖ ^ 2 := by
    intro a b
    have hcs := (real_inner_le_norm (∇ E a - ∇ E b) (a - b)).trans
      (mul_le_mul_of_nonneg_right (hℓ a b) (norm_nonneg _))
    rw [hgrad, hgrad, hshift, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith
  -- hence it is cocoercive with constant `ℓ - ν`; expand
  have hco := (strongConvexOn_iff_convex.1 hE).cocoercive_gradient_of_inner_le hdF hL'
    (sub_pos.2 hνℓ).le x y
  rw [hgrad, hgrad, hshift] at hco
  have hsq : ‖(∇ E x - ∇ E y) - ν • (x - y)‖ ^ 2 =
      ‖∇ E x - ∇ E y‖ ^ 2 - 2 * (ν * ⟪∇ E x - ∇ E y, x - y⟫) + ν ^ 2 * ‖x - y‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hin : ⟪(∇ E x - ∇ E y) - ν • (x - y), x - y⟫ =
      ⟪∇ E x - ∇ E y, x - y⟫ - ν * ‖x - y‖ ^ 2 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [hsq, hin] at hco
  linarith
