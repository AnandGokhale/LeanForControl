/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale, Francesco Bullo
-/
module

public import Architect
public import ControlLib.Analysis.ConvexAnalysis.Subdifferential
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# `Analysis.ConvexAnalysis.CocoerciveGradient` — cocoercivity of smooth convex gradients

**Baillon–Haddad theorem** (one direction, `ConvexOn.cocoercive_gradient`): the gradient of a
differentiable convex function that is `ℓ`-Lipschitz is `1/ℓ`-cocoercive,

    ‖∇E(x) - ∇E(y)‖² ≤ ℓ ⟪∇E(x) - ∇E(y), x - y⟫.

The theorem holds under the weaker one-sided bound `⟪∇E(x) - ∇E(y), x - y⟫ ≤ ℓ ‖x - y‖²`, which
a Lipschitz gradient satisfies by the Cauchy–Schwarz inequality (`LipschitzWith.inner_sub_sub_le`).
The proof combines the descent lemma `descent_lemma` with the first-order inequality
`ConvexOn.add_inner_gradient_le` into the sharpened first-order inequality
`ConvexOn.add_inner_add_norm_sq_div_le`, and adds it at `(x, y)` and `(y, x)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 8.2.
-/

@[expose] public section

open scoped RealInnerProductSpace Gradient

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- A Lipschitz map satisfies the one-sided bound `⟪F x - F y, x - y⟫ ≤ ℓ ‖x - y‖²`, by the
Cauchy–Schwarz inequality. -/
@[blueprint "lem:lipschitzWith-inner-sub-sub-le"
  (title := "One-sided bound of a Lipschitz map")
  (latexEnv := "lemma")
  (statement := /-- On a real inner product space $X$, if $F : X \to X$ is $\ell$-Lipschitz, then
    $\langle F(x) - F(y), x - y \rangle \le \ell \|x - y\|^2$ for all $x, y \in X$. -/)]
theorem LipschitzWith.inner_sub_sub_le {F : X → X} {ℓ : NNReal} (hF : LipschitzWith ℓ F)
    (x y : X) : ⟪F x - F y, x - y⟫ ≤ ℓ * ‖x - y‖ ^ 2 :=
  calc ⟪F x - F y, x - y⟫ ≤ ‖F x - F y‖ * ‖x - y‖ := real_inner_le_norm _ _
    _ ≤ ℓ * ‖x - y‖ * ‖x - y‖ := by gcongr; exact hF.norm_sub_le x y
    _ = ℓ * ‖x - y‖ ^ 2 := by ring

/-- **Descent lemma.**  If `E` is differentiable and `⟪∇E x - ∇E y, x - y⟫ ≤ ℓ ‖x - y‖²` for all
`x, y` (for instance, `∇E` is `ℓ`-Lipschitz), then
`E y ≤ E x + ⟪∇E x, y - x⟫ + (ℓ/2) ‖y - x‖²`.  No convexity is needed.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 8.2 (iii). -/
@[blueprint "ctds:lemma:smoothness:descent"
  (title := "Descent lemma")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real Hilbert space, let $E : X \to \mathbb{R}$ be
    differentiable, and let $\ell \in \mathbb{R}$ satisfy
    \[ \langle \nabla E(x) - \nabla E(y), x - y \rangle \le \ell \|x - y\|^2
      \qquad \text{for all } x, y \in X, \]
    which holds when $\nabla E$ is $\ell$-Lipschitz (\cref{lem:lipschitzWith-inner-sub-sub-le}).
    Then, for all $x, y \in X$,
    \[ E(y) \le E(x) + \langle \nabla E(x), y - x \rangle + \frac{\ell}{2} \|y - x\|^2. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~8.2 (iii). -/)]
theorem descent_lemma {E : X → ℝ} {ℓ : ℝ} (hd : Differentiable ℝ E)
    (hL : ∀ x y, ⟪∇ E x - ∇ E y, x - y⟫ ≤ ℓ * ‖x - y‖ ^ 2) (x y : X) :
    E y ≤ E x + ⟪∇ E x, y - x⟫ + ℓ / 2 * ‖y - x‖ ^ 2 := by
  obtain ⟨d, rfl⟩ : ∃ d : X, y = x + d := ⟨y - x, by abel⟩
  rw [add_sub_cancel_left]
  -- `φ(s) = E(x + s d) - s ⟪∇E x, d⟫ - (ℓ/2) ‖d‖² s²` has derivative
  -- `⟪∇E(x + t d) - ∇E x, d⟫ - ℓ ‖d‖² t`
  have hφ : ∀ t : ℝ, HasDerivAt
      (fun s : ℝ ↦ E (x + s • d) - s * ⟪∇ E x, d⟫ - ℓ / 2 * ‖d‖ ^ 2 * (s * s))
      (⟪∇ E (x + t • d), d⟫ - ⟪∇ E x, d⟫ - ℓ * ‖d‖ ^ 2 * t) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
      simpa using ((hasDerivAt_id' t).smul_const d).const_add x
    have hE' : HasDerivAt (fun s : ℝ ↦ E (x + s • d)) ⟪∇ E (x + t • d), d⟫ t := by
      simpa [Function.comp_def] using
        (hd (x + t • d)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
    exact ((hE'.sub ((hasDerivAt_id' t).mul_const _)).sub
      (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul _)).congr_deriv (by ring)
  -- `φ` is nonincreasing on `[0, 1]`: by the hypothesis at `x + t d` and `x`, divided by `t`
  have hanti : AntitoneOn
      (fun s : ℝ ↦ E (x + s • d) - s * ⟪∇ E x, d⟫ - ℓ / 2 * ‖d‖ ^ 2 * (s * s))
      (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hφ t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hφ t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have h := hL (x + t • d) x
    rw [add_sub_cancel_left, inner_smul_right, inner_sub_left, norm_smul,
      Real.norm_of_nonneg ht.1.le] at h
    rw [(hφ t).deriv]
    nlinarith [ht.1]
  -- `φ(1) ≤ φ(0)` is the descent inequality
  have h10 := hanti (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
    zero_le_one
  simp only [one_smul, zero_smul, add_zero] at h10
  linarith

/-- **Sharpened first-order inequality.**  If `E` is convex and differentiable and
`⟪∇E x - ∇E y, x - y⟫ ≤ ℓ ‖x - y‖²` for all `x, y`, with `ℓ > 0`, then
`E x + ⟪∇E x, y - x⟫ + ‖∇E y - ∇E x‖² / (2ℓ) ≤ E y`. -/
@[blueprint "lem:convexOn-add-inner-add-norm-sq-div-le"
  (title := "Sharpened first-order inequality")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real Hilbert space, let $E : X \to \mathbb{R}$ be convex and
    differentiable, and let $\ell > 0$ satisfy
    $\langle \nabla E(x) - \nabla E(y), x - y \rangle \le \ell \|x - y\|^2$ for all $x, y \in X$.
    Then, for all $x, y \in X$,
    \[ E(x) + \langle \nabla E(x), y - x \rangle + \frac{\|\nabla E(y) - \nabla E(x)\|^2}{2 \ell}
      \le E(y). \] -/)]
theorem ConvexOn.add_inner_add_norm_sq_div_le {E : X → ℝ} {ℓ : ℝ}
    (hE : ConvexOn ℝ Set.univ E) (hd : Differentiable ℝ E)
    (hL : ∀ x y, ⟪∇ E x - ∇ E y, x - y⟫ ≤ ℓ * ‖x - y‖ ^ 2) (hℓ : 0 < ℓ) (x y : X) :
    E x + ⟪∇ E x, y - x⟫ + ‖∇ E y - ∇ E x‖ ^ 2 / (2 * ℓ) ≤ E y := by
  -- Compare at the gradient step `z = y - (∇E y - ∇E x) / ℓ` from `y`.
  set g := ∇ E y - ∇ E x
  set z := y - ℓ⁻¹ • g
  -- Descent lemma at `y`: `E z ≤ E y + ⟪∇E y, z - y⟫ + ℓ/2 ‖z - y‖²`.
  have h_descent := descent_lemma hd hL y z
  -- First-order inequality at `x`: `E x + ⟪∇E x, z - x⟫ ≤ E z`.
  have h_first := hE.add_inner_gradient_le (Set.mem_univ x) (hd x) (Set.mem_univ z)
  have hzy : z - y = -(ℓ⁻¹ • g) := by simp [z]
  have hzx : z - x = (y - x) - ℓ⁻¹ • g := by simp only [z]; abel
  have hn : ‖ℓ⁻¹‖ = ℓ⁻¹ := Real.norm_of_nonneg (inv_nonneg.2 hℓ.le)
  rw [hzy, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul, hn] at h_descent
  rw [hzx, inner_sub_right, real_inner_smul_right] at h_first
  have hgg : ⟪∇ E y, g⟫ - ⟪∇ E x, g⟫ = ‖g‖ ^ 2 := by
    rw [← inner_sub_left, real_inner_self_eq_norm_sq]
  have h_sq : ℓ / 2 * (ℓ⁻¹ * ‖g‖) ^ 2 = ‖g‖ ^ 2 / (2 * ℓ) := by
    field_simp
  have h_cross : ℓ⁻¹ * ⟪∇ E y, g⟫ - ℓ⁻¹ * ⟪∇ E x, g⟫ = ‖g‖ ^ 2 / ℓ := by
    rw [← mul_sub, hgg, inv_mul_eq_div]
  have h_half : ‖g‖ ^ 2 / ℓ = 2 * (‖g‖ ^ 2 / (2 * ℓ)) := by field_simp
  linarith

/-- **Baillon–Haddad under a one-sided bound.**  If `E` is convex and differentiable and
`⟪∇E x - ∇E y, x - y⟫ ≤ ℓ ‖x - y‖²` for all `x, y`, with `ℓ ≥ 0`, then `∇E` is
`1/ℓ`-cocoercive: `‖∇E x - ∇E y‖² ≤ ℓ ⟪∇E x - ∇E y, x - y⟫`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 8.2 (v). -/
@[blueprint "ctds:lemma:smoothness:cocoercive"
  (title := "Cocoercivity of the gradient of a convex smooth function")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real Hilbert space, let $E : X \to \mathbb{R}$ be convex and
    differentiable, and let $\ell \ge 0$ satisfy
    $\langle \nabla E(x) - \nabla E(y), x - y \rangle \le \ell \|x - y\|^2$ for all $x, y \in X$.
    Then, for all $x, y \in X$,
    \[ \|\nabla E(x) - \nabla E(y)\|^2 \le \ell \langle \nabla E(x) - \nabla E(y), x - y \rangle.
    \]
    The one-sided hypothesis holds when $\nabla E$ is $\ell$-Lipschitz
    (\cref{lem:lipschitzWith-inner-sub-sub-le}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~8.2 (v). -/)]
theorem ConvexOn.cocoercive_gradient_of_inner_le {E : X → ℝ} {ℓ : ℝ} (hE : ConvexOn ℝ Set.univ E)
    (hd : Differentiable ℝ E) (hL : ∀ x y, ⟪∇ E x - ∇ E y, x - y⟫ ≤ ℓ * ‖x - y‖ ^ 2)
    (hℓ : 0 ≤ ℓ) (x y : X) :
    ‖∇ E x - ∇ E y‖ ^ 2 ≤ ℓ * ⟪∇ E x - ∇ E y, x - y⟫ := by
  -- The case `ℓ > 0`: add the sharpened first-order inequality at `(x, y)` and at `(y, x)`.
  have hpos : ∀ L : ℝ, 0 < L → (∀ x y, ⟪∇ E x - ∇ E y, x - y⟫ ≤ L * ‖x - y‖ ^ 2) →
      ‖∇ E x - ∇ E y‖ ^ 2 ≤ L * ⟪∇ E x - ∇ E y, x - y⟫ := by
    intro L hL0 hL'
    have hxy := hE.add_inner_add_norm_sq_div_le hd hL' hL0 x y
    have hyx := hE.add_inner_add_norm_sq_div_le hd hL' hL0 y x
    rw [norm_sub_rev (∇ E y)] at hxy
    have h_inner : ⟪∇ E x, y - x⟫ + ⟪∇ E y, x - y⟫ = -⟪∇ E x - ∇ E y, x - y⟫ := by
      rw [inner_sub_left, ← neg_sub x y, inner_neg_right]; ring
    have h_half : ‖∇ E x - ∇ E y‖ ^ 2 / (2 * L) + ‖∇ E x - ∇ E y‖ ^ 2 / (2 * L)
        = ‖∇ E x - ∇ E y‖ ^ 2 / L := by field_simp; ring
    have h_div : ‖∇ E x - ∇ E y‖ ^ 2 / L ≤ ⟪∇ E x - ∇ E y, x - y⟫ := by linarith
    rwa [div_le_iff₀ hL0, mul_comm] at h_div
  rcases hℓ.eq_or_lt with rfl | hℓ
  · -- The case `ℓ = 0`: the hypothesis holds with every `ε > 0` in place of `ℓ`.
    have hε : ∀ ε : ℝ, 0 < ε → ‖∇ E x - ∇ E y‖ ^ 2 ≤ ε * ⟪∇ E x - ∇ E y, x - y⟫ :=
      fun ε hε ↦ hpos ε hε fun a b ↦ by
        have h := hL a b
        rw [zero_mul] at h
        exact h.trans (by positivity)
    rw [zero_mul]
    by_contra hlt
    push Not at hlt
    have hb : 0 < ⟪∇ E x - ∇ E y, x - y⟫ := by nlinarith [hε 1 one_pos]
    have h := hε (‖∇ E x - ∇ E y‖ ^ 2 / (2 * ⟪∇ E x - ∇ E y, x - y⟫)) (by positivity)
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hb.ne'] at h
    linarith
  · exact hpos ℓ hℓ hL

/-- **Baillon–Haddad.**  If `E` is convex and differentiable and `∇E` is `ℓ`-Lipschitz, then
`∇E` is `1/ℓ`-cocoercive: `‖∇E x - ∇E y‖² ≤ ℓ ⟪∇E x - ∇E y, x - y⟫`. -/
@[blueprint "lem:convexOn-cocoercive-gradient"
  (title := "Baillon--Haddad theorem")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real Hilbert space and let $E : X \to \mathbb{R}$ be convex
    and differentiable with $\ell$-Lipschitz gradient.  Then, for all $x, y \in X$,
    \[ \|\nabla E(x) - \nabla E(y)\|^2 \le \ell \langle \nabla E(x) - \nabla E(y), x - y \rangle.
    \]
    This is the case of \cref{ctds:lemma:smoothness:cocoercive} given by
    \cref{lem:lipschitzWith-inner-sub-sub-le}. -/)]
theorem ConvexOn.cocoercive_gradient {E : X → ℝ} {ℓ : NNReal} (hE : ConvexOn ℝ Set.univ E)
    (hd : Differentiable ℝ E) (hL : LipschitzWith ℓ (∇ E)) (x y : X) :
    ‖∇ E x - ∇ E y‖ ^ 2 ≤ ℓ * ⟪∇ E x - ∇ E y, x - y⟫ :=
  hE.cocoercive_gradient_of_inner_le hd hL.inner_sub_sub_le ℓ.coe_nonneg x y
