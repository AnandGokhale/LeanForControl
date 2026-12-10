/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale, Francesco Bullo
-/
module

public import Architect
public import ControlLib.Analysis.ConvexAnalysis.Subdifferential
public import ControlLib.Analysis.FrechetDerivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Rayleigh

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

A differentiable convex `E` is `ℓ`-smooth when `∇E` is `ℓ`-Lipschitz.  The smoothness conditions
are equivalent (`ConvexOn.lipschitzWith_gradient_tfae`): `∇E` is `ℓ`-Lipschitz, `ℓ/2 ‖·‖² - E` is
convex, the descent lemma, the one-sided bound, and cocoercivity.  With a twice differentiable `E`
they are equivalent to the Hessian bound `⟪D∇E(x) u, u⟫ ≤ ℓ ‖u‖²`
(`ConvexOn.lipschitzWith_gradient_iff_inner_fderiv_gradient_le`; without convexity, the
two-sided bound, `lipschitzWith_gradient_iff_abs_inner_fderiv_gradient_le`).  The operator form
of the gradient step, for a self-adjoint `H` with `ν ‖u‖² ≤ ⟪H u, u⟫ ≤ ℓ ‖u‖²`, is
`IsSelfAdjoint.norm_one_sub_smul_le_max`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 8.2.
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace Gradient

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- A map with `‖F x - F y‖ ≤ ℓ ‖x - y‖` for all `x, y` (for instance, an `ℓ`-Lipschitz map,
through `LipschitzWith.norm_sub_le`) satisfies the one-sided bound
`⟪F x - F y, x - y⟫ ≤ ℓ ‖x - y‖²`, by the Cauchy–Schwarz inequality. -/
@[blueprint "lem:lipschitzWith-inner-sub-sub-le"
  (title := "One-sided bound of a Lipschitz map")
  (latexEnv := "lemma")
  (statement := /-- On a real inner product space $X$, let $F : X \to X$ and $\ell \in \mathbb{R}$
    satisfy $\|F(x) - F(y)\| \le \ell \|x - y\|$ for all $x, y \in X$ (for instance, $F$ is
    $\ell$-Lipschitz).  Then $\langle F(x) - F(y), x - y \rangle \le \ell \|x - y\|^2$ for all
    $x, y \in X$. -/)]
theorem LipschitzWith.inner_sub_sub_le {F : X → X} {ℓ : ℝ}
    (hF : ∀ x y, ‖F x - F y‖ ≤ ℓ * ‖x - y‖) (x y : X) :
    ⟪F x - F y, x - y⟫ ≤ ℓ * ‖x - y‖ ^ 2 :=
  calc ⟪F x - F y, x - y⟫ ≤ ‖F x - F y‖ * ‖x - y‖ := real_inner_le_norm _ _
    _ ≤ ℓ * ‖x - y‖ * ‖x - y‖ := by gcongr; exact hF x y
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
    -- chain rule along the line: `s ↦ E(x + s d)` has derivative `⟪∇E(x + t d), d⟫`
    exact (((hasDerivAt_comp_add_smul (hd _)).sub ((hasDerivAt_id' t).mul_const _)).sub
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

/-- **Descent lemma on a convex set.**  If `E` is differentiable at every point of the convex set
`C` and `∇E` is `ℓ`-Lipschitz on `C`, then `E y ≤ E x + ⟪∇E x, y - x⟫ + (ℓ/2) ‖y - x‖²` for all
`x, y ∈ C`. -/
@[blueprint "lem:convex-descent-lemma-of-lipschitzOnWith"
  (title := "Descent lemma on a convex set")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real Hilbert space, $C \subseteq X$ convex, and
    $E : X \to \mathbb{R}$ differentiable at every point of $C$ with $\nabla E$ $\ell$-Lipschitz
    on $C$.  Then, for all $x, y \in C$,
    \[ E(y) \le E(x) + \langle \nabla E(x), y - x \rangle + \frac{\ell}{2} \|y - x\|^2. \] -/)
  (proof := /-- The derivative $D E(z) = \langle \nabla E(z), \cdot \rangle$ is $\ell$-Lipschitz
    on $C$, the Riesz map being an isometry.  The quadratic bound on the linearization error
    along the segment from $x$ to $y$, which lies in $C$
    (\cref{thm:convex-norm-image-sub-sub-le-of-lipschitzOnWith}), gives
    $|E(y) - E(x) - \langle \nabla E(x), y - x \rangle| \le \frac{\ell}{2} \|y - x\|^2$. -/)]
theorem Convex.descent_lemma_of_lipschitzOnWith {E : X → ℝ} {C : Set X} {ℓ : NNReal} {x y : X}
    (hC : Convex ℝ C)
    (hd : ∀ z ∈ C, DifferentiableAt ℝ E z)
    (hL : LipschitzOnWith ℓ (∇ E) C)
    (hx : x ∈ C)
    (hy : y ∈ C) :
    E y ≤ E x + ⟪∇ E x, y - x⟫ + ℓ / 2 * ‖y - x‖ ^ 2 := by
  -- the quadratic bound on the linearization error, with the derivative `DE = ⟪∇E ·, ·⟫`
  have h := hC.norm_image_sub_sub_le_of_lipschitzOnWith (f' := fderiv ℝ E)
    (fun z hz => (hd z hz).hasFDerivAt.hasFDerivWithinAt)
    (by simpa [Function.comp_def, gradient] using
      (InnerProductSpace.toDual ℝ X).isometry.lipschitzWith.comp_lipschitzOnWith hL) hx hy
  rw [← inner_gradient_left, Real.norm_eq_abs] at h
  linarith [le_abs_self (E y - E x - ⟪∇ E x, y - x⟫)]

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
  hE.cocoercive_gradient_of_inner_le hd (LipschitzWith.inner_sub_sub_le hL.norm_sub_le)
    ℓ.coe_nonneg x y

/-- **Cocoercivity with Young's inequality**: if `E` is convex and differentiable and
`⟪∇E x - ∇E y, x - y⟫ ≤ ℓ ‖x - y‖²` for all `x, y`, with `ℓ ≥ 0`, then for all `x, y, u`,
`-⟪u, ∇E x - ∇E y⟫ - ⟪x - y, ∇E x - ∇E y⟫ ≤ ℓ/4 ‖u‖²`. -/
@[blueprint "lem:convexOn-neg-inner-sub-inner-gradient-le"
  (title := "Cocoercivity with Young's inequality")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real Hilbert space, let $E : X \to \mathbb{R}$ be convex and
    differentiable, and let $\ell \ge 0$ satisfy
    $\langle \nabla E(x) - \nabla E(y), x - y \rangle \le \ell \|x - y\|^2$ for all $x, y \in X$.
    Then, for all $x, y, u \in X$,
    \[ -\langle u, \nabla E(x) - \nabla E(y) \rangle - \langle x - y, \nabla E(x) - \nabla E(y)
      \rangle \le \frac{\ell}{4} \|u\|^2. \] -/)
  (proof := /-- Write $\Delta g = \nabla E(x) - \nabla E(y)$.  By
    \cref{ctds:lemma:smoothness:cocoercive}, $\|\Delta g\|^2 \le \ell \langle x - y, \Delta g
    \rangle$.  If $\ell = 0$, then $\Delta g = 0$ and both sides vanish.  If $\ell > 0$, the
    Cauchy--Schwarz and Young inequalities give
    $-\ell \langle u, \Delta g \rangle \le \ell \|u\| \|\Delta g\| \le \frac{\ell^2}{4} \|u\|^2
    + \|\Delta g\|^2 \le \frac{\ell^2}{4} \|u\|^2 + \ell \langle x - y, \Delta g \rangle$;
    divide by $\ell$. -/)]
theorem ConvexOn.neg_inner_sub_inner_gradient_le {E : X → ℝ} {ℓ : ℝ}
    (hE : ConvexOn ℝ Set.univ E)
    (hd : Differentiable ℝ E)
    (hL : ∀ x y, ⟪∇ E x - ∇ E y, x - y⟫ ≤ ℓ * ‖x - y‖ ^ 2)
    (hℓ : 0 ≤ ℓ)
    (x y u : X) :
    -⟪u, ∇ E x - ∇ E y⟫ - ⟪x - y, ∇ E x - ∇ E y⟫ ≤ ℓ / 4 * ‖u‖ ^ 2 := by
  -- Baillon–Haddad: `‖Δg‖² ≤ ℓ ⟪x - y, Δg⟫`
  have hco := hE.cocoercive_gradient_of_inner_le hd hL hℓ x y
  rw [real_inner_comm] at hco
  set Δg := ∇ E x - ∇ E y
  rcases hℓ.eq_or_lt with rfl | hℓ
  · -- `ℓ = 0`: the gradient is constant
    rw [zero_mul] at hco
    have : Δg = 0 := by simpa using le_antisymm hco (sq_nonneg _)
    simp [this]
  · -- Cauchy–Schwarz and Young: `-ℓ ⟪u, Δg⟫ ≤ ℓ ‖u‖ ‖Δg‖ ≤ ℓ²/4 ‖u‖² + ‖Δg‖²`
    refine le_of_mul_le_mul_left ?_ hℓ
    nlinarith [neg_le_of_abs_le (abs_real_inner_le_norm u Δg), sq_nonneg (ℓ / 2 * ‖u‖ - ‖Δg‖)]

/-! ### Smoothness equivalences -/

/-- The norm of a self-adjoint operator is at most any bound `c ≥ 0` on its quadratic form,
`|⟪T u, u⟫| ≤ c ‖u‖²`. -/
@[blueprint "lem:isSelfAdjoint-norm-le-of-abs-inner-le"
  (title := "Norm of a self-adjoint operator from its quadratic form")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real Hilbert space, $T : X \to X$ a bounded self-adjoint
    operator and $c \ge 0$ with $|\langle T u, u \rangle| \le c \|u\|^2$ for all $u \in X$.
    Then $\|T\| \le c$. -/)
  (proof := /-- The norm of a self-adjoint operator is the supremum of the Rayleigh quotients
    $|\langle T u, u \rangle| / \|u\|^2$ over $u \ne 0$, each at most $c$. -/)]
theorem norm_le_of_abs_inner_le {T : X →L[ℝ] X} (hT : IsSelfAdjoint T) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : ∀ u, |⟪T u, u⟫| ≤ c * ‖u‖ ^ 2) : ‖T‖ ≤ c := by
  rw [T.norm_eq_iSup_rayleighQuotient hT.isSymmetric]
  refine ciSup_le fun u => ?_
  rcases eq_or_ne u 0 with rfl | hu
  · simpa using hc0
  · have hu' : 0 < ‖u‖ ^ 2 := by positivity
    rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      RCLike.re_to_real, abs_div, abs_of_pos hu', div_le_iff₀ hu']
    exact hc u

/-- The gradient of `x ↦ ℓ/2 ‖x‖² - E x` is `ℓ x - ∇E x`. -/
private theorem hasGradientAt_half_mul_norm_sq_sub {E : X → ℝ} (hd : Differentiable ℝ E) (ℓ : ℝ)
    (x : X) : HasGradientAt (fun x => ℓ / 2 * ‖x‖ ^ 2 - E x) (ℓ • x - ∇ E x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]
  exact (hasGradientAt_half_mul_norm_sq ℓ x).hasFDerivAt.sub (hd x).hasGradientAt.hasFDerivAt

-- Port: `../predictiveCoding/Research/Foundations/Convex/Smooth.lean`, `isSmoothWith_tfae`
-- (line 213); restated without PC's `IsSmoothWith` and `CocoerciveWith` (inline conditions).
-- PC assumes `0 < ℓ`; here `0 ≤ ℓ`, through `ConvexOn.cocoercive_gradient_of_inner_le`.
/-- **Smoothness of a convex function**: for a differentiable convex `E` and `ℓ ≥ 0` the following
are equivalent: `∇E` is `ℓ`-Lipschitz (L1); `ℓ/2 ‖·‖² - E` is convex (L2); the descent lemma
(L3); `⟪∇E x - ∇E y, x - y⟫ ≤ ℓ ‖x - y‖²` (L4); the cocoercivity
`‖∇E x - ∇E y‖² ≤ ℓ ⟪∇E x - ∇E y, x - y⟫` (L5).  Such an `E` is called `ℓ`-smooth.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 8.2. -/
@[blueprint "ctds:lemma:smoothness"
  (title := "Smoothness and cocoercivity")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real Hilbert space, $E : X \to \mathbb{R}$ convex and
    differentiable, and $\ell \ge 0$.  The following are equivalent, each inequality being
    required for all $x, y \in X$:
    \begin{enumerate}
    \item[(L1)] $\nabla E$ is $\ell$-Lipschitz,
      $\|\nabla E(x) - \nabla E(y)\| \le \ell \|x - y\|$;
    \item[(L2)] $x \mapsto \frac{\ell}{2}\|x\|^2 - E(x)$ is convex;
    \item[(L3)] $E(x) \le E(y) + \langle \nabla E(y), x - y \rangle
      + \frac{\ell}{2}\|x - y\|^2$ (descent lemma);
    \item[(L4)] $\langle \nabla E(x) - \nabla E(y), x - y \rangle \le \ell \|x - y\|^2$;
    \item[(L5)] $\|\nabla E(x) - \nabla E(y)\|^2 \le
      \ell \, \langle \nabla E(x) - \nabla E(y), x - y \rangle$ ($\nabla E$ is
      $1/\ell$-cocoercive).
    \end{enumerate}
    A convex function with these properties is called $\ell$-smooth.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~8.2. -/)
  (proof := /-- (L1) $\Rightarrow$ (L4) is the Cauchy--Schwarz inequality
    (\cref{lem:lipschitzWith-inner-sub-sub-le}), (L4) $\Rightarrow$ (L5) is
    \cref{ctds:lemma:smoothness:cocoercive}, and (L5) $\Rightarrow$ (L1) is the Cauchy--Schwarz
    inequality (\cref{lem:mul-norm-le-norm-of-mul-norm-sq-le-inner} with
    $a = \nabla E(x) - \nabla E(y)$ and $b = \ell (x - y)$).  (L4) $\Rightarrow$ (L3) is
    the descent lemma (\cref{ctds:lemma:smoothness:descent}); conversely, adding (L3) at
    $(x, y)$ and at $(y, x)$ gives (L4).  The function $\frac{\ell}{2}\|\cdot\|^2 - E$ is
    differentiable with gradient $\ell x - \nabla E(x)$.  By
    \cref{ctds:lemma:convexity+Demidovich:C1-iff-C4} at $\nu = 0$, its convexity (L2) is
    equivalent to the monotonicity of its gradient, which is (L4). -/)]
theorem ConvexOn.lipschitzWith_gradient_tfae {E : X → ℝ} {ℓ : NNReal}
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E) :
    List.TFAE
      [LipschitzWith ℓ (∇ E),
        ConvexOn ℝ univ fun x => ℓ / 2 * ‖x‖ ^ 2 - E x,
        ∀ x y, E x ≤ E y + ⟪∇ E y, x - y⟫ + ℓ / 2 * ‖x - y‖ ^ 2,
        ∀ x y, ⟪∇ E x - ∇ E y, x - y⟫ ≤ ℓ * ‖x - y‖ ^ 2,
        ∀ x y, ‖∇ E x - ∇ E y‖ ^ 2 ≤ ℓ * ⟪∇ E x - ∇ E y, x - y⟫] := by
  have hg := hasGradientAt_half_mul_norm_sq_sub hd (ℓ : ℝ)
  tfae_have 1 → 4 := fun h1 => LipschitzWith.inner_sub_sub_le h1.norm_sub_le
  tfae_have 4 → 5 := fun h4 x y => hE.cocoercive_gradient_of_inner_le hd h4 ℓ.coe_nonneg x y
  tfae_have 5 → 1 := fun h5 => LipschitzWith.of_dist_le_mul fun x y => by
    -- (L5) is `1 ‖Δ‖² ≤ ⟪Δ, ℓ (x - y)⟫`; Cauchy–Schwarz, after dividing by `‖Δ‖`
    rw [dist_eq_norm, dist_eq_norm]
    calc ‖∇ E x - ∇ E y‖ = 1 * ‖∇ E x - ∇ E y‖ := (one_mul _).symm
      _ ≤ ‖(ℓ : ℝ) • (x - y)‖ := mul_norm_le_norm_of_mul_norm_sq_le_inner (by
          rw [one_mul, real_inner_smul_right]; exact h5 x y)
      _ = ℓ * ‖x - y‖ := by rw [norm_smul, Real.norm_of_nonneg ℓ.coe_nonneg]
  tfae_have 4 → 3 := fun h4 x y => descent_lemma hd h4 y x
  tfae_have 3 → 4 := fun h3 x y => by
    -- Add the descent lemma at `(x, y)` and at `(y, x)`.
    have h1 := h3 x y
    have h2 := h3 y x
    rw [norm_sub_rev y x] at h2
    have : ⟪∇ E y, x - y⟫ + ⟪∇ E x, y - x⟫ = -⟪∇ E x - ∇ E y, x - y⟫ := by
      rw [inner_sub_left, ← neg_sub x y, inner_neg_right]; ring
    linarith
  tfae_have 2 ↔ 4 := by
    -- The gradient `ℓ x - ∇E x` of `ℓ/2 ‖·‖² - E` is monotone exactly when (L4) holds.
    rw [← strongConvexOn_zero, strongConvexOn_iff_mul_norm_sub_sq_le_inner_gradient_sub convex_univ
      fun x _ => (hg x).differentiableAt]
    simp only [mem_univ, forall_const, zero_mul]
    refine forall_congr' fun x => forall_congr' fun y => ?_
    rw [(hg x).gradient, (hg y).gradient,
      show (ℓ : ℝ) • x - ∇ E x - ((ℓ : ℝ) • y - ∇ E y) = (ℓ : ℝ) • (x - y) - (∇ E x - ∇ E y) by
        module,
      inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sub_nonneg]
  tfae_finish

-- Port: `../predictiveCoding/Research/Foundations/SecondOrder.lean`,
-- `lipschitzOnWith_gradient_of_hessian` (line 327) for (⇐) and
-- `maxEigenvalueOnSubspace_hessian_le_of_lipschitzOnWith` (line 345) for (⇒); restated without
-- PC's `hessian` and `maxEigenvalueOnSubspace` (the quadratic form `⟪fderiv ℝ (∇ E) x u, u⟫`),
-- for `∇E` differentiable (PC: `C²` on an open set).
/-- **Smoothness from the Hessian**: a differentiable convex `E` with differentiable gradient is
`ℓ`-smooth if and only if `⟪D∇E(x) u, u⟫ ≤ ℓ ‖u‖²` for every `x` and every direction `u`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 8.2. -/
@[blueprint "ctds:lemma:smoothness:hessian"
  (title := "Smoothness and the Hessian")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real Hilbert space, $E : X \to \mathbb{R}$ convex and
    differentiable with differentiable gradient, write $\nabla^2 E(x) = D(\nabla E)(x)$, and let
    $\ell \ge 0$.  Then $\nabla E$ is $\ell$-Lipschitz if and only if
    \[ \bigl\langle \nabla^2 E(x)\, u, u \bigr\rangle \le \ell \|u\|^2
      \qquad \text{for all } x, u \in X, \]
    that is, $\nabla^2 E(x) \preceq \ell I$ for all $x$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~8.2. -/)
  (proof := /-- By \cref{ctds:lemma:smoothness}, $\nabla E$ is $\ell$-Lipschitz if and only if
    $\frac{\ell}{2}\|\cdot\|^2 - E$ is convex.  That function is differentiable with
    differentiable gradient $\ell x - \nabla E(x)$, whose derivative is $\ell I - \nabla^2 E(x)$.
    By \cref{ctds:lemma:convexity+Demidovich:C1-iff-C5} at $\nu = 0$ on $X$, it is convex if and
    only if $\langle (\ell I - \nabla^2 E(x)) u, u \rangle \ge 0$ for all $x, u$, which is the
    claim. -/)]
theorem ConvexOn.lipschitzWith_gradient_iff_inner_fderiv_gradient_le {E : X → ℝ} {ℓ : NNReal}
    (hE : ConvexOn ℝ univ E)
    (hd : Differentiable ℝ E)
    (hd2 : Differentiable ℝ (∇ E)) :
    LipschitzWith ℓ (∇ E) ↔ ∀ x u, ⟪fderiv ℝ (∇ E) x u, u⟫ ≤ ℓ * ‖u‖ ^ 2 := by
  -- `ℓ/2 ‖·‖² - E` has gradient `ℓ x - ∇E x`, whose derivative is `ℓ I - ∇²E(x)`.
  have hg := hasGradientAt_half_mul_norm_sq_sub hd (ℓ : ℝ)
  have hgrad : ∇ (fun x => (ℓ : ℝ) / 2 * ‖x‖ ^ 2 - E x) = fun x => (ℓ : ℝ) • x - ∇ E x :=
    funext fun x => (hg x).gradient
  have hD : ∀ x, HasFDerivAt (fun x => (ℓ : ℝ) • x - ∇ E x)
      ((ℓ : ℝ) • ContinuousLinearMap.id ℝ X - fderiv ℝ (∇ E) x) x := fun x =>
    ((hasFDerivAt_id x).const_smul (ℓ : ℝ)).sub (hd2 x).hasFDerivAt
  have h12 := (hE.lipschitzWith_gradient_tfae (ℓ := ℓ) hd).out 1 2
  rw [h12, ← strongConvexOn_zero,
    strongConvexOn_iff_mul_norm_sq_le_inner_fderiv_gradient isOpen_univ convex_univ
      (fun x _ => (hg x).differentiableAt)
      (fun x _ => by rw [hgrad]; exact (hD x).differentiableAt), hgrad]
  simp only [mem_univ, forall_const, zero_mul]
  refine forall_congr' fun x => forall_congr' fun u => ?_
  rw [(hD x).fderiv, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, sub_nonneg]

-- New (no PC source).  The Hessian `D∇E(x)` is self-adjoint
-- (`DifferentiableAt.isSelfAdjoint_fderiv_gradient`); for a self-adjoint operator the norm is the
-- supremum of `|⟪H u, u⟫| / ‖u‖²` (Mathlib `ContinuousLinearMap.norm_eq_iSup_rayleighQuotient`).
/-- **Gradient Lipschitz without convexity**: for a differentiable `E` with differentiable
gradient, `∇E` is `ℓ`-Lipschitz if and only if `|⟪D∇E(x) u, u⟫| ≤ ℓ ‖u‖²` for every `x` and `u`,
that is `-ℓI ⪯ ∇²E(x) ⪯ ℓI`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 8.2. -/
@[blueprint "ctds:lemma:smoothness:nonconvex"
  (title := "Gradient Lipschitz and the two-sided Hessian bound")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real Hilbert space, $E : X \to \mathbb{R}$ differentiable with
    differentiable gradient, $\nabla^2 E(x) = D(\nabla E)(x)$, and $\ell \ge 0$.  Then
    $\nabla E$ is $\ell$-Lipschitz if and only if
    \[ \bigl| \bigl\langle \nabla^2 E(x)\, u, u \bigr\rangle \bigr| \le \ell \|u\|^2
      \qquad \text{for all } x, u \in X, \]
    that is, $-\ell I \preceq \nabla^2 E(x) \preceq \ell I$ for all $x$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Section~8.2. -/)
  (proof := /-- ($\Rightarrow$) As $\nabla E$ is $\ell$-Lipschitz, its derivative has operator
    norm $\|\nabla^2 E(x)\| \le \ell$, and
    $|\langle \nabla^2 E(x) u, u \rangle| \le \|\nabla^2 E(x)\| \|u\|^2$.  ($\Leftarrow$) The
    Hessian $\nabla^2 E(x)$ is self-adjoint
    (\cref{lem:differentiableAt-isSelfAdjoint-fderiv-gradient}), and the norm of a
    self-adjoint operator is $\sup_{u \ne 0} |\langle \nabla^2 E(x) u, u \rangle| / \|u\|^2 \le
    \ell$.  The mean value inequality on the segment from $y$ to $x$ gives
    $\|\nabla E(x) - \nabla E(y)\| \le \ell \|x - y\|$. -/)]
theorem lipschitzWith_gradient_iff_abs_inner_fderiv_gradient_le {E : X → ℝ} {ℓ : NNReal}
    (hd : Differentiable ℝ E)
    (hd2 : Differentiable ℝ (∇ E)) :
    LipschitzWith ℓ (∇ E) ↔ ∀ x u, |⟪fderiv ℝ (∇ E) x u, u⟫| ≤ ℓ * ‖u‖ ^ 2 := by
  refine ⟨fun hL x u => ?_, fun h => lipschitzWith_of_nnNorm_fderiv_le hd2 fun x => ?_⟩
  · -- The derivative of an `ℓ`-Lipschitz map has norm at most `ℓ`.
    calc |⟪fderiv ℝ (∇ E) x u, u⟫| ≤ ‖fderiv ℝ (∇ E) x u‖ * ‖u‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖fderiv ℝ (∇ E) x‖ * ‖u‖ * ‖u‖ := by gcongr; exact (fderiv ℝ (∇ E) x).le_opNorm u
      _ ≤ ℓ * ‖u‖ * ‖u‖ := by gcongr; exact norm_fderiv_le_of_lipschitz ℝ hL
      _ = ℓ * ‖u‖ ^ 2 := by ring
  · -- The Hessian is self-adjoint, so its norm is the largest `|⟪D∇E(x) u, u⟫| / ‖u‖²`.
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact norm_le_of_abs_inner_le ((hd2 x).isSelfAdjoint_fderiv_gradient (.of_forall hd)) ℓ.2
      (h x)

-- Port: `../predictiveCoding/Research/Foundations/SecondOrder.lean` (line 178, the operator
-- bound for the average Hessian) and
-- `../predictiveCoding/Research/Foundations/ProximalGradient/Hierarchy.lean`,
-- `norm_sub_smul_le_of_inner_nonneg` (line 123, the vector form: `⟪q - ν e, ℓ e - q⟫ ≥ 0` gives
-- `‖e - γ q‖ ≤ max {|1 - γν|, |1 - γℓ|} ‖e‖`; apply it with `q = H e`).
/-- **The gradient step of a bounded self-adjoint operator**: if `H` is self-adjoint with
`ν ‖u‖² ≤ ⟪H u, u⟫ ≤ ℓ ‖u‖²` for every `u`, then `‖1 - γ H‖ ≤ max {|1 - γν|, |1 - γℓ|}` for every
real `γ`. -/
@[blueprint "lem:isSelfAdjoint-norm-one-sub-smul-le-max"
  (title := "Norm of the gradient step of a self-adjoint operator")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real Hilbert space, $\nu, \ell, \gamma \in \mathbb{R}$, and
    $H : X \to X$ a bounded self-adjoint operator with $\nu I \preceq H \preceq \ell I$, that
    is, $\nu \|u\|^2 \le \langle H u, u \rangle \le \ell \|u\|^2$ for all $u \in X$.  Then
    \[ \|I - \gamma H\| \le \max\{|1 - \gamma \nu|, |1 - \gamma \ell|\}. \] -/)
  (proof := /-- The operator $I - \gamma H$ is self-adjoint, so its norm is
    $\sup_{u \ne 0} |\langle (I - \gamma H) u, u \rangle| / \|u\|^2$.  For every $u$,
    $\langle (I - \gamma H) u, u \rangle = \|u\|^2 - \gamma \langle H u, u \rangle$, and the two
    bounds on $\langle H u, u \rangle$ (multiplied by $-\gamma$, of either sign) place it
    between $(1 - \gamma\nu)\|u\|^2$ and $(1 - \gamma\ell)\|u\|^2$.  Hence its absolute value is
    at most $\max\{|1 - \gamma\nu|, |1 - \gamma\ell|\} \|u\|^2$. -/)]
theorem IsSelfAdjoint.norm_one_sub_smul_le_max {H : X →L[ℝ] X} {ν ℓ : ℝ}
    (hH : IsSelfAdjoint H)
    (hν : ∀ u, ν * ‖u‖ ^ 2 ≤ ⟪H u, u⟫)
    (hℓ : ∀ u, ⟪H u, u⟫ ≤ ℓ * ‖u‖ ^ 2)
    (γ : ℝ) :
    ‖1 - γ • H‖ ≤ max |1 - γ * ν| |1 - γ * ℓ| := by
  refine norm_le_of_abs_inner_le ((IsSelfAdjoint.one _).sub ((IsSelfAdjoint.all γ).smul hH))
    ((abs_nonneg _).trans (le_max_left _ _)) fun u => ?_
  -- `⟪(1 - γ H) u, u⟫ = ‖u‖² - γ ⟪H u, u⟫` lies between `(1 - γν) ‖u‖²` and `(1 - γℓ) ‖u‖²`.
  rw [sub_apply, one_apply_eq_self,
    smul_apply, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  have hn := sq_nonneg ‖u‖
  have hM1 : |1 - γ * ν| * ‖u‖ ^ 2 ≤ max |1 - γ * ν| |1 - γ * ℓ| * ‖u‖ ^ 2 := by
    gcongr; exact le_max_left _ _
  have hM2 : |1 - γ * ℓ| * ‖u‖ ^ 2 ≤ max |1 - γ * ν| |1 - γ * ℓ| * ‖u‖ ^ 2 := by
    gcongr; exact le_max_right _ _
  have ha1 := mul_le_mul_of_nonneg_right (le_abs_self (1 - γ * ν)) hn
  have ha2 := mul_le_mul_of_nonneg_right (neg_abs_le (1 - γ * ν)) hn
  have hb1 := mul_le_mul_of_nonneg_right (le_abs_self (1 - γ * ℓ)) hn
  have hb2 := mul_le_mul_of_nonneg_right (neg_abs_le (1 - γ * ℓ)) hn
  rw [abs_le]
  rcases le_total 0 γ with hγ | hγ
  · have h1 := mul_le_mul_of_nonneg_left (hν u) hγ
    have h2 := mul_le_mul_of_nonneg_left (hℓ u) hγ
    constructor <;> nlinarith
  · have h1 := mul_le_mul_of_nonpos_left (hν u) hγ
    have h2 := mul_le_mul_of_nonpos_left (hℓ u) hγ
    constructor <;> nlinarith
