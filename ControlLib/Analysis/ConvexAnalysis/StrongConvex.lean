/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import ControlLib.Analysis.Lipschitz
import ControlLib.Analysis.ConvexAnalysis.CocoerciveGradient
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# `Analysis.ConvexAnalysis.StrongConvex` — the interpolation inequality

The gradient of a differentiable `ν`-strongly convex function with `ℓ`-Lipschitz gradient
satisfies the interpolation inequality

    ‖∇E(x) - ∇E(y)‖² + νℓ ‖x - y‖² ≤ (ν + ℓ) ⟪∇E(x) - ∇E(y), x - y⟫.

It follows from the Baillon–Haddad theorem `ConvexOn.cocoercive_gradient_of_inner_le` applied to
`E - (ν/2)‖·‖²`, whose gradient is `∇E - ν id`.  Strong monotonicity of the gradient
(Lemma 8.1 (iv)) is `StrongConvexOn.mul_norm_sub_sq_le_inner_gradient_sub` in
`Subdifferential.lean`.

The interpolation inequality gives the sharp contraction factor `max {|1 - αν|, |1 - αℓ|}` of the
gradient step `x ↦ x - α ∇E(x)` (`StrongConvexOn.lipschitzConstant_sub_smul_gradient_le`).

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 8.3.
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace Gradient Lipschitz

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


-- Port: `../predictiveCoding/Research/Foundations/ProximalGradient/Hierarchy.lean`,
-- `inner_sub_smul_nonneg_of_strongConvexOn` (line 81, private there), which states the
-- equivalent form `⟪q - ν e, ℓ e - q⟫ ≥ 0` (`e = x - y`, `q = ∇E x - ∇E y`) from cocoercivity;
-- here any real `ν` and `ℓ` (PC: `0 < ℓ`).
/-- **Interpolation inequality.**  If `E` is differentiable and `ν`-strongly convex with
`‖∇E x - ∇E y‖ ≤ ℓ ‖x - y‖` for all `x, y`, then
`‖∇E x - ∇E y‖² + νℓ ‖x - y‖² ≤ (ν + ℓ) ⟪∇E x - ∇E y, x - y⟫`, for any real `ν` and `ℓ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 8.3. -/
@[blueprint "ctds:rem:interpolation-inequality"
  (title := "Interpolation inequality")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real Hilbert space, $\nu, \ell \in \mathbb{R}$, and let
    $E : X \to \mathbb{R}$ be differentiable and $\nu$-strongly convex with
    $\|\nabla E(x) - \nabla E(y)\| \le \ell \|x - y\|$ for all $x, y \in X$.  Then, for all
    $x, y \in X$,
    \[ \|\nabla E(x) - \nabla E(y)\|^2 + \nu \ell \|x - y\|^2
      \le (\nu + \ell) \langle \nabla E(x) - \nabla E(y), x - y \rangle. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Remark~8.3. -/)
  (proof := /-- Write $d = x - y$ and $g = \nabla E(x) - \nabla E(y)$.  Strong monotonicity
    (\cref{ctds:lemma:convexity+Demidovich:C1-iff-C4}) and the Cauchy--Schwarz inequality give
    $\nu \|d\|^2 \le \langle g, d \rangle \le \ell \|d\|^2$, so either $\nu \le \ell$ or $d = 0$,
    where both sides vanish.  Let $\nu \le \ell$.  The function
    $\tilde E = E - \frac{\nu}{2}\|\cdot\|^2$ is convex, with gradient
    $\nabla E - \nu \operatorname{id}$, and
    $\langle g - \nu d, d \rangle \le (\ell - \nu)\|d\|^2$.  By
    \cref{ctds:lemma:smoothness:cocoercive} with $\ell - \nu \ge 0$,
    $\|g - \nu d\|^2 \le (\ell - \nu) \langle g - \nu d, d \rangle$.  Expanding both sides
    gives $\|g\|^2 + \nu \ell \|d\|^2 \le (\nu + \ell) \langle g, d \rangle$. -/)]
theorem StrongConvexOn.interpolation_inequality {E : X → ℝ} {ν ℓ : ℝ}
    (hE : StrongConvexOn Set.univ ν E) (hd : Differentiable ℝ E)
    (hℓ : ∀ x y, ‖∇ E x - ∇ E y‖ ≤ ℓ * ‖x - y‖) (x y : X) :
    ‖∇ E x - ∇ E y‖ ^ 2 + ν * ℓ * ‖x - y‖ ^ 2 ≤ (ν + ℓ) * ⟪∇ E x - ∇ E y, x - y⟫ := by
  -- the one-sided bound with constant `ℓ`, by Cauchy–Schwarz
  have hcs : ∀ a b : X, ⟪∇ E a - ∇ E b, a - b⟫ ≤ ℓ * ‖a - b‖ ^ 2 := fun a b ↦
    calc ⟪∇ E a - ∇ E b, a - b⟫ ≤ ‖∇ E a - ∇ E b‖ * ‖a - b‖ := real_inner_le_norm _ _
      _ ≤ ℓ * ‖a - b‖ * ‖a - b‖ := by gcongr; exact hℓ a b
      _ = ℓ * ‖a - b‖ ^ 2 := by ring
  rcases lt_or_ge ℓ ν with hνℓ | hνℓ
  · -- `ℓ < ν` is possible only at `x = y`, by strong monotonicity
    obtain rfl : x = y := by
      have hν := hE.mul_norm_sub_sq_le_inner_gradient_sub (hd x) (hd y) (Set.mem_univ x)
        (Set.mem_univ y)
      have h0 : ‖x - y‖ ^ 2 ≤ 0 := by nlinarith [hcs x y]
      simpa [sub_eq_zero] using le_antisymm h0 (sq_nonneg _)
    simp
  -- `E - (ν/2)‖·‖²` is convex and differentiable with gradient `∇E - ν id`
  have hG := hasGradientAt_sub_half_mul_norm_sq ν hd
  have hdF : Differentiable ℝ (fun w : X ↦ E w - ν / 2 * ‖w‖ ^ 2) :=
    fun z ↦ (hG z).differentiableAt
  have hgrad : ∀ z, ∇ (fun w : X ↦ E w - ν / 2 * ‖w‖ ^ 2) z = ∇ E z - ν • z :=
    fun z ↦ (hG z).gradient
  have hshift : ∀ a b : X, (∇ E a - ν • a) - (∇ E b - ν • b) = (∇ E a - ∇ E b) - ν • (a - b) :=
    fun a b ↦ by module
  -- its gradient satisfies the one-sided bound with constant `ℓ - ν`
  have hL' : ∀ a b : X, ⟪∇ (fun w : X ↦ E w - ν / 2 * ‖w‖ ^ 2) a -
      ∇ (fun w : X ↦ E w - ν / 2 * ‖w‖ ^ 2) b, a - b⟫ ≤ (ℓ - ν) * ‖a - b‖ ^ 2 := by
    intro a b
    rw [hgrad, hgrad, hshift, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith [hcs a b]
  -- hence it is cocoercive with constant `ℓ - ν`; expand
  have hco := (strongConvexOn_iff_convex.1 hE).cocoercive_gradient_of_inner_le hdF hL'
    (sub_nonneg.2 hνℓ) x y
  rw [hgrad, hgrad, hshift] at hco
  have hsq : ‖(∇ E x - ∇ E y) - ν • (x - y)‖ ^ 2 =
      ‖∇ E x - ∇ E y‖ ^ 2 - 2 * (ν * ⟪∇ E x - ∇ E y, x - y⟫) + ν ^ 2 * ‖x - y‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hin : ⟪(∇ E x - ∇ E y) - ν • (x - y), x - y⟫ =
      ⟪∇ E x - ∇ E y, x - y⟫ - ν * ‖x - y‖ ^ 2 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [hsq, hin] at hco
  linarith

-- Port: `../predictiveCoding/Research/Foundations/ProximalGradient/Hierarchy.lean`,
-- `inner_sub_smul_nonneg_of_strongConvexOn` (line 81) then `norm_sub_smul_le_of_inner_nonneg`
-- (line 123), with `e = x - y`, `q = ∇E x - ∇E y`; the conclusion through
-- `lipschitzConstant_le_iff`.  Generalized to `0 ≤ ν` and any real `α` (wrappers.md).
/-- **Sharp contraction factor of the gradient step**: if `E` is `ν`-strongly convex with
`ν ≥ 0` and differentiable, and `∇E` is `ℓ`-Lipschitz, then
`Lip(id - α ∇E) ≤ max {|1 - αν|, |1 - αℓ|}` for every real `α`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E8.2 (iii),
equation (8.85). -/
@[blueprint "ctds:ex:gradient-step-contraction:iii"
  (title := "Sharp contraction factor of the gradient step")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real Hilbert space, $\nu \in \mathbb{R}$, $\ell \ge 0$, and
    $E : X \to \mathbb{R}$ differentiable and strongly convex with parameter $\nu$, with
    $\nabla E$ $\ell$-Lipschitz.  Then, for every $\alpha \in \mathbb{R}$,
    \[ \operatorname{Lip}(\operatorname{id} - \alpha \nabla E) \le
      \max\{|1 - \alpha\nu|, |1 - \alpha\ell|\} \]
    (\cref{def:lipschitzConstant}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E8.2 (iii), equation~(8.85). -/)
  (proof := /-- By \cref{lem:lipschitzConstant-le-iff} it suffices to show
    $\|p\| \le \max\{|a|, |b|\} \|e\|$ for $e = x - y$, $q = \nabla E(x) - \nabla E(y)$,
    $p = e - \alpha q$, $a = 1 - \alpha\nu$ and $b = 1 - \alpha\ell$.  A direct computation gives
    \[ \langle a e - p, p - b e \rangle = \alpha^2 \bigl( (\nu + \ell) \langle q, e \rangle
      - \|q\|^2 - \nu \ell \|e\|^2 \bigr) \ge 0 \]
    by the interpolation inequality (\cref{ctds:rem:interpolation-inequality}).  With
    $c = (a + b)/2$ this says $\|p - c e\|^2 \le \bigl((a - b)/2\bigr)^2 \|e\|^2$, so
    $\|p\| \le \bigl(|a - b|/2 + |a + b|/2\bigr) \|e\| = \max\{|a|, |b|\} \|e\|$. -/)]
theorem StrongConvexOn.lipschitzConstant_sub_smul_gradient_le {E : X → ℝ} {ν : ℝ} {ℓ : NNReal}
    (hE : StrongConvexOn univ ν E)
    (hd : Differentiable ℝ E)
    (hL : LipschitzWith ℓ (∇ E))
    (α : ℝ) :
    Lip (fun x => x - α • ∇ E x) ≤ ENNReal.ofReal (max |1 - α * ν| |1 - α * ℓ|) := by
  rw [ENNReal.ofReal, lipschitzConstant_le_iff, lipschitzOnWith_univ]
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ ((abs_nonneg _).trans (le_max_left _ _)), dist_eq_norm, dist_eq_norm,
    show x - α • ∇ E x - (y - α • ∇ E y) = (x - y) - α • (∇ E x - ∇ E y) by module]
  have hint := hE.interpolation_inequality hd hL.norm_sub_le x y
  rw [real_inner_comm] at hint
  set e := x - y
  set q := ∇ E x - ∇ E y
  set a := 1 - α * ν
  set b := 1 - α * ℓ
  set p := e - α • q
  -- The interpolation inequality says `⟪a e - p, p - b e⟫ ≥ 0`, that is
  -- `‖p - c e‖ ≤ |d| ‖e‖` with `c = (a + b)/2` and `d = (a - b)/2`.
  have hp : 0 ≤ ⟪a • e - p, p - b • e⟫ := by
    have h : ⟪a • e - p, p - b • e⟫ =
        α ^ 2 * ((ν + ℓ) * ⟪e, q⟫ - ‖q‖ ^ 2 - ν * ℓ * ‖e‖ ^ 2) := by
      simp only [p, a, b, sub_smul, one_smul, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, mul_smul, real_inner_self_eq_norm_sq,
        real_inner_comm e q, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [h]
    exact mul_nonneg (sq_nonneg α) (by linarith)
  have hsq : ‖p - ((a + b) / 2) • e‖ ^ 2 ≤ (|a - b| / 2 * ‖e‖) ^ 2 := by
    simp only [norm_sub_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, mul_pow,
      div_pow, sq_abs]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq] at hp
    rw [real_inner_comm p e] at hp
    linear_combination hp
  have hc : ‖p - ((a + b) / 2) • e‖ ≤ |a - b| / 2 * ‖e‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  have hmax : |a - b| / 2 + |(a + b) / 2| = max |a| |b| := by
    rw [abs_div, abs_two]
    rcases le_total |a| |b| with hab | hab
    · rw [max_eq_right hab]
      cases abs_cases a <;> cases abs_cases b <;> cases abs_cases (a - b) <;>
        cases abs_cases (a + b) <;> linarith
    · rw [max_eq_left hab]
      cases abs_cases a <;> cases abs_cases b <;> cases abs_cases (a - b) <;>
        cases abs_cases (a + b) <;> linarith
  calc ‖p‖ = ‖(p - ((a + b) / 2) • e) + ((a + b) / 2) • e‖ := by rw [sub_add_cancel]
    _ ≤ ‖p - ((a + b) / 2) • e‖ + |(a + b) / 2| * ‖e‖ := by
        rw [← Real.norm_eq_abs, ← norm_smul]; exact norm_add_le _ _
    _ ≤ |a - b| / 2 * ‖e‖ + |(a + b) / 2| * ‖e‖ := by gcongr
    _ = max |a| |b| * ‖e‖ := by rw [← hmax]; ring
