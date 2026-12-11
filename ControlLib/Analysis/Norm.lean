/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Normed.Module.Convex
public import Architect

/-!
# Norm inequalities

Elementary inequalities for norms that the stability proofs use repeatedly, the right
derivative of a norm along a line, and the right derivative of `h ↦ |1 + h k|` at `0`.
-/

@[expose] public section

/-- **Squared norms differ by at most `(‖a‖ + ‖b‖) ‖a - b‖`**: a difference of squares and the
reverse triangle inequality. -/
@[blueprint "lem:abs-norm-sq-sub-norm-sq-le"
  (title := "Difference of squared norms")
  (latexEnv := "lemma")
  (statement := /-- In a seminormed group,
    $\bigl|\|a\|^2 - \|b\|^2\bigr| \le (\|a\| + \|b\|)\,\|a - b\|$. -/)
  (proof := /-- $\|a\|^2 - \|b\|^2 = (\|a\| + \|b\|)(\|a\| - \|b\|)$, and
    $\bigl|\|a\| - \|b\|\bigr| \le \|a - b\|$. -/)]
theorem abs_norm_sq_sub_norm_sq_le {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ (‖a‖ + ‖b‖) * ‖a - b‖ := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le a b) (by positivity)

/-- **The norm of a pair is at most the sum of the norms of its components**: the product norm is
the maximum, which is at most the sum. -/
@[blueprint "lem:prod-norm-le-norm-fst-add-norm-snd"
  (title := "Norm of a pair")
  (latexEnv := "lemma")
  (statement := /-- For $p = (p_1, p_2)$ in a product of seminormed groups, with the max norm,
    $\|p\| \le \|p_1\| + \|p_2\|$. -/)
  (proof := /-- $\|p\| = \max\{\|p_1\|, \|p_2\|\}$, and the maximum of two nonnegative numbers
    is at most their sum. -/)]
theorem Prod.norm_le_norm_fst_add_norm_snd {E₁ E₂ : Type*} [SeminormedAddGroup E₁]
    [SeminormedAddGroup E₂] (p : E₁ × E₂) : ‖p‖ ≤ ‖p.1‖ + ‖p.2‖ := by
  rw [Prod.norm_def]
  exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)

section RightDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma convexOn_norm_add_smul (x y : E) :
    ConvexOn ℝ Set.univ (fun h : ℝ => ‖y + h • x‖) := by
  simpa [Function.comp_def, AffineMap.lineMap_apply, add_comm] using
    (convexOn_univ_norm (E := E)).comp_affineMap (AffineMap.lineMap y (y + x))

/-- **The norm has a right derivative in every direction**: `h ↦ ‖y + h x‖` is convex. -/
@[blueprint "lem:hasDerivWithinAt-norm-add-smul"
  (title := "Right derivative of a norm along a line")
  (latexEnv := "lemma")
  (statement := /-- In a real normed space, $h \mapsto \|y + h x\|$ has a right derivative at
    $h = 0$, for all $x, y$. -/)
  (proof := /-- The function is convex, and a convex function on $\mathbb{R}$ has a right
    derivative at every point. -/)]
theorem hasDerivWithinAt_norm_add_smul (x y : E) :
    HasDerivWithinAt (fun h : ℝ => ‖y + h • x‖)
      (derivWithin (fun h : ℝ => ‖y + h • x‖) (Set.Ioi 0) 0) (Set.Ioi 0) 0 :=
  (convexOn_norm_add_smul x y).hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)

/-- **The right derivative of a norm along a line is at most every forward difference
quotient**: `h ↦ ‖y + h x‖` is convex. -/
@[blueprint "lem:derivWithin-norm-add-smul-le"
  (title := "Right derivative of a norm below its difference quotients")
  (latexEnv := "lemma")
  (statement := /-- In a real normed space, for all $x, y$ and $h > 0$, the right derivative of
    $s \mapsto \|y + s x\|$ at $0$ is at most $(\|y + h x\| - \|y\|)/h$. -/)
  (proof := /-- The function is convex, and the slopes of a convex function are nondecreasing.
    -/)]
theorem derivWithin_norm_add_smul_le (x y : E) {h : ℝ} (hh : 0 < h) :
    derivWithin (fun h : ℝ => ‖y + h • x‖) (Set.Ioi 0) 0 ≤ (‖y + h • x‖ - ‖y‖) / h := by
  simpa [slope_def_field] using
    (convexOn_norm_add_smul x y).rightDeriv_le_slope_of_mem_interior (by simp) (Set.mem_univ h) hh

open Filter Topology in
/-- The right derivative of `h ↦ |1 + h k|` at `0` is `k`. -/
@[blueprint "lem:derivWithin-abs-one-add-mul"
  (title := "Right derivative of the absolute value of an affine function")
  (latexEnv := "lemma")
  (statement := /-- For $k \in \mathbb{R}$, the right derivative of $h \mapsto |1 + h k|$ at
    $h = 0$ is $k$. -/)
  (proof := /-- Near $h = 0$ the number $1 + h k$ is positive, so $|1 + h k| = 1 + h k$, whose
    derivative is $k$. -/)]
theorem derivWithin_abs_one_add_mul
    (k : ℝ) :
    derivWithin (fun h : ℝ ↦ |1 + h * k|) (Set.Ioi 0) 0 = k := by
  have hd : HasDerivAt (fun h : ℝ ↦ 1 + h * k) k 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const k).const_add 1
  have hev : (fun h : ℝ ↦ |1 + h * k|) =ᶠ[𝓝 0] fun h ↦ 1 + h * k := by
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 + 0 * k))]
      with h hh using abs_of_pos hh
  exact (hd.congr_of_eventuallyEq hev).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)

end RightDeriv
