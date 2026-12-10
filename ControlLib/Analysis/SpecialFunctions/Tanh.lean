/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Architect

import ControlLib.Analysis.FrechetDerivative
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The hyperbolic tangent

Facts about `Real.tanh` that Mathlib does not have: its derivative `1 - tanh²`, monotonicity
and continuity, its sign and its comparison with the identity, and its expansion
`tanh x = x - x³/3 + O(x⁵)` near `0`.

## Main results

* `Real.hasDerivAt_tanh` — `tanh' = 1 - tanh²`.
* `Real.hasDerivAt_log_cosh` — `(log cosh)' = tanh`.
* `Real.tanh_strictMono`, `Real.continuous_tanh`, `Real.lipschitzWith_tanh` — `tanh` is strictly
  increasing, continuous and `1`-Lipschitz.
* `Real.tanh_pos`, `Real.tanh_nonneg`, `Real.abs_tanh`, `Real.mul_tanh_pos`,
  `Real.mul_tanh_nonneg` — `tanh` is odd and has the sign of its argument.
* `Real.abs_tanh_le_abs`, `Real.abs_tanh_lt_abs`, `Real.tanh_le_self` — `|tanh x| ≤ |x|`, strictly
  for `x ≠ 0`.
* `Real.tanh_sq_le_tanh_sq_of_abs_le`, `Real.one_sub_tanh_sq_mul_sq_le` — on `[-δ, δ]`, `tanh` is
  strongly monotone with constant `1 - tanh² δ`.
* `Real.tanh_bound` — `|tanh x - (x - x³/3)| ≤ 2 |x|⁵`.
-/

@[expose] public section

open Real

/-- The hyperbolic tangent is strictly increasing. -/
@[blueprint "lem:real-tanh-strictMono"
  (title := "The hyperbolic tangent is strictly increasing")
  (latexEnv := "lemma")
  (statement := /-- $\tanh : \mathbb{R} \to \mathbb{R}$ is strictly increasing. -/)
  (proof := /-- For $x < y$, with $\tanh = \sinh / \cosh$ and $\cosh > 0$, cross-multiplying
    turns $\tanh x < \tanh y$ into $\sinh x \cosh y < \sinh y \cosh x$, that is,
    $\sinh(y - x) > 0$. -/)]
theorem Real.tanh_strictMono : StrictMono tanh := by
  intro x y hxy
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, div_lt_div_iff₀ (cosh_pos x) (cosh_pos y)]
  have h := sinh_sub y x
  have : 0 < sinh (y - x) := sinh_pos_iff.2 (by linarith)
  linarith

/-- **The derivative of the hyperbolic tangent**: `tanh' = 1 - tanh²`. -/
@[blueprint "lem:real-hasDerivAt-tanh"
  (title := "Derivative of the hyperbolic tangent")
  (latexEnv := "lemma")
  (statement := /-- At every $x \in \mathbb{R}$, $\tanh$ has derivative $1 - \tanh^2 x$. -/)
  (proof := /-- With $\tanh = \sinh / \cosh$, the quotient rule gives
    $(\cosh^2 x - \sinh^2 x) / \cosh^2 x = 1 - \tanh^2 x$. -/)]
theorem Real.hasDerivAt_tanh (x : ℝ) : HasDerivAt tanh (1 - tanh x ^ 2) x := by
  have h := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne'
  rw [show sinh / cosh = tanh from funext fun y => (tanh_eq_sinh_div_cosh y).symm] at h
  convert h using 1
  rw [tanh_eq_sinh_div_cosh]
  field_simp [(cosh_pos x).ne']

/-- **The derivative of `log cosh`** is `tanh`. -/
@[blueprint "lem:real-hasDerivAt-log-cosh"
  (title := "Derivative of the logarithm of the hyperbolic cosine")
  (latexEnv := "lemma")
  (statement := /-- At every $x \in \mathbb{R}$, $x \mapsto \log \cosh x$ has derivative
    $\tanh x$. -/)
  (proof := /-- $\cosh > 0$ and $\cosh' = \sinh$, so by the chain rule the derivative is
    $\sinh x / \cosh x = \tanh x$. -/)]
theorem Real.hasDerivAt_log_cosh (x : ℝ) : HasDerivAt (fun x => log (cosh x)) (tanh x) x := by
  rw [tanh_eq_sinh_div_cosh]
  exact (hasDerivAt_cosh x).log (cosh_pos x).ne'

/-- The hyperbolic tangent is continuous. -/
@[blueprint "lem:real-continuous-tanh"
  (title := "The hyperbolic tangent is continuous")
  (latexEnv := "lemma")
  (statement := /-- $\tanh : \mathbb{R} \to \mathbb{R}$ is continuous. -/)
  (proof := /-- It is differentiable at every point. -/), continuity, fun_prop]
theorem Real.continuous_tanh : Continuous tanh :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_tanh x).continuousAt

/-- The hyperbolic tangent is `1`-Lipschitz. -/
@[blueprint "lem:real-lipschitzWith-tanh"
  (title := "The hyperbolic tangent is 1-Lipschitz")
  (latexEnv := "lemma")
  (statement := /-- $|\tanh x - \tanh y| \le |x - y|$ for all $x, y \in \mathbb{R}$. -/)
  (proof := /-- The derivative $1 - \tanh^2$ lies in $(0, 1]$, so the mean value inequality
    applies. -/)]
theorem Real.lipschitzWith_tanh : LipschitzWith 1 tanh :=
  lipschitzWith_of_nnNorm_deriv_le (fun x => (hasDerivAt_tanh x).differentiableAt) fun x => by
    rw [(hasDerivAt_tanh x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      NNReal.coe_one, abs_le]
    constructor <;> nlinarith [tanh_sq_lt_one x, sq_nonneg (tanh x)]

/-- `tanh x > 0` for `x > 0`. -/
@[blueprint "lem:real-tanh-pos"
  (title := "Positivity of the hyperbolic tangent")
  (latexEnv := "lemma")
  (statement := /-- $\tanh x > 0$ for $x > 0$. -/)
  (proof := /-- $\tanh$ is strictly increasing and $\tanh 0 = 0$. -/)]
theorem Real.tanh_pos {x : ℝ} (hx : 0 < x) : 0 < tanh x := by
  simpa using tanh_strictMono hx

/-- `tanh x ≥ 0` for `x ≥ 0`. -/
@[blueprint "lem:real-tanh-nonneg"
  (title := "Nonnegativity of the hyperbolic tangent")
  (latexEnv := "lemma")
  (statement := /-- $\tanh x \ge 0$ for $x \ge 0$. -/)
  (proof := /-- $\tanh$ is increasing and $\tanh 0 = 0$. -/)]
theorem Real.tanh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ tanh x := by
  simpa using tanh_strictMono.monotone hx

/-- `|tanh x| = tanh |x|`. -/
@[blueprint "lem:real-abs-tanh"
  (title := "Absolute value of the hyperbolic tangent")
  (latexEnv := "lemma")
  (statement := /-- $|\tanh x| = \tanh |x|$ for all $x \in \mathbb{R}$. -/)
  (proof := /-- $\tanh$ is odd and has the sign of its argument. -/)]
theorem Real.abs_tanh (x : ℝ) : |tanh x| = tanh |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (tanh_nonneg h)]
  · rw [abs_of_nonpos h, tanh_neg, abs_of_nonpos (by simpa using tanh_strictMono.monotone h)]

/-- `x tanh x > 0` for `x ≠ 0`. -/
@[blueprint "lem:real-mul-tanh-pos"
  (title := "Positivity of x tanh x")
  (latexEnv := "lemma")
  (statement := /-- $x \tanh x > 0$ for $x \ne 0$. -/)
  (proof := /-- $\tanh x$ has the sign of $x$. -/)]
theorem Real.mul_tanh_pos {x : ℝ} (hx : x ≠ 0) : 0 < x * tanh x := by
  rcases hx.lt_or_gt with h | h
  · exact mul_pos_of_neg_of_neg h (by simpa using tanh_strictMono h)
  · exact mul_pos h (tanh_pos h)

/-- `x tanh x ≥ 0`. -/
@[blueprint "lem:real-mul-tanh-nonneg"
  (title := "Nonnegativity of x tanh x")
  (latexEnv := "lemma")
  (statement := /-- $x \tanh x \ge 0$ for all $x \in \mathbb{R}$. -/)
  (proof := /-- It vanishes at $x = 0$ and is positive elsewhere. -/)]
theorem Real.mul_tanh_nonneg (x : ℝ) : 0 ≤ x * tanh x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (mul_tanh_pos hx).le

/-- `|tanh x| ≤ |x|`. -/
@[blueprint "lem:real-abs-tanh-le-abs"
  (title := "The hyperbolic tangent is below the identity")
  (latexEnv := "lemma")
  (statement := /-- $|\tanh x| \le |x|$ for all $x \in \mathbb{R}$. -/)
  (proof := /-- $\tanh$ is $1$-Lipschitz and $\tanh 0 = 0$. -/)]
theorem Real.abs_tanh_le_abs (x : ℝ) : |tanh x| ≤ |x| := by
  simpa using lipschitzWith_tanh.dist_le_mul x 0

/-- `tanh x ≤ x` for `x ≥ 0`. -/
@[blueprint "lem:real-tanh-le-self"
  (title := "The hyperbolic tangent is below the identity on the half-line")
  (latexEnv := "lemma")
  (statement := /-- $\tanh x \le x$ for $x \ge 0$. -/)
  (proof := /-- $\tanh x \le |\tanh x| \le |x| = x$. -/)]
theorem Real.tanh_le_self {x : ℝ} (hx : 0 ≤ x) : tanh x ≤ x :=
  (le_abs_self _).trans ((abs_tanh_le_abs x).trans_eq (abs_of_nonneg hx))

/-- `|tanh x| < |x|` for `x ≠ 0`. -/
@[blueprint "lem:real-abs-tanh-lt-abs"
  (title := "The hyperbolic tangent is strictly below the identity")
  (latexEnv := "lemma")
  (statement := /-- $|\tanh x| < |x|$ for $x \ne 0$. -/)
  (proof := /-- $|\tanh x| = \tanh |x|$, and $s \mapsto s - \tanh s$ is strictly increasing on
    $[0, \infty)$, with derivative $\tanh^2 s > 0$ for $s > 0$, and vanishes at $0$. -/)]
theorem Real.abs_tanh_lt_abs {x : ℝ} (hx : x ≠ 0) : |tanh x| < |x| := by
  have hmono : StrictMonoOn (fun s => s - tanh s) (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (continuous_id.sub continuous_tanh).continuousOn
      fun s hs => by
        rw [interior_Ici, Set.mem_Ioi] at hs
        rw [show deriv (fun s => s - tanh s) s = 1 - (1 - tanh s ^ 2) from
          ((hasDerivAt_id' s).sub (hasDerivAt_tanh s)).deriv, sub_sub_cancel]
        exact pow_pos (tanh_pos hs) 2
  rw [abs_tanh]
  simpa using hmono (le_refl (0 : ℝ)) (abs_nonneg x) (abs_pos.2 hx)

/-- `tanh² x ≤ tanh² r` when `|x| ≤ r`. -/
@[blueprint "lem:real-tanh-sq-le-tanh-sq-of-abs-le"
  (title := "Monotonicity of the squared hyperbolic tangent")
  (latexEnv := "lemma")
  (statement := /-- If $|x| \le r$, then $\tanh^2 x \le \tanh^2 r$. -/)
  (proof := /-- $\tanh^2 x = \tanh^2 |x|$, and $\tanh$ is nonnegative and increasing on
    $[0, \infty)$. -/)]
theorem Real.tanh_sq_le_tanh_sq_of_abs_le {x r : ℝ} (h : |x| ≤ r) : tanh x ^ 2 ≤ tanh r ^ 2 := by
  rw [← sq_abs (tanh x), abs_tanh]
  exact pow_le_pow_left₀ (tanh_nonneg (abs_nonneg x)) (tanh_strictMono.monotone h) 2

/-- **Strong monotonicity of `tanh` on `[-δ, δ]`**, with constant `1 - tanh² δ`:
`(1 - tanh² δ) (x - y)² ≤ (x - y) (tanh x - tanh y)`. -/
@[blueprint "lem:real-one-sub-tanh-sq-mul-sq-le"
  (title := "Strong monotonicity of the hyperbolic tangent on an interval")
  (latexEnv := "lemma")
  (statement := /-- If $|x| \le \delta$ and $|y| \le \delta$, then
    $(1 - \tanh^2 \delta)(x - y)^2 \le (x - y)(\tanh x - \tanh y)$. -/)
  (proof := /-- On $[-\delta, \delta]$ the derivative $1 - \tanh^2$ is at least
    $1 - \tanh^2 \delta$; apply the mean value theorem between $x$ and $y$. -/)]
theorem Real.one_sub_tanh_sq_mul_sq_le {x y δ : ℝ} (hx : |x| ≤ δ) (hy : |y| ≤ δ) :
    (1 - tanh δ ^ 2) * (x - y) ^ 2 ≤ (x - y) * (tanh x - tanh y) := by
  -- the mean value theorem on `[-δ, δ]`, where `tanh' = 1 - tanh² ≥ 1 - tanh² δ`
  have hmvt := (convex_Icc (-δ) δ).mul_sub_le_image_sub_of_le_deriv (f := tanh)
    (fun s _ => (hasDerivAt_tanh s).continuousAt.continuousWithinAt)
    (fun s _ => (hasDerivAt_tanh s).differentiableAt.differentiableWithinAt)
    (C := 1 - tanh δ ^ 2) fun s hs => by
      rw [interior_Icc] at hs
      rw [(hasDerivAt_tanh s).deriv]
      linarith [tanh_sq_le_tanh_sq_of_abs_le (abs_le.2 ⟨hs.1.le, hs.2.le⟩)]
  have hx' := abs_le.1 hx
  have hy' := abs_le.1 hy
  rcases le_total y x with h | h
  · nlinarith [hmvt y ⟨hy'.1, hy'.2⟩ x ⟨hx'.1, hx'.2⟩ h, sub_nonneg.2 h]
  · nlinarith [hmvt x ⟨hx'.1, hx'.2⟩ y ⟨hy'.1, hy'.2⟩ h, sub_nonneg.2 h]

/-- **The cubic expansion of `tanh`**: `|tanh x - (x - x³/3)| ≤ 2 |x|⁵`. -/
@[blueprint "lem:real-tanh-bound"
  (title := "Cubic expansion of the hyperbolic tangent")
  (latexEnv := "lemma")
  (statement := /-- $|\tanh x - (x - x^3/3)| \le 2 |x|^5$ for all $x \in \mathbb{R}$. -/)
  (proof := /-- The function $s - \tanh s$ vanishes at $0$ and has derivative
    $\tanh^2 s \le s^2$, so $|s - \tanh s| \le |s|^3$.  The function
    $\tanh s - (s - s^3/3)$ vanishes at $0$ and has derivative
    $s^2 - \tanh^2 s = (s - \tanh s)(s + \tanh s)$, of absolute value at most
    $|s|^3 \cdot 2|s|$; integrate this bound. -/)]
theorem Real.tanh_bound (x : ℝ) : |tanh x - (x - x ^ 3 / 3)| ≤ 2 * |x| ^ 5 := by
  -- `|u - tanh u| ≤ |u|³`, since its derivative is `tanh² u ≤ u²`
  have hsub (u : ℝ) : |u - tanh u| ≤ 1 * |u| ^ 3 :=
    abs_le_mul_abs_pow_of_hasDerivAt (f := fun u => u - tanh u)
      (f' := fun u => tanh u ^ 2) zero_le_one (by simp)
      (fun u => ((hasDerivAt_id' u).sub (hasDerivAt_tanh u)).congr_deriv (by ring))
      (fun u => by
        rw [abs_of_nonneg (sq_nonneg _), one_mul, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_tanh_le_abs u) 2) u
  refine abs_le_mul_abs_pow_of_hasDerivAt (f := fun x => tanh x - (x - x ^ 3 / 3))
    (k := 4) (f' := fun u => u ^ 2 - tanh u ^ 2) zero_le_two (by simp)
    (fun u => ?_) (fun u => ?_) x
  · refine ((hasDerivAt_tanh u).sub ((hasDerivAt_id' u).sub
      ((hasDerivAt_pow 3 u).div_const 3))).congr_deriv ?_
    push_cast
    ring
  · rw [show u ^ 2 - tanh u ^ 2 = (u - tanh u) * (u + tanh u) by ring, abs_mul]
    calc |u - tanh u| * |u + tanh u| ≤ (1 * |u| ^ 3) * (2 * |u|) := by
          gcongr
          · exact hsub u
          · linarith [abs_add_le u (tanh u), abs_tanh_le_abs u]
      _ = 2 * |u| ^ 4 := by ring
