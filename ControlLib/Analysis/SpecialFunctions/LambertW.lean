/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Architect

/-!
# The real branches of the Lambert `W` function

The map `w ↦ w eʷ` is strictly decreasing on `(-∞, -1]` and strictly increasing on `[-1, ∞)`,
with minimum value `-1/e` at `w = -1`.  Its two real inverses are the branches of the Lambert `W`
function:

* `Real.lambertW₀` — the *principal branch* `W₀ : [-1/e, ∞) → [-1, ∞)`, the inverse of `w ↦ w eʷ`
  on `[-1, ∞)`;
* `Real.lambertWNegOne` — the *lower branch* `W₋₁ : [-1/e, 0) → (-∞, -1]`, the inverse of
  `w ↦ w eʷ` on `(-∞, -1]`.

Both are defined for every real argument, with an unspecified value outside their domain.

## Main results

* `Real.lambertW₀_mul_exp_self`, `Real.lambertWNegOne_mul_exp_self` — the defining identity
  `W(y) e^{W(y)} = y` on the domain.
* `Real.lambertW₀_mul_exp`, `Real.lambertWNegOne_mul_exp` — `W(w eʷ) = w` on the range.
* `Real.strictMonoOn_lambertW₀`, `Real.strictAntiOn_lambertWNegOne` — monotonicity.
* `Real.log_lambertW₀` — `log W₀(y) = log y - W₀(y)`; at `y = 1`, the omega constant.
* `Real.tendsto_lambertW₀_nhdsGT_zero`, `Real.tendsto_lambertW₀_div_self_nhdsGT_zero` —
  `W₀(y) → 0` and `W₀(y) / y → 1` as `y → 0` from above.
* `Real.tendsto_lambertWNegOne_nhdsGT` — `W₋₁(y) → -1` from below as `y → -1/e` from above.
-/

@[expose] public section

open Set Filter Topology

namespace Real

/-- The **principal branch** `W₀` of the Lambert `W` function: the inverse of `w ↦ w eʷ` on
`[-1, ∞)`, defined on `[-1/e, ∞)`.  Outside that domain the value is unspecified. -/
@[blueprint "def:real-lambertW0"
  (title := "Lambert W function: principal branch")
  (statement := /-- The map $w \mapsto w e^{w}$ is a bijection from $[-1, \infty)$ onto
    $[-1/e, \infty)$.  The \emph{principal branch} of the Lambert $W$ function is its inverse,
    $W_0 : [-1/e, \infty) \to [-1, \infty)$, characterized by
    \[ W_0(y)\, e^{W_0(y)} = y, \qquad W_0(y) \ge -1. \] -/)]
noncomputable def lambertW₀ (y : ℝ) : ℝ :=
  Function.invFunOn (fun w => w * exp w) (Ici (-1)) y

/-- The **lower branch** `W₋₁` of the Lambert `W` function: the inverse of `w ↦ w eʷ` on
`(-∞, -1]`, defined on `[-1/e, 0)`.  Outside that domain the value is unspecified. -/
@[blueprint "def:real-lambertWNegOne"
  (title := "Lambert W function: lower branch")
  (statement := /-- The map $w \mapsto w e^{w}$ is a bijection from $(-\infty, -1]$ onto
    $[-1/e, 0)$.  The \emph{lower branch} of the Lambert $W$ function is its inverse,
    $W_{-1} : [-1/e, 0) \to (-\infty, -1]$, characterized by
    \[ W_{-1}(y)\, e^{W_{-1}(y)} = y, \qquad W_{-1}(y) \le -1. \] -/)]
noncomputable def lambertWNegOne (y : ℝ) : ℝ :=
  Function.invFunOn (fun w => w * exp w) (Iic (-1)) y

/-! ### The principal branch -/

/-- `w ↦ w eʷ` maps `[-1, ∞)` onto `[-1/e, ∞)`. -/
@[blueprint "lem:real-surjOn-mul-exp-Ici"
  (title := "Range of the map $w e^{w}$ on the principal half-line")
  (latexEnv := "lemma")
  (statement := /-- Every $y \ge -1/e$ is a value $y = w e^{w}$ for some $w \ge -1$. -/)
  (proof := /-- The map $g(w) = w e^{w}$ is continuous, $g(-1) = -1/e$ and $g(w) \ge w$ for
    $w \ge 0$, so $g(\max(y, 0)) \ge y$; the intermediate value theorem on
    $[-1, \max(y, 0)]$ gives the preimage. -/)]
theorem surjOn_mul_exp_Ici :
    SurjOn (fun w => w * exp w) (Ici (-1)) (Ici (-1 / exp 1)) := by
  intro y hy
  -- `y ≤ max (y, 0) ≤ g(max (y, 0))`, since `g(w) = w eʷ ≥ w` for `w ≥ 0`
  have hmem : y ∈ Icc (-1 * exp (-1)) (max y 0 * exp (max y 0)) := by
    rw [exp_neg, ← div_eq_mul_inv]
    exact ⟨hy, (le_max_left y 0).trans
      (le_mul_of_one_le_right (le_max_right y 0) (one_le_exp (le_max_right y 0)))⟩
  obtain ⟨w, hw, hwy⟩ := intermediate_value_Icc (le_max_of_le_right (by norm_num))
    (by fun_prop : Continuous fun w => w * exp w).continuousOn hmem
  exact ⟨w, hw.1, hwy⟩

/-- `w ↦ w eʷ` is strictly increasing on `[-1, ∞)`. -/
@[blueprint "lem:real-strictMonoOn-mul-exp"
  (title := "The map $w e^{w}$ is strictly increasing on the principal half-line")
  (latexEnv := "lemma")
  (statement := /-- The map $w \mapsto w e^{w}$ is strictly increasing on $[-1, \infty)$. -/)
  (proof := /-- Let $-1 \le a < b$.  If $a \ge 0$, then $a e^{a} \le a e^{b} < b e^{b}$.
    If $a < 0$, write $e^{a} = e^{b} e^{a - b}$ with $e^{a - b} > 1 + a - b$; then
    $a e^{a} < a (1 + a - b) e^{b} = b e^{b} + (a - b)(1 + a) e^{b} \le b e^{b}$. -/)]
theorem strictMonoOn_mul_exp :
    StrictMonoOn (fun w => w * exp w) (Ici (-1)) := by
  intro a ha b _ hab
  simp only
  rcases lt_or_ge a 0 with ha₀ | ha₀
  · -- `e^{a - b} > 1 + a - b`, multiplied by `a < 0`, and `(a - b)(1 + a) ≤ 0`
    calc a * exp a = a * exp (a - b) * exp b := by rw [mul_assoc, ← exp_add, sub_add_cancel]
      _ < a * (a - b + 1) * exp b := mul_lt_mul_of_pos_right
          (mul_lt_mul_of_neg_left (add_one_lt_exp (sub_ne_zero.2 hab.ne)) ha₀) (exp_pos b)
      _ = (b + (a - b) * (1 + a)) * exp b := by ring
      _ ≤ b * exp b := mul_le_mul_of_nonneg_right (add_le_of_nonpos_right
          (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hab.le) (by linarith [mem_Ici.mp ha])))
          (exp_pos b).le
  · calc a * exp a ≤ a * exp b := mul_le_mul_of_nonneg_left (exp_le_exp.2 hab.le) ha₀
      _ < b * exp b := mul_lt_mul_of_pos_right hab (exp_pos b)

/-- The principal branch inverts `w ↦ w eʷ`: `W₀(y) e^{W₀(y)} = y` for `y ≥ -1/e`. -/
@[blueprint "lem:real-lambertW0-mul-exp-self"
  (title := "Defining identity of the principal branch")
  (latexEnv := "lemma")
  (statement := /-- For $y \ge -1/e$, $W_0(y)\, e^{W_0(y)} = y$ (\cref{def:real-lambertW0}). -/)
  (proof := /-- Every $y \ge -1/e$ is a value $w e^{w}$ with $w \ge -1$
    (\cref{lem:real-surjOn-mul-exp-Ici}); $W_0(y)$ is chosen among these preimages. -/)]
theorem lambertW₀_mul_exp_self {y : ℝ}
    (hy : -1 / exp 1 ≤ y) :
    lambertW₀ y * exp (lambertW₀ y) = y :=
  Function.invFunOn_eq (surjOn_mul_exp_Ici hy)

/-- On `[0, ∞)` the principal branch inverts `w ↦ w eʷ`: `W₀(y) e^{W₀(y)} = y` for `y ≥ 0`. -/
@[blueprint "lem:real-lambertW0-mul-exp-self-of-nonneg"
  (title := "Defining identity of the principal branch on the nonnegative reals")
  (latexEnv := "lemma")
  (statement := /-- For $y \ge 0$, $W_0(y)\, e^{W_0(y)} = y$ (\cref{def:real-lambertW0}). -/)
  (proof := /-- $y \ge 0 > -1/e$; apply \cref{lem:real-lambertW0-mul-exp-self}. -/)]
theorem lambertW₀_mul_exp_self_of_nonneg {y : ℝ}
    (hy : 0 ≤ y) :
    lambertW₀ y * exp (lambertW₀ y) = y :=
  lambertW₀_mul_exp_self ((div_neg_of_neg_of_pos (by norm_num) (exp_pos 1)).le.trans hy)

/-- The principal branch takes values in `[-1, ∞)`. -/
@[blueprint "lem:real-neg-one-le-lambertW0"
  (title := "Range of the principal branch")
  (latexEnv := "lemma")
  (statement := /-- For $y \ge -1/e$, $W_0(y) \ge -1$ (\cref{def:real-lambertW0}). -/)
  (proof := /-- $W_0(y)$ is chosen among the preimages of $y$ in $[-1, \infty)$, which exist by
    \cref{lem:real-lambertW0-mul-exp-self}. -/)]
theorem neg_one_le_lambertW₀ {y : ℝ}
    (hy : -1 / exp 1 ≤ y) :
    -1 ≤ lambertW₀ y :=
  Function.invFunOn_mem (surjOn_mul_exp_Ici hy)

/-- The principal branch is nonnegative on `[0, ∞)`. -/
@[blueprint "lem:real-lambertW0-nonneg"
  (title := "The principal branch is nonnegative")
  (latexEnv := "lemma")
  (statement := /-- For $y \ge 0$, $W_0(y) \ge 0$ (\cref{def:real-lambertW0}). -/)
  (proof := /-- $W_0(y)\, e^{W_0(y)} = y \ge 0$
    (\cref{lem:real-lambertW0-mul-exp-self-of-nonneg}) and $e^{W_0(y)} > 0$. -/)]
theorem lambertW₀_nonneg {y : ℝ}
    (hy : 0 ≤ y) :
    0 ≤ lambertW₀ y :=
  nonneg_of_mul_nonneg_left ((lambertW₀_mul_exp_self_of_nonneg hy).symm ▸ hy) (exp_pos _)

/-- The principal branch is positive on `(0, ∞)`. -/
@[blueprint "lem:real-lambertW0-pos"
  (title := "The principal branch is positive")
  (latexEnv := "lemma")
  (statement := /-- For $y > 0$, $W_0(y) > 0$ (\cref{def:real-lambertW0}). -/)
  (proof := /-- $W_0(y)\, e^{W_0(y)} = y > 0$
    (\cref{lem:real-lambertW0-mul-exp-self-of-nonneg}) and $e^{W_0(y)} > 0$. -/)]
theorem lambertW₀_pos {y : ℝ}
    (hy : 0 < y) :
    0 < lambertW₀ y :=
  pos_of_mul_pos_left ((lambertW₀_mul_exp_self_of_nonneg hy.le).symm ▸ hy) (exp_pos _).le

/-- The principal branch is a left inverse of `w ↦ w eʷ` on `[-1, ∞)`: `W₀(w eʷ) = w`. -/
@[blueprint "lem:real-lambertW0-mul-exp"
  (title := "The principal branch inverts the map on its range")
  (latexEnv := "lemma")
  (statement := /-- For $w \ge -1$, $W_0(w e^{w}) = w$ (\cref{def:real-lambertW0}). -/)
  (proof := /-- The map $g(w) = w e^{w}$ is strictly increasing, hence injective, on $[-1, \infty)$
    (\cref{lem:real-strictMonoOn-mul-exp}).  $W_0(w e^{w})$ is a preimage of $w e^{w}$ in
    $[-1, \infty)$, and $w$ is the only one. -/)]
theorem lambertW₀_mul_exp {w : ℝ}
    (hw : -1 ≤ w) :
    lambertW₀ (w * exp w) = w :=
  strictMonoOn_mul_exp.injOn.leftInvOn_invFunOn hw

/-- The principal branch is strictly increasing on `[-1/e, ∞)`. -/
@[blueprint "lem:real-strictMonoOn-lambertW0"
  (title := "The principal branch is strictly increasing")
  (latexEnv := "lemma")
  (statement := /-- $W_0$ (\cref{def:real-lambertW0}) is strictly increasing on
    $[-1/e, \infty)$. -/)
  (proof := /-- It is the inverse of the strictly increasing map $w \mapsto w e^{w}$ on
    $[-1, \infty)$ (\cref{lem:real-lambertW0-mul-exp-self},
    \cref{lem:real-neg-one-le-lambertW0}): if $W_0(y) \ge W_0(y')$, applying the map gives
    $y \ge y'$. -/)]
theorem strictMonoOn_lambertW₀ :
    StrictMonoOn lambertW₀ (Ici (-1 / exp 1)) := by
  intro y hy y' hy' hlt
  refine (strictMonoOn_mul_exp.lt_iff_lt (neg_one_le_lambertW₀ hy)
    (neg_one_le_lambertW₀ hy')).1 ?_
  simpa only [lambertW₀_mul_exp_self hy, lambertW₀_mul_exp_self hy'] using hlt

/-- The logarithm of the principal branch: `log W₀(y) = log y - W₀(y)` for `y > 0`.  At `y = 1`
this says that the omega constant `Ω = W₀(1)` satisfies `log Ω + Ω = 0`. -/
@[blueprint "lem:real-log-lambertW0"
  (title := "Logarithm of the principal branch")
  (latexEnv := "lemma")
  (statement := /-- For $y > 0$, $\log W_0(y) = \log y - W_0(y)$ (\cref{def:real-lambertW0}). -/)
  (proof := /-- Take logarithms in $W_0(y)\, e^{W_0(y)} = y$
    (\cref{lem:real-lambertW0-mul-exp-self-of-nonneg}), with $W_0(y) > 0$
    (\cref{lem:real-lambertW0-pos}). -/)]
theorem log_lambertW₀ {y : ℝ}
    (hy : 0 < y) :
    log (lambertW₀ y) = log y - lambertW₀ y := by
  have h := congrArg log (lambertW₀_mul_exp_self_of_nonneg hy.le)
  rw [log_mul (lambertW₀_pos hy).ne' (exp_pos _).ne', log_exp] at h
  linarith

/-- `W₀(y) → 0` from above as `y → 0` from above. -/
@[blueprint "lem:real-tendsto-lambertW0-nhdsGT-zero"
  (title := "The principal branch at zero")
  (latexEnv := "lemma")
  (statement := /-- $W_0(y) \to 0$ from above as $y \to 0$ from above
    (\cref{def:real-lambertW0}). -/)
  (proof := /-- For $y > 0$, $0 < W_0(y)$ (\cref{lem:real-lambertW0-pos}) and
    $W_0(y) \le W_0(y)\, e^{W_0(y)} = y$ (\cref{lem:real-lambertW0-mul-exp-self-of-nonneg});
    squeeze. -/)]
theorem tendsto_lambertW₀_nhdsGT_zero :
    Tendsto lambertW₀ (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    (eventually_nhdsWithin_of_forall fun y (hy : 0 < y) => (lambertW₀_pos hy).le)
    (eventually_nhdsWithin_of_forall fun y (hy : 0 < y) => ?_),
    eventually_nhdsWithin_of_forall fun y (hy : 0 < y) => lambertW₀_pos hy⟩
  -- `W₀(y) ≤ W₀(y) e^{W₀(y)} = y`, as `e^{W₀(y)} ≥ 1`
  calc lambertW₀ y ≤ lambertW₀ y * exp (lambertW₀ y) :=
        le_mul_of_one_le_right (lambertW₀_pos hy).le (one_le_exp (lambertW₀_pos hy).le)
    _ = y := lambertW₀_mul_exp_self_of_nonneg hy.le

/-- `W₀(y) / y → 1` as `y → 0` from above: `W₀(y) ~ y` at `0`. -/
@[blueprint "lem:real-tendsto-lambertW0-div-self-nhdsGT-zero"
  (title := "The principal branch is asymptotic to the identity at zero")
  (latexEnv := "lemma")
  (statement := /-- $W_0(y)/y \to 1$ as $y \to 0$ from above (\cref{def:real-lambertW0}). -/)
  (proof := /-- For $y > 0$, $W_0(y)/y = e^{-W_0(y)}$
    (\cref{lem:real-lambertW0-mul-exp-self-of-nonneg}), and $e^{-W_0(y)} \to e^{0} = 1$ because
    $W_0(y) \to 0$ (\cref{lem:real-tendsto-lambertW0-nhdsGT-zero}). -/)]
theorem tendsto_lambertW₀_div_self_nhdsGT_zero :
    Tendsto (fun y => lambertW₀ y / y) (𝓝[>] 0) (𝓝 1) := by
  have h := (continuous_exp.tendsto _).comp
    (tendsto_nhds_of_tendsto_nhdsWithin tendsto_lambertW₀_nhdsGT_zero).neg
  rw [neg_zero, exp_zero] at h
  -- `W₀(y) / y = e^{-W₀(y)}`
  refine h.congr' (eventually_nhdsWithin_of_forall fun y (hy : 0 < y) => ?_)
  rw [Function.comp_apply, exp_neg, eq_div_iff hy.ne', inv_mul_eq_iff_eq_mul₀ (exp_pos _).ne',
    mul_comm]
  exact (lambertW₀_mul_exp_self_of_nonneg hy.le).symm

/-! ### The lower branch -/

/-- The map `w ↦ w eʷ` is strictly decreasing on `(-∞, -1]`. -/
@[blueprint "lem:real-strictAntiOn-mul-exp"
  (title := "The map $w e^{w}$ is strictly decreasing on the lower half-line")
  (latexEnv := "lemma")
  (statement := /-- The map $w \mapsto w e^{w}$ is strictly decreasing on $(-\infty, -1]$. -/)
  (proof := /-- Let $a < b \le -1$.  Write $e^{b} = e^{a} e^{b - a}$ with
    $e^{b - a} > 1 + b - a$; since $b < 0$ and $(b - a)(1 + b) \le 0$,
    $b e^{b} < b (1 + b - a) e^{a} = a e^{a} + (b - a)(1 + b) e^{a} \le a e^{a}$. -/)]
theorem strictAntiOn_mul_exp :
    StrictAntiOn (fun w => w * exp w) (Iic (-1)) := by
  intro a _ b hb hab
  -- `e^{b - a} > 1 + b - a`, multiplied by `b < 0`, and `(b - a)(1 + b) ≤ 0`
  have hb₁ : 1 + b ≤ 0 := by linarith [mem_Iic.mp hb]
  calc b * exp b = b * exp (b - a) * exp a := by rw [mul_assoc, ← exp_add, sub_add_cancel]
    _ < b * (b - a + 1) * exp a := mul_lt_mul_of_pos_right
        (mul_lt_mul_of_neg_left (add_one_lt_exp (sub_ne_zero.2 hab.ne')) (by linarith)) (exp_pos a)
    _ = (a + (b - a) * (1 + b)) * exp a := by ring
    _ ≤ a * exp a := mul_le_mul_of_nonneg_right (add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hab.le) hb₁)) (exp_pos a).le

/-- `w ↦ w eʷ` maps `(-∞, -1]` onto `[-1/e, 0)`. -/
@[blueprint "lem:real-surjOn-mul-exp-Iic"
  (title := "Range of the map $w e^{w}$ on the lower half-line")
  (latexEnv := "lemma")
  (statement := /-- Every $y$ with $-1/e \le y < 0$ is a value $y = w e^{w}$ for some
    $w \le -1$. -/)
  (proof := /-- The map $g(w) = w e^{w}$ is continuous, $g(-1) = -1/e$ and $g(w) \to 0$ as
    $w \to -\infty$, so $g(-x) \ge y$ for some $x \ge 1$; the intermediate value theorem on
    $[-x, -1]$ gives the preimage. -/)]
theorem surjOn_mul_exp_Iic :
    SurjOn (fun w => w * exp w) (Iic (-1)) (Ico (-1 / exp 1) 0) := by
  intro y ⟨hy₁, hy₂⟩
  -- `x e^{-x} → 0` as `x → ∞`
  obtain ⟨x, hx, hx₁⟩ := (((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).eventually
    (gt_mem_nhds (neg_pos.mpr hy₂))).and (eventually_ge_atTop 1)).exists
  have hmem : y ∈ Icc (-1 * exp (-1)) (-x * exp (-x)) := by
    rw [exp_neg, ← div_eq_mul_inv]
    exact ⟨hy₁, by linarith [pow_one x ▸ hx]⟩
  obtain ⟨w, hw, hwy⟩ := intermediate_value_Icc' (neg_le_neg hx₁)
    (by fun_prop : Continuous fun w => w * exp w).continuousOn hmem
  exact ⟨w, hw.2, hwy⟩

/-- The lower branch inverts `w ↦ w eʷ`: `W₋₁(y) e^{W₋₁(y)} = y` for `-1/e ≤ y < 0`. -/
@[blueprint "lem:real-lambertWNegOne-mul-exp-self"
  (title := "Defining identity of the lower branch")
  (latexEnv := "lemma")
  (statement := /-- For $-1/e \le y < 0$, $W_{-1}(y)\, e^{W_{-1}(y)} = y$
    (\cref{def:real-lambertWNegOne}). -/)
  (proof := /-- Every $y \in [-1/e, 0)$ is a value of $w \mapsto w e^{w}$ on $(-\infty, -1]$
    (\cref{lem:real-surjOn-mul-exp-Iic}); $W_{-1}(y)$ is chosen among these
    preimages. -/)]
theorem lambertWNegOne_mul_exp_self {y : ℝ}
    (hy₁ : -1 / exp 1 ≤ y)
    (hy₂ : y < 0) :
    lambertWNegOne y * exp (lambertWNegOne y) = y :=
  Function.invFunOn_eq (surjOn_mul_exp_Iic ⟨hy₁, hy₂⟩)

/-- The lower branch takes values in `(-∞, -1]`. -/
@[blueprint "lem:real-lambertWNegOne-le-neg-one"
  (title := "Range of the lower branch")
  (latexEnv := "lemma")
  (statement := /-- For $-1/e \le y < 0$, $W_{-1}(y) \le -1$
    (\cref{def:real-lambertWNegOne}). -/)
  (proof := /-- $W_{-1}(y)$ is chosen among the preimages of $y$ in $(-\infty, -1]$, which exist
    by \cref{lem:real-surjOn-mul-exp-Iic}. -/)]
theorem lambertWNegOne_le_neg_one {y : ℝ}
    (hy₁ : -1 / exp 1 ≤ y)
    (hy₂ : y < 0) :
    lambertWNegOne y ≤ -1 :=
  Function.invFunOn_mem (surjOn_mul_exp_Iic ⟨hy₁, hy₂⟩)

/-- Off the branch point the lower branch lies strictly below `-1`: `W₋₁(y) < -1` for
`-1/e < y < 0`. -/
@[blueprint "lem:real-lambertWNegOne-lt-neg-one"
  (title := "The lower branch off the branch point")
  (latexEnv := "lemma")
  (statement := /-- For $-1/e < y < 0$, $W_{-1}(y) < -1$ (\cref{def:real-lambertWNegOne}). -/)
  (proof := /-- $W_{-1}(y) \le -1$ (\cref{lem:real-lambertWNegOne-le-neg-one}), and
    $W_{-1}(y) = -1$ would give $y = (-1) e^{-1} = -1/e$
    (\cref{lem:real-lambertWNegOne-mul-exp-self}). -/)]
theorem lambertWNegOne_lt_neg_one {y : ℝ}
    (hy₁ : -1 / exp 1 < y)
    (hy₂ : y < 0) :
    lambertWNegOne y < -1 := by
  refine (lambertWNegOne_le_neg_one hy₁.le hy₂).lt_of_ne fun h => hy₁.ne ?_
  rw [← lambertWNegOne_mul_exp_self hy₁.le hy₂, h, exp_neg, ← div_eq_mul_inv]

/-- The lower branch is a left inverse of `w ↦ w eʷ` on `(-∞, -1]`: `W₋₁(w eʷ) = w`. -/
@[blueprint "lem:real-lambertWNegOne-mul-exp"
  (title := "The lower branch inverts the map on its range")
  (latexEnv := "lemma")
  (statement := /-- For $w \le -1$, $W_{-1}(w e^{w}) = w$ (\cref{def:real-lambertWNegOne}). -/)
  (proof := /-- The map $g(w) = w e^{w}$ is strictly decreasing, hence injective, on
    $(-\infty, -1]$ (\cref{lem:real-strictAntiOn-mul-exp}).  $W_{-1}(w e^{w})$ is chosen among the
    preimages of $w e^{w}$ in $(-\infty, -1]$, and $w$ is the only one. -/)]
theorem lambertWNegOne_mul_exp {w : ℝ}
    (hw : w ≤ -1) :
    lambertWNegOne (w * exp w) = w :=
  strictAntiOn_mul_exp.injOn.leftInvOn_invFunOn hw

/-- The lower branch is strictly decreasing on `[-1/e, 0)`. -/
@[blueprint "lem:real-strictAntiOn-lambertWNegOne"
  (title := "The lower branch is strictly decreasing")
  (latexEnv := "lemma")
  (statement := /-- $W_{-1}$ (\cref{def:real-lambertWNegOne}) is strictly decreasing on
    $[-1/e, 0)$. -/)
  (proof := /-- It is the inverse of the strictly decreasing map $w \mapsto w e^{w}$ on
    $(-\infty, -1]$ (\cref{lem:real-strictAntiOn-mul-exp},
    \cref{lem:real-lambertWNegOne-mul-exp-self}, \cref{lem:real-lambertWNegOne-le-neg-one}): if
    $W_{-1}(y) \le W_{-1}(y')$, applying the map gives $y \ge y'$. -/)]
theorem strictAntiOn_lambertWNegOne :
    StrictAntiOn lambertWNegOne (Ico (-1 / exp 1) 0) := by
  intro y hy y' hy' hlt
  refine (strictAntiOn_mul_exp.lt_iff_gt (lambertWNegOne_le_neg_one hy.1 hy.2)
    (lambertWNegOne_le_neg_one hy'.1 hy'.2)).1 ?_
  simpa only [lambertWNegOne_mul_exp_self hy.1 hy.2, lambertWNegOne_mul_exp_self hy'.1 hy'.2]
    using hlt

/-- `W₋₁(y) → -1` from below as `y → -1/e` from above. -/
@[blueprint "lem:real-tendsto-lambertWNegOne-nhdsGT"
  (title := "The lower branch at the branch point")
  (latexEnv := "lemma")
  (statement := /-- $W_{-1}(y) \to -1$ from below as $y \to -1/e$ from above
    (\cref{def:real-lambertWNegOne}). -/)
  (proof := /-- $W_{-1}(-1/e) = -1$ by \cref{lem:real-lambertWNegOne-mul-exp} at $w = -1$, and
    $W_{-1}(y) < -1$ for $-1/e < y < 0$ by \cref{lem:real-strictAntiOn-lambertWNegOne}.  Given
    $b < -1$, put $y_b = b e^{b}$, so that $-1/e < y_b < 0$
    (\cref{lem:real-strictAntiOn-mul-exp}); for $-1/e < y < y_b$,
    \cref{lem:real-strictAntiOn-lambertWNegOne} and \cref{lem:real-lambertWNegOne-mul-exp} give
    $W_{-1}(y) > W_{-1}(y_b) = b$. -/)]
theorem tendsto_lambertWNegOne_nhdsGT :
    Tendsto lambertWNegOne (𝓝[>] (-1 / exp 1)) (𝓝[<] (-1)) := by
  have he : -1 * exp (-1) = -1 / exp 1 := by rw [exp_neg, div_eq_mul_inv]
  have hneg : -1 / exp 1 < 0 := div_neg_of_neg_of_pos (by norm_num) (exp_pos 1)
  -- `-1 / e` lies in the domain, with `W₋₁(-1/e) = -1`
  have h₀ : -1 / exp 1 ∈ Ico (-1 / exp 1) 0 := ⟨le_rfl, hneg⟩
  have hW₀ : lambertWNegOne (-1 / exp 1) = -1 := he ▸ lambertWNegOne_mul_exp le_rfl
  have hlt : ∀ᶠ y in 𝓝[>] (-1 / exp 1), lambertWNegOne y < -1 := by
    filter_upwards [Ioo_mem_nhdsGT hneg] with y hy
    exact hW₀ ▸ strictAntiOn_lambertWNegOne h₀ ⟨hy.1.le, hy.2⟩ hy.1
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩, hlt⟩
  · have hyb : -1 / exp 1 < b * exp b := he ▸ strictAntiOn_mul_exp hb.le le_rfl hb
    have hyb₀ : b * exp b < 0 := mul_neg_of_neg_of_pos (by linarith) (exp_pos b)
    filter_upwards [Ioo_mem_nhdsGT hyb] with y hy
    exact lambertWNegOne_mul_exp hb.le ▸
      strictAntiOn_lambertWNegOne ⟨hy.1.le, hy.2.trans hyb₀⟩ ⟨hyb.le, hyb₀⟩ hy.2
  · exact hlt.mono fun y hy => hy.trans hb

end Real
