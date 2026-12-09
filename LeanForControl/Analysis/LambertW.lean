/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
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
  (title := "Range of the map w e^w on the principal half-line")
  (latexEnv := "lemma")
  (statement := /-- Every $y \ge -1/e$ is a value $y = w e^{w}$ for some $w \ge -1$. -/)
  (proof := /-- The map $g(w) = w e^{w}$ is continuous, $g(-1) = -1/e$ and $g(w) \ge w$ for
    $w \ge 0$, so $g(\max(y, 0)) \ge y$; the intermediate value theorem on
    $[-1, \max(y, 0)]$ gives the preimage. -/)]
theorem surjOn_mul_exp_Ici :
    SurjOn (fun w => w * exp w) (Ici (-1)) (Ici (-1 / exp 1)) := by
  intro y hy
  have hb : -1 ≤ max y 0 := le_max_of_le_right (by norm_num)
  obtain ⟨w, hw, hwy⟩ := intermediate_value_Icc hb (continuous_id.mul continuous_exp).continuousOn
    ⟨by simpa [exp_neg, neg_div] using hy, le_trans (le_max_left y 0)
      (le_mul_of_one_le_right (le_max_right y 0) (one_le_exp (le_max_right y 0)))⟩
  exact ⟨w, hw.1, hwy⟩

/-- `w ↦ w eʷ` is strictly increasing on `[-1, ∞)`. -/
@[blueprint "lem:real-strictMonoOn-mul-exp"
  (title := "The map w e^w is strictly increasing on the principal half-line")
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
  · have hexp : exp a = exp b * exp (a - b) := by rw [← exp_add]; ring_nf
    rw [hexp]
    -- `e^{a - b} > 1 + a - b`, multiplied by `a < 0`
    nlinarith [mul_lt_mul_of_neg_left (add_one_lt_exp (sub_ne_zero.2 hab.ne)) ha₀, exp_pos b,
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hab.le) (neg_le_iff_add_nonneg.1 ha)]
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

/-! ### The lower branch -/

/-- The map `w ↦ w eʷ` is strictly decreasing on `(-∞, -1]`. -/
@[blueprint "lem:real-strictAntiOn-mul-exp"
  (title := "The map w e^w is strictly decreasing on the lower half-line")
  (latexEnv := "lemma")
  (statement := /-- The map $w \mapsto w e^{w}$ is strictly decreasing on $(-\infty, -1]$. -/)
  (proof := /-- Let $a < b \le -1$ and $t = b - a > 0$.  Since $-b \ge 1$,
    $-a = -b + t \le -b\,(1 + t) < -b\, e^{t}$, using $1 + t < e^{t}$.  Multiplying by $e^{a}$
    gives $-a\, e^{a} < -b\, e^{b}$, that is, $b e^{b} < a e^{a}$. -/)]
theorem strictAntiOn_mul_exp :
    StrictAntiOn (fun w => w * exp w) (Iic (-1)) := by
  intro a _ b hb hab
  have ht := add_one_lt_exp (sub_ne_zero.mpr hab.ne')
  have hba : b * exp (b - a) < a := by nlinarith [mem_Iic.mp hb]
  calc b * exp b = b * exp (b - a) * exp a := by rw [mul_assoc, ← exp_add, sub_add_cancel]
    _ < a * exp a := mul_lt_mul_of_pos_right hba (exp_pos a)

/-- `w ↦ w eʷ` maps `(-∞, -1]` onto `[-1/e, 0)`. -/
@[blueprint "lem:real-surjOn-mul-exp-Iic"
  (title := "Range of the map w e^w on the lower half-line")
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
  by_contra! h
  have := strictAntiOn_mul_exp.antitoneOn (lambertWNegOne_le_neg_one hy.1 hy.2)
    (lambertWNegOne_le_neg_one hy'.1 hy'.2) h
  simp only [lambertWNegOne_mul_exp_self hy.1 hy.2,
    lambertWNegOne_mul_exp_self hy'.1 hy'.2] at this
  linarith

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
