/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Architect

/-!
# The exponential function

Facts about `Real.exp` that Mathlib does not have: the decay of an exponential envelope
`K e^{-γ (t - t₀)}` at infinity, and the comparison `s / (1 + s) ≤ 1 - e^{-s}`.

## Main results

* `Real.tendsto_const_mul_exp_neg` — `K e^{-γ (t - t₀)} → 0` as `t → ∞`, for `γ > 0`.
* `Real.tendsto_const_mul_exp_neg_nhdsGT` — `K e^{-γ t} → 0` from above, for `K, γ > 0`.
* `Real.div_one_add_le_one_sub_exp_neg` — `s / (1 + s) ≤ 1 - e^{-s}` for `s ≥ 0`.
-/

@[expose] public section

open Filter Topology

namespace Real

/-- The decay envelope `t ↦ K e^{-γ (t - t₀)}` vanishes at infinity, for `γ > 0`.

Nothing but `Real.tendsto_exp_atBot` composed with the affine map `t ↦ -γ (t - t₀)`, which
tends to `atBot` because `-γ < 0`. -/
@[blueprint "lem:tendsto-const-mul-exp-neg"
  (title := "The decay envelope vanishes")
  (latexEnv := "lemma")
  (statement := /-- For $\gamma > 0$ and any constants $K, t_{0}$,
    \[
      \lim_{t \to \infty} K\,e^{-\gamma(t - t_{0})} = 0.
    \] -/)
  (proof := /-- The affine map $t \mapsto -\gamma(t - t_{0})$ tends to $-\infty$ because
    $-\gamma < 0$; compose with $\exp$ and scale by $K$. -/)]
lemma tendsto_const_mul_exp_neg (K t₀ : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => K * Real.exp (-γ * (t - t₀))) atTop (𝓝 0) := by
  have haff : Tendsto (fun t : ℝ => -γ * (t - t₀)) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (by linarith)
      (by simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-t₀) tendsto_id)
  simpa using (Real.tendsto_exp_atBot.comp haff).const_mul K

/-- For `K, γ > 0`, the envelope `K e^{-γ t}` tends to `0` from above as `t → ∞`. -/
@[blueprint "lem:real-tendsto-const-mul-exp-neg-nhdsGT"
  (title := "A positive decay envelope vanishes from above")
  (latexEnv := "lemma")
  (statement := /-- For $K > 0$ and $\gamma > 0$, $K e^{-\gamma t} \to 0$ from above as
    $t \to \infty$. -/)
  (proof := /-- The envelope tends to $0$ (\cref{lem:tendsto-const-mul-exp-neg} with
    $t_{0} = 0$), and it is positive. -/)]
theorem tendsto_const_mul_exp_neg_nhdsGT {K γ : ℝ}
    (hK : 0 < K)
    (hγ : 0 < γ) :
    Tendsto (fun t => K * exp (-γ * t)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_const_mul_exp_neg K 0 hγ,
    Eventually.of_forall fun _ => mul_pos hK (exp_pos _)⟩

/-- `s / (1 + s) ≤ 1 - e^{-s}` for `s ≥ 0`, from `1 + s ≤ eˢ`. -/
@[blueprint "lem:real-div-one-add-le-one-sub-exp-neg"
  (title := "A lower bound for one minus a decaying exponential")
  (latexEnv := "lemma")
  (statement := /-- For $s \ge 0$, $\dfrac{s}{1 + s} \le 1 - e^{-s}$. -/)
  (proof := /-- $1 + s \le e^{s}$, so $e^{-s} \le 1/(1 + s)$, and
    $s/(1 + s) = 1 - 1/(1 + s)$. -/)]
theorem div_one_add_le_one_sub_exp_neg {s : ℝ}
    (hs : 0 ≤ s) :
    s / (1 + s) ≤ 1 - exp (-s) := by
  have h : exp (-s) ≤ 1 / (1 + s) := by
    rw [exp_neg, one_div]
    exact inv_anti₀ (by linarith) (by linarith [add_one_le_exp s])
  calc s / (1 + s) = 1 - 1 / (1 + s) := by field_simp; ring
    _ ≤ 1 - exp (-s) := by linarith

end Real
