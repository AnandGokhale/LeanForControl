/-
Copyright (c) 2026 Niclas Schwalbe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Niclas Schwalbe
-/
module

public import ControlLib.LinearSystems.FrequencyDomain.StateSpace
public import ControlLib.LinearSystems.FrequencyDomain.Margins
public import Architect

/-!
# Verified Nyquist Criterion Examples

This file provides concrete transfer-function and `ContinuousLTI` state-space examples
certifying closed-loop Hurwitz stability, exact Nyquist encirclement counts, and
closed-loop exponential state decay.

Reference: Åström & Murray, *Feedback Systems: An Introduction for Scientists and Engineers*,
Chapter 10; Zhou, Doyle & Glover, *Robust and Optimal Control*, Chapter 3.
-/

@[expose] public section

namespace LinearSystems.FrequencyDomain

open Complex Matrix Polynomial

/-! ### Example 1: Open-Loop Stable First-Order Plant `L(s) = K / (s + 1)`, `K > -1` -/

private lemma exampleFirstOrder_proper (K : ℝ) :
    IsProperNonDegenerate (C (K : ℂ)) (X + C (1 : ℂ)) := by
  refine strictlyProper_implies_properNonDegenerate (Polynomial.X_add_C_ne_zero 1) ?_
  rw [Polynomial.natDegree_C, Polynomial.natDegree_X_add_C]
  exact zero_lt_one

private lemma exampleFirstOrder_openLoop_hurwitz : IsHurwitzPoly (X + C (1 : ℂ)) := by
  refine ⟨Polynomial.X_add_C_ne_zero 1, fun z hz => ?_⟩
  have h0 : z + 1 = 0 := by simpa [Polynomial.IsRoot] using hz
  have hz1 : z = -1 := eq_neg_of_add_eq_zero_left h0
  simp [hz1]

private lemma exampleFirstOrder_closedLoop_noImag (K : ℝ) (hK : -1 < K) :
    NoImagAxisRoots (X + C (1 : ℂ) + C (K : ℂ)) := by
  intro ω h0
  have hre : ((I * (ω : ℂ) + 1) + (K : ℂ)).re = 0 := by
    have := congr_arg Complex.re h0
    simpa using this
  simp only [add_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero,
    sub_self, zero_add, one_re] at hre
  linarith

private lemma exampleFirstOrder_closedLoop_hurwitz (K : ℝ) (hK : -1 < K) :
    IsHurwitzPoly (X + C (1 : ℂ) + C (K : ℂ)) := by
  have heq : X + C (1 : ℂ) + C (K : ℂ) = X + C ((1 + K : ℝ) : ℂ) := by
    rw [add_assoc, ← C_add]
    push_cast
    rfl
  rw [heq]
  refine ⟨Polynomial.X_add_C_ne_zero _, fun z hz => ?_⟩
  have h0 : z + ((1 + K : ℝ) : ℂ) = 0 := by simpa [Polynomial.IsRoot] using hz
  have hz1 : z = -((1 + K : ℝ) : ℂ) := eq_neg_of_add_eq_zero_left h0
  simp only [hz1, neg_re, ofReal_re]
  linarith

/-- For the first-order open-loop stable plant `L(s) = K / (s + 1)` with `K > -1`, the
closed-loop system is Hurwitz and the Nyquist curve makes `0` clockwise encirclements of `-1`.

Reference: Åström & Murray, *Feedback Systems*, Chapter 10. -/
@[blueprint "nyq:ex:first-order"
  (title := "First-order open-loop stable Nyquist example")
  (statement := /-- For $L(s) = K/(s+1)$ with $K > -1$, the closed-loop system is Hurwitz and
    $\mathrm{nyquistEncirclementsCW}(K, s + 1) = 0$. -/)]
theorem example_firstOrder_encirclements (K : ℝ) (hK : -1 < K) :
    nyquistEncirclementsCW (C (K : ℂ)) (X + C (1 : ℂ)) = 0 :=
  (nyquist_stability_criterion_openLoopStable (C (K : ℂ)) (X + C (1 : ℂ))
    (exampleFirstOrder_proper K) exampleFirstOrder_openLoop_hurwitz
    (exampleFirstOrder_closedLoop_noImag K hK)).mp
    (exampleFirstOrder_closedLoop_hurwitz K hK)

/-! ### Example 2: Unstable Plant Stabilized by Unity Feedback (`L(s) = 2 / (s - 1)`) -/

private lemma exampleUnstable_proper :
    IsProperNonDegenerate (C (2 : ℂ)) (X - C (1 : ℂ)) := by
  refine strictlyProper_implies_properNonDegenerate (Polynomial.X_sub_C_ne_zero 1) ?_
  rw [Polynomial.natDegree_C, Polynomial.natDegree_X_sub_C]
  exact zero_lt_one

private lemma exampleUnstable_openLoop_noImag : NoImagAxisRoots (X - C (1 : ℂ)) := by
  intro ω h0
  have hre : (I * (ω : ℂ) - 1).re = 0 := by
    have := congr_arg Complex.re h0
    simp at this
  simp at hre

private lemma exampleUnstable_closedLoop_noImag :
    NoImagAxisRoots (X - C (1 : ℂ) + C (2 : ℂ)) := by
  intro ω h0
  have hre : (I * (ω : ℂ) - 1 + 2).re = 0 := by
    have := congr_arg Complex.re h0
    simpa using this
  simp at hre
  norm_num at hre

private lemma exampleUnstable_rhp_poles : rhpRootCount (X - C (1 : ℂ)) = 1 := by
  unfold rhpRootCount
  rw [Polynomial.roots_X_sub_C, Multiset.filter_singleton]
  simp

private lemma exampleUnstable_closedLoop_hurwitz :
    IsHurwitzPoly (X - C (1 : ℂ) + C (2 : ℂ)) := by
  have heq : X - C (1 : ℂ) + C (2 : ℂ) = X + C (1 : ℂ) := by
    rw [sub_eq_add_neg, add_assoc, ← C_neg, ← C_add]
    norm_num
  rw [heq]
  exact exampleFirstOrder_openLoop_hurwitz

/-- For the unstable open-loop plant `L(s) = 2 / (s - 1)` (`P = 1` open-loop RHP pole), the
closed-loop system `s + 1` is Hurwitz and the Nyquist plot makes `1` counterclockwise
encirclement of `-1`.

Reference: Åström & Murray, *Feedback Systems*, Chapter 10. -/
@[blueprint "nyq:ex:unstable-ccw"
  (title := "Unstable plant stabilized by feedback (counterclockwise)")
  (statement := /-- For $L(s) = 2/(s - 1)$ with $P = 1$, the closed-loop system is Hurwitz and
    $\mathrm{nyquistEncirclementsCCW}(2, s - 1) = 1$. -/)]
theorem example_unstablePlant_encirclements_ccw :
    nyquistEncirclementsCCW (C (2 : ℂ)) (X - C (1 : ℂ)) = 1 := by
  have h := (nyquist_stability_criterion (C (2 : ℂ)) (X - C (1 : ℂ))
    exampleUnstable_proper exampleUnstable_openLoop_noImag exampleUnstable_closedLoop_noImag).mp
    exampleUnstable_closedLoop_hurwitz
  rw [exampleUnstable_rhp_poles] at h
  simpa using h

/-- Clockwise encirclement count for `L(s) = 2 / (s - 1)`: `N_CW = -1`.

Reference: Åström & Murray, *Feedback Systems*, Chapter 10. -/
@[blueprint "nyq:ex:unstable-cw"
  (title := "Unstable plant stabilized by feedback (clockwise)")
  (statement := /-- For $L(s) = 2/(s - 1)$, $\mathrm{nyquistEncirclementsCW}(2, s - 1) = -1$. -/)]
theorem example_unstablePlant_encirclements_cw :
    nyquistEncirclementsCW (C (2 : ℂ)) (X - C (1 : ℂ)) = -1 := by
  unfold nyquistEncirclementsCW
  rw [example_unstablePlant_encirclements_ccw]

/-! ### Example 3: State-Space `ContinuousLTI` Bridge for `A = [1], B = [1], C = [2], D = 0` -/

/-- Strictly proper unstable 1D LTI state-space plant `(A = [1], B = [1], C = [2], D = 0)` whose
open-loop transfer function is `G(s) = 2 / (s - 1)`. -/
@[blueprint "nyq:ex:ss-sys"
  (title := "Scalar unstable state-space LTI realization")
  (statement := /-- The strictly proper SISO LTI system $\dot x = x + u$, $y = 2x$ on
    $\mathbb{R}^{\mathrm{Fin}\,1}$. -/)]
def exampleUnstableSS : ContinuousLTI (Fin 1) Unit Unit ℝ where
  A := Matrix.of fun _ _ => (1 : ℝ)
  B := Matrix.of fun _ _ => (1 : ℝ)
  C := Matrix.of fun _ _ => (2 : ℝ)
  D := 0

private lemma charpoly_fin_one_eq (a : ℂ) :
    (Matrix.of fun (_ _ : Fin 1) => a).charpoly = X - C a := by
  unfold Matrix.charpoly
  rw [Matrix.det_unique]
  simp

private lemma exampleSS_open_charpoly :
    exampleUnstableSS.A.complexify.charpoly = X - C (1 : ℂ) := by
  have hmat : exampleUnstableSS.A.complexify = Matrix.of fun (_ _ : Fin 1) => (1 : ℂ) := by
    ext i j
    simp [exampleUnstableSS, Matrix.complexify]
  rw [hmat, charpoly_fin_one_eq]

private lemma exampleSS_closedLoopMatrix_eq :
    closedLoopMatrix exampleUnstableSS = Matrix.of fun (_ _ : Fin 1) => (-1 : ℝ) := by
  ext i j
  simp [closedLoopMatrix, exampleUnstableSS, Matrix.mul_apply]
  norm_num

private lemma exampleSS_closed_charpoly :
    (closedLoopMatrix exampleUnstableSS).complexify.charpoly = X + C (1 : ℂ) := by
  have hmat : (closedLoopMatrix exampleUnstableSS).complexify =
      Matrix.of fun (_ _ : Fin 1) => (-1 : ℂ) := by
    rw [exampleSS_closedLoopMatrix_eq]
    ext i j
    simp [Matrix.complexify]
  rw [hmat, charpoly_fin_one_eq]
  simp

private lemma exampleSS_closedLoop_hurwitz :
    LinearSystems.IsHurwitz (closedLoopMatrix exampleUnstableSS) := by
  rw [isHurwitz_iff_charpoly_isHurwitzPoly, exampleSS_closed_charpoly]
  exact exampleFirstOrder_openLoop_hurwitz

private lemma exampleSS_openLoop_noImag :
    NoImagAxisRoots exampleUnstableSS.A.complexify.charpoly := by
  rw [exampleSS_open_charpoly]
  exact exampleUnstable_openLoop_noImag

private lemma exampleSS_closedLoop_noImag :
    NoImagAxisRoots (closedLoopMatrix exampleUnstableSS).complexify.charpoly := by
  rw [exampleSS_closed_charpoly]
  intro ω h0
  have hre : (I * (ω : ℂ) + 1).re = 0 := by
    have := congr_arg Complex.re h0
    simp at this
  simp at hre

private lemma exampleSS_rhpEigenvalueCount :
    rhpEigenvalueCount exampleUnstableSS.A = 1 := by
  unfold rhpEigenvalueCount
  rw [exampleSS_open_charpoly]
  exact exampleUnstable_rhp_poles

/-- The state-space LTI realization `(A = [1], B = [1], C = [2], D = 0)` satisfies the
state-space Nyquist criterion with `nyquistEncirclementsCCWLTI = 1` and closed-loop
Hurwitz stability `A - BC = [-1]`.

Reference: Åström & Murray, *Feedback Systems*, Chapter 10. -/
@[blueprint "nyq:ex:ss-criterion"
  (title := "State-space Nyquist criterion on an unstable 1D plant")
  (statement := /-- For the LTI system $\dot x = x + u$, $y = 2x$, the closed-loop state
    matrix $A - BC = [-1]$ is Hurwitz and $\mathrm{nyquistEncirclementsCCWLTI} = 1$. -/)]
theorem example_stateSpace_encirclements_ccw :
    nyquistEncirclementsCCWLTI exampleUnstableSS = 1 := by
  have h := (nyquist_stability_criterion_LTI exampleUnstableSS rfl
    exampleSS_openLoop_noImag exampleSS_closedLoop_noImag).mp exampleSS_closedLoop_hurwitz
  rw [exampleSS_rhpEigenvalueCount] at h
  simpa using h

/-- Closed-loop exponential decay of `exampleUnstableSS` derived via `nyquist_expDecay_LTI`.

Reference: Åström & Murray, *Feedback Systems*, Chapter 10; Hespanha, *Linear Systems Theory*
(2nd ed.), Chapter 8, Theorem 8.1. -/
@[blueprint "nyq:ex:ss-expDecay"
  (title := "Exponential decay of the feedback-stabilized 1D LTI example")
  (statement := /-- The feedback-stabilized system $([1], [1], [2], 0)$ exhibits exponential
    decay $\|e^{t(A - BC)}\|_{\mathrm{op}} \le k e^{-\gamma t}$ for $t \ge 0$. -/)]
theorem example_stateSpace_expDecay :
    ∃ k > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ t : ℝ, 0 ≤ t →
      ‖Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ)
        (NormedSpace.exp (t • closedLoopMatrix exampleUnstableSS))‖ ≤
          k * Real.exp (-γ * t) := by
  have hcw : nyquistEncirclementsCWLTI exampleUnstableSS =
      -(rhpEigenvalueCount exampleUnstableSS.A : ℂ) := by
    unfold nyquistEncirclementsCWLTI
    rw [example_stateSpace_encirclements_ccw, exampleSS_rhpEigenvalueCount]
    simp
  exact nyquist_expDecay_LTI exampleUnstableSS rfl
    exampleSS_openLoop_noImag exampleSS_closedLoop_noImag hcw

end LinearSystems.FrequencyDomain
