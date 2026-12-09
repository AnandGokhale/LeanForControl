/-
Copyright (c) 2026 Niclas Schwalbe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Niclas Schwalbe
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Architect

/-!
# Core Definitions for Frequency-Domain Stability and the Nyquist Criterion

This file defines rational open-loop transfer functions `L(s) = N(s) / D(s)`,
polynomial Hurwitz stability (`IsHurwitzPoly`), right/left half-plane root counts,
the Nyquist curve `ω ↦ L(i ω)`, the D-contour integral, and the winding number
(encirclements of `-1`).

Reference: Åström & Murray, *Feedback Systems: An Introduction for Scientists and Engineers*,
Chapter 10; Zhou, Doyle & Glover, *Robust and Optimal Control*, Chapter 3.
-/

@[expose] public section

namespace LinearSystems.FrequencyDomain

open Complex Polynomial MeasureTheory

/-- Open-loop rational transfer function `L(s) = N(s) / D(s)`.

Reference: Åström & Murray, *Feedback Systems*, Chapter 9. -/
@[blueprint "nyq:def:evalTransfer"
  (title := "Rational open-loop transfer function")
  (statement := /-- For complex polynomials $N, D \in \mathbb{C}[s]$, the open-loop rational
    transfer function is $L(s) = N(s) / D(s)$. -/)]
noncomputable def evalTransfer (N D : Polynomial ℂ) (s : ℂ) : ℂ :=
  N.eval s / D.eval s

/-- Closed-loop characteristic polynomial `D(s) + N(s)` for unity negative feedback.

Reference: Åström & Murray, *Feedback Systems*, Chapter 10. -/
@[blueprint "nyq:def:closedLoopPoly"
  (title := "Closed-loop characteristic polynomial")
  (statement := /-- Under unity negative feedback for $L(s) = N(s)/D(s)$, the closed-loop
    characteristic polynomial is $D(s) + N(s)$. -/)]
noncomputable def closedLoopPoly (N D : Polynomial ℂ) : Polynomial ℂ :=
  D + N

/-- Number of roots (counted with multiplicity) in the open right half-plane `{s | 0 < s.re}`.

Reference: Åström & Murray, *Feedback Systems*, Chapter 10. -/
@[blueprint "nyq:def:rhpRootCount"
  (title := "Right half-plane root count")
  (statement := /-- The number $Z$ or $P$ of roots of $p \in \mathbb{C}[s]$ in the open right
    half-plane $\{s \in \mathbb{C} \mid \operatorname{Re}(s) > 0\}$, counted with
    multiplicity. -/)]
noncomputable def rhpRootCount (p : Polynomial ℂ) : ℕ :=
  (p.roots.filter (fun z : ℂ => 0 < z.re)).card

/-- Number of roots (counted with multiplicity) in the open left half-plane `{s | s.re < 0}`.

Reference: Åström & Murray, *Feedback Systems*, Chapter 10. -/
@[blueprint "nyq:def:lhpRootCount"
  (title := "Left half-plane root count")
  (statement := /-- The number of roots of $p \in \mathbb{C}[s]$ in the open left half-plane
    $\{s \in \mathbb{C} \mid \operatorname{Re}(s) < 0\}$, counted with multiplicity. -/)]
noncomputable def lhpRootCount (p : Polynomial ℂ) : ℕ :=
  (p.roots.filter (fun z : ℂ => z.re < 0)).card

/-- Polynomial Hurwitz stability: `p` is nonzero and all its complex roots lie in the open left
half-plane `{z | z.re < 0}`.

Reference: Hespanha, *Linear Systems Theory*, Chapter 8; Åström & Murray, *Feedback Systems*,
Chapter 10. -/
@[blueprint "nyq:def:isHurwitzPoly"
  (title := "Polynomial Hurwitz stability")
  (statement := /-- A polynomial $p \in \mathbb{C}[s]$ is \emph{Hurwitz} when $p \ne 0$ and
    every root $z$ of $p$ satisfies $\operatorname{Re}(z) < 0$. -/)]
def IsHurwitzPoly (p : Polynomial ℂ) : Prop :=
  p ≠ 0 ∧ ∀ z : ℂ, p.IsRoot z → z.re < 0

/-- No roots on the imaginary axis `i ℝ`.

Reference: Åström & Murray, *Feedback Systems*, Chapter 10. -/
@[blueprint "nyq:def:noImagAxisRoots"
  (title := "No imaginary-axis roots")
  (statement := /-- A polynomial $p \in \mathbb{C}[s]$ has \emph{no imaginary-axis roots} when
    $p(i\omega) \ne 0$ for all $\omega \in \mathbb{R}$. -/)]
def NoImagAxisRoots (p : Polynomial ℂ) : Prop :=
  ∀ ω : ℝ, p.eval (I * ω) ≠ 0

/-- Proper and non-degenerate at `∞`: `D ≠ 0`, `D + N ≠ 0`, and `deg (D + N) = deg D`
(equivalently, `deg N ≤ deg D` and leading coefficients do not cancel).

Reference: Zhou, Doyle & Glover, *Robust and Optimal Control*, Chapter 3. -/
@[blueprint "nyq:def:isProperNonDegenerate"
  (title := "Proper non-degenerate transfer function")
  (statement := /-- The rational transfer function $L = N/D$ is \emph{proper and non-degenerate}
    when $D \ne 0$, $D + N \ne 0$, and $\deg(D + N) = \deg D$. -/)]
def IsProperNonDegenerate (N D : Polynomial ℂ) : Prop :=
  D ≠ 0 ∧ D + N ≠ 0 ∧ (D + N).natDegree = D.natDegree

/-- The open-loop Nyquist plot `ω ↦ L(i ω)`.

Reference: Åström & Murray, *Feedback Systems*, Chapter 10. -/
@[blueprint "nyq:def:nyquistCurve"
  (title := "Nyquist curve")
  (statement := /-- The Nyquist plot of $L(s) = N(s)/D(s)$ is $\omega \mapsto L(i\omega)$ for
    $\omega \in \mathbb{R}$. -/)]
noncomputable def nyquistCurve (N D : Polynomial ℂ) (ω : ℝ) : ℂ :=
  evalTransfer N D (I * ω)

/-- The return difference `F(s) = 1 + L(s)`.

Reference: Åström & Murray, *Feedback Systems*, Chapter 10. -/
@[blueprint "nyq:def:returnDifference"
  (title := "Return difference")
  (statement := /-- The return difference of $L(s) = N(s)/D(s)$ under unity negative feedback
    is $F(s) = 1 + L(s)$. -/)]
noncomputable def returnDifference (N D : Polynomial ℂ) (s : ℂ) : ℂ :=
  1 + evalTransfer N D s

/-- Logarithmic-derivative integrand along the imaginary axis `s = i ω` for `1 + L(s)`.

Reference: Åström & Murray, *Feedback Systems*, Chapter 10. -/
@[blueprint "nyq:def:nyquistIntegrand"
  (title := "Nyquist logarithmic-derivative integrand")
  (statement := /-- Along $s = i\omega$, the logarithmic-derivative integrand is
    $\frac{\frac{d}{d\omega}(1 + L(i\omega))}{1 + L(i\omega)}$. -/)]
noncomputable def nyquistIntegrand (N D : Polynomial ℂ) (ω : ℝ) : ℂ :=
  deriv (fun t : ℝ => returnDifference N D (I * t)) ω / returnDifference N D (I * ω)

/-- Counterclockwise encirclements of `-1` by the Nyquist curve `L(i ℝ)`
(i.e. of `0` by `1 + L(i ℝ)`).

Reference: Åström & Murray, *Feedback Systems*, Chapter 10. -/
@[blueprint "nyq:def:nyquistEncirclementsCCW"
  (title := "Counterclockwise Nyquist encirclement number")
  (statement := /-- The counterclockwise encirclement count of $-1$ by the Nyquist curve is
    $N_{\mathrm{CCW}} = \frac{1}{2\pi i} \int_{-\infty}^{\infty}
    \frac{\frac{d}{d\omega}(1 + L(i\omega))}{1 + L(i\omega)}\,d\omega$. -/)]
noncomputable def nyquistEncirclementsCCW (N D : Polynomial ℂ) : ℂ :=
  (1 / (2 * Real.pi * I)) * ∫ ω : ℝ, nyquistIntegrand N D ω

/-- Clockwise encirclements of `-1` by the Nyquist curve `L(i ℝ)`.

Reference: Åström & Murray, *Feedback Systems*, Chapter 10. -/
@[blueprint "nyq:def:nyquistEncirclementsCW"
  (title := "Clockwise Nyquist encirclement number")
  (statement := /-- The clockwise encirclement count of $-1$ by the Nyquist curve is
    $N_{\mathrm{CW}} = -N_{\mathrm{CCW}}$. -/)]
noncomputable def nyquistEncirclementsCW (N D : Polynomial ℂ) : ℂ :=
  - nyquistEncirclementsCCW N D

/-- Logarithmic-derivative integral along the imaginary-axis segment `[-iR, iR]`.

Reference: Åström & Murray, *Feedback Systems*, Chapter 10. -/
@[blueprint "nyq:def:nyquistImagIntegral"
  (title := "Finite imaginary-axis Nyquist integral")
  (statement := /-- For $R \in \mathbb{R}$, the finite imaginary-axis integral is
    $\int_{-R}^{R} \frac{\frac{d}{d\omega}(1 + L(i\omega))}{1 + L(i\omega)}\,d\omega$. -/)]
noncomputable def nyquistImagIntegral (N D : Polynomial ℂ) (R : ℝ) : ℂ :=
  ∫ ω in (-R)..R, nyquistIntegrand N D ω

/-- Logarithmic-derivative integrand along the clockwise semicircle `θ ↦ R * exp (i θ)`.

Reference: Åström & Murray, *Feedback Systems*, Chapter 10. -/
@[blueprint "nyq:def:nyquistSemiIntegrand"
  (title := "Semicircle logarithmic-derivative integrand")
  (statement := /-- Along the semicircle $s = R e^{i\theta}$, the logarithmic-derivative
    integrand is $\frac{\frac{d}{d\theta}(1 + L(R e^{i\theta}))}{1 + L(R e^{i\theta})}$. -/)]
noncomputable def nyquistSemiIntegrand (N D : Polynomial ℂ) (R : ℝ) (θ : ℝ) : ℂ :=
  deriv (fun t : ℝ => returnDifference N D (R * Complex.exp (I * t))) θ /
    returnDifference N D (R * Complex.exp (I * θ))

/-- Logarithmic-derivative integral along the clockwise right semicircle `θ ∈ [π/2, -π/2]`.

Reference: Åström & Murray, *Feedback Systems*, Chapter 10. -/
@[blueprint "nyq:def:nyquistSemiIntegral"
  (title := "Semicircle Nyquist integral")
  (statement := /-- The integral of the semicircle integrand as $\theta$ runs clockwise from
    $\pi/2$ to $-\pi/2$. -/)]
noncomputable def nyquistSemiIntegral (N D : Polynomial ℂ) (R : ℝ) : ℂ :=
  ∫ θ in (Real.pi / 2)..(-Real.pi / 2), nyquistSemiIntegrand N D R θ

/-- Total clockwise Nyquist D-contour winding integral of radius `R`.

Reference: Åström & Murray, *Feedback Systems*, Chapter 10. -/
@[blueprint "nyq:def:nyquistDContourCW"
  (title := "Nyquist D-contour winding integral")
  (statement := /-- The clockwise D-contour winding integral of radius $R$ is
    $-\frac{1}{2\pi i}\bigl(I_{\mathrm{imag}}(R) + I_{\mathrm{semi}}(R)\bigr)$. -/)]
noncomputable def nyquistDContourCW (N D : Polynomial ℂ) (R : ℝ) : ℂ :=
  -(1 / (2 * Real.pi * I)) * (nyquistImagIntegral N D R + nyquistSemiIntegral N D R)

/-- A polynomial with no imaginary-axis roots cannot be the zero polynomial. -/
@[blueprint "nyq:lem:noImagAxisRoots-ne-zero"
  (title := "Nonvanishing from no imaginary-axis roots")
  (latexEnv := "lemma")
  (statement := /-- If $p$ has no roots on $i\mathbb{R}$, then $p \ne 0$. -/)]
lemma noImagAxisRoots_ne_zero {p : Polynomial ℂ} (hp : NoImagAxisRoots p) : p ≠ 0 := by
  intro h0
  have := hp 0
  simp [h0] at this

/-- Every root of a polynomial with no imaginary-axis roots has nonzero real part. -/
@[blueprint "nyq:lem:re-ne-zero-of-mem-roots"
  (title := "Roots avoid the imaginary axis")
  (latexEnv := "lemma")
  (statement := /-- If $p$ has no imaginary-axis roots and $z$ is a root of $p$, then
    $\operatorname{Re}(z) \ne 0$. -/)]
lemma re_ne_zero_of_mem_roots {p : Polynomial ℂ} (hImag : NoImagAxisRoots p) {z : ℂ}
    (hz : z ∈ p.roots) : z.re ≠ 0 := by
  intro hre
  have hp0 : p ≠ 0 := noImagAxisRoots_ne_zero hImag
  have heval : p.eval z = 0 := (mem_roots hp0).mp hz
  have hz_eq : z = I * (z.im : ℂ) := by
    apply Complex.ext <;> simp [hre]
  rw [hz_eq] at heval
  exact hImag z.im heval

/-- When `p` has no imaginary-axis roots, every root lies either in the open RHP or the open LHP,
so the RHP and LHP root counts sum to `p.natDegree`. -/
@[blueprint "nyq:lem:rhp-add-lhp"
  (title := "Partition of roots into RHP and LHP")
  (latexEnv := "lemma")
  (statement := /-- If $p \ne 0$ has no imaginary-axis roots, then
    $\mathrm{rhpRootCount}(p) + \mathrm{lhpRootCount}(p) = \deg(p)$. -/)]
lemma rhpRootCount_add_lhpRootCount {p : Polynomial ℂ} (_hp : p ≠ 0) (hImag : NoImagAxisRoots p) :
    rhpRootCount p + lhpRootCount p = p.natDegree := by
  unfold rhpRootCount lhpRootCount
  have hdisj :
      p.roots.filter (fun z : ℂ => z.re < 0) = p.roots.filter (fun z : ℂ => ¬ (0 < z.re)) := by
    refine Multiset.filter_congr fun z hz => ?_
    have hne : z.re ≠ 0 := re_ne_zero_of_mem_roots hImag hz
    constructor
    · intro hlt hgt
      linarith
    · intro hnot
      exact lt_of_le_of_ne (not_lt.mp hnot) hne
  rw [hdisj, ← Multiset.card_add, Multiset.filter_add_not]
  exact (IsAlgClosed.splits p).natDegree_eq_card_roots.symm

/-- A polynomial with no imaginary-axis roots is Hurwitz if and only if its RHP root count is
zero.

Reference: Åström & Murray, *Feedback Systems*, Chapter 10. -/
@[blueprint "nyq:lem:isHurwitzPoly-iff-rhp-zero"
  (title := "Hurwitz stability via zero RHP roots")
  (latexEnv := "lemma")
  (statement := /-- If $p \ne 0$ has no imaginary-axis roots, then $p$ is Hurwitz if and only
    if $\mathrm{rhpRootCount}(p) = 0$. -/)]
lemma isHurwitzPoly_iff_rhpRootCount_eq_zero {p : Polynomial ℂ} (hp : p ≠ 0)
    (hImag : NoImagAxisRoots p) : IsHurwitzPoly p ↔ rhpRootCount p = 0 := by
  constructor
  · rintro ⟨_, hroots⟩
    unfold rhpRootCount
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro z hz hpos
    have hlt := hroots z ((mem_roots hp).mp hz)
    linarith
  · intro hr
    refine ⟨hp, fun z hz => ?_⟩
    have hmem : z ∈ p.roots := (mem_roots hp).mpr hz
    have hne : z.re ≠ 0 := re_ne_zero_of_mem_roots hImag hmem
    by_contra hnot
    have hpos : 0 < z.re := lt_of_le_of_ne (not_lt.mp hnot) hne.symm
    have hmemf : z ∈ p.roots.filter (fun w : ℂ => 0 < w.re) :=
      Multiset.mem_filter.mpr ⟨hmem, hpos⟩
    have hnil : p.roots.filter (fun w : ℂ => 0 < w.re) = 0 :=
      Multiset.card_eq_zero.mp hr
    rw [hnil] at hmemf
    exact Multiset.notMem_zero z hmemf

/-- Every strictly proper transfer function (`deg N < deg D`, `D ≠ 0`) is proper and
non-degenerate.

Reference: Zhou, Doyle & Glover, *Robust and Optimal Control*, Chapter 3. -/
@[blueprint "nyq:lem:strictlyProper"
  (title := "Strictly proper implies proper non-degenerate")
  (latexEnv := "lemma")
  (statement := /-- If $D \ne 0$ and $\deg N < \deg D$, then $N/D$ is proper and
    non-degenerate. -/)]
lemma strictlyProper_implies_properNonDegenerate {N D : Polynomial ℂ}
    (hD : D ≠ 0) (hdeg : N.natDegree < D.natDegree) : IsProperNonDegenerate N D := by
  have hdeg_eq : (D + N).natDegree = D.natDegree :=
    Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg
  have hC0 : D + N ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg_eq
    omega
  exact ⟨hD, hC0, hdeg_eq⟩

/-- Whenever `D(s) ≠ 0`, the return difference satisfies `1 + N(s) / D(s) = (D(s) + N(s)) / D(s)`.
-/
@[blueprint "nyq:lem:returnDifference-eq-div"
  (title := "Return difference as a single quotient")
  (latexEnv := "lemma")
  (statement := /-- Whenever $D(s) \ne 0$, $1 + N(s)/D(s) = (D(s) + N(s))/D(s)$. -/)]
lemma returnDifference_eq_div {N D : Polynomial ℂ} {s : ℂ} (hD : D.eval s ≠ 0) :
    returnDifference N D s = (D + N).eval s / D.eval s := by
  unfold returnDifference evalTransfer
  rw [Polynomial.eval_add]
  field_simp [hD]

end LinearSystems.FrequencyDomain
