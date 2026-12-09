/-
Copyright (c) 2026 Niclas Schwalbe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Niclas Schwalbe
-/
module

public import ControlLib.LinearSystems.FrequencyDomain.Criterion
public import ControlLib.LinearSystems.Continuous
public import ControlLib.LinearSystems.Stability.Continuous.Hurwitz
public import ControlLib.MatrixAlgebra.Spectrum
public import ControlLib.MatrixAlgebra.Complexify
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Architect

/-!
# State-Space Bridge for the Nyquist Stability Criterion

This file connects SISO continuous-time LTI state-space systems `ContinuousLTI X Unit Unit ℝ`
and the state-space Hurwitz stability predicate `LinearSystems.IsHurwitz` to the frequency-domain
Nyquist criterion in `LinearSystems.FrequencyDomain.Criterion`.

Using the Weinstein–Aronszajn determinant identity (`Matrix.det_add_mul`), for a strictly proper
SISO system (`sys.D = 0`) with closed-loop state matrix `A_cl = A - B C`, the open-loop transfer
function `G(s) = C (s I - A)⁻¹ B` agrees away from the open-loop poles with the rational
function `N(s) / D(s)`, where `D(s) = charpoly(A_ℂ)` and
`N(s) = charpoly(A_cl,ℂ) - charpoly(A_ℂ)`.

Reference: Åström & Murray, *Feedback Systems: An Introduction for Scientists and Engineers*,
Chapter 10; Zhou, Doyle & Glover, *Robust and Optimal Control*, Chapter 3.
-/

@[expose] public section

namespace LinearSystems.FrequencyDomain

open Complex Matrix

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Hurwitz Stability and Characteristic Polynomials -/

/-- A real square matrix `A` is Hurwitz (`LinearSystems.IsHurwitz A`) if and only if the
characteristic polynomial of its complexification `A.complexify.charpoly` is Hurwitz
(`IsHurwitzPoly`).

Reference: Hespanha, *Linear Systems Theory* (2nd ed.), Chapter 8; Åström & Murray,
*Feedback Systems*, Chapter 10. -/
@[blueprint "nyq:thm:ss-isHurwitz-iff-charpoly"
  (title := "Matrix Hurwitz stability via characteristic polynomial")
  (statement := /-- A real square matrix $A$ is Hurwitz (\cref{def:stability-isHurwitz}) if and
    only if $\chi_{A_{\mathbb{C}}}(s) = \det(sI - A_{\mathbb{C}})$ is a Hurwitz polynomial
    (\cref{nyq:def:isHurwitzPoly}). -/)]
theorem isHurwitz_iff_charpoly_isHurwitzPoly (A : Matrix X X ℝ) :
    LinearSystems.IsHurwitz A ↔ IsHurwitzPoly A.complexify.charpoly := by
  have hne : A.complexify.charpoly ≠ 0 := A.complexify.charpoly_monic.ne_zero
  constructor
  · intro hA
    refine ⟨hne, fun z hz => ?_⟩
    have hspec : z ∈ spectrum ℂ A.complexify :=
      Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hz
    obtain ⟨v, hv, heig⟩ := (Matrix.mem_spectrum_iff_exists_eigenpair A.complexify z).mp hspec
    exact hA z v hv heig
  · intro ⟨_, hroots⟩ μ v hv heig
    have hspec : μ ∈ spectrum ℂ A.complexify :=
      (Matrix.mem_spectrum_iff_exists_eigenpair A.complexify μ).mpr ⟨v, hv, heig⟩
    exact hroots μ (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hspec)

/-- Closed-loop state matrix `A - B C` of a strictly proper SISO LTI system under unity negative
output feedback `u = -y = -C x`.

Reference: Åström & Murray, *Feedback Systems*, Chapter 10. -/
@[blueprint "nyq:def:ss-closedLoopMatrix"
  (title := "Closed-loop state matrix under unity negative feedback")
  (statement := /-- For a strictly proper SISO LTI system $(A, B, C, 0)$, the closed-loop state
    matrix under unity negative feedback $u = -y = -Cx$ is $A_{\mathrm{cl}} = A - BC$. -/)]
def closedLoopMatrix (sys : ContinuousLTI X Unit Unit ℝ) : Matrix X X ℝ :=
  sys.A - sys.B * sys.C

/-- Open-loop denominator polynomial `charpoly(A.complexify)` of a SISO LTI system.

Reference: Zhou, Doyle & Glover, *Robust and Optimal Control*, Chapter 3. -/
@[blueprint "nyq:def:ss-openLoopDenom"
  (title := "Open-loop state-space denominator polynomial")
  (statement := /-- The open-loop characteristic polynomial of $(A, B, C, D)$ is
    $D_{\mathrm{ol}}(s) = \det(sI - A_{\mathbb{C}})$. -/)]
noncomputable def openLoopDenom (sys : ContinuousLTI X Unit Unit ℝ) : Polynomial ℂ :=
  sys.A.complexify.charpoly

/-- Open-loop numerator polynomial `charpoly((A - B C).complexify) - charpoly(A.complexify)` of a
strictly proper SISO LTI system.

Reference: Zhou, Doyle & Glover, *Robust and Optimal Control*, Chapter 3. -/
@[blueprint "nyq:def:ss-openLoopNumer"
  (title := "Open-loop state-space numerator polynomial")
  (statement := /-- For a strictly proper SISO LTI system, the open-loop numerator polynomial is
    $N_{\mathrm{ol}}(s) = \det(sI - (A - BC)_{\mathbb{C}}) - \det(sI - A_{\mathbb{C}})$. -/)]
noncomputable def openLoopNumer (sys : ContinuousLTI X Unit Unit ℝ) : Polynomial ℂ :=
  (closedLoopMatrix sys).complexify.charpoly - sys.A.complexify.charpoly

/-- Number of eigenvalues (counted with algebraic multiplicity) of `A` in the open right
half-plane `{s : ℂ | 0 < s.re}`.

Reference: Åström & Murray, *Feedback Systems*, Chapter 10. -/
@[blueprint "nyq:def:ss-rhpEigenvalueCount"
  (title := "Right half-plane eigenvalue count")
  (statement := /-- The number of eigenvalues of $A_{\mathbb{C}}$ in the open right half-plane
    $\{s \in \mathbb{C} \mid \operatorname{Re}(s) > 0\}$, counted with algebraic
    multiplicity, is $\mathrm{rhpRootCount}(\chi_{A_{\mathbb{C}}})$. -/)]
noncomputable def rhpEigenvalueCount (A : Matrix X X ℝ) : ℕ :=
  rhpRootCount A.complexify.charpoly

/-- The closed-loop polynomial `D_ol + N_ol` equals the closed-loop characteristic polynomial
`charpoly((closedLoopMatrix sys).complexify)`.

Reference: Zhou, Doyle & Glover, *Robust and Optimal Control*, Chapter 3. -/
@[blueprint "nyq:lem:ss-closedLoopPoly"
  (title := "Closed-loop state-space characteristic polynomial identity")
  (latexEnv := "lemma")
  (statement := /-- $D_{\mathrm{ol}}(s) + N_{\mathrm{ol}}(s) =
    \chi_{(A - BC)_{\mathbb{C}}}(s)$. -/)]
lemma closedLoopPoly_LTI (sys : ContinuousLTI X Unit Unit ℝ) :
    closedLoopPoly (openLoopNumer sys) (openLoopDenom sys) =
      (closedLoopMatrix sys).complexify.charpoly := by
  unfold closedLoopPoly openLoopNumer openLoopDenom
  exact add_sub_cancel _ _

/-- The open-loop denominator polynomial `openLoopDenom sys` is nonzero. -/
@[blueprint "nyq:lem:ss-openLoopDenom-ne-zero"
  (title := "Nonvanishing of the open-loop denominator polynomial")
  (latexEnv := "lemma")
  (statement := /-- The monic polynomial $D_{\mathrm{ol}}(s) = \chi_{A_{\mathbb{C}}}(s)$ is
    nonzero. -/)]
lemma openLoopDenom_ne_zero (sys : ContinuousLTI X Unit Unit ℝ) :
    openLoopDenom sys ≠ 0 :=
  sys.A.complexify.charpoly_monic.ne_zero

/-- The open-loop polynomial representation `(openLoopNumer sys, openLoopDenom sys)` is always
proper and non-degenerate.

Reference: Zhou, Doyle & Glover, *Robust and Optimal Control*, Chapter 3. -/
@[blueprint "nyq:lem:ss-properNonDegenerate"
  (title := "State-space rational representation is proper and non-degenerate")
  (latexEnv := "lemma")
  (statement := /-- For any SISO LTI system, $(N_{\mathrm{ol}}, D_{\mathrm{ol}})$ is proper
    and non-degenerate (\cref{nyq:def:isProperNonDegenerate}). -/)]
lemma isProperNonDegenerate_LTI (sys : ContinuousLTI X Unit Unit ℝ) :
    IsProperNonDegenerate (openLoopNumer sys) (openLoopDenom sys) := by
  have hadd : openLoopDenom sys + openLoopNumer sys =
      (closedLoopMatrix sys).complexify.charpoly :=
    closedLoopPoly_LTI sys
  refine ⟨openLoopDenom_ne_zero sys, ?_, ?_⟩
  · rw [hadd]
    exact (closedLoopMatrix sys).complexify.charpoly_monic.ne_zero
  · rw [hadd, openLoopDenom, Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim]

/-- For a nonempty state space, `openLoopNumer sys` has degree strictly less than
`openLoopDenom sys` (strictly proper).

Reference: Åström & Murray, *Feedback Systems*, Chapter 9. -/
@[blueprint "nyq:lem:ss-openLoopNumer-deg"
  (title := "Strict properness of the state-space numerator")
  (latexEnv := "lemma")
  (statement := /-- When the state space $X$ is nonempty,
    $\deg N_{\mathrm{ol}} < \deg D_{\mathrm{ol}}$. -/)]
lemma openLoopNumer_natDegree_lt [Nonempty X] (sys : ContinuousLTI X Unit Unit ℝ) :
    (openLoopNumer sys).natDegree < (openLoopDenom sys).natDegree := by
  let p := (closedLoopMatrix sys).complexify.charpoly
  let q := sys.A.complexify.charpoly
  have hq0 : q ≠ 0 := sys.A.complexify.charpoly_monic.ne_zero
  change (p - q).natDegree < q.natDegree
  by_cases hpq : p - q = 0
  · have hq_deg : q.natDegree = Fintype.card X := Matrix.charpoly_natDegree_eq_dim _
    have hpos : 0 < q.natDegree := hq_deg ▸ Fintype.card_pos
    simp [hpq, hpos]
  · rw [Polynomial.natDegree_lt_iff_degree_lt hpq, ← Polynomial.degree_eq_natDegree hq0]
    refine Polynomial.degree_sub_lt_right ?_ hq0 ?_
    · rw [Matrix.charpoly_degree_eq_dim, Matrix.charpoly_degree_eq_dim]
    · rw [(Matrix.charpoly_monic _).leadingCoeff, (Matrix.charpoly_monic _).leadingCoeff]

/-- When `A` has no eigenvalues on the imaginary axis, `A` is Hurwitz if and only if its right
half-plane eigenvalue count is zero.

Reference: Åström & Murray, *Feedback Systems*, Chapter 10. -/
@[blueprint "nyq:lem:ss-isHurwitz-iff-rhp-zero"
  (title := "Hurwitz stability via zero RHP eigenvalue count")
  (latexEnv := "lemma")
  (statement := /-- If $A$ has no imaginary-axis eigenvalues, then $A$ is Hurwitz
    (\cref{def:stability-isHurwitz}) if and only if $\mathrm{rhpEigenvalueCount}(A) = 0$. -/)]
lemma isHurwitz_iff_rhpEigenvalueCount_eq_zero (A : Matrix X X ℝ)
    (hImag : NoImagAxisRoots A.complexify.charpoly) :
    LinearSystems.IsHurwitz A ↔ rhpEigenvalueCount A = 0 := by
  rw [isHurwitz_iff_charpoly_isHurwitzPoly]
  exact isHurwitzPoly_iff_rhpRootCount_eq_zero A.complexify.charpoly_monic.ne_zero hImag

/-! ### State-Space Transfer Function and Frequency Response -/

/-- Open-loop SISO state-space transfer function `G(s) = D + C (s I - A)⁻¹ B`.

Reference: Åström & Murray, *Feedback Systems*, Chapter 9; Zhou, Doyle & Glover,
*Robust and Optimal Control*, Chapter 3. -/
@[blueprint "nyq:def:ss-transfer"
  (title := "State-space transfer function")
  (statement := /-- For a SISO LTI system $(A, B, C, D)$, the state-space transfer function is
    $G(s) = D + C_{\mathbb{C}}(sI - A_{\mathbb{C}})^{-1} B_{\mathbb{C}}$. -/)]
noncomputable def stateSpaceTransfer (sys : ContinuousLTI X Unit Unit ℝ) (s : ℂ) : ℂ :=
  (sys.D.complexify +
    sys.C.complexify * (s • (1 : Matrix X X ℂ) - sys.A.complexify)⁻¹ * sys.B.complexify)
    default default

/-- State-space return difference `F(s) = 1 + G(s)` for unity negative feedback.

Reference: Åström & Murray, *Feedback Systems*, Chapter 10. -/
@[blueprint "nyq:def:ss-returnDiff"
  (title := "State-space return difference")
  (statement := /-- The return difference of a SISO LTI system is $1 + G(s)$. -/)]
noncomputable def stateSpaceReturnDiff (sys : ContinuousLTI X Unit Unit ℝ) (s : ℂ) : ℂ :=
  1 + stateSpaceTransfer sys s

/-- State-space Nyquist curve `ω ↦ G(i ω)`.

Reference: Åström & Murray, *Feedback Systems*, Chapter 10. -/
@[blueprint "nyq:def:ss-nyquistCurve"
  (title := "State-space Nyquist curve")
  (statement := /-- The state-space Nyquist plot is $\omega \mapsto G(i\omega)$ for
    $\omega \in \mathbb{R}$. -/)]
noncomputable def nyquistCurveLTI (sys : ContinuousLTI X Unit Unit ℝ) (ω : ℝ) : ℂ :=
  stateSpaceTransfer sys (I * ω)

/-- Logarithmic-derivative integrand along `s = i ω` for the state-space return difference
`1 + G(i ω)`.

Reference: Åström & Murray, *Feedback Systems*, Chapter 10. -/
@[blueprint "nyq:def:ss-nyquistIntegrand"
  (title := "State-space Nyquist integrand")
  (statement := /-- Along $s = i\omega$, the state-space logarithmic-derivative integrand is
    $\frac{\frac{d}{d\omega}(1 + G(i\omega))}{1 + G(i\omega)}$. -/)]
noncomputable def nyquistIntegrandLTI (sys : ContinuousLTI X Unit Unit ℝ) (ω : ℝ) : ℂ :=
  deriv (fun t : ℝ => stateSpaceReturnDiff sys (I * t)) ω / stateSpaceReturnDiff sys (I * ω)

/-- Counterclockwise encirclements of `-1` by the state-space Nyquist plot `ω ↦ G(i ω)`.

Reference: Åström & Murray, *Feedback Systems*, Chapter 10. -/
@[blueprint "nyq:def:ss-encirclementsCCW"
  (title := "Counterclockwise state-space Nyquist encirclements")
  (statement := /-- The counterclockwise encirclement count of $-1$ by $\omega \mapsto G(i\omega)$
    is $N_{\mathrm{CCW}} = \frac{1}{2\pi i}\int_{-\infty}^{\infty}
    \frac{\frac{d}{d\omega}(1 + G(i\omega))}{1 + G(i\omega)}\,d\omega$. -/)]
noncomputable def nyquistEncirclementsCCWLTI (sys : ContinuousLTI X Unit Unit ℝ) : ℂ :=
  (1 / (2 * Real.pi * I)) * ∫ ω : ℝ, nyquistIntegrandLTI sys ω

/-- Clockwise encirclements of `-1` by the state-space Nyquist plot `ω ↦ G(i ω)`.

Reference: Åström & Murray, *Feedback Systems*, Chapter 10. -/
@[blueprint "nyq:def:ss-encirclementsCW"
  (title := "Clockwise state-space Nyquist encirclements")
  (statement := /-- The clockwise encirclement count of $-1$ by $\omega \mapsto G(i\omega)$ is
    $N_{\mathrm{CW}} = -N_{\mathrm{CCW}}$. -/)]
noncomputable def nyquistEncirclementsCWLTI (sys : ContinuousLTI X Unit Unit ℝ) : ℂ :=
  -nyquistEncirclementsCCWLTI sys

private lemma scalar_eq_smul_one (s : ℂ) :
    Matrix.scalar X s = s • (1 : Matrix X X ℂ) := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.scalar_apply, h]

private lemma complexify_mul_rect {m k n : Type*} [Fintype k] (A : Matrix m k ℝ)
    (B : Matrix k n ℝ) : (A * B).complexify = A.complexify * B.complexify := by
  ext i j
  simp [Matrix.mul_apply, Complex.ofReal_sum]

/-- **Weinstein–Aronszajn Bridge for Return Difference:**
For a strictly proper SISO LTI system (`sys.D = 0`), at every `s : ℂ` that is not an eigenvalue of
`A`, the state-space return difference `1 + C (sI - A)⁻¹ B` equals the rational return difference
`1 + N_ol(s) / D_ol(s)`.

Reference: Zhou, Doyle & Glover, *Robust and Optimal Control*, Chapter 3. -/
@[blueprint "nyq:thm:ss-returnDiff-eq"
  (title := "State-space and rational return differences coincide")
  (statement := /-- If $D = 0$ and $D_{\mathrm{ol}}(s) \ne 0$, then
    $1 + G(s) = 1 + N_{\mathrm{ol}}(s) / D_{\mathrm{ol}}(s)$. -/)]
theorem stateSpaceReturnDiff_eq_returnDifference (sys : ContinuousLTI X Unit Unit ℝ)
    (hD : sys.D = 0) {s : ℂ} (hs : (openLoopDenom sys).eval s ≠ 0) :
    stateSpaceReturnDiff sys s =
      returnDifference (openLoopNumer sys) (openLoopDenom sys) s := by
  let M : Matrix X X ℂ := s • (1 : Matrix X X ℂ) - sys.A.complexify
  have hM_det : M.det = (openLoopDenom sys).eval s := by
    rw [openLoopDenom, Matrix.eval_charpoly, scalar_eq_smul_one]
  have hM_unit : IsUnit M.det := hM_det ▸ hs.isUnit
  have hcl_eval :
      (closedLoopMatrix sys).complexify.charpoly.eval s =
        (M + sys.B.complexify * sys.C.complexify).det := by
    rw [Matrix.eval_charpoly, scalar_eq_smul_one]
    congr 1
    simp only [closedLoopMatrix, Matrix.complexify_sub, complexify_mul_rect, M]
    abel
  have hWA :
      (M + sys.B.complexify * sys.C.complexify).det =
        M.det * (1 + sys.C.complexify * M⁻¹ * sys.B.complexify).det :=
    Matrix.det_add_mul sys.B.complexify sys.C.complexify hM_unit
  have h1x1 :
      (1 + sys.C.complexify * M⁻¹ * sys.B.complexify).det = stateSpaceReturnDiff sys s := by
    rw [Matrix.det_unique]
    simp [stateSpaceReturnDiff, stateSpaceTransfer, hD, M]
  have hcl_eq :
      (closedLoopMatrix sys).complexify.charpoly.eval s =
        (openLoopDenom sys).eval s * stateSpaceReturnDiff sys s := by
    rw [hcl_eval, hWA, hM_det, h1x1]
  have hadd : openLoopDenom sys + openLoopNumer sys =
      (closedLoopMatrix sys).complexify.charpoly :=
    closedLoopPoly_LTI sys
  rw [returnDifference_eq_div hs, hadd, hcl_eq]
  field_simp [hs]

/-- For a strictly proper SISO LTI system (`sys.D = 0`), away from the open-loop poles, the
state-space transfer function `C (sI - A)⁻¹ B` equals `evalTransfer (openLoopNumer sys)
(openLoopDenom sys) s`.

Reference: Åström & Murray, *Feedback Systems*, Chapter 9; Zhou, Doyle & Glover,
*Robust and Optimal Control*, Chapter 3. -/
@[blueprint "nyq:thm:ss-transfer-eq"
  (title := "State-space and rational transfer functions coincide")
  (statement := /-- If $D = 0$ and $D_{\mathrm{ol}}(s) \ne 0$, then
    $G(s) = N_{\mathrm{ol}}(s) / D_{\mathrm{ol}}(s)$. -/)]
theorem stateSpaceTransfer_eq_evalTransfer (sys : ContinuousLTI X Unit Unit ℝ)
    (hD : sys.D = 0) {s : ℂ} (hs : (openLoopDenom sys).eval s ≠ 0) :
    stateSpaceTransfer sys s = evalTransfer (openLoopNumer sys) (openLoopDenom sys) s := by
  have hret := stateSpaceReturnDiff_eq_returnDifference sys hD hs
  unfold stateSpaceReturnDiff returnDifference at hret
  exact add_left_cancel hret

/-- On the imaginary axis, the state-space Nyquist curve coincides with the rational Nyquist
curve whenever `D = 0` and `A` has no imaginary-axis eigenvalues. -/
@[blueprint "nyq:lem:ss-nyquistCurve-eq"
  (title := "State-space and rational Nyquist curves coincide")
  (latexEnv := "lemma")
  (statement := /-- If $D = 0$ and $A$ has no imaginary-axis eigenvalues, then
    $\mathrm{nyquistCurveLTI}(\mathrm{sys}, \omega) =
    \mathrm{nyquistCurve}(N_{\mathrm{ol}}, D_{\mathrm{ol}}, \omega)$ for all
    $\omega \in \mathbb{R}$. -/)]
lemma nyquistCurveLTI_eq (sys : ContinuousLTI X Unit Unit ℝ)
    (hD : sys.D = 0) (hOpen : NoImagAxisRoots sys.A.complexify.charpoly) (ω : ℝ) :
    nyquistCurveLTI sys ω = nyquistCurve (openLoopNumer sys) (openLoopDenom sys) ω :=
  stateSpaceTransfer_eq_evalTransfer sys hD (hOpen ω)

/-- On the imaginary axis, the state-space logarithmic-derivative integrand coincides with the
rational Nyquist integrand whenever `D = 0` and `A` has no imaginary-axis eigenvalues. -/
@[blueprint "nyq:lem:ss-nyquistIntegrand-eq"
  (title := "State-space and rational Nyquist integrands coincide")
  (latexEnv := "lemma")
  (statement := /-- If $D = 0$ and $A$ has no imaginary-axis eigenvalues, then
    $\mathrm{nyquistIntegrandLTI}(\mathrm{sys}, \omega) =
    \mathrm{nyquistIntegrand}(N_{\mathrm{ol}}, D_{\mathrm{ol}}, \omega)$ for all
    $\omega \in \mathbb{R}$. -/)]
lemma nyquistIntegrandLTI_eq (sys : ContinuousLTI X Unit Unit ℝ)
    (hD : sys.D = 0) (hOpen : NoImagAxisRoots sys.A.complexify.charpoly) (ω : ℝ) :
    nyquistIntegrandLTI sys ω =
      nyquistIntegrand (openLoopNumer sys) (openLoopDenom sys) ω := by
  have hfun :
      (fun t : ℝ => stateSpaceReturnDiff sys (I * t)) =
        fun t : ℝ => returnDifference (openLoopNumer sys) (openLoopDenom sys) (I * t) := by
    funext t
    exact stateSpaceReturnDiff_eq_returnDifference sys hD (hOpen t)
  unfold nyquistIntegrandLTI nyquistIntegrand
  rw [hfun, stateSpaceReturnDiff_eq_returnDifference sys hD (hOpen ω)]

/-- Counterclockwise encirclements of `-1` by the state-space Nyquist plot coincide with
`nyquistEncirclementsCCW (openLoopNumer sys) (openLoopDenom sys)`. -/
@[blueprint "nyq:lem:ss-encirclementsCCW-eq"
  (title := "State-space and rational counterclockwise encirclements coincide")
  (latexEnv := "lemma")
  (statement := /-- If $D = 0$ and $A$ has no imaginary-axis eigenvalues, then
    $\mathrm{nyquistEncirclementsCCWLTI}(\mathrm{sys}) =
    \mathrm{nyquistEncirclementsCCW}(N_{\mathrm{ol}}, D_{\mathrm{ol}})$. -/)]
lemma nyquistEncirclementsCCWLTI_eq (sys : ContinuousLTI X Unit Unit ℝ)
    (hD : sys.D = 0) (hOpen : NoImagAxisRoots sys.A.complexify.charpoly) :
    nyquistEncirclementsCCWLTI sys =
      nyquistEncirclementsCCW (openLoopNumer sys) (openLoopDenom sys) := by
  unfold nyquistEncirclementsCCWLTI nyquistEncirclementsCCW
  have hfun :
      nyquistIntegrandLTI sys = nyquistIntegrand (openLoopNumer sys) (openLoopDenom sys) :=
    funext (nyquistIntegrandLTI_eq sys hD hOpen)
  rw [hfun]

/-- Clockwise encirclements of `-1` by the state-space Nyquist plot coincide with
`nyquistEncirclementsCW (openLoopNumer sys) (openLoopDenom sys)`. -/
@[blueprint "nyq:lem:ss-encirclementsCW-eq"
  (title := "State-space and rational clockwise encirclements coincide")
  (latexEnv := "lemma")
  (statement := /-- If $D = 0$ and $A$ has no imaginary-axis eigenvalues, then
    $\mathrm{nyquistEncirclementsCWLTI}(\mathrm{sys}) =
    \mathrm{nyquistEncirclementsCW}(N_{\mathrm{ol}}, D_{\mathrm{ol}})$. -/)]
lemma nyquistEncirclementsCWLTI_eq (sys : ContinuousLTI X Unit Unit ℝ)
    (hD : sys.D = 0) (hOpen : NoImagAxisRoots sys.A.complexify.charpoly) :
    nyquistEncirclementsCWLTI sys =
      nyquistEncirclementsCW (openLoopNumer sys) (openLoopDenom sys) := by
  unfold nyquistEncirclementsCWLTI nyquistEncirclementsCW
  rw [nyquistEncirclementsCCWLTI_eq sys hD hOpen]

/-! ### Nyquist Stability Criterion for State-Space Systems -/

/-- **Nyquist Stability Criterion for Strictly Proper SISO State-Space Systems (CCW):**
Suppose `sys.D = 0`, and neither `A` nor the closed-loop matrix `A - B C` has eigenvalues on the
imaginary axis. Then `A - B C` is Hurwitz (`LinearSystems.IsHurwitz`) if and only if the
state-space Nyquist plot `ω ↦ C (i ω I - A)⁻¹ B` encircles `-1` counterclockwise `P` times,
where `P = rhpEigenvalueCount sys.A`.

Reference: Åström & Murray, *Feedback Systems*, Chapter 10; Zhou, Doyle & Glover,
*Robust and Optimal Control*, Chapter 3. -/
@[blueprint "nyq:thm:ss-criterion-ccw"
  (title := "State-space Nyquist stability criterion (counterclockwise)")
  (statement := /-- Let $(A, B, C, 0)$ be a strictly proper SISO LTI system such that neither
    $A$ nor $A - BC$ has imaginary-axis eigenvalues. Then $A - BC$ is Hurwitz
    (\cref{def:stability-isHurwitz}) if and only if
    $\mathrm{nyquistEncirclementsCCWLTI}(\mathrm{sys}) = P$, where
    $P = \mathrm{rhpEigenvalueCount}(A)$. -/)]
theorem nyquist_stability_criterion_LTI (sys : ContinuousLTI X Unit Unit ℝ)
    (hD : sys.D = 0)
    (hOpen : NoImagAxisRoots sys.A.complexify.charpoly)
    (hClosed : NoImagAxisRoots (closedLoopMatrix sys).complexify.charpoly) :
    LinearSystems.IsHurwitz (closedLoopMatrix sys) ↔
      nyquistEncirclementsCCWLTI sys = (rhpEigenvalueCount sys.A : ℂ) := by
  have hClosed' : NoImagAxisRoots (openLoopDenom sys + openLoopNumer sys) := by
    change NoImagAxisRoots (closedLoopPoly (openLoopNumer sys) (openLoopDenom sys))
    rwa [closedLoopPoly_LTI sys]
  rw [isHurwitz_iff_charpoly_isHurwitzPoly, ← closedLoopPoly_LTI sys]
  change IsHurwitzPoly (openLoopDenom sys + openLoopNumer sys) ↔ _
  rw [nyquist_stability_criterion (openLoopNumer sys) (openLoopDenom sys)
    (isProperNonDegenerate_LTI sys) hOpen hClosed']
  rw [nyquistEncirclementsCCWLTI_eq sys hD hOpen]
  rfl

/-- **Nyquist Stability Criterion for Strictly Proper SISO State-Space Systems (CW):**
`A - B C` is Hurwitz if and only if the state-space Nyquist plot encircles `-1` clockwise
`-P` times (i.e. `P` counterclockwise encirclements), where `P = rhpEigenvalueCount sys.A`.

Reference: Åström & Murray, *Feedback Systems*, Chapter 10; Zhou, Doyle & Glover,
*Robust and Optimal Control*, Chapter 3. -/
@[blueprint "nyq:thm:ss-criterion-cw"
  (title := "State-space Nyquist stability criterion (clockwise)")
  (statement := /-- Let $(A, B, C, 0)$ be a strictly proper SISO LTI system such that neither
    $A$ nor $A - BC$ has imaginary-axis eigenvalues. Then $A - BC$ is Hurwitz
    (\cref{def:stability-isHurwitz}) if and only if
    $\mathrm{nyquistEncirclementsCWLTI}(\mathrm{sys}) = -P$, where
    $P = \mathrm{rhpEigenvalueCount}(A)$. -/)]
theorem nyquist_stability_criterion_cw_LTI (sys : ContinuousLTI X Unit Unit ℝ)
    (hD : sys.D = 0)
    (hOpen : NoImagAxisRoots sys.A.complexify.charpoly)
    (hClosed : NoImagAxisRoots (closedLoopMatrix sys).complexify.charpoly) :
    LinearSystems.IsHurwitz (closedLoopMatrix sys) ↔
      nyquistEncirclementsCWLTI sys = -(rhpEigenvalueCount sys.A : ℂ) := by
  rw [nyquist_stability_criterion_LTI sys hD hOpen hClosed]
  unfold nyquistEncirclementsCWLTI
  constructor
  · intro h
    rw [h]
  · intro h
    linear_combination -h

/-- **Open-Loop Stable State-Space Nyquist Criterion (CCW):**
If `sys.A` is Hurwitz, `sys.D = 0`, and `A - B C` has no imaginary-axis eigenvalues, then
`A - B C` is Hurwitz if and only if the state-space Nyquist plot makes `0` counterclockwise
encirclements of `-1`.

Reference: Åström & Murray, *Feedback Systems*, Chapter 10; Zhou, Doyle & Glover,
*Robust and Optimal Control*, Chapter 3. -/
@[blueprint "nyq:thm:ss-openLoopStable-ccw"
  (title := "Open-loop stable state-space Nyquist criterion (counterclockwise)")
  (statement := /-- If $A$ is Hurwitz, $D = 0$, and $A - BC$ has no imaginary-axis eigenvalues,
    then $A - BC$ is Hurwitz if and only if
    $\mathrm{nyquistEncirclementsCCWLTI}(\mathrm{sys}) = 0$. -/)]
theorem nyquist_openLoopStable_LTI (sys : ContinuousLTI X Unit Unit ℝ)
    (hHurwitz : LinearSystems.IsHurwitz sys.A)
    (hD : sys.D = 0)
    (hClosed : NoImagAxisRoots (closedLoopMatrix sys).complexify.charpoly) :
    LinearSystems.IsHurwitz (closedLoopMatrix sys) ↔
      nyquistEncirclementsCCWLTI sys = 0 := by
  have hHurwitzPoly : IsHurwitzPoly sys.A.complexify.charpoly :=
    (isHurwitz_iff_charpoly_isHurwitzPoly sys.A).mp hHurwitz
  have hOpen : NoImagAxisRoots sys.A.complexify.charpoly := by
    intro ω hzero
    have hlt := hHurwitzPoly.2 (I * (ω : ℂ)) hzero
    simp at hlt
  have hrhp : rhpEigenvalueCount sys.A = 0 :=
    (isHurwitz_iff_rhpEigenvalueCount_eq_zero sys.A hOpen).mp hHurwitz
  rw [nyquist_stability_criterion_LTI sys hD hOpen hClosed, hrhp]
  simp

/-- **Open-Loop Stable State-Space Nyquist Criterion (CW):**
If `sys.A` is Hurwitz, `sys.D = 0`, and `A - B C` has no imaginary-axis eigenvalues, then
`A - B C` is Hurwitz if and only if the state-space Nyquist plot makes `0` clockwise
encirclements of `-1`.

Reference: Åström & Murray, *Feedback Systems*, Chapter 10; Zhou, Doyle & Glover,
*Robust and Optimal Control*, Chapter 3. -/
@[blueprint "nyq:thm:ss-openLoopStable-cw"
  (title := "Open-loop stable state-space Nyquist criterion (clockwise)")
  (statement := /-- If $A$ is Hurwitz, $D = 0$, and $A - BC$ has no imaginary-axis eigenvalues,
    then $A - BC$ is Hurwitz if and only if
    $\mathrm{nyquistEncirclementsCWLTI}(\mathrm{sys}) = 0$. -/)]
theorem nyquist_openLoopStable_cw_LTI (sys : ContinuousLTI X Unit Unit ℝ)
    (hHurwitz : LinearSystems.IsHurwitz sys.A)
    (hD : sys.D = 0)
    (hClosed : NoImagAxisRoots (closedLoopMatrix sys).complexify.charpoly) :
    LinearSystems.IsHurwitz (closedLoopMatrix sys) ↔
      nyquistEncirclementsCWLTI sys = 0 := by
  rw [nyquist_openLoopStable_LTI sys hHurwitz hD hClosed]
  unfold nyquistEncirclementsCWLTI
  simp

/-- **Exponential Decay from the Nyquist Encirclement Condition:**
When a strictly proper SISO LTI system satisfies the Nyquist encirclement condition
`N_CW = -P` (with no open-loop or closed-loop eigenvalues on the imaginary axis), the closed-loop
state-transition operator `e^{(A - B C) t}` decays exponentially in the Euclidean operator norm:
`‖toEuclideanCLM (exp (t • (A - B C)))‖ ≤ k * exp (-γ * t)` for all `t ≥ 0`.

Reference: Åström & Murray, *Feedback Systems*, Chapter 10; Hespanha, *Linear Systems Theory*
(2nd ed.), Chapter 8, Theorem 8.1. -/
@[blueprint "nyq:thm:ss-expDecay"
  (title := "Exponential decay of the closed-loop state from the Nyquist criterion")
  (statement := /-- Let $(A, B, C, 0)$ be a strictly proper SISO LTI system such that neither
    $A$ nor $A - BC$ has imaginary-axis eigenvalues. If
    $\mathrm{nyquistEncirclementsCWLTI}(\mathrm{sys}) = -\mathrm{rhpEigenvalueCount}(A)$,
    then there exist $k > 0$ and $\gamma > 0$ such that
    $\|e^{t(A - BC)}\|_{\mathrm{op}} \le k e^{-\gamma t}$ for all $t \ge 0$. -/)]
theorem nyquist_expDecay_LTI (sys : ContinuousLTI X Unit Unit ℝ)
    (hD : sys.D = 0)
    (hOpen : NoImagAxisRoots sys.A.complexify.charpoly)
    (hClosed : NoImagAxisRoots (closedLoopMatrix sys).complexify.charpoly)
    (hNyq : nyquistEncirclementsCWLTI sys = -(rhpEigenvalueCount sys.A : ℂ)) :
    ∃ k > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ t : ℝ, 0 ≤ t →
      ‖toEuclideanCLM (n := X) (𝕜 := ℝ) (NormedSpace.exp (t • closedLoopMatrix sys))‖ ≤
        k * Real.exp (-γ * t) := by
  have hHurwitz := (nyquist_stability_criterion_cw_LTI sys hD hOpen hClosed).mpr hNyq
  exact hHurwitz.exists_norm_toEuclideanCLM_exp_le

end LinearSystems.FrequencyDomain
