/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Contraction.Norms.Defs
public import ControlLib.Analysis.Norm
public import ControlLib.MatrixAlgebra.Complexify
public import ControlLib.MatrixAlgebra.Metzler
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Architect
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Eigenpairs, the spectrum and `λ_max`

An eigenpair is a pair `(μ, v)` with `A *ᵥ v = μ • v`.  The first part records what the elementary
operations on `A` do to it: shifting by a multiple of the identity shifts the eigenvalue, scaling
scales it, taking powers powers it, and the kernel spelling used by the Hautus/PBH tests is the
same statement rearranged.  All of it holds over an arbitrary commutative ring, except
`mem_spectrum_iff_exists_eigenpair`, which identifies the spectrum of a matrix over a field with
its eigenvalues.

The second part is about real spectra.  A real matrix `S` is *symmetrizable*
(`Matrix.IsPosDefSymmetrizable`) when `S P` is symmetric for some `P ≻ 0`.  Such an `S` is similar
to the symmetric matrix `P^{-½} (S P) P^{-½}`, so its spectrum is real; symmetric matrices are the
case `P = I`.  `Matrix.lambdaMax` and `Matrix.lambdaMin` are defined for every real matrix as its
largest and smallest real eigenvalue; on symmetrizable matrices they are the largest and smallest
eigenvalue, and a symmetric `S` satisfies `λ_min(S) I ≤ S ≤ λ_max(S) I` in the Loewner order.
On positive semidefinite matrices both are nonnegative, and on positive definite ones `λ_min` is
positive.  A real number is an eigenvalue of `S.complexify` iff it is a real eigenvalue of `S`
(`ofReal_mem_spectrum_complexify_iff`), so the complex spectrum of a symmetric `S` is its real
spectrum (`spectrum_complexify_of_isHermitian`).

The third part defines, for every real square matrix, the spectral radius
`Matrix.realSpectralRadius A = max {‖ν‖ | ν ∈ σ(A)}` and the spectral abscissa
`Matrix.spectralAbscissa A = max {Re ν | ν ∈ σ(A)}`, real numbers taken over the complex spectrum
`spectrum ℂ A.complexify` (both are `0` for the empty matrix).  Mathlib's `spectralRadius` takes
values in `ℝ≥0∞`; `ofReal_realSpectralRadius` relates the two.  A shift `A + γ I` shifts the
spectrum and the spectral abscissa by `γ`.  A `2 × 2` matrix with real eigenvalues
(`tr(A)² - 4 det(A) ≥ 0`) has `α(A) = (tr(A) + √(tr(A)² - 4 det(A))) / 2`.

The fourth part compares the spectrum with norms (the bridges `IsHurwitz ↔ α(A) < 0` and
`IsSchur ↔ ρ(A) < 1` are in `HurwitzLogNorm.lean` and `Schur.lean`, which import this file).  For
every norm `N` on `ℝⁿ`, the spectral
radius is at most the induced norm `N.opNorm A`, and the spectral abscissa lies between
`-N.logNorm (-A)` and the log norm `N.logNorm A`; for a monotonic norm and a diagonal matrix the
induced norm and the log norm are the largest modulus and the largest diagonal entry.  The spectral
radius, and the induced norm in a monotonic norm, do not decrease when `A` is replaced by its
entrywise absolute value `A.map fun a => |a|`; the log norm in a monotonic norm does not decrease
when `A` is replaced by its Metzler majorant; none of them decreases when a nonnegative matrix is
added.

Reference: standard linear algebra.
-/

@[expose] public section

namespace Matrix

section Eigenpair

variable {R : Type*} [CommRing R] {X : Type*} [Fintype X]
variable {A : Matrix X X R} {μ : R} {v : X → R}

/-- Scaling a matrix scales its eigenvalues. -/
@[blueprint "lem:smul-mulVec-eigenpair"
  (title := "A scalar multiple scales the eigenvalues")
  (latexEnv := "lemma")
  (statement := /-- If $Av = \mu v$ then $(cA)v = (c\mu)v$. -/)]
lemma smul_mulVec_of_mulVec_eq_smul (h : A *ᵥ v = μ • v) (c : R) :
    (c • A) *ᵥ v = (c * μ) • v := by
  rw [Matrix.smul_mulVec, h, smul_smul]

variable [DecidableEq X]

/-- Powers of a matrix power its eigenvalues. -/
@[blueprint "lem:pow-mulVec-eigenpair"
  (title := "Powers power the eigenvalues")
  (latexEnv := "lemma")
  (statement := /-- If $Av = \mu v$ then $A^{k}v = \mu^{k}v$ for every $k$. -/)]
lemma pow_mulVec_of_mulVec_eq_smul (h : A *ᵥ v = μ • v) : ∀ k : ℕ, A ^ k *ᵥ v = μ ^ k • v
  | 0 => by simp
  | k + 1 => by
      calc A ^ (k + 1) *ᵥ v = A ^ k *ᵥ (A *ᵥ v) := by rw [pow_succ, Matrix.mulVec_mulVec]
        _ = μ ^ (k + 1) • v := by
            rw [h, mulVec_smul, pow_mulVec_of_mulVec_eq_smul h k, smul_smul, pow_succ,
              mul_comm]

/-- A scalar shift shifts the eigenvalues, leaving the eigenvectors alone. -/
@[blueprint "lem:mulVec-add-smul-one"
  (title := "A scalar shift shifts the eigenvalues")
  (latexEnv := "lemma")
  (statement := /-- For a square matrix $A$ over a commutative ring and scalars
    $\alpha, \mu$, a vector $v$ satisfies $(A + \alpha I)v = (\mu + \alpha)v$ if and only if
    $Av = \mu v$. -/)]
lemma mulVec_add_smul_one_eq_smul_iff (A : Matrix X X R) (α μ : R) (v : X → R) :
    (A + α • (1 : Matrix X X R)) *ᵥ v = (μ + α) • v ↔ A *ᵥ v = μ • v := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, add_smul]
  exact add_left_inj _

/-- The kernel spelling of an eigenpair, as the Hautus and PBH tests write it. -/
@[blueprint "lem:mulVec-sub-smul-one-eq-zero"
  (title := "The kernel form of an eigenpair")
  (latexEnv := "lemma")
  (statement := /-- $(\mu I - A)v = 0$ if and only if $Av = \mu v$. -/)]
lemma mulVec_sub_smul_one_eq_zero_iff (A : Matrix X X R) (μ : R) (v : X → R) :
    (μ • (1 : Matrix X X R) - A) *ᵥ v = 0 ↔ A *ᵥ v = μ • v := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
  exact eq_comm

/-- If `B A = 1`, an eigenpair `(ν, v)` of `A` has `ν ≠ 0`, and `(ν⁻¹, v)` is an eigenpair of
`B`. -/
private lemma mulVec_eq_inv_smul_of_mul_eq_one {K : Type*} [Field K] {A B : Matrix X X K}
    (hBA : B * A = 1) {ν : K} {v : X → K} (hv0 : v ≠ 0) (hv : A *ᵥ v = ν • v) :
    ν ≠ 0 ∧ B *ᵥ v = ν⁻¹ • v := by
  have hinv : B *ᵥ (A *ᵥ v) = v := by rw [mulVec_mulVec, hBA, one_mulVec]
  have hν0 : ν ≠ 0 := by
    rintro rfl
    rw [hv, zero_smul, mulVec_zero] at hinv
    exact hv0 hinv.symm
  refine ⟨hν0, ?_⟩
  rw [← inv_smul_smul₀ hν0 (B *ᵥ v), ← mulVec_smul, ← hv, hinv]

/-- Over a field, membership in the spectrum of a matrix is exactly having an eigenvector. -/
@[blueprint "lem:mem-spectrum-iff-exists-eigenpair"
  (title := "The spectrum of a matrix is its set of eigenvalues")
  (latexEnv := "lemma")
  (statement := /-- For a square matrix $M$ over a field $K$, $\mu \in \sigma(M)$ if and only if
    $Mv = \mu v$ for some $v \ne 0$. -/)]
lemma mem_spectrum_iff_exists_eigenpair {K : Type*} [Field K]
    (M : Matrix X X K) (μ : K) :
    μ ∈ spectrum K M ↔ ∃ v : X → K, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, by simpa [Matrix.toLin'_apply'] using hv.apply_eq_smul⟩
  · rintro ⟨v, hv0, hv⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv0⟩
    rw [Module.End.mem_eigenspace_iff]
    simpa [Matrix.toLin'_apply'] using hv

/-- The eigenvalues of a real `2 × 2` matrix are the roots of its characteristic polynomial
`s² - tr(A) s + det(A)`. -/
@[blueprint "lem:exists-eigenpair-fin-two-iff"
  (title := "Eigenvalues of a $2 \\times 2$ matrix")
  (latexEnv := "lemma")
  (statement := /-- For $A \in \mathbb{R}^{2 \times 2}$ and $\mu \in \mathbb{C}$, there is
    $v \in \mathbb{C}^{2}$, $v \ne 0$, with $Av = \mu v$ if and only if
    \[
      \mu^{2} - \operatorname{tr}(A)\,\mu + \det(A) = 0.
    \] -/)
  (proof := /-- By \cref{lem:mem-spectrum-iff-exists-eigenpair}, such a $v$ exists if and only if
    $\mu I - A$ is singular, that is, $\det(\mu I - A) = 0$.  For
    $A = \begin{bmatrix} a & b \\ c & d \end{bmatrix}$,
    $\det(\mu I - A) = (\mu - a)(\mu - d) - bc = \mu^{2} - (a + d)\mu + (ad - bc)$. -/)]
lemma exists_eigenpair_fin_two_iff (A : Matrix (Fin 2) (Fin 2) ℝ) (μ : ℂ) :
    (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ A.complexify *ᵥ v = μ • v) ↔
      μ ^ 2 - A.trace * μ + A.det = 0 := by
  rw [← mem_spectrum_iff_exists_eigenpair, spectrum.mem_iff, isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, Algebra.algebraMap_eq_smul_one, det_fin_two, trace_fin_two,
    det_fin_two]
  simp only [Fin.isValue, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul,
    mul_one, complexify_apply, ne_eq, zero_ne_one, not_false_eq_true, one_apply_ne, mul_zero,
    zero_sub, one_ne_zero, mul_neg, neg_mul, neg_neg, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_mul]
  constructor <;> intro h <;> linear_combination h

end Eigenpair

section RealSpectrum

variable {n : Type*} [Fintype n]

/-- `S` is *symmetrizable* by a positive definite matrix: `S P` is symmetric for some `P ≻ 0`.  Then
`S` is similar to a symmetric matrix, so its spectrum is real. -/
@[blueprint "def:isPosDefSymmetrizable"
  (title := "Symmetrizable matrix")
  (statement := /-- A matrix $S \in \mathbb{R}^{n \times n}$ is \emph{symmetrizable} if $S P$ is
    symmetric for some $P \succ 0$.  Then $S$ is similar to the symmetric matrix
    $P^{-1/2} (S P) P^{-1/2}$, so its eigenvalues are real.  Symmetric matrices are the case
    $P = I$. -/)]
def IsPosDefSymmetrizable (S : Matrix n n ℝ) : Prop :=
  ∃ P : Matrix n n ℝ, P.PosDef ∧ (S * P).IsHermitian

/-- A symmetric matrix is symmetrizable, with `P = I`. -/
theorem IsHermitian.isPosDefSymmetrizable {S : Matrix n n ℝ} (hS : S.IsHermitian) :
    S.IsPosDefSymmetrizable := by
  classical
  exact ⟨1, PosDef.one, by rwa [Matrix.mul_one]⟩

variable [DecidableEq n]

/-- `λ_max(S)`: the largest real eigenvalue of `S`, the supremum of its real spectrum (`0` if it
has none).  For a symmetrizable `S` the spectrum is real, and this is its largest eigenvalue. -/
@[blueprint "def:lambdaMax"
  (title := "Largest eigenvalue")
  (statement := /-- For $S \in \mathbb{R}^{n \times n}$, $\lambda_{\max}(S)$ is the largest real
    eigenvalue of $S$.  For a symmetrizable $S$ (\cref{def:isPosDefSymmetrizable}) every
    eigenvalue is real, and $\lambda_{\max}(S)$ is its largest eigenvalue. -/)]
noncomputable def lambdaMax (S : Matrix n n ℝ) : ℝ :=
  sSup (spectrum ℝ S)

/-- The empty matrix has no eigenvalue, so its `λ_max` is `0`. -/
@[simp]
theorem lambdaMax_of_isEmpty [IsEmpty n] (S : Matrix n n ℝ) : S.lambdaMax = 0 := by
  simp [lambdaMax, spectrum.of_subsingleton]

/-- Every real eigenvalue of `S` is at most `λ_max(S)`. -/
theorem le_lambdaMax (S : Matrix n n ℝ) {μ : ℝ} (hμ : μ ∈ spectrum ℝ S) : μ ≤ S.lambdaMax :=
  le_csSup S.finite_real_spectrum.bddAbove hμ

/-- When `S` has a real eigenvalue, `λ_max(S) ≤ c` exactly when every real eigenvalue of `S` is
at most `c`. -/
theorem lambdaMax_le_iff {S : Matrix n n ℝ} (hS : (spectrum ℝ S).Nonempty) {c : ℝ} :
    S.lambdaMax ≤ c ↔ ∀ μ ∈ spectrum ℝ S, μ ≤ c :=
  csSup_le_iff S.finite_real_spectrum.bddAbove hS

/-- `λ_min(S)`: the smallest real eigenvalue of `S`, the infimum of its real spectrum (`0` if it
has none).  For a symmetrizable `S` the spectrum is real, and this is its smallest eigenvalue. -/
@[blueprint "def:lambdaMin"
  (title := "Smallest eigenvalue")
  (statement := /-- For $S \in \mathbb{R}^{n \times n}$, $\lambda_{\min}(S)$ is the smallest real
    eigenvalue of $S$.  For a symmetrizable $S$ (\cref{def:isPosDefSymmetrizable}) every
    eigenvalue is real, and $\lambda_{\min}(S)$ is its smallest eigenvalue. -/)]
noncomputable def lambdaMin (S : Matrix n n ℝ) : ℝ :=
  sInf (spectrum ℝ S)

/-- The largest eigenvalue of a positive semidefinite matrix is nonnegative. -/
@[blueprint "lem:lambdaMax-nonneg"
  (title := "The largest eigenvalue of a positive semidefinite matrix is nonnegative")
  (latexEnv := "lemma")
  (statement := /-- For a positive semidefinite $S \in \mathbb{R}^{n \times n}$,
    $\lambda_{\max}(S) \ge 0$ (\cref{def:lambdaMax}). -/)
  (proof := /-- The spectrum of a positive semidefinite matrix is nonnegative. -/)]
theorem lambdaMax_nonneg {S : Matrix n n ℝ}
    (hS : S.PosSemidef) :
    0 ≤ lambdaMax S :=
  Real.sSup_nonneg fun _ hμ => (posSemidef_iff_isHermitian_and_spectrum_nonneg.mp hS).2 hμ

/-- The smallest eigenvalue of a positive semidefinite matrix is nonnegative. -/
@[blueprint "lem:lambdaMin-nonneg"
  (title := "The smallest eigenvalue of a positive semidefinite matrix is nonnegative")
  (latexEnv := "lemma")
  (statement := /-- For a positive semidefinite $S \in \mathbb{R}^{n \times n}$,
    $\lambda_{\min}(S) \ge 0$ (\cref{def:lambdaMin}). -/)
  (proof := /-- The spectrum of a positive semidefinite matrix is nonnegative. -/)]
theorem lambdaMin_nonneg {S : Matrix n n ℝ}
    (hS : S.PosSemidef) :
    0 ≤ lambdaMin S :=
  Real.sInf_nonneg fun _ hμ => (posSemidef_iff_isHermitian_and_spectrum_nonneg.mp hS).2 hμ

open scoped MatrixOrder in
/-- The smallest eigenvalue of a positive definite matrix is positive. -/
@[blueprint "lem:lambdaMin-pos"
  (title := "The smallest eigenvalue of a positive definite matrix is positive")
  (latexEnv := "lemma")
  (statement := /-- For a positive definite $S \in \mathbb{R}^{n \times n}$, $n \ge 1$,
    $\lambda_{\min}(S) > 0$ (\cref{def:lambdaMin}). -/)
  (proof := /-- The spectrum is finite and nonempty, so its infimum is an eigenvalue, and the
    eigenvalues of a positive definite matrix are positive. -/)]
theorem lambdaMin_pos [Nonempty n] {S : Matrix n n ℝ}
    (hS : S.PosDef) :
    0 < lambdaMin S :=
  hS.isStrictlyPositive.spectrum_pos <| Set.Nonempty.csInf_mem
    ⟨_, hS.isHermitian.eigenvalues_mem_spectrum_real (Classical.arbitrary n)⟩
    S.finite_real_spectrum

open scoped MatrixOrder in
/-- A symmetric matrix lies below its largest eigenvalue: `S ≤ λ_max(S) I` in the Loewner
order. -/
@[blueprint "lem:le-lambdaMax-smul-one"
  (title := "A symmetric matrix lies below its largest eigenvalue")
  (latexEnv := "lemma")
  (statement := /-- For a symmetric $S \in \mathbb{R}^{n \times n}$,
    $S \preceq \lambda_{\max}(S) I_n$ (\cref{def:lambdaMax}). -/)
  (proof := /-- For a symmetric matrix, $S \preceq c I_n$ if and only if every eigenvalue of $S$
    is at most $c$, and every eigenvalue is at most $\lambda_{\max}(S)$. -/)]
theorem le_lambdaMax_smul_one {S : Matrix n n ℝ}
    (hS : S.IsHermitian) :
    S ≤ lambdaMax S • 1 := by
  rw [← Algebra.algebraMap_eq_smul_one, le_algebraMap_iff_spectrum_le hS.isSelfAdjoint]
  exact fun μ hμ => S.le_lambdaMax hμ

open scoped MatrixOrder in
/-- A symmetric matrix lies below every upper bound of its largest eigenvalue:
`λ_max(S) ≤ c` gives `S ≤ c I` in the Loewner order. -/
@[blueprint "lem:le-smul-one-of-lambdaMax-le"
  (title := "Upper bounds of the largest eigenvalue")
  (latexEnv := "lemma")
  (statement := /-- For a symmetric $S \in \mathbb{R}^{n \times n}$ and $c \in \mathbb{R}$ with
    $\lambda_{\max}(S) \le c$ (\cref{def:lambdaMax}), $S \preceq c I_n$. -/)
  (proof := /-- $S \preceq \lambda_{\max}(S) I_n \preceq c I_n$
    (\cref{lem:le-lambdaMax-smul-one}). -/)]
theorem le_smul_one_of_lambdaMax_le {S : Matrix n n ℝ} {c : ℝ}
    (hS : S.IsHermitian)
    (h : lambdaMax S ≤ c) :
    S ≤ c • 1 :=
  (le_lambdaMax_smul_one hS).trans (smul_le_smul_of_nonneg_right h zero_le_one)

open scoped MatrixOrder in
/-- A symmetric matrix lies above its smallest eigenvalue: `λ_min(S) I ≤ S` in the Loewner
order. -/
@[blueprint "lem:lambdaMin-smul-one-le"
  (title := "A symmetric matrix lies above its smallest eigenvalue")
  (latexEnv := "lemma")
  (statement := /-- For a symmetric $S \in \mathbb{R}^{n \times n}$,
    $\lambda_{\min}(S) I_n \preceq S$ (\cref{def:lambdaMin}). -/)
  (proof := /-- For a symmetric matrix, $c I_n \preceq S$ if and only if every eigenvalue of $S$
    is at least $c$, and every eigenvalue is at least $\lambda_{\min}(S)$, the infimum of the
    finite spectrum. -/)]
theorem lambdaMin_smul_one_le {S : Matrix n n ℝ}
    (hS : S.IsHermitian) :
    lambdaMin S • 1 ≤ S := by
  rw [← Algebra.algebraMap_eq_smul_one, algebraMap_le_iff_le_spectrum hS.isSelfAdjoint]
  exact fun μ hμ => csInf_le S.finite_real_spectrum.bddBelow hμ

/-- A real number is an eigenvalue of the complexification iff it is a real eigenvalue. -/
@[blueprint "lem:ofReal-mem-spectrum-complexify-iff"
  (title := "Real eigenvalues of a real matrix")
  (latexEnv := "lemma")
  (statement := /-- For $S \in \mathbb{R}^{n \times n}$ and $r \in \mathbb{R}$, $r$ is an
    eigenvalue of $S$ as a complex matrix if and only if $r$ is a real eigenvalue of $S$. -/)
  (proof := /-- Both conditions say that $r$ is a root of the characteristic polynomial of $S$.
    Mapping a real polynomial to $\mathbb{C}$ keeps its real roots. -/)]
theorem ofReal_mem_spectrum_complexify_iff (S : Matrix n n ℝ) (r : ℝ) :
    (r : ℂ) ∈ spectrum ℂ S.complexify ↔ r ∈ spectrum ℝ S := by
  classical
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly,
    complexify_eq_map, charpoly_map]
  exact Polynomial.isRoot_map_iff (algebraMap ℝ ℂ).injective

/-- For a real symmetric matrix, the spectrum of the complexification is the real spectrum. -/
@[blueprint "lem:spectrum-complexify-of-isHermitian"
  (title := "The spectrum of a real symmetric matrix is real")
  (latexEnv := "lemma")
  (statement := /-- For a symmetric $S \in \mathbb{R}^{n \times n}$, the complex spectrum of
    $S$ is the image in $\mathbb{C}$ of its real spectrum. -/)
  (proof := /-- As a complex matrix $S$ is Hermitian, so its eigenvalues are real. Apply
    \cref{lem:ofReal-mem-spectrum-complexify-iff}. -/)]
theorem spectrum_complexify_of_isHermitian {S : Matrix n n ℝ} (hS : S.IsHermitian) :
    spectrum ℂ S.complexify = (↑) '' spectrum ℝ S := by
  have hC : S.complexify.IsHermitian := by
    rw [IsHermitian, complexify_conjTranspose, hS.isSymm.eq]
  ext z
  constructor
  · intro hz
    have hz' := hz
    rw [hC.spectrum_eq_image_range] at hz'
    obtain ⟨r, -, rfl⟩ := hz'
    exact ⟨r, (ofReal_mem_spectrum_complexify_iff S r).1 hz, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact (ofReal_mem_spectrum_complexify_iff S r).2 hr

end RealSpectrum

section SpectralRadius

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The **spectral radius** `ρ(A)` of a real square matrix: the largest modulus of a complex
eigenvalue, `max {‖ν‖ | ν ∈ σ(A)}` over the spectrum of `A.complexify` (`0` for the empty
matrix).  Real-valued, unlike Mathlib's `spectralRadius`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.3.4. -/
@[blueprint "ctds:sec:spectral:spectral-radius"
  (title := "Spectral radius")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$ with spectrum
    $\sigma(A) \subseteq \mathbb{C}$, the set of its eigenvalues, the \emph{spectral radius} is
    $\rho(A) = \max \{ |\nu| : \nu \in \sigma(A) \} \ge 0$ (and $\rho(A) = 0$ for $n = 0$).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.3.4. -/)]
noncomputable def realSpectralRadius (A : Matrix n n ℝ) : ℝ :=
  sSup ((fun ν : ℂ => ‖ν‖) '' spectrum ℂ A.complexify)

/-- The spectral radius of the empty matrix is `0`. -/
@[simp]
theorem realSpectralRadius_of_isEmpty [IsEmpty n] (A : Matrix n n ℝ) :
    A.realSpectralRadius = 0 := by
  simp [realSpectralRadius, spectrum.of_subsingleton]

/-- The spectral radius is nonnegative. -/
theorem realSpectralRadius_nonneg (A : Matrix n n ℝ) : 0 ≤ A.realSpectralRadius :=
  Real.sSup_nonneg fun _ ⟨ν, _, h⟩ => h ▸ norm_nonneg ν

/-- A nonempty matrix has an eigenvalue whose modulus is the spectral radius. -/
theorem exists_mem_spectrum_norm_eq_realSpectralRadius [Nonempty n] (A : Matrix n n ℝ) :
    ∃ ν ∈ spectrum ℂ A.complexify, ‖ν‖ = A.realSpectralRadius :=
  ((spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ A.complexify).image _).csSup_mem
    ((finite_spectrum _).image _)

/-- A matrix and its transpose have the same spectral radius. -/
@[simp]
theorem realSpectralRadius_transpose (A : Matrix n n ℝ) :
    Aᵀ.realSpectralRadius = A.realSpectralRadius := by
  simp only [realSpectralRadius, complexify_transpose, spectrum_transpose]

/-- The **spectral abscissa** `α(A)` of a real square matrix: the largest real part of a complex
eigenvalue, `max {Re ν | ν ∈ σ(A)}` over the spectrum of `A.complexify` (`0` for the empty
matrix).

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.3.4. -/
@[blueprint "ctds:sec:spectral:spectral-abscissa"
  (title := "Spectral abscissa")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$ with spectrum
    $\sigma(A) \subseteq \mathbb{C}$, the \emph{spectral abscissa} is
    $\alpha(A) = \max \{ \operatorname{Re}(\nu) : \nu \in \sigma(A) \} \in \mathbb{R}$ (and
    $\alpha(A) = 0$ for $n = 0$).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.3.4. -/)]
noncomputable def spectralAbscissa (A : Matrix n n ℝ) : ℝ :=
  sSup (Complex.re '' spectrum ℂ A.complexify)

/-- The spectral abscissa of the empty matrix is `0`. -/
@[simp]
theorem spectralAbscissa_of_isEmpty [IsEmpty n] (A : Matrix n n ℝ) :
    A.spectralAbscissa = 0 := by
  simp [spectralAbscissa, spectrum.of_subsingleton]

/-- A nonempty matrix has an eigenvalue whose real part is the spectral abscissa. -/
theorem exists_mem_spectrum_re_eq_spectralAbscissa [Nonempty n] (A : Matrix n n ℝ) :
    ∃ ν ∈ spectrum ℂ A.complexify, ν.re = A.spectralAbscissa :=
  ((spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ A.complexify).image _).csSup_mem
    ((finite_spectrum _).image _)

/-- A matrix and its transpose have the same spectral abscissa. -/
@[simp]
theorem spectralAbscissa_transpose (A : Matrix n n ℝ) :
    Aᵀ.spectralAbscissa = A.spectralAbscissa := by
  simp only [spectralAbscissa, complexify_transpose, spectrum_transpose]

/-- The spectral radius `ρ(A)` is Mathlib's `ℝ≥0∞`-valued spectral radius of `A.complexify`. -/
@[blueprint "lem:ofReal-realSpectralRadius"
  (title := "The spectral radius as Mathlib's spectral radius")
  (latexEnv := "lemma")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$, $\rho(A)$
    (\cref{ctds:sec:spectral:spectral-radius}) equals the spectral radius
    $\sup_{\nu \in \sigma(A)} |\nu| \in [0, \infty]$ of $A$ as an element of the algebra
    $\mathbb{C}^{n \times n}$. -/)
  (proof := /-- The spectrum of a complex matrix is finite (the roots of its characteristic
    polynomial).  Both sides are the supremum of $|\nu|$ over it, a maximum when the spectrum is
    nonempty; when it is empty both are $0$. -/)]
theorem ofReal_realSpectralRadius (A : Matrix n n ℝ) :
    ENNReal.ofReal A.realSpectralRadius = spectralRadius ℂ A.complexify := by
  have hfin : ((fun ν : ℂ => ‖ν‖) '' spectrum ℂ A.complexify).Finite :=
    (finite_spectrum _).image _
  rw [spectralRadius_eq_of_unital]
  refine le_antisymm ?_ (iSup₂_le fun ν hν => ?_)
  · rcases isEmpty_or_nonempty n with hn | hn
    · simp
    · obtain ⟨ν, hν, hρ⟩ := A.exists_mem_spectrum_norm_eq_realSpectralRadius
      rw [← hρ, ofReal_norm, eNorm_eq_nnNorm]
      exact le_iSup₂ (f := fun k _ => (‖k‖₊ : ENNReal)) ν hν
  · rw [← eNorm_eq_nnNorm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (le_csSup hfin.bddAbove (Set.mem_image_of_mem _ hν))

/-- Every complex eigenvalue of `A` has modulus at most the spectral radius `ρ(A)`. -/
@[blueprint "lem:norm-le-realSpectralRadius"
  (title := "Eigenvalues are bounded by the spectral radius")
  (latexEnv := "lemma")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$ and every eigenvalue
    $\nu \in \sigma(A) \subseteq \mathbb{C}$, $|\nu| \le \rho(A)$
    (\cref{ctds:sec:spectral:spectral-radius}). -/)
  (proof := /-- The spectrum of a matrix over a field is finite, so the set of moduli is bounded
    above and $|\nu|$ is at most its supremum. -/)]
theorem norm_le_realSpectralRadius (A : Matrix n n ℝ) {ν : ℂ}
    (hν : ν ∈ spectrum ℂ A.complexify) :
    ‖ν‖ ≤ A.realSpectralRadius :=
  le_csSup ((finite_spectrum _).image _).bddAbove (Set.mem_image_of_mem _ hν)

/-- Every complex eigenvalue of `A` has real part at most the spectral abscissa `α(A)`. -/
@[blueprint "lem:re-le-spectralAbscissa"
  (title := "Real parts of eigenvalues are bounded by the spectral abscissa")
  (latexEnv := "lemma")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$ and every eigenvalue
    $\nu \in \sigma(A) \subseteq \mathbb{C}$, $\operatorname{Re}(\nu) \le \alpha(A)$
    (\cref{ctds:sec:spectral:spectral-abscissa}). -/)
  (proof := /-- The spectrum of a matrix over a field is finite, so the set of real parts is
    bounded above and $\operatorname{Re}(\nu)$ is at most its supremum. -/)]
theorem re_le_spectralAbscissa (A : Matrix n n ℝ) {ν : ℂ}
    (hν : ν ∈ spectrum ℂ A.complexify) :
    ν.re ≤ A.spectralAbscissa :=
  le_csSup ((finite_spectrum _).image _).bddAbove (Set.mem_image_of_mem _ hν)

/-- For a nonempty matrix, `α(A) ≤ c` exactly when every eigenvalue has real part at most `c`. -/
theorem spectralAbscissa_le_iff [Nonempty n] (A : Matrix n n ℝ) {c : ℝ} :
    A.spectralAbscissa ≤ c ↔ ∀ ν ∈ spectrum ℂ A.complexify, ν.re ≤ c :=
  (csSup_le_iff ((finite_spectrum _).image _).bddAbove
    ((spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ A.complexify).image _)).trans
    Set.forall_mem_image

/-- **The spectral abscissa of a `2 × 2` matrix with real eigenvalues**: if
`tr(A)² - 4 det(A) ≥ 0`, then `α(A) = (tr(A) + √(tr(A)² - 4 det(A))) / 2`, the larger root of
`s² - tr(A) s + det(A)`. -/
@[blueprint "lem:spectralAbscissa-fin-two-of-discrim-nonneg"
  (title := "Spectral abscissa of a $2 \\times 2$ matrix with real eigenvalues")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{2 \times 2}$ with
    $\operatorname{tr}(A)^{2} - 4\det(A) \ge 0$.  Then
    \[
      \alpha(A) = \frac{\operatorname{tr}(A) + \sqrt{\operatorname{tr}(A)^{2} - 4\det(A)}}{2}
    \]
    (\cref{ctds:sec:spectral:spectral-abscissa}). -/)
  (proof := /-- By \cref{lem:exists-eigenpair-fin-two-iff} the eigenvalues of $A$ are the roots
    of $s^{2} - \operatorname{tr}(A) s + \det(A)$.  With $\Delta = \operatorname{tr}(A)^{2} -
    4\det(A) \ge 0$ these are the real numbers
    $\bigl(\operatorname{tr}(A) \pm \sqrt{\Delta}\bigr)/2$, so every eigenvalue has real part at
    most $\bigl(\operatorname{tr}(A) + \sqrt{\Delta}\bigr)/2$, which is itself an
    eigenvalue. -/)]
theorem spectralAbscissa_fin_two_of_discrim_nonneg (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hΔ : 0 ≤ A.trace ^ 2 - 4 * A.det) :
    A.spectralAbscissa = (A.trace + √(A.trace ^ 2 - 4 * A.det)) / 2 := by
  have hs : ((√(A.trace ^ 2 - 4 * A.det) : ℝ) : ℂ) ^ 2 = (A.trace : ℂ) ^ 2 - 4 * A.det := by
    exact_mod_cast Real.sq_sqrt hΔ
  have hs0 := Real.sqrt_nonneg (A.trace ^ 2 - 4 * A.det)
  set s := √(A.trace ^ 2 - 4 * A.det)
  have hroot (μ : ℂ) : μ ∈ spectrum ℂ A.complexify ↔ μ ^ 2 - A.trace * μ + A.det = 0 :=
    (mem_spectrum_iff_exists_eigenpair _ μ).trans (exists_eigenpair_fin_two_iff A μ)
  refine le_antisymm ((spectralAbscissa_le_iff A).2 fun μ hμ => ?_) ?_
  · -- `μ² - t μ + D = (μ - λ₁) (μ - λ₂)` with `λ₁ = (t + s) / 2`, `λ₂ = (t - s) / 2`
    have : (μ - ((A.trace + s) / 2 : ℝ)) * (μ - ((A.trace - s) / 2 : ℝ)) = 0 := by
      push_cast
      linear_combination (hroot μ).1 hμ - hs / 4
    rcases mul_eq_zero.1 this with h | h <;>
      linarith [(congrArg Complex.re (sub_eq_zero.1 h)).trans (Complex.ofReal_re _)]
  · have := re_le_spectralAbscissa A ((hroot ((A.trace + s) / 2 : ℝ)).2 (by
      push_cast
      linear_combination hs / 4))
    rwa [Complex.ofReal_re] at this

/-- **The spectral abscissa of a block-triangular matrix** is the largest spectral abscissa of its
diagonal blocks: if `A` is block triangular for `b : n → α`, then `α(A) = max_a α(A_{aa})` over the
blocks `A_{aa} = A.toSquareBlock b a`. -/
@[blueprint "lem:blockTriangular-spectralAbscissa"
  (title := "Spectral abscissa of a block-triangular matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$, $n \ge 1$, be block triangular for a
    map $b$ from the indices to a linearly ordered set: $A_{ij} = 0$ whenever $b(j) < b(i)$.  For
    each value $a$ of $b$ let $A_{aa}$ be the diagonal block of the indices $i$ with $b(i) = a$.
    Then the spectral abscissa (\cref{ctds:sec:spectral:spectral-abscissa}) is
    \[ \alpha(A) = \max_{a} \alpha(A_{aa}). \] -/)
  (proof := /-- The characteristic polynomial of a block-triangular matrix is the product of the
    characteristic polynomials of its diagonal blocks, and this holds for the complexification
    too.  So the complex eigenvalues of $A$ are exactly the eigenvalues of its diagonal blocks,
    and the largest real part over all of them is the largest of the blockwise maxima. -/)]
theorem BlockTriangular.spectralAbscissa_eq_sup' [Nonempty n] {α : Type*} [LinearOrder α]
    {A : Matrix n n ℝ}
    {b : n → α}
    (hA : A.BlockTriangular b) :
    A.spectralAbscissa = (Finset.univ.image b).sup' (Finset.univ_nonempty.image b)
      fun a => (A.toSquareBlock b a).spectralAbscissa := by
  -- the eigenvalues of `A` are those of its diagonal blocks, by the factorization of `charpoly`
  have hspec (ν : ℂ) : ν ∈ spectrum ℂ A.complexify ↔
      ∃ a ∈ Finset.univ.image b, ν ∈ spectrum ℂ (A.toSquareBlock b a).complexify := by
    rw [mem_spectrum_iff_isRoot_charpoly, complexify, (hA.map (algebraMap ℝ ℂ)).charpoly,
      Polynomial.IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    simp only [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot]
    rfl
  refine le_antisymm ((spectralAbscissa_le_iff _).2 fun ν hν => ?_)
    (Finset.sup'_le _ _ fun a ha => ?_)
  · obtain ⟨a, ha, hνa⟩ := (hspec ν).1 hν
    exact (re_le_spectralAbscissa _ hνa).trans (Finset.le_sup' (f := fun a =>
      (A.toSquareBlock b a).spectralAbscissa) ha)
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    have : Nonempty {j // b j = b i} := ⟨⟨i, rfl⟩⟩
    exact (spectralAbscissa_le_iff _).2 fun ν hν =>
      re_le_spectralAbscissa _ ((hspec ν).2 ⟨b i, ha, hν⟩)

/-- **The spectrum of a shift**: the complex spectrum of `A + γ I` is that of `A` shifted by
`γ`. -/
@[blueprint "lem:spectrum-complexify-add-smul-one"
  (title := "The spectrum of a shifted matrix")
  (latexEnv := "lemma")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$ and $\gamma \in \mathbb{R}$,
    $\sigma(A + \gamma I_n) = \{\nu + \gamma : \nu \in \sigma(A)\} \subseteq \mathbb{C}$. -/)
  (proof := /-- In the algebra of complex matrices, $A + \gamma I_n$ is $A$ plus the scalar
    $\gamma$, and adding a scalar translates the spectrum. -/)]
theorem spectrum_complexify_add_smul_one (A : Matrix n n ℝ) (γ : ℝ) :
    spectrum ℂ (A + γ • (1 : Matrix n n ℝ)).complexify =
      (· + (γ : ℂ)) '' spectrum ℂ A.complexify := by
  rw [← Set.add_singleton, spectrum.add_singleton_eq, Algebra.algebraMap_eq_smul_one]
  simp

/-- **The spectral abscissa of a shift**: `α(A + γ I) = α(A) + γ` for a nonempty matrix. -/
@[blueprint "lem:spectralAbscissa-add-smul-one"
  (title := "The spectral abscissa of a shifted matrix")
  (latexEnv := "lemma")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$, $n \ge 1$, and $\gamma \in \mathbb{R}$,
    $\alpha(A + \gamma I_n) = \alpha(A) + \gamma$
    (\cref{ctds:sec:spectral:spectral-abscissa}). -/)
  (proof := /-- The eigenvalues of $A + \gamma I_n$ are the $\nu + \gamma$, $\nu \in \sigma(A)$
    (\cref{lem:spectrum-complexify-add-smul-one}), with real parts
    $\operatorname{Re}(\nu) + \gamma$.  The spectrum is finite and nonempty, so the maximum of
    these real parts is $\alpha(A) + \gamma$. -/)]
theorem spectralAbscissa_add_smul_one [Nonempty n] (A : Matrix n n ℝ) (γ : ℝ) :
    (A + γ • (1 : Matrix n n ℝ)).spectralAbscissa = A.spectralAbscissa + γ := by
  have hσ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ A.complexify
  rw [spectralAbscissa, spectrum_complexify_add_smul_one, Set.image_image]
  simp only [Complex.add_re, Complex.ofReal_re]
  rw [← Set.image_image (· + γ) Complex.re]
  exact ((OrderIso.addRight γ).map_csSup' (hσ.image _)
    ((finite_spectrum _).image _).bddAbove).symm

end SpectralRadius

end Matrix

/-! ## Norms on `𝕜ⁿ`: the spectrum against the induced norm

The spectral bounds that hold for every norm on `ℝⁿ` extend to norms on `ℂⁿ`, and so do the formula
for the induced norm of a diagonal matrix in a monotonic norm and the monotonicity of the induced
norm under entrywise moduli.  The real statements below are their case `𝕜 = ℝ`. -/

namespace VectorNorm

open Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- **Every eigenvalue is bounded by the induced norm**, `|ν| ≤ ‖A‖`, for every norm on `𝕜ⁿ` and
every eigenvalue `ν ∈ 𝕜` of `A ∈ 𝕜ⁿˣⁿ`; over `ℂ` this covers every eigenvalue.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 3.18. -/
@[blueprint "ctds:rem:complex-norms:rho-norm"
  (title := "Spectral-radius norm property on $\\mathbb{C}^n$")
  (statement := /-- For every norm $N$ on $\mathbb{K}^n$ (\cref{def:vectorNorm}),
    $A \in \mathbb{K}^{n \times n}$ and every eigenvalue $\nu \in \mathbb{K}$ of $A$, the induced
    norm (\cref{def:vectorNorm-opNorm}) satisfies $|\nu| \le \|A\|$.  For
    $\mathbb{K} = \mathbb{C}$ this is \cref{ctds:eq:rho-norm} for complex matrices and norms on
    $\mathbb{C}^n$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~3.18. -/)
  (proof := /-- Let $v \neq 0$ with $A v = \nu v$.  Then
    $|\nu| \, \|v\| = \|A v\| \le \|A\| \, \|v\|$; divide by $\|v\| > 0$. -/)]
theorem norm_le_opNorm_of_mem_spectrum (N : VectorNorm 𝕜 (n → 𝕜)) {A : Matrix n n 𝕜} {ν : 𝕜}
    (hν : ν ∈ spectrum 𝕜 A) :
    ‖ν‖ ≤ N.opNorm A := by
  obtain ⟨v, hv0, hv⟩ := (mem_spectrum_iff_exists_eigenpair A ν).1 hν
  refine le_of_mul_le_mul_right ?_ (map_pos_of_ne_zero N hv0)
  calc ‖ν‖ * N v = N (A *ᵥ v) := by rw [hv, map_smul_eq_mul]
    _ ≤ N.opNorm A * N v := N.le_opNorm A v

/-- **The eigenvalues of an invertible matrix are bounded below** by `1 / ‖A⁻¹‖`, for every norm
on `𝕜ⁿ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 3.18. -/
@[blueprint "ctds:rem:complex-norms:rho-norm-extended"
  (title := "Spectral-radius norm property on $\\mathbb{C}^n$ for an invertible matrix")
  (statement := /-- For every norm $N$ on $\mathbb{K}^n$ (\cref{def:vectorNorm}), every invertible
    $A \in \mathbb{K}^{n \times n}$ and every eigenvalue $\nu \in \mathbb{K}$ of $A$, the induced
    norm (\cref{def:vectorNorm-opNorm}) satisfies $1 / \|A^{-1}\| \le |\nu|$.  For
    $\mathbb{K} = \mathbb{C}$ this is \cref{ctds:eq:rho-norm-extended} for complex matrices and
    norms on $\mathbb{C}^n$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~3.18. -/)
  (proof := /-- $\nu \neq 0$ since $A$ is invertible, and $1 / \nu$ is an eigenvalue of $A^{-1}$.
    By \cref{ctds:rem:complex-norms:rho-norm}, $1 / |\nu| \le \|A^{-1}\|$; rearrange. -/)]
theorem one_div_opNorm_inv_le_norm_of_mem_spectrum (N : VectorNorm 𝕜 (n → 𝕜))
    {A : Matrix n n 𝕜} (hA : IsUnit A) {ν : 𝕜} (hν : ν ∈ spectrum 𝕜 A) :
    1 / N.opNorm A⁻¹ ≤ ‖ν‖ := by
  obtain ⟨v, hv0, hv⟩ := (mem_spectrum_iff_exists_eigenpair A ν).1 hν
  -- `1 / ν` is an eigenvalue of `A⁻¹`, with the same eigenvector
  obtain ⟨hν0, hinv⟩ := mulVec_eq_inv_smul_of_mul_eq_one
    (nonsing_inv_mul A ((isUnit_iff_isUnit_det A).1 hA)) hv0 hv
  rw [one_div]
  refine inv_le_of_inv_le₀ (norm_pos_iff.2 hν0) ?_
  rw [← norm_inv]
  exact N.norm_le_opNorm_of_mem_spectrum
    ((mem_spectrum_iff_exists_eigenpair A⁻¹ ν⁻¹).2 ⟨v, hv0, hinv⟩)

/-- **The induced norm of a diagonal matrix in a monotonic norm on `𝕜ⁿ`** is its largest diagonal
entry in modulus.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 3.18. -/
@[blueprint "ctds:rem:complex-norms:diagonal-norm"
  (title := "Induced norm of a diagonal matrix on $\\mathbb{C}^n$")
  (statement := /-- For $n \ge 1$, a monotonic norm $N$ on $\mathbb{K}^n$
    (\cref{ctds:fact:weighted-norm:monotonic}) and a diagonal $A \in \mathbb{K}^{n \times n}$, the
    induced norm (\cref{def:vectorNorm-opNorm}) is
    \[ \|A\| = \max_{i \in \{1, \dots, n\}} |A_{ii}|. \]
    For $\mathbb{K} = \mathbb{C}$ this is \cref{ctds:eq:diagonal-norm:max} for complex matrices
    and norms on $\mathbb{C}^n$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~3.18. -/)
  (proof := /-- For every $x$, $|(A x)_i| = |A_{ii}| \, |x_i| \le \max_j |A_{jj}| \, |x_i|$, so
    monotonicity gives $\|A x\| \le \max_j |A_{jj}| \, \|x\|$.  Equality holds at the basis
    vector $\mathbf{e}_j$ of an index $j$ attaining the maximum. -/)]
theorem opNorm_eq_sup'_norm_of_isDiag [Nonempty n] {N : VectorNorm 𝕜 (n → 𝕜)}
    (hN : N.IsMonotone) {A : Matrix n n 𝕜} (hA : A.IsDiag) :
    N.opNorm A = Finset.univ.sup' Finset.univ_nonempty fun i => ‖A i i‖ := by
  have hdiag (v : n → 𝕜) (i : n) : (A *ᵥ v) i = A i i * v i := by
    conv_lhs => rw [← hA.diagonal_diag]
    rw [mulVec_diagonal, diag_apply]
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i => ‖A i i‖
  rw [hj]
  refine le_antisymm (N.opNorm_le_bound A (norm_nonneg _) fun x => ?_) ?_
  · -- entrywise `|(A x)_i| = |A_ii| |x_i| ≤ |A_jj| |x_i|`
    calc N (A *ᵥ x) ≤ N ((‖A j j‖ : 𝕜) • x) := hN _ _ fun i => by
          rw [hdiag, Pi.smul_apply, norm_mul, norm_smul, RCLike.norm_ofReal, abs_norm, ← hj]
          gcongr
          exact Finset.le_sup' (fun i => ‖A i i‖) (Finset.mem_univ i)
      _ = ‖A j j‖ * N x := by rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_norm]
  · -- the basis vector `e_j` is an eigenvector with eigenvalue `A_jj`
    refine N.norm_le_opNorm_of_mem_spectrum
      ((mem_spectrum_iff_exists_eigenpair A (A j j)).2 ⟨Pi.single j 1, by simp, ?_⟩)
    ext i
    rw [hdiag, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij]

/-- **Entrywise domination bounds the induced norm**: in a monotonic norm, an entrywise bound
`‖A i j‖ ≤ B i j` by a real matrix gives `‖A‖ ≤ ‖B‖`.  For every `x`, `|A x| ≤ B |x|` entrywise,
and `‖x‖ = ‖|x|‖`. -/
@[blueprint "lem:opNorm-le-of-norm-le"
  (title := "Entrywise domination bounds the induced norm")
  (latexEnv := "lemma")
  (statement := /-- Let $N$ be a monotonic norm on $\mathbb{K}^n$
    (\cref{ctds:fact:weighted-norm:monotonic}), $A \in \mathbb{K}^{n \times n}$ and
    $B \in \mathbb{R}^{n \times n}$ with $|a_{ij}| \le b_{ij}$ for all $i, j$.  Then the induced
    norms (\cref{def:vectorNorm-opNorm}) satisfy $\|A\| \le \|B\|$, with $B$ read as a matrix
    over $\mathbb{K}$. -/)
  (proof := /-- Let $|x|$ be the vector of the moduli of the entries of $x$; a monotonic norm
    gives $\||x|\| = \|x\|$.  Entrywise $|(A x)_i| \le \sum_j |a_{ij}| |x_j| \le (B |x|)_i$, so
    $\|A x\| \le \|B |x|\| \le \|B\| \, \||x|\| = \|B\| \, \|x\|$. -/)]
theorem opNorm_le_of_norm_le {N : VectorNorm 𝕜 (n → 𝕜)} (hN : N.IsMonotone)
    {A : Matrix n n 𝕜} {B : Matrix n n ℝ} (h : ∀ i j, ‖A i j‖ ≤ B i j) :
    N.opNorm A ≤ N.opNorm (B.map (algebraMap ℝ 𝕜)) := by
  refine N.opNorm_le_bound A (N.opNorm_nonneg _) fun x => ?_
  -- `|x|`, the vector of the moduli of the entries of `x`, has the same norm as `x`.
  set y : n → 𝕜 := fun j => (‖x j‖ : 𝕜)
  have hy : N y = N x :=
    le_antisymm (hN _ _ fun j => by simp [y]) (hN _ _ fun j => by simp [y])
  -- Entrywise `|A x| ≤ B |x|`, a vector with nonnegative real entries.
  have hBy : B.map (algebraMap ℝ 𝕜) *ᵥ y = fun i => ((∑ j, B i j * ‖x j‖ : ℝ) : 𝕜) := by
    ext i
    simp [mulVec, dotProduct, y, RCLike.algebraMap_eq_ofReal]
  calc N (A *ᵥ x) ≤ N (B.map (algebraMap ℝ 𝕜) *ᵥ y) := hN _ _ fun i => by
        rw [hBy, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun j _ =>
          mul_nonneg ((norm_nonneg _).trans (h i j)) (norm_nonneg _))]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (h i j) (norm_nonneg _)
    _ ≤ N.opNorm (B.map (algebraMap ℝ 𝕜)) * N x := by
        rw [← hy]
        exact N.le_opNorm _ _

/-- **In a monotonic norm on `𝕜ⁿ`, the induced norm of `A` is at most that of `|A|`**, the matrix
of the moduli of the entries.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 3.18. -/
@[blueprint "ctds:rem:complex-norms:monotonicity-induced:abs"
  (title := "Monotonicity of the induced norm on $\\mathbb{C}^n$: the modulus")
  (statement := /-- For a monotonic norm on $\mathbb{K}^n$
    (\cref{ctds:fact:weighted-norm:monotonic}) and $A \in \mathbb{K}^{n \times n}$ with entrywise
    modulus $|A| = (|a_{ij}|)$, the induced norm (\cref{def:vectorNorm-opNorm}) satisfies
    $\|A\| \le \||A|\|$.  For $\mathbb{K} = \mathbb{C}$ this is
    \cref{ctds:eq:monotonicity-induced:abs} for complex matrices and norms on $\mathbb{C}^n$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~3.18. -/)
  (proof := /-- A monotonic norm is absolute (\cref{ctds:fact:weighted-norm:absolute}).  For every
    $x$, entrywise $|A x| \le |A| \, |x|$, so
    $\|A x\| = \||A x|\| \le \||A| \, |x|\| \le \||A|\| \, \||x|\| = \||A|\| \, \|x\|$. -/)]
theorem opNorm_le_opNorm_map_norm {N : VectorNorm 𝕜 (n → 𝕜)} (hN : N.IsMonotone)
    (A : Matrix n n 𝕜) :
    N.opNorm A ≤ N.opNorm (A.map fun a => (‖a‖ : 𝕜)) := by
  simpa [Matrix.map_map, Function.comp_def, RCLike.algebraMap_eq_ofReal] using
    opNorm_le_of_norm_le hN (B := A.map norm) fun _ _ => le_rfl

/-- **In a monotonic norm on `𝕜ⁿ`, adding a nonnegative matrix to `|A|` does not decrease the
induced norm**.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 3.18. -/
@[blueprint "ctds:rem:complex-norms:monotonicity-induced:add"
  (title := "Monotonicity of the induced norm on $\\mathbb{C}^n$: a nonnegative perturbation")
  (statement := /-- For a monotonic norm on $\mathbb{K}^n$
    (\cref{ctds:fact:weighted-norm:monotonic}), $A \in \mathbb{K}^{n \times n}$ with entrywise
    modulus $|A|$ and a nonnegative $B \in \mathbb{R}^{n \times n}_{\ge 0}$
    (\cref{def:isNonnegative}), the induced norm (\cref{def:vectorNorm-opNorm}) satisfies
    $\||A|\| \le \||A| + B\|$.  For $\mathbb{K} = \mathbb{C}$ this is
    \cref{ctds:eq:monotonicity-induced:add} for complex matrices and norms on $\mathbb{C}^n$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~3.18. -/)
  (proof := /-- A monotonic norm is absolute.  For every $x$, entrywise
    $||A| x| \le |A| \, |x| \le (|A| + B) |x|$, so
    $\||A| x\| \le \|(|A| + B) |x|\| \le \||A| + B\| \, \|x\|$. -/)]
theorem opNorm_map_norm_le_opNorm_add {N : VectorNorm 𝕜 (n → 𝕜)} (hN : N.IsMonotone)
    (A : Matrix n n 𝕜) {B : Matrix n n ℝ} (hB : B.IsNonnegative) :
    N.opNorm (A.map fun a => (‖a‖ : 𝕜)) ≤
      N.opNorm (A.map (fun a => (‖a‖ : 𝕜)) + B.map (algebraMap ℝ 𝕜)) := by
  simpa [Matrix.map_add, Matrix.map_map, Function.comp_def, RCLike.algebraMap_eq_ofReal] using
    opNorm_le_of_norm_le hN (B := A.map norm + B) fun i j => by simpa using hB i j

end VectorNorm

namespace Matrix

section SpectralBounds

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The spectrum against induced norms and log norms -/

/-- **The spectral radius is at most the induced norm**, `ρ(A) ≤ ‖A‖`, in every norm on `ℝⁿ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 3.10(i),
equation (3.34). -/
@[blueprint "ctds:eq:rho-norm"
  (title := "Spectral-radius norm property")
  (statement := /-- For every norm $N$ on $\mathbb{R}^n$ (\cref{def:vectorNorm}) and
    $A \in \mathbb{R}^{n \times n}$, the spectral radius
    (\cref{ctds:sec:spectral:spectral-radius}) is at most the induced norm
    (\cref{def:vectorNorm-opNorm}): $\rho(A) \le \|A\|$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~3.10(i), equation~(3.34). -/)
  (proof := /-- Let $\nu$ be an eigenvalue of $A$.  For every $k$, $\nu^k$ is an eigenvalue of
    $A^k$ (\cref{lem:pow-mulVec-eigenpair}), so $|\nu|^k \le \|A^k\|_\infty$ in the
    $\ell_\infty$ induced norm on $\mathbb{C}^{n \times n}$, which agrees on real matrices with
    the real one.  All norms on the finite-dimensional space of matrices are equivalent, so
    $\|A^k\|_\infty \le K \|A^k\| \le K \|A\|^k$ for a constant $K$ independent of $k$.  If
    $|\nu| > \|A\|$, then $\|A\| = 0$ is excluded by $k = 1$, and $(|\nu| / \|A\|)^k \le K$ for
    every $k$ is impossible.  Hence $|\nu| \le \|A\|$ for every eigenvalue, and
    $\rho(A) \le \|A\|$. -/)]
theorem realSpectralRadius_le_opNorm (N : VectorNorm ℝ (n → ℝ)) (A : Matrix n n ℝ) :
    A.realSpectralRadius ≤ N.opNorm A := by
  open scoped Matrix.Norms.Operator in
  -- all norms on the finite-dimensional space of matrices are equivalent: `‖M‖∞ ≤ K ‖M‖_N`
  obtain ⟨K, -, hK⟩ := N.toContinuousLinearMap.toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 fun M M' h => Matrix.toLin'.injective <| LinearMap.ext fun x =>
      congrArg WithVectorNorm.vec (DFunLike.congr_fun h (WithVectorNorm.of N x)))
  refine Real.sSup_le (fun _ ⟨ν, hν, hρ⟩ => hρ ▸ ?_) (N.opNorm_nonneg A)
  obtain ⟨v, hv0, hv⟩ := (mem_spectrum_iff_exists_eigenpair _ ν).1 hν
  have : Nonempty n := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hv0 (Subsingleton.elim _ _)
  -- `ν ^ k` is an eigenvalue of `(A ^ k).complexify`, so `|ν| ^ k ≤ ‖A ^ k‖∞ ≤ K ‖A‖_N ^ k`
  have hk (k : ℕ) : ‖ν‖ ^ k ≤ K * N.opNorm A ^ k :=
    calc ‖ν‖ ^ k = ‖ν ^ k‖ := (norm_pow _ _).symm
      _ ≤ ‖(A ^ k).complexify‖ := spectrum.norm_le_norm_of_mem
          ((mem_spectrum_iff_exists_eigenpair _ _).2
            ⟨v, hv0, by rw [complexify_pow]; exact pow_mulVec_of_mulVec_eq_smul hv k⟩)
      _ = ‖A ^ k‖ := linfty_opNorm_complexify _
      _ ≤ K * N.opNorm (A ^ k) := ZeroHomClass.bound_of_antilipschitz _ hK _
      _ ≤ K * N.opNorm A ^ k := by
          gcongr
          exact N.opNorm_pow_le A k
  -- take `k`-th roots: if `|ν| > ‖A‖_N`, then `(|ν| / ‖A‖_N) ^ k ≤ K` for every `k`
  by_contra! hlt
  rcases (N.opNorm_nonneg A).eq_or_lt with hb | hb
  · have h1 := hk 1
    rw [← hb] at h1 hlt
    simp only [pow_one, mul_zero] at h1
    exact h1.not_gt hlt
  · obtain ⟨k, hk'⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
      ((one_lt_div hb).2 hlt)).eventually_gt_atTop (K : ℝ)).exists
    rw [div_pow, lt_div_iff₀ (pow_pos hb k)] at hk'
    exact (hk k).not_gt hk'

/-- **The eigenvalues of an invertible matrix are bounded below** by `1 / ‖A⁻¹‖`, in every norm
on `ℝⁿ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 3.10(i),
equation (3.35). -/
@[blueprint "ctds:eq:rho-norm-extended"
  (title := "Spectral-radius norm property for an invertible matrix")
  (statement := /-- For every norm $N$ on $\mathbb{R}^n$ (\cref{def:vectorNorm}), every
    invertible $A \in \mathbb{R}^{n \times n}$ and every eigenvalue $\lambda \in \mathbb{C}$ of
    $A$, the induced norm (\cref{def:vectorNorm-opNorm}) satisfies
    $1 / \|A^{-1}\| \le |\lambda|$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~3.10(i), equation~(3.35). -/)
  (proof := /-- The eigenvalues of $A^{-1}$ are the numbers $1 / \lambda$.  By
    \cref{lem:norm-le-realSpectralRadius} and \cref{ctds:eq:rho-norm} applied to $A^{-1}$,
    $1 / |\lambda| \le \rho(A^{-1}) \le \|A^{-1}\|$; rearrange. -/)]
theorem one_div_opNorm_inv_le_norm (N : VectorNorm ℝ (n → ℝ)) {A : Matrix n n ℝ}
    (hA : IsUnit A) {ν : ℂ} (hν : ν ∈ spectrum ℂ A.complexify) :
    1 / N.opNorm A⁻¹ ≤ ‖ν‖ := by
  obtain ⟨v, hv0, hv⟩ := (mem_spectrum_iff_exists_eigenpair _ ν).1 hν
  -- `1 / ν` is an eigenvalue of `A⁻¹`, with the same eigenvector
  obtain ⟨hν0, hinv⟩ := mulVec_eq_inv_smul_of_mul_eq_one (B := A⁻¹.complexify) (by
    rw [← complexify_mul, nonsing_inv_mul A ((isUnit_iff_isUnit_det A).1 hA), complexify_one])
    hv0 hv
  rw [one_div]
  refine inv_le_of_inv_le₀ (norm_pos_iff.2 hν0) ?_
  calc ‖ν‖⁻¹ = ‖ν⁻¹‖ := (norm_inv ν).symm
    _ ≤ A⁻¹.realSpectralRadius := norm_le_realSpectralRadius _
        ((mem_spectrum_iff_exists_eigenpair _ _).2 ⟨v, hv0, hinv⟩)
    _ ≤ N.opNorm A⁻¹ := realSpectralRadius_le_opNorm N A⁻¹

/-- **The spectral abscissa is at most the log norm**, `α(A) ≤ μ(A)`, in every norm on `ℝⁿ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 3.10(ii),
equation (3.36). -/
@[blueprint "ctds:eq:lognorm:abscissa-bounds:upper"
  (title := "Spectral-abscissa log-norm property: the upper bound")
  (statement := /-- For every norm $N$ on $\mathbb{R}^n$ (\cref{def:vectorNorm}) and
    $A \in \mathbb{R}^{n \times n}$, the spectral abscissa
    (\cref{ctds:sec:spectral:spectral-abscissa}) is at most the log norm
    (\cref{def:vectorNorm-logNorm}): $\alpha(A) \le \mu(A)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~3.10(ii), equation~(3.36). -/)
  (proof := /-- For $h > 0$ the eigenvalues of $I_n + h A$ are the numbers $1 + h \lambda$
    (\cref{lem:mem-spectrum-iff-exists-eigenpair}, \cref{lem:mulVec-add-smul-one}), so
    \cref{lem:norm-le-realSpectralRadius} and \cref{ctds:eq:rho-norm} give
    $\|I_n + h A\| \ge |1 + h \lambda| \ge 1 + h \operatorname{Re}(\lambda)$.  Hence
    $(\|I_n + h A\| - 1) / h \ge \operatorname{Re}(\lambda)$, and letting $h \to 0^+$ gives
    $\mu(A) \ge \operatorname{Re}(\lambda)$ for every eigenvalue.  If $n = 0$ both sides are $0$;
    otherwise $\alpha(A)$ is the real part of an eigenvalue. -/)]
theorem spectralAbscissa_le_logNorm (N : VectorNorm ℝ (n → ℝ)) (A : Matrix n n ℝ) :
    A.spectralAbscissa ≤ N.logNorm A := by
  rcases isEmpty_or_nonempty n with hn | hn
  · -- `n = 0`: both sides are `0`
    simp
  refine (spectralAbscissa_le_iff A).2 fun ν hν => ?_
  obtain ⟨v, hv0, hv⟩ := (mem_spectrum_iff_exists_eigenpair _ ν).1 hν
  -- the right difference quotients of `h ↦ ‖I + h A‖` at `0` tend to `μ(A)`
  refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Ioi.2 le_rfl)).1
    (hasDerivWithinAt_norm_add_smul (N.toContinuousLinearMap A) 1)) ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  -- `1 + h ν` is an eigenvalue of `I + h A`, so `1 + h Re ν ≤ |1 + h ν| ≤ ρ(I + h A) ≤ ‖I + h A‖`
  have h1 : 1 + h * ν.re ≤ N.opNorm (1 + h • A) :=
    calc 1 + h * ν.re = (h * ν + 1).re := by simp [add_comm]
      _ ≤ ‖h * ν + 1‖ := Complex.re_le_norm _
      _ ≤ (1 + h • A).realSpectralRadius := norm_le_realSpectralRadius _
          ((mem_spectrum_iff_exists_eigenpair _ _).2 ⟨v, hv0, by
            rw [complexify_add, complexify_one, complexify_smul, add_comm,
              ← one_smul ℂ (1 : Matrix n n ℂ)]
            exact (mulVec_add_smul_one_eq_smul_iff _ _ _ _).2
              (smul_mulVec_of_mulVec_eq_smul hv _)⟩)
      _ ≤ N.opNorm (1 + h • A) := realSpectralRadius_le_opNorm N _
  rw [VectorNorm.opNorm_def, map_add, map_one, map_smul] at h1
  rw [slope_def_field, sub_zero, le_div_iff₀ hh, zero_smul, add_zero, norm_one]
  linarith

/-- **The real part of an eigenvalue is at least `-μ(-A)`**, in every norm on `ℝⁿ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 3.10(ii),
equation (3.36). -/
@[blueprint "ctds:eq:lognorm:abscissa-bounds:lower"
  (title := "Spectral-abscissa log-norm property: the lower bound")
  (statement := /-- For every norm $N$ on $\mathbb{R}^n$ (\cref{def:vectorNorm}),
    $A \in \mathbb{R}^{n \times n}$ and every eigenvalue $\lambda \in \mathbb{C}$ of $A$, the log
    norm (\cref{def:vectorNorm-logNorm}) satisfies $-\mu(-A) \le \operatorname{Re}(\lambda)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~3.10(ii), equation~(3.36). -/)
  (proof := /-- The eigenvalues of $-A$ are the numbers $-\lambda$, so
    \cref{lem:re-le-spectralAbscissa} and \cref{ctds:eq:lognorm:abscissa-bounds:upper} applied to
    $-A$ give $-\operatorname{Re}(\lambda) \le \alpha(-A) \le \mu(-A)$. -/)]
theorem neg_logNorm_neg_le_re (N : VectorNorm ℝ (n → ℝ)) (A : Matrix n n ℝ) {ν : ℂ}
    (hν : ν ∈ spectrum ℂ A.complexify) :
    -N.logNorm (-A) ≤ ν.re := by
  obtain ⟨v, hv0, hv⟩ := (mem_spectrum_iff_exists_eigenpair _ ν).1 hν
  -- `-ν` is an eigenvalue of `-A`, with the same eigenvector
  have h := (re_le_spectralAbscissa (-A) (ν := -ν) ((mem_spectrum_iff_exists_eigenpair _ _).2
    ⟨v, hv0, by rw [complexify_neg, neg_mulVec, hv, neg_smul]⟩)).trans
    (spectralAbscissa_le_logNorm N (-A))
  rw [Complex.neg_re] at h
  linarith

/-- **The induced norm of a diagonal matrix in a monotonic norm** is its largest diagonal entry in
modulus.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 3.10(iii),
equation (3.37). -/
@[blueprint "ctds:eq:diagonal-norm:max"
  (title := "Induced norm of a diagonal matrix")
  (statement := /-- For $n \ge 1$, a monotonic norm $N$ on $\mathbb{R}^n$
    (\cref{ctds:fact:weighted-norm:monotonic}) and a diagonal $A \in \mathbb{R}^{n \times n}$, the
    induced norm (\cref{def:vectorNorm-opNorm}) is
    \[ \|A\| = \max_{i \in \{1, \dots, n\}} |A_{ii}|. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~3.10(iii), equation~(3.37). -/)
  (proof := /-- The case $\mathbb{K} = \mathbb{R}$ of
    \cref{ctds:rem:complex-norms:diagonal-norm}. -/)]
theorem opNorm_eq_sup'_of_isDiag [Nonempty n] {N : VectorNorm ℝ (n → ℝ)} (hN : N.IsMonotone)
    {A : Matrix n n ℝ} (hA : A.IsDiag) :
    N.opNorm A = Finset.univ.sup' Finset.univ_nonempty fun i => |A i i| :=
  N.opNorm_eq_sup'_norm_of_isDiag hN hA

/-- The eigenvalues of a diagonal matrix are its diagonal entries, so a supremum over the
eigenvalues is a maximum over the diagonal entries. -/
private lemma sSup_image_spectrum_complexify_of_isDiag [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.IsDiag) (f : ℂ → ℝ) :
    sSup (f '' spectrum ℂ A.complexify) =
      Finset.univ.sup' Finset.univ_nonempty fun i => f (A i i) := by
  have hσ : spectrum ℂ A.complexify = Set.range fun i => (A i i : ℂ) := by
    conv_lhs => rw [← hA.diagonal_diag, complexify_eq_map, diagonal_map (map_zero _)]
    exact spectrum_diagonal _
  rw [hσ, ← Set.range_comp, Finset.sup'_eq_csSup_image, Finset.coe_univ, Set.image_univ]
  rfl

/-- **The spectral radius of a diagonal matrix** is its largest diagonal entry in modulus.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 3.10(iii),
equation (3.37). -/
@[blueprint "ctds:eq:diagonal-norm:rho"
  (title := "Spectral radius of a diagonal matrix")
  (statement := /-- For $n \ge 1$ and a diagonal $A \in \mathbb{R}^{n \times n}$, the spectral
    radius (\cref{ctds:sec:spectral:spectral-radius}) is
    \[ \rho(A) = \max_{i \in \{1, \dots, n\}} |A_{ii}|. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~3.10(iii), equation~(3.37). -/)
  (proof := /-- The eigenvalues of a diagonal matrix are its diagonal entries. -/)]
theorem realSpectralRadius_eq_sup'_of_isDiag [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsDiag) :
    A.realSpectralRadius = Finset.univ.sup' Finset.univ_nonempty fun i => |A i i| := by
  simpa [realSpectralRadius] using sSup_image_spectrum_complexify_of_isDiag hA (‖·‖)

omit [Fintype n] [DecidableEq n] in
open Filter Topology in
/-- For small `h`, every diagonal entry `1 + h aᵢᵢ` of `I + h A` is positive. -/
private lemma eventually_one_add_mul_diag_pos [Finite n] (A : Matrix n n ℝ) :
    ∀ᶠ h in 𝓝 (0 : ℝ), ∀ i, 0 < 1 + h * A i i :=
  eventually_all.2 fun i => continuousAt_const.eventually_lt (by fun_prop) (by simp)

/-- **The log norm of a diagonal matrix in a monotonic norm** is its largest diagonal entry.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 3.10(iii),
equation (3.38). -/
@[blueprint "ctds:eq:diagonal-lognorm:max"
  (title := "Log norm of a diagonal matrix")
  (statement := /-- For $n \ge 1$, a monotonic norm $N$ on $\mathbb{R}^n$
    (\cref{ctds:fact:weighted-norm:monotonic}) and a diagonal $A \in \mathbb{R}^{n \times n}$, the
    log norm (\cref{def:vectorNorm-logNorm}) is
    \[ \mu(A) = \max_{i \in \{1, \dots, n\}} A_{ii}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~3.10(iii), equation~(3.38). -/)
  (proof := /-- For $h > 0$ small enough that every $1 + h A_{ii}$ is positive, $I_n + h A$ is
    diagonal, so \cref{ctds:eq:diagonal-norm:max} gives
    $\|I_n + h A\| = \max_i (1 + h A_{ii}) = 1 + h \max_i A_{ii}$; the difference quotient
    defining $\mu(A)$ is constant, equal to $\max_i A_{ii}$. -/)]
theorem logNorm_eq_sup'_of_isDiag [Nonempty n] {N : VectorNorm ℝ (n → ℝ)} (hN : N.IsMonotone)
    {A : Matrix n n ℝ} (hA : A.IsDiag) :
    N.logNorm A = Finset.univ.sup' Finset.univ_nonempty fun i => A i i := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i => A i i
  rw [hj]
  -- for small `h > 0`, `I + h A` is diagonal with positive entries, and `‖I + h A‖ = 1 + h A_jj`
  have hnorm : (fun h : ℝ => N.opNorm (1 + h • A)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun h => 1 + h * A j j := by
    filter_upwards [nhdsWithin_le_nhds (eventually_one_add_mul_diag_pos A), self_mem_nhdsWithin]
      with h hh (hh0 : 0 < h)
    rw [opNorm_eq_sup'_of_isDiag hN (isDiag_one.add (hA.smul h))]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_) ?_
    · rw [Matrix.add_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, abs_of_pos (hh i)]
      gcongr
      exact hj ▸ Finset.le_sup' (fun i => A i i) (Finset.mem_univ i)
    · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ j))
      rw [Matrix.add_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, abs_of_pos (hh j)]
  -- the difference quotient defining `μ(A)` is constant, equal to `A_jj`
  rw [N.logNorm_eq_derivWithin, hnorm.derivWithin_eq (by simp)]
  simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const (A j j)).const_add 1).hasDerivWithinAt
    (s := Set.Ioi 0)).derivWithin (uniqueDiffWithinAt_Ioi 0)

/-- **The spectral abscissa of a diagonal matrix** is its largest diagonal entry.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 3.10(iii),
equation (3.38). -/
@[blueprint "ctds:eq:diagonal-lognorm:alpha"
  (title := "Spectral abscissa of a diagonal matrix")
  (statement := /-- For $n \ge 1$ and a diagonal $A \in \mathbb{R}^{n \times n}$, the spectral
    abscissa (\cref{ctds:sec:spectral:spectral-abscissa}) is
    \[ \alpha(A) = \max_{i \in \{1, \dots, n\}} A_{ii}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~3.10(iii), equation~(3.38). -/)
  (proof := /-- The eigenvalues of a diagonal matrix are its diagonal entries. -/)]
theorem spectralAbscissa_eq_sup'_of_isDiag [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsDiag) :
    A.spectralAbscissa = Finset.univ.sup' Finset.univ_nonempty fun i => A i i :=
  sSup_image_spectrum_complexify_of_isDiag hA Complex.re

/-! ### Monotonicity under `|A|`, the Metzler majorant and nonnegative perturbations -/

open scoped Matrix.Norms.Operator in
/-- An entrywise bound `|A i j| ≤ B i j` bounds the spectral radius, `ρ(A) ≤ ρ(B)`: the bound
passes to the powers, hence to their `ℓ∞` induced norms, and Gelfand's formula takes the limit. -/
private lemma realSpectralRadius_le_of_abs_le {A B : Matrix n n ℝ} (h : ∀ i j, |A i j| ≤ B i j) :
    A.realSpectralRadius ≤ B.realSpectralRadius := by
  -- Entrywise `|Aᵏ| ≤ Bᵏ`.
  have hpow (k : ℕ) (i j : n) : |(A ^ k) i j| ≤ (B ^ k) i j := by
    induction k generalizing j with
    | zero => by_cases hij : i = j <;> simp [hij]
    | succ k ih =>
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (ih l) (h l j) (abs_nonneg _) ((abs_nonneg _).trans (ih l))
  rw [← ENNReal.ofReal_le_ofReal_iff B.realSpectralRadius_nonneg, ofReal_realSpectralRadius,
    ofReal_realSpectralRadius]
  refine le_of_tendsto_of_tendsto'
    (spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius A.complexify)
    (spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius B.complexify) fun k => ?_
  -- In the `ℓ∞` induced norm, the largest row sum of moduli, `‖Aᵏ‖ ≤ ‖Bᵏ‖`.
  have hk : ‖A.complexify ^ k‖₊ ≤ ‖B.complexify ^ k‖₊ := by
    simp only [← complexify_pow, linfty_opNNNorm_def]
    refine Finset.sup_mono_fun fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, complexify_apply, complexify_apply,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ((abs_nonneg _).trans (hpow k i j))]
    exact hpow k i j
  gcongr

/-- **The spectral radius of `A` is at most that of `|A|`**, `ρ(A) ≤ ρ(|A|)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 3.11,
equation (3.39a). -/
@[blueprint "ctds:eq:monotonicity-rho:abs"
  (title := "Monotonicity of the spectral radius: the absolute value")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$ with entrywise absolute value $|A|$, the
    spectral radius (\cref{ctds:sec:spectral:spectral-radius}) satisfies
    $\rho(A) \le \rho(|A|)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~3.11, equation~(3.39a). -/)
  (proof := /-- Entrywise $|A^k| \le |A|^k$, so in the $\ell_\infty$ induced norm, a maximum
    row sum of absolute values, $\|A^k\|_\infty \le \||A|^k\|_\infty$.  Take $k$-th roots and let
    $k \to \infty$ in Gelfand's formula $\rho(B) = \lim_{k \to \infty} \|B^k\|^{1/k}$. -/)]
theorem realSpectralRadius_le_realSpectralRadius_map_abs (A : Matrix n n ℝ) :
    A.realSpectralRadius ≤ (A.map fun a => |a|).realSpectralRadius :=
  realSpectralRadius_le_of_abs_le fun _ _ => le_rfl

/-- **Adding a nonnegative matrix to `|A|` does not decrease the spectral radius**,
`ρ(|A|) ≤ ρ(|A| + B)` for `B ≥ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 3.11,
equation (3.39a). -/
@[blueprint "ctds:eq:monotonicity-rho:add"
  (title := "Monotonicity of the spectral radius: a nonnegative perturbation")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$ with entrywise absolute value $|A|$ and a
    nonnegative $B \in \mathbb{R}^{n \times n}_{\ge 0}$ (\cref{def:isNonnegative}), the spectral
    radius (\cref{ctds:sec:spectral:spectral-radius}) satisfies $\rho(|A|) \le \rho(|A| + B)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~3.11, equation~(3.39a). -/)
  (proof := /-- Entrywise $0 \le |A|^k \le (|A| + B)^k$, so
    $\||A|^k\|_\infty \le \|(|A| + B)^k\|_\infty$ in the $\ell_\infty$ induced norm.  Take $k$-th
    roots and let $k \to \infty$ in Gelfand's formula. -/)]
theorem realSpectralRadius_map_abs_le_realSpectralRadius_add (A : Matrix n n ℝ)
    {B : Matrix n n ℝ} (hB : B.IsNonnegative) :
    (A.map fun a => |a|).realSpectralRadius ≤ (A.map (fun a => |a|) + B).realSpectralRadius :=
  realSpectralRadius_le_of_abs_le fun i j => by simpa using hB i j

/-- **In a monotonic norm, the induced norm of `A` is at most that of `|A|`**, `‖A‖ ≤ ‖|A|‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 3.11,
equation (3.39b). -/
@[blueprint "ctds:eq:monotonicity-induced:abs"
  (title := "Monotonicity of the induced norm: the absolute value")
  (statement := /-- For a monotonic norm on $\mathbb{R}^n$
    (\cref{ctds:fact:weighted-norm:monotonic}) and $A \in \mathbb{R}^{n \times n}$ with entrywise
    absolute value $|A|$, the induced norm (\cref{def:vectorNorm-opNorm}) satisfies
    $\|A\| \le \||A|\|$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~3.11, equation~(3.39b). -/)
  (proof := /-- The case $\mathbb{K} = \mathbb{R}$ of
    \cref{ctds:rem:complex-norms:monotonicity-induced:abs}. -/)]
theorem opNorm_le_opNorm_map_abs {N : VectorNorm ℝ (n → ℝ)} (hN : N.IsMonotone)
    (A : Matrix n n ℝ) :
    N.opNorm A ≤ N.opNorm (A.map fun a => |a|) := by
  simpa using VectorNorm.opNorm_le_opNorm_map_norm hN A

/-- **In a monotonic norm, adding a nonnegative matrix to `|A|` does not decrease the induced
norm**, `‖|A|‖ ≤ ‖|A| + B‖` for `B ≥ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 3.11,
equation (3.39b). -/
@[blueprint "ctds:eq:monotonicity-induced:add"
  (title := "Monotonicity of the induced norm: a nonnegative perturbation")
  (statement := /-- For a monotonic norm on $\mathbb{R}^n$
    (\cref{ctds:fact:weighted-norm:monotonic}), $A \in \mathbb{R}^{n \times n}$ with entrywise
    absolute value $|A|$ and a nonnegative $B \in \mathbb{R}^{n \times n}_{\ge 0}$
    (\cref{def:isNonnegative}), the induced norm (\cref{def:vectorNorm-opNorm}) satisfies
    $\||A|\| \le \||A| + B\|$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~3.11, equation~(3.39b). -/)
  (proof := /-- The case $\mathbb{K} = \mathbb{R}$ of
    \cref{ctds:rem:complex-norms:monotonicity-induced:add}. -/)]
theorem opNorm_map_abs_le_opNorm_add {N : VectorNorm ℝ (n → ℝ)} (hN : N.IsMonotone)
    (A : Matrix n n ℝ) {B : Matrix n n ℝ} (hB : B.IsNonnegative) :
    N.opNorm (A.map fun a => |a|) ≤ N.opNorm (A.map (fun a => |a|) + B) := by
  simpa using VectorNorm.opNorm_map_norm_le_opNorm_add hN A hB

open Filter Topology in
/-- **Comparison of log norms through the induced norm**: for norms `N₁` on `ℝⁿ`, `n ≥ 1`, and
`N₂` on `ℝᵐ`, if `‖I_n + h A‖₁ ≤ ‖I_m + h B‖₂` for all small `h > 0`, then `μ₁(A) ≤ μ₂(B)`.  The
two log norms are the right derivatives at `h = 0` of the two sides, and `‖I_m‖₂ ≤ 1 = ‖I_n‖₁`.
For `N₁ = N₂` no nonemptiness is needed: on `ℝ⁰` both log norms are `0`. -/
@[blueprint "lem:logNorm-le-logNorm-of-eventually-opNorm-le"
  (title := "Comparison of log norms through the induced norm")
  (latexEnv := "lemma")
  (statement := /-- Let $N_1$ be a norm on $\mathbb{R}^n$, $n \ge 1$, and $N_2$ a norm on
    $\mathbb{R}^m$, and let $A \in \mathbb{R}^{n \times n}$ and $B \in \mathbb{R}^{m \times m}$
    satisfy $\|I_n + h A\|_{N_1} \le \|I_m + h B\|_{N_2}$ for all sufficiently small $h > 0$, in
    the induced norms (\cref{def:vectorNorm-opNorm}).  Then the log norms
    (\cref{def:vectorNorm-logNorm}) satisfy $\mu_{N_1}(A) \le \mu_{N_2}(B)$. -/)
  (proof := /-- Each log norm is the right derivative at $0$ of $h \mapsto \|I + h C\|$
    (\cref{def:vectorNorm-logNorm}), so $(\|I_n + h A\|_{N_1} - \|I_n\|_{N_1}) / h \to
    \mu_{N_1}(A)$ and $(\|I_m + h B\|_{N_2} - \|I_m\|_{N_2}) / h \to \mu_{N_2}(B)$ as
    $h \to 0^+$.  Here $\|I_n\|_{N_1} = 1$ since $n \ge 1$, and $\|I_m\|_{N_2} \le 1$ (it is $0$
    for $m = 0$).  So for all small $h > 0$,
    $(\|I_n + h A\|_{N_1} - \|I_n\|_{N_1}) / h \le
    (\|I_m + h B\|_{N_2} - \|I_m\|_{N_2}) / h$, and the limits are ordered the same way. -/)]
theorem logNorm_le_logNorm_of_eventually_opNorm_le [Nonempty n]
    {m : Type*} [Fintype m] [DecidableEq m]
    {N₁ : VectorNorm ℝ (n → ℝ)} {N₂ : VectorNorm ℝ (m → ℝ)}
    {A : Matrix n n ℝ} {B : Matrix m m ℝ}
    (hAB : ∀ᶠ h in 𝓝[>] (0 : ℝ), N₁.opNorm (1 + h • A) ≤ N₂.opNorm (1 + h • B)) :
    N₁.logNorm A ≤ N₂.logNorm B := by
  refine le_of_tendsto_of_tendsto
    ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).1
      (hasDerivWithinAt_norm_add_smul (N₁.toContinuousLinearMap A) 1))
    ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).1
      (hasDerivWithinAt_norm_add_smul (N₂.toContinuousLinearMap B) 1)) ?_
  filter_upwards [self_mem_nhdsWithin, hAB] with h hh hle
  simp only [slope_def_field, sub_zero, zero_smul, add_zero, norm_one]
  gcongr
  · exact le_of_lt hh
  · simpa [VectorNorm.opNorm_def] using hle
  · exact ContinuousLinearMap.norm_id_le

omit [Fintype n] in
open Filter Topology in
/-- For small `h > 0`, `|I + h A| = I + h |A|_M`: the diagonal entries `1 + h aᵢᵢ` are
positive. -/
private lemma eventually_map_abs_one_add_smul [Finite n] (A : Matrix n n ℝ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), (1 + h • A).map (fun a => |a|) = 1 + h • metzlerMajorant A := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_one_add_mul_diag_pos A)]
    with h hh hdiag
  ext i j
  by_cases hij : i = j
  · subst hij
    simpa using (hdiag i).le
  · simp [hij, abs_mul, abs_of_pos (Set.mem_Ioi.1 hh)]

/-- **In a monotonic norm, the log norm of `A` is at most that of its Metzler majorant**,
`μ(A) ≤ μ(⌈A⌉)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 3.11,
equation (3.40b). -/
@[blueprint "ctds:eq:monotonicity-mu:majorant"
  (title := "Monotonicity of the log norm: the Metzler majorant")
  (statement := /-- For a monotonic norm on $\mathbb{R}^n$
    (\cref{ctds:fact:weighted-norm:monotonic}) and $A \in \mathbb{R}^{n \times n}$ with Metzler
    majorant $|A|_{\mathrm{M}}$ (\cref{def:metzlerMajorant}), the log norm
    (\cref{def:vectorNorm-logNorm}) satisfies $\mu(A) \le \mu(|A|_{\mathrm{M}})$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~3.11, equation~(3.40b). -/)
  (proof := /-- For $h > 0$ small enough that every $1 + h A_{ii}$ is positive,
    $|I_n + h A| = I_n + h |A|_{\mathrm{M}}$, so \cref{ctds:eq:monotonicity-induced:abs} gives
    $\|I_n + h A\| \le \|I_n + h |A|_{\mathrm{M}}\|$.  Subtract $1$, divide by $h$ and let
    $h \to 0^+$. -/)]
theorem logNorm_le_logNorm_metzlerMajorant {N : VectorNorm ℝ (n → ℝ)} (hN : N.IsMonotone)
    (A : Matrix n n ℝ) :
    N.logNorm A ≤ N.logNorm (metzlerMajorant A) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp
  exact logNorm_le_logNorm_of_eventually_opNorm_le ((eventually_map_abs_one_add_smul A).mono
    fun _ hh => hh ▸ opNorm_le_opNorm_map_abs hN _)

/-- **In a monotonic norm, adding a nonnegative matrix to the Metzler majorant does not decrease
the log norm**, `μ(⌈A⌉) ≤ μ(⌈A⌉ + B)` for `B ≥ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 3.11,
equation (3.40b). -/
@[blueprint "ctds:eq:monotonicity-mu:add"
  (title := "Monotonicity of the log norm: a nonnegative perturbation")
  (statement := /-- For a monotonic norm on $\mathbb{R}^n$
    (\cref{ctds:fact:weighted-norm:monotonic}), $A \in \mathbb{R}^{n \times n}$ with Metzler
    majorant $|A|_{\mathrm{M}}$ (\cref{def:metzlerMajorant}) and a nonnegative
    $B \in \mathbb{R}^{n \times n}_{\ge 0}$ (\cref{def:isNonnegative}), the log norm
    (\cref{def:vectorNorm-logNorm}) satisfies
    $\mu(|A|_{\mathrm{M}}) \le \mu(|A|_{\mathrm{M}} + B)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~3.11, equation~(3.40b). -/)
  (proof := /-- For $h > 0$ small enough, $I_n + h |A|_{\mathrm{M}}$ is nonnegative and entrywise
    at most $I_n + h (|A|_{\mathrm{M}} + B)$, so \cref{ctds:eq:monotonicity-induced:add} gives
    $\|I_n + h |A|_{\mathrm{M}}\| \le \|I_n + h (|A|_{\mathrm{M}} + B)\|$.  Subtract $1$, divide
    by $h$ and let $h \to 0^+$. -/)]
theorem logNorm_metzlerMajorant_le_logNorm_add {N : VectorNorm ℝ (n → ℝ)} (hN : N.IsMonotone)
    (A : Matrix n n ℝ) {B : Matrix n n ℝ} (hB : B.IsNonnegative) :
    N.logNorm (metzlerMajorant A) ≤ N.logNorm (metzlerMajorant A + B) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp
  refine logNorm_le_logNorm_of_eventually_opNorm_le ?_
  filter_upwards [eventually_map_abs_one_add_smul A, self_mem_nhdsWithin] with h hh hpos
  have := opNorm_map_abs_le_opNorm_add hN (1 + h • A) (B := h • B)
    fun i j => by simpa using mul_nonneg (le_of_lt hpos) (hB i j)
  rwa [hh, add_assoc, ← smul_add] at this

end SpectralBounds

end Matrix
