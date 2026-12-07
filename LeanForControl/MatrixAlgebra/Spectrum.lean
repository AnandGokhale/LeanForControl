import LeanForControl.MatrixAlgebra.Complexify
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Architect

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
eigenvalue.

The third part defines, for every real square matrix, the spectral radius
`Matrix.realSpectralRadius A = max {‖ν‖ | ν ∈ σ(A)}` and the spectral abscissa
`Matrix.spectralAbscissa A = max {Re ν | ν ∈ σ(A)}`, real numbers taken over the complex spectrum
`spectrum ℂ A.complexify` (both are `0` for the empty matrix).  Mathlib's `spectralRadius` takes
values in `ℝ≥0∞`; `ofReal_realSpectralRadius` relates the two.

Reference: standard linear algebra.
-/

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
  · rcases (spectrum ℂ A.complexify).eq_empty_or_nonempty with h | h
    · simp [realSpectralRadius, h]
    · obtain ⟨ν, hν, hρ⟩ := (h.image _).csSup_mem hfin
      rw [realSpectralRadius, ← hρ, ofReal_norm, eNorm_eq_nnNorm]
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

end SpectralRadius

end Matrix
