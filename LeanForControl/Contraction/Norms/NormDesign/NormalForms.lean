import LeanForControl.Contraction.Norms.ComplexNorms
import LeanForControl.Contraction.Norms.Lp
import LeanForControl.MatrixAlgebra.Triangularization
import LeanForControl.MatrixAlgebra.Jordan
import LeanForControl.LinearSystems.Stability.Continuous.HurwitzLogNorm
import LeanForControl.LinearSystems.Solutions.LogNormBounds

/-!
# Optimal norms via Jordan and Schur normal forms

A norm is *`ε`-optimal* for a real matrix `A` when its induced norm is within `ε` of the spectral
radius `ρ(A)`, and *logarithmically `ε`-optimal* when its log norm is within `ε` of the spectral
abscissa `α(A)`; *optimal* and *logarithmically optimal* when they are equal.  The induced-norm
notions are stated for norms on `𝕜ⁿ`, real or complex, with `A` acting on `ℂⁿ` through its
complexification; the log-norm notions are stated for norms on `ℝⁿ`, where the log norm is defined.

The ℓ₂ norm is optimal for every symmetric matrix.  A monotonic norm on `ℝⁿ` extends to one on
`ℂⁿ`.  An invertible complex `S` that triangularizes `A`, followed by a scaled diagonal matrix,
gives `ε`-optimal norms on `ℂⁿ` for every monotonic norm, and optimal ones when `S` diagonalizes
`A`; their restrictions to `ℝⁿ` are `ε`-optimal and logarithmically `ε`-optimal.  An optimal
(logarithmically optimal) norm exists exactly when the eigenvalues of maximal modulus (maximal real
part) are semisimple, and a weighted Euclidean norm can then be chosen.
-/

open Matrix

namespace VectorNorm

section Definitions

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- **An `ε`-optimal norm** for a real matrix `A`: the induced norm of `A` lies between the
spectral radius `ρ(A)` and `ρ(A) + ε`.  On `ℂⁿ` the matrix `A` acts through its complexification.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.5. -/
@[blueprint "ctds:sec:efficient-norms:epsilon-optimal"
  (title := "$\\varepsilon$-optimal norm")
  (statement := /-- Given $A \in \mathbb{R}^{n \times n}$ and $\varepsilon > 0$, a norm $N$ on
    $\mathbb{K}^n$ (\cref{def:vectorNorm}) is \emph{$\varepsilon$-optimal} for $A$ if the
    induced norm (\cref{def:vectorNorm-opNorm}) satisfies
    $\rho(A) \le \|A\| \le \rho(A) + \varepsilon$, where $\rho(A)$ is the spectral radius
    (\cref{ctds:sec:spectral:spectral-radius}).  For $\mathbb{K} = \mathbb{C}$, $A$ acts on
    $\mathbb{C}^n$ as a complex matrix.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.5. -/)]
def IsEpsilonOptimal (N : VectorNorm 𝕜 (n → 𝕜)) (A : Matrix n n ℝ) (ε : ℝ) : Prop :=
  A.realSpectralRadius ≤ N.opNorm (A.map (algebraMap ℝ 𝕜)) ∧
    N.opNorm (A.map (algebraMap ℝ 𝕜)) ≤ A.realSpectralRadius + ε

/-- **An optimal norm** for a real matrix `A`: the induced norm of `A` equals the spectral radius
`ρ(A)`.  On `ℂⁿ` the matrix `A` acts through its complexification.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.5. -/
@[blueprint "ctds:sec:efficient-norms:optimal"
  (title := "Optimal norm")
  (statement := /-- Given $A \in \mathbb{R}^{n \times n}$, a norm $N$ on $\mathbb{K}^n$
    (\cref{def:vectorNorm}) is \emph{optimal} for $A$ if the induced norm
    (\cref{def:vectorNorm-opNorm}) equals the spectral radius
    (\cref{ctds:sec:spectral:spectral-radius}): $\rho(A) = \|A\|$.  For
    $\mathbb{K} = \mathbb{C}$, $A$ acts on $\mathbb{C}^n$ as a complex matrix.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.5. -/)]
def IsOptimal (N : VectorNorm 𝕜 (n → 𝕜)) (A : Matrix n n ℝ) : Prop :=
  A.realSpectralRadius = N.opNorm (A.map (algebraMap ℝ 𝕜))

/-- **A logarithmically `ε`-optimal norm** for a real matrix `A`: the log norm of `A` lies between
the spectral abscissa `α(A)` and `α(A) + ε`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.5. -/
@[blueprint "ctds:sec:efficient-norms:log-epsilon-optimal"
  (title := "Logarithmically $\\varepsilon$-optimal norm")
  (statement := /-- Given $A \in \mathbb{R}^{n \times n}$ and $\varepsilon > 0$, a norm $N$ on
    $\mathbb{R}^n$ (\cref{def:vectorNorm}) is \emph{logarithmically $\varepsilon$-optimal} for
    $A$ if the log norm (\cref{def:vectorNorm-logNorm}) satisfies
    $\alpha(A) \le \mu(A) \le \alpha(A) + \varepsilon$, where $\alpha(A)$ is the spectral
    abscissa (\cref{ctds:sec:spectral:spectral-abscissa}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.5. -/)]
def IsLogEpsilonOptimal (N : VectorNorm ℝ (n → ℝ)) (A : Matrix n n ℝ) (ε : ℝ) : Prop :=
  A.spectralAbscissa ≤ N.logNorm A ∧ N.logNorm A ≤ A.spectralAbscissa + ε

/-- **A logarithmically optimal norm** for a real matrix `A`: the log norm of `A` equals the
spectral abscissa `α(A)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.5. -/
@[blueprint "ctds:sec:efficient-norms:log-optimal"
  (title := "Logarithmically optimal norm")
  (statement := /-- Given $A \in \mathbb{R}^{n \times n}$, a norm $N$ on $\mathbb{R}^n$
    (\cref{def:vectorNorm}) is \emph{logarithmically optimal} for $A$ if the log norm
    (\cref{def:vectorNorm-logNorm}) equals the spectral abscissa
    (\cref{ctds:sec:spectral:spectral-abscissa}): $\mu(A) = \alpha(A)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.5. -/)]
def IsLogOptimal (N : VectorNorm ℝ (n → ℝ)) (A : Matrix n n ℝ) : Prop :=
  N.logNorm A = A.spectralAbscissa

end Definitions

/-! ### Extension to `𝕜ⁿ` -/

section Extension

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*}

variable (𝕜) in
/-- **The extension of a monotonic norm on `ℝⁿ` to `𝕜ⁿ`**: `v ↦ N |v|`, with `|v|` the vector of
the moduli of the entries of `v`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.19. -/
@[blueprint "ctds:lemma:optimal-norms-Jordan:extension"
  (title := "Extension of a monotonic norm to $\\mathbb{C}^n$")
  (statement := /-- For a monotonic norm $N$ on $\mathbb{R}^n$
    (\cref{ctds:fact:weighted-norm:monotonic}), the map $v \mapsto N(|v|)$, with
    $|v| = (|v_1|, \dots, |v_n|)$, is a norm on $\mathbb{K}^n$ (\cref{def:vectorNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~3.19. -/)]
noncomputable def extendFromReal (N : VectorNorm ℝ (n → ℝ)) (hN : N.IsMonotone) :
    VectorNorm 𝕜 (n → 𝕜) where
  toFun v := N fun i => ‖v i‖
  map_zero' := by
    change N (fun i => ‖(0 : n → 𝕜) i‖) = 0
    simp only [Pi.zero_apply, norm_zero]
    exact map_zero N
  add_le' v w := by
    refine (hN _ _ fun i => ?_).trans (map_add_le_add N _ _)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact norm_add_le _ _
  neg' v := by simp
  smul' a v := by
    have h : (fun i => ‖(a • v) i‖) = ‖a‖ • fun i => ‖v i‖ := by
      ext i
      simp
    rw [h, map_smul_eq_mul, norm_norm]
  eq_zero_of_map_eq_zero' v h := by
    have h0 := N.eq_zero_of_map_eq_zero' _ h
    ext i
    simpa using congrFun h0 i

@[simp] lemma extendFromReal_apply (N : VectorNorm ℝ (n → ℝ)) (hN : N.IsMonotone) (v : n → 𝕜) :
    N.extendFromReal 𝕜 hN v = N fun i => ‖v i‖ := rfl

/-- **The extension of a monotonic norm is monotonic.**

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.19. -/
@[blueprint "ctds:lemma:optimal-norms-Jordan:extension-monotonic"
  (title := "The extension of a monotonic norm is monotonic")
  (statement := /-- For a monotonic norm $N$ on $\mathbb{R}^n$
    (\cref{ctds:fact:weighted-norm:monotonic}), its extension $v \mapsto N(|v|)$ to
    $\mathbb{K}^n$ (\cref{ctds:lemma:optimal-norms-Jordan:extension}) is monotonic.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~3.19. -/)
  (proof := /-- If $|v_i| \le |w_i|$ for each $i$, monotonicity of $N$ gives
    $N(|v|) \le N(|w|)$. -/)]
theorem isMonotone_extendFromReal (N : VectorNorm ℝ (n → ℝ)) (hN : N.IsMonotone) :
    (N.extendFromReal 𝕜 hN).IsMonotone := by
  intro v w hvw
  exact hN _ _ fun i => by simpa using hvw i

/-- **The extension of a monotonic norm restricts to it.**

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.19. -/
@[blueprint "ctds:lemma:optimal-norms-Jordan:extension-restriction"
  (title := "The extension of a monotonic norm restricts to it")
  (statement := /-- For a monotonic norm $N$ on $\mathbb{R}^n$
    (\cref{ctds:fact:weighted-norm:monotonic}), the restriction
    (\cref{ctds:rem:complex-norms:restriction}) of its extension to $\mathbb{K}^n$
    (\cref{ctds:lemma:optimal-norms-Jordan:extension}) is $N$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~3.19. -/)
  (proof := /-- For real $x$, $N(|x|) = N(x)$, since a monotonic norm is absolute
    (\cref{ctds:fact:weighted-norm:absolute}). -/)]
theorem restrictToReal_extendFromReal (N : VectorNorm ℝ (n → ℝ)) (hN : N.IsMonotone) :
    (N.extendFromReal 𝕜 hN).restrictToReal = N := by
  -- a monotonic norm is absolute: `N |x| = N x`
  ext x
  exact le_antisymm (hN _ _ fun i => by simp) (hN _ _ fun i => by simp)

end Extension

/-! ### The ℓ₂ norm and symmetric matrices -/

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- On `𝕜⁰` every induced norm is `0`. -/
private lemma opNorm_le_of_isEmpty {𝕜 : Type*} [RCLike 𝕜] [IsEmpty n] (N : VectorNorm 𝕜 (n → 𝕜))
    (A : Matrix n n 𝕜) {b : ℝ} (hb : 0 ≤ b) :
    N.opNorm A ≤ b :=
  ContinuousLinearMap.opNorm_le_bound _ hb fun x =>
    calc ‖N.toContinuousLinearMap A x‖ = N (A *ᵥ x.vec) := rfl
      _ = 0 := by rw [Subsingleton.elim (A *ᵥ x.vec) 0, map_zero]
      _ ≤ b * ‖x‖ := mul_nonneg hb (norm_nonneg _)

/-- On `ℝ⁰`, `μ(A) = 0 = α(A)`. -/
private lemma logNorm_eq_spectralAbscissa_of_isEmpty [IsEmpty n] (N : VectorNorm ℝ (n → ℝ))
    (A : Matrix n n ℝ) :
    N.logNorm A = A.spectralAbscissa := by
  have : Subsingleton (WithVectorNorm N) := (WithVectorNorm.equivE N).subsingleton
  have h0 : (fun h : ℝ => ‖1 + h • N.toContinuousLinearMap A‖) = fun _ => 0 :=
    funext fun h => by rw [Subsingleton.elim (1 + h • N.toContinuousLinearMap A) 0, norm_zero]
  rw [spectralAbscissa, spectrum.of_subsingleton, Set.image_empty, Real.sSup_empty,
    VectorNorm.logNorm, _root_.logNorm, h0]
  exact congrFun (derivWithin_const (𝕜 := ℝ) _ (0 : ℝ)) 0

/-- The spectral radius is nonnegative. -/
private lemma realSpectralRadius_nonneg (A : Matrix n n ℝ) : 0 ≤ A.realSpectralRadius :=
  Real.sSup_nonneg fun _ ⟨ν, _, h⟩ => h ▸ norm_nonneg ν

/-- A real eigenvalue of `A` is a complex eigenvalue of `A`. -/
private lemma ofReal_mem_spectrum_complexify {A : Matrix n n ℝ} {s : ℝ}
    (hs : s ∈ spectrum ℝ A) :
    (s : ℂ) ∈ spectrum ℂ A.complexify := by
  obtain ⟨w, hw0, hw⟩ := (mem_spectrum_iff_exists_eigenpair A s).1 hs
  refine (mem_spectrum_iff_exists_eigenpair _ _).2
    ⟨fun i => (w i : ℂ), fun h => hw0 (funext fun i => by simpa using congrFun h i), ?_⟩
  ext i
  simpa [hw, complexify_eq_map, Function.comp_def] using ((algebraMap ℝ ℂ).map_mulVec A w i).symm

/-- **The ℓ₂ norm is optimal for a symmetric matrix**: `‖A‖₂ = ρ(A)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.5. -/
@[blueprint "ctds:sec:efficient-norms:symmetric-optimal"
  (title := "The $\\ell_2$ norm is optimal for symmetric matrices")
  (statement := /-- For every symmetric $A \in \mathbb{R}^{n \times n}$, the $\ell_2$ norm
    (\cref{def:vectorNorm-lpNorm}) is optimal for $A$
    (\cref{ctds:sec:efficient-norms:optimal}): $\|A\|_2 = \rho(A)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.5. -/)
  (proof := /-- By \cref{ctds:eq:rho-norm}, $\rho(A) \le \|A\|_2$.  Conversely, by
    \cref{ctds:table:lognorms:opNorm-euclidean},
    $\|A\|_2 = \sqrt{\lambda_{\max}(A^\top A)} = \sqrt{\lambda_{\max}(A^2)}$.  Let $\mu > 0$ be
    an eigenvalue of $A^2$, with $A^2 v = \mu v$, $v \neq 0$.  Either $(A + \sqrt{\mu} I_n) v = 0$,
    so $-\sqrt{\mu}$ is an eigenvalue of $A$, or $w = (A + \sqrt{\mu} I_n) v \neq 0$ satisfies
    $A w = \sqrt{\mu} w$.  Either way $\sqrt{\mu} \le \rho(A)$, so
    $\lambda_{\max}(A^2) \le \rho(A)^2$ and $\|A\|_2 \le \rho(A)$ (for $n = 0$ both sides
    are $0$). -/)]
theorem isOptimal_lpNorm_two_of_isSymm {A : Matrix n n ℝ} (hA : A.IsSymm) :
    (lpNorm ℝ 2).IsOptimal A := by
  have hρ := realSpectralRadius_nonneg A
  rw [IsOptimal, show A.map (algebraMap ℝ ℝ) = A from A.map_id]
  refine le_antisymm (realSpectralRadius_le_opNorm _ A) ?_
  rcases isEmpty_or_nonempty n with hn | hn
  · exact opNorm_le_of_isEmpty _ _ hρ
  rw [opNorm_euclidean_eq_sqrt_lambdaMax, hA.eq, ← Real.sqrt_sq hρ]
  refine Real.sqrt_le_sqrt (Real.sSup_le (fun μ hμ => ?_) (sq_nonneg _))
  rcases le_or_gt μ 0 with hμ0 | hμ0
  · exact hμ0.trans (sq_nonneg _)
  -- `A² v = μ v` with `μ > 0`: then `-√μ` or `√μ` is an eigenvalue of `A`
  obtain ⟨v, hv0, hv⟩ := (mem_spectrum_iff_exists_eigenpair _ μ).1 hμ
  obtain ⟨s, hs, hsμ⟩ : ∃ s ∈ spectrum ℝ A, |s| = √μ := by
    by_cases h : A *ᵥ v + √μ • v = 0
    · refine ⟨-√μ, (mem_spectrum_iff_exists_eigenpair A _).2 ⟨v, hv0, ?_⟩, by simp⟩
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left h
    · refine ⟨√μ, (mem_spectrum_iff_exists_eigenpair A _).2 ⟨_, h, ?_⟩,
        abs_of_nonneg (Real.sqrt_nonneg _)⟩
      rw [mulVec_add, mulVec_mulVec, hv, mulVec_smul, smul_add, smul_smul,
        Real.mul_self_sqrt hμ0.le, add_comm]
  have hsρ := norm_le_realSpectralRadius A (ofReal_mem_spectrum_complexify hs)
  rw [Complex.norm_real, Real.norm_eq_abs, hsμ] at hsρ
  calc μ = √μ ^ 2 := (Real.sq_sqrt hμ0.le).symm
    _ ≤ A.realSpectralRadius ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsρ 2

/-- **The ℓ₂ norm is logarithmically optimal for a symmetric matrix**: `μ₂(A) = α(A)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.5. -/
@[blueprint "ctds:sec:efficient-norms:symmetric-log-optimal"
  (title := "The $\\ell_2$ norm is logarithmically optimal for symmetric matrices")
  (statement := /-- For every symmetric $A \in \mathbb{R}^{n \times n}$, the $\ell_2$ norm
    (\cref{def:vectorNorm-lpNorm}) is logarithmically optimal for $A$
    (\cref{ctds:sec:efficient-norms:log-optimal}): $\mu_2(A) = \alpha(A)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.5. -/)
  (proof := /-- By \cref{ctds:eq:lognorm:abscissa-bounds:upper}, $\alpha(A) \le \mu_2(A)$.
    Conversely, by \cref{thm:logNorm-euclidean-isGreatest}, $\mu_2(A)$ is an eigenvalue of
    $(A + A^\top)/2 = A$, a real one, so $\mu_2(A) \le \alpha(A)$ (for $n = 0$ both sides
    are $0$). -/)]
theorem isLogOptimal_lpNorm_two_of_isSymm {A : Matrix n n ℝ} (hA : A.IsSymm) :
    (lpNorm ℝ 2).IsLogOptimal A := by
  refine le_antisymm ?_ (spectralAbscissa_le_logNorm _ A)
  rcases isEmpty_or_nonempty n with hn | hn
  · exact (logNorm_eq_spectralAbscissa_of_isEmpty _ A).le
  -- `μ₂(A)` is an eigenvalue of `(A + Aᵀ) / 2 = A`
  have h := (logNorm_euclidean_isGreatest A).1
  rw [hA.eq, ← two_smul ℝ A, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at h
  simpa using re_le_spectralAbscissa A (ofReal_mem_spectrum_complexify h)

/-! ### `ε`-optimal norms via triangularization -/

/-- The induced norm of a diagonal matrix in a monotonic norm is at most every nonnegative bound
on the moduli of its diagonal entries. -/
private lemma opNorm_le_of_isDiag {𝕜 : Type*} [RCLike 𝕜] {N : VectorNorm 𝕜 (n → 𝕜)}
    (hN : N.IsMonotone) {D : Matrix n n 𝕜} (hD : D.IsDiag) {b : ℝ} (hb : 0 ≤ b)
    (hDb : ∀ i, ‖D i i‖ ≤ b) :
    N.opNorm D ≤ b := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact opNorm_le_of_isEmpty N D hb
  rw [opNorm_eq_sup'_norm_of_isDiag hN hD]
  exact Finset.sup'_le _ _ fun i _ => hDb i

/-- Similar matrices have the same spectrum. -/
private lemma spectrum_mul_mul_inv {S : Matrix n n ℂ} (hS : IsUnit S) (M : Matrix n n ℂ) :
    spectrum ℂ (S * M * S⁻¹) = spectrum ℂ M := by
  simpa [coe_units_inv] using spectrum.units_conjugate (R := ℂ) (u := hS.unit) (a := M)

/-- The spectral radius is at most every induced norm on `ℂⁿ`. -/
private lemma realSpectralRadius_le_opNorm_complexify (N : VectorNorm ℂ (n → ℂ))
    (A : Matrix n n ℝ) :
    A.realSpectralRadius ≤ N.opNorm A.complexify :=
  Real.sSup_le (fun _ ⟨_, hν, h⟩ => h ▸ N.norm_le_opNorm_of_mem_spectrum hν) (norm_nonneg _)

/-- The diagonal entries of a diagonal matrix similar to `A` are eigenvalues of `A`. -/
private lemma diag_mem_spectrum_of_isDiag {A : Matrix n n ℝ} {S : Matrix n n ℂ} (hS : IsUnit S)
    (hSA : (S * A.complexify * S⁻¹).IsDiag) (i : n) :
    (S * A.complexify * S⁻¹) i i ∈ spectrum ℂ A.complexify := by
  rw [← spectrum_mul_mul_inv hS, ← hSA.diagonal_diag, spectrum_diagonal]
  exact ⟨i, by simp⟩

/-- The diagonal entries of a triangular matrix `Λ + U` similar to `A` are eigenvalues of `A`: the
determinant of the triangular matrix `Λᵢᵢ I - (Λ + U)` is the product of its diagonal entries, one
of which is `0`. -/
private lemma diag_mem_spectrum_of_triangularizes {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {S Λ U : Matrix (Fin m) (Fin m) ℂ} (hS : IsUnit S) (hSA : S * A.complexify * S⁻¹ = Λ + U)
    (hΛ : Λ.IsDiag) (hU : ∀ i j, j ≤ i → U i j = 0) (i : Fin m) :
    Λ i i ∈ spectrum ℂ A.complexify := by
  have htri : (algebraMap ℂ (Matrix (Fin m) (Fin m) ℂ) (Λ i i) - (Λ + U)).IsUpperTriangular :=
    fun k l (hlk : l < k) => by
      simp [algebraMap_matrix_apply, hlk.ne', hΛ hlk.ne', hU k l hlk.le]
  rw [← spectrum_mul_mul_inv hS, hSA, spectrum.mem_iff, isUnit_iff_isUnit_det,
    det_of_isUpperTriangular htri,
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [algebraMap_matrix_apply, hU i i le_rfl])]
  exact not_isUnit_zero

/-- Similarity by the scaled diagonal matrix shrinks a strictly upper triangular `U`: for
`δ ∈ (0, 1]`, `|U_δ| ≤ δ |U|` entrywise, so `‖U_δ‖ ≤ δ ‖|U|‖` in a monotonic norm. -/
private lemma opNorm_scaledDiagonal_mul_mul_le {m : ℕ} {N : VectorNorm ℂ (Fin m → ℂ)}
    (hN : N.IsMonotone) {U : Matrix (Fin m) (Fin m) ℂ} (hU : ∀ i j, j ≤ i → U i j = 0) {δ : ℝ}
    (hδ : δ ∈ Set.Ioc 0 1) :
    N.opNorm (scaledDiagonal (δ : ℂ)⁻¹ * U * scaledDiagonal (δ : ℂ)) ≤
      δ * N.opNorm (U.map fun a => (‖a‖ : ℂ)) := by
  have hδ0 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.1.ne'
  -- `|U_δ| ≤ δ |U|` entrywise
  have hle (i j : Fin m) :
      ‖(scaledDiagonal (δ : ℂ)⁻¹ * U * scaledDiagonal (δ : ℂ) : Matrix (Fin m) (Fin m) ℂ) i j‖ ≤
        δ * ‖U i j‖ := by
    rw [scaledDiagonal_inv_mul_mul_scaledDiagonal_apply hδ0, norm_mul, norm_zpow,
      Complex.norm_real, Real.norm_of_nonneg hδ.1.le]
    rcases le_or_gt j i with hji | hij
    · simp [hU i j hji]
    · gcongr
      calc δ ^ ((j : ℤ) - i) ≤ δ ^ (1 : ℤ) :=
            zpow_le_zpow_right_of_le_one₀ hδ.1 hδ.2 (by omega)
        _ = δ := zpow_one δ
  set Uδ := scaledDiagonal (δ : ℂ)⁻¹ * U * scaledDiagonal (δ : ℂ)
  calc N.opNorm Uδ ≤ N.opNorm (Uδ.map fun a => (‖a‖ : ℂ)) := opNorm_le_opNorm_map_norm hN Uδ
    _ ≤ N.opNorm ((Uδ.map fun a => (‖a‖ : ℂ)) +
          (Matrix.of fun i j => δ * ‖U i j‖ - ‖Uδ i j‖).map (algebraMap ℝ ℂ)) :=
        opNorm_map_norm_le_opNorm_add hN Uδ fun i j => sub_nonneg.2 (hle i j)
    _ = N.opNorm ((δ : ℂ) • U.map fun a => (‖a‖ : ℂ)) := by
        congr 1
        ext i j
        simp
    _ = δ * N.opNorm (U.map fun a => (‖a‖ : ℂ)) := by
        rw [opNorm, opNorm, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ.1.le]

/-- The computation behind (3.45a) and (3.45b): with `R = sdg(δ⁻¹) S`, the matrix
`R (a I + b A) R⁻¹` is `a I + b Λ + b U_δ`, so its induced norm is at most
`‖a I + b Λ‖ + |b| δ ‖|U|‖`. -/
private lemma opNorm_weighted_scaledDiagonal_mul_smul_add_le {m : ℕ}
    {N : VectorNorm ℂ (Fin m → ℂ)} (hN : N.IsMonotone) {A : Matrix (Fin m) (Fin m) ℝ}
    {S Λ U : Matrix (Fin m) (Fin m) ℂ} (hSA : S * A.complexify * S⁻¹ = Λ + U) (hΛ : Λ.IsDiag)
    (hU : ∀ i j, j ≤ i → U i j = 0) {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1)
    (hW : IsUnit (scaledDiagonal (δ : ℂ)⁻¹ * S)) (a b : ℂ) :
    (N.weighted hW).opNorm (a • 1 + b • A.complexify) ≤
      N.opNorm (a • 1 + b • Λ) + ‖b‖ * (δ * N.opNorm (U.map fun a => (‖a‖ : ℂ))) := by
  have hδ0 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.1.ne'
  have hS : IsUnit S := isUnit_of_mul_isUnit_right hW
  have hconj : scaledDiagonal (δ : ℂ)⁻¹ * S * (a • 1 + b • A.complexify) *
      (scaledDiagonal (δ : ℂ)⁻¹ * S)⁻¹ =
      (a • 1 + b • Λ) + b • (scaledDiagonal (δ : ℂ)⁻¹ * U * scaledDiagonal (δ : ℂ)) := by
    -- `S (a I + b A) S⁻¹ = a I + b (Λ + U)`, then scale entry `(i, j)` by `δ^(j - i)`
    have hS' : S * (a • 1 + b • A.complexify) * S⁻¹ = a • 1 + b • (Λ + U) := by
      rw [← hSA, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        mul_nonsing_inv _ ((isUnit_iff_isUnit_det S).1 hS), Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc]
    rw [Matrix.mul_inv_rev, inv_scaledDiagonal (inv_ne_zero hδ0), inv_inv,
      show scaledDiagonal (δ : ℂ)⁻¹ * S * (a • 1 + b • A.complexify) *
        (S⁻¹ * scaledDiagonal (δ : ℂ)) = scaledDiagonal (δ : ℂ)⁻¹ *
        (S * (a • 1 + b • A.complexify) * S⁻¹) * scaledDiagonal (δ : ℂ) by
          simp only [Matrix.mul_assoc], hS']
    ext i j
    simp only [scaledDiagonal_inv_mul_mul_scaledDiagonal_apply hδ0, Matrix.add_apply,
      Matrix.smul_apply]
    rcases eq_or_ne i j with rfl | hij
    · simp
      ring
    · simp [one_apply_ne hij, hΛ hij]
      ring
  rw [opNorm_weighted, hconj]
  calc N.opNorm ((a • 1 + b • Λ) + b • (scaledDiagonal (δ : ℂ)⁻¹ * U * scaledDiagonal (δ : ℂ)))
      ≤ N.opNorm (a • 1 + b • Λ) +
          ‖b‖ * N.opNorm (scaledDiagonal (δ : ℂ)⁻¹ * U * scaledDiagonal (δ : ℂ)) := by
        simp only [opNorm, map_add, map_smul, ← norm_smul]
        exact norm_add_le _ _
    _ ≤ _ := by
        gcongr
        exact opNorm_scaledDiagonal_mul_mul_le hN hU hδ

/-- The log norm bound behind (3.45b) and the diagonalizable case: if, for every `h > 0`,
`‖I + h A‖ ≤ ‖I + h Λ‖ + h c` in a norm on `ℂⁿ`, with `Λ` diagonal with eigenvalues of `A` on
its diagonal, then `μ(A) ≤ α(A) + c` in the restriction of that norm to `ℝⁿ`.  Since
`|1 + h λ| ≤ 1 + h Re(λ) + h² |λ|² / 2`, `μ(A) ≤ (‖I + h A‖ - 1) / h ≤ α(A) + c + h ρ(A)² / 2`;
let `h → 0⁺`. -/
private lemma logNorm_restrictToReal_le {N' N : VectorNorm ℂ (n → ℂ)} (hN : N.IsMonotone)
    {A : Matrix n n ℝ} {Λ : Matrix n n ℂ} (hΛ : Λ.IsDiag)
    (hspec : ∀ i, Λ i i ∈ spectrum ℂ A.complexify) {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ h : ℝ, 0 < h →
      N'.opNorm (1 + (h : ℂ) • A.complexify) ≤ N.opNorm (1 + (h : ℂ) • Λ) + h * c) :
    N'.restrictToReal.logNorm A ≤ A.spectralAbscissa + c := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [logNorm_eq_spectralAbscissa_of_isEmpty]
    linarith
  set α := A.spectralAbscissa
  set ρ := A.realSpectralRadius
  have key (h : ℝ) (hh : h ∈ Set.Ioo 0 (1 / (|α| + 1))) :
      N'.restrictToReal.logNorm A ≤ α + c + h * ρ ^ 2 / 2 := by
    obtain ⟨h0, h1⟩ := hh
    rw [lt_div_iff₀ (by positivity)] at h1
    -- `|1 + h λ| ≤ 1 + h Re(λ) + h² |λ|² / 2 ≤ 1 + h α + h² ρ² / 2` for every eigenvalue `λ`
    have hdiag (i : n) : ‖(1 + (h : ℂ) • Λ) i i‖ ≤ 1 + h * α + h ^ 2 * ρ ^ 2 / 2 := by
      set ν := Λ i i
      have hsq : ‖1 + h * ν‖ ^ 2 = 1 + 2 * h * ν.re + h ^ 2 * ‖ν‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp
        ring
      have hν : ‖1 + h * ν‖ ≤ 1 + h * ν.re + h ^ 2 * ‖ν‖ ^ 2 / 2 := by
        refine le_of_pow_le_pow_left₀ two_ne_zero ?_ ?_
        · nlinarith [sq_nonneg ‖1 + h * ν‖]
        · nlinarith [sq_nonneg (h * ν.re + h ^ 2 * ‖ν‖ ^ 2 / 2)]
      have hre := re_le_spectralAbscissa A (hspec i)
      have hnorm := norm_le_realSpectralRadius A (hspec i)
      simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul]
      refine hν.trans ?_
      gcongr
    have hb : 0 ≤ 1 + h * α + h ^ 2 * ρ ^ 2 / 2 := by
      nlinarith [neg_abs_le α, sq_nonneg (h * ρ)]
    calc N'.restrictToReal.logNorm A
        ≤ (‖1 + h • N'.restrictToReal.toContinuousLinearMap A‖ - ‖1‖) / h :=
          derivWithin_norm_add_smul_le _ _ h0
      _ = (N'.restrictToReal.opNorm (1 + h • A) - 1) / h := by
          rw [norm_one, opNorm, map_add, map_one, map_smul]
      _ ≤ (N'.opNorm (1 + (h : ℂ) • A.complexify) - 1) / h := by
          gcongr
          have h' := opNorm_restrictToReal_le N' (1 + h • A)
          rwa [← complexify_eq_map, complexify_add, complexify_one, complexify_smul] at h'
      _ ≤ (1 + h * α + h ^ 2 * ρ ^ 2 / 2 + h * c - 1) / h := by
          gcongr
          refine (hbound h h0).trans ?_
          gcongr
          exact opNorm_le_of_isDiag hN (isDiag_one.add (IsDiag.smul _ hΛ)) hb hdiag
      _ = α + c + h * ρ ^ 2 / 2 := by
          field_simp
          ring
  refine ge_of_tendsto ?_ (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by positivity)) key)
  have hcont : Continuous fun h : ℝ => α + c + h * ρ ^ 2 / 2 := by fun_prop
  simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- **The upper bound (3.45a)**: for a monotonic norm on `ℂⁿ`, an invertible `S` with
`S A S⁻¹ = Λ + U`, `Λ` diagonal and `U` strictly upper triangular, and `δ ∈ (0, 1]`, the induced
norm of `A` in `x ↦ N (sdg(δ⁻¹) S x)` is at most `ρ(A) + δ ‖|U|‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.19,
equation (3.45a). -/
@[blueprint "ctds:eq:triangular-optimality:norm"
  (title := "$\\varepsilon$-optimal weighted norms via triangularization: the induced norm")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$, let $N$ be a monotonic norm on
    $\mathbb{C}^n$ (\cref{ctds:fact:weighted-norm:monotonic}), and let
    $S \in \mathbb{C}^{n \times n}$ satisfy $S A S^{-1} = \Lambda + U$, where $\Lambda$ is
    diagonal and $U$ is strictly upper triangular.  Then, for each $\delta \in (0, 1]$ with
    $\operatorname{sdg}(\delta^{-1}) S$ invertible (equivalently, $S$ invertible), the induced
    norm (\cref{def:vectorNorm-opNorm}) of $A$ in the weighted
    norm $x \mapsto N(\operatorname{sdg}(\delta^{-1}) S x)$ (\cref{def:vectorNorm-weighted},
    \cref{ctds:eq:scaled-diagonal}) satisfies
    \[ \|A\|_{\operatorname{sdg}(\delta^{-1}) S} \le \rho(A) + \delta \, \||U|\|, \]
    where $|U| = (|u_{ij}|)$ and $\||U|\|$ is its induced norm in $N$.  With
    \cref{ctds:rem:complex-norms:rho-norm},
    $\rho(A) \le \|A\|_{\operatorname{sdg}(\delta^{-1}) S} \le \rho(A) + \delta \, \||U|\|$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~3.19,
    equation~(3.45a). -/)
  (proof := /-- By \cref{ctds:eq:scaled-diagonal-similarity},
    $\operatorname{sdg}(\delta^{-1}) S A S^{-1} \operatorname{sdg}(\delta) = \Lambda + U_\delta$
    with $(U_\delta)_{ij} = \delta^{j-i} u_{ij}$.  Since $U$ is strictly upper triangular and
    $\delta \le 1$, $|U_\delta| \le \delta |U|$ entrywise, so
    \cref{ctds:rem:complex-norms:monotonicity-induced:abs} and
    \cref{ctds:rem:complex-norms:monotonicity-induced:add} give
    $\|U_\delta\| \le \||U_\delta|\| \le \delta \||U|\|$.  The characteristic polynomial of the
    triangular matrix $\Lambda + U$ is $\prod_i (t - \Lambda_{ii})$ and similar matrices have the
    same spectrum, so the $\Lambda_{ii}$ are the eigenvalues of $A$ and
    \cref{ctds:rem:complex-norms:diagonal-norm} gives $\|\Lambda\| = \rho(A)$ (for $n = 0$ both
    sides are $0$).  By \cref{thm:vectorNorm-opNorm-weighted} and subadditivity,
    $\|A\|_{\operatorname{sdg}(\delta^{-1}) S} = \|\Lambda + U_\delta\| \le \|\Lambda\| +
    \|U_\delta\| \le \rho(A) + \delta \||U|\|$. -/)]
theorem opNorm_weighted_scaledDiagonal_mul_le {m : ℕ} {N : VectorNorm ℂ (Fin m → ℂ)}
    (hN : N.IsMonotone) {A : Matrix (Fin m) (Fin m) ℝ} {S Λ U : Matrix (Fin m) (Fin m) ℂ}
    (hSA : S * A.complexify * S⁻¹ = Λ + U) (hΛ : Λ.IsDiag) (hU : ∀ i j, j ≤ i → U i j = 0)
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) (hW : IsUnit (scaledDiagonal (δ : ℂ)⁻¹ * S)) :
    (N.weighted hW).opNorm A.complexify ≤
      A.realSpectralRadius + δ * N.opNorm (U.map fun a => (‖a‖ : ℂ)) := by
  calc (N.weighted hW).opNorm A.complexify
      = (N.weighted hW).opNorm ((0 : ℂ) • 1 + (1 : ℂ) • A.complexify) := by simp
    _ ≤ N.opNorm ((0 : ℂ) • 1 + (1 : ℂ) • Λ) +
          ‖(1 : ℂ)‖ * (δ * N.opNorm (U.map fun a => (‖a‖ : ℂ))) :=
        opNorm_weighted_scaledDiagonal_mul_smul_add_le hN hSA hΛ hU hδ hW 0 1
    _ ≤ A.realSpectralRadius + δ * N.opNorm (U.map fun a => (‖a‖ : ℂ)) := by
        -- `‖Λ‖ = max |Λᵢᵢ| ≤ ρ(A)`, the `Λᵢᵢ` being eigenvalues of `A`
        simp only [zero_smul, one_smul, zero_add, norm_one, one_mul]
        gcongr
        exact opNorm_le_of_isDiag hN hΛ (realSpectralRadius_nonneg A)
          fun i => norm_le_realSpectralRadius A
            (diag_mem_spectrum_of_triangularizes (isUnit_of_mul_isUnit_right hW) hSA hΛ hU i)

/-- **The upper bound (3.45b), on `ℝⁿ`**: in the setting of (3.45a), the log norm of `A` in the
restriction to `ℝⁿ` of `x ↦ N (sdg(δ⁻¹) S x)` is at most `α(A) + δ ‖|U|‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.19,
equation (3.45b). -/
@[blueprint "ctds:eq:triangular-optimality:lognorm"
  (title := "$\\varepsilon$-optimal weighted norms via triangularization: the log norm")
  (statement := /-- In the setting of \cref{ctds:eq:triangular-optimality:norm}, for each
    $\delta \in (0, 1]$, the log norm (\cref{def:vectorNorm-logNorm}) of $A$ in the restriction
    to $\mathbb{R}^n$ (\cref{ctds:rem:complex-norms:restriction}) of the weighted norm
    $x \mapsto N(\operatorname{sdg}(\delta^{-1}) S x)$ satisfies
    \[ \mu(A) \le \alpha(A) + \delta \, \||U|\|. \]
    With \cref{ctds:eq:lognorm:abscissa-bounds:upper}, $\alpha(A) \le \mu(A) \le \alpha(A) +
    \delta \, \||U|\|$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~3.19,
    equation~(3.45b). -/)
  (proof := /-- For $h > 0$, \cref{ctds:rem:complex-norms:restriction-opNorm} and the
    computation in the proof of \cref{ctds:eq:triangular-optimality:norm} give
    $\|I_n + h A\| \le \|I_n + h \Lambda\| + h \|U_\delta\|
    \le \max_i |1 + h \lambda_i| + h \delta \||U|\|$, with $\lambda_i$ the eigenvalues of $A$, by
    \cref{ctds:rem:complex-norms:diagonal-norm}.  Since
    $|1 + h \lambda_i| \le 1 + h \operatorname{Re}(\lambda_i) + h^2 |\lambda_i|^2 / 2$, subtracting
    $1$, dividing by $h$ and letting $h \to 0^+$ gives
    $\mu(A) \le \max_i \operatorname{Re}(\lambda_i) + \delta \||U|\| = \alpha(A) +
    \delta \||U|\|$. -/)]
theorem logNorm_restrictToReal_weighted_scaledDiagonal_mul_le {m : ℕ}
    {N : VectorNorm ℂ (Fin m → ℂ)} (hN : N.IsMonotone) {A : Matrix (Fin m) (Fin m) ℝ}
    {S Λ U : Matrix (Fin m) (Fin m) ℂ} (hSA : S * A.complexify * S⁻¹ = Λ + U) (hΛ : Λ.IsDiag)
    (hU : ∀ i j, j ≤ i → U i j = 0) {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1)
    (hW : IsUnit (scaledDiagonal (δ : ℂ)⁻¹ * S)) :
    (N.weighted hW).restrictToReal.logNorm A ≤
      A.spectralAbscissa + δ * N.opNorm (U.map fun a => (‖a‖ : ℂ)) := by
  refine logNorm_restrictToReal_le hN hΛ
    (diag_mem_spectrum_of_triangularizes (isUnit_of_mul_isUnit_right hW) hSA hΛ hU)
    (mul_nonneg hδ.1.le (norm_nonneg _)) fun h hh => ?_
  simpa [abs_of_pos hh, mul_assoc] using
    opNorm_weighted_scaledDiagonal_mul_smul_add_le hN hSA hΛ hU hδ hW 1 h

/-- **Lemma 3.19(i)**: in the setting of (3.45a), if `δ ‖|U|‖ ≤ ε`, then
`x ↦ N (sdg(δ⁻¹) S x)` is an `ε`-optimal norm on `ℂⁿ` for `A`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.19(i). -/
@[blueprint "ctds:fact:optimal-norms-Jordan:epsilon-optimal"
  (title := "$\\varepsilon$-optimal weighted norms via triangularization")
  (statement := /-- In the setting of \cref{ctds:eq:triangular-optimality:norm}, given
    $\varepsilon > 0$ and $\delta \in (0, 1]$ with $\delta \||U|\| \le \varepsilon$, the norm
    $x \mapsto N(\operatorname{sdg}(\delta^{-1}) S x)$ on $\mathbb{C}^n$ is $\varepsilon$-optimal
    for $A$ (\cref{ctds:sec:efficient-norms:epsilon-optimal}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~3.19(i). -/)
  (proof := /-- The lower bound is \cref{ctds:rem:complex-norms:rho-norm} at an eigenvalue of
    largest modulus; the upper bound is \cref{ctds:eq:triangular-optimality:norm}. -/)]
theorem isEpsilonOptimal_weighted_scaledDiagonal_mul {m : ℕ} {N : VectorNorm ℂ (Fin m → ℂ)}
    (hN : N.IsMonotone) {A : Matrix (Fin m) (Fin m) ℝ} {S Λ U : Matrix (Fin m) (Fin m) ℂ}
    (hSA : S * A.complexify * S⁻¹ = Λ + U) (hΛ : Λ.IsDiag) (hU : ∀ i j, j ≤ i → U i j = 0)
    {δ ε : ℝ} (hδ : δ ∈ Set.Ioc 0 1) (hW : IsUnit (scaledDiagonal (δ : ℂ)⁻¹ * S))
    (hε : δ * N.opNorm (U.map fun a => (‖a‖ : ℂ)) ≤ ε) :
    (N.weighted hW).IsEpsilonOptimal A ε :=
  ⟨realSpectralRadius_le_opNorm_complexify _ A,
    (opNorm_weighted_scaledDiagonal_mul_le hN hSA hΛ hU hδ hW).trans (by linarith)⟩

/-- **Lemma 3.19(ii)**: for a monotonic norm on `ℂⁿ` and an invertible `S` that diagonalizes `A`,
`x ↦ N (S x)` is an optimal norm on `ℂⁿ` for `A`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.19(ii). -/
@[blueprint "ctds:fact:optimal-norms-Jordan:diagonalizable"
  (title := "Optimal weighted norms via diagonalization")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$, let $N$ be a monotonic norm on
    $\mathbb{C}^n$ (\cref{ctds:fact:weighted-norm:monotonic}), and let
    $S \in \mathbb{C}^{n \times n}$ be invertible with $S A S^{-1}$ diagonal.  Then the norm
    $x \mapsto N(S x)$ (\cref{def:vectorNorm-weighted}) is optimal for $A$
    (\cref{ctds:sec:efficient-norms:optimal}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~3.19(ii). -/)
  (proof := /-- By \cref{thm:vectorNorm-opNorm-weighted}, $\|A\|_S = \|S A S^{-1}\|$, which is
    the largest modulus of a diagonal entry by \cref{ctds:rem:complex-norms:diagonal-norm} (for
    $n = 0$ both sides are $0$).  The diagonal matrix $S A S^{-1}$ is similar to $A$, so its
    diagonal entries are the eigenvalues of $A$, and this is $\rho(A)$. -/)]
theorem isOptimal_weighted_of_isDiag {N : VectorNorm ℂ (n → ℂ)} (hN : N.IsMonotone)
    {A : Matrix n n ℝ} {S : Matrix n n ℂ} (hS : IsUnit S) (hSA : (S * A.complexify * S⁻¹).IsDiag) :
    (N.weighted hS).IsOptimal A := by
  refine le_antisymm (realSpectralRadius_le_opNorm_complexify _ A) ?_
  -- `‖A‖_S = ‖S A S⁻¹‖ = max |(S A S⁻¹)ᵢᵢ| ≤ ρ(A)`
  rw [← complexify_eq_map, opNorm_weighted]
  exact opNorm_le_of_isDiag hN hSA (realSpectralRadius_nonneg A)
    fun i => norm_le_realSpectralRadius A (diag_mem_spectrum_of_isDiag hS hSA i)

/-- **The restrictions to `ℝⁿ` are `ε`-optimal**: in the setting of Lemma 3.19(i), the
restriction to `ℝⁿ` of `x ↦ N (sdg(δ⁻¹) S x)` is `ε`-optimal and logarithmically `ε`-optimal for
`A`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.19. -/
@[blueprint "ctds:lemma:optimal-norms-Jordan:restriction-epsilon-optimal"
  (title := "Restrictions of the triangularizing norms are $\\varepsilon$-optimal")
  (statement := /-- In the setting of \cref{ctds:fact:optimal-norms-Jordan:epsilon-optimal}, the
    restriction to $\mathbb{R}^n$ (\cref{ctds:rem:complex-norms:restriction}) of the norm
    $x \mapsto N(\operatorname{sdg}(\delta^{-1}) S x)$ is $\varepsilon$-optimal
    (\cref{ctds:sec:efficient-norms:epsilon-optimal}) and logarithmically $\varepsilon$-optimal
    (\cref{ctds:sec:efficient-norms:log-epsilon-optimal}) for $A$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~3.19. -/)
  (proof := /-- The lower bounds are \cref{ctds:eq:rho-norm} and
    \cref{ctds:eq:lognorm:abscissa-bounds:upper}, valid for every norm on $\mathbb{R}^n$.  The
    upper bounds: \cref{ctds:rem:complex-norms:restriction-opNorm} with
    \cref{ctds:eq:triangular-optimality:norm}, and
    \cref{ctds:eq:triangular-optimality:lognorm}. -/)]
theorem isEpsilonOptimal_restrictToReal_weighted_scaledDiagonal_mul {m : ℕ}
    {N : VectorNorm ℂ (Fin m → ℂ)} (hN : N.IsMonotone) {A : Matrix (Fin m) (Fin m) ℝ}
    {S Λ U : Matrix (Fin m) (Fin m) ℂ} (hSA : S * A.complexify * S⁻¹ = Λ + U) (hΛ : Λ.IsDiag)
    (hU : ∀ i j, j ≤ i → U i j = 0) {δ ε : ℝ} (hδ : δ ∈ Set.Ioc 0 1)
    (hW : IsUnit (scaledDiagonal (δ : ℂ)⁻¹ * S))
    (hε : δ * N.opNorm (U.map fun a => (‖a‖ : ℂ)) ≤ ε) :
    (N.weighted hW).restrictToReal.IsEpsilonOptimal A ε ∧
      (N.weighted hW).restrictToReal.IsLogEpsilonOptimal A ε := by
  have hmap : A.map (algebraMap ℝ ℝ) = A := A.map_id
  refine ⟨⟨by simpa [hmap] using realSpectralRadius_le_opNorm _ A, ?_⟩,
    ⟨spectralAbscissa_le_logNorm _ A, ?_⟩⟩
  · rw [hmap]
    exact (opNorm_restrictToReal_le _ A).trans
      ((opNorm_weighted_scaledDiagonal_mul_le hN hSA hΛ hU hδ hW).trans (by linarith))
  · exact (logNorm_restrictToReal_weighted_scaledDiagonal_mul_le hN hSA hΛ hU hδ hW).trans
      (by linarith)

/-- **The restriction to `ℝⁿ` of a diagonalizing norm is optimal**: in the setting of
Lemma 3.19(ii), the restriction to `ℝⁿ` of `x ↦ N (S x)` is optimal and logarithmically optimal
for `A`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.19. -/
@[blueprint "ctds:lemma:optimal-norms-Jordan:restriction-optimal"
  (title := "Restrictions of the diagonalizing norms are optimal")
  (statement := /-- In the setting of \cref{ctds:fact:optimal-norms-Jordan:diagonalizable}, the
    restriction to $\mathbb{R}^n$ (\cref{ctds:rem:complex-norms:restriction}) of the norm
    $x \mapsto N(S x)$ is optimal (\cref{ctds:sec:efficient-norms:optimal}) and logarithmically
    optimal (\cref{ctds:sec:efficient-norms:log-optimal}) for $A$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~3.19. -/)
  (proof := /-- The lower bounds are \cref{ctds:eq:rho-norm} and
    \cref{ctds:eq:lognorm:abscissa-bounds:upper}.  The upper bound for the induced norm is
    \cref{ctds:rem:complex-norms:restriction-opNorm} with
    \cref{ctds:fact:optimal-norms-Jordan:diagonalizable}.  For the log norm and $h > 0$,
    \cref{ctds:rem:complex-norms:restriction-opNorm}, \cref{thm:vectorNorm-opNorm-weighted} and
    \cref{ctds:rem:complex-norms:diagonal-norm} give
    $\|I_n + h A\| \le \|I_n + h S A S^{-1}\| = \max_i |1 + h \lambda_i|$, with $\lambda_i$ the
    eigenvalues of $A$; since
    $|1 + h \lambda_i| \le 1 + h \operatorname{Re}(\lambda_i) + h^2 |\lambda_i|^2 / 2$,
    subtracting $1$, dividing by $h$ and letting $h \to 0^+$ gives $\mu(A) \le \alpha(A)$. -/)]
theorem isOptimal_restrictToReal_weighted_of_isDiag {N : VectorNorm ℂ (n → ℂ)}
    (hN : N.IsMonotone) {A : Matrix n n ℝ} {S : Matrix n n ℂ} (hS : IsUnit S)
    (hSA : (S * A.complexify * S⁻¹).IsDiag) :
    (N.weighted hS).restrictToReal.IsOptimal A ∧
      (N.weighted hS).restrictToReal.IsLogOptimal A := by
  have hmap : A.map (algebraMap ℝ ℝ) = A := A.map_id
  refine ⟨?_, le_antisymm ?_ (spectralAbscissa_le_logNorm _ A)⟩
  · rw [IsOptimal, hmap]
    exact le_antisymm (realSpectralRadius_le_opNorm _ A)
      ((opNorm_restrictToReal_le _ A).trans (isOptimal_weighted_of_isDiag hN hS hSA).ge)
  · -- `‖I + h A‖_S = ‖S (I + h A) S⁻¹‖ = ‖I + h S A S⁻¹‖`
    refine (logNorm_restrictToReal_le hN hSA (diag_mem_spectrum_of_isDiag hS hSA) le_rfl
      fun h _ => ?_).trans_eq (add_zero _)
    rw [opNorm_weighted, mul_zero, add_zero, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det S).1 hS), Matrix.mul_smul, Matrix.smul_mul]

/-! ### Existence of optimal norms -/

/-- The entries of a matrix are bounded by a multiple of its induced norm. -/
private theorem exists_norm_apply_le_mul_opNorm {𝕜 : Type*} [RCLike 𝕜]
    (N : VectorNorm 𝕜 (n → 𝕜)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : Matrix n n 𝕜) (i j : n), ‖M i j‖ ≤ C * N.opNorm M := by
  set c := ‖((WithVectorNorm.continuousLinearEquiv N).symm : WithVectorNorm N →L[𝕜] n → 𝕜)‖
  refine ⟨c * ∑ k, N (Pi.single k 1),
    mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun k _ => apply_nonneg N _), fun M i j => ?_⟩
  -- `M i j` is the `i`-th entry of `M e_j`, whose sup norm is at most `c N(M e_j)`
  calc ‖M i j‖ = ‖(M *ᵥ Pi.single j 1) i‖ := by simp
    _ ≤ ‖M *ᵥ Pi.single j 1‖ := norm_le_pi_norm _ i
    _ ≤ c * ‖N.toContinuousLinearMap M (WithVectorNorm.of N (Pi.single j 1))‖ :=
      ContinuousLinearMap.le_opNorm _ (WithVectorNorm.of N (M *ᵥ Pi.single j 1))
    _ ≤ c * (N.opNorm M * N (Pi.single j 1)) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ c * (N.opNorm M * ∑ k, N (Pi.single k 1)) := by
      gcongr
      · exact norm_nonneg _
      · exact Finset.single_le_sum (fun k _ => apply_nonneg N _) (Finset.mem_univ j)
    _ = (c * ∑ k, N (Pi.single k 1)) * N.opNorm M := by ring

/-- An eigenvalue `μ` of `A` gives the eigenvalue `cμ + d` of `cA + dI`. -/
private theorem mem_spectrum_smul_add_smul_one {A : Matrix n n ℝ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ A.complexify) (c d : ℝ) :
    (c : ℂ) * μ + d ∈ spectrum ℂ (c • A + d • 1).complexify := by
  obtain ⟨v, hv, hAv⟩ := (mem_spectrum_iff_exists_eigenpair _ _).1 hμ
  refine (mem_spectrum_iff_exists_eigenpair _ _).2 ⟨v, hv, ?_⟩
  simp [add_mulVec, smul_mulVec, hAv, add_smul, mul_smul]

/-- A block diagonal matrix acts block by block. -/
private theorem blockDiagonal'_mulVec_apply {o : Type*} [Fintype o] [DecidableEq o]
    {l : o → Type*} [∀ i, Fintype (l i)]
    (M : ∀ i, Matrix (l i) (l i) ℝ) (v : (Σ i, l i) → ℝ) (i : o) (j : l i) :
    (blockDiagonal' M *ᵥ v) ⟨i, j⟩ = (M i *ᵥ fun j => v ⟨i, j⟩) j := by
  simp only [mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i (fun i' _ hi' => by
    simp [blockDiagonal'_apply_ne _ _ _ (Ne.symm hi')]) (by simp)]
  simp [blockDiagonal'_apply_eq]

/-- The real Jordan matrix, in its own labelling, acts on a block `J_k(ν)` as that block. -/
private theorem realJordanMatrix_mulVec_inl {p q : ℕ} (ν : Fin p → ℝ) (k : Fin p → ℕ)
    (a b : Fin q → ℝ) (m : Fin q → ℕ) (z : (Σ i, Fin (k i)) ⊕ (Σ i, Fin (m i) × Fin 2) → ℝ)
    (i : Fin p) (j : Fin (k i)) :
    (realJordanMatrix ν k a b m (Equiv.refl _) *ᵥ z) (Sum.inl ⟨i, j⟩) =
      (jordanBlock (k i) (ν i) *ᵥ fun j => z (Sum.inl ⟨i, j⟩)) j := by
  simp [realJordanMatrix, fromBlocks_mulVec, blockDiagonal'_mulVec_apply]

/-- The real Jordan matrix, in its own labelling, acts on a block `C_m(a, b)` as that block. -/
private theorem realJordanMatrix_mulVec_inr {p q : ℕ} (ν : Fin p → ℝ) (k : Fin p → ℕ)
    (a b : Fin q → ℝ) (m : Fin q → ℕ) (z : (Σ i, Fin (k i)) ⊕ (Σ i, Fin (m i) × Fin 2) → ℝ)
    (i : Fin q) (t : Fin (m i) × Fin 2) :
    (realJordanMatrix ν k a b m (Equiv.refl _) *ᵥ z) (Sum.inr ⟨i, t⟩) =
      (realJordanBlock (m i) (a i) (b i) *ᵥ fun t => z (Sum.inr ⟨i, t⟩)) t := by
  simp [realJordanMatrix, fromBlocks_mulVec, blockDiagonal'_mulVec_apply]

/-- Picking the entry after `j`: `∑_{j'} [j' = j + 1] x_{j'}` is `x_{j+1}`, or `0` past the end. -/
private theorem sum_ite_val_eq_add_one {k : ℕ} (x : Fin k → ℝ) (j : ℕ) :
    ∑ j' : Fin k, (if (j' : ℕ) = j + 1 then x j' else 0) =
      if h : j + 1 < k then x ⟨j + 1, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j + 1, h⟩
      (fun j' _ hj' => ite_eq_right_iff.2 fun h' => absurd (Fin.ext h') hj') (by simp)]
    simp
  · exact Finset.sum_eq_zero fun j' _ =>
      ite_eq_right_iff.2 fun h' => absurd (h' ▸ j'.isLt : j + 1 < k) h

/-- `J_k(ν) y = ν y + (y_{j+1})_j`. -/
private theorem jordanBlock_mulVec_apply (k : ℕ) (ν : ℝ) (y : Fin k → ℝ) (j : Fin k) :
    (jordanBlock k ν *ᵥ y) j = ν * y j + if h : (j : ℕ) + 1 < k then y ⟨j + 1, h⟩ else 0 := by
  have hsplit (j' : Fin k) : jordanBlock k ν j j' * y j' =
      (if j = j' then ν * y j' else 0) + if (j' : ℕ) = j + 1 then y j' else 0 := by
    simp only [jordanBlock, of_apply]
    split_ifs <;> simp_all [Fin.ext_iff]
  simp only [mulVec, dotProduct, hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, sum_ite_val_eq_add_one]

/-- `C_m(a, b) y = (B y_j + y_{j+1})_j`, `B = [a b; -b a]`. -/
private theorem realJordanBlock_mulVec_apply (m : ℕ) (a b : ℝ) (y : Fin m × Fin 2 → ℝ)
    (j : Fin m) (s : Fin 2) :
    (realJordanBlock m a b *ᵥ y) (j, s) = (!![a, b; -b, a] *ᵥ fun s' => y (j, s')) s +
      if h : (j : ℕ) + 1 < m then y (⟨j + 1, h⟩, s) else 0 := by
  have hsplit (j' : Fin m) (s' : Fin 2) :
      realJordanBlock m a b (j, s) (j', s') * y (j', s') =
        (if j = j' then !![a, b; -b, a] s s' * y (j', s') else 0) +
          if (j' : ℕ) = j + 1 then (if s = s' then y (j', s') else 0) else 0 := by
    fin_cases s <;> fin_cases s' <;>
      simp only [realJordanBlock, of_apply, one_fin_two] <;> split_ifs <;> simp_all [Fin.ext_iff]
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, sum_ite_val_eq_add_one (fun j' => y (j', s))]
  rfl

/-- The superdiagonal shift `x ↦ (x_{j+1})_j` does not increase `∑ x_j²`. -/
private theorem sum_sq_shift_le {k : ℕ} (x : Fin k → ℝ) :
    ∑ j : Fin k, (if h : (j : ℕ) + 1 < k then x ⟨j + 1, h⟩ else 0) ^ 2 ≤ ∑ j, x j ^ 2 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    simp only [Fin.val_castSucc, Fin.val_last, lt_irrefl, dite_false, add_lt_add_iff_right,
      Fin.is_lt, dite_true]
    have h0 := sq_nonneg (x 0)
    have : ∀ j : Fin k, x ⟨j + 1, by omega⟩ = x j.succ := fun j => rfl
    simp only [this]
    linarith

/-- `|∑ x_j x_{j+1}| ≤ ∑ x_j²`. -/
private theorem abs_sum_mul_shift_le {k : ℕ} (x : Fin k → ℝ) :
    |∑ j : Fin k, x j * (if h : (j : ℕ) + 1 < k then x ⟨j + 1, h⟩ else 0)| ≤ ∑ j, x j ^ 2 := by
  have h := sum_sq_shift_le x
  calc _ ≤ ∑ j : Fin k, |x j * (if h : (j : ℕ) + 1 < k then x ⟨j + 1, h⟩ else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin k, (x j ^ 2 + (if h : (j : ℕ) + 1 < k then x ⟨j + 1, h⟩ else 0) ^ 2) / 2 :=
        Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          nlinarith [sq_nonneg (|x j| - |if h : (j : ℕ) + 1 < k then x ⟨j + 1, h⟩ else 0|),
            sq_abs (x j), sq_abs (if h : (j : ℕ) + 1 < k then x ⟨j + 1, h⟩ else 0)]
    _ ≤ ∑ j, x j ^ 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
        linarith

/-- The weighted quadratic form of a Jordan block: with weights `δ^{-2j}`, the form of `J_k(ν)` is
at most `α` times the weighted `∑ y_j²` when `ν ≤ α`, and `ν + δ ≤ α` if `k ≥ 2`. -/
private theorem jordanBlock_quadratic_le {k : ℕ} {ν δ α : ℝ} (hδ : 0 < δ) (hν : ν ≤ α)
    (hνδ : 2 ≤ k → ν + δ ≤ α) (y : Fin k → ℝ) :
    ∑ j : Fin k, (δ ^ (j : ℕ))⁻¹ ^ 2 * y j * (jordanBlock k ν *ᵥ y) j ≤
      α * ∑ j : Fin k, (δ ^ (j : ℕ))⁻¹ ^ 2 * y j ^ 2 := by
  -- in the coordinates `w_j = δ^{-j} y_j` the form is `ν ∑ w_j² + δ ∑ w_j w_{j+1}`
  set w : Fin k → ℝ := fun j => (δ ^ (j : ℕ))⁻¹ * y j
  set sh : Fin k → ℝ := fun j => if h : (j : ℕ) + 1 < k then w ⟨j + 1, h⟩ else 0
  have hform : ∑ j : Fin k, (δ ^ (j : ℕ))⁻¹ ^ 2 * y j * (jordanBlock k ν *ᵥ y) j =
      ν * ∑ j, w j ^ 2 + δ * ∑ j, w j * sh j := by
    simp only [jordanBlock_mulVec_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [sh]
    split_ifs
    · simp only [w, pow_succ]
      field_simp
    · simp only [w]
      ring
  have hw : ∑ j : Fin k, (δ ^ (j : ℕ))⁻¹ ^ 2 * y j ^ 2 = ∑ j, w j ^ 2 :=
    Finset.sum_congr rfl fun j _ => by simp only [w]; ring
  have hsq : 0 ≤ ∑ j, w j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [hform, hw]
  rcases le_or_gt 2 k with hk | hk
  · have hX : ∑ j, w j * sh j ≤ ∑ j, w j ^ 2 := (le_abs_self _).trans (abs_sum_mul_shift_le w)
    nlinarith [hνδ hk]
  · -- a block of size at most one has no superdiagonal
    have h0 (j : Fin k) : sh j = 0 := by simp only [sh, dite_eq_right_iff]; omega
    simp only [h0, mul_zero, Finset.sum_const_zero, add_zero]
    exact mul_le_mul_of_nonneg_right hν hsq

/-- The weighted quadratic form of a real Jordan block: with weights `δ^{-2j}`, the form of
`C_m(a, b)` is at most `α` times the weighted `∑ y_j²` when `a ≤ α`, and `a + δ ≤ α` if
`m ≥ 2`; the skew-symmetric part `b` does not contribute. -/
private theorem realJordanBlock_quadratic_le {m : ℕ} {a b δ α : ℝ} (hδ : 0 < δ) (ha : a ≤ α)
    (haδ : 2 ≤ m → a + δ ≤ α) (y : Fin m × Fin 2 → ℝ) :
    ∑ t : Fin m × Fin 2, (δ ^ (t.1 : ℕ))⁻¹ ^ 2 * y t * (realJordanBlock m a b *ᵥ y) t ≤
      α * ∑ t : Fin m × Fin 2, (δ ^ (t.1 : ℕ))⁻¹ ^ 2 * y t ^ 2 := by
  -- the skew-symmetric part `b` does not contribute: the form is that of the Jordan block
  -- `J_m(a)` on each of the two columns `y_{·,s}`
  calc ∑ t : Fin m × Fin 2, (δ ^ (t.1 : ℕ))⁻¹ ^ 2 * y t * (realJordanBlock m a b *ᵥ y) t
      = ∑ s : Fin 2, ∑ j : Fin m,
          (δ ^ (j : ℕ))⁻¹ ^ 2 * y (j, s) * (jordanBlock m a *ᵥ fun j => y (j, s)) j := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp only [Fin.sum_univ_two, ← Finset.sum_add_distrib, realJordanBlock_mulVec_apply,
          jordanBlock_mulVec_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
          cons_val_one, empty_val', cons_val_fin_one]
        ring
    _ ≤ ∑ s : Fin 2, α * ∑ j : Fin m, (δ ^ (j : ℕ))⁻¹ ^ 2 * y (j, s) ^ 2 :=
        Finset.sum_le_sum fun s _ => jordanBlock_quadratic_le hδ ha haδ _
    _ = α * ∑ t : Fin m × Fin 2, (δ ^ (t.1 : ℕ))⁻¹ ^ 2 * y t ^ 2 := by
        rw [← Finset.mul_sum, Fintype.sum_prod_type_right]

/-- The weighted squared norm of a Jordan block: with weights `δ^{-2j}`, `|J_k(ν) y|²` is at most
`ρ²` times the weighted `|y|²` when `|ν| ≤ ρ`, and `|ν| + δ ≤ ρ` if `k ≥ 2`. -/
private theorem jordanBlock_sq_le {k : ℕ} {ν δ ρ : ℝ} (hδ : 0 < δ) (hν : |ν| ≤ ρ)
    (hνδ : 2 ≤ k → |ν| + δ ≤ ρ) (y : Fin k → ℝ) :
    ∑ j : Fin k, (δ ^ (j : ℕ))⁻¹ ^ 2 * (jordanBlock k ν *ᵥ y) j ^ 2 ≤
      ρ ^ 2 * ∑ j : Fin k, (δ ^ (j : ℕ))⁻¹ ^ 2 * y j ^ 2 := by
  -- in the coordinates `w_j = δ^{-j} y_j`, `(J y)_j` becomes `ν w_j + δ w_{j+1}`
  set w : Fin k → ℝ := fun j => (δ ^ (j : ℕ))⁻¹ * y j
  set sh : Fin k → ℝ := fun j => if h : (j : ℕ) + 1 < k then w ⟨j + 1, h⟩ else 0
  have hform : ∑ j : Fin k, (δ ^ (j : ℕ))⁻¹ ^ 2 * (jordanBlock k ν *ᵥ y) j ^ 2 =
      ν ^ 2 * ∑ j, w j ^ 2 + 2 * ν * δ * ∑ j, w j * sh j + δ ^ 2 * ∑ j, sh j ^ 2 := by
    simp only [jordanBlock_mulVec_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [sh]
    split_ifs
    · simp only [w, pow_succ]
      field_simp
      ring
    · simp only [w]
      ring
  have hw : ∑ j : Fin k, (δ ^ (j : ℕ))⁻¹ ^ 2 * y j ^ 2 = ∑ j, w j ^ 2 :=
    Finset.sum_congr rfl fun j _ => by simp only [w]; ring
  have hsq : 0 ≤ ∑ j, w j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [hform, hw]
  rcases le_or_gt 2 k with hk | hk
  · -- `ν² S + 2 ν δ X + δ² Y ≤ (|ν| + δ)² S`, as `|X| ≤ S` and `Y ≤ S`
    have hX : |∑ j, w j * sh j| ≤ ∑ j, w j ^ 2 := abs_sum_mul_shift_le w
    have hY : ∑ j, sh j ^ 2 ≤ ∑ j, w j ^ 2 := sum_sq_shift_le w
    have h1 : ν * ∑ j, w j * sh j ≤ |ν| * ∑ j, w j ^ 2 :=
      calc ν * ∑ j, w j * sh j ≤ |ν| * |∑ j, w j * sh j| := (le_abs_self _).trans_eq (abs_mul _ _)
        _ ≤ |ν| * ∑ j, w j ^ 2 := mul_le_mul_of_nonneg_left hX (abs_nonneg ν)
    have h2 : (|ν| + δ) ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (by positivity) (hνδ hk) 2
    nlinarith [mul_le_mul_of_nonneg_left h1 hδ.le, mul_le_mul_of_nonneg_left hY (sq_nonneg δ),
      mul_le_mul_of_nonneg_right h2 hsq, congrArg (· * ∑ j, w j ^ 2) (sq_abs ν)]
  · -- a block of size at most one has no superdiagonal
    have h0 (j : Fin k) : sh j = 0 := by simp only [sh, dite_eq_right_iff]; omega
    simp only [h0, mul_zero, Finset.sum_const_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg ν, sq_abs ν]) hsq

/-- The weighted squared norm of a real Jordan block: with weights `δ^{-2j}`, `|C_m(a, b) y|²` is
at most `ρ²` times the weighted `|y|²` when `|a + b i| ≤ ρ`, and `|a + b i| + δ ≤ ρ` if
`m ≥ 2`. -/
private theorem realJordanBlock_sq_le {m : ℕ} {a b δ ρ : ℝ} (hδ : 0 < δ)
    (hrρ : ‖(a : ℂ) + b * Complex.I‖ ≤ ρ) (hrδ : 2 ≤ m → ‖(a : ℂ) + b * Complex.I‖ + δ ≤ ρ)
    (y : Fin m × Fin 2 → ℝ) :
    ∑ t : Fin m × Fin 2, (δ ^ (t.1 : ℕ))⁻¹ ^ 2 * (realJordanBlock m a b *ᵥ y) t ^ 2 ≤
      ρ ^ 2 * ∑ t : Fin m × Fin 2, (δ ^ (t.1 : ℕ))⁻¹ ^ 2 * y t ^ 2 := by
  -- in the coordinates `w_{j,s} = δ^{-j} y_{j,s}`, `(C y)_j` becomes `B w_j + δ w_{j+1}`,
  -- `B = [a b; -b a]`, `|B u| = r |u|` with `r = |a + b i|`
  set r := ‖(a : ℂ) + b * Complex.I‖
  have hr : 0 ≤ r := norm_nonneg _
  have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  set w : Fin m × Fin 2 → ℝ := fun t => (δ ^ (t.1 : ℕ))⁻¹ * y t
  set sh : Fin m × Fin 2 → ℝ := fun t =>
    if h : (t.1 : ℕ) + 1 < m then w (⟨t.1 + 1, h⟩, t.2) else 0
  set X := ∑ j : Fin m, ((a * w (j, 0) + b * w (j, 1)) * sh (j, 0) +
    (-b * w (j, 0) + a * w (j, 1)) * sh (j, 1))
  have hform :
      ∑ t : Fin m × Fin 2, (δ ^ (t.1 : ℕ))⁻¹ ^ 2 * (realJordanBlock m a b *ᵥ y) t ^ 2 =
        r ^ 2 * ∑ t, w t ^ 2 + 2 * δ * X + δ ^ 2 * ∑ t, sh t ^ 2 := by
    simp only [Fintype.sum_prod_type, realJordanBlock_mulVec_apply, Fin.sum_univ_two, X, hr2,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one, sh]
    split_ifs
    · simp only [w, pow_succ]
      field_simp
      ring
    · simp only [w]
      ring
  have hw : ∑ t : Fin m × Fin 2, (δ ^ (t.1 : ℕ))⁻¹ ^ 2 * y t ^ 2 = ∑ t, w t ^ 2 :=
    Finset.sum_congr rfl fun t _ => by simp only [w]; ring
  have hsq : 0 ≤ ∑ t, w t ^ 2 := Finset.sum_nonneg fun t _ => sq_nonneg _
  rw [hform, hw]
  rcases le_or_gt 2 m with hm | hm
  · -- `2 ⟨B u, v⟩ ≤ r (|u|² + |v|²)`, and the shift does not increase `∑ |w_j|²`
    have hY : ∑ t, sh t ^ 2 ≤ ∑ t, w t ^ 2 := by
      rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
      exact Finset.sum_le_sum fun s _ => sum_sq_shift_le fun j => w (j, s)
    have hX : 2 * X ≤ r * (∑ t, w t ^ 2 + ∑ t, sh t ^ 2) := by
      simp only [X, Finset.mul_sum, Fintype.sum_prod_type, Fin.sum_univ_two,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rcases hr.eq_or_lt with h | h
      · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
        have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
        simp [ha, hb, ← h]
      · by_contra hcon
        nlinarith [sq_nonneg (a * w (j, 0) + b * w (j, 1) - r * sh (j, 0)),
          sq_nonneg (-b * w (j, 0) + a * w (j, 1) - r * sh (j, 1))]
    have h2 : (r + δ) ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (by positivity) (hrδ hm) 2
    nlinarith [mul_le_mul_of_nonneg_left hX hδ.le,
      mul_le_mul_of_nonneg_left hY (mul_nonneg hδ.le hr),
      mul_le_mul_of_nonneg_left hY (sq_nonneg δ), mul_le_mul_of_nonneg_right h2 hsq]
  · -- a block of size at most one has no superdiagonal
    have h0 (t : Fin m × Fin 2) : sh t = 0 := by simp only [sh, dite_eq_right_iff]; omega
    simp only [X, h0, mul_zero, add_zero, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hrρ 2) hsq

/-- Finitely many strict bounds `c_i < C` leave room for every small enough `δ > 0`. -/
private theorem eventually_forall_add_le {ι : Type*} [Finite ι] {s : ι → Prop} {c : ι → ℝ}
    {C : ℝ} (h : ∀ i, s i → c i < C) :
    ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i, s i → c i + δ ≤ C := by
  refine Filter.eventually_all.2 fun i => ?_
  by_cases hi : s i
  · filter_upwards [nhdsWithin_le_nhds (eventually_le_nhds (sub_pos.2 (h i hi)))]
      with δ hδ _ using by linarith
  · exact Filter.Eventually.of_forall fun _ h => absurd h hi

/-- **Room below a critical value in a real Jordan form**: if `f(λ) ≤ c` on the eigenvalues of
`A`, and those with `f(λ) = c` are semisimple, then every block eigenvalue has `f(λ) ≤ c`, and, for
some `δ > 0`, `f(λ) + δ ≤ c` on every block of size at least two (the blocks with `f(λ) = c` have
size one).  Used with `f = |·|`, `c = ρ(A)` and with `f = Re`, `c = α(A)`. -/
private theorem exists_pos_add_le_of_eq_realJordanMatrix {A : Matrix n n ℝ} {T : GL n ℝ}
    {p q : ℕ} {ν : Fin p → ℝ} {k : Fin p → ℕ} {a b : Fin q → ℝ} {m : Fin q → ℕ}
    {e : (Σ i, Fin (k i)) ⊕ (Σ i, Fin (m i) × Fin 2) ≃ n}
    (hJ : (T : Matrix n n ℝ) * A * (↑T⁻¹ : Matrix n n ℝ) = realJordanMatrix ν k a b m e)
    (hk : ∀ i, 0 < k i) (hm : ∀ i, 0 < m i) {f : ℂ → ℝ} {c : ℝ}
    (hf : ∀ μ ∈ spectrum ℂ A.complexify, f μ ≤ c)
    (hA : ∀ μ ∈ spectrum ℂ A.complexify, f μ = c → IsSemisimpleEigenvalue A.complexify μ) :
    ∃ δ > 0, (∀ i, f (ν i) ≤ c ∧ (2 ≤ k i → f (ν i) + δ ≤ c)) ∧
      ∀ i, f (a i + b i * Complex.I) ≤ c ∧ (2 ≤ m i → f (a i + b i * Complex.I) + δ ≤ c) := by
  have hspec := mem_spectrum_of_eq_realJordanMatrix hJ
  have hν (i : Fin p) (hi : 2 ≤ k i) : f (ν i) < c := (hf _ (hspec.1 i (hk i))).lt_of_ne fun h => by
    have := (size_le_one_of_eq_realJordanMatrix hJ (hA _ (hspec.1 i (hk i)) h)).1 i rfl
    omega
  have ha (i : Fin q) (hi : 2 ≤ m i) : f (a i + b i * Complex.I) < c :=
    (hf _ (hspec.2 i (hm i))).lt_of_ne fun h => by
      have := (size_le_one_of_eq_realJordanMatrix hJ (hA _ (hspec.2 i (hm i)) h)).2 i rfl
      omega
  obtain ⟨δ, ⟨hδν, hδa⟩, hδ⟩ := (((eventually_forall_add_le hν).and
    (eventually_forall_add_le ha)).and self_mem_nhdsWithin).exists
  exact ⟨δ, hδ, fun i => ⟨hf _ (hspec.1 i (hk i)), hδν i⟩,
    fun i => ⟨hf _ (hspec.2 i (hm i)), hδa i⟩⟩

/-- The quadratic form of `Tᵀ diag(g) T`, the diagonal entries `g` labelled through `e`. -/
private theorem dotProduct_conj_diagonal_mulVec {ι : Type*} [Fintype ι] (T : Matrix n n ℝ)
    (e : ι ≃ n) (g : ι → ℝ) (u v : n → ℝ) :
    u ⬝ᵥ ((Tᴴ * diagonal (g ∘ e.symm) * T) *ᵥ v) = ∑ t, g t * (T *ᵥ u) (e t) * (T *ᵥ v) (e t) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    conjTranspose_eq_transpose_of_trivial, vecMul_transpose]
  simp only [dotProduct, mulVec_diagonal, Function.comp_apply]
  rw [← e.sum_comp]
  simp only [Equiv.symm_apply_apply]
  exact Finset.sum_congr rfl fun t _ => by ring

/-- If `T A T⁻¹` is a real Jordan matrix `J`, then `T A x` is `J T x`, in the labelling of `J`. -/
private theorem mulVec_mulVec_apply_of_eq_realJordanMatrix {A : Matrix n n ℝ} {T : GL n ℝ}
    {p q : ℕ} {ν : Fin p → ℝ} {k : Fin p → ℕ} {a b : Fin q → ℝ} {m : Fin q → ℕ}
    {e : (Σ i, Fin (k i)) ⊕ (Σ i, Fin (m i) × Fin 2) ≃ n}
    (hJ : (T : Matrix n n ℝ) * A * (↑T⁻¹ : Matrix n n ℝ) = realJordanMatrix ν k a b m e)
    (x : n → ℝ) (t : (Σ i, Fin (k i)) ⊕ (Σ i, Fin (m i) × Fin 2)) :
    ((T : Matrix n n ℝ) *ᵥ (A *ᵥ x)) (e t) =
      (realJordanMatrix ν k a b m (Equiv.refl _) *ᵥ
        fun t => ((T : Matrix n n ℝ) *ᵥ x) (e t)) t := by
  have hTA : (T : Matrix n n ℝ) * A = realJordanMatrix ν k a b m e * T := by
    rw [← hJ, Matrix.mul_assoc _ (↑T⁻¹ : Matrix n n ℝ), Units.inv_mul, Matrix.mul_one]
  have hJe : realJordanMatrix ν k a b m e =
      (realJordanMatrix ν k a b m (Equiv.refl _)).submatrix e.symm e.symm := by
    simp [realJordanMatrix]
  rw [mulVec_mulVec, hTA, ← mulVec_mulVec, hJe, submatrix_mulVec_equiv]
  simp [Function.comp_def]

/-- The upper bound behind the logarithmically optimal weighted Euclidean norms: if every
eigenvalue of `A` of real part `α(A)` is semisimple, then `μ_{2,P^½}(A) ≤ α(A)` for some `P ≻ 0`,
namely `P = Tᵀ diag(δ^{-2j}) T` for a real Jordan form `T A T⁻¹` and `δ > 0` small. -/
private theorem exists_logNorm_weightedEuclidean_le_spectralAbscissa {A : Matrix n n ℝ}
    (hA : ∀ μ ∈ spectrum ℂ A.complexify, μ.re = A.spectralAbscissa →
      IsSemisimpleEigenvalue A.complexify μ) :
    ∃ P : Matrix n n ℝ, ∃ hP : P.PosDef, (weightedEuclidean hP).logNorm A ≤ A.spectralAbscissa := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨1, PosDef.one, (logNorm_eq_spectralAbscissa_of_isEmpty _ A).le⟩
  set α := A.spectralAbscissa
  obtain ⟨p, q, ν, k, a, b, m, e, T, hk, hm, -, hJ⟩ := real_jordan_form A
  -- every block eigenvalue has real part at most `α(A)`, and, for some `δ > 0`, at most
  -- `α(A) - δ` on blocks of size at least two
  obtain ⟨δ, hδ, hν, ha⟩ := exists_pos_add_le_of_eq_realJordanMatrix hJ hk hm
    (f := Complex.re) (fun _ => re_le_spectralAbscissa A) hA
  simp only [Complex.ofReal_re, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
    add_zero] at hν ha
  -- the weights `δ^{-2j}` at the `j`-th position of each block of the real Jordan basis
  set g : (Σ i, Fin (k i)) ⊕ (Σ i, Fin (m i) × Fin 2) → ℝ :=
    Sum.elim (fun t => (δ ^ (t.2 : ℕ))⁻¹ ^ 2) (fun t => (δ ^ (t.2.1 : ℕ))⁻¹ ^ 2)
  have hg (t) : 0 < g t := by rcases t with t | t <;> simp [g, hδ]
  -- the weighted quadratic form of the real Jordan matrix, block by block
  have key (z : (Σ i, Fin (k i)) ⊕ (Σ i, Fin (m i) × Fin 2) → ℝ) :
      ∑ t, g t * z t * (realJordanMatrix ν k a b m (Equiv.refl _) *ᵥ z) t ≤
        α * ∑ t, g t * z t ^ 2 := by
    simp only [Fintype.sum_sum_type, Fintype.sum_sigma, realJordanMatrix_mulVec_inl,
      realJordanMatrix_mulVec_inr, g, Sum.elim_inl, Sum.elim_inr]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    exact add_le_add
      (Finset.sum_le_sum fun i _ => jordanBlock_quadratic_le hδ (hν i).1 (hν i).2 _)
      (Finset.sum_le_sum fun i _ => realJordanBlock_quadratic_le hδ (ha i).1 (ha i).2 _)
  -- the weight `P = Tᵀ diag(g) T`: with `y = T x` and `T A = J T`, the forms of `P A` and `P` at
  -- `x` are those of `key` at `y`
  refine ⟨(T : Matrix n n ℝ)ᴴ * diagonal (g ∘ e.symm) * T,
    (PosDef.diagonal fun _ => hg _).conjTranspose_mul_mul_same
      (mulVec_injective_iff_isUnit.2 T.isUnit), ?_⟩
  rw [logNorm_weightedEuclidean_le_iff]
  intro x
  rw [← mulVec_mulVec, dotProduct_conj_diagonal_mulVec, dotProduct_conj_diagonal_mulVec]
  simp only [mulVec_mulVec_apply_of_eq_realJordanMatrix hJ]
  simpa only [sq, mul_assoc] using key fun t => ((T : Matrix n n ℝ) *ᵥ x) (e t)

/-- **Existence of optimal norms**: a norm on `ℝⁿ` whose induced norm of `A` equals the spectral
radius `ρ(A)` exists if and only if every eigenvalue of `A` of modulus `ρ(A)` is semisimple.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.20(i). -/
@[blueprint "ctds:fact:optimal-norms-exist:optimal"
  (title := "Existence of optimal norms")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$, a norm on $\mathbb{R}^n$
    (\cref{def:vectorNorm}) that is optimal for $A$ (\cref{ctds:sec:efficient-norms:optimal})
    exists if and only if every eigenvalue $\lambda$ of $A$ with $|\lambda| = \rho(A)$
    (\cref{ctds:sec:spectral:spectral-radius}) is semisimple
    (\cref{def:isSemisimpleEigenvalue}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~3.20(i). -/)
  (proof := /-- Necessity.  Let $\|A\| = \rho(A)$.  If $\rho(A) = 0$, then $A = 0$, whose only
    eigenvalue is semisimple.  If $\rho(A) > 0$, submultiplicativity gives
    $\|(A / \rho(A))^k\| \le 1$ for every $k$, so the powers of $A / \rho(A)$ are bounded, and by
    \cref{thm:exists-bound-pow-iff} every eigenvalue of $A / \rho(A)$ of modulus $1$ is
    semisimple; these are the numbers $\lambda / \rho(A)$ with $|\lambda| = \rho(A)$
    (\cref{lem:isSemisimpleEigenvalue-smul-add-smul-one-iff}).
    Sufficiency.  Take a real Jordan form $J = T A T^{-1}$ (\cref{thm:real-jordan-form}).
    Every block eigenvalue $\lambda$ satisfies $|\lambda| \le \rho(A)$
    (\cref{lem:mem-spectrum-of-eq-realJordanMatrix}, \cref{lem:norm-le-realSpectralRadius}),
    and the blocks with $|\lambda| = \rho(A)$ have size one
    (\cref{lem:size-le-one-of-eq-realJordanMatrix}); so for $\delta > 0$ small,
    $|\lambda| + \delta \le \rho(A)$ for every block of size at least two.  Let
    $D = \operatorname{diag}(\delta^{j})$, $j$ the position of a coordinate within its block, so
    that $D^{-1} J D$ is $J$ with its superdiagonal identities scaled by $\delta$.  A real
    $\lambda$ or $\left[\begin{smallmatrix} a & b \\ -b & a \end{smallmatrix}\right]$ is
    $|\lambda|$ times an orthogonal matrix and the superdiagonal shift does not increase the
    $\ell_2$ norm, so each block of $D^{-1} J D$ has $\ell_2$ norm at most
    $|\lambda| + \delta \le \rho(A)$ if its size is at least two, and $|\lambda| \le \rho(A)$
    otherwise; hence $|D^{-1} J D y|_2 \le \rho(A) |y|_2$ for every $y$.  With $W = D^{-1} T$
    and $P = W^\top W \succ 0$, $\|A x\|_{2,P^{1/2}} = |D^{-1} J D W x|_2 \le
    \rho(A) \|x\|_{2,P^{1/2}}$, so $\|A\|_{2,P^{1/2}} \le \rho(A)$; the reverse inequality holds
    for every norm (\cref{ctds:eq:rho-norm}). -/)]
theorem exists_isOptimal_iff (A : Matrix n n ℝ) :
    (∃ N : VectorNorm ℝ (n → ℝ), N.IsOptimal A) ↔
      ∀ μ ∈ spectrum ℂ A.complexify, ‖μ‖ = A.realSpectralRadius →
        IsSemisimpleEigenvalue A.complexify μ := by
  refine ⟨fun ⟨N, hN⟩ μ hμ hμρ => ?_, fun hA => ?_⟩
  · -- necessity: the powers of `A / ρ(A)` are bounded
    have hNA : N.opNorm A = A.realSpectralRadius := by simpa [IsOptimal] using hN.symm
    obtain ⟨C, hC₀, hC⟩ := N.exists_norm_apply_le_mul_opNorm
    rcases (norm_nonneg μ).trans_eq hμρ |>.eq_or_lt with hρ | hρ
    · -- `ρ(A) = 0`: then `‖A‖ = 0`, so `A = 0`, whose only eigenvalue `0` is semisimple
      have hA : A = 0 := by
        ext i j
        simpa [hNA, ← hρ] using hC A i j
      rw [← hρ, norm_eq_zero] at hμρ
      rw [hA, hμρ, complexify_zero, isSemisimpleEigenvalue_iff_maxGenEigenspace]
      simpa using eq_top_iff.2 fun x _ => (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨1, by simp⟩
    -- `ρ(A) > 0`: the powers of `A / ρ(A)` have induced norm at most `1`
    set ρ := A.realSpectralRadius
    have hpow (k : ℕ) : N.opNorm ((ρ⁻¹ • A) ^ k) ≤ 1 := by
      have h1 : N.opNorm (ρ⁻¹ • A) = 1 := by
        rw [VectorNorm.opNorm, map_smul, norm_smul, ← VectorNorm.opNorm, hNA, Real.norm_eq_abs,
          abs_inv, abs_of_pos hρ, inv_mul_cancel₀ hρ.ne']
      rw [VectorNorm.opNorm, map_pow]
      induction k with
      | zero => exact ContinuousLinearMap.norm_id_le
      | succ k ih =>
        exact (norm_mul_le _ _).trans (by rw [← VectorNorm.opNorm, h1, mul_one]; exact ih)
    -- so by the growth of powers, the eigenvalue `μ / ρ(A)` of modulus `1` is semisimple
    have h := (exists_bound_pow_iff _).1
      ⟨C, fun k i j => (hC _ i j).trans (mul_le_of_le_one_right hC₀ (hpow k))⟩ |>.2 _
      (by simpa using mem_spectrum_smul_add_smul_one hμ ρ⁻¹ 0)
      (by simp [hμρ, ρ, abs_of_pos hρ, inv_mul_cancel₀ hρ.ne'])
    have hρ' : ((ρ⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.2 hρ).ne'
    simpa using (isSemisimpleEigenvalue_smul_add_smul_one_iff A.complexify hρ' 0 μ).1
      (by simpa using h)
  -- sufficiency: a weighted Euclidean norm from a real Jordan form
  set ρ := A.realSpectralRadius
  obtain ⟨p, q, ν, k, a, b, m, e, T, hk, hm, -, hJ⟩ := real_jordan_form A
  -- every block eigenvalue has modulus at most `ρ(A)`, and, for some `δ > 0`, at most
  -- `ρ(A) - δ` on blocks of size at least two
  obtain ⟨δ, hδ, hν, hr⟩ := exists_pos_add_le_of_eq_realJordanMatrix hJ hk hm
    (f := norm) (fun _ => norm_le_realSpectralRadius A) hA
  simp only [Complex.norm_real, Real.norm_eq_abs] at hν
  -- the weights `δ^{-2j}` at the `j`-th position of each block of the real Jordan basis
  set g : (Σ i, Fin (k i)) ⊕ (Σ i, Fin (m i) × Fin 2) → ℝ :=
    Sum.elim (fun t => (δ ^ (t.2 : ℕ))⁻¹ ^ 2) (fun t => (δ ^ (t.2.1 : ℕ))⁻¹ ^ 2)
  have hg (t) : 0 < g t := by rcases t with t | t <;> simp [g, hδ]
  -- the weighted squared norm of the real Jordan matrix, block by block
  have key (z : (Σ i, Fin (k i)) ⊕ (Σ i, Fin (m i) × Fin 2) → ℝ) :
      ∑ t, g t * (realJordanMatrix ν k a b m (Equiv.refl _) *ᵥ z) t ^ 2 ≤
        ρ ^ 2 * ∑ t, g t * z t ^ 2 := by
    simp only [Fintype.sum_sum_type, Fintype.sum_sigma, realJordanMatrix_mulVec_inl,
      realJordanMatrix_mulVec_inr, g, Sum.elim_inl, Sum.elim_inr]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    exact add_le_add
      (Finset.sum_le_sum fun i _ => jordanBlock_sq_le hδ (hν i).1 (hν i).2 _)
      (Finset.sum_le_sum fun i _ => realJordanBlock_sq_le hδ (hr i).1 (hr i).2 _)
  -- the weight `P = Tᵀ diag(g) T`: with `y = T x` and `T A = J T`, the squared norms of `A x`
  -- and `x` are the sums of `key` at `y`
  have hP : ((T : Matrix n n ℝ)ᴴ * diagonal (g ∘ e.symm) * T).PosDef :=
    (PosDef.diagonal fun _ => hg _).conjTranspose_mul_mul_same
      (mulVec_injective_iff_isUnit.2 T.isUnit)
  refine ⟨weightedEuclidean hP, le_antisymm ?_ ?_⟩
  · simpa using realSpectralRadius_le_opNorm (weightedEuclidean hP) A
  rw [show A.map (algebraMap ℝ ℝ) = A from A.map_id, opNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ (realSpectralRadius_nonneg A) fun x => ?_
  refine le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (realSpectralRadius_nonneg A) (norm_nonneg _)) ?_
  rw [mul_pow, WithVectorNorm.norm_def, WithVectorNorm.norm_def, toContinuousLinearMap_apply]
  dsimp only
  rw [weightedEuclidean_sq, weightedEuclidean_sq, dotProduct_conj_diagonal_mulVec,
    dotProduct_conj_diagonal_mulVec]
  simp only [mulVec_mulVec_apply_of_eq_realJordanMatrix hJ]
  simpa only [sq, mul_assoc] using key fun t => ((T : Matrix n n ℝ) *ᵥ x.vec) (e t)

/-- **A weighted Euclidean norm may be chosen logarithmically optimal**: if every eigenvalue of
`A` of real part `α(A)` is semisimple, then `μ_{2,P^½}(A) = α(A)` for some `P ≻ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.20(ii). -/
@[blueprint "ctds:fact:optimal-norms-exist:logarithmically-optimal:weightedEuclidean"
  (title := "Logarithmically optimal weighted Euclidean norms")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$.  If every eigenvalue $\lambda$ of $A$
    with $\operatorname{Re}(\lambda) = \alpha(A)$ (\cref{ctds:sec:spectral:spectral-abscissa}) is
    semisimple (\cref{def:isSemisimpleEigenvalue}), then for some $P \succ 0$ the weighted
    Euclidean norm $\|\cdot\|_{2,P^{1/2}}$ (\cref{def:vectorNorm-weightedEuclidean}) is
    logarithmically optimal for $A$ (\cref{ctds:sec:efficient-norms:log-optimal}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~3.20(ii). -/)
  (proof := /-- Take a real Jordan form $J = T A T^{-1}$ (\cref{thm:real-jordan-form}).  Every
    block eigenvalue $\lambda$ has $\operatorname{Re}(\lambda) \le \alpha(A)$
    (\cref{lem:mem-spectrum-of-eq-realJordanMatrix}, \cref{lem:re-le-spectralAbscissa}), and the
    blocks with $\operatorname{Re}(\lambda) = \alpha(A)$ have size one
    (\cref{lem:size-le-one-of-eq-realJordanMatrix}); so for $\delta > 0$ small,
    $\operatorname{Re}(\lambda) + \delta \le \alpha(A)$ for every block of size at least two.
    Let $D = \operatorname{diag}(\delta^{j})$, $j$ the position of a coordinate within its block,
    so that $D^{-1} J D$ is $J$ with its superdiagonal identities scaled by $\delta$.  On a
    block, $y^\top D^{-1} J D y = \operatorname{Re}(\lambda) |y|^2 + \delta \sum_j y_j^\top
    y_{j+1}$: the skew-symmetric part of
    $\left[\begin{smallmatrix} a & b \\ -b & a \end{smallmatrix}\right]$ does not contribute, and
    $\sum_j y_j^\top y_{j+1} \le |y|^2$, the sum being empty for a block of size one.  Hence
    $y^\top D^{-1} J D y \le \alpha(A) |y|^2$ for every $y$.  With $W = D^{-1} T$ and
    $P = W^\top W \succ 0$, $x^\top P A x = (W x)^\top D^{-1} J D (W x) \le \alpha(A) \, x^\top
    P x$, so $\mu_{2,P^{1/2}}(A) \le \alpha(A)$ (\cref{thm:logNorm-weightedEuclidean-le-iff});
    the reverse inequality holds for every norm
    (\cref{ctds:eq:lognorm:abscissa-bounds:upper}). -/)]
theorem exists_isLogOptimal_weightedEuclidean {A : Matrix n n ℝ}
    (hA : ∀ μ ∈ spectrum ℂ A.complexify, μ.re = A.spectralAbscissa →
      IsSemisimpleEigenvalue A.complexify μ) :
    ∃ P : Matrix n n ℝ, ∃ hP : P.PosDef, (weightedEuclidean hP).IsLogOptimal A := by
  obtain ⟨P, hP, hPA⟩ := exists_logNorm_weightedEuclidean_le_spectralAbscissa hA
  exact ⟨P, hP, le_antisymm hPA (spectralAbscissa_le_logNorm _ A)⟩

/-- **Existence of logarithmically optimal norms**: a norm on `ℝⁿ` whose log norm of `A` equals
the spectral abscissa `α(A)` exists if and only if every eigenvalue of `A` of real part `α(A)` is
semisimple.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.20(ii). -/
@[blueprint "ctds:fact:optimal-norms-exist:logarithmically-optimal"
  (title := "Existence of logarithmically optimal norms")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$, a norm on $\mathbb{R}^n$
    (\cref{def:vectorNorm}) that is logarithmically optimal for $A$
    (\cref{ctds:sec:efficient-norms:log-optimal}) exists if and only if every eigenvalue
    $\lambda$ of $A$ with $\operatorname{Re}(\lambda) = \alpha(A)$
    (\cref{ctds:sec:spectral:spectral-abscissa}) is semisimple
    (\cref{def:isSemisimpleEigenvalue}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~3.20(ii). -/)
  (proof := /-- Necessity.  If $\mu(A) = \alpha(A)$, then $\mu(A - \alpha(A) I_n) = 0$
    (\cref{lem:logNorm-add-smul-one}), so $\|e^{(A - \alpha(A) I_n) t}\| \le 1$ for all $t \ge 0$
    (\cref{thm:continuousLTV-norm-stateTransition-le}).  By \cref{thm:exists-bound-exp-smul-iff}
    every eigenvalue of $A - \alpha(A) I_n$ of real part $0$ is semisimple; these are the numbers
    $\lambda - \alpha(A)$ with $\operatorname{Re}(\lambda) = \alpha(A)$
    (\cref{lem:isSemisimpleEigenvalue-smul-add-smul-one-iff}).
    Sufficiency:
    \cref{ctds:fact:optimal-norms-exist:logarithmically-optimal:weightedEuclidean}. -/)]
theorem exists_isLogOptimal_iff (A : Matrix n n ℝ) :
    (∃ N : VectorNorm ℝ (n → ℝ), N.IsLogOptimal A) ↔
      ∀ μ ∈ spectrum ℂ A.complexify, μ.re = A.spectralAbscissa →
        IsSemisimpleEigenvalue A.complexify μ := by
  refine ⟨fun ⟨N, hN⟩ μ hμ hμα => ?_, fun hA => ?_⟩
  · -- necessity: `e^{t (A - α(A) I)}` is bounded for `t ≥ 0`
    rcases isEmpty_or_nonempty n with hn | hn
    · simp [spectrum.of_subsingleton] at hμ
    set α := A.spectralAbscissa
    obtain ⟨C, hC₀, hC⟩ := N.exists_norm_apply_le_mul_opNorm
    -- `μ(A - α(A) I) = 0`
    have hM : _root_.logNorm (N.toContinuousLinearMap (A + (-α) • 1)) = 0 := by
      rw [map_add, map_smul, map_one, logNorm_add_smul_one, ← VectorNorm.logNorm, hN,
        add_neg_cancel]
    -- so `‖e^{t (A - α(A) I)}‖ ≤ 1` for `t ≥ 0`, by Coppel's inequality
    have hexp (t : ℝ) (ht : 0 ≤ t) :
        N.opNorm (NormedSpace.exp (t • (A + (-α) • 1))) ≤ 1 := by
      -- `B ↦ B` as an operator commutes with the exponential, computed in the ℓ∞ operator norm
      let _ := Matrix.linftyOpNormedRing (n := n) (α := ℝ)
      let _ := Matrix.linftyOpNormedAlgebra (n := n) (R := ℚ) (α := ℝ)
      let _ := Matrix.linftyOpNormedAlgebra (n := n) (R := ℝ) (α := ℝ)
      have : CompleteSpace (Matrix n n ℝ) := FiniteDimensional.completeSpace ℝ _
      let _ : Algebra ℚ (WithVectorNorm N →L[ℝ] WithVectorNorm N) :=
        Algebra.compHom _ (algebraMap ℚ ℝ)
      let s : LinearSystems.ContinuousLTV (WithVectorNorm N) (WithVectorNorm N)
          (WithVectorNorm N) :=
        ⟨fun _ => N.toContinuousLinearMap (A + (-α) • 1), fun _ => 0, fun _ => 0, fun _ => 0⟩
      have h : ‖s.stateTransition t 0‖ ≤
          Real.exp (_root_.logNorm (N.toContinuousLinearMap (A + (-α) • 1)) * (t - 0)) :=
        s.norm_stateTransition_le_of_const (fun _ => rfl) ht
      rw [LinearSystems.ContinuousLTV.stateTransition, LinearSystems.stateTransitionMatrix_const,
        hM, zero_mul, Real.exp_zero, sub_zero] at h
      have e := NormedSpace.map_exp N.toContinuousLinearMap
        (LinearMap.continuous_of_finiteDimensional N.toContinuousLinearMap.toLinearMap)
        (t • (A + (-α) • 1))
      rw [map_smul] at e
      exact (congrArg norm e).trans_le h
    -- so by the growth of the exponential, the eigenvalue `μ - α(A)` of real part `0` is
    -- semisimple
    have h := (exists_bound_exp_smul_iff _).1
      ⟨C, fun t ht i j => (hC _ i j).trans (mul_le_of_le_one_right hC₀ (hexp t ht))⟩ |>.2 _
      (by simpa using mem_spectrum_smul_add_smul_one hμ 1 (-α)) (by simp [hμα])
    simpa using (isSemisimpleEigenvalue_smul_add_smul_one_iff A.complexify one_ne_zero
      ((-α : ℝ) : ℂ) μ).1 (by simpa using h)
  -- sufficiency: a weighted Euclidean norm
  obtain ⟨P, hP, hopt⟩ := exists_isLogOptimal_weightedEuclidean hA
  exact ⟨weightedEuclidean hP, hopt⟩

/-- **Logarithmically `ε`-optimal weighted Euclidean norms exist for every matrix**: for every
`ε > 0`, `α(A) ≤ μ_{2,P^½}(A) ≤ α(A) + ε` for some `P ≻ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), closing claim of the proof of
Lemma 3.20. -/
@[blueprint "ctds:lemma:optimal-norms-exist:epsilon-optimal-weightedEuclidean"
  (title := "Logarithmically $\\varepsilon$-optimal weighted Euclidean norms")
  (statement := /-- For every $A \in \mathbb{R}^{n \times n}$ and $\varepsilon > 0$ there is
    $P \succ 0$ such that the weighted Euclidean norm $\|\cdot\|_{2,P^{1/2}}$
    (\cref{def:vectorNorm-weightedEuclidean}) is logarithmically $\varepsilon$-optimal for $A$
    (\cref{ctds:sec:efficient-norms:log-epsilon-optimal}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), closing claim of
    the proof of Lemma~3.20. -/)
  (proof := /-- Every eigenvalue of $A$ has real part at most $\alpha(A) < \alpha(A) + \varepsilon$
    (\cref{lem:re-le-spectralAbscissa}), so
    \cref{thm:isHurwitzWithRate-iff-exists-logNorm-weightedEuclidean-lt} gives $P \succ 0$ with
    $\mu_{2,P^{1/2}}(A) < \alpha(A) + \varepsilon$.  The lower bound $\alpha(A) \le
    \mu_{2,P^{1/2}}(A)$ holds for every norm (\cref{ctds:eq:lognorm:abscissa-bounds:upper}).
    For $n = 0$ the log norm and $\alpha(A)$ are $0$ and the inequality holds trivially. -/)]
theorem exists_isLogEpsilonOptimal_weightedEuclidean (A : Matrix n n ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Matrix n n ℝ, ∃ hP : P.PosDef, (weightedEuclidean hP).IsLogEpsilonOptimal A ε := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨1, PosDef.one, spectralAbscissa_le_logNorm _ A,
      (logNorm_eq_spectralAbscissa_of_isEmpty _ A).le.trans (by linarith)⟩
  -- every eigenvalue has real part `≤ α(A) < α(A) + ε`
  obtain ⟨P, hP, hPA⟩ := (isHurwitzWithRate_iff_exists_logNorm_weightedEuclidean_lt A
    (A.spectralAbscissa + ε)).1 fun μ v hv hAv => by
      have := re_le_spectralAbscissa A ((mem_spectrum_iff_exists_eigenpair _ _).2 ⟨v, hv, hAv⟩)
      linarith
  exact ⟨P, hP, spectralAbscissa_le_logNorm _ A, hPA.le⟩

end VectorNorm
