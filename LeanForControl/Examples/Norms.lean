/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import LeanForControl.Contraction.Norms.Lp
public import LeanForControl.Contraction.Norms.NormDesign.NormalForms
public import LeanForControl.Contraction.Norms.OneSidedLipschitz

/-!
# Examples: induced norms and log norms of `2 × 2` matrices

Worked examples that the rest of the library does not use (no blueprint nodes).  The
upper-triangular matrix `A_ut(a) = [[-1, a], [0, -2]]`: its ℓ₁, ℓ₂ and ℓ∞ log norms, each at least
its spectral abscissa `-1`; the weight `R(a) = [[0, 1], [1, a]]` diagonalizes it, so its log norms
in the weighted norms `‖R(a) x‖_p`, `p = 1, 2, ∞`, all equal `-1`.  The scaling-rotation matrix
`A_sr(k, θ) = [[k cos θ, -k sin θ], [sin θ, cos θ]]` has ℓ₂ induced norm `max {1, |k|}`.  The
rotation generator `J = [[0, 1], [-1, 0]]` has log norm at least `1` in every real-weighted ℓ₁ or
ℓ∞ norm, while the complex weight `[[1, i], [1, -i]]` diagonalizes it.  The diagonally weighted ℓ∞
log norm of `[[-4, 5], [1, -3]]` with weight `((√21 - 1) / 2, 1)` equals its spectral abscissa.
The scalar map `x ↦ -x³` is one-sided Lipschitz with constant `0` but not Lipschitz; a negative
one-sided Lipschitz constant of a scalar function means `sup f' < 0` and makes it strictly
decreasing; the identity and its negative have Lipschitz constant `1` and one-sided Lipschitz
constants `1` and `-1`.
-/

@[expose] public section

open Matrix VectorNorm
open scoped ENNReal

/-! ## Log norms of an upper-triangular matrix -/

-- The ℓ₂ log norm of `A_ut(a)`: the symmetric part `[[-1, a/2], [a/2, -2]]` has eigenvalues
-- `(-3 ± √(a² + 1)) / 2`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 3.4.
example (a : ℝ) :
    (lpNorm ℝ 2).logNorm !![-1, a; 0, -2] = (√(a ^ 2 + 1) - 3) / 2 := by
  -- `μ₂(A) = λ_max(S)` for the symmetric part `S = (A + Aᵀ) / 2`
  rw [logNorm_euclidean_eq_lambdaMax, lambdaMax]
  set S : Matrix (Fin 2) (Fin 2) ℝ := (2⁻¹ : ℝ) • (!![-1, a; 0, -2] + !![-1, a; 0, -2]ᵀ) with hS
  have hσ : spectrum ℝ S = {(√(a ^ 2 + 1) - 3) / 2, (-√(a ^ 2 + 1) - 3) / 2} := by
    ext ν
    have hχ : S.charpoly.eval ν =
        (ν - (√(a ^ 2 + 1) - 3) / 2) * (ν - (-√(a ^ 2 + 1) - 3) / 2) := by
      simp [hS, charpoly_fin_two, trace_fin_two, det_fin_two, -transpose_of]
      linear_combination Real.sq_sqrt (by positivity : (0 : ℝ) ≤ a ^ 2 + 1) / 4
    rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hχ]
    simp [sub_eq_zero]
  rw [hσ, csSup_pair, max_eq_left]
  linarith [Real.sqrt_nonneg (a ^ 2 + 1)]

-- The ℓ₁ log norm of `A_ut(a)`, the largest column sum of its Metzler majorant.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 3.4.
example (a : ℝ) :
    (lpNorm ℝ 1).logNorm !![-1, a; 0, -2] = max (-1) (-2 + |a|) := by
  rw [logNorm_l1]
  simp [Fin.univ_succ]

-- The ℓ∞ log norm of `A_ut(a)`, the largest row sum of its Metzler majorant.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 3.4.
example (a : ℝ) :
    (lpNorm ℝ ∞).logNorm !![-1, a; 0, -2] = max (-1 + |a|) (-2) := by
  rw [logNorm_linfty]
  simp [Fin.univ_succ]

-- For `p = 1, 2, ∞` the log norm of `A_ut(a)` is at least `-1`, the eigenvalue of `A_ut(a)` with
-- the largest real part.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 3.4.
example (a : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (!![-1, a; 0, -2] : Matrix (Fin 2) (Fin 2) ℝ).spectralAbscissa = -1 ∧
      -1 ≤ (lpNorm ℝ p).logNorm !![-1, a; 0, -2] := by
  -- the eigenvalues of the triangular matrix `A_ut(a)` are its diagonal entries `-1` and `-2`
  have hα : (!![-1, a; 0, -2] : Matrix (Fin 2) (Fin 2) ℝ).spectralAbscissa = -1 := by
    have hσ : spectrum ℂ (!![-1, a; 0, -2] : Matrix (Fin 2) (Fin 2) ℝ).complexify =
        {-1, -2} := by
      ext ν
      have hχ : (!![-1, a; 0, -2] : Matrix (Fin 2) (Fin 2) ℝ).complexify.charpoly.eval ν =
          (ν + 1) * (ν + 2) := by
        simp [charpoly_fin_two, trace_fin_two, det_fin_two]
        ring
      rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hχ]
      simp [add_eq_zero_iff_eq_neg]
    rw [spectralAbscissa, hσ, Set.image_pair, csSup_pair]
    norm_num
  refine ⟨hα, ?_⟩
  -- the bound `α(A) ≤ μ(A)` holds in every norm, so `hp` is not needed
  linarith [spectralAbscissa_le_logNorm (lpNorm ℝ p) (!![-1, a; 0, -2] : Matrix (Fin 2) (Fin 2) ℝ)]

/-! ## The ℓ₂ induced norm of a scaling-rotation matrix -/

-- `A_sr(k, θ)ᵀ A_sr(k, θ)` has eigenvalues `1` and `k²`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 3.4.
example (k θ : ℝ) :
    (lpNorm ℝ 2).opNorm !![k * Real.cos θ, -k * Real.sin θ; Real.sin θ, Real.cos θ] =
      max 1 |k| := by
  -- `‖A‖₂ = √(λ_max(Aᵀ A))`, and `Aᵀ A` has eigenvalues `1` and `k²`
  rw [opNorm_euclidean_eq_sqrt_lambdaMax, lambdaMax]
  set A : Matrix (Fin 2) (Fin 2) ℝ :=
    !![k * Real.cos θ, -k * Real.sin θ; Real.sin θ, Real.cos θ] with hA
  have hσ : spectrum ℝ (Aᵀ * A) = {1, k ^ 2} := by
    ext ν
    have hχ : (Aᵀ * A).charpoly.eval ν = (ν - 1) * (ν - k ^ 2) := by
      simp [hA, charpoly_fin_two, trace_fin_two, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
        -transpose_of]
      linear_combination (k ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2 + 1) - ν * (k ^ 2 + 1)) *
        Real.sin_sq_add_cos_sq θ
    rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hχ]
    simp [sub_eq_zero]
  rw [hσ, csSup_pair, ← sq_abs k]
  rcases le_total 1 |k| with h | h
  · rw [max_eq_right h, max_eq_right (one_le_pow₀ h), Real.sqrt_sq (abs_nonneg k)]
  · rw [max_eq_left h, max_eq_left (pow_le_one₀ (abs_nonneg k) h), Real.sqrt_one]

/-! ## A weight that diagonalizes the upper-triangular matrix -/

-- `R(a) = [[0, 1], [1, a]]` has inverse `[[-a, 1], [1, 0]]`, and `R(a) A_ut(a) R(a)⁻¹` is the
-- diagonal matrix `[[-2, 0], [0, -1]]`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 3.6.
example (a : ℝ) :
    (!![0, 1; 1, a] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![-a, 1; 1, 0] ∧
      !![0, 1; 1, a] * !![-1, a; 0, -2] * (!![0, 1; 1, a] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
        !![-2, 0; 0, -1] := by
  have hinv : (!![0, 1; 1, a] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![-a, 1; 1, 0] :=
    inv_eq_right_inv (by simp [one_fin_two])
  refine ⟨hinv, ?_⟩
  rw [hinv]
  simp
  ring

-- For `p = 1, 2, ∞`, the log norm of `A_ut(a)` in the norm `‖R(a) x‖_p` is `-1`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 3.6.
example (a : ℝ) (hR : IsUnit (!![0, 1; 1, a] : Matrix (Fin 2) (Fin 2) ℝ)) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    ((lpNorm ℝ p).weighted hR).logNorm !![-1, a; 0, -2] = -1 := by
  -- the log norm of a diagonal matrix is its largest entry in every monotonic norm, so `hp` is
  -- not needed
  have hinv : (!![0, 1; 1, a] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![-a, 1; 1, 0] :=
    inv_eq_right_inv (by simp [one_fin_two])
  have hN : (lpNorm ℝ p : VectorNorm ℝ (Fin 2 → ℝ)).IsMonotone := by
    simpa [IsMonotone] using
      isMonotone_weighted_lpNorm_diagonal p (𝕜 := ℝ) (η := (1 : Fin 2 → ℝ)) (by simp)
  -- `μ(A_ut(a))` in `‖R(a) x‖_p` is `μ_p(R(a) A_ut(a) R(a)⁻¹)`, the log norm of `diag(-2, -1)`
  rw [logNorm_weighted, show !![0, 1; 1, a] * !![-1, a; 0, -2] * !![0, 1; 1, a]⁻¹ =
      diagonal ![-2, -1] by rw [hinv, diagonal_fin_two]; simp; ring,
    logNorm_eq_sup'_of_isDiag hN (isDiag_diagonal _)]
  simp [Fin.univ_succ]

-- `P(a) = R(a)ᵀ R(a) = [[1, a], [a, 1 + a²]]` is positive definite.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 3.6.
example (a : ℝ) :
    (!![0, 1; 1, a] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![0, 1; 1, a] = !![1, a; a, 1 + a ^ 2] ∧
      (!![1, a; a, 1 + a ^ 2] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  have hP : (!![0, 1; 1, a] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![0, 1; 1, a] =
      !![1, a; a, 1 + a ^ 2] := by
    rw [eta_fin_two (!![0, 1; 1, a] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ]
    simp [sq]
  refine ⟨hP, ?_⟩
  -- `R(a)ᵀ I R(a)` with `R(a)` invertible
  rw [← hP]
  simpa using PosDef.one.conjTranspose_mul_mul_same (B := !![0, 1; 1, a])
    (mulVec_injective_iff_isUnit.2 (by simp [isUnit_iff_isUnit_det, det_fin_two]))

/-! ## Strict monotonicity inequalities -/

-- `A_* = [[1, 1], [-1, 1]]` has eigenvalues `1 ± i` and `|A_*| = [[1, 1], [1, 1]]` has
-- eigenvalues `2, 0`: `ρ(A_*) = √2 < 2 = ρ(|A_*|)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.3.5.
example :
    (!![1, 1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ).realSpectralRadius = √2 ∧
      ((!![1, 1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ).map fun a => |a|).realSpectralRadius = 2 := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; -1, 1] with hA
  -- `A_*` has eigenvalues `1 ± i`, and `|A_*| = [[1, 1], [1, 1]]` has eigenvalues `0` and `2`
  have hσ : spectrum ℂ A.complexify = {1 + Complex.I, 1 - Complex.I} := by
    ext ν
    have hχ : A.complexify.charpoly.eval ν = (ν - (1 + Complex.I)) * (ν - (1 - Complex.I)) := by
      simp [hA, charpoly_fin_two, trace_fin_two, det_fin_two]
      linear_combination Complex.I_sq
    rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hχ]
    simp [sub_eq_zero]
  have hσ_abs : spectrum ℂ (A.map fun a => |a|).complexify = {0, 2} := by
    ext ν
    have hχ : (A.map fun a => |a|).complexify.charpoly.eval ν = (ν - 0) * (ν - 2) := by
      simp [hA, charpoly_fin_two, trace_fin_two, det_fin_two]
      ring
    rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hχ]
    simp [sub_eq_zero]
  constructor
  · rw [realSpectralRadius, hσ, Set.image_pair]
    norm_num [Complex.norm_def, Complex.normSq]
  · rw [realSpectralRadius, hσ_abs, Set.image_pair, csSup_pair]
    norm_num

-- The spectral abscissas of the same pair: `α(A_*) = 1 < 2 = α(|A_*|)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.3.5.
example :
    (!![1, 1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ).spectralAbscissa = 1 ∧
      ((!![1, 1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ).map fun a => |a|).spectralAbscissa = 2 := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; -1, 1] with hA
  -- `A_*` has eigenvalues `1 ± i`, and `|A_*| = [[1, 1], [1, 1]]` has eigenvalues `0` and `2`
  have hσ : spectrum ℂ A.complexify = {1 + Complex.I, 1 - Complex.I} := by
    ext ν
    have hχ : A.complexify.charpoly.eval ν = (ν - (1 + Complex.I)) * (ν - (1 - Complex.I)) := by
      simp [hA, charpoly_fin_two, trace_fin_two, det_fin_two]
      linear_combination Complex.I_sq
    rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hχ]
    simp [sub_eq_zero]
  have hσ_abs : spectrum ℂ (A.map fun a => |a|).complexify = {0, 2} := by
    ext ν
    have hχ : (A.map fun a => |a|).complexify.charpoly.eval ν = (ν - 0) * (ν - 2) := by
      simp [hA, charpoly_fin_two, trace_fin_two, det_fin_two]
      ring
    rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hχ]
    simp [sub_eq_zero]
  constructor
  · rw [spectralAbscissa, hσ, Set.image_pair]
    norm_num
  · rw [spectralAbscissa, hσ_abs, Set.image_pair, csSup_pair]
    norm_num

-- The ℓ₂ induced norms: `‖A_*‖₂ = √2 < 2 = ‖|A_*|‖₂`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.3.5.
example :
    (lpNorm ℝ 2).opNorm (!![1, 1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) = √2 ∧
      (lpNorm ℝ 2).opNorm ((!![1, 1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ).map fun a => |a|) =
        2 := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; -1, 1] with hA
  constructor
  · -- `A_*ᵀ A_* = 2 I`
    have hσ : spectrum ℝ (Aᵀ * A) = {2} := by
      ext ν
      have hχ : (Aᵀ * A).charpoly.eval ν = (ν - 2) * (ν - 2) := by
        simp [hA, charpoly_fin_two, trace_fin_two, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
          -transpose_of]
        ring
      rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hχ]
      simp [sub_eq_zero]
    rw [opNorm_euclidean_eq_sqrt_lambdaMax, lambdaMax, hσ, csSup_singleton]
  · -- `|A_*|ᵀ |A_*| = [[2, 2], [2, 2]]` has eigenvalues `0` and `4`
    have hσ : spectrum ℝ ((A.map fun a => |a|)ᵀ * A.map fun a => |a|) = {0, 4} := by
      ext ν
      have hχ : ((A.map fun a => |a|)ᵀ * A.map fun a => |a|).charpoly.eval ν =
          (ν - 0) * (ν - 4) := by
        simp [hA, charpoly_fin_two, trace_fin_two, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
          -transpose_of]
        ring
      rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hχ]
      simp [sub_eq_zero]
    rw [opNorm_euclidean_eq_sqrt_lambdaMax, lambdaMax, hσ, csSup_pair, max_eq_right (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

-- The Metzler majorant of `A_*` is `|A_*|`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.3.5.
example :
    metzlerMajorant (!![1, 1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) =
      (!![1, 1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ).map fun a => |a| := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

-- The ℓ₂ log norms: `μ₂(A_*) = λ_max((A_* + A_*ᵀ) / 2) = 1 < 2 = μ₂(|A_*|_M)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.3.5.
example :
    (lpNorm ℝ 2).logNorm (!![1, 1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) = 1 ∧
      (lpNorm ℝ 2).logNorm (metzlerMajorant (!![1, 1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ)) =
        2 := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; -1, 1] with hA
  constructor
  · -- the symmetric part of `A_*` is the identity
    have hσ : spectrum ℝ ((2⁻¹ : ℝ) • (A + Aᵀ)) = {1} := by
      ext ν
      have hχ : ((2⁻¹ : ℝ) • (A + Aᵀ)).charpoly.eval ν = (ν - 1) * (ν - 1) := by
        simp [hA, charpoly_fin_two, trace_fin_two, det_fin_two, -transpose_of]
        ring
      rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hχ]
      simp [sub_eq_zero]
    rw [logNorm_euclidean_eq_lambdaMax, lambdaMax, hσ, csSup_singleton]
  · -- the Metzler majorant `[[1, 1], [1, 1]]` is symmetric, with eigenvalues `0` and `2`
    have hσ : spectrum ℝ ((2⁻¹ : ℝ) • (metzlerMajorant A + (metzlerMajorant A)ᵀ)) = {0, 2} := by
      ext ν
      have hχ : ((2⁻¹ : ℝ) • (metzlerMajorant A + (metzlerMajorant A)ᵀ)).charpoly.eval ν =
          (ν - 0) * (ν - 2) := by
        simp [hA, charpoly_fin_two, trace_fin_two, det_fin_two, -transpose_of]
        ring
      rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hχ]
      simp [sub_eq_zero]
    rw [logNorm_euclidean_eq_lambdaMax, lambdaMax, hσ, csSup_pair]
    norm_num

/-! ## The weighted log norm bound along a trajectory -/

-- The solution `x(t) = e^{t A_ut(5)} (1, 1)` of `ẋ = A_ut(5) x`, measured in the norm
-- `√(xᵀ P(5) x)` with `P(5) = [[1, 5], [5, 26]]`, divided by its bound `e^{μ t} ‖x(0)‖` with
-- `μ` the log norm of `A_ut(5)` in that norm, is `√((36 + e^{-2t}) / 37)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 3.15.
example (hP : (!![1, 5; 5, 26] : Matrix (Fin 2) (Fin 2) ℝ).PosDef) (t : ℝ) :
    weightedEuclidean hP
        (NormedSpace.exp (t • (!![-1, 5; 0, -2] : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ ![1, 1]) /
      (Real.exp ((weightedEuclidean hP).logNorm !![-1, 5; 0, -2] * t) *
        weightedEuclidean hP ![1, 1]) =
      √((36 + Real.exp (-2 * t)) / 37) := by
  -- `μ = λ_max((P A P⁻¹ + Aᵀ) / 2) = -1`, since `P A P⁻¹ = [[-1, 0], [5, -2]]`
  have hμ : (weightedEuclidean hP).logNorm !![-1, 5; 0, -2] = -1 := by
    have hPinv : (!![1, 5; 5, 26] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![26, -5; -5, 1] :=
      inv_eq_right_inv (by rw [mul_fin_two, one_fin_two]; norm_num)
    set S : Matrix (Fin 2) (Fin 2) ℝ := (2⁻¹ : ℝ) • (!![1, 5; 5, 26] * !![-1, 5; 0, -2] *
      (!![1, 5; 5, 26] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ + !![-1, 5; 0, -2]ᵀ) with hS
    have hσ : spectrum ℝ S = {-1, -2} := by
      ext ν
      have hχ : S.charpoly.eval ν = (ν + 1) * (ν + 2) := by
        simp [hS, hPinv, charpoly_fin_two, trace_fin_two, det_fin_two, -transpose_of]
        ring
      rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hχ]
      simp [add_eq_zero_iff_eq_neg]
    rw [logNorm_weightedEuclidean_eq_lambdaMax, lambdaMax, hσ, csSup_pair]
    norm_num
  -- `t A = V D V⁻¹`, with `D = diag(-2t, -t)` and `V = [[-5, 1], [1, 0]]` the inverse of `R(5)`
  have hV : (!![-5, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![0, 1; 1, 5] :=
    inv_eq_right_inv (by simp [one_fin_two])
  have hVu : IsUnit (!![-5, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp [isUnit_iff_isUnit_det, det_fin_two]
  have htA : t • (!![-1, 5; 0, -2] : Matrix (Fin 2) (Fin 2) ℝ) =
      !![-5, 1; 1, 0] * diagonal ![-2 * t, -t] *
        (!![-5, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ := by
    rw [hV, diagonal_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  -- the trajectory: `x(t) = (6 e^{-t} - 5 e^{-2t}, e^{-2t})`
  have hx : NormedSpace.exp (t • (!![-1, 5; 0, -2] : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ ![1, 1] =
      ![6 * Real.exp (-t) - 5 * Real.exp (-2 * t), Real.exp (-2 * t)] := by
    rw [htA, exp_conj _ _ hVu, exp_diagonal, hV, Pi.exp_def, ← Real.exp_eq_exp_ℝ, diagonal_fin_two]
    ext i
    fin_cases i
    · simp [mulVec, dotProduct, Fin.sum_univ_two]
      ring_nf
    · simp [mulVec, dotProduct, Fin.sum_univ_two]
  have hu : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by
    rw [← Real.exp_nat_mul]
    ring_nf
  -- `‖x(t)‖ = e^{-t} √(36 + e^{-2t})` and `‖x(0)‖ = √37`
  rw [hμ, hx, weightedEuclidean_apply, weightedEuclidean_apply, hu, neg_one_mul,
    show ![6 * Real.exp (-t) - 5 * Real.exp (-t) ^ 2, Real.exp (-t) ^ 2] ⬝ᵥ
        (!![1, 5; 5, 26] *ᵥ ![6 * Real.exp (-t) - 5 * Real.exp (-t) ^ 2, Real.exp (-t) ^ 2]) =
      Real.exp (-t) ^ 2 * (36 + Real.exp (-t) ^ 2) by
      simp [mulVec, dotProduct, Fin.sum_univ_two]
      ring,
    show ![(1 : ℝ), 1] ⬝ᵥ (!![1, 5; 5, 26] *ᵥ ![1, 1]) = 37 by
      norm_num [mulVec, dotProduct, Fin.sum_univ_two],
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le, Real.sqrt_div' _ (by norm_num),
    mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-! ## Optimality of the log norms of the upper-triangular matrix -/

-- The ℓ₂ log norm of `A_ut(a)` equals its spectral abscissa `-1` only at `a = 0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 3.17.
example (a : ℝ) : (lpNorm ℝ 2).IsLogOptimal !![-1, a; 0, -2] ↔ a = 0 := by
  have hμ : (lpNorm ℝ 2).logNorm !![-1, a; 0, -2] = (√(a ^ 2 + 1) - 3) / 2 := by
    -- `μ₂(A) = λ_max(S)` for the symmetric part `S = (A + Aᵀ) / 2`
    rw [logNorm_euclidean_eq_lambdaMax, lambdaMax]
    set S : Matrix (Fin 2) (Fin 2) ℝ := (2⁻¹ : ℝ) • (!![-1, a; 0, -2] + !![-1, a; 0, -2]ᵀ) with hS
    have hσ : spectrum ℝ S = {(√(a ^ 2 + 1) - 3) / 2, (-√(a ^ 2 + 1) - 3) / 2} := by
      ext ν
      have hχ : S.charpoly.eval ν =
          (ν - (√(a ^ 2 + 1) - 3) / 2) * (ν - (-√(a ^ 2 + 1) - 3) / 2) := by
        simp [hS, charpoly_fin_two, trace_fin_two, det_fin_two, -transpose_of]
        linear_combination Real.sq_sqrt (by positivity : (0 : ℝ) ≤ a ^ 2 + 1) / 4
      rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hχ]
      simp [sub_eq_zero]
    rw [hσ, csSup_pair, max_eq_left]
    linarith [Real.sqrt_nonneg (a ^ 2 + 1)]
  -- the eigenvalues of the triangular matrix `A_ut(a)` are its diagonal entries `-1` and `-2`
  have hα : (!![-1, a; 0, -2] : Matrix (Fin 2) (Fin 2) ℝ).spectralAbscissa = -1 := by
    have hσ : spectrum ℂ (!![-1, a; 0, -2] : Matrix (Fin 2) (Fin 2) ℝ).complexify =
        {-1, -2} := by
      ext ν
      have hχ : (!![-1, a; 0, -2] : Matrix (Fin 2) (Fin 2) ℝ).complexify.charpoly.eval ν =
          (ν + 1) * (ν + 2) := by
        simp [charpoly_fin_two, trace_fin_two, det_fin_two]
        ring
      rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hχ]
      simp [add_eq_zero_iff_eq_neg]
    rw [spectralAbscissa, hσ, Set.image_pair, csSup_pair]
    norm_num
  -- `(√(a² + 1) - 3) / 2 = -1` exactly when `√(a² + 1) = 1`
  rw [IsLogOptimal, hμ, hα, show (√(a ^ 2 + 1) - 3) / 2 = -1 ↔ √(a ^ 2 + 1) = 1 by
    constructor <;> intro h <;> linarith, Real.sqrt_eq_one]
  simp

-- The ℓ₂ log norm of `A_ut(a)` is positive exactly when `|a| > 2√2`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 3.17.
example (a : ℝ) : 0 < (lpNorm ℝ 2).logNorm !![-1, a; 0, -2] ↔ 2 * √2 < |a| := by
  have hμ : (lpNorm ℝ 2).logNorm !![-1, a; 0, -2] = (√(a ^ 2 + 1) - 3) / 2 := by
    -- `μ₂(A) = λ_max(S)` for the symmetric part `S = (A + Aᵀ) / 2`
    rw [logNorm_euclidean_eq_lambdaMax, lambdaMax]
    set S : Matrix (Fin 2) (Fin 2) ℝ := (2⁻¹ : ℝ) • (!![-1, a; 0, -2] + !![-1, a; 0, -2]ᵀ) with hS
    have hσ : spectrum ℝ S = {(√(a ^ 2 + 1) - 3) / 2, (-√(a ^ 2 + 1) - 3) / 2} := by
      ext ν
      have hχ : S.charpoly.eval ν =
          (ν - (√(a ^ 2 + 1) - 3) / 2) * (ν - (-√(a ^ 2 + 1) - 3) / 2) := by
        simp [hS, charpoly_fin_two, trace_fin_two, det_fin_two, -transpose_of]
        linear_combination Real.sq_sqrt (by positivity : (0 : ℝ) ≤ a ^ 2 + 1) / 4
      rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hχ]
      simp [sub_eq_zero]
    rw [hσ, csSup_pair, max_eq_left]
    linarith [Real.sqrt_nonneg (a ^ 2 + 1)]
  -- `√(a² + 1) > 3` exactly when `a² > 8 = (2√2)²`
  rw [hμ, div_pos_iff_of_pos_right two_pos, sub_pos, Real.lt_sqrt (by norm_num),
    ← sq_lt_sq₀ (by positivity) (abs_nonneg a), sq_abs, mul_pow, Real.sq_sqrt (by norm_num)]
  constructor <;> intro h <;> linarith

-- The weight `R(a) = [[0, 1], [1, a]]`, which diagonalizes `A_ut(a)`, makes the ℓ₂ norm
-- logarithmically optimal for every `a`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 3.17.
example (a : ℝ) (hR : IsUnit (!![0, 1; 1, a] : Matrix (Fin 2) (Fin 2) ℝ)) :
    ((lpNorm ℝ 2).weighted hR).IsLogOptimal !![-1, a; 0, -2] := by
  have hinv : (!![0, 1; 1, a] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![-a, 1; 1, 0] :=
    inv_eq_right_inv (by simp [one_fin_two])
  -- the eigenvalues of the triangular matrix `A_ut(a)` are its diagonal entries `-1` and `-2`
  have hα : (!![-1, a; 0, -2] : Matrix (Fin 2) (Fin 2) ℝ).spectralAbscissa = -1 := by
    have hσ : spectrum ℂ (!![-1, a; 0, -2] : Matrix (Fin 2) (Fin 2) ℝ).complexify =
        {-1, -2} := by
      ext ν
      have hχ : (!![-1, a; 0, -2] : Matrix (Fin 2) (Fin 2) ℝ).complexify.charpoly.eval ν =
          (ν + 1) * (ν + 2) := by
        simp [charpoly_fin_two, trace_fin_two, det_fin_two]
        ring
      rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hχ]
      simp [add_eq_zero_iff_eq_neg]
    rw [spectralAbscissa, hσ, Set.image_pair, csSup_pair]
    norm_num
  rw [IsLogOptimal, hα]
  have hN : (lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ)).IsMonotone := by
    simpa [IsMonotone] using
      isMonotone_weighted_lpNorm_diagonal 2 (𝕜 := ℝ) (η := (1 : Fin 2 → ℝ)) (by simp)
  -- `μ(A_ut(a))` in `‖R(a) x‖₂` is `μ₂(R(a) A_ut(a) R(a)⁻¹)`, the log norm of `diag(-2, -1)`
  rw [logNorm_weighted, show !![0, 1; 1, a] * !![-1, a; 0, -2] * !![0, 1; 1, a]⁻¹ =
      diagonal ![-2, -1] by rw [hinv, diagonal_fin_two]; simp; ring,
    logNorm_eq_sup'_of_isDiag hN (isDiag_diagonal _)]
  simp [Fin.univ_succ]

/-! ## Complex weights for the rotation matrix -/

-- The rotation generator `J = [[0, 1], [-1, 0]]` has spectral abscissa `0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 3.18.
example : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ).spectralAbscissa = 0 := by
  -- the eigenvalues of `J` are `± i`
  have hσ : spectrum ℂ (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ).complexify =
      {Complex.I, -Complex.I} := by
    ext ν
    have hχ : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ).complexify.charpoly.eval ν =
        (ν - Complex.I) * (ν + Complex.I) := by
      simp [charpoly_fin_two, trace_fin_two, det_fin_two]
      linear_combination Complex.I_sq
    rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hχ]
    simp [sub_eq_zero, add_eq_zero_iff_eq_neg]
  rw [spectralAbscissa, hσ, Set.image_pair]
  simp

-- Every real weight `T` gives an ℓ∞ log norm of `J` at least `1`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 3.18.
example {T : Matrix (Fin 2) (Fin 2) ℝ} (hT : IsUnit T) :
    1 ≤ ((lpNorm ℝ ∞).weighted hT).logNorm !![0, 1; -1, 0] := by
  -- `B = T J T⁻¹` has trace `0` and determinant `1`, as `J` does
  have htr : (T * !![0, 1; -1, 0] * T⁻¹).trace = 0 := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det T).1 hT),
      Matrix.one_mul, trace_fin_two]
    simp
  have hdet : (T * !![0, 1; -1, 0] * T⁻¹).det = 1 := by
    rw [det_conj hT, det_fin_two]
    simp
  rw [logNorm_weighted, logNorm_linfty]
  generalize T * !![0, 1; -1, 0] * T⁻¹ = B at htr hdet ⊢
  rw [trace_fin_two, add_eq_zero_iff_eq_neg'] at htr
  rw [det_fin_two, htr] at hdet
  -- so `|B₀₁| |B₁₀| ≥ 1 + B₀₀²`, and the two row sums of `B` cannot both be below `1`
  simp only [Finset.le_sup'_iff, Finset.mem_univ, true_and, Fin.exists_fin_two,
    Finset.sum_erase_eq_sub, Fin.sum_univ_two, add_sub_cancel_left, add_sub_cancel_right, htr]
  by_contra! ⟨h₀, h₁⟩
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - B 0 0 - |B 0 1|) (abs_nonneg (B 1 0)),
    mul_pos (by linarith : 0 < 1 + B 0 0 - |B 1 0|)
      (by linarith [abs_nonneg (B 0 1)] : 0 < 1 - B 0 0),
    neg_abs_le (B 0 1 * B 1 0), abs_mul (B 0 1) (B 1 0), mul_self_nonneg (B 0 0)]

-- Every real weight `T` gives an ℓ₁ log norm of `J` at least `1`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 3.18.
example {T : Matrix (Fin 2) (Fin 2) ℝ} (hT : IsUnit T) :
    1 ≤ ((lpNorm ℝ 1).weighted hT).logNorm !![0, 1; -1, 0] := by
  -- `B = T J T⁻¹` has trace `0` and determinant `1`, as `J` does
  have htr : (T * !![0, 1; -1, 0] * T⁻¹).trace = 0 := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det T).1 hT),
      Matrix.one_mul, trace_fin_two]
    simp
  have hdet : (T * !![0, 1; -1, 0] * T⁻¹).det = 1 := by
    rw [det_conj hT, det_fin_two]
    simp
  rw [logNorm_weighted, logNorm_l1]
  generalize T * !![0, 1; -1, 0] * T⁻¹ = B at htr hdet ⊢
  rw [trace_fin_two, add_eq_zero_iff_eq_neg'] at htr
  rw [det_fin_two, htr] at hdet
  -- so `|B₀₁| |B₁₀| ≥ 1 + B₀₀²`, and the two column sums of `B` cannot both be below `1`
  simp only [Finset.le_sup'_iff, Finset.mem_univ, true_and, Fin.exists_fin_two,
    Finset.sum_erase_eq_sub, Fin.sum_univ_two, add_sub_cancel_left, add_sub_cancel_right, htr]
  by_contra! ⟨h₀, h₁⟩
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - B 0 0 - |B 1 0|) (abs_nonneg (B 0 1)),
    mul_pos (by linarith : 0 < 1 + B 0 0 - |B 0 1|)
      (by linarith [abs_nonneg (B 1 0)] : 0 < 1 - B 0 0),
    neg_abs_le (B 0 1 * B 1 0), abs_mul (B 0 1) (B 1 0), mul_self_nonneg (B 0 0)]

-- The complex weight `T = [[1, i], [1, -i]]` diagonalizes `J`: `T J T⁻¹ = diag(-i, i)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 3.18.
example :
    (!![1, Complex.I; 1, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) *
        (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ).complexify *
        (!![1, Complex.I; 1, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
      !![-Complex.I, 0; 0, Complex.I] := by
  have hinv : (!![1, Complex.I; 1, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
      !![1 / 2, 1 / 2; -Complex.I / 2, Complex.I / 2] := by
    refine inv_eq_right_inv ?_
    rw [mul_fin_two, one_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  rw [hinv, show (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ).complexify = !![0, 1; -1, 0] by
    ext i j; fin_cases i <;> fin_cases j <;> simp, mul_fin_two, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

-- The complex-weighted ℓ∞ norm `x ↦ ‖T x‖∞`, `T = [[1, i], [1, -i]]`, restricts on `ℝ²` to the
-- Euclidean norm, since `|x₁ + i x₂| = |x₁ - i x₂| = ‖x‖₂` for real `x`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 3.18.
example (hT : IsUnit (!![1, Complex.I; 1, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) :
    ((VectorNorm.lpNorm ℂ ⊤).weighted hT).restrictToReal = VectorNorm.lpNorm ℝ 2 := by
  ext x
  -- both entries `x₁ ± i x₂` of `T x` have modulus `‖x‖₂`
  have h (i : Fin 2) : ‖(!![1, Complex.I; 1, -Complex.I] *ᵥ fun j => (x j : ℂ)) i‖ =
      √(x 0 ^ 2 + x 1 ^ 2) := by
    fin_cases i <;>
      simp [mulVec, dotProduct, Fin.sum_univ_two, Complex.norm_def, Complex.normSq_apply, sq]
  rw [restrictToReal_apply, weighted_apply, lpNorm_top_apply, lpNorm_two_apply]
  change (⨆ i, ‖(!![1, Complex.I; 1, -Complex.I] *ᵥ fun j => (x j : ℂ)) i‖) = _
  simp only [h, ciSup_const]
  simp [Fin.sum_univ_two]

/-! ## The optimal diagonally weighted ℓ∞ log norm of a `2 × 2` matrix -/

-- The ℓ∞ log norm of `[[-4, 5], [1, -3]]` is the largest row sum of its Metzler majorant,
-- `max {-4 + 5, -3 + 1} = 1`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 3.22.
example : (lpNorm ℝ ∞).logNorm (!![-4, 5; 1, -3] : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  rw [logNorm_linfty]
  norm_num [Fin.univ_succ]

-- `[[-4, 5], [1, -3]]` has trace `-7` and determinant `7`, so its eigenvalues are
-- `(-7 ± √21) / 2`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 3.22.
example :
    (!![-4, 5; 1, -3] : Matrix (Fin 2) (Fin 2) ℝ).spectralAbscissa = (-7 + √21) / 2 := by
  -- the characteristic polynomial `ν² + 7ν + 7` has roots `(-7 ± √21) / 2`
  have hσ : spectrum ℂ (!![-4, 5; 1, -3] : Matrix (Fin 2) (Fin 2) ℝ).complexify =
      {(((-7 + √21) / 2 : ℝ) : ℂ), (((-7 - √21) / 2 : ℝ) : ℂ)} := by
    ext ν
    have hχ : (!![-4, 5; 1, -3] : Matrix (Fin 2) (Fin 2) ℝ).complexify.charpoly.eval ν =
        (ν - (((-7 + √21) / 2 : ℝ) : ℂ)) * (ν - (((-7 - √21) / 2 : ℝ) : ℂ)) := by
      simp [charpoly_fin_two, trace_fin_two, det_fin_two]
      linear_combination (by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21) :
        ((√21 : ℝ) : ℂ) ^ 2 = 21) / 4
    rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hχ]
    simp only [mul_eq_zero, sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [spectralAbscissa, hσ, Set.image_pair, Complex.ofReal_re, Complex.ofReal_re, csSup_pair,
    max_eq_left]
  linarith [Real.sqrt_nonneg 21]

-- The weight `η = ((√21 - 1) / 2, 1)` makes both weighted row sums of the Metzler majorant equal
-- to `(-7 + √21) / 2`, so the norm `‖[η]⁻¹ x‖∞` is logarithmically optimal.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 3.22.
example (hη : ∀ i, 0 < ![(√21 - 1) / 2, 1] i) :
    (weightedLinfty hη).IsLogOptimal (!![-4, 5; 1, -3] : Matrix (Fin 2) (Fin 2) ℝ) := by
  -- the characteristic polynomial `ν² + 7ν + 7` has roots `(-7 ± √21) / 2`
  have hα : (!![-4, 5; 1, -3] : Matrix (Fin 2) (Fin 2) ℝ).spectralAbscissa = (-7 + √21) / 2 := by
    have hσ : spectrum ℂ (!![-4, 5; 1, -3] : Matrix (Fin 2) (Fin 2) ℝ).complexify =
        {(((-7 + √21) / 2 : ℝ) : ℂ), (((-7 - √21) / 2 : ℝ) : ℂ)} := by
      ext ν
      have hχ : (!![-4, 5; 1, -3] : Matrix (Fin 2) (Fin 2) ℝ).complexify.charpoly.eval ν =
          (ν - (((-7 + √21) / 2 : ℝ) : ℂ)) * (ν - (((-7 - √21) / 2 : ℝ) : ℂ)) := by
        simp [charpoly_fin_two, trace_fin_two, det_fin_two]
        linear_combination (by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21) :
          ((√21 : ℝ) : ℂ) ^ 2 = 21) / 4
      rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hχ]
      simp only [mul_eq_zero, sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [spectralAbscissa, hσ, Set.image_pair, Complex.ofReal_re, Complex.ofReal_re, csSup_pair,
      max_eq_left]
    linarith [Real.sqrt_nonneg 21]
  -- both weighted row sums equal `(-7 + √21) / 2`, using `(√21 - 1)(√21 + 1) = 20`
  have hrow : -4 + 5 / ((√21 - 1) / 2) = (-7 + √21) / 2 := by
    have h1 : 1 < √21 := (Real.lt_sqrt zero_le_one).2 (by norm_num)
    field_simp [(by linarith : √21 - 1 ≠ 0)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)]
  rw [IsLogOptimal, hα, logNorm_linfty_diagonal]
  simp [Fin.univ_succ, hrow, show -3 + (√21 - 1) / 2 = (-7 + √21) / 2 by ring]
