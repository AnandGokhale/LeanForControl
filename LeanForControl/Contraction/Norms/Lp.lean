import LeanForControl.Contraction.Norms.WeightedNorm
import LeanForControl.Analysis.Jacobian
import LeanForControl.MatrixAlgebra.Spectrum
import LeanForControl.MatrixAlgebra.Metzler
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Convex.Quasiconvex
import Architect

/-!
# `Contraction.Norms.Lp` — induced norms and log norms of matrices for the ℓᵖ norms

Explicit formulas for the induced norm `N.opNorm A` and the log norm `N.logNorm A` of a matrix
`A ∈ ℝⁿˣⁿ` in the ℓᵖ norms `lpNorm ℝ p`, plain or weighted (`Contraction/Norms/Defs.lean`,
`WeightedNorm.lean`); `λ_max` is `Matrix.lambdaMax` (`MatrixAlgebra/Spectrum.lean`), the Metzler
majorant `|A|_M` is in `MatrixAlgebra/Metzler.lean`, and `|A|` is `A.map fun a => |a|`.

* `VectorNorm.logNorm_weighted_le_iff_pairing` — for any norm `N`, any regular pairing of `N` and
  an invertible `R`, `μ(A) ≤ c` in `x ↦ N (R x)` iff `⟦R A x; R x⟧ ≤ c N(R x)²` for all `x`
  (explicit with the sign and max pairings of `LpPairings.lean`).
* `Matrix.logNorm_linfty`, `Matrix.logNorm_l1` — `μ_∞(A) = maxᵢ (aᵢᵢ + ∑_{j ≠ i} |aᵢⱼ|)` and
  `μ_1(A) = maxⱼ (aⱼⱼ + ∑_{i ≠ j} |aᵢⱼ|)`; `Matrix.logNorm_toCLM` is the ℓ∞ formula for a matrix
  acting on `n → ℝ`, the form a Jacobian meets.
* `Matrix.opNorm_linfty`, `Matrix.opNorm_l1`, `Matrix.opNorm_euclidean_eq_sqrt_lambdaMax` — the
  induced norms `‖A‖∞ = maxᵢ ∑ⱼ |aᵢⱼ|`, `‖A‖₁ = maxⱼ ∑ᵢ |aᵢⱼ|`, `‖A‖₂ = √(λ_max(Aᵀ A))`;
  `Matrix.logNorm_linfty_neg_iff`, `Matrix.logNorm_l1_neg_iff` — a negative ℓ∞ (ℓ¹) log norm is
  strict row (column) diagonal dominance with a negative diagonal.
* `Matrix.logNorm_l1_diagonal`, `Matrix.logNorm_linfty_diagonal` — the log norms in the diagonally
  weighted ℓ¹ and ℓ∞ norms `weightedL1 hη`, `weightedLinfty hη`;
  `Matrix.logNorm_l1_diagonal_le_iff`, `Matrix.logNorm_linfty_diagonal_le_iff` — as linear
  inequalities `ηᵀ |A|_M ≤ b ηᵀ` and `|A|_M η ≤ b η`; so their sublevel sets in `η` are convex.
* `Matrix.opNorm_l1_diagonal`, `Matrix.opNorm_linfty_diagonal` — the induced norms in the same
  norms; the induced norms depend on `A` only through `|A|`, the log norms only through `|A|_M`,
  and each is the largest entry of `ηᵀ |A| [η]⁻¹`, `[η]⁻¹ |A| η`, `ηᵀ |A|_M [η]⁻¹`, `[η]⁻¹ |A|_M η`.
* `Matrix.logNorm_weightedEuclidean_le_iff`, `Matrix.logNorm_weightedEuclidean_eq_lambdaMax` — for
  `P ≻ 0` and the norm `weightedEuclidean hP` (`√(xᵀ P x)`): `μ(A) ≤ c` iff `vᵀ P A v ≤ c vᵀ P v`,
  and `μ(A) = λ_max((P A P⁻¹ + Aᵀ) / 2)`.  Both come from the inner-product results in
  `LogNorm.lean`.  `Matrix.opNorm_weightedEuclidean_eq_sqrt_lambdaMax` — the induced norm
  `‖A‖ = √(λ_max(P⁻¹ Aᵀ P A))`.
* `Matrix.logNorm_weightedEuclidean_le_iff_lmi` — the LMI form `μ(A) ≤ b ⟺ Aᵀ P + P A ⪯ 2 b P`;
  so its sublevel sets in `P` are convex.
* `Matrix.logNorm_euclidean_le_iff`, `Matrix.logNorm_euclidean_eq_lambdaMax` — the Euclidean norm
  `lpNorm ℝ 2`, the case `P = I` (`VectorNorm.weightedEuclidean_one`): `μ_2(A) ≤ c` iff
  `vᵀ A v ≤ c vᵀ v`, and `μ_2(A) = λ_max((A + Aᵀ) / 2)`; `μ_2(A) = 0` for a skew-symmetric `A`
  and for a singular negative semidefinite `A`.
* Quadratic equalities: `Matrix.logNorm_l1_diagonal_isLUB_sign`,
  `Matrix.logNorm_linfty_diagonal_isGreatest_max` — the diagonally weighted ℓ¹ (ℓ∞) log norm as
  a supremum (maximum) over the unit sphere, and `Matrix.logNorm_l1_diagonal_isLeast`,
  `Matrix.logNorm_linfty_diagonal_isLeast` as the least `b` with `ηᵀ |A|_M ≤ b ηᵀ`
  (`|A|_M η ≤ b η`);
  for `√(xᵀ P x)`, `Matrix.opNorm_weightedEuclidean_isGreatest_quadratic`,
  `Matrix.logNorm_weightedEuclidean_isGreatest_quadratic` (maxima over `xᵀ P x = 1`),
  `Matrix.opNorm_weightedEuclidean_isLeast_lmi`, `Matrix.logNorm_weightedEuclidean_isLeast_lmi`
  (least LMI bounds), the Stein LMI `Matrix.opNorm_weightedEuclidean_le_iff_lmi`
  (`‖A‖ ≤ |b| ⟺ Aᵀ P A ⪯ b² P`) and `Matrix.logNorm_weightedEuclidean_isGreatest_det`, the log norm
  as the largest root of `det(P A + Aᵀ P - 2 λ P)`.
* Row-scaled matrices `diagonal d * A`, `d ∈ [0, 1]ⁿ`: the largest ℓ¹ and ℓ∞ log norms and induced
  norms over the hypercube (`Matrix.logNorm_l1_rowScaling_isGreatest`, …).

References: F. Bullo, *Contraction Theory for Dynamical Systems* (ed. 1.0, 2022), Section 2.4.3,
Table 2.1 and Lemma 2.11.
-/

open Set Filter Topology
open scoped LogNorm ENNReal
open scoped Matrix.Norms.Operator

/-! ### Log norms through a pairing -/

namespace VectorNorm

open Matrix WithVectorNorm

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- **Log norms in a matrix-weighted norm through a pairing**: for a regular pairing `⟦·; ·⟧` of
the norm `N` and an invertible `R`, the log norm of `A` in `x ↦ N (R x)` is at most `c` iff
`⟦R A x; R x⟧ ≤ c N(R x)²` for all `x`.  With the sign pairing (ℓ¹) or the max pairing (ℓ∞) the
left side is explicit. -/
@[blueprint "thm:vectorNorm-logNorm-weighted-le-iff-pairing"
  (title := "Log norms in a weighted norm through a pairing")
  (statement := /-- Let $N$ be a norm on $\mathbb{R}^n$ (\cref{def:vectorNorm}) and
    $\pair{\cdot}{\cdot}$ a regular pairing (\cref{def:regularPairing}) on $\mathbb{R}^n$
    carrying $N$ (\cref{def:withVectorNorm}), for instance the sign pairing
    (\cref{def:regularPairing-sign}) for the $\ell_1$ norm or the max pairing
    (\cref{def:regularPairing-max}) for the $\ell_\infty$ norm.  For an invertible $R$, a matrix
    $A$ and $c \in \mathbb{R}$, the log norm (\cref{def:vectorNorm-logNorm}) of $A$ in
    $x \mapsto N(R x)$ (\cref{def:vectorNorm-weighted}) satisfies
    \[ \mu(A) \le c \iff \pair{R A x}{R x} \le c \, N(R x)^2 \text{ for all } x. \] -/)
  (proof := /-- The log norm of $A$ in $x \mapsto N(R x)$ is that of $R A R^{-1}$ in $N$
    (\cref{thm:vectorNorm-logNorm-weighted}); apply Lumer's inequality
    (\cref{thm:regularPairing-pairing-le-logNorm}) and its converse
    (\cref{thm:regularPairing-logNorm-le}) to $R A R^{-1}$, and substitute $y = R x$. -/)]
theorem logNorm_weighted_le_iff_pairing (N : VectorNorm ℝ (n → ℝ))
    (q : RegularPairing (WithVectorNorm N)) {R : Matrix n n ℝ} (hR : IsUnit R)
    (A : Matrix n n ℝ) (c : ℝ) :
    (N.weighted hR).logNorm A ≤ c ↔
      ∀ x : n → ℝ, ⟦of N (R *ᵥ A *ᵥ x); of N (R *ᵥ x)⟧_q ≤ c * N (R *ᵥ x) ^ 2 := by
  have hdet := (isUnit_iff_isUnit_det R).1 hR
  rw [logNorm_weighted, logNorm]
  -- `R A R⁻¹` applied to `R x` is `R A x`
  have hRx (x : n → ℝ) :
      N.toContinuousLinearMap (R * A * R⁻¹) (of N (R *ᵥ x)) = of N (R *ᵥ A *ᵥ x) := by
    simp [mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul R hdet]
  constructor
  · intro h x
    rw [← hRx]
    exact (q.pairing_le_logNorm _ _).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  · intro h
    refine q.logNorm_le fun y => ?_
    have hy : y = of N (R *ᵥ R⁻¹ *ᵥ y.vec) := by
      simp [mulVec_mulVec, mul_nonsing_inv R hdet]
    rw [hy, hRx]
    exact h _

end VectorNorm

namespace Matrix

open VectorNorm (lpNorm weightedEuclidean weightedL1 weightedLinfty)

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- **The ℓ∞ induced norm of a matrix is its largest absolute row sum**, `‖A‖∞ = maxᵢ ∑ⱼ |aᵢⱼ|`. -/
theorem linfty_opNorm_eq_sup' (M : Matrix n n ℝ) :
    ‖M‖ = Finset.univ.sup' Finset.univ_nonempty fun i => ∑ j, |M i j| := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ => ?_)
  · have h : ‖M‖₊ ≤ ⟨_, (Finset.le_sup' (fun i => ∑ j, |M i j|) (Finset.mem_univ
        (Classical.arbitrary n))).trans' (by positivity)⟩ := by
      rw [linfty_opNNNorm_def]
      refine Finset.sup_le fun i _ => ?_
      refine NNReal.coe_le_coe.1 ?_
      rw [NNReal.coe_sum]
      simp only [coe_nnNorm, Real.norm_eq_abs]
      exact Finset.le_sup' (fun i => ∑ j, |M i j|) (Finset.mem_univ i)
    exact NNReal.coe_le_coe.2 h
  · have h : ∑ j, ‖M i j‖₊ ≤ ‖M‖₊ := by
      rw [linfty_opNNNorm_def]
      exact Finset.le_sup (f := fun i => ∑ j, ‖M i j‖₊) (Finset.mem_univ i)
    have h' := NNReal.coe_le_coe.2 h
    simpa only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using h'

/-- **The ℓ∞ log norm of a matrix acting on `n → ℝ`**, `maxᵢ (aᵢᵢ + ∑_{j ≠ i} |aᵢⱼ|)`.  The sup norm
is the native norm of `n → ℝ`, so this is the form a Jacobian `LinearMap.toMatrix' (fderiv ℝ f x)`
meets; `logNorm_linfty` states it for the norm `lpNorm ℝ ∞`. -/
theorem logNorm_toCLM (A : Matrix n n ℝ) :
    μ A.toCLM =
      Finset.univ.sup' Finset.univ_nonempty
        fun i => A i i + ∑ j ∈ Finset.univ.erase i, |A i j| := by
  set c : n → ℝ := fun i => A i i + ∑ j ∈ Finset.univ.erase i, |A i j|
  set C := Finset.univ.sup' Finset.univ_nonempty c
  -- the `i`-th row sum of `I + h A` is `1 + h cᵢ` when `1 + h aᵢᵢ ≥ 0`
  have hrow (h : ℝ) (hh : 0 ≤ h) (i : n) (hi : 0 ≤ 1 + h * A i i) :
      ∑ j, |((1 : Matrix n n ℝ) + h • A) i j| = 1 + h * c i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul]
    rw [abs_of_nonneg hi, Finset.sum_congr rfl fun j hj => by
      rw [one_apply_ne (Finset.ne_of_mem_erase hj).symm, zero_add, abs_mul, abs_of_nonneg hh],
      ← Finset.mul_sum]
    ring
  -- so, for small `h > 0`, `‖I + h A‖∞ = 1 + h C`
  have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), h * ∑ i, |A i i| < 1 := nhdsWithin_le_nhds
    (((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).eventually (gt_mem_nhds one_pos))
  have hnorm : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ‖(1 : (n → ℝ) →L[ℝ] (n → ℝ)) + h • A.toCLM‖ =
        1 + h * C := by
    filter_upwards [self_mem_nhdsWithin, hsmall] with h (hh : 0 < h) hK
    have hi (i : n) : 0 ≤ 1 + h * A i i := by
      have := mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => abs_nonneg (A j j))
        (Finset.mem_univ i)) hh.le
      nlinarith [neg_abs_le (A i i)]
    rw [← linfty_opNorm_toMatrix]
    simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add,
      map_smul, Matrix.toCLM, LinearMap.coe_toContinuousLinearMap, LinearMap.toMatrix'_toLin']
    rw [show LinearMap.toMatrix' ((1 : (n → ℝ) →L[ℝ] (n → ℝ)) : (n → ℝ) →ₗ[ℝ] (n → ℝ)) = 1 from
      LinearMap.toMatrix'_id, linfty_opNorm_eq_sup']
    refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_) ?_
    · rw [hrow h hh.le i (hi i)]
      gcongr
      exact Finset.le_sup' c (Finset.mem_univ i)
    · obtain ⟨i, -, hiC⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty c
      rw [show C = c i from hiC, ← hrow h hh.le i (hi i)]
      exact Finset.le_sup' (fun i => ∑ j, |((1 : Matrix n n ℝ) + h • A) i j|) (Finset.mem_univ i)
  -- an affine function of `h` with slope `C`
  have hg : HasDerivWithinAt (fun h : ℝ => 1 + h * C) C (Ioi 0) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).mul_const C).const_add 1).hasDerivWithinAt.congr_deriv (one_mul C)
  exact (hg.congr_of_eventuallyEq hnorm (by simp)).derivWithin (uniqueDiffWithinAt_Ioi 0)

/-- **The ℓ∞ induced norm**, `‖A‖∞ = maxᵢ ∑ⱼ |aᵢⱼ|`: the largest row sum of `|A|`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 3.1. -/
@[blueprint "ctds:table:lognorms:opNorm-linfty"
  (title := "The $\\ell_\\infty$ induced norm")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$, the induced norm
    (\cref{def:vectorNorm-opNorm}) of $A$ in the $\ell_\infty$ norm
    (\cref{def:vectorNorm-lpNorm}) is the largest row sum of $|A|$:
    \[ \|A\|_\infty = \max_{i \in \{1, \dots, n\}} \sum_{j=1}^n |a_{ij}|. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Table~3.1. -/)
  (proof := /-- The identity of $\mathbb{R}^n$ is an isometry from $\mathbb{R}^n$ carrying the
    $\ell_\infty$ norm onto $\mathbb{R}^n$ with the sup norm, and carries $A$ to $A$, so the two
    induced norms agree (as in \cref{thm:vectorNorm-logNorm-lpNorm-top}).  In the sup norm the
    induced norm of $A$ is its largest absolute row sum, which the library already has for
    Mathlib's $\ell_\infty$ operator norm on matrices. -/)]
theorem opNorm_linfty (A : Matrix n n ℝ) :
    (lpNorm ℝ ∞).opNorm A = Finset.univ.sup' Finset.univ_nonempty fun i => ∑ j, |A i j| := by
  -- the identity is an isometry from `ℝⁿ` carrying the ℓ∞ norm onto `ℝⁿ` with the sup norm
  let e := (WithVectorNorm.continuousLinearEquiv (lpNorm ℝ ⊤ : VectorNorm ℝ (n → ℝ))).symm
  rw [VectorNorm.opNorm, ← opNorm_conj e fun x => (PiLp.norm_toLp x.vec).symm]
  change ‖A.toCLM‖ = _
  rw [← linfty_opNorm_toMatrix, Matrix.toCLM, LinearMap.coe_toContinuousLinearMap,
    LinearMap.toMatrix'_toLin', linfty_opNorm_eq_sup']

/-- **The ℓ∞ log norm**, `μ_∞(A) = maxᵢ (aᵢᵢ + ∑_{j ≠ i} |aᵢⱼ|)`. -/
@[blueprint "thm:logNorm-linfty"
  (title := "The $\\ell_\\infty$ log norm")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$, the log norm
    (\cref{def:vectorNorm-logNorm}) of $A$ in the $\ell_\infty$ norm
    (\cref{def:vectorNorm-lpNorm}) is
    \[ \mu_\infty(A) = \max_{i} \Bigl( a_{ii} + \sum_{j \ne i} |a_{ij}| \Bigr). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~1.0),
    Table 2.1. -/)
  (proof := /-- The $\ell_\infty$ log norm is the log norm on $\mathbb{R}^n$ with the sup norm
    (\cref{thm:vectorNorm-logNorm-lpNorm-top}).  The $\ell_\infty$ induced norm is the largest
    absolute row sum.  For $h > 0$ so small that $1 + h a_{ii} \ge 0$ for all $i$, the $i$-th row
    sum of $I + hA$ is $1 + h (a_{ii} + \sum_{j \ne i} |a_{ij}|)$, so
    $\|I + hA\|_\infty = 1 + h \max_i (a_{ii} + \sum_{j \ne i} |a_{ij}|)$, an affine function of
    $h$. -/)]
theorem logNorm_linfty (A : Matrix n n ℝ) :
    (lpNorm ℝ ∞).logNorm A = Finset.univ.sup' Finset.univ_nonempty
      fun i => A i i + ∑ j ∈ Finset.univ.erase i, |A i j| := by
  rw [VectorNorm.logNorm_lpNorm_top, logNorm_toCLM]

/-- **The ℓ¹ induced norm of a matrix is its largest absolute column sum**, `‖A‖₁ = ‖Aᵀ‖∞`. -/
@[blueprint "thm:l1-opNorm-eq-linfty-transpose"
  (title := "The $\\ell_1$ induced norm")
  (statement := /-- For $M \in \mathbb{R}^{n \times n}$, the induced norm
    (\cref{def:vectorNorm-opNorm}) of $M$ in the $\ell_1$ norm (\cref{def:vectorNorm-lpNorm}) is
    the largest absolute column sum, the $\ell_\infty$ induced norm of $M^\top$:
    \[ \|M\|_1 = \max_j \sum_i |m_{ij}| = \|M^\top\|_\infty. \] -/)
  (proof := /-- $\|M v\|_1 \le \sum_i \sum_j |m_{ij}| |v_j| \le \max_j (\sum_i |m_{ij}|) \|v\|_1$;
    conversely the $j$-th column sum is $\|M e_j\|_1 \le \|M\|_1 \|e_j\|_1$. -/)]
theorem l1_opNorm_eq_linfty_transpose (M : Matrix n n ℝ) :
    (lpNorm ℝ 1).opNorm M = ‖Mᵀ‖ := by
  -- the identity of `ℝⁿ` is an isometry onto Mathlib's ℓ¹ space, and carries `M` to `M`
  let e := WithVectorNorm.lpNormLinearIsometryEquiv ℝ (n := n) 1
  have he : (lpNorm ℝ 1).toContinuousLinearMap M = (e.symm : _ →L[ℝ] _) ∘L
      LinearMap.toContinuousLinearMap (toLpLin 1 1 M) ∘L (e : _ →L[ℝ] _) := by
    ext x
    simp [e, toLpLin_apply]
    rfl
  rw [VectorNorm.opNorm, he, ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv, linfty_opNorm_eq_sup']
  simp only [transpose_apply]
  set C := Finset.univ.sup' Finset.univ_nonempty fun j => ∑ i, |M i j|
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ ((Finset.le_sup'
    (fun j => ∑ i, |M i j|) (Finset.mem_univ (Classical.arbitrary n))).trans' (by positivity))
    fun v => ?_) (Finset.sup'_le _ _ fun j _ => ?_)
  · -- `‖M v‖₁ ≤ ∑ᵢ ∑ⱼ |mᵢⱼ| |vⱼ| = ∑ⱼ (∑ᵢ |mᵢⱼ|) |vⱼ| ≤ C ‖v‖₁`
    simp only [LinearMap.coe_toContinuousLinearMap', toLpLin_apply, PiLp.norm_eq_of_L1,
      Real.norm_eq_abs, mulVec, dotProduct]
    calc ∑ i, |∑ j, M i j * v j| ≤ ∑ i, ∑ j, |M i j| * |v j| :=
          Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun j _ => abs_mul _ _)
      _ = ∑ j, (∑ i, |M i j|) * |v j| := by rw [Finset.sum_comm]; simp [Finset.sum_mul]
      _ ≤ ∑ j, C * |v j| := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
          (Finset.le_sup' (fun j => ∑ i, |M i j|) (Finset.mem_univ j)) (abs_nonneg _)
      _ = C * ∑ j, |v j| := by rw [Finset.mul_sum]
  · -- the `j`-th column sum is `‖M eⱼ‖₁ ≤ ‖M‖₁ ‖eⱼ‖₁`
    have h := (LinearMap.toContinuousLinearMap (toLpLin 1 1 M)).le_opNorm (PiLp.single 1 j 1)
    simpa [toLpLin_apply, PiLp.norm_eq_of_L1, mulVec_single_one, Real.norm_eq_abs] using h

/-- **The ℓ¹ induced norm**, `‖A‖₁ = maxⱼ ∑ᵢ |aᵢⱼ|`: the largest column sum of `|A|`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 3.1. -/
@[blueprint "ctds:table:lognorms:opNorm-l1"
  (title := "The $\\ell_1$ induced norm as a column sum")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$, the induced norm
    (\cref{def:vectorNorm-opNorm}) of $A$ in the $\ell_1$ norm (\cref{def:vectorNorm-lpNorm}) is
    the largest column sum of $|A|$:
    \[ \|A\|_1 = \max_{j \in \{1, \dots, n\}} \sum_{i=1}^n |a_{ij}|. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Table~3.1. -/)
  (proof := /-- The $\ell_1$ induced norm of $A$ is the induced norm of $A^\top$ in the sup norm
    (\cref{thm:l1-opNorm-eq-linfty-transpose}), the largest absolute row sum of $A^\top$, which is
    the largest absolute column sum of $A$. -/)]
theorem opNorm_l1 (A : Matrix n n ℝ) :
    (lpNorm ℝ 1).opNorm A = Finset.univ.sup' Finset.univ_nonempty fun j => ∑ i, |A i j| := by
  rw [l1_opNorm_eq_linfty_transpose, linfty_opNorm_eq_sup']
  rfl

/-- **The ℓ¹ log norm**, `μ₁(A) = maxⱼ (aⱼⱼ + ∑_{i ≠ j} |aᵢⱼ|)`. -/
@[blueprint "thm:logNorm-l1"
  (title := "The $\\ell_1$ log norm")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$, the log norm
    (\cref{def:vectorNorm-logNorm}) of $A$ in the $\ell_1$ norm (\cref{def:vectorNorm-lpNorm}) is
    \[ \mu_1(A) = \max_{j} \Bigl( a_{jj} + \sum_{i \ne j} |a_{ij}| \Bigr) = \mu_\infty(A^\top). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~1.0),
    Table 2.1. -/)
  (proof := /-- The $\ell_1$ induced norm of a matrix is the $\ell_\infty$ induced norm of its
    transpose (\cref{thm:l1-opNorm-eq-linfty-transpose}).  So
    $\|I + hA\|_1 = \|I + hA^\top\|_\infty$ for every $h$, and
    $\mu_1(A) = \mu_\infty(A^\top)$ (\cref{thm:logNorm-linfty}). -/)]
theorem logNorm_l1 (A : Matrix n n ℝ) :
    (lpNorm ℝ 1).logNorm A =
      Finset.univ.sup' Finset.univ_nonempty
        fun j => A j j + ∑ i ∈ Finset.univ.erase j, |A i j| := by
  have h := logNorm_toCLM Aᵀ
  simp only [transpose_apply] at h
  rw [← h, VectorNorm.logNorm]
  unfold logNorm
  congr 1
  ext h
  -- `I + h A` acting on `ℝⁿ` carrying the ℓ¹ norm is the matrix `I + h A` as an operator
  rw [← map_smul, ← map_one (lpNorm ℝ 1).toContinuousLinearMap, ← map_add]
  change (lpNorm ℝ 1).opNorm _ = _
  rw [l1_opNorm_eq_linfty_transpose, ← linfty_opNorm_toMatrix]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add,
    map_smul, Matrix.toCLM, LinearMap.coe_toContinuousLinearMap, LinearMap.toMatrix'_toLin',
    transpose_add, transpose_smul, transpose_one]
  rw [show LinearMap.toMatrix' ((1 : (n → ℝ) →L[ℝ] (n → ℝ)) : (n → ℝ) →ₗ[ℝ] (n → ℝ)) = 1 from
    LinearMap.toMatrix'_id]

/-- **A negative ℓ∞ log norm is strict row diagonal dominance**: `μ_∞(A) < 0` iff every diagonal
entry of `A` is negative and `∑_{j ≠ i} |aᵢⱼ| < |aᵢᵢ|` for every row `i`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.3.2. -/
@[blueprint "ctds:table:lognorms:linfty-neg-iff"
  (title := "Negative $\\ell_\\infty$ log norm and row diagonal dominance")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$, the $\ell_\infty$ log norm
    (\cref{def:vectorNorm-logNorm}, \cref{def:vectorNorm-lpNorm}) satisfies
    $\mu_\infty(A) < 0$ if and only if each diagonal entry of $A$ is negative and $A$ is strictly
    row diagonally dominant, that is, $\sum_{j \ne i} |a_{ij}| < |a_{ii}|$ for each row $i$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.3.2. -/)
  (proof := /-- By \cref{thm:logNorm-linfty}, $\mu_\infty(A) < 0$ if and only if
    $a_{ii} + \sum_{j \ne i} |a_{ij}| < 0$ for each $i$.  As the sum is nonnegative, this forces
    $a_{ii} < 0$, so $|a_{ii}| = -a_{ii}$ and the inequality reads
    $\sum_{j \ne i} |a_{ij}| < |a_{ii}|$; conversely these two conditions give it back. -/)]
theorem logNorm_linfty_neg_iff (A : Matrix n n ℝ) :
    (lpNorm ℝ ∞).logNorm A < 0 ↔
      (∀ i, A i i < 0) ∧ ∀ i, ∑ j ∈ Finset.univ.erase i, |A i j| < |A i i| := by
  rw [logNorm_linfty, Finset.sup'_lt_iff]
  simp only [Finset.mem_univ, forall_const]
  constructor
  · intro h
    have hneg (i : n) : A i i < 0 := by
      linarith [h i, Finset.sum_nonneg fun j (_ : j ∈ Finset.univ.erase i) => abs_nonneg (A i j)]
    exact ⟨hneg, fun i => by linarith [h i, abs_of_neg (hneg i)]⟩
  · rintro ⟨hneg, hdom⟩ i
    linarith [hdom i, abs_of_neg (hneg i)]

/-- **A negative ℓ¹ log norm is strict column diagonal dominance**: `μ₁(A) < 0` iff every
diagonal entry of `A` is negative and `∑_{i ≠ j} |aᵢⱼ| < |aⱼⱼ|` for every column `j`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.3.2. -/
@[blueprint "ctds:table:lognorms:l1-neg-iff"
  (title := "Negative $\\ell_1$ log norm and column diagonal dominance")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$, the $\ell_1$ log norm
    (\cref{def:vectorNorm-logNorm}, \cref{def:vectorNorm-lpNorm}) satisfies $\mu_1(A) < 0$ if
    and only if each diagonal entry of $A$ is negative and $A$ is strictly column diagonally
    dominant, that is, $\sum_{i \ne j} |a_{ij}| < |a_{jj}|$ for each column $j$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.3.2. -/)
  (proof := /-- By \cref{thm:logNorm-l1} and \cref{thm:logNorm-linfty},
    $\mu_1(A) = \mu_\infty(A^\top)$, and the columns of $A$ are the rows of $A^\top$; apply
    \cref{ctds:table:lognorms:linfty-neg-iff} to $A^\top$. -/)]
theorem logNorm_l1_neg_iff (A : Matrix n n ℝ) :
    (lpNorm ℝ 1).logNorm A < 0 ↔
      (∀ j, A j j < 0) ∧ ∀ j, ∑ i ∈ Finset.univ.erase j, |A i j| < |A j j| := by
  -- `μ₁(A) = μ_∞(Aᵀ)`, and the columns of `A` are the rows of `Aᵀ`
  rw [show (lpNorm ℝ 1).logNorm A = (lpNorm ℝ ∞).logNorm Aᵀ by
    rw [logNorm_l1, logNorm_linfty]; rfl]
  exact logNorm_linfty_neg_iff Aᵀ

/-! ### Diagonally weighted ℓ¹ and ℓ∞ induced norms and log norms -/

omit [Nonempty n] in
/-- The inverse of a diagonal weight. -/
private lemma inv_diagonal_of_ne {d : n → ℝ} (hd : ∀ i, d i ≠ 0) :
    (diagonal d)⁻¹ = diagonal fun i => (d i)⁻¹ :=
  inv_eq_right_inv (by simp [diagonal_mul_diagonal, mul_inv_cancel₀ (hd _)])

/-- **The diagonally weighted ℓ¹ induced norm**, for `‖x‖_{1,[η]} = ∑ᵢ ηᵢ |xᵢ|`:
`‖A‖_{1,[η]} = maxⱼ ∑ᵢ (ηᵢ / ηⱼ) |aᵢⱼ|`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.3.2. -/
@[blueprint "ctds:eq:mu-1-R:opNorm"
  (title := "The diagonally weighted $\\ell_1$ induced norm")
  (statement := /-- For $\eta \in \mathbb{R}^n_{>0}$ and $A \in \mathbb{R}^{n \times n}$, the
    induced norm (\cref{def:vectorNorm-opNorm}) of $A$ in the diagonally weighted $\ell_1$ norm
    $\|x\|_{1,[\eta]} = \sum_i \eta_i |x_i|$ (\cref{def:vectorNorm-weightedL1}) is
    \[ \|A\|_{1,[\eta]} = \max_{j \in \{1, \dots, n\}} \sum_{i=1}^n
      \frac{\eta_i}{\eta_j} |a_{ij}|. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.3.2. -/)
  (proof := /-- $\|A\|_{1,[\eta]} = \|[\eta] A [\eta]^{-1}\|_1$
    (\cref{thm:vectorNorm-opNorm-weighted}), and $[\eta] A [\eta]^{-1}$ has entries
    $\eta_i a_{ij} / \eta_j$, whose absolute values are $(\eta_i / \eta_j) |a_{ij}|$; apply
    \cref{ctds:table:lognorms:opNorm-l1}. -/)]
theorem opNorm_l1_diagonal {η : n → ℝ} (hη : ∀ i, 0 < η i) (A : Matrix n n ℝ) :
    (weightedL1 hη).opNorm A = Finset.univ.sup' Finset.univ_nonempty
      fun j => ∑ i, η i / η j * |A i j| := by
  rw [VectorNorm.weightedL1, VectorNorm.opNorm_weighted,
    inv_diagonal_of_ne fun i => (hη i).ne', opNorm_l1]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_diagonal, diagonal_mul]
  rw [abs_mul, abs_mul, abs_of_pos (hη i), abs_inv, abs_of_pos (hη j)]
  ring

/-- **The diagonally weighted ℓ¹ log norm**, for `‖x‖_{1,[η]} = ∑ᵢ ηᵢ |xᵢ|`:
`μ_{1,[η]}(A) = maxⱼ (aⱼⱼ + ∑_{i ≠ j} |aᵢⱼ| ηᵢ / ηⱼ)`. -/
@[blueprint "thm:logNorm-l1-diagonal"
  (title := "The diagonally weighted $\\ell_1$ log norm")
  (statement := /-- For $\eta \in \mathbb{R}^n_{>0}$ and $A \in \mathbb{R}^{n \times n}$, the log
    norm (\cref{def:vectorNorm-logNorm}) of $A$ in the diagonally weighted $\ell_1$ norm
    $\|x\|_{1,[\eta]} = \sum_i \eta_i |x_i|$ (\cref{def:vectorNorm-weightedL1}) is
    \[ \mu_{1,[\eta]}(A) = \max_{j} \Bigl( a_{jj} + \sum_{i \ne j} |a_{ij}|
      \frac{\eta_i}{\eta_j} \Bigr). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~1.0),
    Section 2.4.3. -/)
  (proof := /-- $\mu_{1,[\eta]}(A) = \mu_1([\eta] A [\eta]^{-1})$
    (\cref{thm:vectorNorm-logNorm-weighted}), and $[\eta] A [\eta]^{-1}$ has entries
    $\eta_i a_{ij} / \eta_j$; apply \cref{thm:logNorm-l1}. -/)]
theorem logNorm_l1_diagonal {η : n → ℝ} (hη : ∀ i, 0 < η i) (A : Matrix n n ℝ) :
    (weightedL1 hη).logNorm A = Finset.univ.sup' Finset.univ_nonempty
      fun j => A j j + ∑ i ∈ Finset.univ.erase j, |A i j| * η i / η j := by
  rw [VectorNorm.weightedL1, VectorNorm.logNorm_weighted, inv_diagonal_of_ne fun i => (hη i).ne',
    logNorm_l1]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun j _ => ?_
  simp only [mul_diagonal, diagonal_mul]
  have hj := (hη j).ne'
  congr 1
  · field_simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [abs_mul, abs_mul, abs_of_pos (hη i), abs_inv, abs_of_pos (hη j)]
    ring

/-- **The diagonally weighted ℓ∞ induced norm**, for `‖x‖_{∞,[η]⁻¹} = maxᵢ |xᵢ| / ηᵢ`:
`‖A‖_{∞,[η]⁻¹} = maxᵢ ∑ⱼ (ηⱼ / ηᵢ) |aᵢⱼ|`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.3.2. -/
@[blueprint "ctds:eq:mu-inf-R:opNorm"
  (title := "The diagonally weighted $\\ell_\\infty$ induced norm")
  (statement := /-- For $\eta \in \mathbb{R}^n_{>0}$ and $A \in \mathbb{R}^{n \times n}$, the
    induced norm (\cref{def:vectorNorm-opNorm}) of $A$ in the diagonally weighted $\ell_\infty$
    norm $\|x\|_{\infty,[\eta]^{-1}} = \max_i |x_i| / \eta_i$
    (\cref{def:vectorNorm-weightedLinfty}) is
    \[ \|A\|_{\infty,[\eta]^{-1}} = \max_{i \in \{1, \dots, n\}} \sum_{j=1}^n
      \frac{\eta_j}{\eta_i} |a_{ij}|. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.3.2. -/)
  (proof := /-- $\|A\|_{\infty,[\eta]^{-1}} = \|[\eta]^{-1} A [\eta]\|_\infty$
    (\cref{thm:vectorNorm-opNorm-weighted}), and $[\eta]^{-1} A [\eta]$ has entries
    $a_{ij} \eta_j / \eta_i$, whose absolute values are $(\eta_j / \eta_i) |a_{ij}|$; apply
    \cref{ctds:table:lognorms:opNorm-linfty}. -/)]
theorem opNorm_linfty_diagonal {η : n → ℝ} (hη : ∀ i, 0 < η i) (A : Matrix n n ℝ) :
    (weightedLinfty hη).opNorm A = Finset.univ.sup' Finset.univ_nonempty
      fun i => ∑ j, η j / η i * |A i j| := by
  rw [VectorNorm.weightedLinfty, VectorNorm.opNorm_weighted,
    inv_diagonal_of_ne fun i => inv_ne_zero (hη i).ne', opNorm_linfty]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_diagonal, diagonal_mul, inv_inv]
  rw [abs_mul, abs_mul, abs_inv, abs_of_pos (hη i), abs_of_pos (hη j)]
  ring

/-- **The diagonally weighted ℓ∞ log norm**, for `‖x‖_{∞,[η]⁻¹} = maxᵢ |xᵢ| / ηᵢ`:
`μ_{∞,[η]⁻¹}(A) = maxᵢ (aᵢᵢ + ∑_{j ≠ i} |aᵢⱼ| ηⱼ / ηᵢ)`. -/
@[blueprint "thm:logNorm-linfty-diagonal"
  (title := "The diagonally weighted $\\ell_\\infty$ log norm")
  (statement := /-- For $\eta \in \mathbb{R}^n_{>0}$ and $A \in \mathbb{R}^{n \times n}$, the log
    norm (\cref{def:vectorNorm-logNorm}) of $A$ in the diagonally weighted $\ell_\infty$ norm
    $\|x\|_{\infty,[\eta]^{-1}} = \max_i |x_i| / \eta_i$ (\cref{def:vectorNorm-weightedLinfty}) is
    \[ \mu_{\infty,[\eta]^{-1}}(A) = \max_{i} \Bigl( a_{ii} + \sum_{j \ne i} |a_{ij}|
      \frac{\eta_j}{\eta_i} \Bigr). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~1.0),
    Section 2.4.3. -/)
  (proof := /-- $\mu_{\infty,[\eta]^{-1}}(A) = \mu_\infty([\eta]^{-1} A [\eta])$
    (\cref{thm:vectorNorm-logNorm-weighted}), and $[\eta]^{-1} A [\eta]$ has entries
    $a_{ij} \eta_j / \eta_i$; apply \cref{thm:logNorm-linfty}. -/)]
theorem logNorm_linfty_diagonal {η : n → ℝ} (hη : ∀ i, 0 < η i) (A : Matrix n n ℝ) :
    (weightedLinfty hη).logNorm A = Finset.univ.sup' Finset.univ_nonempty
      fun i => A i i + ∑ j ∈ Finset.univ.erase i, |A i j| * η j / η i := by
  rw [VectorNorm.weightedLinfty, VectorNorm.logNorm_weighted,
    inv_diagonal_of_ne fun i => inv_ne_zero (hη i).ne', logNorm_linfty]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ => ?_
  simp only [mul_diagonal, diagonal_mul, inv_inv]
  have hi := (hη i).ne'
  congr 1
  · field_simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [abs_mul, abs_mul, abs_inv, abs_of_pos (hη i), abs_of_pos (hη j)]
    ring

/-- The diagonally weighted ℓ∞ log norm of `A` is the diagonally weighted ℓ¹ log norm of `Aᵀ`,
`μ_{∞,[η]⁻¹}(A) = μ_{1,[η]}(Aᵀ)`: the rows of `A` are the columns of `Aᵀ`. -/
private lemma logNorm_linfty_diagonal_eq_l1_transpose {η : n → ℝ} (hη : ∀ i, 0 < η i)
    (A : Matrix n n ℝ) : (weightedLinfty hη).logNorm A = (weightedL1 hη).logNorm Aᵀ := by
  rw [logNorm_linfty_diagonal, logNorm_l1_diagonal]
  rfl

/-- **The diagonally weighted ℓ¹ log norm as a linear inequality**: for `η > 0`,
`μ_{1,[η]}(A) ≤ b` iff `ηᵀ |A|_M ≤ b ηᵀ`. -/
@[blueprint "thm:logNorm-l1-diagonal-le-iff"
  (title := "The diagonally weighted $\\ell_1$ log norm as a linear inequality")
  (statement := /-- For $\eta \in \mathbb{R}^n_{>0}$, the log norm
    (\cref{def:vectorNorm-logNorm}) in the diagonally weighted $\ell_1$ norm
    (\cref{def:vectorNorm-weightedL1}) satisfies $\mu_{1,[\eta]}(A) \le b$ if and only if
    $\eta^\top |A|_{\mathrm{M}} \le b \, \eta^\top$ entrywise, where the Metzler majorant
    $|A|_{\mathrm{M}}$ has entries $a_{ii}$ on the diagonal and $|a_{ij}|$ off it. -/)
  (proof := /-- Multiply the $j$-th term of \cref{thm:logNorm-l1-diagonal} by $\eta_j > 0$. -/)]
theorem logNorm_l1_diagonal_le_iff {η : n → ℝ} (hη : ∀ i, 0 < η i) (A : Matrix n n ℝ) (b : ℝ) :
    (weightedL1 hη).logNorm A ≤ b ↔ ∀ j, ∑ i, η i * metzlerMajorant A i j ≤ b * η j := by
  rw [logNorm_l1_diagonal hη, Finset.sup'_le_iff]
  refine forall_congr' fun j => ?_
  have hsum : ∑ i, η i * metzlerMajorant A i j =
      η j * (A j j + ∑ i ∈ Finset.univ.erase j, |A i j| * η i / η j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), mul_add, Finset.mul_sum]
    congr 1
    · simp [metzlerMajorant]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have := (hη j).ne'
      simp only [metzlerMajorant, ite_eq_right (Finset.ne_of_mem_erase hi)]
      field_simp
  simp only [Finset.mem_univ, true_implies, hsum]
  rw [mul_comm b, mul_le_mul_iff_right₀ (hη j)]

/-- **The diagonally weighted ℓ∞ log norm as a linear inequality**: for `η > 0`,
`μ_{∞,[η]⁻¹}(A) ≤ b` iff `|A|_M η ≤ b η`. -/
@[blueprint "thm:logNorm-linfty-diagonal-le-iff"
  (title := "The diagonally weighted $\\ell_\\infty$ log norm as a linear inequality")
  (statement := /-- For $\eta \in \mathbb{R}^n_{>0}$, the log norm
    (\cref{def:vectorNorm-logNorm}) in the diagonally weighted $\ell_\infty$ norm
    (\cref{def:vectorNorm-weightedLinfty}) satisfies $\mu_{\infty,[\eta]^{-1}}(A) \le b$ if and
    only if $|A|_{\mathrm{M}} \, \eta \le b \, \eta$ entrywise. -/)
  (proof := /-- The rows of $A$ are the columns of $A^\top$, so
    $\mu_{\infty,[\eta]^{-1}}(A) = \mu_{1,[\eta]}(A^\top)$ by \cref{thm:logNorm-linfty-diagonal}
    and \cref{thm:logNorm-l1-diagonal}, and $|A^\top|_{\mathrm{M}} = |A|_{\mathrm{M}}^\top$; apply
    \cref{thm:logNorm-l1-diagonal-le-iff} to $A^\top$. -/)]
theorem logNorm_linfty_diagonal_le_iff {η : n → ℝ} (hη : ∀ i, 0 < η i) (A : Matrix n n ℝ)
    (b : ℝ) :
    (weightedLinfty hη).logNorm A ≤ b ↔ ∀ i, ∑ j, metzlerMajorant A i j * η j ≤ b * η i := by
  rw [logNorm_linfty_diagonal_eq_l1_transpose, logNorm_l1_diagonal_le_iff]
  -- `|Aᵀ|_M = |A|_Mᵀ`
  have hT (i j : n) : metzlerMajorant Aᵀ j i = metzlerMajorant A i j := by
    by_cases hij : i = j
    · subst hij; rfl
    · simp [metzlerMajorant, hij, Ne.symm hij]
  simp only [hT, mul_comm (η _)]

/-! ### Induced norms through `|A|`, log norms through the Metzler majorant

`|A|` is the entrywise absolute value `A.map fun a => |a|`. -/

omit [Nonempty n] in
/-- The entries of the row vector `ηᵀ M [η]⁻¹`. -/
private lemma vecMul_mul_inv_diagonal_apply {η : n → ℝ} (hη : ∀ i, 0 < η i) (M : Matrix n n ℝ)
    (j : n) : (η ᵥ* (M * (diagonal η)⁻¹)) j = ∑ i, η i * M i j / η j := by
  simp only [inv_diagonal_of_ne fun i => (hη i).ne', vecMul, dotProduct, mul_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [Nonempty n] in
/-- The entries of the vector `[η]⁻¹ M x`. -/
private lemma inv_diagonal_mul_mulVec_apply {η : n → ℝ} (hη : ∀ i, 0 < η i) (M : Matrix n n ℝ)
    (x : n → ℝ) (i : n) : (((diagonal η)⁻¹ * M) *ᵥ x) i = (∑ j, M i j * x j) / η i := by
  simp only [inv_diagonal_of_ne fun i => (hη i).ne', mulVec, dotProduct, diagonal_mul,
    Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The diagonally weighted ℓ¹ induced norm sees only `|A|`**: `‖A‖_{1,[η]} = ‖|A|‖_{1,[η]}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (3.20a). -/
@[blueprint "ctds:eq:nonnegative-majorant:a:abs"
  (title := "The diagonally weighted $\\ell_1$ induced norm of $|A|$")
  (statement := /-- For $\eta \in \mathbb{R}^n_{>0}$ and $A \in \mathbb{R}^{n \times n}$, the
    induced norm (\cref{def:vectorNorm-opNorm}) in the diagonally weighted $\ell_1$ norm
    (\cref{def:vectorNorm-weightedL1}) satisfies $\|A\|_{1,[\eta]} = \||A|\|_{1,[\eta]}$, where
    $|A|$ is the entrywise absolute value of $A$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(3.20a). -/)
  (proof := /-- Both sides are given by \cref{ctds:eq:mu-1-R:opNorm}, which involves $A$ only
    through $|a_{ij}| = ||a_{ij}||$. -/)]
theorem opNorm_l1_diagonal_eq_opNorm_map_abs {η : n → ℝ} (hη : ∀ i, 0 < η i)
    (A : Matrix n n ℝ) :
    (weightedL1 hη).opNorm A = (weightedL1 hη).opNorm (A.map fun a => |a|) := by
  simp_rw [opNorm_l1_diagonal hη, map_apply, abs_abs]

/-- **The diagonally weighted ℓ¹ induced norm as the largest entry of a row vector**:
`‖A‖_{1,[η]} = max (ηᵀ |A| [η]⁻¹)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (3.20a). -/
@[blueprint "ctds:eq:nonnegative-majorant:a:max"
  (title := "The diagonally weighted $\\ell_1$ induced norm through $|A|$")
  (statement := /-- For $\eta \in \mathbb{R}^n_{>0}$ and $A \in \mathbb{R}^{n \times n}$, the
    induced norm (\cref{def:vectorNorm-opNorm}) in the diagonally weighted $\ell_1$ norm
    (\cref{def:vectorNorm-weightedL1}) is the largest entry of the row vector
    $\eta^\top |A| [\eta]^{-1}$:
    \[ \|A\|_{1,[\eta]} = \max\bigl( \eta^\top |A| [\eta]^{-1} \bigr). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(3.20a). -/)
  (proof := /-- The $j$-th entry of $\eta^\top |A| [\eta]^{-1}$ is
    $\sum_i \eta_i |a_{ij}| / \eta_j$; apply \cref{ctds:eq:mu-1-R:opNorm}. -/)]
theorem opNorm_l1_diagonal_eq_sup'_vecMul {η : n → ℝ} (hη : ∀ i, 0 < η i)
    (A : Matrix n n ℝ) :
    (weightedL1 hη).opNorm A = Finset.univ.sup' Finset.univ_nonempty
      (η ᵥ* (A.map (fun a => |a|) * (diagonal η)⁻¹)) := by
  rw [opNorm_l1_diagonal hη]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun j _ => ?_
  rw [vecMul_mul_inv_diagonal_apply hη]
  exact Finset.sum_congr rfl fun i _ => by rw [map_apply]; ring

/-- **The diagonally weighted ℓ∞ induced norm sees only `|A|`**:
`‖A‖_{∞,[η]⁻¹} = ‖|A|‖_{∞,[η]⁻¹}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (3.20b). -/
@[blueprint "ctds:eq:nonnegative-majorant:b:abs"
  (title := "The diagonally weighted $\\ell_\\infty$ induced norm of $|A|$")
  (statement := /-- For $\eta \in \mathbb{R}^n_{>0}$ and $A \in \mathbb{R}^{n \times n}$, the
    induced norm (\cref{def:vectorNorm-opNorm}) in the diagonally weighted $\ell_\infty$ norm
    (\cref{def:vectorNorm-weightedLinfty}) satisfies
    $\|A\|_{\infty,[\eta]^{-1}} = \||A|\|_{\infty,[\eta]^{-1}}$, where $|A|$ is the entrywise
    absolute value of $A$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(3.20b). -/)
  (proof := /-- Both sides are given by \cref{ctds:eq:mu-inf-R:opNorm}, which involves $A$ only
    through $|a_{ij}| = ||a_{ij}||$. -/)]
theorem opNorm_linfty_diagonal_eq_opNorm_map_abs {η : n → ℝ} (hη : ∀ i, 0 < η i)
    (A : Matrix n n ℝ) :
    (weightedLinfty hη).opNorm A = (weightedLinfty hη).opNorm (A.map fun a => |a|) := by
  simp_rw [opNorm_linfty_diagonal hη, map_apply, abs_abs]

/-- **The diagonally weighted ℓ∞ induced norm as the largest entry of a vector**:
`‖A‖_{∞,[η]⁻¹} = max ([η]⁻¹ |A| η)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (3.20b). -/
@[blueprint "ctds:eq:nonnegative-majorant:b:max"
  (title := "The diagonally weighted $\\ell_\\infty$ induced norm through $|A|$")
  (statement := /-- For $\eta \in \mathbb{R}^n_{>0}$ and $A \in \mathbb{R}^{n \times n}$, the
    induced norm (\cref{def:vectorNorm-opNorm}) in the diagonally weighted $\ell_\infty$ norm
    (\cref{def:vectorNorm-weightedLinfty}) is the largest entry of the vector
    $[\eta]^{-1} |A| \eta$:
    \[ \|A\|_{\infty,[\eta]^{-1}} = \max\bigl( [\eta]^{-1} |A| \eta \bigr). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(3.20b). -/)
  (proof := /-- The $i$-th entry of $[\eta]^{-1} |A| \eta$ is $\sum_j |a_{ij}| \eta_j / \eta_i$;
    apply \cref{ctds:eq:mu-inf-R:opNorm}. -/)]
theorem opNorm_linfty_diagonal_eq_sup'_mulVec {η : n → ℝ} (hη : ∀ i, 0 < η i)
    (A : Matrix n n ℝ) :
    (weightedLinfty hη).opNorm A = Finset.univ.sup' Finset.univ_nonempty
      (((diagonal η)⁻¹ * A.map (fun a => |a|)) *ᵥ η) := by
  rw [opNorm_linfty_diagonal hη]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ => ?_
  rw [inv_diagonal_mul_mulVec_apply hη, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by rw [map_apply]; ring

/-- **The diagonally weighted ℓ¹ log norm sees only the Metzler majorant**:
`μ_{1,[η]}(A) = μ_{1,[η]}(|A|_M)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (3.21a). -/
@[blueprint "ctds:eq:Metzler-majorant:a:majorant"
  (title := "The diagonally weighted $\\ell_1$ log norm of the Metzler majorant")
  (statement := /-- For $\eta \in \mathbb{R}^n_{>0}$ and $A \in \mathbb{R}^{n \times n}$, the log
    norm (\cref{def:vectorNorm-logNorm}) in the diagonally weighted $\ell_1$ norm
    (\cref{def:vectorNorm-weightedL1}) satisfies
    $\mu_{1,[\eta]}(A) = \mu_{1,[\eta]}(|A|_{\mathrm{M}})$, where $|A|_{\mathrm{M}}$ is the
    Metzler majorant (\cref{def:metzlerMajorant}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(3.21a). -/)
  (proof := /-- Both sides are given by \cref{thm:logNorm-l1-diagonal}, which involves $A$ only
    through its diagonal and the absolute values of its off-diagonal entries; the Metzler majorant
    has the same diagonal and the same absolute values off the diagonal. -/)]
theorem logNorm_l1_diagonal_eq_logNorm_metzlerMajorant {η : n → ℝ} (hη : ∀ i, 0 < η i)
    (A : Matrix n n ℝ) :
    (weightedL1 hη).logNorm A = (weightedL1 hη).logNorm (metzlerMajorant A) := by
  rw [logNorm_l1_diagonal hη, logNorm_l1_diagonal hη]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun j _ => ?_
  congr 1
  · simp [metzlerMajorant]
  · exact Finset.sum_congr rfl fun i hi => by
      simp [metzlerMajorant, Finset.ne_of_mem_erase hi]

/-- **The diagonally weighted ℓ¹ log norm as the largest entry of a row vector**:
`μ_{1,[η]}(A) = max (ηᵀ |A|_M [η]⁻¹)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (3.21a). -/
@[blueprint "ctds:eq:Metzler-majorant:a:max"
  (title := "The diagonally weighted $\\ell_1$ log norm through the Metzler majorant")
  (statement := /-- For $\eta \in \mathbb{R}^n_{>0}$ and $A \in \mathbb{R}^{n \times n}$, the log
    norm (\cref{def:vectorNorm-logNorm}) in the diagonally weighted $\ell_1$ norm
    (\cref{def:vectorNorm-weightedL1}) is the largest entry of the row vector
    $\eta^\top |A|_{\mathrm{M}} [\eta]^{-1}$, with the Metzler majorant
    (\cref{def:metzlerMajorant}):
    \[ \mu_{1,[\eta]}(A) = \max\bigl( \eta^\top |A|_{\mathrm{M}} [\eta]^{-1} \bigr). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(3.21a). -/)
  (proof := /-- The $j$-th entry of $\eta^\top |A|_{\mathrm{M}} [\eta]^{-1}$ is
    $a_{jj} + \sum_{i \ne j} \eta_i |a_{ij}| / \eta_j$; apply \cref{thm:logNorm-l1-diagonal}. -/)]
theorem logNorm_l1_diagonal_eq_sup'_vecMul {η : n → ℝ} (hη : ∀ i, 0 < η i)
    (A : Matrix n n ℝ) :
    (weightedL1 hη).logNorm A = Finset.univ.sup' Finset.univ_nonempty
      (η ᵥ* (metzlerMajorant A * (diagonal η)⁻¹)) := by
  rw [logNorm_l1_diagonal hη]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun j _ => ?_
  rw [vecMul_mul_inv_diagonal_apply hη, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  congr 1
  · simp [metzlerMajorant, (hη j).ne']
  · exact Finset.sum_congr rfl fun i hi => by
      simp only [metzlerMajorant, Finset.ne_of_mem_erase hi, ↓reduceIte]; ring

/-- **The diagonally weighted ℓ∞ log norm sees only the Metzler majorant**:
`μ_{∞,[η]⁻¹}(A) = μ_{∞,[η]⁻¹}(|A|_M)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (3.21b). -/
@[blueprint "ctds:eq:Metzler-majorant:b:majorant"
  (title := "The diagonally weighted $\\ell_\\infty$ log norm of the Metzler majorant")
  (statement := /-- For $\eta \in \mathbb{R}^n_{>0}$ and $A \in \mathbb{R}^{n \times n}$, the log
    norm (\cref{def:vectorNorm-logNorm}) in the diagonally weighted $\ell_\infty$ norm
    (\cref{def:vectorNorm-weightedLinfty}) satisfies $\mu_{\infty,[\eta]^{-1}}(A) =
    \mu_{\infty,[\eta]^{-1}}(|A|_{\mathrm{M}})$, where $|A|_{\mathrm{M}}$ is the Metzler majorant
    (\cref{def:metzlerMajorant}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(3.21b). -/)
  (proof := /-- Both sides are given by \cref{thm:logNorm-linfty-diagonal}, which involves $A$
    only through its diagonal and the absolute values of its off-diagonal entries; the Metzler
    majorant has the same diagonal and the same absolute values off the diagonal. -/)]
theorem logNorm_linfty_diagonal_eq_logNorm_metzlerMajorant {η : n → ℝ} (hη : ∀ i, 0 < η i)
    (A : Matrix n n ℝ) :
    (weightedLinfty hη).logNorm A = (weightedLinfty hη).logNorm (metzlerMajorant A) := by
  rw [logNorm_linfty_diagonal hη, logNorm_linfty_diagonal hη]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ => ?_
  congr 1
  · simp [metzlerMajorant]
  · exact Finset.sum_congr rfl fun j hj => by
      simp [metzlerMajorant, (Finset.ne_of_mem_erase hj).symm]

/-- **The diagonally weighted ℓ∞ log norm as the largest entry of a vector**:
`μ_{∞,[η]⁻¹}(A) = max ([η]⁻¹ |A|_M η)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (3.21b). -/
@[blueprint "ctds:eq:Metzler-majorant:b:max"
  (title := "The diagonally weighted $\\ell_\\infty$ log norm through the Metzler majorant")
  (statement := /-- For $\eta \in \mathbb{R}^n_{>0}$ and $A \in \mathbb{R}^{n \times n}$, the log
    norm (\cref{def:vectorNorm-logNorm}) in the diagonally weighted $\ell_\infty$ norm
    (\cref{def:vectorNorm-weightedLinfty}) is the largest entry of the vector
    $[\eta]^{-1} |A|_{\mathrm{M}} \eta$, with the Metzler majorant
    (\cref{def:metzlerMajorant}):
    \[ \mu_{\infty,[\eta]^{-1}}(A) = \max\bigl( [\eta]^{-1} |A|_{\mathrm{M}} \eta
      \bigr). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(3.21b). -/)
  (proof := /-- The $i$-th entry of $[\eta]^{-1} |A|_{\mathrm{M}} \eta$ is
    $a_{ii} + \sum_{j \ne i} |a_{ij}| \eta_j / \eta_i$; apply
    \cref{thm:logNorm-linfty-diagonal}. -/)]
theorem logNorm_linfty_diagonal_eq_sup'_mulVec {η : n → ℝ} (hη : ∀ i, 0 < η i)
    (A : Matrix n n ℝ) :
    (weightedLinfty hη).logNorm A = Finset.univ.sup' Finset.univ_nonempty
      (((diagonal η)⁻¹ * metzlerMajorant A) *ᵥ η) := by
  rw [logNorm_linfty_diagonal hη]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ => ?_
  rw [inv_diagonal_mul_mulVec_apply hη, Finset.sum_div,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp [metzlerMajorant, (hη i).ne']
  · exact Finset.sum_congr rfl fun j hj => by
      simp [metzlerMajorant, (Finset.ne_of_mem_erase hj).symm]

/-- **The sublevel sets of the diagonally weighted ℓ¹ log norm are convex in the weight**: the set
of `η > 0` with `μ_{1,[η]}(A) ≤ b` is cut out by linear inequalities.  This is the
quasiconvexity of `η ↦ μ_{1,[η]}(A)` on `η > 0`. -/
@[blueprint "thm:convex-setOf-logNorm-weightedL1-le"
  (title := "Convex sublevel sets of the diagonally weighted $\\ell_1$ log norm")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$ and $b \in \mathbb{R}$, the set of
    $\eta \in \mathbb{R}^n_{>0}$ whose diagonally weighted $\ell_1$ log norm
    (\cref{def:vectorNorm-weightedL1}, \cref{def:vectorNorm-logNorm}) satisfies
    $\mu_{1,[\eta]}(A) \le b$ is convex. -/)
  (proof := /-- By \cref{thm:logNorm-l1-diagonal-le-iff} the set is cut out by the linear
    inequalities $\eta^\top |A|_{\mathrm{M}} \le b \, \eta^\top$ within the convex cone
    $\eta > 0$. -/)]
theorem convex_setOf_logNorm_weightedL1_le (A : Matrix n n ℝ) (b : ℝ) :
    Convex ℝ {η : n → ℝ | ∃ hη : ∀ i, 0 < η i, (weightedL1 hη).logNorm A ≤ b} := by
  rintro η ⟨hη, hηb⟩ ζ ⟨hζ, hζb⟩ a c ha hc hac
  -- the positive orthant is convex
  have hpos (i : n) : 0 < (a • η + c • ζ) i :=
    (convex_pi fun i _ => convex_Ioi (0 : ℝ)) (fun i _ => hη i) (fun i _ => hζ i) ha hc hac i
      (mem_univ i)
  refine ⟨hpos, (logNorm_l1_diagonal_le_iff hpos A b).2 fun j => ?_⟩
  have h₁ := (logNorm_l1_diagonal_le_iff hη A b).1 hηb j
  have h₂ := (logNorm_l1_diagonal_le_iff hζ A b).1 hζb j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum]
  nlinarith

/-- **The sublevel sets of the diagonally weighted ℓ∞ log norm are convex in the weight**: the set
of `η > 0` with `μ_{∞,[η]⁻¹}(A) ≤ b` is cut out by linear inequalities.  This is the
quasiconvexity of `η ↦ μ_{∞,[η]⁻¹}(A)` on `η > 0`. -/
@[blueprint "thm:convex-setOf-logNorm-weightedLinfty-le"
  (title := "Convex sublevel sets of the diagonally weighted $\\ell_\\infty$ log norm")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$ and $b \in \mathbb{R}$, the set of
    $\eta \in \mathbb{R}^n_{>0}$ whose diagonally weighted $\ell_\infty$ log norm
    (\cref{def:vectorNorm-weightedLinfty}, \cref{def:vectorNorm-logNorm}) satisfies
    $\mu_{\infty,[\eta]^{-1}}(A) \le b$ is convex. -/)
  (proof := /-- As $\mu_{\infty,[\eta]^{-1}}(A) = \mu_{1,[\eta]}(A^\top)$ (the rows of $A$ are
    the columns of $A^\top$; \cref{thm:logNorm-linfty-diagonal}, \cref{thm:logNorm-l1-diagonal}),
    this is \cref{thm:convex-setOf-logNorm-weightedL1-le} for $A^\top$. -/)]
theorem convex_setOf_logNorm_weightedLinfty_le (A : Matrix n n ℝ) (b : ℝ) :
    Convex ℝ {η : n → ℝ | ∃ hη : ∀ i, 0 < η i, (weightedLinfty hη).logNorm A ≤ b} := by
  simpa only [logNorm_linfty_diagonal_eq_l1_transpose] using
    convex_setOf_logNorm_weightedL1_le Aᵀ b

/-! ### Quadratic equalities for the diagonally weighted ℓ¹ and ℓ∞ log norms -/

omit [DecidableEq n] in
/-- If `m` is the least `b` with `sⱼ ≤ b ηⱼ` for all `j`, where `η > 0`, then one of these bounds
is tight at `b = m`. -/
private lemma exists_eq_mul_of_le_iff {η s : n → ℝ} (hη : ∀ i, 0 < η i) {m : ℝ}
    (h : ∀ b, m ≤ b ↔ ∀ j, s j ≤ b * η j) : ∃ j, s j = m * η j := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun j => s j / η j
  refine ⟨j, le_antisymm ((h m).1 le_rfl j) ((le_div_iff₀ (hη j)).1 ?_)⟩
  exact (h _).2 fun i =>
    (div_le_iff₀ (hη i)).1 (hj ▸ Finset.le_sup' (fun j => s j / η j) (Finset.mem_univ i))

/-- **The diagonally weighted ℓ¹ log norm as a supremum over the unit sphere**:
`μ_{1,[η]}(A) = sup {sign(x)ᵀ [η] A x : ‖x‖_{1,[η]} = 1}`, with `sign` acting entrywise.  The
supremum is in general not attained, since `sign 0 = 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.9,
equation (3.31a). -/
@[blueprint "ctds:eq:ell1:quadratic-form"
  (title := "The diagonally weighted $\\ell_1$ log norm as a supremum over the unit sphere")
  (statement := /-- For $\eta \in \mathbb{R}^n_{>0}$ and $A \in \mathbb{R}^{n \times n}$, the log
    norm (\cref{def:vectorNorm-logNorm}) of $A$ in the diagonally weighted $\ell_1$ norm
    (\cref{def:vectorNorm-weightedL1}) is
    \[ \mu_{1,[\eta]}(A) = \sup\bigl\{ \operatorname{sign}(x)^\top [\eta] A x :
      x \in \mathbb{R}^n,\ \|x\|_{1,[\eta]} = 1 \bigr\}, \]
    where $\operatorname{sign}$ acts entrywise.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~3.9,
    equation~(3.31a). -/)
  (proof := /-- Upper bound: if $\|x\|_{1,[\eta]} = 1$, then, collecting the terms in $x_j$ and
    using $\operatorname{sign}(x_j) x_j = |x_j|$ and $\operatorname{sign}(x_i) x_j \le |x_j|$,
    \[ \operatorname{sign}(x)^\top [\eta] A x \le \sum_j \Bigl( a_{jj} + \sum_{i \ne j}
      \frac{\eta_i}{\eta_j} |a_{ij}| \Bigr) \eta_j |x_j| \le \mu_{1,[\eta]}(A), \]
    by \cref{thm:logNorm-l1-diagonal} and $\sum_j \eta_j |x_j| = 1$.  Approximation: let $j^\star$
    attain the maximum in \cref{thm:logNorm-l1-diagonal}, choose $s_i \in \{-1, 1\}$ with
    $s_i a_{i j^\star} = |a_{i j^\star}|$ for $i \ne j^\star$, and set
    $v^\varepsilon_{j^\star} = 1$, $v^\varepsilon_i = \varepsilon s_i$ otherwise.  For
    $x^\varepsilon = v^\varepsilon / \|v^\varepsilon\|_{1,[\eta]}$,
    $\operatorname{sign}(x^\varepsilon)^\top [\eta] A x^\varepsilon$ tends to
    $a_{j^\star j^\star} + \sum_{i \ne j^\star} (\eta_i / \eta_{j^\star}) |a_{i j^\star}| =
    \mu_{1,[\eta]}(A)$ as $\varepsilon \to 0^+$. -/)]
theorem logNorm_l1_diagonal_isLUB_sign {η : n → ℝ} (hη : ∀ i, 0 < η i) (A : Matrix n n ℝ) :
    IsLUB ((fun x => (fun i => (SignType.sign (x i) : ℝ)) ⬝ᵥ ((diagonal η * A) *ᵥ x)) ''
      {x | weightedL1 hη x = 1}) ((weightedL1 hη).logNorm A) := by
  set m := (weightedL1 hη).logNorm A
  set f := fun x : n → ℝ => (fun i => (SignType.sign (x i) : ℝ)) ⬝ᵥ ((diagonal η * A) *ᵥ x)
  refine ⟨?_, fun c hc => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_ofPred_eq, VectorNorm.weightedL1_apply] at hx
    have hm := (logNorm_l1_diagonal_le_iff hη A m).1 le_rfl
    calc f x = ∑ j, ∑ i, SignType.sign (x i) * (η i * (A i j * x j)) := by
          simp only [f, dotProduct, mulVec, diagonal_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
      _ ≤ ∑ j, (∑ i, η i * metzlerMajorant A i j) * |x j| := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hij : i = j
          · subst hij
            rw [show (SignType.sign (x i) : ℝ) * (η i * (A i i * x i)) =
              η i * A i i * (SignType.sign (x i) * x i) by ring, sign_mul_self]
            simp [metzlerMajorant]
          · simp only [metzlerMajorant, hij, ite_false]
            have hy := le_abs_self (η i * (A i j * x j))
            have hy' := neg_abs_le (η i * (A i j * x j))
            rw [abs_mul, abs_mul, abs_of_pos (hη i)] at hy hy'
            cases SignType.sign (x i) <;> simp <;> linarith
      _ ≤ ∑ j, m * η j * |x j| := by gcongr with j; exact hm j
      _ = m := by simp only [mul_assoc, ← Finset.mul_sum, hx, mul_one]
  · obtain ⟨j, hj⟩ := exists_eq_mul_of_le_iff hη (logNorm_l1_diagonal_le_iff hη A)
    -- signs with `sᵢ aᵢⱼ = (|A|_M)ᵢⱼ`, and the direction `w` off the coordinate `j`
    set s : n → ℝ := fun i => if i = j ∨ 0 ≤ A i j then 1 else -1
    set w : n → ℝ := fun i => if i = j then 0 else s i
    set C := s ⬝ᵥ ((diagonal η * A) *ᵥ w)
    -- for `v = eⱼ + ε w`, `ε > 0`: `sign v = s`, so `f v = m ηⱼ + ε C` and `‖v‖ = ηⱼ + ε ‖w‖`
    have hle (ε : ℝ) (hε : 0 < ε) : m * η j + ε * C ≤ c * (η j + ε * weightedL1 hη w) := by
      set v := Pi.single j 1 + ε • w
      have hsign : (fun i => (SignType.sign (v i) : ℝ)) = s := by
        ext i
        by_cases hij : i = j
        · subst hij; simp [v, w, s]
        · by_cases hA : 0 ≤ A i j <;>
            simp [v, w, s, hij, hA, sign_pos hε, sign_neg (neg_lt_zero.2 hε)]
      have hfv : f v = m * η j + ε * C := by
        simp only [f, hsign, v, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul,
          smul_eq_mul, C, mulVec_single_one]
        congr 1
        refine (Finset.sum_congr rfl fun i _ => ?_).trans hj
        by_cases hij : i = j
        · subst hij; simp [s, metzlerMajorant]
        by_cases hA : 0 ≤ A i j
        · simp [s, metzlerMajorant, hij, hA, abs_of_nonneg hA]
        · simp [s, metzlerMajorant, hij, hA, abs_of_neg (not_le.1 hA)]
      have hnv : weightedL1 hη v = η j + ε * weightedL1 hη w := by
        simp only [VectorNorm.weightedL1_apply, Finset.mul_sum]
        rw [show η j = ∑ i, Pi.single j (η j) i by simp, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hij : i = j
        · subst hij; simp [v, w]
        · simp [v, w, hij, abs_mul, abs_of_pos hε]; ring
      have hv : 0 < weightedL1 hη v :=
        hnv ▸ add_pos_of_pos_of_nonneg (hη j) (mul_nonneg hε.le (apply_nonneg _ _))
      have hcv := hc ⟨(weightedL1 hη v)⁻¹ • v, by
        rw [mem_ofPred_eq, map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hv,
          inv_mul_cancel₀ hv.ne'], rfl⟩
      have hf : f ((weightedL1 hη v)⁻¹ • v) = (weightedL1 hη v)⁻¹ * f v := by
        simp only [f, Pi.smul_apply, smul_eq_mul, sign_mul, sign_pos (inv_pos.2 hv),
          one_mul, mulVec_smul, dotProduct_smul]
      rw [hf, inv_mul_le_iff₀ hv, hfv, hnv] at hcv
      linarith
    have hmc : m * η j ≤ c * η j := by
      have hcont : Continuous fun ε => c * (η j + ε * weightedL1 hη w) - (m * η j + ε * C) := by
        fun_prop
      simpa using ge_of_tendsto ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun ε (hε : ε ∈ Ioi 0) => sub_nonneg.2 (hle ε hε))
    exact le_of_mul_le_mul_right hmc (hη j)

/-- **The diagonally weighted ℓ¹ log norm as the least solution of a linear inequality**:
`μ_{1,[η]}(A) = min {b : ηᵀ |A|_M ≤ b ηᵀ}`, with `|A|_M` the Metzler majorant.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.9,
equation (3.31b). -/
@[blueprint "ctds:eq:ell1:LP-formula"
  (title := "The diagonally weighted $\\ell_1$ log norm as a least bound")
  (statement := /-- For $\eta \in \mathbb{R}^n_{>0}$ and $A \in \mathbb{R}^{n \times n}$, the log
    norm (\cref{def:vectorNorm-logNorm}) of $A$ in the diagonally weighted $\ell_1$ norm
    (\cref{def:vectorNorm-weightedL1}) is
    \[ \mu_{1,[\eta]}(A) = \min\bigl\{ b \in \mathbb{R} :
      \eta^\top |A|_{\mathrm{M}} \le b \, \eta^\top \bigr\}, \]
    with the Metzler majorant $|A|_{\mathrm{M}}$ (\cref{def:metzlerMajorant}) and the inequality
    entrywise.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~3.9,
    equation~(3.31b). -/)
  (proof := /-- By \cref{thm:logNorm-l1-diagonal-le-iff}, $b$ satisfies
    $\eta^\top |A|_{\mathrm{M}} \le b \, \eta^\top$ if and only if $\mu_{1,[\eta]}(A) \le b$; so
    $\mu_{1,[\eta]}(A)$ satisfies it and is below every $b$ that does. -/)]
theorem logNorm_l1_diagonal_isLeast {η : n → ℝ} (hη : ∀ i, 0 < η i) (A : Matrix n n ℝ) :
    IsLeast {b | η ᵥ* metzlerMajorant A ≤ b • η} ((weightedL1 hη).logNorm A) := by
  convert isLeast_Ici using 1
  ext b
  simp [Pi.le_def, vecMul, dotProduct, logNorm_l1_diagonal_le_iff hη]

/-- **The diagonally weighted ℓ∞ log norm as a maximum over the unit sphere**:
`μ_{∞,[η]⁻¹}(A) = max {(xᵢ / ηᵢ) ([η]⁻¹ A x)ᵢ : ‖x‖_{∞,[η]⁻¹} = 1, i ∈ I∞([η]⁻¹ x)}`, where
`I∞([η]⁻¹ x)` is the set of indices with `|xᵢ| / ηᵢ = ‖x‖_{∞,[η]⁻¹}`: the largest element of
the union over the unit sphere of the sets of values over the active indices.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.9,
equation (3.32a). -/
@[blueprint "ctds:eq:ellinfty:quadratic-form"
  (title := "The diagonally weighted $\\ell_\\infty$ log norm as a maximum over the unit sphere")
  (statement := /-- For $\eta \in \mathbb{R}^n_{>0}$ and $A \in \mathbb{R}^{n \times n}$, the log
    norm (\cref{def:vectorNorm-logNorm}) of $A$ in the diagonally weighted $\ell_\infty$ norm
    (\cref{def:vectorNorm-weightedLinfty}) is
    \[ \mu_{\infty,[\eta]^{-1}}(A) = \max_{\substack{x \in \mathbb{R}^n \\
      \|x\|_{\infty,[\eta]^{-1}} = 1}} \ \max_{i \in I_\infty([\eta]^{-1} x)}
      \frac{x_i}{\eta_i} \bigl([\eta]^{-1} A x\bigr)_i, \]
    where $I_\infty([\eta]^{-1} x) = \{ i : |x_i| / \eta_i = \|x\|_{\infty,[\eta]^{-1}} \}$ is
    the set of indices at which $|x_i| / \eta_i$ is largest.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~3.9,
    equation~(3.32a). -/)
  (proof := /-- Upper bound: if $\|x\|_{\infty,[\eta]^{-1}} = 1$ and $i$ is an active index,
    write $x_i = \sigma_i \eta_i$ with $\sigma_i \in \{-1, 1\}$; as $|x_j| \le \eta_j$ for all $j$,
    \[ \frac{x_i}{\eta_i} \bigl([\eta]^{-1} A x\bigr)_i = \frac{\sigma_i (A x)_i}{\eta_i} \le
      a_{ii} + \sum_{j \ne i} \frac{\eta_j}{\eta_i} |a_{ij}| \le \mu_{\infty,[\eta]^{-1}}(A) \]
    by \cref{thm:logNorm-linfty-diagonal}.  Attainment: let $i^\star$ attain the maximum in
    \cref{thm:logNorm-linfty-diagonal}, set $x_{i^\star} = \eta_{i^\star}$ and, for
    $j \ne i^\star$, $x_j = \eta_j s_j$ with $s_j \in \{-1, 1\}$ and
    $s_j a_{i^\star j} = |a_{i^\star j}|$.  Then $\|x\|_{\infty,[\eta]^{-1}} = 1$, every index is
    active, and the term of $i^\star$ equals $\mu_{\infty,[\eta]^{-1}}(A)$. -/)]
theorem logNorm_linfty_diagonal_isGreatest_max {η : n → ℝ} (hη : ∀ i, 0 < η i)
    (A : Matrix n n ℝ) :
    IsGreatest (⋃ x ∈ {x | weightedLinfty hη x = 1},
      (fun i => x i / η i * (((diagonal η)⁻¹ * A) *ᵥ x) i) ''
        {i | |x i| / η i = weightedLinfty hη x}) ((weightedLinfty hη).logNorm A) := by
  set m := (weightedLinfty hη).logNorm A
  refine ⟨?_, ?_⟩
  · obtain ⟨i, hi⟩ := exists_eq_mul_of_le_iff hη (logNorm_linfty_diagonal_le_iff hη A)
    -- `xⱼ = ηⱼ sⱼ` with signs `sⱼ` such that `aᵢⱼ sⱼ = (|A|_M)ᵢⱼ`
    set s : n → ℝ := fun j => if j = i ∨ 0 ≤ A i j then 1 else -1
    have hs (j : n) : |s j| = 1 := by by_cases h : j = i ∨ 0 ≤ A i j <;> simp [s, h]
    have hsi : s i = 1 := by simp [s]
    have hx : weightedLinfty hη (fun j => η j * s j) = 1 := by
      simp [abs_mul, abs_of_pos (hη _), hs, (hη _).ne']
    refine mem_iUnion₂.2 ⟨_, hx, i, by simp [abs_mul, abs_of_pos (hη i), hs, (hη i).ne', hx], ?_⟩
    simp only [inv_diagonal_mul_mulVec_apply hη, hsi, mul_one, div_self (hη i).ne', one_mul]
    rw [div_eq_iff (hη i).ne', ← hi]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · subst hji; simp [metzlerMajorant, hsi]
    by_cases hA : 0 ≤ A i j
    · simp [s, metzlerMajorant, hji, Ne.symm hji, hA, abs_of_nonneg hA, mul_comm]
    · simp [s, metzlerMajorant, hji, Ne.symm hji, hA, abs_of_neg (not_le.1 hA), mul_comm]
  · rintro _ hy
    simp only [mem_iUnion, mem_ofPred_eq, mem_image, exists_prop] at hy
    obtain ⟨x, hx, i, hi, rfl⟩ := hy
    rw [hx] at hi
    have hxj (j : n) : |x j| ≤ η j := by
      have := le_ciSup (Finite.bddAbove_range fun j => |x j| / η j) j
      rwa [← VectorNorm.weightedLinfty_apply hη, hx, div_le_one (hη j)] at this
    have hxi : |x i| = η i := by rwa [div_eq_one_iff_eq (hη i).ne'] at hi
    rw [inv_diagonal_mul_mulVec_apply hη, mul_div_assoc', div_le_iff₀ (hη i), Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun j _ => ?_)
      ((logNorm_linfty_diagonal_le_iff hη A m).1 le_rfl i)
    by_cases hji : j = i
    · subst hji
      have hsq : x j * x j = η j * η j := by rw [← abs_mul_abs_self, hxi]
      rw [show x j / η j * (A j j * x j) = A j j * (x j * x j) / η j by ring, hsq, ← mul_assoc,
        mul_div_cancel_right₀ _ (hη j).ne']
      simp [metzlerMajorant]
    · simp only [metzlerMajorant, Ne.symm hji, ite_false]
      calc _ ≤ |x i / η i * (A i j * x j)| := le_abs_self _
        _ = |A i j| * |x j| := by
          rw [abs_mul, abs_mul, abs_div, hxi, abs_of_pos (hη i), div_self (hη i).ne', one_mul]
        _ ≤ |A i j| * η j := by gcongr; exact hxj j

/-- **The diagonally weighted ℓ∞ log norm as the least solution of a linear inequality**:
`μ_{∞,[η]⁻¹}(A) = min {b : |A|_M η ≤ b η}`, with `|A|_M` the Metzler majorant.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.9,
equation (3.32b). -/
@[blueprint "ctds:eq:ellinfty:LP-formula"
  (title := "The diagonally weighted $\\ell_\\infty$ log norm as a least bound")
  (statement := /-- For $\eta \in \mathbb{R}^n_{>0}$ and $A \in \mathbb{R}^{n \times n}$, the log
    norm (\cref{def:vectorNorm-logNorm}) of $A$ in the diagonally weighted $\ell_\infty$ norm
    (\cref{def:vectorNorm-weightedLinfty}) is
    \[ \mu_{\infty,[\eta]^{-1}}(A) = \min\bigl\{ b \in \mathbb{R} :
      |A|_{\mathrm{M}} \, \eta \le b \, \eta \bigr\}, \]
    with the Metzler majorant $|A|_{\mathrm{M}}$ (\cref{def:metzlerMajorant}) and the inequality
    entrywise.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~3.9,
    equation~(3.32b). -/)
  (proof := /-- By \cref{thm:logNorm-linfty-diagonal-le-iff}, $b$ satisfies
    $|A|_{\mathrm{M}} \, \eta \le b \, \eta$ if and only if $\mu_{\infty,[\eta]^{-1}}(A) \le b$; so
    $\mu_{\infty,[\eta]^{-1}}(A)$ satisfies it and is below every $b$ that does. -/)]
theorem logNorm_linfty_diagonal_isLeast {η : n → ℝ} (hη : ∀ i, 0 < η i) (A : Matrix n n ℝ) :
    IsLeast {b | metzlerMajorant A *ᵥ η ≤ b • η} ((weightedLinfty hη).logNorm A) := by
  convert isLeast_Ici using 1
  ext b
  simp [Pi.le_def, mulVec, dotProduct, logNorm_linfty_diagonal_le_iff hη]

/-! ### The weighted Euclidean norm `√(xᵀ P x)` -/

open scoped RealInnerProductSpace

/-- **The weighted Euclidean log norm as a quadratic-form bound**: for `P ≻ 0`, the log norm of
`A` in `√(xᵀ P x)` is at most `c` iff `vᵀ P A v ≤ c vᵀ P v` for all `v`. -/
@[blueprint "thm:logNorm-weightedEuclidean-le-iff"
  (title := "The weighted Euclidean log norm as a quadratic-form bound")
  (statement := /-- For $P \succ 0$ and $A \in \mathbb{R}^{n \times n}$, the log norm
    (\cref{def:vectorNorm-logNorm}) of $A$ in the weighted Euclidean norm
    $\|x\|_{2,P^{1/2}} = \sqrt{x^\top P x}$ (\cref{def:vectorNorm-weightedEuclidean}) satisfies
    $\mu_{2,P^{1/2}}(A) \le c$ if and only if $v^\top P A v \le c \, v^\top P v$ for all
    $v \in \mathbb{R}^n$. -/)
  (proof := /-- \cref{thm:logNorm-le-iff-inner-le} for the inner product $x^\top P y$
    (\cref{def:withVectorNorm-innerProductSpace}), in which
    $\langle A v, v \rangle = v^\top P A v$. -/)]
theorem logNorm_weightedEuclidean_le_iff {P : Matrix n n ℝ} (hP : P.PosDef) (A : Matrix n n ℝ)
    (c : ℝ) :
    (weightedEuclidean hP).logNorm A ≤ c ↔
      ∀ v : n → ℝ, v ⬝ᵥ ((P * A) *ᵥ v) ≤ c * (v ⬝ᵥ (P *ᵥ v)) := by
  have hPt : Pᵀ = P := by simpa using hP.isHermitian.eq
  rw [VectorNorm.logNorm, logNorm_le_iff_inner_le]
  refine (WithVectorNorm.equivE _).forall_congr fun v => ?_
  rcases v with ⟨v⟩
  rw [← real_inner_self_eq_norm_sq, WithVectorNorm.inner_weightedEuclidean,
    WithVectorNorm.inner_weightedEuclidean]
  -- `(A v)ᵀ P v = vᵀ P A v`, as `P` is symmetric
  have key : (A *ᵥ v) ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ ((P * A) *ᵥ v) := by
    calc (A *ᵥ v) ⬝ᵥ (P *ᵥ v) = (P *ᵥ v) ⬝ᵥ (A *ᵥ v) := dotProduct_comm _ _
      _ = (v ᵥ* P) ⬝ᵥ (A *ᵥ v) := by rw [← vecMul_transpose, hPt]
      _ = v ⬝ᵥ ((P * A) *ᵥ v) := by rw [← dotProduct_mulVec, mulVec_mulVec]
  change (A *ᵥ v) ⬝ᵥ (P *ᵥ v) ≤ c * (v ⬝ᵥ (P *ᵥ v)) ↔ v ⬝ᵥ ((P * A) *ᵥ v) ≤ c * (v ⬝ᵥ (P *ᵥ v))
  rw [key]

open scoped MatrixOrder in
/-- **The weighted Euclidean log norm as an LMI**: for `P ≻ 0`, the log norm of `A` in
`√(xᵀ P x)` is at most `b` iff `Aᵀ P + P A ⪯ 2 b P`, the Lyapunov contractivity LMI. -/
@[blueprint "thm:logNorm-weightedEuclidean-le-iff-lmi"
  (title := "The weighted Euclidean log norm as an LMI")
  (statement := /-- For $P \succ 0$, the log norm (\cref{def:vectorNorm-logNorm}) in the weighted
    Euclidean norm (\cref{def:vectorNorm-weightedEuclidean}) satisfies $\mu_{2,P^{1/2}}(A) \le b$
    if and only if $A^\top P + P A \preceq 2 b P$. -/)
  (proof := /-- \cref{thm:logNorm-weightedEuclidean-le-iff}, with
    $v^\top (A^\top P + P A) v = 2 v^\top P A v$. -/)]
theorem logNorm_weightedEuclidean_le_iff_lmi {P : Matrix n n ℝ} (hP : P.PosDef)
    (A : Matrix n n ℝ) (b : ℝ) :
    (weightedEuclidean hP).logNorm A ≤ b ↔ Aᵀ * P + P * A ≤ (2 * b) • P := by
  have hPt : Pᵀ = P := by simpa using hP.isHermitian.eq
  -- `vᵀ Aᵀ P v = vᵀ P A v`
  have hq (v : n → ℝ) : v ⬝ᵥ ((Aᵀ * P) *ᵥ v) = v ⬝ᵥ ((P * A) *ᵥ v) := by
    rw [dotProduct_mulVec, ← transpose_transpose (Aᵀ * P), vecMul_transpose, dotProduct_comm,
      transpose_mul, transpose_transpose, hPt]
  have hherm : ((2 * b) • P - (Aᵀ * P + P * A)).IsHermitian := by
    simp only [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_add,
      transpose_smul, transpose_mul, transpose_transpose, hPt, add_comm (P * A)]
  rw [logNorm_weightedEuclidean_le_iff hP, Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  simp only [hherm, true_and, star_trivial, sub_mulVec, add_mulVec, smul_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, hq]
  refine forall_congr' fun v => ?_
  constructor <;> intro h <;> linarith

/-- **The sublevel sets of the weighted Euclidean log norm are convex in `P`**: the set of `P ≻ 0`
with `μ_{2,P^½}(A) ≤ b` is cut out by the LMI `Aᵀ P + P A ⪯ 2 b P`.  This is the quasiconvexity
of `P ↦ μ_{2,P^½}(A)` on `P ≻ 0`. -/
@[blueprint "thm:convex-setOf-logNorm-weightedEuclidean-le"
  (title := "Convex sublevel sets of the weighted Euclidean log norm")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$ and $b \in \mathbb{R}$, the set of
    $P \succ 0$ whose weighted Euclidean log norm (\cref{def:vectorNorm-weightedEuclidean},
    \cref{def:vectorNorm-logNorm}) satisfies $\mu_{2,P^{1/2}}(A) \le b$ is convex. -/)
  (proof := /-- A convex combination of positive definite matrices is positive definite, and by
    \cref{thm:logNorm-weightedEuclidean-le-iff} the bound is the inequality
    $v^\top P A v \le b \, v^\top P v$ for all $v$, linear in $P$. -/)]
theorem convex_setOf_logNorm_weightedEuclidean_le (A : Matrix n n ℝ) (b : ℝ) :
    Convex ℝ {P : Matrix n n ℝ | ∃ hP : P.PosDef, (weightedEuclidean hP).logNorm A ≤ b} := by
  rintro P ⟨hP, hPb⟩ Q ⟨hQ, hQb⟩ a c ha hc hac
  have hR : (a • P + c • Q).PosDef := by
    refine posDef_iff_dotProduct_mulVec.2
      ⟨(hP.isHermitian.smul (.all a)).add (hQ.isHermitian.smul (.all c)), fun v hv => ?_⟩
    have h₁ := (posDef_iff_dotProduct_mulVec.1 hP).2 hv
    have h₂ := (posDef_iff_dotProduct_mulVec.1 hQ).2 hv
    simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha
    · simpa [show c = 1 by linarith] using h₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha h₁) (mul_nonneg hc h₂.le)
  refine ⟨hR, (logNorm_weightedEuclidean_le_iff hR A b).2 fun v => ?_⟩
  have h₁ := (logNorm_weightedEuclidean_le_iff hP A b).1 hPb v
  have h₂ := (logNorm_weightedEuclidean_le_iff hQ A b).1 hQb v
  simp only [Matrix.add_mul, Matrix.smul_mul, add_mulVec, smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  nlinarith

/-- **The weighted Euclidean log norm as the largest element of a spectrum**: for `P ≻ 0`, the
log norm of `A` in `√(xᵀ P x)` is the largest element of the spectrum of `(P A P⁻¹ + Aᵀ) / 2`.
That matrix is not symmetric, but it is similar to the symmetric part of `A` in the inner product
`xᵀ P y`, so its spectrum is real and has a largest element. -/
@[blueprint "thm:logNorm-weightedEuclidean-isGreatest"
  (title := "The weighted Euclidean log norm as the largest element of a spectrum")
  (statement := /-- For $P \succ 0$ and $A \in \mathbb{R}^{n \times n}$, the log norm
    (\cref{def:vectorNorm-logNorm}) of $A$ in the weighted Euclidean norm
    (\cref{def:vectorNorm-weightedEuclidean}) is the largest element of the real spectrum of
    $(P A P^{-1} + A^\top) / 2$. -/)
  (proof := /-- In the inner product $x^\top P y$ (\cref{def:withVectorNorm-innerProductSpace})
    the adjoint of $A$ is $P^{-1} A^\top P$.  On a finite-dimensional inner product space the log
    norm is the largest eigenvalue of the symmetric part, here $(A + P^{-1} A^\top P)/2$;
    conjugating by $P$ gives $(P A P^{-1} + A^\top)/2$, with the same spectrum. -/)]
theorem logNorm_weightedEuclidean_isGreatest {P : Matrix n n ℝ} (hP : P.PosDef)
    (A : Matrix n n ℝ) :
    IsGreatest (spectrum ℝ ((2⁻¹ : ℝ) • (P * A * P⁻¹ + Aᵀ)))
      ((weightedEuclidean hP).logNorm A) := by
  have hPt : Pᵀ = P := by simpa using hP.isHermitian.eq
  have hdet : IsUnit P.det := (hP.det_pos).ne'.isUnit
  -- `(M x)ᵀ y = xᵀ (Mᵀ y)`
  have hT (M : Matrix n n ℝ) (x y : n → ℝ) : (M *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Mᵀ *ᵥ y) := by
    rw [dotProduct_comm, dotProduct_mulVec, ← vecMul_transpose, transpose_transpose,
      dotProduct_comm]
  -- in the inner product `xᵀ P y`, the adjoint of `A` is `P⁻¹ Aᵀ P`
  have hadj : ContinuousLinearMap.adjoint ((weightedEuclidean hP).toContinuousLinearMap A) =
      (weightedEuclidean hP).toContinuousLinearMap (P⁻¹ * Aᵀ * P) := by
    refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_).symm
    rw [WithVectorNorm.inner_weightedEuclidean, WithVectorNorm.inner_weightedEuclidean]
    change ((P⁻¹ * Aᵀ * P) *ᵥ x.vec) ⬝ᵥ (P *ᵥ y.vec) = x.vec ⬝ᵥ (P *ᵥ (A *ᵥ y.vec))
    rw [hT, mulVec_mulVec, mulVec_mulVec, transpose_mul, transpose_mul, transpose_transpose,
      transpose_nonsing_inv, hPt, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul P hdet,
      Matrix.mul_one]
  -- the identity `ℝⁿ → (ℝⁿ, √(xᵀ P x))` conjugates the matrix to the operator, keeping the spectrum
  let e := WithVectorNorm.equiv (weightedEuclidean hP)
  have hS : ((((2⁻¹ : ℝ) • ((weightedEuclidean hP).toContinuousLinearMap A +
      ContinuousLinearMap.adjoint ((weightedEuclidean hP).toContinuousLinearMap A))) :
      WithVectorNorm (weightedEuclidean hP) →L[ℝ] WithVectorNorm (weightedEuclidean hP)) :
        WithVectorNorm (weightedEuclidean hP) →ₗ[ℝ] WithVectorNorm (weightedEuclidean hP)) =
      e.conjAlgEquiv ℝ (Matrix.toLin' ((2⁻¹ : ℝ) • (A + P⁻¹ * Aᵀ * P))) := by
    rw [hadj]
    ext x : 2
    change (2⁻¹ : ℝ) • (A *ᵥ x.vec + (P⁻¹ * Aᵀ * P) *ᵥ x.vec) =
      ((2⁻¹ : ℝ) • (A + P⁻¹ * Aᵀ * P)) *ᵥ x.vec
    rw [smul_mulVec, add_mulVec]
  -- conjugating by `P` turns `(A + P⁻¹ Aᵀ P) / 2` into `(P A P⁻¹ + Aᵀ) / 2`
  set u : (Matrix n n ℝ)ˣ := (Matrix.isUnit_iff_isUnit_det P).2 hdet |>.unit
  have key : (2⁻¹ : ℝ) • (P * A * P⁻¹ + Aᵀ) =
      (u : Matrix n n ℝ) * ((2⁻¹ : ℝ) • (A + P⁻¹ * Aᵀ * P)) *
        ((u⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ) := by
    have hu : ((u⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ) = P⁻¹ :=
      (inv_eq_right_inv (u.mul_inv)).symm
    rw [hu, show (u : Matrix n n ℝ) = P from rfl]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
      mul_nonsing_inv P hdet, Matrix.mul_one, ← Matrix.mul_assoc P P⁻¹, Matrix.one_mul]
  rw [VectorNorm.logNorm, key, spectrum.units_conjugate]
  convert logNorm_isGreatest_inner ((weightedEuclidean hP).toContinuousLinearMap A) using 1
  ext a
  simp only [Set.mem_ofPred_eq]
  rw [hS, Module.End.hasEigenvalue_iff_mem_spectrum, AlgEquiv.spectrum_eq,
    ← AlgEquiv.spectrum_eq (Matrix.toLinAlgEquiv' (R := ℝ) (n := n))]
  rfl

/-- **The weighted Euclidean log norm**: for `P ≻ 0`, the log norm of `A` in `√(xᵀ P x)` is
`λ_max((P A P⁻¹ + Aᵀ) / 2)`.  See `logNorm_weightedEuclidean_isGreatest`. -/
@[blueprint "thm:logNorm-weightedEuclidean-eq-lambdaMax"
  (title := "The weighted Euclidean log norm")
  (statement := /-- For $P \succ 0$ and $A \in \mathbb{R}^{n \times n}$, the log norm
    (\cref{def:vectorNorm-logNorm}) of $A$ in the weighted Euclidean norm
    $\|x\|_{2,P^{1/2}} = \sqrt{x^\top P x}$ (\cref{def:vectorNorm-weightedEuclidean}) is
    \[ \mu_{2,P^{1/2}}(A) = \lambda_{\max}\Bigl( \frac{P A P^{-1} + A^\top}{2} \Bigr). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~1.0), Lemma 2.11,
    (2.35). -/)
  (proof := /-- The largest element of the spectrum
    (\cref{thm:logNorm-weightedEuclidean-isGreatest}) is its supremum. -/)]
theorem logNorm_weightedEuclidean_eq_lambdaMax {P : Matrix n n ℝ} (hP : P.PosDef)
    (A : Matrix n n ℝ) :
    (weightedEuclidean hP).logNorm A = lambdaMax ((2⁻¹ : ℝ) • (P * A * P⁻¹ + Aᵀ)) :=
  (logNorm_weightedEuclidean_isGreatest hP A).csSup_eq.symm

/-! ### The Euclidean norm, `P = I` -/

/-- **The Euclidean log norm of a matrix as a quadratic-form bound**: `μ₂(A) ≤ c` iff
`vᵀ A v ≤ c vᵀ v` for all `v`. -/
@[blueprint "thm:logNorm-euclidean-le-iff"
  (title := "The Euclidean log norm as a quadratic-form bound")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$, the log norm
    (\cref{def:vectorNorm-logNorm}) of $A$ in the $\ell_2$ norm (\cref{def:vectorNorm-lpNorm})
    satisfies $\mu_2(A) \le c$ if and only if $v^\top A v \le c \, v^\top v$ for all
    $v \in \mathbb{R}^n$. -/)
  (proof := /-- \cref{thm:logNorm-weightedEuclidean-le-iff} with $P = I$
    (\cref{lem:vectorNorm-weightedEuclidean-one}). -/)]
theorem logNorm_euclidean_le_iff (A : Matrix n n ℝ) (c : ℝ) :
    (lpNorm ℝ 2).logNorm A ≤ c ↔ ∀ v : n → ℝ, v ⬝ᵥ (A *ᵥ v) ≤ c * (v ⬝ᵥ v) := by
  rw [← VectorNorm.weightedEuclidean_one]
  simpa using logNorm_weightedEuclidean_le_iff PosDef.one A c

open scoped MatrixOrder in
/-- **The Euclidean log norm as an LMI**: `μ₂(A) ≤ b` iff `Aᵀ + A ⪯ 2 b I`. -/
@[blueprint "thm:logNorm-euclidean-le-iff-lmi"
  (title := "The Euclidean log norm as an LMI")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$, the log norm
    (\cref{def:vectorNorm-logNorm}) of $A$ in the $\ell_2$ norm (\cref{def:vectorNorm-lpNorm})
    satisfies $\mu_2(A) \le b$ if and only if $A^\top + A \preceq 2 b I$. -/)
  (proof := /-- \cref{thm:logNorm-weightedEuclidean-le-iff-lmi} with $P = I$
    (\cref{lem:vectorNorm-weightedEuclidean-one}). -/)]
theorem logNorm_euclidean_le_iff_lmi (A : Matrix n n ℝ) (b : ℝ) :
    (lpNorm ℝ 2).logNorm A ≤ b ↔ Aᵀ + A ≤ (2 * b) • (1 : Matrix n n ℝ) := by
  rw [← VectorNorm.weightedEuclidean_one]
  simpa using logNorm_weightedEuclidean_le_iff_lmi PosDef.one A b

/-- `μ₂(A)` is the largest element of the spectrum of the symmetric part `(A + Aᵀ) / 2`. -/
@[blueprint "thm:logNorm-euclidean-isGreatest"
  (title := "The Euclidean log norm as the largest element of a spectrum")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$, the log norm
    (\cref{def:vectorNorm-logNorm}) of $A$ in the $\ell_2$ norm (\cref{def:vectorNorm-lpNorm}) is
    the largest element of the spectrum of the symmetric part $(A + A^\top) / 2$. -/)
  (proof := /-- \cref{thm:logNorm-weightedEuclidean-isGreatest} with $P = I$
    (\cref{lem:vectorNorm-weightedEuclidean-one}). -/)]
theorem logNorm_euclidean_isGreatest (A : Matrix n n ℝ) :
    IsGreatest (spectrum ℝ ((2⁻¹ : ℝ) • (A + Aᵀ))) ((lpNorm ℝ 2).logNorm A) := by
  rw [← VectorNorm.weightedEuclidean_one]
  simpa using logNorm_weightedEuclidean_isGreatest PosDef.one A

/-- **The Euclidean log norm of a matrix**, `μ₂(A) = λ_max((A + Aᵀ) / 2)`. -/
@[blueprint "thm:logNorm-euclidean-eq-lambdaMax"
  (title := "The Euclidean log norm")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$, the log norm
    (\cref{def:vectorNorm-logNorm}) of $A$ in the $\ell_2$ norm (\cref{def:vectorNorm-lpNorm}) is
    \[ \mu_2(A) = \lambda_{\max}\Bigl( \frac{A + A^\top}{2} \Bigr). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~1.0),
    Table 2.1. -/)
  (proof := /-- The largest element of the spectrum (\cref{thm:logNorm-euclidean-isGreatest}) is
    its supremum. -/)]
theorem logNorm_euclidean_eq_lambdaMax (A : Matrix n n ℝ) :
    (lpNorm ℝ 2).logNorm A = lambdaMax ((2⁻¹ : ℝ) • (A + Aᵀ)) :=
  (logNorm_euclidean_isGreatest A).csSup_eq.symm

/-- For a symmetric `A`, `μ₂(A)` is the largest eigenvalue of `A`: `A` is its own symmetric
part. -/
private lemma logNorm_euclidean_isGreatest_of_transpose_eq {A : Matrix n n ℝ} (hA : Aᵀ = A) :
    IsGreatest (spectrum ℝ A) ((lpNorm ℝ 2).logNorm A) := by
  have h := logNorm_euclidean_isGreatest A
  rwa [hA, ← two_smul ℝ A, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at h

/-- **The Euclidean induced norm of a matrix**, `‖A‖₂ = √(λ_max(Aᵀ A))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 3.1. -/
@[blueprint "ctds:table:lognorms:opNorm-euclidean"
  (title := "The Euclidean induced norm")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$, the induced norm
    (\cref{def:vectorNorm-opNorm}) of $A$ in the $\ell_2$ norm (\cref{def:vectorNorm-lpNorm}) is
    \[ \|A\|_2 = \sqrt{\lambda_{\max}(A^\top A)}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Table~3.1. -/)
  (proof := /-- $\|A x\|_2^2 = x^\top A^\top A x$ for every $x$.  The matrix $A^\top A$ is
    symmetric and positive semidefinite, so $x^\top A^\top A x \le \lambda_{\max}(A^\top A)
    \|x\|_2^2$, with equality at an eigenvector for $\lambda_{\max}(A^\top A)$ (Rayleigh
    quotient).  Hence $\|A\|_2^2 = \lambda_{\max}(A^\top A)$, and $\|A\|_2 \ge 0$.  As
    $A^\top A$ is symmetric, $\lambda_{\max}(A^\top A) = \mu_2(A^\top A)$
    (\cref{thm:logNorm-euclidean-eq-lambdaMax}), and the Rayleigh bound with its equality case is
    \cref{thm:logNorm-euclidean-le-iff}. -/)]
theorem opNorm_euclidean_eq_sqrt_lambdaMax (A : Matrix n n ℝ) :
    (lpNorm ℝ 2).opNorm A = √(lambdaMax (Aᵀ * A)) := by
  have hn (y : n → ℝ) : lpNorm ℝ 2 y ^ 2 = y ⬝ᵥ y := by
    simpa [VectorNorm.weightedEuclidean_one] using VectorNorm.weightedEuclidean_sq PosDef.one y
  -- `‖A x‖₂² = xᵀ Aᵀ A x`
  have hA (x : n → ℝ) : lpNorm ℝ 2 (A *ᵥ x) ^ 2 = x ⬝ᵥ ((Aᵀ * A) *ᵥ x) := by
    rw [hn, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  -- Rayleigh quotient: `Aᵀ A` is symmetric, so `λ_max(Aᵀ A) = μ₂(Aᵀ A)`, the least `c` with
  -- `xᵀ Aᵀ A x ≤ c xᵀ x` for all `x`
  have hμ : lambdaMax (Aᵀ * A) = (lpNorm ℝ 2).logNorm (Aᵀ * A) :=
    (logNorm_euclidean_isGreatest_of_transpose_eq
      (by rw [transpose_mul, transpose_transpose])).csSup_eq
  rw [hμ]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_) ?_
  -- `‖A x‖₂² = xᵀ Aᵀ A x ≤ μ₂(Aᵀ A) ‖x‖₂²`
  · have h := (logNorm_euclidean_le_iff (Aᵀ * A) _).1 le_rfl x.vec
    rw [← hA, ← hn] at h
    change lpNorm ℝ 2 (A *ᵥ x.vec) ≤ _ * lpNorm ℝ 2 x.vec
    rw [← Real.sqrt_sq (by positivity : 0 ≤ lpNorm ℝ 2 x.vec), ← Real.sqrt_mul' _ (sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le h
  -- `xᵀ Aᵀ A x = ‖A x‖₂² ≤ ‖A‖₂² ‖x‖₂²`
  · refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, (logNorm_euclidean_le_iff _ _).2 fun x => ?_⟩
    rw [← hA, ← hn, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      (((lpNorm ℝ 2).toContinuousLinearMap A).le_opNorm (WithVectorNorm.of _ x)) 2

/-- **The weighted Euclidean induced norm**: for `P ≻ 0`, the induced norm of `A` in `√(xᵀ P x)`
is `√(λ_max(P⁻¹ Aᵀ P A))`.  The matrix `P⁻¹ Aᵀ P A` is not symmetric, but it is similar to the
symmetric positive semidefinite `(R A R⁻¹)ᵀ (R A R⁻¹)` for any `R` with `Rᵀ R = P`, so its
spectrum is real and nonnegative.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (3.15). -/
@[blueprint "ctds:eq:norm2R-formula"
  (title := "The weighted Euclidean induced norm")
  (statement := /-- For $P \succ 0$ and $A \in \mathbb{R}^{n \times n}$, the induced norm
    (\cref{def:vectorNorm-opNorm}) of $A$ in the weighted Euclidean norm
    $\|x\|_{2,P^{1/2}} = \sqrt{x^\top P x}$ (\cref{def:vectorNorm-weightedEuclidean}), which is
    the $\ell_2$ norm weighted by any invertible $R$ with $R^\top R = P$
    (\cref{thm:vectorNorm-weighted-lpNorm-two-eq-weightedEuclidean}), is
    \[ \|A\|_{2,P^{1/2}} = \sqrt{\lambda_{\max}(P^{-1} A^\top P A)}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(3.15). -/)
  (proof := /-- Take $R = P^{1/2}$, so that the norm is the $\ell_2$ norm weighted by $R$
    (\cref{thm:vectorNorm-weightedEuclidean-eq-weighted-sqrt}) and $R^\top R = P$.  Then
    $\|A\|_{2,R} = \|R A R^{-1}\|_2$ (\cref{thm:vectorNorm-opNorm-weighted}), which is
    $\sqrt{\lambda_{\max}(R^{-\top} A^\top P A R^{-1})}$ by
    \cref{ctds:table:lognorms:opNorm-euclidean}.  The matrix $R^{-\top} A^\top P A R^{-1}$ is
    similar, through $R$, to $R^{-1} R^{-\top} A^\top P A = P^{-1} A^\top P A$, and similar
    matrices have the same spectrum. -/)]
theorem opNorm_weightedEuclidean_eq_sqrt_lambdaMax {P : Matrix n n ℝ} (hP : P.PosDef)
    (A : Matrix n n ℝ) :
    (weightedEuclidean hP).opNorm A = √(lambdaMax (P⁻¹ * Aᵀ * P * A)) := by
  open scoped MatrixOrder in
  rw [VectorNorm.weightedEuclidean_eq_weighted_sqrt hP, VectorNorm.opNorm_weighted,
    opNorm_euclidean_eq_sqrt_lambdaMax, lambdaMax, lambdaMax]
  -- `R = P^½` is symmetric and invertible, with `R R = P`
  have hR := (CFC.isUnit_sqrt_iff P hP.posSemidef.nonneg).2 hP.isUnit
  have hRt : (CFC.sqrt P)ᵀ = CFC.sqrt P := by
    simpa using (CFC.sqrt_nonneg P).isSelfAdjoint.isHermitian.eq
  have hRR : CFC.sqrt P * CFC.sqrt P = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  set R := CFC.sqrt P
  -- `(R A R⁻¹)ᵀ (R A R⁻¹) = R⁻¹ Aᵀ P A R⁻¹` is similar through `R` to `P⁻¹ Aᵀ P A`
  have key : (R * A * R⁻¹)ᵀ * (R * A * R⁻¹) =
      (hR.unit : Matrix n n ℝ) * (P⁻¹ * Aᵀ * P * A) * ((hR.unit⁻¹ : (Matrix n n ℝ)ˣ) : _) := by
    rw [coe_units_inv, IsUnit.unit_spec, ← hRR, Matrix.mul_inv_rev]
    simp only [transpose_mul, transpose_nonsing_inv, hRt, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det R).1 hR)]
  rw [key, spectrum.units_conjugate]

/-- **The Euclidean log norm of a skew-symmetric matrix is zero**: `Aᵀ = -A` gives `μ₂(A) = 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.3.2. -/
@[blueprint "ctds:table:lognorms:skew"
  (title := "Euclidean log norm of a skew-symmetric matrix")
  (statement := /-- If $A \in \mathbb{R}^{n \times n}$ is skew symmetric, $A^\top = -A$, then its
    $\ell_2$ log norm (\cref{def:vectorNorm-logNorm}, \cref{def:vectorNorm-lpNorm}) is
    $\mu_2(A) = 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.3.2. -/)
  (proof := /-- The symmetric part $(A + A^\top)/2$ is the zero matrix, whose largest eigenvalue
    is $0$; apply \cref{thm:logNorm-euclidean-eq-lambdaMax}. -/)]
theorem logNorm_euclidean_eq_zero_of_transpose_eq_neg {A : Matrix n n ℝ} (hA : Aᵀ = -A) :
    (lpNorm ℝ 2).logNorm A = 0 := by
  rw [logNorm_euclidean_eq_lambdaMax, hA, add_neg_cancel, smul_zero, lambdaMax,
    spectrum.zero_eq, csSup_singleton]

/-- **The Euclidean log norm of a singular negative semidefinite matrix is zero**: if `-A ⪰ 0`
(so `A` is symmetric) and `det A = 0`, then `μ₂(A) = 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.3.2. -/
@[blueprint "ctds:table:lognorms:negSemidef-singular"
  (title := "Euclidean log norm of a singular negative semidefinite matrix")
  (statement := /-- If $A \in \mathbb{R}^{n \times n}$ is symmetric, negative semidefinite
    ($-A \succeq 0$) and singular ($\det A = 0$), then its $\ell_2$ log norm
    (\cref{def:vectorNorm-logNorm}, \cref{def:vectorNorm-lpNorm}) is $\mu_2(A) = 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.3.2. -/)
  (proof := /-- As $-A \succeq 0$, $v^\top A v \le 0$ for all $v$, so $\mu_2(A) \le 0$
    (\cref{thm:logNorm-euclidean-le-iff}).  As $A$ is symmetric, $(A + A^\top)/2 = A$, so
    $\mu_2(A)$ is the largest eigenvalue of $A$ (\cref{thm:logNorm-euclidean-isGreatest}); and $0$
    is an eigenvalue, as $\det A = 0$.  So $\mu_2(A) \ge 0$. -/)]
theorem logNorm_euclidean_eq_zero_of_posSemidef_neg {A : Matrix n n ℝ} (hA : (-A).PosSemidef)
    (hdet : A.det = 0) :
    (lpNorm ℝ 2).logNorm A = 0 := by
  -- `vᵀ A v ≤ 0` for all `v`
  refine le_antisymm ((logNorm_euclidean_le_iff A 0).2 fun v => ?_) ?_
  · simpa [neg_mulVec] using hA.dotProduct_mulVec_nonneg v
  -- `A` is symmetric, so `μ₂(A)` is its largest eigenvalue, and `0` is an eigenvalue of `A`
  refine (logNorm_euclidean_isGreatest_of_transpose_eq (by simpa using hA.isHermitian.eq)).2 ?_
  exact (spectrum.zero_mem_iff ℝ).2 fun hu => by simpa [hdet] using (isUnit_iff_isUnit_det A).1 hu

/-! ### Quadratic equalities for the weighted Euclidean norm `√(xᵀ P x)` -/

omit [DecidableEq n] [Nonempty n] in
/-- `‖A x‖² = xᵀ Aᵀ P A x` in the weighted Euclidean norm `√(xᵀ P x)`. -/
private lemma weightedEuclidean_mulVec_sq {P : Matrix n n ℝ} (hP : P.PosDef) (A : Matrix n n ℝ)
    (x : n → ℝ) : weightedEuclidean hP (A *ᵥ x) ^ 2 = x ⬝ᵥ ((Aᵀ * P * A) *ᵥ x) := by
  rw [VectorNorm.weightedEuclidean_sq, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x,
    vecMul_transpose]

/-- **The weighted Euclidean induced norm as a maximum over the unit sphere**: for `P ≻ 0`,
`‖A‖_{2,P^½} = max {(xᵀ Aᵀ P A x)^½ : xᵀ P x = 1}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.7,
equation (3.24a). -/
@[blueprint "ctds:eq:norm2:quadratic"
  (title := "The weighted Euclidean induced norm as a maximum over the unit sphere")
  (statement := /-- For $P \succ 0$ and $A \in \mathbb{R}^{n \times n}$, the induced norm
    (\cref{def:vectorNorm-opNorm}) of $A$ in the weighted Euclidean norm
    $\|x\|_{2,P^{1/2}} = \sqrt{x^\top P x}$ (\cref{def:vectorNorm-weightedEuclidean}) is
    \[ \|A\|_{2,P^{1/2}} = \max\bigl\{ (x^\top A^\top P A x)^{1/2} :
      x \in \mathbb{R}^n,\ x^\top P x = 1 \bigr\}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~3.7,
    equation~(3.24a). -/)
  (proof := /-- The induced norm is the maximum of $\|A x\|_{2,P^{1/2}}$ over the vectors with
    $\|x\|_{2,P^{1/2}} = 1$, attained since the unit sphere of $\mathbb{R}^n$ is compact; and
    $\|A x\|_{2,P^{1/2}}^2 = x^\top A^\top P A x$, $\|x\|_{2,P^{1/2}}^2 = x^\top P x$. -/)]
theorem opNorm_weightedEuclidean_isGreatest_quadratic {P : Matrix n n ℝ} (hP : P.PosDef)
    (A : Matrix n n ℝ) :
    IsGreatest ((fun x => √(x ⬝ᵥ ((Aᵀ * P * A) *ᵥ x))) '' {x | x ⬝ᵥ (P *ᵥ x) = 1})
      ((weightedEuclidean hP).opNorm A) := by
  set T := (weightedEuclidean hP).toContinuousLinearMap A
  -- `‖T‖` is the supremum of `‖T x‖` over the unit sphere, which is compact
  have h : IsGreatest ((fun x => ‖T x‖) '' Metric.sphere 0 1) ‖T‖ := by
    rw [← T.sSup_sphere_eq_norm]
    exact ((isCompact_sphere 0 1).image (by fun_prop)).isGreatest_sSup
      ((NormedSpace.sphere_nonempty.2 zero_le_one).image _)
  change IsGreatest _ ‖T‖
  -- `‖x‖ = √(xᵀ P x)` and `‖T x‖ = √(xᵀ Aᵀ P A x)`
  convert h using 1
  ext r
  constructor
  · rintro ⟨x, hx : x ⬝ᵥ (P *ᵥ x) = 1, rfl⟩
    refine ⟨WithVectorNorm.of _ x, ?_, ?_⟩
    · simp [hx]
    · simp [← weightedEuclidean_mulVec_sq hP, T]
  · rintro ⟨⟨x⟩, hx, rfl⟩
    refine ⟨x, ?_, ?_⟩
    · simpa using hx
    · simp [← weightedEuclidean_mulVec_sq hP, T]

omit [Nonempty n] in
open scoped MatrixOrder in
/-- **The weighted Euclidean induced norm as the least solution of an LMI**: for `P ≻ 0`,
`‖A‖_{2,P^½} = min {b ≥ 0 : Aᵀ P A ⪯ b² P}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.7,
equation (3.24b). -/
@[blueprint "ctds:eq:norm2:LMI"
  (title := "The weighted Euclidean induced norm as a least LMI bound")
  (statement := /-- For $P \succ 0$ and $A \in \mathbb{R}^{n \times n}$, the induced norm
    (\cref{def:vectorNorm-opNorm}) of $A$ in the weighted Euclidean norm
    (\cref{def:vectorNorm-weightedEuclidean}) is
    \[ \|A\|_{2,P^{1/2}} = \min\bigl\{ b \in \mathbb{R}_{\ge 0} :
      A^\top P A \preceq b^2 P \bigr\}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~3.7,
    equation~(3.24b). -/)
  (proof := /-- For $b \ge 0$, the chain
    \[ \|A x\|_{2,P^{1/2}} \le b \|x\|_{2,P^{1/2}} \iff
      x^\top A^\top P A x \le b^2 x^\top P x \]
    holds for each $x$, and the right side for all $x$ is $A^\top P A \preceq b^2 P$.  So $b \ge 0$
    satisfies the LMI if and only if $\|A\|_{2,P^{1/2}} \le b$: $b = \|A\|_{2,P^{1/2}}$ satisfies
    it, and no smaller $b$ does. -/)]
theorem opNorm_weightedEuclidean_isLeast_lmi {P : Matrix n n ℝ} (hP : P.PosDef)
    (A : Matrix n n ℝ) :
    IsLeast {b | 0 ≤ b ∧ Aᵀ * P * A ≤ b ^ 2 • P} ((weightedEuclidean hP).opNorm A) := by
  -- for `b ≥ 0`: `‖A x‖ ≤ b ‖x‖` iff `xᵀ Aᵀ P A x ≤ b² xᵀ P x`, and for all `x` that is the LMI
  have key (b : ℝ) (hb : 0 ≤ b) :
      (weightedEuclidean hP).opNorm A ≤ b ↔ Aᵀ * P * A ≤ b ^ 2 • P := by
    have hherm : (b ^ 2 • P - Aᵀ * P * A).IsHermitian :=
      (hP.isHermitian.smul (.all _)).sub
        (by simpa using (hP.posSemidef.conjTranspose_mul_mul_same A).isHermitian)
    rw [VectorNorm.opNorm, ContinuousLinearMap.opNorm_le_iff hb, Matrix.le_iff,
      posSemidef_iff_dotProduct_mulVec]
    simp only [hherm, true_and, star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg]
    refine (WithVectorNorm.equivE _).forall_congr fun x => ?_
    rcases x with ⟨x⟩
    change weightedEuclidean hP (A *ᵥ x) ≤ b * weightedEuclidean hP x ↔
      x ⬝ᵥ ((Aᵀ * P * A) *ᵥ x) ≤ b ^ 2 * (x ⬝ᵥ (P *ᵥ x))
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, mul_pow,
      weightedEuclidean_mulVec_sq, VectorNorm.weightedEuclidean_sq]
  exact ⟨⟨norm_nonneg _, (key _ (norm_nonneg _)).1 le_rfl⟩, fun b hb => (key b hb.1).2 hb.2⟩

/-- **The weighted Euclidean log norm as a maximum over the unit sphere**: for `P ≻ 0`,
`μ_{2,P^½}(A) = max {xᵀ P A x : xᵀ P x = 1}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.7,
equation (3.25a). -/
@[blueprint "ctds:eq:mu2:quadratic"
  (title := "The weighted Euclidean log norm as a maximum over the unit sphere")
  (statement := /-- For $P \succ 0$ and $A \in \mathbb{R}^{n \times n}$, the log norm
    (\cref{def:vectorNorm-logNorm}) of $A$ in the weighted Euclidean norm
    $\|x\|_{2,P^{1/2}} = \sqrt{x^\top P x}$ (\cref{def:vectorNorm-weightedEuclidean}) is
    \[ \mu_{2,P^{1/2}}(A) = \max\bigl\{ x^\top P A x : x \in \mathbb{R}^n,\
      x^\top P x = 1 \bigr\}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~3.7,
    equation~(3.25a). -/)
  (proof := /-- In the inner product $\langle x, y \rangle = x^\top P y$
    (\cref{def:withVectorNorm-innerProductSpace}), whose norm is $\sqrt{x^\top P x}$, one has
    $\langle A x, x \rangle = x^\top P A x$.  By \cref{thm:logNorm-weightedEuclidean-le-iff},
    $x^\top P A x \le \mu_{2,P^{1/2}}(A)$ whenever $x^\top P x = 1$.  On a finite-dimensional
    inner product space the log norm is an eigenvalue of the symmetric part $S = (A + A^*)/2$,
    where $A^*$ is the adjoint; at an eigenvector $x$ for it with $x^\top P x = 1$,
    $x^\top P A x = \langle S x, x \rangle = \mu_{2,P^{1/2}}(A)$. -/)]
theorem logNorm_weightedEuclidean_isGreatest_quadratic {P : Matrix n n ℝ} (hP : P.PosDef)
    (A : Matrix n n ℝ) :
    IsGreatest ((fun x => x ⬝ᵥ ((P * A) *ᵥ x)) '' {x | x ⬝ᵥ (P *ᵥ x) = 1})
      ((weightedEuclidean hP).logNorm A) := by
  set T := (weightedEuclidean hP).toContinuousLinearMap A
  refine ⟨?_, ?_⟩
  · -- `μ(A)` is an eigenvalue of the symmetric part `(T + T*) / 2` in the inner product `xᵀ P y`
    obtain ⟨v, hv⟩ := (logNorm_isGreatest_inner T).1.exists_hasEigenvector
    -- at an eigenvector `v`, `⟪T v, v⟫ = μ(A) ‖v‖²`
    have hTv : ⟪T v, v⟫ = (weightedEuclidean hP).logNorm A * ‖v‖ ^ 2 := by
      have h := congrArg (⟪·, v⟫) hv.apply_eq_smul
      simp only [ContinuousLinearMap.coe_coe, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply,
        Pi.add_apply, real_inner_smul_left, inner_add_left,
        ContinuousLinearMap.adjoint_inner_left, real_inner_comm (T v),
        real_inner_self_eq_norm_sq] at h
      rw [VectorNorm.logNorm]
      linarith
    have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv.2
    -- the unit vector `u = v / ‖v‖`, with `uᵀ P A u = ⟪T u, u⟫`
    set u := ‖v‖⁻¹ • v
    have hu : u.vec ⬝ᵥ ((P * A) *ᵥ u.vec) = ⟪T u, u⟫ := by
      change _ = (A *ᵥ u.vec) ⬝ᵥ (P *ᵥ u.vec)
      rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
        show Pᵀ = P by simpa using hP.isHermitian.eq, dotProduct_comm]
    refine ⟨u.vec, ?_, ?_⟩
    · change ⟪u, u⟫ = 1
      rw [real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0,
        one_pow]
    · simp only [hu, u, map_smul, real_inner_smul_left, real_inner_smul_right, hTv]
      field_simp
  · rintro _ ⟨x, hx : x ⬝ᵥ (P *ᵥ x) = 1, rfl⟩
    simpa [hx] using (logNorm_weightedEuclidean_le_iff hP A _).1 le_rfl x

open scoped MatrixOrder in
/-- **The weighted Euclidean log norm as the least solution of an LMI**: for `P ≻ 0`,
`μ_{2,P^½}(A) = min {b : Aᵀ P + P A ⪯ 2 b P}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.7,
equation (3.25b). -/
@[blueprint "ctds:eq:mu2:LMI"
  (title := "The weighted Euclidean log norm as a least LMI bound")
  (statement := /-- For $P \succ 0$ and $A \in \mathbb{R}^{n \times n}$, the log norm
    (\cref{def:vectorNorm-logNorm}) of $A$ in the weighted Euclidean norm
    (\cref{def:vectorNorm-weightedEuclidean}) is
    \[ \mu_{2,P^{1/2}}(A) = \min\bigl\{ b \in \mathbb{R} :
      A^\top P + P A \preceq 2 b P \bigr\}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~3.7,
    equation~(3.25b). -/)
  (proof := /-- By \cref{thm:logNorm-weightedEuclidean-le-iff-lmi}, $b$ satisfies
    $A^\top P + P A \preceq 2 b P$ if and only if $\mu_{2,P^{1/2}}(A) \le b$; so
    $\mu_{2,P^{1/2}}(A)$ satisfies it and is below every $b$ that does. -/)]
theorem logNorm_weightedEuclidean_isLeast_lmi {P : Matrix n n ℝ} (hP : P.PosDef)
    (A : Matrix n n ℝ) :
    IsLeast {b | Aᵀ * P + P * A ≤ (2 * b) • P} ((weightedEuclidean hP).logNorm A) :=
  ⟨(logNorm_weightedEuclidean_le_iff_lmi hP A _).1 le_rfl,
    fun b hb => (logNorm_weightedEuclidean_le_iff_lmi hP A b).2 hb⟩

omit [Nonempty n] in
open scoped MatrixOrder in
/-- **The Stein contractivity LMI**: for `P ≻ 0` and `b ∈ ℝ`, `‖A‖_{2,P^½} ≤ |b|` iff
`Aᵀ P A ⪯ b² P`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (3.26). -/
@[blueprint "ctds:eq:equivalence:Stein-contractivity-LMI"
  (title := "The Stein contractivity LMI")
  (statement := /-- For $P \succ 0$, $A \in \mathbb{R}^{n \times n}$ and $b \in \mathbb{R}$, the
    induced norm (\cref{def:vectorNorm-opNorm}) of $A$ in the weighted Euclidean norm
    (\cref{def:vectorNorm-weightedEuclidean}) satisfies
    \[ \|A\|_{2,P^{1/2}} \le |b| \iff A^\top P A \preceq b^2 P. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(3.26). -/)
  (proof := /-- If $A^\top P A \preceq b^2 P = |b|^2 P$, then $|b| \ge 0$ satisfies the LMI of
    \cref{ctds:eq:norm2:LMI}, so $\|A\|_{2,P^{1/2}} \le |b|$.  Conversely, by
    \cref{ctds:eq:norm2:LMI}, $A^\top P A \preceq \|A\|_{2,P^{1/2}}^2 P \preceq b^2 P$, as
    $P \succeq 0$ and $0 \le \|A\|_{2,P^{1/2}} \le |b|$. -/)]
theorem opNorm_weightedEuclidean_le_iff_lmi {P : Matrix n n ℝ} (hP : P.PosDef)
    (A : Matrix n n ℝ) (b : ℝ) :
    (weightedEuclidean hP).opNorm A ≤ |b| ↔ Aᵀ * P * A ≤ b ^ 2 • P := by
  have hA := (opNorm_weightedEuclidean_isLeast_lmi hP A).1
  refine ⟨fun h => ?_, fun h =>
    (opNorm_weightedEuclidean_isLeast_lmi hP A).2 ⟨abs_nonneg b, by rwa [sq_abs]⟩⟩
  -- `Aᵀ P A ⪯ ‖A‖² P ⪯ b² P`, as `P ⪰ 0` and `‖A‖² ≤ b²`
  refine hA.2.trans ?_
  rw [Matrix.le_iff, ← sub_smul]
  exact hP.posSemidef.smul (sub_nonneg.2 (by simpa using pow_le_pow_left₀ hA.1 h 2))

/-- **The weighted Euclidean log norm as a generalized eigenvalue**: for `P ≻ 0`,
`μ_{2,P^½}(A)` is the largest `λ ∈ ℝ` with `det(P A + Aᵀ P - 2 λ P) = 0`, the largest eigenvalue
of the symmetric-definite pencil `((P A + Aᵀ P) / 2, P)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 3.8,
equation (3.29). -/
@[blueprint "ctds:eq:mu2-generalized-eigenvalue"
  (title := "The weighted Euclidean log norm as a generalized eigenvalue")
  (statement := /-- For $P \succ 0$ and $A \in \mathbb{R}^{n \times n}$, the log norm
    (\cref{def:vectorNorm-logNorm}) of $A$ in the weighted Euclidean norm
    (\cref{def:vectorNorm-weightedEuclidean}) is
    \[ \mu_{2,P^{1/2}}(A) = \max\bigl\{ \lambda \in \mathbb{R} :
      \det\bigl(P A + A^\top P - 2 \lambda P\bigr) = 0 \bigr\}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Remark~3.8,
    equation~(3.29). -/)
  (proof := /-- Let $M = \frac{1}{2} (P A P^{-1} + A^\top)$.  Then
    $P A + A^\top P - 2 \lambda P = 2 (M - \lambda I) P$ and $\det P \ne 0$, so the $\lambda$ with
    $\det(P A + A^\top P - 2 \lambda P) = 0$ are exactly the real eigenvalues of $M$, and their
    greatest is $\mu_{2,P^{1/2}}(A)$ by \cref{thm:logNorm-weightedEuclidean-isGreatest}. -/)]
theorem logNorm_weightedEuclidean_isGreatest_det {P : Matrix n n ℝ} (hP : P.PosDef)
    (A : Matrix n n ℝ) :
    IsGreatest {a : ℝ | (P * A + Aᵀ * P - (2 * a) • P).det = 0}
      ((weightedEuclidean hP).logNorm A) := by
  have hdet : P.det ≠ 0 := hP.det_pos.ne'
  convert logNorm_weightedEuclidean_isGreatest hP A using 1
  ext a
  -- `P A + Aᵀ P - 2 a P = -2 (a I - M) P` with `M = (P A P⁻¹ + Aᵀ) / 2`
  have hfac : P * A + Aᵀ * P - (2 * a) • P =
      (-2 : ℝ) • ((algebraMap ℝ (Matrix n n ℝ) a - (2⁻¹ : ℝ) • (P * A * P⁻¹ + Aᵀ)) * P) := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.add_mul, Matrix.mul_assoc (P * A), nonsing_inv_mul P hdet.isUnit,
      Matrix.mul_one]
    module
  rw [mem_ofPred_eq, hfac, det_smul, det_mul, spectrum.mem_iff, isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]
  simp [hdet]

/-! ### Row-scaled matrices: log norms and induced norms over a hypercube of scalings

`diagonal d * A` multiplies the `i`-th row of `A` by `dᵢ`; the scalings `d ∈ [0, 1]ⁿ` form a
hypercube, and `diagonal d * A` ranges over a polytope with the vertices `diagonal d * A`,
`d ∈ {0, 1}ⁿ`.  The ℓ¹ and ℓ∞ log norms and induced norms reach their maximum over the hypercube at
one or two of its vertices. -/

omit [Nonempty n] in
/-- Scaling the rows of `A` by `d ∈ [0, 1]ⁿ` does not increase the absolute value of an entry. -/
private lemma abs_diagonal_mul_apply_le {d : n → ℝ} (hd : d ∈ Icc 0 1) (A : Matrix n n ℝ)
    (i j : n) : |(diagonal d * A) i j| ≤ |A i j| := by
  rw [diagonal_mul, abs_mul, abs_of_nonneg (hd.1 i)]
  exact mul_le_of_le_one_left (abs_nonneg _) (hd.2 i)

/-- **The largest ℓ¹ log norm of a row-scaled matrix**: over `d ∈ [0, 1]ⁿ`, the largest value of
`μ₁([d] A)` is `max {μ₁(A), μ₁(A - I ∘ A)}`, where `I ∘ A` is the diagonal part of `A`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.35,
equation (3.63). -/
@[blueprint "ctds:eq:diagonal-scaling:ell1"
  (title := "The largest $\\ell_1$ log norm of a row-scaled matrix")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$, the $\ell_1$ log norm
    (\cref{def:vectorNorm-logNorm}, \cref{def:vectorNorm-lpNorm}) satisfies
    \[ \max_{d \in [0,1]^n} \mu_1([d] A) = \max\bigl\{ \mu_1(A),\ \mu_1(A - I_n \circ A)
      \bigr\}, \]
    where $I_n \circ A$ is the entrywise product, the diagonal part of $A$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~3.35,
    equation~(3.63). -/)
  (proof := /-- For each column $j$ write $u_j = a_{jj} + \sum_{i \ne j} |a_{ij}|$ and
    $v_j = \sum_{i \ne j} |a_{ij}|$, so that $\mu_1(A) = \max_j u_j$,
    $\mu_1(A - I_n \circ A) = \max_j v_j$ and $u_j - v_j = a_{jj}$ (\cref{thm:logNorm-l1}).  As
    $d_i \ge 0$, \cref{thm:logNorm-l1} gives
    $\mu_1([d] A) = \max_j \bigl( d_j a_{jj} + \sum_{i \ne j} d_i |a_{ij}| \bigr)$.  The $j$-th
    term is affine in $d$ with nonnegative coefficients $|a_{ij}|$ for $i \ne j$, so its maximum
    over $[0,1]^n$ takes $d_i = 1$ for $i \ne j$ and $d_j = 1$ or $d_j = 0$ according to the sign
    of $a_{jj}$: it is $u_j$ if $a_{jj} \ge 0$ and $v_j$ if $a_{jj} < 0$, that is,
    $\max\{u_j, v_j\}$.  Exchanging the two maxima,
    $\max_d \mu_1([d] A) = \max_j \max\{u_j, v_j\} = \max\{\max_j u_j, \max_j v_j\}$.  The
    maximum is attained at $d = \mathbb{1}_n$ if $\mu_1(A)$ is the larger, and otherwise at
    $d = \mathbb{1}_n - e_j$ for a column $j$ with $v_j = \mu_1(A - I_n \circ A)$: its $j$-th term
    is $v_j$. -/)]
theorem logNorm_l1_rowScaling_isGreatest (A : Matrix n n ℝ) :
    IsGreatest ((fun d => (lpNorm ℝ 1).logNorm (diagonal d * A)) '' Icc 0 1)
      (max ((lpNorm ℝ 1).logNorm A) ((lpNorm ℝ 1).logNorm (A - (1 : Matrix n n ℝ) ⊙ A))) := by
  -- column sums `uⱼ = aⱼⱼ + vⱼ` and `vⱼ = ∑_{i ≠ j} |aᵢⱼ|`, with `μ₁(A) = maxⱼ uⱼ`
  set v : n → ℝ := fun j => ∑ i ∈ Finset.univ.erase j, |A i j|
  -- `A - I ∘ A` has zero diagonal and the off-diagonal entries of `A`, so `μ₁(A - I ∘ A) = maxⱼ vⱼ`
  have hv : (lpNorm ℝ 1).logNorm (A - (1 : Matrix n n ℝ) ⊙ A) =
      Finset.univ.sup' Finset.univ_nonempty v := by
    rw [logNorm_l1]
    refine Finset.sup'_congr Finset.univ_nonempty rfl fun j _ => ?_
    simp only [Matrix.sub_apply, Matrix.hadamard_apply, Matrix.one_apply_eq, one_mul, sub_self,
      zero_add, v]
    exact Finset.sum_congr rfl fun i hi => by
      simp [Matrix.one_apply_ne (Finset.ne_of_mem_erase hi)]
  -- the `j`-th column term of `μ₁([d] A)` is at most `max {uⱼ, vⱼ}`
  have hle (d : n → ℝ) (hd : d ∈ Icc 0 1) :
      (lpNorm ℝ 1).logNorm (diagonal d * A) ≤
        max ((lpNorm ℝ 1).logNorm A) ((lpNorm ℝ 1).logNorm (A - (1 : Matrix n n ℝ) ⊙ A)) := by
    rw [logNorm_l1, Finset.sup'_le_iff]
    intro j _
    have hu : A j j + v j ≤ (lpNorm ℝ 1).logNorm A := by
      rw [logNorm_l1]
      exact Finset.le_sup' (fun j => A j j + v j) (Finset.mem_univ j)
    have hvj : v j ≤ (lpNorm ℝ 1).logNorm (A - (1 : Matrix n n ℝ) ⊙ A) :=
      hv ▸ Finset.le_sup' v (Finset.mem_univ j)
    have hs : ∑ i ∈ Finset.univ.erase j, |(diagonal d * A) i j| ≤ v j :=
      Finset.sum_le_sum fun i _ => abs_diagonal_mul_apply_le hd A i j
    rw [diagonal_mul]
    rcases le_total 0 (A j j) with h | h
    · exact le_max_of_le_left (by linarith [mul_le_of_le_one_left h (hd.2 j)])
    · exact le_max_of_le_right (by linarith [mul_nonpos_of_nonneg_of_nonpos (hd.1 j) h])
  refine ⟨?_, by rintro _ ⟨d, hd, rfl⟩; exact hle d hd⟩
  rcases le_total ((lpNorm ℝ 1).logNorm (A - (1 : Matrix n n ℝ) ⊙ A))
    ((lpNorm ℝ 1).logNorm A) with h | h
  · -- `μ₁(A)` is the larger: take `d = 𝟙`
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [max_eq_left h]⟩
  · -- `μ₁(A - I ∘ A) = vⱼ` is the larger: take `d = 𝟙 - eⱼ`, whose `j`-th column term is `vⱼ`
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
    set d : n → ℝ := Function.update 1 j 0
    have hd : d ∈ Icc 0 1 := ⟨fun i => by by_cases hij : i = j <;> simp [d, hij],
      fun i => by by_cases hij : i = j <;> simp [d, hij]⟩
    refine ⟨d, hd, le_antisymm (hle d hd) ?_⟩
    rw [max_eq_right h, hv, hj]
    dsimp only
    rw [logNorm_l1]
    refine Finset.le_sup'_of_le _ (Finset.mem_univ j) (le_of_eq ?_)
    simp only [diagonal_mul, d, Function.update_self, zero_mul, zero_add, v]
    exact Finset.sum_congr rfl fun i hi => by
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- **The largest ℓ∞ log norm of a row-scaled matrix**: over `d ∈ [0, 1]ⁿ`, the largest value of
`μ∞([d] A)` is `max {0, μ∞(A)}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.35,
equation (3.64). -/
@[blueprint "ctds:eq:diagonal-scaling:ellinfty"
  (title := "The largest $\\ell_\\infty$ log norm of a row-scaled matrix")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$, the $\ell_\infty$ log norm
    (\cref{def:vectorNorm-logNorm}, \cref{def:vectorNorm-lpNorm}) satisfies
    \[ \max_{d \in [0,1]^n} \mu_\infty([d] A) = \max\bigl\{ 0,\ \mu_\infty(A) \bigr\}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~3.35,
    equation~(3.64). -/)
  (proof := /-- Write $r_i(A) = a_{ii} + \sum_{j \ne i} |a_{ij}|$ for the $i$-th row sum of the
    Metzler majorant, so that $\mu_\infty(A) = \max_i r_i(A)$ (\cref{thm:logNorm-linfty}).  As
    $d_i \ge 0$ and $([d] A)_{ij} = d_i a_{ij}$, the $i$-th row sum for $[d] A$ is $d_i r_i(A)$,
    so $\mu_\infty([d] A) = \max_i d_i r_i(A)$.  The terms are decoupled, each depending on its own
    $d_i$, and $\max_{d_i \in [0,1]} d_i r_i(A) = \max\{r_i(A), 0\}$; hence
    $\max_d \mu_\infty([d] A) = \max_i \max\{r_i(A), 0\} = \max\{\mu_\infty(A), 0\}$, attained at
    $d = \mathbb{1}_n$ if $\mu_\infty(A) \ge 0$ and at $d = \mathbb{0}_n$ otherwise. -/)]
theorem logNorm_linfty_rowScaling_isGreatest (A : Matrix n n ℝ) :
    IsGreatest ((fun d => (lpNorm ℝ ∞).logNorm (diagonal d * A)) '' Icc 0 1)
      (max 0 ((lpNorm ℝ ∞).logNorm A)) := by
  refine ⟨?_, ?_⟩
  · rcases le_total 0 ((lpNorm ℝ ∞).logNorm A) with h | h
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [max_eq_right h]⟩
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [max_eq_left h]; simp [logNorm_linfty]⟩
  rintro _ ⟨d, hd, rfl⟩
  dsimp only
  rw [logNorm_linfty, Finset.sup'_le_iff]
  intro i _
  have hr : A i i + ∑ j ∈ Finset.univ.erase i, |A i j| ≤ (lpNorm ℝ ∞).logNorm A := by
    rw [logNorm_linfty]
    exact Finset.le_sup' (fun i => A i i + ∑ j ∈ Finset.univ.erase i, |A i j|) (Finset.mem_univ i)
  -- the `i`-th row sum of the Metzler majorant of `[d] A` is `dᵢ rᵢ(A)`
  rw [show (diagonal d * A) i i + ∑ j ∈ Finset.univ.erase i, |(diagonal d * A) i j| =
      d i * (A i i + ∑ j ∈ Finset.univ.erase i, |A i j|) by
    simp only [diagonal_mul, abs_mul, abs_of_nonneg (hd.1 i), mul_add, Finset.mul_sum]]
  rcases le_total 0 (A i i + ∑ j ∈ Finset.univ.erase i, |A i j|) with h | h
  · exact (mul_le_of_le_one_left h (hd.2 i)).trans (hr.trans (le_max_right _ _))
  · exact (mul_nonpos_of_nonneg_of_nonpos (hd.1 i) h).trans (le_max_left _ _)

/-- **The largest ℓ¹ induced norm of a row-scaled matrix**: over `d ∈ [0, 1]ⁿ`, the largest value
of `‖[d] A‖₁` is `‖A‖₁`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.35. -/
@[blueprint "ctds:lemma:lognorm-mult-weighted-matrix:opNorm-l1"
  (title := "The largest $\\ell_1$ induced norm of a row-scaled matrix")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$, the $\ell_1$ induced norm
    (\cref{def:vectorNorm-opNorm}, \cref{def:vectorNorm-lpNorm}) satisfies
    \[ \max_{d \in [0,1]^n} \|[d] A\|_1 = \|A\|_1. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~3.35. -/)
  (proof := /-- By \cref{ctds:table:lognorms:opNorm-l1}, as $d_i \ge 0$,
    $\|[d] A\|_1 = \max_j \sum_i d_i |a_{ij}| \le \max_j \sum_i |a_{ij}| = \|A\|_1$, with
    equality at $d = \mathbb{1}_n$. -/)]
theorem opNorm_l1_rowScaling_isGreatest (A : Matrix n n ℝ) :
    IsGreatest ((fun d => (lpNorm ℝ 1).opNorm (diagonal d * A)) '' Icc 0 1)
      ((lpNorm ℝ 1).opNorm A) := by
  refine ⟨⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩, ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  dsimp only
  rw [opNorm_l1, opNorm_l1]
  exact Finset.sup'_mono_fun fun j _ =>
    Finset.sum_le_sum fun i _ => abs_diagonal_mul_apply_le hd A i j

/-- **The largest ℓ∞ induced norm of a row-scaled matrix**: over `d ∈ [0, 1]ⁿ`, the largest value
of `‖[d] A‖∞` is `‖A‖∞`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.35. -/
@[blueprint "ctds:lemma:lognorm-mult-weighted-matrix:opNorm-linfty"
  (title := "The largest $\\ell_\\infty$ induced norm of a row-scaled matrix")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$, the $\ell_\infty$ induced norm
    (\cref{def:vectorNorm-opNorm}, \cref{def:vectorNorm-lpNorm}) satisfies
    \[ \max_{d \in [0,1]^n} \|[d] A\|_\infty = \|A\|_\infty. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~3.35. -/)
  (proof := /-- By \cref{ctds:table:lognorms:opNorm-linfty}, as $d_i \ge 0$,
    $\|[d] A\|_\infty = \max_i d_i \sum_j |a_{ij}| \le \max_i \sum_j |a_{ij}| = \|A\|_\infty$, with
    equality at $d = \mathbb{1}_n$. -/)]
theorem opNorm_linfty_rowScaling_isGreatest (A : Matrix n n ℝ) :
    IsGreatest ((fun d => (lpNorm ℝ ∞).opNorm (diagonal d * A)) '' Icc 0 1)
      ((lpNorm ℝ ∞).opNorm A) := by
  refine ⟨⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩, ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  dsimp only
  rw [opNorm_linfty, opNorm_linfty]
  exact Finset.sup'_mono_fun fun i _ =>
    Finset.sum_le_sum fun j _ => abs_diagonal_mul_apply_le hd A i j

end Matrix
