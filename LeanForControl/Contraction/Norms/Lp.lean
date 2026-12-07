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
# `Contraction.Norms.Lp` — log norms of matrices for the ℓᵖ norms

Explicit formulas for the log norm `N.logNorm A` of a matrix `A ∈ ℝⁿˣⁿ` in the ℓᵖ norms
`lpNorm ℝ p`, plain or weighted (`Contraction/Norms/Defs.lean`, `WeightedNorm.lean`); `λ_max` is
`Matrix.lambdaMax` (`MatrixAlgebra/Spectrum.lean`) and the Metzler majorant `|A|_M` is in
`MatrixAlgebra/Metzler.lean`.

* `VectorNorm.logNorm_weighted_le_iff_pairing` — for any norm `N`, any regular pairing of `N` and
  an invertible `R`, `μ(A) ≤ c` in `x ↦ N (R x)` iff `⟦R A x; R x⟧ ≤ c N(R x)²` for all `x`
  (explicit with the sign and max pairings of `LpPairings.lean`).
* `Matrix.logNorm_linfty`, `Matrix.logNorm_l1` — `μ_∞(A) = maxᵢ (aᵢᵢ + ∑_{j ≠ i} |aᵢⱼ|)` and
  `μ_1(A) = maxⱼ (aⱼⱼ + ∑_{i ≠ j} |aᵢⱼ|)`; `Matrix.logNorm_toCLM` is the ℓ∞ formula for a matrix
  acting on `n → ℝ`, the form a Jacobian meets.
* `Matrix.logNorm_l1_diagonal`, `Matrix.logNorm_linfty_diagonal` — the log norms in the diagonally
  weighted ℓ¹ and ℓ∞ norms `weightedL1 hη`, `weightedLinfty hη`;
  `Matrix.logNorm_l1_diagonal_le_iff`, `Matrix.logNorm_linfty_diagonal_le_iff` — as linear
  inequalities `ηᵀ |A|_M ≤ b ηᵀ` and `|A|_M η ≤ b η`; so their sublevel sets in `η` are convex.
* `Matrix.logNorm_weightedEuclidean_le_iff`, `Matrix.logNorm_weightedEuclidean_eq_lambdaMax` — for
  `P ≻ 0` and the norm `weightedEuclidean hP` (`√(xᵀ P x)`): `μ(A) ≤ c` iff `vᵀ P A v ≤ c vᵀ P v`,
  and `μ(A) = λ_max((P A P⁻¹ + Aᵀ) / 2)`.  Both come from the inner-product results in
  `LogNorm.lean`.
* `Matrix.logNorm_weightedEuclidean_le_iff_lmi` — the LMI form `μ(A) ≤ b ⟺ Aᵀ P + P A ⪯ 2 b P`;
  so its sublevel sets in `P` are convex.
* `Matrix.logNorm_euclidean_le_iff`, `Matrix.logNorm_euclidean_eq_lambdaMax` — the Euclidean norm
  `lpNorm ℝ 2`, the case `P = I` (`VectorNorm.weightedEuclidean_one`): `μ_2(A) ≤ c` iff
  `vᵀ A v ≤ c vᵀ v`, and `μ_2(A) = λ_max((A + Aᵀ) / 2)`.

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

/-! ### Diagonally weighted ℓ¹ and ℓ∞ log norms -/

omit [Nonempty n] in
/-- The inverse of a diagonal weight. -/
private lemma inv_diagonal_of_ne {d : n → ℝ} (hd : ∀ i, d i ≠ 0) :
    (diagonal d)⁻¹ = diagonal fun i => (d i)⁻¹ :=
  inv_eq_right_inv (by simp [diagonal_mul_diagonal, mul_inv_cancel₀ (hd _)])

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
  constructor <;> intro h <;> nlinarith [hη j]

/-- **The diagonally weighted ℓ∞ log norm as a linear inequality**: for `η > 0`,
`μ_{∞,[η]⁻¹}(A) ≤ b` iff `|A|_M η ≤ b η`. -/
@[blueprint "thm:logNorm-linfty-diagonal-le-iff"
  (title := "The diagonally weighted $\\ell_\\infty$ log norm as a linear inequality")
  (statement := /-- For $\eta \in \mathbb{R}^n_{>0}$, the log norm
    (\cref{def:vectorNorm-logNorm}) in the diagonally weighted $\ell_\infty$ norm
    (\cref{def:vectorNorm-weightedLinfty}) satisfies $\mu_{\infty,[\eta]^{-1}}(A) \le b$ if and
    only if $|A|_{\mathrm{M}} \, \eta \le b \, \eta$ entrywise. -/)
  (proof := /-- Multiply the $i$-th term of \cref{thm:logNorm-linfty-diagonal} by
    $\eta_i > 0$. -/)]
theorem logNorm_linfty_diagonal_le_iff {η : n → ℝ} (hη : ∀ i, 0 < η i) (A : Matrix n n ℝ)
    (b : ℝ) :
    (weightedLinfty hη).logNorm A ≤ b ↔ ∀ i, ∑ j, metzlerMajorant A i j * η j ≤ b * η i := by
  rw [logNorm_linfty_diagonal hη, Finset.sup'_le_iff]
  refine forall_congr' fun i => ?_
  have hsum : ∑ j, metzlerMajorant A i j * η j =
      η i * (A i i + ∑ j ∈ Finset.univ.erase i, |A i j| * η j / η i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), mul_add, Finset.mul_sum]
    congr 1
    · simp [metzlerMajorant, mul_comm]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have := (hη i).ne'
      simp only [metzlerMajorant, ite_eq_right (Finset.ne_of_mem_erase hj).symm]
      field_simp
  simp only [Finset.mem_univ, true_implies, hsum]
  constructor <;> intro h <;> nlinarith [hη i]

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
  have hpos (i : n) : 0 < (a • η + c • ζ) i := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha
    · simpa [show c = 1 by linarith] using hζ i
    · exact add_pos_of_pos_of_nonneg (mul_pos ha (hη i)) (mul_nonneg hc (hζ i).le)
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
  (proof := /-- By \cref{thm:logNorm-linfty-diagonal-le-iff} the set is cut out by the linear
    inequalities $|A|_{\mathrm{M}} \, \eta \le b \, \eta$ within the convex cone $\eta > 0$. -/)]
theorem convex_setOf_logNorm_weightedLinfty_le (A : Matrix n n ℝ) (b : ℝ) :
    Convex ℝ {η : n → ℝ | ∃ hη : ∀ i, 0 < η i, (weightedLinfty hη).logNorm A ≤ b} := by
  rintro η ⟨hη, hηb⟩ ζ ⟨hζ, hζb⟩ a c ha hc hac
  have hpos (i : n) : 0 < (a • η + c • ζ) i := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha
    · simpa [show c = 1 by linarith] using hζ i
    · exact add_pos_of_pos_of_nonneg (mul_pos ha (hη i)) (mul_nonneg hc (hζ i).le)
  refine ⟨hpos, (logNorm_linfty_diagonal_le_iff hpos A b).2 fun i => ?_⟩
  have h₁ := (logNorm_linfty_diagonal_le_iff hη A b).1 hηb i
  have h₂ := (logNorm_linfty_diagonal_le_iff hζ A b).1 hζb i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    mul_left_comm _ a, mul_left_comm _ c, ← Finset.mul_sum]
  nlinarith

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

end Matrix
