import LeanForControl.Contraction.Norms.NormDesign.Quasiconvex
import LeanForControl.MatrixAlgebra.PerronFrobenius
import LeanForControl.Contraction.Norms.OneSidedLipschitz

/-!
# Optimal norms via Perron eigenvectors

Positive right and left Perron eigenvectors give `ε`-optimal, and for irreducible matrices optimal,
diagonally weighted ℓₚ norms of nonnegative matrices and log norms of Metzler matrices, with closed
forms for `p = 1, 2, ∞`.
-/

open Matrix

/-! ### Design of norms via Perron eigenvectors -/

namespace Matrix

open Filter Topology
open VectorNorm (lpNorm weightedEuclidean weightedL1 weightedLinfty)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The spectral radius is nonnegative. -/
private lemma realSpectralRadius_nonneg (A : Matrix n n ℝ) : 0 ≤ A.realSpectralRadius :=
  Real.sSup_nonneg fun _ ⟨ν, _, h⟩ => h ▸ norm_nonneg ν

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

/-- A Metzler matrix has a nonnegative shift `M + γ • 1`. -/
private lemma exists_add_smul_one_nonneg {M : Matrix n n ℝ} (hM : M.IsMetzler) :
    ∃ γ : ℝ, ∀ i j, 0 ≤ (M + γ • (1 : Matrix n n ℝ)) i j := by
  refine ⟨∑ k, |M k k|, fun i j => ?_⟩
  by_cases hij : i = j
  · subst hij
    have := Finset.single_le_sum (f := fun k => |M k k|) (fun k _ => abs_nonneg _)
      (Finset.mem_univ i)
    simpa using (by linarith [neg_abs_le (M i i)] : 0 ≤ M i i + ∑ k, |M k k|)
  · simpa [hij] using hM i j hij

omit [Fintype n] [DecidableEq n] in
/-- A nonnegative matrix is its own entrywise absolute value. -/
private lemma IsNonnegative.map_abs_eq_self {A : Matrix n n ℝ} (hA : A.IsNonnegative) :
    A.map (fun a => |a|) = A :=
  ext fun i j => abs_of_nonneg (hA i j)

omit [Fintype n] [DecidableEq n] in
/-- For `δ ≥ 0` the matrix `δ 𝟙 𝟙ᵀ` is nonnegative. -/
private lemma isNonnegative_smul_vecMulVec_one {δ : ℝ} (hδ : 0 ≤ δ) :
    (δ • vecMulVec 1 1 : Matrix n n ℝ).IsNonnegative := fun i j => by
  simpa [vecMulVec] using hδ

open scoped Matrix.Norms.Operator in
/-- **The spectral radius does not jump up**: for every `ε > 0`, `ρ(B + δ C) ≤ ρ(B) + ε` for all
small `δ`.  By Gelfand's formula some power has `‖Bᵏ‖ < (ρ(B) + ε)ᵏ`; this persists for `B + δ C`
by continuity, and `ρ(B + δ C)ᵏ ≤ ‖(B + δ C)ᵏ‖`. -/
private lemma eventually_realSpectralRadius_add_smul_le (B C : Matrix n n ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), (B + δ • C).realSpectralRadius ≤ B.realSpectralRadius + ε := by
  set r := B.realSpectralRadius + ε
  have hr : 0 < r := add_pos_of_nonneg_of_pos (realSpectralRadius_nonneg B) hε
  -- Gelfand's formula: `‖B_ℂᵏ‖ < rᵏ` for some `k ≥ 1`
  have hlt : spectralRadius ℂ B.complexify < ENNReal.ofReal r := by
    rw [← ofReal_realSpectralRadius]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).2 (lt_add_of_pos_right _ hε)
  obtain ⟨k, hk, hk1⟩ := (((spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius
    B.complexify).eventually (gt_mem_nhds hlt)).and (eventually_ge_atTop 1)).exists
  rw [one_div, ENNReal.rpow_inv_lt_iff (by exact_mod_cast hk1), ENNReal.rpow_natCast,
    ← ENNReal.ofReal_pow hr.le, ← eNorm_eq_nnNorm, ← ofReal_norm,
    ENNReal.ofReal_lt_ofReal_iff (pow_pos hr k)] at hk
  -- it persists near `δ = 0`
  have hcont : Continuous fun δ : ℝ => ‖(B + δ • C).complexify ^ k‖ := by
    simp only [complexify_add, complexify_smul]
    fun_prop
  filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds (by simpa using hk))] with δ hδ
  -- `ρ(X)ᵏ ≤ ρ(Xᵏ) ≤ ‖X_ℂᵏ‖`
  have hX : (B + δ • C).realSpectralRadius ^ k ≤ ‖(B + δ • C).complexify ^ k‖ := by
    rw [← ENNReal.ofReal_le_ofReal_iff (norm_nonneg _),
      ENNReal.ofReal_pow (realSpectralRadius_nonneg _), ofReal_realSpectralRadius, ofReal_norm,
      eNorm_eq_nnNorm]
    exact (spectrum.spectralRadius_pow_le _ k (by omega)).trans (spectralRadius_le_nnNorm _)
  exact ((pow_lt_pow_iff_left₀ (realSpectralRadius_nonneg _) hr.le (by omega)).1
    (hX.trans_lt hδ)).le

/-- **The upper bound for diagonally weighted ℓᵖ norms from positive Perron eigenvectors**: if
`A ≥ 0` has positive right and left eigenvectors `v`, `w` for `ρ(A)`, then
`‖A‖_{p,[η]} ≤ ρ(A)` for `ηᵢ = wᵢ^{1/p} / vᵢ^{1/q}`. -/
private lemma opNorm_weighted_lpNorm_diagonal_le {A : Matrix n n ℝ} (hA : A.IsNonnegative)
    {v w : n → ℝ} (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i)
    (hAv : A *ᵥ v = A.realSpectralRadius • v) (hwA : w ᵥ* A = A.realSpectralRadius • w)
    (p q : ENNReal) [Fact (1 ≤ p)] [p.HolderConjugate q]
    (hη : IsUnit (diagonal fun i => w i ^ (p⁻¹).toReal / v i ^ (q⁻¹).toReal)) :
    ((lpNorm ℝ p).weighted hη).opNorm A ≤ A.realSpectralRadius := by
  set ρ := A.realSpectralRadius
  have hρ : 0 ≤ ρ := realSpectralRadius_nonneg A
  -- the exponents are `1/p` and `1 - 1/p`
  have hq : (q⁻¹).toReal = 1 - p.toReal⁻¹ := by
    rw [← ENNReal.HolderConjugate.one_sub_inv p q,
      ENNReal.toReal_sub_of_le (ENNReal.inv_le_one.2 Fact.out) ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_inv]
  rw [VectorNorm.opNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ hρ fun x => ?_
  rw [VectorNorm.toContinuousLinearMap_apply, WithVectorNorm.norm_of, WithVectorNorm.norm_def]
  generalize x.vec = y
  rw [VectorNorm.weighted_apply, VectorNorm.weighted_apply, VectorNorm.lpNorm_apply,
    VectorNorm.lpNorm_apply]
  -- the triangle inequality, row by row: `|(A y)ᵢ| ≤ ∑ⱼ aᵢⱼ vⱼ uⱼ` with `uⱼ = |yⱼ| / vⱼ`
  set u : n → ℝ := fun j => |y j| / v j
  have hu (j : n) : 0 ≤ u j := div_nonneg (abs_nonneg _) (hv j).le
  have hrow (i : n) : |(A *ᵥ y) i| ≤ ∑ j, A i j * v j * u j :=
    calc |(A *ᵥ y) i| ≤ ∑ j, |A i j * y j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, A i j * v j * u j := Finset.sum_congr rfl fun j _ => by
        rw [abs_mul, abs_of_nonneg (hA i j), mul_assoc, mul_div_cancel₀ _ (hv j).ne']
  have hAv' (i : n) : ∑ j, A i j * v j = ρ * v i := by
    simpa [mulVec, dotProduct] using congrFun hAv i
  rcases eq_or_ne p ⊤ with hp | hp
  · -- `p = ∞`, `η = v⁻¹`: `|(A y)ᵢ| / vᵢ ≤ ρ maxⱼ uⱼ`
    subst hp
    rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    simp only [mulVec_diagonal, (by simp [hq] : (q⁻¹).toReal = 1), ENNReal.inv_top,
      ENNReal.toReal_zero, Real.rpow_zero, Real.rpow_one, norm_mul, norm_div, norm_one,
      Real.norm_eq_abs, fun i => abs_of_pos (hv i)]
    have hm (j : n) : u j ≤ ⨆ j, 1 / v j * |y j| := by
      simpa [u, div_eq_inv_mul] using le_ciSup (Finite.bddAbove_range fun j => 1 / v j * |y j|) j
    refine Real.iSup_le (fun i => ?_) (mul_nonneg hρ (Real.iSup_nonneg fun j => by
      have := hv j; positivity))
    calc 1 / v i * |(A *ᵥ y) i| ≤ 1 / v i * ∑ j, A i j * v j * ⨆ j, 1 / v j * |y j| := by
          refine mul_le_mul_of_nonneg_left ((hrow i).trans (Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hm j) (mul_nonneg (hA i j) (hv j).le))) ?_
          have := hv i
          positivity
      _ = ρ * ⨆ j, 1 / v j * |y j| := by
          rw [← Finset.sum_mul, hAv' i]
          field_simp [(hv i).ne']
  · -- `1 ≤ p < ∞`: Hölder's inequality with the weights `aᵢⱼ vⱼ`
    have hP1 : 1 ≤ p.toReal := ENNReal.toReal_one ▸ ENNReal.toReal_mono hp Fact.out
    have hP : 0 < p.toReal := zero_lt_one.trans_le hP1
    rw [PiLp.norm_eq_sum hP, PiLp.norm_eq_sum hP]
    simp only [mulVec_diagonal, hq, ENNReal.toReal_inv]
    generalize p.toReal = P at hP hP1 ⊢
    set η : n → ℝ := fun i => w i ^ P⁻¹ / v i ^ (1 - P⁻¹)
    have hηpos (i : n) : 0 < η i := by have := hv i; have := hw i; positivity
    -- `ηᵢᵖ vᵢ^{p-1} = wᵢ`
    have hc (i : n) : η i ^ P * v i ^ (P - 1) = w i := by
      rw [Real.div_rpow (by have := hw i; positivity) (by have := hv i; positivity),
        ← Real.rpow_mul (hw i).le, ← Real.rpow_mul (hv i).le, inv_mul_cancel₀ hP.ne',
        Real.rpow_one, show (1 - P⁻¹) * P = P - 1 by field_simp,
        div_mul_cancel₀ _ (by have := hv i; positivity)]
    -- `|(A y)ᵢ|ᵖ ≤ (ρ vᵢ)^{p-1} ∑ⱼ aᵢⱼ vⱼ uⱼᵖ`
    have hrowP (i : n) : |(A *ᵥ y) i| ^ P ≤ (ρ * v i) ^ (P - 1) * ∑ j, A i j * v j * u j ^ P := by
      have hH := Real.inner_le_weight_mul_Lp_of_nonneg Finset.univ hP1 (fun j => A i j * v j) u
        (fun j => mul_nonneg (hA i j) (hv j).le) hu
      beta_reduce at hH
      rw [hAv' i] at hH
      have hρv : 0 ≤ ρ * v i := mul_nonneg hρ (hv i).le
      calc |(A *ᵥ y) i| ^ P ≤ (∑ j, A i j * v j * u j) ^ P :=
            Real.rpow_le_rpow (abs_nonneg _) (hrow i) hP.le
        _ ≤ ((ρ * v i) ^ (1 - P⁻¹) * (∑ j, A i j * v j * u j ^ P) ^ P⁻¹) ^ P :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun j _ =>
              mul_nonneg (mul_nonneg (hA i j) (hv j).le) (hu j)) hH hP.le
        _ = (ρ * v i) ^ (P - 1) * ∑ j, A i j * v j * u j ^ P := by
            have hT : 0 ≤ ∑ j, A i j * v j * u j ^ P := Finset.sum_nonneg fun j _ =>
              mul_nonneg (mul_nonneg (hA i j) (hv j).le) (Real.rpow_nonneg (hu j) _)
            rw [Real.mul_rpow (Real.rpow_nonneg hρv _) (Real.rpow_nonneg hT _),
              ← Real.rpow_mul hρv, ← Real.rpow_mul hT, inv_mul_cancel₀ hP.ne', Real.rpow_one,
              show (1 - P⁻¹) * P = P - 1 by field_simp]
    have hsum : ∑ i, ‖η i * (A *ᵥ y) i‖ ^ P ≤ ρ ^ P * ∑ j, ‖η j * y j‖ ^ P :=
      calc ∑ i, ‖η i * (A *ᵥ y) i‖ ^ P = ∑ i, η i ^ P * |(A *ᵥ y) i| ^ P := by
            simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (hηpos _),
              Real.mul_rpow (hηpos _).le (abs_nonneg _)]
        _ ≤ ∑ i, η i ^ P * ((ρ * v i) ^ (P - 1) * ∑ j, A i j * v j * u j ^ P) := by
            exact Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (hrowP i) (Real.rpow_nonneg (hηpos i).le P)
        _ = ρ ^ (P - 1) * ∑ j, (w ᵥ* A) j * v j * u j ^ P := by
            simp only [vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            rw [Real.mul_rpow hρ (hv i).le, ← hc i]
            ring
        _ = ρ ^ P * ∑ j, ‖η j * y j‖ ^ P := by
            rw [hwA, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hy : |y j| = v j * u j := (mul_div_cancel₀ _ (hv j).ne').symm
            have hρP : ρ ^ P = ρ ^ (P - 1) * ρ := by
              conv_lhs => rw [← sub_add_cancel P 1]
              exact Real.rpow_add_one' hρ (by linarith)
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hηpos j), hy,
              Real.mul_rpow (hηpos j).le (mul_nonneg (hv j).le (hu j)),
              Real.mul_rpow (hv j).le (hu j), Pi.smul_apply, smul_eq_mul, ← hc j, hρP,
              Real.rpow_sub_one (hv j).ne' P]
            field_simp [(hv j).ne']
    calc (∑ i, ‖η i * (A *ᵥ y) i‖ ^ P) ^ (1 / P) ≤ (ρ ^ P * ∑ j, ‖η j * y j‖ ^ P) ^ (1 / P) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => by positivity) hsum (by positivity)
      _ = ρ * (∑ j, ‖η j * y j‖ ^ P) ^ (1 / P) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hρ _) (Finset.sum_nonneg fun j _ => by positivity),
            ← Real.rpow_mul hρ, mul_one_div_cancel hP.ne', Real.rpow_one]

/-- **The upper bound for diagonally weighted ℓᵖ log norms from positive Perron eigenvectors**:
if a Metzler `M` has positive right and left eigenvectors `v`, `w` for `α(M)`, then
`μ_{p,[η]}(M) ≤ α(M)` for `ηᵢ = wᵢ^{1/p} / vᵢ^{1/q}`. -/
private lemma logNorm_weighted_lpNorm_diagonal_le {M : Matrix n n ℝ} (hM : M.IsMetzler)
    {v w : n → ℝ} (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i)
    (hMv : M *ᵥ v = M.spectralAbscissa • v) (hwM : w ᵥ* M = M.spectralAbscissa • w)
    (p q : ENNReal) [Fact (1 ≤ p)] [p.HolderConjugate q]
    (hη : IsUnit (diagonal fun i => w i ^ (p⁻¹).toReal / v i ^ (q⁻¹).toReal)) :
    ((lpNorm ℝ p).weighted hη).logNorm M ≤ M.spectralAbscissa := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact (logNorm_eq_spectralAbscissa_of_isEmpty _ M).le
  -- `B = M + γ I ≥ 0` has the eigenvectors `v`, `w` for `ρ(B) = α(M) + γ`
  obtain ⟨γ, hγ⟩ := exists_add_smul_one_nonneg hM
  have hρ := realSpectralRadius_add_smul_one hγ
  have hB := opNorm_weighted_lpNorm_diagonal_le hγ hv hw
    (by rw [hρ, add_mulVec, smul_mulVec, one_mulVec, hMv, add_smul])
    (by rw [hρ, vecMul_add, vecMul_smul, vecMul_one, hwM, add_smul]) p q hη
  -- `μ(M) = μ(B) - γ ≤ ‖B‖ - γ`
  set N := (lpNorm ℝ p).weighted hη
  calc N.logNorm M = N.logNorm (M + γ • 1) - γ := by
        rw [VectorNorm.logNorm, VectorNorm.logNorm, map_add, map_smul, map_one,
          logNorm_add_smul_one, add_sub_cancel_right]
    _ ≤ N.opNorm (M + γ • 1) - γ := sub_le_sub_right (logNorm_le_norm _) γ
    _ ≤ M.spectralAbscissa := by linarith

/-- **`ε`-optimal diagonally weighted ℓᵖ norms for a nonnegative matrix**: for `A ≥ 0`,
`p ∈ [1, ∞]` with conjugate exponent `q`, and every `ε > 0`, for all small enough `δ > 0` the norm
`‖x‖_{p,[η]}` is `ε`-optimal for `A`, where `ηᵢ = wᵢ^{1/p} / vᵢ^{1/q}` and `v`, `w` are positive
right and left eigenvectors of `A + δ 𝟙 𝟙ᵀ` for its spectral radius.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.24(i). -/
@[blueprint "ctds:fact:optimal-norms-nonnegative:epsilon-optimal"
  (title := "$\\varepsilon$-optimal diagonally weighted norms for nonnegative matrices")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$ be nonnegative (\cref{def:isNonnegative}),
    $p \in [1, \infty]$, and $q \in [1, \infty]$ with $1/p + 1/q = 1$ ($1/\infty = 0$).  For
    every $\varepsilon > 0$ there is $\delta_0 > 0$ such that, for every $\delta \in (0, \delta_0)$
    and all $v, w \in \mathbb{R}^n_{>0}$ with
    $(A + \delta \mathbb{1}_n \mathbb{1}_n^\top) v =
    \rho(A + \delta \mathbb{1}_n \mathbb{1}_n^\top) v$
    and
    $w^\top (A + \delta \mathbb{1}_n \mathbb{1}_n^\top) =
    \rho(A + \delta \mathbb{1}_n \mathbb{1}_n^\top) w^\top$
    (\cref{ctds:sec:spectral:spectral-radius}), the diagonally weighted norm
    $\|\cdot\|_{p,[\eta_\delta]}$ (\cref{def:vectorNorm-lpNorm}, \cref{def:vectorNorm-weighted})
    with $\eta_\delta = (w_1^{1/p} / v_1^{1/q}, \dots, w_n^{1/p} / v_n^{1/q})$ is
    $\varepsilon$-optimal for $A$ (\cref{ctds:sec:efficient-norms:epsilon-optimal}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~3.24(i). -/)
  (proof := /-- Write $A_\delta = A + \delta \mathbb{1}_n \mathbb{1}_n^\top$.  The lower bound
    $\rho(A) \le \|A\|_{p,[\eta_\delta]}$ is \cref{ctds:eq:rho-norm}.  For the upper bound,
    $A_\delta$ is nonnegative with positive eigenvectors $v$, $w$ for $\rho(A_\delta)$, so
    $\|A_\delta\|_{p,[\eta_\delta]} = \rho(A_\delta)$
    (\cref{ctds:fact:optimal-norms-nonnegative:irreducible}).  The norm
    $\|\cdot\|_{p,[\eta_\delta]}$ is monotonic
    (\cref{ctds:sec:properties-norms:weighted-lpNorm-diagonal-monotone}) and
    $0 \le A \le A_\delta$ entrywise, so
    $\|A\|_{p,[\eta_\delta]} \le \|A_\delta\|_{p,[\eta_\delta]} = \rho(A_\delta)$
    (\cref{ctds:eq:monotonicity-induced:add}).  It remains that
    $\rho(A_\delta) \le \rho(A) + \varepsilon$ for all small $\delta > 0$.  By Gelfand's formula
    $\rho(A) = \lim_{k \to \infty} \|A^k\|^{1/k}$ there is $k \ge 1$ with
    $\|A^k\| < (\rho(A) + \varepsilon)^k$; by continuity
    $\|A_\delta^k\| < (\rho(A) + \varepsilon)^k$ for all small $\delta$, and
    $\rho(A_\delta)^k \le \rho(A_\delta^k) \le \|A_\delta^k\|$, so
    $\rho(A_\delta) < \rho(A) + \varepsilon$. -/)]
theorem eventually_isEpsilonOptimal_weighted_lpNorm_diagonal {A : Matrix n n ℝ}
    (hA : A.IsNonnegative)
    (p q : ENNReal) [Fact (1 ≤ p)] [p.HolderConjugate q]
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ v w : n → ℝ, (∀ i, 0 < v i) → (∀ i, 0 < w i) →
      (A + δ • vecMulVec 1 1) *ᵥ v = (A + δ • vecMulVec 1 1).realSpectralRadius • v →
      w ᵥ* (A + δ • vecMulVec 1 1) = (A + δ • vecMulVec 1 1).realSpectralRadius • w →
      ∀ hη : IsUnit (diagonal fun i => w i ^ (p⁻¹).toReal / v i ^ (q⁻¹).toReal),
        ((lpNorm ℝ p).weighted hη).IsEpsilonOptimal A ε := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (eventually_realSpectralRadius_add_smul_le A (vecMulVec 1 1) hε)]
    with δ (hδ : 0 < δ) hρδ v w hv hw hAv hwA hη
  have hB := isNonnegative_smul_vecMulVec_one (n := n) hδ.le
  rw [VectorNorm.IsEpsilonOptimal, show A.map (algebraMap ℝ ℝ) = A from A.map_id]
  refine ⟨realSpectralRadius_le_opNorm _ A, ?_⟩
  -- `0 ≤ A ≤ A + δ 𝟙𝟙ᵀ` in the monotonic norm, and `‖A + δ 𝟙𝟙ᵀ‖ ≤ ρ(A + δ 𝟙𝟙ᵀ)`
  calc ((lpNorm ℝ p).weighted hη).opNorm A
        ≤ ((lpNorm ℝ p).weighted hη).opNorm (A + δ • vecMulVec 1 1) := by
        simpa only [hA.map_abs_eq_self] using
          opNorm_map_abs_le_opNorm_add (VectorNorm.isMonotone_weighted_lpNorm_diagonal p hη) A hB
    _ ≤ (A + δ • vecMulVec 1 1).realSpectralRadius :=
        opNorm_weighted_lpNorm_diagonal_le (A := A + δ • vecMulVec 1 1)
          (fun i j => add_nonneg (hA i j) (hB i j)) hv hw hAv hwA p q hη
    _ ≤ A.realSpectralRadius + ε := hρδ

/-- **Logarithmically `ε`-optimal diagonally weighted ℓᵖ norms for a Metzler matrix**: for a
Metzler `M`, `p ∈ [1, ∞]` with conjugate exponent `q`, and every `ε > 0`, for all small enough
`δ > 0` the norm `‖x‖_{p,[η]}` is logarithmically `ε`-optimal for `M`, where
`ηᵢ = wᵢ^{1/p} / vᵢ^{1/q}` and `v`, `w` are positive right and left eigenvectors of `M + δ 𝟙 𝟙ᵀ`
for its spectral abscissa.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.24(i). -/
@[blueprint "ctds:fact:optimal-norms-nonnegative:epsilon-optimal:metzler"
  (title := "Logarithmically $\\varepsilon$-optimal diagonally weighted norms for Metzler matrices")
  (statement := /-- Let $M \in \mathbb{R}^{n \times n}$ be Metzler (\cref{def:isMetzler}),
    $p \in [1, \infty]$, and $q \in [1, \infty]$ with $1/p + 1/q = 1$ ($1/\infty = 0$).  For
    every $\varepsilon > 0$ there is $\delta_0 > 0$ such that, for every $\delta \in (0, \delta_0)$
    and all $v, w \in \mathbb{R}^n_{>0}$ with
    $(M + \delta \mathbb{1}_n \mathbb{1}_n^\top) v =
    \alpha(M + \delta \mathbb{1}_n \mathbb{1}_n^\top) v$ and
    $w^\top (M + \delta \mathbb{1}_n \mathbb{1}_n^\top) =
    \alpha(M + \delta \mathbb{1}_n \mathbb{1}_n^\top) w^\top$
    (\cref{ctds:sec:spectral:spectral-abscissa}), the diagonally weighted norm
    $\|\cdot\|_{p,[\eta_\delta]}$ with
    $\eta_\delta = (w_1^{1/p} / v_1^{1/q}, \dots, w_n^{1/p} / v_n^{1/q})$ is logarithmically
    $\varepsilon$-optimal for $M$ (\cref{ctds:sec:efficient-norms:log-epsilon-optimal}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~3.24(i). -/)
  (proof := /-- Write $M_\delta = M + \delta \mathbb{1}_n \mathbb{1}_n^\top$.  The lower bound is
    \cref{ctds:eq:lognorm:abscissa-bounds:upper}.  $M_\delta$ is Metzler with positive
    eigenvectors $v$, $w$ for $\alpha(M_\delta)$, so
    $\mu_{p,[\eta_\delta]}(M_\delta) = \alpha(M_\delta)$
    (\cref{ctds:fact:optimal-norms-nonnegative:irreducible:metzler}).  Since $M \le M_\delta$
    entrywise and $M$ is its own Metzler majorant, \cref{ctds:eq:monotonicity-mu:add} with the
    monotonic norm $\|\cdot\|_{p,[\eta_\delta]}$
    (\cref{ctds:sec:properties-norms:weighted-lpNorm-diagonal-monotone}) gives
    $\mu_{p,[\eta_\delta]}(M) \le \alpha(M_\delta)$.  Finally $\alpha(M_\delta) \to \alpha(M)$ as
    $\delta \to 0^+$: for $\gamma$ large, $M_\delta + \gamma I_n$ is nonnegative and
    $\alpha(M_\delta) = \rho(M_\delta + \gamma I_n) - \gamma$
    (\cref{lem:realSpectralRadius-add-smul-one}), and $\rho((M + \gamma I_n) + \delta
    \mathbb{1}_n \mathbb{1}_n^\top) \le \rho(M + \gamma I_n) + \varepsilon$ for all small
    $\delta > 0$, as in the proof of
    \cref{ctds:fact:optimal-norms-nonnegative:epsilon-optimal}. -/)]
theorem eventually_isLogEpsilonOptimal_weighted_lpNorm_diagonal {M : Matrix n n ℝ}
    (hM : M.IsMetzler)
    (p q : ENNReal) [Fact (1 ≤ p)] [p.HolderConjugate q]
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ v w : n → ℝ, (∀ i, 0 < v i) → (∀ i, 0 < w i) →
      (M + δ • vecMulVec 1 1) *ᵥ v = (M + δ • vecMulVec 1 1).spectralAbscissa • v →
      w ᵥ* (M + δ • vecMulVec 1 1) = (M + δ • vecMulVec 1 1).spectralAbscissa • w →
      ∀ hη : IsUnit (diagonal fun i => w i ^ (p⁻¹).toReal / v i ^ (q⁻¹).toReal),
        ((lpNorm ℝ p).weighted hη).IsLogEpsilonOptimal M ε := by
  rcases isEmpty_or_nonempty n with hn | hn
  · filter_upwards with δ v w hv hw hMv hwM hη
    rw [VectorNorm.IsLogEpsilonOptimal, logNorm_eq_spectralAbscissa_of_isEmpty]
    exact ⟨le_rfl, le_add_of_nonneg_right hε.le⟩
  -- `α(M + δ 𝟙𝟙ᵀ) = ρ(B + δ 𝟙𝟙ᵀ) - γ` for a nonnegative shift `B = M + γ I`
  obtain ⟨γ, hγ⟩ := exists_add_smul_one_nonneg hM
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (eventually_realSpectralRadius_add_smul_le (M + γ • 1) (vecMulVec 1 1) hε)]
    with δ (hδ : 0 < δ) hρδ v w hv hw hMv hwM hη
  have hB := isNonnegative_smul_vecMulVec_one (n := n) hδ.le
  have hshift : M + δ • vecMulVec 1 1 + γ • 1 = M + γ • 1 + δ • vecMulVec 1 1 :=
    add_right_comm _ _ _
  have hαδ : (M + δ • vecMulVec 1 1).spectralAbscissa ≤ M.spectralAbscissa + ε := by
    have := realSpectralRadius_add_smul_one (M := M + δ • vecMulVec 1 1) (γ := γ)
      (hshift ▸ fun i j => add_nonneg (hγ i j) (hB i j))
    rw [hshift] at this
    rw [realSpectralRadius_add_smul_one hγ] at hρδ
    linarith
  refine ⟨spectralAbscissa_le_logNorm _ M, ?_⟩
  -- `M ≤ M + δ 𝟙𝟙ᵀ` in the monotonic norm, and `μ(M + δ 𝟙𝟙ᵀ) ≤ α(M + δ 𝟙𝟙ᵀ)`
  calc ((lpNorm ℝ p).weighted hη).logNorm M
        ≤ ((lpNorm ℝ p).weighted hη).logNorm (M + δ • vecMulVec 1 1) := by
        simpa only [metzlerMajorant_eq_self hM] using logNorm_metzlerMajorant_le_logNorm_add
          (VectorNorm.isMonotone_weighted_lpNorm_diagonal p hη) M hB
    _ ≤ (M + δ • vecMulVec 1 1).spectralAbscissa :=
        logNorm_weighted_lpNorm_diagonal_le (M := M + δ • vecMulVec 1 1)
          (fun i j hij => add_nonneg (hM i j hij) (hB i j)) hv hw hMv hwM p q hη
    _ ≤ M.spectralAbscissa + ε := hαδ

/-- **Optimal diagonally weighted ℓᵖ norms from positive Perron eigenvectors**: if `A ≥ 0` has
positive right and left eigenvectors `v`, `w` for its spectral radius (for instance `A`
irreducible), then for `p ∈ [1, ∞]` with conjugate exponent `q` the norm `‖x‖_{p,[η]}`,
`ηᵢ = wᵢ^{1/p} / vᵢ^{1/q}`, is optimal for `A`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.24(ii). -/
@[blueprint "ctds:fact:optimal-norms-nonnegative:irreducible"
  (title := "Optimal diagonally weighted norms for nonnegative matrices")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$ be nonnegative (\cref{def:isNonnegative})
    with $A v = \rho(A) v$ and $w^\top A = \rho(A) w^\top$ for some
    $v, w \in \mathbb{R}^n_{>0}$ (\cref{ctds:sec:spectral:spectral-radius}); by Perron--Frobenius
    (\cref{ctds:thm:pf:iv}, \cref{ctds:thm:pf:iv:left}) such $v$, $w$ exist when $A$ is
    irreducible.  Let $p \in [1, \infty]$ and $q \in [1, \infty]$ with $1/p + 1/q = 1$
    ($1/\infty = 0$).  Then the diagonally weighted norm $\|\cdot\|_{p,[\eta]}$
    (\cref{def:vectorNorm-lpNorm}, \cref{def:vectorNorm-weighted}) with
    $\eta = (w_1^{1/p} / v_1^{1/q}, \dots, w_n^{1/p} / v_n^{1/q})$ is optimal for $A$
    (\cref{ctds:sec:efficient-norms:optimal}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~3.24(ii). -/)
  (proof := /-- $\rho(A) \le \|A\|_{p,[\eta]}$ by \cref{ctds:eq:rho-norm}; it remains that
    $\|[\eta] A y\|_p \le \rho(A) \|[\eta] y\|_p$ for every $y \in \mathbb{R}^n$.  With
    $u_j = |y_j| / v_j$, the triangle inequality gives $|(A y)_i| \le \sum_j a_{ij} v_j u_j$, and
    $\sum_j a_{ij} v_j = \rho(A) v_i$.  For $p = \infty$ ($\eta = v^{-1}$) this gives
    $|(A y)_i| / v_i \le \rho(A) \max_j u_j = \rho(A) \|[\eta] y\|_\infty$.  For
    $1 \le p < \infty$ the choice of $\eta$ makes $\eta_i^p v_i^{p-1} = w_i$, and the weighted
    Hölder inequality with the weights $a_{ij} v_j$ gives
    $|(A y)_i|^p \le (\rho(A) v_i)^{p-1} \sum_j a_{ij} v_j u_j^p$.  Multiplying by $\eta_i^p$,
    summing over $i$ and using $\sum_i w_i a_{ij} = \rho(A) w_j$ gives
    $\|[\eta] A y\|_p^p \le \rho(A)^p \sum_j w_j v_j u_j^p
    = \rho(A)^p \sum_j \eta_j^p |y_j|^p = \rho(A)^p \|[\eta] y\|_p^p$. -/)]
theorem isOptimal_weighted_lpNorm_diagonal {A : Matrix n n ℝ}
    (hA : A.IsNonnegative)
    {v w : n → ℝ} (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i)
    (hAv : A *ᵥ v = A.realSpectralRadius • v) (hwA : w ᵥ* A = A.realSpectralRadius • w)
    (p q : ENNReal) [Fact (1 ≤ p)] [p.HolderConjugate q]
    (hη : IsUnit (diagonal fun i => w i ^ (p⁻¹).toReal / v i ^ (q⁻¹).toReal)) :
    ((lpNorm ℝ p).weighted hη).IsOptimal A := by
  rw [VectorNorm.IsOptimal, show A.map (algebraMap ℝ ℝ) = A from A.map_id]
  exact le_antisymm (realSpectralRadius_le_opNorm _ A)
    (opNorm_weighted_lpNorm_diagonal_le hA hv hw hAv hwA p q hη)

/-- **Logarithmically optimal diagonally weighted ℓᵖ norms from positive Perron eigenvectors**:
if a Metzler `M` has positive right and left eigenvectors `v`, `w` for its spectral abscissa (for
instance `M` irreducible), then for `p ∈ [1, ∞]` with conjugate exponent `q` the norm
`‖x‖_{p,[η]}`, `ηᵢ = wᵢ^{1/p} / vᵢ^{1/q}`, is logarithmically optimal for `M`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.24(ii). -/
@[blueprint "ctds:fact:optimal-norms-nonnegative:irreducible:metzler"
  (title := "Logarithmically optimal diagonally weighted norms for Metzler matrices")
  (statement := /-- Let $M \in \mathbb{R}^{n \times n}$ be Metzler (\cref{def:isMetzler}) with
    $M v = \alpha(M) v$ and $w^\top M = \alpha(M) w^\top$ for some $v, w \in \mathbb{R}^n_{>0}$
    (\cref{ctds:sec:spectral:spectral-abscissa}); by Perron--Frobenius
    (\cref{ctds:thm:pf:Metzler:iv}, \cref{ctds:thm:pf:Metzler:iv:left}) such $v$, $w$ exist when
    $M$ is irreducible.  Let $p \in [1, \infty]$ and $q \in [1, \infty]$ with $1/p + 1/q = 1$
    ($1/\infty = 0$).  Then the diagonally weighted norm $\|\cdot\|_{p,[\eta]}$ with
    $\eta = (w_1^{1/p} / v_1^{1/q}, \dots, w_n^{1/p} / v_n^{1/q})$ is logarithmically optimal
    for $M$ (\cref{ctds:sec:efficient-norms:log-optimal}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~3.24(ii). -/)
  (proof := /-- $\alpha(M) \le \mu_{p,[\eta]}(M)$ by \cref{ctds:eq:lognorm:abscissa-bounds:upper}.
    Pick $\gamma$ with $B = M + \gamma I_n$ nonnegative.  Then $B v = (\alpha(M) + \gamma) v$,
    $w^\top B = (\alpha(M) + \gamma) w^\top$ and $\rho(B) = \alpha(M) + \gamma$
    (\cref{lem:realSpectralRadius-add-smul-one}), so
    $\|B\|_{p,[\eta]} = \alpha(M) + \gamma$
    (\cref{ctds:fact:optimal-norms-nonnegative:irreducible}).  Hence
    $\mu_{p,[\eta]}(M) = \mu_{p,[\eta]}(B) - \gamma \le \|B\|_{p,[\eta]} - \gamma = \alpha(M)$
    (\cref{lem:logNorm-add-smul-one}, and $\mu \le \|\cdot\|$). -/)]
theorem isLogOptimal_weighted_lpNorm_diagonal {M : Matrix n n ℝ}
    (hM : M.IsMetzler)
    {v w : n → ℝ} (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i)
    (hMv : M *ᵥ v = M.spectralAbscissa • v) (hwM : w ᵥ* M = M.spectralAbscissa • w)
    (p q : ENNReal) [Fact (1 ≤ p)] [p.HolderConjugate q]
    (hη : IsUnit (diagonal fun i => w i ^ (p⁻¹).toReal / v i ^ (q⁻¹).toReal)) :
    ((lpNorm ℝ p).weighted hη).IsLogOptimal M :=
  le_antisymm (logNorm_weighted_lpNorm_diagonal_le hM hv hw hMv hwM p q hη)
    (spectralAbscissa_le_logNorm _ M)

/-- On `ℝ⁰` every induced norm is `0`. -/
private lemma opNorm_le_of_isEmpty [IsEmpty n] (N : VectorNorm ℝ (n → ℝ)) (A : Matrix n n ℝ)
    {b : ℝ} (hb : 0 ≤ b) :
    N.opNorm A ≤ b :=
  ContinuousLinearMap.opNorm_le_bound _ hb fun x =>
    calc ‖N.toContinuousLinearMap A x‖ = N (A *ᵥ x.vec) := rfl
      _ = 0 := by rw [Subsingleton.elim (A *ᵥ x.vec) 0, map_zero]
      _ ≤ b * ‖x‖ := mul_nonneg hb (norm_nonneg _)

/-- **(3.51), ℓ¹**: if `A ≥ 0` and `w > 0` is a left eigenvector for the spectral radius, then
`‖A‖_{1,[w]} = ρ(A)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.24,
equation (3.51). -/
@[blueprint "ctds:eq:Stoer-Albrecht:norm:ell1"
  (title := "Optimal diagonally weighted $\\ell_1$ norm of a nonnegative matrix")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$ be nonnegative (\cref{def:isNonnegative})
    and $w \in \mathbb{R}^n_{>0}$ with $w^\top A = \rho(A) w^\top$
    (\cref{ctds:sec:spectral:spectral-radius}).  Then the induced norm
    (\cref{def:vectorNorm-opNorm}) in the diagonally weighted $\ell_1$ norm
    (\cref{def:vectorNorm-weightedL1}) is $\|A\|_{1,[w]} = \rho(A)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~3.24,
    equation~(3.51). -/)
  (proof := /-- By \cref{ctds:eq:nonnegative-majorant:a:max}, $\|A\|_{1,[w]}$ is the largest
    entry of $[w]^{-1} A^\top w = \rho(A) [w]^{-1} w = \rho(A) \mathbb{1}_n$ (for $n = 0$ both
    sides are $0$). -/)]
theorem opNorm_weightedL1_eq_realSpectralRadius {A : Matrix n n ℝ}
    (hA : A.IsNonnegative)
    {w : n → ℝ} (hw : ∀ i, 0 < w i) (hwA : w ᵥ* A = A.realSpectralRadius • w) :
    (weightedL1 hw).opNorm A = A.realSpectralRadius := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact le_antisymm (opNorm_le_of_isEmpty _ A (realSpectralRadius_nonneg A))
      (realSpectralRadius_le_opNorm _ A)
  -- `wᵀ |A| [w]⁻¹ = ρ(A) wᵀ [w]⁻¹ = ρ(A) 𝟙ᵀ`
  have h : w ᵥ* (A.map (fun a => |a|) * (diagonal w)⁻¹) = fun _ => A.realSpectralRadius := by
    rw [hA.map_abs_eq_self, ← vecMul_vecMul, hwA, inv_diagonal]
    ext j
    simp [vecMul_diagonal, Ring.inverse, Pi.isUnit_iff, fun i => (hw i).ne']
  rw [opNorm_l1_diagonal_eq_sup'_vecMul hw, h, Finset.sup'_const]

/-- **(3.51), ℓ∞**: if `A ≥ 0` and `v > 0` is a right eigenvector for the spectral radius, then
`‖A‖_{∞,[v]⁻¹} = ρ(A)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.24,
equation (3.51). -/
@[blueprint "ctds:eq:Stoer-Albrecht:norm:ellinfty"
  (title := "Optimal diagonally weighted $\\ell_\\infty$ norm of a nonnegative matrix")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$ be nonnegative (\cref{def:isNonnegative})
    and $v \in \mathbb{R}^n_{>0}$ with $A v = \rho(A) v$
    (\cref{ctds:sec:spectral:spectral-radius}).  Then the induced norm
    (\cref{def:vectorNorm-opNorm}) in the diagonally weighted $\ell_\infty$ norm
    (\cref{def:vectorNorm-weightedLinfty}) is $\|A\|_{\infty,[v]^{-1}} = \rho(A)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~3.24,
    equation~(3.51). -/)
  (proof := /-- By \cref{ctds:eq:nonnegative-majorant:b:max}, $\|A\|_{\infty,[v]^{-1}}$ is the
    largest entry of $[v]^{-1} A v = \rho(A) [v]^{-1} v = \rho(A) \mathbb{1}_n$ (for $n = 0$ both
    sides are $0$). -/)]
theorem opNorm_weightedLinfty_eq_realSpectralRadius {A : Matrix n n ℝ}
    (hA : A.IsNonnegative)
    {v : n → ℝ} (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = A.realSpectralRadius • v) :
    (weightedLinfty hv).opNorm A = A.realSpectralRadius := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact le_antisymm (opNorm_le_of_isEmpty _ A (realSpectralRadius_nonneg A))
      (realSpectralRadius_le_opNorm _ A)
  -- `[v]⁻¹ |A| v = ρ(A) [v]⁻¹ v = ρ(A) 𝟙`
  have h : ((diagonal v)⁻¹ * A.map (fun a => |a|)) *ᵥ v = fun _ => A.realSpectralRadius := by
    rw [hA.map_abs_eq_self, ← mulVec_mulVec, hAv, inv_diagonal]
    ext i
    simp [mulVec_diagonal, Ring.inverse, Pi.isUnit_iff, fun i => (hv i).ne']
    field_simp [(hv i).ne']
  rw [opNorm_linfty_diagonal_eq_sup'_mulVec hv, h, Finset.sup'_const]

/-- The weights `ηᵢ = wᵢ^{1/2} / vᵢ^{1/2}` of positive `v`, `w` form an invertible diagonal. -/
private lemma isUnit_diagonal_sqrt_div {v w : n → ℝ} (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) :
    IsUnit (diagonal fun i => w i ^ ((2 : ENNReal)⁻¹).toReal / v i ^ ((2 : ENNReal)⁻¹).toReal) :=
  isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => (by
    have := hv i; have := hw i; positivity : (0 : ℝ) < _).ne'.isUnit)

/-- The weighted Euclidean norm of `[w ⊘ v]` is the ℓ² norm weighted by `[w ⊘ v]^½`. -/
private lemma weightedEuclidean_diagonal_eq_weighted_lpNorm_two {v w : n → ℝ}
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) (hP : (diagonal fun i => w i / v i).PosDef)
    (hη : IsUnit (diagonal fun i => w i ^ ((2 : ENNReal)⁻¹).toReal /
      v i ^ ((2 : ENNReal)⁻¹).toReal)) :
    weightedEuclidean hP = (lpNorm ℝ 2).weighted hη := by
  ext x
  rw [VectorNorm.weightedEuclidean_diagonal_apply, VectorNorm.weighted_apply,
    VectorNorm.lpNorm_apply, EuclideanSpace.norm_eq]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  have hsq {a : ℝ} (ha : 0 ≤ a) : (a ^ ((2 : ENNReal)⁻¹).toReal) ^ 2 = a := by
    simpa using Real.rpow_inv_natCast_pow ha (two_ne_zero (α := ℕ))
  simp only [mulVec_diagonal, Real.norm_eq_abs, sq_abs, mul_pow, div_pow, hsq (hw i).le,
    hsq (hv i).le]

/-- **(3.51), ℓ²**: if `A ≥ 0` has positive right and left eigenvectors `v`, `w` for the spectral
radius, then `‖A‖_{2,[w ⊘ v]^½} = ρ(A)`, the weighted Euclidean norm of `P = diagonal (w ⊘ v)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.24,
equation (3.51). -/
@[blueprint "ctds:eq:Stoer-Albrecht:norm:ell2"
  (title := "Optimal diagonally weighted $\\ell_2$ norm of a nonnegative matrix")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$ be nonnegative (\cref{def:isNonnegative})
    and $v, w \in \mathbb{R}^n_{>0}$ with $A v = \rho(A) v$ and $w^\top A = \rho(A) w^\top$
    (\cref{ctds:sec:spectral:spectral-radius}), and let $P = [w \oslash v]$, with
    $(w \oslash v)_i = w_i / v_i$.  Then the induced norm (\cref{def:vectorNorm-opNorm}) in the
    weighted Euclidean norm $\|\cdot\|_{2,[w \oslash v]^{1/2}}$
    (\cref{def:vectorNorm-weightedEuclidean}) is $\|A\|_{2,[w \oslash v]^{1/2}} = \rho(A)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~3.24,
    equation~(3.51). -/)
  (proof := /-- For $\eta_i = w_i^{1/2} / v_i^{1/2}$,
    $\|[\eta] x\|_2^2 = \sum_i (w_i / v_i) x_i^2 = \|x\|_{2,[w \oslash v]^{1/2}}^2$
    (\cref{ctds:sec:norms:weightedEuclidean-diagonal}), so the weighted Euclidean norm is the
    diagonally weighted $\ell_2$ norm of \cref{ctds:fact:optimal-norms-nonnegative:irreducible}
    with $p = q = 2$, which is optimal for $A$. -/)]
theorem opNorm_weightedEuclidean_diagonal_eq_realSpectralRadius {A : Matrix n n ℝ}
    (hA : A.IsNonnegative)
    {v w : n → ℝ} (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i)
    (hAv : A *ᵥ v = A.realSpectralRadius • v) (hwA : w ᵥ* A = A.realSpectralRadius • w)
    (hP : (diagonal fun i => w i / v i).PosDef) :
    (weightedEuclidean hP).opNorm A = A.realSpectralRadius := by
  have hη := isUnit_diagonal_sqrt_div hv hw
  have h := isOptimal_weighted_lpNorm_diagonal hA hv hw hAv hwA 2 2 hη
  rw [VectorNorm.IsOptimal, show A.map (algebraMap ℝ ℝ) = A from A.map_id] at h
  rw [weightedEuclidean_diagonal_eq_weighted_lpNorm_two hv hw hP hη, ← h]

/-- **(3.52), ℓ¹**: if `M` is Metzler and `w > 0` is a left eigenvector for the spectral abscissa,
then `μ_{1,[w]}(M) = α(M)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.24,
equation (3.52). -/
@[blueprint "ctds:eq:Stoer-Albrecht:lognorm:ell1"
  (title := "Optimal diagonally weighted $\\ell_1$ log norm of a Metzler matrix")
  (statement := /-- Let $M \in \mathbb{R}^{n \times n}$ be Metzler (\cref{def:isMetzler}) and
    $w \in \mathbb{R}^n_{>0}$ with $w^\top M = \alpha(M) w^\top$
    (\cref{ctds:sec:spectral:spectral-abscissa}).  Then the log norm
    (\cref{def:vectorNorm-logNorm}) in the diagonally weighted $\ell_1$ norm
    (\cref{def:vectorNorm-weightedL1}) is $\mu_{1,[w]}(M) = \alpha(M)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~3.24,
    equation~(3.52). -/)
  (proof := /-- $M$ is its own Metzler majorant, so by \cref{ctds:eq:Metzler-majorant:a:max}
    $\mu_{1,[w]}(M)$ is the largest entry of $[w]^{-1} M^\top w = \alpha(M) \mathbb{1}_n$ (for
    $n = 0$ both sides are $0$). -/)]
theorem logNorm_weightedL1_eq_spectralAbscissa {M : Matrix n n ℝ}
    (hM : M.IsMetzler)
    {w : n → ℝ} (hw : ∀ i, 0 < w i) (hwM : w ᵥ* M = M.spectralAbscissa • w) :
    (weightedL1 hw).logNorm M = M.spectralAbscissa := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact logNorm_eq_spectralAbscissa_of_isEmpty _ M
  -- `M` is its own Metzler majorant, and `wᵀ M [w]⁻¹ = α(M) 𝟙ᵀ`
  have h : w ᵥ* (metzlerMajorant M * (diagonal w)⁻¹) = fun _ => M.spectralAbscissa := by
    rw [metzlerMajorant_eq_self hM, ← vecMul_vecMul, hwM, inv_diagonal]
    ext j
    simp [vecMul_diagonal, Ring.inverse, Pi.isUnit_iff, fun i => (hw i).ne']
  rw [logNorm_l1_diagonal_eq_sup'_vecMul hw, h, Finset.sup'_const]

/-- **(3.52), ℓ∞**: if `M` is Metzler and `v > 0` is a right eigenvector for the spectral
abscissa, then `μ_{∞,[v]⁻¹}(M) = α(M)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.24,
equation (3.52). -/
@[blueprint "ctds:eq:Stoer-Albrecht:lognorm:ellinfty"
  (title := "Optimal diagonally weighted $\\ell_\\infty$ log norm of a Metzler matrix")
  (statement := /-- Let $M \in \mathbb{R}^{n \times n}$ be Metzler (\cref{def:isMetzler}) and
    $v \in \mathbb{R}^n_{>0}$ with $M v = \alpha(M) v$
    (\cref{ctds:sec:spectral:spectral-abscissa}).  Then the log norm
    (\cref{def:vectorNorm-logNorm}) in the diagonally weighted $\ell_\infty$ norm
    (\cref{def:vectorNorm-weightedLinfty}) is $\mu_{\infty,[v]^{-1}}(M) = \alpha(M)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~3.24,
    equation~(3.52). -/)
  (proof := /-- $M$ is its own Metzler majorant, so by \cref{ctds:eq:Metzler-majorant:b:max}
    $\mu_{\infty,[v]^{-1}}(M)$ is the largest entry of $[v]^{-1} M v = \alpha(M) \mathbb{1}_n$ (for
    $n = 0$ both sides are $0$). -/)]
theorem logNorm_weightedLinfty_eq_spectralAbscissa {M : Matrix n n ℝ}
    (hM : M.IsMetzler)
    {v : n → ℝ} (hv : ∀ i, 0 < v i) (hMv : M *ᵥ v = M.spectralAbscissa • v) :
    (weightedLinfty hv).logNorm M = M.spectralAbscissa := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact logNorm_eq_spectralAbscissa_of_isEmpty _ M
  -- `M` is its own Metzler majorant, and `[v]⁻¹ M v = α(M) 𝟙`
  have h : ((diagonal v)⁻¹ * metzlerMajorant M) *ᵥ v = fun _ => M.spectralAbscissa := by
    rw [metzlerMajorant_eq_self hM, ← mulVec_mulVec, hMv, inv_diagonal]
    ext i
    simp [mulVec_diagonal, Ring.inverse, Pi.isUnit_iff, fun i => (hv i).ne']
    field_simp [(hv i).ne']
  rw [logNorm_linfty_diagonal_eq_sup'_mulVec hv, h, Finset.sup'_const]

/-- **(3.52), ℓ²**: if a Metzler `M` has positive right and left eigenvectors `v`, `w` for the
spectral abscissa, then `μ_{2,[w ⊘ v]^½}(M) = α(M)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.24,
equation (3.52). -/
@[blueprint "ctds:eq:Stoer-Albrecht:lognorm:ell2"
  (title := "Optimal diagonally weighted $\\ell_2$ log norm of a Metzler matrix")
  (statement := /-- Let $M \in \mathbb{R}^{n \times n}$ be Metzler (\cref{def:isMetzler}) and
    $v, w \in \mathbb{R}^n_{>0}$ with $M v = \alpha(M) v$ and $w^\top M = \alpha(M) w^\top$
    (\cref{ctds:sec:spectral:spectral-abscissa}), and let $P = [w \oslash v]$.  Then the log norm
    (\cref{def:vectorNorm-logNorm}) in the weighted Euclidean norm
    $\|\cdot\|_{2,[w \oslash v]^{1/2}}$ (\cref{def:vectorNorm-weightedEuclidean}) is
    $\mu_{2,[w \oslash v]^{1/2}}(M) = \alpha(M)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~3.24,
    equation~(3.52). -/)
  (proof := /-- For $\eta_i = w_i^{1/2} / v_i^{1/2}$,
    $\|[\eta] x\|_2^2 = \sum_i (w_i / v_i) x_i^2 = \|x\|_{2,[w \oslash v]^{1/2}}^2$
    (\cref{ctds:sec:norms:weightedEuclidean-diagonal}), so the weighted Euclidean norm is the
    diagonally weighted $\ell_2$ norm of
    \cref{ctds:fact:optimal-norms-nonnegative:irreducible:metzler} with $p = q = 2$, which is
    logarithmically optimal for $M$. -/)]
theorem logNorm_weightedEuclidean_diagonal_eq_spectralAbscissa {M : Matrix n n ℝ}
    (hM : M.IsMetzler)
    {v w : n → ℝ} (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i)
    (hMv : M *ᵥ v = M.spectralAbscissa • v) (hwM : w ᵥ* M = M.spectralAbscissa • w)
    (hP : (diagonal fun i => w i / v i).PosDef) :
    (weightedEuclidean hP).logNorm M = M.spectralAbscissa := by
  have hη := isUnit_diagonal_sqrt_div hv hw
  rw [weightedEuclidean_diagonal_eq_weighted_lpNorm_two hv hw hP hη]
  exact isLogOptimal_weighted_lpNorm_diagonal hM hv hw hMv hwM 2 2 hη

end Matrix
