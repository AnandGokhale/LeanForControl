/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Contraction.Interconnection.TwoTimescale
public import ControlLib.MatrixAlgebra.Spectrum
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Order.Interval.Set.Defs
import ControlLib.Contraction.Norms.LogNorm
import ControlLib.Contraction.Norms.OneSidedLipschitz
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Examples: interconnected systems

Worked examples on interconnections of contracting systems that the rest of the library does not
use.

* Low-gain integral control of an LTI plant `ẋ = A x + B u + E w`, `e = C x + D u + F w`,
  `u = K η`: the plant equilibrium, the reduced dynamics `-G₀ K η - G_w w` with the DC gains
  `G₀ = D - C A⁻¹ B`, `G_w = F - C A⁻¹ E`, the contraction test `μ(-G₀ K) < 0`, the equilibrium
  integral state and the zero error.
* Primal-dual dynamics of the quadratic Lagrangian `½ xᵀ Q x + λᵀ (A x - b)`, `Q ≻ 0`, `A` of full
  row rank, in Euclidean norms: the primal minimizer, all constants of the Two-Time-Scale
  Interconnection Theorem, the primal-dual equilibrium, which is a saddle point, and global
  exponential stability below the explicit time-scale threshold.
* In the discrete-time two-time-scale interconnection, the number `n` of fast iterations and
  the relaxation parameter `δ` enter the Schur condition of the gain matrix
  (`TwoTimescale.isSchur_discreteGainMatrix_iff`) only through `δ γ_gⁿ / (1 - γ_gⁿ)`, which
  decreases as `n` grows and increases with `δ`.
-/

-- An examples-only module: its declarations are `example`s.
set_option linter.privateModule false

@[expose] public section

open Set Matrix

open scoped NNReal Gradient LogNorm

/-! ## Low-gain integral control of an LTI plant -/

section IntegralControlLTI

variable {nx nu ne nw : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ne]
  [DecidableEq ne] [Fintype nw]

-- The plant equilibrium of `ẋ = A x + B K η + E w` with `μ_x(A) < 0` in a norm `N` is
-- `x⋆(η, w) = -A⁻¹ (B K η + E w)`, the only zero of the plant field.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 7.12.
example (N : VectorNorm ℝ (nx → ℝ)) {A : Matrix nx nx ℝ} (hA : N.logNorm A < 0)
    (B : Matrix nx nu ℝ) (E : Matrix nx nw ℝ) (K : Matrix nu ne ℝ) (w : nw → ℝ) (η : ne → ℝ)
    (x : nx → ℝ) :
    A *ᵥ x + B *ᵥ (K *ᵥ η) + E *ᵥ w = 0 ↔ x = -(A⁻¹ *ᵥ (B *ᵥ (K *ᵥ η) + E *ᵥ w)) := by
  -- `A` is invertible (`μ(A) < 0`); solve `A x = -(B K η + E w)`
  have hdet := (isUnit_iff_isUnit_det A).1 (N.isUnit_of_min_logNorm_neg (min_lt_of_left_lt hA))
  rw [add_assoc, add_eq_zero_iff_eq_neg]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · calc x = A⁻¹ *ᵥ (A *ᵥ x) := by rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
      _ = _ := by rw [h, mulVec_neg]
  · rw [h, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]

-- The reduced dynamics: at the plant equilibrium the negative error `-(C x + D K η + F w)` is
-- `-G₀ K η - G_w w`, with the DC gains `G₀ = D - C A⁻¹ B` and `G_w = F - C A⁻¹ E`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 7.12.
example (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (E : Matrix nx nw ℝ) (C : Matrix ne nx ℝ)
    (D : Matrix ne nu ℝ) (F : Matrix ne nw ℝ) (K : Matrix nu ne ℝ) (w : nw → ℝ) (η : ne → ℝ) :
    -(C *ᵥ (-(A⁻¹ *ᵥ (B *ᵥ (K *ᵥ η) + E *ᵥ w))) + D *ᵥ (K *ᵥ η) + F *ᵥ w) =
      -(((D - C * A⁻¹ * B) * K) *ᵥ η) - (F - C * A⁻¹ * E) *ᵥ w := by
  simp only [mulVec_neg, mulVec_add, ← mulVec_mulVec, sub_mulVec, Matrix.mul_assoc]
  abel

-- The contraction test (7.28): the reduced dynamics `η ↦ -G₀ K η - G_w w` are affine, so their
-- one-sided Lipschitz constant in a norm `N_η` is the log norm `μ_η(-G₀ K)` of the Jacobian.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 7.12.
example [Nonempty ne] (N_η : VectorNorm ℝ (ne → ℝ)) (G₀ : Matrix ne nu ℝ) (G_w : Matrix ne nw ℝ)
    (K : Matrix nu ne ℝ) (w : nw → ℝ) :
    N_η.oneSidedLipschitz univ (fun η => -((G₀ * K) *ᵥ η) - G_w *ᵥ w) =
      N_η.logNorm (-(G₀ * K)) := by
  -- `η ↦ (-(G₀ K)) η + (-G_w w)` is affine with linear part `-(G₀ K)`
  simp_rw [sub_eq_add_neg, ← neg_mulVec]
  exact N_η.oneSidedLipschitz_mulVec_add _ _

-- The equilibrium integral state: if `μ_η(-G₀ K) < 0`, then `G₀ K` is invertible and
-- `η⋆(w) = -(G₀ K)⁻¹ G_w w` is the only zero of the reduced dynamics.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 7.12.
example (N_η : VectorNorm ℝ (ne → ℝ)) {G₀ : Matrix ne nu ℝ} {K : Matrix nu ne ℝ}
    (hG₀K : N_η.logNorm (-(G₀ * K)) < 0) (G_w : Matrix ne nw ℝ) (w : nw → ℝ) (η : ne → ℝ) :
    -((G₀ * K) *ᵥ η) - G_w *ᵥ w = 0 ↔ η = -((G₀ * K)⁻¹ *ᵥ (G_w *ᵥ w)) := by
  -- `-(G₀ K)` is invertible (`μ(-(G₀ K)) < 0`), hence so is `G₀ K`; solve `G₀ K η = -(G_w w)`
  have hdet := (isUnit_iff_isUnit_det _).1
    (by simpa using (N_η.isUnit_of_min_logNorm_neg (min_lt_of_left_lt hG₀K)).neg)
  rw [sub_eq_zero, neg_eq_iff_eq_neg]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · calc η = (G₀ * K)⁻¹ *ᵥ ((G₀ * K) *ᵥ η) := by
          rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
      _ = _ := by rw [h, mulVec_neg]
  · rw [h, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]

-- The error vanishes at the equilibrium: `e⋆ = G₀ K η⋆ + G_w w = 0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 7.12.
example (N_η : VectorNorm ℝ (ne → ℝ)) {G₀ : Matrix ne nu ℝ} {K : Matrix nu ne ℝ}
    (hG₀K : N_η.logNorm (-(G₀ * K)) < 0) (G_w : Matrix ne nw ℝ) (w : nw → ℝ) :
    (G₀ * K) *ᵥ (-((G₀ * K)⁻¹ *ᵥ (G_w *ᵥ w))) + G_w *ᵥ w = 0 := by
  -- `G₀ K` is invertible, as `μ(-(G₀ K)) < 0`
  have hdet := (isUnit_iff_isUnit_det _).1
    (by simpa using (N_η.isUnit_of_min_logNorm_neg (min_lt_of_left_lt hG₀K)).neg)
  rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec, neg_add_cancel]

end IntegralControlLTI

/-! ## Primal-dual dynamics of a quadratic Lagrangian -/

section QuadraticPrimalDual

open scoped Matrix.Norms.L2Operator

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {L : EuclideanSpace ℝ n → EuclideanSpace ℝ m → ℝ} {Q : Matrix n n ℝ} {A : Matrix m n ℝ}
  {b : m → ℝ}

open scoped MatrixOrder in
/-- For a symmetric `M`, `λ_min(M) vᵀ v ≤ vᵀ M v ≤ λ_max(M) vᵀ v`. -/
private lemma lambdaMin_mul_le_dotProduct_mulVec {k : Type*} [Fintype k] [DecidableEq k]
    {M : Matrix k k ℝ}
    (hM : M.IsHermitian)
    (v : k → ℝ) :
    lambdaMin M * (v ⬝ᵥ v) ≤ v ⬝ᵥ M *ᵥ v ∧ v ⬝ᵥ M *ᵥ v ≤ lambdaMax M * (v ⬝ᵥ v) := by
  have h₁ := (Matrix.le_iff.1 (lambdaMin_smul_one_le hM)).dotProduct_mulVec_nonneg v
  have h₂ := (Matrix.le_iff.1 (le_lambdaMax_smul_one hM)).dotProduct_mulVec_nonneg v
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at h₁ h₂
  constructor <;> linarith

open scoped RealInnerProductSpace in
/-- A map whose increments are `F x - F y = -M (x - y)`, `M` symmetric, has
`osL(F) ≤ -λ_min(M)` in the Euclidean norm. -/
private lemma oneSidedLipschitz_le_neg_lambdaMin {k : Type*} [Fintype k] [DecidableEq k]
    {M : Matrix k k ℝ} (hM : M.IsHermitian)
    {F : EuclideanSpace ℝ k → EuclideanSpace ℝ k}
    (hF : ∀ x y, F x - F y = WithLp.toLp 2 (-(M *ᵥ (x - y).ofLp))) :
    osL F ≤ ((-lambdaMin M : ℝ) : EReal) := by
  refine (oneSidedLipschitz_le_iff_inner _).2 fun x _ y _ => ?_
  rw [hF, ← real_inner_self_eq_norm_sq]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_neg]
  linarith [(lambdaMin_mul_le_dotProduct_mulVec hM (x - y).ofLp).1]

/-- A map whose increments are `F x - F y = M (x - y)` is `‖M‖₂`-Lipschitz. -/
private lemma lipschitzWith_of_sub_eq {k l : Type*} [Fintype k] [Fintype l] [DecidableEq l]
    {M : Matrix k l ℝ}
    {F : EuclideanSpace ℝ l → EuclideanSpace ℝ k}
    (hF : ∀ x y, F x - F y = WithLp.toLp 2 (M *ᵥ (x - y).ofLp)) :
    LipschitzWith ‖M‖₊ F :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, dist_eq_norm, hF]
    exact l2_opNorm_mulVec M (x - y)

/-- The Euclidean norm of a positive semidefinite matrix is at most its largest eigenvalue. -/
private lemma l2_opNorm_le_lambdaMax {k : Type*} [Fintype k] [DecidableEq k]
    {M : Matrix k k ℝ} (hM : M.PosSemidef) :
    ‖M‖ ≤ lambdaMax M := by
  have hsymm : (toEuclideanCLM (n := k) (𝕜 := ℝ) M : EuclideanSpace ℝ k →ₗ[ℝ] _).IsSymmetric :=
    by rw [coe_toEuclideanCLM_eq_toEuclideanLin]; exact isSymmetric_toEuclideanLin_iff.2 hM.1
  rw [← l2_opNorm_toEuclideanCLM,
    (toEuclideanCLM (n := k) (𝕜 := ℝ) M).norm_eq_iSup_rayleighQuotient hsymm]
  refine ciSup_le fun x => ?_
  -- `0 ≤ xᵀ M x ≤ λ_max(M) ‖x‖²`
  have h0 : 0 ≤ x.ofLp ⬝ᵥ M *ᵥ x.ofLp := by simpa using hM.dotProduct_mulVec_nonneg x.ofLp
  have hle := (lambdaMin_mul_le_dotProduct_mulVec hM.isHermitian x.ofLp).2
  have hnorm : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hlam : 0 ≤ lambdaMax M :=
    Real.sSup_nonneg fun _ hμ => (posSemidef_iff_isHermitian_and_spectrum_nonneg.mp hM).2 hμ
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    RCLike.re_to_real, real_inner_comm, inner_toEuclideanCLM, abs_div, abs_of_nonneg h0, abs_sq]
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using hlam
  rw [div_le_iff₀ (by positivity), ← hnorm]
  exact hle

open scoped RealInnerProductSpace in
/-- A function whose increment from `x` is `⟪g, v⟫` up to `C ‖v‖²` has gradient `g` at `x`. -/
private lemma hasGradientAt_of_abs_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {g x : E} {C : ℝ}
    (h : ∀ v, |f (x + v) - f x - ⟪g, v⟫| ≤ C * ‖v‖ ^ 2) :
    HasGradientAt f g x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  refine (Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun v => ?_)).trans_isLittleO
    (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  simpa [InnerProductSpace.toDual_apply_apply] using h v

omit [DecidableEq n] [DecidableEq m] in
open scoped RealInnerProductSpace in
/-- The expansion of `L(x, λ) = ½ xᵀ Q x + λᵀ (A x - b)` in `x`:
`L(x + v, λ) = L(x, λ) + ⟪(Q + Qᵀ) x / 2 + Aᵀ λ, v⟫ + ½ vᵀ Q v`. -/
private lemma add_fst_eq
    (hL : ∀ x lam, L x lam = 2⁻¹ * (x.ofLp ⬝ᵥ Q *ᵥ x.ofLp) + lam.ofLp ⬝ᵥ (A *ᵥ x.ofLp - b))
    (x v : EuclideanSpace ℝ n) (lam : EuclideanSpace ℝ m) :
    L (x + v) lam = L x lam +
      ⟪WithLp.toLp 2 ((2⁻¹ : ℝ) • ((Q + Qᵀ) *ᵥ x.ofLp) + Aᵀ *ᵥ lam.ofLp), v⟫ +
      2⁻¹ * (v.ofLp ⬝ᵥ Q *ᵥ v.ofLp) := by
  have hQ : v.ofLp ⬝ᵥ Qᵀ *ᵥ x.ofLp = x.ofLp ⬝ᵥ Q *ᵥ v.ofLp := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have hA : v.ofLp ⬝ᵥ Aᵀ *ᵥ lam.ofLp = lam.ofLp ⬝ᵥ A *ᵥ v.ofLp := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  simp only [hL, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_add,
    mulVec_add, add_mulVec, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_sub, hQ, hA]
  rw [dotProduct_comm v.ofLp (Q *ᵥ x.ofLp)]
  ring

omit [DecidableEq n] [DecidableEq m] in
open scoped RealInnerProductSpace in
/-- `L(x, λ) = ½ xᵀ Q x + λᵀ (A x - b)` is affine in `λ`:
`L(x, λ + v) = L(x, λ) + ⟪A x - b, v⟫`. -/
private lemma add_snd_eq
    (hL : ∀ x lam, L x lam = 2⁻¹ * (x.ofLp ⬝ᵥ Q *ᵥ x.ofLp) + lam.ofLp ⬝ᵥ (A *ᵥ x.ofLp - b))
    (x : EuclideanSpace ℝ n) (lam v : EuclideanSpace ℝ m) :
    L x (lam + v) = L x lam + ⟪WithLp.toLp 2 (A *ᵥ x.ofLp - b), v⟫ := by
  simp only [hL, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_add,
    add_dotProduct]
  ring

omit [DecidableEq n] [DecidableEq m] in
open scoped RealInnerProductSpace in
/-- `∇_x L(x, λ) = (Q + Qᵀ) x / 2 + Aᵀ λ`. -/
private lemma gradient_fst_eq
    (hL : ∀ x lam, L x lam = 2⁻¹ * (x.ofLp ⬝ᵥ Q *ᵥ x.ofLp) + lam.ofLp ⬝ᵥ (A *ᵥ x.ofLp - b))
    (x : EuclideanSpace ℝ n) (lam : EuclideanSpace ℝ m) :
    ∇ (fun y => L y lam) x =
      WithLp.toLp 2 ((2⁻¹ : ℝ) • ((Q + Qᵀ) *ᵥ x.ofLp) + Aᵀ *ᵥ lam.ofLp) := by
  classical
  refine (hasGradientAt_of_abs_sub_le (C := ‖Q‖) fun v => ?_).gradient
  -- the remainder is `½ vᵀ Q v`, and `|vᵀ Q v| ≤ ‖Q‖ ‖v‖²`
  rw [add_fst_eq hL, show ∀ a g r : ℝ, a + g + r - a - g = r from fun _ _ _ => by ring, abs_mul,
    abs_of_pos (by norm_num)]
  have h : |v.ofLp ⬝ᵥ Q *ᵥ v.ofLp| ≤ ‖Q‖ * ‖v‖ ^ 2 :=
    calc |v.ofLp ⬝ᵥ Q *ᵥ v.ofLp| = |⟪WithLp.toLp 2 (Q *ᵥ v.ofLp), v⟫| := by
          simp [EuclideanSpace.inner_eq_star_dotProduct]
      _ ≤ ‖WithLp.toLp 2 (Q *ᵥ v.ofLp)‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖Q‖ * ‖v‖ * ‖v‖ := by gcongr; exact l2_opNorm_mulVec Q v
      _ = ‖Q‖ * ‖v‖ ^ 2 := by ring
  linarith [norm_nonneg Q, sq_nonneg ‖v‖, mul_nonneg (norm_nonneg Q) (sq_nonneg ‖v‖)]

omit [DecidableEq n] [DecidableEq m] in
/-- `∇_λ L(x, λ) = A x - b`. -/
private lemma gradient_snd_eq
    (hL : ∀ x lam, L x lam = 2⁻¹ * (x.ofLp ⬝ᵥ Q *ᵥ x.ofLp) + lam.ofLp ⬝ᵥ (A *ᵥ x.ofLp - b))
    (x : EuclideanSpace ℝ n) (lam : EuclideanSpace ℝ m) :
    ∇ (L x) lam = WithLp.toLp 2 (A *ᵥ x.ofLp - b) :=
  (hasGradientAt_of_abs_sub_le (C := 0) fun v => by simp [add_snd_eq hL]).gradient

omit [DecidableEq n] [DecidableEq m] in
/-- For `Q ≻ 0`, `∇_x L(x, λ) = Q x + Aᵀ λ`. -/
private lemma gradient_fst_eq_of_posDef
    (hL : ∀ x lam, L x lam = 2⁻¹ * (x.ofLp ⬝ᵥ Q *ᵥ x.ofLp) + lam.ofLp ⬝ᵥ (A *ᵥ x.ofLp - b))
    (hQ : Q.PosDef)
    (x : EuclideanSpace ℝ n) (lam : EuclideanSpace ℝ m) :
    ∇ (fun y => L y lam) x = WithLp.toLp 2 (Q *ᵥ x.ofLp + Aᵀ *ᵥ lam.ofLp) := by
  -- `Q` is symmetric, so `(Q + Qᵀ) / 2 = Q`
  have hQt : Qᵀ = Q := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hQ.1
  rw [gradient_fst_eq hL, hQt, ← two_smul ℝ Q, smul_mulVec, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

omit [DecidableEq m] in
/-- `x⋆(λ) = -Q⁻¹ Aᵀ λ` is the stationary point of `L(·, λ)`. -/
private lemma gradient_fst_minimizer_eq_zero
    (hL : ∀ x lam, L x lam = 2⁻¹ * (x.ofLp ⬝ᵥ Q *ᵥ x.ofLp) + lam.ofLp ⬝ᵥ (A *ᵥ x.ofLp - b))
    (hQ : Q.PosDef)
    (lam : EuclideanSpace ℝ m) :
    ∇ (fun x => L x lam) (WithLp.toLp 2 (-(Q⁻¹ * Aᵀ) *ᵥ lam.ofLp)) = 0 := by
  -- `Q x⋆ = -Aᵀ λ`
  rw [gradient_fst_eq_of_posDef hL hQ, neg_mulVec, mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc,
    mul_nonsing_inv _ hQ.det_pos.ne'.isUnit, Matrix.one_mul, neg_add_cancel, WithLp.toLp_zero]

omit [DecidableEq m] in
/-- The reduced field: `∇_λ L(x⋆(λ), λ) = -A Q⁻¹ Aᵀ λ - b`. -/
private lemma gradient_snd_minimizer_eq
    (hL : ∀ x lam, L x lam = 2⁻¹ * (x.ofLp ⬝ᵥ Q *ᵥ x.ofLp) + lam.ofLp ⬝ᵥ (A *ᵥ x.ofLp - b))
    (lam : EuclideanSpace ℝ m) :
    ∇ (L (WithLp.toLp 2 (-(Q⁻¹ * Aᵀ) *ᵥ lam.ofLp))) lam =
      WithLp.toLp 2 (-(A * Q⁻¹ * Aᵀ) *ᵥ lam.ofLp - b) := by
  rw [gradient_snd_eq hL, neg_mulVec, neg_mulVec, mulVec_neg, mulVec_mulVec, Matrix.mul_assoc]

omit [Fintype m] [DecidableEq m] in
/-- For `Q ≻ 0`, `A Q⁻¹ Aᵀ ⪰ 0`. -/
private lemma posSemidef_mul_inv_mul_transpose (hQ : Q.PosDef) :
    (A * Q⁻¹ * Aᵀ).PosSemidef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using
    hQ.inv.posSemidef.mul_mul_conjTranspose_same A

omit [DecidableEq m] in
/-- For `Q ≻ 0` and `A` of full row rank, `A Q⁻¹ Aᵀ ≻ 0`. -/
private lemma posDef_mul_inv_mul_transpose (hQ : Q.PosDef) (hA : A.rank = Fintype.card m) :
    (A * Q⁻¹ * Aᵀ).PosDef := by
  -- full row rank: `x ↦ xᵀ A` is injective (rank–nullity for `Aᵀ`)
  have hinj : Function.Injective A.vecMul := by
    have h := LinearMap.finrank_range_add_finrank_ker Aᵀ.mulVecLin
    rw [← Matrix.rank, rank_transpose, hA, Module.finrank_fintype_fun_eq_card,
      Nat.add_eq_left, Submodule.finrank_eq_zero, LinearMap.ker_eq_bot] at h
    simpa [Function.Injective, mulVec_transpose] using h
  simpa [conjTranspose_eq_transpose_of_trivial] using hQ.inv.mul_mul_conjTranspose_same hinj

omit [DecidableEq m] in
/-- `osL(-∇_x L(·, λ)) ≤ -λ_min(Q)`: the increments of `-∇_x L(·, λ)` are `-Q (x - y)`. -/
private lemma oneSidedLipschitz_neg_gradient_fst_le
    (hL : ∀ x lam, L x lam = 2⁻¹ * (x.ofLp ⬝ᵥ Q *ᵥ x.ofLp) + lam.ofLp ⬝ᵥ (A *ᵥ x.ofLp - b))
    (hQ : Q.PosDef) (lam : EuclideanSpace ℝ m) :
    osL (fun x => -∇ (fun y => L y lam) x) ≤ ((-lambdaMin Q : ℝ) : EReal) := by
  refine oneSidedLipschitz_le_neg_lambdaMin hQ.1 fun x y => ?_
  rw [gradient_fst_eq_of_posDef hL hQ, gradient_fst_eq_of_posDef hL hQ]
  ext i
  simp [mulVec_sub]
  ring

omit [DecidableEq m] in
/-- `λ ↦ -∇_x L(x, λ)` is `‖A‖₂`-Lipschitz: its increments are `-Aᵀ (λ - λ')`, and
`‖Aᵀ‖₂ = ‖A‖₂`. -/
private lemma lipschitzWith_neg_gradient_fst
    (hL : ∀ x lam, L x lam = 2⁻¹ * (x.ofLp ⬝ᵥ Q *ᵥ x.ofLp) + lam.ofLp ⬝ᵥ (A *ᵥ x.ofLp - b))
    (x : EuclideanSpace ℝ n) :
    LipschitzWith ‖A‖₊ fun lam => -∇ (fun y => L y lam) x := by
  classical
  have h := lipschitzWith_of_sub_eq (M := -Aᵀ) (F := fun lam => -∇ (fun y => L y lam) x)
    fun lam lam' => by
      rw [gradient_fst_eq hL, gradient_fst_eq hL]
      ext i
      simp [mulVec_sub, neg_mulVec]
  rwa [nnNorm_neg, ← conjTranspose_eq_transpose_of_trivial, l2_opNNNorm_conjTranspose] at h

omit [DecidableEq m] in
/-- `x ↦ ∇_λ L(x, λ) = A x - b` is `‖A‖₂`-Lipschitz. -/
private lemma lipschitzWith_gradient_snd
    (hL : ∀ x lam, L x lam = 2⁻¹ * (x.ofLp ⬝ᵥ Q *ᵥ x.ofLp) + lam.ofLp ⬝ᵥ (A *ᵥ x.ofLp - b))
    (lam : EuclideanSpace ℝ m) :
    LipschitzWith ‖A‖₊ fun x => ∇ (L x) lam := by
  refine lipschitzWith_of_sub_eq fun x x' => ?_
  rw [gradient_snd_eq hL, gradient_snd_eq hL]
  ext i
  simp [mulVec_sub]

/-- `osL(λ ↦ -A Q⁻¹ Aᵀ λ - b) ≤ -λ_min(A Q⁻¹ Aᵀ)`, as `A Q⁻¹ Aᵀ` is symmetric. -/
private lemma oneSidedLipschitz_reducedField_le (hQ : Q.PosDef) :
    osL (fun lam : EuclideanSpace ℝ m => WithLp.toLp 2 (-(A * Q⁻¹ * Aᵀ) *ᵥ lam.ofLp - b)) ≤
      ((-lambdaMin (A * Q⁻¹ * Aᵀ) : ℝ) : EReal) := by
  refine oneSidedLipschitz_le_neg_lambdaMin (posSemidef_mul_inv_mul_transpose hQ).1 fun x y => ?_
  ext i
  simp [mulVec_sub, neg_mulVec]
  ring

/-- `λ ↦ -A Q⁻¹ Aᵀ λ - b` is `λ_max(A Q⁻¹ Aᵀ)`-Lipschitz, as `‖A Q⁻¹ Aᵀ‖₂ ≤ λ_max(A Q⁻¹ Aᵀ)`. -/
private lemma lipschitzWith_reducedField (hQ : Q.PosDef) :
    LipschitzWith (lambdaMax (A * Q⁻¹ * Aᵀ)).toNNReal
      fun lam : EuclideanSpace ℝ m => WithLp.toLp 2 (-(A * Q⁻¹ * Aᵀ) *ᵥ lam.ofLp - b) := by
  refine (lipschitzWith_of_sub_eq (M := -(A * Q⁻¹ * Aᵀ)) fun x y => ?_).weaken ?_
  · ext i
    simp [mulVec_sub, neg_mulVec]
  · rw [nnNorm_neg, ← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
    exact (l2_opNorm_le_lambdaMax (posSemidef_mul_inv_mul_transpose hQ)).trans (le_max_left _ _)

-- For `L(x, λ) = ½ xᵀ Q x + λᵀ (A x - b)`, `Q ≻ 0`, the gradient `∇_x L = Q x + Aᵀ λ` vanishes
-- at `x⋆(λ) = -Q⁻¹ Aᵀ λ` (stationarity only; `b = b(w)` for the fixed `w`).
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 7.14.
example (hL : ∀ x lam, L x lam = 2⁻¹ * (x.ofLp ⬝ᵥ Q *ᵥ x.ofLp) + lam.ofLp ⬝ᵥ (A *ᵥ x.ofLp - b))
    (hQ : Q.PosDef) (lam : EuclideanSpace ℝ m) :
    ∇ (fun x => L x lam) (WithLp.toLp 2 (-(Q⁻¹ * Aᵀ) *ᵥ lam.ofLp)) = 0 := by
  exact gradient_fst_minimizer_eq_zero hL hQ lam

-- The fast contraction rate is `c_g = λ_min(Q)`: `osL(-∇_x L(·, λ)) ≤ -λ_min(Q)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 7.14.
example (hL : ∀ x lam, L x lam = 2⁻¹ * (x.ofLp ⬝ᵥ Q *ᵥ x.ofLp) + lam.ofLp ⬝ᵥ (A *ᵥ x.ofLp - b))
    (hQ : Q.PosDef) (lam : EuclideanSpace ℝ m) :
    osL (fun x => -∇ (fun y => L y lam) x) ≤ ((-lambdaMin Q : ℝ) : EReal) := by
  exact oneSidedLipschitz_neg_gradient_fst_le hL hQ lam

-- The interconnection gain of the fast field is `ℓ_gx = ‖A‖₂`: `λ ↦ -∇_x L(x, λ)` is
-- `‖A‖₂`-Lipschitz.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 7.14.
example (hL : ∀ x lam, L x lam = 2⁻¹ * (x.ofLp ⬝ᵥ Q *ᵥ x.ofLp) + lam.ofLp ⬝ᵥ (A *ᵥ x.ofLp - b))
    (x : EuclideanSpace ℝ n) :
    LipschitzWith ‖A‖₊ fun lam => -∇ (fun y => L y lam) x := by
  exact lipschitzWith_neg_gradient_fst hL x

-- The interconnection gain of the slow field is `ℓ_fz = ‖A‖₂`: `x ↦ ∇_λ L(x, λ) = A x - b` is
-- `‖A‖₂`-Lipschitz.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 7.14.
example (hL : ∀ x lam, L x lam = 2⁻¹ * (x.ofLp ⬝ᵥ Q *ᵥ x.ofLp) + lam.ofLp ⬝ᵥ (A *ᵥ x.ofLp - b))
    (lam : EuclideanSpace ℝ m) :
    LipschitzWith ‖A‖₊ fun x => ∇ (L x) lam := by
  exact lipschitzWith_gradient_snd hL lam

-- The reduced field is `f_r(λ) = ∇_λ L(x⋆(λ), λ) = -A Q⁻¹ Aᵀ λ - b`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 7.14.
example (hL : ∀ x lam, L x lam = 2⁻¹ * (x.ofLp ⬝ᵥ Q *ᵥ x.ofLp) + lam.ofLp ⬝ᵥ (A *ᵥ x.ofLp - b))
    (lam : EuclideanSpace ℝ m) :
    ∇ (L (WithLp.toLp 2 (-(Q⁻¹ * Aᵀ) *ᵥ lam.ofLp))) lam =
      WithLp.toLp 2 (-(A * Q⁻¹ * Aᵀ) *ᵥ lam.ofLp - b) := by
  exact gradient_snd_minimizer_eq hL lam

-- The reduced contraction rate is `c_fred = λ_min(A Q⁻¹ Aᵀ)`:
-- `osL(λ ↦ -A Q⁻¹ Aᵀ λ - b) ≤ -λ_min(A Q⁻¹ Aᵀ)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 7.14.
example (hQ : Q.PosDef) :
    osL (fun lam : EuclideanSpace ℝ m => WithLp.toLp 2 (-(A * Q⁻¹ * Aᵀ) *ᵥ lam.ofLp - b)) ≤
      ((-lambdaMin (A * Q⁻¹ * Aᵀ) : ℝ) : EReal) := by
  exact oneSidedLipschitz_reducedField_le hQ

-- For `A` of full row rank the reduced contraction rate is positive: `λ_min(A Q⁻¹ Aᵀ) > 0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 7.14.
example [Nonempty m] (hQ : Q.PosDef) (hA : A.rank = Fintype.card m) :
    0 < lambdaMin (A * Q⁻¹ * Aᵀ) := by
  exact lambdaMin_pos (posDef_mul_inv_mul_transpose hQ hA)

-- The Lipschitz constant of the reduced field is `ℓ_fr = λ_max(A Q⁻¹ Aᵀ)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 7.14.
example (hQ : Q.PosDef) :
    LipschitzWith (lambdaMax (A * Q⁻¹ * Aᵀ)).toNNReal
      fun lam : EuclideanSpace ℝ m => WithLp.toLp 2 (-(A * Q⁻¹ * Aᵀ) *ᵥ lam.ofLp - b) := by
  exact lipschitzWith_reducedField hQ

-- The primal-dual equilibrium `λ⋆ = -(A Q⁻¹ Aᵀ)⁻¹ b`, `x⋆ = -Q⁻¹ Aᵀ λ⋆` is a saddle point of `L`:
-- `L` is convex in `x` and affine in `λ`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 7.14.
example (hL : ∀ x lam, L x lam = 2⁻¹ * (x.ofLp ⬝ᵥ Q *ᵥ x.ofLp) + lam.ofLp ⬝ᵥ (A *ᵥ x.ofLp - b))
    (hQ : Q.PosDef) (hA : A.rank = Fintype.card m) :
    IsSaddlePointOn univ univ L
      (WithLp.toLp 2 (-(Q⁻¹ * Aᵀ) *ᵥ (-((A * Q⁻¹ * Aᵀ)⁻¹ *ᵥ b))))
      (WithLp.toLp 2 (-((A * Q⁻¹ * Aᵀ)⁻¹ *ᵥ b))) := by
  -- `M = A Q⁻¹ Aᵀ` is invertible, so `x⋆` is primal feasible: `A x⋆ = M M⁻¹ b = b`
  have hfeas : A *ᵥ (WithLp.toLp 2 (-(Q⁻¹ * Aᵀ) *ᵥ (-((A * Q⁻¹ * Aᵀ)⁻¹ *ᵥ b)))).ofLp - b = 0 := by
    have h := mul_nonsing_inv _ (posDef_mul_inv_mul_transpose hQ hA).det_pos.ne'.isUnit
    simp only [mulVec_neg, mulVec_mulVec, Matrix.neg_mul, neg_mulVec, neg_neg, ← Matrix.mul_assoc,
      h, one_mulVec, sub_self]
  have hx0 : ∇ (fun x => L x (WithLp.toLp 2 (-((A * Q⁻¹ * Aᵀ)⁻¹ *ᵥ b))))
      (WithLp.toLp 2 (-(Q⁻¹ * Aᵀ) *ᵥ (-((A * Q⁻¹ * Aᵀ)⁻¹ *ᵥ b)))) = 0 :=
    gradient_fst_minimizer_eq_zero hL hQ _
  set lamstar : EuclideanSpace ℝ m := WithLp.toLp 2 (-((A * Q⁻¹ * Aᵀ)⁻¹ *ᵥ b))
  set xstar : EuclideanSpace ℝ n := WithLp.toLp 2 (-(Q⁻¹ * Aᵀ) *ᵥ (-((A * Q⁻¹ * Aᵀ)⁻¹ *ᵥ b)))
  intro x _ lam _
  -- `L(x⋆, ·)` is constant, and `L(·, λ⋆) - L(x⋆, λ⋆) = ½ (x - x⋆)ᵀ Q (x - x⋆) ≥ 0`
  calc L xstar lam = L xstar (lamstar + (lam - lamstar)) := by rw [add_sub_cancel]
    _ = L xstar lamstar := by
      rw [add_snd_eq hL, hfeas, WithLp.toLp_zero, inner_zero_left, add_zero]
    _ ≤ L (xstar + (x - xstar)) lamstar := by
      rw [add_fst_eq hL, ← gradient_fst_eq hL, hx0, inner_zero_left, add_zero]
      have h := hQ.posSemidef.dotProduct_mulVec_nonneg (x - xstar).ofLp
      rw [star_trivial] at h
      linarith
    _ = L x lamstar := by rw [add_sub_cancel]

-- The primal-dual dynamics `λ̇ = ∇_λ L`, `ε ẋ = -∇_x L` are globally exponentially stable for
-- `0 < ε < ε⋆_pd = λ_min(A Q⁻¹ Aᵀ) λ_min(Q)² / (‖A‖₂² (λ_max(A Q⁻¹ Aᵀ) + λ_min(A Q⁻¹ Aᵀ)))`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 7.14.
example [Nonempty m] {Y : Type*}
    {s : ContinuousSystem (EuclideanSpace ℝ m × EuclideanSpace ℝ n) Unit Y} {ε : ℝ}
    (hL : ∀ x lam, L x lam = 2⁻¹ * (x.ofLp ⬝ᵥ Q *ᵥ x.ofLp) + lam.ofLp ⬝ᵥ (A *ᵥ x.ofLp - b))
    (hQ : Q.PosDef)
    (hA : A.rank = Fintype.card m)
    (hs : ∀ t p, s.F t p () = (∇ (L p.2) p.1, ε⁻¹ • -∇ (fun x => L x p.1) p.2))
    (hε : 0 < ε)
    (hεstar : ε * ‖A‖ ^ 2 * (lambdaMax (A * Q⁻¹ * Aᵀ) + lambdaMin (A * Q⁻¹ * Aᵀ)) <
      lambdaMin (A * Q⁻¹ * Aᵀ) * lambdaMin Q ^ 2) :
    s.GloballyExponentiallyStable (WithLp.toLp 2 (-((A * Q⁻¹ * Aᵀ)⁻¹ *ᵥ b)),
      WithLp.toLp 2 (-(Q⁻¹ * Aᵀ) *ᵥ (-((A * Q⁻¹ * Aᵀ)⁻¹ *ᵥ b)))) := by
  have hM := posDef_mul_inv_mul_transpose hQ hA
  have hMmin := lambdaMin_pos hM
  have hMmax := lambdaMax_nonneg hM.posSemidef
  -- `λ_min(Q) > 0`, as the left side of the threshold is nonnegative
  have hQmin : 0 < lambdaMin Q := by
    refine (lambdaMin_nonneg hQ.posSemidef).lt_of_ne fun h => ?_
    have h0 : lambdaMin (A * Q⁻¹ * Aᵀ) * lambdaMin Q ^ 2 = 0 := by rw [← h]; ring
    have h1 : 0 ≤ ε * ‖A‖ ^ 2 * (lambdaMax (A * Q⁻¹ * Aᵀ) + lambdaMin (A * Q⁻¹ * Aᵀ)) :=
      mul_nonneg (mul_nonneg hε.le (sq_nonneg _)) (add_nonneg hMmax hMmin.le)
    linarith
  have hcQ : ((lambdaMin Q).toNNReal : ℝ) = lambdaMin Q := Real.coe_toNNReal _ hQmin.le
  have hcM : ((lambdaMin (A * Q⁻¹ * Aᵀ)).toNNReal : ℝ) = lambdaMin (A * Q⁻¹ * Aᵀ) :=
    Real.coe_toNNReal _ hMmin.le
  -- Corollary 7.13 with `x⋆(λ) = -Q⁻¹ Aᵀ λ` and the constants of Example 7.14
  refine TwoTimescale.PrimalDual.globallyExponentiallyStable
    (xstar := fun lam => WithLp.toLp 2 (-(Q⁻¹ * Aᵀ) *ᵥ lam.ofLp))
    (lamstar := WithLp.toLp 2 (-((A * Q⁻¹ * Aᵀ)⁻¹ *ᵥ b)))
    (c_g := (lambdaMin Q).toNNReal) (c_fred := (lambdaMin (A * Q⁻¹ * Aᵀ)).toNNReal)
    (ℓ_fz := ‖A‖₊) (ℓ_gx := ‖A‖₊) (ℓ_fred := (lambdaMax (A * Q⁻¹ * Aᵀ)).toNNReal) hs hε ?_
    -- (i): `c_g = λ_min(Q)`
    (fun lam => by rw [hcQ]; exact oneSidedLipschitz_neg_gradient_fst_le hL hQ lam)
    (Real.toNNReal_pos.2 hQmin)
    -- (ii): `ℓ_fz = ℓ_gx = ‖A‖₂`
    (lipschitzWith_gradient_snd hL) (lipschitzWith_neg_gradient_fst hL)
    -- (iii): `x⋆(λ) = -Q⁻¹ Aᵀ λ`, `c_fred = λ_min(A Q⁻¹ Aᵀ)`, `ℓ_fred = λ_max(A Q⁻¹ Aᵀ)`
    (gradient_fst_minimizer_eq_zero hL hQ)
    (by simp only [gradient_snd_minimizer_eq hL, hcM]; exact oneSidedLipschitz_reducedField_le hQ)
    (Real.toNNReal_pos.2 hMmin)
    (by simp only [gradient_snd_minimizer_eq hL]; exact lipschitzWith_reducedField hQ) ?_ ?_
  · -- `L` is continuously differentiable: it is a quadratic polynomial
    have h : Function.uncurry L = fun p : EuclideanSpace ℝ n × EuclideanSpace ℝ m =>
        2⁻¹ * (p.1.ofLp ⬝ᵥ Q *ᵥ p.1.ofLp) + p.2.ofLp ⬝ᵥ (A *ᵥ p.1.ofLp - b) :=
      funext fun p => hL p.1 p.2
    rw [h]
    simp only [dotProduct, mulVec, Pi.sub_apply]
    fun_prop
  · -- the equilibrium: `f_r(λ⋆) = M M⁻¹ b - b = 0`
    beta_reduce
    rw [gradient_snd_minimizer_eq hL, WithLp.ofLp_toLp, mulVec_neg, neg_mulVec, neg_neg,
      mulVec_mulVec, mul_nonsing_inv _ hM.det_pos.ne'.isUnit, one_mulVec, sub_self,
      WithLp.toLp_zero]
  · -- the threshold `ε < ε⋆_pd` with these constants
    rw [hcQ, hcM, Real.coe_toNNReal _ hMmax, coe_nnNorm]
    convert hεstar using 1
    ring

end QuadraticPrimalDual

/-! ## The time-scale quantity of the discrete-time two-time-scale interconnection -/

-- For `0 ≤ γ_g < 1` and `δ ≥ 0`, `δ γ_gⁿ / (1 - γ_gⁿ)` is nonincreasing in the number `n ≥ 1`
-- of fast iterations.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 7.6.2.
example {γ_g δ : ℝ} (hγ_g₀ : 0 ≤ γ_g) (hγ_g₁ : γ_g < 1) (hδ : 0 ≤ δ) :
    AntitoneOn (fun n : ℕ => δ * γ_g ^ n / (1 - γ_g ^ n)) (Ici 1) := by
  intro m hm n hn hmn
  simp only [mem_Ici] at hm hn
  simp only [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hδ
  -- `t ↦ t / (1 - t)` is monotone on `[0, 1)` and `γ_gⁿ ≤ γ_gᵐ`
  rw [div_le_div_iff₀ (sub_pos.2 (pow_lt_one₀ hγ_g₀ hγ_g₁ (by omega)))
    (sub_pos.2 (pow_lt_one₀ hγ_g₀ hγ_g₁ (by omega)))]
  rw [mul_sub, mul_sub, mul_one, mul_one, mul_comm (γ_g ^ n)]
  exact sub_le_sub_right (pow_le_pow_of_le_one hγ_g₀ hγ_g₁.le hmn) _

-- For `0 ≤ γ_g < 1`, `δ γ_gⁿ / (1 - γ_gⁿ)` is nondecreasing in the relaxation parameter `δ`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 7.6.2.
example {γ_g : ℝ} {n : ℕ} (hγ_g₀ : 0 ≤ γ_g) (hγ_g₁ : γ_g < 1) :
    Monotone fun δ : ℝ => δ * γ_g ^ n / (1 - γ_g ^ n) := by
  intro a b hab
  simp only [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right hab
    (div_nonneg (pow_nonneg hγ_g₀ n) (sub_nonneg.2 (pow_le_one₀ hγ_g₀ hγ_g₁.le)))
