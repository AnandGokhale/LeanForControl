/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import ControlLib.Contraction.Lure.Defs
import ControlLib.Analysis.SLemma
import Mathlib.Algebra.Order.Star.Real

/-!
# Weighted gradient dynamics

Certificates of absolute contractivity for the weighted gradient dynamics `ẋ = -F ∇f(x)` with
strongly convex smooth costs: the LMI characterization, the eigenvalue bound, and the optimal
rate for symmetric weights.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2),
Propositions 9.26-9.27, Corollary 9.28.
-/

@[expose] public section

open Matrix

namespace Lure

variable {m n p q : ℕ}

/-- The vectors `Qb`, over symmetric `Q` with `νIₙ ⪯ Q ⪯ ℓIₙ`, are the vectors `a` with
`(a - νb)ᵀ(a - ℓb) ≤ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), proof of
Proposition 9.26. -/
@[blueprint "ctds:prop:gradient-flows:ball"
  (title := "Images of a vector under a matrix interval")
  (latexEnv := "lemma")
  (statement := /-- Let $\nu < \ell$ and $a, b \in \mathbb{R}^n$.  There exists a symmetric
    $Q \in \mathbb{R}^{n \times n}$ with $\nu I_n \preceq Q \preceq \ell I_n$ and $a = Q b$ if and
    only if
    \[ (a - \nu b)^\top (a - \ell b) \le 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), proof of
    Proposition~9.26. -/)]
theorem exists_symm_mulVec_iff
    {ν ℓ : ℝ}
    (hνℓ : ν < ℓ)
    (a b : Fin n → ℝ) :
    (∃ Q : Matrix (Fin n) (Fin n) ℝ, Q.IsSymm ∧ (Q - ν • 1).PosSemidef ∧
        (ℓ • 1 - Q).PosSemidef ∧ a = Q *ᵥ b) ↔
      (a - ν • b) ⬝ᵥ (a - ℓ • b) ≤ 0 := by
  constructor
  · -- with `X = Q - νI ⪰ 0` and `Y = ℓI - Q ⪰ 0`:
    -- `(ℓ - ν) (a - νb)ᵀ(a - ℓb) = -((ℓb - a)ᵀX(ℓb - a) + (a - νb)ᵀY(a - νb)) ≤ 0`
    rintro ⟨Q, hQ, hX, hY, rfl⟩
    have h1 := hX.dotProduct_mulVec_nonneg (ℓ • b - Q *ᵥ b)
    have h2 := hY.dotProduct_mulVec_nonneg (Q *ᵥ b - ν • b)
    have hbz : b ⬝ᵥ (Q *ᵥ (Q *ᵥ b)) = (Q *ᵥ b) ⬝ᵥ (Q *ᵥ b) := hQ.dotProduct_mulVec_comm
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, mulVec_sub, mulVec_smul,
      sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (Q *ᵥ b) b, hbz] at h1 h2 ⊢
    nlinarith [sub_pos.2 hνℓ]
  · -- with `p = a - νb` and `t = pᵀb`, take `Q = νI + ppᵀ / t` (and `Q = νI` if `t = 0`)
    intro h
    obtain ⟨p, hp⟩ : ∃ p : Fin n → ℝ, p = a - ν • b := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = p ⬝ᵥ b := ⟨_, rfl⟩
    have ha : a = ν • b + p := by
      rw [hp]
      abel
    -- the hypothesis reads `pᵀp ≤ (ℓ - ν) t`
    have hpp : p ⬝ᵥ p ≤ (ℓ - ν) * t := by
      have e : a - ℓ • b = p - (ℓ - ν) • b := by
        rw [hp, sub_smul]
        abel
      rw [e, ← hp, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h
      rw [ht]
      linarith
    have ht0 : 0 ≤ t := by nlinarith [dotProduct_self_nonneg_real p, sub_pos.2 hνℓ]
    -- the rank-one matrix `ppᵀ`
    have hRmul : ∀ v : Fin n → ℝ, vecMulVec p p *ᵥ v = (p ⬝ᵥ v) • p := fun v ↦ by
      simp [vecMulVec_mulVec]
    have hRpsd : (vecMulVec p p).PosSemidef := by
      simpa using posSemidef_vecMulVec_self_star p
    -- `ppᵀ / t ⪯ (ℓ - ν) I`, by Cauchy–Schwarz
    have hbound : ∀ v : Fin n → ℝ, t⁻¹ * (p ⬝ᵥ v) ^ 2 ≤ (ℓ - ν) * (v ⬝ᵥ v) := by
      intro v
      have hvv := dotProduct_self_nonneg_real v
      have hCS : (p ⬝ᵥ v) ^ 2 ≤ (p ⬝ᵥ p) * (v ⬝ᵥ v) := by
        simpa only [dotProduct, pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p v
      rcases ht0.eq_or_lt with h0 | hpos
      · rw [← h0, _root_.inv_zero, zero_mul]
        exact mul_nonneg (sub_pos.2 hνℓ).le hvv
      · rw [inv_mul_le_iff₀ hpos]
        nlinarith [mul_le_mul_of_nonneg_right hpp hvv]
    have hQs : (ν • (1 : Matrix (Fin n) (Fin n) ℝ) + t⁻¹ • vecMulVec p p).IsSymm :=
      (isSymm_one.smul ν).add (IsSymm.smul (transpose_vecMulVec p p) t⁻¹)
    refine ⟨ν • 1 + t⁻¹ • vecMulVec p p, hQs, ?_, ?_, ?_⟩
    · -- `Q - νI = ppᵀ / t ⪰ 0`
      rw [add_sub_cancel_left]
      exact hRpsd.smul (inv_nonneg.2 ht0)
    · -- `ℓI - Q = (ℓ - ν)I - ppᵀ / t ⪰ 0`
      refine PosSemidef.of_dotProduct_mulVec_nonneg
        (isHermitian_of_isSymm ((isSymm_one.smul ℓ).sub hQs)) fun v ↦ ?_
      simp only [star_trivial, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, hRmul,
        dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm v p]
      nlinarith [hbound v]
    · -- `Qb = νb + (pᵀb / t) p = νb + p = a`
      rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, hRmul, ← ht]
      rcases ht0.eq_or_lt with h0 | hpos
      · rw [← h0, mul_zero] at hpp
        rw [← h0, _root_.inv_zero, zero_smul, add_zero, ha,
          dotProduct_self_eq_zero.1 (le_antisymm hpp (dotProduct_self_nonneg_real p)), add_zero]
      · rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul, ha]

/-- The quadratic form of the LMI matrix of Proposition 9.26 at `[x; y]`. -/
private theorem dotProduct_wgLMI_mulVec
    {P F : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsSymm)
    (a b τ : ℝ)
    (x y : Fin n → ℝ) :
    Sum.elim x y ⬝ᵥ
        ((fromBlocks (P * F + Fᵀ * P + a • P + b • (1 : Matrix (Fin n) (Fin n) ℝ))
          (P * F) (Fᵀ * P) (-(τ • (1 : Matrix (Fin n) (Fin n) ℝ))) :
            Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) *ᵥ Sum.elim x y) =
      2 * (x ⬝ᵥ (P *ᵥ (F *ᵥ x))) + a * (x ⬝ᵥ (P *ᵥ x)) + b * (x ⬝ᵥ x) +
        2 * (x ⬝ᵥ (P *ᵥ (F *ᵥ y))) - τ * (y ⬝ᵥ y) := by
  rw [dotProduct_fromBlocks_mulVec]
  simp only [add_mulVec, smul_mulVec, one_mulVec, neg_mulVec, ← mulVec_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_neg, smul_eq_mul]
  rw [dotProduct_transpose_mulVec_mulVec hP x x, dotProduct_transpose_mulVec_mulVec hP y x]
  ring

/-- The LMI of Proposition 9.26 as an inequality of quadratic forms at `[x; y]`. -/
private theorem wgLMI_form_nonpos
    {P F : Matrix (Fin n) (Fin n) ℝ} {a b τ : ℝ}
    (hP : P.IsSymm)
    (hLMI : (-(fromBlocks (P * F + Fᵀ * P + a • P + b • (1 : Matrix (Fin n) (Fin n) ℝ))
      (P * F) (Fᵀ * P) (-(τ • (1 : Matrix (Fin n) (Fin n) ℝ))))).PosSemidef)
    (x y : Fin n → ℝ) :
    2 * (x ⬝ᵥ (P *ᵥ (F *ᵥ x))) + a * (x ⬝ᵥ (P *ᵥ x)) + b * (x ⬝ᵥ x) +
      2 * (x ⬝ᵥ (P *ᵥ (F *ᵥ y))) - τ * (y ⬝ᵥ y) ≤ 0 := by
  have h := hLMI.dotProduct_mulVec_nonneg (Sum.elim x y)
  rw [star_trivial, neg_mulVec, dotProduct_neg, dotProduct_wgLMI_mulVec hP] at h
  linarith

/-- The constraint `f₂(b, a) = (a - νb)ᵀ(a - ℓb)` of the certificate, expanded. -/
private theorem dotProduct_sub_smul_sub_smul (ν ℓ : ℝ) (b a : Fin n → ℝ) :
    (a - ν • b) ⬝ᵥ (a - ℓ • b) = a ⬝ᵥ a - (ℓ + ν) * (a ⬝ᵥ b) + ν * ℓ * (b ⬝ᵥ b) := by
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm b a]
  ring

/-- The form of the certificate matrix at `b` is `f₁(b, Qb)`, where
`f₁(b, a) = 2c bᵀPb + 2 bᵀPFa`. -/
private theorem dotProduct_certificate_mulVec
    {P F Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsSymm)
    (hQ : Q.IsSymm)
    (c : ℝ)
    (b : Fin n → ℝ) :
    b ⬝ᵥ ((P * F * Q + Q * Fᵀ * P + (2 * c) • P) *ᵥ b) =
      2 * c * (b ⬝ᵥ (P *ᵥ b)) + 2 * (b ⬝ᵥ (P *ᵥ (F *ᵥ (Q *ᵥ b)))) := by
  have e : b ⬝ᵥ (Q *ᵥ (Fᵀ *ᵥ (P *ᵥ b))) = b ⬝ᵥ (P *ᵥ (F *ᵥ (Q *ᵥ b))) := by
    rw [hQ.dotProduct_mulVec_comm, dotProduct_comm, dotProduct_transpose_mulVec_mulVec hP]
  simp only [add_mulVec, smul_mulVec, ← mulVec_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, e]
  ring

/-- The certificate as an implication of scalar quadratic inequalities:
`f₂(b, a) ≤ 0` implies `f₁(b, a) ≤ 0`.  Such an `a` is `Qb` for an admissible `Q`. -/
private theorem CertifiesAbsoluteRate.form_nonpos
    {P F : Matrix (Fin n) (Fin n) ℝ} {ν ℓ c : ℝ}
    (hP : P.IsSymm)
    (hνℓ : ν < ℓ)
    (hcert : CertifiesAbsoluteRate P F ν ℓ c)
    {b a : Fin n → ℝ}
    (hf : a ⬝ᵥ a - (ℓ + ν) * (a ⬝ᵥ b) + ν * ℓ * (b ⬝ᵥ b) ≤ 0) :
    2 * c * (b ⬝ᵥ (P *ᵥ b)) + 2 * (b ⬝ᵥ (P *ᵥ (F *ᵥ a))) ≤ 0 := by
  rw [← dotProduct_sub_smul_sub_smul] at hf
  obtain ⟨Q, hQs, hQ1, hQ2, rfl⟩ := (exists_symm_mulVec_iff hνℓ _ _).2 hf
  have h := (hcert Q hQs hQ1 hQ2).dotProduct_mulVec_nonneg b
  rw [star_trivial, neg_mulVec, dotProduct_neg, dotProduct_certificate_mulVec hP hQs] at h
  linarith

/-- Conversely, the scalar implication `f₂(b, a) ≤ 0 → f₁(b, a) ≤ 0` gives the certificate. -/
private theorem certifiesAbsoluteRate_of_form_nonpos
    {P F : Matrix (Fin n) (Fin n) ℝ} {ν ℓ c : ℝ}
    (hP : P.IsSymm)
    (hνℓ : ν < ℓ)
    (h : ∀ b a : Fin n → ℝ, a ⬝ᵥ a - (ℓ + ν) * (a ⬝ᵥ b) + ν * ℓ * (b ⬝ᵥ b) ≤ 0 →
      2 * c * (b ⬝ᵥ (P *ᵥ b)) + 2 * (b ⬝ᵥ (P *ᵥ (F *ᵥ a))) ≤ 0) :
    CertifiesAbsoluteRate P F ν ℓ c := by
  intro Q hQs hQ1 hQ2
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_of_isSymm ?_) fun b ↦ ?_
  · simp only [IsSymm, transpose_neg, transpose_add, transpose_mul, transpose_smul,
      transpose_transpose, hP.eq, hQs.eq, Matrix.mul_assoc]
    abel
  -- `a = Qb` satisfies the constraint `f₂(b, a) ≤ 0`
  have hf := (exists_symm_mulVec_iff hνℓ (Q *ᵥ b) b).1 ⟨Q, hQs, hQ1, hQ2, rfl⟩
  rw [dotProduct_sub_smul_sub_smul] at hf
  rw [star_trivial, neg_mulVec, dotProduct_neg, dotProduct_certificate_mulVec hP hQs]
  linarith [h b (Q *ᵥ b) hf]

/-- The S-Lemma step of Proposition 9.26: if `f₂(b, a) ≤ 0` implies `f₁(b, a) ≤ 0`, then the
LMI holds with `k = 4c/(ℓ+ν)`, `κ = (ℓ-ν)²/(ℓ+ν)²` and some `τ > 0`. -/
private theorem exists_wgLMI_of_form_nonpos
    {P F : Matrix (Fin n) (Fin n) ℝ} {ν ℓ c k κ : ℝ}
    (hνℓ : ν < ℓ)
    (hF : F ≠ 0)
    (hP : P.PosDef)
    (hd : 0 < ℓ + ν)
    (hk : k * (ℓ + ν) = 4 * c)
    (hκ : κ * (ℓ + ν) ^ 2 = (ℓ - ν) ^ 2)
    (himp : ∀ b a : Fin n → ℝ, a ⬝ᵥ a - (ℓ + ν) * (a ⬝ᵥ b) + ν * ℓ * (b ⬝ᵥ b) ≤ 0 →
      2 * c * (b ⬝ᵥ (P *ᵥ b)) + 2 * (b ⬝ᵥ (P *ᵥ (F *ᵥ a))) ≤ 0) :
    ∃ τ > (0 : ℝ), (-(fromBlocks (P * F + Fᵀ * P + k • P + (τ * κ) • 1)
      (P * F) (Fᵀ * P) (-(τ • 1)))).PosSemidef := by
  have hPs : P.IsSymm := hP.isHermitian.isSymm
  -- the matrices of `f₁` and `f₂` on stacked vectors `[b; a]`
  obtain ⟨N, hNdef⟩ : ∃ N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
      N = fromBlocks ((2 * c) • P) (P * F) (Fᵀ * P) 0 := ⟨_, rfl⟩
  obtain ⟨Q₂, hQ₂def⟩ : ∃ Q₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
      Q₂ = fromBlocks ((ν * ℓ) • (1 : Matrix (Fin n) (Fin n) ℝ))
        ((-((ℓ + ν) / 2)) • (1 : Matrix (Fin n) (Fin n) ℝ))
        ((-((ℓ + ν) / 2)) • (1 : Matrix (Fin n) (Fin n) ℝ)) 1 := ⟨_, rfl⟩
  have hQ₂form : ∀ b a : Fin n → ℝ, Sum.elim b a ⬝ᵥ (Q₂ *ᵥ Sum.elim b a) =
      a ⬝ᵥ a - (ℓ + ν) * (a ⬝ᵥ b) + ν * ℓ * (b ⬝ᵥ b) := by
    intro b a
    rw [hQ₂def, dotProduct_fromBlocks_mulVec]
    simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm b a]
    ring
  have hNform : ∀ b a : Fin n → ℝ, Sum.elim b a ⬝ᵥ (N *ᵥ Sum.elim b a) =
      2 * c * (b ⬝ᵥ (P *ᵥ b)) + 2 * (b ⬝ᵥ (P *ᵥ (F *ᵥ a))) := by
    intro b a
    rw [hNdef, dotProduct_fromBlocks_mulVec]
    simp only [smul_mulVec, zero_mulVec, dotProduct_smul, dotProduct_zero, smul_eq_mul,
      add_zero, ← mulVec_mulVec]
    rw [dotProduct_transpose_mulVec_mulVec hPs a b]
    ring
  -- the implication on stacked vectors
  have himp' : ∀ z : Fin n ⊕ Fin n → ℝ, z ⬝ᵥ (Q₂ *ᵥ z) ≤ 0 → z ⬝ᵥ (N *ᵥ z) ≤ 0 := by
    intro z hz
    rw [← Sum.elim_comp_inl_inr z, hQ₂form] at hz
    rw [← Sum.elim_comp_inl_inr z, hNform]
    exact himp _ _ hz
  -- strict feasibility: `f₂(b, (ℓ+ν)/2 b) < 0` for a nonzero `b`, here a nonzero row of `F`
  obtain ⟨i, hi⟩ : ∃ i, F i ≠ 0 := by
    by_contra h
    push Not at h
    exact hF (funext h)
  have hS : ∃ z : Fin n ⊕ Fin n → ℝ, z ⬝ᵥ (Q₂ *ᵥ z) < 0 := by
    refine ⟨Sum.elim (F i) (((ℓ + ν) / 2) • F i), ?_⟩
    rw [hQ₂form]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    nlinarith [mul_pos (pow_pos (sub_pos.2 hνℓ) 2) (dotProduct_self_pos_real hi)]
  -- the S-Lemma: `N ⪯ λ Q₂` for some `λ ≥ 0`
  have hNs : N.IsSymm := by
    rw [hNdef]
    exact IsSymm.fromBlocks (hPs.smul _) (by rw [transpose_mul, hPs.eq]) (by simp [IsSymm])
  have hQ₂s : Q₂.IsSymm := by
    rw [hQ₂def]
    exact IsSymm.fromBlocks (isSymm_one.smul _) (by rw [transpose_smul, transpose_one])
      isSymm_one
  obtain ⟨lam, hlam, hpsd⟩ := (sLemma_forms hNs hQ₂s hS).1 himp'
  -- `λ = 0` would force `PF = 0`, hence `F = 0`
  have hlampos : 0 < lam := by
    refine lt_of_le_of_ne hlam ?_
    rintro rfl
    rw [zero_smul, zero_sub, hNdef, fromBlocks_neg, neg_zero] at hpsd
    have hPF : P * F = 0 := neg_eq_zero.1 (eq_zero_of_posSemidef_fromBlocks_zero hpsd)
    refine hF (eq_zero_of_posDef_of_form_nonpos hP fun v ↦ ?_)
    rw [mulVec_mulVec, hPF, zero_mulVec, dotProduct_zero]
  -- the S-Lemma inequality `f₁ ≤ λ f₂` at `(b, a) = (2x, (ℓ+ν)(x + y))`
  have hchg : ∀ x y : Fin n → ℝ,
      4 * (ℓ + ν) * (x ⬝ᵥ (P *ᵥ (F *ᵥ x))) + 8 * c * (x ⬝ᵥ (P *ᵥ x)) +
          4 * (ℓ + ν) * (x ⬝ᵥ (P *ᵥ (F *ᵥ y))) ≤
        lam * ((ℓ + ν) ^ 2 * (y ⬝ᵥ y) - (ℓ - ν) ^ 2 * (x ⬝ᵥ x)) := by
    intro x y
    have h := hpsd.dotProduct_mulVec_nonneg (Sum.elim ((2 : ℝ) • x) ((ℓ + ν) • (x + y)))
    rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
      hQ₂form, hNform] at h
    simp only [mulVec_smul, mulVec_add, dotProduct_smul, smul_dotProduct, dotProduct_add,
      add_dotProduct, smul_eq_mul, dotProduct_comm y x] at h
    linarith
  -- with `τ = λ(ℓ+ν)/2` this is `2(ℓ+ν)` times the LMI form at `(x, y)`
  have hreal : ∀ A₁ A₂ A₃ A₄ A₅ : ℝ,
      4 * (ℓ + ν) * A₁ + 8 * c * A₂ + 4 * (ℓ + ν) * A₄ ≤
        lam * ((ℓ + ν) ^ 2 * A₅ - (ℓ - ν) ^ 2 * A₃) →
      2 * A₁ + k * A₂ + lam * (ℓ + ν) / 2 * κ * A₃ + 2 * A₄ - lam * (ℓ + ν) / 2 * A₅ ≤ 0 := by
    intro A₁ A₂ A₃ A₄ A₅ h
    have e : 2 * (ℓ + ν) * (2 * A₁ + k * A₂ + lam * (ℓ + ν) / 2 * κ * A₃ + 2 * A₄ -
          lam * (ℓ + ν) / 2 * A₅) =
        4 * (ℓ + ν) * A₁ + 8 * c * A₂ + 4 * (ℓ + ν) * A₄ -
          lam * ((ℓ + ν) ^ 2 * A₅ - (ℓ - ν) ^ 2 * A₃) := by
      linear_combination 2 * A₂ * hk + lam * A₃ * hκ
    by_contra hc
    push Not at hc
    linarith [mul_pos (mul_pos two_pos hd) hc]
  refine ⟨lam * (ℓ + ν) / 2, div_pos (mul_pos hlampos hd) two_pos,
    PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_of_isSymm (IsSymm.fromBlocks ?_
      (by rw [transpose_mul, hPs.eq]) (isSymm_one.smul _).neg).neg) fun v ↦ ?_⟩
  · simp only [IsSymm, transpose_add, transpose_mul, transpose_smul, transpose_transpose,
      transpose_one, hPs.eq]
    abel
  rw [← Sum.elim_comp_inl_inr v, star_trivial, neg_mulVec, dotProduct_neg,
    dotProduct_wgLMI_mulVec hPs]
  linarith [hreal _ _ _ _ _ (hchg (v ∘ Sum.inl) (v ∘ Sum.inr))]

/-- The converse step of Proposition 9.26: the LMI with `τ > 0` gives the implication
`f₂(b, a) ≤ 0 → f₁(b, a) ≤ 0`, through the LMI form at `((ℓ+ν)b, 2a - (ℓ+ν)b)`. -/
private theorem form_nonpos_of_wgLMI
    {P F : Matrix (Fin n) (Fin n) ℝ} {ν ℓ c k κ τ : ℝ}
    (hP : P.IsSymm)
    (hd : 0 < ℓ + ν)
    (hk : k * (ℓ + ν) = 4 * c)
    (hκ : κ * (ℓ + ν) ^ 2 = (ℓ - ν) ^ 2)
    (hτ : 0 < τ)
    (hLMI : (-(fromBlocks (P * F + Fᵀ * P + k • P + (τ * κ) • 1)
      (P * F) (Fᵀ * P) (-(τ • 1)))).PosSemidef)
    (b a : Fin n → ℝ)
    (hf : a ⬝ᵥ a - (ℓ + ν) * (a ⬝ᵥ b) + ν * ℓ * (b ⬝ᵥ b) ≤ 0) :
    2 * c * (b ⬝ᵥ (P *ᵥ b)) + 2 * (b ⬝ᵥ (P *ᵥ (F *ᵥ a))) ≤ 0 := by
  have h := wgLMI_form_nonpos hP hLMI ((ℓ + ν) • b) ((2 : ℝ) • a - (ℓ + ν) • b)
  simp only [mulVec_smul, mulVec_sub, dotProduct_smul, smul_dotProduct, dotProduct_sub,
    sub_dotProduct, smul_eq_mul, dotProduct_comm b a] at h
  have hk' : k * ((ℓ + ν) ^ 2 * (b ⬝ᵥ (P *ᵥ b))) =
      4 * c * ((ℓ + ν) * (b ⬝ᵥ (P *ᵥ b))) := by
    linear_combination (ℓ + ν) * (b ⬝ᵥ (P *ᵥ b)) * hk
  have hκ' : τ * κ * ((ℓ + ν) ^ 2 * (b ⬝ᵥ b)) = τ * ((ℓ - ν) ^ 2 * (b ⬝ᵥ b)) := by
    linear_combination τ * (b ⬝ᵥ b) * hκ
  have hτf := mul_nonpos_of_nonneg_of_nonpos hτ.le hf
  by_contra hc
  push Not at hc
  linarith [mul_pos hd hc]

/-- Exact certificate for weighted gradient dynamics: for `F ≠ 0`, `P ≻ 0` and
`0 < ν < ℓ`, `P` certifies the absolute rate `c` if and only if, for some `τ > 0`,
`[PF + FᵀP + (4c/(ℓ+ν)) P + τ ((ℓ-ν)²/(ℓ+ν)²) Iₙ, PF; FᵀP, -τIₙ] ⪯ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 9.26. -/
@[blueprint "ctds:prop:gradient-flows"
  (title := "Exact certificates for weighted gradient dynamics")
  (statement := /-- Let $F \in \mathbb{R}^{n \times n}$ be nonzero, $P = P^\top \succ 0$, $c \in
    \mathbb{R}$ and $0 < \nu < \ell$. Then $P$ certifies the absolute rate $c$ for the weight $F$
    and the cost class $(\nu, \ell)$ (\cref{ctds:eq:wg-absolute-rate}) if and only if there exists
    $\tau > 0$ such that
    \[ \begin{bmatrix}
      P F + F^\top P + \frac{4c}{\ell + \nu} P + \tau \frac{(\ell - \nu)^2}{(\ell + \nu)^2} I_n
      & P F \\
      F^\top P & -\tau I_n \end{bmatrix} \preceq 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~9.26. -/)]
theorem certifiesAbsoluteRate_iff_lmi
    {P F : Matrix (Fin n) (Fin n) ℝ} {ν ℓ c : ℝ}
    (hν : 0 < ν)
    (hνℓ : ν < ℓ)
    (hF : F ≠ 0)
    (hP : P.PosDef) :
    CertifiesAbsoluteRate P F ν ℓ c ↔
      ∃ τ > (0 : ℝ),
        (-(fromBlocks
          (P * F + Fᵀ * P + (4 * c / (ℓ + ν)) • P + (τ * ((ℓ - ν) ^ 2 / (ℓ + ν) ^ 2)) • 1)
          (P * F) (Fᵀ * P) (-(τ • 1)))).PosSemidef := by
  have hPs : P.IsSymm := hP.isHermitian.isSymm
  have hd : 0 < ℓ + ν := by linarith
  -- the two scalar coefficients `k = 4c/(ℓ+ν)` and `κ = (ℓ-ν)²/(ℓ+ν)²`
  have hk : 4 * c / (ℓ + ν) * (ℓ + ν) = 4 * c := div_mul_cancel₀ _ hd.ne'
  have hκ : (ℓ - ν) ^ 2 / (ℓ + ν) ^ 2 * (ℓ + ν) ^ 2 = (ℓ - ν) ^ 2 :=
    div_mul_cancel₀ _ (pow_ne_zero 2 hd.ne')
  -- both sides are equivalent to `∀ b a, f₂(b, a) ≤ 0 → f₁(b, a) ≤ 0`
  calc CertifiesAbsoluteRate P F ν ℓ c
      ↔ ∀ b a : Fin n → ℝ, a ⬝ᵥ a - (ℓ + ν) * (a ⬝ᵥ b) + ν * ℓ * (b ⬝ᵥ b) ≤ 0 →
          2 * c * (b ⬝ᵥ (P *ᵥ b)) + 2 * (b ⬝ᵥ (P *ᵥ (F *ᵥ a))) ≤ 0 :=
        ⟨fun hcert _ _ ↦ hcert.form_nonpos hPs hνℓ, certifiesAbsoluteRate_of_form_nonpos hPs hνℓ⟩
    _ ↔ _ :=
        ⟨exists_wgLMI_of_form_nonpos hνℓ hF hP hd hk hκ,
          fun ⟨_, hτ, hLMI⟩ ↦ form_nonpos_of_wgLMI hPs hd hk hκ hτ hLMI⟩

/-- The certificate at the test matrix `Q = νIₙ`: `-(ν(PF + FᵀP) + 2cP) ⪰ 0`. -/
private theorem CertifiesAbsoluteRate.posSemidef_smul_one
    {P F : Matrix (Fin n) (Fin n) ℝ} {ν ℓ c : ℝ}
    (hνℓ : ν ≤ ℓ)
    (hcert : CertifiesAbsoluteRate P F ν ℓ c) :
    (-(ν • (P * F + Fᵀ * P) + (2 * c) • P)).PosSemidef := by
  have h := hcert (ν • 1) (isSymm_one.smul ν) (by rw [sub_self]; exact PosSemidef.zero)
    (by rw [← sub_smul]; exact PosSemidef.one.smul (sub_nonneg.2 hνℓ))
  rwa [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
    ← smul_add] at h

/-- The real and imaginary parts `u`, `v` of an eigenvector `z = u + iv` of the real matrix `F`
for the eigenvalue `μ`: one of them is nonzero, and `Fu = Re μ u - Im μ v`,
`Fv = Re μ v + Im μ u`. -/
private theorem exists_re_im_of_eigen
    {F : Matrix (Fin n) (Fin n) ℝ} {μ : ℂ} {z : Fin n → ℂ}
    (hz : z ≠ 0)
    (hμ : F.map Complex.ofReal *ᵥ z = μ • z) :
    ∃ u v : Fin n → ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ F *ᵥ u = μ.re • u - μ.im • v ∧
      F *ᵥ v = μ.re • v + μ.im • u := by
  refine ⟨fun i ↦ (z i).re, fun i ↦ (z i).im, ?_, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    exact hz (funext fun i ↦ Complex.ext (congrFun hc.1 i) (congrFun hc.2 i))
  · funext i
    have h := congrArg Complex.re (congrFun hμ i)
    simpa only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Pi.sub_apply] using h
  · funext i
    have h := congrArg Complex.im (congrFun hμ i)
    simpa only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Pi.add_apply] using h

/-- The eigenvalue bound for `F = 0`: then `μ = 0`, and the certificate at `Q = νIₙ` gives
`c ≤ 0`. -/
private theorem eigenvalue_bound_of_eq_zero
    {P : Matrix (Fin n) (Fin n) ℝ} {ν ℓ c : ℝ}
    (hνℓ : ν < ℓ)
    (hP : P.PosDef)
    (hcert : CertifiesAbsoluteRate P 0 ν ℓ c)
    {μ : ℂ} {z : Fin n → ℂ}
    (hz : z ≠ 0)
    (hμ : (0 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal *ᵥ z = μ • z)
    {w : Fin n → ℝ}
    (hw : w ≠ 0) :
    2 * c ≤ (ℓ + ν) * (-μ.re) - (ℓ - ν) * ‖μ‖ := by
  have hμ0 : μ = 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
    have h := congrFun hμ i
    rw [show ((0 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal *ᵥ z) i = 0 by
        simp [mulVec, dotProduct], Pi.smul_apply, smul_eq_mul] at h
    exact (mul_eq_zero.1 h.symm).resolve_right hi
  have h := (hcert.posSemidef_smul_one hνℓ.le).dotProduct_mulVec_nonneg w
  simp only [star_trivial, Matrix.mul_zero, Matrix.zero_mul, transpose_zero, add_zero,
    smul_zero, zero_add, neg_mulVec, smul_mulVec, dotProduct_neg, dotProduct_smul,
    smul_eq_mul] at h
  have hPw : 0 < w ⬝ᵥ (P *ᵥ w) := by simpa only [star_trivial] using hP.dotProduct_mulVec_pos hw
  rw [hμ0, Complex.zero_re, norm_zero]
  nlinarith

/-- The eigenvalue bound from the LMI of Proposition 9.26, in scalar form: with `α = z* P z > 0`,
`N = z* z > 0` and `t = α / (τ N)`, the LMI at the complex vector `(z, t μ̄ z)` and a completion
of the square give `2c ≤ (ℓ+ν)(-Re μ) - (ℓ-ν)|μ|`. -/
private theorem eigenvalue_bound_of_wgLMI
    {P F : Matrix (Fin n) (Fin n) ℝ} {ν ℓ c k κ τ : ℝ}
    (hP : P.PosDef)
    (hd : 0 < ℓ + ν)
    (hk : k * (ℓ + ν) = 4 * c)
    (hκ : κ * (ℓ + ν) ^ 2 = (ℓ - ν) ^ 2)
    (hτ : 0 < τ)
    (hLMI : (-(fromBlocks (P * F + Fᵀ * P + k • P + (τ * κ) • 1)
      (P * F) (Fᵀ * P) (-(τ • 1)))).PosSemidef)
    {μ : ℂ} {u v : Fin n → ℝ}
    (hcase : u ≠ 0 ∨ v ≠ 0)
    (hFu : F *ᵥ u = μ.re • u - μ.im • v)
    (hFv : F *ᵥ v = μ.re • v + μ.im • u) :
    2 * c ≤ (ℓ + ν) * (-μ.re) - (ℓ - ν) * ‖μ‖ := by
  have hPs : P.IsSymm := hP.isHermitian.isSymm
  have hPnn : ∀ w : Fin n → ℝ, 0 ≤ w ⬝ᵥ (P *ᵥ w) := fun w ↦ by
    simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg w
  have hPpos : ∀ w : Fin n → ℝ, w ≠ 0 → 0 < w ⬝ᵥ (P *ᵥ w) := fun w hw ↦ by
    simpa only [star_trivial] using hP.dotProduct_mulVec_pos hw
  -- `α = z* P z > 0` and `N = z* z > 0`
  obtain ⟨α, hαdef⟩ : ∃ α : ℝ, α = u ⬝ᵥ (P *ᵥ u) + v ⬝ᵥ (P *ᵥ v) := ⟨_, rfl⟩
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = u ⬝ᵥ u + v ⬝ᵥ v := ⟨_, rfl⟩
  have hα : 0 < α := by
    rcases hcase with h | h
    · linarith [hPpos u h, hPnn v]
    · linarith [hPpos v h, hPnn u]
  have hN : 0 < N := by
    rcases hcase with h | h
    · linarith [dotProduct_self_pos_real h, dotProduct_self_nonneg_real v]
    · linarith [dotProduct_self_pos_real h, dotProduct_self_nonneg_real u]
  have hnorm : ‖μ‖ ^ 2 = μ.re ^ 2 + μ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  -- the scalar `t = z* P z / (τ z* z)` of the textbook (there `p`, with `z* z = 1`)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t * (τ * N) = α :=
    ⟨α * (τ * N)⁻¹, by rw [mul_assoc, inv_mul_cancel₀ (mul_pos hτ hN).ne', mul_one]⟩
  -- the sum of the LMI at the real and imaginary parts of the complex vector `(z, t μ̄ z)`
  -- is the Hermitian form of the LMI at `(z, t μ̄ z)`
  have h1 := wgLMI_form_nonpos hPs hLMI u (t • (μ.re • u + μ.im • v))
  have h2 := wgLMI_form_nonpos hPs hLMI v (t • (μ.re • v - μ.im • u))
  simp only [mulVec_smul, mulVec_add, mulVec_sub, hFu, hFv, dotProduct_smul, smul_dotProduct,
    dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct, smul_eq_mul,
    hPs.dotProduct_mulVec_comm (x := v) (y := u), dotProduct_comm v u] at h1 h2
  have main : (2 * μ.re + k) * α + τ * κ * N + 2 * t * (μ.re ^ 2 + μ.im ^ 2) * α -
      τ * t ^ 2 * (μ.re ^ 2 + μ.im ^ 2) * N ≤ 0 := by
    rw [hαdef, hNdef]
    linarith
  -- completing the square: `κ + |μ|² t² ≥ 2 ((ℓ-ν)/(ℓ+ν)) |μ| t`
  have hid : (ℓ + ν) ^ 2 * ((2 * μ.re + k) * α + τ * κ * N +
        2 * t * (μ.re ^ 2 + μ.im ^ 2) * α - τ * t ^ 2 * (μ.re ^ 2 + μ.im ^ 2) * N) =
      2 * (ℓ + ν) * α * (2 * c + (ℓ + ν) * μ.re + (ℓ - ν) * ‖μ‖) +
        τ * N * (ℓ - ν - (ℓ + ν) * t * ‖μ‖) ^ 2 := by
    linear_combination (ℓ + ν) * α * hk + τ * N * hκ +
      (2 * (ℓ - ν) * (ℓ + ν) * ‖μ‖ - 2 * (ℓ + ν) ^ 2 * t * (μ.re ^ 2 + μ.im ^ 2)) * ht -
      τ * N * (ℓ + ν) ^ 2 * t ^ 2 * hnorm
  have hsq : 0 ≤ τ * N * (ℓ - ν - (ℓ + ν) * t * ‖μ‖) ^ 2 :=
    mul_nonneg (mul_pos hτ hN).le (sq_nonneg _)
  have hle := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (ℓ + ν)) main
  by_contra hc
  push Not at hc
  have hG : 0 < 2 * c + (ℓ + ν) * μ.re + (ℓ - ν) * ‖μ‖ := by linarith
  linarith [mul_pos (mul_pos (mul_pos two_pos hd) hα) hG]

/-- Eigenvalue bound: if `P ≻ 0` certifies the absolute rate `c`, then every complex
eigenvalue `μ` of `F` satisfies `2c ≤ (ℓ + ν)(-Re μ) - (ℓ - ν)|μ|`.  No `F ≠ 0` is needed.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 9.27(i). -/
@[blueprint "ctds:prop:wg-eigenvalues:i"
  (title := "Eigenvalue bound for weighted gradient dynamics")
  (statement := /-- Let $0 < \nu < \ell$, let $F \in \mathbb{R}^{n \times n}$, and let $P = P^\top
    \succ 0$ certify the absolute rate $c$ for the weight $F$ and the cost class $(\nu, \ell)$
    (\cref{ctds:eq:wg-absolute-rate}). If $\mu \in \mathbb{C}$ is an eigenvalue of $F$, that is, $F
    z = \mu z$ for some nonzero $z \in \mathbb{C}^n$, then
    \[ 2 c \le (\ell + \nu) \bigl(-\operatorname{Re}(\mu)\bigr) - (\ell - \nu) |\mu|. \]
    The weight $F$ may be zero.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~9.27 (i). -/)]
theorem certifiesAbsoluteRate_eigenvalue_bound
    {P F : Matrix (Fin n) (Fin n) ℝ} {ν ℓ c : ℝ}
    (hν : 0 < ν)
    (hνℓ : ν < ℓ)
    (hP : P.PosDef)
    (hcert : CertifiesAbsoluteRate P F ν ℓ c)
    {μ : ℂ} {z : Fin n → ℂ}
    (hz : z ≠ 0)
    (hμ : F.map Complex.ofReal *ᵥ z = μ • z) :
    2 * c ≤ (ℓ + ν) * (-μ.re) - (ℓ - ν) * ‖μ‖ := by
  -- real and imaginary parts `u`, `v` of the eigenvector `z = u + iv`, one of them nonzero
  obtain ⟨u, v, hcase, hFu, hFv⟩ := exists_re_im_of_eigen hz hμ
  rcases eq_or_ne F 0 with rfl | hF
  · -- degenerate case `F = 0`
    obtain ⟨w, hw⟩ : ∃ w : Fin n → ℝ, w ≠ 0 := hcase.elim (⟨u, ·⟩) (⟨v, ·⟩)
    exact eigenvalue_bound_of_eq_zero hνℓ hP hcert hz hμ hw
  · -- `F ≠ 0`: the LMI of Proposition 9.26, with some `τ > 0`
    have hd : 0 < ℓ + ν := by linarith
    obtain ⟨τ, hτ, hLMI⟩ := (certifiesAbsoluteRate_iff_lmi hν hνℓ hF hP).1 hcert
    exact eigenvalue_bound_of_wgLMI hP hd (div_mul_cancel₀ _ hd.ne')
      (div_mul_cancel₀ _ (pow_ne_zero 2 hd.ne')) hτ hLMI hcase hFu hFv

/-- A positive eigenvalue bound places `μ` in the sector
`Re μ < 0`, `|Im μ| < (2√(νℓ)/(ℓ - ν)) (-Re μ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 9.27(i). -/
@[blueprint "ctds:prop:wg-eigenvalues:sector"
  (title := "Eigenvalues in a sector")
  (statement := /-- Let $0 < \nu < \ell$ and $\mu \in \mathbb{C}$ with
    $(\ell + \nu) \bigl(-\operatorname{Re}(\mu)\bigr) - (\ell - \nu) |\mu| > 0$.  Then
    \[ \operatorname{Re}(\mu) < 0 \quad \text{and} \quad
      |\operatorname{Im}(\mu)| < \frac{2 \sqrt{\nu \ell}}{\ell - \nu}
      \bigl(-\operatorname{Re}(\mu)\bigr). \]
    With \cref{ctds:prop:wg-eigenvalues:i}, a certificate of a rate $c > 0$ places every
    eigenvalue of $F$ in this sector.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~9.27 (i). -/)]
theorem eigenvalue_mem_sector
    {ν ℓ : ℝ} {μ : ℂ}
    (hν : 0 < ν)
    (hνℓ : ν < ℓ)
    (h : 0 < (ℓ + ν) * (-μ.re) - (ℓ - ν) * ‖μ‖) :
    μ.re < 0 ∧ |μ.im| < 2 * Real.sqrt (ν * ℓ) / (ℓ - ν) * (-μ.re) := by
  have hd : 0 < ℓ - ν := sub_pos.2 hνℓ
  -- `0 ≤ (ℓ - ν)|μ| < (ℓ + ν)(-Re μ)`, hence `Re μ < 0`
  have ha : 0 ≤ (ℓ - ν) * ‖μ‖ := mul_nonneg hd.le (norm_nonneg μ)
  have hre : μ.re < 0 := by
    by_contra hc
    push Not at hc
    have h1 : 0 ≤ (ℓ + ν) * μ.re := mul_nonneg (by linarith) hc
    linarith
  refine ⟨hre, ?_⟩
  -- squaring, with `|μ|² = (Re μ)² + (Im μ)²`: `(ℓ - ν)² (Im μ)² < 4νℓ (Re μ)²`
  have hsq : ((ℓ - ν) * ‖μ‖) ^ 2 < ((ℓ + ν) * (-μ.re)) ^ 2 :=
    sq_lt_sq' (by linarith) (by linarith)
  have hnorm : ‖μ‖ ^ 2 = μ.re ^ 2 + μ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hs : Real.sqrt (ν * ℓ) ^ 2 = ν * ℓ := Real.sq_sqrt (mul_pos hν (hν.trans hνℓ)).le
  have hkey : ((ℓ - ν) * |μ.im|) ^ 2 < (2 * Real.sqrt (ν * ℓ) * (-μ.re)) ^ 2 := by
    have e1 : ((ℓ - ν) * |μ.im|) ^ 2 = ((ℓ - ν) * ‖μ‖) ^ 2 - (ℓ - ν) ^ 2 * μ.re ^ 2 := by
      linear_combination (ℓ - ν) ^ 2 * sq_abs μ.im - (ℓ - ν) ^ 2 * hnorm
    have e2 : (2 * Real.sqrt (ν * ℓ) * (-μ.re)) ^ 2 =
        ((ℓ + ν) * (-μ.re)) ^ 2 - (ℓ - ν) ^ 2 * μ.re ^ 2 := by
      linear_combination 4 * μ.re ^ 2 * hs
    rw [e1, e2]
    linarith
  -- take square roots, both sides being nonnegative, and divide by `ℓ - ν > 0`
  have h3 := sq_lt_sq.1 hkey
  rw [abs_of_nonneg (mul_nonneg hd.le (abs_nonneg _)),
    abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
      (neg_nonneg.2 hre.le))] at h3
  rw [div_mul_eq_mul_div, lt_div_iff₀ hd]
  linarith

/-- Symmetric weights: if `F = Fᵀ` and `-F ⪰ μIₙ` with `μ > 0`, then `P = (-F)⁻¹` gives
`(FΔg)ᵀ P Δx ≤ -νμ ΔxᵀPΔx` for every `ν`-strongly monotone map `g`, in particular for the
gradient of every differentiable `ν`-strongly convex cost, smooth or not.  With
`μ = λ_min(-F)` this is the rate `ν λ_min(-F)` of the book.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 9.28. -/
@[blueprint "ctds:cor:wg-symmetric:rate"
  (title := "Symmetric weights and preconditioning")
  (latexEnv := "corollary")
  (statement := /-- Let $F \in \mathbb{R}^{n \times n}$ be symmetric with $-F \succeq \mu I_n$ for
    some $\mu > 0$, let $\nu \ge 0$, and let $g : \mathbb{R}^n \to \mathbb{R}^n$ be $\nu$-strongly
    monotone: $\bigl(g(x) - g(y)\bigr)^\top (x - y) \ge \nu \|x - y\|_2^2$ for all $x, y \in
    \mathbb{R}^n$. Then, with $P = (-F)^{-1}$,
    \[ \bigl(F g(x) - F g(y)\bigr)^\top P (x - y) \le -\nu \mu \, (x - y)^\top P (x - y)
      \qquad \text{for all } x, y \in \mathbb{R}^n. \]
    The gradient of a differentiable $\nu$-strongly convex cost, $\ell$-smooth or not, is such a
    map $g$.  With $\mu = \lambda_{\min}(-F)$ this is the rate $\nu \lambda_{\min}(-F)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~9.28. -/)]
theorem weightedGradient_symmetric_rate
    {F : Matrix (Fin n) (Fin n) ℝ} {g : (Fin n → ℝ) → Fin n → ℝ} {ν μ : ℝ}
    (hF : F.IsSymm)
    (hν : 0 ≤ ν)
    (hμ : 0 < μ)
    (hμF : (-F - μ • 1).PosSemidef)
    (hg : ∀ x y, ν * ((x - y) ⬝ᵥ (x - y)) ≤ (g x - g y) ⬝ᵥ (x - y))
    (x y : Fin n → ℝ) :
    (F *ᵥ g x - F *ᵥ g y) ⬝ᵥ ((-F)⁻¹ *ᵥ (x - y)) ≤
      -(ν * μ) * ((x - y) ⬝ᵥ ((-F)⁻¹ *ᵥ (x - y))) := by
  -- `-F ⪰ μ I`: `μ zᵀz ≤ zᵀ(-F)z`; hence `-F` is invertible
  have hN : ∀ z : Fin n → ℝ, μ * (z ⬝ᵥ z) ≤ z ⬝ᵥ ((-F) *ᵥ z) := by
    intro z
    have h := hμF.dotProduct_mulVec_nonneg z
    rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
      smul_eq_mul] at h
    linarith
  have hdet : (-F).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hNv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h1 := hN v
    rw [hNv, dotProduct_zero] at h1
    linarith [mul_pos hμ (dotProduct_self_pos_real hv)]
  -- with `z = PΔx`: `Δx = (-F) z`
  obtain ⟨z, hz⟩ : ∃ z, z = (-F)⁻¹ *ᵥ (x - y) := ⟨_, rfl⟩
  have hxz : x - y = (-F) *ᵥ z := by
    rw [hz, mulVec_mulVec, Matrix.mul_nonsing_inv (-F) (isUnit_iff_ne_zero.2 hdet), one_mulVec]
  rw [← hz]
  -- `PF = -I`: the left-hand side is `-Δgᵀ Δx`
  have hLHS : (F *ᵥ g x - F *ᵥ g y) ⬝ᵥ z = -((g x - g y) ⬝ᵥ (x - y)) := by
    rw [← mulVec_sub, hxz, hF.neg.dotProduct_mulVec_comm, neg_mulVec, dotProduct_neg,
      neg_neg, dotProduct_comm]
  -- `μ ΔxᵀPΔx ≤ ‖Δx‖₂²`, from `μ zᵀz ≤ zᵀΔx` and `‖Δx - μ z‖² ≥ 0`
  have key : μ * ((x - y) ⬝ᵥ z) ≤ (x - y) ⬝ᵥ (x - y) := by
    have h1 := hN z
    rw [← hxz] at h1
    have h2 := dotProduct_self_nonneg_real (x - y - μ • z)
    generalize x - y = w at h1 h2 ⊢
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, dotProduct_comm z w] at h2 h1 ⊢
    nlinarith [mul_le_mul_of_nonneg_left h1 hμ.le]
  rw [hLHS]
  nlinarith [hg x y, mul_le_mul_of_nonneg_left key hν]

/-- Optimality: if `Fv = -μv` for some `v ≠ 0`, then no `P ≻ 0` certifies an absolute rate
larger than `νμ`.  With `μ = λ_min(-F)`, the rate of the symmetric metric is optimal.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 9.28. -/
@[blueprint "ctds:cor:wg-symmetric:optimal"
  (title := "Optimality of the symmetric metric")
  (latexEnv := "corollary")
  (statement := /-- Let $\nu < \ell$, let $F \in \mathbb{R}^{n \times n}$, and let $P = P^\top \succ
    0$ certify the absolute rate $c$ for the weight $F$ and the cost class $(\nu, \ell)$
    (\cref{ctds:eq:wg-absolute-rate}). If $F v = -\mu v$ for some $\mu \in \mathbb{R}$ and some
    nonzero $v \in \mathbb{R}^n$, then $c \le \nu \mu$. For symmetric $F \prec 0$ and $\mu =
    \lambda_{\min}(-F)$, the rate of \cref{ctds:cor:wg-symmetric:rate} is therefore optimal.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~9.28. -/)]
theorem certifiesAbsoluteRate_le_of_eigenvector
    {P F : Matrix (Fin n) (Fin n) ℝ} {ν ℓ c μ : ℝ}
    (hνℓ : ν < ℓ)
    (hP : P.PosDef)
    (hcert : CertifiesAbsoluteRate P F ν ℓ c)
    {v : Fin n → ℝ}
    (hv : v ≠ 0)
    (hFv : F *ᵥ v = -μ • v) :
    c ≤ ν * μ := by
  -- the certificate at the test matrix `Q = νIₙ`, the Hessian of `(ν/2)‖x‖₂²`, evaluated at the
  -- eigenvector, with `vᵀPFv = vᵀFᵀPv = -μ vᵀPv`: `(2c - 2νμ) vᵀPv ≤ 0`
  have h := (hcert.posSemidef_smul_one hνℓ.le).dotProduct_mulVec_nonneg v
  simp only [star_trivial, neg_mulVec, add_mulVec, smul_mulVec, dotProduct_neg, dotProduct_add,
    dotProduct_smul, smul_eq_mul, ← mulVec_mulVec] at h
  rw [dotProduct_mulVec v Fᵀ, vecMul_transpose] at h
  simp only [hFv, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h
  have hpos := hP.dotProduct_mulVec_pos hv
  rw [star_trivial] at hpos
  by_contra hc
  push Not at hc
  nlinarith [mul_pos (sub_pos.2 hc) hpos]

end Lure
