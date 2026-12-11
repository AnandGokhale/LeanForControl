/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import ControlLib.Contraction.Norms.WeightedNorm
public import ControlLib.Contraction.Semicontraction.Defs
public import ControlLib.MatrixAlgebra.Spectrum
public import Mathlib.Analysis.Matrix.Order
import ControlLib.Contraction.Norms.NormDesign.NormalForms
import ControlLib.Contraction.Semicontraction.InducedSeminorm
import ControlLib.Contraction.Semicontraction.LinearBounds
import ControlLib.Contraction.Semicontraction.Seminorms
import ControlLib.LinearSystems.Stability.Discrete.LyapunovEquation
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-!
# Seminorms of positive semidefinite matrices

For a positive semidefinite `P`, the seminorm `‖v‖_{2,P^{1/2}} = √(vᵀ P v)`: its induced
seminorm and log seminorm are the optimal values of matrix inequalities, in general and when the
kernel is invariant, and weights `P` with a prescribed kernel achieve the spectral radius and the
spectral abscissa of the perpendicular block up to any `ε > 0`. In coordinates, its restricted
perpendicular norm is the weighted Euclidean norm with weight `Vqᵀ P Vq ≻ 0`.
-/

@[expose] public section

open Matrix Set Filter Topology VectorNorm
open scoped MatrixOrder

namespace Semicontraction

variable {ι κ κ₁ κ₂ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]

/-- The square of `‖v‖_{2,P^{1/2}}` is the quadratic form `vᵀ P v`. -/
@[blueprint "lem:semicontraction-psdSeminorm-sq"
  (title := "Square of a positive semidefinite seminorm")
  (latexEnv := "lemma")
  (statement := /-- For $P = P^\top \succeq 0$ and $v \in \mathbb{R}^n$,
    $\|v\|_{2,P^{1/2}}^2 = v^\top P v$ (\cref{def:semicontraction-psdSeminorm}). -/)
  (proof := /-- $\|P^{1/2} v\|_2^2 = v^\top (P^{1/2})^\top P^{1/2} v$, and $P^{1/2}$ is
    symmetric with $P^{1/2} P^{1/2} = P$. -/)]
theorem psdSeminorm_sq {P : Matrix ι ι ℝ} (hP : P.PosSemidef) (v : ι → ℝ) :
    psdSeminorm P v ^ 2 = v ⬝ᵥ (P *ᵥ v) := by
  have hs : (CFC.sqrt P)ᵀ = CFC.sqrt P := by
    simpa using (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg P)).isHermitian.eq
  have hss : CFC.sqrt P * CFC.sqrt P = P := CFC.sqrt_mul_sqrt_self P (nonneg_iff_posSemidef.2 hP)
  have h : psdSeminorm P v = lpNorm ℝ 2 (CFC.sqrt P *ᵥ v) := rfl
  rw [h, lpNorm_two_sq]
  simp only [Real.norm_eq_abs, sq_abs]
  have e : ∑ i, (CFC.sqrt P *ᵥ v) i ^ 2 = (CFC.sqrt P *ᵥ v) ⬝ᵥ (CFC.sqrt P *ᵥ v) := by
    simp [dotProduct, sq]
  rw [e, ← dotProduct_transpose_mulVec, hs, mulVec_mulVec, hss]

/-- The kernel of `‖·‖_{2,P^{1/2}}` is the kernel of `P`: `‖v‖_{2,P^{1/2}} = 0` iff `P v = 0`. -/
@[blueprint "lem:semicontraction-psdSeminorm-eq-zero-iff"
  (title := "Kernel of a positive semidefinite seminorm")
  (latexEnv := "lemma")
  (statement := /-- For $P = P^\top \succeq 0$ and $v \in \mathbb{R}^n$,
    $\|v\|_{2,P^{1/2}} = 0$ if and only if $P v = \mathbb{0}_n$
    (\cref{def:semicontraction-psdSeminorm}). -/)
  (proof := /-- By \cref{lem:semicontraction-psdSeminorm-sq}, $\|v\|_{2,P^{1/2}} = 0$ if and only
    if $v^\top P v = 0$, and for $P \succeq 0$ this holds if and only if $P v = \mathbb{0}_n$. -/)]
theorem psdSeminorm_eq_zero_iff {P : Matrix ι ι ℝ} (hP : P.PosSemidef) {v : ι → ℝ} :
    psdSeminorm P v = 0 ↔ P *ᵥ v = 0 := by
  rw [← hP.dotProduct_mulVec_zero_iff, star_trivial, ← psdSeminorm_sq hP]
  exact (pow_eq_zero_iff two_ne_zero).symm

/-- The squared one-sided slope: `h⁻¹ (‖I + h A‖² - 1) → 2 μ(A)` as `h → 0⁺`. -/
private theorem tendsto_slope_sq_inducedSeminorm {p : Seminorm ℝ (ι → ℝ)} (hp : p ≠ 0)
    (A : Matrix ι ι ℝ) :
    Tendsto (fun h : ℝ => h⁻¹ * (inducedSeminorm p (1 + h • A) - 1) *
      (inducedSeminorm p (1 + h • A) + 1)) (𝓝[>] 0) (𝓝 (logSeminorm p A * (1 + 1))) := by
  have hd := hasDerivWithinAt_logSeminorm p A
  have hμ := (hasDerivWithinAt_Ioi_iff_Ici.1 hd).tendsto_slope_zero_right
  have hc := hd.continuousWithinAt.tendsto
  simp only [zero_add, zero_smul, add_zero, inducedSeminorm_one hp, smul_eq_mul] at hμ hc
  exact hμ.mul (hc.add_const 1)

/-- For `P ⪰ 0`, `p (v + h w)² = p(v)² + 2 h vᵀ P w + h² p(w)²` with
`p = ‖·‖_{2,P^{1/2}}`. -/
@[blueprint "lem:semicontraction-psdSeminorm-add-smul-sq"
  (title := "Square of a positive semidefinite seminorm along a line")
  (latexEnv := "lemma")
  (statement := /-- For $P = P^\top \succeq 0$, $v, w \in \mathbb{R}^n$ and $h \in \mathbb{R}$,
    \[ \|v + h w\|_{2,P^{1/2}}^2 = \|v\|_{2,P^{1/2}}^2 + 2 h\, v^\top P w
      + h^2 \|w\|_{2,P^{1/2}}^2 \]
    (\cref{def:semicontraction-psdSeminorm}). -/)
  (proof := /-- Expand the quadratic form of \cref{lem:semicontraction-psdSeminorm-sq} and use
    $w^\top P v = v^\top P w$. -/)]
theorem psdSeminorm_add_smul_sq
    {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef)
    (v w : ι → ℝ)
    (h : ℝ) :
    psdSeminorm P (v + h • w) ^ 2 = psdSeminorm P v ^ 2 +
      2 * h * (v ⬝ᵥ (P *ᵥ w)) + h ^ 2 * psdSeminorm P w ^ 2 := by
  have hPt : Pᵀ = P := by simpa using hP.isHermitian.eq
  rw [psdSeminorm_sq hP, psdSeminorm_sq hP, psdSeminorm_sq hP]
  have hsym : w ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ w) := by
    rw [← dotProduct_transpose_mulVec, hPt]
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hsym]
  ring

/-- Matrix inequality for the induced seminorm: for `P ⪰ 0` with kernel `K` and the
orthogonal projection `Π⊥` onto `Kᗮ`, `‖A‖_{2,P^{1/2}} = min {b ≥ 0 : Π⊥ Aᵀ P A Π⊥ ⪯ b² P}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.9(i). -/
@[blueprint "ctds:lemma:wellp-seminorms-ell2:general:seminorm"
  (title := "Matrix inequality for the induced positive semidefinite seminorm")
  (statement := /-- Let $P = P^\top \succeq 0$ have kernel $\mathcal{K}$, let
    $\Pi_\perp$ be the orthogonal projection onto $\mathcal{K}^\perp$
    (\cref{def:semicontraction-isPerpProj}), and let $A \in \mathbb{R}^{n \times n}$. Then the
    induced seminorm of $\|\cdot\|_{2,P^{1/2}}$ (\cref{ctds:def:induced-norm:seminorm})
    satisfies
    \[ \|A\|_{2,P^{1/2}} = \min \{ b \ge 0 : \Pi_\perp A^\top P A \Pi_\perp \preceq b^2 P \}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.9 (i). -/)
  (proof := /-- By \cref{lem:semicontraction-psdSeminorm-sq}, the inequality
    $\Pi_\perp A^\top P A \Pi_\perp \preceq b^2 P$ says
    $\|A w\|_{2,P^{1/2}} \le b \|w\|_{2,P^{1/2}}$ for all $w \in \mathcal{K}^\perp$, and the
    induced seminorm is the least such $b \ge 0$. -/)]
theorem isLeast_inducedSeminorm_psdSeminorm
    {K : Submodule ℝ (ι → ℝ)} {P Pr : Matrix ι ι ℝ}
    (hP : P.PosSemidef)
    (hPK : ∀ v, P *ᵥ v = 0 ↔ v ∈ K)
    (hPr : IsPerpProj K Pr)
    (A : Matrix ι ι ℝ) :
    IsLeast {b | 0 ≤ b ∧ Pr * Aᵀ * P * A * Pr ≤ b ^ 2 • P}
      (inducedSeminorm (psdSeminorm P) A) := by
  set p := psdSeminorm P
  have hPt : Pᵀ = P := by simpa using hP.isHermitian.eq
  have hPrt := hPr.transpose_eq
  obtain ⟨hfix, -⟩ := hPr.mulVec_eq
  have hker : kernel p = K := by
    ext v
    rw [mem_kernel_iff, psdSeminorm_eq_zero_iff hP, hPK]
  subst hker
  have hsq := psdSeminorm_sq hP
  have hpPr : ∀ v, p (Pr *ᵥ v) = p v := fun v => by
    have := seminorm_add_eq_of_eq_zero p (Pr *ᵥ v) (b := v - Pr *ᵥ v) (hPr v).2
    rwa [add_sub_cancel, eq_comm] at this
  -- the norm: `Π⊥ Aᵀ P A Π⊥ ⪯ b² P` iff `p (A w)² ≤ b² p (w)²` on `Kᗮ`
  have hlmi1 : ∀ b : ℝ, Pr * Aᵀ * P * A * Pr ≤ b ^ 2 • P ↔
      ∀ w ∈ perp (kernel p), p (A *ᵥ w) ^ 2 ≤ b ^ 2 * p w ^ 2 := by
    intro b
    have hherm : (b ^ 2 • P - Pr * Aᵀ * P * A * Pr).IsHermitian := by
      simp only [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub,
        transpose_smul, transpose_mul, transpose_transpose, hPt, hPrt, Matrix.mul_assoc]
    have hq : ∀ x, x ⬝ᵥ ((Pr * Aᵀ * P * A * Pr) *ᵥ x) = p (A *ᵥ (Pr *ᵥ x)) ^ 2 := by
      intro x
      simp only [← mulVec_mulVec]
      rw [hsq, dotProduct_mulVec x Pr, ← mulVec_transpose, hPrt, dotProduct_mulVec _ Aᵀ,
        vecMul_transpose]
    rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
    simp only [hherm, true_and, star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg, hq, ← hsq]
    refine ⟨fun h w hw => ?_, fun h x => ?_⟩
    · have := h w
      rwa [hfix w hw] at this
    · rw [← hpPr x]
      exact h _ (hPr x).1
  refine ⟨⟨inducedSeminorm_nonneg p A, (hlmi1 _).2 fun w hw => ?_⟩, fun b hb => ?_⟩
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (apply_nonneg _ _) (le_inducedSeminorm p A hw) 2
  · refine inducedSeminorm_le p A hb.1 fun w hw => ?_
    have := (hlmi1 b).1 hb.2 w hw
    rw [← mul_pow] at this
    exact (pow_le_pow_iff_left₀ (apply_nonneg _ _) (mul_nonneg hb.1 (apply_nonneg _ _))
      two_ne_zero).1 this

/-- Matrix inequality for the log seminorm: for `P ⪰ 0` with kernel `K ≠ ℝⁿ` and the
orthogonal projection `Π⊥` onto `Kᗮ`, `μ_{2,P^{1/2}}(A) = min {b : P A Π⊥ + Π⊥ Aᵀ P ⪯ 2 b P}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.9(i). -/
@[blueprint "ctds:lemma:wellp-seminorms-ell2:general:log-seminorm"
  (title := "Matrix inequality for the positive semidefinite log seminorm")
  (statement := /-- Let $P = P^\top \succeq 0$ have kernel $\mathcal{K} \neq \mathbb{R}^n$, let
    $\Pi_\perp$ be the orthogonal projection onto $\mathcal{K}^\perp$
    (\cref{def:semicontraction-isPerpProj}), and let $A \in \mathbb{R}^{n \times n}$. Then the
    log seminorm of $\|\cdot\|_{2,P^{1/2}}$ (\cref{ctds:def:induced-norm:log-seminorm})
    satisfies
    \[ \mu_{2,P^{1/2}}(A) = \min \{ b \in \mathbb{R} :
        P A \Pi_\perp + \Pi_\perp A^\top P \preceq 2 b P \}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.9 (i). -/)
  (proof := /-- By \cref{lem:semicontraction-psdSeminorm-sq}, the inequality
    $P A \Pi_\perp + \Pi_\perp A^\top P \preceq 2 b P$ says
    $w^\top P A w \le b\, w^\top P w$ for all $w \in \mathcal{K}^\perp$. Expanding
    $\|w + h A w\|_{2,P^{1/2}}^2$ shows that the right derivative defining $\mu_{2,P^{1/2}}(A)$ is
    the least such $b$. -/)]
theorem isLeast_logSeminorm_psdSeminorm
    {K : Submodule ℝ (ι → ℝ)} {P Pr : Matrix ι ι ℝ}
    (hP : P.PosSemidef)
    (hPK : ∀ v, P *ᵥ v = 0 ↔ v ∈ K)
    (hK : K ≠ ⊤)
    (hPr : IsPerpProj K Pr)
    (A : Matrix ι ι ℝ) :
    IsLeast {b | P * A * Pr + Pr * Aᵀ * P ≤ (2 * b) • P} (logSeminorm (psdSeminorm P) A) := by
  set p := psdSeminorm P
  have hPt : Pᵀ = P := by simpa using hP.isHermitian.eq
  have hPrt := hPr.transpose_eq
  obtain ⟨hfix, -⟩ := hPr.mulVec_eq
  have hker : kernel p = K := by
    ext v
    rw [mem_kernel_iff, psdSeminorm_eq_zero_iff hP, hPK]
  have hp : p ≠ 0 := by
    intro h0
    refine hK (eq_top_iff.2 fun v _ => ?_)
    rw [← hker, mem_kernel_iff, h0]
    rfl
  subst hker
  have hsq := psdSeminorm_sq hP
  have hPPr : ∀ v, P *ᵥ (Pr *ᵥ v) = P *ᵥ v := fun v => by
    have := (hPK _).2 (hPr v).2
    rw [mulVec_sub, sub_eq_zero] at this
    exact this.symm
  have hsym : ∀ v w, v ⬝ᵥ (P *ᵥ w) = w ⬝ᵥ (P *ᵥ v) := fun v w => by
    rw [← dotProduct_transpose_mulVec, hPt]
  -- `P A Π⊥ + Π⊥ Aᵀ P ⪯ 2 b P` iff `wᵀ P A w ≤ b wᵀ P w` on `Kᗮ`
  have hlmi2 : ∀ b : ℝ, P * A * Pr + Pr * Aᵀ * P ≤ (2 * b) • P ↔
      ∀ w ∈ perp (kernel p), w ⬝ᵥ (P *ᵥ (A *ᵥ w)) ≤ b * (w ⬝ᵥ (P *ᵥ w)) := by
    intro b
    have hherm : ((2 * b) • P - (P * A * Pr + Pr * Aᵀ * P)).IsHermitian := by
      simp only [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub,
        transpose_smul, transpose_add, transpose_mul, transpose_transpose, hPt, hPrt,
        Matrix.mul_assoc, add_comm (P * (A * Pr))]
    have hq : ∀ x, x ⬝ᵥ ((P * A * Pr + Pr * Aᵀ * P) *ᵥ x) =
        2 * ((Pr *ᵥ x) ⬝ᵥ (P *ᵥ (A *ᵥ (Pr *ᵥ x)))) := by
      intro x
      have t1 : x ⬝ᵥ (P *ᵥ (A *ᵥ (Pr *ᵥ x))) = (Pr *ᵥ x) ⬝ᵥ (P *ᵥ (A *ᵥ (Pr *ᵥ x))) := by
        rw [hsym x (A *ᵥ (Pr *ᵥ x)), ← hPPr x, hsym (A *ᵥ (Pr *ᵥ x)) (Pr *ᵥ x)]
      have t2 : x ⬝ᵥ (Pr *ᵥ (Aᵀ *ᵥ (P *ᵥ x))) = (Pr *ᵥ x) ⬝ᵥ (P *ᵥ (A *ᵥ (Pr *ᵥ x))) := by
        rw [dotProduct_mulVec x Pr, ← mulVec_transpose, hPrt, dotProduct_mulVec _ Aᵀ,
          vecMul_transpose, ← t1, hsym x]
      simp only [add_mulVec, ← mulVec_mulVec, dotProduct_add, t1, t2]
      ring
    have hqP : ∀ x, x ⬝ᵥ (P *ᵥ x) = (Pr *ᵥ x) ⬝ᵥ (P *ᵥ (Pr *ᵥ x)) := fun x => by
      rw [hPPr x, hsym (Pr *ᵥ x) x, hPPr x]
    rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
    simp only [hherm, true_and, star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg, hq]
    refine ⟨fun h w hw => ?_, fun h x => ?_⟩
    · have := h w
      rw [hfix w hw] at this
      linarith
    · have := h _ (hPr x).1
      rw [← hqP x] at this
      linarith
  refine ⟨(hlmi2 _).2 fun w hw => ?_, fun b hb => ?_⟩
  · -- lower bound: `‖I + h A‖ p(w) ≥ p (w + h A w)`, squared, divided by `h`, as `h → 0⁺`
    have hlim := (tendsto_slope_sq_inducedSeminorm hp A).mul_const (p w ^ 2)
    have hle : 2 * (w ⬝ᵥ (P *ᵥ (A *ᵥ w))) ≤ logSeminorm p A * (1 + 1) * p w ^ 2 := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      set S := inducedSeminorm p (1 + h • A)
      have h2 : p (w + h • (A *ᵥ w)) ≤ S * p w := by
        have := le_inducedSeminorm p (1 + h • A) hw
        rwa [add_mulVec, one_mulVec, smul_mulVec] at this
      have h3 := pow_le_pow_left₀ (apply_nonneg _ _) h2 2
      rw [psdSeminorm_add_smul_sq hP] at h3
      have e : h⁻¹ * (2 * h * (w ⬝ᵥ (P *ᵥ (A *ᵥ w))) + h ^ 2 * p (A *ᵥ w) ^ 2) =
          2 * (w ⬝ᵥ (P *ᵥ (A *ᵥ w))) + h * p (A *ᵥ w) ^ 2 := by
        field_simp
      calc 2 * (w ⬝ᵥ (P *ᵥ (A *ᵥ w)))
          ≤ 2 * (w ⬝ᵥ (P *ᵥ (A *ᵥ w))) + h * p (A *ᵥ w) ^ 2 :=
            le_add_of_nonneg_right (mul_nonneg hh.le (sq_nonneg _))
        _ = h⁻¹ * (2 * h * (w ⬝ᵥ (P *ᵥ (A *ᵥ w))) + h ^ 2 * p (A *ᵥ w) ^ 2) := e.symm
        _ ≤ h⁻¹ * ((S * p w) ^ 2 - p w ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hh.le)
        _ = h⁻¹ * (S - 1) * (S + 1) * p w ^ 2 := by ring
    rw [← hsq]
    linarith
  · -- upper bound: `‖I + h A‖ ≤ √(1 + 2 h b + h² ‖A‖²)`, whose slope at `0⁺` tends to `b`
    have hb' := (hlmi2 b).1 hb
    set M := inducedSeminorm p A
    set f : ℝ → ℝ := fun h => 1 + 2 * b * h + M ^ 2 * h ^ 2 with hf
    have hfd : HasDerivAt f (2 * b) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * b)).const_add 1
      have h2 := (hasDerivAt_pow 2 (0 : ℝ)).const_mul (M ^ 2)
      have h3 : HasDerivAt f _ 0 := h1.add h2
      convert h3 using 1
      norm_num
    have hcd : HasDerivAt (fun h => √(f h)) b 0 := by
      have := hfd.sqrt (by simp [hf])
      simpa [hf] using this
    have hcs := (hasDerivWithinAt_Ioi_iff_Ici.1 hcd.hasDerivWithinAt).tendsto_slope_zero_right
    simp only [zero_add, smul_eq_mul, hf, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, Real.sqrt_one] at hcs
    have hμ := (hasDerivWithinAt_Ioi_iff_Ici.1
      (hasDerivWithinAt_logSeminorm p A)).tendsto_slope_zero_right
    simp only [zero_add, zero_smul, add_zero, inducedSeminorm_one hp, smul_eq_mul] at hμ
    refine le_of_tendsto_of_tendsto hμ hcs ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ 1) (inv_nonneg.2 hh.le)
    refine inducedSeminorm_le p _ (Real.sqrt_nonneg _) fun w hw => ?_
    rw [add_mulVec, one_mulVec, smul_mulVec]
    have hq := hb' w hw
    rw [← hsq] at hq
    have hr := pow_le_pow_left₀ (apply_nonneg _ _) (le_inducedSeminorm p A hw) 2
    rw [mul_pow] at hr
    have hsq2 : p (w + h • (A *ᵥ w)) ^ 2 ≤ f h * p w ^ 2 := by
      rw [psdSeminorm_add_smul_sq hP, hf]
      nlinarith [mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ 2 * h),
        mul_le_mul_of_nonneg_left hr (sq_nonneg h)]
    calc p (w + h • (A *ᵥ w)) = √(p (w + h • (A *ᵥ w)) ^ 2) :=
          (Real.sqrt_sq (apply_nonneg _ _)).symm
      _ ≤ √(f h * p w ^ 2) := Real.sqrt_le_sqrt hsq2
      _ = √(f h) * p w := by rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (apply_nonneg _ _)]

/-- Invariant kernel, induced seminorm: for `P ⪰ 0` with kernel `K` and `A K ⊆ K`,
`‖A‖_{2,P^{1/2}} = min {b ≥ 0 : Aᵀ P A ⪯ b² P}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.9(ii). -/
@[blueprint "ctds:lemma:wellp-seminorms-ell2:invariant:seminorm"
  (title := "Matrix inequality for the induced seminorm under an invariant kernel")
  (statement := /-- Let $P = P^\top \succeq 0$ have kernel $\mathcal{K}$ and let
    $A \in \mathbb{R}^{n \times n}$ satisfy $A \mathcal{K} \subseteq \mathcal{K}$. Then
    \[ \|A\|_{2,P^{1/2}} = \min \{ b \ge 0 : A^\top P A \preceq b^2 P \}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.9 (ii). -/)
  (proof := /-- Invariance gives $P A \Pi_\perp = P A$ and $\Pi_\perp A^\top P = A^\top P$, so
    the matrix inequality of \cref{ctds:lemma:wellp-seminorms-ell2:general:seminorm} reduces to
    this one. -/)]
theorem isLeast_inducedSeminorm_psdSeminorm_of_invariant
    {K : Submodule ℝ (ι → ℝ)} {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef)
    (hPK : ∀ v, P *ᵥ v = 0 ↔ v ∈ K)
    {A : Matrix ι ι ℝ}
    (hA : ∀ v ∈ K, A *ᵥ v ∈ K) :
    IsLeast {b | 0 ≤ b ∧ Aᵀ * P * A ≤ b ^ 2 • P} (inducedSeminorm (psdSeminorm P) A) := by
  obtain ⟨Pr, hPr⟩ := exists_isPerpProj K
  have hPt : Pᵀ = P := by simpa using hP.isHermitian.eq
  have hPrt := hPr.transpose_eq
  have hPA : P * A * Pr = P * A := by
    refine ext_of_mulVec_single fun i => ?_
    have := (hPK _).2 (hA _ (hPr (Pi.single i 1)).2)
    rw [mulVec_sub, mulVec_sub, sub_eq_zero] at this
    simp only [← mulVec_mulVec]
    exact this.symm
  have hPA' : Pr * Aᵀ * P = Aᵀ * P := by
    have := congrArg transpose hPA
    simpa [transpose_mul, hPt, hPrt, Matrix.mul_assoc] using this
  have h1 : Pr * Aᵀ * P * A * Pr = Aᵀ * P * A := by
    rw [hPA', Matrix.mul_assoc Aᵀ P A, Matrix.mul_assoc Aᵀ (P * A) Pr, hPA, ← Matrix.mul_assoc]
  have h := isLeast_inducedSeminorm_psdSeminorm hP hPK hPr A
  rwa [h1] at h

/-- Invariant kernel, log seminorm: for `P ⪰ 0` with kernel `K ≠ ℝⁿ` and `A K ⊆ K`,
`μ_{2,P^{1/2}}(A) = min {b : P A + Aᵀ P ⪯ 2 b P}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.9(ii). -/
@[blueprint "ctds:lemma:wellp-seminorms-ell2:invariant:log-seminorm"
  (title := "Matrix inequality for the log seminorm under an invariant kernel")
  (statement := /-- Let $P = P^\top \succeq 0$ have kernel $\mathcal{K} \neq \mathbb{R}^n$ and let
    $A \in \mathbb{R}^{n \times n}$ satisfy $A \mathcal{K} \subseteq \mathcal{K}$. Then
    \[ \mu_{2,P^{1/2}}(A) = \min \{ b \in \mathbb{R} : P A + A^\top P \preceq 2 b P \}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.9 (ii). -/)
  (proof := /-- Invariance gives $P A \Pi_\perp = P A$ and $\Pi_\perp A^\top P = A^\top P$, so
    the matrix inequality of \cref{ctds:lemma:wellp-seminorms-ell2:general:log-seminorm}
    reduces to this one. -/)]
theorem isLeast_logSeminorm_psdSeminorm_of_invariant
    {K : Submodule ℝ (ι → ℝ)} {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef)
    (hPK : ∀ v, P *ᵥ v = 0 ↔ v ∈ K)
    (hK : K ≠ ⊤)
    {A : Matrix ι ι ℝ}
    (hA : ∀ v ∈ K, A *ᵥ v ∈ K) :
    IsLeast {b | P * A + Aᵀ * P ≤ (2 * b) • P} (logSeminorm (psdSeminorm P) A) := by
  obtain ⟨Pr, hPr⟩ := exists_isPerpProj K
  have hPt : Pᵀ = P := by simpa using hP.isHermitian.eq
  have hPrt := hPr.transpose_eq
  have hPA : P * A * Pr = P * A := by
    refine ext_of_mulVec_single fun i => ?_
    have := (hPK _).2 (hA _ (hPr (Pi.single i 1)).2)
    rw [mulVec_sub, mulVec_sub, sub_eq_zero] at this
    simp only [← mulVec_mulVec]
    exact this.symm
  have hPA' : Pr * Aᵀ * P = Aᵀ * P := by
    have := congrArg transpose hPA
    simpa [transpose_mul, hPt, hPrt, Matrix.mul_assoc] using this
  have h := isLeast_logSeminorm_psdSeminorm hP hPK hK hPr A
  rwa [hPA, hPA'] at h

/-- For an orthonormal split `[Vp Vq]` and `S ≻ 0`, the kernel of `Vq S Vqᵀ` is `image Vp`. -/
@[blueprint "lem:semicontraction-orthSplit-mulVec-eq-zero-iff"
  (title := "Kernel of a weight in perpendicular coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $V_p \in \mathbb{R}^{n \times k_1}$ and
    $V_q \in \mathbb{R}^{n \times k_2}$ be such that $[V_p\ V_q]$ is orthonormal
    (\cref{def:semicontraction-isOrthSplit}), and let $S = S^\top \succ 0$ in
    $\mathbb{R}^{k_2 \times k_2}$. For $v \in \mathbb{R}^n$, $V_q S V_q^\top v = \mathbb{0}_n$ if
    and only if $v$ lies in the image of $V_p$. -/)
  (proof := /-- If $V_q S V_q^\top v = \mathbb{0}_n$, then $S V_q^\top v = \mathbb{0}_{k_2}$ since
    $V_q^\top V_q = I_{k_2}$, so $V_q^\top v = \mathbb{0}_{k_2}$ and
    $v = V_p V_p^\top v + V_q V_q^\top v = V_p V_p^\top v$. Conversely, $V_q^\top V_p = 0$. -/)]
theorem orthSplit_mulVec_eq_zero_iff
    {Vp : Matrix ι κ₁ ℝ} {Vq : Matrix ι κ₂ ℝ}
    (hV : IsOrthSplit Vp Vq)
    {S : Matrix κ₂ κ₂ ℝ}
    (hS : S.PosDef)
    (v : ι → ℝ) :
    (Vq * S * Vqᵀ) *ᵥ v = 0 ↔ v ∈ LinearMap.range Vp.mulVecLin := by
  obtain ⟨-, hqq, hpq, hsum⟩ := hV
  have hqp : Vqᵀ * Vp = 0 := by
    rw [← transpose_transpose (Vqᵀ * Vp), transpose_mul, transpose_transpose, hpq, transpose_zero]
  constructor
  · intro h
    have hS0 : Vqᵀ *ᵥ ((Vq * S * Vqᵀ) *ᵥ v) = 0 := by rw [h, mulVec_zero]
    rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hqq, Matrix.one_mul,
      ← mulVec_mulVec] at hS0
    have hz : Vqᵀ *ᵥ v = 0 := by
      by_contra hne
      have := hS.dotProduct_mulVec_pos hne
      rw [star_trivial, hS0, dotProduct_zero] at this
      exact lt_irrefl _ this
    refine ⟨Vpᵀ *ᵥ v, ?_⟩
    rw [mulVecLin_apply]
    calc Vp *ᵥ (Vpᵀ *ᵥ v) = Vp *ᵥ (Vpᵀ *ᵥ v) + Vq *ᵥ (Vqᵀ *ᵥ v) := by
          rw [hz, mulVec_zero, add_zero]
      _ = v := by rw [mulVec_mulVec, mulVec_mulVec, ← add_mulVec, hsum, one_mulVec]
  · rintro ⟨z, rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc, hqp, Matrix.mul_zero, zero_mulVec]

/-- For an orthonormal split `[Vp Vq]` and `S ≻ 0`, the kernel of `‖·‖_{2,P^{1/2}}` with
`P = Vq S Vqᵀ` is `image Vp`. -/
@[blueprint "lem:semicontraction-kernel-psdSeminorm-orthSplit"
  (title := "Kernel of a positive semidefinite seminorm in perpendicular coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $V_p \in \mathbb{R}^{n \times k_1}$ and
    $V_q \in \mathbb{R}^{n \times k_2}$ be such that $[V_p\ V_q]$ is orthonormal
    (\cref{def:semicontraction-isOrthSplit}), and let $S = S^\top \succ 0$ in
    $\mathbb{R}^{k_2 \times k_2}$. The kernel (\cref{ctds:sec:seminorms:kernel}) of
    $\|\cdot\|_{2,P^{1/2}}$ with $P = V_q S V_q^\top$
    (\cref{def:semicontraction-psdSeminorm}) is the image of $V_p$. -/)
  (proof := /-- The matrix $P$ is positive semidefinite, so the kernel of the seminorm is the
    kernel of $P$ (\cref{lem:semicontraction-psdSeminorm-eq-zero-iff}), which is the image of
    $V_p$ (\cref{lem:semicontraction-orthSplit-mulVec-eq-zero-iff}). -/)]
theorem kernel_psdSeminorm_orthSplit
    {Vp : Matrix ι κ₁ ℝ} {Vq : Matrix ι κ₂ ℝ}
    (hV : IsOrthSplit Vp Vq)
    {S : Matrix κ₂ κ₂ ℝ}
    (hS : S.PosDef) :
    kernel (psdSeminorm (Vq * S * Vqᵀ)) = LinearMap.range Vp.mulVecLin := by
  have hPSD : (Vq * S * Vqᵀ).PosSemidef := by
    simpa using hS.posSemidef.mul_mul_conjTranspose_same Vq
  ext v
  rw [mem_kernel_iff, psdSeminorm_eq_zero_iff hPSD, orthSplit_mulVec_eq_zero_iff hV hS]

/-- For an orthonormal split `[Vp Vq]` and `S ≻ 0`, `‖Vq w‖_{2,P^{1/2}} = ‖w‖_{2,S^{1/2}}` with
`P = Vq S Vqᵀ`. -/
@[blueprint "lem:semicontraction-psdSeminorm-orthSplit-comp"
  (title := "Positive semidefinite seminorm in perpendicular coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $V_p \in \mathbb{R}^{n \times k_1}$ and
    $V_q \in \mathbb{R}^{n \times k_2}$ be such that $[V_p\ V_q]$ is orthonormal
    (\cref{def:semicontraction-isOrthSplit}), and let
    $S = S^\top \succ 0$ in $\mathbb{R}^{k_2 \times k_2}$. With $P = V_q S V_q^\top$, every
    $w \in \mathbb{R}^{k_2}$ satisfies $\|V_q w\|_{2,P^{1/2}} = \|w\|_{2,S^{1/2}}$
    (\cref{def:semicontraction-psdSeminorm}, \cref{def:vectorNorm-weightedEuclidean}). -/)
  (proof := /-- Both sides are nonnegative, and their squares are
    $w^\top V_q^\top V_q S V_q^\top V_q w = w^\top S w$
    (\cref{lem:semicontraction-psdSeminorm-sq}). -/)]
theorem psdSeminorm_orthSplit_comp
    {Vp : Matrix ι κ₁ ℝ} {Vq : Matrix ι κ₂ ℝ}
    (hV : IsOrthSplit Vp Vq)
    {S : Matrix κ₂ κ₂ ℝ}
    (hS : S.PosDef) :
    (psdSeminorm (Vq * S * Vqᵀ)).comp Vq.mulVecLin = (weightedEuclidean hS).toSeminorm := by
  have hqq := hV.2.1
  have hPSD : (Vq * S * Vqᵀ).PosSemidef := by
    simpa using hS.posSemidef.mul_mul_conjTranspose_same Vq
  ext w
  change psdSeminorm (Vq * S * Vqᵀ) (Vq *ᵥ w) = weightedEuclidean hS w
  refine (pow_left_inj₀ (apply_nonneg _ _) (apply_nonneg _ _) two_ne_zero).1 ?_
  rw [psdSeminorm_sq hPSD, weightedEuclidean_sq, mulVec_mulVec, Matrix.mul_assoc _ Vqᵀ, hqq,
    Matrix.mul_one, ← mulVec_mulVec, ← dotProduct_transpose_mulVec, mulVec_mulVec, hqq,
    one_mulVec, dotProduct_comm]

omit [DecidableEq κ₂] in
/-- The restricted perpendicular norm of `‖·‖_{2,P^{1/2}}` in coordinates:
`‖Vq w‖²_{2,P^{1/2}} = wᵀ (Vqᵀ P Vq) w`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (11.7). -/
@[blueprint "ctds:eq:restricted-perp-norm-coord-P"
  (title := "Restricted perpendicular norm of a positive semidefinite seminorm")
  (statement := /-- Let $P = P^\top \succeq 0$ in $\mathbb{R}^{n \times n}$ and
    $V_q \in \mathbb{R}^{n \times k_2}$. Every $w \in \mathbb{R}^{k_2}$ satisfies
    \[ \|V_q w\|_{2,P^{1/2}}^2 = w^\top (V_q^\top P V_q) w \]
    (\cref{def:semicontraction-psdSeminorm}). When $[V_p\ V_q]$ is orthonormal
    (\cref{def:semicontraction-isOrthSplit}) and the kernel of $P$ is the image of $V_p$, the
    left side is the square of the restricted perpendicular norm $w \mapsto \|V_q w\|_{2,P^{1/2}}$
    on $\mathbb{R}^{k_2}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), equation~(11.7). -/)
  (proof := /-- By \cref{lem:semicontraction-psdSeminorm-sq}, the left side is
    $(V_q w)^\top P V_q w = w^\top V_q^\top P V_q w$. -/)]
theorem psdSeminorm_mulVec_sq {P : Matrix ι ι ℝ} (hP : P.PosSemidef) (Vq : Matrix ι κ₂ ℝ)
    (w : κ₂ → ℝ) :
    psdSeminorm P (Vq *ᵥ w) ^ 2 = w ⬝ᵥ ((Vqᵀ * P * Vq) *ᵥ w) := by
  rw [psdSeminorm_sq hP, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec w Vqᵀ,
    vecMul_transpose]

/-- For `P ⪰ 0` with kernel `image Vp` and an orthonormal split `[Vp Vq]`, the weight
`P⊥ = Vqᵀ P Vq` is positive definite.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (11.7). -/
@[blueprint "ctds:eq:restricted-perp-norm-coord-P:posDef"
  (title := "Positive definiteness of the perpendicular weight")
  (statement := /-- Let $V_p \in \mathbb{R}^{n \times k_1}$ and
    $V_q \in \mathbb{R}^{n \times k_2}$ be such that $[V_p\ V_q]$ is orthonormal
    (\cref{def:semicontraction-isOrthSplit}), and let $P = P^\top \succeq 0$ have kernel the image
    of $V_p$. Then $P_\perp = V_q^\top P V_q \succ 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), equation~(11.7). -/)
  (proof := /-- The matrix $P_\perp$ is symmetric. If $w^\top P_\perp w = 0$, then
    $\|V_q w\|_{2,P^{1/2}} = 0$ (\cref{ctds:eq:restricted-perp-norm-coord-P}), so
    $P V_q w = \mathbb{0}_n$ (\cref{lem:semicontraction-psdSeminorm-eq-zero-iff}) and
    $V_q w = V_p z$ for some $z$. Then
    $w = V_q^\top V_q w = V_q^\top V_p z = \mathbb{0}_{k_2}$. -/)]
theorem posDef_transpose_mul_mul_of_orthSplit
    {Vp : Matrix ι κ₁ ℝ} {Vq : Matrix ι κ₂ ℝ}
    (hV : IsOrthSplit Vp Vq)
    {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef)
    (hPK : ∀ v, P *ᵥ v = 0 ↔ v ∈ LinearMap.range Vp.mulVecLin) :
    (Vqᵀ * P * Vq).PosDef := by
  obtain ⟨-, hqq, hpq, -⟩ := hV
  have hqp : Vqᵀ * Vp = 0 := by
    rw [← transpose_transpose (Vqᵀ * Vp), transpose_mul, transpose_transpose, hpq, transpose_zero]
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun w hw ↦ ?_
  · simpa using (hP.conjTranspose_mul_mul_same Vq).isHermitian
  · rw [star_trivial]
    refine lt_of_le_of_ne ?_ fun h0 ↦ hw ?_
    · rw [← psdSeminorm_mulVec_sq hP]
      exact sq_nonneg _
    · rw [← psdSeminorm_mulVec_sq hP, eq_comm, pow_eq_zero_iff two_ne_zero,
        psdSeminorm_eq_zero_iff hP, hPK] at h0
      obtain ⟨z, hz⟩ := h0
      rw [mulVecLin_apply] at hz
      have h := congrArg (Vqᵀ *ᵥ ·) hz
      simp only [mulVec_mulVec, hqp, hqq, zero_mulVec, one_mulVec] at h
      exact h.symm

/-- For `P ⪰ 0` with kernel `image Vp` and an orthonormal split `[Vp Vq]`, the restricted
perpendicular norm `w ↦ ‖Vq w‖_{2,P^{1/2}}` is the weighted Euclidean norm with weight
`P⊥ = Vqᵀ P Vq`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (11.7). -/
@[blueprint "ctds:eq:restricted-perp-norm-coord-P:weightedEuclidean"
  (title := "Restricted perpendicular norm as a weighted Euclidean norm")
  (statement := /-- Let $V_p \in \mathbb{R}^{n \times k_1}$ and
    $V_q \in \mathbb{R}^{n \times k_2}$ be such that $[V_p\ V_q]$ is orthonormal
    (\cref{def:semicontraction-isOrthSplit}), and let $P = P^\top \succeq 0$ have kernel the image
    of $V_p$. The restricted perpendicular norm $w \mapsto \|V_q w\|_{2,P^{1/2}}$ on
    $\mathbb{R}^{k_2}$ (\cref{def:semicontraction-psdSeminorm}) is the weighted Euclidean norm
    $\|w\|_{2,P_\perp^{1/2}} = \sqrt{w^\top P_\perp w}$ with weight
    $P_\perp = V_q^\top P V_q \succ 0$ (\cref{def:vectorNorm-weightedEuclidean},
    \cref{ctds:eq:restricted-perp-norm-coord-P:posDef}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), equation~(11.7). -/)
  (proof := /-- Both sides are nonnegative, and their squares are $w^\top P_\perp w$
    (\cref{ctds:eq:restricted-perp-norm-coord-P}). -/)]
theorem psdSeminorm_comp_eq_weightedEuclidean_of_orthSplit
    {Vp : Matrix ι κ₁ ℝ} {Vq : Matrix ι κ₂ ℝ}
    (hV : IsOrthSplit Vp Vq)
    {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef)
    (hPK : ∀ v, P *ᵥ v = 0 ↔ v ∈ LinearMap.range Vp.mulVecLin) :
    (psdSeminorm P).comp Vq.mulVecLin =
      (weightedEuclidean (posDef_transpose_mul_mul_of_orthSplit hV hP hPK)).toSeminorm := by
  ext w
  change psdSeminorm P (Vq *ᵥ w) = weightedEuclidean _ w
  refine (pow_left_inj₀ (apply_nonneg _ _) (apply_nonneg _ _) two_ne_zero).1 ?_
  rw [psdSeminorm_mulVec_sq hP, weightedEuclidean_sq]

/-- Nearly optimal weights for the induced seminorm: for an orthonormal split `[Vp Vq]`,
`K = image Vp`, any `A` and any `ε > 0`, some `P_ε ⪰ 0` with kernel `K` gives
`‖A‖_{2,P_ε^{1/2}} ≤ ρ(Vqᵀ A Vq) + ε`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.9(iii). -/
@[blueprint "ctds:lemma:wellp-seminorms-ell2:invariant-optimal:seminorm"
  (title := "Nearly optimal positive semidefinite weights for the induced seminorm")
  (statement := /-- Let $[V_p\ V_q]$ be an orthonormal matrix
    (\cref{def:semicontraction-isOrthSplit}), let $\mathcal{K} = \operatorname{image} V_p$,
    let $A \in \mathbb{R}^{n \times n}$ and $\varepsilon > 0$, and let
    $A_{\perp\perp} = V_q^\top A V_q$. Then there exists $P_\varepsilon$ positive semidefinite
    with kernel $\mathcal{K}$ (\cref{def:semicontraction-isPsdWithKernel}) such that
    \[ \|A\|_{2,P_\varepsilon^{1/2}} \le \rho(A_{\perp\perp}) + \varepsilon. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.9 (iii). -/)
  (proof := /-- For $P = V_q S V_q^\top$ with $S \succ 0$, the kernel of $P$ is $\mathcal{K}$
    (\cref{lem:semicontraction-orthSplit-mulVec-eq-zero-iff}), and the induced seminorm of $A$
    is the $S^{1/2}$-weighted norm of $A_{\perp\perp}$
    (\cref{ctds:lemma:wellp-seminorms:coordinates:seminorm},
    \cref{lem:semicontraction-psdSeminorm-orthSplit-comp}). Stein's inequality for
    $A_{\perp\perp} / (\rho(A_{\perp\perp}) + \varepsilon)$ gives the choice of $S$. -/)]
theorem psdSeminorm_nearlyOptimal_inducedSeminorm
    {Vp : Matrix ι κ₁ ℝ} {Vq : Matrix ι κ₂ ℝ}
    (hV : IsOrthSplit Vp Vq)
    (A : Matrix ι ι ℝ)
    {ε : ℝ}
    (hε : 0 < ε) :
    ∃ P : Matrix ι ι ℝ, IsPsdWithKernel (LinearMap.range Vp.mulVecLin) P ∧
      inducedSeminorm (psdSeminorm P) A ≤ (Vqᵀ * A * Vq).realSpectralRadius + ε := by
  set B := Vqᵀ * A * Vq
  -- Stein's inequality for the Schur matrix `C = B / (ρ(B) + ε)`
  set r := B.realSpectralRadius + ε
  have hr : 0 < r := by
    have := realSpectralRadius_nonneg B
    linarith
  set C := r⁻¹ • B with hC
  have hSchur : LinearSystems.IsSchur C := by
    intro ν v hv hCv
    rw [hC, complexify_smul, smul_mulVec] at hCv
    have hB : B.complexify *ᵥ v = ((r : ℂ) * ν) • v := by
      calc B.complexify *ᵥ v = ((r : ℂ) * ((r⁻¹ : ℝ) : ℂ)) • (B.complexify *ᵥ v) := by
            rw [← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_smul]
        _ = ((r : ℂ) * ν) • v := by rw [mul_smul, hCv, smul_smul]
    have hle := norm_le_realSpectralRadius B
      ((mem_spectrum_iff_exists_eigenpair _ _).2 ⟨v, hv, hB⟩)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] at hle
    nlinarith [norm_nonneg ν]
  obtain ⟨S, hS, hres⟩ :=
    (LinearSystems.isSchur_iff_exists_posDef_discreteLyapunovResidual C).1 hSchur
  have hBC : B = r • C := by rw [hC, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hlmi : Bᵀ * S * B ≤ r ^ 2 • S := by
    rw [Matrix.le_iff]
    convert hres.posSemidef.smul (sq_nonneg r) using 1
    rw [hBC]
    simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul]
    module
  have hop : (weightedEuclidean hS).opNorm B ≤ r := by
    have := (opNorm_weightedEuclidean_le_iff_lmi hS B r).2 hlmi
    rwa [abs_of_pos hr] at this
  -- for `P = Vq S Vqᵀ`, the induced seminorm of `A` is that of `B` for `S`
  have hker := kernel_psdSeminorm_orthSplit hV hS
  have hc := inducedSeminorm_eq_of_orthSplit hV hker A
  rw [psdSeminorm_orthSplit_comp hV hS] at hc
  have heq := hc.trans (inducedSeminorm_toSeminorm_eq_opNorm (weightedEuclidean hS) B)
  exact ⟨_, ⟨by simpa using hS.posSemidef.mul_mul_conjTranspose_same Vq,
    orthSplit_mulVec_eq_zero_iff hV hS⟩, heq.trans_le hop⟩

/-- Nearly optimal weights for the log seminorm: for an orthonormal split `[Vp Vq]`,
`K = image Vp`, any `A` and any `ε > 0`, some `P_ε ⪰ 0` with kernel `K` gives
`μ_{2,P_ε^{1/2}}(A) ≤ α(Vqᵀ A Vq) + ε`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.9(iii). -/
@[blueprint "ctds:lemma:wellp-seminorms-ell2:invariant-optimal:log-seminorm"
  (title := "Nearly optimal positive semidefinite weights for the log seminorm")
  (statement := /-- Let $[V_p\ V_q]$ be an orthonormal matrix
    (\cref{def:semicontraction-isOrthSplit}), let $\mathcal{K} = \operatorname{image} V_p$,
    let $A \in \mathbb{R}^{n \times n}$ and $\varepsilon > 0$, and let
    $A_{\perp\perp} = V_q^\top A V_q$. Then there exists $P_\varepsilon$ positive semidefinite
    with kernel $\mathcal{K}$ (\cref{def:semicontraction-isPsdWithKernel}) such that
    \[ \mu_{2,P_\varepsilon^{1/2}}(A) \le \alpha(A_{\perp\perp}) + \varepsilon. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.9 (iii). -/)
  (proof := /-- For $P = V_q S V_q^\top$ with $S \succ 0$, the kernel of $P$ is $\mathcal{K}$
    (\cref{lem:semicontraction-orthSplit-mulVec-eq-zero-iff}), and the log seminorm of $A$ is
    the $S^{1/2}$-weighted log norm of $A_{\perp\perp}$
    (\cref{ctds:lemma:wellp-seminorms:coordinates:log-seminorm},
    \cref{lem:semicontraction-psdSeminorm-orthSplit-comp}). An $\varepsilon$-optimal weighted
    log norm for $A_{\perp\perp}$ gives the choice of $S$. -/)]
theorem psdSeminorm_nearlyOptimal_logSeminorm
    {Vp : Matrix ι κ₁ ℝ} {Vq : Matrix ι κ₂ ℝ}
    (hV : IsOrthSplit Vp Vq)
    (A : Matrix ι ι ℝ)
    {ε : ℝ}
    (hε : 0 < ε) :
    ∃ P : Matrix ι ι ℝ, IsPsdWithKernel (LinearMap.range Vp.mulVecLin) P ∧
      logSeminorm (psdSeminorm P) A ≤ (Vqᵀ * A * Vq).spectralAbscissa + ε := by
  set B := Vqᵀ * A * Vq
  obtain ⟨S, hS, -, hup⟩ := exists_isLogEpsilonOptimal_weightedEuclidean B hε
  -- for `P = Vq S Vqᵀ`, the log seminorm of `A` is that of `B` for `S`
  have hker := kernel_psdSeminorm_orthSplit hV hS
  have hc := logSeminorm_eq_of_orthSplit hV hker A
  rw [psdSeminorm_orthSplit_comp hV hS] at hc
  have heq := hc.trans (logSeminorm_toSeminorm_eq_logNorm (weightedEuclidean hS) B)
  exact ⟨_, ⟨by simpa using hS.posSemidef.mul_mul_conjTranspose_same Vq,
    orthSplit_mulVec_eq_zero_iff hV hS⟩, heq.trans_le hup⟩

end Semicontraction
