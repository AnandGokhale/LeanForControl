/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import ControlLib.Contraction.Lure.Defs
import ControlLib.Contraction.Lure.MultiplierCertificate

/-!
# Passivity, bounded-real and cocoercive certificates

The bounded-real, positive-real, cocoercive, incrementally passive and weighted cocoercive
cases of the continuous-time multiplier certificate of an explicit Lur'e system (`D = 0`): the
certificate as an explicit block LMI, and as the equivalent dissipation inequality.
-/

@[expose] public section

open Matrix

namespace Lure

variable {m n p q : ℕ}

open ImplicitSystem

/-- The LMI-dissipation equivalence with the LMI matrix and the supply rate computed: if `D = 0`,
`[PA + AᵀP + 2cP, PB; BᵀP, 0] + λ Tᵀ M T = F` and `R(x, u) = -2cV(x) - (λ/2) [y; u]ᵀ M [y; u]`,
then the certificate is `-F ⪰ 0`, and it holds if and only if `V̇(x, u) ≤ R(x, u)` for all
`x, u`. -/
private theorem isCTCertificate_iff_of_eq
    {L : ImplicitSystem n m q} {P : Matrix (Fin n) (Fin n) ℝ}
    {M : Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ}
    {F : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ} {c lam : ℝ}
    {R : (Fin n → ℝ) → (Fin q → ℝ) → ℝ}
    (hD : L.D = 0)
    (hP : P.IsSymm)
    (hF : ctContractionMatrix L.A P L.B c +
      lam • (L.outputInputMatrixᵀ * M * L.outputInputMatrix) = F)
    (hM : M.IsSymm)
    (hR : ∀ x u, R x u = -2 * c * ((1 / 2) * (x ⬝ᵥ (P *ᵥ x))) -
      lam / 2 * (Sum.elim (L.C *ᵥ x) u ⬝ᵥ (M *ᵥ Sum.elim (L.C *ᵥ x) u))) :
    (L.IsCTCertificate P c ![M] ![lam] ↔ (-F).PosSemidef) ∧
      (L.IsCTCertificate P c ![M] ![lam] ↔
        ∀ x u, x ⬝ᵥ (P *ᵥ (L.A *ᵥ x + L.B *ᵥ u)) ≤ R x u) := by
  refine ⟨by rw [IsCTCertificate, multiplierMatrix_single, hF], ?_⟩
  rw [lmi_iff_dissipation hP hM]
  refine forall₂_congr fun x u ↦ ?_
  rw [hR, hD, zero_mulVec, add_zero]
  constructor <;> intro h <;> linarith

/-- Bounded-real case: for the Lipschitz multiplier with `λ = 1/ℓ`, the certificate of an
explicit Lur'e system is the LMI `[PA + AᵀP + 2cP + ℓCᵀC, PB; BᵀP, -I_q/ℓ] ⪯ 0`, and it is
equivalent to `V̇(x, u) ≤ -2cV(x) + (1/(2ℓ)) uᵀu - (ℓ/2) yᵀy` with `y = Cx`, `V(x) = ½ xᵀPx`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 9.22(i). -/
@[blueprint "ctds:prop:Lure-special-cases:bounded-real"
  (title := "Bounded-real special case")
  (statement := /-- Let $(A, B, C, 0)$ be an implicit Lur'e system with $D = 0$
    (\cref{def:lure-implicitSystem}), $P \in \mathbb{R}^{n \times n}$ symmetric,
    $c \in \mathbb{R}$ and $\ell > 0$.  For the Lipschitz multiplier
    $M = \operatorname{diag}(\ell^2 I_m, -I_q)$ with weight $\lambda = 1/\ell$, the data
    $(P, c, M, \lambda)$ form a continuous-time multiplier certificate
    (\cref{ctds:eq:Lure-LMI-implicit}) if and only if
    \[ \begin{bmatrix}
      P A + A^\top P + 2 c P + \ell C^\top C & P B \\ B^\top P & -I_q/\ell \end{bmatrix}
      \preceq 0, \]
    and if and only if, with $y = C x$ and $V(x) = \frac12 x^\top P x$,
    \[ x^\top P (A x + B u) \le -2 c V(x) + \frac{1}{2\ell} u^\top u - \frac{\ell}{2} y^\top y
      \qquad \text{for all } x \in \mathbb{R}^n, \ u \in \mathbb{R}^q. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~9.22 (i). -/)]
theorem isCTCertificate_iff_boundedReal
    {L : ImplicitSystem n m q} {P : Matrix (Fin n) (Fin n) ℝ} {c ℓ : ℝ}
    (hD : L.D = 0)
    (hP : P.IsSymm)
    (hℓ : 0 < ℓ) :
    (L.IsCTCertificate P c ![fromBlocks ((ℓ ^ 2) • 1) 0 0 (-1)] ![ℓ⁻¹] ↔
      (-(fromBlocks (P * L.A + L.Aᵀ * P + (2 * c) • P + ℓ • (L.Cᵀ * L.C)) (P * L.B)
        (L.Bᵀ * P) (-(ℓ⁻¹ • 1)))).PosSemidef) ∧
    (L.IsCTCertificate P c ![fromBlocks ((ℓ ^ 2) • 1) 0 0 (-1)] ![ℓ⁻¹] ↔
      ∀ (x : Fin n → ℝ) (u : Fin q → ℝ),
        x ⬝ᵥ (P *ᵥ (L.A *ᵥ x + L.B *ᵥ u)) ≤
          -2 * c * ((1 / 2) * (x ⬝ᵥ (P *ᵥ x))) + 1 / (2 * ℓ) * (u ⬝ᵥ u) -
            ℓ / 2 * ((L.C *ᵥ x) ⬝ᵥ (L.C *ᵥ x))) := by
  -- the LMI matrix, block by block
  have hmat : ctContractionMatrix L.A P L.B c +
        ℓ⁻¹ • (L.outputInputMatrixᵀ *
          (fromBlocks ((ℓ ^ 2) • 1) 0 0 (-1) : Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ) *
          L.outputInputMatrix) =
      fromBlocks (P * L.A + L.Aᵀ * P + (2 * c) • P + ℓ • (L.Cᵀ * L.C)) (P * L.B) (L.Bᵀ * P)
        (-(ℓ⁻¹ • 1)) := by
    have hℓ' : ℓ⁻¹ * ℓ ^ 2 = ℓ := by field_simp
    rw [outputInputMatrix_congr_fromBlocks hD, ctContractionMatrix, fromBlocks_smul,
      fromBlocks_add]
    simp [smul_smul, hℓ']
  refine isCTCertificate_iff_of_eq hD hP hmat
    (IsSymm.fromBlocks (by simp [IsSymm]) (by simp) (by simp [IsSymm])) fun x u ↦ ?_
  -- the supply rate is `(1/(2ℓ)) uᵀu - (ℓ/2) yᵀy`
  rw [dotProduct_fromBlocks_mulVec]
  simp only [smul_mulVec, one_mulVec, zero_mulVec, neg_mulVec, dotProduct_smul, dotProduct_zero,
    dotProduct_neg, smul_eq_mul]
  field_simp
  ring

/-- The LMI matrix of the positive-real case, block by block. -/
private theorem positiveReal_matrix_eq
    {L : ImplicitSystem n m m} {P : Matrix (Fin n) (Fin n) ℝ} {c b : ℝ}
    (hD : L.D = 0) :
    ctContractionMatrix L.A P L.B c +
      (1 : ℝ) • (L.outputInputMatrixᵀ * (fromBlocks ((2 * b) • 1) (-1) (-1) 0 :
        Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) * L.outputInputMatrix) =
      fromBlocks (P * L.A + L.Aᵀ * P + (2 * c) • P + (2 * b) • (L.Cᵀ * L.C)) (P * L.B - L.Cᵀ)
        (L.Bᵀ * P - L.C) 0 := by
  rw [one_smul, outputInputMatrix_congr_fromBlocks hD, ctContractionMatrix, fromBlocks_add]
  simp [sub_eq_add_neg]

/-- Positive-real case, the LMI: for the one-sided Lipschitz multiplier with `λ = 1`, the
certificate of an explicit Lur'e system is the LMI
`[PA + AᵀP + 2cP + 2bCᵀC, PB - Cᵀ; BᵀP - C, 0] ⪯ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 9.22(ii). -/
@[blueprint "ctds:prop:Lure-special-cases:positive-real:lmi"
  (title := "Positive-real special case, the LMI")
  (statement := /-- Let $(A, B, C, 0)$ be an implicit Lur'e system with $D = 0$ and $q = m$
    (\cref{def:lure-implicitSystem}), $P \in \mathbb{R}^{n \times n}$ symmetric and
    $b, c \in \mathbb{R}$.  For the one-sided Lipschitz multiplier
    \[ M = \begin{bmatrix} 2 b I_m & -I_m \\ -I_m & 0 \end{bmatrix} \]
    with weight $\lambda = 1$, the data $(P, c, M, \lambda)$ form a continuous-time multiplier
    certificate (\cref{ctds:eq:Lure-LMI-implicit}) if and only if
    \[ \begin{bmatrix}
      P A + A^\top P + 2 c P + 2 b C^\top C & P B - C^\top \\ B^\top P - C & 0 \end{bmatrix}
      \preceq 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~9.22 (ii). -/)]
theorem isCTCertificate_iff_positiveReal_lmi
    {L : ImplicitSystem n m m} {P : Matrix (Fin n) (Fin n) ℝ} {c b : ℝ}
    (hD : L.D = 0)
    (hP : P.IsSymm) :
    L.IsCTCertificate P c ![fromBlocks ((2 * b) • 1) (-1) (-1) 0] ![1] ↔
      (-(fromBlocks (P * L.A + L.Aᵀ * P + (2 * c) • P + (2 * b) • (L.Cᵀ * L.C)) (P * L.B - L.Cᵀ)
        (L.Bᵀ * P - L.C) 0)).PosSemidef :=
  (isCTCertificate_iff_of_eq hD hP (positiveReal_matrix_eq hD)
    (IsSymm.fromBlocks (by simp [IsSymm]) (by simp) (by simp [IsSymm])) fun _ _ ↦ rfl).1

/-- Positive-real case, the blocks: for the one-sided Lipschitz multiplier with `λ = 1`, the
certificate of an explicit Lur'e system is equivalent to `PA + AᵀP + 2cP + 2bCᵀC ⪯ 0` together
with `PB = Cᵀ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 9.22(ii). -/
@[blueprint "ctds:prop:Lure-special-cases:positive-real:blocks"
  (title := "Positive-real special case, the blocks")
  (statement := /-- In the setting of \cref{ctds:prop:Lure-special-cases:positive-real:lmi},
    the data $(P, c, M, \lambda)$ form a continuous-time multiplier certificate
    (\cref{ctds:eq:Lure-LMI-implicit}) if and only if
    $P A + A^\top P + 2 c P + 2 b C^\top C \preceq 0$ and $P B = C^\top$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~9.22 (ii). -/)]
theorem isCTCertificate_iff_positiveReal_blocks
    {L : ImplicitSystem n m m} {P : Matrix (Fin n) (Fin n) ℝ} {c b : ℝ}
    (hD : L.D = 0)
    (hP : P.IsSymm) :
    L.IsCTCertificate P c ![fromBlocks ((2 * b) • 1) (-1) (-1) 0] ![1] ↔
      (-(P * L.A + L.Aᵀ * P + (2 * c) • P + (2 * b) • (L.Cᵀ * L.C))).PosSemidef ∧
        P * L.B = L.Cᵀ := by
  refine (isCTCertificate_iff_positiveReal_lmi hD hP).trans ?_
  -- a zero diagonal block forces the off-diagonal block to vanish: `PB = Cᵀ`
  have hT : L.Bᵀ * P - L.C = (P * L.B - L.Cᵀ)ᵀ := by
    rw [transpose_sub, transpose_mul, hP.eq, transpose_transpose]
  rw [hT, fromBlocks_neg, neg_zero, ← transpose_neg, posSemidef_fromBlocks_zero_iff
    ((isSymm_lyapunov hP L.A c).add ((isSymm_transpose_mul_self L.C).smul _)).neg,
    neg_eq_zero, sub_eq_zero]

/-- Positive-real case, the dissipation inequality: for the one-sided Lipschitz multiplier with
`λ = 1`, the certificate of an explicit Lur'e system is equivalent to
`V̇(x, u) ≤ -2cV(x) + uᵀy - b yᵀy`, with `y = Cx` and `V(x) = ½ xᵀPx`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 9.22(ii). -/
@[blueprint "ctds:prop:Lure-special-cases:positive-real:dissipation"
  (title := "Positive-real special case, the dissipation inequality")
  (statement := /-- In the setting of \cref{ctds:prop:Lure-special-cases:positive-real:lmi},
    the data $(P, c, M, \lambda)$ form a continuous-time multiplier certificate
    (\cref{ctds:eq:Lure-LMI-implicit}) if and only if, with $y = C x$ and
    $V(x) = \frac12 x^\top P x$,
    \[ x^\top P (A x + B u) \le -2 c V(x) + u^\top y - b \, y^\top y
      \qquad \text{for all } x \in \mathbb{R}^n, \ u \in \mathbb{R}^m. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~9.22 (ii). -/)]
theorem isCTCertificate_iff_positiveReal_dissipation
    {L : ImplicitSystem n m m} {P : Matrix (Fin n) (Fin n) ℝ} {c b : ℝ}
    (hD : L.D = 0)
    (hP : P.IsSymm) :
    L.IsCTCertificate P c ![fromBlocks ((2 * b) • 1) (-1) (-1) 0] ![1] ↔
      ∀ (x : Fin n → ℝ) (u : Fin m → ℝ),
        x ⬝ᵥ (P *ᵥ (L.A *ᵥ x + L.B *ᵥ u)) ≤
          -2 * c * ((1 / 2) * (x ⬝ᵥ (P *ᵥ x))) + u ⬝ᵥ (L.C *ᵥ x) -
            b * ((L.C *ᵥ x) ⬝ᵥ (L.C *ᵥ x)) := by
  refine (isCTCertificate_iff_of_eq hD hP (positiveReal_matrix_eq hD)
    (IsSymm.fromBlocks (by simp [IsSymm]) (by simp) (by simp [IsSymm]))
    fun _ _ ↦ rfl).2.trans (forall₂_congr fun x u ↦ ?_)
  -- the supply rate is `uᵀy - b yᵀy`
  rw [dotProduct_fromBlocks_mulVec]
  simp only [smul_mulVec, one_mulVec, zero_mulVec, neg_mulVec, dotProduct_smul,
    dotProduct_zero, dotProduct_neg, smul_eq_mul]
  rw [dotProduct_comm (L.C *ᵥ x) u]
  constructor <;> intro h <;> linarith

/-- Passivity case: for the cocoercive multiplier with `λ = 2β`, `β > 0`, the certificate of an
explicit Lur'e system is the LMI `[PA + AᵀP + 2cP, PB + Cᵀ; BᵀP + C, -2βIₘ] ⪯ 0`, and it is
equivalent to `V̇(x, u) ≤ -2cV(x) + β uᵀu - uᵀy`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 9.22(iii). -/
@[blueprint "ctds:prop:Lure-special-cases:passivity"
  (title := "Passivity special case for cocoercive maps")
  (statement := /-- Let $(A, B, C, 0)$ be an implicit Lur'e system with $D = 0$ and $q = m$
    (\cref{def:lure-implicitSystem}), $P \in \mathbb{R}^{n \times n}$ symmetric,
    $c \in \mathbb{R}$ and $\beta > 0$.  For the cocoercive multiplier
    \[ M = \begin{bmatrix} 0 & (2\beta)^{-1} I_m \\ (2\beta)^{-1} I_m & -I_m \end{bmatrix} \]
    with weight $\lambda = 2\beta$, the data $(P, c, M, \lambda)$ form a continuous-time multiplier
    certificate (\cref{ctds:eq:Lure-LMI-implicit}) if and only if
    \[ \begin{bmatrix}
      P A + A^\top P + 2 c P & P B + C^\top \\ B^\top P + C & -2 \beta I_m \end{bmatrix}
      \preceq 0, \]
    and if and only if, with $y = C x$ and $V(x) = \frac12 x^\top P x$,
    \[ x^\top P (A x + B u) \le -2 c V(x) + \beta \, u^\top u - u^\top y
      \qquad \text{for all } x \in \mathbb{R}^n, \ u \in \mathbb{R}^m. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~9.22 (iii). -/)]
theorem isCTCertificate_iff_cocoercive
    {L : ImplicitSystem n m m} {P : Matrix (Fin n) (Fin n) ℝ} {c β : ℝ}
    (hD : L.D = 0)
    (hP : P.IsSymm)
    (hβ : 0 < β) :
    (L.IsCTCertificate P c ![fromBlocks 0 ((2 * β)⁻¹ • 1) ((2 * β)⁻¹ • 1) (-1)] ![2 * β] ↔
      (-(fromBlocks (P * L.A + L.Aᵀ * P + (2 * c) • P) (P * L.B + L.Cᵀ) (L.Bᵀ * P + L.C)
        (-((2 * β) • 1)))).PosSemidef) ∧
    (L.IsCTCertificate P c ![fromBlocks 0 ((2 * β)⁻¹ • 1) ((2 * β)⁻¹ • 1) (-1)] ![2 * β] ↔
      ∀ (x : Fin n → ℝ) (u : Fin m → ℝ),
        x ⬝ᵥ (P *ᵥ (L.A *ᵥ x + L.B *ᵥ u)) ≤
          -2 * c * ((1 / 2) * (x ⬝ᵥ (P *ᵥ x))) + β * (u ⬝ᵥ u) - u ⬝ᵥ (L.C *ᵥ x)) := by
  -- the LMI matrix, block by block
  have hcβ : 2 * β * (β⁻¹ * 2⁻¹) = 1 := by field_simp
  have hmat : ctContractionMatrix L.A P L.B c +
        (2 * β) • (L.outputInputMatrixᵀ *
          (fromBlocks 0 ((2 * β)⁻¹ • 1) ((2 * β)⁻¹ • 1) (-1) :
            Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) * L.outputInputMatrix) =
      fromBlocks (P * L.A + L.Aᵀ * P + (2 * c) • P) (P * L.B + L.Cᵀ) (L.Bᵀ * P + L.C)
        (-((2 * β) • 1)) := by
    rw [outputInputMatrix_congr_fromBlocks hD, ctContractionMatrix, fromBlocks_smul,
      fromBlocks_add]
    simp [smul_smul, hcβ]
  refine isCTCertificate_iff_of_eq hD hP hmat
    (IsSymm.fromBlocks (by simp [IsSymm]) (by simp) (by simp [IsSymm])) fun x u ↦ ?_
  -- the supply rate is `β uᵀu - uᵀy`
  rw [dotProduct_fromBlocks_mulVec]
  simp only [smul_mulVec, one_mulVec, zero_mulVec, neg_mulVec, dotProduct_smul, dotProduct_zero,
    dotProduct_neg, smul_eq_mul]
  rw [dotProduct_comm (L.C *ᵥ x) u]
  field_simp
  ring

/-- The LMI matrix of the incrementally passive case, block by block. -/
private theorem incrPassive_matrix_eq
    {L : ImplicitSystem n m m} {P : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (hD : L.D = 0) :
    ctContractionMatrix L.A P L.B c +
      (1 : ℝ) • (L.outputInputMatrixᵀ *
        (fromBlocks 0 1 1 0 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *
        L.outputInputMatrix) =
      fromBlocks (P * L.A + L.Aᵀ * P + (2 * c) • P) (P * L.B + L.Cᵀ) (L.Bᵀ * P + L.C) 0 := by
  rw [one_smul, outputInputMatrix_congr_fromBlocks hD, ctContractionMatrix, fromBlocks_add]
  simp

/-- Incrementally passive case (`β = 0`), the LMI: for the multiplier `[0, Iₘ; Iₘ, 0]` with
`λ = 1`, the certificate of an explicit Lur'e system is the LMI
`[PA + AᵀP + 2cP, PB + Cᵀ; BᵀP + C, 0] ⪯ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 9.22(iii). -/
@[blueprint "ctds:prop:Lure-special-cases:passive:lmi"
  (title := "Passivity special case for incrementally passive maps, the LMI")
  (statement := /-- Let $(A, B, C, 0)$ be an implicit Lur'e system with $D = 0$ and $q = m$
    (\cref{def:lure-implicitSystem}), $P \in \mathbb{R}^{n \times n}$ symmetric and
    $c \in \mathbb{R}$.  For the incrementally passive multiplier
    $M = \begin{bmatrix} 0 & I_m \\ I_m & 0 \end{bmatrix}$ with weight $\lambda = 1$, the data
    $(P, c, M, \lambda)$ form a continuous-time multiplier certificate
    (\cref{ctds:eq:Lure-LMI-implicit}) if and only if
    \[ \begin{bmatrix}
      P A + A^\top P + 2 c P & P B + C^\top \\ B^\top P + C & 0 \end{bmatrix} \preceq 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~9.22 (iii). -/)]
theorem isCTCertificate_iff_incrPassive_lmi
    {L : ImplicitSystem n m m} {P : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (hD : L.D = 0)
    (hP : P.IsSymm) :
    L.IsCTCertificate P c ![fromBlocks 0 1 1 0] ![1] ↔
      (-(fromBlocks (P * L.A + L.Aᵀ * P + (2 * c) • P) (P * L.B + L.Cᵀ) (L.Bᵀ * P + L.C)
        0)).PosSemidef :=
  (isCTCertificate_iff_of_eq hD hP (incrPassive_matrix_eq hD)
    (IsSymm.fromBlocks (by simp [IsSymm]) (by simp) (by simp [IsSymm])) fun _ _ ↦ rfl).1

/-- Incrementally passive case (`β = 0`), the blocks: for the multiplier `[0, Iₘ; Iₘ, 0]` with
`λ = 1`, the certificate of an explicit Lur'e system is equivalent to `PA + AᵀP + 2cP ⪯ 0`
together with `PB = -Cᵀ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 9.22(iii). -/
@[blueprint "ctds:prop:Lure-special-cases:passive:blocks"
  (title := "Passivity special case for incrementally passive maps, the blocks")
  (statement := /-- In the setting of \cref{ctds:prop:Lure-special-cases:passive:lmi}, the data
    $(P, c, M, \lambda)$ form a continuous-time multiplier certificate
    (\cref{ctds:eq:Lure-LMI-implicit}) if and only if $P A + A^\top P + 2 c P \preceq 0$ and
    $P B = -C^\top$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~9.22 (iii). -/)]
theorem isCTCertificate_iff_incrPassive_blocks
    {L : ImplicitSystem n m m} {P : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (hD : L.D = 0)
    (hP : P.IsSymm) :
    L.IsCTCertificate P c ![fromBlocks 0 1 1 0] ![1] ↔
      (-(P * L.A + L.Aᵀ * P + (2 * c) • P)).PosSemidef ∧ P * L.B = -L.Cᵀ := by
  refine (isCTCertificate_iff_incrPassive_lmi hD hP).trans ?_
  -- a zero diagonal block forces the off-diagonal block to vanish: `PB = -Cᵀ`
  have hT : L.Bᵀ * P + L.C = (P * L.B + L.Cᵀ)ᵀ := by
    rw [transpose_add, transpose_mul, hP.eq, transpose_transpose]
  rw [hT, fromBlocks_neg, neg_zero, ← transpose_neg,
    posSemidef_fromBlocks_zero_iff (isSymm_lyapunov hP L.A c).neg, neg_eq_zero,
    add_eq_zero_iff_eq_neg]

/-- Incrementally passive case (`β = 0`), the dissipation inequality: for the multiplier
`[0, Iₘ; Iₘ, 0]` with `λ = 1`, the certificate of an explicit Lur'e system is equivalent to
`V̇(x, u) ≤ -2cV(x) - uᵀy`, with `y = Cx` and `V(x) = ½ xᵀPx`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 9.22(iii). -/
@[blueprint "ctds:prop:Lure-special-cases:passive:dissipation"
  (title := "Passivity special case for incrementally passive maps, the dissipation inequality")
  (statement := /-- In the setting of \cref{ctds:prop:Lure-special-cases:passive:lmi}, the data
    $(P, c, M, \lambda)$ form a continuous-time multiplier certificate
    (\cref{ctds:eq:Lure-LMI-implicit}) if and only if, with $y = C x$ and
    $V(x) = \frac12 x^\top P x$,
    \[ x^\top P (A x + B u) \le -2 c V(x) - u^\top y
      \qquad \text{for all } x \in \mathbb{R}^n, \ u \in \mathbb{R}^m. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~9.22 (iii). -/)]
theorem isCTCertificate_iff_incrPassive_dissipation
    {L : ImplicitSystem n m m} {P : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (hD : L.D = 0)
    (hP : P.IsSymm) :
    L.IsCTCertificate P c ![fromBlocks 0 1 1 0] ![1] ↔
      ∀ (x : Fin n → ℝ) (u : Fin m → ℝ),
        x ⬝ᵥ (P *ᵥ (L.A *ᵥ x + L.B *ᵥ u)) ≤
          -2 * c * ((1 / 2) * (x ⬝ᵥ (P *ᵥ x))) - u ⬝ᵥ (L.C *ᵥ x) := by
  refine (isCTCertificate_iff_of_eq hD hP (incrPassive_matrix_eq hD)
    (IsSymm.fromBlocks (by simp [IsSymm]) (by simp) (by simp [IsSymm]))
    fun _ _ ↦ rfl).2.trans (forall₂_congr fun x u ↦ ?_)
  -- the supply rate is `-uᵀy`
  rw [dotProduct_fromBlocks_mulVec]
  simp only [one_mulVec, zero_mulVec, dotProduct_zero]
  rw [dotProduct_comm (L.C *ᵥ x) u]
  constructor <;> intro h <;> linarith

/-- With the weighted cocoercive multiplier and `λ = 1`, the certificate of an explicit Lur'e
system is the LMI `[PA + AᵀP + 2cP, PB + Cᵀ; BᵀP + C, -2Γ] ⪯ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 9.24. -/
@[blueprint "ctds:rem:weighted-cocoercivity:lmi"
  (title := "Absolute contractivity LMI for weighted cocoercive maps")
  (statement := /-- Let $(A, B, C, 0)$ be an implicit Lur'e system with $D = 0$ and $q = m$
    (\cref{def:lure-implicitSystem}), $P \in \mathbb{R}^{n \times n}$,
    $\Gamma \in \mathbb{R}^{m \times m}$ and $c \in \mathbb{R}$.  For the weighted cocoercive
    multiplier $M = \begin{bmatrix} 0 & I_m \\ I_m & -2\Gamma \end{bmatrix}$ with weight
    $\lambda = 1$, the data $(P, c, M, \lambda)$ form a continuous-time multiplier certificate
    (\cref{ctds:eq:Lure-LMI-implicit}) if and only if
    \[ \begin{bmatrix}
      P A + A^\top P + 2 c P & P B + C^\top \\ B^\top P + C & -2 \Gamma \end{bmatrix}
      \preceq 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Remark~9.24. -/)]
theorem isCTCertificate_iff_weightedCocoercive
    {L : ImplicitSystem n m m} {P : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    {c : ℝ}
    (hD : L.D = 0) :
    L.IsCTCertificate P c ![fromBlocks 0 1 1 ((-2 : ℝ) • Γ)] ![1] ↔
      (-(fromBlocks (P * L.A + L.Aᵀ * P + (2 * c) • P) (P * L.B + L.Cᵀ) (L.Bᵀ * P + L.C)
        ((-2 : ℝ) • Γ))).PosSemidef := by
  rw [IsCTCertificate, multiplierMatrix_single, one_smul, outputInputMatrix_congr_fromBlocks hD,
    ctContractionMatrix, fromBlocks_add]
  simp

end Lure
