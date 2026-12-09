/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import ControlLib.Contraction.Lure.Defs
import ControlLib.Contraction.Lure.AbsoluteContractivity

/-!
# Special cases of the absolute contractivity LMI

The bounded-real, positive-real, cocoercive, incrementally passive and weighted cocoercive
cases: the LMI in explicit form and the equivalent dissipation inequality.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 9.22, Remark 9.24.
-/

@[expose] public section

open Matrix

namespace CTDS.Lure

variable {m n p q : ℕ}

/-- Lemma 9.21 with the LMI matrix and the supply rate computed: if
`[PA + AᵀP + 2cP, PB; BᵀP, 0] + λ Tᵀ M T = F` and `R(x, u) = -2cV(x) - (λ/2) [y; u]ᵀ M [y; u]`,
then `-F ⪰ 0` if and only if `V̇(x, u) ≤ R(x, u)` for all `x, u`. -/
private theorem lmi_iff_dissipation_of_eq
    {A P : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin q) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {M : Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ}
    {F : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ} {c lam : ℝ}
    {R : (Fin n → ℝ) → (Fin q → ℝ) → ℝ}
    (hP : P.IsSymm)
    (hF : ctContractionMatrix A P B c +
      lam • ((incrTransform (q := q) C 0)ᵀ * M * incrTransform (q := q) C 0) = F)
    (hM : M.IsSymm)
    (hR : ∀ x u, R x u = -2 * c * ((1 / 2) * (x ⬝ᵥ (P *ᵥ x))) -
      lam / 2 * (Sum.elim (C *ᵥ x) u ⬝ᵥ (M *ᵥ Sum.elim (C *ᵥ x) u))) :
    (-F).PosSemidef ↔ ∀ x u, x ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u)) ≤ R x u := by
  rw [← hF, lmi_iff_dissipation hP hM]
  refine forall₂_congr fun x u ↦ ?_
  rw [hR]
  constructor <;> intro h <;> linarith

/-- Bounded-real case: for the Lipschitz multiplier with `λ = 1/ℓ`, the LMI reads
`[PA + AᵀP + 2cP + ℓCᵀC, PB; BᵀP, -I_q/ℓ] ⪯ 0`, and this is equivalent to
`V̇(x, u) ≤ -2cV(x) + (1/(2ℓ)) uᵀu - (ℓ/2) yᵀy` with `y = Cx`, `V(x) = ½ xᵀPx`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 9.22(i). -/
@[blueprint "ctds:prop:Lure-special-cases:bounded-real"
  (title := "Bounded-real special case")
  (statement := /-- Let $A, P \in \mathbb{R}^{n \times n}$ with $P$ symmetric, $B \in
    \mathbb{R}^{n \times q}$, $C \in \mathbb{R}^{m \times n}$, $c \in \mathbb{R}$ and $\ell > 0$.
    Let $N_c$ be the continuous-time contraction matrix of $(A, P, B, c)$
    (\cref{def:lure-ctContractionMatrix}), let $T$ be the increment transformation of $(C, 0)$
    (\cref{ctds:eq:Lure-T}), and let $M = \operatorname{diag}(\ell^2 I_m, -I_q)$ be the Lipschitz
    multiplier, with weight $\lambda = 1/\ell$. Then
    \[ N_c + \frac{1}{\ell} T^\top M T = \begin{bmatrix}
      P A + A^\top P + 2 c P + \ell C^\top C & P B \\ B^\top P & -I_q/\ell \end{bmatrix}, \]
    and this matrix is negative semidefinite if and only if, with $y = C x$ and
    $V(x) = \frac12 x^\top P x$,
    \[ x^\top P (A x + B u) \le -2 c V(x) + \frac{1}{2\ell} u^\top u - \frac{\ell}{2} y^\top y
      \qquad \text{for all } x \in \mathbb{R}^n, \ u \in \mathbb{R}^q. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~9.22 (i). -/)]
theorem lureLMI_boundedReal
    {A P : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin q) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {c ℓ : ℝ}
    (hP : P.IsSymm)
    (hℓ : 0 < ℓ) :
    ctContractionMatrix A P B c +
        ℓ⁻¹ • ((incrTransform (q := q) C 0)ᵀ *
          (fromBlocks ((ℓ ^ 2) • 1) 0 0 (-1) : Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ) *
          incrTransform (q := q) C 0) =
      fromBlocks (P * A + Aᵀ * P + (2 * c) • P + ℓ • (Cᵀ * C)) (P * B) (Bᵀ * P)
        (-(ℓ⁻¹ • 1)) ∧
    ((-(fromBlocks (P * A + Aᵀ * P + (2 * c) • P + ℓ • (Cᵀ * C)) (P * B) (Bᵀ * P)
        (-(ℓ⁻¹ • 1)))).PosSemidef ↔
      ∀ (x : Fin n → ℝ) (u : Fin q → ℝ),
        x ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u)) ≤
          -2 * c * ((1 / 2) * (x ⬝ᵥ (P *ᵥ x))) + 1 / (2 * ℓ) * (u ⬝ᵥ u) -
            ℓ / 2 * ((C *ᵥ x) ⬝ᵥ (C *ᵥ x))) := by
  have hmat : ctContractionMatrix A P B c +
        ℓ⁻¹ • ((incrTransform (q := q) C 0)ᵀ *
          (fromBlocks ((ℓ ^ 2) • 1) 0 0 (-1) : Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ) *
          incrTransform (q := q) C 0) =
      fromBlocks (P * A + Aᵀ * P + (2 * c) • P + ℓ • (Cᵀ * C)) (P * B) (Bᵀ * P)
        (-(ℓ⁻¹ • 1)) := by
    have hℓ' : ℓ⁻¹ * ℓ ^ 2 = ℓ := by field_simp
    rw [incrTransform_congr_fromBlocks, ctContractionMatrix, fromBlocks_smul, fromBlocks_add]
    simp [smul_smul, hℓ']
  refine ⟨hmat, lmi_iff_dissipation_of_eq hP hmat
    (IsSymm.fromBlocks (by simp [IsSymm]) (by simp) (by simp [IsSymm])) fun x u ↦ ?_⟩
  -- the supply rate is `(1/(2ℓ)) uᵀu - (ℓ/2) yᵀy`
  rw [dotProduct_fromBlocks_mulVec]
  simp only [smul_mulVec, one_mulVec, zero_mulVec, neg_mulVec, dotProduct_smul, dotProduct_zero,
    dotProduct_neg, smul_eq_mul]
  field_simp
  ring

/-- Positive-real case: for the one-sided Lipschitz multiplier with `λ = 1`, the LMI reads
`[PA + AᵀP + 2cP + 2bCᵀC, PB - Cᵀ; BᵀP - C, 0] ⪯ 0`; it is equivalent to
`PA + AᵀP + 2cP + 2bCᵀC ⪯ 0` and `PB = Cᵀ`, and to
`V̇(x, u) ≤ -2cV(x) + uᵀy - b yᵀy`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 9.22(ii). -/
@[blueprint "ctds:prop:Lure-special-cases:positive-real"
  (title := "Positive-real special case")
  (statement := /-- Let $A, P \in \mathbb{R}^{n \times n}$ with $P$ symmetric, $B \in
    \mathbb{R}^{n \times m}$, $C \in \mathbb{R}^{m \times n}$ and $b, c \in \mathbb{R}$. Let $N_c$
    be the continuous-time contraction matrix of $(A, P, B, c)$
    (\cref{def:lure-ctContractionMatrix}), let $T$ be the increment transformation of $(C, 0)$
    (\cref{ctds:eq:Lure-T}), and let
    \[ M = \begin{bmatrix} 2 b I_m & -I_m \\ -I_m & 0 \end{bmatrix} \]
    be the one-sided Lipschitz multiplier, with weight $\lambda = 1$.  Then
    \[ N_c + T^\top M T = \begin{bmatrix}
      P A + A^\top P + 2 c P + 2 b C^\top C & P B - C^\top \\ B^\top P - C & 0 \end{bmatrix}. \]
    This matrix is negative semidefinite if and only if
    $P A + A^\top P + 2 c P + 2 b C^\top C \preceq 0$ and $P B = C^\top$, and if and only if,
    with $y = C x$ and $V(x) = \frac12 x^\top P x$,
    \[ x^\top P (A x + B u) \le -2 c V(x) + u^\top y - b \, y^\top y
      \qquad \text{for all } x \in \mathbb{R}^n, \ u \in \mathbb{R}^m. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~9.22 (ii). -/)]
theorem lureLMI_positiveReal
    {A P : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {c b : ℝ}
    (hP : P.IsSymm) :
    ctContractionMatrix A P B c +
        (incrTransform (q := m) C 0)ᵀ *
          (fromBlocks ((2 * b) • 1) (-1) (-1) 0 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *
          incrTransform (q := m) C 0 =
      fromBlocks (P * A + Aᵀ * P + (2 * c) • P + (2 * b) • (Cᵀ * C)) (P * B - Cᵀ)
        (Bᵀ * P - C) 0 ∧
    ((-(fromBlocks (P * A + Aᵀ * P + (2 * c) • P + (2 * b) • (Cᵀ * C)) (P * B - Cᵀ)
        (Bᵀ * P - C) 0)).PosSemidef ↔
      (-(P * A + Aᵀ * P + (2 * c) • P + (2 * b) • (Cᵀ * C))).PosSemidef ∧ P * B = Cᵀ) ∧
    ((-(fromBlocks (P * A + Aᵀ * P + (2 * c) • P + (2 * b) • (Cᵀ * C)) (P * B - Cᵀ)
        (Bᵀ * P - C) 0)).PosSemidef ↔
      ∀ (x : Fin n → ℝ) (u : Fin m → ℝ),
        x ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u)) ≤
          -2 * c * ((1 / 2) * (x ⬝ᵥ (P *ᵥ x))) + u ⬝ᵥ (C *ᵥ x) -
            b * ((C *ᵥ x) ⬝ᵥ (C *ᵥ x))) := by
  have hmat : ctContractionMatrix A P B c +
      (incrTransform (q := m) C 0)ᵀ * (fromBlocks ((2 * b) • 1) (-1) (-1) 0 :
        Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) * incrTransform (q := m) C 0 =
      fromBlocks (P * A + Aᵀ * P + (2 * c) • P + (2 * b) • (Cᵀ * C)) (P * B - Cᵀ)
        (Bᵀ * P - C) 0 := by
    rw [incrTransform_congr_fromBlocks, ctContractionMatrix, fromBlocks_add]
    simp [sub_eq_add_neg]
  have hT : Bᵀ * P - C = (P * B - Cᵀ)ᵀ := by
    rw [transpose_sub, transpose_mul, hP.eq, transpose_transpose]
  refine ⟨hmat, ?_, ?_⟩
  · -- a zero diagonal block forces the off-diagonal block to vanish: `PB = Cᵀ`
    rw [hT, fromBlocks_neg, neg_zero, ← transpose_neg, posSemidef_fromBlocks_zero_iff
      ((isSymm_lyapunov hP A c).add ((isSymm_transpose_mul_self C).smul _)).neg,
      neg_eq_zero, sub_eq_zero]
  · -- the supply rate is `uᵀy - b yᵀy`
    refine lmi_iff_dissipation_of_eq hP (by rw [one_smul]; exact hmat)
      (IsSymm.fromBlocks (by simp [IsSymm]) (by simp) (by simp [IsSymm])) fun x u ↦ ?_
    rw [dotProduct_fromBlocks_mulVec]
    simp only [smul_mulVec, one_mulVec, zero_mulVec, neg_mulVec, dotProduct_smul, dotProduct_zero,
      dotProduct_neg, smul_eq_mul]
    rw [dotProduct_comm (C *ᵥ x) u]
    ring

/-- Passivity case: for the cocoercive multiplier with `λ = 2β`, `β > 0`, the LMI reads
`[PA + AᵀP + 2cP, PB + Cᵀ; BᵀP + C, -2βIₘ] ⪯ 0`, and this is equivalent to
`V̇(x, u) ≤ -2cV(x) + β uᵀu - uᵀy`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 9.22(iii). -/
@[blueprint "ctds:prop:Lure-special-cases:passivity"
  (title := "Passivity special case for cocoercive maps")
  (statement := /-- Let $A, P \in \mathbb{R}^{n \times n}$ with $P$ symmetric, $B \in
    \mathbb{R}^{n \times m}$, $C \in \mathbb{R}^{m \times n}$, $c \in \mathbb{R}$ and $\beta > 0$.
    Let $N_c$ be the continuous-time contraction matrix of $(A, P, B, c)$
    (\cref{def:lure-ctContractionMatrix}), let $T$ be the increment transformation of $(C, 0)$
    (\cref{ctds:eq:Lure-T}), and let
    \[ M = \begin{bmatrix} 0 & (2\beta)^{-1} I_m \\ (2\beta)^{-1} I_m & -I_m \end{bmatrix} \]
    be the cocoercive multiplier, with weight $\lambda = 2\beta$.  Then
    \[ N_c + 2\beta \, T^\top M T = \begin{bmatrix}
      P A + A^\top P + 2 c P & P B + C^\top \\ B^\top P + C & -2 \beta I_m \end{bmatrix}, \]
    and this matrix is negative semidefinite if and only if, with $y = C x$ and
    $V(x) = \frac12 x^\top P x$,
    \[ x^\top P (A x + B u) \le -2 c V(x) + \beta \, u^\top u - u^\top y
      \qquad \text{for all } x \in \mathbb{R}^n, \ u \in \mathbb{R}^m. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~9.22 (iii). -/)]
theorem lureLMI_cocoercive
    {A P : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {c β : ℝ}
    (hP : P.IsSymm)
    (hβ : 0 < β) :
    ctContractionMatrix A P B c +
        (2 * β) • ((incrTransform (q := m) C 0)ᵀ *
          (fromBlocks 0 ((2 * β)⁻¹ • 1) ((2 * β)⁻¹ • 1) (-1) :
            Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) * incrTransform (q := m) C 0) =
      fromBlocks (P * A + Aᵀ * P + (2 * c) • P) (P * B + Cᵀ) (Bᵀ * P + C)
        (-((2 * β) • 1)) ∧
    ((-(fromBlocks (P * A + Aᵀ * P + (2 * c) • P) (P * B + Cᵀ) (Bᵀ * P + C)
        (-((2 * β) • 1)))).PosSemidef ↔
      ∀ (x : Fin n → ℝ) (u : Fin m → ℝ),
        x ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u)) ≤
          -2 * c * ((1 / 2) * (x ⬝ᵥ (P *ᵥ x))) + β * (u ⬝ᵥ u) - u ⬝ᵥ (C *ᵥ x)) := by
  have hcβ : 2 * β * (β⁻¹ * 2⁻¹) = 1 := by field_simp
  have hmat : ctContractionMatrix A P B c +
        (2 * β) • ((incrTransform (q := m) C 0)ᵀ *
          (fromBlocks 0 ((2 * β)⁻¹ • 1) ((2 * β)⁻¹ • 1) (-1) :
            Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) * incrTransform (q := m) C 0) =
      fromBlocks (P * A + Aᵀ * P + (2 * c) • P) (P * B + Cᵀ) (Bᵀ * P + C)
        (-((2 * β) • 1)) := by
    rw [incrTransform_congr_fromBlocks, ctContractionMatrix, fromBlocks_smul, fromBlocks_add]
    simp [smul_smul, hcβ]
  refine ⟨hmat, lmi_iff_dissipation_of_eq hP hmat
    (IsSymm.fromBlocks (by simp [IsSymm]) (by simp) (by simp [IsSymm])) fun x u ↦ ?_⟩
  -- the supply rate is `β uᵀu - uᵀy`
  rw [dotProduct_fromBlocks_mulVec]
  simp only [smul_mulVec, one_mulVec, zero_mulVec, neg_mulVec, dotProduct_smul, dotProduct_zero,
    dotProduct_neg, smul_eq_mul]
  rw [dotProduct_comm (C *ᵥ x) u]
  field_simp
  ring

/-- Incrementally passive case (`β = 0`): for the multiplier `[0, Iₘ; Iₘ, 0]` with `λ = 1`,
the LMI reads `[PA + AᵀP + 2cP, PB + Cᵀ; BᵀP + C, 0] ⪯ 0`; it is equivalent to
`PA + AᵀP + 2cP ⪯ 0` and `PB = -Cᵀ`, and to `V̇(x, u) ≤ -2cV(x) - uᵀy`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 9.22(iii). -/
@[blueprint "ctds:prop:Lure-special-cases:passive"
  (title := "Passivity special case for incrementally passive maps")
  (statement := /-- Let $A, P \in \mathbb{R}^{n \times n}$ with $P$ symmetric, $B \in
    \mathbb{R}^{n \times m}$, $C \in \mathbb{R}^{m \times n}$ and $c \in \mathbb{R}$. Let $N_c$ be
    the continuous-time contraction matrix of $(A, P, B, c)$ (\cref{def:lure-ctContractionMatrix}),
    let $T$ be the increment transformation of $(C, 0)$ (\cref{ctds:eq:Lure-T}), and let $M =
    \begin{bmatrix} 0 & I_m \\ I_m & 0 \end{bmatrix}$ be the incrementally passive multiplier, with
    weight $\lambda = 1$. Then
    \[ N_c + T^\top M T = \begin{bmatrix}
      P A + A^\top P + 2 c P & P B + C^\top \\ B^\top P + C & 0 \end{bmatrix}. \]
    This matrix is negative semidefinite if and only if $P A + A^\top P + 2 c P \preceq 0$ and
    $P B = -C^\top$, and if and only if, with $y = C x$ and $V(x) = \frac12 x^\top P x$,
    \[ x^\top P (A x + B u) \le -2 c V(x) - u^\top y
      \qquad \text{for all } x \in \mathbb{R}^n, \ u \in \mathbb{R}^m. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~9.22 (iii). -/)]
theorem lureLMI_incrPassive
    {A P : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {c : ℝ}
    (hP : P.IsSymm) :
    ctContractionMatrix A P B c +
        (incrTransform (q := m) C 0)ᵀ *
          (fromBlocks 0 1 1 0 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *
          incrTransform (q := m) C 0 =
      fromBlocks (P * A + Aᵀ * P + (2 * c) • P) (P * B + Cᵀ) (Bᵀ * P + C) 0 ∧
    ((-(fromBlocks (P * A + Aᵀ * P + (2 * c) • P) (P * B + Cᵀ) (Bᵀ * P + C) 0)).PosSemidef ↔
      (-(P * A + Aᵀ * P + (2 * c) • P)).PosSemidef ∧ P * B = -Cᵀ) ∧
    ((-(fromBlocks (P * A + Aᵀ * P + (2 * c) • P) (P * B + Cᵀ) (Bᵀ * P + C) 0)).PosSemidef ↔
      ∀ (x : Fin n → ℝ) (u : Fin m → ℝ),
        x ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u)) ≤
          -2 * c * ((1 / 2) * (x ⬝ᵥ (P *ᵥ x))) - u ⬝ᵥ (C *ᵥ x)) := by
  have hmat : ctContractionMatrix A P B c +
        (incrTransform (q := m) C 0)ᵀ *
          (fromBlocks 0 1 1 0 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *
          incrTransform (q := m) C 0 =
      fromBlocks (P * A + Aᵀ * P + (2 * c) • P) (P * B + Cᵀ) (Bᵀ * P + C) 0 := by
    rw [incrTransform_congr_fromBlocks, ctContractionMatrix, fromBlocks_add]
    simp
  have hT : Bᵀ * P + C = (P * B + Cᵀ)ᵀ := by
    rw [transpose_add, transpose_mul, hP.eq, transpose_transpose]
  refine ⟨hmat, ?_, ?_⟩
  · -- a zero diagonal block forces the off-diagonal block to vanish: `PB = -Cᵀ`
    rw [hT, fromBlocks_neg, neg_zero, ← transpose_neg,
      posSemidef_fromBlocks_zero_iff (isSymm_lyapunov hP A c).neg, neg_eq_zero,
      add_eq_zero_iff_eq_neg]
  · -- the supply rate is `-uᵀy`
    refine lmi_iff_dissipation_of_eq hP (by rw [one_smul]; exact hmat)
      (IsSymm.fromBlocks (by simp [IsSymm]) (by simp) (by simp [IsSymm])) fun x u ↦ ?_
    rw [dotProduct_fromBlocks_mulVec]
    simp only [one_mulVec, zero_mulVec, dotProduct_zero]
    rw [dotProduct_comm (C *ᵥ x) u]
    ring

/-- With the weighted cocoercive multiplier, the absolute contractivity LMI reads
`[PA + AᵀP + 2cP, PB + Cᵀ; BᵀP + C, -2Γ] ⪯ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 9.24. -/
@[blueprint "ctds:rem:weighted-cocoercivity:lmi"
  (title := "Absolute contractivity LMI for weighted cocoercive maps")
  (statement := /-- Let $A, P \in \mathbb{R}^{n \times n}$, $B \in \mathbb{R}^{n \times m}$,
    $C \in \mathbb{R}^{m \times n}$, $\Gamma \in \mathbb{R}^{m \times m}$ and $c \in \mathbb{R}$.
    Let $N_c$ be the continuous-time contraction matrix of $(A, P, B, c)$
    (\cref{def:lure-ctContractionMatrix}) and $T$ the increment transformation of $(C, 0)$
    (\cref{ctds:eq:Lure-T}).  For the weighted cocoercive multiplier
    $M = \begin{bmatrix} 0 & I_m \\ I_m & -2\Gamma \end{bmatrix}$,
    \[ N_c + T^\top M T = \begin{bmatrix}
      P A + A^\top P + 2 c P & P B + C^\top \\ B^\top P + C & -2 \Gamma \end{bmatrix}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Remark~9.24. -/)]
theorem lureLMI_weightedCocoercive
    {A P : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} {c : ℝ} :
    ctContractionMatrix A P B c +
        (incrTransform (q := m) C 0)ᵀ *
          (fromBlocks 0 1 1 ((-2 : ℝ) • Γ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *
          incrTransform (q := m) C 0 =
      fromBlocks (P * A + Aᵀ * P + (2 * c) • P) (P * B + Cᵀ) (Bᵀ * P + C) ((-2 : ℝ) • Γ) := by
  rw [incrTransform_congr_fromBlocks, ctContractionMatrix, fromBlocks_add]
  simp

end CTDS.Lure
