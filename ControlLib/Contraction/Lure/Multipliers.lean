/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import ControlLib.Contraction.Lure.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
import ControlLib.Analysis.ConvexAnalysis.StrongConvex

/-!
# Incremental multiplier matrices

The catalog of incremental multipliers: slope-restricted, Lipschitz, one-sided Lipschitz and
monotone scalar maps and the converses; Lipschitz, one-sided Lipschitz, cocoercive and
incrementally passive maps; elementwise maps; incrementally sector-bounded maps; the zero map;
weighted cocoercive maps; and gradients of strongly convex smooth functions.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2),
Sections 9.2 and 9.3, Remarks 9.16 and 9.24, Lemma 9.25.
-/

@[expose] public section

open Matrix
open VectorNorm (lpNorm lpNorm_two_nonneg lpNorm_two_sq_eq_dotProduct)

namespace Lure

variable {m n p q : ℕ}

/-- For a symmetric `2 × 2` matrix with entries `m₁₁, m₁₂, m₂₂`, the multiplier inequality
reads `m₁₁ Δy² + 2 m₁₂ Δy Δφ + m₂₂ Δφ² ≥ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 9.2. -/
@[blueprint "ctds:lemma:imm:quadratic"
  (title := "Multiplier inequality of a symmetric 2-by-2 matrix")
  (latexEnv := "lemma")
  (statement := /-- For $m_{11}, m_{12}, m_{22} \in \mathbb{R}$ and $\varphi : \mathbb{R} \to
    \mathbb{R}$, the matrix $\begin{bmatrix} m_{11} & m_{12} \\ m_{12} & m_{22} \end{bmatrix}$ is an
    incremental multiplier matrix for $\varphi$ (\cref{ctds:def:imm}) if and only if
    \[ m_{11} (\Delta y)^2 + 2 m_{12}\, \Delta y\, \Delta\varphi + m_{22} (\Delta\varphi)^2 \ge 0
      \qquad \text{for all } y_1, y_2 \in \mathbb{R}, \]
    where $\Delta y = y_1 - y_2$ and $\Delta\varphi = \varphi(y_1) - \varphi(y_2)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~9.2. -/)]
theorem isScalarIncrMultiplier_iff_quadratic
    {m₁₁ m₁₂ m₂₂ : ℝ} {φ : ℝ → ℝ} :
    IsScalarIncrMultiplier !![m₁₁, m₁₂; m₁₂, m₂₂] φ ↔
      ∀ y₁ y₂ : ℝ, 0 ≤ m₁₁ * (y₁ - y₂) ^ 2 + 2 * m₁₂ * (y₁ - y₂) * (φ y₁ - φ y₂) +
        m₂₂ * (φ y₁ - φ y₂) ^ 2 := by
  have hsymm : (!![m₁₁, m₁₂; m₁₂, m₂₂] : Matrix (Fin 2) (Fin 2) ℝ).IsSymm :=
    Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  have hform : ∀ a b : ℝ, ![a, b] ⬝ᵥ (!![m₁₁, m₁₂; m₁₂, m₂₂] *ᵥ ![a, b]) =
      m₁₁ * a ^ 2 + 2 * m₁₂ * a * b + m₂₂ * b ^ 2 := by
    intro a b
    simp [dotProduct, mulVec, Fin.sum_univ_two]
    ring
  simp only [IsScalarIncrMultiplier, hform, hsymm, true_and]

/-- A `(σ₁, σ₂)` slope-restricted function is described by `M_{σ₁,σ₂}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 9.2(i). -/
@[blueprint "ctds:lemma:imm:i"
  (title := "Multiplier of a slope-restricted map")
  (latexEnv := "lemma")
  (statement := /-- For $\sigma_1, \sigma_2 \in \mathbb{R}$, if $\varphi : \mathbb{R} \to
    \mathbb{R}$ is $(\sigma_1, \sigma_2)$ slope-restricted
    (\cref{ctds:eq:Corless-slope-restricted:increment}), then $M_{\sigma_1,\sigma_2}$
    (\cref{ctds:eq:M-for-sigma1sigma2}) is an incremental multiplier matrix for $\varphi$
    (\cref{ctds:def:imm}).  The slope restriction forces $\sigma_1 \le \sigma_2$
    (\cref{lem:lure-slopeRestricted-le}), the book's hypothesis.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~9.2 (i). -/)]
theorem isScalarIncrMultiplier_slopeMultiplier
    {σ₁ σ₂ : ℝ} {φ : ℝ → ℝ}
    (hφ : SlopeRestricted σ₁ σ₂ φ) :
    IsScalarIncrMultiplier (slopeMultiplier σ₁ σ₂) φ := by
  rw [slopeMultiplier, isScalarIncrMultiplier_iff_quadratic]
  intro y₁ y₂
  obtain ⟨h₁, h₂⟩ := hφ y₁ y₂
  rcases eq_or_ne y₁ y₂ with h | h
  · subst h
    simp
  have hpos : 0 < (y₁ - y₂) ^ 2 := by positivity [sub_ne_zero.2 h]
  -- `Δy² (Δφ - σ₁Δy)(Δφ - σ₂Δy) = (ΔφΔy - σ₁Δy²)(ΔφΔy - σ₂Δy²) ≤ 0`
  have hprod : (y₁ - y₂) ^ 2 *
      ((φ y₁ - φ y₂ - σ₁ * (y₁ - y₂)) * (φ y₁ - φ y₂ - σ₂ * (y₁ - y₂))) ≤ 0 := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h₁) (sub_nonpos.2 h₂)]
  have hX : (φ y₁ - φ y₂ - σ₁ * (y₁ - y₂)) * (φ y₁ - φ y₂ - σ₂ * (y₁ - y₂)) ≤ 0 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_pos hpos hc]
  nlinarith [hX]

/-- An `ℓ`-Lipschitz function is described by `diag(ℓ², -1)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 9.2(ii). -/
@[blueprint "ctds:lemma:imm:ii"
  (title := "Multiplier of a Lipschitz scalar map")
  (latexEnv := "lemma")
  (statement := /-- For $\ell \ge 0$, if $\varphi : \mathbb{R} \to \mathbb{R}$ is $\ell$-Lipschitz,
    that is, $|\varphi(y_1) - \varphi(y_2)| \le \ell |y_1 - y_2|$ for all $y_1, y_2$, then
    $\begin{bmatrix} \ell^2 & 0 \\ 0 & -1 \end{bmatrix}$ is an incremental multiplier matrix for
    $\varphi$ (\cref{ctds:def:imm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~9.2 (ii). -/)]
theorem isScalarIncrMultiplier_of_lipschitzWith
    {ℓ : NNReal} {φ : ℝ → ℝ}
    (hφ : LipschitzWith ℓ φ) :
    IsScalarIncrMultiplier !![(ℓ : ℝ) ^ 2, 0; 0, -1] φ := by
  rw [isScalarIncrMultiplier_iff_quadratic]
  intro y₁ y₂
  have h := hφ.dist_le_mul y₁ y₂
  rw [Real.dist_eq, Real.dist_eq, ← abs_of_nonneg (NNReal.coe_nonneg ℓ), ← abs_mul] at h
  nlinarith [sq_le_sq.2 h]

/-- A function with one-sided Lipschitz constant `b` is described by `[2b, -1; -1, 0]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 9.2(iii). -/
@[blueprint "ctds:lemma:imm:iii"
  (title := "Multiplier of a one-sided Lipschitz scalar map")
  (latexEnv := "lemma")
  (statement := /-- For $b \in \mathbb{R}$, if $\varphi : \mathbb{R} \to \mathbb{R}$ satisfies
    $\bigl(\varphi(y_1) - \varphi(y_2)\bigr)(y_1 - y_2) \le b (y_1 - y_2)^2$ for all
    $y_1, y_2 \in \mathbb{R}$, then $\begin{bmatrix} 2b & -1 \\ -1 & 0 \end{bmatrix}$ is an
    incremental multiplier matrix for $\varphi$ (\cref{ctds:def:imm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~9.2 (iii). -/)]
theorem isScalarIncrMultiplier_of_oneSidedLipschitz
    {b : ℝ} {φ : ℝ → ℝ}
    (hφ : ∀ y₁ y₂ : ℝ, (φ y₁ - φ y₂) * (y₁ - y₂) ≤ b * (y₁ - y₂) ^ 2) :
    IsScalarIncrMultiplier !![2 * b, -1; -1, 0] φ := by
  rw [isScalarIncrMultiplier_iff_quadratic]
  intro y₁ y₂
  nlinarith [hφ y₁ y₂]

/-- A weakly increasing function is described by `[0, 1; 1, 0]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 9.2(iv). -/
@[blueprint "ctds:lemma:imm:iv"
  (title := "Multiplier of a weakly increasing scalar map")
  (latexEnv := "lemma")
  (statement := /-- If $\varphi : \mathbb{R} \to \mathbb{R}$ is weakly increasing, then
    $\begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$ is an incremental multiplier matrix for
    $\varphi$ (\cref{ctds:def:imm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~9.2 (iv). -/)]
theorem isScalarIncrMultiplier_of_monotone
    {φ : ℝ → ℝ}
    (hφ : Monotone φ) :
    IsScalarIncrMultiplier !![0, 1; 1, 0] φ := by
  rw [isScalarIncrMultiplier_iff_quadratic]
  intro y₁ y₂
  rcases le_total y₁ y₂ with h | h
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) (sub_nonpos.2 (hφ h))]
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (hφ h))]

/-- For `σ₁ ≤ σ₂`, the matrix `M_{σ₁,σ₂}` characterizes `(σ₁, σ₂)` slope-restricted functions.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 9.2. -/
@[blueprint "ctds:lemma:imm:converse-i"
  (title := "Slope restrictions are characterized by their multiplier")
  (latexEnv := "lemma")
  (statement := /-- For $\sigma_1 \le \sigma_2$ and $\varphi : \mathbb{R} \to \mathbb{R}$, the
    matrix $M_{\sigma_1,\sigma_2}$ (\cref{ctds:eq:M-for-sigma1sigma2}) is an incremental multiplier
    matrix for $\varphi$ (\cref{ctds:def:imm}) if and only if $\varphi$ is $(\sigma_1, \sigma_2)$
    slope-restricted (\cref{ctds:eq:Corless-slope-restricted:increment}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Section~9.2. -/)]
theorem isScalarIncrMultiplier_slopeMultiplier_iff
    {σ₁ σ₂ : ℝ} {φ : ℝ → ℝ}
    (hσ : σ₁ ≤ σ₂) :
    IsScalarIncrMultiplier (slopeMultiplier σ₁ σ₂) φ ↔ SlopeRestricted σ₁ σ₂ φ := by
  refine ⟨fun hM y₁ y₂ ↦ ?_, isScalarIncrMultiplier_slopeMultiplier⟩
  rw [slopeMultiplier, isScalarIncrMultiplier_iff_quadratic] at hM
  have hF := hM y₁ y₂
  -- `P = ΔφΔy - σ₁Δy²` and `Q = ΔφΔy - σ₂Δy²` satisfy `PQ = -Δy² F ≤ 0` and `Q ≤ P`
  have hPQ : ((φ y₁ - φ y₂) * (y₁ - y₂) - σ₁ * (y₁ - y₂) ^ 2) *
      ((φ y₁ - φ y₂) * (y₁ - y₂) - σ₂ * (y₁ - y₂) ^ 2) ≤ 0 := by
    nlinarith [mul_nonneg (sq_nonneg (y₁ - y₂)) hF]
  have hQP : σ₁ * (y₁ - y₂) ^ 2 ≤ σ₂ * (y₁ - y₂) ^ 2 :=
    mul_le_mul_of_nonneg_right hσ (sq_nonneg _)
  constructor
  · by_contra hc
    push Not at hc
    nlinarith [mul_pos_of_neg_of_neg (sub_neg.2 hc) (sub_neg.2 (hc.trans_le hQP))]
  · by_contra hc
    push Not at hc
    nlinarith [mul_pos (sub_pos.2 (hQP.trans_lt hc)) (sub_pos.2 hc)]

/-- The matrix `diag(ℓ², -1)` characterizes `ℓ`-Lipschitz functions.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 9.2. -/
@[blueprint "ctds:lemma:imm:converse-ii"
  (title := "Lipschitz scalar maps are characterized by their multiplier")
  (latexEnv := "lemma")
  (statement := /-- For $\ell \ge 0$ and $\varphi : \mathbb{R} \to \mathbb{R}$, the matrix
    $\begin{bmatrix} \ell^2 & 0 \\ 0 & -1 \end{bmatrix}$ is an incremental multiplier matrix for
    $\varphi$ (\cref{ctds:def:imm}) if and only if $\varphi$ is $\ell$-Lipschitz.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Section~9.2. -/)]
theorem isScalarIncrMultiplier_iff_lipschitzWith
    {ℓ : NNReal} {φ : ℝ → ℝ} :
    IsScalarIncrMultiplier !![(ℓ : ℝ) ^ 2, 0; 0, -1] φ ↔ LipschitzWith ℓ φ := by
  refine ⟨fun hM ↦ LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_,
    isScalarIncrMultiplier_of_lipschitzWith⟩
  rw [isScalarIncrMultiplier_iff_quadratic] at hM
  have h : (φ y₁ - φ y₂) ^ 2 ≤ ((ℓ : ℝ) * (y₁ - y₂)) ^ 2 := by nlinarith [hM y₁ y₂]
  rw [Real.dist_eq, Real.dist_eq, ← abs_of_nonneg (NNReal.coe_nonneg ℓ), ← abs_mul]
  exact sq_le_sq.1 h

/-- The matrix `[2b, -1; -1, 0]` characterizes the one-sided Lipschitz constant `b`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 9.2. -/
@[blueprint "ctds:lemma:imm:converse-iii"
  (title := "One-sided Lipschitz scalar maps are characterized by their multiplier")
  (latexEnv := "lemma")
  (statement := /-- For $b \in \mathbb{R}$ and $\varphi : \mathbb{R} \to \mathbb{R}$, the matrix
    $\begin{bmatrix} 2b & -1 \\ -1 & 0 \end{bmatrix}$ is an incremental multiplier matrix for
    $\varphi$ (\cref{ctds:def:imm}) if and only if
    $\bigl(\varphi(y_1) - \varphi(y_2)\bigr)(y_1 - y_2) \le b (y_1 - y_2)^2$ for all
    $y_1, y_2 \in \mathbb{R}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Section~9.2. -/)]
theorem isScalarIncrMultiplier_iff_oneSidedLipschitz
    {b : ℝ} {φ : ℝ → ℝ} :
    IsScalarIncrMultiplier !![2 * b, -1; -1, 0] φ ↔
      ∀ y₁ y₂ : ℝ, (φ y₁ - φ y₂) * (y₁ - y₂) ≤ b * (y₁ - y₂) ^ 2 := by
  refine ⟨fun hM y₁ y₂ ↦ ?_, isScalarIncrMultiplier_of_oneSidedLipschitz⟩
  rw [isScalarIncrMultiplier_iff_quadratic] at hM
  nlinarith [hM y₁ y₂]

/-- The matrix `[0, 1; 1, 0]` characterizes weakly increasing functions.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 9.2. -/
@[blueprint "ctds:lemma:imm:converse-iv"
  (title := "Weakly increasing scalar maps are characterized by their multiplier")
  (latexEnv := "lemma")
  (statement := /-- For $\varphi : \mathbb{R} \to \mathbb{R}$, the matrix
    $\begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$ is an incremental multiplier matrix for
    $\varphi$ (\cref{ctds:def:imm}) if and only if $\varphi$ is weakly increasing.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Section~9.2. -/)]
theorem isScalarIncrMultiplier_iff_monotone
    {φ : ℝ → ℝ} :
    IsScalarIncrMultiplier !![0, 1; 1, 0] φ ↔ Monotone φ := by
  refine ⟨fun hM x y hxy ↦ ?_, isScalarIncrMultiplier_of_monotone⟩
  rw [isScalarIncrMultiplier_iff_quadratic] at hM
  rcases hxy.lt_or_eq with hlt | rfl
  · by_contra hc
    push Not at hc
    nlinarith [hM x y, mul_neg_of_neg_of_pos (sub_neg.2 hlt) (sub_pos.2 hc)]
  · exact le_rfl

/-- An `ℓ`-Lipschitz map in the Euclidean norm is described by `diag(ℓ² Iₘ, -I_q)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 9.5(i). -/
@[blueprint "ctds:lemma:imm-catalog:i"
  (title := "Multiplier of a Lipschitz map")
  (latexEnv := "lemma")
  (statement := /-- For $\ell \in \mathbb{R}$, if $\Psi : \mathbb{R}^m \to \mathbb{R}^q$ satisfies
    $\|\Psi(y_1) - \Psi(y_2)\|_2 \le \ell \|y_1 - y_2\|_2$ (\cref{def:vectorNorm-lpNorm}) for all
    $y_1, y_2 \in \mathbb{R}^m$, then
    $\begin{bmatrix} \ell^2 I_m & 0 \\ 0 & -I_q \end{bmatrix}$ describes $\Psi$
    (\cref{ctds:def:imm-vector}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~9.5 (i). -/)]
theorem isIncrMultiplier_of_lipschitz
    {ℓ : ℝ} {Ψ : (Fin m → ℝ) → Fin q → ℝ}
    (hΨ : ∀ y₁ y₂, lpNorm ℝ 2 (Ψ y₁ - Ψ y₂) ≤ ℓ * lpNorm ℝ 2 (y₁ - y₂)) :
    IsIncrMultiplier (fromBlocks ((ℓ ^ 2) • 1) 0 0 (-1)) Ψ := by
  refine ⟨IsSymm.fromBlocks (by simp [IsSymm]) (by simp) (by simp [IsSymm]), fun y₁ y₂ ↦ ?_⟩
  have h := hΨ y₁ y₂
  have h₀ := lpNorm_two_nonneg (Ψ y₁ - Ψ y₂)
  -- `‖ΔΨ‖₂² ≤ ℓ² ‖Δy‖₂²`, from `(ℓ‖Δy‖₂ - ‖ΔΨ‖₂)(ℓ‖Δy‖₂ + ‖ΔΨ‖₂) ≥ 0`
  have hsq : lpNorm ℝ 2 (Ψ y₁ - Ψ y₂) ^ 2 ≤ ℓ ^ 2 * lpNorm ℝ 2 (y₁ - y₂) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 h) (add_nonneg (h₀.trans h) h₀)]
  rw [lpNorm_two_sq_eq_dotProduct, lpNorm_two_sq_eq_dotProduct] at hsq
  rw [dotProduct_fromBlocks_mulVec]
  simp only [smul_mulVec, one_mulVec, zero_mulVec, neg_mulVec, dotProduct_smul,
    dotProduct_zero, dotProduct_neg, smul_eq_mul, add_zero]
  linarith

/-- A map with one-sided Lipschitz constant `b` in the Euclidean norm is described by
`[2b Iₘ, -Iₘ; -Iₘ, 0]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 9.5(ii). -/
@[blueprint "ctds:lemma:imm-catalog:ii"
  (title := "Multiplier of a one-sided Lipschitz map")
  (latexEnv := "lemma")
  (statement := /-- For $b \in \mathbb{R}$, if $\Psi : \mathbb{R}^m \to \mathbb{R}^m$ satisfies
    $\bigl(\Psi(y_1) - \Psi(y_2)\bigr)^\top (y_1 - y_2) \le b \|y_1 - y_2\|_2^2$
    (\cref{def:vectorNorm-lpNorm}) for all $y_1, y_2 \in \mathbb{R}^m$, then
    $\begin{bmatrix} 2b I_m & -I_m \\ -I_m & 0 \end{bmatrix}$ describes $\Psi$
    (\cref{ctds:def:imm-vector}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~9.5 (ii). -/)]
theorem isIncrMultiplier_of_oneSidedLipschitz
    {b : ℝ} {Ψ : (Fin m → ℝ) → Fin m → ℝ}
    (hΨ : ∀ y₁ y₂, (Ψ y₁ - Ψ y₂) ⬝ᵥ (y₁ - y₂) ≤ b * lpNorm ℝ 2 (y₁ - y₂) ^ 2) :
    IsIncrMultiplier (fromBlocks ((2 * b) • 1) (-1) (-1) 0) Ψ := by
  refine ⟨IsSymm.fromBlocks (by simp [IsSymm]) (by simp) (by simp [IsSymm]), fun y₁ y₂ ↦ ?_⟩
  -- the one-sided Lipschitz bound `ΔΨᵀ Δy ≤ b Δyᵀ Δy`
  have h := hΨ y₁ y₂
  rw [lpNorm_two_sq_eq_dotProduct] at h
  -- symmetry of the dot product: `Δyᵀ ΔΨ = ΔΨᵀ Δy`
  have hcomm : (y₁ - y₂) ⬝ᵥ (Ψ y₁ - Ψ y₂) = (Ψ y₁ - Ψ y₂) ⬝ᵥ (y₁ - y₂) :=
    dotProduct_comm _ _
  -- the quadratic form is `2b Δyᵀ Δy - Δyᵀ ΔΨ - ΔΨᵀ Δy = 2 Δyᵀ (b Δy - ΔΨ)`
  rw [dotProduct_fromBlocks_mulVec]
  simp only [smul_mulVec, one_mulVec, zero_mulVec, neg_mulVec, dotProduct_smul,
    dotProduct_zero, dotProduct_neg, smul_eq_mul, add_zero]
  linarith

/-- A `β`-cocoercive map, `β > 0`, is described by `[0, (2β)⁻¹ Iₘ; (2β)⁻¹ Iₘ, -Iₘ]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 9.5(iii). -/
@[blueprint "ctds:lemma:imm-catalog:iii-cocoercive"
  (title := "Multiplier of a cocoercive map")
  (latexEnv := "lemma")
  (statement := /-- For $\beta > 0$, if $\Psi : \mathbb{R}^m \to \mathbb{R}^m$ is
    $\beta$-cocoercive, that is, $\beta \|\Psi(y_1) - \Psi(y_2)\|_2^2 \le \bigl(\Psi(y_1) -
    \Psi(y_2)\bigr)^\top (y_1 - y_2)$ (\cref{def:vectorNorm-lpNorm}) for all
    $y_1, y_2 \in \mathbb{R}^m$,
    then $\begin{bmatrix} 0 & (2\beta)^{-1} I_m \\ (2\beta)^{-1} I_m & -I_m \end{bmatrix}$ describes
    $\Psi$ (\cref{ctds:def:imm-vector}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~9.5 (iii). -/)]
theorem isIncrMultiplier_of_cocoercive
    {β : ℝ} {Ψ : (Fin m → ℝ) → Fin m → ℝ}
    (hβ : 0 < β)
    (hΨ : ∀ y₁ y₂, β * lpNorm ℝ 2 (Ψ y₁ - Ψ y₂) ^ 2 ≤ (Ψ y₁ - Ψ y₂) ⬝ᵥ (y₁ - y₂)) :
    IsIncrMultiplier (fromBlocks 0 ((2 * β)⁻¹ • 1) ((2 * β)⁻¹ • 1) (-1)) Ψ := by
  refine ⟨IsSymm.fromBlocks (by simp [IsSymm]) (by rw [transpose_smul, transpose_one])
    (by simp [IsSymm]), fun y₁ y₂ ↦ ?_⟩
  -- cocoercivity: `β ΔΨᵀΔΨ ≤ ΔΨᵀΔy`
  have h := hΨ y₁ y₂
  rw [lpNorm_two_sq_eq_dotProduct] at h
  have hc : 0 < (2 * β)⁻¹ := by positivity
  have hcβ : (2 * β)⁻¹ * (2 * β) = 1 := inv_mul_cancel₀ (by positivity)
  -- symmetry of the dot product, scaled by `1/(2β)`: `(2β)⁻¹ ΔyᵀΔΨ = (2β)⁻¹ ΔΨᵀΔy`
  have hcomm : (2 * β)⁻¹ * ((y₁ - y₂) ⬝ᵥ (Ψ y₁ - Ψ y₂)) =
      (2 * β)⁻¹ * ((Ψ y₁ - Ψ y₂) ⬝ᵥ (y₁ - y₂)) := by
    rw [dotProduct_comm (y₁ - y₂) (Ψ y₁ - Ψ y₂)]
  -- positive rescaling of cocoercivity by `1/(2β)`
  have hscale : (2 * β)⁻¹ * (β * ((Ψ y₁ - Ψ y₂) ⬝ᵥ (Ψ y₁ - Ψ y₂))) ≤
      (2 * β)⁻¹ * ((Ψ y₁ - Ψ y₂) ⬝ᵥ (y₁ - y₂)) :=
    mul_le_mul_of_nonneg_left h hc.le
  -- `ΔΨᵀΔΨ = 2 · (2β)⁻¹ · β · ΔΨᵀΔΨ`
  have hq : (Ψ y₁ - Ψ y₂) ⬝ᵥ (Ψ y₁ - Ψ y₂) =
      2 * ((2 * β)⁻¹ * (β * ((Ψ y₁ - Ψ y₂) ⬝ᵥ (Ψ y₁ - Ψ y₂)))) := by
    calc (Ψ y₁ - Ψ y₂) ⬝ᵥ (Ψ y₁ - Ψ y₂)
        = ((2 * β)⁻¹ * (2 * β)) * ((Ψ y₁ - Ψ y₂) ⬝ᵥ (Ψ y₁ - Ψ y₂)) := by
          rw [hcβ, one_mul]
      _ = 2 * ((2 * β)⁻¹ * (β * ((Ψ y₁ - Ψ y₂) ⬝ᵥ (Ψ y₁ - Ψ y₂)))) := by ring
  -- the quadratic form is `(2β)⁻¹ ΔyᵀΔΨ + (2β)⁻¹ ΔΨᵀΔy - ΔΨᵀΔΨ`
  rw [dotProduct_fromBlocks_mulVec]
  simp only [smul_mulVec, one_mulVec, zero_mulVec, neg_mulVec, dotProduct_smul,
    dotProduct_zero, dotProduct_neg, smul_eq_mul]
  linarith

/-- An incrementally passive map is described by `[0, Iₘ; Iₘ, 0]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 9.5(iii). -/
@[blueprint "ctds:lemma:imm-catalog:iii-passive"
  (title := "Multiplier of an incrementally passive map")
  (latexEnv := "lemma")
  (statement := /-- If $\Psi : \mathbb{R}^m \to \mathbb{R}^m$ is incrementally passive, that is,
    $\bigl(\Psi(y_1) - \Psi(y_2)\bigr)^\top (y_1 - y_2) \ge 0$ for all
    $y_1, y_2 \in \mathbb{R}^m$, then $\begin{bmatrix} 0 & I_m \\ I_m & 0 \end{bmatrix}$
    describes $\Psi$ (\cref{ctds:def:imm-vector}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~9.5 (iii). -/)]
theorem isIncrMultiplier_of_incrPassive
    {Ψ : (Fin m → ℝ) → Fin m → ℝ}
    (hΨ : ∀ y₁ y₂, 0 ≤ (Ψ y₁ - Ψ y₂) ⬝ᵥ (y₁ - y₂)) :
    IsIncrMultiplier (fromBlocks 0 1 1 0) Ψ := by
  refine ⟨IsSymm.fromBlocks (by simp [IsSymm]) (by simp) (by simp [IsSymm]), fun y₁ y₂ ↦ ?_⟩
  -- incremental passivity: `ΔΨᵀ Δy ≥ 0`
  have h := hΨ y₁ y₂
  have hcomm : (y₁ - y₂) ⬝ᵥ (Ψ y₁ - Ψ y₂) = (Ψ y₁ - Ψ y₂) ⬝ᵥ (y₁ - y₂) :=
    dotProduct_comm _ _
  -- the quadratic form of `[0, I; I, 0]` at `[Δy; ΔΨ]` is `Δyᵀ ΔΨ + ΔΨᵀ Δy = 2 ΔΨᵀ Δy`
  rw [dotProduct_fromBlocks_mulVec]
  simp only [one_mulVec, zero_mulVec, dotProduct_zero, add_zero, zero_add]
  linarith

/-- If each component `ψᵢ` is `(σ₁, σ₂)` slope-restricted, then for each diagonal
`Λ = diag(d) ⪰ 0` the elementwise map is described by
`[-σ₁σ₂ Λ, (σ₁+σ₂)/2 Λ; (σ₁+σ₂)/2 Λ, -Λ]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 9.7(i). -/
@[blueprint "ctds:lemma:imm-elementwise:i"
  (title := "Multipliers of elementwise slope-restricted maps")
  (latexEnv := "lemma")
  (statement := /-- Let $\sigma_1, \sigma_2 \in \mathbb{R}$ and let each $\psi_i : \mathbb{R} \to
    \mathbb{R}$, $i \in \{1, \dots, m\}$, be $(\sigma_1, \sigma_2)$ slope-restricted
    (\cref{ctds:eq:Corless-slope-restricted:increment}).  For every diagonal matrix $\Lambda =
    \operatorname{diag}(d) \succeq 0$, the matrix
    \[ \begin{bmatrix} -\sigma_1 \sigma_2 \Lambda & \frac{\sigma_1 + \sigma_2}{2} \Lambda \\
      \frac{\sigma_1 + \sigma_2}{2} \Lambda & -\Lambda \end{bmatrix} \]
    describes the elementwise map $y \mapsto \bigl(\psi_1(y_1), \dots, \psi_m(y_m)\bigr)$
    (\cref{ctds:def:imm-vector}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~9.7 (i). -/)]
theorem isIncrMultiplier_elementwise_slopeRestricted
    {σ₁ σ₂ : ℝ} {ψ : Fin m → ℝ → ℝ} {d : Fin m → ℝ}
    (hψ : ∀ i, SlopeRestricted σ₁ σ₂ (ψ i))
    (hd : ∀ i, 0 ≤ d i) :
    IsIncrMultiplier
      (fromBlocks (-(σ₁ * σ₂) • diagonal d) (((σ₁ + σ₂) / 2) • diagonal d)
        (((σ₁ + σ₂) / 2) • diagonal d) (-diagonal d))
      (fun y i ↦ ψ i (y i)) := by
  -- the bilinear form of a diagonal matrix is a weighted sum
  have hdiag : ∀ a b : Fin m → ℝ, a ⬝ᵥ (diagonal d *ᵥ b) = ∑ i, d i * (a i * b i) := by
    intro a b
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  -- the block quadratic form is `∑ᵢ dᵢ [aᵢ; bᵢ]ᵀ M_{σ₁,σ₂} [aᵢ; bᵢ]`
  have key : ∀ a b : Fin m → ℝ,
      Sum.elim a b ⬝ᵥ
        ((fromBlocks (-(σ₁ * σ₂) • diagonal d) (((σ₁ + σ₂) / 2) • diagonal d)
          (((σ₁ + σ₂) / 2) • diagonal d) (-diagonal d) :
            Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ Sum.elim a b) =
        ∑ i, d i * (-(σ₁ * σ₂) * a i ^ 2 + 2 * ((σ₁ + σ₂) / 2) * a i * b i +
          -1 * b i ^ 2) := by
    intro a b
    rw [dotProduct_fromBlocks_mulVec]
    simp only [smul_mulVec, neg_mulVec, dotProduct_smul, dotProduct_neg, smul_eq_mul, hdiag,
      Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  refine ⟨IsSymm.fromBlocks (by simp [IsSymm]) (by simp) (by simp [IsSymm]), fun y₁ y₂ ↦ ?_⟩
  rw [key]
  -- each summand is `dᵢ ≥ 0` times the scalar multiplier inequality for `ψᵢ`
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i) ?_
  have hM := isScalarIncrMultiplier_slopeMultiplier (hψ i)
  rw [slopeMultiplier, isScalarIncrMultiplier_iff_quadratic] at hM
  simpa only [Pi.sub_apply] using hM (y₁ i) (y₂ i)

/-- If each component `ψᵢ` is `1`-Lipschitz, then for each diagonal `Λ = diag(d) ⪰ 0` the
elementwise map is described by `diag(Λ, -Λ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 9.7(ii). -/
@[blueprint "ctds:lemma:imm-elementwise:ii"
  (title := "Multipliers of elementwise 1-Lipschitz maps")
  (latexEnv := "lemma")
  (statement := /-- Let each $\psi_i : \mathbb{R} \to \mathbb{R}$, $i \in \{1, \dots, m\}$, be
    $1$-Lipschitz. For every diagonal matrix $\Lambda = \operatorname{diag}(d) \succeq 0$, the
    matrix $\begin{bmatrix} \Lambda & 0 \\ 0 & -\Lambda \end{bmatrix}$ describes the elementwise map
    $y \mapsto \bigl(\psi_1(y_1), \dots, \psi_m(y_m)\bigr)$ (\cref{ctds:def:imm-vector}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~9.7 (ii). -/)]
theorem isIncrMultiplier_elementwise_lipschitz
    {ψ : Fin m → ℝ → ℝ} {d : Fin m → ℝ}
    (hψ : ∀ i, LipschitzWith 1 (ψ i))
    (hd : ∀ i, 0 ≤ d i) :
    IsIncrMultiplier (fromBlocks (diagonal d) 0 0 (-diagonal d)) (fun y i ↦ ψ i (y i)) := by
  refine ⟨IsSymm.fromBlocks (by simp [IsSymm]) (by simp) (by simp [IsSymm]), fun y₁ y₂ ↦ ?_⟩
  -- the quadratic form of a diagonal matrix: `aᵀ Λ a = ∑ᵢ dᵢ aᵢ²`
  have hdiag : ∀ a : Fin m → ℝ, a ⬝ᵥ (diagonal d *ᵥ a) = ∑ i, d i * a i ^ 2 := by
    intro a
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  -- if `bᵢ² ≤ aᵢ²` for each `i`, then multiplying by `dᵢ ≥ 0` and summing gives
  -- `[a; b]ᵀ diag(Λ, -Λ) [a; b] = ∑ᵢ dᵢ aᵢ² - ∑ᵢ dᵢ bᵢ² ≥ 0`
  have hform : ∀ a b : Fin m → ℝ, (∀ i, b i ^ 2 ≤ a i ^ 2) →
      0 ≤ Sum.elim a b ⬝ᵥ
        (fromBlocks (diagonal d) (0 : Matrix (Fin m) (Fin m) ℝ)
          (0 : Matrix (Fin m) (Fin m) ℝ) (-diagonal d) *ᵥ Sum.elim a b) := by
    intro a b hab
    have hsum : ∑ i, d i * b i ^ 2 ≤ ∑ i, d i * a i ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hab i) (hd i)
    rw [dotProduct_fromBlocks_mulVec]
    simp only [zero_mulVec, neg_mulVec, dotProduct_zero, dotProduct_neg, add_zero, hdiag]
    linarith
  -- each component is `1`-Lipschitz, so `ΔΨᵢ² ≤ Δyᵢ²`
  refine hform _ _ fun i ↦ ?_
  change (ψ i (y₁ i) - ψ i (y₂ i)) ^ 2 ≤ (y₁ i - y₂ i) ^ 2
  have h := (hψ i).dist_le_mul (y₁ i) (y₂ i)
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h
  exact sq_le_sq.2 h

/-- If each component `ψᵢ` is `1`-Lipschitz and weakly increasing, then for each diagonal
`Λ = diag(d) ⪰ 0` the elementwise map is described by `[0, Λ; Λ, -2Λ]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 9.7(iii). -/
@[blueprint "ctds:lemma:imm-elementwise:iii"
  (title := "Multipliers of elementwise 1-Lipschitz weakly increasing maps")
  (latexEnv := "lemma")
  (statement := /-- Let each $\psi_i : \mathbb{R} \to \mathbb{R}$, $i \in \{1, \dots, m\}$, be
    $1$-Lipschitz and weakly increasing.  For every diagonal matrix $\Lambda =
    \operatorname{diag}(d) \succeq 0$, the matrix $\begin{bmatrix} 0 & \Lambda \\ \Lambda &
    -2\Lambda \end{bmatrix}$ describes the elementwise map $y \mapsto \bigl(\psi_1(y_1), \dots,
    \psi_m(y_m)\bigr)$ (\cref{ctds:def:imm-vector}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~9.7 (iii). -/)]
theorem isIncrMultiplier_elementwise_lipschitz_monotone
    {ψ : Fin m → ℝ → ℝ} {d : Fin m → ℝ}
    (hψ : ∀ i, LipschitzWith 1 (ψ i))
    (hψ' : ∀ i, Monotone (ψ i))
    (hd : ∀ i, 0 ≤ d i) :
    IsIncrMultiplier
      (fromBlocks 0 (diagonal d) (diagonal d) ((-2 : ℝ) • diagonal d))
      (fun y i ↦ ψ i (y i)) := by
  -- Scalar fact: a `1`-Lipschitz weakly increasing function satisfies `Δψ² ≤ Δy Δψ`.
  have hsc : ∀ (i : Fin m) (s t : ℝ), (ψ i s - ψ i t) ^ 2 ≤ (s - t) * (ψ i s - ψ i t) := by
    intro i s t
    have h := (hψ i).dist_le_mul s t
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h
    rcases le_total s t with hst | hst
    · rw [abs_of_nonpos (sub_nonpos.2 hst)] at h
      nlinarith [mul_nonneg (sub_nonneg.2 (hψ' i hst)) (sub_nonneg.2 (abs_le.1 h).1)]
    · rw [abs_of_nonneg (sub_nonneg.2 hst)] at h
      nlinarith [mul_nonneg (sub_nonneg.2 (hψ' i hst)) (sub_nonneg.2 (abs_le.1 h).2)]
  -- Weighted sum: if `bᵢ² ≤ aᵢ bᵢ` for all `i`, the quadratic form
  -- `2 aᵀ Λ b - 2 bᵀ Λ b` is nonnegative.
  have key : ∀ a b : Fin m → ℝ, (∀ i, b i ^ 2 ≤ a i * b i) →
      0 ≤ Sum.elim a b ⬝ᵥ
        (fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) (diagonal d) (diagonal d)
          ((-2 : ℝ) • diagonal d) *ᵥ Sum.elim a b) := by
    intro a b hab
    have h₁ : b ⬝ᵥ (diagonal d *ᵥ b) ≤ a ⬝ᵥ (diagonal d *ᵥ b) := by
      simp only [dotProduct, mulVec_diagonal]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      nlinarith [mul_nonneg (hd i) (sub_nonneg.2 (hab i))]
    have h₂ : b ⬝ᵥ (diagonal d *ᵥ a) = a ⬝ᵥ (diagonal d *ᵥ b) := by
      simp only [dotProduct, mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [dotProduct_fromBlocks_mulVec]
    simp only [zero_mulVec, dotProduct_zero, smul_mulVec, dotProduct_smul, smul_eq_mul,
      zero_add]
    linarith
  refine ⟨IsSymm.fromBlocks (by simp [IsSymm]) (by simp) (by simp [IsSymm]), fun y₁ y₂ ↦ ?_⟩
  refine key _ _ fun i ↦ ?_
  exact hsc i (y₁ i) (y₂ i)

/-- An incrementally sector-bounded map is described by `M_{S₁,S₂,Γ}`.  Only the symmetry of
the weight `Γ` is used.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 9.8. -/
@[blueprint "ctds:lemma:imm-sector"
  (title := "Multiplier of an incrementally sector-bounded map")
  (latexEnv := "lemma")
  (statement := /-- Let $S_1, S_2 \in \mathbb{R}^{q \times m}$ and let
    $\Gamma \in \mathbb{R}^{q \times q}$ be symmetric.  If $\Psi : \mathbb{R}^m \to \mathbb{R}^q$
    is incrementally sector bounded within $[S_1, S_2]$ with weight $\Gamma$
    (\cref{ctds:eq:sector-bounded}), then
    $M_{S_1,S_2,\Gamma}$ (\cref{ctds:eq:M-sector}) describes $\Psi$
    (\cref{ctds:def:imm-vector}).  Only the symmetry of $\Gamma$ is used.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~9.8. -/)]
theorem isIncrMultiplier_sectorMultiplier
    {S₁ S₂ : Matrix (Fin q) (Fin m) ℝ} {Γ : Matrix (Fin q) (Fin q) ℝ} {Ψ : (Fin m → ℝ) → Fin q → ℝ}
    (hΓ : Γ.IsSymm)
    (hΨ : IncrSectorBounded S₁ S₂ Γ Ψ) :
    IsIncrMultiplier (sectorMultiplier S₁ S₂ Γ) Ψ := by
  have hΓ' : Γᵀ = Γ := hΓ
  -- the bilinear form of `Γ` is symmetric
  have hsym : ∀ v w : Fin q → ℝ, v ⬝ᵥ (Γ *ᵥ w) = w ⬝ᵥ (Γ *ᵥ v) := by
    intro v w
    calc v ⬝ᵥ (Γ *ᵥ w) = (v ᵥ* Γ) ⬝ᵥ w := dotProduct_mulVec v Γ w
      _ = (Γᵀ *ᵥ v) ⬝ᵥ w := by rw [mulVec_transpose]
      _ = (Γ *ᵥ v) ⬝ᵥ w := by rw [hΓ']
      _ = w ⬝ᵥ (Γ *ᵥ v) := dotProduct_comm _ _
  -- moving a transpose across the dot product
  have htr : ∀ (X : Matrix (Fin q) (Fin m) ℝ) (v : Fin m → ℝ) (w : Fin q → ℝ),
      v ⬝ᵥ (Xᵀ *ᵥ w) = (X *ᵥ v) ⬝ᵥ w := by
    intro X v w
    rw [dotProduct_mulVec, vecMul_transpose]
  have hquad : ∀ (X Y : Matrix (Fin q) (Fin m) ℝ) (v w : Fin m → ℝ),
      v ⬝ᵥ ((Xᵀ * Γ * Y) *ᵥ w) = (X *ᵥ v) ⬝ᵥ (Γ *ᵥ (Y *ᵥ w)) := by
    intro X Y v w
    calc v ⬝ᵥ ((Xᵀ * Γ * Y) *ᵥ w) = v ⬝ᵥ (Xᵀ *ᵥ (Γ *ᵥ (Y *ᵥ w))) := by
          rw [mulVec_mulVec, mulVec_mulVec]
      _ = (X *ᵥ v) ⬝ᵥ (Γ *ᵥ (Y *ᵥ w)) := htr X v _
  -- the quadratic form of `M_{S₁,S₂,Γ}` is `-2` times the sector form
  have key : ∀ (a : Fin m → ℝ) (b : Fin q → ℝ),
      a ⬝ᵥ ((-(S₁ᵀ * Γ * S₂) - S₂ᵀ * Γ * S₁) *ᵥ a) + a ⬝ᵥ (((S₁ + S₂)ᵀ * Γ) *ᵥ b)
          + b ⬝ᵥ ((Γ * (S₁ + S₂)) *ᵥ a) + b ⬝ᵥ (((-2 : ℝ) • Γ) *ᵥ b)
        = -2 * ((b - S₁ *ᵥ a) ⬝ᵥ (Γ *ᵥ (b - S₂ *ᵥ a))) := by
    intro a b
    have t1 : a ⬝ᵥ ((-(S₁ᵀ * Γ * S₂) - S₂ᵀ * Γ * S₁) *ᵥ a) =
        -2 * ((S₁ *ᵥ a) ⬝ᵥ (Γ *ᵥ (S₂ *ᵥ a))) := by
      rw [sub_mulVec, neg_mulVec, dotProduct_sub, dotProduct_neg, hquad, hquad,
        hsym (S₂ *ᵥ a) (S₁ *ᵥ a)]
      ring
    have t2 : a ⬝ᵥ (((S₁ + S₂)ᵀ * Γ) *ᵥ b) =
        (S₁ *ᵥ a) ⬝ᵥ (Γ *ᵥ b) + (S₂ *ᵥ a) ⬝ᵥ (Γ *ᵥ b) := by
      rw [← mulVec_mulVec, htr, add_mulVec, add_dotProduct]
    have t3 : b ⬝ᵥ ((Γ * (S₁ + S₂)) *ᵥ a) =
        b ⬝ᵥ (Γ *ᵥ (S₁ *ᵥ a)) + b ⬝ᵥ (Γ *ᵥ (S₂ *ᵥ a)) := by
      rw [← mulVec_mulVec, add_mulVec, mulVec_add, dotProduct_add]
    have t4 : b ⬝ᵥ (((-2 : ℝ) • Γ) *ᵥ b) = -2 * (b ⬝ᵥ (Γ *ᵥ b)) := by
      simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
    have t5 : (b - S₁ *ᵥ a) ⬝ᵥ (Γ *ᵥ (b - S₂ *ᵥ a)) =
        b ⬝ᵥ (Γ *ᵥ b) - b ⬝ᵥ (Γ *ᵥ (S₂ *ᵥ a))
          - ((S₁ *ᵥ a) ⬝ᵥ (Γ *ᵥ b) - (S₁ *ᵥ a) ⬝ᵥ (Γ *ᵥ (S₂ *ᵥ a))) := by
      rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    rw [t1, t2, t3, t4, t5, hsym (S₁ *ᵥ a) b, hsym (S₂ *ᵥ a) b]
    ring
  -- symmetry of the blocks
  have hA : (-(S₁ᵀ * Γ * S₂) - S₂ᵀ * Γ * S₁).IsSymm := by
    change (-(S₁ᵀ * Γ * S₂) - S₂ᵀ * Γ * S₁)ᵀ = -(S₁ᵀ * Γ * S₂) - S₂ᵀ * Γ * S₁
    simp only [transpose_sub, transpose_neg, transpose_mul, transpose_transpose, hΓ',
      Matrix.mul_assoc]
    abel
  have hB : ((S₁ + S₂)ᵀ * Γ)ᵀ = Γ * (S₁ + S₂) := by
    rw [transpose_mul, transpose_transpose, hΓ']
  have hD : ((-2 : ℝ) • Γ).IsSymm := by
    change ((-2 : ℝ) • Γ)ᵀ = (-2 : ℝ) • Γ
    rw [transpose_smul, hΓ']
  unfold sectorMultiplier
  refine ⟨IsSymm.fromBlocks hA hB hD, fun y₁ y₂ ↦ ?_⟩
  have h := hΨ y₁ y₂
  rw [dotProduct_fromBlocks_mulVec, key (y₁ - y₂) (Ψ y₁ - Ψ y₂)]
  linarith

/-- The zero map is described by `M` if and only if `M` is symmetric and its upper-left
block `M₁₁` is positive semidefinite.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 9.16(i). -/
@[blueprint "ctds:rem:M11-sign:zero-map"
  (title := "Multipliers of the zero map")
  (statement := /-- A matrix $M = \begin{bmatrix} M_{11} & M_{12} \\ M_{21} & M_{22} \end{bmatrix}
    \in \mathbb{R}^{(m+q) \times (m+q)}$, with $M_{11} \in \mathbb{R}^{m \times m}$, describes the
    zero map $\mathbb{R}^m \to \mathbb{R}^q$ (\cref{ctds:def:imm-vector}) if and only if $M$ is
    symmetric and $M_{11} \succeq 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~9.16 (i). -/)]
theorem isIncrMultiplier_zero_iff
    {M : Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ} :
    IsIncrMultiplier M (fun _ ↦ 0) ↔ M.IsSymm ∧ M.toBlocks₁₁.PosSemidef := by
  constructor
  · -- the zero map has `ΔΨ = 0`, so the multiplier inequality at `y₁ = a`, `y₂ = 0`
    -- is `aᵀ M₁₁ a ≥ 0`
    rintro ⟨hM, h⟩
    refine ⟨hM, PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_of_isSymm (isSymm_toBlocks₁₁ hM)) fun a ↦ ?_⟩
    have ha := h a 0
    simp only [sub_zero] at ha
    rwa [star_trivial, ← dotProduct_mulVec_sumElim_zero]
  · -- conversely, the multiplier form at `[Δy; 0]` is `Δyᵀ M₁₁ Δy ≥ 0`
    rintro ⟨hM, hpsd⟩
    refine ⟨hM, fun y₁ y₂ ↦ ?_⟩
    have h := hpsd.dotProduct_mulVec_nonneg (y₁ - y₂)
    rw [star_trivial, ← dotProduct_mulVec_sumElim_zero] at h
    simpa only [sub_zero] using h

/-- Weighted cocoercivity `ΔΨᵀ Γ ΔΨ ≤ ΔΨᵀ Δy`, with `Γ` symmetric, is described by the
multiplier `[0, Iₘ; Iₘ, -2Γ]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 9.24. -/
@[blueprint "ctds:rem:weighted-cocoercivity:multiplier"
  (title := "Multiplier of a weighted cocoercive map")
  (statement := /-- Let $\Gamma \in \mathbb{R}^{m \times m}$ be symmetric.  If
    $\Psi : \mathbb{R}^m \to \mathbb{R}^m$ satisfies
    \[ \Delta\Psi^\top \Gamma\, \Delta\Psi \le \Delta\Psi^\top \Delta y
      \qquad \text{for all } y_1, y_2 \in \mathbb{R}^m, \]
    where $\Delta y = y_1 - y_2$ and $\Delta\Psi = \Psi(y_1) - \Psi(y_2)$, then
    $\begin{bmatrix} 0 & I_m \\ I_m & -2\Gamma \end{bmatrix}$ describes $\Psi$
    (\cref{ctds:def:imm-vector}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Remark~9.24. -/)]
theorem isIncrMultiplier_of_weightedCocoercive
    {Γ : Matrix (Fin m) (Fin m) ℝ} {Ψ : (Fin m → ℝ) → Fin m → ℝ}
    (hΓ : Γ.IsSymm)
    (hΨ : ∀ y₁ y₂, (Ψ y₁ - Ψ y₂) ⬝ᵥ (Γ *ᵥ (Ψ y₁ - Ψ y₂)) ≤ (Ψ y₁ - Ψ y₂) ⬝ᵥ (y₁ - y₂)) :
    IsIncrMultiplier (fromBlocks 0 1 1 ((-2 : ℝ) • Γ)) Ψ := by
  refine ⟨IsSymm.fromBlocks (by simp [IsSymm]) (by simp) (hΓ.smul (-2 : ℝ)), fun y₁ y₂ ↦ ?_⟩
  -- the form of `[0, I; I, -2Γ]` at `[Δy; ΔΨ]` is `2 (ΔΨᵀ Δy - ΔΨᵀ Γ ΔΨ)`
  rw [dotProduct_fromBlocks_mulVec]
  simp only [one_mulVec, zero_mulVec, dotProduct_zero, smul_mulVec, dotProduct_smul, smul_eq_mul,
    zero_add]
  linarith [hΨ y₁ y₂, dotProduct_comm (y₁ - y₂) (Ψ y₁ - Ψ y₂)]

/-- The gradient of a `ν`-strongly convex, `ℓ`-smooth function on `ℝⁿ`, `ν < ℓ`, is
described by the multiplier `[-2νℓ Iₙ, (ℓ + ν) Iₙ; (ℓ + ν) Iₙ, -2 Iₙ]`.  The book's
hypothesis `ν > 0` is not needed.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 9.25. -/
@[blueprint "ctds:lemma:imm-strongly-convex"
  (title := "Multiplier of the gradient of a strongly convex smooth function")
  (latexEnv := "lemma")
  (statement := /-- Let $\nu < \ell$ and let $\mathcal{E} : \mathbb{R}^n \to \mathbb{R}$, with
    $\mathbb{R}^n$ the Euclidean space, be $\nu$-strongly convex with gradient $\nabla
    \mathcal{E}(x)$ at every $x$ and $\|\nabla \mathcal{E}(x) - \nabla \mathcal{E}(y)\|_2 \le \ell
    \|x - y\|_2$ for all $x, y \in \mathbb{R}^n$.  Then
    \[ \begin{bmatrix} -2 \nu \ell I_n & (\ell + \nu) I_n \\ (\ell + \nu) I_n & -2 I_n
      \end{bmatrix} \]
    describes $\nabla \mathcal{E}$ (\cref{ctds:def:imm-vector}).  The book's hypothesis
    $\nu > 0$ is not needed.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~9.25. -/)]
theorem isIncrMultiplier_of_stronglyConvex_smooth
    {E : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ν ℓ : ℝ}
    (hνℓ : ν < ℓ)
    (hE : StrongConvexOn Set.univ ν E)
    (hg : ∀ x, HasGradientAt E (g x) x)
    (hℓ : ∀ x y, ‖g x - g y‖ ≤ ℓ * ‖x - y‖) :
    IsIncrMultiplier
      (fromBlocks ((-2 * ν * ℓ) • 1) ((ℓ + ν) • 1) ((ℓ + ν) • 1) ((-2 : ℝ) • 1))
      (fun y ↦ WithLp.ofLp (g (WithLp.toLp 2 y))) := by
  -- the inner product of `EuclideanSpace` is the dot product of the coordinate vectors
  have hinner : ∀ a b : EuclideanSpace ℝ (Fin n),
      inner ℝ a b = WithLp.ofLp a ⬝ᵥ WithLp.ofLp b := by
    intro a b
    simp [PiLp.inner_apply, RCLike.inner_apply, dotProduct, mul_comm]
  -- the squared norm of `EuclideanSpace` is the dot product of the coordinate vector with itself
  have hnorm : ∀ a : EuclideanSpace ℝ (Fin n),
      ‖a‖ ^ 2 = WithLp.ofLp a ⬝ᵥ WithLp.ofLp a :=
    fun a ↦ lpNorm_two_sq_eq_dotProduct (WithLp.ofLp a)
  -- with `a = ΔΨ` and `b = Δy`: twice the interpolation inequality
  -- `aᵀa + νℓ bᵀb ≤ (ν + ℓ) aᵀb` is the multiplier inequality
  -- `-2νℓ bᵀb + 2(ℓ + ν) aᵀb - 2 aᵀa ≥ 0`
  have key : ∀ a b : Fin n → ℝ,
      a ⬝ᵥ a + ν * ℓ * (b ⬝ᵥ b) ≤ (ν + ℓ) * (a ⬝ᵥ b) →
      0 ≤ Sum.elim b a ⬝ᵥ
        ((fromBlocks ((-2 * ν * ℓ) • 1) ((ℓ + ν) • 1) ((ℓ + ν) • 1) ((-2 : ℝ) • 1) :
          Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) *ᵥ Sum.elim b a) := by
    intro a b hab
    rw [dotProduct_fromBlocks_mulVec]
    simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm b a]
    linarith
  refine ⟨IsSymm.fromBlocks (by simp [IsSymm]) (by rw [transpose_smul, transpose_one])
    (by simp [IsSymm]), fun y₁ y₂ ↦ ?_⟩
  refine key _ _ ?_
  -- the interpolation inequality of Remark 8.3 at `x = y₁`, `y = y₂`, in coordinates
  obtain rfl : g = gradient E := funext fun x ↦ ((hg x).gradient).symm
  have h := hE.interpolation_inequality hνℓ (fun x ↦ (hg x).differentiableAt) hℓ
    (WithLp.toLp 2 y₁) (WithLp.toLp 2 y₂)
  rw [hnorm, hnorm, hinner] at h
  exact h

end Lure
