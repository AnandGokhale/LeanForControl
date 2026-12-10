/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import ControlLib.Contraction.Lure.Defs
public import ControlLib.Contraction.Systems.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import ControlLib.Contraction.Systems.ContractionBound
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Incremental multiplier certificates for Lur'e systems

The increments of an implicit Lur'e loop, the absolute contractivity theorem in continuous and
discrete time (sufficiency), the storage-function dissipation inequality, the blocks of the
absolute contractivity LMI, and the time-varying systems and metrics.  The main theorems bound
the one-sided Lipschitz constant (continuous time) and the Lipschitz constant (discrete time) of
the vector field `L.vectorField u` in the weighted Euclidean norm `‖·‖_{2,P^{1/2}}`.  The last
section restates them for `ContinuousSystem` and `DiscreteSystem`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2),
Lemma 9.14, Theorem 9.15(i), Remark 9.16, Corollary 9.19, Remark 9.20, Lemma 9.21.
-/

@[expose] public section

open Matrix
open scoped NNReal
open VectorNorm (weightedEuclidean)

namespace Lure

variable {m n p q : ℕ}

open ImplicitSystem

/-- The increments of the loop satisfy `[Δy; Δu] = T [Δx; Δu]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 9.14. -/
@[blueprint "ctds:lemma:Lure-increments:T"
  (title := "Loop increments through the output-input matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $(A, B, C, D)$ be an implicit Lur'e system
    (\cref{def:lure-implicitSystem}), let $x_1, x_2 \in \mathbb{R}^n$ and
    $u_1, u_2 \in \mathbb{R}^q$, and let $y_i = C x_i + D u_i$.  Then
    \[ \begin{bmatrix} y_1 - y_2 \\ u_1 - u_2 \end{bmatrix}
      = T \begin{bmatrix} x_1 - x_2 \\ u_1 - u_2 \end{bmatrix}, \]
    with the output-input matrix $T$ (\cref{ctds:eq:Lure-T}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~9.14. -/)]
theorem loop_increments_eq (L : ImplicitSystem n m q) (x₁ x₂ : Fin n → ℝ) (u₁ u₂ : Fin q → ℝ) :
    Sum.elim (L.C *ᵥ x₁ + L.D *ᵥ u₁ - (L.C *ᵥ x₂ + L.D *ᵥ u₂)) (u₁ - u₂) =
      L.outputInputMatrix *ᵥ Sum.elim (x₁ - x₂) (u₁ - u₂) := by
  -- `T [Δx; Δu] = [CΔx + DΔu; Δu]`, and `Δy = CΔx + DΔu`
  rw [outputInputMatrix_mulVec, mulVec_add_mulVec_sub]

/-- Along any feedback of the loop, the multiplier inequality of `M` holds in the state
increments: `[Δx; Δu]ᵀ Tᵀ M T [Δx; Δu] ≥ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 9.14. -/
@[blueprint "ctds:lemma:Lure-increments:multiplier"
  (title := "Multiplier inequality along the loop")
  (latexEnv := "lemma")
  (statement := /-- Let $(A, B, C, D)$ be an implicit Lur'e system
    (\cref{def:lure-implicitSystem}), let $M \in \mathbb{R}^{(m+q) \times (m+q)}$ describe
    $\Psi : \mathbb{R}^m \to \mathbb{R}^q$ (\cref{ctds:def:imm-vector}), and let $u$ be a feedback
    for $\Psi$ (\cref{def:lure-implicitSystem-isFeedback}).  For all
    $x_1, x_2 \in \mathbb{R}^n$, with $\Delta x = x_1 - x_2$ and $\Delta u = u(x_1) - u(x_2)$,
    \[ \begin{bmatrix} \Delta x \\ \Delta u \end{bmatrix}^\top T^\top M T
      \begin{bmatrix} \Delta x \\ \Delta u \end{bmatrix} \ge 0, \]
    with the output-input matrix $T$ (\cref{ctds:eq:Lure-T}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~9.14. -/)]
theorem loop_increments_multiplier_nonneg
    {L : ImplicitSystem n m q} {Ψ : (Fin m → ℝ) → Fin q → ℝ} {u : (Fin n → ℝ) → Fin q → ℝ}
    {M : Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ}
    (hM : IsIncrMultiplier M Ψ)
    (hu : L.IsFeedback Ψ u)
    (x₁ x₂ : Fin n → ℝ) :
    0 ≤ Sum.elim (x₁ - x₂) (u x₁ - u x₂) ⬝ᵥ
      ((L.outputInputMatrixᵀ * M * L.outputInputMatrix) *ᵥ Sum.elim (x₁ - x₂) (u x₁ - u x₂)) := by
  -- the multiplier inequality of `M` at `yᵢ = C xᵢ + D u(xᵢ)`
  have h := hM.2 (L.C *ᵥ x₁ + L.D *ᵥ u x₁) (L.C *ᵥ x₂ + L.D *ᵥ u x₂)
  -- `u(xᵢ) = Ψ(yᵢ)`, so `ΔΨ = Δu`, and `[Δy; Δu] = T [Δx; Δu]`
  rw [← hu x₁, ← hu x₂, loop_increments_eq] at h
  rwa [dotProduct_transpose_mul_mul_mulVec]

/-- Along any feedback of the loop, a nonnegative combination of the multiplier forms is
nonnegative: `[Δx; Δu]ᵀ (∑ⱼ λⱼ Tᵀ Mⱼ T) [Δx; Δu] ≥ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), proof of
Theorem 9.15(i). -/
@[blueprint "ctds:lemma:Lure-increments:weighted"
  (title := "Weighted multiplier inequality along the loop")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:lemma:Lure-increments:multiplier}, let
    $M_1, \dots, M_p$ each describe $\Psi$ (\cref{ctds:def:imm-vector}) and let
    $\lambda_1, \dots, \lambda_p \ge 0$.  For all $x_1, x_2 \in \mathbb{R}^n$, with
    $\Delta x = x_1 - x_2$ and $\Delta u = u(x_1) - u(x_2)$, the multiplier term
    (\cref{def:lure-implicitSystem-multiplierMatrix}) satisfies
    \[ \begin{bmatrix} \Delta x \\ \Delta u \end{bmatrix}^\top
      \Bigl(\sum_{j=1}^p \lambda_j T^\top M_j T\Bigr)
      \begin{bmatrix} \Delta x \\ \Delta u \end{bmatrix} \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    proof of Theorem~9.15 (i). -/)]
theorem loop_increments_weighted_multiplier_nonneg
    {L : ImplicitSystem n m q} {Ψ : (Fin m → ℝ) → Fin q → ℝ} {u : (Fin n → ℝ) → Fin q → ℝ}
    {M : Fin p → Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ} {lam : Fin p → ℝ}
    (hlam : ∀ j, 0 ≤ lam j)
    (hΨ : ∀ j, IsIncrMultiplier (M j) Ψ)
    (hu : L.IsFeedback Ψ u)
    (x₁ x₂ : Fin n → ℝ) :
    0 ≤ Sum.elim (x₁ - x₂) (u x₁ - u x₂) ⬝ᵥ
      (L.multiplierMatrix M lam *ᵥ Sum.elim (x₁ - x₂) (u x₁ - u x₂)) := by
  -- a sum of nonnegative multiples of nonnegative forms
  rw [multiplierMatrix, sum_mulVec, dotProduct_sum]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg (hlam j) (loop_increments_multiplier_nonneg (hΨ j) hu x₁ x₂)

/-- At a stacked vector `z`, a continuous-time certificate bounds the contraction form by minus
the multiplier form. -/
private theorem ImplicitSystem.IsCTCertificate.form_le {L : ImplicitSystem n m q}
    {P : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    {M : Fin p → Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ} {lam : Fin p → ℝ}
    (hLMI : L.IsCTCertificate P c M lam) (z : Fin n ⊕ Fin q → ℝ) :
    z ⬝ᵥ (ctContractionMatrix L.A P L.B c *ᵥ z) ≤ -(z ⬝ᵥ (L.multiplierMatrix M lam *ᵥ z)) := by
  have h := hLMI.dotProduct_mulVec_nonneg z
  rw [star_trivial, neg_mulVec, dotProduct_neg, add_mulVec, dotProduct_add] at h
  linarith

/-- At a stacked vector `z`, a discrete-time certificate bounds the contraction form by minus
the multiplier form. -/
private theorem ImplicitSystem.IsDTCertificate.form_le {L : ImplicitSystem n m q}
    {P : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    {M : Fin p → Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ} {lam : Fin p → ℝ}
    (hLMI : L.IsDTCertificate P ρ M lam) (z : Fin n ⊕ Fin q → ℝ) :
    z ⬝ᵥ (dtContractionMatrix L.A P L.B ρ *ᵥ z) ≤ -(z ⬝ᵥ (L.multiplierMatrix M lam *ᵥ z)) := by
  have h := hLMI.dotProduct_mulVec_nonneg z
  rw [star_trivial, neg_mulVec, dotProduct_neg, add_mulVec, dotProduct_add] at h
  linarith

/-- Theorem 9.15 (i) in increments, continuous time, for a symmetric `P`:
`(f x₁ - f x₂)ᵀ P (x₁ - x₂) ≤ -c (x₁ - x₂)ᵀ P (x₁ - x₂)` for `f = L.vectorField u`. -/
private theorem absoluteContractivity_ct_incr
    {L : ImplicitSystem n m q} {P : Matrix (Fin n) (Fin n) ℝ}
    {M : Fin p → Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ} {lam : Fin p → ℝ} {c : ℝ}
    {Ψ : (Fin m → ℝ) → Fin q → ℝ} {u : (Fin n → ℝ) → Fin q → ℝ}
    (hP : P.IsSymm)
    (hlam : ∀ j, 0 ≤ lam j)
    (hLMI : L.IsCTCertificate P c M lam)
    (hΨ : ∀ j, IsIncrMultiplier (M j) Ψ)
    (hu : L.IsFeedback Ψ u)
    (x₁ x₂ : Fin n → ℝ) :
    (L.vectorField u x₁ - L.vectorField u x₂) ⬝ᵥ (P *ᵥ (x₁ - x₂)) ≤
      -c * ((x₁ - x₂) ⬝ᵥ (P *ᵥ (x₁ - x₂))) := by
  -- the stacked increment `z = [Δx; Δu]`
  obtain ⟨z, hz⟩ : ∃ z, z = Sum.elim (x₁ - x₂) (u x₁ - u x₂) := ⟨_, rfl⟩
  calc (L.vectorField u x₁ - L.vectorField u x₂) ⬝ᵥ (P *ᵥ (x₁ - x₂))
      -- the increment `AΔx + BΔu` and the form of the contraction matrix
      = z ⬝ᵥ (ctContractionMatrix L.A P L.B c *ᵥ z) / 2 -
          c * ((x₁ - x₂) ⬝ᵥ (P *ᵥ (x₁ - x₂))) := by
        rw [L.vectorField_sub, hz, ctContractionMatrix_form hP]
        ring
    -- the certificate
    _ ≤ -(z ⬝ᵥ (L.multiplierMatrix M lam *ᵥ z)) / 2 - c * ((x₁ - x₂) ⬝ᵥ (P *ᵥ (x₁ - x₂))) := by
        gcongr
        exact hLMI.form_le z
    -- the multiplier form is nonnegative along the loop
    _ ≤ -c * ((x₁ - x₂) ⬝ᵥ (P *ᵥ (x₁ - x₂))) := by
        have hmult := loop_increments_weighted_multiplier_nonneg hlam hΨ hu x₁ x₂
        rw [← hz] at hmult
        linarith

/-- Theorem 9.15 (i) in increments, discrete time, for any `P`:
`(f x₁ - f x₂)ᵀ P (f x₁ - f x₂) ≤ ρ² (x₁ - x₂)ᵀ P (x₁ - x₂)` for `f = L.vectorField u`. -/
private theorem absoluteContractivity_dt_sq
    {L : ImplicitSystem n m q} {P : Matrix (Fin n) (Fin n) ℝ}
    {M : Fin p → Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ} {lam : Fin p → ℝ} {ρ : ℝ}
    {Ψ : (Fin m → ℝ) → Fin q → ℝ} {u : (Fin n → ℝ) → Fin q → ℝ}
    (hlam : ∀ j, 0 ≤ lam j)
    (hLMI : L.IsDTCertificate P ρ M lam)
    (hΨ : ∀ j, IsIncrMultiplier (M j) Ψ)
    (hu : L.IsFeedback Ψ u)
    (x₁ x₂ : Fin n → ℝ) :
    (L.vectorField u x₁ - L.vectorField u x₂) ⬝ᵥ
        (P *ᵥ (L.vectorField u x₁ - L.vectorField u x₂)) ≤
      ρ ^ 2 * ((x₁ - x₂) ⬝ᵥ (P *ᵥ (x₁ - x₂))) := by
  -- the stacked increment `z = [Δx; Δu]`
  obtain ⟨z, hz⟩ : ∃ z, z = Sum.elim (x₁ - x₂) (u x₁ - u x₂) := ⟨_, rfl⟩
  calc (L.vectorField u x₁ - L.vectorField u x₂) ⬝ᵥ
        (P *ᵥ (L.vectorField u x₁ - L.vectorField u x₂))
      -- the increment `AΔx + BΔu` and the form of the contraction matrix
      = z ⬝ᵥ (dtContractionMatrix L.A P L.B ρ *ᵥ z) + ρ ^ 2 * ((x₁ - x₂) ⬝ᵥ (P *ᵥ (x₁ - x₂))) := by
        rw [L.vectorField_sub, hz, dtContractionMatrix_form]
        ring
    -- the certificate
    _ ≤ -(z ⬝ᵥ (L.multiplierMatrix M lam *ᵥ z)) + ρ ^ 2 * ((x₁ - x₂) ⬝ᵥ (P *ᵥ (x₁ - x₂))) := by
        gcongr
        exact hLMI.form_le z
    -- the multiplier form is nonnegative along the loop
    _ ≤ ρ ^ 2 * ((x₁ - x₂) ⬝ᵥ (P *ᵥ (x₁ - x₂))) := by
        have hmult := loop_increments_weighted_multiplier_nonneg hlam hΨ hu x₁ x₂
        rw [← hz] at hmult
        linarith

/-- In `‖·‖_{2,P^{1/2}}`, the squared increment inequality with factor `ρ ≥ 0` is the Lipschitz
bound `‖f x₁ - f x₂‖_{2,P^{1/2}} ≤ ρ ‖x₁ - x₂‖_{2,P^{1/2}}`. -/
private theorem weightedEuclidean_le_of_sq_le {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {a b : Fin n → ℝ}
    (h : a ⬝ᵥ (P *ᵥ a) ≤ ρ ^ 2 * (b ⬝ᵥ (P *ᵥ b))) :
    weightedEuclidean hP a ≤ ρ * weightedEuclidean hP b :=
  calc weightedEuclidean hP a
      = Real.sqrt (a ⬝ᵥ (P *ᵥ a)) := VectorNorm.weightedEuclidean_apply hP a
    _ ≤ Real.sqrt (ρ ^ 2 * (b ⬝ᵥ (P *ᵥ b))) := Real.sqrt_le_sqrt h
    _ = ρ * weightedEuclidean hP b := by
        rw [Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ, VectorNorm.weightedEuclidean_apply]

/-- Continuous-time absolute contractivity: if nonnegative multiplier weights `lam j` form a
continuous-time certificate `L.IsCTCertificate P c M lam` with `P ≻ 0`, then for every
nonlinearity `Ψ` described by `M₁, …, Mₚ` and every feedback `u` for `Ψ`, the vector field
`x ↦ Ax + Bu(x)` has one-sided Lipschitz constant at most `-c` in `‖·‖_{2,P^{1/2}}`: it is
strongly infinitesimally contracting with rate `c`.  Well-posedness is not needed.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 9.15(i). -/
@[blueprint "ctds:thm:absolute-contractivity:i-ct"
  (title := "Absolute contractivity in continuous time")
  (statement := /-- Let $(A, B, C, D)$ be an implicit Lur'e system
    (\cref{def:lure-implicitSystem}), let $P \succ 0$ and $c \in \mathbb{R}$, and let
    $M_1, \dots, M_p \in \mathbb{R}^{(m+q) \times (m+q)}$ and $\lambda_1, \dots, \lambda_p \ge 0$
    form a continuous-time multiplier certificate (\cref{def:lure-implicitSystem-isCTCertificate}):
    \[ \begin{bmatrix} P A + A^\top P + 2 c P & P B \\ B^\top P & 0 \end{bmatrix}
      + \sum_{j=1}^p \lambda_j T^\top M_j T \preceq 0. \]
    Let $\Psi : \mathbb{R}^m \to \mathbb{R}^q$ be described by $M_1, \dots, M_p$
    (\cref{ctds:def:imm-vector}) and let $u$ be a feedback for $\Psi$
    (\cref{def:lure-implicitSystem-isFeedback}).  Then the vector field $f(x) = A x + B u(x)$
    (\cref{ctds:eq:vector-field:Lure-implicit}) satisfies
    \[ \operatorname{osL}_{2,P^{1/2}}(f) \le -c \]
    (\cref{def:vectorNorm-oneSidedLipschitz}, \cref{def:vectorNorm-weightedEuclidean}): it is
    strongly infinitesimally contracting with rate $c$.  Well-posedness
    (\cref{ctds:def:Lure:well-posed}) is not assumed, and any feedback $u$ is allowed.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~9.15 (i). -/)]
theorem absoluteContractivity_ct
    {L : ImplicitSystem n m q} {P : Matrix (Fin n) (Fin n) ℝ}
    {M : Fin p → Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ} {lam : Fin p → ℝ} {c : ℝ}
    {Ψ : (Fin m → ℝ) → Fin q → ℝ} {u : (Fin n → ℝ) → Fin q → ℝ}
    (hP : P.PosDef)
    (hlam : ∀ j, 0 ≤ lam j)
    (hLMI : L.IsCTCertificate P c M lam)
    (hΨ : ∀ j, IsIncrMultiplier (M j) Ψ)
    (hu : L.IsFeedback Ψ u) :
    (weightedEuclidean hP).oneSidedLipschitz Set.univ (L.vectorField u) ≤ ((-c : ℝ) : EReal) :=
  (VectorNorm.oneSidedLipschitz_weightedEuclidean_le_iff hP (-c)).2 fun x₁ _ x₂ _ ↦
    absoluteContractivity_ct_incr hP.isHermitian.isSymm hlam hLMI hΨ hu x₁ x₂

/-- Discrete-time absolute contractivity: if nonnegative multiplier weights `lam j` form a
discrete-time certificate `L.IsDTCertificate P ρ M lam` with `P ≻ 0` and `ρ ≥ 0`, then for every
nonlinearity `Ψ` described by `M₁, …, Mₚ` and every feedback `u` for `Ψ`, the map
`x ↦ Ax + Bu(x)` has Lipschitz constant at most `ρ` in `‖·‖_{2,P^{1/2}}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 9.15(i). -/
@[blueprint "ctds:thm:absolute-contractivity:i-dt"
  (title := "Absolute contractivity in discrete time")
  (statement := /-- Let $(A, B, C, D)$ be an implicit Lur'e system
    (\cref{def:lure-implicitSystem}), let $P \succ 0$ and $\rho \ge 0$, and let
    $M_1, \dots, M_p \in \mathbb{R}^{(m+q) \times (m+q)}$ and $\lambda_1, \dots, \lambda_p \ge 0$
    form a discrete-time multiplier certificate (\cref{def:lure-implicitSystem-isDTCertificate}):
    \[ \begin{bmatrix} A^\top P A - \rho^2 P & A^\top P B \\ B^\top P A & B^\top P B \end{bmatrix}
      + \sum_{j=1}^p \lambda_j T^\top M_j T \preceq 0. \]
    Let $\Psi : \mathbb{R}^m \to \mathbb{R}^q$ be described by $M_1, \dots, M_p$
    (\cref{ctds:def:imm-vector}) and let $u$ be a feedback for $\Psi$
    (\cref{def:lure-implicitSystem-isFeedback}).  Then the map $f(x) = A x + B u(x)$
    (\cref{ctds:eq:vector-field:Lure-implicit}) satisfies
    \[ \operatorname{Lip}_{2,P^{1/2}}(f) \le \rho \]
    (\cref{def:vectorNorm-lipschitzConstant}, \cref{def:vectorNorm-weightedEuclidean}): it is
    strongly contracting with factor $\rho$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~9.15 (i). -/)]
theorem absoluteContractivity_dt
    {L : ImplicitSystem n m q} {P : Matrix (Fin n) (Fin n) ℝ}
    {M : Fin p → Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ} {lam : Fin p → ℝ} {ρ : ℝ≥0}
    {Ψ : (Fin m → ℝ) → Fin q → ℝ} {u : (Fin n → ℝ) → Fin q → ℝ}
    (hP : P.PosDef)
    (hlam : ∀ j, 0 ≤ lam j)
    (hLMI : L.IsDTCertificate P ρ M lam)
    (hΨ : ∀ j, IsIncrMultiplier (M j) Ψ)
    (hu : L.IsFeedback Ψ u) :
    (weightedEuclidean hP).lipschitzConstant Set.univ (L.vectorField u) ≤ ρ :=
  (VectorNorm.lipschitzConstant_le_iff _).2 fun x₁ _ x₂ _ ↦
    weightedEuclidean_le_of_sq_le hP ρ.coe_nonneg
      (absoluteContractivity_dt_sq hlam hLMI hΨ hu x₁ x₂)

/-- Storage-function dissipation inequality: with `V(x) = ½ xᵀPx` and
`V̇(x, u) = xᵀP(Ax + Bu)`, the absolute contractivity LMI with one multiplier `M` and weight `λ`
holds if and only if `V̇(x, u) + 2cV(x) ≤ -(λ/2) [y; u]ᵀ M [y; u]` with `y = Cx + Du`, for all `x`
and `u`.  Only the symmetry of `P` and `M` is used: neither `P ≻ 0` nor `c > 0` is needed.  The
book states the case `D = 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 9.21. -/
@[blueprint "ctds:lemma:Lure-dissipation"
  (title := "The absolute contractivity LMI as a dissipation inequality")
  (latexEnv := "lemma")
  (statement := /-- Let $(A, B, C, D)$ be an implicit Lur'e system
    (\cref{def:lure-implicitSystem}), $P \in \mathbb{R}^{n \times n}$ symmetric,
    $M \in \mathbb{R}^{(m+q) \times (m+q)}$ symmetric and $c, \lambda \in \mathbb{R}$.  Let
    $V(x) = \frac{1}{2} x^\top P x$ and $\dot V(x, u) = x^\top P (A x + B u)$.  The data
    $(P, c, M, \lambda)$ form a continuous-time multiplier certificate
    (\cref{def:lure-implicitSystem-isCTCertificate}) if and only if, with $y = C x + D u$,
    \[ \dot V(x, u) + 2 c V(x) \le -\frac{\lambda}{2}
      \begin{bmatrix} y \\ u \end{bmatrix}^\top M \begin{bmatrix} y \\ u \end{bmatrix}
      \qquad \text{for all } x \in \mathbb{R}^n,\ u \in \mathbb{R}^q. \]
    Neither $P \succ 0$, nor $c > 0$, nor $\lambda \ge 0$ is assumed.  The book states the case
    $D = 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~9.21. -/)]
theorem lmi_iff_dissipation
    {L : ImplicitSystem n m q} {P : Matrix (Fin n) (Fin n) ℝ}
    {M : Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ} {c lam : ℝ}
    (hP : P.IsSymm)
    (hM : M.IsSymm) :
    L.IsCTCertificate P c ![M] ![lam] ↔
      ∀ (x : Fin n → ℝ) (u : Fin q → ℝ),
        x ⬝ᵥ (P *ᵥ (L.A *ᵥ x + L.B *ᵥ u)) + 2 * c * ((1 / 2) * (x ⬝ᵥ (P *ᵥ x))) ≤
          -(lam / 2) * (Sum.elim (L.C *ᵥ x + L.D *ᵥ u) u ⬝ᵥ
            (M *ᵥ Sum.elim (L.C *ᵥ x + L.D *ᵥ u) u)) := by
  rw [IsCTCertificate, multiplierMatrix_single]
  -- the form of the LMI matrix at `[x; u]` is `2 (V̇ + 2cV) + λ [y; u]ᵀ M [y; u]`
  have key : ∀ (x : Fin n → ℝ) (u : Fin q → ℝ),
      Sum.elim x u ⬝ᵥ ((ctContractionMatrix L.A P L.B c +
          lam • (L.outputInputMatrixᵀ * M * L.outputInputMatrix)) *ᵥ Sum.elim x u) =
        2 * (x ⬝ᵥ (P *ᵥ (L.A *ᵥ x + L.B *ᵥ u)) + 2 * c * ((1 / 2) * (x ⬝ᵥ (P *ᵥ x)))) +
          lam * (Sum.elim (L.C *ᵥ x + L.D *ᵥ u) u ⬝ᵥ
            (M *ᵥ Sum.elim (L.C *ᵥ x + L.D *ᵥ u) u)) := by
    intro x u
    rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul,
      ctContractionMatrix_form hP, dotProduct_transpose_mul_mul_mulVec, outputInputMatrix_mulVec,
      hP.dotProduct_mulVec_comm (x := x) (y := L.A *ᵥ x + L.B *ᵥ u)]
    ring
  -- the LMI matrix is symmetric
  have hN : (-(ctContractionMatrix L.A P L.B c +
      lam • (L.outputInputMatrixᵀ * M * L.outputInputMatrix))).IsHermitian :=
    isHermitian_of_isSymm
      ((ctContractionMatrix_isSymm hP).add ((isSymm_transpose_mul_mul _ hM).smul lam)).neg
  constructor
  · -- evaluate the LMI at `[x; u]`
    intro hLMI x u
    have h := hLMI.dotProduct_mulVec_nonneg (Sum.elim x u)
    rw [star_trivial, neg_mulVec, dotProduct_neg, key] at h
    linarith
  · -- every vector of `ℝ^{n+q}` is a stacked vector `[x; u]`
    intro h
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hN fun v ↦ ?_
    rw [← Sum.elim_comp_inl_inr v, star_trivial, neg_mulVec, dotProduct_neg, key]
    linarith [h (v ∘ Sum.inl) (v ∘ Sum.inr)]

/-- The upper-left block of a certificate with one multiplier gives
`PA + AᵀP + 2cP ⪯ -λ CᵀM₁₁C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 9.16(i). -/
@[blueprint "ctds:rem:M11-sign:block"
  (title := "Upper-left block of the absolute contractivity LMI")
  (statement := /-- Let $(A, B, C, D)$ be an implicit Lur'e system
    (\cref{def:lure-implicitSystem}), $P \in \mathbb{R}^{n \times n}$ symmetric, $c, \lambda \in
    \mathbb{R}$, and let $M \in \mathbb{R}^{(m+q) \times (m+q)}$ be symmetric with upper-left block
    $M_{11} \in \mathbb{R}^{m \times m}$.  If $(P, c, M, \lambda)$ form a continuous-time
    multiplier certificate (\cref{def:lure-implicitSystem-isCTCertificate}), then
    \[ P A + A^\top P + 2 c P \preceq -\lambda C^\top M_{11} C. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~9.16 (i). -/)]
theorem lmi_upperLeft
    {L : ImplicitSystem n m q} {P : Matrix (Fin n) (Fin n) ℝ}
    {M : Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ} {c lam : ℝ}
    (hP : P.IsSymm)
    (hM : M.IsSymm)
    (hLMI : L.IsCTCertificate P c ![M] ![lam]) :
    (-(P * L.A + L.Aᵀ * P + (2 * c) • P + lam • (L.Cᵀ * M.toBlocks₁₁ * L.C))).PosSemidef := by
  rw [IsCTCertificate, multiplierMatrix_single] at hLMI
  -- a principal block of a negative semidefinite matrix: evaluate the LMI at `[x; 0]`
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_of_isSymm
    ((isSymm_lyapunov hP L.A c).add ((isSymm_transpose_mul_mul L.C (isSymm_toBlocks₁₁ hM)).smul
      lam)).neg) fun x ↦ ?_
  have h := hLMI.dotProduct_mulVec_nonneg (Sum.elim x (0 : Fin q → ℝ))
  rw [star_trivial, neg_mulVec, dotProduct_neg, add_mulVec, dotProduct_add, smul_mulVec,
    dotProduct_smul, smul_eq_mul, ctContractionMatrix_form hP,
    dotProduct_transpose_mul_mul_mulVec, outputInputMatrix_mulVec] at h
  simp only [mulVec_zero, add_zero, dotProduct_mulVec_sumElim_zero] at h
  rw [star_trivial, neg_mulVec, dotProduct_neg, add_mulVec, dotProduct_add, smul_mulVec,
    dotProduct_smul, smul_eq_mul, dotProduct_lyapunov_mulVec hP,
    dotProduct_transpose_mul_mul_mulVec]
  linarith

/-- If `M₁₁ ⪰ 0` and `λ ≥ 0`, a certificate with one multiplier forces contractivity of the
linear part: `PA + AᵀP + 2cP ⪯ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 9.16(i). -/
@[blueprint "ctds:rem:M11-sign:linear-part"
  (title := "Contractivity of the linear part")
  (statement := /-- In the setting of \cref{ctds:rem:M11-sign:block}, if moreover $\lambda \ge 0$
    and $M_{11} \succeq 0$, then $P A + A^\top P + 2 c P \preceq 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~9.16 (i). -/)]
theorem lmi_linearPart
    {L : ImplicitSystem n m q} {P : Matrix (Fin n) (Fin n) ℝ}
    {M : Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ} {c lam : ℝ}
    (hP : P.IsSymm)
    (hM : M.IsSymm)
    (hlam : 0 ≤ lam)
    (hM₁₁ : M.toBlocks₁₁.PosSemidef)
    (hLMI : L.IsCTCertificate P c ![M] ![lam]) :
    (-(P * L.A + L.Aᵀ * P + (2 * c) • P)).PosSemidef := by
  -- add `λ CᵀM₁₁C ⪰ 0` to the upper-left block `-(PA + AᵀP + 2cP + λ CᵀM₁₁C) ⪰ 0`
  have h := (lmi_upperLeft hP hM hLMI).add ((hM₁₁.conjTranspose_mul_mul_same L.C).smul hlam)
  rwa [conjTranspose_eq_transpose_of_trivial, neg_add, neg_add_cancel_right] at h

/-- Time-varying implicit Lur'e systems: if at each time `t` the system `L t` has a
continuous-time certificate with `P ≻ 0` and weights `λⱼ(t) ≥ 0`, then at each time the vector
field `x ↦ A(t)x + B(t)u(t, x) + w(t)` has one-sided Lipschitz constant at most `-c` in
`‖·‖_{2,P^{1/2}}`.  Continuity in time is not needed for this bound.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 9.19. -/
@[blueprint "ctds:cor:Lure-time-varying"
  (title := "Time-varying Lur'e systems in continuous time")
  (latexEnv := "corollary")
  (statement := /-- Let $P \succ 0$, $c \in \mathbb{R}$ and $M_1, \dots, M_p \in
    \mathbb{R}^{(m+q) \times (m+q)}$.  For $t \in \mathbb{R}$, let $(A(t), B(t), C(t), D(t))$ be an
    implicit Lur'e system (\cref{def:lure-implicitSystem}), $w(t) \in \mathbb{R}^n$ and
    $\lambda_j(t) \ge 0$, such that $(P, c, M, \lambda(t))$ is a continuous-time multiplier
    certificate of the system at time $t$ (\cref{def:lure-implicitSystem-isCTCertificate}).  Let
    $\Psi(t, \cdot)$ be described by $M_1, \dots, M_p$ (\cref{ctds:def:imm-vector}), and let
    $u(t, \cdot)$ be a feedback for $\Psi(t, \cdot)$ (\cref{def:lure-implicitSystem-isFeedback}).
    Then, at each time $t$, the vector field $f(t, x) = A(t) x + B(t) u(t, x) + w(t)$ satisfies
    \[ \operatorname{osL}_{2,P^{1/2}}\bigl(f(t, \cdot)\bigr) \le -c \]
    (\cref{def:vectorNorm-oneSidedLipschitz}).  No continuity in time is assumed.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Corollary~9.19. -/)]
theorem absoluteContractivity_ct_timeVarying
    {L : ℝ → ImplicitSystem n m q} {P : Matrix (Fin n) (Fin n) ℝ}
    {M : Fin p → Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ} {lam : ℝ → Fin p → ℝ} {c : ℝ}
    {w : ℝ → Fin n → ℝ} {Ψ : ℝ → (Fin m → ℝ) → Fin q → ℝ}
    {u : ℝ → (Fin n → ℝ) → Fin q → ℝ}
    (hP : P.PosDef)
    (hlam : ∀ t j, 0 ≤ lam t j)
    (hLMI : ∀ t, (L t).IsCTCertificate P c M (lam t))
    (hΨ : ∀ t j, IsIncrMultiplier (M j) (Ψ t))
    (hu : ∀ t, (L t).IsFeedback (Ψ t) (u t))
    (t : ℝ) :
    (weightedEuclidean hP).oneSidedLipschitz Set.univ (fun x ↦ (L t).vectorField (u t) x + w t) ≤
      ((-c : ℝ) : EReal) := by
  refine (VectorNorm.oneSidedLipschitz_weightedEuclidean_le_iff hP (-c)).2 fun x₁ _ x₂ _ ↦ ?_
  -- the input `w(t)` does not depend on the state, so it cancels in the increment
  rw [add_sub_add_right_eq_sub]
  -- Theorem 9.15(i) at the fixed time `t`
  exact absoluteContractivity_ct_incr hP.isHermitian.isSymm (hlam t) (hLMI t) (hΨ t) (hu t) x₁ x₂

/-- Time-varying implicit Lur'e systems in discrete time: if at each time `k` the system `L k`
has a discrete-time certificate with `P ≻ 0`, `ρ ≥ 0` and weights `λⱼ(k) ≥ 0`, then each map
`x ↦ A(k)x + B(k)u(k, x) + w(k)` has Lipschitz constant at most `ρ` in `‖·‖_{2,P^{1/2}}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 9.20(i). -/
@[blueprint "ctds:rem:Lure-time-varying:discrete"
  (title := "Time-varying Lur'e systems in discrete time")
  (statement := /-- Let $P \succ 0$, $\rho \ge 0$ and $M_1, \dots, M_p \in
    \mathbb{R}^{(m+q) \times (m+q)}$.  For $k \in \mathbb{N}$, let $(A(k), B(k), C(k), D(k))$ be
    an implicit Lur'e system (\cref{def:lure-implicitSystem}), $w(k) \in \mathbb{R}^n$ and
    $\lambda_j(k) \ge 0$, such that $(P, \rho, M, \lambda(k))$ is a discrete-time multiplier
    certificate of the system at time $k$ (\cref{def:lure-implicitSystem-isDTCertificate}).  Let
    $\Psi(k, \cdot)$ be described by $M_1, \dots, M_p$ (\cref{ctds:def:imm-vector}), and let
    $u(k, \cdot)$ be a feedback for $\Psi(k, \cdot)$ (\cref{def:lure-implicitSystem-isFeedback}).
    Then, at each time $k$, the map $f(k, x) = A(k) x + B(k) u(k, x) + w(k)$ satisfies
    \[ \operatorname{Lip}_{2,P^{1/2}}\bigl(f(k, \cdot)\bigr) \le \rho \]
    (\cref{def:vectorNorm-lipschitzConstant}, \cref{def:vectorNorm-weightedEuclidean}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~9.20 (i). -/)]
theorem absoluteContractivity_dt_timeVarying
    {L : ℕ → ImplicitSystem n m q} {P : Matrix (Fin n) (Fin n) ℝ}
    {M : Fin p → Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ} {lam : ℕ → Fin p → ℝ} {ρ : ℝ≥0}
    {w : ℕ → Fin n → ℝ} {Ψ : ℕ → (Fin m → ℝ) → Fin q → ℝ}
    {u : ℕ → (Fin n → ℝ) → Fin q → ℝ}
    (hP : P.PosDef)
    (hlam : ∀ k j, 0 ≤ lam k j)
    (hLMI : ∀ k, (L k).IsDTCertificate P ρ M (lam k))
    (hΨ : ∀ k j, IsIncrMultiplier (M j) (Ψ k))
    (hu : ∀ k, (L k).IsFeedback (Ψ k) (u k))
    (k : ℕ) :
    (weightedEuclidean hP).lipschitzConstant Set.univ
      (fun x ↦ (L k).vectorField (u k) x + w k) ≤ ρ := by
  refine (VectorNorm.lipschitzConstant_le_iff _).2 fun x₁ _ x₂ _ ↦ ?_
  -- the additive input `w(k)` cancels in the increment of the map
  rw [add_sub_add_right_eq_sub]
  -- Theorem 9.15(i) at the frozen time `k`
  exact weightedEuclidean_le_of_sq_le hP ρ.coe_nonneg
    (absoluteContractivity_dt_sq (hlam k) (hLMI k) (hΨ k) (hu k) x₁ x₂)

/-- The form of `[X Y]ᵀ R [X Y] - diag(ρ² S, 0)` at `[a; b]` is
`(Xa + Yb)ᵀ R (Xa + Yb) - ρ² aᵀ S a`. -/
private theorem dotProduct_metricMatrix_mulVec (ρ : ℝ) (R S X : Matrix (Fin n) (Fin n) ℝ)
    (Y : Matrix (Fin n) (Fin q) ℝ) (a : Fin n → ℝ) (b : Fin q → ℝ) :
    Sum.elim a b ⬝ᵥ
        (fromBlocks (Xᵀ * R * X - (ρ ^ 2) • S) (Xᵀ * R * Y) (Yᵀ * R * X) (Yᵀ * R * Y) *ᵥ
          Sum.elim a b) =
      (X *ᵥ a + Y *ᵥ b) ⬝ᵥ (R *ᵥ (X *ᵥ a + Y *ᵥ b)) - ρ ^ 2 * (a ⬝ᵥ (S *ᵥ a)) := by
  -- `aᵀ (Xᵀ R Y) b = (X a)ᵀ R (Y b)`
  have key : ∀ (r s : ℕ) (X : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin n) (Fin s) ℝ)
      (a : Fin r → ℝ) (b : Fin s → ℝ),
      a ⬝ᵥ ((Xᵀ * R * Y) *ᵥ b) = (X *ᵥ a) ⬝ᵥ (R *ᵥ (Y *ᵥ b)) := by
    intro r s X Y a b
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [dotProduct_fromBlocks_mulVec, sub_mulVec, dotProduct_sub,
    smul_mulVec, dotProduct_smul, smul_eq_mul, key, key, key, key, mulVec_add,
    add_dotProduct, dotProduct_add, dotProduct_add]
  ring

/-- Time-varying metric in discrete time: if at each time `k` the LMI with first matrix
`[A(k) B(k)]ᵀ P(k+1) [A(k) B(k)] - diag(ρ²P(k), 0)` holds, then two solutions satisfy
`Δx(k)ᵀ P(k) Δx(k) ≤ ρ^{2(k-j)} Δx(j)ᵀ P(j) Δx(j)` for `k ≥ j`, the squared form of the
bound of the book.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 9.20(iii). -/
@[blueprint "ctds:rem:Lure-time-varying:metric-dt"
  (title := "Time-varying metric in discrete time")
  (statement := /-- Let $\rho \in \mathbb{R}$ and $M_1, \dots, M_p \in
    \mathbb{R}^{(m+q) \times (m+q)}$.  For $k \in \mathbb{N}$, let $(A(k), B(k), C(k), D(k))$ be
    an implicit Lur'e system (\cref{def:lure-implicitSystem}) with output-input matrix $T(k)$
    (\cref{ctds:eq:Lure-T}), and let $P(k) \in \mathbb{R}^{n \times n}$, $w(k) \in \mathbb{R}^n$
    and $\lambda_j(k) \ge 0$ satisfy
    \[ \begin{bmatrix} A(k)^\top P(k+1) A(k) - \rho^2 P(k) & A(k)^\top P(k+1) B(k) \\
      B(k)^\top P(k+1) A(k) & B(k)^\top P(k+1) B(k) \end{bmatrix}
      + \sum_{j=1}^p \lambda_j(k) T(k)^\top M_j T(k) \preceq 0. \]
    Let $\Psi(k, \cdot)$ be described by $M_1, \dots, M_p$ (\cref{ctds:def:imm-vector}) and let
    $u(k, \cdot)$ be a feedback for $\Psi(k, \cdot)$ (\cref{def:lure-implicitSystem-isFeedback}).
    If $x_1$ and $x_2$ satisfy $x(k+1) = A(k) x(k) + B(k) u\bigl(k, x(k)\bigr) + w(k)$ for all
    $k$, then, with $\Delta x = x_1 - x_2$,
    \[ \Delta x(k)^\top P(k) \Delta x(k) \le \rho^{2(k - k_0)} \Delta x(k_0)^\top P(k_0)
      \Delta x(k_0) \qquad \text{for all } k \ge k_0. \]
    This is the squared form of the bound of the book.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~9.20 (iii). -/)]
theorem timeVaryingMetric_dt
    {L : ℕ → ImplicitSystem n m q} {P : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {M : Fin p → Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ} {lam : ℕ → Fin p → ℝ} {ρ : ℝ}
    {w : ℕ → Fin n → ℝ} {Ψ : ℕ → (Fin m → ℝ) → Fin q → ℝ}
    {u : ℕ → (Fin n → ℝ) → Fin q → ℝ}
    (hlam : ∀ k j, 0 ≤ lam k j)
    (hLMI : ∀ k, (-(fromBlocks ((L k).Aᵀ * P (k + 1) * (L k).A - (ρ ^ 2) • P k)
        ((L k).Aᵀ * P (k + 1) * (L k).B) ((L k).Bᵀ * P (k + 1) * (L k).A)
        ((L k).Bᵀ * P (k + 1) * (L k).B) + (L k).multiplierMatrix M (lam k))).PosSemidef)
    (hΨ : ∀ k j, IsIncrMultiplier (M j) (Ψ k))
    (hu : ∀ k, (L k).IsFeedback (Ψ k) (u k))
    {x₁ x₂ : ℕ → Fin n → ℝ}
    (hx₁ : ∀ k, x₁ (k + 1) = (L k).vectorField (u k) (x₁ k) + w k)
    (hx₂ : ∀ k, x₂ (k + 1) = (L k).vectorField (u k) (x₂ k) + w k)
    {j k : ℕ}
    (hjk : j ≤ k) :
    (x₁ k - x₂ k) ⬝ᵥ (P k *ᵥ (x₁ k - x₂ k)) ≤
      ρ ^ (2 * (k - j)) * ((x₁ j - x₂ j) ⬝ᵥ (P j *ᵥ (x₁ j - x₂ j))) := by
  -- one step: `Δx(i+1)ᵀ P(i+1) Δx(i+1) ≤ ρ² Δx(i)ᵀ P(i) Δx(i)`
  have step : ∀ i : ℕ,
      (x₁ (i + 1) - x₂ (i + 1)) ⬝ᵥ (P (i + 1) *ᵥ (x₁ (i + 1) - x₂ (i + 1))) ≤
        ρ ^ 2 * ((x₁ i - x₂ i) ⬝ᵥ (P i *ᵥ (x₁ i - x₂ i))) := by
    intro i
    -- the weighted sum of the multiplier forms at `[Δx; Δu]` is nonnegative
    have hmult := loop_increments_weighted_multiplier_nonneg (hlam i) (hΨ i) (hu i) (x₁ i) (x₂ i)
    -- evaluate the LMI at `[Δx; Δu]`
    have h := (hLMI i).dotProduct_mulVec_nonneg
      (Sum.elim (x₁ i - x₂ i) (u i (x₁ i) - u i (x₂ i)))
    rw [star_trivial, neg_mulVec, dotProduct_neg, add_mulVec, dotProduct_add,
      dotProduct_metricMatrix_mulVec] at h
    -- the increment of the map is `AΔx + BΔu`: the input `w` cancels
    rw [hx₁ i, hx₂ i, add_sub_add_right_eq_sub, ImplicitSystem.vectorField_sub]
    linarith
  -- iterate the one-step bound `d` times from time `j`
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    calc _ ≤ ρ ^ 2 * ((x₁ (j + d) - x₂ (j + d)) ⬝ᵥ
            (P (j + d) *ᵥ (x₁ (j + d) - x₂ (j + d)))) := step (j + d)
      _ ≤ ρ ^ 2 * (ρ ^ (2 * d) * ((x₁ j - x₂ j) ⬝ᵥ (P j *ᵥ (x₁ j - x₂ j)))) :=
          mul_le_mul_of_nonneg_left (ih (Nat.le_add_right j d)) (sq_nonneg ρ)
      _ = _ := by ring

/-- `d/dτ (δᵀ P δ) = 2 δ̇ᵀ P δ + δᵀ Ṗ δ` for a symmetric `P(τ)` with entrywise derivative
`Ṗ(τ)` and a curve `δ` with derivative `δ̇`. -/
private theorem hasDerivAt_quadForm {P P' : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {δ δ' : ℝ → Fin n → ℝ} {τ : ℝ}
    (hPs : (P τ).IsSymm)
    (hPd : ∀ i j, HasDerivAt (fun s ↦ P s i j) (P' τ i j) τ)
    (hδ : ∀ i, HasDerivAt (fun r ↦ δ r i) (δ' τ i) τ) :
    HasDerivAt (fun r ↦ δ r ⬝ᵥ (P r *ᵥ δ r))
      (2 * (δ' τ ⬝ᵥ (P τ *ᵥ δ τ)) + δ τ ⬝ᵥ (P' τ *ᵥ δ τ)) τ := by
  -- a finite sum of differentiable functions is differentiated term by term
  have hsum : ∀ (F : Fin n → ℝ → ℝ) (F' : Fin n → ℝ),
      (∀ i, HasDerivAt (F i) (F' i) τ) → HasDerivAt (fun r ↦ ∑ i, F i r) (∑ i, F' i) τ :=
    fun _ _ h ↦ HasDerivAt.fun_sum fun i _ ↦ h i
  -- `d/dτ (P δ) = Ṗ δ + P δ̇`, componentwise
  have hmv : ∀ i, HasDerivAt (fun r ↦ (P r *ᵥ δ r) i)
      ((P' τ *ᵥ δ τ + P τ *ᵥ δ' τ) i) τ := by
    intro i
    have e : ∑ j, (P' τ i j * δ τ j + P τ i j * δ' τ j) = (P' τ *ᵥ δ τ + P τ *ᵥ δ' τ) i := by
      simp only [Pi.add_apply, mulVec, dotProduct, Finset.sum_add_distrib]
    exact (hsum (fun j r ↦ P r i j * δ r j) _ fun j ↦ (hPd i j).mul (hδ j)).congr_deriv e
  -- the product rule, term by term
  have e : ∑ i, (δ' τ i * (P τ *ᵥ δ τ) i + δ τ i * (P' τ *ᵥ δ τ + P τ *ᵥ δ' τ) i) =
      2 * (δ' τ ⬝ᵥ (P τ *ᵥ δ τ)) + δ τ ⬝ᵥ (P' τ *ᵥ δ τ) :=
    calc ∑ i, (δ' τ i * (P τ *ᵥ δ τ) i + δ τ i * (P' τ *ᵥ δ τ + P τ *ᵥ δ' τ) i)
        = δ' τ ⬝ᵥ (P τ *ᵥ δ τ) + δ τ ⬝ᵥ (P' τ *ᵥ δ τ + P τ *ᵥ δ' τ) := Finset.sum_add_distrib
      _ = 2 * (δ' τ ⬝ᵥ (P τ *ᵥ δ τ)) + δ τ ⬝ᵥ (P' τ *ᵥ δ τ) := by
          rw [dotProduct_add, hPs.dotProduct_mulVec_comm (x := δ τ) (y := δ' τ)]
          ring
  exact (hsum (fun i r ↦ δ r i * (P r *ᵥ δ r) i) _ fun i ↦ (hδ i).mul (hmv i)).congr_deriv e

/-- A differentiable `V` with `V̇ ≤ -2c V` satisfies `V(t) ≤ e^{-2c(t-s)} V(s)` for `s ≤ t`. -/
private theorem le_exp_mul_of_hasDerivAt_le {V V' : ℝ → ℝ} {c s t : ℝ}
    (hV : ∀ τ, HasDerivAt V (V' τ) τ) (hle : ∀ τ, V' τ ≤ -(2 * c) * V τ) (hst : s ≤ t) :
    V t ≤ Real.exp (-2 * c * (t - s)) * V s := by
  -- `r ↦ e^{2cr} V(r)` has nonpositive derivative
  have hW : ∀ τ, HasDerivAt (fun r ↦ Real.exp (2 * c * r) * V r)
      (Real.exp (2 * c * τ) * (2 * c) * V τ + Real.exp (2 * c * τ) * V' τ) τ := fun τ ↦
    (((hasDerivAt_id' τ).const_mul (2 * c)).congr_deriv (mul_one _)).exp.mul (hV τ)
  have hanti : Antitone (fun r ↦ Real.exp (2 * c * r) * V r) := by
    refine antitone_of_deriv_nonpos (fun τ ↦ (hW τ).differentiableAt) fun τ ↦ ?_
    rw [(hW τ).deriv]
    nlinarith [mul_le_mul_of_nonneg_left (hle τ) (Real.exp_pos (2 * c * τ)).le]
  -- compare the values at `s ≤ t` and divide by `e^{2ct}`
  have hts := hanti hst
  rw [show -2 * c * (t - s) = 2 * c * s - 2 * c * t by ring, Real.exp_sub, div_mul_eq_mul_div,
    le_div_iff₀ (Real.exp_pos _)]
  simp only at hts
  linarith

/-- Time-varying metric in continuous time: let `P(t)` be symmetric with entrywise
derivative `Ṗ(t)`.  If at each time the continuous-time LMI with `Ṗ(t)` added to its
upper-left block holds, then two solutions satisfy
`Δx(t)ᵀ P(t) Δx(t) ≤ e^{-2c(t-s)} Δx(s)ᵀ P(s) Δx(s)` for `t ≥ s`, the squared form of the
bound of the book.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 9.20(iii). -/
@[blueprint "ctds:rem:Lure-time-varying:metric-ct"
  (title := "Time-varying metric in continuous time")
  (statement := /-- Let $c \in \mathbb{R}$ and $M_1, \dots, M_p \in
    \mathbb{R}^{(m+q) \times (m+q)}$.  For $t \in \mathbb{R}$, let $(A(t), B(t), C(t), D(t))$ be
    an implicit Lur'e system (\cref{def:lure-implicitSystem}) with multiplier term $S(t) =
    \sum_j \lambda_j(t) T(t)^\top M_j T(t)$ (\cref{def:lure-implicitSystem-multiplierMatrix}), let
    $P(t) \in \mathbb{R}^{n \times n}$ be symmetric and entrywise differentiable with derivative
    $\dot P(t)$, and let $w(t) \in \mathbb{R}^n$ and $\lambda_j(t) \ge 0$ satisfy
    \[ \begin{bmatrix} P(t) A(t) + A(t)^\top P(t) + 2 c P(t) + \dot P(t) & P(t) B(t) \\
      B(t)^\top P(t) & 0 \end{bmatrix} + S(t) \preceq 0 \]
    (\cref{def:lure-ctContractionMatrix}).  Let $\Psi(t, \cdot)$ be described by
    $M_1, \dots, M_p$ (\cref{ctds:def:imm-vector}) and let $u(t, \cdot)$ be a feedback for
    $\Psi(t, \cdot)$ (\cref{def:lure-implicitSystem-isFeedback}).  If $x_1$ and $x_2$ are
    differentiable with $\dot x(t) = A(t) x(t) + B(t) u\bigl(t, x(t)\bigr) + w(t)$ for all
    $t \in \mathbb{R}$, then, with $\Delta x = x_1 - x_2$,
    \[ \Delta x(t)^\top P(t) \Delta x(t) \le e^{-2c(t - s)} \Delta x(s)^\top P(s) \Delta x(s)
      \qquad \text{for all } s \le t. \]
    This is the squared form of the bound of the book.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~9.20 (iii). -/)]
theorem timeVaryingMetric_ct
    {L : ℝ → ImplicitSystem n m q} {P P' : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {M : Fin p → Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ} {lam : ℝ → Fin p → ℝ} {c : ℝ}
    {w : ℝ → Fin n → ℝ} {Ψ : ℝ → (Fin m → ℝ) → Fin q → ℝ}
    {u : ℝ → (Fin n → ℝ) → Fin q → ℝ}
    (hPs : ∀ t, (P t).IsSymm)
    (hPd : ∀ t i j, HasDerivAt (fun s ↦ P s i j) (P' t i j) t)
    (hlam : ∀ t j, 0 ≤ lam t j)
    (hLMI : ∀ t, (-(ctContractionMatrix (L t).A (P t) (L t).B c + fromBlocks (P' t) 0 0 0 +
      (L t).multiplierMatrix M (lam t))).PosSemidef)
    (hΨ : ∀ t j, IsIncrMultiplier (M j) (Ψ t))
    (hu : ∀ t, (L t).IsFeedback (Ψ t) (u t))
    {x₁ x₂ : ℝ → Fin n → ℝ}
    (hx₁ : ∀ t, HasDerivAt x₁ ((L t).vectorField (u t) (x₁ t) + w t) t)
    (hx₂ : ∀ t, HasDerivAt x₂ ((L t).vectorField (u t) (x₂ t) + w t) t)
    {s t : ℝ}
    (hst : s ≤ t) :
    (x₁ t - x₂ t) ⬝ᵥ (P t *ᵥ (x₁ t - x₂ t)) ≤
      Real.exp (-2 * c * (t - s)) * ((x₁ s - x₂ s) ⬝ᵥ (P s *ᵥ (x₁ s - x₂ s))) := by
  -- the increment `δ = x₁ - x₂` has velocity `v = AΔx + BΔu`: the disturbance `w` cancels
  obtain ⟨v, hv⟩ : ∃ v : ℝ → Fin n → ℝ, ∀ τ,
      v τ = (L τ).A *ᵥ (x₁ τ - x₂ τ) + (L τ).B *ᵥ (u τ (x₁ τ) - u τ (x₂ τ)) :=
    ⟨fun τ ↦ _, fun _ ↦ rfl⟩
  have hδ : ∀ τ i, HasDerivAt (fun r ↦ (x₁ r - x₂ r) i) (v τ i) τ := fun τ i ↦
    ((hasDerivAt_pi.1 (hx₁ τ) i).sub (hasDerivAt_pi.1 (hx₂ τ) i)).congr_deriv (by
      rw [← Pi.sub_apply, add_sub_add_right_eq_sub, ImplicitSystem.vectorField_sub, hv])
  -- the LMI at `[δ; Δu]`, with the multiplier forms nonnegative, gives `V̇ ≤ -2c V`
  have hineq : ∀ τ, 2 * (v τ ⬝ᵥ (P τ *ᵥ (x₁ τ - x₂ τ))) +
      (x₁ τ - x₂ τ) ⬝ᵥ (P' τ *ᵥ (x₁ τ - x₂ τ)) ≤
        -(2 * c) * ((x₁ τ - x₂ τ) ⬝ᵥ (P τ *ᵥ (x₁ τ - x₂ τ))) := by
    intro τ
    have hmult := loop_increments_weighted_multiplier_nonneg (hlam τ) (hΨ τ) (hu τ)
      (x₁ τ) (x₂ τ)
    have h := (hLMI τ).dotProduct_mulVec_nonneg
      (Sum.elim (x₁ τ - x₂ τ) (u τ (x₁ τ) - u τ (x₂ τ)))
    rw [star_trivial, neg_mulVec, dotProduct_neg, add_mulVec, dotProduct_add, add_mulVec,
      dotProduct_add, ctContractionMatrix_form (hPs τ), dotProduct_fromBlocks_mulVec] at h
    simp only [zero_mulVec, dotProduct_zero, add_zero] at h
    rw [hv τ]
    linarith
  -- the comparison lemma for `V(τ) = δ(τ)ᵀ P(τ) δ(τ)`
  exact le_exp_mul_of_hasDerivAt_le
    (fun τ ↦ hasDerivAt_quadForm (δ := fun r ↦ x₁ r - x₂ r) (hPs τ) (hPd τ) (hδ τ)) hineq hst

end Lure

/-! ### Absolute contractivity of Lur'e systems in the language of systems

The implicit Lur'e vector field `L.vectorField u` as the state equation of a `ContinuousSystem`
or a `DiscreteSystem` on `ℝⁿ` carrying the weighted Euclidean norm `‖·‖_{2,P^{1/2}}`
(`VectorNorm.weightedEuclidean hP`).  The state equation may ignore the input, so the conclusions
hold for every input signal. -/

namespace ContinuousSystem

open Lure

variable {m n p q : ℕ}

/-- Infinitesimal contractivity of a time-varying system on `ℝⁿ` carrying a norm `N`, from a
bound on the one-sided Lipschitz constant of its vector field `f(t, ·, w(t))` in coordinates at
every time. -/
private theorem isInfinitesimallyContractingOn_of_forall_oneSidedLipschitz_le
    {ι : Type*} {N : VectorNorm ℝ (ι → ℝ)} {U Y : Type*}
    (s : ContinuousSystem (WithVectorNorm N) U Y)
    {f : ℝ → (ι → ℝ) → U → ι → ℝ} (hF : ∀ t z v, (s.F t z v).vec = f t z.vec v)
    {w : ℝ → U} {c : ℝ}
    (hf : ∀ t, N.oneSidedLipschitz Set.univ (fun x ↦ f t x (w t)) ≤ ((-c : ℝ) : EReal)) :
    s.IsInfinitesimallyContractingOn w Set.univ c := by
  refine Filter.Eventually.of_forall fun t ↦ ?_
  -- at time `t`, the vector field is `x ↦ f(t, x, w(t))` in coordinates
  have hv : s.vectorField w t = fun z ↦ WithVectorNorm.of _ (f t z.vec (w t)) :=
    funext fun z ↦ WithVectorNorm.ext (hF t z (w t))
  have himage : WithVectorNorm.of N '' Set.univ = Set.univ :=
    Set.image_univ_of_surjective fun z ↦ ⟨z.vec, rfl⟩
  rw [hv, ← himage]
  exact hf t

/-- Theorem 9.15 (i) for systems, continuous time: under a continuous-time multiplier certificate
with `P ≻ 0`, a system on `ℝⁿ` carrying `‖·‖_{2,P^{1/2}}` whose state equation is the
closed-loop vector field `x ↦ Ax + Bu(x)` is infinitesimally contracting with rate `c`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 9.15 (i). -/
@[blueprint "cor:lure-absolute-contractivity-ct-system"
  (title := "Absolute contractivity of continuous-time Lur'e systems")
  (latexEnv := "corollary")
  (statement := /-- In the setting of \cref{ctds:thm:absolute-contractivity:i-ct}, let a
    continuous-time system (\cref{def:continuousSystem}) on $\mathbb{R}^n$ carrying the weighted
    Euclidean norm $\|\cdot\|_{2,P^{1/2}}$ (\cref{def:vectorNorm-weightedEuclidean}) have the
    state equation $\dot x = A x + B u(x)$ (\cref{ctds:eq:vector-field:Lure-implicit}).  Then,
    under every input, the system is infinitesimally contracting with rate $c$ on
    $\mathbb{R}^n$ (\cref{def:continuousSystem-isInfinitesimallyContractingOn}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~9.15 (i). -/)]
theorem isInfinitesimallyContractingOn_of_isCTCertificate
    {L : ImplicitSystem n m q} {P : Matrix (Fin n) (Fin n) ℝ}
    {M : Fin p → Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ} {lam : Fin p → ℝ} {c : ℝ}
    {Ψ : (Fin m → ℝ) → Fin q → ℝ} {u : (Fin n → ℝ) → Fin q → ℝ}
    (hP : P.PosDef)
    (hlam : ∀ j, 0 ≤ lam j)
    (hLMI : L.IsCTCertificate P c M lam)
    (hΨ : ∀ j, IsIncrMultiplier (M j) Ψ)
    (hu : L.IsFeedback Ψ u)
    {U Y : Type*} (s : ContinuousSystem (WithVectorNorm (weightedEuclidean hP)) U Y)
    (hF : ∀ t z v, (s.F t z v).vec = L.vectorField u z.vec)
    (w : ℝ → U) :
    s.IsInfinitesimallyContractingOn w Set.univ c :=
  s.isInfinitesimallyContractingOn_of_forall_oneSidedLipschitz_le (f := fun _ x _ ↦
    L.vectorField u x) hF fun _ ↦ absoluteContractivity_ct hP hlam hLMI hΨ hu

/-- Theorem 9.15 (i) for trajectories, continuous time: under a continuous-time multiplier
certificate with `P ≻ 0`, any two trajectories of the system of
`isInfinitesimallyContractingOn_of_isCTCertificate` satisfy
`‖x(t) - y(t)‖_{2,P^{1/2}} ≤ e^{-c(t - t₀)} ‖x(t₀) - y(t₀)‖_{2,P^{1/2}}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 9.15 (i). -/
@[blueprint "cor:lure-absolute-contractivity-ct-trajectories"
  (title := "Trajectories of absolutely contracting Lur'e systems")
  (latexEnv := "corollary")
  (statement := /-- In the setting of \cref{cor:lure-absolute-contractivity-ct-system}, under
    every input the system is contracting with rate $c$ in $\|\cdot\|_{2,P^{1/2}}$ on
    $\mathbb{R}^n$ (\cref{def:continuousSystem-isContractingOn}): any two trajectories satisfy
    $\|x(t) - y(t)\|_{2,P^{1/2}} \le e^{-c (t - t_0)} \|x(t_0) - y(t_0)\|_{2,P^{1/2}}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~9.15 (i). -/)]
theorem isContractingOn_of_isCTCertificate
    {L : ImplicitSystem n m q} {P : Matrix (Fin n) (Fin n) ℝ}
    {M : Fin p → Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ} {lam : Fin p → ℝ} {c : ℝ}
    {Ψ : (Fin m → ℝ) → Fin q → ℝ} {u : (Fin n → ℝ) → Fin q → ℝ}
    (hP : P.PosDef)
    (hlam : ∀ j, 0 ≤ lam j)
    (hLMI : L.IsCTCertificate P c M lam)
    (hΨ : ∀ j, IsIncrMultiplier (M j) Ψ)
    (hu : L.IsFeedback Ψ u)
    {U Y : Type*} (s : ContinuousSystem (WithVectorNorm (weightedEuclidean hP)) U Y)
    (hF : ∀ t z v, (s.F t z v).vec = L.vectorField u z.vec)
    (w : ℝ → U) :
    s.IsContractingOn w Set.univ (fun x y ↦ ‖x - y‖) c :=
  (s.isInfinitesimallyContractingOn_of_isCTCertificate hP hlam hLMI hΨ hu hF w).isContractingOn

/-- Corollary 9.19 for systems: a system on `ℝⁿ` carrying `‖·‖_{2,P^{1/2}}`, `P ≻ 0`, with state
equation `ẋ = A(t)x + B(t)u(t, x) + w` and input `w` is infinitesimally contracting with rate `c`
under every input, if each `L t` has a continuous-time multiplier certificate.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 9.19. -/
@[blueprint "cor:lure-time-varying-system"
  (title := "Time-varying Lur'e systems with an input")
  (latexEnv := "corollary")
  (statement := /-- In the setting of \cref{ctds:cor:Lure-time-varying}, let a continuous-time
    system (\cref{def:continuousSystem}) on $\mathbb{R}^n$ carrying $\|\cdot\|_{2,P^{1/2}}$
    (\cref{def:vectorNorm-weightedEuclidean}) with input $w \in \mathbb{R}^n$ have the state
    equation $\dot x = A(t) x + B(t) u(t, x) + w$ (\cref{ctds:eq:vector-field:Lure-implicit}).
    Then, under every input signal $w$, the system is infinitesimally contracting with rate $c$
    on $\mathbb{R}^n$ (\cref{def:continuousSystem-isInfinitesimallyContractingOn}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~9.19. -/)]
theorem isInfinitesimallyContractingOn_of_isCTCertificate_timeVarying
    {L : ℝ → ImplicitSystem n m q} {P : Matrix (Fin n) (Fin n) ℝ}
    {M : Fin p → Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ} {lam : ℝ → Fin p → ℝ} {c : ℝ}
    {Ψ : ℝ → (Fin m → ℝ) → Fin q → ℝ} {u : ℝ → (Fin n → ℝ) → Fin q → ℝ}
    (hP : P.PosDef)
    (hlam : ∀ t j, 0 ≤ lam t j)
    (hLMI : ∀ t, (L t).IsCTCertificate P c M (lam t))
    (hΨ : ∀ t j, IsIncrMultiplier (M j) (Ψ t))
    (hu : ∀ t, (L t).IsFeedback (Ψ t) (u t))
    {Y : Type*} (s : ContinuousSystem (WithVectorNorm (weightedEuclidean hP)) (Fin n → ℝ) Y)
    (hF : ∀ t z v, (s.F t z v).vec = (L t).vectorField (u t) z.vec + v)
    (w : ℝ → Fin n → ℝ) :
    s.IsInfinitesimallyContractingOn w Set.univ c :=
  s.isInfinitesimallyContractingOn_of_forall_oneSidedLipschitz_le hF fun t ↦
    absoluteContractivity_ct_timeVarying (w := w) hP hlam hLMI hΨ hu t

end ContinuousSystem

namespace DiscreteSystem

open Lure

variable {m n p q : ℕ}

/-- Theorem 9.15 (i) for systems, discrete time: under a discrete-time multiplier certificate
with `P ≻ 0` and `ρ ≥ 0`, a discrete-time system on `ℝⁿ` carrying `‖·‖_{2,P^{1/2}}` whose
next-state map is `x ↦ Ax + Bu(x)` is contracting with factor `ρ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 9.15 (i). -/
@[blueprint "cor:lure-absolute-contractivity-dt-system"
  (title := "Absolute contractivity of discrete-time Lur'e systems")
  (latexEnv := "corollary")
  (statement := /-- In the setting of \cref{ctds:thm:absolute-contractivity:i-dt}, let a
    discrete-time system (\cref{def:discreteSystem}) on $\mathbb{R}^n$ carrying
    $\|\cdot\|_{2,P^{1/2}}$ (\cref{def:vectorNorm-weightedEuclidean}) have the next-state map
    $x \mapsto A x + B u(x)$ (\cref{ctds:eq:vector-field:Lure-implicit}).  Then, under every
    input sequence, the system is contracting with factor $\rho$ on $\mathbb{R}^n$
    (\cref{ctds:def:discrete-contractivity}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~9.15 (i). -/)]
theorem isContractingOn_of_isDTCertificate
    {L : ImplicitSystem n m q} {P : Matrix (Fin n) (Fin n) ℝ}
    {M : Fin p → Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ} {lam : Fin p → ℝ} {ρ : NNReal}
    {Ψ : (Fin m → ℝ) → Fin q → ℝ} {u : (Fin n → ℝ) → Fin q → ℝ}
    (hP : P.PosDef)
    (hlam : ∀ j, 0 ≤ lam j)
    (hLMI : L.IsDTCertificate P ρ M lam)
    (hΨ : ∀ j, IsIncrMultiplier (M j) Ψ)
    (hu : L.IsFeedback Ψ u)
    {U Y : Type*} (s : DiscreteSystem (WithVectorNorm (weightedEuclidean hP)) U Y)
    (hF : ∀ k z v, (s.F k z v).vec = L.vectorField u z.vec)
    (w : ℕ → U) :
    s.IsContractingOn w Set.univ ρ := by
  intro k
  -- in coordinates the next-state map is `L.vectorField u`
  have hv : s.vectorField w k = fun z ↦ WithVectorNorm.equiv _ (L.vectorField u z.vec) :=
    funext fun z ↦ WithVectorNorm.ext (hF k z (w k))
  have himage : WithVectorNorm.equiv (weightedEuclidean hP) '' Set.univ = Set.univ :=
    Set.image_univ_of_surjective (WithVectorNorm.equiv _).surjective
  rw [hv, ← himage]
  exact absoluteContractivity_dt hP hlam hLMI hΨ hu

end DiscreteSystem
