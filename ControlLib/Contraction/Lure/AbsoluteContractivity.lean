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
# Absolute contractivity of Lur'e systems

The increments of an implicit Lur'e loop, the absolute contractivity theorem in continuous and
discrete time (sufficiency), the storage-function dissipation inequality, the blocks of the
absolute contractivity LMI, and the time-varying systems and metrics.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2),
Lemma 9.14, Theorem 9.15(i), Remark 9.16, Corollary 9.19, Remark 9.20, Lemma 9.21.
-/

@[expose] public section

open Matrix
open VectorNorm (weightedEuclidean)

namespace Lure

variable {m n p q : ℕ}

/-- The increments of the loop satisfy `[Δy; Δu] = T [Δx; Δu]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 9.14. -/
@[blueprint "ctds:lemma:Lure-increments:T"
  (title := "Loop increments through the increment transformation")
  (latexEnv := "lemma")
  (statement := /-- Let $C \in \mathbb{R}^{m \times n}$, $D \in \mathbb{R}^{m \times q}$,
    $x_1, x_2 \in \mathbb{R}^n$ and $u_1, u_2 \in \mathbb{R}^q$, and let $y_i = C x_i + D u_i$.
    Then
    \[ \begin{bmatrix} y_1 - y_2 \\ u_1 - u_2 \end{bmatrix}
      = T \begin{bmatrix} x_1 - x_2 \\ u_1 - u_2 \end{bmatrix}, \]
    with the increment transformation $T$ (\cref{ctds:eq:Lure-T}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~9.14. -/)]
theorem loop_increments_eq
    (C : Matrix (Fin m) (Fin n) ℝ)
    (D : Matrix (Fin m) (Fin q) ℝ)
    (x₁ x₂ : Fin n → ℝ)
    (u₁ u₂ : Fin q → ℝ) :
    Sum.elim (C *ᵥ x₁ + D *ᵥ u₁ - (C *ᵥ x₂ + D *ᵥ u₂)) (u₁ - u₂) =
      incrTransform C D *ᵥ Sum.elim (x₁ - x₂) (u₁ - u₂) := by
  -- `T [Δx; Δu] = [CΔx + DΔu; Δu]`, and `Δy = CΔx + DΔu`
  rw [incrTransform_mulVec, mulVec_add_mulVec_sub]

/-- Along any solution of the loop, the multiplier inequality of `M` holds in the state
increments: `[Δx; Δu]ᵀ Tᵀ M T [Δx; Δu] ≥ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 9.14. -/
@[blueprint "ctds:lemma:Lure-increments:multiplier"
  (title := "Multiplier inequality along the loop")
  (latexEnv := "lemma")
  (statement := /-- Let $C \in \mathbb{R}^{m \times n}$ and $D \in \mathbb{R}^{m \times q}$, let
    $M \in \mathbb{R}^{(m+q) \times (m+q)}$ describe $\Psi : \mathbb{R}^m \to \mathbb{R}^q$
    (\cref{ctds:def:imm-vector}), and let $u$ solve the implicit loop
    $u(x) = \Psi\bigl(C x + D u(x)\bigr)$ (\cref{def:lure-isLoopSolution}).  For all
    $x_1, x_2 \in \mathbb{R}^n$, with $\Delta x = x_1 - x_2$ and $\Delta u = u(x_1) - u(x_2)$,
    \[ \begin{bmatrix} \Delta x \\ \Delta u \end{bmatrix}^\top T^\top M T
      \begin{bmatrix} \Delta x \\ \Delta u \end{bmatrix} \ge 0, \]
    with the increment transformation $T$ (\cref{ctds:eq:Lure-T}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~9.14. -/)]
theorem loop_increments_multiplier_nonneg
    {C : Matrix (Fin m) (Fin n) ℝ} {D : Matrix (Fin m) (Fin q) ℝ}
    {Ψ : (Fin m → ℝ) → Fin q → ℝ} {u : (Fin n → ℝ) → Fin q → ℝ}
    {M : Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ}
    (hM : IsIncrMultiplier M Ψ)
    (hu : IsLoopSolution C D Ψ u)
    (x₁ x₂ : Fin n → ℝ) :
    0 ≤ Sum.elim (x₁ - x₂) (u x₁ - u x₂) ⬝ᵥ
      (((incrTransform C D)ᵀ * M * incrTransform C D) *ᵥ Sum.elim (x₁ - x₂) (u x₁ - u x₂)) := by
  -- the multiplier inequality of `M` at `yᵢ = C xᵢ + D u(xᵢ)`
  have h := hM.2 (C *ᵥ x₁ + D *ᵥ u x₁) (C *ᵥ x₂ + D *ᵥ u x₂)
  -- `u(xᵢ) = Ψ(yᵢ)`, so `ΔΨ = Δu`, and `[Δy; Δu] = T [Δx; Δu]`
  rw [← hu x₁, ← hu x₂, loop_increments_eq] at h
  rw [dotProduct_transpose_mul_mul_mulVec]
  exact h

/-- Along any solution of the loop, a nonnegative combination of the multiplier forms is
nonnegative: `[Δx; Δu]ᵀ (∑ⱼ λⱼ Tᵀ Mⱼ T) [Δx; Δu] ≥ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), proof of
Theorem 9.15(i). -/
@[blueprint "ctds:lemma:Lure-increments:weighted"
  (title := "Weighted multiplier inequality along the loop")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:lemma:Lure-increments:multiplier}, let
    $M_1, \dots, M_p$ each describe $\Psi$ (\cref{ctds:def:imm-vector}) and let
    $\lambda_1, \dots, \lambda_p \ge 0$.  For all $x_1, x_2 \in \mathbb{R}^n$, with
    $\Delta x = x_1 - x_2$ and $\Delta u = u(x_1) - u(x_2)$,
    \[ \begin{bmatrix} \Delta x \\ \Delta u \end{bmatrix}^\top
      \Bigl(\sum_{j=1}^p \lambda_j T^\top M_j T\Bigr)
      \begin{bmatrix} \Delta x \\ \Delta u \end{bmatrix} \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    proof of Theorem~9.15 (i). -/)]
theorem loop_increments_weighted_multiplier_nonneg
    {C : Matrix (Fin m) (Fin n) ℝ} {D : Matrix (Fin m) (Fin q) ℝ}
    {Ψ : (Fin m → ℝ) → Fin q → ℝ} {u : (Fin n → ℝ) → Fin q → ℝ}
    {M : Fin p → Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ} {lam : Fin p → ℝ}
    (hlam : ∀ j, 0 ≤ lam j)
    (hΨ : ∀ j, IsIncrMultiplier (M j) Ψ)
    (hu : IsLoopSolution C D Ψ u)
    (x₁ x₂ : Fin n → ℝ) :
    0 ≤ Sum.elim (x₁ - x₂) (u x₁ - u x₂) ⬝ᵥ
      ((∑ j, lam j • ((incrTransform C D)ᵀ * M j * incrTransform C D)) *ᵥ
        Sum.elim (x₁ - x₂) (u x₁ - u x₂)) := by
  -- induction on the set of indices: each added term is a nonnegative multiple of a
  -- nonnegative form
  suffices h : ∀ s : Finset (Fin p), 0 ≤ Sum.elim (x₁ - x₂) (u x₁ - u x₂) ⬝ᵥ
      ((∑ j ∈ s, lam j • ((incrTransform C D)ᵀ * M j * incrTransform C D)) *ᵥ
        Sum.elim (x₁ - x₂) (u x₁ - u x₂)) from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul,
      smul_eq_mul]
    exact add_nonneg
      (mul_nonneg (hlam j) (loop_increments_multiplier_nonneg (hΨ j) hu x₁ x₂)) ih

/-- Continuous-time absolute contractivity: if nonnegative multipliers `lam j` satisfy the
LMI `[PA + AᵀP + 2cP, PB; BᵀP, 0] + ∑ⱼ lamⱼ Tᵀ Mⱼ T ⪯ 0`, then the vector field
`x ↦ Ax + Bu(x)` is strongly infinitesimally contracting with rate `c` in `‖·‖_{2,P^{1/2}}`
for every nonlinearity `Ψ` described by `M₁, …, Mₚ` and every solution `u` of its loop.
Well-posedness is not needed: any solution map `u` will do.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 9.15(i). -/
@[blueprint "ctds:thm:absolute-contractivity:i-ct"
  (title := "Absolute contractivity in continuous time")
  (statement := /-- Let $A, P \in \mathbb{R}^{n \times n}$ with $P$ symmetric, $B \in
    \mathbb{R}^{n \times q}$, $C \in \mathbb{R}^{m \times n}$, $D \in \mathbb{R}^{m \times q}$ and
    $c \in \mathbb{R}$. Let $M_1, \dots, M_p \in \mathbb{R}^{(m+q) \times (m+q)}$ and $\lambda_1,
    \dots, \lambda_p \ge 0$ satisfy the LMI
    \[ \begin{bmatrix} P A + A^\top P + 2 c P & P B \\ B^\top P & 0 \end{bmatrix}
      + \sum_{j=1}^p \lambda_j T^\top M_j T \preceq 0 \]
    (\cref{def:lure-ctContractionMatrix}), with the increment transformation $T$
    (\cref{ctds:eq:Lure-T}).  Let $\Psi : \mathbb{R}^m \to \mathbb{R}^q$ be described by
    $M_1, \dots, M_p$ (\cref{ctds:def:imm-vector}) and let $u$ solve the implicit loop
    (\cref{def:lure-isLoopSolution}).  Then $f(x) = A x + B u(x)$ satisfies
    \[ \bigl(f(x_1) - f(x_2)\bigr)^\top P (x_1 - x_2) \le -c (x_1 - x_2)^\top P (x_1 - x_2)
      \qquad \text{for all } x_1, x_2 \in \mathbb{R}^n. \]
    For $P \succ 0$ this is the incremental inequality of strong infinitesimal contractivity with
    rate $c$ in $\|\cdot\|_{2,P^{1/2}}$.  Well-posedness of $\Psi$
    (\cref{ctds:def:Lure:well-posed}) is not assumed, and any solution $u$ of the loop is allowed.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~9.15 (i). -/)]
theorem absoluteContractivity_ct
    {A P : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin q) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {D : Matrix (Fin m) (Fin q) ℝ}
    {M : Fin p → Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ} {lam : Fin p → ℝ} {c : ℝ}
    {Ψ : (Fin m → ℝ) → Fin q → ℝ} {u : (Fin n → ℝ) → Fin q → ℝ}
    (hP : P.IsSymm)
    (hlam : ∀ j, 0 ≤ lam j)
    (hLMI : (-(ctContractionMatrix A P B c +
      ∑ j, lam j • ((incrTransform C D)ᵀ * M j * incrTransform C D))).PosSemidef)
    (hΨ : ∀ j, IsIncrMultiplier (M j) Ψ)
    (hu : IsLoopSolution C D Ψ u)
    (x₁ x₂ : Fin n → ℝ) :
    (implicitLureField A B u x₁ - implicitLureField A B u x₂) ⬝ᵥ (P *ᵥ (x₁ - x₂)) ≤
      -c * ((x₁ - x₂) ⬝ᵥ (P *ᵥ (x₁ - x₂))) := by
  -- the weighted sum of the multiplier forms at `[Δx; Δu]` is nonnegative
  have hmult := loop_increments_weighted_multiplier_nonneg hlam hΨ hu x₁ x₂
  -- evaluate the LMI at `[Δx; Δu]`: the contraction form plus `hmult` is nonpositive
  have h := hLMI.dotProduct_mulVec_nonneg (Sum.elim (x₁ - x₂) (u x₁ - u x₂))
  rw [star_trivial, neg_mulVec, dotProduct_neg, add_mulVec, dotProduct_add,
    ctContractionMatrix_form hP] at h
  -- the increment of the vector field is `AΔx + BΔu`
  rw [implicitLureField_sub]
  linarith

/-- Discrete-time absolute contractivity: if nonnegative multipliers `lam j` satisfy the LMI
`[AᵀPA - ρ²P, AᵀPB; BᵀPA, BᵀPB] + ∑ⱼ lamⱼ Tᵀ Mⱼ T ⪯ 0`, then the map `x ↦ Ax + Bu(x)`
satisfies the squared contraction inequality with factor `ρ` in `‖·‖_{2,P^{1/2}}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 9.15(i). -/
@[blueprint "ctds:thm:absolute-contractivity:i-dt"
  (title := "Absolute contractivity in discrete time")
  (statement := /-- Let $A, P \in \mathbb{R}^{n \times n}$, $B \in \mathbb{R}^{n \times q}$,
    $C \in \mathbb{R}^{m \times n}$, $D \in \mathbb{R}^{m \times q}$ and $\rho \in \mathbb{R}$.  Let
    $M_1, \dots, M_p \in \mathbb{R}^{(m+q) \times (m+q)}$ and $\lambda_1, \dots, \lambda_p \ge 0$
    satisfy the LMI
    \[ \begin{bmatrix} A^\top P A - \rho^2 P & A^\top P B \\ B^\top P A & B^\top P B \end{bmatrix}
      + \sum_{j=1}^p \lambda_j T^\top M_j T \preceq 0 \]
    (\cref{def:lure-dtContractionMatrix}), with the increment transformation $T$
    (\cref{ctds:eq:Lure-T}).  Let $\Psi : \mathbb{R}^m \to \mathbb{R}^q$ be described by
    $M_1, \dots, M_p$ (\cref{ctds:def:imm-vector}) and let $u$ solve the implicit loop
    (\cref{def:lure-isLoopSolution}).  Then $f(x) = A x + B u(x)$ satisfies
    \[ \bigl(f(x_1) - f(x_2)\bigr)^\top P \bigl(f(x_1) - f(x_2)\bigr)
      \le \rho^2 (x_1 - x_2)^\top P (x_1 - x_2) \qquad \text{for all } x_1, x_2 \in \mathbb{R}^n, \]
    the squared incremental inequality of strong contractivity with factor $\rho$ in
    $\|\cdot\|_{2,P^{1/2}}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~9.15 (i). -/)]
theorem absoluteContractivity_dt_sq
    {A P : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin q) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {D : Matrix (Fin m) (Fin q) ℝ}
    {M : Fin p → Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ} {lam : Fin p → ℝ} {ρ : ℝ}
    {Ψ : (Fin m → ℝ) → Fin q → ℝ} {u : (Fin n → ℝ) → Fin q → ℝ}
    (hlam : ∀ j, 0 ≤ lam j)
    (hLMI : (-(dtContractionMatrix A P B ρ +
      ∑ j, lam j • ((incrTransform C D)ᵀ * M j * incrTransform C D))).PosSemidef)
    (hΨ : ∀ j, IsIncrMultiplier (M j) Ψ)
    (hu : IsLoopSolution C D Ψ u)
    (x₁ x₂ : Fin n → ℝ) :
    (implicitLureField A B u x₁ - implicitLureField A B u x₂) ⬝ᵥ
        (P *ᵥ (implicitLureField A B u x₁ - implicitLureField A B u x₂)) ≤
      ρ ^ 2 * ((x₁ - x₂) ⬝ᵥ (P *ᵥ (x₁ - x₂))) := by
  -- the weighted sum of the multiplier forms at `[Δx; Δu]` is nonnegative
  have hmult := loop_increments_weighted_multiplier_nonneg hlam hΨ hu x₁ x₂
  -- evaluate the LMI at `[Δx; Δu]`: the contraction form plus `hmult` is nonpositive
  have h := hLMI.dotProduct_mulVec_nonneg (Sum.elim (x₁ - x₂) (u x₁ - u x₂))
  rw [star_trivial, neg_mulVec, dotProduct_neg, add_mulVec, dotProduct_add,
    dtContractionMatrix_form] at h
  -- the increment of the map is `AΔx + BΔu`
  rw [implicitLureField_sub]
  linarith

/-- Discrete-time absolute contractivity in norm form: under the discrete-time LMI with
`ρ ≥ 0`, `‖f x₁ - f x₂‖_{2,P^{1/2}} ≤ ρ ‖x₁ - x₂‖_{2,P^{1/2}}` for `f x = Ax + Bu(x)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 9.15(i). -/
@[blueprint "ctds:thm:absolute-contractivity:i-dt-norm"
  (title := "Absolute contractivity in discrete time, norm form")
  (statement := /-- In the setting of \cref{ctds:thm:absolute-contractivity:i-dt}, let $P \succ 0$
    and $\rho \ge 0$.
    Then $f(x) = A x + B u(x)$ satisfies
    \[ \|f(x_1) - f(x_2)\|_{2,P^{1/2}} \le \rho \|x_1 - x_2\|_{2,P^{1/2}}
      \qquad \text{for all } x_1, x_2 \in \mathbb{R}^n, \]
    with the weighted norm of \cref{def:vectorNorm-weightedEuclidean}.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~9.15 (i). -/)]
theorem absoluteContractivity_dt
    {A P : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin q) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {D : Matrix (Fin m) (Fin q) ℝ}
    {M : Fin p → Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ} {lam : Fin p → ℝ} {ρ : ℝ}
    {Ψ : (Fin m → ℝ) → Fin q → ℝ} {u : (Fin n → ℝ) → Fin q → ℝ}
    (hP : P.PosDef)
    (hρ : 0 ≤ ρ)
    (hlam : ∀ j, 0 ≤ lam j)
    (hLMI : (-(dtContractionMatrix A P B ρ +
      ∑ j, lam j • ((incrTransform C D)ᵀ * M j * incrTransform C D))).PosSemidef)
    (hΨ : ∀ j, IsIncrMultiplier (M j) Ψ)
    (hu : IsLoopSolution C D Ψ u)
    (x₁ x₂ : Fin n → ℝ) :
    weightedEuclidean hP (implicitLureField A B u x₁ - implicitLureField A B u x₂) ≤
      ρ * weightedEuclidean hP (x₁ - x₂) := by
  -- the squared inequality `Δfᵀ P Δf ≤ ρ² Δxᵀ P Δx`
  have hsq := absoluteContractivity_dt_sq hlam hLMI hΨ hu x₁ x₂
  -- take square roots, using `ρ ≥ 0`
  calc weightedEuclidean hP (implicitLureField A B u x₁ - implicitLureField A B u x₂)
      ≤ Real.sqrt (ρ ^ 2 * ((x₁ - x₂) ⬝ᵥ (P *ᵥ (x₁ - x₂)))) := by
        rw [VectorNorm.weightedEuclidean_apply]
        exact Real.sqrt_le_sqrt hsq
    _ = ρ * weightedEuclidean hP (x₁ - x₂) := by
        rw [Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ, VectorNorm.weightedEuclidean_apply]

/-- Storage-function dissipation inequality: with `V(x) = ½ xᵀPx` and
`V̇(x, u) = xᵀP(Ax + Bu)`, the explicit absolute contractivity LMI
`[PA + AᵀP + 2cP, PB; BᵀP, 0] + λ [C, 0; 0, I_q]ᵀ M [C, 0; 0, I_q] ⪯ 0` holds if and only if
`V̇(x, u) + 2cV(x) ≤ -(λ/2) [y; u]ᵀ M [y; u]` with `y = Cx`, for all `x` and `u`.
Only the symmetry of `P` and `M` is used: neither `P ≻ 0` nor `c > 0` is needed.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 9.21. -/
@[blueprint "ctds:lemma:Lure-dissipation"
  (title := "The absolute contractivity LMI as a dissipation inequality")
  (latexEnv := "lemma")
  (statement := /-- Let $A, P \in \mathbb{R}^{n \times n}$ with $P$ symmetric, $B \in
    \mathbb{R}^{n \times q}$, $C \in \mathbb{R}^{m \times n}$, $M \in
    \mathbb{R}^{(m+q) \times (m+q)}$ symmetric and $c, \lambda \in \mathbb{R}$. Let $V(x) =
    \frac{1}{2} x^\top P x$ and $\dot V(x, u) = x^\top P (A x + B u)$. The LMI
    \[ \begin{bmatrix} P A + A^\top P + 2 c P & P B \\ B^\top P & 0 \end{bmatrix}
      + \lambda \begin{bmatrix} C & 0 \\ 0 & I_q \end{bmatrix}^\top M
      \begin{bmatrix} C & 0 \\ 0 & I_q \end{bmatrix} \preceq 0 \]
    (\cref{def:lure-ctContractionMatrix}, \cref{ctds:eq:Lure-T}) holds if and only if
    \[ \dot V(x, u) + 2 c V(x) \le -\frac{\lambda}{2}
      \begin{bmatrix} C x \\ u \end{bmatrix}^\top M \begin{bmatrix} C x \\ u \end{bmatrix}
      \qquad \text{for all } x \in \mathbb{R}^n,\ u \in \mathbb{R}^q. \]
    Neither $P \succ 0$, nor $c > 0$, nor $\lambda \ge 0$ is assumed.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~9.21. -/)]
theorem lmi_iff_dissipation
    {A P : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin q) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {M : Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ}
    {c lam : ℝ}
    (hP : P.IsSymm)
    (hM : M.IsSymm) :
    (-(ctContractionMatrix A P B c +
        lam • ((incrTransform (q := q) C 0)ᵀ * M * incrTransform (q := q) C 0))).PosSemidef ↔
      ∀ (x : Fin n → ℝ) (u : Fin q → ℝ),
        x ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u)) + 2 * c * ((1 / 2) * (x ⬝ᵥ (P *ᵥ x))) ≤
          -(lam / 2) * (Sum.elim (C *ᵥ x) u ⬝ᵥ (M *ᵥ Sum.elim (C *ᵥ x) u)) := by
  -- symmetry of `P`: `aᵀ P b = bᵀ P a`
  have hsym : ∀ a b : Fin n → ℝ, a ⬝ᵥ (P *ᵥ b) = b ⬝ᵥ (P *ᵥ a) := by
    intro a b
    rw [dotProduct_mulVec, ← mulVec_transpose, hP.eq, dotProduct_comm]
  -- the form of the LMI matrix at `[x; u]` is `2 (V̇ + 2cV) + λ [y; u]ᵀ M [y; u]`
  have key : ∀ (x : Fin n → ℝ) (u : Fin q → ℝ),
      Sum.elim x u ⬝ᵥ ((ctContractionMatrix A P B c +
          lam • ((incrTransform (q := q) C 0)ᵀ * M * incrTransform (q := q) C 0)) *ᵥ Sum.elim x u) =
        2 * (x ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u)) + 2 * c * ((1 / 2) * (x ⬝ᵥ (P *ᵥ x)))) +
          lam * (Sum.elim (C *ᵥ x) u ⬝ᵥ (M *ᵥ Sum.elim (C *ᵥ x) u)) := by
    intro x u
    rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul,
      ctContractionMatrix_form hP, dotProduct_transpose_mul_mul_mulVec, incrTransform_mulVec,
      zero_mulVec, add_zero, hsym x (A *ᵥ x + B *ᵥ u)]
    ring
  -- the LMI matrix is symmetric
  have hN : (-(ctContractionMatrix A P B c +
      lam • ((incrTransform (q := q) C 0)ᵀ * M * incrTransform (q := q) C 0))).IsHermitian :=
    isHermitian_of_isSymm
      ((ctContractionMatrix_isSymm hP).add ((isSymm_transpose_mul_mul _ hM).smul lam)).neg
  constructor
  · -- evaluate the LMI at `[x; u]`
    intro hLMI x u
    have h := hLMI.dotProduct_mulVec_nonneg (Sum.elim x u)
    rw [star_trivial, neg_mulVec, dotProduct_neg, key] at h
    linarith
  · -- every vector of `ℝ^{n+m}` is a stacked vector `[x; u]`
    intro h
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hN fun v ↦ ?_
    rw [← Sum.elim_comp_inl_inr v, star_trivial, neg_mulVec, dotProduct_neg, key]
    linarith [h (v ∘ Sum.inl) (v ∘ Sum.inr)]

/-- The upper-left block of the absolute contractivity LMI gives
`PA + AᵀP + 2cP ⪯ -λ CᵀM₁₁C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 9.16(i). -/
@[blueprint "ctds:rem:M11-sign:block"
  (title := "Upper-left block of the absolute contractivity LMI")
  (statement := /-- Let $A, P \in \mathbb{R}^{n \times n}$ with $P$ symmetric, $B \in
    \mathbb{R}^{n \times q}$, $C \in \mathbb{R}^{m \times n}$, $D \in \mathbb{R}^{m \times q}$, $c,
    \lambda \in \mathbb{R}$, and let $M \in \mathbb{R}^{(m+q) \times (m+q)}$ be symmetric with
    upper-left block $M_{11} \in \mathbb{R}^{m \times m}$. If
    \[ \begin{bmatrix} P A + A^\top P + 2 c P & P B \\ B^\top P & 0 \end{bmatrix}
      + \lambda T^\top M T \preceq 0 \]
    (\cref{def:lure-ctContractionMatrix}, \cref{ctds:eq:Lure-T}), then
    \[ P A + A^\top P + 2 c P \preceq -\lambda C^\top M_{11} C. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~9.16 (i). -/)]
theorem lmi_upperLeft
    {A P : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin q) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {D : Matrix (Fin m) (Fin q) ℝ}
    {M : Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ} {c lam : ℝ}
    (hP : P.IsSymm)
    (hM : M.IsSymm)
    (hLMI : (-(ctContractionMatrix A P B c +
      lam • ((incrTransform C D)ᵀ * M * incrTransform C D))).PosSemidef) :
    (-(P * A + Aᵀ * P + (2 * c) • P + lam • (Cᵀ * M.toBlocks₁₁ * C))).PosSemidef := by
  -- a principal block of a negative semidefinite matrix: evaluate the LMI at `[x; 0]`
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_of_isSymm
    ((isSymm_lyapunov hP A c).add ((isSymm_transpose_mul_mul C (isSymm_toBlocks₁₁ hM)).smul
      lam)).neg) fun x ↦ ?_
  have h := hLMI.dotProduct_mulVec_nonneg (Sum.elim x (0 : Fin q → ℝ))
  rw [star_trivial, neg_mulVec, dotProduct_neg, add_mulVec, dotProduct_add, smul_mulVec,
    dotProduct_smul, smul_eq_mul, ctContractionMatrix_form hP,
    dotProduct_transpose_mul_mul_mulVec, incrTransform_mulVec] at h
  simp only [mulVec_zero, add_zero, dotProduct_mulVec_sumElim_zero] at h
  rw [star_trivial, neg_mulVec, dotProduct_neg, add_mulVec, dotProduct_add, smul_mulVec,
    dotProduct_smul, smul_eq_mul, dotProduct_lyapunov_mulVec hP,
    dotProduct_transpose_mul_mul_mulVec]
  linarith

/-- If `M₁₁ ⪰ 0` and `λ ≥ 0`, the absolute contractivity LMI forces contractivity of the
linear part: `PA + AᵀP + 2cP ⪯ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 9.16(i). -/
@[blueprint "ctds:rem:M11-sign:linear-part"
  (title := "Contractivity of the linear part")
  (statement := /-- In the setting of \cref{ctds:rem:M11-sign:block}, if moreover $\lambda \ge 0$
    and $M_{11} \succeq 0$, then $P A + A^\top P + 2 c P \preceq 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~9.16 (i). -/)]
theorem lmi_linearPart
    {A P : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin q) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {D : Matrix (Fin m) (Fin q) ℝ}
    {M : Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ} {c lam : ℝ}
    (hP : P.IsSymm)
    (hM : M.IsSymm)
    (hlam : 0 ≤ lam)
    (hM₁₁ : M.toBlocks₁₁.PosSemidef)
    (hLMI : (-(ctContractionMatrix A P B c +
      lam • ((incrTransform C D)ᵀ * M * incrTransform C D))).PosSemidef) :
    (-(P * A + Aᵀ * P + (2 * c) • P)).PosSemidef := by
  -- add `λ CᵀM₁₁C ⪰ 0` to the upper-left block `-(PA + AᵀP + 2cP + λ CᵀM₁₁C) ⪰ 0`
  have h := (lmi_upperLeft hP hM hLMI).add ((hM₁₁.conjTranspose_mul_mul_same C).smul hlam)
  rwa [conjTranspose_eq_transpose_of_trivial, neg_add, neg_add_cancel_right] at h

/-- Time-varying implicit Lur'e systems: if at each time `t` the continuous-time LMI holds
with `A(t)`, `B(t)` and multipliers `λⱼ(t) ≥ 0`, then the vector field
`x ↦ A(t)x + B(t)u(t, x) + w(t)` is strongly infinitesimally contracting with rate `c` in
`‖·‖_{2,P^{1/2}}` at each time.  Continuity in time is not needed for this inequality.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 9.19. -/
@[blueprint "ctds:cor:Lure-time-varying"
  (title := "Time-varying Lur'e systems in continuous time")
  (latexEnv := "corollary")
  (statement := /-- Let $P \in \mathbb{R}^{n \times n}$ be symmetric, $C \in
    \mathbb{R}^{m \times n}$, $D \in \mathbb{R}^{m \times q}$, $c \in \mathbb{R}$ and $M_1, \dots,
    M_p \in \mathbb{R}^{(m+q) \times (m+q)}$. For $t \in \mathbb{R}$, let $A(t) \in
    \mathbb{R}^{n \times n}$, $B(t) \in \mathbb{R}^{n \times q}$, $w(t) \in \mathbb{R}^n$ and
    $\lambda_j(t) \ge 0$ satisfy the LMI of \cref{ctds:thm:absolute-contractivity:i-ct} with $A(t)$,
    $B(t)$ and $\lambda_j(t)$, let $\Psi(t, \cdot)$ be described by $M_1, \dots, M_p$
    (\cref{ctds:def:imm-vector}), and let $u(t, \cdot)$ solve the implicit loop of $\Psi(t, \cdot)$
    (\cref{def:lure-isLoopSolution}). Then, at each time $t$, the vector field $f(t, x) = A(t) x +
    B(t) u(t, x) + w(t)$ satisfies
    \[ \bigl(f(t, x_1) - f(t, x_2)\bigr)^\top P (x_1 - x_2)
      \le -c (x_1 - x_2)^\top P (x_1 - x_2) \qquad \text{for all } x_1, x_2 \in \mathbb{R}^n. \]
    No continuity in time is assumed.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Corollary~9.19. -/)]
theorem absoluteContractivity_ct_timeVarying
    {P : Matrix (Fin n) (Fin n) ℝ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin q) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {D : Matrix (Fin m) (Fin q) ℝ}
    {M : Fin p → Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ} {lam : ℝ → Fin p → ℝ} {c : ℝ}
    {w : ℝ → Fin n → ℝ} {Ψ : ℝ → (Fin m → ℝ) → Fin q → ℝ}
    {u : ℝ → (Fin n → ℝ) → Fin q → ℝ}
    (hP : P.IsSymm)
    (hlam : ∀ t j, 0 ≤ lam t j)
    (hLMI : ∀ t, (-(ctContractionMatrix (A t) P (B t) c +
      ∑ j, lam t j • ((incrTransform C D)ᵀ * M j * incrTransform C D))).PosSemidef)
    (hΨ : ∀ t j, IsIncrMultiplier (M j) (Ψ t))
    (hu : ∀ t, IsLoopSolution C D (Ψ t) (u t))
    (t : ℝ)
    (x₁ x₂ : Fin n → ℝ) :
    (implicitLureField (A t) (B t) (u t) x₁ + w t -
        (implicitLureField (A t) (B t) (u t) x₂ + w t)) ⬝ᵥ
        (P *ᵥ (x₁ - x₂)) ≤
      -c * ((x₁ - x₂) ⬝ᵥ (P *ᵥ (x₁ - x₂))) := by
  -- the input `w(t)` does not depend on the state, so it cancels in the increment
  rw [add_sub_add_right_eq_sub]
  -- Theorem 9.15(i) at the fixed time `t`, with `A(t)`, `B(t)`, `Ψ(t, ·)` and `u(t, ·)`
  exact absoluteContractivity_ct (A := A t) (B := B t) (lam := lam t) (Ψ := Ψ t) (u := u t)
    hP (hlam t) (hLMI t) (hΨ t) (hu t) x₁ x₂

/-- Time-varying implicit Lur'e systems in discrete time: if at each time `k` the
discrete-time LMI holds with `A(k)`, `B(k)`, multipliers `λⱼ(k) ≥ 0` and `ρ ≥ 0`, then
each map `x ↦ A(k)x + B(k)u(k, x) + w(k)` is a contraction with factor `ρ` in
`‖·‖_{2,P^{1/2}}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 9.20(i). -/
@[blueprint "ctds:rem:Lure-time-varying:discrete"
  (title := "Time-varying Lur'e systems in discrete time")
  (statement := /-- Let $P \in \mathbb{R}^{n \times n}$ be positive definite, $C \in
    \mathbb{R}^{m \times n}$, $D \in \mathbb{R}^{m \times q}$, $\rho \ge 0$ and
    $M_1, \dots, M_p \in \mathbb{R}^{(m+q) \times (m+q)}$.  For $k \in \mathbb{N}$, let
    $A(k) \in \mathbb{R}^{n \times n}$, $B(k) \in \mathbb{R}^{n \times q}$,
    $w(k) \in \mathbb{R}^n$ and $\lambda_j(k) \ge 0$ satisfy the LMI of
    \cref{ctds:thm:absolute-contractivity:i-dt} with $A(k)$, $B(k)$ and $\lambda_j(k)$, let
    $\Psi(k, \cdot)$ be described by $M_1, \dots, M_p$ (\cref{ctds:def:imm-vector}), and let
    $u(k, \cdot)$ solve the implicit loop of $\Psi(k, \cdot)$ (\cref{def:lure-isLoopSolution}).
    Then, at each time $k$, the map $f(k, x) = A(k) x + B(k) u(k, x) + w(k)$ satisfies
    \[ \|f(k, x_1) - f(k, x_2)\|_{2,P^{1/2}} \le \rho \|x_1 - x_2\|_{2,P^{1/2}}
      \qquad \text{for all } x_1, x_2 \in \mathbb{R}^n \]
    (\cref{def:vectorNorm-weightedEuclidean}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~9.20 (i). -/)]
theorem absoluteContractivity_dt_timeVarying
    {P : Matrix (Fin n) (Fin n) ℝ} {A : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℕ → Matrix (Fin n) (Fin q) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {D : Matrix (Fin m) (Fin q) ℝ}
    {M : Fin p → Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ} {lam : ℕ → Fin p → ℝ} {ρ : ℝ}
    {w : ℕ → Fin n → ℝ} {Ψ : ℕ → (Fin m → ℝ) → Fin q → ℝ}
    {u : ℕ → (Fin n → ℝ) → Fin q → ℝ}
    (hP : P.PosDef)
    (hρ : 0 ≤ ρ)
    (hlam : ∀ k j, 0 ≤ lam k j)
    (hLMI : ∀ k, (-(dtContractionMatrix (A k) P (B k) ρ +
      ∑ j, lam k j • ((incrTransform C D)ᵀ * M j * incrTransform C D))).PosSemidef)
    (hΨ : ∀ k j, IsIncrMultiplier (M j) (Ψ k))
    (hu : ∀ k, IsLoopSolution C D (Ψ k) (u k))
    (k : ℕ)
    (x₁ x₂ : Fin n → ℝ) :
    weightedEuclidean hP (implicitLureField (A k) (B k) (u k) x₁ + w k -
        (implicitLureField (A k) (B k) (u k) x₂ + w k)) ≤
      ρ * weightedEuclidean hP (x₁ - x₂) := by
  -- the additive input `w(k)` cancels in the increment of the map
  rw [add_sub_add_right_eq_sub]
  -- the time-invariant theorem at the frozen time `k`
  exact absoluteContractivity_dt hP hρ (hlam k) (hLMI k) (hΨ k) (hu k) x₁ x₂

/-- Time-varying metric in discrete time: if at each time `k` the LMI with first matrix
`[A(k) B(k)]ᵀ P(k+1) [A(k) B(k)] - diag(ρ²P(k), 0)` holds, then two solutions satisfy
`Δx(k)ᵀ P(k) Δx(k) ≤ ρ^{2(k-j)} Δx(j)ᵀ P(j) Δx(j)` for `k ≥ j`, the squared form of the
bound of the book.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 9.20(iii). -/
@[blueprint "ctds:rem:Lure-time-varying:metric-dt"
  (title := "Time-varying metric in discrete time")
  (statement := /-- Let $C \in \mathbb{R}^{m \times n}$, $D \in \mathbb{R}^{m \times q}$, $\rho \in
    \mathbb{R}$ and $M_1, \dots, M_p \in \mathbb{R}^{(m+q) \times (m+q)}$. For $k \in \mathbb{N}$,
    let $P(k), A(k) \in \mathbb{R}^{n \times n}$, $B(k) \in \mathbb{R}^{n \times q}$, $w(k) \in
    \mathbb{R}^n$ and $\lambda_j(k) \ge 0$ satisfy
    \[ \begin{bmatrix} A(k)^\top P(k+1) A(k) - \rho^2 P(k) & A(k)^\top P(k+1) B(k) \\
      B(k)^\top P(k+1) A(k) & B(k)^\top P(k+1) B(k) \end{bmatrix}
      + \sum_{j=1}^p \lambda_j(k) T^\top M_j T \preceq 0, \]
    with the increment transformation $T$ (\cref{ctds:eq:Lure-T}).  Let $\Psi(k, \cdot)$ be
    described by $M_1, \dots, M_p$ (\cref{ctds:def:imm-vector}) and let $u(k, \cdot)$ solve the
    implicit loop of $\Psi(k, \cdot)$ (\cref{def:lure-isLoopSolution}).  If $x_1$ and $x_2$ satisfy
    $x(k+1) = A(k) x(k) + B(k) u\bigl(k, x(k)\bigr) + w(k)$ for all $k$, then, with
    $\Delta x = x_1 - x_2$,
    \[ \Delta x(k)^\top P(k) \Delta x(k) \le \rho^{2(k - k_0)} \Delta x(k_0)^\top P(k_0)
      \Delta x(k_0) \qquad \text{for all } k \ge k_0. \]
    This is the squared form of the bound of the book.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~9.20 (iii). -/)]
theorem timeVaryingMetric_dt
    {P : ℕ → Matrix (Fin n) (Fin n) ℝ} {A : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℕ → Matrix (Fin n) (Fin q) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {D : Matrix (Fin m) (Fin q) ℝ}
    {M : Fin p → Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ} {lam : ℕ → Fin p → ℝ} {ρ : ℝ}
    {w : ℕ → Fin n → ℝ} {Ψ : ℕ → (Fin m → ℝ) → Fin q → ℝ}
    {u : ℕ → (Fin n → ℝ) → Fin q → ℝ}
    (hlam : ∀ k j, 0 ≤ lam k j)
    (hLMI : ∀ k, (-(fromBlocks ((A k)ᵀ * P (k + 1) * A k - (ρ ^ 2) • P k)
        ((A k)ᵀ * P (k + 1) * B k) ((B k)ᵀ * P (k + 1) * A k) ((B k)ᵀ * P (k + 1) * B k) +
      ∑ j, lam k j • ((incrTransform C D)ᵀ * M j * incrTransform C D))).PosSemidef)
    (hΨ : ∀ k j, IsIncrMultiplier (M j) (Ψ k))
    (hu : ∀ k, IsLoopSolution C D (Ψ k) (u k))
    {x₁ x₂ : ℕ → Fin n → ℝ}
    (hx₁ : ∀ k, x₁ (k + 1) = implicitLureField (A k) (B k) (u k) (x₁ k) + w k)
    (hx₂ : ∀ k, x₂ (k + 1) = implicitLureField (A k) (B k) (u k) (x₂ k) + w k)
    {j k : ℕ}
    (hjk : j ≤ k) :
    (x₁ k - x₂ k) ⬝ᵥ (P k *ᵥ (x₁ k - x₂ k)) ≤
      ρ ^ (2 * (k - j)) * ((x₁ j - x₂ j) ⬝ᵥ (P j *ᵥ (x₁ j - x₂ j))) := by
  -- the form of `[X Y]ᵀ R [X Y] - diag(ρ² S, 0)` at `[a; b]` is
  -- `(Xa + Yb)ᵀ R (Xa + Yb) - ρ² aᵀ S a`
  have hform : ∀ (R S X : Matrix (Fin n) (Fin n) ℝ) (Y : Matrix (Fin n) (Fin q) ℝ)
      (a : Fin n → ℝ) (b : Fin q → ℝ),
      Sum.elim a b ⬝ᵥ
          (fromBlocks (Xᵀ * R * X - (ρ ^ 2) • S) (Xᵀ * R * Y) (Yᵀ * R * X) (Yᵀ * R * Y) *ᵥ
            Sum.elim a b) =
        (X *ᵥ a + Y *ᵥ b) ⬝ᵥ (R *ᵥ (X *ᵥ a + Y *ᵥ b)) - ρ ^ 2 * (a ⬝ᵥ (S *ᵥ a)) := by
    intro R S X Y a b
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
  -- one step: `Δx(i+1)ᵀ P(i+1) Δx(i+1) ≤ ρ² Δx(i)ᵀ P(i) Δx(i)`
  have step : ∀ i : ℕ,
      (x₁ (i + 1) - x₂ (i + 1)) ⬝ᵥ (P (i + 1) *ᵥ (x₁ (i + 1) - x₂ (i + 1))) ≤
        ρ ^ 2 * ((x₁ i - x₂ i) ⬝ᵥ (P i *ᵥ (x₁ i - x₂ i))) := by
    intro i
    -- the weighted sum of the multiplier forms at `[Δx; Δu]` is nonnegative
    have hmult := loop_increments_weighted_multiplier_nonneg (lam := lam i)
      (hlam i) (hΨ i) (hu i) (x₁ i) (x₂ i)
    -- evaluate the LMI at `[Δx; Δu]`
    have h := (hLMI i).dotProduct_mulVec_nonneg
      (Sum.elim (x₁ i - x₂ i) (u i (x₁ i) - u i (x₂ i)))
    rw [star_trivial, neg_mulVec, dotProduct_neg, add_mulVec, dotProduct_add, hform] at h
    -- the increment of the map is `AΔx + BΔu`: the input `w` cancels
    have hΔ : x₁ (i + 1) - x₂ (i + 1) =
        A i *ᵥ (x₁ i - x₂ i) + B i *ᵥ (u i (x₁ i) - u i (x₂ i)) := by
      rw [hx₁ i, hx₂ i, add_sub_add_right_eq_sub, implicitLureField_sub]
    rw [hΔ]
    linarith
  -- iterate the one-step bound `d` times from time `j`
  have main : ∀ d : ℕ,
      (x₁ (j + d) - x₂ (j + d)) ⬝ᵥ (P (j + d) *ᵥ (x₁ (j + d) - x₂ (j + d))) ≤
        ρ ^ (2 * d) * ((x₁ j - x₂ j) ⬝ᵥ (P j *ᵥ (x₁ j - x₂ j))) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      calc _ ≤ ρ ^ 2 * ((x₁ (j + d) - x₂ (j + d)) ⬝ᵥ
              (P (j + d) *ᵥ (x₁ (j + d) - x₂ (j + d)))) := step (j + d)
        _ ≤ ρ ^ 2 * (ρ ^ (2 * d) * ((x₁ j - x₂ j) ⬝ᵥ (P j *ᵥ (x₁ j - x₂ j)))) :=
            mul_le_mul_of_nonneg_left ih (sq_nonneg ρ)
        _ = _ := by ring
  -- write `k = j + d`
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [Nat.add_sub_cancel_left]
  exact main d

/-- Time-varying metric in continuous time: let `P(t)` be symmetric with entrywise
derivative `Ṗ(t)`.  If at each time the continuous-time LMI with `Ṗ(t)` added to its
upper-left block holds, then two solutions satisfy
`Δx(t)ᵀ P(t) Δx(t) ≤ e^{-2c(t-s)} Δx(s)ᵀ P(s) Δx(s)` for `t ≥ s`, the squared form of the
bound of the book.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 9.20(iii). -/
@[blueprint "ctds:rem:Lure-time-varying:metric-ct"
  (title := "Time-varying metric in continuous time")
  (statement := /-- Let $C \in \mathbb{R}^{m \times n}$, $D \in \mathbb{R}^{m \times q}$, $c \in
    \mathbb{R}$ and $M_1, \dots, M_p \in \mathbb{R}^{(m+q) \times (m+q)}$. For $t \in \mathbb{R}$,
    let $P(t) \in \mathbb{R}^{n \times n}$ be symmetric and entrywise differentiable with derivative
    $\dot P(t)$, and let $A(t) \in \mathbb{R}^{n \times n}$, $B(t) \in \mathbb{R}^{n \times q}$,
    $w(t) \in \mathbb{R}^n$ and $\lambda_j(t) \ge 0$ satisfy
    \[ \begin{bmatrix} P(t) A(t) + A(t)^\top P(t) + 2 c P(t) + \dot P(t) & P(t) B(t) \\
      B(t)^\top P(t) & 0 \end{bmatrix} + \sum_{j=1}^p \lambda_j(t) T^\top M_j T \preceq 0 \]
    (\cref{def:lure-ctContractionMatrix}, \cref{ctds:eq:Lure-T}).  Let $\Psi(t, \cdot)$ be
    described by $M_1, \dots, M_p$ (\cref{ctds:def:imm-vector}) and let $u(t, \cdot)$ solve the
    implicit loop of $\Psi(t, \cdot)$ (\cref{def:lure-isLoopSolution}).  If $x_1$ and $x_2$ are
    differentiable with $\dot x(t) = A(t) x(t) + B(t) u\bigl(t, x(t)\bigr) + w(t)$ for all
    $t \in \mathbb{R}$, then, with $\Delta x = x_1 - x_2$,
    \[ \Delta x(t)^\top P(t) \Delta x(t) \le e^{-2c(t - s)} \Delta x(s)^\top P(s) \Delta x(s)
      \qquad \text{for all } s \le t. \]
    This is the squared form of the bound of the book.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~9.20 (iii). -/)]
theorem timeVaryingMetric_ct
    {P P' : ℝ → Matrix (Fin n) (Fin n) ℝ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin q) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {D : Matrix (Fin m) (Fin q) ℝ}
    {M : Fin p → Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ} {lam : ℝ → Fin p → ℝ} {c : ℝ}
    {w : ℝ → Fin n → ℝ} {Ψ : ℝ → (Fin m → ℝ) → Fin q → ℝ}
    {u : ℝ → (Fin n → ℝ) → Fin q → ℝ}
    (hPs : ∀ t, (P t).IsSymm)
    (hPd : ∀ t i j, HasDerivAt (fun s ↦ P s i j) (P' t i j) t)
    (hlam : ∀ t j, 0 ≤ lam t j)
    (hLMI : ∀ t, (-(ctContractionMatrix (A t) (P t) (B t) c + fromBlocks (P' t) 0 0 0 +
      ∑ j, lam t j • ((incrTransform C D)ᵀ * M j * incrTransform C D))).PosSemidef)
    (hΨ : ∀ t j, IsIncrMultiplier (M j) (Ψ t))
    (hu : ∀ t, IsLoopSolution C D (Ψ t) (u t))
    {x₁ x₂ : ℝ → Fin n → ℝ}
    (hx₁ : ∀ t, HasDerivAt x₁ (implicitLureField (A t) (B t) (u t) (x₁ t) + w t) t)
    (hx₂ : ∀ t, HasDerivAt x₂ (implicitLureField (A t) (B t) (u t) (x₂ t) + w t) t)
    {s t : ℝ}
    (hst : s ≤ t) :
    (x₁ t - x₂ t) ⬝ᵥ (P t *ᵥ (x₁ t - x₂ t)) ≤
      Real.exp (-2 * c * (t - s)) * ((x₁ s - x₂ s) ⬝ᵥ (P s *ᵥ (x₁ s - x₂ s))) := by
  -- the increments `δ = x₁ - x₂`, `Δu = u(x₁) - u(x₂)` and the velocity `v = Aδ + BΔu` of `δ`
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ → Fin n → ℝ, ∀ τ, δ τ = x₁ τ - x₂ τ :=
    ⟨fun τ ↦ x₁ τ - x₂ τ, fun _ ↦ rfl⟩
  obtain ⟨Δu, hΔu⟩ : ∃ Δu : ℝ → Fin q → ℝ, ∀ τ, Δu τ = u τ (x₁ τ) - u τ (x₂ τ) :=
    ⟨fun τ ↦ u τ (x₁ τ) - u τ (x₂ τ), fun _ ↦ rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ → Fin n → ℝ, ∀ τ, v τ = A τ *ᵥ δ τ + B τ *ᵥ Δu τ :=
    ⟨fun τ ↦ A τ *ᵥ δ τ + B τ *ᵥ Δu τ, fun _ ↦ rfl⟩
  rw [← hδ t, ← hδ s]
  -- a finite sum of differentiable functions is differentiated term by term
  have hsum : ∀ (F : Fin n → ℝ → ℝ) (F' : Fin n → ℝ) (τ : ℝ),
      (∀ i, HasDerivAt (F i) (F' i) τ) →
      HasDerivAt (fun r ↦ ∑ i, F i r) (∑ i, F' i) τ :=
    fun _ _ _ h ↦ HasDerivAt.fun_sum fun i _ ↦ h i
  -- `δ̇ = v`, componentwise: the disturbance `w` cancels
  have hδ' : ∀ τ i, HasDerivAt (fun r ↦ δ r i) (v τ i) τ := by
    intro τ i
    simp only [hδ, Pi.sub_apply]
    refine ((hasDerivAt_pi.1 (hx₁ τ) i).sub (hasDerivAt_pi.1 (hx₂ τ) i)).congr_deriv ?_
    rw [hv τ, hδ τ, hΔu τ, mulVec_sub, mulVec_sub]
    simp only [implicitLureField, Pi.add_apply, Pi.sub_apply]
    ring
  -- `d/dt (P δ) = Ṗ δ + P v`, componentwise
  have hmv : ∀ τ i, HasDerivAt (fun r ↦ (P r *ᵥ δ r) i)
      ((P' τ *ᵥ δ τ + P τ *ᵥ v τ) i) τ := by
    intro τ i
    have h := hsum (fun j r ↦ P r i j * δ r j)
      (fun j ↦ P' τ i j * δ τ j + P τ i j * v τ j) τ
      (fun j ↦ (hPd τ i j).mul (hδ' τ j))
    have e : ∑ j, (P' τ i j * δ τ j + P τ i j * v τ j) =
        (P' τ *ᵥ δ τ + P τ *ᵥ v τ) i := by
      simp only [Pi.add_apply, mulVec, dotProduct, Finset.sum_add_distrib]
    exact h.congr_deriv e
  -- `d/dt (δᵀ P δ) = 2 vᵀ P δ + δᵀ Ṗ δ`
  have hV : ∀ τ, HasDerivAt (fun r ↦ δ r ⬝ᵥ (P r *ᵥ δ r))
      (2 * (v τ ⬝ᵥ (P τ *ᵥ δ τ)) + δ τ ⬝ᵥ (P' τ *ᵥ δ τ)) τ := by
    intro τ
    have h := hsum (fun i r ↦ δ r i * (P r *ᵥ δ r) i)
      (fun i ↦ v τ i * (P τ *ᵥ δ τ) i + δ τ i * (P' τ *ᵥ δ τ + P τ *ᵥ v τ) i) τ
      (fun i ↦ (hδ' τ i).mul (hmv τ i))
    have e : ∑ i, (v τ i * (P τ *ᵥ δ τ) i + δ τ i * (P' τ *ᵥ δ τ + P τ *ᵥ v τ) i) =
        2 * (v τ ⬝ᵥ (P τ *ᵥ δ τ)) + δ τ ⬝ᵥ (P' τ *ᵥ δ τ) := by
      calc ∑ i, (v τ i * (P τ *ᵥ δ τ) i + δ τ i * (P' τ *ᵥ δ τ + P τ *ᵥ v τ) i)
          = v τ ⬝ᵥ (P τ *ᵥ δ τ) + δ τ ⬝ᵥ (P' τ *ᵥ δ τ + P τ *ᵥ v τ) :=
            Finset.sum_add_distrib
        _ = 2 * (v τ ⬝ᵥ (P τ *ᵥ δ τ)) + δ τ ⬝ᵥ (P' τ *ᵥ δ τ) := by
            rw [dotProduct_add, (hPs τ).dotProduct_mulVec_comm (x := δ τ) (y := v τ)]
            ring
    exact h.congr_deriv e
  -- the LMI at `[δ; Δu]`, with the multiplier forms nonnegative, gives `V̇ ≤ -2c V`
  have hineq : ∀ τ, 2 * (v τ ⬝ᵥ (P τ *ᵥ δ τ)) + δ τ ⬝ᵥ (P' τ *ᵥ δ τ) ≤
      -(2 * c) * (δ τ ⬝ᵥ (P τ *ᵥ δ τ)) := by
    intro τ
    have hmult := loop_increments_weighted_multiplier_nonneg (hlam τ) (hΨ τ) (hu τ)
      (x₁ τ) (x₂ τ)
    rw [← hδ τ, ← hΔu τ] at hmult
    have h := (hLMI τ).dotProduct_mulVec_nonneg (Sum.elim (δ τ) (Δu τ))
    rw [star_trivial, neg_mulVec, dotProduct_neg, add_mulVec, dotProduct_add, add_mulVec,
      dotProduct_add, ctContractionMatrix_form (hPs τ), dotProduct_fromBlocks_mulVec] at h
    simp only [zero_mulVec, dotProduct_zero, add_zero] at h
    rw [hv τ]
    linarith
  -- hence `r ↦ e^{2cr} V(r)` has nonpositive derivative
  have hW : ∀ τ, HasDerivAt (fun r ↦ Real.exp (2 * c * r) * (δ r ⬝ᵥ (P r *ᵥ δ r)))
      (Real.exp (2 * c * τ) * (2 * c) * (δ τ ⬝ᵥ (P τ *ᵥ δ τ)) +
        Real.exp (2 * c * τ) * (2 * (v τ ⬝ᵥ (P τ *ᵥ δ τ)) + δ τ ⬝ᵥ (P' τ *ᵥ δ τ))) τ := by
    intro τ
    have h1 : HasDerivAt (fun r : ℝ ↦ 2 * c * r) (2 * c) τ :=
      ((hasDerivAt_id' τ).const_mul (2 * c)).congr_deriv (mul_one _)
    exact h1.exp.mul (hV τ)
  have hanti : Antitone (fun r ↦ Real.exp (2 * c * r) * (δ r ⬝ᵥ (P r *ᵥ δ r))) := by
    refine antitone_of_deriv_nonpos (fun τ ↦ (hW τ).differentiableAt) fun τ ↦ ?_
    rw [(hW τ).deriv]
    have h := mul_le_mul_of_nonneg_left (hineq τ) (Real.exp_pos (2 * c * τ)).le
    linarith
  -- compare the values at `s ≤ t` and divide by `e^{2ct}`
  have hts : Real.exp (2 * c * t) * (δ t ⬝ᵥ (P t *ᵥ δ t)) ≤
      Real.exp (2 * c * s) * (δ s ⬝ᵥ (P s *ᵥ δ s)) := hanti hst
  rw [show -2 * c * (t - s) = 2 * c * s - 2 * c * t by ring, Real.exp_sub, div_mul_eq_mul_div,
    le_div_iff₀ (Real.exp_pos _)]
  linarith

/-! ### Absolute contractivity of Lur'e systems in the language of systems

The implicit Lur'e vector field `implicitLureField A B u` as the state equation of a
`ContinuousSystem` or a `DiscreteSystem` on `ℝⁿ` carrying the weighted Euclidean norm
`‖·‖_{2,P^{1/2}}` (`VectorNorm.weightedEuclidean hP`).  The state equation may ignore the input,
so the conclusions hold for every input signal. -/

section Systems


/-- Infinitesimal contractivity in `‖·‖_{2,P^{1/2}}` from the increment inequality: a system on
`ℝⁿ` carrying `‖·‖_{2,P^{1/2}}`, with vector field `f(t, x, v)` in coordinates, is
infinitesimally contracting with rate `c` under the input `w` if
`(f(t, x₁, w(t)) - f(t, x₂, w(t)))ᵀ P (x₁ - x₂) ≤ -c (x₁ - x₂)ᵀ P (x₁ - x₂)` at all times. -/
private theorem isInfinitesimallyContractingOn_of_weightedEuclidean
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) {U Y : Type*}
    {s : ContinuousSystem (WithVectorNorm (weightedEuclidean hP)) U Y}
    {f : ℝ → (Fin n → ℝ) → U → Fin n → ℝ} (hF : ∀ t z v, (s.F t z v).vec = f t z.vec v)
    {w : ℝ → U} {c : ℝ}
    (hf : ∀ t x₁ x₂, (f t x₁ (w t) - f t x₂ (w t)) ⬝ᵥ (P *ᵥ (x₁ - x₂)) ≤
      -c * ((x₁ - x₂) ⬝ᵥ (P *ᵥ (x₁ - x₂)))) :
    s.IsInfinitesimallyContractingOn w Set.univ c := by
  refine Filter.Eventually.of_forall fun t ↦ ?_
  -- at time `t`, the vector field is `x ↦ f(t, x, w(t))` in coordinates
  have hv : s.vectorField w t = fun z ↦ WithVectorNorm.of _ (f t z.vec (w t)) :=
    funext fun z ↦ WithVectorNorm.ext (hF t z (w t))
  have himage : WithVectorNorm.of (weightedEuclidean hP) '' Set.univ = Set.univ :=
    Set.image_univ_of_surjective fun z ↦ ⟨z.vec, rfl⟩
  rw [hv, ← himage]
  -- the one-sided Lipschitz constant on `ℝⁿ` carrying `‖·‖_{2,P^{1/2}}` is the one in coordinates
  change (weightedEuclidean hP).oneSidedLipschitz Set.univ (fun x ↦ f t x (w t)) ≤ _
  rw [VectorNorm.oneSidedLipschitz_weightedEuclidean_le_iff hP]
  exact fun x₁ _ x₂ _ ↦ hf t x₁ x₂

/-- Theorem 9.15 (i) for systems, continuous time: under the absolute contractivity LMI with
`P ≻ 0`, a system on `ℝⁿ` carrying `‖·‖_{2,P^{1/2}}` whose state equation is the closed-loop
vector field `x ↦ Ax + Bu(x)` is infinitesimally contracting with rate `c`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 9.15 (i). -/
@[blueprint "cor:lure-absolute-contractivity-ct-system"
  (title := "Absolute contractivity of continuous-time Lur'e systems")
  (latexEnv := "corollary")
  (statement := /-- In the setting of \cref{ctds:thm:absolute-contractivity:i-ct}, let $P \succ 0$,
    and let a continuous-time system (\cref{def:continuousSystem}) on $\mathbb{R}^n$ carrying the
    weighted Euclidean norm $\|\cdot\|_{2,P^{1/2}}$ (\cref{def:vectorNorm-weightedEuclidean})
    have the state equation $\dot x = A x + B u(x)$
    (\cref{ctds:eq:vector-field:Lure-implicit}).  Then,
    under every input, the system is infinitesimally contracting with rate $c$ on
    $\mathbb{R}^n$ (\cref{def:continuousSystem-isInfinitesimallyContractingOn}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~9.15 (i). -/)]
theorem isInfinitesimallyContractingOn_of_absoluteContractivity_lmi
    {A P : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin q) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {D : Matrix (Fin m) (Fin q) ℝ}
    {M : Fin p → Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ} {lam : Fin p → ℝ} {c : ℝ}
    {Ψ : (Fin m → ℝ) → Fin q → ℝ} {u : (Fin n → ℝ) → Fin q → ℝ}
    (hP : P.PosDef)
    (hlam : ∀ j, 0 ≤ lam j)
    (hLMI : (-(ctContractionMatrix A P B c +
      ∑ j, lam j • ((incrTransform C D)ᵀ * M j * incrTransform C D))).PosSemidef)
    (hΨ : ∀ j, IsIncrMultiplier (M j) Ψ)
    (hu : IsLoopSolution C D Ψ u)
    {U Y : Type*} {s : ContinuousSystem (WithVectorNorm (weightedEuclidean hP)) U Y}
    (hF : ∀ t z v, (s.F t z v).vec = implicitLureField A B u z.vec)
    (w : ℝ → U) :
    s.IsInfinitesimallyContractingOn w Set.univ c := by
  have hPs : P.IsSymm := (conjTranspose_eq_transpose_of_trivial P).symm.trans hP.isHermitian.eq
  exact isInfinitesimallyContractingOn_of_weightedEuclidean hP (f := fun _ x _ ↦
    implicitLureField A B u x) hF fun _ x₁ x₂ ↦ absoluteContractivity_ct hPs hlam hLMI hΨ hu x₁ x₂

/-- Theorem 9.15 (i) for trajectories, continuous time: under the absolute contractivity LMI
with `P ≻ 0`, any two trajectories of the system of
`isInfinitesimallyContractingOn_of_absoluteContractivity_lmi` satisfy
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
theorem isContractingOn_of_absoluteContractivity_lmi
    {A P : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin q) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {D : Matrix (Fin m) (Fin q) ℝ}
    {M : Fin p → Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ} {lam : Fin p → ℝ} {c : ℝ}
    {Ψ : (Fin m → ℝ) → Fin q → ℝ} {u : (Fin n → ℝ) → Fin q → ℝ}
    (hP : P.PosDef)
    (hlam : ∀ j, 0 ≤ lam j)
    (hLMI : (-(ctContractionMatrix A P B c +
      ∑ j, lam j • ((incrTransform C D)ᵀ * M j * incrTransform C D))).PosSemidef)
    (hΨ : ∀ j, IsIncrMultiplier (M j) Ψ)
    (hu : IsLoopSolution C D Ψ u)
    {U Y : Type*} {s : ContinuousSystem (WithVectorNorm (weightedEuclidean hP)) U Y}
    (hF : ∀ t z v, (s.F t z v).vec = implicitLureField A B u z.vec)
    (w : ℝ → U) :
    s.IsContractingOn w Set.univ (fun x y ↦ ‖x - y‖) c :=
  ContinuousSystem.IsInfinitesimallyContractingOn.isContractingOn
    (isInfinitesimallyContractingOn_of_absoluteContractivity_lmi hP hlam hLMI hΨ hu hF w)

/-- Corollary 9.19 for systems: a system on `ℝⁿ` carrying `‖·‖_{2,P^{1/2}}`, `P ≻ 0`, with state
equation `ẋ = A(t)x + B(t)u(t, x) + w` and input `w` is infinitesimally contracting with rate `c`
under every input, if the continuous-time LMI holds at each time.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 9.19. -/
@[blueprint "cor:lure-time-varying-system"
  (title := "Time-varying Lur'e systems with an input")
  (latexEnv := "corollary")
  (statement := /-- In the setting of \cref{ctds:cor:Lure-time-varying}, let $P \succ 0$, and let a
    continuous-time system (\cref{def:continuousSystem}) on $\mathbb{R}^n$ carrying
    $\|\cdot\|_{2,P^{1/2}}$ (\cref{def:vectorNorm-weightedEuclidean}) with input $w \in
    \mathbb{R}^n$ have the state equation $\dot x = A(t) x + B(t) u(t, x) + w$
    (\cref{ctds:eq:vector-field:Lure-implicit}).  Then, under every input signal $w$, the system is
    infinitesimally contracting with rate $c$ on $\mathbb{R}^n$
    (\cref{def:continuousSystem-isInfinitesimallyContractingOn}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~9.19. -/)]
theorem isInfinitesimallyContractingOn_of_absoluteContractivity_timeVarying
    {P : Matrix (Fin n) (Fin n) ℝ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin q) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {D : Matrix (Fin m) (Fin q) ℝ}
    {M : Fin p → Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ} {lam : ℝ → Fin p → ℝ} {c : ℝ}
    {Ψ : ℝ → (Fin m → ℝ) → Fin q → ℝ} {u : ℝ → (Fin n → ℝ) → Fin q → ℝ}
    (hP : P.PosDef)
    (hlam : ∀ t j, 0 ≤ lam t j)
    (hLMI : ∀ t, (-(ctContractionMatrix (A t) P (B t) c +
      ∑ j, lam t j • ((incrTransform C D)ᵀ * M j * incrTransform C D))).PosSemidef)
    (hΨ : ∀ t j, IsIncrMultiplier (M j) (Ψ t))
    (hu : ∀ t, IsLoopSolution C D (Ψ t) (u t))
    {Y : Type*} {s : ContinuousSystem (WithVectorNorm (weightedEuclidean hP)) (Fin n → ℝ) Y}
    (hF : ∀ t z v, (s.F t z v).vec = implicitLureField (A t) (B t) (u t) z.vec + v)
    (w : ℝ → Fin n → ℝ) :
    s.IsInfinitesimallyContractingOn w Set.univ c := by
  have hPs : P.IsSymm := (conjTranspose_eq_transpose_of_trivial P).symm.trans hP.isHermitian.eq
  exact isInfinitesimallyContractingOn_of_weightedEuclidean hP hF fun t x₁ x₂ ↦
    absoluteContractivity_ct_timeVarying (w := w) hPs hlam hLMI hΨ hu t x₁ x₂

/-- Theorem 9.15 (i) for systems, discrete time: under the discrete-time absolute contractivity
LMI with `P ≻ 0`, a discrete-time system on `ℝⁿ` carrying `‖·‖_{2,P^{1/2}}` whose next-state map
is `x ↦ Ax + Bu(x)` is contracting with factor `ρ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 9.15 (i). -/
@[blueprint "cor:lure-absolute-contractivity-dt-system"
  (title := "Absolute contractivity of discrete-time Lur'e systems")
  (latexEnv := "corollary")
  (statement := /-- In the setting of \cref{ctds:thm:absolute-contractivity:i-dt}, let
    $P \succ 0$ and $\rho \ge 0$, and let a discrete-time system (\cref{def:discreteSystem}) on
    $\mathbb{R}^n$ carrying $\|\cdot\|_{2,P^{1/2}}$ (\cref{def:vectorNorm-weightedEuclidean}) have
    the next-state map $x \mapsto A x + B u(x)$
    (\cref{ctds:eq:vector-field:Lure-implicit}).  Then, under
    every input sequence, the system is contracting with factor $\rho$ on $\mathbb{R}^n$
    (\cref{ctds:def:discrete-contractivity}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~9.15 (i). -/)]
theorem isContractingOn_of_absoluteContractivity_dt_lmi
    {A P : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin q) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {D : Matrix (Fin m) (Fin q) ℝ}
    {M : Fin p → Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ} {lam : Fin p → ℝ} {ρ : NNReal}
    {Ψ : (Fin m → ℝ) → Fin q → ℝ} {u : (Fin n → ℝ) → Fin q → ℝ}
    (hP : P.PosDef)
    (hlam : ∀ j, 0 ≤ lam j)
    (hLMI : (-(dtContractionMatrix A P B ρ +
      ∑ j, lam j • ((incrTransform C D)ᵀ * M j * incrTransform C D))).PosSemidef)
    (hΨ : ∀ j, IsIncrMultiplier (M j) Ψ)
    (hu : IsLoopSolution C D Ψ u)
    {U Y : Type*} {s : DiscreteSystem (WithVectorNorm (weightedEuclidean hP)) U Y}
    (hF : ∀ k z v, (s.F k z v).vec = implicitLureField A B u z.vec)
    (w : ℕ → U) :
    s.IsContractingOn w Set.univ ρ := by
  intro k
  rw [lipschitzConstant_le_iff]
  refine LipschitzOnWith.of_dist_le_mul fun z₁ _ z₂ _ ↦ ?_
  -- the norm of `ℝⁿ` carrying `‖·‖_{2,P^{1/2}}` is `weightedEuclidean hP` of the coordinates
  have hnorm : ∀ z : WithVectorNorm (weightedEuclidean hP), ‖z‖ = weightedEuclidean hP z.vec :=
    fun _ ↦ rfl
  rw [dist_eq_norm, dist_eq_norm, hnorm, hnorm]
  simpa [DiscreteSystem.vectorField, hF] using
    absoluteContractivity_dt hP ρ.coe_nonneg hlam hLMI hΨ hu z₁.vec z₂.vec

end Systems

end Lure
