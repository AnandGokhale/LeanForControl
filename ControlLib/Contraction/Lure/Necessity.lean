/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import ControlLib.Contraction.Lure.Defs
import ControlLib.Analysis.SLemma
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Necessity of the absolute contractivity LMI

Under a strict feasibility condition and the realizability of the multiplier class, absolute
contractivity of every described nonlinearity implies the LMI, in continuous and discrete time.
The proof goes through the S-Lemma.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 9.15(ii).
-/

@[expose] public section

open Matrix

namespace CTDS.Lure

variable {m n p q : ℕ}

/-- The common step of the two necessity proofs.  Let `K` be a symmetric matrix whose form is
nonpositive at every realized increment.  Under (N3) the multiplier-feasible increments lie
in the closure of the realized ones, where the form of `K` stays nonpositive; under (N2) the
S-Lemma then gives `λ ≥ 0` with `K + λ TᵀMT ⪯ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), proof of
Theorem 9.15(ii). -/
@[blueprint "ctds:thm:absolute-contractivity:ii-common"
  (title := "Common step of the necessity proofs")
  (latexEnv := "lemma")
  (statement := /-- Let $C \in \mathbb{R}^{m \times n}$, $D \in \mathbb{R}^{m \times q}$, let
    $M \in \mathbb{R}^{(m+q) \times (m+q)}$ and $K \in \mathbb{R}^{(n+q) \times (n+q)}$ be
    symmetric, and let $T$ be the increment transformation (\cref{ctds:eq:Lure-T}).  Assume:
    \begin{enumerate}
    \item[(N2)] there exist $x_0 \in \mathbb{R}^n$ and $u_0 \in \mathbb{R}^q$ with
      $\begin{bmatrix} C x_0 + D u_0 \\ u_0 \end{bmatrix}^\top M
      \begin{bmatrix} C x_0 + D u_0 \\ u_0 \end{bmatrix} > 0$
    \item[(N3)] every pair $(\Delta x, \Delta u)$ with
      $\begin{bmatrix} \Delta x \\ \Delta u \end{bmatrix}^\top T^\top M T
      \begin{bmatrix} \Delta x \\ \Delta u \end{bmatrix} \ge 0$ lies in the closure of the set of
      realized increments (\cref{def:lure-realizedIncrements})
    \item $z^\top K z \le 0$ for every realized increment $z$.
    \end{enumerate}
    Then there exists $\lambda \ge 0$ such that $K + \lambda T^\top M T \preceq 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    proof of Theorem~9.15 (ii). -/)]
theorem exists_lmi_of_realizedIncrements
    {C : Matrix (Fin m) (Fin n) ℝ} {D : Matrix (Fin m) (Fin q) ℝ}
    {M : Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ}
    {K : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}
    (hK : K.IsSymm)
    (hM : M.IsSymm)
    (hSlater : ∃ (x₀ : Fin n → ℝ) (u₀ : Fin q → ℝ),
      0 < Sum.elim (C *ᵥ x₀ + D *ᵥ u₀) u₀ ⬝ᵥ (M *ᵥ Sum.elim (C *ᵥ x₀ + D *ᵥ u₀) u₀))
    (hReal : ∀ (Δx : Fin n → ℝ) (Δu : Fin q → ℝ),
      0 ≤ Sum.elim Δx Δu ⬝ᵥ
        (((incrTransform C D)ᵀ * M * incrTransform C D) *ᵥ Sum.elim Δx Δu) →
      (Δx, Δu) ∈ closure (realizedIncrements C D M))
    (hR : ∀ z ∈ realizedIncrements C D M, Sum.elim z.1 z.2 ⬝ᵥ (K *ᵥ Sum.elim z.1 z.2) ≤ 0) :
    ∃ lam ≥ (0 : ℝ),
      (-(K + lam • ((incrTransform C D)ᵀ * M * incrTransform C D))).PosSemidef := by
  -- (N2): the constraint `zᵀ(-TᵀMT)z ≤ 0` is strictly feasible
  have hS : ∃ z : Fin n ⊕ Fin q → ℝ,
      z ⬝ᵥ ((-((incrTransform C D)ᵀ * M * incrTransform C D)) *ᵥ z) < 0 := by
    obtain ⟨x₀, u₀, h₀⟩ := hSlater
    refine ⟨Sum.elim x₀ u₀, ?_⟩
    rw [neg_mulVec, dotProduct_neg, dotProduct_transpose_mul_mul_mulVec, incrTransform_mulVec]
    linarith
  -- the contracting set `𝒞`, where the form of `K` is nonpositive, is closed
  have hstack : Continuous fun z : (Fin n → ℝ) × (Fin q → ℝ) ↦ Sum.elim z.1 z.2 :=
    continuous_pi fun i ↦ by
      rcases i with i | i
      · exact (continuous_apply i).comp continuous_fst
      · exact (continuous_apply i).comp continuous_snd
  have hclosed : IsClosed {z : (Fin n → ℝ) × (Fin q → ℝ) |
      Sum.elim z.1 z.2 ⬝ᵥ (K *ᵥ Sum.elim z.1 z.2) ≤ 0} :=
    isClosed_le (hstack.dotProduct (continuous_const.matrix_mulVec hstack)) continuous_const
  -- `𝒬 ⊆ closure ℛ ⊆ 𝒞`: by (N3), by `ℛ ⊆ 𝒞`, and since `𝒞` is closed
  have himp : ∀ z : Fin n ⊕ Fin q → ℝ,
      z ⬝ᵥ ((-((incrTransform C D)ᵀ * M * incrTransform C D)) *ᵥ z) ≤ 0 →
        z ⬝ᵥ (K *ᵥ z) ≤ 0 := by
    intro z hz
    obtain ⟨x, v, rfl⟩ : ∃ (x : Fin n → ℝ) (v : Fin q → ℝ), z = Sum.elim x v :=
      ⟨z ∘ Sum.inl, z ∘ Sum.inr, (Sum.elim_comp_inl_inr z).symm⟩
    rw [neg_mulVec, dotProduct_neg, neg_nonpos] at hz
    exact closure_minimal (fun z hz' ↦ hR z hz') hclosed (hReal x v hz)
  -- the S-Lemma for the forms of `-TᵀMT` and `K`
  obtain ⟨lam, hlam, hpsd⟩ :=
    (sLemma_forms hK (isSymm_transpose_mul_mul _ hM).neg hS).1 himp
  refine ⟨lam, hlam, ?_⟩
  -- `λ (-TᵀMT) - K = -(K + λ TᵀMT)`
  have heq : lam • (-((incrTransform C D)ᵀ * M * incrTransform C D)) - K =
      -(K + lam • ((incrTransform C D)ᵀ * M * incrTransform C D)) := by
    rw [smul_neg]
    abel
  rwa [heq] at hpsd

/-- Necessity of the continuous-time LMI for one multiplier: under (N1) `B ≠ 0`,
(N2) strict feasibility of the multiplier form, and (N3) approximate realizability of every
multiplier-feasible increment, strong infinitesimal contractivity with rate `c` in
`‖·‖_{2,P^{1/2}}` for every `(C, D)` well-posed nonlinearity described by `M` implies the
LMI `[PA + AᵀP + 2cP, PB; BᵀP, 0] + λ TᵀMT ⪯ 0` for some `λ > 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 9.15(ii). -/
@[blueprint "ctds:thm:absolute-contractivity:ii-ct"
  (title := "Necessity of the absolute contractivity LMI in continuous time")
  (statement := /-- Let $A, P \in \mathbb{R}^{n \times n}$ with $P \succ 0$, $B \in
    \mathbb{R}^{n \times q}$, $C \in \mathbb{R}^{m \times n}$, $D \in \mathbb{R}^{m \times q}$, $c
    \in \mathbb{R}$, and let $M \in \mathbb{R}^{(m+q) \times (m+q)}$ be symmetric. Assume (N1) $B
    \ne 0$, and (N2) and (N3) of \cref{ctds:thm:absolute-contractivity:ii-common}. If, for every
    $(C, D)$ well-posed map $\Psi$ (\cref{ctds:def:Lure:well-posed}) described by $M$
    (\cref{ctds:def:imm-vector}) and every solution $u$ of its implicit loop
    (\cref{def:lure-isLoopSolution}), the vector field $f(x) = A x + B u(x)$ satisfies
    \[ \bigl(f(x_1) - f(x_2)\bigr)^\top P (x_1 - x_2) \le -c (x_1 - x_2)^\top P (x_1 - x_2)
      \qquad \text{for all } x_1, x_2 \in \mathbb{R}^n, \]
    then there exists $\lambda > 0$ such that
    \[ \begin{bmatrix} P A + A^\top P + 2 c P & P B \\ B^\top P & 0 \end{bmatrix}
      + \lambda T^\top M T \preceq 0 \]
    (\cref{def:lure-ctContractionMatrix}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~9.15 (ii). -/)]
theorem absoluteContractivity_ct_necessity
    {A P : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin q) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {D : Matrix (Fin m) (Fin q) ℝ}
    {M : Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ} {c : ℝ}
    (hP : P.PosDef)
    (hM : M.IsSymm)
    (hB : B ≠ 0)
    (hSlater : ∃ (x₀ : Fin n → ℝ) (u₀ : Fin q → ℝ),
      0 < Sum.elim (C *ᵥ x₀ + D *ᵥ u₀) u₀ ⬝ᵥ (M *ᵥ Sum.elim (C *ᵥ x₀ + D *ᵥ u₀) u₀))
    (hReal : ∀ (Δx : Fin n → ℝ) (Δu : Fin q → ℝ),
      0 ≤ Sum.elim Δx Δu ⬝ᵥ
        (((incrTransform C D)ᵀ * M * incrTransform C D) *ᵥ Sum.elim Δx Δu) →
      (Δx, Δu) ∈ closure (realizedIncrements C D M))
    (hContr : ∀ (Ψ : (Fin m → ℝ) → Fin q → ℝ) (u : (Fin n → ℝ) → Fin q → ℝ),
      IsIncrMultiplier M Ψ → WellPosed C D Ψ → IsLoopSolution C D Ψ u →
      ∀ x₁ x₂ : Fin n → ℝ,
        (implicitLureField A B u x₁ - implicitLureField A B u x₂) ⬝ᵥ (P *ᵥ (x₁ - x₂)) ≤
          -c * ((x₁ - x₂) ⬝ᵥ (P *ᵥ (x₁ - x₂)))) :
    ∃ lam > (0 : ℝ), (-(ctContractionMatrix A P B c +
      lam • ((incrTransform C D)ᵀ * M * incrTransform C D))).PosSemidef := by
  have hPs : P.IsSymm := by
    have h := hP.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  -- absolute contractivity is a nonpositive contraction form at every realized increment
  obtain ⟨lam, hlam, hLMI⟩ := exists_lmi_of_realizedIncrements
    (ctContractionMatrix_isSymm (A := A) (B := B) (c := c) hPs) hM hSlater hReal (by
      rintro _ ⟨Ψ, u, x₁, x₂, hΨ, hwp, hu, rfl⟩
      dsimp only
      have h := hContr Ψ u hΨ hwp hu x₁ x₂
      rw [implicitLureField_sub] at h
      rw [ctContractionMatrix_form hPs]
      linarith)
  refine ⟨lam, lt_of_le_of_ne hlam ?_, hLMI⟩
  -- (N1) excludes `λ = 0`: the LMI would force `PB = 0`, hence `(Bv)ᵀP(Bv) = 0` and `B = 0`
  rintro rfl
  rw [zero_smul, add_zero, ctContractionMatrix, fromBlocks_neg, neg_zero] at hLMI
  have hPB : P * B = 0 := neg_eq_zero.1 (eq_zero_of_posSemidef_fromBlocks_zero hLMI)
  refine hB (eq_zero_of_posDef_of_form_nonpos hP fun v ↦ ?_)
  rw [mulVec_mulVec, hPB, zero_mulVec, dotProduct_zero]

/-- Necessity of the discrete-time LMI for one multiplier: under (N1), (N2) and (N3),
strong contractivity with factor `ρ` in `‖·‖_{2,P^{1/2}}` for every `(C, D)` well-posed
nonlinearity described by `M` implies the LMI
`[AᵀPA - ρ²P, AᵀPB; BᵀPA, BᵀPB] + λ TᵀMT ⪯ 0` for some `λ > 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 9.15(ii). -/
@[blueprint "ctds:thm:absolute-contractivity:ii-dt"
  (title := "Necessity of the absolute contractivity LMI in discrete time")
  (statement := /-- Let $A, P \in \mathbb{R}^{n \times n}$ with $P \succ 0$, $B \in
    \mathbb{R}^{n \times q}$, $C \in \mathbb{R}^{m \times n}$, $D \in \mathbb{R}^{m \times q}$,
    $\rho \in \mathbb{R}$, and let $M \in \mathbb{R}^{(m+q) \times (m+q)}$ be symmetric. Assume (N1)
    $B \ne 0$, and (N2) and (N3) of \cref{ctds:thm:absolute-contractivity:ii-common}. If, for every
    $(C, D)$ well-posed map $\Psi$ (\cref{ctds:def:Lure:well-posed}) described by $M$
    (\cref{ctds:def:imm-vector}) and every solution $u$ of its implicit loop
    (\cref{def:lure-isLoopSolution}), the map $f(x) = A x + B u(x)$ satisfies
    \[ \bigl(f(x_1) - f(x_2)\bigr)^\top P \bigl(f(x_1) - f(x_2)\bigr)
      \le \rho^2 (x_1 - x_2)^\top P (x_1 - x_2) \qquad \text{for all } x_1, x_2 \in \mathbb{R}^n, \]
    then there exists $\lambda > 0$ such that
    \[ \begin{bmatrix} A^\top P A - \rho^2 P & A^\top P B \\ B^\top P A & B^\top P B \end{bmatrix}
      + \lambda T^\top M T \preceq 0 \]
    (\cref{def:lure-dtContractionMatrix}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~9.15 (ii). -/)]
theorem absoluteContractivity_dt_necessity
    {A P : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin q) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {D : Matrix (Fin m) (Fin q) ℝ}
    {M : Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ} {ρ : ℝ}
    (hP : P.PosDef)
    (hM : M.IsSymm)
    (hB : B ≠ 0)
    (hSlater : ∃ (x₀ : Fin n → ℝ) (u₀ : Fin q → ℝ),
      0 < Sum.elim (C *ᵥ x₀ + D *ᵥ u₀) u₀ ⬝ᵥ (M *ᵥ Sum.elim (C *ᵥ x₀ + D *ᵥ u₀) u₀))
    (hReal : ∀ (Δx : Fin n → ℝ) (Δu : Fin q → ℝ),
      0 ≤ Sum.elim Δx Δu ⬝ᵥ
        (((incrTransform C D)ᵀ * M * incrTransform C D) *ᵥ Sum.elim Δx Δu) →
      (Δx, Δu) ∈ closure (realizedIncrements C D M))
    (hContr : ∀ (Ψ : (Fin m → ℝ) → Fin q → ℝ) (u : (Fin n → ℝ) → Fin q → ℝ),
      IsIncrMultiplier M Ψ → WellPosed C D Ψ → IsLoopSolution C D Ψ u →
      ∀ x₁ x₂ : Fin n → ℝ,
        (implicitLureField A B u x₁ - implicitLureField A B u x₂) ⬝ᵥ
            (P *ᵥ (implicitLureField A B u x₁ - implicitLureField A B u x₂)) ≤
          ρ ^ 2 * ((x₁ - x₂) ⬝ᵥ (P *ᵥ (x₁ - x₂)))) :
    ∃ lam > (0 : ℝ), (-(dtContractionMatrix A P B ρ +
      lam • ((incrTransform C D)ᵀ * M * incrTransform C D))).PosSemidef := by
  have hPs : P.IsSymm := by
    have h := hP.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  -- absolute contractivity is a nonpositive contraction form at every realized increment
  obtain ⟨lam, hlam, hLMI⟩ := exists_lmi_of_realizedIncrements
    (dtContractionMatrix_isSymm (A := A) (B := B) (ρ := ρ) hPs) hM hSlater hReal (by
      rintro _ ⟨Ψ, u, x₁, x₂, hΨ, hwp, hu, rfl⟩
      dsimp only
      have h := hContr Ψ u hΨ hwp hu x₁ x₂
      rw [implicitLureField_sub] at h
      rw [dtContractionMatrix_form]
      linarith)
  refine ⟨lam, lt_of_le_of_ne hlam ?_, hLMI⟩
  -- (N1) excludes `λ = 0`: the LMI at `[0; v]` would give `(Bv)ᵀP(Bv) ≤ 0`, hence `B = 0`
  rintro rfl
  rw [zero_smul, add_zero] at hLMI
  refine hB (eq_zero_of_posDef_of_form_nonpos hP fun v ↦ ?_)
  have h := hLMI.dotProduct_mulVec_nonneg (Sum.elim (0 : Fin n → ℝ) v)
  rw [star_trivial, neg_mulVec, dotProduct_neg, dtContractionMatrix_form] at h
  simp only [mulVec_zero, zero_add, zero_dotProduct, mul_zero, sub_zero] at h
  linarith

end CTDS.Lure
