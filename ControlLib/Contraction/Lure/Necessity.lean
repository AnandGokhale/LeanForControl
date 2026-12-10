/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import ControlLib.Contraction.Lure.Defs
public import ControlLib.Contraction.Norms.OneSidedLipschitz
import ControlLib.Analysis.SLemma
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Lossless multiplier certificates

With one multiplier, under a strict feasibility condition and the realizability of the
multiplier class, absolute contractivity of every described nonlinearity implies the multiplier
certificate, in continuous and discrete time.  The proof goes through the S-Lemma, which is
lossless for one constraint.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 9.15(ii).
-/

@[expose] public section

open Matrix
open scoped NNReal
open VectorNorm (weightedEuclidean)

namespace Lure

variable {m n p q : ℕ}

open ImplicitSystem

/-- The common step of the two necessity proofs.  Let `K` be a symmetric matrix whose form is
nonpositive at every realizable increment.  Under (N3) the multiplier-feasible increments lie
in the closure of the realizable ones, where the form of `K` stays nonpositive.  Under (N2) the
S-Lemma then gives `λ ≥ 0` with `K + λ TᵀMT ⪯ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), proof of
Theorem 9.15(ii). -/
@[blueprint "ctds:thm:absolute-contractivity:ii-common"
  (title := "Common step of the necessity proofs")
  (latexEnv := "lemma")
  (statement := /-- Let $(A, B, C, D)$ be an implicit Lur'e system
    (\cref{def:lure-implicitSystem}) with output-input matrix $T$ (\cref{ctds:eq:Lure-T}), and let
    $M \in \mathbb{R}^{(m+q) \times (m+q)}$ and $K \in \mathbb{R}^{(n+q) \times (n+q)}$ be
    symmetric.  Assume:
    \begin{enumerate}
    \item[(N2)] there exist $x_0 \in \mathbb{R}^n$ and $u_0 \in \mathbb{R}^q$ with
      $\begin{bmatrix} C x_0 + D u_0 \\ u_0 \end{bmatrix}^\top M
      \begin{bmatrix} C x_0 + D u_0 \\ u_0 \end{bmatrix} > 0$
    \item[(N3)] every pair $(\Delta x, \Delta u)$ with
      $\begin{bmatrix} \Delta x \\ \Delta u \end{bmatrix}^\top T^\top M T
      \begin{bmatrix} \Delta x \\ \Delta u \end{bmatrix} \ge 0$ lies in the closure of the set of
      realizable increments (\cref{def:lure-implicitSystem-realizableIncrements})
    \item $z^\top K z \le 0$ for every realizable increment $z$.
    \end{enumerate}
    Then there exists $\lambda \ge 0$ such that $K + \lambda T^\top M T \preceq 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    proof of Theorem~9.15 (ii). -/)]
theorem exists_lmi_of_realizableIncrements
    {L : ImplicitSystem n m q}
    {M : Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ}
    {K : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}
    (hK : K.IsSymm)
    (hM : M.IsSymm)
    (hSlater : ∃ (x₀ : Fin n → ℝ) (u₀ : Fin q → ℝ),
      0 < Sum.elim (L.C *ᵥ x₀ + L.D *ᵥ u₀) u₀ ⬝ᵥ (M *ᵥ Sum.elim (L.C *ᵥ x₀ + L.D *ᵥ u₀) u₀))
    (hReal : ∀ (Δx : Fin n → ℝ) (Δu : Fin q → ℝ),
      0 ≤ Sum.elim Δx Δu ⬝ᵥ
        ((L.outputInputMatrixᵀ * M * L.outputInputMatrix) *ᵥ Sum.elim Δx Δu) →
      (Δx, Δu) ∈ closure (L.realizableIncrements M))
    (hR : ∀ z ∈ L.realizableIncrements M,
      Sum.elim z.1 z.2 ⬝ᵥ (K *ᵥ Sum.elim z.1 z.2) ≤ 0) :
    ∃ lam ≥ (0 : ℝ),
      (-(K + lam • (L.outputInputMatrixᵀ * M * L.outputInputMatrix))).PosSemidef := by
  -- (N2): the constraint `zᵀ(-TᵀMT)z ≤ 0` is strictly feasible
  have hS : ∃ z : Fin n ⊕ Fin q → ℝ,
      z ⬝ᵥ ((-(L.outputInputMatrixᵀ * M * L.outputInputMatrix)) *ᵥ z) < 0 := by
    obtain ⟨x₀, u₀, h₀⟩ := hSlater
    refine ⟨Sum.elim x₀ u₀, ?_⟩
    rw [neg_mulVec, dotProduct_neg, dotProduct_transpose_mul_mul_mulVec, outputInputMatrix_mulVec]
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
      z ⬝ᵥ ((-(L.outputInputMatrixᵀ * M * L.outputInputMatrix)) *ᵥ z) ≤ 0 →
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
  have heq : lam • (-(L.outputInputMatrixᵀ * M * L.outputInputMatrix)) - K =
      -(K + lam • (L.outputInputMatrixᵀ * M * L.outputInputMatrix)) := by
    rw [smul_neg]
    abel
  rwa [heq] at hpsd

/-- Necessity of the continuous-time certificate for one multiplier: under (N1) `B ≠ 0`,
(N2) strict feasibility of the multiplier form, and (N3) approximate realizability of every
multiplier-feasible increment, if for every nonlinearity `Ψ` described by `M` for which `L` is
well posed and every feedback `u` the vector field `x ↦ Ax + Bu(x)` has one-sided Lipschitz
constant at most `-c` in `‖·‖_{2,P^{1/2}}`, then `L.IsCTCertificate P c ![M] ![λ]` for some
`λ > 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 9.15(ii). -/
@[blueprint "ctds:thm:absolute-contractivity:ii-ct"
  (title := "Necessity of the absolute contractivity LMI in continuous time")
  (statement := /-- Let $(A, B, C, D)$ be an implicit Lur'e system
    (\cref{def:lure-implicitSystem}), let $P \succ 0$ and $c \in \mathbb{R}$, and let
    $M \in \mathbb{R}^{(m+q) \times (m+q)}$ be symmetric.  Assume (N1) $B \ne 0$, and (N2) and
    (N3) of \cref{ctds:thm:absolute-contractivity:ii-common}.  If, for every map $\Psi$ described
    by $M$ (\cref{ctds:def:imm-vector}) for which the system is well posed
    (\cref{ctds:def:Lure:well-posed}) and every feedback $u$ for $\Psi$
    (\cref{def:lure-implicitSystem-isFeedback}), the vector field $f(x) = A x + B u(x)$
    (\cref{ctds:eq:vector-field:Lure-implicit}) satisfies
    $\operatorname{osL}_{2,P^{1/2}}(f) \le -c$ (\cref{def:vectorNorm-oneSidedLipschitz}), then
    there exists $\lambda > 0$ such that $(P, c, M, \lambda)$ is a continuous-time multiplier
    certificate (\cref{def:lure-implicitSystem-isCTCertificate}):
    \[ \begin{bmatrix} P A + A^\top P + 2 c P & P B \\ B^\top P & 0 \end{bmatrix}
      + \lambda T^\top M T \preceq 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~9.15 (ii). -/)]
theorem absoluteContractivity_ct_necessity
    {L : ImplicitSystem n m q} {P : Matrix (Fin n) (Fin n) ℝ}
    {M : Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ} {c : ℝ}
    (hP : P.PosDef)
    (hM : M.IsSymm)
    (hB : L.B ≠ 0)
    (hSlater : ∃ (x₀ : Fin n → ℝ) (u₀ : Fin q → ℝ),
      0 < Sum.elim (L.C *ᵥ x₀ + L.D *ᵥ u₀) u₀ ⬝ᵥ (M *ᵥ Sum.elim (L.C *ᵥ x₀ + L.D *ᵥ u₀) u₀))
    (hReal : ∀ (Δx : Fin n → ℝ) (Δu : Fin q → ℝ),
      0 ≤ Sum.elim Δx Δu ⬝ᵥ
        ((L.outputInputMatrixᵀ * M * L.outputInputMatrix) *ᵥ Sum.elim Δx Δu) →
      (Δx, Δu) ∈ closure (L.realizableIncrements M))
    (hContr : ∀ (Ψ : (Fin m → ℝ) → Fin q → ℝ) (u : (Fin n → ℝ) → Fin q → ℝ),
      IsIncrMultiplier M Ψ → L.IsWellPosed Ψ → L.IsFeedback Ψ u →
        (weightedEuclidean hP).oneSidedLipschitz Set.univ (L.vectorField u) ≤
          ((-c : ℝ) : EReal)) :
    ∃ lam > (0 : ℝ), L.IsCTCertificate P c ![M] ![lam] := by
  have hPs : P.IsSymm := hP.isHermitian.isSymm
  -- absolute contractivity is a nonpositive contraction form at every realizable increment
  obtain ⟨lam, hlam, hLMI⟩ := exists_lmi_of_realizableIncrements
    (ctContractionMatrix_isSymm (A := L.A) (B := L.B) (c := c) hPs) hM hSlater hReal (by
      rintro _ ⟨Ψ, u, x₁, x₂, hΨ, hwp, hu, rfl⟩
      have h := (VectorNorm.oneSidedLipschitz_weightedEuclidean_le_iff hP (-c)).1
        (hContr Ψ u hΨ hwp hu) x₁ trivial x₂ trivial
      rw [L.vectorField_sub] at h
      rw [ctContractionMatrix_form hPs]
      linarith)
  refine ⟨lam, lt_of_le_of_ne hlam ?_, by rwa [IsCTCertificate, multiplierMatrix_single]⟩
  -- (N1) excludes `λ = 0`: the LMI would force `PB = 0`, hence `(Bv)ᵀP(Bv) = 0` and `B = 0`
  rintro rfl
  rw [zero_smul, add_zero, ctContractionMatrix, fromBlocks_neg, neg_zero] at hLMI
  have hPB : P * L.B = 0 := neg_eq_zero.1 (eq_zero_of_posSemidef_fromBlocks_zero hLMI)
  refine hB (eq_zero_of_posDef_of_form_nonpos hP fun v ↦ ?_)
  rw [mulVec_mulVec, hPB, zero_mulVec, dotProduct_zero]

/-- Necessity of the discrete-time certificate for one multiplier: under (N1), (N2) and (N3),
if for every nonlinearity `Ψ` described by `M` for which `L` is well posed and every feedback `u`
the map `x ↦ Ax + Bu(x)` has Lipschitz constant at most `ρ` in `‖·‖_{2,P^{1/2}}`, then
`L.IsDTCertificate P ρ ![M] ![λ]` for some `λ > 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 9.15(ii). -/
@[blueprint "ctds:thm:absolute-contractivity:ii-dt"
  (title := "Necessity of the absolute contractivity LMI in discrete time")
  (statement := /-- Let $(A, B, C, D)$ be an implicit Lur'e system
    (\cref{def:lure-implicitSystem}), let $P \succ 0$ and $\rho \ge 0$, and let
    $M \in \mathbb{R}^{(m+q) \times (m+q)}$ be symmetric.  Assume (N1) $B \ne 0$, and (N2) and
    (N3) of \cref{ctds:thm:absolute-contractivity:ii-common}.  If, for every map $\Psi$ described
    by $M$ (\cref{ctds:def:imm-vector}) for which the system is well posed
    (\cref{ctds:def:Lure:well-posed}) and every feedback $u$ for $\Psi$
    (\cref{def:lure-implicitSystem-isFeedback}), the map $f(x) = A x + B u(x)$
    (\cref{ctds:eq:vector-field:Lure-implicit}) satisfies
    $\operatorname{Lip}_{2,P^{1/2}}(f) \le \rho$ (\cref{def:vectorNorm-lipschitzConstant}), then
    there exists $\lambda > 0$ such that $(P, \rho, M, \lambda)$ is a discrete-time multiplier
    certificate (\cref{def:lure-implicitSystem-isDTCertificate}):
    \[ \begin{bmatrix} A^\top P A - \rho^2 P & A^\top P B \\ B^\top P A & B^\top P B \end{bmatrix}
      + \lambda T^\top M T \preceq 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~9.15 (ii). -/)]
theorem absoluteContractivity_dt_necessity
    {L : ImplicitSystem n m q} {P : Matrix (Fin n) (Fin n) ℝ}
    {M : Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ} {ρ : ℝ≥0}
    (hP : P.PosDef)
    (hM : M.IsSymm)
    (hB : L.B ≠ 0)
    (hSlater : ∃ (x₀ : Fin n → ℝ) (u₀ : Fin q → ℝ),
      0 < Sum.elim (L.C *ᵥ x₀ + L.D *ᵥ u₀) u₀ ⬝ᵥ (M *ᵥ Sum.elim (L.C *ᵥ x₀ + L.D *ᵥ u₀) u₀))
    (hReal : ∀ (Δx : Fin n → ℝ) (Δu : Fin q → ℝ),
      0 ≤ Sum.elim Δx Δu ⬝ᵥ
        ((L.outputInputMatrixᵀ * M * L.outputInputMatrix) *ᵥ Sum.elim Δx Δu) →
      (Δx, Δu) ∈ closure (L.realizableIncrements M))
    (hContr : ∀ (Ψ : (Fin m → ℝ) → Fin q → ℝ) (u : (Fin n → ℝ) → Fin q → ℝ),
      IsIncrMultiplier M Ψ → L.IsWellPosed Ψ → L.IsFeedback Ψ u →
        (weightedEuclidean hP).lipschitzConstant Set.univ (L.vectorField u) ≤ ρ) :
    ∃ lam > (0 : ℝ), L.IsDTCertificate P ρ ![M] ![lam] := by
  have hPs : P.IsSymm := hP.isHermitian.isSymm
  -- absolute contractivity is a nonpositive contraction form at every realizable increment
  obtain ⟨lam, hlam, hLMI⟩ := exists_lmi_of_realizableIncrements
    (dtContractionMatrix_isSymm (A := L.A) (B := L.B) (ρ := ρ) hPs) hM hSlater hReal (by
      rintro _ ⟨Ψ, u, x₁, x₂, hΨ, hwp, hu, rfl⟩
      -- the Lipschitz bound, squared: `ΔfᵀPΔf ≤ ρ² ΔxᵀPΔx`
      have h := (VectorNorm.lipschitzConstant_le_iff _).1 (hContr Ψ u hΨ hwp hu)
        x₁ trivial x₂ trivial
      have hsq := pow_le_pow_left₀ (apply_nonneg _ _) h 2
      rw [mul_pow, VectorNorm.weightedEuclidean_sq, VectorNorm.weightedEuclidean_sq,
        L.vectorField_sub] at hsq
      rw [dtContractionMatrix_form]
      linarith)
  refine ⟨lam, lt_of_le_of_ne hlam ?_, by rwa [IsDTCertificate, multiplierMatrix_single]⟩
  -- (N1) excludes `λ = 0`: the LMI at `[0; v]` would give `(Bv)ᵀP(Bv) ≤ 0`, hence `B = 0`
  rintro rfl
  rw [zero_smul, add_zero] at hLMI
  refine hB (eq_zero_of_posDef_of_form_nonpos hP fun v ↦ ?_)
  have h := hLMI.dotProduct_mulVec_nonneg (Sum.elim (0 : Fin n → ℝ) v)
  rw [star_trivial, neg_mulVec, dotProduct_neg, dtContractionMatrix_form] at h
  simp only [mulVec_zero, zero_add, zero_dotProduct, mul_zero, sub_zero] at h
  linarith

end Lure
