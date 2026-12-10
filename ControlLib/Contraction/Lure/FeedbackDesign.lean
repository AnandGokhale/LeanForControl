/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import ControlLib.Contraction.Lure.Defs
public import ControlLib.Contraction.Norms.OneSidedLipschitz
import ControlLib.Contraction.Lure.LosslessCertificate
import Mathlib.Algebra.Order.Star.Real

/-!
# Contracting feedback design

The design LMIs for the static feedback `v = Kx + K_Ψ Ψ(y)` of the plant
`ẋ = Ax + Bv + B_Ψ Ψ(Cx)`, whose Lur'e part `(A, B_Ψ, C, 0)` is an `ImplicitSystem`: sufficiency,
the bordered form, and necessity, with conclusions on the closed-loop vector field in the
weighted Euclidean norm of `Q⁻¹`.  Also monotonicity in the rate and the bound on the gain.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 9.29, Remark 9.30.
-/

@[expose] public section

open Matrix
open VectorNorm (lpNorm lpNorm_two_nonneg lpNorm_two_sq_eq_dotProduct weightedEuclidean)

namespace Lure

variable {m n p q : ℕ}

open ImplicitSystem

/-- If `Q ≻ 0`, `D = 0`, and the form of the design matrix plus the `M₁₁` term is nonpositive at
every `[ξ; Δu]`, then the closed loop with `K = YQ⁻¹` satisfies the increment inequality with
rate `c` in the metric `Q⁻¹`, for every `Ψ` described by `M` and every feedback `u`. -/
private theorem lureDesign_of_form
    {k : ℕ} {L : ImplicitSystem n m q} {B : Matrix (Fin n) (Fin k) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ}
    {M₁₁ : Matrix (Fin m) (Fin m) ℝ} {M₁₂ : Matrix (Fin m) (Fin q) ℝ}
    {M₂₂ : Matrix (Fin q) (Fin q) ℝ} {Y : Matrix (Fin k) (Fin n) ℝ}
    {KΨ : Matrix (Fin k) (Fin q) ℝ} {c : ℝ} {Ψ : (Fin m → ℝ) → Fin q → ℝ}
    {u : (Fin n → ℝ) → Fin q → ℝ}
    (hD : L.D = 0)
    (hQ : Q.PosDef)
    (hΨ : IsIncrMultiplier (fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂) Ψ)
    (hu : (L.closedLoop B (Y * Q⁻¹) KΨ).IsFeedback Ψ u)
    (hform : ∀ (ξ : Fin n → ℝ) (Δu : Fin q → ℝ),
      Sum.elim ξ Δu ⬝ᵥ (designMatrix L.A B L.B L.C M₁₂ M₂₂ c Q Y KΨ *ᵥ Sum.elim ξ Δu) +
        (L.C *ᵥ (Q *ᵥ ξ)) ⬝ᵥ (M₁₁ *ᵥ (L.C *ᵥ (Q *ᵥ ξ))) ≤ 0)
    (x₁ x₂ : Fin n → ℝ) :
    ((L.closedLoop B (Y * Q⁻¹) KΨ).vectorField u x₁ -
        (L.closedLoop B (Y * Q⁻¹) KΨ).vectorField u x₂) ⬝ᵥ (Q⁻¹ *ᵥ (x₁ - x₂)) ≤
      -c * ((x₁ - x₂) ⬝ᵥ (Q⁻¹ *ᵥ (x₁ - x₂))) := by
  have hξ : Q *ᵥ (Q⁻¹ *ᵥ (x₁ - x₂)) = x₁ - x₂ := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.2 hQ.det_pos.ne'),
      one_mulVec]
  -- with `D = 0` the feedback is `u(x) = Ψ(Cx)`
  have hu' : ∀ x, u x = Ψ (L.C *ᵥ x) := fun x ↦ by
    rw [hu x]
    simp [closedLoop, hD]
  -- the multiplier inequality at `y₁ = C x₁`, `y₂ = C x₂`
  have hmult := hΨ.2 (L.C *ᵥ x₁) (L.C *ᵥ x₂)
  rw [← hu' x₁, ← hu' x₂, ← mulVec_sub, dotProduct_fromBlocks_mulVec] at hmult
  -- the form at `[Q⁻¹ Δx; Δu]`
  have h := hform (Q⁻¹ *ᵥ (x₁ - x₂)) (u x₁ - u x₂)
  rw [designMatrix_form hQ.isHermitian.isSymm hξ, hξ] at h
  -- the increment of the closed-loop vector field is `AΔx + BYQ⁻¹Δx + (B_Ψ + BK_Ψ)Δu`
  rw [ImplicitSystem.vectorField_sub]
  simp only [closedLoop]
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  linarith

/-- Sufficient design for `M₁₁ ⪯ 0`: if `D = 0`, `Q ≻ 0` and `Φ(Q, Y, K_Ψ) ⪯ 0`, then the gains
`K = YQ⁻¹`, `K_Ψ` and the metric `P = Q⁻¹` make the closed loop
`ẋ = (A + BK)x + (B_Ψ + BK_Ψ)Ψ(Cx)` strongly infinitesimally contracting with rate `c` in
`‖·‖_{2,P^{1/2}}`, for every `Ψ` described by `M`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 9.29(i). -/
@[blueprint "ctds:prop:Lure-control-design:base-LMI"
  (title := "Contracting feedback design, sufficient LMI")
  (statement := /-- Let $(A, B_\Psi, C, 0)$ be the Lur'e part, with $D = 0$, of the plant
    $\dot x = A x + B v + B_\Psi \Psi(C x)$ (\cref{def:lure-implicitSystem-closedLoop}), with
    $B \in \mathbb{R}^{n \times k}$.  Let $M_{11} \in \mathbb{R}^{m \times m}$,
    $M_{12} \in \mathbb{R}^{m \times q}$, $M_{22} \in \mathbb{R}^{q \times q}$,
    $Q \in \mathbb{R}^{n \times n}$, $Y \in \mathbb{R}^{k \times n}$,
    $K_\Psi \in \mathbb{R}^{k \times q}$ and $c \in \mathbb{R}$.  Assume $M_{11} \preceq 0$,
    $Q \succ 0$, and the design certificate $\Phi(Q, Y, K_\Psi) \preceq 0$
    (\cref{def:lure-implicitSystem-isDesignCertificate}), let $\Psi : \mathbb{R}^m \to
    \mathbb{R}^q$ be described by
    $M = \begin{bmatrix} M_{11} & M_{12} \\ M_{12}^\top & M_{22} \end{bmatrix}$
    (\cref{ctds:def:imm-vector}), and let $u$ be a feedback for $\Psi$
    (\cref{def:lure-implicitSystem-isFeedback}), that is, $u(x) = \Psi(C x)$.  Then the closed
    loop under the gains $K = Y Q^{-1}$ and $K_\Psi$, with vector field
    $f(x) = (A + B K) x + (B_\Psi + B K_\Psi) u(x)$, satisfies
    \[ \operatorname{osL}_{2,P^{1/2}}(f) \le -c, \qquad P = Q^{-1} \]
    (\cref{def:vectorNorm-oneSidedLipschitz}, \cref{def:vectorNorm-weightedEuclidean}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~9.29 (i). -/)]
theorem lureDesign_base
    {k : ℕ} {L : ImplicitSystem n m q} {B : Matrix (Fin n) (Fin k) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ}
    {M₁₁ : Matrix (Fin m) (Fin m) ℝ} {M₁₂ : Matrix (Fin m) (Fin q) ℝ}
    {M₂₂ : Matrix (Fin q) (Fin q) ℝ} {Y : Matrix (Fin k) (Fin n) ℝ}
    {KΨ : Matrix (Fin k) (Fin q) ℝ} {c : ℝ} {Ψ : (Fin m → ℝ) → Fin q → ℝ}
    {u : (Fin n → ℝ) → Fin q → ℝ}
    (hD : L.D = 0)
    (hM₁₁ : (-M₁₁).PosSemidef)
    (hQ : Q.PosDef)
    (hΦ : L.IsDesignCertificate B M₁₂ M₂₂ c Q Y KΨ)
    (hΨ : IsIncrMultiplier (fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂) Ψ)
    (hu : (L.closedLoop B (Y * Q⁻¹) KΨ).IsFeedback Ψ u) :
    (weightedEuclidean hQ.inv).oneSidedLipschitz Set.univ
      ((L.closedLoop B (Y * Q⁻¹) KΨ).vectorField u) ≤ ((-c : ℝ) : EReal) := by
  refine (VectorNorm.oneSidedLipschitz_weightedEuclidean_le_iff hQ.inv (-c)).2
    fun x₁ _ x₂ _ ↦ lureDesign_of_form hD hQ hΨ hu (fun ξ Δu ↦ ?_) x₁ x₂
  -- `Φ ⪯ 0` at `[ξ; Δu]` and `M₁₁ ⪯ 0` at `CQξ`
  have h := hΦ.dotProduct_mulVec_nonneg (Sum.elim ξ Δu)
  have hneg := hM₁₁.dotProduct_mulVec_nonneg (L.C *ᵥ (Q *ᵥ ξ))
  rw [star_trivial, neg_mulVec, dotProduct_neg] at h hneg
  linarith

/-- Sufficient design for `M₁₁ = GᵀG ⪰ 0`: if `D = 0`, `Q ≻ 0` and the bordered LMI holds, then
the conclusion of Proposition 9.29(i) holds.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 9.29(ii). -/
@[blueprint "ctds:prop:Lure-control-design:bordered-LMI"
  (title := "Contracting feedback design, bordered LMI")
  (statement := /-- In the setting of \cref{ctds:prop:Lure-control-design:base-LMI}, let
    $G \in \mathbb{R}^{r \times m}$ satisfy $G^\top G = M_{11}$, and replace the assumptions
    $M_{11} \preceq 0$ and $\Phi(Q, Y, K_\Psi) \preceq 0$ by the bordered design certificate
    (\cref{def:lure-implicitSystem-isBorderedDesignCertificate}).  If $Q \succ 0$ and $\Psi$ is
    described by $M$, then the closed loop with $K = Y Q^{-1}$ satisfies the conclusion of
    \cref{ctds:prop:Lure-control-design:base-LMI} with $P = Q^{-1}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~9.29 (ii). -/)]
theorem lureDesign_bordered
    {k r : ℕ} {L : ImplicitSystem n m q} {B : Matrix (Fin n) (Fin k) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ}
    {M₁₁ : Matrix (Fin m) (Fin m) ℝ} {M₁₂ : Matrix (Fin m) (Fin q) ℝ}
    {M₂₂ : Matrix (Fin q) (Fin q) ℝ} {G : Matrix (Fin r) (Fin m) ℝ}
    {Y : Matrix (Fin k) (Fin n) ℝ} {KΨ : Matrix (Fin k) (Fin q) ℝ} {c : ℝ}
    {Ψ : (Fin m → ℝ) → Fin q → ℝ} {u : (Fin n → ℝ) → Fin q → ℝ}
    (hD : L.D = 0)
    (hG : Gᵀ * G = M₁₁)
    (hQ : Q.PosDef)
    (hΦ : L.IsBorderedDesignCertificate B M₁₂ M₂₂ G c Q Y KΨ)
    (hΨ : IsIncrMultiplier (fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂) Ψ)
    (hu : (L.closedLoop B (Y * Q⁻¹) KΨ).IsFeedback Ψ u) :
    (weightedEuclidean hQ.inv).oneSidedLipschitz Set.univ
      ((L.closedLoop B (Y * Q⁻¹) KΨ).vectorField u) ≤ ((-c : ℝ) : EReal) := by
  refine (VectorNorm.oneSidedLipschitz_weightedEuclidean_le_iff hQ.inv (-c)).2
    fun x₁ _ x₂ _ ↦ lureDesign_of_form hD hQ hΨ hu (fun ξ Δu ↦ ?_) x₁ x₂
  -- evaluate the bordered LMI at `[ξ; Δu; GCQξ]`
  have h := hΦ.dotProduct_mulVec_nonneg (Sum.elim (Sum.elim ξ Δu) (G *ᵥ (L.C *ᵥ (Q *ᵥ ξ))))
  rw [star_trivial, neg_mulVec, dotProduct_neg,
    borderedDesignMatrix_form hQ.isHermitian.isSymm rfl] at h
  -- completing the square (Schur complement of `-I_r`): `‖GCΔx‖² = (CΔx)ᵀ M₁₁ (CΔx)`
  have hg : (G *ᵥ (L.C *ᵥ (Q *ᵥ ξ))) ⬝ᵥ (G *ᵥ (L.C *ᵥ (Q *ᵥ ξ))) =
      (L.C *ᵥ (Q *ᵥ ξ)) ⬝ᵥ (M₁₁ *ᵥ (L.C *ᵥ (Q *ᵥ ξ))) := by
    rw [← hG, ← mulVec_mulVec, dotProduct_transpose_mulVec_left]
  linarith

/-- Necessity of the bordered LMI: if `D = 0`, `M₁₁ = GᵀG`, the closed loop satisfies (N2) and
(N3) of Theorem 9.15(ii), `B_Ψ + BK_Ψ ≠ 0`, and the gains `K`, `K_Ψ` make the closed loop strongly
infinitesimally contracting with rate `c` in `‖·‖_{2,P^{1/2}}`, `P ≻ 0`, for every `Ψ` described
by `M` for which `L` is well posed, then the bordered LMI holds for some `Q ≻ 0` with `Y = KQ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 9.29(iii). -/
@[blueprint "ctds:prop:Lure-control-design:necessity"
  (title := "Contracting feedback design, necessity of the bordered LMI")
  (statement := /-- In the notation of \cref{ctds:prop:Lure-control-design:base-LMI}, let
    $G \in \mathbb{R}^{r \times m}$ satisfy $G^\top G = M_{11}$, let $M$ be symmetric, let
    $P \succ 0$, $K \in \mathbb{R}^{k \times n}$ and $K_\Psi \in \mathbb{R}^{k \times q}$
    with $B_\Psi + B K_\Psi \ne 0$, and let $T$ be the output-input matrix of the system
    (\cref{ctds:eq:Lure-T}).  Assume:
    \begin{enumerate}
    \item (strict feasibility) $[C x_0; u_0]^\top M [C x_0; u_0] > 0$ for some
      $x_0 \in \mathbb{R}^n$ and $u_0 \in \mathbb{R}^q$,
    \item (approximate realizability) every $(\Delta x, \Delta u)$ with
      $[\Delta x; \Delta u]^\top T^\top M T [\Delta x; \Delta u] \ge 0$ lies in the closure of the
      realizable increments of $M$ (\cref{def:lure-implicitSystem-realizableIncrements}),
    \item (contractivity) for every $\Psi$ described by $M$ (\cref{ctds:def:imm-vector}) for
      which the system is well posed (\cref{ctds:def:Lure:well-posed}) and every feedback $u$
      for $\Psi$ (\cref{def:lure-implicitSystem-isFeedback}), the vector field
      $f(x) = (A + B K) x + (B_\Psi + B K_\Psi) u(x)$ of the closed loop
      (\cref{def:lure-implicitSystem-closedLoop}) satisfies
      $\operatorname{osL}_{2,P^{1/2}}(f) \le -c$ (\cref{def:vectorNorm-oneSidedLipschitz}).
    \end{enumerate}
    Then some $Q \succ 0$ makes $(Q, K Q, K_\Psi)$ a bordered design certificate
    (\cref{def:lure-implicitSystem-isBorderedDesignCertificate}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~9.29 (iii). -/)]
theorem lureDesign_necessity
    {k r : ℕ} {L : ImplicitSystem n m q} {B : Matrix (Fin n) (Fin k) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ}
    {M₁₁ : Matrix (Fin m) (Fin m) ℝ} {M₁₂ : Matrix (Fin m) (Fin q) ℝ}
    {M₂₂ : Matrix (Fin q) (Fin q) ℝ} {G : Matrix (Fin r) (Fin m) ℝ}
    {K : Matrix (Fin k) (Fin n) ℝ} {KΨ : Matrix (Fin k) (Fin q) ℝ} {c : ℝ}
    (hD : L.D = 0)
    (hG : Gᵀ * G = M₁₁)
    (hM : (fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂).IsSymm)
    (hP : P.PosDef)
    (hBcl : L.B + B * KΨ ≠ 0)
    (hSlater : ∃ (x₀ : Fin n → ℝ) (u₀ : Fin q → ℝ),
      0 < Sum.elim (L.C *ᵥ x₀) u₀ ⬝ᵥ (fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂ *ᵥ Sum.elim (L.C *ᵥ x₀) u₀))
    (hReal : ∀ (Δx : Fin n → ℝ) (Δu : Fin q → ℝ),
      0 ≤ Sum.elim Δx Δu ⬝ᵥ ((L.outputInputMatrixᵀ * fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂ *
        L.outputInputMatrix) *ᵥ Sum.elim Δx Δu) →
      (Δx, Δu) ∈ closure (L.realizableIncrements (fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂)))
    (hContr : ∀ (Ψ : (Fin m → ℝ) → Fin q → ℝ) (u : (Fin n → ℝ) → Fin q → ℝ),
      IsIncrMultiplier (fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂) Ψ → L.IsWellPosed Ψ → L.IsFeedback Ψ u →
        (weightedEuclidean hP).oneSidedLipschitz Set.univ
          ((L.closedLoop B K KΨ).vectorField u) ≤ ((-c : ℝ) : EReal)) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef ∧
      L.IsBorderedDesignCertificate B M₁₂ M₂₂ G c Q (K * Q) KΨ := by
  have hPs : P.IsSymm := hP.isHermitian.isSymm
  -- (N2) for the closed loop, in the form of Theorem 9.15(ii)
  have hSlater' : ∃ (x₀ : Fin n → ℝ) (u₀ : Fin q → ℝ),
      0 < Sum.elim (L.C *ᵥ x₀ + L.D *ᵥ u₀) u₀ ⬝ᵥ
        (fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂ *ᵥ Sum.elim (L.C *ᵥ x₀ + L.D *ᵥ u₀) u₀) := by
    simpa [hD] using hSlater
  -- Theorem 9.15(ii) for the closed loop: the certificate holds with some `λ > 0`
  obtain ⟨lam, hlam, hLMI⟩ := absoluteContractivity_ct_necessity
    (L := L.closedLoop B K KΨ) (c := c) hP hM hBcl hSlater' hReal hContr
  rw [IsCTCertificate, multiplierMatrix_single] at hLMI
  -- the closed loop has the output-input matrix of `L`
  have hT : (L.closedLoop B K KΨ).outputInputMatrix = L.outputInputMatrix := rfl
  have hA : (L.closedLoop B K KΨ).A = L.A + B * K := rfl
  have hB : (L.closedLoop B K KΨ).B = L.B + B * KΨ := rfl
  rw [hT, hA, hB] at hLMI
  -- normalization and change of variables: `Q = (P/λ)⁻¹ = λ P⁻¹`
  obtain ⟨Q, hQdef⟩ : ∃ Q : Matrix (Fin n) (Fin n) ℝ, Q = lam • P⁻¹ := ⟨_, rfl⟩
  have hQ : Q.PosDef := hQdef ▸ hP.inv.smul hlam
  have hQs : Q.IsSymm := hQ.isHermitian.isSymm
  -- `P Q = λ I`
  have hPQ : ∀ p : Fin n → ℝ, P *ᵥ (Q *ᵥ p) = lam • p := by
    intro p
    rw [hQdef, mulVec_mulVec, Matrix.mul_smul,
      Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.2 hP.det_pos.ne'), smul_mulVec, one_mulVec]
  -- symmetry of the bordered matrix
  have hbs : (borderedDesignMatrix L.A B L.B L.C M₁₂ M₂₂ G c Q (K * Q) KΨ).IsSymm := by
    refine IsSymm.fromBlocks (IsSymm.fromBlocks ?_ ?_ (isSymm_fromBlocks_iff.1 hM).2.2.2) ?_
      (by simp [IsSymm])
    · simp only [IsSymm, transpose_add, transpose_mul, transpose_smul, transpose_transpose,
        hQs.eq, Matrix.mul_assoc]
      abel
    · simp only [transpose_add, transpose_mul, transpose_transpose, hQs.eq, Matrix.mul_assoc]
    · simp only [transpose_fromRows, transpose_mul, transpose_transpose, transpose_zero, hQs.eq,
        Matrix.mul_assoc]
  -- the form of the bordered matrix at `[p; Δu; w]` is nonpositive
  have hform : ∀ (p : Fin n → ℝ) (Δu : Fin q → ℝ) (w : Fin r → ℝ),
      Sum.elim (Sum.elim p Δu) w ⬝ᵥ
        (borderedDesignMatrix L.A B L.B L.C M₁₂ M₂₂ G c Q (K * Q) KΨ *ᵥ
          Sum.elim (Sum.elim p Δu) w) ≤ 0 := by
    intro p Δu w
    -- the closed-loop LMI at `[Qp; Δu]`, where `P Q p = λ p`
    have h := hLMI.dotProduct_mulVec_nonneg (Sum.elim (Q *ᵥ p) Δu)
    rw [star_trivial, neg_mulVec, dotProduct_neg, add_mulVec, dotProduct_add, smul_mulVec,
      dotProduct_smul, smul_eq_mul, ctContractionMatrix_form hPs,
      dotProduct_transpose_mul_mul_mulVec, outputInputMatrix_mulVec, hD, zero_mulVec, add_zero,
      dotProduct_fromBlocks_mulVec, hPQ] at h
    simp only [dotProduct_smul, smul_eq_mul] at h
    -- the closed-loop matrix with `Y = KQ`
    have hfield : (L.A + B * K) *ᵥ (Q *ᵥ p) = L.A *ᵥ (Q *ᵥ p) + B *ᵥ ((K * Q) *ᵥ p) := by
      simp only [Matrix.add_mul, add_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    rw [hfield] at h
    -- completing the square (Schur complement of `-I_r`): `0 ≤ ‖w - GCQp‖₂²`
    have hsq := lpNorm_two_sq_eq_dotProduct (w - G *ᵥ (L.C *ᵥ (Q *ᵥ p)))
    simp only [sub_dotProduct, dotProduct_sub,
      dotProduct_comm (G *ᵥ (L.C *ᵥ (Q *ᵥ p))) w] at hsq
    -- `‖GCQp‖² = (CQp)ᵀ M₁₁ (CQp)`, since `M₁₁ = GᵀG`
    have hg : (G *ᵥ (L.C *ᵥ (Q *ᵥ p))) ⬝ᵥ (G *ᵥ (L.C *ᵥ (Q *ᵥ p))) =
        (L.C *ᵥ (Q *ᵥ p)) ⬝ᵥ (M₁₁ *ᵥ (L.C *ᵥ (Q *ᵥ p))) := by
      rw [← hG, ← mulVec_mulVec, dotProduct_transpose_mulVec_left]
    rw [borderedDesignMatrix_form hQs rfl, designMatrix_form hQs rfl]
    -- dividing the LMI by `λ > 0`
    nlinarith [sq_nonneg (lpNorm ℝ 2 (w - G *ᵥ (L.C *ᵥ (Q *ᵥ p))))]
  -- every vector of `ℝ^{n+m+r}` is a stacked vector `[p; Δu; w]`
  refine ⟨Q, hQ, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_of_isSymm hbs.neg) fun v ↦ ?_⟩
  obtain ⟨p, Δu, w, rfl⟩ : ∃ (p : Fin n → ℝ) (Δu : Fin q → ℝ) (w : Fin r → ℝ),
      v = Sum.elim (Sum.elim p Δu) w :=
    ⟨fun i ↦ v (Sum.inl (Sum.inl i)), fun i ↦ v (Sum.inl (Sum.inr i)),
      fun i ↦ v (Sum.inr i), by
        funext j
        rcases j with (j | j) | j <;> rfl⟩
  rw [star_trivial, neg_mulVec, dotProduct_neg]
  exact neg_nonneg.2 (hform p Δu w)

/-- Feasibility of the design LMI at a rate `c` implies feasibility at every smaller rate.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 9.30(i). -/
@[blueprint "ctds:rem:Lure-design-LMIs:bisection"
  (title := "Feasibility at smaller rates")
  (statement := /-- Let $Q \succeq 0$ and $c' \le c$.  If $(Q, Y, K_\Psi)$ is a design certificate
    at rate $c$ (\cref{def:lure-implicitSystem-isDesignCertificate}), then it is also a design
    certificate at rate $c'$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~9.30 (i). -/)]
theorem IsDesignCertificate.antitone_rate
    {k : ℕ} {L : ImplicitSystem n m q} {B : Matrix (Fin n) (Fin k) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ}
    {M₁₂ : Matrix (Fin m) (Fin q) ℝ} {M₂₂ : Matrix (Fin q) (Fin q) ℝ} {Y : Matrix (Fin k) (Fin n) ℝ}
    {KΨ : Matrix (Fin k) (Fin q) ℝ} {c c' : ℝ}
    (hΦ : L.IsDesignCertificate B M₁₂ M₂₂ c Q Y KΨ)
    (hQ : Q.PosSemidef)
    (hc : c' ≤ c) :
    L.IsDesignCertificate B M₁₂ M₂₂ c' Q Y KΨ := by
  have hQs : Q.IsSymm := hQ.isHermitian.isSymm
  -- `-Φ(c') = -Φ(c) + diag(2(c - c') Q, 0)`, a sum of positive semidefinite matrices
  have heq : -(designMatrix L.A B L.B L.C M₁₂ M₂₂ c Q Y KΨ) +
      fromBlocks ((2 * (c - c')) • Q) 0 0ᵀ 0 =
      -(designMatrix L.A B L.B L.C M₁₂ M₂₂ c' Q Y KΨ) := by
    simp only [designMatrix, fromBlocks_neg, fromBlocks_add, transpose_zero, add_zero]
    congr 1
    module
  rw [IsDesignCertificate, ← heq]
  exact hΦ.add ((posSemidef_fromBlocks_zero_iff (hQs.smul _)).2
    ⟨hQ.smul (by linarith), rfl⟩)

/-- Gain bounds: `‖Y‖₂ ≤ ȳ` and `Q ⪰ sIₙ` with `s > 0` give `‖YQ⁻¹‖₂ ≤ ȳ/s`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 9.30(iii). -/
@[blueprint "ctds:rem:Lure-design-LMIs:bounds"
  (title := "Gain bounds")
  (statement := /-- Let $Q \in \mathbb{R}^{n \times n}$ with $Q \succeq s I_n$ for some $s > 0$, and
    let $Y \in \mathbb{R}^{k \times n}$ satisfy $\|Y v\|_2 \le \bar y \|v\|_2$ for all $v \in
    \mathbb{R}^n$ (\cref{def:vectorNorm-lpNorm}). Then the gain $K = Y Q^{-1}$ satisfies
    \[ \|K v\|_2 \le \frac{\bar y}{s} \|v\|_2 \qquad \text{for all } v \in \mathbb{R}^n. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~9.30 (iii). -/)]
theorem gain_bound
    {k : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {Y : Matrix (Fin k) (Fin n) ℝ} {ybar s : ℝ}
    (hs : 0 < s)
    (hQ : (Q - s • 1).PosSemidef)
    (hY : ∀ v, lpNorm ℝ 2 (Y *ᵥ v) ≤ ybar * lpNorm ℝ 2 v)
    (v : Fin n → ℝ) :
    lpNorm ℝ 2 ((Y * Q⁻¹) *ᵥ v) ≤ ybar / s * lpNorm ℝ 2 v := by
  -- the lower bound `Q ⪰ sI` as a form inequality: `s xᵀx ≤ xᵀQx`
  have hform : ∀ x : Fin n → ℝ, s * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x) := by
    intro x
    have h := hQ.dotProduct_mulVec_nonneg x
    rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
      smul_eq_mul] at h
    linarith
  -- hence `Q` has trivial kernel and is invertible
  have hdet : Q.det ≠ 0 := by
    intro h0
    obtain ⟨x, hx, hQx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h := hform x
    rw [hQx, dotProduct_zero] at h
    have hxx := lpNorm_two_sq_eq_dotProduct x
    exact hx (dotProduct_self_eq_zero.1 (by nlinarith [sq_nonneg (lpNorm ℝ 2 x)]))
  -- let `w = Q⁻¹ v`, so that `Q w = v` and `(Y Q⁻¹) v = Y w`
  obtain ⟨w, hw⟩ : ∃ w : Fin n → ℝ, w = Q⁻¹ *ᵥ v := ⟨_, rfl⟩
  have hQw : Q *ᵥ w = v := by
    rw [hw, mulVec_mulVec, Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.2 hdet), one_mulVec]
  -- `s wᵀw ≤ wᵀQw = wᵀv`, and `0 ≤ ‖v - s w‖² = vᵀv - 2s wᵀv + s² wᵀw`
  have h1 := hform w
  rw [hQw] at h1
  have h0 := lpNorm_two_sq_eq_dotProduct (v - s • w)
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm v w] at h0
  -- hence `s ‖w‖ ≤ ‖v‖`
  have hsw : s * lpNorm ℝ 2 w ≤ lpNorm ℝ 2 v := by
    refine (pow_le_pow_iff_left₀ (mul_nonneg hs.le (lpNorm_two_nonneg w))
      (lpNorm_two_nonneg v)
      two_ne_zero).1 ?_
    rw [mul_pow, lpNorm_two_sq_eq_dotProduct, lpNorm_two_sq_eq_dotProduct]
    nlinarith [mul_le_mul_of_nonneg_left h1 hs.le, sq_nonneg (lpNorm ℝ 2 (v - s • w))]
  -- `ȳ ‖w‖ ≤ (ȳ / s) ‖v‖`
  have hYw : (Y * Q⁻¹) *ᵥ v = Y *ᵥ w := by rw [hw, mulVec_mulVec]
  rw [hYw]
  refine (hY w).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hs]
  rcases le_total 0 ybar with hy | hy
  · nlinarith [mul_le_mul_of_nonneg_left hsw hy]
  · nlinarith [(lpNorm_two_nonneg (Y *ᵥ v)).trans (hY v),
      mul_nonneg (lpNorm_two_nonneg w) hs.le]

end Lure
