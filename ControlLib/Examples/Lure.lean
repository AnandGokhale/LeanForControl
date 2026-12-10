/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import ControlLib.Contraction.Lure.Defs
public import ControlLib.Contraction.Norms.RegularPairing
import ControlLib.Contraction.Lure.Vertices

/-!
# Examples of Lur'e systems

The scalar Lur'e system, contractivity without a multiplier certificate, the infeasible sector
design for the two-mass system, and two examples on the hypotheses of the S-Lemma.
-/

@[expose] public section

open Matrix
open VectorNorm (lpNorm lpNorm_two_nonneg lpNorm_two_sq_eq_dotProduct)

namespace Lure

variable {m n p q : ℕ}

section SLemma

variable {ι : Type*} [Fintype ι]

/-- Strict feasibility cannot be removed from the S-Lemma: on `ℝ²`, the constraint
`x₁² ≤ 0` implies `x₁x₂ ≤ 0`, but no `λ ≥ 0` satisfies `x₁x₂ ≤ λx₁²` for all `x`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), the text after
Lemma 9.34. -/
@[blueprint "ctds:lemma:S-revised+revised:slater"
  (title := "Strict feasibility cannot be removed from the S-Lemma")
  (latexEnv := "example")
  (statement := /-- On $\mathbb{R}^2$, every $x$ with $x_1^2 \le 0$ satisfies $x_1 x_2 \le 0$, but
    no $\lambda \ge 0$ satisfies $x_1 x_2 \le \lambda x_1^2$ for all $x \in \mathbb{R}^2$. Hence the
    implication form of the S-Lemma (\cref{ctds:lemma:S-revised+revised}) fails without strict
    feasibility.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), the text after
    Lemma~9.34. -/)]
theorem sLemma_needs_strict_feasibility :
    (∀ x : Fin 2 → ℝ, x 0 ^ 2 ≤ 0 → x 0 * x 1 ≤ 0) ∧
      ¬ ∃ lam ≥ (0 : ℝ), ∀ x : Fin 2 → ℝ, x 0 * x 1 ≤ lam * x 0 ^ 2 := by
  constructor
  · -- `x₁² ≤ 0` forces `x₁ = 0`, hence `x₁ x₂ = 0`
    intro x hx
    have h0 : x 0 = 0 :=
      (pow_eq_zero_iff two_ne_zero).1 (le_antisymm hx (sq_nonneg _))
    exact le_of_eq (by rw [h0, zero_mul])
  · -- a certificate `x₁ x₂ ≤ λ x₁²` fails at `x = (1, λ + 1)`
    rintro ⟨lam, -, h⟩
    have h1 : (1 : ℝ) * (lam + 1) ≤ lam * 1 ^ 2 := by
      simpa using h ![1, lam + 1]
    linarith

/-- Two quadratic constraints, strict feasibility: on `ℝ³`, some `x` satisfies
`x₂² - x₁² < 0` and `x₃² - x₁² < 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 9.35. -/
@[blueprint "ctds:exa:S-two-constraints:feasible"
  (title := "Two quadratic constraints, strict feasibility")
  (latexEnv := "example")
  (statement := /-- On $\mathbb{R}^3$, the constraints $x_2^2 - x_1^2 \le 0$ and
    $x_3^2 - x_1^2 \le 0$ are strictly feasible at a common point: some $x \in \mathbb{R}^3$
    satisfies $x_2^2 - x_1^2 < 0$ and $x_3^2 - x_1^2 < 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Example~9.35. -/)]
theorem sProcedure_two_constraints_feasible :
    ∃ x : Fin 3 → ℝ, x 1 ^ 2 - x 0 ^ 2 < 0 ∧ x 2 ^ 2 - x 0 ^ 2 < 0 :=
  -- strict feasibility at the common point `x = (1, 0, 0)`
  ⟨![1, 0, 0], by norm_num, by norm_num⟩

/-- Two quadratic constraints, the implication: on `ℝ³`, every `x` with `x₂² - x₁² ≤ 0` and
`x₃² - x₁² ≤ 0` satisfies `-(x₁ + x₂)(x₁ + x₃) ≤ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 9.35. -/
@[blueprint "ctds:exa:S-two-constraints:implication"
  (title := "Two quadratic constraints, the implication")
  (latexEnv := "example")
  (statement := /-- On $\mathbb{R}^3$, every $x$ satisfying the constraints
    $x_2^2 - x_1^2 \le 0$ and $x_3^2 - x_1^2 \le 0$ satisfies $-(x_1 + x_2)(x_1 + x_3) \le 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Example~9.35. -/)]
theorem sProcedure_two_constraints_implication (x : Fin 3 → ℝ)
    (h₂ : x 1 ^ 2 - x 0 ^ 2 ≤ 0) (h₃ : x 2 ^ 2 - x 0 ^ 2 ≤ 0) :
    -((x 0 + x 1) * (x 0 + x 2)) ≤ 0 := by
  -- the two constraints say `|x₂| ≤ |x₁|` and `|x₃| ≤ |x₁|`
  have h1 : |x 1| ≤ |x 0| := sq_le_sq.1 (by linarith)
  have h2 : |x 2| ≤ |x 0| := sq_le_sq.1 (by linarith)
  -- each of `x₁ + x₂`, `x₁ + x₃` is zero or has the sign of `x₁`
  rcases le_total 0 (x 0) with h0 | h0
  · rw [abs_of_nonneg h0] at h1 h2
    have ha : 0 ≤ x 0 + x 1 := by linarith [(abs_le.1 h1).1]
    have hb : 0 ≤ x 0 + x 2 := by linarith [(abs_le.1 h2).1]
    exact neg_nonpos.2 (mul_nonneg ha hb)
  · rw [abs_of_nonpos h0] at h1 h2
    have ha : x 0 + x 1 ≤ 0 := by linarith [(abs_le.1 h1).2]
    have hb : x 0 + x 2 ≤ 0 := by linarith [(abs_le.1 h2).2]
    exact neg_nonpos.2 (mul_nonneg_of_nonpos_of_nonpos ha hb)

/-- Two quadratic constraints, no certificate: on `ℝ³`, no `λ₂, λ₃ ≥ 0` satisfy
`-(x₁ + x₂)(x₁ + x₃) ≤ λ₂ (x₂² - x₁²) + λ₃ (x₃² - x₁²)` for all `x`, although the constraints are
strictly feasible (`sProcedure_two_constraints_feasible`) and imply `-(x₁ + x₂)(x₁ + x₃) ≤ 0`
(`sProcedure_two_constraints_implication`).

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 9.35. -/
@[blueprint "ctds:exa:S-two-constraints:no-certificate"
  (title := "Failure of necessity with two quadratic constraints")
  (latexEnv := "example")
  (statement := /-- On $\mathbb{R}^3$, no $\lambda_2, \lambda_3 \ge 0$ satisfy
    \[ -(x_1 + x_2)(x_1 + x_3) \le \lambda_2 (x_2^2 - x_1^2) + \lambda_3 (x_3^2 - x_1^2)
      \qquad \text{for all } x \in \mathbb{R}^3, \]
    although the two constraints are strictly feasible at a common point
    (\cref{ctds:exa:S-two-constraints:feasible}) and imply $-(x_1 + x_2)(x_1 + x_3) \le 0$
    (\cref{ctds:exa:S-two-constraints:implication}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Example~9.35. -/)]
theorem sProcedure_two_constraints_no_certificate :
    ¬ ∃ lam₂ ≥ (0 : ℝ), ∃ lam₃ ≥ (0 : ℝ), ∀ x : Fin 3 → ℝ,
      -((x 0 + x 1) * (x 0 + x 2)) ≤
        lam₂ * (x 1 ^ 2 - x 0 ^ 2) + lam₃ * (x 2 ^ 2 - x 0 ^ 2) := by
  rintro ⟨lam₂, h₂, lam₃, h₃, h⟩
  -- evaluation at `(1, -1, 0)` gives `0 ≤ -λ₃`
  have ha : lam₃ ≤ 0 := by
    have := h ![1, -1, 0]
    norm_num at this
    linarith
  -- evaluation at `(1, 0, -1)` gives `0 ≤ -λ₂`
  have hb : lam₂ ≤ 0 := by
    have := h ![1, 0, -1]
    norm_num at this
    linarith
  -- evaluation at `(0, 1, -1)` gives `1 ≤ λ₂ + λ₃`
  have hc : 1 ≤ lam₂ + lam₃ := by
    have := h ![0, 1, -1]
    norm_num at this
    linarith
  linarith

end SLemma

/-- Scalar Lur'e system, direct argument: for `ẋ = ax - φ(x)` with `φ` `(σ₁, σ₂)` slope-restricted,
`(f x₁ - f x₂)(x₁ - x₂) ≤ (a - σ₁)(x₁ - x₂)²`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 9.3. -/
@[blueprint "ctds:exa:scalar-Lure:direct"
  (title := "Scalar Lur'e system, direct argument")
  (latexEnv := "example")
  (statement := /-- Let $a, \sigma_1, \sigma_2 \in \mathbb{R}$ and let $\varphi : \mathbb{R} \to
    \mathbb{R}$ be $(\sigma_1, \sigma_2)$ slope-restricted
    (\cref{ctds:eq:Corless-slope-restricted:increment}). The vector field $f(x) = a x - \varphi(x)$
    satisfies
    \[ \bigl(f(x_1) - f(x_2)\bigr)(x_1 - x_2) \le (a - \sigma_1)(x_1 - x_2)^2
      \qquad \text{for all } x_1, x_2 \in \mathbb{R}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Example~9.3. -/)]
theorem scalarLure_osL_le
    {a σ₁ σ₂ : ℝ} {φ : ℝ → ℝ}
    (hφ : SlopeRestricted σ₁ σ₂ φ)
    (x₁ x₂ : ℝ) :
    ((a * x₁ - φ x₁) - (a * x₂ - φ x₂)) * (x₁ - x₂) ≤ (a - σ₁) * (x₁ - x₂) ^ 2 := by
  -- the lower slope bound `σ₁ Δx² ≤ Δφ Δx`
  have h : σ₁ * (x₁ - x₂) ^ 2 ≤ (φ x₁ - φ x₂) * (x₁ - x₂) := (hφ x₁ x₂).1
  -- `(f x₁ - f x₂) Δx = a Δx² - Δφ Δx ≤ (a - σ₁) Δx²`
  calc ((a * x₁ - φ x₁) - (a * x₂ - φ x₂)) * (x₁ - x₂)
      = a * (x₁ - x₂) ^ 2 - (φ x₁ - φ x₂) * (x₁ - x₂) := by ring
    _ ≤ a * (x₁ - x₂) ^ 2 - σ₁ * (x₁ - x₂) ^ 2 := sub_le_sub_left h _
    _ = (a - σ₁) * (x₁ - x₂) ^ 2 := by ring

/-- Scalar Lur'e system, the certificate at the optimal rate: at `c = σ₁ - a` and
`λ = 2/(σ₂ - σ₁)`, the matrix of the scalar LMI equals `-λ [σ₁, -1]ᵀ[σ₁, -1]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 9.3. -/
@[blueprint "ctds:exa:scalar-Lure:certificate"
  (title := "Scalar Lur'e system, certificate at the optimal rate")
  (latexEnv := "example")
  (statement := /-- Let $a \in \mathbb{R}$ and $\sigma_1 < \sigma_2$, and set $c = \sigma_1 - a$ and
    $\lambda = 2/(\sigma_2 - \sigma_1)$.  With the multiplier matrix $M_{\sigma_1,\sigma_2}$
    (\cref{ctds:eq:M-for-sigma1sigma2}),
    \[ \begin{bmatrix} 2a + 2c & -1 \\ -1 & 0 \end{bmatrix} + \lambda M_{\sigma_1,\sigma_2}
      = -\lambda \begin{bmatrix} \sigma_1 \\ -1 \end{bmatrix}
      \begin{bmatrix} \sigma_1 \\ -1 \end{bmatrix}^\top, \]
    a negative semidefinite matrix.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Example~9.3. -/)]
theorem scalarLure_certificate
    {a σ₁ σ₂ : ℝ}
    (hσ : σ₁ < σ₂) :
    !![2 * a + 2 * (σ₁ - a), -1; -1, 0] + (2 / (σ₂ - σ₁)) • slopeMultiplier σ₁ σ₂ =
      -((2 / (σ₂ - σ₁)) • vecMulVec ![σ₁, -1] ![σ₁, -1]) := by
  have hne : σ₂ - σ₁ ≠ 0 := (sub_pos.2 hσ).ne'
  -- name the multiplier `λ = 2/(σ₂ - σ₁)`; all that is used is `λ (σ₂ - σ₁) = 2`
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = 2 / (σ₂ - σ₁) := ⟨_, rfl⟩
  have hl : lam * (σ₂ - σ₁) = 2 := (eq_div_iff hne).1 hlam
  rw [← hlam, slopeMultiplier]
  -- compare the four entries
  ext i j
  fin_cases i <;> fin_cases j
  · -- `2a + 2(σ₁ - a) - λσ₁σ₂ = -λσ₁²`
    change 2 * a + 2 * (σ₁ - a) + lam * (-(σ₁ * σ₂)) = -(lam * (σ₁ * σ₁))
    linear_combination (-σ₁) * hl
  · -- `-1 + λ(σ₁ + σ₂)/2 = λσ₁`
    change (-1 : ℝ) + lam * ((σ₁ + σ₂) / 2) = -(lam * (σ₁ * (-1)))
    linear_combination (1 / 2) * hl
  · change (-1 : ℝ) + lam * ((σ₁ + σ₂) / 2) = -(lam * ((-1) * σ₁))
    linear_combination (1 / 2) * hl
  · -- `-λ = -λ`
    change (0 : ℝ) + lam * (-1) = -(lam * ((-1) * (-1)))
    ring

/-- Scalar Lur'e system, exact range of certified rates: the scalar LMI
`[2a + 2c, -1; -1, 0] + λ M_{σ₁,σ₂} ⪯ 0` holds for some `λ ≥ 0` if and only if
`c ≤ σ₁ - a`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 9.3. -/
@[blueprint "ctds:exa:scalar-Lure:lmi"
  (title := "Scalar Lur'e system, exact range of certified rates")
  (latexEnv := "example")
  (statement := /-- Let $a, c \in \mathbb{R}$ and $\sigma_1 < \sigma_2$. Some $\lambda \ge 0$
    satisfies the scalar LMI
    \[ \begin{bmatrix} 2a + 2c & -1 \\ -1 & 0 \end{bmatrix} + \lambda M_{\sigma_1,\sigma_2}
      \preceq 0 \]
    (\cref{ctds:eq:M-for-sigma1sigma2}) if and only if $c \le \sigma_1 - a$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Example~9.3. -/)]
theorem scalarLure_lmi_iff
    {a c σ₁ σ₂ : ℝ}
    (hσ : σ₁ < σ₂) :
    (∃ lam ≥ (0 : ℝ),
      (-(!![2 * a + 2 * c, -1; -1, 0] + lam • slopeMultiplier σ₁ σ₂)).PosSemidef) ↔
      c ≤ σ₁ - a := by
  -- a `2 × 2` matrix with equal off-diagonal entries is symmetric
  have hsymm : ∀ p q r : ℝ, (!![p, q; q, r] : Matrix (Fin 2) (Fin 2) ℝ).IsSymm :=
    fun p q r ↦ Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  have hsM : (slopeMultiplier σ₁ σ₂).IsSymm := by
    rw [slopeMultiplier]
    exact hsymm _ _ _
  -- its quadratic form is `p v₀² + 2 q v₀ v₁ + r v₁²`
  have hform : ∀ (p q r : ℝ) (v : Fin 2 → ℝ), v ⬝ᵥ (!![p, q; q, r] *ᵥ v) =
      p * v 0 ^ 2 + 2 * q * v 0 * v 1 + r * v 1 ^ 2 := by
    intro p q r v
    simp [dotProduct, mulVec, Fin.sum_univ_two]
    ring
  -- the quadratic form of the LMI matrix
  have key : ∀ (lam : ℝ) (v : Fin 2 → ℝ),
      v ⬝ᵥ ((-(!![2 * a + 2 * c, -1; -1, 0] + lam • slopeMultiplier σ₁ σ₂)) *ᵥ v) =
        -((2 * a + 2 * c) * v 0 ^ 2 - 2 * v 0 * v 1 +
          lam * (-(σ₁ * σ₂) * v 0 ^ 2 + (σ₁ + σ₂) * v 0 * v 1 - v 1 ^ 2)) := by
    intro lam v
    rw [neg_mulVec, dotProduct_neg, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul,
      smul_eq_mul, slopeMultiplier, hform (2 * a + 2 * c) (-1) 0 v,
      hform (-(σ₁ * σ₂)) ((σ₁ + σ₂) / 2) (-1) v]
    ring
  constructor
  · -- no larger rate: evaluate the LMI at the increment `(1, σ₁)` of the linear member
    -- `φ(y) = σ₁ y`, where the multiplier form vanishes
    rintro ⟨lam, -, hpsd⟩
    obtain ⟨v, hv0, hv1⟩ : ∃ v : Fin 2 → ℝ, v 0 = 1 ∧ v 1 = σ₁ :=
      ⟨![1, σ₁], by simp, by simp⟩
    have h := hpsd.dotProduct_mulVec_nonneg v
    rw [star_trivial, key, hv0, hv1] at h
    have h' : 0 ≤ 2 * (σ₁ - a - c) := h.trans_eq (by ring)
    linarith
  · -- every rate `c ≤ σ₁ - a` is certified by `λ = 2 / (σ₂ - σ₁)`
    intro hc
    have hpos : 0 < σ₂ - σ₁ := sub_pos.2 hσ
    obtain ⟨lam, hlam0, hlamσ⟩ : ∃ lam : ℝ, 0 < lam ∧ lam * (σ₂ - σ₁) = 2 :=
      ⟨2 / (σ₂ - σ₁), div_pos two_pos hpos, div_mul_cancel₀ 2 hpos.ne'⟩
    refine ⟨lam, hlam0.le, ?_⟩
    have hherm :
        (-(!![2 * a + 2 * c, -1; -1, 0] + lam • slopeMultiplier σ₁ σ₂)).IsHermitian :=
      isHermitian_of_isSymm (((hsymm (2 * a + 2 * c) (-1) 0).add (hsM.smul lam)).neg)
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v ↦ ?_
    rw [star_trivial, key]
    -- the form is `λ (σ₁ v₀ - v₁)² + 2 (σ₁ - a - c) v₀²`
    have e : -((2 * a + 2 * c) * v 0 ^ 2 - 2 * v 0 * v 1 +
          lam * (-(σ₁ * σ₂) * v 0 ^ 2 + (σ₁ + σ₂) * v 0 * v 1 - v 1 ^ 2)) =
        lam * (σ₁ * v 0 - v 1) ^ 2 + 2 * (σ₁ - a - c) * v 0 ^ 2 := by
      linear_combination (σ₁ * v 0 ^ 2 - v 0 * v 1) * hlamσ
    rw [e]
    have hc' : 0 ≤ σ₁ - a - c := by linarith
    exact add_nonneg (mul_nonneg hlam0.le (sq_nonneg _))
      (mul_nonneg (mul_nonneg zero_le_two hc') (sq_nonneg _))

/-- The skew-symmetric matrix `K = (2/√3) [0, 1, -1; -1, 0, 1; 1, -1, 0]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 9.17. -/
@[blueprint "ctds:exa:Lure-multiplier-gap:matrix"
  (title := "Skew-symmetric interconnection matrix")
  (statement := /--
    \[ K = \frac{2}{\sqrt{3}} \begin{bmatrix} 0 & 1 & -1 \\ -1 & 0 & 1 \\ 1 & -1 & 0 \end{bmatrix}.
    \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Example~9.17. -/)]
noncomputable def gapK : Matrix (Fin 3) (Fin 3) ℝ :=
  (2 / Real.sqrt 3) • !![0, 1, -1; -1, 0, 1; 1, -1, 0]

/-- Absolute contractivity without a multiplier certificate, the rate: for `ẋ = -x + ψ(Kx)`
with `ψ` elementwise `(0, 1)` slope-restricted, `sup_ψ osL₂(f) = -1 + √(2/3)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 9.17. -/
@[blueprint "ctds:exa:Lure-multiplier-gap:contractivity"
  (title := "Absolute contractivity without a multiplier certificate, the rate")
  (latexEnv := "example")
  (statement := /-- Let $K \in \mathbb{R}^{3 \times 3}$ be the matrix of
    \cref{ctds:exa:Lure-multiplier-gap:matrix}, and
    for maps $\psi_1, \psi_2, \psi_3 : \mathbb{R} \to \mathbb{R}$ let $f_\psi(x) = -x + \psi(K x)$
    be the Lur'e vector field (\cref{ctds:eq:vector-field:Lure}). For $b \in \mathbb{R}$, every
    $f_\psi$ with each $\psi_i$ $(0, 1)$ slope-restricted
    (\cref{ctds:eq:Corless-slope-restricted:increment}) has Euclidean one-sided Lipschitz constant
    at most $b$ (\cref{def:vectorNorm-oneSidedLipschitz}) if and only if $b \ge -1 + \sqrt{2/3}$.
    Hence $\sup_\psi \operatorname{osL}_2(f_\psi) = -1 + \sqrt{2/3} < 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Example~9.17. -/)]
theorem multiplierGap_osL_le_iff
    {b : ℝ} :
    (∀ ψ : Fin 3 → ℝ → ℝ, (∀ i, SlopeRestricted 0 1 (ψ i)) →
        (lpNorm ℝ 2).oneSidedLipschitz Set.univ
          (lureField (-LinearMap.id) LinearMap.id gapK.mulVecLin ψ) ≤ b) ↔
      -1 + Real.sqrt (2 / 3) ≤ b := by
  -- the integer matrix `[0, 1, -1; -1, 0, 1; 1, -1, 0]` is skew-symmetric
  have hM₀ : (!![0, 1, -1; -1, 0, 1; 1, -1, 0] : Matrix (Fin 3) (Fin 3) ℝ)ᵀ =
      -!![0, 1, -1; -1, 0, 1; 1, -1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  -- hence so is `K`
  have hK : gapKᵀ = -gapK := by
    unfold gapK
    rw [transpose_smul, hM₀, smul_neg]
  -- each row of the integer matrix has squared Euclidean norm `2`
  have hrow₀ : ∀ i : Fin 3,
      (!![0, 1, -1; -1, 0, 1; 1, -1, 0] : Matrix (Fin 3) (Fin 3) ℝ) i ⬝ᵥ
        (!![0, 1, -1; -1, 0, 1; 1, -1, 0] : Matrix (Fin 3) (Fin 3) ℝ) i = 2 := by
    intro i
    fin_cases i <;> norm_num [dotProduct, Fin.sum_univ_three]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs23 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hc : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by
    rw [div_pow, hs3]
    norm_num
  have hnn : 0 ≤ 2 * Real.sqrt (2 / 3) := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  -- each row of `K` has Euclidean norm `2√(2/3)`
  have hrow : ∀ i : Fin 3, lpNorm ℝ 2 (gapK i) = 2 * Real.sqrt (2 / 3) := by
    intro i
    have hgi : gapK i = (2 / Real.sqrt 3) •
        (!![0, 1, -1; -1, 0, 1; 1, -1, 0] : Matrix (Fin 3) (Fin 3) ℝ) i := rfl
    -- the squares agree: `(2/√3)² · 2 = 8/3 = (2√(2/3))²`
    refine (pow_left_inj₀ (lpNorm_two_nonneg _) hnn two_ne_zero).1 ?_
    rw [lpNorm_two_sq_eq_dotProduct, hgi, smul_dotProduct, dotProduct_smul, hrow₀ i, smul_eq_mul,
      smul_eq_mul]
    linear_combination 2 * hc - 4 * hs23
  -- the skew-symmetric criterion: the bound `b` holds iff every row norm is at most `2(b + 1)`
  refine (lureSkew_three_osL_le_iff hK).trans ⟨fun h ↦ ?_, fun h i ↦ ?_⟩
  · linarith [hrow 0 ▸ h 0]
  · linarith [hrow i]

/-- Absolute contractivity without a multiplier certificate, no LMI: for no `P ≻ 0`, `c > 0` and
symmetric `Λ` does the LMI with the multiplier `[0, Λ; Λ, -2Λ]` hold.  This includes the
diagonal multipliers `Λ = diag(λ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 9.17. -/
@[blueprint "ctds:exa:Lure-multiplier-gap:no-certificate"
  (title := "Absolute contractivity without a multiplier certificate, no LMI")
  (latexEnv := "example")
  (statement := /-- Let $K$ be the matrix of \cref{ctds:exa:Lure-multiplier-gap:matrix}, let
    $P = P^\top \succ 0$, $c > 0$, and let $\Lambda \in \mathbb{R}^{3 \times 3}$ be symmetric.
    Let $N_c$ be the continuous-time
    contraction matrix of $(-I_3, P, I_3, c)$ (\cref{def:lure-ctContractionMatrix}) and $T$ the
    output-input matrix (\cref{ctds:eq:Lure-T}) of the implicit Lur'e system $(-I_3, I_3, K, 0)$
    (\cref{def:lure-implicitSystem}). Then the continuous-time multiplier certificate
    (\cref{ctds:eq:Lure-LMI-implicit}) with the single multiplier below and weight
    $1$,
    \[ N_c + T^\top \begin{bmatrix} 0 & \Lambda \\ \Lambda & -2\Lambda \end{bmatrix} T
      \preceq 0, \]
    fails.  In particular it fails for every diagonal
    $\Lambda = \operatorname{diag}(\lambda_1, \lambda_2, \lambda_3)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Example~9.17. -/)]
theorem multiplierGap_no_certificate
    {P Λ : Matrix (Fin 3) (Fin 3) ℝ} {c : ℝ}
    (hP : P.PosDef)
    (hc : 0 < c)
    (hΛ : Λ.IsSymm) :
    ¬ (⟨-1, 1, gapK, 0⟩ : ImplicitSystem 3 3 3).IsCTCertificate P c
        ![fromBlocks 0 Λ Λ ((-2 : ℝ) • Λ)] ![1] := by
  intro hLMI
  rw [ImplicitSystem.IsCTCertificate, ImplicitSystem.multiplierMatrix_single, one_smul] at hLMI
  have hPs : P.IsSymm := by
    have h := hP.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  -- the LMI at `[x; u]`: `2(c-1) xᵀPx + 2 uᵀPx + 2 uᵀΛKx - 2 uᵀΛu ≤ 0`
  have hform : ∀ x u : Fin 3 → ℝ,
      2 * c * (x ⬝ᵥ (P *ᵥ x)) + 2 * (u ⬝ᵥ (P *ᵥ x)) - 2 * (x ⬝ᵥ (P *ᵥ x)) +
        2 * (u ⬝ᵥ (Λ *ᵥ (gapK *ᵥ x))) - 2 * (u ⬝ᵥ (Λ *ᵥ u)) ≤ 0 := by
    intro x u
    have h := hLMI.dotProduct_mulVec_nonneg (Sum.elim x u)
    rw [star_trivial, neg_mulVec, dotProduct_neg, add_mulVec, dotProduct_add,
      ctContractionMatrix_form hPs, dotProduct_transpose_mul_mul_mulVec,
      ImplicitSystem.outputInputMatrix_mulVec, dotProduct_fromBlocks_mulVec] at h
    simp only [neg_mulVec, one_mulVec, zero_mulVec, add_zero, zero_add, dotProduct_zero,
      smul_mulVec, dotProduct_smul, smul_eq_mul, add_dotProduct, neg_dotProduct] at h
    linarith [hΛ.dotProduct_mulVec_comm (x := gapK *ᵥ x) (y := u)]
  -- `K = t K₀` with `3t² = 4`
  obtain ⟨t, ht2, hK⟩ : ∃ t : ℝ, 3 * t ^ 2 = 4 ∧
      gapK = t • (!![0, 1, -1; -1, 0, 1; 1, -1, 0] : Matrix (Fin 3) (Fin 3) ℝ) := by
    refine ⟨2 / Real.sqrt 3, ?_, rfl⟩
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  -- a matrix-vector product in dimension three
  have hmul3 : ∀ (X : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) (i : Fin 3),
      (X *ᵥ x) i = X i 0 * x 0 + X i 1 * x 1 + X i 2 * x 2 := by
    intro X x i
    simp only [mulVec, dotProduct, Fin.sum_univ_three]
  -- the components of `Kx`
  have hg : ∀ x : Fin 3 → ℝ, (gapK *ᵥ x) 0 = t * (x 1 - x 2) ∧
      (gapK *ᵥ x) 1 = t * (x 2 - x 0) ∧ (gapK *ᵥ x) 2 = t * (x 0 - x 1) := by
    intro x
    rw [hK, smul_mulVec]
    refine ⟨?_, ?_, ?_⟩ <;> rw [Pi.smul_apply, smul_eq_mul, hmul3] <;> congr 1 <;> norm_num <;>
      ring
  -- vectors of `ℝ³` are equal when their three components are
  have hext : ∀ v w : Fin 3 → ℝ, v 0 = w 0 → v 1 = w 1 → v 2 = w 2 → v = w :=
    fun v w h0 h1 h2 ↦ funext fun i ↦ by fin_cases i <;> assumption
  -- a nonzero vector `a` orthogonal to `(1, 1, 1)`: on such vectors `K² = -4`
  obtain ⟨a, ha, hsum⟩ : ∃ a : Fin 3 → ℝ, a ≠ 0 ∧ a 0 + a 1 + a 2 = 0 := by
    exact ⟨![1, -1, 0], fun h ↦ one_ne_zero (congrFun h 0), by norm_num⟩
  have hKK : gapK *ᵥ (gapK *ᵥ a) = (-4 : ℝ) • a := by
    obtain ⟨g0, g1, g2⟩ := hg a
    obtain ⟨k0, k1, k2⟩ := hg (gapK *ᵥ a)
    refine hext _ _ ?_ ?_ ?_
    · rw [k0, g1, g2, Pi.smul_apply, smul_eq_mul]
      linear_combination (-(a 0)) * ht2 + t ^ 2 * hsum
    · rw [k1, g2, g0, Pi.smul_apply, smul_eq_mul]
      linear_combination (-(a 1)) * ht2 + t ^ 2 * hsum
    · rw [k2, g0, g1, Pi.smul_apply, smul_eq_mul]
      linear_combination (-(a 2)) * ht2 + t ^ 2 * hsum
  -- real and imaginary parts `p`, `q` of an eigenvector `z = p + iq` with `Kz = 2iz`
  obtain ⟨p, q, hp, hKp, hKq⟩ : ∃ p q : Fin 3 → ℝ,
      p ≠ 0 ∧ gapK *ᵥ p = (-2 : ℝ) • q ∧ gapK *ᵥ q = (2 : ℝ) • p := by
    refine ⟨a, (-(1 / 2) : ℝ) • (gapK *ᵥ a), ha, ?_, ?_⟩
    · rw [smul_smul, show (-2 : ℝ) * -(1 / 2) = 1 by norm_num, one_smul]
    · rw [mulVec_smul, hKK, smul_smul, show (-(1 / 2) : ℝ) * -4 = 2 by norm_num]
  have hpp := hP.dotProduct_mulVec_pos hp
  have hqq := hP.posSemidef.dotProduct_mulVec_nonneg q
  rw [star_trivial] at hpp hqq
  -- the LMI at the real and imaginary parts of `v = (z, (1 + i)z)`
  have h1 := hform p (p - q)
  have h2 := hform q (p + q)
  rw [hKp] at h1
  rw [hKq] at h2
  simp only [mulVec_smul, mulVec_sub, dotProduct_smul, dotProduct_sub, sub_dotProduct,
    smul_eq_mul] at h1
  simp only [mulVec_smul, mulVec_add, dotProduct_smul, dotProduct_add, add_dotProduct,
    smul_eq_mul] at h2
  -- the two forms add up to `2c (pᵀPp + qᵀPq) > 0`
  linarith [hPs.dotProduct_mulVec_comm (x := q) (y := p),
    hΛ.dotProduct_mulVec_comm (x := q) (y := p), mul_pos hc hpp, mul_nonneg hc.le hqq]

/-- Two masses and a nonlinear spring: the sufficient design LMI `Φ(Q, Y, K_Ψ) ⪯ 0`
with the sector multiplier (`M₁₂ = 5/2`, `M₂₂ = -2`) is infeasible for every `c > 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 9.31. -/
@[blueprint "ctds:exa:Lure-two-mass:sector-infeasible"
  (title := "Two masses and a nonlinear spring, infeasible sector design")
  (latexEnv := "example")
  (statement := /-- Let $A = \begin{bmatrix} 0 & I_2 \\ 0 & 0 \end{bmatrix} \in
    \mathbb{R}^{4 \times 4}$, $B = e_3$, $B_\Psi = e_4 - e_3$, $C = \begin{bmatrix} 1 & -1 & 0 & 0
    \end{bmatrix}$, and the sector multiplier entries $M_{12} = 5/2$ and $M_{22} = -2$. For every $c
    > 0$, every $Q = Q^\top \succ 0$ in $\mathbb{R}^{4 \times 4}$, every $Y \in
    \mathbb{R}^{1 \times 4}$ and every $K_\Psi \in \mathbb{R}$, the design matrix $\Phi(Q, Y,
    K_\Psi)$ (\cref{ctds:eq:design-LMI-base:matrix}) is not negative semidefinite:
    $(Q, Y, K_\Psi)$ is not a design certificate (\cref{ctds:eq:design-LMI-base:lmi}) of the
    plant with Lur'e
    part $(A, B_\Psi, C, 0)$ (\cref{def:lure-implicitSystem}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Example~9.31. -/)]
theorem twoMass_sectorDesign_infeasible
    {c : ℝ}
    (hc : 0 < c)
    (Q : Matrix (Fin 4) (Fin 4) ℝ)
    (Y : Matrix (Fin 1) (Fin 4) ℝ)
    (KΨ : Matrix (Fin 1) (Fin 1) ℝ)
    (hQ : Q.PosDef) :
    ¬ (⟨!![0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0], !![0; 0; -1; 1], !![1, -1, 0, 0],
        0⟩ : ImplicitSystem 4 1 1).IsDesignCertificate !![0; 0; 1; 0] !![5 / 2] !![-2] c Q Y
          KΨ := by
  intro hΦ
  rw [ImplicitSystem.IsDesignCertificate] at hΦ
  -- the quadratic form of a `4 × 4` matrix at `e₄` is its `(4, 4)` entry
  have hentry : ∀ X : Matrix (Fin 4) (Fin 4) ℝ,
      (fun i : Fin 4 ↦ if i = 3 then (1 : ℝ) else 0) ⬝ᵥ
        (X *ᵥ fun i : Fin 4 ↦ if i = 3 then (1 : ℝ) else 0) = X 3 3 := by
    intro X
    simp [dotProduct, mulVec]
  -- `e₄ ≠ 0`, hence `Q₄₄ = e₄ᵀ Q e₄ > 0`
  have he : (fun i : Fin 4 ↦ if i = 3 then (1 : ℝ) else 0) ≠ 0 := by
    intro h
    have h3 := congrFun h 3
    simp at h3
  have hQ44 : 0 < Q 3 3 := by
    have hpos := hQ.dotProduct_mulVec_pos he
    rw [star_trivial, hentry] at hpos
    exact hpos
  -- the input does not act on the second mass: if the fourth rows of `A` and `B` vanish,
  -- the `(4, 4)` entry of `AQ + QAᵀ + BY + YᵀBᵀ + 2cQ` is `2c Q₄₄`, whatever the gain `Y`
  have hdiag : ∀ (A : Matrix (Fin 4) (Fin 4) ℝ) (B : Matrix (Fin 4) (Fin 1) ℝ),
      (∀ k, A 3 k = 0) → (∀ k, B 3 k = 0) →
      (A * Q + Q * Aᵀ + B * Y + Yᵀ * Bᵀ + (2 * c) • Q) 3 3 = 2 * c * Q 3 3 := by
    intro A B hA hB
    simp [Matrix.mul_apply, hA, hB]
  -- evaluate the LMI at `[e₄; 0]`: only the upper-left block contributes
  have h := hΦ.dotProduct_mulVec_nonneg
    (Sum.elim (fun i : Fin 4 ↦ if i = 3 then (1 : ℝ) else 0) (0 : Fin 1 → ℝ))
  rw [star_trivial, neg_mulVec, dotProduct_neg, designMatrix,
    dotProduct_fromBlocks_mulVec] at h
  simp only [mulVec_zero, dotProduct_zero, zero_dotProduct, add_zero] at h
  rw [hentry, hdiag] at h
  · -- `0 ≤ -2c Q₄₄` contradicts `c > 0` and `Q₄₄ > 0`
    linarith [mul_pos hc hQ44]
  · -- the fourth row of `A` is zero
    intro k
    fin_cases k <;> rfl
  · -- the fourth entry of `B = e₃` is zero
    intro k
    fin_cases k; rfl

end Lure
