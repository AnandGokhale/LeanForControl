/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import ControlLib.Analysis.SpecialFunctions.Saturation
public import ControlLib.Analysis.SpecialFunctions.Tanh
public import ControlLib.Analysis.ConvexAnalysis.MoreauEnvelope
public import ControlLib.Contraction.Norms.WeightedNorm
public import ControlLib.Contraction.Norms.RegularPairing
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import ControlLib.Analysis.AbsolutelyContinuous
import ControlLib.Contraction.Norms.OneSidedLipschitz

/-!
# Activation functions

Scalar activation functions `φ : ℝ → ℝ`, their slope restrictions, and the elementwise maps
`Φ(x) = (φ₁(x₁), …, φₙ(xₙ))` they define on `ℝⁿ`.

## Main definitions

* `SlopeRestricted σ₁ σ₂ φ` — the incremental sector bound
  `σ₁ (y₁ - y₂)² ≤ (φ y₁ - φ y₂)(y₁ - y₂) ≤ σ₂ (y₁ - y₂)²`.  Weakly increasing is Mathlib's
  `Monotone`, and `1`-Lipschitz is Mathlib's `LipschitzWith 1`.
* `elementwiseMap φ` — the elementwise map `x ↦ (φᵢ(xᵢ))ᵢ`.
* The catalogue: `relu` (`max {0, t}`, the saturation `sat_{[0, +∞]}`), `unitSaturation` (a
  special case of `saturation`), `leakyReLU a`
  (`max {t, a t}`; for `a < 0` the negative-slope leaky ReLU), `shiftedReLU lam`
  (`z ↦ relu (z - lam)`); `Real.tanh`, `Real.sigmoid` and `softThreshold` come from Mathlib and
  from `Saturation.lean`.
* The potentials `leakyReLUPotential`, `tanhPotential`, `sigmoidPotential` whose proximal
  operators are the activation functions.

## Main results

* Characterizations of slope restriction: ordered increments, secant slopes, the Lipschitz bound,
  the `(-1, 1)` and `(0, 1)` classes, and the pointwise derivative test.
* The slope class of each catalogue function, and the derivative bounds of `tanh` and of the
  logistic sigmoid.
* Lipschitz and one-sided Lipschitz bounds for elementwise maps, and their diagonal Jacobians.
* `(0, 1)` slope-restricted functions are exactly the proximal operators of closed convex proper
  functions of one variable, and elementwise maps of proximal operators are proximal operators.
-/

@[expose] public section

open Set Matrix
open scoped NNReal

/-! ### Slope restriction -/

/-- `φ` is `(σ₁, σ₂)` slope-restricted: the incremental sector bound
`σ₁ (y₁ - y₂)² ≤ (φ y₁ - φ y₂)(y₁ - y₂) ≤ σ₂ (y₁ - y₂)²` holds for all `y₁, y₂`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 9.2. -/
@[blueprint "ctds:eq:Corless-slope-restricted:increment"
  (title := "Slope-restricted scalar map")
  (statement := /-- For $\sigma_1, \sigma_2 \in \mathbb{R}$, a map $\varphi : \mathbb{R} \to
    \mathbb{R}$ is \emph{$(\sigma_1, \sigma_2)$ slope-restricted} if
    \[ \sigma_1 (y_1 - y_2)^2 \le \bigl(\varphi(y_1) - \varphi(y_2)\bigr)(y_1 - y_2)
      \le \sigma_2 (y_1 - y_2)^2 \qquad \text{for all } y_1, y_2 \in \mathbb{R}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Section~9.2. -/)]
def SlopeRestricted (σ₁ σ₂ : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ y₁ y₂ : ℝ,
    σ₁ * (y₁ - y₂) ^ 2 ≤ (φ y₁ - φ y₂) * (y₁ - y₂) ∧
      (φ y₁ - φ y₂) * (y₁ - y₂) ≤ σ₂ * (y₁ - y₂) ^ 2

/-- A `(σ₁, σ₂)` slope restriction forces `σ₁ ≤ σ₂`: compare its two bounds at `y₁ = 1`,
`y₂ = 0`. -/
@[blueprint "lem:slopeRestricted-le"
  (title := "Slope bounds are ordered")
  (latexEnv := "lemma")
  (statement := /-- If $\varphi : \mathbb{R} \to \mathbb{R}$ is $(\sigma_1, \sigma_2)$
    slope-restricted (\cref{ctds:eq:Corless-slope-restricted:increment}), then
    $\sigma_1 \le \sigma_2$. -/)]
theorem SlopeRestricted.le {σ₁ σ₂ : ℝ} {φ : ℝ → ℝ} (hφ : SlopeRestricted σ₁ σ₂ φ) :
    σ₁ ≤ σ₂ := by
  obtain ⟨h₁, h₂⟩ := hφ 1 0
  norm_num at h₁ h₂
  linarith

/-- The linear function `t ↦ a t` is `(σ₁, σ₂)` slope-restricted when `σ₁ ≤ a ≤ σ₂`. -/
@[blueprint "lem:slopeRestricted-const-mul"
  (title := "Slope restriction of a linear function")
  (latexEnv := "lemma")
  (statement := /-- If $a \in [\sigma_1, \sigma_2]$, then the linear function $t \mapsto a t$ is
    $(\sigma_1, \sigma_2)$ slope-restricted
    (\cref{ctds:eq:Corless-slope-restricted:increment}). -/)
  (proof := /-- For all $y_1, y_2$, $(a y_1 - a y_2)(y_1 - y_2) = a (y_1 - y_2)^2$, which lies
    between $\sigma_1 (y_1 - y_2)^2$ and $\sigma_2 (y_1 - y_2)^2$. -/)]
theorem slopeRestricted_const_mul
    {σ₁ σ₂ a : ℝ}
    (h : a ∈ Set.Icc σ₁ σ₂) :
    SlopeRestricted σ₁ σ₂ (fun t ↦ a * t) := by
  intro y₁ y₂
  dsimp only
  have e : (a * y₁ - a * y₂) * (y₁ - y₂) = a * (y₁ - y₂) ^ 2 := by ring
  rw [e]
  exact ⟨mul_le_mul_of_nonneg_right h.1 (sq_nonneg _),
    mul_le_mul_of_nonneg_right h.2 (sq_nonneg _)⟩

/-- **Ordered increments**: `φ` is `(σ₁, σ₂)` slope-restricted if and only if
`σ₁ (y₁ - y₂) ≤ φ y₁ - φ y₂ ≤ σ₂ (y₁ - y₂)` whenever `y₂ < y₁`. -/
@[blueprint "lem:slopeRestricted-iff-of-lt"
  (title := "Slope restriction through ordered increments")
  (latexEnv := "lemma")
  (statement := /-- A map $\varphi : \mathbb{R} \to \mathbb{R}$ is $(\sigma_1, \sigma_2)$
    slope-restricted (\cref{ctds:eq:Corless-slope-restricted:increment}) if and only if
    $\sigma_1 (y_1 - y_2) \le \varphi(y_1) - \varphi(y_2) \le \sigma_2 (y_1 - y_2)$ for all
    $y_2 < y_1$. -/)
  (proof := /-- For $y_2 < y_1$ divide the sector bound by $y_1 - y_2 > 0$, and conversely
    multiply; the sector bound is symmetric in $(y_1, y_2)$ and trivial for $y_1 = y_2$. -/)]
theorem slopeRestricted_iff_of_lt {σ₁ σ₂ : ℝ} {φ : ℝ → ℝ} :
    SlopeRestricted σ₁ σ₂ φ ↔
      ∀ y₁ y₂ : ℝ, y₂ < y₁ →
        σ₁ * (y₁ - y₂) ≤ φ y₁ - φ y₂ ∧ φ y₁ - φ y₂ ≤ σ₂ * (y₁ - y₂) := by
  constructor
  · intro h y₁ y₂ hlt
    obtain ⟨h₁, h₂⟩ := h y₁ y₂
    have hd : 0 < y₁ - y₂ := sub_pos.2 hlt
    constructor
    · by_contra hc
      rw [not_le] at hc
      nlinarith
    · by_contra hc
      rw [not_le] at hc
      nlinarith
  · intro h y₁ y₂
    rcases lt_trichotomy y₂ y₁ with hlt | heq | hgt
    · obtain ⟨h₁, h₂⟩ := h y₁ y₂ hlt
      have hd : 0 < y₁ - y₂ := sub_pos.2 hlt
      constructor <;> nlinarith
    · subst heq
      simp
    · obtain ⟨h₁, h₂⟩ := h y₂ y₁ hgt
      have hd : 0 < y₂ - y₁ := sub_pos.2 hgt
      constructor <;> nlinarith

/-- **Secant slope bounds**: `φ` is `(σ₁, σ₂)` slope-restricted if and only if every secant
slope `(φ y₁ - φ y₂) / (y₁ - y₂)`, `y₁ ≠ y₂`, lies in `[σ₁, σ₂]`. -/
@[blueprint "lem:slopeRestricted-iff-secant"
  (title := "Secant slope bounds")
  (latexEnv := "lemma")
  (statement := /-- A map $\varphi : \mathbb{R} \to \mathbb{R}$ is $(\sigma_1, \sigma_2)$
    slope-restricted (\cref{ctds:eq:Corless-slope-restricted:increment}) if and only if it
    satisfies the secant slope bounds
    \[ \sigma_1 \le \frac{\varphi(y_1) - \varphi(y_2)}{y_1 - y_2} \le \sigma_2
      \qquad \text{for all } y_1 \ne y_2. \] -/)
  (proof := /-- Multiply or divide the sector bound by $(y_1 - y_2)^2 > 0$. -/)]
theorem slopeRestricted_iff_secant {σ₁ σ₂ : ℝ} {φ : ℝ → ℝ} :
    SlopeRestricted σ₁ σ₂ φ ↔
      ∀ y₁ y₂ : ℝ, y₁ ≠ y₂ →
        σ₁ ≤ (φ y₁ - φ y₂) / (y₁ - y₂) ∧ (φ y₁ - φ y₂) / (y₁ - y₂) ≤ σ₂ := by
  constructor
  · intro h y₁ y₂ hne
    obtain ⟨h₁, h₂⟩ := h y₁ y₂
    have hd : y₁ - y₂ ≠ 0 := sub_ne_zero.2 hne
    have hsq : 0 < (y₁ - y₂) ^ 2 := by positivity
    have e : (φ y₁ - φ y₂) / (y₁ - y₂) = (φ y₁ - φ y₂) * (y₁ - y₂) / (y₁ - y₂) ^ 2 := by
      field_simp
    rw [e]
    exact ⟨(le_div_iff₀ hsq).2 h₁, (div_le_iff₀ hsq).2 h₂⟩
  · intro h y₁ y₂
    by_cases hne : y₁ = y₂
    · subst hne
      simp
    obtain ⟨h₁, h₂⟩ := h y₁ y₂ hne
    have hd : y₁ - y₂ ≠ 0 := sub_ne_zero.2 hne
    have hsq : 0 < (y₁ - y₂) ^ 2 := by positivity
    have e : (φ y₁ - φ y₂) * (y₁ - y₂) = (φ y₁ - φ y₂) / (y₁ - y₂) * (y₁ - y₂) ^ 2 := by
      field_simp
    rw [e]
    exact ⟨mul_le_mul_of_nonneg_right h₁ hsq.le, mul_le_mul_of_nonneg_right h₂ hsq.le⟩

/-- **Increments are slopes times increments**: for a `(σ₁, σ₂)` slope-restricted `φ` and all
`y₁, y₂`, `φ y₁ - φ y₂ = s (y₁ - y₂)` for some `s ∈ [σ₁, σ₂]`. -/
@[blueprint "lem:slopeRestricted-exists-increment-eq-mul"
  (title := "Increments of a slope-restricted map")
  (latexEnv := "lemma")
  (statement := /-- If $\varphi$ is $(\sigma_1, \sigma_2)$ slope-restricted
    (\cref{ctds:eq:Corless-slope-restricted:increment}), then for all $y_1, y_2$ there is
    $s \in [\sigma_1, \sigma_2]$ with $\varphi(y_1) - \varphi(y_2) = s (y_1 - y_2)$. -/)
  (proof := /-- For $y_1 \ne y_2$ take the secant slope
    (\cref{lem:slopeRestricted-iff-secant}); for $y_1 = y_2$ any $s \in [\sigma_1, \sigma_2]$,
    a nonempty interval (\cref{lem:slopeRestricted-le}). -/)]
theorem SlopeRestricted.exists_increment_eq_mul {σ₁ σ₂ : ℝ} {φ : ℝ → ℝ}
    (hφ : SlopeRestricted σ₁ σ₂ φ) (y₁ y₂ : ℝ) :
    ∃ s ∈ Icc σ₁ σ₂, φ y₁ - φ y₂ = s * (y₁ - y₂) := by
  rcases eq_or_ne y₁ y₂ with rfl | hne
  · exact ⟨σ₁, ⟨le_rfl, hφ.le⟩, by simp⟩
  exact ⟨(φ y₁ - φ y₂) / (y₁ - y₂), slopeRestricted_iff_secant.1 hφ y₁ y₂ hne,
    (div_mul_cancel₀ _ (sub_ne_zero.2 hne)).symm⟩

/-- Slope restrictions weaken: a `(σ₁, σ₂)` slope-restricted map is `(σ₁', σ₂')`
slope-restricted for `σ₁' ≤ σ₁` and `σ₂ ≤ σ₂'`. -/
@[blueprint "lem:slopeRestricted-mono"
  (title := "Weakening a slope restriction")
  (latexEnv := "lemma")
  (statement := /-- If $\varphi$ is $(\sigma_1, \sigma_2)$ slope-restricted
    (\cref{ctds:eq:Corless-slope-restricted:increment}), $\sigma_1' \le \sigma_1$ and
    $\sigma_2 \le \sigma_2'$, then $\varphi$ is $(\sigma_1', \sigma_2')$ slope-restricted. -/)
  (proof := /-- $(y_1 - y_2)^2 \ge 0$. -/)]
theorem SlopeRestricted.mono {σ₁ σ₂ σ₁' σ₂' : ℝ} {φ : ℝ → ℝ} (hφ : SlopeRestricted σ₁ σ₂ φ)
    (h₁ : σ₁' ≤ σ₁) (h₂ : σ₂ ≤ σ₂') : SlopeRestricted σ₁' σ₂' φ := fun y₁ y₂ =>
  ⟨(mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)).trans (hφ y₁ y₂).1,
    (hφ y₁ y₂).2.trans (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))⟩

/-- Slope restrictions are invariant under translations of the argument: if `φ` is
`(σ₁, σ₂)` slope-restricted, so is `y ↦ φ (y + c)`. -/
@[blueprint "lem:slopeRestricted-comp-add-const"
  (title := "Translating the argument of a slope-restricted map")
  (latexEnv := "lemma")
  (statement := /-- If $\varphi$ is $(\sigma_1, \sigma_2)$ slope-restricted
    (\cref{ctds:eq:Corless-slope-restricted:increment}) and $c \in \mathbb{R}$, then
    $y \mapsto \varphi(y + c)$ is $(\sigma_1, \sigma_2)$ slope-restricted. -/)
  (proof := /-- $(y_1 + c) - (y_2 + c) = y_1 - y_2$. -/)]
theorem SlopeRestricted.comp_add_const {σ₁ σ₂ : ℝ} {φ : ℝ → ℝ} (hφ : SlopeRestricted σ₁ σ₂ φ)
    (c : ℝ) : SlopeRestricted σ₁ σ₂ (fun y => φ (y + c)) := fun y₁ y₂ => by
  have h := hφ (y₁ + c) (y₂ + c)
  simp only [add_sub_add_right_eq_sub] at h
  exact h

/-- A `(σ₁, σ₂)` slope-restricted map is Lipschitz with constant `max {|σ₁|, |σ₂|}`. -/
@[blueprint "lem:slopeRestricted-lipschitzWith"
  (title := "Slope-restricted maps are Lipschitz")
  (latexEnv := "lemma")
  (statement := /-- If $\varphi$ is $(\sigma_1, \sigma_2)$ slope-restricted
    (\cref{ctds:eq:Corless-slope-restricted:increment}), then $\varphi$ is Lipschitz with
    constant $\max\{|\sigma_1|, |\sigma_2|\}$. -/)
  (proof := /-- For $y_2 < y_1$ the increment $\varphi(y_1) - \varphi(y_2)$ lies between
    $\sigma_1 (y_1 - y_2)$ and $\sigma_2 (y_1 - y_2)$ (\cref{lem:slopeRestricted-iff-of-lt}), so
    its absolute value is at most $\max\{|\sigma_1|, |\sigma_2|\} (y_1 - y_2)$. -/)]
theorem SlopeRestricted.lipschitzWith {σ₁ σ₂ : ℝ} {φ : ℝ → ℝ} (hφ : SlopeRestricted σ₁ σ₂ φ) :
    LipschitzWith (max |σ₁| |σ₂|).toNNReal φ := by
  have hmax : 0 ≤ max |σ₁| |σ₂| := le_max_of_le_left (abs_nonneg _)
  -- the bound on ordered pairs
  have hord : ∀ y₁ y₂ : ℝ, y₂ < y₁ → |φ y₁ - φ y₂| ≤ max |σ₁| |σ₂| * (y₁ - y₂) := by
    intro y₁ y₂ hlt
    obtain ⟨h₁, h₂⟩ := slopeRestricted_iff_of_lt.1 hφ y₁ y₂ hlt
    have hd : 0 < y₁ - y₂ := sub_pos.2 hlt
    have ha : |σ₁| ≤ max |σ₁| |σ₂| := le_max_left _ _
    have hb : |σ₂| ≤ max |σ₁| |σ₂| := le_max_right _ _
    rw [abs_le]
    constructor
    · nlinarith [neg_abs_le σ₁]
    · nlinarith [le_abs_self σ₂]
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ => ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hmax]
  rcases lt_trichotomy y₂ y₁ with hlt | heq | hgt
  · rw [abs_of_pos (sub_pos.2 hlt)]
    exact hord y₁ y₂ hlt
  · subst heq
    simp
  · rw [abs_sub_comm, abs_sub_comm y₁, abs_of_pos (sub_pos.2 hgt)]
    exact hord y₂ y₁ hgt

/-- **The `1`-Lipschitz class**: `φ` is `(-1, 1)` slope-restricted if and only if it is
`1`-Lipschitz.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Definition 10.1 (i). -/
@[blueprint "ctds:fact:activation-classes:Lipschitz"
  (title := "The $1$-Lipschitz functions")
  (latexEnv := "lemma")
  (statement := /-- A map $\varphi : \mathbb{R} \to \mathbb{R}$ is $(-1, 1)$ slope-restricted
    (\cref{ctds:eq:Corless-slope-restricted:increment}) if and only if it is $1$-Lipschitz.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Definition~10.1 (i). -/)
  (proof := /-- By \cref{lem:slopeRestricted-iff-secant}, both say that every secant slope has
    absolute value at most $1$. -/)]
theorem slopeRestricted_neg_one_one_iff {φ : ℝ → ℝ} :
    SlopeRestricted (-1) 1 φ ↔ LipschitzWith 1 φ := by
  constructor
  · intro h
    simpa using h.lipschitzWith
  · intro h
    refine slopeRestricted_iff_of_lt.2 fun y₁ y₂ hlt => ?_
    have hd := h.dist_le_mul y₁ y₂
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_of_pos (sub_pos.2 hlt),
      abs_le] at hd
    constructor <;> linarith [hd.1, hd.2]

/-- **The `(0, 1)` class**: `φ` is `(0, 1)` slope-restricted if and only if it is weakly
increasing and `1`-Lipschitz.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Definition 10.1 (ii). -/
@[blueprint "ctds:fact:activation-classes:slope"
  (title := "The weakly increasing $1$-Lipschitz functions")
  (latexEnv := "lemma")
  (statement := /-- A map $\varphi : \mathbb{R} \to \mathbb{R}$ is $(0, 1)$ slope-restricted
    (\cref{ctds:eq:Corless-slope-restricted:increment}) if and only if it is weakly increasing,
    that is, $\varphi(y_1) \ge \varphi(y_2)$ whenever $y_1 \ge y_2$, and $1$-Lipschitz.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Definition~10.1 (ii). -/)
  (proof := /-- By \cref{lem:slopeRestricted-iff-of-lt}, both say that
    $0 \le \varphi(y_1) - \varphi(y_2) \le y_1 - y_2$ for $y_2 < y_1$. -/)]
theorem slopeRestricted_zero_one_iff {φ : ℝ → ℝ} :
    SlopeRestricted 0 1 φ ↔ Monotone φ ∧ LipschitzWith 1 φ := by
  constructor
  · intro h
    refine ⟨fun y₂ y₁ hle => ?_, slopeRestricted_neg_one_one_iff.1 (h.mono (by norm_num) le_rfl)⟩
    rcases hle.lt_or_eq with hlt | heq
    · have := (slopeRestricted_iff_of_lt.1 h y₁ y₂ hlt).1
      linarith
    · rw [heq]
  · rintro ⟨hm, hl⟩
    refine slopeRestricted_iff_of_lt.2 fun y₁ y₂ hlt => ?_
    have hd := hl.dist_le_mul y₁ y₂
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_of_pos (sub_pos.2 hlt),
      abs_le] at hd
    have := hm hlt.le
    constructor <;> linarith [hd.2]

/-- **Pointwise slope bound**: a differentiable `φ` is `(σ₁, σ₂)` slope-restricted if and only
if `σ₁ ≤ φ'(y) ≤ σ₂` for all `y`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E9.1 (i). -/
@[blueprint "ctds:ex:slope-restricted-IMM:slope-bound"
  (title := "Pointwise slope bound")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : \mathbb{R} \to \mathbb{R}$ be differentiable and
    $\sigma_1 \le \sigma_2$.  Then $\varphi$ is $(\sigma_1, \sigma_2)$ slope-restricted
    (\cref{ctds:eq:Corless-slope-restricted:increment}) if and only if
    $\sigma_1 \le \varphi'(y) \le \sigma_2$ for all $y \in \mathbb{R}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E9.1 (i). -/)
  (proof := /-- If the slope bounds hold, the Mean Value Theorem writes every secant slope as a
    derivative.  Conversely, the derivative is the limit of secant slopes, which lie in the
    closed interval $[\sigma_1, \sigma_2]$ (\cref{lem:slopeRestricted-iff-secant}). -/)]
theorem slopeRestricted_iff_deriv {σ₁ σ₂ : ℝ} {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) :
    SlopeRestricted σ₁ σ₂ φ ↔ ∀ y, σ₁ ≤ deriv φ y ∧ deriv φ y ≤ σ₂ := by
  constructor
  · intro h y
    -- the derivative is a limit of secant slopes, each in `[σ₁, σ₂]`
    have ht := (hφ y).hasDerivAt.tendsto_slope_zero_right
    have hsec : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
        σ₁ ≤ t⁻¹ • (φ (y + t) - φ y) ∧ t⁻¹ • (φ (y + t) - φ y) ≤ σ₂ := by
      filter_upwards [self_mem_nhdsWithin] with t (htpos : 0 < t)
      have hs := slopeRestricted_iff_secant.1 h (y + t) y (by linarith)
      simp only [add_sub_cancel_left] at hs
      rwa [smul_eq_mul, inv_mul_eq_div]
    exact ⟨ge_of_tendsto ht (hsec.mono fun _ h => h.1), le_of_tendsto ht (hsec.mono fun _ h => h.2)⟩
  · intro h
    refine slopeRestricted_iff_of_lt.2 fun y₁ y₂ hlt => ?_
    obtain ⟨c, -, hc⟩ := exists_deriv_eq_slope φ hlt hφ.continuous.continuousOn
      (fun x _ => (hφ x).differentiableWithinAt)
    have hd : 0 < y₁ - y₂ := sub_pos.2 hlt
    have e : φ y₁ - φ y₂ = deriv φ c * (y₁ - y₂) := by
      rw [hc]
      field_simp
    rw [e]
    exact ⟨mul_le_mul_of_nonneg_right (h c).1 hd.le, mul_le_mul_of_nonneg_right (h c).2 hd.le⟩

/-- **Pointwise slope bound almost everywhere**: a locally Lipschitz `φ` is `(σ₁, σ₂)`
slope-restricted if and only if `σ₁ ≤ φ'(y) ≤ σ₂` at almost every `y`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E9.1 (i). -/
@[blueprint "ctds:ex:slope-restricted-IMM:slope-bound:ae"
  (title := "Pointwise slope bound almost everywhere")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : \mathbb{R} \to \mathbb{R}$ be locally Lipschitz and
    $\sigma_1 \le \sigma_2$.  Then $\varphi$ is $(\sigma_1, \sigma_2)$ slope-restricted
    (\cref{ctds:eq:Corless-slope-restricted:increment}) if and only if $\varphi$ is
    differentiable with $\sigma_1 \le \varphi'(y) \le \sigma_2$ at almost every
    $y \in \mathbb{R}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E9.1 (i). -/)
  (proof := /-- A locally Lipschitz function of one variable is absolutely continuous on bounded
    intervals, hence the integral of its almost everywhere derivative; the increment bounds then
    follow by integrating the slope bounds, and the converse from the limit of secant slopes at
    each point of differentiability. -/)]
theorem slopeRestricted_iff_ae_deriv {σ₁ σ₂ : ℝ} {φ : ℝ → ℝ} (hφ : LocallyLipschitz φ) :
    SlopeRestricted σ₁ σ₂ φ ↔
      ∀ᵐ y ∂MeasureTheory.volume, DifferentiableAt ℝ φ y ∧ σ₁ ≤ deriv φ y ∧ deriv φ y ≤ σ₂ := by
  constructor
  · intro h
    -- Rademacher: the Lipschitz map `φ` is differentiable almost everywhere
    filter_upwards [h.lipschitzWith.ae_differentiableAt] with y hy
    refine ⟨hy, ?_⟩
    -- at a point of differentiability the derivative is a limit of secant slopes
    have ht := hy.hasDerivAt.tendsto_slope_zero_right
    have hsec : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
        σ₁ ≤ t⁻¹ • (φ (y + t) - φ y) ∧ t⁻¹ • (φ (y + t) - φ y) ≤ σ₂ := by
      filter_upwards [self_mem_nhdsWithin] with t (htpos : 0 < t)
      have hs := slopeRestricted_iff_secant.1 h (y + t) y (by linarith)
      simp only [add_sub_cancel_left] at hs
      rwa [smul_eq_mul, inv_mul_eq_div]
    exact ⟨ge_of_tendsto ht (hsec.mono fun _ h => h.1), le_of_tendsto ht (hsec.mono fun _ h => h.2)⟩
  · intro h
    refine slopeRestricted_iff_of_lt.2 fun y₁ y₂ hlt => ?_
    -- `φ` is Lipschitz on `[y₂, y₁]`, hence absolutely continuous there
    obtain ⟨K, hK⟩ := (hφ.locallyLipschitzOn (s := uIcc y₂ y₁)).exists_lipschitzOnWith_of_compact
      isCompact_uIcc
    have hac := hK.absolutelyContinuousOnInterval
    have hup := hac.sub_le_integral_of_deriv_le hlt.le (intervalIntegrable_const (c := σ₂))
      (h.mono fun t ht _ => ht.2.2)
    have hlo := hac.neg.sub_le_integral_of_deriv_le hlt.le (intervalIntegrable_const (c := -σ₁))
      (h.mono fun t ht _ => by simpa [deriv.neg] using ht.2.1)
    simp only [intervalIntegral.integral_const, smul_eq_mul, Pi.neg_apply] at hup hlo
    constructor <;> nlinarith

/-! ### The catalogue of activation functions -/

/-- **The rectified linear unit** `relu t = max {0, t}`, the positive part of a real number. -/
@[blueprint "def:relu"
  (title := "Rectified linear unit")
  (statement := /-- The \emph{rectified linear unit} is
    $\operatorname{relu} : \mathbb{R} \to \mathbb{R}$, $\operatorname{relu}(t) = \max\{0, t\}$.
    -/)]
noncomputable def relu (t : ℝ) : ℝ := max 0 t

/-- The ReLU is the saturation `sat_{[0, +∞]}` of a real number.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 10.2 (i). -/
@[blueprint "ctds:fact:activation-functions:slope:relu-eq-saturation"
  (title := "The rectified linear unit as a saturation")
  (latexEnv := "lemma")
  (statement := /-- $\operatorname{relu} = \operatorname{sat}_{[0, +\infty]}$
    (\cref{def:relu}, \cref{ctds:eq:saturation}) in dimension one:
    $\operatorname{relu}(t) = \operatorname{sat}_{[0, +\infty]}(t)$ for every $t \in \mathbb{R}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Example~10.2 (i). -/)
  (proof := /-- \Cref{ctds:ex:elementary-maps:iv:relu} in dimension one. -/)]
theorem relu_eq_saturation (t : ℝ) :
    relu t = saturation (0 : Fin 1 → EReal) (fun _ => ⊤) (fun _ => t) 0 :=
  (saturation_zero_top (fun _ : Fin 1 => t) 0).symm

/-- **The unit saturation** `sat = sat_{[-1, 1]}`, the symmetric saturation with `δ = 1`. -/
@[blueprint "def:unitSaturation"
  (title := "Unit saturation")
  (statement := /-- The \emph{unit saturation} is the saturation
    $\operatorname{sat} = \operatorname{sat}_{[-1, 1]} : \mathbb{R} \to \mathbb{R}$
    (\cref{ctds:eq:saturation}) in dimension one, that is, the symmetric saturation
    $\operatorname{sat}_1$ (\cref{ctds:ex:linear-exponential-decay:symmetric-saturation}). -/)]
noncomputable def unitSaturation (t : ℝ) : ℝ := symmetricSaturation 1 t

/-- **The leaky rectified linear unit** `t ↦ max {t, a t}`.  For `a ∈ (0, 1]` it is the leaky ReLU,
and for `a = -β`, `β ∈ (0, 1]`, the negative-slope leaky ReLU. -/
@[blueprint "def:leakyReLU"
  (title := "Leaky rectified linear unit")
  (statement := /-- For $a \in \mathbb{R}$, the \emph{leaky rectified linear unit} is
    $t \mapsto \max\{t, a t\}$.  For $a \in (0, 1]$ it is the leaky ReLU; for $a = -\beta$,
    $\beta \in (0, 1]$, it is the \emph{negative-slope leaky ReLU} $t \mapsto \max\{t, -\beta t\}$.
    -/)]
def leakyReLU (a t : ℝ) : ℝ := max t (a * t)

/-- **The shifted rectified linear unit** `z ↦ relu (z - lam)`. -/
@[blueprint "def:shiftedReLU"
  (title := "Shifted rectified linear unit")
  (statement := /-- For $\lambda \in \mathbb{R}$, the \emph{shifted rectified linear unit} is
    $z \mapsto \operatorname{relu}(z - \lambda)$ (\cref{def:relu}). -/)]
noncomputable def shiftedReLU (lam z : ℝ) : ℝ := relu (z - lam)

/-- The leaky ReLU with `a ≤ 1` is `(a, 1)` slope-restricted. -/
@[blueprint "lem:slopeRestricted-leakyReLU"
  (title := "Slope restriction of the leaky ReLU")
  (latexEnv := "lemma")
  (statement := /-- For $a \le 1$, the leaky ReLU $t \mapsto \max\{t, a t\}$
    (\cref{def:leakyReLU}) is $(a, 1)$ slope-restricted
    (\cref{ctds:eq:Corless-slope-restricted:increment}). -/)
  (proof := /-- It equals $t$ for $t \ge 0$ and $a t$ for $t < 0$; for $y_2 < y_1$ check the three
    sign cases of the increment. -/)]
theorem slopeRestricted_leakyReLU {a : ℝ} (ha : a ≤ 1) : SlopeRestricted a 1 (leakyReLU a) := by
  refine slopeRestricted_iff_of_lt.2 fun y₁ y₂ hlt => ?_
  simp only [leakyReLU]
  rcases le_or_gt 0 y₁ with h₁ | h₁ <;> rcases le_or_gt 0 y₂ with h₂ | h₂
  · rw [max_eq_left (by nlinarith), max_eq_left (by nlinarith)]
    constructor <;> nlinarith
  · rw [max_eq_left (by nlinarith), max_eq_right (by nlinarith)]
    constructor <;> nlinarith
  · linarith
  · rw [max_eq_right (by nlinarith), max_eq_right (by nlinarith)]
    constructor <;> nlinarith

/-- `relu` is the leaky ReLU with slope `0`. -/
@[blueprint "lem:relu-eq-leakyReLU-zero"
  (title := "The ReLU as a leaky ReLU")
  (latexEnv := "lemma")
  (statement := /-- $\operatorname{relu} = \max\{t, 0 \cdot t\}$, the leaky ReLU
    (\cref{def:leakyReLU}) with $a = 0$ (\cref{def:relu}). -/)
  (proof := /-- $\max\{0, t\} = \max\{t, 0 \cdot t\}$. -/)]
theorem relu_eq_leakyReLU_zero : relu = leakyReLU 0 := by
  funext t
  rw [relu, leakyReLU, zero_mul, max_comm]

/-- The ReLU is `(0, 1)` slope-restricted.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 10.2 (i). -/
@[blueprint "ctds:fact:activation-functions:slope:relu"
  (title := "Slope restriction of the ReLU")
  (latexEnv := "lemma")
  (statement := /-- The rectified linear unit (\cref{def:relu}) is $(0, 1)$ slope-restricted
    (\cref{ctds:eq:Corless-slope-restricted:increment}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Example~10.2 (i). -/)
  (proof := /-- \Cref{lem:relu-eq-leakyReLU-zero} and \cref{lem:slopeRestricted-leakyReLU}. -/)]
theorem slopeRestricted_relu : SlopeRestricted 0 1 relu := by
  rw [relu_eq_leakyReLU_zero]
  exact slopeRestricted_leakyReLU zero_le_one

/-- The ReLU vanishes at `0`. -/
@[simp, blueprint "lem:relu-zero"
  (title := "The ReLU at zero")
  (latexEnv := "lemma")
  (statement := /-- $\operatorname{relu}(0) = 0$ (\cref{def:relu}). -/)]
theorem relu_zero : relu 0 = 0 :=
  max_self 0

/-- For `a ∈ [0, 1]` the leaky ReLU is `(0, 1)` slope-restricted. -/
@[blueprint "lem:slopeRestricted-zero-one-leakyReLU"
  (title := "The leaky ReLU is weakly increasing and $1$-Lipschitz")
  (latexEnv := "lemma")
  (statement := /-- For $a \in [0, 1]$, the leaky ReLU (\cref{def:leakyReLU}) is $(0, 1)$
    slope-restricted (\cref{ctds:eq:Corless-slope-restricted:increment}). -/)
  (proof := /-- \Cref{lem:slopeRestricted-leakyReLU} and \cref{lem:slopeRestricted-mono}. -/)]
theorem slopeRestricted_zero_one_leakyReLU {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    SlopeRestricted 0 1 (leakyReLU a) :=
  (slopeRestricted_leakyReLU ha.2).mono ha.1 le_rfl

/-- The leaky ReLU vanishes at `0`. -/
@[simp, blueprint "lem:leakyReLU-zero"
  (title := "The leaky ReLU at zero")
  (latexEnv := "lemma")
  (statement := /-- $\max\{0, a \cdot 0\} = 0$ (\cref{def:leakyReLU}). -/)]
theorem leakyReLU_zero (a : ℝ) : leakyReLU a 0 = 0 := by
  simp [leakyReLU]

/-- The negative-slope leaky ReLU `max {t, -β t}`, `β ∈ (0, 1]`, is `1`-Lipschitz.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 10.2 (iii). -/
@[blueprint "ctds:fact:activation-functions:leaky:Lipschitz"
  (title := "The negative-slope leaky ReLU is $1$-Lipschitz")
  (latexEnv := "lemma")
  (statement := /-- For $\beta \in (0, 1]$, the negative-slope leaky ReLU
    $t \mapsto \max\{t, -\beta t\}$ (\cref{def:leakyReLU}) is $1$-Lipschitz, that is,
    $(-1, 1)$ slope-restricted (\cref{ctds:fact:activation-classes:Lipschitz}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Example~10.2 (iii). -/)
  (proof := /-- It is $(-\beta, 1)$ slope-restricted (\cref{lem:slopeRestricted-leakyReLU}), hence
    $(-1, 1)$ slope-restricted. -/)]
theorem lipschitzWith_leakyReLU_neg {β : ℝ} (hβ : β ∈ Ioc (0 : ℝ) 1) :
    LipschitzWith 1 (leakyReLU (-β)) :=
  slopeRestricted_neg_one_one_iff.1
    ((slopeRestricted_leakyReLU (by linarith [hβ.1])).mono (by linarith [hβ.2]) le_rfl)

/-- The negative-slope leaky ReLU `max {t, -β t}`, `β ∈ (0, 1]`, is not weakly increasing.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 10.2 (iii). -/
@[blueprint "ctds:fact:activation-functions:leaky:not-monotone"
  (title := "The negative-slope leaky ReLU is not weakly increasing")
  (latexEnv := "lemma")
  (statement := /-- For $\beta \in (0, 1]$, the negative-slope leaky ReLU
    $t \mapsto \max\{t, -\beta t\}$ (\cref{def:leakyReLU}) is not weakly increasing; hence it is
    not $(0, 1)$ slope-restricted (\cref{ctds:fact:activation-classes:slope}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Example~10.2 (iii). -/)
  (proof := /-- Its value at $-1$ is $\beta > 0$, its value at $0$. -/)]
theorem not_monotone_leakyReLU_neg {β : ℝ} (hβ : β ∈ Ioc (0 : ℝ) 1) :
    ¬ Monotone (leakyReLU (-β)) := by
  intro h
  have := h (show (-1 : ℝ) ≤ 0 by norm_num)
  simp only [leakyReLU, mul_zero, max_self, mul_neg, mul_one, neg_neg] at this
  have : β ≤ 0 := (le_max_right _ _).trans this
  linarith [hβ.1]

/-- The shifted ReLU is `(0, 1)` slope-restricted. -/
@[blueprint "lem:slopeRestricted-shiftedReLU"
  (title := "Slope restriction of the shifted ReLU")
  (latexEnv := "lemma")
  (statement := /-- For $\lambda \in \mathbb{R}$, the shifted ReLU
    $z \mapsto \operatorname{relu}(z - \lambda)$ (\cref{def:shiftedReLU}) is $(0, 1)$
    slope-restricted (\cref{ctds:eq:Corless-slope-restricted:increment}). -/)
  (proof := /-- \Cref{ctds:fact:activation-functions:slope:relu} and
    \cref{lem:slopeRestricted-comp-add-const}. -/)]
theorem slopeRestricted_shiftedReLU (lam : ℝ) : SlopeRestricted 0 1 (shiftedReLU lam) := by
  have e : shiftedReLU lam = fun y => relu (y + -lam) := by
    funext y
    rw [shiftedReLU, sub_eq_add_neg]
  rw [e]
  exact slopeRestricted_relu.comp_add_const (-lam)

/-- For extended-real bounds `a, b`, the scalar saturation `t ↦ min {b, max {a, t}}` is
`(0, 1)` slope-restricted.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 10.2 (i). -/
@[blueprint "ctds:fact:activation-functions:slope:saturation"
  (title := "Slope restriction of the saturation")
  (latexEnv := "lemma")
  (statement := /-- For $a, b \in \mathbb{R} \cup \{-\infty, +\infty\}$, the saturation
    $\operatorname{sat}_{[a, b]}$ (\cref{ctds:eq:saturation}) in dimension one is $(0, 1)$
    slope-restricted (\cref{ctds:eq:Corless-slope-restricted:increment}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Example~10.2 (i). -/)
  (proof := /-- Split on whether $a$ and $b$ are $-\infty$, real or $+\infty$.  The map is a
    constant, the identity, or one of $t \mapsto \min\{b, t\}$, $t \mapsto \max\{a, t\}$,
    $t \mapsto \min\{b, \max\{a, t\}\}$ with real $a, b$ (\cref{ctds:eq:saturation:apply});
    for $y_2 < y_1$ check the cases of the clipping. -/)]
theorem slopeRestricted_saturation (a b : EReal) :
    SlopeRestricted 0 1
      (fun t => saturation (fun _ : Fin 1 => a) (fun _ => b) (fun _ => t) 0) := by
  have hmax : ∀ x y : ℝ, max (x : EReal) y = ((max x y : ℝ) : EReal) := fun x y =>
    (EReal.coe_strictMono.monotone.map_max).symm
  have hmin : ∀ x y : ℝ, min (x : EReal) y = ((min x y : ℝ) : EReal) := fun x y =>
    (EReal.coe_strictMono.monotone.map_min).symm
  refine slopeRestricted_iff_of_lt.2 fun y₁ y₂ hlt => ?_
  simp only [saturation_apply]
  induction a using EReal.rec <;> induction b using EReal.rec <;>
    simp only [max_bot_left, max_top_left, min_bot_left, min_top_left, min_top_right,
      hmax, hmin, EReal.toReal_coe, EReal.toReal_bot, EReal.toReal_top, sub_self, zero_mul,
      one_mul, le_refl, true_and, and_true] <;>
    first
    | linarith
    | (simp only [min_def, max_def]; split_ifs <;> constructor <;> linarith)

/-- The unit saturation is `(0, 1)` slope-restricted. -/
@[blueprint "lem:slopeRestricted-unitSaturation"
  (title := "Slope restriction of the unit saturation")
  (latexEnv := "lemma")
  (statement := /-- The unit saturation (\cref{def:unitSaturation}) is $(0, 1)$ slope-restricted
    (\cref{ctds:eq:Corless-slope-restricted:increment}). -/)
  (proof := /-- It is $t \mapsto \min\{1, \max\{-1, t\}\}$
    (\cref{lem:symmetricSaturation-eq-min-max}); check the cases of the clipping. -/)]
theorem slopeRestricted_unitSaturation : SlopeRestricted 0 1 unitSaturation := by
  refine slopeRestricted_iff_of_lt.2 fun y₁ y₂ hlt => ?_
  simp only [unitSaturation, symmetricSaturation_eq_min_max, min_def, max_def]
  split_ifs <;> constructor <;> linarith

/-- The unit saturation vanishes at `0`. -/
@[simp, blueprint "lem:unitSaturation-zero"
  (title := "The unit saturation at zero")
  (latexEnv := "lemma")
  (statement := /-- $\operatorname{sat}(0) = 0$ (\cref{def:unitSaturation}). -/)]
theorem unitSaturation_zero : unitSaturation 0 = 0 := by
  simp [unitSaturation, symmetricSaturation_eq_min_max]

/-- The hyperbolic tangent is `(0, 1)` slope-restricted.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 10.2 (i). -/
@[blueprint "ctds:fact:activation-functions:slope:tanh"
  (title := "Slope restriction of the hyperbolic tangent")
  (latexEnv := "lemma")
  (statement := /-- The hyperbolic tangent is $(0, 1)$ slope-restricted
    (\cref{ctds:eq:Corless-slope-restricted:increment}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Example~10.2 (i). -/)
  (proof := /-- It is increasing (\cref{lem:real-tanh-strictMono}) and $1$-Lipschitz
    (\cref{lem:real-lipschitzWith-tanh}); apply \cref{ctds:fact:activation-classes:slope}. -/)]
theorem slopeRestricted_tanh : SlopeRestricted 0 1 Real.tanh :=
  slopeRestricted_zero_one_iff.2 ⟨Real.tanh_strictMono.monotone, Real.lipschitzWith_tanh⟩

/-- The derivative `1 - tanh² y` of the hyperbolic tangent is positive. -/
@[blueprint "lem:real-one-sub-tanh-sq-pos"
  (title := "The derivative of the hyperbolic tangent is positive")
  (latexEnv := "lemma")
  (statement := /-- For every $y \in \mathbb{R}$, $\frac{d}{dy} \tanh(y) = 1 - \tanh(y)^2 > 0$
    (\cref{lem:real-hasDerivAt-tanh}). -/)
  (proof := /-- $|\tanh(y)| < 1$. -/)]
theorem Real.one_sub_tanh_sq_pos (y : ℝ) : 0 < 1 - Real.tanh y ^ 2 := by
  have := Real.abs_tanh_lt_one y
  have h2 : Real.tanh y ^ 2 < 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (Real.tanh y)]
  linarith

/-- The derivative `1 - tanh² y` of the hyperbolic tangent is at most `1`. -/
@[blueprint "lem:real-one-sub-tanh-sq-le-one"
  (title := "The derivative of the hyperbolic tangent is at most one")
  (latexEnv := "lemma")
  (statement := /-- For every $y \in \mathbb{R}$, $\frac{d}{dy} \tanh(y) = 1 - \tanh(y)^2 \le 1$
    (\cref{lem:real-hasDerivAt-tanh}). -/)]
theorem Real.one_sub_tanh_sq_le_one (y : ℝ) : 1 - Real.tanh y ^ 2 ≤ 1 := by
  nlinarith [sq_nonneg (Real.tanh y)]

/-- The derivative `σ (1 - σ)` of the logistic sigmoid is at most `1/4`. -/
@[blueprint "lem:real-sigmoid-mul-one-sub-le"
  (title := "The derivative of the logistic sigmoid is at most one quarter")
  (latexEnv := "lemma")
  (statement := /-- For every $y \in \mathbb{R}$, the logistic sigmoid
    $\sigma(y) = (1 + e^{-y})^{-1}$ has derivative $\sigma(y)(1 - \sigma(y)) \le 1/4$. -/)
  (proof := /-- $1/4 - s (1 - s) = (s - 1/2)^2 \ge 0$. -/)]
theorem Real.sigmoid_mul_one_sub_le (y : ℝ) : Real.sigmoid y * (1 - Real.sigmoid y) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (Real.sigmoid y - 1 / 2)]

/-- The logistic sigmoid is `(0, 1/4)` slope-restricted.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 10.2 (ii). -/
@[blueprint "ctds:fact:activation-functions:sigmoid"
  (title := "Slope restriction of the logistic sigmoid")
  (latexEnv := "lemma")
  (statement := /-- The logistic sigmoid $y \mapsto (1 + e^{-y})^{-1}$ is $(0, 1/4)$
    slope-restricted (\cref{ctds:eq:Corless-slope-restricted:increment}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Example~10.2 (ii). -/)
  (proof := /-- Its derivative $\sigma (1 - \sigma)$ lies in $[0, 1/4]$
    (\cref{lem:real-sigmoid-mul-one-sub-le}); apply
    \cref{ctds:ex:slope-restricted-IMM:slope-bound}. -/)]
theorem slopeRestricted_sigmoid : SlopeRestricted 0 (1 / 4) Real.sigmoid := by
  rw [slopeRestricted_iff_deriv differentiable_sigmoid]
  intro y
  rw [Real.deriv_sigmoid]
  exact ⟨mul_nonneg (Real.sigmoid_nonneg y) (by linarith [Real.sigmoid_le_one y]),
    Real.sigmoid_mul_one_sub_le y⟩

/-- The logistic sigmoid is `(0, 1)` slope-restricted.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 10.2 (ii). -/
@[blueprint "ctds:fact:activation-functions:sigmoid:zero-one"
  (title := "The logistic sigmoid is weakly increasing and $1$-Lipschitz")
  (latexEnv := "lemma")
  (statement := /-- The logistic sigmoid $y \mapsto (1 + e^{-y})^{-1}$ is $(0, 1)$
    slope-restricted (\cref{ctds:eq:Corless-slope-restricted:increment}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Example~10.2 (ii). -/)
  (proof := /-- It is $(0, 1/4)$ slope-restricted (\cref{ctds:fact:activation-functions:sigmoid})
    and $1/4 \le 1$ (\cref{lem:slopeRestricted-mono}). -/)]
theorem slopeRestricted_zero_one_sigmoid : SlopeRestricted 0 1 Real.sigmoid :=
  slopeRestricted_sigmoid.mono le_rfl (by norm_num)

/-- Soft thresholding with `θ ≥ 0` is `(0, 1)` slope-restricted. -/
@[blueprint "lem:slopeRestricted-softThreshold"
  (title := "Slope restriction of soft thresholding")
  (latexEnv := "lemma")
  (statement := /-- For $\theta \ge 0$, soft thresholding $\operatorname{soft}_\theta$
    (\cref{ctds:eq:soft-thresholding}) is $(0, 1)$ slope-restricted
    (\cref{ctds:eq:Corless-slope-restricted:increment}). -/)
  (proof := /-- It is $s \mapsto \max\{s - \theta, 0\} + \min\{s + \theta, 0\}$; for $y_2 < y_1$
    check the cases of the two thresholds. -/)]
theorem slopeRestricted_softThreshold {θ : ℝ} (hθ : 0 ≤ θ) :
    SlopeRestricted 0 1 (softThreshold θ) := by
  have key : ∀ s, softThreshold θ s = max (s - θ) 0 + min (s + θ) 0 := by
    intro s
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · rw [softThreshold, Real.sign_of_neg hs, abs_of_neg hs]
      simp only [min_def, max_def]
      split_ifs <;> linarith
    · simp [softThreshold, hθ]
    · rw [softThreshold, Real.sign_of_pos hs, abs_of_pos hs]
      simp only [min_def, max_def]
      split_ifs <;> linarith
  refine slopeRestricted_iff_of_lt.2 fun y₁ y₂ hlt => ?_
  simp only [key, min_def, max_def]
  split_ifs <;> constructor <;> linarith

/-- Soft thresholding vanishes at `0`. -/
@[simp, blueprint "lem:softThreshold-zero"
  (title := "Soft thresholding at zero")
  (latexEnv := "lemma")
  (statement := /-- $\operatorname{soft}_\theta(0) = 0$ (\cref{ctds:eq:soft-thresholding}). -/)]
theorem softThreshold_zero (θ : ℝ) : softThreshold θ 0 = 0 := by
  simp [softThreshold]

/-- Soft thresholding is odd. -/
@[blueprint "lem:softThreshold-neg"
  (title := "Soft thresholding is odd")
  (latexEnv := "lemma")
  (statement := /-- $\operatorname{soft}_\theta(-s) = -\operatorname{soft}_\theta(s)$ for all $s$
    (\cref{ctds:eq:soft-thresholding}). -/)
  (proof := /-- $\operatorname{sign}(-s) = -\operatorname{sign}(s)$ and $|-s| = |s|$. -/)]
theorem softThreshold_neg (θ s : ℝ) : softThreshold θ (-s) = -softThreshold θ s := by
  simp [softThreshold, Real.sign_neg, abs_neg, neg_mul]

/-! ### Elementwise maps -/

/-- **The elementwise map** `Φ(x) = (φ₁(x₁), …, φₙ(xₙ))` of the scalar functions `φᵢ`. -/
@[blueprint "def:elementwiseMap"
  (title := "Elementwise map")
  (statement := /-- For scalar functions $\varphi_i : \mathbb{R} \to \mathbb{R}$, $i \in \iota$,
    the \emph{elementwise map} $\Phi : \mathbb{R}^\iota \to \mathbb{R}^\iota$ is
    $\Phi(x) = (\varphi_i(x_i))_{i \in \iota}$; the $\varphi_i$ are its \emph{activation
    functions}. -/)]
def elementwiseMap {ι : Type*} (φ : ι → ℝ → ℝ) (x : ι → ℝ) : ι → ℝ := fun i => φ i (x i)

@[simp] lemma elementwiseMap_apply {ι : Type*} (φ : ι → ℝ → ℝ) (x : ι → ℝ) (i : ι) :
    elementwiseMap φ x i = φ i (x i) := rfl

section Elementwise

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- In a monotonic norm, an elementwise map with `(σ₁, σ₂)` slope-restricted activation functions
is Lipschitz with constant `max {|σ₁|, |σ₂|}`. -/
@[blueprint "lem:elementwiseMap-lipschitz-of-isMonotone"
  (title := "Lipschitz bound of an elementwise map in a monotonic norm")
  (latexEnv := "lemma")
  (statement := /-- Let $N$ be a monotonic norm on $\mathbb{R}^n$
    (\cref{ctds:fact:weighted-norm:monotonic})
    and let each $\varphi_i$ be $(\sigma_1, \sigma_2)$ slope-restricted
    (\cref{ctds:eq:Corless-slope-restricted:increment}).  Then the elementwise map $\Phi$
    (\cref{def:elementwiseMap}) satisfies
    $N(\Phi(x) - \Phi(y)) \le \max\{|\sigma_1|, |\sigma_2|\}\, N(x - y)$ for all $x, y$.  This
    covers the $\ell_1$, $\ell_2$ and $\ell_\infty$ norms and their diagonally weighted
    versions. -/)
  (proof := /-- Each entry satisfies $|\varphi_i(x_i) - \varphi_i(y_i)| \le r |x_i - y_i|$,
    $r = \max\{|\sigma_1|, |\sigma_2|\}$ (\cref{lem:slopeRestricted-lipschitzWith}), so
    monotonicity gives $N(\Phi(x) - \Phi(y)) \le N(r (x - y)) = r N(x - y)$. -/)]
theorem SlopeRestricted.elementwiseMap_le_of_isMonotone {σ₁ σ₂ : ℝ} {φ : n → ℝ → ℝ}
    (hφ : ∀ i, SlopeRestricted σ₁ σ₂ (φ i)) {N : VectorNorm ℝ (n → ℝ)} (hN : N.IsMonotone)
    (x y : n → ℝ) :
    N (elementwiseMap φ x - elementwiseMap φ y) ≤ max |σ₁| |σ₂| * N (x - y) := by
  have hr : 0 ≤ max |σ₁| |σ₂| := le_max_of_le_left (abs_nonneg _)
  have h : N (elementwiseMap φ x - elementwiseMap φ y) ≤ N (max |σ₁| |σ₂| • (x - y)) := by
    refine hN _ _ fun i => ?_
    have hl := ((hφ i).lipschitzWith).dist_le_mul (x i) (y i)
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hr] at hl
    simp only [Pi.sub_apply, elementwiseMap_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg hr]
    exact hl
  rwa [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hr] at h

omit [Fintype n] [DecidableEq n] in
/-- In a monotonic norm, an elementwise map with `(σ₁, σ₂)` slope-restricted activation functions
has one-sided Lipschitz constant at most `σ₂`. -/
@[blueprint "lem:elementwiseMap-oneSidedLipschitz-le-of-isMonotone"
  (title := "One-sided Lipschitz bound of an elementwise map in a monotonic norm")
  (latexEnv := "lemma")
  (statement := /-- Let $N$ be a monotonic norm on $\mathbb{R}^n$
    (\cref{ctds:fact:weighted-norm:monotonic}) and let each $\varphi_i$ be
    $(\sigma_1, \sigma_2)$ slope-restricted
    (\cref{ctds:eq:Corless-slope-restricted:increment}).  The elementwise map $\Phi$
    (\cref{def:elementwiseMap}) has one-sided Lipschitz constant at most $\sigma_2$ in $N$
    (\cref{def:vectorNorm-oneSidedLipschitz}). -/)
  (proof := /-- Write $\Phi(x) - \Phi(y) = [d](x - y)$ with $d \in [\sigma_1, \sigma_2]^n$
    (\cref{lem:slopeRestricted-exists-increment-eq-mul}).  For small $h > 0$ every entry
    $1 + h d_i$ lies in $[0, 1 + h \sigma_2]$, so monotonicity gives
    $N\bigl((x - y) + h (\Phi(x) - \Phi(y))\bigr) \le (1 + h \sigma_2) N(x - y)$; the right
    derivative at $h = 0$ is the pairing of the norm divided by $N(x - y)$. -/)]
theorem SlopeRestricted.oneSidedLipschitz_elementwiseMap_le_of_isMonotone {σ₁ σ₂ : ℝ}
    {φ : n → ℝ → ℝ} (hφ : ∀ i, SlopeRestricted σ₁ σ₂ (φ i)) {N : VectorNorm ℝ (n → ℝ)}
    (hN : N.IsMonotone) :
    N.oneSidedLipschitz univ (elementwiseMap φ) ≤ (σ₂ : EReal) := by
  rw [VectorNorm.oneSidedLipschitz_univ, oneSidedLipschitz_le_iff]
  intro x _ y _
  rcases isEmpty_or_nonempty n with hn | hn
  · have h0 : x - y = 0 := WithVectorNorm.ext (Subsingleton.elim _ _)
    simp [h0]
  have h12 := (hφ (Classical.arbitrary n)).le
  -- the increment of `Φ` is `[d](x - y)` with `d` in the slope box
  choose d hd hdd using fun i => (hφ i).exists_increment_eq_mul (x.vec i) (y.vec i)
  set v := WithVectorNorm.of N (elementwiseMap φ x.vec) -
    WithVectorNorm.of N (elementwiseMap φ y.vec)
  have hv : ∀ i, v.vec i = d i * (x - y).vec i := fun i => by
    simp [v, hdd i]
  rw [RegularPairing.ofNorm_apply]
  -- compare `h ↦ N((x - y) + h v)` with `h ↦ (1 + h σ₂) N(x - y)` to the right of `0`
  have hD := hasDerivWithinAt_norm_add_smul v (x - y)
  have hg : HasDerivWithinAt (fun h : ℝ => ‖x - y‖ + h * (σ₂ * ‖x - y‖)) (σ₂ * ‖x - y‖)
      (Ioi 0) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (σ₂ * ‖x - y‖)).const_add ‖x - y‖
      |>.hasDerivWithinAt
  have hle := hD.le_of_le_of_eq hg (by simp) ?_
  · rw [pow_two, ← mul_assoc, mul_comm σ₂, mul_assoc]
    exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  have hpos : (0 : ℝ) < 1 / (1 + |σ₁|) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hpos] with h hh
  obtain ⟨hh0, hh1⟩ := hh
  have hσ : h * |σ₁| < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hh1
    nlinarith [abs_nonneg σ₁]
  have hdi : ∀ i, 0 ≤ 1 + h * d i := fun i => by
    nlinarith [neg_abs_le σ₁, (hd i).1]
  have hσ₂ : 0 ≤ 1 + h * σ₂ := by nlinarith [neg_abs_le σ₁]
  have hmono : ‖x - y + h • v‖ ≤ ‖(1 + h * σ₂) • (x - y)‖ := by
    rw [WithVectorNorm.norm_def, WithVectorNorm.norm_def]
    refine hN _ _ fun i => ?_
    simp only [WithVectorNorm.vec_add, WithVectorNorm.vec_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hv, Real.norm_eq_abs]
    rw [show (x - y).vec i + h * (d i * (x - y).vec i) = (1 + h * d i) * (x - y).vec i by ring,
      abs_mul, abs_mul, abs_of_nonneg (hdi i), abs_of_nonneg hσ₂]
    exact mul_le_mul_of_nonneg_right (by nlinarith [(hd i).2]) (abs_nonneg _)
  rw [norm_smul, Real.norm_of_nonneg hσ₂] at hmono
  linarith

/-- In a diagonally weighted `ℓ₁` norm, an elementwise map with `(σ₁, σ₂)` slope-restricted
activation functions has one-sided Lipschitz constant at most `σ₂`. -/
@[blueprint "lem:elementwiseMap-oneSidedLipschitz-weightedL1-le"
  (title := "One-sided Lipschitz bound of an elementwise map, weighted $\\ell_1$")
  (latexEnv := "lemma")
  (statement := /-- Let $\eta \in \mathbb{R}^n_{>0}$ and let each $\varphi_i$ be
    $(\sigma_1, \sigma_2)$ slope-restricted
    (\cref{ctds:eq:Corless-slope-restricted:increment}).  The elementwise map $\Phi$
    (\cref{def:elementwiseMap}) has one-sided Lipschitz constant at most $\sigma_2$ in the norm
    $\|\cdot\|_{1,[\eta]}$ (\cref{def:vectorNorm-weightedL1},
    \cref{def:vectorNorm-oneSidedLipschitz}). -/)
  (proof := /-- $\Phi(x) - \Phi(y) = [d](x - y)$ with $d \in [\sigma_1, \sigma_2]^n$
    (\cref{ctds:thm:Lure-vertices:increment}), and the log norm of a diagonal matrix in a
    diagonally weighted $\ell_1$ norm is its largest entry. -/)]
theorem SlopeRestricted.oneSidedLipschitz_elementwiseMap_weightedL1_le {σ₁ σ₂ : ℝ}
    {φ : n → ℝ → ℝ} (hφ : ∀ i, SlopeRestricted σ₁ σ₂ (φ i)) {η : n → ℝ} (hη : ∀ i, 0 < η i) :
    (VectorNorm.weightedL1 hη).oneSidedLipschitz univ (elementwiseMap φ) ≤ (σ₂ : EReal) := by
  refine SlopeRestricted.oneSidedLipschitz_elementwiseMap_le_of_isMonotone hφ fun v w h => ?_
  simp only [VectorNorm.weightedL1_apply]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hη i).le

/-- In a diagonally weighted `ℓ∞` norm, an elementwise map with `(σ₁, σ₂)` slope-restricted
activation functions has one-sided Lipschitz constant at most `σ₂`. -/
@[blueprint "lem:elementwiseMap-oneSidedLipschitz-weightedLinfty-le"
  (title := "One-sided Lipschitz bound of an elementwise map, weighted $\\ell_\\infty$")
  (latexEnv := "lemma")
  (statement := /-- Let $\eta \in \mathbb{R}^n_{>0}$ and let each $\varphi_i$ be
    $(\sigma_1, \sigma_2)$ slope-restricted
    (\cref{ctds:eq:Corless-slope-restricted:increment}).  The elementwise map $\Phi$
    (\cref{def:elementwiseMap}) has one-sided Lipschitz constant at most $\sigma_2$ in the norm
    $\|\cdot\|_{\infty,[\eta]^{-1}}$ (\cref{def:vectorNorm-weightedLinfty},
    \cref{def:vectorNorm-oneSidedLipschitz}). -/)
  (proof := /-- As for \cref{lem:elementwiseMap-oneSidedLipschitz-weightedL1-le}, with the log
    norm of a diagonal matrix in a diagonally weighted $\ell_\infty$ norm. -/)]
theorem SlopeRestricted.oneSidedLipschitz_elementwiseMap_weightedLinfty_le {σ₁ σ₂ : ℝ}
    {φ : n → ℝ → ℝ} (hφ : ∀ i, SlopeRestricted σ₁ σ₂ (φ i)) {η : n → ℝ} (hη : ∀ i, 0 < η i) :
    (VectorNorm.weightedLinfty hη).oneSidedLipschitz univ (elementwiseMap φ) ≤ (σ₂ : EReal) := by
  refine SlopeRestricted.oneSidedLipschitz_elementwiseMap_le_of_isMonotone hφ fun v w h => ?_
  simp only [VectorNorm.weightedLinfty_apply]
  exact ciSup_mono (Set.finite_range _).bddAbove fun i =>
    div_le_div_of_nonneg_right (h i) (hη i).le

/-- In a diagonally weighted Euclidean norm, an elementwise map with `(σ₁, σ₂)` slope-restricted
activation functions has one-sided Lipschitz constant at most `σ₂`. -/
@[blueprint "lem:elementwiseMap-oneSidedLipschitz-weightedEuclidean-le"
  (title := "One-sided Lipschitz bound of an elementwise map, weighted $\\ell_2$")
  (latexEnv := "lemma")
  (statement := /-- Let $\eta \in \mathbb{R}^n_{>0}$ and let each $\varphi_i$ be
    $(\sigma_1, \sigma_2)$ slope-restricted
    (\cref{ctds:eq:Corless-slope-restricted:increment}).  The elementwise map $\Phi$
    (\cref{def:elementwiseMap}) has one-sided Lipschitz constant at most $\sigma_2$ in the
    diagonally weighted Euclidean norm $\|\cdot\|_{2,[\eta]^{1/2}}$
    (\cref{def:vectorNorm-weightedEuclidean}, \cref{def:vectorNorm-oneSidedLipschitz}). -/)
  (proof := /-- $(\Phi(x) - \Phi(y))^\top [\eta] (x - y)
    = \sum_i \eta_i (\varphi_i(x_i) - \varphi_i(y_i))(x_i - y_i)
    \le \sigma_2 \sum_i \eta_i (x_i - y_i)^2$ by the upper sector bound. -/)]
theorem SlopeRestricted.oneSidedLipschitz_elementwiseMap_weightedEuclidean_le {σ₁ σ₂ : ℝ}
    {φ : n → ℝ → ℝ} (hφ : ∀ i, SlopeRestricted σ₁ σ₂ (φ i)) {η : n → ℝ}
    (hη : (diagonal η).PosDef) :
    (VectorNorm.weightedEuclidean hη).oneSidedLipschitz univ (elementwiseMap φ) ≤
      (σ₂ : EReal) := by
  rw [VectorNorm.oneSidedLipschitz_weightedEuclidean_le_iff]
  intro x _ y _
  have hη' := Matrix.posDef_diagonal_iff.1 hη
  simp only [mulVec_diagonal, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := (hφ i (x i) (y i)).2
  simp only [Pi.sub_apply, elementwiseMap_apply]
  nlinarith [(hη' i).le, mul_le_mul_of_nonneg_left h (hη' i).le]

/-- **Diagonal Jacobian of an elementwise map**: if the activation functions are `(σ₁, σ₂)`
slope-restricted, then at almost every `x` the elementwise map is differentiable with Jacobian a
diagonal matrix `[d]`, `d ∈ [σ₁, σ₂]ⁿ`. -/
@[blueprint "lem:ae-hasFDerivAt-elementwiseMap-diagonal"
  (title := "Almost everywhere diagonal Jacobian of an elementwise map")
  (latexEnv := "lemma")
  (statement := /-- Let each $\varphi_i$ be $(\sigma_1, \sigma_2)$ slope-restricted
    (\cref{ctds:eq:Corless-slope-restricted:increment}).  At almost every $x \in \mathbb{R}^n$
    the elementwise map $\Phi$ (\cref{def:elementwiseMap}) is differentiable, with Jacobian the
    diagonal matrix $[d]$ of some $d \in [\sigma_1, \sigma_2]^n$. -/)
  (proof := /-- Each $\varphi_i$ is Lipschitz (\cref{lem:slopeRestricted-lipschitzWith}), hence
    differentiable outside a null set $Z_i \subseteq \mathbb{R}$ (Rademacher's theorem), with
    derivative in $[\sigma_1, \sigma_2]$ (\cref{ctds:ex:slope-restricted-IMM:slope-bound:ae}).
    Outside the null set $\bigcup_i \{x : x_i \in Z_i\}$, $\Phi$ is differentiable with Jacobian
    $[d]$, $d_i = \varphi_i'(x_i)$. -/)]
theorem SlopeRestricted.ae_hasFDerivAt_elementwiseMap {σ₁ σ₂ : ℝ} {φ : n → ℝ → ℝ}
    (hφ : ∀ i, SlopeRestricted σ₁ σ₂ (φ i)) :
    ∀ᵐ x ∂MeasureTheory.volume, ∃ d : n → ℝ, (∀ i, d i ∈ Icc σ₁ σ₂) ∧
      HasFDerivAt (elementwiseMap φ) (LinearMap.toContinuousLinearMap (toLin' (diagonal d))) x := by
  -- each coordinate is differentiable, with slope in `[σ₁, σ₂]`, off a null set of `ℝ`, whose
  -- preimage under the coordinate projection is null
  have hi : ∀ i, ∀ᵐ x : n → ℝ, DifferentiableAt ℝ (φ i) (x i) ∧ σ₁ ≤ deriv (φ i) (x i) ∧
      deriv (φ i) (x i) ≤ σ₂ := fun i => by
    rw [MeasureTheory.volume_pi]
    exact (MeasureTheory.Measure.quasiMeasurePreserving_eval
      (fun _ : n => (MeasureTheory.volume : MeasureTheory.Measure ℝ)) i).ae
      ((slopeRestricted_iff_ae_deriv (hφ i).lipschitzWith.locallyLipschitz).1 (hφ i))
  filter_upwards [MeasureTheory.ae_all_iff.2 hi] with x hx
  refine ⟨fun i => deriv (φ i) (x i), fun i => ⟨(hx i).2.1, (hx i).2.2⟩, ?_⟩
  refine hasFDerivAt_pi'.2 fun i => ?_
  refine ((hx i).1.hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_apply i x)).congr_fderiv ?_
  ext v
  simp [mulVec_diagonal]

end Elementwise

/-! ### Activation functions as proximal operators -/

/-- **The integral of an increment**: for a `(0, 1)` slope-restricted `φ`,
`(φ t - φ s)² / 2 ≤ ∫_s^t (φ r - φ s) dr` for all `s, t`. -/
@[blueprint "lem:slopeRestricted-sq-sub-div-two-le-integral"
  (title := "Integral lower bound for a weakly increasing $1$-Lipschitz map")
  (latexEnv := "lemma")
  (statement := /-- If $\varphi$ is $(0, 1)$ slope-restricted
    (\cref{ctds:eq:Corless-slope-restricted:increment}), then for all $s, t \in \mathbb{R}$
    \[ \tfrac12 \bigl(\varphi(t) - \varphi(s)\bigr)^2
      \le \int_s^t \bigl(\varphi(r) - \varphi(s)\bigr)\,\mathrm{d}r. \] -/)
  (proof := /-- For $s \le t$ let $D = \varphi(t) - \varphi(s) \in [0, t - s]$ and $m = t - D$.
    On $[s, m]$ the integrand is nonnegative, and on $[m, t]$ it is at least $r - m$, since
    $\varphi(t) - \varphi(r) \le t - r$; the integral of $r - m$ over $[m, t]$ is $D^2/2$.  For
    $t \le s$ argue in the same way with $\int_t^s (\varphi(s) - \varphi(r))\,\mathrm{d}r$. -/)]
theorem SlopeRestricted.sq_sub_div_two_le_integral {φ : ℝ → ℝ} (h : SlopeRestricted 0 1 φ)
    (s t : ℝ) : (φ t - φ s) ^ 2 / 2 ≤ ∫ r in s..t, (φ r - φ s) := by
  obtain ⟨hmono, hlip⟩ := slopeRestricted_zero_one_iff.1 h
  have hup : ∀ a b, b ≤ a → φ a - φ b ≤ a - b := fun a b hab => by
    have hd := hlip.dist_le_mul a b
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_of_nonneg (sub_nonneg.2 hab)]
      at hd
    exact (le_abs_self _).trans hd
  have hc : Continuous φ := hlip.continuous
  have hint : ∀ (c : ℝ) (a b : ℝ), IntervalIntegrable (fun r => φ r - c) MeasureTheory.volume a b :=
    fun c a b => (hc.sub continuous_const).intervalIntegrable a b
  rcases le_total s t with hst | hts
  · -- split `[s, t]` at `m = t - (φ t - φ s)`
    set m := t - (φ t - φ s) with hm
    have hsm : s ≤ m := by linarith [hup t s hst]
    have hmt : m ≤ t := by linarith [hmono hst]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint _ s m) (hint _ m t)]
    have h1 : 0 ≤ ∫ r in s..m, (φ r - φ s) :=
      intervalIntegral.integral_nonneg hsm fun r hr => sub_nonneg.2 (hmono hr.1)
    have h2 : ∫ r in m..t, (r - m) ≤ ∫ r in m..t, (φ r - φ s) :=
      intervalIntegral.integral_mono_on hmt ((continuous_id.sub continuous_const).intervalIntegrable
        _ _) (hint _ _ _) fun r hr => by linarith [hup t r hr.2]
    have h3 : ∫ r in m..t, (r - m) = (t - m) ^ 2 / 2 := by
      rw [intervalIntegral.integral_sub (f := fun r : ℝ => r) (g := fun _ => m)
        (continuous_id.intervalIntegrable _ _) intervalIntegrable_const,
        integral_id, intervalIntegral.integral_const, smul_eq_mul]
      ring
    have h4 : t - m = φ t - φ s := by rw [hm]; ring
    rw [h3, h4] at h2
    linarith
  · -- for `t ≤ s`, the integral is `∫_t^s (φ s - φ r)`; split at `m = t + (φ s - φ t)`
    rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    simp only [neg_sub]
    have hint' : ∀ a b, IntervalIntegrable (fun r => φ s - φ r) MeasureTheory.volume a b :=
      fun a b => (continuous_const.sub hc).intervalIntegrable a b
    set m := t + (φ s - φ t) with hm
    have htm : t ≤ m := by linarith [hmono hts]
    have hms : m ≤ s := by linarith [hup s t hts]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint' t m) (hint' m s)]
    have h1 : 0 ≤ ∫ r in m..s, (φ s - φ r) :=
      intervalIntegral.integral_nonneg hms fun r hr => sub_nonneg.2 (hmono hr.2)
    have h2 : ∫ r in t..m, (m - r) ≤ ∫ r in t..m, (φ s - φ r) :=
      intervalIntegral.integral_mono_on htm ((continuous_const.sub continuous_id).intervalIntegrable
        _ _) (hint' _ _) fun r hr => by linarith [hup r t hr.1]
    have h3 : ∫ r in t..m, (m - r) = (m - t) ^ 2 / 2 := by
      rw [intervalIntegral.integral_sub (f := fun _ => m) (g := fun r : ℝ => r)
        intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
        integral_id, intervalIntegral.integral_const, smul_eq_mul]
      ring
    have h4 : m - t = φ s - φ t := by rw [hm]; ring
    rw [h3, h4] at h2
    nlinarith

/-- **Activation functions as proximal operators**: `φ` is `(0, 1)` slope-restricted if and only
if `φ = prox_R` (with `γ = 1`) for some closed convex proper `R : ℝ → ℝ ∪ {+∞}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.1 (i). -/
@[blueprint "ctds:ex:proximal-activations:scalar"
  (title := "Activation functions as proximal operators")
  (latexEnv := "lemma")
  (statement := /-- A map $\varphi : \mathbb{R} \to \mathbb{R}$ is $(0, 1)$ slope-restricted
    (\cref{ctds:eq:Corless-slope-restricted:increment}) if and only if
    $\varphi = \operatorname{prox}_{R}$ (\cref{ctds:eq:prox-definition}, with $\gamma = 1$) for some
    proper, lower semicontinuous, convex $R : \mathbb{R} \to \mathbb{R} \cup \{+\infty\}$
    (\cref{ctds:sec:composite-optimization:closed-convex-proper}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.1 (i). -/)
  (proof := /-- A proximal operator is firmly nonexpansive (\cref{ctds:lemma:prox:iii}), which in
    one variable says $q^2 \le q$ for every secant slope $q$.  Conversely, with
    $F(t) = \int_0^t \varphi$, the potential
    $R(y) = \sup_t \{(t - \varphi(t)) y - F(t) + \varphi(t)^2/2\}$ is closed, convex and proper,
    and $s - \varphi(s) \in \partial R(\varphi(s))$, so $\varphi = \operatorname{prox}_R$ by the
    proximal optimality condition. -/)]
theorem slopeRestricted_zero_one_iff_exists_prox {φ : ℝ → ℝ} :
    SlopeRestricted 0 1 φ ↔ ∃ R : ℝ → EReal, IsClosedConvexProper R ∧ φ = prox 1 R := by
  constructor
  · intro h
    have hc : Continuous φ := (slopeRestricted_zero_one_iff.1 h).2.continuous
    -- the conjugate-type potential `R y = sup_t g(y, t)`, affine in `y` for each `t`
    set g : ℝ → ℝ → ℝ := fun y t => (t - φ t) * y - (∫ x in (0 : ℝ)..t, φ x) + φ t ^ 2 / 2
      with hg
    set R : ℝ → EReal := fun y => ⨆ t, ((g y t : ℝ) : EReal) with hRdef
    have hkey : ∀ s t, g (φ s) t ≤ g (φ s) s := by
      intro s t
      have hF : (∫ x in (0 : ℝ)..t, φ x) - ∫ x in (0 : ℝ)..s, φ x = ∫ r in s..t, φ r :=
        intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
          (hc.intervalIntegrable _ _)
      have hI : ∫ r in s..t, (φ r - φ s) = (∫ r in s..t, φ r) - (t - s) * φ s := by
        rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul]
      have := h.sq_sub_div_two_le_integral s t
      simp only [hg]
      nlinarith
    have hRge : ∀ y t, ((g y t : ℝ) : EReal) ≤ R y := fun y t =>
      le_iSup (fun t => ((g y t : ℝ) : EReal)) t
    have hR : ∀ s, R (φ s) = g (φ s) s := fun s =>
      le_antisymm (iSup_le fun t => EReal.coe_le_coe_iff.2 (hkey s t)) (hRge _ s)
    have hccp : IsClosedConvexProper R :=
      { isProper := ⟨⟨φ 0, by rw [mem_effectiveDomain, hR]; exact EReal.coe_lt_top _⟩,
          fun y => (EReal.bot_lt_coe _).trans_le (hRge y 0)⟩
        isConvex := by
          intro p hp q hq a b ha hb hab
          change R p.1 ≤ p.2 at hp
          change R q.1 ≤ q.2 at hq
          change R (a * p.1 + b * q.1) ≤ ((a * p.2 + b * q.2 : ℝ) : EReal)
          refine iSup_le fun t => ?_
          have h1 := EReal.coe_le_coe_iff.1 ((hRge p.1 t).trans hp)
          have h2 := EReal.coe_le_coe_iff.1 ((hRge q.1 t).trans hq)
          rw [EReal.coe_le_coe_iff]
          have e : g (a * p.1 + b * q.1) t = a * g p.1 t + b * g q.1 t := by
            simp only [hg]
            linear_combination ((∫ x in (0 : ℝ)..t, φ x) - φ t ^ 2 / 2) * hab
          rw [e]
          nlinarith
        lowerSemicontinuous := lowerSemicontinuous_iSup fun t =>
          (continuous_coe_real_ereal.comp (by simp only [hg]; fun_prop)).lowerSemicontinuous }
    refine ⟨R, hccp, funext fun s => (eq_prox_iff hccp one_pos).2 fun y => ?_⟩
    rw [hR s]
    refine le_trans ?_ (hRge y s)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    simp only [hg, inv_one, one_smul, RCLike.inner_apply, conj_trivial]
    nlinarith
  · rintro ⟨R, hR, rfl⟩
    intro y₁ y₂
    have h := norm_prox_sub_prox_sq_le hR one_pos y₁ y₂
    simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial] at h
    constructor <;> nlinarith [sq_nonneg (y₁ - y₂ - (prox 1 R y₁ - prox 1 R y₂))]

/-- A proximal operator of a closed convex proper `R` vanishes at `0` if and only if `0` minimizes
`R`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.1 (i). -/
@[blueprint "ctds:ex:proximal-activations:scalar:zero"
  (title := "Activation functions vanishing at zero")
  (latexEnv := "lemma")
  (statement := /-- If $R : \mathbb{R} \to \mathbb{R} \cup \{+\infty\}$ is proper, lower
    semicontinuous and convex, then $\operatorname{prox}_{R}(0) = 0$
    (\cref{ctds:eq:prox-definition}, with $\gamma = 1$) if and only if
    $0 \in \operatorname{argmin} R$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.1 (i). -/)
  (proof := /-- By the proximal optimality condition (\cref{ctds:lemma:prox:ii}),
    $0 = \operatorname{prox}_R(0)$ if and only if $0 \in \partial R(0)$, which is the
    minimality of $0$. -/)]
theorem prox_one_zero_eq_zero_iff {R : ℝ → EReal} (hR : IsClosedConvexProper R) :
    prox 1 R 0 = 0 ↔ IsMinOn R univ 0 := by
  rw [eq_comm, eq_prox_iff hR one_pos]
  simp only [sub_self, smul_zero, subdifferential, inner_zero_left, EReal.coe_zero, add_zero,
    mem_ofPred_eq]
  exact ⟨fun h y _ => h y, fun h y => h (mem_univ y)⟩

/-- **A strict minimizer is the proximal point**: if `p` strictly minimizes the prox objective
`R y + ‖y - v‖² / (2γ)`, then `prox_{γR}(v) = p`, with no assumption on `R`. -/
@[blueprint "lem:prox-eq-of-forall-lt"
  (title := "A strict minimizer is the proximal point")
  (latexEnv := "lemma")
  (statement := /-- Let $R : X \to \mathbb{R} \cup \{\pm\infty\}$, $\gamma \in \mathbb{R}$ and
    $v, p \in X$.  If $R(p) + \|p - v\|^2/(2\gamma) < R(y) + \|y - v\|^2/(2\gamma)$ for every
    $y \ne p$, then $\operatorname{prox}_{\gamma R}(v) = p$ (\cref{ctds:eq:prox-definition}). -/)
  (proof := /-- $p$ is a minimizer, so the proximal operator returns a minimizer, and every
    minimizer equals $p$. -/)]
theorem prox_eq_of_forall_lt {X : Type*} [NormedAddCommGroup X]
    {γ : ℝ} {R : X → EReal} {v p : X}
    (h : ∀ y, y ≠ p → R p + ((‖p - v‖ ^ 2 / (2 * γ) : ℝ) : EReal) <
      R y + ((‖y - v‖ ^ 2 / (2 * γ) : ℝ) : EReal)) :
    prox γ R v = p := by
  have hex : ∃ z, IsMinOn (fun y => R y + ((‖y - v‖ ^ 2 / (2 * γ) : ℝ) : EReal)) univ z :=
    ⟨p, fun y _ => by
      change R p + ((‖p - v‖ ^ 2 / (2 * γ) : ℝ) : EReal) ≤
        R y + ((‖y - v‖ ^ 2 / (2 * γ) : ℝ) : EReal)
      rcases eq_or_ne y p with rfl | hy
      · exact le_rfl
      · exact (h y hy).le⟩
  rw [prox, dite_eq_left hex]
  by_contra hne
  exact (h _ hne).not_ge (hex.choose_spec (mem_univ p))

/-- **Gibbs' inequality, one term**: `a - b < a log a - a log b` for `a ≥ 0`, `b > 0`, `a ≠ b`. -/
@[blueprint "lem:real-sub-lt-mul-log-sub-mul-log"
  (title := "Strict Gibbs inequality for one term")
  (latexEnv := "lemma")
  (statement := /-- For $a \ge 0$, $b > 0$ and $a \ne b$, $a - b < a \log a - a \log b$, with
    $0 \log 0 = 0$. -/)
  (proof := /-- For $a = 0$ it reads $-b < 0$.  For $a > 0$, $\log(b/a) < b/a - 1$ since
    $b/a \ne 1$; multiply by $a$. -/)]
theorem Real.sub_lt_mul_log_sub_mul_log {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≠ b) :
    a - b < a * Real.log a - a * Real.log b := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa using hb
  have h := Real.log_lt_sub_one_of_pos (div_pos hb ha) (by
    rw [Ne, div_eq_one_iff_eq ha.ne']
    exact hab.symm)
  rw [Real.log_div hb.ne' ha.ne'] at h
  have h2 := mul_lt_mul_of_pos_left h ha
  rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ ha.ne'] at h2
  linarith

/-- The potential of the leaky ReLU with slope `a`: `((1 - a) / (2a)) min {y, 0}²`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.1 (ii). -/
@[blueprint "ctds:ex:proximal-activations:catalog:leaky-potential"
  (title := "Potential of the leaky ReLU")
  (statement := /-- For $a \in (0, 1]$, the potential of the leaky ReLU is
    $\varphi_a(y) = \frac{1 - a}{2a} \min\{y, 0\}^2$, finite on $\mathbb{R}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.1 (ii). -/)]
noncomputable def leakyReLUPotential (a y : ℝ) : EReal :=
  (((1 - a) / (2 * a) * min y 0 ^ 2 : ℝ) : EReal)

/-- The potential of the hyperbolic tangent: on `[-1, 1]`,
`((1 + y) log (1 + y) + (1 - y) log (1 - y) - y²) / 2`, and `+∞` outside.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.1 (ii). -/
@[blueprint "ctds:ex:proximal-activations:catalog:tanh-potential"
  (title := "Potential of the hyperbolic tangent")
  (statement := /-- The potential of the hyperbolic tangent is
    \[ \varphi_{\tanh}(y) = \tfrac12\bigl((1 + y) \log(1 + y) + (1 - y) \log(1 - y) - y^2\bigr)
      \quad \text{for } |y| \le 1, \]
    with $0 \log 0 = 0$, and $+\infty$ for $|y| > 1$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.1 (ii). -/)]
noncomputable def tanhPotential (y : ℝ) : EReal :=
  if |y| ≤ 1 then
    (((1 + y) * Real.log (1 + y) + (1 - y) * Real.log (1 - y) - y ^ 2) / 2 : ℝ)
  else ⊤

/-- The potential of the logistic sigmoid: on `[0, 1]`, `y log y + (1 - y) log (1 - y) - y² / 2`,
and `+∞` outside.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.1 (ii). -/
@[blueprint "ctds:ex:proximal-activations:catalog:sigmoid-potential"
  (title := "Potential of the logistic sigmoid")
  (statement := /-- The potential of the logistic sigmoid is
    \[ \varphi_{\mathrm{sig}}(y) = y \log y + (1 - y) \log(1 - y) - \tfrac12 y^2
      \quad \text{for } 0 \le y \le 1, \]
    with $0 \log 0 = 0$, and $+\infty$ outside $[0, 1]$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.1 (ii). -/)]
noncomputable def sigmoidPotential (y : ℝ) : EReal :=
  if y ∈ Icc (0 : ℝ) 1 then
    ((y * Real.log y + (1 - y) * Real.log (1 - y) - y ^ 2 / 2 : ℝ) : EReal)
  else ⊤

/-- The ReLU is the proximal operator of the indicator function of `[0, +∞)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.1 (ii). -/
@[blueprint "ctds:ex:proximal-activations:catalog:relu"
  (title := "The ReLU as a proximal operator")
  (latexEnv := "lemma")
  (statement := /-- $\operatorname{relu} = \operatorname{prox}_{\iota_{\mathbb{R}_{\ge 0}}}$
    (\cref{def:relu}, \cref{ctds:eq:prox-definition} with $\gamma = 1$): the potential of the ReLU
    is the indicator function of $[0, +\infty)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.1 (ii). -/)
  (proof := /-- The proximal operator of the indicator of a closed convex set is the projection
    onto it (\cref{lem:eq-prox-convexIndicator-iff-isMinOn}), and the projection onto
    $[0, +\infty)$ is $t \mapsto \max\{0, t\}$ (\cref{def:relu}). -/)]
theorem prox_convexIndicator_Ici_eq_relu : prox 1 (Ici (0 : ℝ)).convexIndicator = relu := by
  funext t
  symm
  rw [eq_prox_convexIndicator_iff_isMinOn ⟨0, mem_Ici.2 le_rfl⟩ (convex_Ici 0) isClosed_Ici one_pos]
  refine ⟨mem_Ici.2 (le_max_left _ _), fun y (hy : 0 ≤ y) => ?_⟩
  change ‖t - relu t‖ ≤ ‖t - y‖
  simp only [relu, Real.norm_eq_abs]
  rcases le_total 0 t with ht | ht
  · rw [max_eq_right ht, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [max_eq_left ht, sub_zero, abs_of_nonpos ht, abs_of_nonpos (by linarith)]
    linarith

/-- For `a ∈ (0, 1]`, the leaky ReLU is the proximal operator of its potential.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.1 (ii). -/
@[blueprint "ctds:ex:proximal-activations:catalog:leaky"
  (title := "The leaky ReLU as a proximal operator")
  (latexEnv := "lemma")
  (statement := /-- For $a \in (0, 1]$, the leaky ReLU $t \mapsto \max\{t, a t\}$
    (\cref{def:leakyReLU}) is $\operatorname{prox}_{\varphi_a}$ (\cref{ctds:eq:prox-definition} with
    $\gamma = 1$) for the potential $\varphi_a$ of
    \cref{ctds:ex:proximal-activations:catalog:leaky-potential}.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.1 (ii). -/)
  (proof := /-- Solve $t = y + \varphi_a'(y)$ on each half-line: $y = t$ for $t \ge 0$ and
    $y = a t$ for $t < 0$. -/)]
theorem prox_leakyReLUPotential {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) :
    prox 1 (leakyReLUPotential a) = leakyReLU a := by
  funext t
  obtain ⟨ha0, ha1⟩ := ha
  refine prox_eq_of_forall_lt fun y hy => ?_
  simp only [leakyReLUPotential, Real.norm_eq_abs, sq_abs, ← EReal.coe_add, EReal.coe_lt_coe_iff,
    mul_one]
  set c := (1 - a) / (2 * a) with hc
  have hc0 : 0 ≤ c := div_nonneg (by linarith) (by linarith)
  rcases le_or_gt 0 t with ht | ht
  · have hp : leakyReLU a t = t := max_eq_left (by nlinarith)
    rw [hp] at hy ⊢
    have h1 : 0 < (y - t) ^ 2 := by
      have : y - t ≠ 0 := sub_ne_zero.2 hy
      positivity
    rw [min_eq_right ht]
    nlinarith [mul_nonneg hc0 (sq_nonneg (min y 0))]
  · have hp : leakyReLU a t = a * t := max_eq_right (by nlinarith)
    rw [hp] at hy ⊢
    rw [min_eq_left (by nlinarith : a * t ≤ 0)]
    rcases le_or_gt 0 y with hy0 | hy0
    · rw [min_eq_right hy0]
      have e : c * (a * t) ^ 2 + (a * t - t) ^ 2 / 2 = (1 - a) * t ^ 2 / 2 := by
        rw [hc]; field_simp; ring
      rw [e]
      nlinarith [mul_pos ha0 (mul_pos (neg_pos.2 ht) (neg_pos.2 ht))]
    · rw [min_eq_left hy0.le]
      have e : c * y ^ 2 + (y - t) ^ 2 / 2 - (c * (a * t) ^ 2 + (a * t - t) ^ 2 / 2) =
          (y - a * t) ^ 2 / (2 * a) := by
        rw [hc]; field_simp; ring
      have : 0 < (y - a * t) ^ 2 / (2 * a) := by
        have : y - a * t ≠ 0 := sub_ne_zero.2 hy
        positivity
      linarith

/-- The hyperbolic tangent is the proximal operator of its potential.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.1 (ii). -/
@[blueprint "ctds:ex:proximal-activations:catalog:tanh"
  (title := "The hyperbolic tangent as a proximal operator")
  (latexEnv := "lemma")
  (statement := /-- $\tanh = \operatorname{prox}_{\varphi_{\tanh}}$
    (\cref{ctds:eq:prox-definition} with
    $\gamma = 1$) for the potential of
    \cref{ctds:ex:proximal-activations:catalog:tanh-potential}.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.1 (ii). -/)
  (proof := /-- $\varphi_{\tanh}$ is convex, with second derivative $y^2/(1 - y^2) \ge 0$ on
    $(-1, 1)$, and lower semicontinuous; $y + \varphi_{\tanh}'(y) = \operatorname{artanh} y$, so
    $y = \tanh t$ solves the optimality condition $t - y \in \partial \varphi_{\tanh}(y)$. -/)]
theorem prox_tanhPotential : prox 1 tanhPotential = Real.tanh := by
  funext t
  have hL : Real.log (1 + Real.tanh t) - Real.log (1 - Real.tanh t) = 2 * t := by
    have hc := Real.cosh_pos t
    have e1 : 1 + Real.tanh t = Real.exp t / Real.cosh t := by
      rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_add_sinh]
      field_simp
    have e2 : 1 - Real.tanh t = Real.exp (-t) / Real.cosh t := by
      rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_sub_sinh]
      field_simp
    rw [e1, e2, Real.log_div (Real.exp_pos _).ne' hc.ne', Real.log_div (Real.exp_pos _).ne' hc.ne',
      Real.log_exp, Real.log_exp]
    ring
  refine prox_eq_of_forall_lt fun y hy => ?_
  have hp := abs_lt.1 (Real.abs_tanh_lt_one t)
  simp only [tanhPotential, (Real.abs_tanh_lt_one t).le, ↓reduceIte, Real.norm_eq_abs, sq_abs,
    mul_one, ← EReal.coe_add]
  split_ifs with hy1
  · rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
    obtain ⟨hy1, hy2⟩ := abs_le.1 hy1
    have g1 := Real.sub_lt_mul_log_sub_mul_log (a := 1 + y) (b := 1 + Real.tanh t)
      (by linarith) (by linarith) (fun h => hy (by linarith))
    have g2 := Real.sub_lt_mul_log_sub_mul_log (a := 1 - y) (b := 1 - Real.tanh t)
      (by linarith) (by linarith) (fun h => hy (by linarith))
    have hprod : (y - Real.tanh t) * (Real.log (1 + Real.tanh t) - Real.log (1 - Real.tanh t)) =
        (y - Real.tanh t) * (2 * t) := by rw [hL]
    linarith
  · rw [EReal.top_add_coe]
    exact EReal.coe_lt_top _

/-- The logistic sigmoid is the proximal operator of its potential.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.1 (ii). -/
@[blueprint "ctds:ex:proximal-activations:catalog:sigmoid"
  (title := "The logistic sigmoid as a proximal operator")
  (latexEnv := "lemma")
  (statement := /-- The logistic sigmoid is $\operatorname{prox}_{\varphi_{\mathrm{sig}}}$
    (\cref{ctds:eq:prox-definition} with $\gamma = 1$) for the potential of
    \cref{ctds:ex:proximal-activations:catalog:sigmoid-potential}.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.1 (ii). -/)
  (proof := /-- $\varphi_{\mathrm{sig}}$ is convex, with second derivative $1/(y(1 - y)) - 1 \ge 0$
    on $(0, 1)$, and lower semicontinuous; $y + \varphi_{\mathrm{sig}}'(y) = \log(y/(1 - y))$, so
    $y = \sigma(t)$ solves the optimality condition. -/)]
theorem prox_sigmoidPotential : prox 1 sigmoidPotential = Real.sigmoid := by
  funext t
  have hL : Real.log (Real.sigmoid t) - Real.log (1 - Real.sigmoid t) = t := by
    rw [← Real.sigmoid_neg, ← Real.sigmoid_mul_rexp_neg,
      Real.log_mul (Real.sigmoid_pos t).ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  refine prox_eq_of_forall_lt fun y hy => ?_
  have hp0 := Real.sigmoid_pos t
  have hp1 := Real.sigmoid_lt_one t
  have hpI : Real.sigmoid t ∈ Icc (0 : ℝ) 1 := ⟨hp0.le, hp1.le⟩
  simp only [sigmoidPotential, hpI, ↓reduceIte, Real.norm_eq_abs, sq_abs,
    mul_one, ← EReal.coe_add]
  split_ifs with hy1
  · rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
    obtain ⟨hy1, hy2⟩ := hy1
    have g1 := Real.sub_lt_mul_log_sub_mul_log (a := y) (b := Real.sigmoid t) hy1 hp0 hy
    have g2 := Real.sub_lt_mul_log_sub_mul_log (a := 1 - y) (b := 1 - Real.sigmoid t)
      (by linarith) (by linarith) (fun h => hy (by linarith))
    have hprod : (y - Real.sigmoid t) * (Real.log (Real.sigmoid t) -
        Real.log (1 - Real.sigmoid t)) = (y - Real.sigmoid t) * t := by rw [hL]
    linarith
  · rw [EReal.top_add_coe]
    exact EReal.coe_lt_top _

/-- The potential of the hyperbolic tangent at `±1` is `log 2 - 1/2`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.1 (ii). -/
@[blueprint "ctds:ex:proximal-activations:catalog:tanh-endpoint"
  (title := "Endpoint values of the potential of the hyperbolic tangent")
  (latexEnv := "lemma")
  (statement := /-- $\varphi_{\tanh}(1) = \varphi_{\tanh}(-1) = \log 2 - 1/2$
    (\cref{ctds:ex:proximal-activations:catalog:tanh-potential}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.1 (ii). -/)
  (proof := /-- At $y = \pm 1$ one logarithm has argument $0$ and the other $2$. -/)]
theorem tanhPotential_of_abs_eq_one {y : ℝ} (hy : |y| = 1) :
    tanhPotential y = ((Real.log 2 - 1 / 2 : ℝ) : EReal) := by
  simp only [tanhPotential, hy.le, ↓reduceIte, EReal.coe_eq_coe_iff]
  rcases abs_eq (zero_le_one) |>.1 hy with h | h <;> subst h <;> norm_num <;> ring

/-- The potential of the logistic sigmoid vanishes at `0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.1 (ii). -/
@[blueprint "ctds:ex:proximal-activations:catalog:sigmoid-endpoint-zero"
  (title := "Potential of the logistic sigmoid at zero")
  (latexEnv := "lemma")
  (statement := /-- $\varphi_{\mathrm{sig}}(0) = 0$
    (\cref{ctds:ex:proximal-activations:catalog:sigmoid-potential}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.1 (ii). -/)]
theorem sigmoidPotential_zero : sigmoidPotential 0 = 0 := by
  simp [sigmoidPotential]

/-- The potential of the logistic sigmoid at `1` is `-1/2`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.1 (ii). -/
@[blueprint "ctds:ex:proximal-activations:catalog:sigmoid-endpoint-one"
  (title := "Potential of the logistic sigmoid at one")
  (latexEnv := "lemma")
  (statement := /-- $\varphi_{\mathrm{sig}}(1) = -1/2$
    (\cref{ctds:ex:proximal-activations:catalog:sigmoid-potential}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.1 (ii). -/)]
theorem sigmoidPotential_one : sigmoidPotential 1 = ((-1 / 2 : ℝ) : EReal) := by
  have h : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  simp only [sigmoidPotential, h, ↓reduceIte, EReal.coe_eq_coe_iff]
  norm_num

/-- **Elementwise proximal operators**: if `φᵢ = prox_{Rᵢ}` with each `Rᵢ` closed convex proper,
then the elementwise map `Φ` is the proximal operator of `R(x) = Σᵢ Rᵢ(xᵢ)` on `ℝⁿ` with the
Euclidean norm.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.1 (iii). -/
@[blueprint "ctds:ex:proximal-activations:elementwise"
  (title := "Elementwise activations as proximal operators")
  (latexEnv := "lemma")
  (statement := /-- If $\varphi_i = \operatorname{prox}_{R_i}$ (\cref{ctds:eq:prox-definition} with
    $\gamma = 1$) for proper, lower semicontinuous, convex $R_i : \mathbb{R} \to \mathbb{R} \cup
    \{+\infty\}$, $i \in \{1, \dots, n\}$, then the elementwise map $\Phi$
    (\cref{def:elementwiseMap}) is $\operatorname{prox}_{R}$ with
    $R(x) = \sum_{i=1}^n R_i(x_i)$ on $\mathbb{R}^n$ with the Euclidean norm.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.1 (iii). -/)
  (proof := /-- The separability formula for proximal operators
    (\cref{ctds:ex:prox-formulas:i}). -/)]
theorem prox_sum_eq_elementwiseMap {n : ℕ} {R : Fin n → ℝ → EReal}
    (hR : ∀ i, IsClosedConvexProper (R i)) (v : EuclideanSpace ℝ (Fin n)) :
    prox 1 (fun x : EuclideanSpace ℝ (Fin n) => ∑ i, R i (x i)) v =
      WithLp.toLp 2 (elementwiseMap (fun i => prox 1 (R i)) (WithLp.ofLp v)) := by
  ext i
  exact prox_separable_apply (E := fun _ : Fin n => ℝ) hR one_pos v i
