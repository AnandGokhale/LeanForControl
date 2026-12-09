/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Architect
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Data.EReal.Basic

/-!
# `Analysis.ConvexAnalysis.Subdifferential` — closed convex proper functions and subgradients

An extended-real-valued function is a function `R : X → EReal`; the value `⊤ = +∞` encodes a
constraint.  Mathlib's `ConvexOn` needs a module of values, which `EReal` is not, so convexity is
defined here through the epigraph; on the effective domain of a proper function it is Mathlib's
`ConvexOn` for `R.toReal` (`IsConvex.convexOn_toReal`).  Closedness is Mathlib's
`LowerSemicontinuous`.

* `effectiveDomain R` — the points where `R < ⊤`.
* `IsProper R` — `R` is finite somewhere and never `⊥`.
* `IsConvex R` — the epigraph of `R` is convex.
* `IsClosedConvexProper R` — proper, convex and lower semicontinuous.
* `Set.convexIndicator C` — the indicator function `ι_C` of convex analysis, `0` on `C` and `⊤`
  off it; `isClosedConvexProper_convexIndicator` — it is closed convex proper for `C` nonempty,
  closed and convex.
* `subdifferential R z` — the subgradients of `R` at `z`.
* `ConvexOn.add_inner_gradient_le` — the first-order inequality: the gradient of a differentiable
  convex function is a subgradient.
* `inner_sub_sub_nonneg_of_mem_subdifferential` — the subdifferential is monotone.
* `neg_gradient_mem_subdifferential_of_isMinOn`, `isMinOn_add_iff_neg_gradient_mem_subdifferential`
  — the composite Fermat rule: necessity, and the characterisation for convex `E`.
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace Gradient

section Proper

variable {X : Type*}

/-- The *effective domain* of `R : X → EReal`: the points where `R < ⊤`. -/
def effectiveDomain (R : X → EReal) : Set X := {x | R x < ⊤}

/-- `x` is in the effective domain of `R` exactly when `R x < ⊤`. -/
@[simp]
theorem mem_effectiveDomain {R : X → EReal} {x : X} : x ∈ effectiveDomain R ↔ R x < ⊤ :=
  Iff.rfl

/-- Off its effective domain, `R = ⊤`. -/
theorem notMem_effectiveDomain_iff {R : X → EReal} {x : X} :
    x ∉ effectiveDomain R ↔ R x = ⊤ :=
  not_lt_top_iff (a := R x)

/-- `R : X → EReal` is *proper*: its effective domain is nonempty and it never takes the value
`⊥`. -/
structure IsProper (R : X → EReal) : Prop where
  nonempty : (effectiveDomain R).Nonempty
  bot_lt : ∀ x, ⊥ < R x

/-- On its effective domain a proper function is real. -/
theorem IsProper.coe_toReal {R : X → EReal} (hR : IsProper R) {x : X}
    (hx : x ∈ effectiveDomain R) : ((R x).toReal : EReal) = R x :=
  EReal.coe_toReal hx.ne (hR.bot_lt x).ne'

/-- The *indicator function* `ι_C` of convex analysis: `0` on `C` and `⊤` off it.  It is
Mathlib's `Set.indicator` of the constant `⊤` on the complement of `C`. -/
noncomputable def Set.convexIndicator (C : Set X) : X → EReal := Cᶜ.indicator fun _ => ⊤

/-- The indicator function of `C` is `0` on `C`. -/
@[simp]
theorem Set.convexIndicator_of_mem {C : Set X} {x : X} (hx : x ∈ C) : C.convexIndicator x = 0 :=
  indicator_of_notMem (notMem_compl_iff.2 hx) _

/-- The indicator function of `C` is `⊤` off `C`. -/
@[simp]
theorem Set.convexIndicator_of_notMem {C : Set X} {x : X} (hx : x ∉ C) :
    C.convexIndicator x = ⊤ :=
  indicator_of_mem hx _

/-- The effective domain of the indicator function of `C` is `C`. -/
@[simp]
theorem effectiveDomain_convexIndicator (C : Set X) : effectiveDomain C.convexIndicator = C := by
  ext x
  by_cases hx : x ∈ C <;> simp [hx]

end Proper

section Convex

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- `R : X → EReal` is *convex*: its epigraph `{(x, t) | R x ≤ t}` is convex. -/
def IsConvex (R : X → EReal) : Prop := Convex ℝ {p : X × ℝ | R p.1 ≤ p.2}

variable {R : X → EReal}

/-- The effective domain of a convex function is convex. -/
theorem IsConvex.convex_effectiveDomain (hR : IsConvex R) : Convex ℝ (effectiveDomain R) :=
  fun x hx y hy _ _ ha hb hab =>
    (hR (x := (x, (R x).toReal)) (y := (y, (R y).toReal)) (EReal.le_coe_toReal hx.ne)
      (EReal.le_coe_toReal hy.ne) ha hb hab).trans_lt (EReal.coe_lt_top _)

/-- On its effective domain a proper convex function is convex in Mathlib's sense:
`ConvexOn ℝ (effectiveDomain R) R.toReal`. -/
theorem IsConvex.convexOn_toReal (hR : IsConvex R) (hp : IsProper R) :
    ConvexOn ℝ (effectiveDomain R) fun x => (R x).toReal := by
  refine ⟨hR.convex_effectiveDomain, fun x hx y hy a b ha hb hab => ?_⟩
  have h : R (a • x + b • y) ≤ ((a * (R x).toReal + b * (R y).toReal : ℝ) : EReal) :=
    hR (x := (x, (R x).toReal)) (y := (y, (R y).toReal)) (EReal.le_coe_toReal hx.ne)
      (EReal.le_coe_toReal hy.ne) ha hb hab
  have h' := EReal.toReal_le_toReal h (hp.bot_lt _).ne' (EReal.coe_ne_top _)
  rwa [EReal.toReal_coe] at h'

variable [TopologicalSpace X]

/-- `R : X → EReal` is *closed, convex and proper*: proper, convex, and lower semicontinuous
(closedness of a proper function is lower semicontinuity). -/
structure IsClosedConvexProper (R : X → EReal) : Prop where
  isProper : IsProper R
  isConvex : IsConvex R
  lowerSemicontinuous : LowerSemicontinuous R

/-- The indicator function of a nonempty closed convex set is closed, convex and proper. -/
theorem isClosedConvexProper_convexIndicator {C : Set X} (hne : C.Nonempty) (hconv : Convex ℝ C)
    (hcl : IsClosed C) : IsClosedConvexProper C.convexIndicator where
  isProper := ⟨by rwa [effectiveDomain_convexIndicator],
    fun x => by by_cases hx : x ∈ C <;> simp [hx]⟩
  isConvex := by
    have h : {p : X × ℝ | C.convexIndicator p.1 ≤ p.2} = C ×ˢ Ici 0 := by
      ext ⟨x, t⟩
      by_cases hx : x ∈ C <;> simp [hx]
    rw [IsConvex, h]
    exact hconv.prod (convex_Ici 0)
  lowerSemicontinuous := hcl.isOpen_compl.lowerSemicontinuous_indicator le_top

end Convex

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The *subdifferential* of `R : X → EReal` at `z`: the subgradients `s` with
`R z + ⟪s, y - z⟫ ≤ R y` for all `y`. -/
def subdifferential (R : X → EReal) (z : X) : Set X :=
  {s | ∀ y, R z + ((⟪s, y - z⟫ : ℝ) : EReal) ≤ R y}

/-- The subgradient inequality only needs checking on the effective domain. -/
theorem mem_subdifferential_iff {R : X → EReal} {s z : X} :
    s ∈ subdifferential R z ↔
      ∀ y ∈ effectiveDomain R, R z + ((⟪s, y - z⟫ : ℝ) : EReal) ≤ R y := by
  refine ⟨fun h y _ => h y, fun h y => ?_⟩
  by_cases hy : y ∈ effectiveDomain R
  · exact h y hy
  · rw [notMem_effectiveDomain_iff.1 hy]
    exact le_top

/-- A proper function has subgradients only on its effective domain. -/
theorem mem_effectiveDomain_of_mem_subdifferential {R : X → EReal} (hR : IsProper R) {s z : X}
    (hs : s ∈ subdifferential R z) : z ∈ effectiveDomain R := by
  obtain ⟨w, hw⟩ := hR.nonempty
  by_contra hz
  have h := hs w
  rw [notMem_effectiveDomain_iff.1 hz, EReal.top_add_coe] at h
  exact not_le.2 hw h

/-- **First-order inequality.**  The gradient of a convex function differentiable at `x` is a
subgradient there: `E x + ⟪∇E x, y - x⟫ ≤ E y` for all `y ∈ s`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 8.1 (iii),
case ν = 0. -/
@[blueprint "ctds:lemma:convexity+Demidovich:gradient-inequality"
  (title := "First-order inequality for a convex function")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real Hilbert space, let $s \subseteq X$, and let
    $E : X \to \mathbb{R}$ be convex on $s$ and differentiable at $x \in s$.  Then
    \[ E(x) + \langle \nabla E(x), y - x \rangle \le E(y) \qquad \text{for all } y \in s. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~8.1 (iii), case $\nu = 0$. -/)]
theorem ConvexOn.add_inner_gradient_le [CompleteSpace X] {E : X → ℝ} {s : Set X} {x y : X}
    (hE : ConvexOn ℝ s E) (hx : x ∈ s) (hd : DifferentiableAt ℝ E x) (hy : y ∈ s) :
    E x + ⟪∇ E x, y - x⟫ ≤ E y := by
  -- The slope of `E` from `x` towards `y` is at most `E y - E x`, and tends to `⟪∇E x, y - x⟫`.
  have h_slope : ⟪∇ E x, y - x⟫ ≤ E y - E x := by
    rw [inner_gradient_left]
    refine le_of_tendsto (hd.hasFDerivAt.hasLineDerivAt (y - x)).tendsto_slope_zero_right ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with θ hθ
    rw [smul_eq_mul, inv_mul_le_iff₀ hθ.1]
    calc E (x + θ • (y - x)) - E x = E ((1 - θ) • x + θ • y) - E x := by
          congr 2; module
      _ ≤ (1 - θ) * E x + θ * E y - E x := by
          gcongr
          exact hE.2 hx hy (sub_nonneg.2 hθ.2.le) hθ.1.le (sub_add_cancel 1 θ)
      _ = θ * (E y - E x) := by ring
  linarith

/-- **Monotonicity of the subdifferential.**  For a proper `R` and subgradients `sp ∈ ∂R(p)` and
`sq ∈ ∂R(q)`, `⟪sp - sq, p - q⟫ ≥ 0`. -/
theorem inner_sub_sub_nonneg_of_mem_subdifferential {R : X → EReal} (hR : IsProper R)
    {p q sp sq : X} (hp : sp ∈ subdifferential R p) (hq : sq ∈ subdifferential R q) :
    0 ≤ ⟪sp - sq, p - q⟫ := by
  have h₁ := hp q
  have h₂ := hq p
  rw [← hR.coe_toReal (mem_effectiveDomain_of_mem_subdifferential hR hp),
    ← hR.coe_toReal (mem_effectiveDomain_of_mem_subdifferential hR hq), ← EReal.coe_add,
    EReal.coe_le_coe_iff] at h₁ h₂
  rw [← neg_sub p q, inner_neg_right] at h₁
  rw [inner_sub_left]
  linarith

/-- **Fermat rule, necessity.**  If `x` minimizes `E + R`, with `R` proper and convex and `E`
differentiable at `x`, then `-∇E(x) ∈ ∂R(x)`.  No convexity of `E` is needed. -/
theorem neg_gradient_mem_subdifferential_of_isMinOn [CompleteSpace X] {E : X → ℝ}
    {R : X → EReal} {x : X} (hR : IsConvex R) (hp : IsProper R) (hd : DifferentiableAt ℝ E x)
    (hmin : IsMinOn (fun y => (E y : EReal) + R y) univ x) : -∇ E x ∈ subdifferential R x := by
  -- `x` lies in the domain: its value is below that of a point of the domain.
  have hx : x ∈ effectiveDomain R := by
    obtain ⟨x₀, hx₀⟩ := hp.nonempty
    by_contra hx
    have h : (E x : EReal) + R x ≤ E x₀ + R x₀ := hmin (mem_univ x₀)
    rw [notMem_effectiveDomain_iff.1 hx, EReal.coe_add_top] at h
    exact not_le.2 (EReal.add_lt_top (EReal.coe_ne_top _) hx₀.ne) h
  have hc := hR.convexOn_toReal hp
  refine mem_subdifferential_iff.2 fun y hy => ?_
  rw [← hp.coe_toReal hx, ← hp.coe_toReal hy, ← EReal.coe_add, EReal.coe_le_coe_iff]
  -- Along the segment towards `y`, `E + R` does not drop below its value at `x`; the slope of
  -- `E` tends to `⟪∇E x, y - x⟫` and that of `R` is at most `R y - R x`.
  have h_slope : 0 ≤ ⟪∇ E x, y - x⟫ + ((R y).toReal - (R x).toReal) := by
    rw [inner_gradient_left]
    refine ge_of_tendsto ((hd.hasFDerivAt.hasLineDerivAt (y - x)).tendsto_slope_zero_right.add
      tendsto_const_nhds) ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with θ hθ
    have hw := hc.1.add_smul_sub_mem hx hy ⟨hθ.1.le, hθ.2.le⟩
    have h_R : (R (x + θ • (y - x))).toReal ≤ (1 - θ) * (R x).toReal + θ * (R y).toReal := by
      rw [show x + θ • (y - x) = (1 - θ) • x + θ • y by module]
      exact hc.2 hx hy (sub_nonneg.2 hθ.2.le) hθ.1.le (sub_add_cancel 1 θ)
    have h_min : E x + (R x).toReal ≤ E (x + θ • (y - x)) + (R (x + θ • (y - x))).toReal := by
      have h : (E x : EReal) + R x ≤ E (x + θ • (y - x)) + R (x + θ • (y - x)) :=
        hmin (mem_univ _)
      rwa [← hp.coe_toReal hx, ← hp.coe_toReal hw, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at h
    rw [smul_eq_mul, show θ⁻¹ * (E (x + θ • (y - x)) - E x) + ((R y).toReal - (R x).toReal)
      = θ⁻¹ * (E (x + θ • (y - x)) - E x + θ * ((R y).toReal - (R x).toReal)) by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hθ.1.ne', one_mul]]
    exact mul_nonneg (inv_nonneg.2 hθ.1.le) (by linarith)
  rw [inner_neg_left]
  linarith

/-- **Composite Fermat rule.**  For `R` proper and convex and `E` convex on the effective domain
of `R` and differentiable at `x`, `x` minimizes `E + R` if and only if `-∇E(x) ∈ ∂R(x)`. -/
theorem isMinOn_add_iff_neg_gradient_mem_subdifferential [CompleteSpace X] {E : X → ℝ}
    {R : X → EReal} {x : X} (hE : ConvexOn ℝ (effectiveDomain R) E) (hR : IsConvex R)
    (hp : IsProper R) (hd : DifferentiableAt ℝ E x) :
    IsMinOn (fun y => (E y : EReal) + R y) univ x ↔ -∇ E x ∈ subdifferential R x := by
  refine ⟨neg_gradient_mem_subdifferential_of_isMinOn hR hp hd, fun h y _ => ?_⟩
  have hx := mem_effectiveDomain_of_mem_subdifferential hp h
  change (E x : EReal) + R x ≤ E y + R y
  by_cases hy : y ∈ effectiveDomain R
  · have h_R := h y
    rw [← hp.coe_toReal hx, ← hp.coe_toReal hy, ← EReal.coe_add, EReal.coe_le_coe_iff,
      inner_neg_left] at h_R
    rw [← hp.coe_toReal hx, ← hp.coe_toReal hy, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    linarith [hE.add_inner_gradient_le hx hd hy]
  · rw [notMem_effectiveDomain_iff.1 hy, EReal.coe_add_top]
    exact le_top
