/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Order.SaddlePoint
public import Architect
import Mathlib.Analysis.Calculus.LocalExtr.Basic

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

First-order conditions:

* `StrongConvexOn.add_inner_gradient_add_le` — the strong first-order inequality
  `f(x) + ⟪∇f(x), y - x⟫ + ν/2 ‖y - x‖² ≤ f(y)`, the analogue of `ConvexOn.add_inner_gradient_le`;
* `StrongConvexOn.mul_norm_sub_sq_le_inner_gradient_sub` — the gradient of a `ν`-strongly convex
  function is strongly monotone, `ν ‖x - y‖² ≤ ⟪∇f(x) - ∇f(y), x - y⟫`;
* `StrongConvexOn.existsUnique_isMinOn` — in finite dimension, a differentiable `ν`-strongly
  convex function with `ν > 0` has exactly one minimizer;
* `ConvexOn.isMinOn_iff_gradient_eq_zero` — at an interior point, a differentiable convex
  function is minimal if and only if its gradient vanishes;
* `isSaddlePointOn_univ_iff_gradient_eq_zero` — a differentiable convex–concave function has a
  saddle point exactly where both partial gradients vanish.

Subgradients:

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

/-! ### First-order conditions -/

section FirstOrder

variable [CompleteSpace X]

/-- **Strong first-order inequality**: if `f` is `ν`-strongly convex on `C` and differentiable at
`x ∈ C`, then `f x + ⟪∇f x, y - x⟫ + ν/2 ‖y - x‖² ≤ f y` for all `y ∈ C`. -/
@[blueprint "lem:strongConvexOn-add-inner-gradient-add-le"
  (title := "First-order inequality of a strongly convex function")
  (statement := /-- Let $C$ be a convex subset of a real Hilbert space and $f$ strongly convex on
    $C$ with parameter $\nu$.  If $f$ is differentiable at $x \in C$, then
    \[ f(x) + \langle \nabla f(x), y - x \rangle + \tfrac{\nu}{2} \|y - x\|^2 \le f(y)
      \qquad \text{for all } y \in C. \] -/)
  (proof := /-- For $\theta \in (0, 1)$, strong convexity along the segment from $x$ to $y$,
    divided by $\theta$, gives
    $\theta^{-1}\bigl(f(x + \theta (y - x)) - f(x)\bigr) \le f(y) - f(x)
    - \tfrac{\nu}{2} (1 - \theta) \|y - x\|^2$.  As $\theta \to 0^{+}$ the left side tends to
    $\langle \nabla f(x), y - x \rangle$ and the right side to
    $f(y) - f(x) - \tfrac{\nu}{2} \|y - x\|^2$. -/)]
theorem StrongConvexOn.add_inner_gradient_add_le {f : X → ℝ} {C : Set X} {ν : ℝ} {x y : X}
    (hf : StrongConvexOn C ν f)
    (hx : x ∈ C)
    (hd : DifferentiableAt ℝ f x)
    (hy : y ∈ C) :
    f x + ⟪∇ f x, y - x⟫ + ν / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  -- The slope of `f` from `x` towards `y` at step `θ` is at most
  -- `f y - f x - ν/2 (1 - θ) ‖y - x‖²`, and tends to `⟪∇f x, y - x⟫` as `θ → 0⁺`.
  have h_bound : Filter.Tendsto (fun θ : ℝ => f y - f x - ν / 2 * (1 - θ) * ‖y - x‖ ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds (f y - f x - ν / 2 * ‖y - x‖ ^ 2)) := by
    simpa using ((by fun_prop : Continuous fun θ : ℝ =>
      f y - f x - ν / 2 * (1 - θ) * ‖y - x‖ ^ 2).tendsto 0).mono_left nhdsWithin_le_nhds
  have h_slope : ⟪∇ f x, y - x⟫ ≤ f y - f x - ν / 2 * ‖y - x‖ ^ 2 := by
    rw [inner_gradient_left]
    refine le_of_tendsto_of_tendsto
      (hd.hasFDerivAt.hasLineDerivAt (y - x)).tendsto_slope_zero_right h_bound ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with θ hθ
    rw [smul_eq_mul, inv_mul_le_iff₀ hθ.1]
    calc f (x + θ • (y - x)) - f x = f ((1 - θ) • x + θ • y) - f x := by
          congr 2; module
      _ ≤ (1 - θ) * f x + θ * f y - (1 - θ) * θ * (ν / 2 * ‖x - y‖ ^ 2) - f x := by
          gcongr
          exact hf.2 hx hy (sub_nonneg.2 hθ.2.le) hθ.1.le (sub_add_cancel 1 θ)
      _ = θ * (f y - f x - ν / 2 * (1 - θ) * ‖y - x‖ ^ 2) := by
          rw [norm_sub_rev]; ring
  linarith

/-- **Strong monotonicity of the gradient**: if `f` is `ν`-strongly convex on `C` and
differentiable at every point of `C`, then `ν ‖x - y‖² ≤ ⟪∇f(x) - ∇f(y), x - y⟫` for all
`x, y ∈ C`. -/
@[blueprint "thm:strongConvexOn-mul-norm-sub-sq-le-inner-gradient-sub"
  (title := "Strong monotonicity of a strongly convex gradient")
  (statement := /-- Let $C$ be a convex subset of a real Hilbert space and $f : C \to \mathbb{R}$
    strongly convex with parameter $\nu$,
    $f((1 - \theta) x + \theta y) \le (1 - \theta) f(x) + \theta f(y)
    - \tfrac{\nu}{2} \theta (1 - \theta) \|x - y\|^2$ for $x, y \in C$ and
    $\theta \in [0, 1]$.  If $f$ is differentiable at $x, y \in C$, then
    \[ \nu \|x - y\|^2 \le \langle \nabla f(x) - \nabla f(y), x - y \rangle. \] -/)
  (proof := /-- By \cref{lem:strongConvexOn-add-inner-gradient-add-le},
    $f(y) + \langle \nabla f(y), x - y \rangle + \tfrac{\nu}{2} \|x - y\|^2 \le f(x)$.
    Add this inequality to the same one with $x$ and $y$ exchanged. -/)]
theorem StrongConvexOn.mul_norm_sub_sq_le_inner_gradient_sub {f : X → ℝ} {C : Set X} {ν : ℝ}
    (hf : StrongConvexOn C ν f)
    {x y : X}
    (hdx : DifferentiableAt ℝ f x)
    (hdy : DifferentiableAt ℝ f y)
    (hx : x ∈ C)
    (hy : y ∈ C) :
    ν * ‖x - y‖ ^ 2 ≤ ⟪∇ f x - ∇ f y, x - y⟫ := by
  -- Add the strong first-order inequalities at `x` and at `y`.
  have hxy := hf.add_inner_gradient_add_le hx hdx hy
  have hyx := hf.add_inner_gradient_add_le hy hdy hx
  rw [norm_sub_rev y x, ← neg_sub x y, inner_neg_right] at hxy
  rw [inner_sub_left]
  linarith

omit [CompleteSpace X] in
/-- **A strongly convex function has exactly one minimizer**: on a finite-dimensional real inner
product space, a differentiable `ν`-strongly convex function with `ν > 0` attains its minimum at
exactly one point. -/
@[blueprint "lem:strongConvexOn-existsUnique-isMinOn"
  (title := "A strongly convex function has a unique minimizer")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space and $f : X \to
    \mathbb{R}$ differentiable and strongly convex with parameter $\nu > 0$.  Then $f$ has exactly
    one minimizer on $X$. -/)
  (proof := /-- The strong first-order inequality
    (\cref{lem:strongConvexOn-add-inner-gradient-add-le}) at $0$ and the Cauchy--Schwarz
    inequality give $f(y) \ge f(0) - \|\nabla f(0)\| \|y\| + \tfrac{\nu}{2} \|y\|^2$, which tends to
    $\infty$ as $\|y\| \to \infty$.  So $f$ is continuous and tends to $\infty$ away from compact
    sets, and attains its minimum.  A strongly convex function with $\nu > 0$ is strictly convex,
    and a strictly convex function has at most one minimizer. -/)]
theorem StrongConvexOn.existsUnique_isMinOn [FiniteDimensional ℝ X] {f : X → ℝ} {ν : ℝ}
    (hf : StrongConvexOn univ ν f)
    (hν : 0 < ν)
    (hd : Differentiable ℝ f) :
    ∃! x, IsMinOn f univ x := by
  -- `f(y) ≥ f(0) - ‖∇f(0)‖ ‖y‖ + ν/2 ‖y‖²`, a quadratic lower bound in `‖y‖`
  have hlow (y : X) : f 0 + ‖y‖ * (ν / 2 * ‖y‖ - ‖∇ f 0‖) ≤ f y := by
    have h := hf.add_inner_gradient_add_le (mem_univ 0) (hd 0) (mem_univ y)
    rw [sub_zero] at h
    nlinarith [neg_le_of_abs_le (abs_real_inner_le_norm (∇ f 0) y)]
  have hlim : Filter.Tendsto f (Filter.cocompact X) Filter.atTop := by
    refine Filter.tendsto_atTop_mono hlow (Filter.tendsto_atTop_add_const_left _ _ ?_)
    refine tendsto_norm_cocompact_atTop.atTop_mul_atTop₀ ?_
    exact Filter.tendsto_atTop_add_const_right _ _
      (tendsto_norm_cocompact_atTop.const_mul_atTop (by positivity))
  obtain ⟨x, hx⟩ := hd.continuous.exists_forall_le hlim
  exact ⟨x, fun y _ => hx y, fun y hy => (hf.strictConvexOn hν).eq_of_isMinOn hy
    (fun z _ => hx z) (mem_univ y) (mem_univ x)⟩

/-- **First-order optimality for convex functions**: if `f` is convex on `C` and differentiable
at an interior point `x` of `C`, then `x` minimizes `f` on `C` if and only if `∇f(x) = 0`. -/
@[blueprint "thm:convexOn-isMinOn-iff-gradient-eq-zero"
  (title := "First-order optimality for convex functions")
  (statement := /-- Let $f$ be convex on a convex subset $C$ of a real Hilbert space and
    differentiable at an interior point $x$ of $C$.  Then $x$ minimizes $f$ on $C$ if and only if
    $\nabla f(x) = 0$. -/)
  (proof := /-- If $x$ minimizes $f$ on $C$, it is a local minimizer of $f$, since $C$ is a
    neighborhood of $x$, and the derivative of $f$ vanishes at a local minimizer.  Conversely, if
    $\nabla f(x) = 0$, the first-order inequality of a convex function gives
    $f(x) = f(x) + \langle \nabla f(x), y - x \rangle \le f(y)$ for every $y \in C$. -/)]
theorem ConvexOn.isMinOn_iff_gradient_eq_zero {f : X → ℝ} {C : Set X} {x : X}
    (hf : ConvexOn ℝ C f)
    (hx : x ∈ interior C)
    (hd : DifferentiableAt ℝ f x) :
    IsMinOn f C x ↔ ∇ f x = 0 := by
  refine ⟨fun hmin => ?_, fun h y hy => ?_⟩
  · -- A minimizer on a neighborhood of `x` is a local minimizer.
    simp [gradient, IsLocalMin.fderiv_eq_zero (hmin.isLocalMin (mem_interior_iff_mem_nhds.1 hx))]
  · simpa [h] using hf.add_inner_gradient_le (interior_subset hx) hd hy

/-- **Saddle points of convex–concave functions are the stationary points**: if `x ↦ L(x, λ⋆)`
is convex and differentiable at `x⋆` and `λ ↦ L(x⋆, λ)` is concave and differentiable at `λ⋆`,
then `(x⋆, λ⋆)` is a saddle point of `L`, `L(x⋆, λ) ≤ L(x⋆, λ⋆) ≤ L(x, λ⋆)` for all `x, λ`, if and
only if both partial gradients vanish there. -/
@[blueprint "thm:isSaddlePointOn-univ-iff-gradient-eq-zero"
  (title := "Saddle points of convex--concave functions")
  (statement := /-- Let $X$, $Y$ be real Hilbert spaces and $L : X \times Y \to \mathbb{R}$, and
    let $(x^\star, \lambda^\star) \in X \times Y$.  Assume $x \mapsto L(x, \lambda^\star)$ is
    convex and differentiable at $x^\star$, and $\lambda \mapsto L(x^\star, \lambda)$ is concave
    and differentiable at $\lambda^\star$.  Then $(x^\star, \lambda^\star)$ is a saddle point
    of $L$,
    \[ L(x^\star, \lambda) \le L(x^\star, \lambda^\star) \le L(x, \lambda^\star)
      \qquad \text{for all } x \in X,\ \lambda \in Y, \]
    if and only if $\nabla_x L(x^\star, \lambda^\star) = 0$ and
    $\nabla_\lambda L(x^\star, \lambda^\star) = 0$. -/)
  (proof := /-- $(x^\star, \lambda^\star)$ is a saddle point if and only if $x^\star$ minimizes
    $L(\cdot, \lambda^\star)$ and $\lambda^\star$ maximizes $L(x^\star, \cdot)$: take
    $x = x^\star$, respectively $\lambda = \lambda^\star$, in the saddle inequality, and chain
    the two inequalities for the converse.  By
    \cref{thm:convexOn-isMinOn-iff-gradient-eq-zero} with $C = X$, the first holds if and only
    if $\nabla_x L(x^\star, \lambda^\star) = 0$; applied to the convex function
    $-L(x^\star, \cdot)$, the second holds if and only if
    $\nabla_\lambda L(x^\star, \lambda^\star) = 0$. -/)]
theorem isSaddlePointOn_univ_iff_gradient_eq_zero {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] {L : X → Y → ℝ} {xstar : X} {lamstar : Y}
    (hconv : ConvexOn ℝ univ fun x => L x lamstar)
    (hconc : ConcaveOn ℝ univ (L xstar))
    (hdx : DifferentiableAt ℝ (fun x => L x lamstar) xstar)
    (hdlam : DifferentiableAt ℝ (L xstar) lamstar) :
    IsSaddlePointOn univ univ L xstar lamstar ↔
      ∇ (fun x => L x lamstar) xstar = 0 ∧ ∇ (L xstar) lamstar = 0 := by
  -- `lamstar` maximizes `L xstar` iff it minimizes the convex function `-L xstar`.
  have hmax : IsMaxOn (L xstar) univ lamstar ↔ ∇ (L xstar) lamstar = 0 := by
    have h := hconc.neg.isMinOn_iff_gradient_eq_zero (by simp) hdlam.neg
    rw [show ∇ (-L xstar) lamstar = -∇ (L xstar) lamstar by simp [gradient, Pi.neg_def],
      neg_eq_zero] at h
    exact ⟨fun hm => h.1 hm.neg, fun h0 => by simpa using (h.2 h0).neg⟩
  rw [← hconv.isMinOn_iff_gradient_eq_zero (by simp) hdx, ← hmax]
  refine ⟨fun h => ⟨fun x _ => h x trivial lamstar trivial,
    fun y _ => h xstar trivial y trivial⟩, fun ⟨hmin, hmax⟩ x _ y _ => ?_⟩
  exact (hmax (mem_univ y)).trans (hmin (mem_univ x))

end FirstOrder

/-! ### Monotonicity and the Fermat rule -/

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
