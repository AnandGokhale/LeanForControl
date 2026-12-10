/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Order.SaddlePoint
public import Mathlib.Analysis.Convex.Integral
public import Architect
import ControlLib.Analysis.FrechetDerivative
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.EReal.BigOperators
import Mathlib.Topology.Instances.EReal.Lemmas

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
* `strongConvexOn_iff_add_inner_gradient_add_le`,
  `strongConvexOn_iff_mul_norm_sub_sq_le_inner_gradient_sub` — the converses: each first-order
  condition characterizes strong convexity (any real `ν`);
* `strictConvexOn_iff_inner_gradient_sub_pos` — strict convexity is strict monotonicity of the
  gradient;
* `StrongConvexOn.existsUnique_isMinOn` — in finite dimension, a differentiable `ν`-strongly
  convex function with `ν > 0` has exactly one minimizer;
  `StrongConvexOn.existsUnique_isMinOn_of_isClosed` — the same on a nonempty closed convex set;
* `StrongConvexOn.tendsto_cobounded_atTop` — a strongly convex function is coercive;
* `ConvexOn.isMinOn_iff_gradient_eq_zero` — at an interior point, a differentiable convex
  function is minimal if and only if its gradient vanishes;
* `isSaddlePointOn_univ_iff_gradient_eq_zero` — a differentiable convex–concave function has a
  saddle point exactly where both partial gradients vanish.

Second-order conditions, with the Hessian `fderiv ℝ (∇ f) x`:

* `strongConvexOn_iff_mul_norm_sq_le_inner_fderiv_gradient` — on an open convex set, `f` is
  `ν`-strongly convex iff `ν ‖u‖² ≤ ⟪D∇f(x) u, u⟫`;
* `strictConvexOn_of_inner_fderiv_gradient_pos` — a positive definite Hessian gives strict
  convexity.

Subgradients:

* `mem_effectiveDomain_of_mem_subdifferential` — a proper function has no subgradients off its
  effective domain.
* `inner_sub_sub_nonneg_of_mem_subdifferential` — the subdifferential is monotone;
  `inner_sub_sub_pos_of_mem_subdifferential` — strictly, for a strictly convex function.
* `neg_gradient_mem_subdifferential_of_isLocalMin`, `neg_gradient_mem_subdifferential_of_isMinOn`,
  `isMinOn_add_iff_neg_gradient_mem_subdifferential` — the composite Fermat rule: necessity at
  local and at global minimizers, and the characterisation for convex `E`.

Jensen's inequality:

* `IsClosedConvexProper.map_integral_le` — for a closed convex proper `R` and a probability
  measure, `R (∫ z) ≤ ∫ R ∘ z` when `z` takes values in the effective domain.
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace Gradient

section Proper

variable {X : Type*}

/-- The *effective domain* of `R : X → EReal`: the points where `R < ⊤`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 8.4.1. -/
@[blueprint "ctds:sec:composite-optimization:effective-domain"
  (title := "Effective domain")
  (statement := /-- The \emph{effective domain} of $R : X \to [-\infty, +\infty]$ is
    \[ \operatorname{dom} R = \{ z \in X : R(z) < +\infty \}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~8.4.1. -/)]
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
`⊥`.  For a function with values in `ℝ ∪ {+∞}` the second condition is automatic, and properness
is finiteness at some point.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Figure 8.5. -/
@[blueprint "ctds:fig:lower-semicontinuity:proper"
  (title := "Proper function")
  (statement := /-- A function $R : X \to [-\infty, +\infty]$ is \emph{proper} if its effective
    domain (\cref{ctds:sec:composite-optimization:effective-domain}) is nonempty and
    $R(z) > -\infty$ for every $z$.  For $R : X \to \mathbb{R} \cup \{+\infty\}$ this says that
    $R$ is finite at some point.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Figure~8.5. -/)]
structure IsProper (R : X → EReal) : Prop where
  nonempty : (effectiveDomain R).Nonempty
  bot_lt : ∀ x, ⊥ < R x

/-- On its effective domain a proper function is real. -/
theorem IsProper.coe_toReal {R : X → EReal} (hR : IsProper R) {x : X}
    (hx : x ∈ effectiveDomain R) : ((R x).toReal : EReal) = R x :=
  EReal.coe_toReal hx.ne (hR.bot_lt x).ne'

/-- A minimizer of `E + R`, with `E` real and `R` proper, lies in the effective domain of `R`:
its value is below the finite value at a point of the domain. -/
@[blueprint "lem:mem-effectiveDomain-of-isMinOn"
  (title := "Minimizers lie in the effective domain")
  (latexEnv := "lemma")
  (statement := /-- Let $E : X \to \mathbb{R}$ and let $R : X \to [-\infty, +\infty]$ be proper
    (\cref{ctds:fig:lower-semicontinuity:proper}).  If $x$ minimizes $E + R$ on $X$, then
    $x \in \operatorname{dom} R$ (\cref{ctds:sec:composite-optimization:effective-domain}). -/)
  (proof := /-- At a point $w \in \operatorname{dom} R$ the value $E(w) + R(w)$ is finite.  If
    $R(x) = +\infty$, then $E(x) + R(x) = +\infty > E(w) + R(w)$, and $x$ is not a
    minimizer. -/)]
theorem mem_effectiveDomain_of_isMinOn {E : X → ℝ} {R : X → EReal} {x : X} (hR : IsProper R)
    (hmin : IsMinOn (fun y => (E y : EReal) + R y) univ x) : x ∈ effectiveDomain R := by
  obtain ⟨w, hw⟩ := hR.nonempty
  by_contra hx
  have h : (E x : EReal) + R x ≤ E w + R w := hmin (mem_univ w)
  rw [notMem_effectiveDomain_iff.1 hx, EReal.coe_add_top] at h
  exact not_le.2 (EReal.add_lt_top (EReal.coe_ne_top _) hw.ne) h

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

/-- `R : X → EReal` is *convex*: its epigraph `{(x, t) | R x ≤ t}` is convex.  For a proper `R`
this is the convexity inequality for `R.toReal` on the effective domain
(`IsConvex.convexOn_toReal`).

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 8.4.1. -/
@[blueprint "ctds:sec:composite-optimization:convex"
  (title := "Convex extended-real function")
  (statement := /-- A function $R : X \to [-\infty, +\infty]$ on a real vector space is
    \emph{convex} if its epigraph $\{ (x, t) \in X \times \mathbb{R} : R(x) \le t \}$ is convex.
    For a proper $R$ (\cref{ctds:fig:lower-semicontinuity:proper}) this is the convexity
    inequality $R(\theta x + (1 - \theta) y) \le \theta R(x) + (1 - \theta) R(y)$ for
    $x, y \in \operatorname{dom} R$ and $\theta \in [0, 1]$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~8.4.1. -/)]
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
(closedness of a proper function is lower semicontinuity).

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 8.4.1. -/
@[blueprint "ctds:sec:composite-optimization:closed-convex-proper"
  (title := "Proper, lower semicontinuous, convex function")
  (statement := /-- A function $R : X \to [-\infty, +\infty]$ on a real topological vector
    space is \emph{closed, convex and proper} if it is proper
    (\cref{ctds:fig:lower-semicontinuity:proper}), convex
    (\cref{ctds:sec:composite-optimization:convex}) and lower semicontinuous:
    $R(x) \le \liminf R(x_k)$ whenever $x_k \to x$.  Lower semicontinuity is closedness of the
    epigraph.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~8.4.1. -/)]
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

/-- A lower semicontinuous convex real function, viewed as an extended-real function, is closed,
convex and proper. -/
@[blueprint "lem:convexOn-isClosedConvexProper"
  (title := "Lower semicontinuous convex functions are closed, convex and proper")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real topological vector space and $f : X \to \mathbb{R}$ convex
    and lower semicontinuous.  Then $f$, as a function $X \to \mathbb{R} \cup \{+\infty\}$, is
    proper, lower semicontinuous and convex
    (\cref{ctds:sec:composite-optimization:closed-convex-proper}). -/)
  (proof := /-- It is finite everywhere, so proper; it stays lower semicontinuous, the inclusion
    of $\mathbb{R}$ into the extended reals being continuous and monotone; and its epigraph is the
    epigraph of a convex function, which is convex. -/)]
theorem ConvexOn.isClosedConvexProper {f : X → ℝ}
    (hf : ConvexOn ℝ univ f)
    (hc : LowerSemicontinuous f) :
    IsClosedConvexProper fun x => (f x : EReal) where
  isProper := ⟨⟨0, EReal.coe_lt_top _⟩, fun _ => EReal.bot_lt_coe _⟩
  isConvex := by simpa [IsConvex] using hf.convex_epigraph
  lowerSemicontinuous :=
    continuous_coe_real_ereal.comp_lowerSemicontinuous hc EReal.coe_strictMono.monotone

end Convex

section Separable

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] {R : ∀ i, E i → EReal}

omit [Fintype ι] in
/-- A finite sum of finite extended reals is the real sum of their real parts. -/
@[blueprint "lem:eReal-sum-eq-coe-sum-toReal"
  (title := "Finite sums of finite extended reals")
  (latexEnv := "lemma")
  (statement := /-- If $\varphi_j \in \mathbb{R} \cup \{\pm\infty\}$ is finite for every $j$ in a
    finite set $s$, then $\sum_{j \in s} \varphi_j$ is the real number
    $\sum_{j \in s} \varphi_j$, computed in $\mathbb{R}$. -/)
  (proof := /-- The inclusion of $\mathbb{R}$ into the extended reals is additive, and each
    finite $\varphi_j$ is the image of its real part. -/)]
theorem EReal.sum_eq_coe_sum_toReal {s : Finset ι} {φ : ι → EReal}
    (h : ∀ j ∈ s, φ j ≠ ⊤ ∧ φ j ≠ ⊥) :
    ∑ j ∈ s, φ j = ((∑ j ∈ s, (φ j).toReal : ℝ) : EReal) := by
  rw [EReal.coe_finsetSum]
  exact Finset.sum_congr rfl fun j hj => (EReal.coe_toReal (h j hj).1 (h j hj).2).symm

/-- **Separable functions are closed, convex and proper**: for closed convex proper `Rᵢ` on `Eᵢ`,
the sum `R(x) = Σᵢ Rᵢ(xᵢ)` on `Π Eᵢ` is closed, convex and proper. -/
@[blueprint "lem:isClosedConvexProper-separable"
  (title := "Separable sums of closed convex proper functions")
  (latexEnv := "lemma")
  (statement := /-- Let $E_1, \dots, E_d$ be real normed spaces and
    $R_i : E_i \to \mathbb{R} \cup \{+\infty\}$ proper, lower semicontinuous and convex.  Then
    $R(x) = \sum_i R_i(x_i)$ on $E_1 \times \dots \times E_d$ with the Euclidean product norm is
    proper, lower semicontinuous and convex
    (\cref{ctds:sec:composite-optimization:closed-convex-proper}). -/)
  (proof := /-- No term of the sum is $-\infty$, so the sum is never $-\infty$, and it is finite
    at the point whose blocks lie in the domains of the $R_i$
    (\cref{lem:eReal-sum-eq-coe-sum-toReal}).  A sum of lower semicontinuous
    functions none of which takes the value $-\infty$ is lower semicontinuous.  For convexity,
    let $R(x) \le s$ and $R(y) \le t$; then every $R_i(x_i)$ and $R_i(y_i)$ is finite, and
    convexity of each $R_i$ gives
    $R(a x + b y) \le \sum_i \bigl(a R_i(x_i) + b R_i(y_i)\bigr) = a R(x) + b R(y)
    \le a s + b t$. -/)]
theorem isClosedConvexProper_separable (hR : ∀ i, IsClosedConvexProper (R i)) :
    IsClosedConvexProper fun x : PiLp 2 E => ∑ j, R j (x j) := by
  have hbot : ∀ (s : Finset ι) (x : PiLp 2 E), ∑ j ∈ s, R j (x j) ≠ ⊥ := fun s x =>
    Finset.sum_induction _ (· ≠ ⊥) (fun _ _ ha hb => EReal.add_ne_bot_iff.2 ⟨ha, hb⟩)
      EReal.zero_ne_bot fun j _ => ((hR j).isProper.bot_lt _).ne'
  -- below a real number, every term of the sum is finite
  have hfin : ∀ (x : PiLp 2 E) (r : ℝ), ∑ j, R j (x j) ≤ r → ∀ j, R j (x j) ≠ ⊤ ∧ R j (x j) ≠ ⊥ :=
    fun x r hx j => by
      refine ⟨fun htop => ?_, ((hR j).isProper.bot_lt _).ne'⟩
      classical
      rw [Fintype.sum_eq_add_sum_compl j, htop, EReal.top_add_of_ne_bot (hbot _ x)] at hx
      exact EReal.coe_ne_top r (top_le_iff.1 hx)
  refine ⟨⟨⟨WithLp.toLp 2 fun j => (hR j).isProper.nonempty.choose, ?_⟩,
    fun x => (hbot _ x).bot_lt⟩, ?_, ?_⟩
  · change ∑ j, R j ((hR j).isProper.nonempty.choose) < ⊤
    rw [EReal.sum_eq_coe_sum_toReal fun j _ =>
      ⟨(hR j).isProper.nonempty.choose_spec.ne, ((hR j).isProper.bot_lt _).ne'⟩]
    exact EReal.coe_lt_top _
  · rintro ⟨x, s⟩ hx ⟨y, t⟩ hy a b ha hb hab
    change ∑ j, R j (x j) ≤ (s : EReal) at hx
    change ∑ j, R j (y j) ≤ (t : EReal) at hy
    change ∑ j, R j ((a • x + b • y) j) ≤ ((a * s + b * t : ℝ) : EReal)
    simp only [PiLp.add_apply, PiLp.smul_apply]
    have hx' := hfin x s hx
    have hy' := hfin y t hy
    rw [EReal.sum_eq_coe_sum_toReal fun j _ => hx' j, EReal.coe_le_coe_iff] at hx
    rw [EReal.sum_eq_coe_sum_toReal fun j _ => hy' j, EReal.coe_le_coe_iff] at hy
    calc ∑ j, R j (a • x j + b • y j)
        ≤ ∑ j, ((a * (R j (x j)).toReal + b * (R j (y j)).toReal : ℝ) : EReal) :=
          Finset.sum_le_sum fun j _ => (hR j).isConvex
            (show ((x j, (R j (x j)).toReal) : E j × ℝ) ∈ {p : E j × ℝ | R j p.1 ≤ p.2} from
              (EReal.coe_toReal (hx' j).1 (hx' j).2).ge)
            (show ((y j, (R j (y j)).toReal) : E j × ℝ) ∈ {p : E j × ℝ | R j p.1 ≤ p.2} from
              (EReal.coe_toReal (hy' j).1 (hy' j).2).ge) ha hb hab
      _ ≤ ((a * s + b * t : ℝ) : EReal) := by
          rw [← EReal.coe_finsetSum, EReal.coe_le_coe_iff, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum]
          exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  · classical
    suffices ∀ s : Finset ι, LowerSemicontinuous fun x : PiLp 2 E => ∑ j ∈ s, R j (x j) from
      this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using lowerSemicontinuous_const
    | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (LowerSemicontinuous.comp (hR j).lowerSemicontinuous
        (PiLp.continuous_apply 2 E j)).add' ih
        fun x => EReal.continuousAt_add (Or.inr (hbot s x)) (Or.inl ((hR j).isProper.bot_lt _).ne')

end Separable

section StrongConvex

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A strongly convex function with a nonnegative parameter is convex. -/
@[blueprint "lem:strongConvexOn-convexOn"
  (title := "Strong convexity with a nonnegative parameter gives convexity")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real normed space, $C \subseteq X$, and $f : X \to \mathbb{R}$
    strongly convex on $C$ with parameter $m \ge 0$.  Then $f$ is convex on $C$. -/)
  (proof := /-- Strong convexity with parameter $m$ implies strong convexity with any smaller
    parameter, in particular with $0$, which is convexity. -/)]
theorem StrongConvexOn.convexOn {f : X → ℝ} {C : Set X} {m : ℝ} (hf : StrongConvexOn C m f)
    (hm : 0 ≤ m) : ConvexOn ℝ C f :=
  strongConvexOn_zero.1 (hf.mono hm)

end StrongConvex

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- If `c ‖a‖² ≤ ⟪a, b⟫`, then `c ‖a‖ ≤ ‖b‖`, by the Cauchy–Schwarz inequality. -/
@[blueprint "lem:mul-norm-le-norm-of-mul-norm-sq-le-inner"
  (title := "A norm bound from an inner product bound")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real inner product space, $a, b \in X$ and $c \in \mathbb{R}$.
    If $c \|a\|^2 \le \langle a, b \rangle$, then $c \|a\| \le \|b\|$. -/)
  (proof := /-- For $a = 0$ both sides are $0$ and $\|b\|$.  Otherwise, by the Cauchy--Schwarz
    inequality, $c \|a\|^2 \le \langle a, b \rangle \le \|a\| \|b\|$; divide by $\|a\|$. -/)]
theorem mul_norm_le_norm_of_mul_norm_sq_le_inner {a b : X} {c : ℝ}
    (h : c * ‖a‖ ^ 2 ≤ ⟪a, b⟫) :
    c * ‖a‖ ≤ ‖b‖ := by
  rcases (norm_nonneg a).eq_or_lt with h0 | ha
  · rw [← h0, mul_zero]
    exact norm_nonneg b
  -- `c ‖a‖² ≤ ⟪a, b⟫ ≤ ‖a‖ ‖b‖`, divided by `‖a‖`
  refine le_of_mul_le_mul_right ?_ ha
  calc c * ‖a‖ * ‖a‖ = c * ‖a‖ ^ 2 := by ring
    _ ≤ ‖a‖ * ‖b‖ := h.trans (real_inner_le_norm a b)
    _ = ‖b‖ * ‖a‖ := mul_comm _ _

/-- The *subdifferential* of `R : X → EReal` at `z`: the subgradients `s` with
`R z + ⟪s, y - z⟫ ≤ R y` for all `y`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 8.4.1. -/
@[blueprint "ctds:sec:composite-optimization:subdifferential"
  (title := "Subdifferential")
  (statement := /-- The \emph{subdifferential} of $R : X \to [-\infty, +\infty]$ at $z \in X$,
    on a real inner product space $X$, is the set of \emph{subgradients}
    \[ \partial R(z) = \{ s \in X : R(y) \ge R(z) + \langle s, y - z \rangle
      \text{ for every } y \in X \}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~8.4.1. -/)]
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

/-- A proper function has subgradients only on its effective domain: `∂R(z) = ∅` for
`z ∉ dom R`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 8.4.1. -/
@[blueprint "ctds:sec:composite-optimization:subdifferential-empty"
  (title := "No subgradients off the effective domain")
  (statement := /-- Let $R : X \to [-\infty, +\infty]$ be proper
    (\cref{ctds:fig:lower-semicontinuity:proper}).  If $s \in \partial R(z)$
    (\cref{ctds:sec:composite-optimization:subdifferential}), then $z \in \operatorname{dom} R$;
    that is, $\partial R(z) = \emptyset$ for $z \notin \operatorname{dom} R$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~8.4.1. -/)
  (proof := /-- Take $w \in \operatorname{dom} R$.  If $R(z) = +\infty$, the subgradient
    inequality at $w$ reads $+\infty \le R(w) < +\infty$. -/)]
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

/-- **Midpoint argument.**  If `sp` and `sq` support `f` at `p` and `q` towards their midpoint
`m`, and `f` lies strictly below the chord at `m`, then `⟪sp - sq, p - q⟫ > 0`. -/
private lemma inner_sub_sub_pos_of_midpoint {f : X → ℝ} {p q m sp sq : X}
    (hm : m = (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q)
    (hp : f p + ⟪sp, m - p⟫ ≤ f m)
    (hq : f q + ⟪sq, m - q⟫ ≤ f m)
    (hlt : f m < 1 / 2 * f p + 1 / 2 * f q) :
    0 < ⟪sp - sq, p - q⟫ := by
  subst hm
  rw [show (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q - p = -((1 / 2 : ℝ) • (p - q)) by module,
    inner_neg_right, real_inner_smul_right] at hp
  rw [show (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q - q = (1 / 2 : ℝ) • (p - q) by module,
    real_inner_smul_right] at hq
  rw [inner_sub_left]
  linarith

/-! ### First-order conditions -/

section FirstOrder

variable [CompleteSpace X]

/-- The gradient of `x ↦ c/2 ‖x‖²` is `c x`. -/
@[blueprint "lem:hasGradientAt-half-mul-norm-sq"
  (title := "Gradient of a multiple of the squared norm")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real Hilbert space and $c \in \mathbb{R}$.  The function
    $x \mapsto \frac{c}{2} \|x\|^2$ is differentiable with gradient $c x$ at every $x \in X$. -/)
  (proof := /-- The derivative of $\|x\|^2$ at $x$ is $u \mapsto 2 \langle x, u \rangle$, so that
    of $\frac{c}{2} \|x\|^2$ is $u \mapsto \langle c x, u \rangle$. -/)]
theorem hasGradientAt_half_mul_norm_sq (c : ℝ) (x : X) :
    HasGradientAt (fun y => c / 2 * ‖y‖ ^ 2) (c • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (c / 2)).congr_fderiv ?_
  ext u
  simp
  ring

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

/-- Chain rule along a line: `s ↦ f (x + s v)` has derivative `⟪∇f (x + s v), v⟫`. -/
@[blueprint "lem:hasDerivAt-comp-add-smul"
  (title := "Chain rule along a line")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real Hilbert space, $x, v \in X$, $s \in \mathbb{R}$, and
    $f : X \to \mathbb{R}$ differentiable at $x + s v$.  Then $\sigma \mapsto f(x + \sigma v)$
    has derivative $\langle \nabla f(x + s v), v \rangle$ at $s$. -/)
  (proof := /-- The line $\sigma \mapsto x + \sigma v$ has derivative $v$; compose with the
    derivative $u \mapsto \langle \nabla f(x + s v), u \rangle$ of $f$. -/)]
theorem hasDerivAt_comp_add_smul {f : X → ℝ} {x v : X} {s : ℝ}
    (hd : DifferentiableAt ℝ f (x + s • v)) :
    HasDerivAt (fun s : ℝ => f (x + s • v)) ⟪∇ f (x + s • v), v⟫ s := by
  rw [inner_gradient_left]
  have h := hd.hasFDerivAt.comp_hasDerivAt s (((hasDerivAt_id s).smul_const v).const_add x)
  simp only [one_smul] at h
  exact h

-- Port: `../predictiveCoding/Research/Foundations/Convex/Strong.lean`,
-- `strongConvexOn_iff_add_inner_add_le` (line 444), with its converse
-- `strongConvexOn_of_add_inner_add_le` (line 370); same statement with the base point written
-- first, as in `StrongConvexOn.add_inner_gradient_add_le`.  No sign condition on `ν`.
/-- **Strong convexity is the strong first-order inequality**: for `f` differentiable at every
point of the convex set `C`, `f` is `ν`-strongly convex on `C` if and only if
`f x + ⟪∇f x, y - x⟫ + ν/2 ‖y - x‖² ≤ f y` for all `x, y ∈ C`.  Any real `ν`; `ν = 0` is the
first-order characterization of convexity.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 8.1 (C1), (C3). -/
@[blueprint "ctds:lemma:convexity+Demidovich:C1-iff-C3"
  (title := "Strong convexity and the first-order inequality")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real Hilbert space, $C \subseteq X$ convex,
    $f : X \to \mathbb{R}$ differentiable at every point of $C$, and $\nu \in \mathbb{R}$.  The
    following are equivalent:
    \begin{enumerate}
    \item[(C1)] $f$ is strongly convex on $C$ with parameter $\nu$:
      $f(\theta x + (1 - \theta) y) \le \theta f(x) + (1 - \theta) f(y)
      - \tfrac{\nu}{2} \theta (1 - \theta) \|x - y\|^2$ for $x, y \in C$, $\theta \in [0, 1]$;
    \item[(C3)] $f(y) \ge f(x) + \langle \nabla f(x), y - x \rangle
      + \tfrac{\nu}{2} \|y - x\|^2$ for all $x, y \in C$.
    \end{enumerate}

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~8.1, (C1) and (C3). -/)
  (proof := /-- (C1) $\Rightarrow$ (C3) is \cref{lem:strongConvexOn-add-inner-gradient-add-le}.
    (C3) $\Rightarrow$ (C1): let $x, y \in C$, $a, b \ge 0$ with $a + b = 1$, and
    $m = a x + b y \in C$.  Then $x - m = b (x - y)$ and $y - m = -a (x - y)$, so (C3) at the
    base point $m$ gives
    $f(x) \ge f(m) + b \langle \nabla f(m), x - y \rangle + \tfrac{\nu}{2} b^2 \|x - y\|^2$ and
    $f(y) \ge f(m) - a \langle \nabla f(m), x - y \rangle + \tfrac{\nu}{2} a^2 \|x - y\|^2$.
    Multiply by $a$ and by $b$ and add: the gradient terms cancel, and $a b^2 + b a^2 = a b$
    gives $a f(x) + b f(y) \ge f(m) + \tfrac{\nu}{2} a b \|x - y\|^2$. -/)]
theorem strongConvexOn_iff_add_inner_gradient_add_le {f : X → ℝ} {C : Set X} {ν : ℝ}
    (hC : Convex ℝ C)
    (hd : ∀ x ∈ C, DifferentiableAt ℝ f x) :
    StrongConvexOn C ν f ↔
      ∀ x ∈ C, ∀ y ∈ C, f x + ⟪∇ f x, y - x⟫ + ν / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  refine ⟨fun hf x hx y hy => hf.add_inner_gradient_add_le hx (hd x hx) hy,
    fun h => ⟨hC, fun x hx y hy a b ha hb hab => ?_⟩⟩
  -- (C3) at the base point `m = a x + b y`, towards `x` and towards `y`.
  obtain rfl : a = 1 - b := by linarith
  set m := (1 - b) • x + b • y
  have hm : m ∈ C := hC hx hy ha hb hab
  have h1 := h m hm x hx
  have h2 := h m hm y hy
  rw [show x - m = b • (x - y) by module, inner_smul_right, norm_smul,
    Real.norm_of_nonneg hb] at h1
  rw [show y - m = -(1 - b) • (x - y) by module, inner_smul_right, norm_smul, norm_neg,
    Real.norm_of_nonneg ha] at h2
  simp only [smul_eq_mul]
  -- Weighted by `1 - b` and `b`, the gradient terms cancel.
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

-- Port: `../predictiveCoding/Research/Foundations/Convex/Strong.lean`,
-- `strongConvexOn_iff_inner_gradient_sub_ge` (line 453), from
-- `inner_gradient_sub_ge_of_add_inner_add_le` (line 387) and
-- `add_inner_add_le_of_inner_gradient_sub_ge` (line 400, the monotone `k` along the segment);
-- same statement.
/-- **Strong convexity is strong monotonicity of the gradient**: for `f` differentiable at every
point of the convex set `C`, `f` is `ν`-strongly convex on `C` if and only if
`ν ‖x - y‖² ≤ ⟪∇f x - ∇f y, x - y⟫` for all `x, y ∈ C`.  Any real `ν`; `ν = 0` says that `f` is
convex if and only if `∇f` is monotone.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 8.1 (C1), (C4). -/
@[blueprint "ctds:lemma:convexity+Demidovich:C1-iff-C4"
  (title := "Strong convexity and strong monotonicity of the gradient")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real Hilbert space, $C \subseteq X$ convex,
    $f : X \to \mathbb{R}$ differentiable at every point of $C$, and $\nu \in \mathbb{R}$.  Then
    $f$ is strongly convex on $C$ with parameter $\nu$ if and only if
    \[ \bigl\langle \nabla f(x) - \nabla f(y), x - y \bigr\rangle \ge \nu \|x - y\|^2
      \qquad \text{for all } x, y \in C. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~8.1, (C1) and (C4). -/)
  (proof := /-- ($\Rightarrow$) is
    \cref{thm:strongConvexOn-mul-norm-sub-sq-le-inner-gradient-sub}.  ($\Leftarrow$) By
    \cref{ctds:lemma:convexity+Demidovich:C1-iff-C3} it suffices to prove (C3).  Fix
    $x, y \in C$, set $d = y - x$ and $h(s) = f(x + s d)$ for $s \in [0, 1]$; the segment lies in
    $C$.  The chain rule gives $h'(s) = \langle \nabla f(x + s d), d \rangle$, and the hypothesis
    at the points $x + s d$ and $x$ gives $h'(s) - h'(0) \ge \nu s \|d\|^2$.  So
    $k(s) = h(s) - s\, h'(0) - \tfrac{\nu}{2} s^2 \|d\|^2$ has $k'(s) \ge 0$ on $(0, 1)$ and is
    nondecreasing on $[0, 1]$; $k(1) \ge k(0)$ is
    $f(y) \ge f(x) + \langle \nabla f(x), d \rangle + \tfrac{\nu}{2} \|d\|^2$. -/)]
theorem strongConvexOn_iff_mul_norm_sub_sq_le_inner_gradient_sub {f : X → ℝ} {C : Set X} {ν : ℝ}
    (hC : Convex ℝ C)
    (hd : ∀ x ∈ C, DifferentiableAt ℝ f x) :
    StrongConvexOn C ν f ↔ ∀ x ∈ C, ∀ y ∈ C, ν * ‖x - y‖ ^ 2 ≤ ⟪∇ f x - ∇ f y, x - y⟫ := by
  refine ⟨fun hf x hx y hy => hf.mul_norm_sub_sq_le_inner_gradient_sub (hd x hx) (hd y hy) hx hy,
    fun h => (strongConvexOn_iff_add_inner_gradient_add_le hC hd).2 fun x hx y hy => ?_⟩
  set d := y - x
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, x + t • d ∈ C := fun t ht => hC.add_smul_sub_mem hx hy ht
  -- `k t = f (x + t d) - t ⟪∇f x, d⟫ - ν/2 t² ‖d‖²` along the segment.
  set k : ℝ → ℝ := fun t ↦ f (x + t • d) - t * ⟪∇ f x, d⟫ - ν / 2 * t ^ 2 * ‖d‖ ^ 2
  have hk : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt k
      (⟪∇ f (x + t • d), d⟫ - ⟪∇ f x, d⟫ - ν * t * ‖d‖ ^ 2) t := fun t ht => by
    convert ((hasDerivAt_comp_add_smul (hd _ (hmem t ht))).sub
      ((hasDerivAt_id t).mul_const ⟪∇ f x, d⟫)).sub
      (((hasDerivAt_pow 2 t).const_mul (ν / 2)).mul_const (‖d‖ ^ 2)) using 1
    · rfl
    · ring
  -- (C4) at `x + t d` and `x` makes `k` nondecreasing.
  have hmono : MonotoneOn k (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t ht => (hk t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hk t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    have h4 := h _ (hmem t (Ioo_subset_Icc_self ht)) x hx
    rw [show x + t • d - x = t • d by abel, inner_smul_right, norm_smul,
      Real.norm_of_nonneg ht.1.le, inner_sub_left] at h4
    have : t * (ν * t * ‖d‖ ^ 2) ≤ t * (⟪∇ f (x + t • d), d⟫ - ⟪∇ f x, d⟫) := by nlinarith
    linarith [le_of_mul_le_mul_left this ht.1]
  -- `k 0 ≤ k 1` is (C3) at `x` towards `y`.
  have h01 := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  simp only [k, d, zero_smul, add_zero, zero_mul, sub_zero, one_smul, one_mul, one_pow,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_sub_cancel] at h01
  linarith

-- Port: `../predictiveCoding/Research/Foundations/Convex/Smooth.lean`,
-- `StrictConvexOn.inner_gradient_sub_pos` (line 47) for (⇒); the converse is new (mean value
-- theorem along the segment).
/-- **Strict convexity is strict monotonicity of the gradient**: for `f` differentiable at every
point of the convex set `C`, `f` is strictly convex on `C` if and only if
`⟪∇f x - ∇f y, x - y⟫ > 0` for all distinct `x, y ∈ C`. -/
@[blueprint "thm:strictConvexOn-iff-inner-gradient-sub-pos"
  (title := "Strict convexity and strict monotonicity of the gradient")
  (statement := /-- Let $X$ be a real Hilbert space, $C \subseteq X$ convex, and
    $f : X \to \mathbb{R}$ differentiable at every point of $C$.  Then $f$ is strictly convex on
    $C$ if and only if
    \[ \bigl\langle \nabla f(x) - \nabla f(y), x - y \bigr\rangle > 0
      \qquad \text{for all } x \ne y \in C. \] -/)
  (proof := /-- ($\Rightarrow$) Fix $x \ne y$ in $C$ and $\theta \in (0, 1)$.  The first-order
    inequality of the convex function $f$ (\cref{ctds:lemma:convexity+Demidovich:C1-iff-C3} at
    $\nu = 0$) at $y$, evaluated at $y + \theta (x - y)$, and strict convexity give
    $\theta \langle \nabla f(y), x - y \rangle \le f(y + \theta (x - y)) - f(y)
    < \theta (f(x) - f(y))$, so $\langle \nabla f(y), x - y \rangle < f(x) - f(y)$.  Adding the
    same inequality with $x$ and $y$ exchanged gives the claim.  ($\Leftarrow$) For $x \ne y$
    in $C$, $h(s) = f(x + s (y - x))$ has the strictly increasing derivative
    $h'(s) = \langle \nabla f(x + s (y - x)), y - x \rangle$ on $(0, 1)$: for $s < s'$ the
    hypothesis at the points $x + s' (y - x)$ and $x + s (y - x)$ gives
    $(s' - s)(h'(s') - h'(s)) > 0$.  A continuous real function with strictly increasing
    derivative on the interior of an interval is strictly convex there (by the mean value
    theorem), so $h(\theta) < (1 - \theta) h(0) + \theta h(1)$ for $\theta \in (0, 1)$, which is
    strict convexity on the segment. -/)]
theorem strictConvexOn_iff_inner_gradient_sub_pos {f : X → ℝ} {C : Set X}
    (hC : Convex ℝ C)
    (hd : ∀ x ∈ C, DifferentiableAt ℝ f x) :
    StrictConvexOn ℝ C f ↔ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 0 < ⟪∇ f x - ∇ f y, x - y⟫ := by
  refine ⟨fun hf x hx y hy hxy => ?_, fun h => ⟨hC, fun x hx y hy hxy a b ha hb hab => ?_⟩⟩
  · -- The first-order inequality at `x` and at `y`, towards the midpoint, and strict convexity
    -- at the midpoint.
    have hm : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ C := hC hx hy (by norm_num) (by norm_num)
      (by norm_num)
    have h3 := hf.2 hx hy hxy (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)
    simp only [smul_eq_mul] at h3
    exact inner_sub_sub_pos_of_midpoint rfl (hf.convexOn.add_inner_gradient_le hx (hd x hx) hm)
      (hf.convexOn.add_inner_gradient_le hy (hd y hy) hm) h3
  · -- `φ(s) = f (x + s (y - x))` has a strictly increasing derivative on `(0, 1)`.
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1, x + s • (y - x) ∈ C := fun s hs => hC.add_smul_sub_mem hx hy hs
    have hφ : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => f (x + s • (y - x))) ⟪∇ f (x + s • (y - x)), y - x⟫ s :=
      fun s hs => hasDerivAt_comp_add_smul (hd _ (hmem s hs))
    have hconv : StrictConvexOn ℝ (Icc 0 1) fun s : ℝ => f (x + s • (y - x)) := by
      refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 1)
        (fun s hs => (hφ s hs).continuousAt.continuousWithinAt) ?_
      rw [interior_Icc]
      intro s hs s' hs' hss'
      rw [(hφ s (Ioo_subset_Icc_self hs)).deriv, (hφ s' (Ioo_subset_Icc_self hs')).deriv]
      have hne : x + s' • (y - x) ≠ x + s • (y - x) := fun heq =>
        hss'.ne' (smul_left_injective ℝ (sub_ne_zero.2 hxy.symm) (add_left_cancel heq))
      have h' := h _ (hmem s' (Ioo_subset_Icc_self hs')) _ (hmem s (Ioo_subset_Icc_self hs)) hne
      rw [show x + s' • (y - x) - (x + s • (y - x)) = (s' - s) • (y - x) by module,
        inner_smul_right, inner_sub_left] at h'
      exact sub_pos.1 (pos_of_mul_pos_right h' (sub_pos.2 hss').le)
    have h' := hconv.2 (x := 0) (y := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_ne_one
      ha hb hab
    obtain rfl : a = 1 - b := by linarith
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, zero_smul, add_zero, one_smul,
      add_sub_cancel] at h'
    rwa [show (1 - b) • x + b • y = x + b • (y - x) by module]

-- Port: `../predictiveCoding/Research/Foundations/Convex/Strong.lean`,
-- `IsStronglyConvex.tendsto_cocompact` (line 254); restated for a differentiable real-valued
-- `f` and Mathlib's `StrongConvexOn`, with `‖x‖ → ∞` as the cobounded filter (any real Hilbert
-- space).  Proof: the quadratic lower bound at `0`.
/-- **A strongly convex function is coercive**: a differentiable `ν`-strongly convex function with
`ν > 0` tends to `+∞` as `‖x‖ → ∞`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 8.4 (iii). -/
@[blueprint "ctds:lemma:convex-minimizers:iii:coercive"
  (title := "A strongly convex function is coercive")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real Hilbert space and $f : X \to \mathbb{R}$ differentiable and
    strongly convex with parameter $\nu > 0$.  Then $f$ is \emph{coercive}:
    $f(x) \to +\infty$ as $\|x\| \to +\infty$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~8.4~(iii). -/)
  (proof := /-- By the strong first-order inequality
    (\cref{lem:strongConvexOn-add-inner-gradient-add-le}) at $0$ and the Cauchy--Schwarz
    inequality, $f(x) \ge f(0) + \langle \nabla f(0), x \rangle + \tfrac{\nu}{2} \|x\|^2
    \ge f(0) + \|x\| \bigl(\tfrac{\nu}{2} \|x\| - \|\nabla f(0)\|\bigr)$, which tends to
    $+\infty$ with $\|x\|$. -/)]
theorem StrongConvexOn.tendsto_cobounded_atTop {f : X → ℝ} {ν : ℝ}
    (hf : StrongConvexOn univ ν f)
    (hν : 0 < ν)
    (hd : Differentiable ℝ f) :
    Filter.Tendsto f (Bornology.cobounded X) Filter.atTop := by
  -- `f(y) ≥ f(0) + ‖y‖ (ν/2 ‖y‖ - ‖∇f(0)‖)`, a quadratic lower bound in `‖y‖`
  have hlow (y : X) : f 0 + ‖y‖ * (ν / 2 * ‖y‖ - ‖∇ f 0‖) ≤ f y := by
    have h := hf.add_inner_gradient_add_le (mem_univ 0) (hd 0) (mem_univ y)
    rw [sub_zero] at h
    nlinarith [neg_le_of_abs_le (abs_real_inner_le_norm (∇ f 0) y)]
  refine Filter.tendsto_atTop_mono hlow (Filter.tendsto_atTop_add_const_left _ _ ?_)
  refine tendsto_norm_cobounded_atTop.atTop_mul_atTop₀ ?_
  exact Filter.tendsto_atTop_add_const_right _ _
    (tendsto_norm_cobounded_atTop.const_mul_atTop (by positivity))

omit [CompleteSpace X] in
-- Port: `../predictiveCoding/Research/Foundations/Convex/Strong.lean`,
-- `IsStronglyConvex.existsUnique_isMin` (line 306, for `R : X → EReal`, which covers a closed
-- convex set through its indicator); restated for a real-valued `f` strongly convex on a closed
-- convex set `C`, differentiable on `C`.  Proof: the quadratic lower bound at `x₀` makes the
-- sublevel set `C ∩ {f ≤ f x₀}` compact.
/-- **A strongly convex function has exactly one minimizer on a closed convex set**: on a
finite-dimensional real inner product space, if `f` is `ν`-strongly convex on the nonempty closed
set `C`, with `ν > 0`, and differentiable at every point of `C`, then exactly one point of `C`
minimizes `f` on `C`. -/
@[blueprint "thm:strongConvexOn-existsUnique-isMinOn-of-isClosed"
  (title := "Unique minimizer of a strongly convex function on a closed convex set")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space, $C \subseteq X$
    nonempty, closed and convex, and $f : X \to \mathbb{R}$ strongly convex on $C$ with parameter
    $\nu > 0$ and differentiable at every point of $C$.  Then exactly one $x^\star \in C$
    satisfies $f(x^\star) \le f(x)$ for all $x \in C$. -/)
  (proof := /-- Fix $x_0 \in C$.  The strong first-order inequality
    (\cref{lem:strongConvexOn-add-inner-gradient-add-le}) at $x_0$ and Cauchy--Schwarz give
    $f(x) \ge f(x_0) + \|x - x_0\| \bigl(\tfrac{\nu}{2} \|x - x_0\| - \|\nabla f(x_0)\|\bigr)$
    for $x \in C$, so $K = \{x \in C : f(x) \le f(x_0)\}$ is bounded.  It is closed, since $f$ is
    continuous on the closed set $C$, hence compact, and nonempty.  The continuous $f$ attains
    its minimum on $K$, which is its minimum on $C$.  A strongly convex function with $\nu > 0$
    is strictly convex, and a strictly convex function has at most one minimizer on $C$. -/)]
theorem StrongConvexOn.existsUnique_isMinOn_of_isClosed [FiniteDimensional ℝ X] {f : X → ℝ}
    {C : Set X} {ν : ℝ}
    (hf : StrongConvexOn C ν f)
    (hν : 0 < ν)
    (hC : IsClosed C)
    (hne : C.Nonempty)
    (hd : ∀ x ∈ C, DifferentiableAt ℝ f x) :
    ∃! x, x ∈ C ∧ IsMinOn f C x := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hcont : ContinuousOn f C := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  -- The sublevel set `K = {x ∈ C | f x ≤ f x₀}` lies in a ball around `x₀`, so is compact.
  set K := C ∩ f ⁻¹' Iic (f x₀)
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded
      (hcont.preimage_isClosed_of_isClosed hC isClosed_Iic)
      (Metric.isBounded_closedBall (x := x₀) (r := 2 * ‖∇ f x₀‖ / ν) |>.subset ?_)
    rintro y ⟨hy, hfy⟩
    have h := hf.add_inner_gradient_add_le hx₀ (hd x₀ hx₀) hy
    rw [Metric.mem_closedBall, dist_eq_norm, le_div_iff₀ hν]
    nlinarith [neg_le_of_abs_le (abs_real_inner_le_norm (∇ f x₀) (y - x₀)), norm_nonneg (y - x₀),
      norm_nonneg (∇ f x₀), mem_Iic.1 hfy]
  obtain ⟨x, hxK, hx⟩ := hK.exists_isMinOn ⟨x₀, hx₀, le_refl (f x₀)⟩ (hcont.mono inter_subset_left)
  have hmin : IsMinOn f C x := fun y hy => by
    by_cases hfy : f y ≤ f x₀
    · exact hx ⟨hy, hfy⟩
    · exact (hx ⟨hx₀, le_refl (f x₀)⟩).trans (not_le.1 hfy).le
  exact ⟨x, ⟨hxK.1, hmin⟩, fun y hy => (hf.strictConvexOn hν).eq_of_isMinOn hy.2 hmin hy.1
    hxK.1⟩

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
  (proof := /-- The case $C = X$ of
    \cref{thm:strongConvexOn-existsUnique-isMinOn-of-isClosed}. -/)]
theorem StrongConvexOn.existsUnique_isMinOn [FiniteDimensional ℝ X] {f : X → ℝ} {ν : ℝ}
    (hf : StrongConvexOn univ ν f)
    (hν : 0 < ν)
    (hd : Differentiable ℝ f) :
    ∃! x, IsMinOn f univ x := by
  -- the closed convex set `C = X`
  simpa using hf.existsUnique_isMinOn_of_isClosed hν isClosed_univ univ_nonempty fun x _ => hd x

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
    rw [gradient_neg, neg_eq_zero] at h
    exact ⟨fun hm => h.1 hm.neg, fun h0 => by simpa using (h.2 h0).neg⟩
  rw [← hconv.isMinOn_iff_gradient_eq_zero (by simp) hdx, ← hmax]
  refine ⟨fun h => ⟨fun x _ => h x trivial lamstar trivial,
    fun y _ => h xstar trivial y trivial⟩, fun ⟨hmin, hmax⟩ x _ y _ => ?_⟩
  exact (hmax (mem_univ y)).trans (hmin (mem_univ x))

end FirstOrder

/-! ### Second-order conditions

The Hessian of `f` at `x` is the derivative `fderiv ℝ (∇ f) x` of the gradient, and curvature
bounds are written through its quadratic form, `ν ‖u‖² ≤ ⟪fderiv ℝ (∇ f) x u, u⟫`. -/

section SecondOrder

variable [CompleteSpace X]

/-- Along a line, `s ↦ ⟪∇f (x + s v), v⟫` has derivative `⟪D∇f (x + s v) v, v⟫`. -/
private theorem hasDerivAt_inner_gradient_add_smul {f : X → ℝ} {x v : X} {s : ℝ}
    (hd2 : DifferentiableAt ℝ (∇ f) (x + s • v)) :
    HasDerivAt (fun s : ℝ => ⟪∇ f (x + s • v), v⟫) ⟪fderiv ℝ (∇ f) (x + s • v) v, v⟫ s := by
  have h := (hd2.hasFDerivAt.comp_hasDerivAt s
    (((hasDerivAt_id s).smul_const v).const_add x)).inner ℝ (hasDerivAt_const s v)
  simp only [one_smul, inner_zero_right, zero_add] at h
  exact h

/-- **The Hessian of a strongly convex function at a point**: if `f` is `ν`-strongly convex and
differentiable on a neighborhood `C` of `x`, and `∇f` is differentiable at `x`, then
`ν ‖u‖² ≤ ⟪D∇f(x) u, u⟫` for every direction `u`. -/
@[blueprint "lem:strongConvexOn-mul-norm-sq-le-inner-fderiv-gradient"
  (title := "Hessian lower bound at a point")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real Hilbert space, $C \subseteq X$ a neighborhood of $x$, and
    $f : X \to \mathbb{R}$ strongly convex on $C$ with parameter $\nu \in \mathbb{R}$ and
    differentiable at every point of $C$, with $\nabla f$ differentiable at $x$.  Then
    \[ \bigl\langle \nabla^2 f(x)\, u, u \bigr\rangle \ge \nu \|u\|^2
      \qquad \text{for all } u \in X, \]
    where $\nabla^2 f(x) = D(\nabla f)(x)$. -/)
  (proof := /-- Let $u \in X$.  For small $t > 0$, $x + t u \in C$, and strong monotonicity of
    the gradient (\cref{thm:strongConvexOn-mul-norm-sub-sq-le-inner-gradient-sub}) at $x + t u$
    and $x$, divided by $t^2$, gives
    $\langle (\nabla f(x + t u) - \nabla f(x))/t, u \rangle \ge \nu \|u\|^2$.  As $t \to 0^{+}$
    the left side tends to $\langle \nabla^2 f(x) u, u \rangle$. -/)]
theorem StrongConvexOn.mul_norm_sq_le_inner_fderiv_gradient {f : X → ℝ} {C : Set X} {ν : ℝ}
    {x : X}
    (hf : StrongConvexOn C ν f)
    (hd : ∀ y ∈ C, DifferentiableAt ℝ f y)
    (hx : C ∈ nhds x)
    (hd2 : DifferentiableAt ℝ (∇ f) x)
    (u : X) :
    ν * ‖u‖ ^ 2 ≤ ⟪fderiv ℝ (∇ f) x u, u⟫ := by
  -- The difference quotients `⟪(∇f (x + t u) - ∇f x)/t, u⟫` tend to `⟪D∇f(x) u, u⟫`.
  have hlim := (hd2.hasFDerivAt.hasLineDerivAt u).tendsto_slope_zero_right.inner
    (𝕜 := ℝ) (tendsto_const_nhds (x := u))
  refine ge_of_tendsto hlim ?_
  have hnear : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), x + t • u ∈ C := by
    refine nhdsWithin_le_nhds ((Continuous.continuousAt (by fun_prop)).preimage_mem_nhds ?_)
    simpa using hx
  filter_upwards [hnear, self_mem_nhdsWithin] with t ht ht0
  -- Strong monotonicity at `x + t u` and `x`, divided by `t²`.
  have h4 := hf.mul_norm_sub_sq_le_inner_gradient_sub (hd _ ht) (hd x (mem_of_mem_nhds hx)) ht
    (mem_of_mem_nhds hx)
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt ht0), inner_smul_right] at h4
  rw [real_inner_smul_left, le_inv_mul_iff₀ ht0]
  exact le_of_mul_le_mul_left (by linarith) ht0

-- Port: `../predictiveCoding/Research/Foundations/SecondOrder.lean`,
-- `strongConvexOn_of_le_minEigenvalueOnSubspace_hessian` (line 248) for (⇐) and
-- `minEigenvalueOnSubspace_hessian_nonneg` (line 290, `ν = 0` on `X`) for (⇒); restated without
-- PC's `hessian` and `minEigenvalueOnSubspace` (the quadratic form `⟪fderiv ℝ (∇ f) x u, u⟫`),
-- for `∇f` differentiable on the open convex `C` (PC: `C²`).  (⇐) needs no average Hessian: the
-- mean value theorem for `s ↦ ⟪∇f (y + s (x - y)), x - y⟫` gives (C4).
/-- **Strong convexity from the Hessian**: on an open convex set `C` where `f` and `∇f` are
differentiable, `f` is `ν`-strongly convex if and only if `ν ‖u‖² ≤ ⟪D∇f(x) u, u⟫` for every
`x ∈ C` and every direction `u`.  Any real `ν`; `ν = 0` says that `f` is convex if and only if its
Hessian is positive semidefinite.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 8.1 (C1), (C5). -/
@[blueprint "ctds:lemma:convexity+Demidovich:C1-iff-C5"
  (title := "Strong convexity and the Hessian")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real Hilbert space, $C \subseteq X$ open and convex, and
    $f : X \to \mathbb{R}$ such that $f$ and $\nabla f$ are differentiable at every point of $C$;
    write $\nabla^2 f(x) = D(\nabla f)(x)$.  For $\nu \in \mathbb{R}$, $f$ is strongly convex on
    $C$ with parameter $\nu$ if and only if
    \[ \bigl\langle \nabla^2 f(x)\, u, u \bigr\rangle \ge \nu \|u\|^2
      \qquad \text{for all } x \in C,\ u \in X, \]
    that is, $\nabla^2 f(x) \succeq \nu I$ on $C$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~8.1, (C1) and (C5). -/)
  (proof := /-- ($\Rightarrow$) As $C$ is open, it is a neighborhood of each of its points, and
    \cref{lem:strongConvexOn-mul-norm-sq-le-inner-fderiv-gradient} applies.  ($\Leftarrow$) By
    \cref{ctds:lemma:convexity+Demidovich:C1-iff-C4}, strong convexity is the strong
    monotonicity $\langle \nabla f(x) - \nabla f(y), x - y \rangle \ge \nu \|x - y\|^2$ on $C$.
    For $x, y \in C$ the function $\varphi(s) = \langle \nabla f(y + s (x - y)), x - y \rangle$ is
    differentiable on $[0, 1]$, the segment lying in $C$, with
    $\varphi'(s) = \langle \nabla^2 f(y + s (x - y)) (x - y), x - y \rangle \ge \nu \|x - y\|^2$.
    The mean value theorem gives $\varphi(1) - \varphi(0) \ge \nu \|x - y\|^2$, which is strong
    monotonicity. -/)]
theorem strongConvexOn_iff_mul_norm_sq_le_inner_fderiv_gradient {f : X → ℝ} {C : Set X} {ν : ℝ}
    (hCo : IsOpen C)
    (hC : Convex ℝ C)
    (hd : ∀ x ∈ C, DifferentiableAt ℝ f x)
    (hd2 : ∀ x ∈ C, DifferentiableAt ℝ (∇ f) x) :
    StrongConvexOn C ν f ↔ ∀ x ∈ C, ∀ u, ν * ‖u‖ ^ 2 ≤ ⟪fderiv ℝ (∇ f) x u, u⟫ := by
  refine ⟨fun hf x hx u =>
    hf.mul_norm_sq_le_inner_fderiv_gradient hd (hCo.mem_nhds hx) (hd2 x hx) u, fun h => ?_⟩
  rw [strongConvexOn_iff_mul_norm_sub_sq_le_inner_gradient_sub hC hd]
  refine fun x hx y hy => ?_
  -- `φ(s) = ⟪∇f (y + s (x - y)), x - y⟫ - s ν ‖x - y‖²` is nondecreasing on `[0, 1]`.
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, y + s • (x - y) ∈ C := fun s hs => hC.add_smul_sub_mem hy hx hs
  have hφ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt
      (fun s : ℝ => ⟪∇ f (y + s • (x - y)), x - y⟫ - s * (ν * ‖x - y‖ ^ 2))
      (⟪fderiv ℝ (∇ f) (y + s • (x - y)) (x - y), x - y⟫ - ν * ‖x - y‖ ^ 2) s := fun s hs => by
    have h' := (hasDerivAt_inner_gradient_add_smul (hd2 _ (hmem s hs))).sub
      ((hasDerivAt_id s).mul_const (ν * ‖x - y‖ ^ 2))
    rw [one_mul] at h'
    exact h'
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    (fun s hs => (hφ s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hφ s (interior_subset hs)).hasDerivWithinAt)
    (fun s hs => sub_nonneg.2 (h _ (hmem s (interior_subset hs)) _))
  have h01 := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  simp only [zero_smul, add_zero, zero_mul, sub_zero, one_smul, one_mul,
    add_sub_cancel] at h01
  rw [inner_sub_left]
  linarith

-- Port: `../predictiveCoding/Research/Foundations/SecondOrder.lean`,
-- `strictConvexOn_of_pos_minEigenvalueOnSubspace_hessian` (line 269); restated with the quadratic
-- form, on a convex `C` (openness unused).  The proof is simpler than PC's (which passes through a
-- uniform bound on each compact segment): strict monotonicity of `∇f` by the mean value theorem,
-- then `strictConvexOn_iff_inner_gradient_sub_pos`.
/-- **A positive definite Hessian gives strict convexity**: if `f` and `∇f` are differentiable at
every point of the convex set `C` and `⟪D∇f(x) u, u⟫ > 0` for every `x ∈ C` and `u ≠ 0`, then `f`
is strictly convex on `C`.  The converse fails: `x ↦ x⁴` is strictly convex with second
derivative `0` at `0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 8.2. -/
@[blueprint "ctds:lemma:convexity+Demidovich:positive-definite"
  (title := "A positive definite Hessian gives strict convexity")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real Hilbert space, $C \subseteq X$ convex, and
    $f : X \to \mathbb{R}$ such that $f$ and $\nabla f$ are differentiable at every point of $C$.
    If $\nabla^2 f(x) = D(\nabla f)(x) \succ 0$ for every $x \in C$, that is,
    $\langle \nabla^2 f(x)\, u, u \rangle > 0$ for all $x \in C$ and $u \ne 0$, then $f$ is
    strictly convex on $C$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~8.2. -/)
  (proof := /-- By \cref{thm:strictConvexOn-iff-inner-gradient-sub-pos} it suffices that
    $\langle \nabla f(x) - \nabla f(y), x - y \rangle > 0$ for $x \ne y$ in $C$.  The function
    $\varphi(s) = \langle \nabla f(y + s (x - y)), x - y \rangle$ is differentiable on $[0, 1]$,
    the segment lying in $C$, with
    $\varphi'(s) = \langle \nabla^2 f(y + s (x - y)) (x - y), x - y \rangle > 0$.  So $\varphi$
    is strictly increasing, and $\varphi(1) > \varphi(0)$ is the claim. -/)]
theorem strictConvexOn_of_inner_fderiv_gradient_pos {f : X → ℝ} {C : Set X}
    (hC : Convex ℝ C)
    (hd : ∀ x ∈ C, DifferentiableAt ℝ f x)
    (hd2 : ∀ x ∈ C, DifferentiableAt ℝ (∇ f) x)
    (hpos : ∀ x ∈ C, ∀ u, u ≠ 0 → 0 < ⟪fderiv ℝ (∇ f) x u, u⟫) :
    StrictConvexOn ℝ C f := by
  refine (strictConvexOn_iff_inner_gradient_sub_pos hC hd).2 fun x hx y hy hxy => ?_
  -- `φ(s) = ⟪∇f (y + s (x - y)), x - y⟫` is strictly increasing on `[0, 1]`.
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, y + s • (x - y) ∈ C := fun s hs => hC.add_smul_sub_mem hy hx hs
  have hφ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => ⟪∇ f (y + s • (x - y)), x - y⟫)
      ⟪fderiv ℝ (∇ f) (y + s • (x - y)) (x - y), x - y⟫ s :=
    fun s hs => hasDerivAt_inner_gradient_add_smul (hd2 _ (hmem s hs))
  have hmono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1)
    (fun s hs => (hφ s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hφ s (interior_subset hs)).hasDerivWithinAt)
    (fun s hs => hpos _ (hmem s (interior_subset hs)) _ (sub_ne_zero.2 hxy))
  have h01 := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at h01
  rw [inner_sub_left]
  linarith

end SecondOrder

/-! ### Monotonicity and the Fermat rule -/

/-- **Monotonicity of the subdifferential.**  For a proper `R` and subgradients `sp ∈ ∂R(p)` and
`sq ∈ ∂R(q)`, `⟪sp - sq, p - q⟫ ≥ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 8.4.1. -/
@[blueprint "ctds:sec:composite-optimization:subdifferential-monotone"
  (title := "Monotonicity of the subdifferential")
  (statement := /-- Let $R : X \to [-\infty, +\infty]$ be proper
    (\cref{ctds:fig:lower-semicontinuity:proper}).  For $s_p \in \partial R(p)$ and
    $s_q \in \partial R(q)$ (\cref{ctds:sec:composite-optimization:subdifferential}),
    \[ \langle s_p - s_q, p - q \rangle \ge 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~8.4.1. -/)
  (proof := /-- Both $p$ and $q$ lie in $\operatorname{dom} R$
    (\cref{ctds:sec:composite-optimization:subdifferential-empty}), so $R(p)$ and $R(q)$ are
    real.  Add the subgradient inequalities $R(q) \ge R(p) + \langle s_p, q - p \rangle$ and
    $R(p) \ge R(q) + \langle s_q, p - q \rangle$. -/)]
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

-- Port: `../predictiveCoding/Research/Foundations/Convex/Strong.lean`,
-- `ConvexFunction.inner_sub_pos_of_mem_subdifferential` (line 200); same statement (strict
-- convexity of `R.toReal` on the effective domain, as Mathlib's `StrictConvexOn`).  Proof as PC:
-- the subgradient inequalities at `p` and `q` towards the midpoint `m = (p + q)/2`, and strict
-- convexity at `m`.
/-- **Strict monotonicity of the subdifferential.**  For a proper `R` whose real part is strictly
convex on the effective domain, subgradients `sp ∈ ∂R(p)`, `sq ∈ ∂R(q)` at `p ≠ q` satisfy
`⟪sp - sq, p - q⟫ > 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 8.4.1. -/
@[blueprint "ctds:sec:composite-optimization:subdifferential-strictly-monotone"
  (title := "Strict monotonicity of the subdifferential")
  (statement := /-- Let $R : X \to [-\infty, +\infty]$ be proper
    (\cref{ctds:fig:lower-semicontinuity:proper}) and strictly convex on
    $\operatorname{dom} R$.  For $p \ne q$, $s_p \in \partial R(p)$ and $s_q \in \partial R(q)$
    (\cref{ctds:sec:composite-optimization:subdifferential}),
    \[ \langle s_p - s_q, p - q \rangle > 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~8.4.1. -/)
  (proof := /-- Both points lie in $\operatorname{dom} R$
    (\cref{ctds:sec:composite-optimization:subdifferential-empty}), and so does their midpoint
    $m = (p + q)/2$, by convexity of the domain.  The subgradient inequalities at $p$ and $q$,
    evaluated at $m$, give $R(m) \ge R(p) + \tfrac12 \langle s_p, q - p \rangle$ and
    $R(m) \ge R(q) + \tfrac12 \langle s_q, p - q \rangle$.  Adding them,
    $2 R(m) \ge R(p) + R(q) - \tfrac12 \langle s_p - s_q, p - q \rangle$.  Strict convexity at
    $m$ gives $2 R(m) < R(p) + R(q)$, hence $\langle s_p - s_q, p - q \rangle > 0$. -/)]
theorem inner_sub_sub_pos_of_mem_subdifferential {R : X → EReal}
    (hRs : StrictConvexOn ℝ (effectiveDomain R) fun x => (R x).toReal)
    (hR : IsProper R)
    {p q sp sq : X}
    (hp : sp ∈ subdifferential R p)
    (hq : sq ∈ subdifferential R q)
    (hpq : p ≠ q) :
    0 < ⟪sp - sq, p - q⟫ := by
  have hpd := mem_effectiveDomain_of_mem_subdifferential hR hp
  have hqd := mem_effectiveDomain_of_mem_subdifferential hR hq
  -- The subgradient inequalities at `p` and `q` towards the midpoint `m`.
  set m := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q
  have hm : m ∈ effectiveDomain R := hRs.1 hpd hqd (by norm_num) (by norm_num) (by norm_num)
  have h1 := hp m
  have h2 := hq m
  rw [← hR.coe_toReal hpd, ← hR.coe_toReal hm, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
  rw [← hR.coe_toReal hqd, ← hR.coe_toReal hm, ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
  -- Strict convexity at `m`.
  have h3 := hRs.2 hpd hqd hpq (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul] at h3
  exact inner_sub_sub_pos_of_midpoint (f := fun x => (R x).toReal) rfl h1 h2 h3

/-- **The strong subgradient inequality**: if `R` is proper and `ν`-strongly convex on its
effective domain and `s ∈ ∂R(z)`, then `R z + ⟪s, w - z⟫ + ν/2 ‖w - z‖² ≤ R w` for every
`w ∈ dom R`. -/
@[blueprint "lem:strongConvexOn-add-inner-add-le-of-mem-subdifferential"
  (title := "Strong subgradient inequality")
  (latexEnv := "lemma")
  (statement := /-- Let $R : X \to \mathbb{R} \cup \{+\infty\}$ be proper
    (\cref{ctds:fig:lower-semicontinuity:proper}) and strongly convex with parameter $\nu$ on
    $\operatorname{dom} R$, and let $s \in \partial R(z)$
    (\cref{ctds:sec:composite-optimization:subdifferential}).  Then
    \[ R(z) + \langle s, w - z \rangle + \tfrac{\nu}{2} \|w - z\|^2 \le R(w)
      \qquad \text{for all } w \in \operatorname{dom} R. \] -/)
  (proof := /-- The point $z$ lies in $\operatorname{dom} R$
    (\cref{ctds:sec:composite-optimization:subdifferential-empty}).  For $\theta \in (0, 1)$, the
    subgradient inequality at $m = (1 - \theta) z + \theta w$ and strong convexity at $m$ give
    $\theta \langle s, w - z \rangle \le R(m) - R(z)
    \le \theta \bigl(R(w) - R(z)\bigr) - \tfrac{\nu}{2} \theta (1 - \theta) \|w - z\|^2$.  Divide
    by $\theta$ and let $\theta \to 0^{+}$. -/)]
theorem StrongConvexOn.add_inner_add_le_of_mem_subdifferential {R : X → EReal} {ν : ℝ}
    (hRν : StrongConvexOn (effectiveDomain R) ν fun x => (R x).toReal)
    (hR : IsProper R)
    {z s w : X}
    (hs : s ∈ subdifferential R z)
    (hw : w ∈ effectiveDomain R) :
    (R z).toReal + ⟪s, w - z⟫ + ν / 2 * ‖w - z‖ ^ 2 ≤ (R w).toReal := by
  have hz := mem_effectiveDomain_of_mem_subdifferential hR hs
  -- for `θ ∈ (0, 1)`, at `m = (1 - θ) z + θ w`: `⟪s, w - z⟫ + ν/2 (1 - θ) ‖w - z‖² ≤ R w - R z`
  have hseg : ∀ θ ∈ Ioo (0 : ℝ) 1,
      ⟪s, w - z⟫ + ν / 2 * (1 - θ) * ‖w - z‖ ^ 2 ≤ (R w).toReal - (R z).toReal := by
    rintro θ ⟨h0, h1⟩
    have hab : 1 - θ + θ = 1 := by ring
    have hm := hRν.1 hz hw (sub_nonneg.2 h1.le) h0.le hab
    have hconv := hRν.2 hz hw (sub_nonneg.2 h1.le) h0.le hab
    have hsub := hs ((1 - θ) • z + θ • w)
    rw [← hR.coe_toReal hz, ← hR.coe_toReal hm, ← EReal.coe_add, EReal.coe_le_coe_iff,
      show (1 - θ) • z + θ • w - z = θ • (w - z) by module, real_inner_smul_right] at hsub
    simp only [smul_eq_mul, norm_sub_rev z w] at hconv
    refine le_of_mul_le_mul_left ?_ h0
    nlinarith
  -- let `θ ↓ 0`
  have hlim : Filter.Tendsto (fun θ : ℝ => ⟪s, w - z⟫ + ν / 2 * (1 - θ) * ‖w - z‖ ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds (⟪s, w - z⟫ + ν / 2 * ‖w - z‖ ^ 2)) := by
    have hcont : Continuous fun θ : ℝ => ⟪s, w - z⟫ + ν / 2 * (1 - θ) * ‖w - z‖ ^ 2 := by
      fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have := le_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) hseg)
  linarith

/-- **Composite Fermat rule, local minimizers.**  If `zstar ∈ dom R` is a local minimizer of
`E + R`, with `R` proper and convex and `E` differentiable at `zstar`, then
`-∇E(zstar) ∈ ∂R(zstar)`.  No convexity of `E` is needed.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 8.20 (i). -/
@[blueprint "ctds:lemma:composite-Fermat:i"
  (title := "Composite Fermat rule: local minimizers")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real Hilbert space, $E : X \to \mathbb{R}$ differentiable at
    $z^\star$, and $R : X \to \mathbb{R} \cup \{+\infty\}$ proper
    (\cref{ctds:fig:lower-semicontinuity:proper}) and convex
    (\cref{ctds:sec:composite-optimization:convex}).  If
    $z^\star \in \operatorname{dom} R$ is a local minimizer of $E + R$, then
    $-\nabla E(z^\star) \in \partial R(z^\star)$
    (\cref{ctds:sec:composite-optimization:subdifferential}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~8.20~(i). -/)
  (proof := /-- Let $y \in \operatorname{dom} R$; the claim is
    $R(y) \ge R(z^\star) - \langle \nabla E(z^\star), y - z^\star \rangle$, and it is automatic
    off $\operatorname{dom} R$.  For small $\theta \in (0, 1)$ the point
    $z^\star + \theta (y - z^\star)$ lies in $\operatorname{dom} R$, by convexity, and in the
    neighborhood where $z^\star$ is minimal, so
    $0 \le E(z^\star + \theta (y - z^\star)) - E(z^\star)
      + R(z^\star + \theta (y - z^\star)) - R(z^\star)
      \le E(z^\star + \theta (y - z^\star)) - E(z^\star) + \theta (R(y) - R(z^\star))$
    by convexity of $R$.  Divide by $\theta$ and let $\theta \to 0^{+}$: the slope of $E$ tends
    to $\langle \nabla E(z^\star), y - z^\star \rangle$. -/)]
theorem neg_gradient_mem_subdifferential_of_isLocalMin [CompleteSpace X] {E : X → ℝ}
    {R : X → EReal} {zstar : X}
    (hR : IsConvex R)
    (hp : IsProper R)
    (hz : zstar ∈ effectiveDomain R)
    (hd : DifferentiableAt ℝ E zstar)
    (hmin : IsLocalMin (fun y => (E y : EReal) + R y) zstar) :
    -∇ E zstar ∈ subdifferential R zstar := by
  have hc := hR.convexOn_toReal hp
  refine mem_subdifferential_iff.2 fun y hy => ?_
  rw [← hp.coe_toReal hz, ← hp.coe_toReal hy, ← EReal.coe_add, EReal.coe_le_coe_iff]
  -- For small `θ > 0`, `zstar + θ (y - zstar)` lies where `zstar` is minimal.
  have hnear : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Ioi 0), (E zstar : EReal) + R zstar ≤
      E (zstar + θ • (y - zstar)) + R (zstar + θ • (y - zstar)) := by
    refine nhdsWithin_le_nhds (Filter.Tendsto.eventually
      (p := fun w => (E zstar : EReal) + R zstar ≤ E w + R w) ?_ hmin)
    simpa using ((by fun_prop : Continuous fun θ : ℝ => zstar + θ • (y - zstar)).tendsto 0)
  -- Along the segment the slope of `E` tends to `⟪∇E zstar, y - zstar⟫`, and that of `R` is at
  -- most `R y - R zstar`.
  have h_slope : 0 ≤ ⟪∇ E zstar, y - zstar⟫ + ((R y).toReal - (R zstar).toReal) := by
    rw [inner_gradient_left]
    refine ge_of_tendsto ((hd.hasFDerivAt.hasLineDerivAt (y - zstar)).tendsto_slope_zero_right.add
      tendsto_const_nhds) ?_
    filter_upwards [hnear, Ioo_mem_nhdsGT one_pos] with θ hmin' hθ
    have hw := hc.1.add_smul_sub_mem hz hy ⟨hθ.1.le, hθ.2.le⟩
    have h_R : (R (zstar + θ • (y - zstar))).toReal ≤
        (1 - θ) * (R zstar).toReal + θ * (R y).toReal := by
      rw [show zstar + θ • (y - zstar) = (1 - θ) • zstar + θ • y by module]
      exact hc.2 hz hy (sub_nonneg.2 hθ.2.le) hθ.1.le (sub_add_cancel 1 θ)
    rw [← hp.coe_toReal hz, ← hp.coe_toReal hw, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hmin'
    rw [smul_eq_mul, show θ⁻¹ * (E (zstar + θ • (y - zstar)) - E zstar)
        + ((R y).toReal - (R zstar).toReal)
      = θ⁻¹ * (E (zstar + θ • (y - zstar)) - E zstar + θ * ((R y).toReal - (R zstar).toReal)) by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hθ.1.ne', one_mul]]
    exact mul_nonneg (inv_nonneg.2 hθ.1.le) (by linarith)
  rw [inner_neg_left]
  linarith

/-- **Fermat rule, necessity.**  If `x` minimizes `E + R`, with `R` proper and convex and `E`
differentiable at `x`, then `-∇E(x) ∈ ∂R(x)`.  No convexity of `E` is needed. -/
theorem neg_gradient_mem_subdifferential_of_isMinOn [CompleteSpace X] {E : X → ℝ}
    {R : X → EReal} {x : X} (hR : IsConvex R) (hp : IsProper R) (hd : DifferentiableAt ℝ E x)
    (hmin : IsMinOn (fun y => (E y : EReal) + R y) univ x) : -∇ E x ∈ subdifferential R x := by
  -- a minimizer lies in the domain and is a local minimizer: Lemma 8.20 (i)
  exact neg_gradient_mem_subdifferential_of_isLocalMin hR hp
    (mem_effectiveDomain_of_isMinOn hp hmin) hd (hmin.isLocalMin Filter.univ_mem)

/-- **Composite Fermat rule.**  For `R` proper and convex and `E` convex on the effective domain
of `R` and differentiable at `x`, `x` minimizes `E + R` if and only if `-∇E(x) ∈ ∂R(x)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 8.20 (ii). -/
@[blueprint "ctds:lemma:composite-Fermat:ii"
  (title := "Composite Fermat rule")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real Hilbert space, $R : X \to \mathbb{R} \cup \{+\infty\}$
    proper (\cref{ctds:fig:lower-semicontinuity:proper}) and convex
    (\cref{ctds:sec:composite-optimization:convex}), and $E : X \to \mathbb{R}$ convex on
    $\operatorname{dom} R$ and differentiable at $x$.  Then $x$ minimizes $E + R$ on $X$ if and
    only if $-\nabla E(x) \in \partial R(x)$
    (\cref{ctds:sec:composite-optimization:subdifferential}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~8.20~(ii). -/)
  (proof := /-- ($\Rightarrow$) A minimizer is a local minimizer in $\operatorname{dom} R$ (its
    value is below that at a point of the domain), and
    \cref{ctds:lemma:composite-Fermat:i} applies.  ($\Leftarrow$) Then
    $x \in \operatorname{dom} R$ (\cref{ctds:sec:composite-optimization:subdifferential-empty}).
    For $y \in \operatorname{dom} R$, add the subgradient inequality
    $R(y) \ge R(x) - \langle \nabla E(x), y - x \rangle$ to the first-order inequality
    $E(y) \ge E(x) + \langle \nabla E(x), y - x \rangle$ of the convex function $E$ on
    $\operatorname{dom} R$; for $y \notin \operatorname{dom} R$, $E(y) + R(y) = +\infty$. -/)]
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

/-! ### Jensen's inequality for extended-real convex functions -/

section Jensen

open MeasureTheory

-- Port: `../predictiveCoding/Research/Foundations/Convex/Jensen.lean`,
-- `ConvexFunction.map_integral_le` (line 66); hypotheses bundled into `IsClosedConvexProper`,
-- `[FiniteDimensional ℝ X]` weakened to `[CompleteSpace X]`.  Proof ports as-is: the epigraph
-- `{(x, t) | R x ≤ t}` is closed (`LowerSemicontinuous.isClosed_epigraph`) and convex, and
-- `Convex.integral_mem` applies to `s ↦ (z s, (R (z s)).toReal)`.
/-- **Jensen's inequality** for a closed convex proper `R : X → EReal`: if `z` takes values in the
effective domain of `R` almost everywhere, and `z` and `R ∘ z` are integrable for a probability
measure `μ`, then `R (∫ z dμ) ≤ ∫ R ∘ z dμ`.  In particular `∫ z dμ` lies in the effective domain,
which need not be closed. -/
@[blueprint "lem:isClosedConvexProper-map-integral-le"
  (title := "Jensen's inequality for closed convex proper functions")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real Hilbert space, $R : X \to \mathbb{R} \cup \{+\infty\}$
    proper, lower semicontinuous and convex, and $\mu$ a probability measure on a measurable space
    $\alpha$.  Let $z : \alpha \to X$ take values in $\operatorname{dom} R$ $\mu$-almost
    everywhere, with $z$ and $R \circ z$ integrable.  Then
    \[ R\Bigl(\int z \, d\mu\Bigr) \le \int R \circ z \, d\mu. \] -/)
  (proof := /-- The epigraph $\{(x, t) \in X \times \mathbb{R} : R(x) \le t\}$ is convex, and
    closed by lower semicontinuity.  Almost every point $(z(s), R(z(s)))$ lies in it, so their
    mean $\bigl(\int z \, d\mu, \int R \circ z \, d\mu\bigr)$ does too: the mean of an integrable
    function with values in a closed convex set lies in that set. -/)]
theorem IsClosedConvexProper.map_integral_le [CompleteSpace X] {R : X → EReal} {α : Type*}
    [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {z : α → X}
    (hR : IsClosedConvexProper R)
    (hzR : ∀ᵐ s ∂μ, z s ∈ effectiveDomain R)
    (hz : Integrable z μ)
    (hRz : Integrable (fun s => (R (z s)).toReal) μ) :
    R (∫ s, z s ∂μ) ≤ ((∫ s, (R (z s)).toReal ∂μ : ℝ) : EReal) := by
  -- `(z s, R (z s))` lies in the closed convex epigraph almost everywhere, hence so does its mean
  have hclosed : IsClosed {p : X × ℝ | R p.1 ≤ p.2} :=
    hR.lowerSemicontinuous.isClosed_epigraph.preimage
      (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))
  have hmem : ∀ᵐ s ∂μ, (z s, (R (z s)).toReal) ∈ {p : X × ℝ | R p.1 ≤ p.2} :=
    hzR.mono fun s hs => (hR.isProper.coe_toReal hs).ge
  have h := hR.isConvex.integral_mem hclosed hmem (hz.prodMk hRz)
  rwa [integral_pair hz hRz] at h

end Jensen
