/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Architect
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue

/-!
# The Fréchet derivative

Bounds on the linearization error `f x - f x₀ - Df(x₀)(x - x₀)` beyond Mathlib's pointwise
little-o (`HasFDerivAt.isLittleO`): uniform over a compact set for a `C¹` map, and quadratic for a
Lipschitz derivative.  Also the partial derivatives of a function of two variables and
differentiability in each argument (`DifferentiableAt.partial_left`, `.partial_right`), the
derivative along one block of a product (`HasFDerivAt.comp_update`, any index set), and the
derivative of a map read in other coordinates (`HasFDerivAt.conj`), the smoothness of the
gradient (`ContDiff.gradient`, `ContDiffOn.gradient_of_isOpen`), `∇(-f) = -∇f`
(`gradient_neg`), and the derivative along the negative gradient (`fderiv_apply_neg_gradient`).

On the `ℓ²` product `WithLp 2 (X × Λ)` of inner product spaces: block operators
(`ContinuousLinearMap.fromBlocks`) and their adjoints (`ContinuousLinearMap.adjoint_fromBlocks`),
the gradient as the pair of partial gradients (`gradient_withLp_prod`), the Jacobian of a
field `(f(x, λ), g(x, λ))` as the block operator of its partial derivatives
(`fderiv_withLp_prod_eq_fromBlocks`, and the chain-rule form `HasFDerivAt.withLp_prodMk`), and
differentiability in each argument (`DifferentiableAt.withLp_partial_left`,
`.withLp_partial_right`).  The inner product and norm split by Mathlib's
`WithLp.prod_inner_apply` and `WithLp.prod_norm_sq_eq_of_L2`.

The Hessian `D∇E(x)` is self-adjoint (`DifferentiableAt.isSelfAdjoint_fderiv_gradient`).
Along a segment: the averaged Hessian `∇E(x) - ∇E(y) = H̄ (x - y)`, whose quadratic form is the
Hessian's at a point of the segment (`ContDiffOn.exists_averaged_hessian`), and the integrated
radial curvature bound `‖x - x⋆‖ ∫₀^{‖x - x⋆‖} g ≤ ⟪F x - F x⋆, x - x⋆⟫`
(`mul_integral_le_inner_sub_of_radial_curvature`).
-/

@[expose] public section

open Filter Asymptotics Set
open scoped Topology

section Uniform

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Metric

/-- **Uniform linearization error bound.**  On a compact set, a `C¹` map is uniformly close to its
linearization: for every `η > 0` there is one `r > 0` with
`‖g w - g z - Dg(z)(w - z)‖ ≤ η ‖w - z‖` whenever `z` is in the set and `‖w - z‖ < r`.  Unlike
the pointwise bound of `HasFDerivAt.isLittleO`, the radius does not depend on the base point. -/
@[blueprint "thm:contDiff-exists-uniform-linearization-error-bound"
  (title := "Uniform linearization error bound")
  (statement := /-- Let $g : E \to E$ be $C^1$ on a finite-dimensional space and $C \subseteq E$
    compact.  For every $\eta > 0$ there is $r > 0$ with
    \[
      \|g(w) - g(z) - Dg(z)(w - z)\| \le \eta\,\|w - z\|
    \]
    for all $z \in C$ and $\|w - z\| < r$. -/)
  (proof := /-- $Dg$ is uniformly continuous on the compact thickening of $C$ by $1$; take $r$
    below its modulus for $\eta$ and below $1$.  On the ball of radius $r$ about $z$,
    $\|Dg(u) - Dg(z)\| \le \eta$, and the mean value inequality bounds the remainder. -/)]
theorem ContDiff.exists_uniform_linearization_error_bound {g : E → E} (hg : ContDiff ℝ 1 g)
    {C : Set E} (hC : IsCompact C) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ z ∈ C, ∀ w, ‖w - z‖ < r → ‖g w - g z - fderiv ℝ g z (w - z)‖ ≤ η * ‖w - z‖ := by
  -- `Dg` is uniformly continuous on the compact thickening of `C` by `1`.
  obtain ⟨r₀, hr₀, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (hC.cthickening.uniformContinuousOn_of_continuous
      (hg.continuous_fderiv one_ne_zero).continuousOn) η hη
  have hr : 0 < min r₀ 1 := lt_min hr₀ one_pos
  refine ⟨min r₀ 1, hr, fun z hz w hw => ?_⟩
  -- On the ball of radius `min r₀ 1` about `z`, `‖Dg(u) - Dg(z)‖ ≤ η`: the mean value inequality.
  refine (convex_ball z (min r₀ 1)).norm_image_sub_le_of_norm_fderiv_le'
    (fun u _ => hg.differentiable one_ne_zero u) (fun u hu => ?_) (mem_ball_self hr)
    (mem_ball_iff_norm.mpr hw)
  rw [← dist_eq_norm]
  exact (hunif u ((ball_subset_closedBall.trans ((closedBall_subset_closedBall
    (min_le_right _ _)).trans (closedBall_subset_cthickening hz 1))) hu) z
    (self_subset_cthickening C hz) ((Metric.mem_ball.mp hu).trans_le (min_le_left _ _))).le

end Uniform

section Quadratic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **A Lipschitz derivative makes the linearization error quadratic**: if `f` has derivative `f'`
within a convex set `s` and `f'` is `L`-Lipschitz on `s`, then for `x₀, x ∈ s`,
`‖f x - f x₀ - f'(x₀)(x - x₀)‖ ≤ (L / 2) ‖x - x₀‖²`.

Along the segment `y = x₀ + τ (x - x₀)` the derivative error is at most `L τ ‖x - x₀‖`, whose
integral over `τ ∈ [0, 1]` is `(L / 2) ‖x - x₀‖²`. -/
@[blueprint "thm:convex-norm-image-sub-sub-le-of-lipschitzOnWith"
  (title := "Quadratic linearization error")
  (statement := /-- Let $f$ have derivative $f'$ within a convex set $s$, with $f'$ $L$-Lipschitz
    on $s$.  For $x_0, x \in s$,
    \[
      \|f(x) - f(x_0) - f'(x_0)(x - x_0)\| \le \tfrac{L}{2}\,\|x - x_0\|^2.
    \] -/)
  (proof := /-- With $h = x - x_0$, let
    $g(\tau) = f(x_0 + \tau h) - f(x_0) - \tau f'(x_0) h$ on $[0, 1]$.  Then $g(0) = 0$ and
    $\|g'(\tau)\| = \|(f'(x_0 + \tau h) - f'(x_0)) h\| \le L \tau \|h\|^2$, the derivative
    of $B(\tau) = \tfrac{L}{2} \tau^2 \|h\|^2$.  The norm comparison theorem gives
    $\|g(1)\| \le B(1)$. -/)]
theorem Convex.norm_image_sub_sub_le_of_lipschitzOnWith {f : E → F} {f' : E → E →L[ℝ] F}
    {s : Set E} (hs : Convex ℝ s) (hf : ∀ y ∈ s, HasFDerivWithinAt f (f' y) s y) {L : NNReal}
    (hf' : LipschitzOnWith L f' s) {x₀ x : E} (hx₀ : x₀ ∈ s) (hx : x ∈ s) :
    ‖f x - f x₀ - f' x₀ (x - x₀)‖ ≤ L / 2 * ‖x - x₀‖ ^ 2 := by
  -- The segment `τ ↦ x₀ + τ h`, `h = x - x₀`, stays in `s`.
  have hp_mem : MapsTo (fun τ : ℝ => x₀ + τ • (x - x₀)) (Icc 0 1) s := fun τ hτ =>
    hs.segment_subset hx₀ hx (by rw [segment_eq_image']; exact ⟨τ, hτ, rfl⟩)
  -- `g(τ) = f(x₀ + τ h) - f(x₀) - τ f'(x₀) h` has derivative `(f'(x₀ + τ h) - f'(x₀)) h`.
  have hg : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun τ : ℝ => f (x₀ + τ • (x - x₀)) - f x₀ - τ • f' x₀ (x - x₀))
      (f' (x₀ + τ • (x - x₀)) (x - x₀) - f' x₀ (x - x₀)) (Icc 0 1) τ := by
    intro τ hτ
    have hp : HasDerivWithinAt (fun τ : ℝ => x₀ + τ • (x - x₀)) (x - x₀) (Icc 0 1) τ := by
      simpa using (((hasDerivAt_id τ).smul_const (x - x₀)).const_add x₀).hasDerivWithinAt
    have hlin : HasDerivWithinAt (fun τ : ℝ => τ • f' x₀ (x - x₀)) (f' x₀ (x - x₀))
        (Icc 0 1) τ := by
      simpa using ((hasDerivAt_id τ).smul_const (f' x₀ (x - x₀))).hasDerivWithinAt
    exact (((hf _ (hp_mem hτ)).comp_hasDerivWithinAt τ hp hp_mem).sub_const (f x₀)).sub hlin
  -- The derivative error is at most `L τ ‖h‖²`.
  have h_bound : ∀ τ ∈ Ico (0 : ℝ) 1,
      ‖f' (x₀ + τ • (x - x₀)) (x - x₀) - f' x₀ (x - x₀)‖ ≤ L * τ * ‖x - x₀‖ ^ 2 := by
    intro τ hτ
    calc ‖f' (x₀ + τ • (x - x₀)) (x - x₀) - f' x₀ (x - x₀)‖
        = ‖(f' (x₀ + τ • (x - x₀)) - f' x₀) (x - x₀)‖ := by rw [sub_apply]
      _ ≤ ‖f' (x₀ + τ • (x - x₀)) - f' x₀‖ * ‖x - x₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ L * ‖x₀ + τ • (x - x₀) - x₀‖ * ‖x - x₀‖ := by
          gcongr
          rw [← dist_eq_norm, ← dist_eq_norm]
          exact hf'.dist_le_mul _ (hp_mem (Ico_subset_Icc_self hτ)) _ hx₀
      _ = L * τ * ‖x - x₀‖ ^ 2 := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1]
          ring
  -- Compare with `B(τ) = (L / 2) τ² ‖h‖²`, of derivative `L τ ‖h‖²`.
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun τ hτ => (hg τ hτ).continuousWithinAt)
    (fun τ hτ => (hg τ (Ico_subset_Icc_self hτ)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hτ))
    (B := fun τ => L / 2 * τ ^ 2 * ‖x - x₀‖ ^ 2) (B' := fun τ => L * τ * ‖x - x₀‖ ^ 2)
    (by simp)
    (fun τ => (((hasDerivAt_pow 2 τ).const_mul ((L : ℝ) / 2)).mul_const (‖x - x₀‖ ^ 2)).congr_deriv
      (by push_cast; ring))
    h_bound (right_mem_Icc.2 zero_le_one)
  simpa using h

end Quadratic

section Conj

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **A map in other coordinates**: if `f` has derivative `f'` at `x`, then `e ∘ f ∘ e⁻¹` has
derivative `e ∘ f' ∘ e⁻¹` at `e x`, for a continuous linear equivalence `e`.  Used with `e` the
identity of `ℝⁿ` between two norms, to move a derivative from one norm to the other. -/
theorem HasFDerivAt.conj (e : E ≃L[𝕜] F) {f : E → E} {f' : E →L[𝕜] E} {x : E}
    (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun z => e (f (e.symm z)))
      ((e : E →L[𝕜] F).comp (f'.comp (e.symm : F →L[𝕜] E))) (e x) :=
  e.comp_hasFDerivAt_iff.2 <| e.symm.comp_right_hasFDerivAt_iff.2 <| by simpa using hf

end Conj

section Partial

variable {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The partial derivative in the second argument** of a function `V(t, x)` differentiable
jointly at `(t, x)` is its joint derivative restricted to the directions `(0, v)`. -/
@[blueprint "lem:fderiv-eq-fderiv-uncurry-comp-inr"
  (title := "Partial derivative in the second argument")
  (statement := /-- Let $V : E_1 \times E_2 \to F$ be differentiable at $(t, x)$.  Then
    the derivative of $V(t, \cdot)$ at $x$ is $DV(t, x) \circ \iota_2$, where
    $\iota_2 v = (0, v)$ is the inclusion of $E_2$ into $E_1 \times E_2$. -/)
  (proof := /-- $V(t, \cdot)$ is $V$ composed with $x \mapsto (t, x)$, whose derivative is
    $\iota_2$; apply the chain rule. -/)]
theorem fderiv_eq_fderiv_uncurry_comp_inr {V : E₁ → E₂ → F} {t : E₁} {x : E₂}
    (h : DifferentiableAt ℝ (Function.uncurry V) (t, x)) :
    fderiv ℝ (V t) x = (fderiv ℝ (Function.uncurry V) (t, x)).comp
      (ContinuousLinearMap.inr ℝ E₁ E₂) :=
  (h.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv

/-- **The partial derivative in the first argument** of a function `V(t, x)` differentiable
jointly at `(t, x)` is its joint derivative restricted to the directions `(s, 0)`. -/
@[blueprint "lem:fderiv-eq-fderiv-uncurry-comp-inl"
  (title := "Partial derivative in the first argument")
  (statement := /-- Let $V : E_1 \times E_2 \to F$ be differentiable at $(t, x)$.  Then
    the derivative of $V(\cdot, x)$ at $t$ is $DV(t, x) \circ \iota_1$, where
    $\iota_1 s = (s, 0)$ is the inclusion of $E_1$ into $E_1 \times E_2$. -/)
  (proof := /-- $V(\cdot, x)$ is $V$ composed with $t \mapsto (t, x)$, whose derivative is
    $\iota_1$; apply the chain rule. -/)]
theorem fderiv_eq_fderiv_uncurry_comp_inl {V : E₁ → E₂ → F} {t : E₁} {x : E₂}
    (h : DifferentiableAt ℝ (Function.uncurry V) (t, x)) :
    fderiv ℝ (fun t => V t x) t = (fderiv ℝ (Function.uncurry V) (t, x)).comp
      (ContinuousLinearMap.inl ℝ E₁ E₂) :=
  (h.hasFDerivAt.comp (f := fun t => (t, x)) t (hasFDerivAt_prodMk_left t x)).fderiv

end Partial

section PartialDifferentiability

variable {𝕜 E₁ E₂ F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E₁]
  [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {x : E₁} {y : E₂}

/-- **Joint differentiability gives differentiability in the first argument**: if `f` is
differentiable at `(x, y)`, then `f(·, y)` is differentiable at `x`. -/
@[blueprint "lem:differentiableAt-partial-left"
  (title := "Differentiability in the first argument")
  (latexEnv := "lemma")
  (statement := /-- Let $f : E_1 \times E_2 \to F$ be differentiable at $(x, y)$.  Then
    $f(\cdot, y)$ is differentiable at $x$. -/)
  (proof := /-- $f(\cdot, y)$ is $f$ composed with the affine map $x' \mapsto (x', y)$; apply the
    chain rule. -/)]
theorem DifferentiableAt.partial_left {f : E₁ × E₂ → F} (h : DifferentiableAt 𝕜 f (x, y)) :
    DifferentiableAt 𝕜 (fun x' => f (x', y)) x :=
  h.comp x (hasFDerivAt_prodMk_left x y).differentiableAt

/-- **Joint differentiability gives differentiability in the second argument**: if `f` is
differentiable at `(x, y)`, then `f(x, ·)` is differentiable at `y`. -/
@[blueprint "lem:differentiableAt-partial-right"
  (title := "Differentiability in the second argument")
  (latexEnv := "lemma")
  (statement := /-- Let $f : E_1 \times E_2 \to F$ be differentiable at $(x, y)$.  Then
    $f(x, \cdot)$ is differentiable at $y$. -/)
  (proof := /-- $f(x, \cdot)$ is $f$ composed with the affine map $y' \mapsto (x, y')$; apply the
    chain rule. -/)]
theorem DifferentiableAt.partial_right {f : E₁ × E₂ → F} (h : DifferentiableAt 𝕜 f (x, y)) :
    DifferentiableAt 𝕜 (fun y' => f (x, y')) y :=
  h.comp y (hasFDerivAt_prodMk_right x y).differentiableAt

/-- **Joint differentiability on the `ℓ²` product gives differentiability in the first
argument**: if `φ` is differentiable at `(x, y)` on `WithLp 2 (E₁ × E₂)`, then `φ(·, y)` is
differentiable at `x`. -/
@[blueprint "lem:differentiableAt-withLp-partial-left"
  (title := "Differentiability in the first argument on the $\\ell^2$ product")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E_1 \times E_2 \to F$, where $E_1 \times E_2$ carries the
    $\ell^2$ norm, be differentiable at $(x, y)$.  Then $\varphi(\cdot, y)$ is differentiable
    at $x$. -/)
  (proof := /-- The $\ell^2$ product and the product $E_1 \times E_2$ are identified by a
    continuous linear equivalence, so $\varphi$ read on the product is differentiable at
    $(x, y)$; apply \cref{lem:differentiableAt-partial-left}. -/)]
theorem DifferentiableAt.withLp_partial_left {φ : WithLp 2 (E₁ × E₂) → F}
    (h : DifferentiableAt 𝕜 φ (WithLp.toLp 2 (x, y))) :
    DifferentiableAt 𝕜 (fun x' => φ (WithLp.toLp 2 (x', y))) x :=
  (h.comp (x, y) (WithLp.prodContinuousLinearEquiv 2 𝕜 E₁ E₂).symm.differentiableAt).partial_left

/-- **Joint differentiability on the `ℓ²` product gives differentiability in the second
argument**: if `φ` is differentiable at `(x, y)` on `WithLp 2 (E₁ × E₂)`, then `φ(x, ·)` is
differentiable at `y`. -/
@[blueprint "lem:differentiableAt-withLp-partial-right"
  (title := "Differentiability in the second argument on the $\\ell^2$ product")
  (latexEnv := "lemma")
  (statement := /-- Let $\varphi : E_1 \times E_2 \to F$, where $E_1 \times E_2$ carries the
    $\ell^2$ norm, be differentiable at $(x, y)$.  Then $\varphi(x, \cdot)$ is differentiable
    at $y$. -/)
  (proof := /-- As for \cref{lem:differentiableAt-withLp-partial-left}, with
    \cref{lem:differentiableAt-partial-right}. -/)]
theorem DifferentiableAt.withLp_partial_right {φ : WithLp 2 (E₁ × E₂) → F}
    (h : DifferentiableAt 𝕜 φ (WithLp.toLp 2 (x, y))) :
    DifferentiableAt 𝕜 (fun y' => φ (WithLp.toLp 2 (x, y'))) y :=
  (h.comp (x, y) (WithLp.prodContinuousLinearEquiv 2 𝕜 E₁ E₂).symm.differentiableAt).partial_right

end PartialDifferentiability

section Block

variable {𝕜 ι F : Type*} [NontriviallyNormedField 𝕜] [DecidableEq ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F]

/-- **The derivative along one block** of a function `f` of `x = (xⱼ)ⱼ` with derivative `f'` at
`Function.update x i z₀` is `f'` restricted to block `i`: `z ↦ f (Function.update x i z)` has
derivative `f' ∘ single i` at `z₀`.  The index set may be infinite, with the product topology. -/
@[blueprint "lem:hasFDerivAt-comp-update"
  (title := "Derivative along one block of a product")
  (statement := /-- Let $E_j$, $j \in J$, and $F$ be normed spaces over $\mathbb{K}$, with $J$ any
    index set and $\prod_j E_j$ carrying the product topology.  Fix $x \in \prod_j E_j$, a block
    $i \in J$ and $z_0 \in E_i$, and write $x[i \mapsto z]$ for $x$ with block $i$ replaced by
    $z$.  If $f : \prod_j E_j \to F$ has derivative $f'$ at $x[i \mapsto z_0]$, then
    $z \mapsto f(x[i \mapsto z])$ has derivative $f' \circ \iota_i$ at $z_0$, where $\iota_i$ is
    the inclusion of $E_i$ into $\prod_j E_j$. -/)
  (proof := /-- The increments of $z \mapsto x[i \mapsto z]$ are exactly
    $x[i \mapsto z] - x[i \mapsto z_0] = \iota_i(z - z_0)$, and $x[i \mapsto z] \to
    x[i \mapsto z_0]$ as $z \to z_0$.  So the remainder of the composition at $z$ is the remainder
    of $f$ at $x[i \mapsto z]$, which is little-o of $\iota_i(z - z_0)$, hence of $z - z_0$, since
    $\iota_i$ is continuous and linear.  For infinite $J$ the product is not normable; little-o is
    meant in the sense of topological vector spaces throughout. -/)]
theorem HasFDerivAt.comp_update {f : (Π j, E j) → F} {f' : (Π j, E j) →L[𝕜] F}
    {x : Π j, E j} {i : ι} {z₀ : E i}
    (hf : HasFDerivAt f f' (Function.update x i z₀)) :
    HasFDerivAt (fun z => f (Function.update x i z)) (f'.comp (ContinuousLinearMap.single 𝕜 E i))
      z₀ := by
  refine HasFDerivAt.of_isLittleOTVS ?_
  have hu : Tendsto (fun z => Function.update x i z) (𝓝 z₀) (𝓝 (Function.update x i z₀)) :=
    ((continuous_const : Continuous fun _ : E i => x).update i continuous_id).tendsto z₀
  -- the increments along block `i`
  have hsub (z : E i) :
      Function.update x i z - Function.update x i z₀ = Pi.single i (z - z₀) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  calc (fun z => f (Function.update x i z) - f (Function.update x i z₀) -
        (f'.comp (ContinuousLinearMap.single 𝕜 E i)) (z - z₀))
      =o[𝕜; 𝓝 z₀] fun z => ContinuousLinearMap.single 𝕜 E i (z - z₀) := by
        refine (hf.isLittleOTVS.comp_tendsto hu).congr (fun z => ?_) fun z => ?_ <;>
          simp [← hsub]
    _ =O[𝕜; 𝓝 z₀] fun z => z - z₀ := (ContinuousLinearMap.single 𝕜 E i).isBigOTVS_fun_comp

/-- **Differentiability along one block**: a differentiable function of `x = (xⱼ)ⱼ` is
differentiable in each block, `z ↦ f (Function.update x i z)`. -/
@[blueprint "lem:differentiable-comp-update"
  (title := "Differentiability along one block of a product")
  (statement := /-- Let $E_j$, $j \in J$, and $F$ be normed spaces over $\mathbb{K}$, with $J$ any
    index set and $\prod_j E_j$ carrying the product topology.  If $f : \prod_j E_j \to F$ is
    differentiable, then for every $x$ and every block $i$ the map
    $z \mapsto f(x[i \mapsto z])$ is differentiable on $E_i$. -/)
  (proof := /-- At each $z_0$, \cref{lem:hasFDerivAt-comp-update} gives a derivative. -/)]
theorem Differentiable.comp_update {f : (Π j, E j) → F} (hf : Differentiable 𝕜 f)
    (x : Π j, E j) (i : ι) :
    Differentiable 𝕜 fun z => f (Function.update x i z) :=
  fun _ => (hf _).hasFDerivAt.comp_update.differentiableAt

end Block

section Directional

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **A bound on increments bounds the derivative**: if `φ (f (x + t v) - f x) ≤ t c` for small
`t > 0`, with `φ` continuous and positively homogeneous, then `φ (f' v) ≤ c`. -/
@[blueprint "lem:hasFDerivAt-apply-le-of-increment-le"
  (title := "Increment bounds bound the derivative")
  (statement := /-- Let $f$ have derivative $f'$ at $x$, let $C$ be a neighbourhood of $x$, and
    let $\varphi$ be continuous with $\varphi(a u) = a \varphi(u)$ for $a \ge 0$.  If
    $\varphi(f(x + t v) - f(x)) \le t c$ whenever $t > 0$ and $x + t v \in C$, then
    $\varphi(f'(x) v) \le c$. -/)
  (proof := /-- $\varphi$ of the difference quotient $(f(x + t v) - f(x))/t$ is at most $c$ for
    small $t > 0$ and tends to $\varphi(f'(x) v)$ as $t \to 0^+$. -/)]
theorem HasFDerivAt.apply_le_of_increment_le {f : E → F} {f' : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f f' x) {C : Set E} (hC : C ∈ 𝓝 x) {φ : F → ℝ} (hφ : Continuous φ)
    (hφa : ∀ a : ℝ, 0 ≤ a → ∀ u, φ (a • u) = a * φ u) (v : E) {c : ℝ}
    (h : ∀ t : ℝ, 0 < t → x + t • v ∈ C → φ (f (x + t • v) - f x) ≤ t * c) :
    φ (f' v) ≤ c := by
  have hd : HasDerivAt (fun t : ℝ => f (x + t • v)) (f' v) 0 := by
    simpa [Function.comp_def] using hf.comp_hasDerivAt_of_eq (0 : ℝ)
      (((hasDerivAt_id 0).smul_const v).const_add x) (by simp)
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • v ∈ C :=
    nhdsWithin_le_nhds (((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0
      x (by simp)).eventually hC)
  refine le_of_tendsto ((hφ.tendsto _).comp (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0))) ?_
  filter_upwards [hmem, self_mem_nhdsWithin] with t ht (htp : 0 < t)
  simp only [Function.comp_apply, slope_def_module, sub_zero, zero_smul, add_zero]
  rw [hφa _ (inv_nonneg.2 htp.le), inv_mul_le_iff₀ htp]
  exact h t htp ht

end Directional

section InnerProduct

/-- **A scalar map with a continuous derivative everywhere is `C¹`.** -/
@[blueprint "lem:contDiff-one-of-hasDerivAt"
  (title := "A continuous derivative everywhere gives a C1 map")
  (latexEnv := "lemma")
  (statement := /-- If $f : \mathbb{K} \to F$ has derivative $f'(x)$ at every $x$ and $f'$ is
    continuous, then $f$ is $C^1$. -/)
  (proof := /-- The Fr\'echet derivative of $f$ at $x$ is $h \mapsto h f'(x)$, which depends
    continuously on $x$. -/)]
theorem contDiff_one_of_hasDerivAt {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f f' : 𝕜 → F}
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : Continuous f') :
    ContDiff 𝕜 1 f :=
  contDiff_one_iff_hasFDerivAt.2 ⟨fun x => (1 : 𝕜 →L[𝕜] 𝕜).smulRight (f' x), by fun_prop,
    fun x => (hf x).hasFDerivAt⟩

/-- **A polynomial bound on the derivative integrates**: if `f(0) = 0` and `|f'(u)| ≤ C |u|ᵏ`,
then `|f(s)| ≤ C |s|ᵏ⁺¹`. -/
@[blueprint "lem:abs-le-mul-abs-pow-of-hasDerivAt"
  (title := "A polynomial bound on the derivative integrates")
  (latexEnv := "lemma")
  (statement := /-- Let $f : \mathbb{R} \to \mathbb{R}$ be differentiable with $f(0) = 0$ and
    $|f'(u)| \le C |u|^{k}$ for all $u$, where $C \ge 0$.  Then
    $|f(s)| \le C |s|^{k+1}$ for all $s$. -/)
  (proof := /-- On the segment between $0$ and $s$, $|f'| \le C |s|^{k}$, so the mean value
    inequality gives $|f(s) - f(0)| \le C |s|^{k} |s|$. -/)]
theorem abs_le_mul_abs_pow_of_hasDerivAt {f f' : ℝ → ℝ} {C : ℝ} {k : ℕ}
    (hC : 0 ≤ C)
    (h₀ : f 0 = 0)
    (hf : ∀ u, HasDerivAt f (f' u) u)
    (hf' : ∀ u, |f' u| ≤ C * |u| ^ k)
    (s : ℝ) :
    |f s| ≤ C * |s| ^ (k + 1) := by
  have := (convex_Icc (-|s|) |s|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := C * |s| ^ k) (fun u _ => (hf u).hasDerivWithinAt) (fun u hu => (hf' u).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 hu) k) hC))
    (x := 0) (y := s) ⟨neg_nonpos.2 (abs_nonneg s), abs_nonneg s⟩ ⟨neg_abs_le s, le_abs_self s⟩
  simpa [h₀, pow_succ, mul_assoc] using this

/-- **The slope at a zero**: if `f(0) = 0` and `f` has derivative `d` at `0`, then
`f(y)/y → d` as `y → 0⁺`. -/
@[blueprint "lem:tendsto-div-nhdsGT-of-hasDerivAt"
  (title := "The slope at a zero")
  (latexEnv := "lemma")
  (statement := /-- If $f : \mathbb{R} \to \mathbb{R}$ vanishes at $0$ and has derivative $d$
    there, then $f(y)/y \to d$ as $y \to 0^{+}$. -/)
  (proof := /-- $f(y)/y$ is the difference quotient of $f$ at $0$. -/)]
theorem tendsto_div_nhdsGT_of_hasDerivAt {f : ℝ → ℝ} {d : ℝ}
    (h₀ : f 0 = 0)
    (hf : HasDerivAt f d 0) :
    Tendsto (fun y => f y / y) (𝓝[>] 0) (𝓝 d) := by
  simpa [h₀, div_eq_inv_mul] using hf.tendsto_slope_zero_right

/-- **Average growth from the limiting derivative**: if `u' → L` at `∞`, then `u(t)/t → L`. -/
@[blueprint "lem:tendsto-div-of-tendsto-deriv"
  (title := "Average growth from the limiting derivative")
  (latexEnv := "lemma")
  (statement := /-- Let $u$ have derivative $u'(t)$ at every $t > a$.  If $u'(t) \to L$ as
    $t \to \infty$, then $u(t)/t \to L$. -/)
  (proof := /-- Given $c > 0$, choose $T \ge \max(a + 1, 0)$ with $|u' - L| \le c/2$ on
    $[T, \infty)$.  By the mean value inequality,
    $|u(t) - Lt| \le |u(T) - LT| + \tfrac{c}{2}(t - T) \le ct$ for $t$ large, so
    $u(t) - Lt = o(t)$ and $u(t)/t = L + (u(t) - Lt)/t \to L$. -/)]
theorem tendsto_div_of_tendsto_deriv {u u' : ℝ → ℝ} {a L : ℝ}
    (hu : ∀ t ∈ Ioi a, HasDerivAt u (u' t) t)
    (hu' : Tendsto u' atTop (𝓝 L)) :
    Tendsto (fun t => u t / t) atTop (𝓝 L) := by
  have hv : (fun t => u t - L * t) =o[atTop] fun t => t := by
    refine IsLittleO.of_bound fun c hc => ?_
    -- from `T'` on, `|u' - L| ≤ c/2`, so `u - L t` moves by at most `c/2` per unit time
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 hu' (c / 2) (half_pos hc)
    set T' := max (max T (a + 1)) 0
    have hmvt (t : ℝ) (ht : T' ≤ t) :
        |(u t - L * t) - (u T' - L * T')| ≤ c / 2 * |t - T'| := by
      refine (convex_Icc T' t).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t => u t - L * t) (f' := fun t => u' t - L)
        (fun τ hτ => ((hu τ ?_).sub ((hasDerivAt_id' τ).const_mul L)).hasDerivWithinAt.congr_deriv
          (by ring)) (fun τ hτ => ?_) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
      · exact lt_of_lt_of_le (by linarith) ((le_max_right T (a + 1)).trans
          ((le_max_left _ _).trans hτ.1))
      · rw [Real.norm_eq_abs, ← Real.dist_eq]
        exact (hT τ ((le_max_left T (a + 1)).trans ((le_max_left _ _).trans hτ.1))).le
    -- for `t ≥ 2 |u(T') - L T'| / c`, the starting value is at most `c t / 2`
    filter_upwards [eventually_ge_atTop T', eventually_ge_atTop (2 * |u T' - L * T'| / c)]
      with t h1 h2
    have h3 := hmvt t h1
    rw [abs_of_nonneg (sub_nonneg.2 h1)] at h3
    have h4 : 2 * |u T' - L * T'| ≤ c * t := by rwa [div_le_iff₀' hc] at h2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ((le_max_right _ _).trans h1)]
    calc |u t - L * t| ≤ |u T' - L * T'| + c / 2 * (t - T') := by
          linarith [abs_sub_abs_le_abs_sub (u t - L * t) (u T' - L * T')]
      _ ≤ c * t := by
          linarith [mul_nonneg (half_pos hc).le (le_max_right _ _ : (0 : ℝ) ≤ T')]
  rw [← zero_add L]
  refine (hv.tendsto_div_nhds_zero.add_const L).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  field_simp
  ring

/-- **The gradient of a quadratic form**: `‖∂/∂x ⟪x, M x⟫‖ ≤ 2‖M‖‖x‖`. -/
@[blueprint "lem:norm-fderiv-inner-apply-self-le"
  (title := "Gradient of a quadratic form")
  (statement := /-- For a bounded operator $M$ on a real inner product space,
    $\bigl\|\partial_x \langle x, Mx \rangle\bigr\| \le 2\|M\|\|x\|$. -/)
  (proof := /-- The derivative is $z \mapsto \langle x, Mz \rangle + \langle z, Mx \rangle$;
    apply Cauchy--Schwarz to each term. -/)]
theorem norm_fderiv_inner_apply_self_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : E →L[ℝ] E) (x : E) :
    ‖fderiv ℝ (fun y => inner ℝ y (M y)) x‖ ≤ 2 * ‖M‖ * ‖x‖ := by
  have h : HasFDerivAt (fun y => inner ℝ y (M y))
      ((fderivInnerCLM ℝ (x, M x)).comp ((ContinuousLinearMap.id ℝ E).prod M)) x :=
    (hasFDerivAt_id x).inner ℝ M.hasFDerivAt
  rw [h.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, Real.norm_eq_abs]
  calc |inner ℝ x (M z) + inner ℝ z (M x)|
      ≤ ‖x‖ * ‖M z‖ + ‖z‖ * ‖M x‖ :=
        (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _)
          (abs_real_inner_le_norm _ _))
    _ ≤ ‖x‖ * (‖M‖ * ‖z‖) + ‖z‖ * (‖M‖ * ‖x‖) :=
        add_le_add (mul_le_mul_of_nonneg_left (M.le_opNorm z) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (M.le_opNorm x) (norm_nonneg _))
    _ = 2 * ‖M‖ * ‖x‖ * ‖z‖ := by ring

/-- **The gradient of a `Cⁿ` function is `Cᵐ`** for `m + 1 ≤ n`: `∇V` is `DV` followed by the
inverse of the Riesz isomorphism `H ≃ H*`. -/
@[blueprint "lem:contDiff-gradient"
  (title := "Smoothness of the gradient")
  (latexEnv := "lemma")
  (statement := /-- Let $V : H \to \mathbb{R}$ be $C^n$ on a real Hilbert space, and
    $m + 1 \le n$.  Then the gradient $\nabla V : H \to H$ is $C^m$. -/)
  (proof := /-- $\nabla V(x)$ is the vector that the Riesz isomorphism $H \to H^*$ maps to
    $DV(x)$.  So $\nabla V$ is $DV$, which is $C^m$, followed by the inverse of the Riesz
    isomorphism, a continuous linear map. -/)]
theorem ContDiff.gradient {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {V : H → ℝ} {m n : WithTop ℕ∞}
    (hV : ContDiff ℝ n V)
    (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (gradient V) :=
  (InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv.contDiff.comp (hV.fderiv_right hmn)

/-- **The gradient of a function `Cⁿ` on an open set is `Cᵐ` there** for `m + 1 ≤ n`. -/
@[blueprint "lem:contDiffOn-gradient-of-isOpen"
  (title := "Smoothness of the gradient on an open set")
  (latexEnv := "lemma")
  (statement := /-- Let $V : H \to \mathbb{R}$ on a real Hilbert space be $C^n$ on an open set
    $U \subseteq H$, and $m + 1 \le n$.  Then the gradient $\nabla V$ is $C^m$ on $U$. -/)
  (proof := /-- On the open set $U$ the derivative $DV$ is $C^m$, and $\nabla V$ is $DV$ followed
    by the inverse of the Riesz isomorphism, a continuous linear map, as in
    \cref{lem:contDiff-gradient}. -/)]
theorem ContDiffOn.gradient_of_isOpen {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {V : H → ℝ} {U : Set H} {m n : WithTop ℕ∞}
    (hV : ContDiffOn ℝ n V U)
    (hU : IsOpen U)
    (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (gradient V) U :=
  (InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (hV.fderiv_of_isOpen hU hmn)

/-- **The gradient of `-f`** is `-∇f`. -/
@[blueprint "lem:gradient-neg"
  (title := "The gradient of the negative")
  (latexEnv := "lemma")
  (statement := /-- Let $f : H \to \mathbb{K}$ on a Hilbert space over $\mathbb{K}$
    ($\mathbb{R}$ or $\mathbb{C}$).  For every $x \in H$, $\nabla(-f)(x) = -\nabla f(x)$. -/)
  (proof := /-- $D(-f)(x) = -Df(x)$, whether or not $f$ is differentiable at $x$, and the inverse
    of the Riesz isomorphism maps $-Df(x)$ to $-\nabla f(x)$. -/)]
theorem gradient_neg {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {f : H → 𝕜} {x : H} :
    gradient (-f) x = -gradient f x := by
  simp only [gradient, fderiv_neg, map_neg]

/-- **Fermat's rule for the gradient**: the gradient vanishes at a local minimizer. -/
@[blueprint "lem:isLocalMin-gradient-eq-zero"
  (title := "Fermat's rule for the gradient")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real Hilbert space, $E : X \to \mathbb{R}$, and $x^\star$ a local
    minimizer of $E$.  Then $\nabla E(x^\star) = 0$. -/)
  (proof := /-- $DE(x^\star) = 0$ by Fermat's rule (both sides vanish where $E$ is not
    differentiable), and $\nabla E(x^\star)$ is its image under the inverse of the Riesz
    isomorphism. -/)]
theorem IsLocalMin.gradient_eq_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {E : H → ℝ} {x : H} (h : IsLocalMin E x) :
    gradient E x = 0 := by
  simp [gradient, h.fderiv_eq_zero]

/-- **The derivative of `V` along its negative gradient** is `-‖∇V‖²`: along the negative gradient
flow `ẋ = -∇V(x)`, the Lie derivative of `V` is `-‖∇V‖²`. -/
@[blueprint "lem:fderiv-apply-neg-gradient"
  (title := "The derivative along the negative gradient")
  (latexEnv := "lemma")
  (statement := /-- Let $V : H \to \mathbb{R}$ on a real Hilbert space.  For every $y \in H$,
    $DV(y)\bigl(-\nabla V(y)\bigr) = -\|\nabla V(y)\|^2$. -/)
  (proof := /-- $DV(y)\, z = \langle \nabla V(y), z \rangle$ for every $z$ (both sides vanish
    where $V$ is not differentiable); take $z = -\nabla V(y)$. -/)]
theorem fderiv_apply_neg_gradient {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (V : H → ℝ) (y : H) :
    fderiv ℝ V y (-gradient V y) = -‖gradient V y‖ ^ 2 := by
  rw [map_neg, ← inner_gradient_left, real_inner_self_eq_norm_sq]

end InnerProduct

/-! ### Second derivatives along a segment

The Hessian of `E` at `z` is the derivative `fderiv ℝ (∇ E) z` of the gradient; curvature bounds
are written through its quadratic form. -/

section SecondOrder

open scoped RealInnerProductSpace Gradient

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- **The Hessian is self-adjoint**: if `E` is differentiable near `x` and `∇E` is differentiable
at `x`, then `D∇E(x)` is self-adjoint, the second derivative of `E` being symmetric. -/
@[blueprint "lem:differentiableAt-isSelfAdjoint-fderiv-gradient"
  (title := "The Hessian is self-adjoint")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real Hilbert space and $E : X \to \mathbb{R}$ differentiable on
    a neighborhood of $x \in X$, with $\nabla E$ differentiable at $x$.  Then the Hessian
    $\nabla^2 E(x) = D(\nabla E)(x)$ is self-adjoint:
    $\langle \nabla^2 E(x)\, u, v \rangle = \langle u, \nabla^2 E(x)\, v \rangle$ for all
    $u, v \in X$. -/)
  (proof := /-- Near $x$, $DE(y) = \langle \nabla E(y), \cdot \rangle$, so the second derivative
    of $E$ at $x$ is $D^2 E(x)\, u\, v = \langle \nabla^2 E(x)\, u, v \rangle$.  The second
    derivative of a function differentiable near $x$ and twice differentiable at $x$ is
    symmetric. -/)]
theorem DifferentiableAt.isSelfAdjoint_fderiv_gradient [CompleteSpace X] {E : X → ℝ} {x : X}
    (hE : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ E y)
    (hE₂ : DifferentiableAt ℝ (∇ E) x) :
    IsSelfAdjoint (fderiv ℝ (∇ E) x) := by
  -- near `x`, `DE(y) = ⟪∇E(y), ·⟫`, so `D²E(x) u v = ⟪D∇E(x) u, v⟫`, symmetric in `u, v`
  have hDE : ∀ᶠ y in 𝓝 x, HasFDerivAt E (innerSL ℝ (∇ E y)) y := hE.mono fun y hy => by
    convert hy.hasFDerivAt using 1
    ext v
    simp [inner_gradient_left]
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun u v => ?_
  have h := second_derivative_symmetric_of_eventually hDE
    ((innerSL ℝ).hasFDerivAt.comp x hE₂.hasFDerivAt) u v
  change ⟪fderiv ℝ (∇ E) x u, v⟫ = ⟪fderiv ℝ (∇ E) x v, u⟫ at h
  change ⟪fderiv ℝ (∇ E) x u, v⟫ = ⟪u, fderiv ℝ (∇ E) x v⟫
  rw [h, real_inner_comm]

-- Port: `../predictiveCoding/Research/Foundations/SecondOrder.lean`, `exists_averageHessian`
-- (line 118); restated without PC's `∇²` (here `fderiv ℝ (∇ E)`).  Proof there:
-- `H = ∫₀¹ D∇E(y + s (x - y)) ds`, the fundamental theorem of calculus along the segment, and the
-- mean value theorem for integrals (`exists_eq_const_mul_intervalIntegral_of_nonneg`).
/-- **The averaged Hessian**: for `E` twice continuously differentiable on an open set containing
the segment `[x, y]`, some self-adjoint `H` satisfies `∇E(x) - ∇E(y) = H (x - y)`, and in every
direction `w` its quadratic form is the Hessian's at some point of the segment.  So every bound
`ν ‖w‖² ≤ ⟪D∇E(z) w, w⟫ ≤ ℓ ‖w‖²` along the segment holds for `H`. -/
@[blueprint "lem:exists-averaged-hessian"
  (title := "The averaged Hessian")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real Hilbert space, $U \subseteq X$ open, $E : X \to \mathbb{R}$
    twice continuously differentiable on $U$, and $x, y \in X$ with the segment $[x, y]$ contained
    in $U$; write $\nabla^2 E(z) = D(\nabla E)(z)$.  Then there is a bounded self-adjoint
    operator $\bar H$ on $X$ with
    \[ \nabla E(x) - \nabla E(y) = \bar H (x - y) \]
    and, for every $w \in X$, some $z \in [x, y]$ with
    $\langle \bar H w, w \rangle = \langle \nabla^2 E(z) w, w \rangle$. -/)
  (proof := /-- Let $\gamma(s) = y + s (x - y)$ and
    $\bar H = \int_0^1 \nabla^2 E(\gamma(s))\, ds$, the integral of a continuous
    operator-valued function.  Each $\nabla^2 E(\gamma(s))$ is self-adjoint
    (\cref{lem:differentiableAt-isSelfAdjoint-fderiv-gradient}), hence so is $\bar H$.  The map
    $s \mapsto \nabla E(\gamma(s))$ has derivative
    $\nabla^2 E(\gamma(s)) (x - y)$, and the fundamental theorem of calculus gives
    $\nabla E(x) - \nabla E(y) = \bar H (x - y)$.  For $w \in X$,
    $\langle \bar H w, w \rangle = \int_0^1 \langle \nabla^2 E(\gamma(s)) w, w \rangle\, ds$ is
    the average of a continuous function on $[0, 1]$, which the mean value theorem for
    integrals attains at some $s$; take $z = \gamma(s)$. -/)]
theorem ContDiffOn.exists_averaged_hessian [CompleteSpace X] {E : X → ℝ} {U : Set X} {x y : X}
    (hE : ContDiffOn ℝ 2 E U)
    (hU : IsOpen U)
    (hseg : segment ℝ x y ⊆ U) :
    ∃ H ∈ selfAdjoint (X →L[ℝ] X), ∇ E x - ∇ E y = H (x - y) ∧
      ∀ w, ∃ z ∈ segment ℝ x y, ⟪H w, w⟫ = ⟪fderiv ℝ (∇ E) z w, w⟫ := by
  -- `∇E` is `C¹` on `U`: `DE` followed by the inverse Riesz isomorphism.
  have hgrad : ContDiffOn ℝ 1 (∇ E) U :=
    (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (hE.fderiv_of_isOpen hU (by norm_num))
  -- The Hessian `D∇E(z)` is self-adjoint on `U`.
  have hsymm : ∀ z ∈ U, IsSelfAdjoint (fderiv ℝ (∇ E) z) := fun z hz =>
    ((hgrad.differentiableOn one_ne_zero z hz).differentiableAt
      (hU.mem_nhds hz)).isSelfAdjoint_fderiv_gradient (eventually_of_mem (hU.mem_nhds hz)
        fun y hy => (hE.differentiableOn two_ne_zero y hy).differentiableAt (hU.mem_nhds hy))
  -- The segment, parametrized from `y` to `x`.
  set γ : ℝ → X := ⇑(AffineMap.lineMap (k := ℝ) y x)
  have hγseg : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ segment ℝ x y := fun s hs => by
    rw [segment_symm, segment_eq_image_lineMap]
    exact mem_image_of_mem _ hs
  have hγ : MapsTo γ (Icc 0 1) U := fun s hs => hseg (hγseg s hs)
  have hcont : ContinuousOn (fun s => fderiv ℝ (∇ E) (γ s)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (hgrad.continuousOn_fderiv_of_isOpen hU le_rfl).comp
      AffineMap.lineMap_continuous.continuousOn hγ
  have hcontv : ∀ v, ContinuousOn (fun s => fderiv ℝ (∇ E) (γ s) v) (uIcc 0 1) := fun v =>
    hcont.clm_apply continuousOn_const
  have hint : IntervalIntegrable (fun s => fderiv ℝ (∇ E) (γ s)) MeasureTheory.volume 0 1 :=
    hcont.intervalIntegrable
  -- `H = ∫₀¹ D∇E(γ s) ds`, with `⟪H v, w⟫ = ∫₀¹ ⟪D∇E(γ s) v, w⟫ ds`.
  set H := ∫ s in (0 : ℝ)..1, fderiv ℝ (∇ E) (γ s)
  have hform : ∀ v w, ⟪H v, w⟫ = ∫ s in (0 : ℝ)..1, ⟪fderiv ℝ (∇ E) (γ s) v, w⟫ := fun v w => by
    rw [ContinuousLinearMap.intervalIntegral_apply hint, real_inner_comm,
      ← innerSL_apply_apply ℝ,
      ← ContinuousLinearMap.intervalIntegral_comp_comm _ (hcontv v).intervalIntegrable]
    simp only [innerSL_apply_apply]
    exact intervalIntegral.integral_congr fun s _ => real_inner_comm _ _
  refine ⟨H, ?_, ?_, fun w => ?_⟩
  · -- Self-adjoint, as the integrand is.
    refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun v w => ?_
    change ⟪H v, w⟫ = ⟪v, H w⟫
    rw [real_inner_comm (H w) v, hform, hform]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    exact ((hsymm _ (hγ hs)).isSymmetric v w).trans (real_inner_comm _ _)
  · -- The fundamental theorem of calculus for `s ↦ ∇E(γ s)`, with derivative
    -- `D∇E(γ s) (x - y)`.
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s => ∇ E (γ s)) (fderiv ℝ (∇ E) (γ s) (x - y)) s := fun s hs => by
      rw [uIcc_of_le zero_le_one] at hs
      exact ((hgrad.differentiableOn one_ne_zero _ (hγ hs)).differentiableAt
        (hU.mem_nhds (hγ hs))).hasFDerivAt.comp_hasDerivAt s AffineMap.hasDerivAt_lineMap
    rw [ContinuousLinearMap.intervalIntegral_apply hint,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcontv _).intervalIntegrable]
    simp [γ]
  · -- The mean value theorem for integrals: the average of `⟪D∇E(γ s) w, w⟫` is attained.
    have hφ : ContinuousOn (fun s => ⟪fderiv ℝ (∇ E) (γ s) w, w⟫) (uIcc 0 1) :=
      (hcontv w).inner continuousOn_const
    obtain ⟨c, hc, hmean⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg
      (μ := MeasureTheory.volume) hφ (intervalIntegrable_const (c := (1 : ℝ)))
      fun _ _ => zero_le_one
    rw [uIcc_of_le zero_le_one] at hc
    simp only [mul_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmean
    exact ⟨γ c, hγseg c hc, (hform w w).trans hmean⟩

-- Port: `../predictiveCoding/Research/Foundations/ProximalGradient/Hierarchy.lean`,
-- `mul_integral_le_inner_gradient_sub` (line 169, private there; `F = ∇E` with `E` `C²` on `X`),
-- and `../predictiveCoding/Research/Foundations/ProximalGradient/RadialRates.lean`,
-- `inner_gradient_sub_eq_integral` (line 79).  Here a general field `F` differentiable on a
-- convex `C`, and the curvature bound only along rays inside `C`; the fundamental theorem of
-- calculus as an inequality (Mathlib `intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le`)
-- needs no continuity of `DF`.
/-- **Radial curvature integrates**: if `F` is differentiable on the convex set `C` and its
radial curvature from `x⋆ ∈ C` is at least `g`, `g(s) ≤ ⟪DF(x⋆ + s u) u, u⟫` for unit `u` and
`s ≥ 0`, then `‖x - x⋆‖ ∫₀^{‖x - x⋆‖} g ≤ ⟪F x - F x⋆, x - x⋆⟫` for every `x ∈ C`.  With `F = ∇E`
this is the integrated radial curvature bound.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remarks 8.9 (iv). -/
@[blueprint "ctds:fact:gradient-radial:convexity:integrated"
  (title := "Radial curvature integrates")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real inner product space, $C \subseteq X$ convex,
    $x^\star, x \in C$, $F : X \to X$ differentiable at every point of $C$, and
    $g : \mathbb{R} \to \mathbb{R}$ integrable on $[0, \|x - x^\star\|]$.  Assume
    \[ g(s) \le \bigl\langle DF(x^\star + s u)\, u, u \bigr\rangle \]
    for every unit vector $u$ and every $s \ge 0$ with $x^\star + s u \in C$.  Then
    \[ \|x - x^\star\| \int_0^{\|x - x^\star\|} g(s)\, ds \le
      \langle F(x) - F(x^\star), x - x^\star \rangle. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remarks~8.9 (iv). -/)
  (proof := /-- Let $r = \|x - x^\star\|$.  If $r = 0$ both sides vanish.  Otherwise let
    $u = (x - x^\star)/r$ and $\varphi(s) = \langle F(x^\star + s u), u \rangle$ on $[0, r]$;
    the points $x^\star + s u$ lie on the segment from $x^\star$ to $x$, hence in $C$.  The
    function $\varphi$ is continuous on $[0, r]$ with derivative
    $\varphi'(s) = \langle DF(x^\star + s u) u, u \rangle \ge g(s)$.  The fundamental theorem of
    calculus as an inequality gives $\int_0^r g \le \varphi(r) - \varphi(0)
    = \langle F(x) - F(x^\star), u \rangle$; multiply by $r$. -/)]
theorem mul_integral_le_inner_sub_of_radial_curvature {F : X → X} {C : Set X} {g : ℝ → ℝ}
    {xstar x : X}
    (hC : Convex ℝ C)
    (hxstar : xstar ∈ C)
    (hx : x ∈ C)
    (hF : ∀ z ∈ C, DifferentiableAt ℝ F z)
    (hg : IntervalIntegrable g MeasureTheory.volume 0 ‖x - xstar‖)
    (hcurv : ∀ u, ‖u‖ = 1 → ∀ s, 0 ≤ s → xstar + s • u ∈ C →
      g s ≤ ⟪fderiv ℝ F (xstar + s • u) u, u⟫) :
    ‖x - xstar‖ * ∫ s in 0..‖x - xstar‖, g s ≤ ⟪F x - F xstar, x - xstar⟫ := by
  set r := ‖x - xstar‖
  rcases (norm_nonneg (x - xstar)).eq_or_lt with h0 | hr
  · rw [show r = 0 from h0.symm, zero_mul, norm_eq_zero.1 h0.symm, inner_zero_right]
  -- The unit direction `u` from `x⋆` to `x`; the points `x⋆ + s u`, `s ∈ [0, r]`, lie in `C`.
  set u := r⁻¹ • (x - xstar)
  have hu : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  have hxu : x - xstar = r • u := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hmem : ∀ s ∈ Icc 0 r, xstar + s • u ∈ C := fun s hs => by
    rw [show xstar + s • u = xstar + (s / r) • (x - xstar) by
      simp only [u, smul_smul, div_eq_mul_inv]]
    exact hC.add_smul_sub_mem hxstar hx ⟨div_nonneg hs.1 hr.le, div_le_one_of_le₀ hs.2 hr.le⟩
  -- `φ(s) = ⟪F(x⋆ + s u), u⟫` has derivative `⟪DF(x⋆ + s u) u, u⟫ ≥ g(s)`.
  have hφ : ∀ s ∈ Icc 0 r, HasDerivAt (fun s : ℝ => ⟪F (xstar + s • u), u⟫)
      ⟪fderiv ℝ F (xstar + s • u) u, u⟫ s := fun s hs => by
    have h := ((hF _ (hmem s hs)).hasFDerivAt.comp_hasDerivAt s
      (((hasDerivAt_id s).smul_const u).const_add xstar)).inner ℝ (hasDerivAt_const s u)
    simp only [one_smul, inner_zero_right, zero_add] at h
    exact h
  have hftc := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hr.le
    (fun s hs => (hφ s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hφ s (Ioo_subset_Icc_self hs)).hasDerivWithinAt)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.le).1 hg)
    (fun s hs => hcurv u hu s hs.1.le (hmem s (Ioo_subset_Icc_self hs)))
  -- `φ(r) - φ(0) = ⟪F x - F x⋆, u⟫`; multiply by `r`.
  rw [zero_smul, add_zero, ← hxu, add_sub_cancel, ← inner_sub_left] at hftc
  calc r * ∫ s in 0..r, g s ≤ r * ⟪F x - F xstar, u⟫ := by gcongr
    _ = ⟪F x - F xstar, x - xstar⟫ := by rw [← real_inner_smul_right, ← hxu]

end SecondOrder

/-! ### Block operators on the `ℓ²` product -/

section Blocks

namespace ContinuousLinearMap

variable {𝕜 E₁ E₂ F₁ F₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
  [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁] [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂]

/-- **The block operator** `[[M₁₁, M₁₂], [M₂₁, M₂₂]]` from `WithLp 2 (E₁ × E₂)` to
`WithLp 2 (F₁ × F₂)`: `(x, y) ↦ (M₁₁ x + M₁₂ y, M₂₁ x + M₂₂ y)`.  The operator analogue of
`Matrix.fromBlocks`. -/
@[blueprint "def:continuousLinearMap-fromBlocks"
  (title := "Block operator on a product of inner product spaces")
  (statement := /-- For bounded linear maps $M_{11} : E_1 \to F_1$, $M_{12} : E_2 \to F_1$,
    $M_{21} : E_1 \to F_2$ and $M_{22} : E_2 \to F_2$ between inner product spaces, the
    \emph{block operator}
    \[ \begin{bmatrix} M_{11} & M_{12} \\ M_{21} & M_{22} \end{bmatrix} :
      E_1 \times E_2 \to F_1 \times F_2, \qquad
      (x, y) \mapsto (M_{11} x + M_{12} y,\ M_{21} x + M_{22} y), \]
    where both products carry the $\ell^2$ inner product
    $\langle (x, y), (x', y') \rangle = \langle x, x' \rangle + \langle y, y' \rangle$. -/)]
noncomputable def fromBlocks (M₁₁ : E₁ →L[𝕜] F₁) (M₁₂ : E₂ →L[𝕜] F₁) (M₂₁ : E₁ →L[𝕜] F₂)
    (M₂₂ : E₂ →L[𝕜] F₂) : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (F₁ × F₂) :=
  (WithLp.prodContinuousLinearEquiv 2 𝕜 F₁ F₂).symm.toContinuousLinearMap ∘L
    ((M₁₁.coprod M₁₂).prod (M₂₁.coprod M₂₂)) ∘L
      (WithLp.prodContinuousLinearEquiv 2 𝕜 E₁ E₂).toContinuousLinearMap

@[simp] lemma fromBlocks_apply (M₁₁ : E₁ →L[𝕜] F₁) (M₁₂ : E₂ →L[𝕜] F₁) (M₂₁ : E₁ →L[𝕜] F₂)
    (M₂₂ : E₂ →L[𝕜] F₂) (z : WithLp 2 (E₁ × E₂)) :
    fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ z =
      WithLp.toLp 2 (M₁₁ z.fst + M₁₂ z.snd, M₂₁ z.fst + M₂₂ z.snd) := rfl

/-- **The adjoint of a block operator is the block transpose of the adjoints**:
`[[M₁₁, M₁₂], [M₂₁, M₂₂]]† = [[M₁₁†, M₂₁†], [M₁₂†, M₂₂†]]`. -/
@[blueprint "lem:continuousLinearMap-adjoint-fromBlocks"
  (title := "The adjoint of a block operator")
  (latexEnv := "lemma")
  (statement := /-- For complete inner product spaces $E_1, E_2, F_1, F_2$ and a block operator
    (\cref{def:continuousLinearMap-fromBlocks}),
    \[ \begin{bmatrix} M_{11} & M_{12} \\ M_{21} & M_{22} \end{bmatrix}^{\dagger}
      = \begin{bmatrix} M_{11}^{\dagger} & M_{21}^{\dagger} \\
        M_{12}^{\dagger} & M_{22}^{\dagger} \end{bmatrix}. \] -/)
  (proof := /-- By uniqueness of the adjoint it suffices that the right-hand side $B$ satisfies
    $\langle M z, w \rangle = \langle z, B w \rangle$ for $z = (x, y)$, $w = (x', y')$.  Expand
    the $\ell^2$ inner product: $\langle M z, w \rangle = \langle M_{11} x + M_{12} y, x' \rangle
    + \langle M_{21} x + M_{22} y, y' \rangle$, and move each block to the other side by the
    defining property of its adjoint, then regroup by $x$ and $y$. -/)]
theorem adjoint_fromBlocks [CompleteSpace E₁] [CompleteSpace E₂] [CompleteSpace F₁]
    [CompleteSpace F₂] (M₁₁ : E₁ →L[𝕜] F₁) (M₁₂ : E₂ →L[𝕜] F₁) (M₂₁ : E₁ →L[𝕜] F₂)
    (M₂₂ : E₂ →L[𝕜] F₂) :
    adjoint (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂) =
      fromBlocks (adjoint M₁₁) (adjoint M₂₁) (adjoint M₁₂) (adjoint M₂₂) := by
  -- the block transpose of the adjoints satisfies the defining property of the adjoint
  refine ((eq_adjoint_iff _ _).2 fun w z => ?_).symm
  simp only [fromBlocks_apply, WithLp.prod_inner_apply, inner_add_left, inner_add_right,
    adjoint_inner_left, WithLp.fst, WithLp.snd]
  ring

end ContinuousLinearMap

end Blocks

/-! ### Calculus on the `ℓ²` product -/

section ProductCalculus

variable {X Λ X' Λ' : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ]
  [NormedAddCommGroup X'] [InnerProductSpace ℝ X'] [NormedAddCommGroup Λ']
  [InnerProductSpace ℝ Λ']

/-- The derivative on the `ℓ²` product is the sum of the partial derivatives:
`Dφ(z)(v, w) = Dₓφ(z) v + D_λφ(z) w`. -/
private lemma fderiv_withLp_prod_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : WithLp 2 (X × Λ) → F} {z : WithLp 2 (X × Λ)} (h : DifferentiableAt ℝ φ z)
    (p : WithLp 2 (X × Λ)) :
    fderiv ℝ φ z p = fderiv ℝ (fun x => φ (WithLp.toLp 2 (x, z.snd))) z.fst p.fst +
      fderiv ℝ (fun y => φ (WithLp.toLp 2 (z.fst, y))) z.snd p.snd := by
  -- each partial map is `φ` after `x ↦ (x, λ)` or `y ↦ (x, y)`, whose derivatives are the
  -- inclusions `v ↦ (v, 0)` and `w ↦ (0, w)`
  set e := (WithLp.prodContinuousLinearEquiv 2 ℝ X Λ).symm
  have hz : WithLp.toLp 2 (z.fst, z.snd) = z := rfl
  have h₁ := ((hz ▸ h).hasFDerivAt.comp z.fst
    (e.hasFDerivAt.comp z.fst (hasFDerivAt_prodMk_left z.fst z.snd))).fderiv
  have h₂ := ((hz ▸ h).hasFDerivAt.comp z.snd
    (e.hasFDerivAt.comp z.snd (hasFDerivAt_prodMk_right z.fst z.snd))).fderiv
  rw [show (fun x => φ (WithLp.toLp 2 (x, z.snd))) = φ ∘ e ∘ fun x => (x, z.snd) from rfl, h₁,
    show (fun y => φ (WithLp.toLp 2 (z.fst, y))) = φ ∘ e ∘ fun y => (z.fst, y) from rfl, h₂]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ← map_add]
  congr 1
  rw [Prod.mk_add_mk, add_zero, zero_add]
  rfl

/-- **The gradient on the `ℓ²` product splits into the partial gradients**: for `L : X → Λ → ℝ`
differentiable jointly at `z = (x, λ)` on `WithLp 2 (X × Λ)`,
`∇L(x, λ) = (∇ₓL(x, λ), ∇_λL(x, λ))`. -/
@[blueprint "lem:gradient-withLp-prod"
  (title := "The gradient on a product splits into the partial gradients")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ and $\Lambda$ be real Hilbert spaces and
    $L : X \times \Lambda \to \mathbb{R}$, where $X \times \Lambda$ carries the $\ell^2$ inner
    product $\langle (x, \lambda), (x', \lambda') \rangle = \langle x, x' \rangle
    + \langle \lambda, \lambda' \rangle$.  If $L$ is differentiable at $(x, \lambda)$, then
    \[ \nabla L(x, \lambda) = \bigl(\nabla_x L(x, \lambda),\ \nabla_\lambda L(x, \lambda)\bigr), \]
    where $\nabla_x L(x, \lambda)$ is the gradient of $L(\cdot, \lambda)$ at $x$ and
    $\nabla_\lambda L(x, \lambda)$ that of $L(x, \cdot)$ at $\lambda$. -/)
  (proof := /-- Write $D = DL(x, \lambda)$.  The partial derivatives are $D$ restricted to the
    directions $(v, 0)$ and $(0, w)$, by the chain rule through $v \mapsto (v, \lambda)$ and
    $w \mapsto (x, w)$, as in \cref{lem:fderiv-eq-fderiv-uncurry-comp-inl} and
    \cref{lem:fderiv-eq-fderiv-uncurry-comp-inr}.  For every direction $(v, w)$, linearity
    and the $\ell^2$ inner product give
    \[ D(v, w) = D(v, 0) + D(0, w) = \langle \nabla_x L, v \rangle
      + \langle \nabla_\lambda L, w \rangle
      = \bigl\langle (\nabla_x L, \nabla_\lambda L), (v, w) \bigr\rangle, \]
    so $(\nabla_x L, \nabla_\lambda L)$ represents $D$, and the gradient is the unique
    representing vector (Riesz). -/)]
theorem gradient_withLp_prod [CompleteSpace X] [CompleteSpace Λ] {L : X → Λ → ℝ}
    {z : WithLp 2 (X × Λ)}
    (hL : DifferentiableAt ℝ (fun w : WithLp 2 (X × Λ) => L w.fst w.snd) z) :
    gradient (fun w : WithLp 2 (X × Λ) => L w.fst w.snd) z =
      WithLp.toLp 2 (gradient (fun x => L x z.snd) z.fst, gradient (L z.fst) z.snd) := by
  -- the pair of partial gradients represents the derivative: `D(v, w) = ⟪∇ₓL, v⟫ + ⟪∇_λL, w⟫`
  refine (hasGradientAt_iff_hasFDerivAt.2 ?_).gradient
  convert hL.hasFDerivAt using 1
  ext p
  rw [fderiv_withLp_prod_apply hL p, InnerProductSpace.toDual_apply_apply,
    WithLp.prod_inner_apply]
  simp only [gradient, InnerProductSpace.toDual_symm_apply]
  rfl

/-- **The Jacobian of a field on the `ℓ²` product is the block operator of its partial
derivatives**: for `f : X → Λ → X'` and `g : X → Λ → Λ'` differentiable jointly at
`z = (x, λ)`, the derivative of `(x, λ) ↦ (f(x, λ), g(x, λ))` at `z` is
`[[Dₓf, D_λf], [Dₓg, D_λg]]`. -/
@[blueprint "lem:fderiv-withLp-prod-eq-fromBlocks"
  (title := "The Jacobian of a field on a product is a block operator")
  (latexEnv := "lemma")
  (statement := /-- Let $X, \Lambda, X', \Lambda'$ be real inner product spaces, with
    $\ell^2$ products, and let $f : X \times \Lambda \to X'$ and
    $g : X \times \Lambda \to \Lambda'$ be differentiable at $(x, \lambda)$.  Then the
    derivative of $(x, \lambda) \mapsto (f(x, \lambda), g(x, \lambda))$ at $(x, \lambda)$ is the
    block operator (\cref{def:continuousLinearMap-fromBlocks})
    \[ \begin{bmatrix} D_x f(x, \lambda) & D_\lambda f(x, \lambda) \\
      D_x g(x, \lambda) & D_\lambda g(x, \lambda) \end{bmatrix}, \]
    where $D_x f(x, \lambda)$ is the derivative of $f(\cdot, \lambda)$ at $x$, and similarly for
    the other blocks. -/)
  (proof := /-- The map is $(f, g)$ followed by the identification
    $X' \times \Lambda' \to \mathrm{WithLp}\ 2\ (X' \times \Lambda')$, a continuous linear
    equivalence, so its derivative is $(Df, Dg)$ followed by it.  For a direction $(v, w)$,
    linearity gives $Df(v, w) = Df(v, 0) + Df(0, w) = D_x f\, v + D_\lambda f\, w$, the partial
    derivatives being $Df$ restricted to the directions $(v, 0)$ and $(0, w)$ by the chain rule
    (\cref{lem:fderiv-eq-fderiv-uncurry-comp-inl},
    \cref{lem:fderiv-eq-fderiv-uncurry-comp-inr}); likewise for $g$.  This is the block operator
    applied to $(v, w)$. -/)]
theorem fderiv_withLp_prod_eq_fromBlocks {f : X → Λ → X'} {g : X → Λ → Λ'}
    {z : WithLp 2 (X × Λ)}
    (hf : DifferentiableAt ℝ (fun w : WithLp 2 (X × Λ) => f w.fst w.snd) z)
    (hg : DifferentiableAt ℝ (fun w : WithLp 2 (X × Λ) => g w.fst w.snd) z) :
    fderiv ℝ (fun w : WithLp 2 (X × Λ) => WithLp.toLp 2 (f w.fst w.snd, g w.fst w.snd)) z =
      ContinuousLinearMap.fromBlocks (fderiv ℝ (fun x => f x z.snd) z.fst)
        (fderiv ℝ (f z.fst) z.snd) (fderiv ℝ (fun x => g x z.snd) z.fst)
        (fderiv ℝ (g z.fst) z.snd) := by
  -- the field is `(f, g)` followed by the identification with the `ℓ²` product
  set e := (WithLp.prodContinuousLinearEquiv 2 ℝ X' Λ').symm
  have h := (e.hasFDerivAt.comp z (hf.hasFDerivAt.prodMk hg.hasFDerivAt)).fderiv
  ext p : 1
  rw [show (fun w : WithLp 2 (X × Λ) => WithLp.toLp 2 (f w.fst w.snd, g w.fst w.snd)) =
    e ∘ fun w => (f w.fst w.snd, g w.fst w.snd) from rfl, h]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.fromBlocks_apply, fderiv_withLp_prod_apply hf p,
    fderiv_withLp_prod_apply hg p]
  rfl

/-- **The chain rule for a field on the `ℓ²` product**: if `f` and `g` have derivatives `f'` and
`g'` at `p` on the product `X × Λ`, then `(x, λ) ↦ (f(x, λ), g(x, λ))` on `WithLp 2 (X × Λ)` has
derivative the block operator `[[f' ∘ ι₁, f' ∘ ι₂], [g' ∘ ι₁, g' ∘ ι₂]]` at `p`, where `ι₁`
and `ι₂` are the inclusions `v ↦ (v, 0)` and `w ↦ (0, w)`. -/
@[blueprint "lem:hasFDerivAt-withLp-prodMk"
  (title := "The derivative of a field on a product is a block operator")
  (latexEnv := "lemma")
  (statement := /-- Let $X, \Lambda, X', \Lambda'$ be real inner product spaces, and let
    $f : X \times \Lambda \to X'$ and $g : X \times \Lambda \to \Lambda'$ have derivatives $f'$
    and $g'$ at $p$.  Then the field $(x, \lambda) \mapsto (f(x, \lambda), g(x, \lambda))$, with
    $\ell^2$ products on both sides, has derivative at $p$ the block operator
    (\cref{def:continuousLinearMap-fromBlocks})
    \[ \begin{bmatrix} f' \circ \iota_1 & f' \circ \iota_2 \\
      g' \circ \iota_1 & g' \circ \iota_2 \end{bmatrix}, \]
    where $\iota_1 v = (v, 0)$ and $\iota_2 w = (0, w)$. -/)
  (proof := /-- The field is $(f, g)$ between the identifications of the $\ell^2$ products with
    the products, continuous linear equivalences, so by the chain rule its derivative at $p$ maps
    $(v, w)$ to $\bigl(f'(v, w), g'(v, w)\bigr)$.  By linearity
    $f'(v, w) = f'(\iota_1 v) + f'(\iota_2 w)$, and likewise for $g'$: this is the block operator
    applied to $(v, w)$. -/)]
theorem HasFDerivAt.withLp_prodMk {f : X × Λ → X'} {g : X × Λ → Λ'} {f' : X × Λ →L[ℝ] X'}
    {g' : X × Λ →L[ℝ] Λ'} {p : X × Λ}
    (hf : HasFDerivAt f f' p)
    (hg : HasFDerivAt g g' p) :
    HasFDerivAt (fun w : WithLp 2 (X × Λ) => WithLp.toLp 2 (f w.ofLp, g w.ofLp))
      (ContinuousLinearMap.fromBlocks (f' ∘L ContinuousLinearMap.inl ℝ X Λ)
        (f' ∘L ContinuousLinearMap.inr ℝ X Λ) (g' ∘L ContinuousLinearMap.inl ℝ X Λ)
        (g' ∘L ContinuousLinearMap.inr ℝ X Λ)) (WithLp.toLp 2 p) := by
  -- the field is `(f, g)` between the identifications of the `ℓ²` products with the products
  have h := (WithLp.prodContinuousLinearEquiv 2 ℝ X' Λ').symm.hasFDerivAt.comp (WithLp.toLp 2 p)
    ((hf.prodMk hg).comp (WithLp.toLp 2 p)
      (WithLp.prodContinuousLinearEquiv 2 ℝ X Λ).hasFDerivAt)
  refine h.congr_fderiv ?_
  -- `f'(v, w) = f'(v, 0) + f'(0, w)`, likewise for `g'`
  ext w : 1
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.fromBlocks_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk,
    add_zero, zero_add]
  rfl

end ProductCalculus
