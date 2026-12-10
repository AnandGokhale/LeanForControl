/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Contraction.Nonexpansive.RadialModulus
public import ControlLib.Analysis.DiniDeriv
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Order.SaddlePoint
public import Architect
import ControlLib.Contraction.Nonexpansive.Dichotomy
import ControlLib.Contraction.Nonexpansive.Monotonicity
import ControlLib.Contraction.Properties.Equilibrium
import ControlLib.Contraction.Systems.ContractionBound
import ControlLib.ODEs.ComparisonLemma
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Saddle-point gradient flows

For a saddle function `L : X → Λ → ℝ` on real inner product spaces, convex in `x` and concave in
`y`, the saddle-point gradient dynamics descend in `x` and ascend in `y`:
`ẋ = -∇ₓL(x, y)`, `ẏ = ∇_y L(x, y)`.  The state is `z = (x, y) ∈ WithLp 2 (X × Λ)`, the product
with the Euclidean (`ℓ₂`) combination of the two norms, and the vector field is `saddleField L`.
Each result takes a time-invariant `ContinuousSystem` whose vector field is `saddleField L`
(hypothesis `hF`).

* `saddleField` — the saddle vector field;
* `SaddleFlow.saddleField_eq_zero_iff` — its zeros are the saddle points of a convex–concave `L`;
* `SaddleFlow.isInfinitesimallyContractingOn_of_convexOn` — for convex–concave `L` the flow is
  infinitesimally nonexpansive; hence the dichotomy between unbounded trajectories and bounded
  ones with stable saddle points, nonincreasing distances and speed;
* radial curvature: a lower bound `g` on the pointwise saddle curvature gives
  `D⁺‖z(t) - z⋆‖ ≤ -G(‖z(t) - z⋆‖)`, linear–exponential decay under local curvature, and a
  unique globally asymptotically stable saddle point when `G > 0`;
* `SaddleFlow.isInfinitesimallyContractingOn_of_strongConvexOn` — for `L` `νₓ`-strongly convex
  in `x` and `νy`-strongly concave in `y` the flow is strongly infinitesimally contracting with
  rate `min νₓ νy`; the saddle point is unique and globally exponentially stable.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory

open scoped Gradient RealInnerProductSpace

variable {X Λ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ] [CompleteSpace Λ]

/-- **The saddle-point vector field** of `L : X → Λ → ℝ`: on `z = (x, y)`,
`F_S(x, y) = (-∇ₓL(x, y), ∇_y L(x, y))`, descent in `x` and ascent in `y`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 8.3.2,
equation (8.11). -/
@[blueprint "ctds:eq:saddle-flow"
  (title := "Saddle-point vector field")
  (statement := /-- Let $X$, $\Lambda$ be real Hilbert spaces and
    $\mathcal{L} : X \times \Lambda \to \mathbb{R}$.  The \emph{saddle-point vector field} on
    $X \times \Lambda$, with the Euclidean product norm
    $\|(x, y)\| = (\|x\|^2 + \|y\|^2)^{1/2}$, is
    \[ \mathsf{F}_{\mathrm{S}}(x, y) =
      \begin{bmatrix} -\nabla_x \mathcal{L}(x, y) \\ \nabla_y \mathcal{L}(x, y) \end{bmatrix}, \]
    where $\nabla_x \mathcal{L}(x, y)$ is the gradient of $\mathcal{L}(\cdot, y)$ at $x$ and
    $\nabla_y \mathcal{L}(x, y)$ that of $\mathcal{L}(x, \cdot)$ at $y$.  The
    \emph{saddle-point gradient dynamics} are $\dot z = \mathsf{F}_{\mathrm{S}}(z)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Section~8.3.2,
    equation~(8.11). -/)]
noncomputable def saddleField (L : X → Λ → ℝ) (z : WithLp 2 (X × Λ)) : WithLp 2 (X × Λ) :=
  WithLp.toLp 2 (-∇ (fun x => L x z.snd) z.fst, ∇ (L z.fst) z.snd)

namespace SaddleFlow

variable {Y : Type*} {s : ContinuousSystem (WithLp 2 (X × Λ)) Unit Y} {L : X → Λ → ℝ}

/-- **The equilibria of the saddle-point flow are the saddle points**: for `L` convex in `x` at
`y⋆` and concave in `y` at `x⋆`, differentiable in each variable there, `(x⋆, y⋆)` is a zero of
the saddle field if and only if it is a saddle point,
`L(x⋆, y) ≤ L(x⋆, y⋆) ≤ L(x, y⋆)` for all `x`, `y`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 8.3.2,
equation (8.12). -/
@[blueprint "ctds:eq:saddle-point:equilibria"
  (title := "Equilibria of the saddle-point flow are saddle points")
  (latexEnv := "lemma")
  (statement := /-- Let $\mathcal{L}(\cdot, y^\star)$ be convex and differentiable at $x^\star$
    and $\mathcal{L}(x^\star, \cdot)$ concave and differentiable at $y^\star$.  Then
    $\mathsf{F}_{\mathrm{S}}(x^\star, y^\star) = 0$ (\cref{ctds:eq:saddle-flow}) if and only if
    $(x^\star, y^\star)$ is a saddle point of $\mathcal{L}$:
    \[ \mathcal{L}(x^\star, y) \le \mathcal{L}(x^\star, y^\star) \le \mathcal{L}(x, y^\star)
      \qquad \text{for all } x \in X,\ y \in \Lambda. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Section~8.3.2,
    equation~(8.12). -/)
  (proof := /-- $\mathsf{F}_{\mathrm{S}}(x^\star, y^\star) = 0$ means
    $\nabla_x \mathcal{L}(x^\star, y^\star) = 0$ and $\nabla_y \mathcal{L}(x^\star, y^\star) = 0$,
    which is equivalent to the saddle inequality
    (\cref{thm:isSaddlePointOn-univ-iff-gradient-eq-zero}): a saddle point is critical by the
    Fermat rule, and conversely $x^\star$ is a critical point of the convex
    $\mathcal{L}(\cdot, y^\star)$, hence a minimizer, and $y^\star$ a critical point of the
    concave $\mathcal{L}(x^\star, \cdot)$, hence a maximizer. -/)]
theorem saddleField_eq_zero_iff {xstar : X} {ystar : Λ}
    (hconv : ConvexOn ℝ univ fun x => L x ystar)
    (hconc : ConcaveOn ℝ univ (L xstar))
    (hdx : DifferentiableAt ℝ (fun x => L x ystar) xstar)
    (hdy : DifferentiableAt ℝ (L xstar) ystar) :
    saddleField L (WithLp.toLp 2 (xstar, ystar)) = 0 ↔
      IsSaddlePointOn univ univ L xstar ystar := by
  rw [isSaddlePointOn_univ_iff_gradient_eq_zero hconv hconc hdx hdy, saddleField,
    ← WithLp.toLp_zero, (WithLp.toLp_injective 2).eq_iff]
  simp

/-! ## Convex–concave saddle functions: nonexpansivity -/

omit [CompleteSpace X] [CompleteSpace Λ] in
/-- A jointly differentiable `L` is differentiable in `x`. -/
private lemma differentiableAt_left
    (hL : Differentiable ℝ fun z : WithLp 2 (X × Λ) => L z.fst z.snd) (x : X) (y : Λ) :
    DifferentiableAt ℝ (fun x => L x y) x :=
  (hL _).comp x ((WithLp.prodContinuousLinearEquiv 2 ℝ X Λ).symm.differentiableAt.comp x
    (differentiableAt_id.prodMk (differentiableAt_const y)))

omit [CompleteSpace X] [CompleteSpace Λ] in
/-- A jointly differentiable `L` is differentiable in `y`. -/
private lemma differentiableAt_right
    (hL : Differentiable ℝ fun z : WithLp 2 (X × Λ) => L z.fst z.snd) (x : X) (y : Λ) :
    DifferentiableAt ℝ (L x) y :=
  (hL _).comp y ((WithLp.prodContinuousLinearEquiv 2 ℝ X Λ).symm.differentiableAt.comp y
    ((differentiableAt_const x).prodMk differentiableAt_id))

/-- **The monotonicity inequality of the saddle field**: for `L` differentiable,
`νₓ`-strongly convex in `x` and `νy`-strongly concave in `y`,
`⟪F_S(z) - F_S(z'), z - z'⟫ ≤ -νₓ ‖x - x'‖² - νy ‖y - y'‖²`. -/
private lemma inner_saddleField_sub_le {νₓ νy : ℝ}
    (hL : Differentiable ℝ fun z : WithLp 2 (X × Λ) => L z.fst z.snd)
    (hconv : ∀ y, StrongConvexOn univ νₓ fun x => L x y)
    (hconc : ∀ x, StrongConcaveOn univ νy (L x))
    (z z' : WithLp 2 (X × Λ)) :
    ⟪saddleField L z - saddleField L z', z - z'⟫ ≤
      -(νₓ * ‖z.fst - z'.fst‖ ^ 2) - νy * ‖z.snd - z'.snd‖ ^ 2 := by
  obtain ⟨x, y⟩ := z
  obtain ⟨x', y'⟩ := z'
  -- `-L(x, ·)` is strongly convex with gradient `-∇_y L(x, ·)`
  have hneg : ∀ (a : X) (b : Λ), ∇ (-L a) b = -∇ (L a) b := fun a b => by
    simp [gradient, Pi.neg_def]
  -- the first-order strong convexity inequalities in `x`, at `(x, y)` and `(x', y')`
  have h1 := (hconv y).add_inner_gradient_add_le (mem_univ x) (differentiableAt_left hL x y)
    (mem_univ x')
  have h2 := (hconv y').add_inner_gradient_add_le (mem_univ x') (differentiableAt_left hL x' y')
    (mem_univ x)
  -- and in `y`, for `-L`, at `(x, y)` and `(x', y')`
  have h3 := StrongConvexOn.add_inner_gradient_add_le (f := -L x) (hconc x).neg (mem_univ y)
    (differentiableAt_right hL x y).neg (mem_univ y')
  have h4 := StrongConvexOn.add_inner_gradient_add_le (f := -L x') (hconc x').neg (mem_univ y')
    (differentiableAt_right hL x' y').neg (mem_univ y)
  rw [hneg] at h3 h4
  simp only [Pi.neg_apply, inner_neg_left] at h3 h4
  simp only [saddleField, WithLp.prod_inner_apply, WithLp.toLp_fst, WithLp.toLp_snd,
    inner_neg_left, inner_sub_left, inner_sub_right] at h1 h2 h3 h4 ⊢
  rw [norm_sub_rev x' x] at h1
  rw [norm_sub_rev y' y] at h3
  linarith

/-- For `L` differentiable, `νₓ`-strongly convex in `x` and `νy`-strongly concave in `y`,
`osL(F_S) ≤ -min νₓ νy`. -/
private lemma oneSidedLipschitz_saddleField_le {νₓ νy : ℝ}
    (hL : Differentiable ℝ fun z : WithLp 2 (X × Λ) => L z.fst z.snd)
    (hconv : ∀ y, StrongConvexOn univ νₓ fun x => L x y)
    (hconc : ∀ x, StrongConcaveOn univ νy (L x)) :
    oneSidedLipschitz univ (saddleField L) ≤ ((-min νₓ νy : ℝ) : EReal) := by
  refine (oneSidedLipschitz_le_iff_inner _).2 fun z _ z' _ =>
    (inner_saddleField_sub_le hL hconv hconc z z').trans ?_
  -- `νₓ a² + νy b² ≥ min νₓ νy (a² + b²)`, with `‖z - z'‖² = a² + b²`
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd]
  nlinarith [mul_nonneg (sub_nonneg.2 (min_le_left νₓ νy)) (sq_nonneg ‖z.fst - z'.fst‖),
    mul_nonneg (sub_nonneg.2 (min_le_right νₓ νy)) (sq_nonneg ‖z.snd - z'.snd‖)]

/-- For `L` differentiable and convex–concave, `osL(F_S) ≤ 0`. -/
private lemma oneSidedLipschitz_saddleField_nonpos
    (hL : Differentiable ℝ fun z : WithLp 2 (X × Λ) => L z.fst z.snd)
    (hconv : ∀ y, ConvexOn ℝ univ fun x => L x y)
    (hconc : ∀ x, ConcaveOn ℝ univ (L x)) :
    oneSidedLipschitz univ (saddleField L) ≤ 0 := by
  simpa using oneSidedLipschitz_saddleField_le hL (fun y => strongConvexOn_zero.2 (hconv y))
    (fun x => strongConcaveOn_zero.2 (hconc x))

/-- A saddle point is a zero of the saddle field: `x⋆` minimizes `L(·, y⋆)` and `y⋆` maximizes
`L(x⋆, ·)`, so both partial derivatives vanish (Fermat). -/
private lemma saddleField_eq_zero_of_isSaddlePointOn {z : WithLp 2 (X × Λ)}
    (hsaddle : IsSaddlePointOn univ univ L z.fst z.snd) :
    saddleField L z = 0 := by
  have hmin : IsMinOn (fun x => L x z.snd) univ z.fst := fun x _ =>
    hsaddle x (mem_univ x) z.snd (mem_univ _)
  have hmax : IsMaxOn (L z.fst) univ z.snd := fun y _ =>
    hsaddle z.fst (mem_univ _) y (mem_univ y)
  simp [saddleField, gradient, (hmin.isLocalMin univ_mem).fderiv_eq_zero,
    (hmax.isLocalMax univ_mem).fderiv_eq_zero]

/-- For `L` differentiable, the saddle field is the gradient of `L` with its `x`-block negated:
`F_S = A ∘ ∇L` with `A(a, b) = (-a, b)` (`gradient_withLp_prod`). -/
private lemma saddleField_eq_comp
    (hL : Differentiable ℝ fun z : WithLp 2 (X × Λ) => L z.fst z.snd) :
    saddleField L = ((WithLp.prodContinuousLinearEquiv 2 ℝ X Λ).symm : X × Λ →L[ℝ] _).comp
      (((-ContinuousLinearMap.fst ℝ X Λ).prod (ContinuousLinearMap.snd ℝ X Λ)).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ X Λ : WithLp 2 (X × Λ) →L[ℝ] X × Λ)) ∘
      ∇ fun z : WithLp 2 (X × Λ) => L z.fst z.snd :=
  funext fun z => by
    rw [Function.comp_apply, gradient_withLp_prod (hL z)]
    rfl

/-- For `L` continuously differentiable, the saddle field is continuous. -/
private lemma continuous_saddleField
    (hL : ContDiff ℝ 1 fun z : WithLp 2 (X × Λ) => L z.fst z.snd) :
    Continuous (saddleField L) := by
  rw [saddleField_eq_comp (hL.differentiable one_ne_zero)]
  exact (ContinuousLinearMap.continuous _).comp (hL.gradient (m := 0) le_rfl).continuous

/-- **Convex–concave saddle functions give nonexpansive saddle flows**: for `L` differentiable,
convex in `x` for each `y` and concave in `y` for each `x`, the saddle-point flow is
infinitesimally nonexpansive in the Euclidean product norm.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.12. -/
@[blueprint "ctds:cor:saddle-nonexpansive-hierarchy:nonexpansive"
  (title := "Convex--concave saddle-point flows are nonexpansive")
  (statement := /-- Let $\mathcal{L} : X \times \Lambda \to \mathbb{R}$ be differentiable,
    convex in $x$ for each $y$ and concave in $y$ for each $x$.  Then the saddle-point flow
    $\dot z = \mathsf{F}_{\mathrm{S}}(z)$ (\cref{ctds:eq:saddle-flow}) is infinitesimally
    nonexpansive (\cref{def:continuousSystem-isInfinitesimallyContractingOn} with rate $0$):
    $\operatorname{osL}(\mathsf{F}_{\mathrm{S}}) \le 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~8.12. -/)
  (proof := /-- Let $z = (x, y)$ and $z' = (x', y')$.  The first-order convexity inequality
    (\cref{ctds:lemma:convexity+Demidovich:C1-iff-C3} with $\nu = 0$) for $\mathcal{L}(\cdot, y)$
    at $x$ and for $\mathcal{L}(\cdot, y')$ at $x'$, added, give
    $\mathcal{L}(x', y) + \mathcal{L}(x, y') \ge \mathcal{L}(x, y) + \mathcal{L}(x', y')
    + \langle \nabla_x \mathcal{L}(x, y) - \nabla_x \mathcal{L}(x', y'), x' - x \rangle$; the
    first-order concavity inequality for $\mathcal{L}(x, \cdot)$ at $y$ and for
    $\mathcal{L}(x', \cdot)$ at $y'$, added, give
    $\mathcal{L}(x, y') + \mathcal{L}(x', y) \le \mathcal{L}(x, y) + \mathcal{L}(x', y')
    + \langle \nabla_y \mathcal{L}(x, y) - \nabla_y \mathcal{L}(x', y'), y' - y \rangle$.  The two
    left-hand sides agree, so
    $\langle \mathsf{F}_{\mathrm{S}}(z) - \mathsf{F}_{\mathrm{S}}(z'), z - z' \rangle \le 0$, the
    inner product of the product splitting into the two blocks.  This is
    $\operatorname{osL}(\mathsf{F}_{\mathrm{S}}) \le 0$, and the field is the same at every
    time (\cref{lem:continuousSystem-isInfinitesimallyContractingOn-of-oneSidedLipschitz-le}).
    It is the case $\nu_x = \nu_y = 0$ of the computation in
    \cref{ctds:thm:saddle-contractivity:contracting}. -/)]
theorem isInfinitesimallyContractingOn_of_convexOn
    (hF : ∀ t z, s.F t z () = saddleField L z)
    (hL : Differentiable ℝ fun z : WithLp 2 (X × Λ) => L z.fst z.snd)
    (hconv : ∀ y, ConvexOn ℝ univ fun x => L x y)
    (hconc : ∀ x, ConcaveOn ℝ univ (L x)) :
    s.IsInfinitesimallyContractingOn (fun _ => ()) univ 0 :=
  ContinuousSystem.isInfinitesimallyContractingOn_of_oneSidedLipschitz_le hF
    (by simpa using oneSidedLipschitz_saddleField_nonpos hL hconv hconc)

/-- **Without a saddle point every trajectory is unbounded**: for `L` continuously
differentiable and convex–concave on finite-dimensional spaces, with no saddle point, every
trajectory of the saddle-point flow on `[t₀, ∞)` is unbounded.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.12. -/
@[blueprint "ctds:cor:saddle-nonexpansive-hierarchy:unbounded"
  (title := "Saddle-point flows without a saddle point have unbounded trajectories")
  (statement := /-- Let $X$, $\Lambda$ be finite-dimensional and
    $\mathcal{L} : X \times \Lambda \to \mathbb{R}$ continuously differentiable, convex in $x$
    and concave in $y$.  If $\mathcal{L}$ has no saddle point, every trajectory of
    $\dot z = \mathsf{F}_{\mathrm{S}}(z)$ on $[t_0, \infty)$ is unbounded.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~8.12. -/)
  (proof := /-- The equilibria are the saddle points (\cref{ctds:eq:saddle-point:equilibria}),
    so there are none.  The field is continuous and nonexpansive on the closed convex forward
    invariant set $X \times \Lambda$
    (\cref{ctds:cor:saddle-nonexpansive-hierarchy:nonexpansive}), with forward complete
    solutions (\cref{ctds:thm:osL-well-posedness:iii:exists}), so the Dichotomy Theorem
    (\cref{ctds:thm:dichotomy:C1}) applies. -/)]
theorem not_isBounded_image [FiniteDimensional ℝ X] [FiniteDimensional ℝ Λ]
    {z : ℝ → WithLp 2 (X × Λ)} {t₀ : ℝ}
    (hF : ∀ t z, s.F t z () = saddleField L z)
    (hL : ContDiff ℝ 1 fun z : WithLp 2 (X × Λ) => L z.fst z.snd)
    (hconv : ∀ y, ConvexOn ℝ univ fun x => L x y)
    (hconc : ∀ x, ConcaveOn ℝ univ (L x))
    (hsaddle : ∀ x y, ¬ IsSaddlePointOn univ univ L x y)
    (hz : s.IsTrajectoryOn (fun _ => ()) z (Ici t₀)) :
    ¬ Bornology.IsBounded (z '' Ici t₀) := by
  have hd := hL.differentiable one_ne_zero
  have hosL := oneSidedLipschitz_saddleField_nonpos hd hconv hconc
  have hosL' : ∀ t, oneSidedLipschitz univ (s.vectorField (fun _ => ()) t) ≤
      ((0 : ℝ) : EReal) := fun t => by
    rw [ContinuousSystem.vectorField_eq_of_timeInvariant hF]
    exact_mod_cast hosL
  -- solutions from time `0` exist on `[0, ∞)` and agree with every segment from the same state
  have hcomplete : s.IsForwardCompleteOn (fun _ => ()) 0 univ := by
    intro t₁ w _ hw _
    obtain ⟨y, hy, hy₀⟩ := ContinuousSystem.exists_isTrajectoryOn_Ici_of_oneSidedLipschitz_le
      (b := fun _ => 0) (ContinuousSystem.continuous_uncurry_vectorField_of_timeInvariant hF
        (continuous_saddleField hL)).continuousOn continuousOn_const
      (fun t _ => hosL' t) le_rfl (w 0)
    exact ⟨y, hy, ContinuousSystem.IsTrajectoryOn.eqOn_of_oneSidedLipschitz_le
      (p := RegularPairing.ofNorm _) (b := fun _ => 0) continuousOn_const (fun r _ => hosL' r)
      (hy.mono Icc_subset_Ici_self) hw hy₀⟩
  -- the equilibria are the saddle points: there are none
  refine ContinuousSystem.IsTrajectoryOn.not_isBounded_image_of_equilibria_eq_empty hF isOpen_univ
    (continuous_saddleField hL).continuousOn subset_rfl hosL isClosed_univ convex_univ
    (fun _ _ _ _ _ _ _ => mem_univ _) hcomplete
    (eq_empty_of_forall_notMem fun w ⟨_, hw⟩ => hsaddle w.fst w.snd ?_) hz (mem_univ _)
  exact (saddleField_eq_zero_iff (hconv _) (hconc _) (differentiableAt_left hd _ _)
    (differentiableAt_right hd _ _)).1 hw

/-- **With a saddle point every trajectory is bounded**: for `L` differentiable and
convex–concave with a saddle point, every trajectory of the saddle-point flow on `[t₀, ∞)` is
bounded.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.12. -/
@[blueprint "ctds:cor:saddle-nonexpansive-hierarchy:bounded"
  (title := "Saddle-point flows with a saddle point have bounded trajectories")
  (statement := /-- Let $\mathcal{L} : X \times \Lambda \to \mathbb{R}$ be differentiable,
    convex in $x$ and concave in $y$, with a saddle point $(x^\star, y^\star)$.  Every trajectory
    of $\dot z = \mathsf{F}_{\mathrm{S}}(z)$ on $[t_0, \infty)$ is bounded.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~8.12. -/)
  (proof := /-- The saddle point is an equilibrium (\cref{ctds:eq:saddle-point:equilibria}) and
    the flow is nonexpansive (\cref{ctds:cor:saddle-nonexpansive-hierarchy:nonexpansive}), so
    \cref{ctds:thm:dichotomy:C2} applies. -/)]
theorem isBounded_image {z : ℝ → WithLp 2 (X × Λ)} {t₀ : ℝ} {xstar : X} {ystar : Λ}
    (hF : ∀ t z, s.F t z () = saddleField L z)
    (hL : Differentiable ℝ fun z : WithLp 2 (X × Λ) => L z.fst z.snd)
    (hconv : ∀ y, ConvexOn ℝ univ fun x => L x y)
    (hconc : ∀ x, ConcaveOn ℝ univ (L x))
    (hsaddle : IsSaddlePointOn univ univ L xstar ystar)
    (hz : s.IsTrajectoryOn (fun _ => ()) z (Ici t₀)) :
    Bornology.IsBounded (z '' Ici t₀) :=
  hz.isBounded_image_of_equilibria_nonempty hF (oneSidedLipschitz_saddleField_nonpos hL hconv hconc)
    (fun _ _ _ _ _ _ _ => mem_univ _)
    ⟨_, mem_univ _, saddleField_eq_zero_of_isSaddlePointOn (z := WithLp.toLp 2 (xstar, ystar))
      hsaddle⟩ (mem_univ _)

/-- **Every saddle point is stable**: for `L` differentiable and convex–concave, every saddle
point is a stable equilibrium of the saddle-point flow.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.12. -/
@[blueprint "ctds:cor:saddle-nonexpansive-hierarchy:stable"
  (title := "Saddle points are stable")
  (statement := /-- Let $\mathcal{L} : X \times \Lambda \to \mathbb{R}$ be differentiable,
    convex in $x$ and concave in $y$.  Every saddle point $(x^\star, y^\star)$ of $\mathcal{L}$
    is a stable equilibrium of $\dot z = \mathsf{F}_{\mathrm{S}}(z)$
    (\cref{def:continuousSystem-stable}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~8.12. -/)
  (proof := /-- The saddle point is an equilibrium (\cref{ctds:eq:saddle-point:equilibria}), the
    flow is nonexpansive on the forward invariant set $X \times \Lambda$
    (\cref{ctds:cor:saddle-nonexpansive-hierarchy:nonexpansive}), and
    \cref{ctds:thm:monotonicity:iii:stable} applies. -/)]
theorem stable {xstar : X} {ystar : Λ}
    (hF : ∀ t z, s.F t z () = saddleField L z)
    (hL : Differentiable ℝ fun z : WithLp 2 (X × Λ) => L z.fst z.snd)
    (hconv : ∀ y, ConvexOn ℝ univ fun x => L x y)
    (hconc : ∀ x, ConcaveOn ℝ univ (L x))
    (hsaddle : IsSaddlePointOn univ univ L xstar ystar) :
    s.Stable (WithLp.toLp 2 (xstar, ystar)) :=
  ContinuousSystem.stableOn_of_oneSidedLipschitz_nonpos hF
    (oneSidedLipschitz_saddleField_nonpos hL hconv hconc) (fun _ _ _ _ _ _ _ => mem_univ _)
    (mem_univ _) (saddleField_eq_zero_of_isSaddlePointOn hsaddle)

/-- **Distances between solutions of a convex–concave saddle flow are nonincreasing.**

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.12. -/
@[blueprint "ctds:cor:saddle-nonexpansive-hierarchy:distance"
  (title := "Distances between saddle-point flow solutions do not increase")
  (statement := /-- Let $\mathcal{L} : X \times \Lambda \to \mathbb{R}$ be differentiable,
    convex in $x$ and concave in $y$.  Any two trajectories $z, w$ of
    $\dot z = \mathsf{F}_{\mathrm{S}}(z)$ on $[t_0, t_1]$ have nonincreasing distance
    $t \mapsto \|z(t) - w(t)\|$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~8.12. -/)
  (proof := /-- The flow is nonexpansive
    (\cref{ctds:cor:saddle-nonexpansive-hierarchy:nonexpansive}), and
    \cref{ctds:thm:monotonicity:i} applies. -/)]
theorem antitoneOn_norm_sub {z w : ℝ → WithLp 2 (X × Λ)} {t₀ t₁ : ℝ}
    (hF : ∀ t z, s.F t z () = saddleField L z)
    (hL : Differentiable ℝ fun z : WithLp 2 (X × Λ) => L z.fst z.snd)
    (hconv : ∀ y, ConvexOn ℝ univ fun x => L x y)
    (hconc : ∀ x, ConcaveOn ℝ univ (L x))
    (hz : s.IsTrajectoryOn (fun _ => ()) z (Icc t₀ t₁))
    (hw : s.IsTrajectoryOn (fun _ => ()) w (Icc t₀ t₁)) :
    AntitoneOn (fun t => ‖z t - w t‖) (Icc t₀ t₁) :=
  (isInfinitesimallyContractingOn_of_convexOn hF hL hconv hconc).antitoneOn_norm_sub hz hw
    (mapsTo_univ _ _) (mapsTo_univ _ _)

/-- **The speed of a convex–concave saddle flow is nonincreasing**: `t ↦ ‖F_S(z(t))‖` is
nonincreasing along every trajectory, for `L` continuously differentiable.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.12. -/
@[blueprint "ctds:cor:saddle-nonexpansive-hierarchy:speed"
  (title := "The speed of a saddle-point flow does not increase")
  (statement := /-- Let $\mathcal{L} : X \times \Lambda \to \mathbb{R}$ be continuously
    differentiable, convex in $x$ and concave in $y$.  Along every trajectory $z$ of
    $\dot z = \mathsf{F}_{\mathrm{S}}(z)$ on $[t_0, t_1]$ the speed
    $t \mapsto \|\mathsf{F}_{\mathrm{S}}(z(t))\|$ is nonincreasing.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~8.12. -/)
  (proof := /-- The field is continuous (the partial gradients of a $C^1$ function are
    continuous) and nonexpansive
    (\cref{ctds:cor:saddle-nonexpansive-hierarchy:nonexpansive}), and
    \cref{ctds:thm:monotonicity:ii} applies. -/)]
theorem antitoneOn_norm_saddleField {z : ℝ → WithLp 2 (X × Λ)} {t₀ t₁ : ℝ}
    (hF : ∀ t z, s.F t z () = saddleField L z)
    (hL : ContDiff ℝ 1 fun z : WithLp 2 (X × Λ) => L z.fst z.snd)
    (hconv : ∀ y, ConvexOn ℝ univ fun x => L x y)
    (hconc : ∀ x, ConcaveOn ℝ univ (L x))
    (hz : s.IsTrajectoryOn (fun _ => ()) z (Icc t₀ t₁)) :
    AntitoneOn (fun t => ‖saddleField L (z t)‖) (Icc t₀ t₁) :=
  hz.antitoneOn_norm_apply_of_oneSidedLipschitz_nonpos hF (continuous_saddleField hL).continuousOn
    (oneSidedLipschitz_saddleField_nonpos (hL.differentiable one_ne_zero) hconv hconc)
    (mapsTo_univ _ _)

/-! ## Saddle curvature -/

/-- For `L` twice continuously differentiable, the saddle field is differentiable. -/
private lemma differentiable_saddleField
    (hL : ContDiff ℝ 2 fun z : WithLp 2 (X × Λ) => L z.fst z.snd) :
    Differentiable ℝ (saddleField L) := by
  rw [saddleField_eq_comp (hL.differentiable (by norm_num))]
  exact (ContinuousLinearMap.differentiable _).comp
    ((hL.gradient (m := 1) (by norm_num)).differentiable one_ne_zero)

/-- **The quadratic form of the saddle Jacobian**: for `L` twice continuously differentiable,
`⟪DF_S(z) p, p⟫ = -⟪Dₓ∇ₓL(z) v, v⟫ + ⟪D_y∇_yL(z) w, w⟫` for `p = (v, w)`; the off-diagonal blocks
cancel by the symmetry of the second derivative. -/
private lemma inner_fderiv_saddleField
    (hL : ContDiff ℝ 2 fun z : WithLp 2 (X × Λ) => L z.fst z.snd)
    (z p : WithLp 2 (X × Λ)) :
    ⟪fderiv ℝ (saddleField L) z p, p⟫ =
      -⟪fderiv ℝ (∇ fun x => L x z.snd) z.fst p.fst, p.fst⟫ +
        ⟪fderiv ℝ (∇ (L z.fst)) z.snd p.snd, p.snd⟫ := by
  set e := WithLp.prodContinuousLinearEquiv 2 ℝ X Λ
  have hd : Differentiable ℝ fun z : WithLp 2 (X × Λ) => L z.fst z.snd :=
    hL.differentiable (by norm_num)
  have hG := ((hL.gradient (m := 1) (by norm_num)).differentiable one_ne_zero) z
  set H := fderiv ℝ (∇ fun z : WithLp 2 (X × Λ) => L z.fst z.snd) z
  have hG' : HasFDerivAt (∇ fun z : WithLp 2 (X × Λ) => L z.fst z.snd) H
      (e.symm (z.fst, z.snd)) := hG.hasFDerivAt
  -- `⟪H a, b⟫ = D²L(z) a b` is symmetric
  have hsymm : ∀ a b, ⟪H a, b⟫ = ⟪H b, a⟫ := fun a b => by
    have h (a b : WithLp 2 (X × Λ)) :
        ⟪H a, b⟫ = fderiv ℝ (fderiv ℝ fun z : WithLp 2 (X × Λ) => L z.fst z.snd) z a b := by
      change ⟪fderiv ℝ ((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearEquiv ∘
        fderiv ℝ fun z : WithLp 2 (X × Λ) => L z.fst z.snd) z a, b⟫ = _
      rw [ContinuousLinearEquiv.comp_fderiv]
      exact InnerProductSpace.toDual_symm_apply
    rw [h, h]
    exact hL.contDiffAt.isSymmSndFDerivAt (by simp) a b
  -- the diagonal blocks are the restrictions of `H` to `X × 0` and `0 × Λ`
  have hx : ∀ v, ⟪fderiv ℝ (∇ fun x => L x z.snd) z.fst v, v⟫ =
      ⟪H (WithLp.toLp 2 (v, 0)), WithLp.toLp 2 (v, 0)⟫ := fun v => by
    have hfun : (∇ fun x => L x z.snd) = fun x =>
        (∇ (fun z : WithLp 2 (X × Λ) => L z.fst z.snd) (WithLp.toLp 2 (x, z.snd))).fst :=
      funext fun x => by rw [gradient_withLp_prod (hd _)]; rfl
    have h : HasFDerivAt (fun x =>
        (∇ (fun z : WithLp 2 (X × Λ) => L z.fst z.snd) (WithLp.toLp 2 (x, z.snd))).fst)
        (((ContinuousLinearMap.fst ℝ X Λ).comp (e : WithLp 2 (X × Λ) →L[ℝ] X × Λ)).comp
          (H.comp ((e.symm : X × Λ →L[ℝ] WithLp 2 (X × Λ)).comp
            (ContinuousLinearMap.inl ℝ X Λ)))) z.fst := by
      have h1 : HasFDerivAt ((∇ fun z : WithLp 2 (X × Λ) => L z.fst z.snd) ∘ e.symm ∘
          fun x => (x, z.snd)) (H.comp ((e.symm : X × Λ →L[ℝ] WithLp 2 (X × Λ)).comp
            (ContinuousLinearMap.inl ℝ X Λ))) z.fst :=
        hG'.comp z.fst (e.symm.hasFDerivAt.comp z.fst (hasFDerivAt_prodMk_left z.fst z.snd))
      exact ((ContinuousLinearMap.fst ℝ X Λ).comp
        (e : WithLp 2 (X × Λ) →L[ℝ] X × Λ)).hasFDerivAt.comp z.fst h1
    rw [hfun, h.fderiv]
    simp [WithLp.prod_inner_apply, e]
  have hy : ∀ w, ⟪fderiv ℝ (∇ (L z.fst)) z.snd w, w⟫ =
      ⟪H (WithLp.toLp 2 (0, w)), WithLp.toLp 2 (0, w)⟫ := fun w => by
    have hfun : (∇ (L z.fst)) = fun y =>
        (∇ (fun z : WithLp 2 (X × Λ) => L z.fst z.snd) (WithLp.toLp 2 (z.fst, y))).snd :=
      funext fun y => by rw [gradient_withLp_prod (hd _)]; rfl
    have h : HasFDerivAt (fun y =>
        (∇ (fun z : WithLp 2 (X × Λ) => L z.fst z.snd) (WithLp.toLp 2 (z.fst, y))).snd)
        (((ContinuousLinearMap.snd ℝ X Λ).comp (e : WithLp 2 (X × Λ) →L[ℝ] X × Λ)).comp
          (H.comp ((e.symm : X × Λ →L[ℝ] WithLp 2 (X × Λ)).comp
            (ContinuousLinearMap.inr ℝ X Λ)))) z.snd := by
      have h1 : HasFDerivAt ((∇ fun z : WithLp 2 (X × Λ) => L z.fst z.snd) ∘ e.symm ∘
          fun y => (z.fst, y)) (H.comp ((e.symm : X × Λ →L[ℝ] WithLp 2 (X × Λ)).comp
            (ContinuousLinearMap.inr ℝ X Λ))) z.snd :=
        hG'.comp z.snd (e.symm.hasFDerivAt.comp z.snd (hasFDerivAt_prodMk_right z.fst z.snd))
      exact ((ContinuousLinearMap.snd ℝ X Λ).comp
        (e : WithLp 2 (X × Λ) →L[ℝ] X × Λ)).hasFDerivAt.comp z.snd h1
    rw [hfun, h.fderiv]
    simp [WithLp.prod_inner_apply, e]
  -- `F_S = A ∘ ∇L`, so `DF_S(z) = A ∘ H` with `A(a, b) = (-a, b)`
  have hD : ∀ A : WithLp 2 (X × Λ) →L[ℝ] WithLp 2 (X × Λ),
      fderiv ℝ (A ∘ ∇ fun z : WithLp 2 (X × Λ) => L z.fst z.snd) z = A.comp H :=
    fun A => (A.hasFDerivAt.comp z hG.hasFDerivAt).fderiv
  -- with `p = (v, 0) + (0, w)`, the cross terms `⟪H(0, w), (v, 0)⟫ = ⟪H(v, 0), (0, w)⟫` cancel
  have hp : p = WithLp.toLp 2 (p.fst, 0) + WithLp.toLp 2 (0, p.snd) := by
    rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]
    rfl
  have h1 : ⟪(H p).fst, p.fst⟫ = ⟪H p, WithLp.toLp 2 (p.fst, 0)⟫ := by
    simp [WithLp.prod_inner_apply]
  have h2 : ⟪(H p).snd, p.snd⟫ = ⟪H p, WithLp.toLp 2 (0, p.snd)⟫ := by
    simp [WithLp.prod_inner_apply]
  rw [saddleField_eq_comp hd, hD, ContinuousLinearMap.comp_apply]
  trans -⟪(H p).fst, p.fst⟫ + ⟪(H p).snd, p.snd⟫
  · simp [WithLp.prod_inner_apply]
  rw [h1, h2, hx, hy, show H p = H (WithLp.toLp 2 (p.fst, 0)) + H (WithLp.toLp 2 (0, p.snd)) by
    rw [← map_add, ← hp], inner_add_left, inner_add_left,
    hsymm (WithLp.toLp 2 (0, p.snd)) (WithLp.toLp 2 (p.fst, 0))]
  ring

/-- **The integrated saddle curvature bound**: under the saddle curvature bound with a saddle
point `z⋆`, `r G(r) ≤ -⟪F_S(z), z - z⋆⟫` with `r = ‖z - z⋆‖` and `G(r) = ∫₀ʳ g`: the integrated
radial curvature bound for `-F_S`, which vanishes at `z⋆`. -/
private lemma mul_integral_le_neg_inner_saddleField {g : ℝ → ℝ} {zstar : WithLp 2 (X × Λ)}
    (hL : ContDiff ℝ 2 fun z : WithLp 2 (X × Λ) => L z.fst z.snd)
    (hsaddle : IsSaddlePointOn univ univ L zstar.fst zstar.snd)
    (hg : LocallyIntegrableOn g (Ici 0))
    (hcurv_x : ∀ (z : WithLp 2 (X × Λ)) (v : X),
      g ‖z - zstar‖ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ fun x => L x z.snd) z.fst v, v⟫)
    (hcurv_y : ∀ (z : WithLp 2 (X × Λ)) (w : Λ),
      g ‖z - zstar‖ * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ (∇ (L z.fst)) z.snd w, w⟫)
    (z : WithLp 2 (X × Λ)) :
    ‖z - zstar‖ * ∫ r in (0 : ℝ)..‖z - zstar‖, g r ≤ -⟪saddleField L z, z - zstar⟫ := by
  have hd := differentiable_saddleField hL
  have h := mul_integral_le_inner_sub_of_radial_curvature (F := -saddleField L) (C := univ)
    convex_univ (mem_univ zstar) (mem_univ z) (fun w _ => (hd w).neg)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (norm_nonneg _)).2
      (hg.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc))
    (fun u hu r hr _ => by
      -- `⟪D(-F_S)(z⋆ + r u) u, u⟫ ≥ g(r) (‖u_x‖² + ‖u_y‖²) = g(r)`
      have hx := hcurv_x (zstar + r • u) u.fst
      have hy := hcurv_y (zstar + r • u) u.snd
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr, hu, mul_one] at hx hy
      rw [fderiv_neg, neg_apply, inner_neg_left, inner_fderiv_saddleField hL]
      have hu2 : g r = g r * ‖u.fst‖ ^ 2 + g r * ‖u.snd‖ ^ 2 := by
        rw [← mul_add, ← WithLp.prod_norm_sq_eq_of_L2, hu, one_pow, mul_one]
      linarith)
  rwa [Pi.neg_apply, Pi.neg_apply, saddleField_eq_zero_of_isSaddlePointOn hsaddle, neg_zero,
    sub_zero, inner_neg_left] at h

/-- For `L` twice continuously differentiable and convex–concave, the saddle Jacobian is negative
semidefinite, `⟪DF_S(z) p, p⟫ ≤ 0`: the monotonicity inequality
`⟪F_S(z + t p) - F_S(z), t p⟫ ≤ 0`, divided by `t² > 0`, in the limit `t → 0⁺`. -/
private lemma inner_fderiv_saddleField_nonpos
    (hL : ContDiff ℝ 2 fun z : WithLp 2 (X × Λ) => L z.fst z.snd)
    (hconv : ∀ y, ConvexOn ℝ univ fun x => L x y)
    (hconc : ∀ x, ConcaveOn ℝ univ (L x))
    (z p : WithLp 2 (X × Λ)) :
    ⟪fderiv ℝ (saddleField L) z p, p⟫ ≤ 0 := by
  refine ((differentiable_saddleField hL) z).hasFDerivAt.apply_le_of_increment_le univ_mem
    (continuous_id.inner continuous_const) (fun a _ u => real_inner_smul_left u p a) p
    fun t ht _ => ?_
  have h := inner_saddleField_sub_le (hL.differentiable (by norm_num))
    (fun y => strongConvexOn_zero.2 (hconv y)) (fun x => strongConcaveOn_zero.2 (hconc x))
    (z + t • p) z
  rw [add_sub_cancel_left, real_inner_smul_right, zero_mul, zero_mul, neg_zero, sub_zero] at h
  change ⟪saddleField L (z + t • p) - saddleField L z, p⟫ ≤ t * 0
  nlinarith

/-- **The radial comparison inequality of a saddle flow**: for `L` twice continuously
differentiable with a saddle point `z⋆` and a locally integrable `g` bounding the pointwise saddle
curvature, `g(‖z - z⋆‖) ‖v‖² ≤ ⟪∇²ₓL(z) v, v⟫` and `g(‖z - z⋆‖) ‖w‖² ≤ -⟪∇²_y L(z) w, w⟫`, every
trajectory on `[0, ∞)` satisfies `D⁺‖z(t) - z⋆‖ ≤ -G(‖z(t) - z⋆‖)` with `G(r) = ∫₀ʳ g`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.12,
equation (8.14). -/
@[blueprint "ctds:cor:saddle-nonexpansive-hierarchy:comparison"
  (title := "Radial comparison inequality of a saddle-point flow")
  (statement := /-- Let $\mathcal{L} : X \times \Lambda \to \mathbb{R}$ be twice continuously
    differentiable with a saddle point $z^\star$, and let $g : \mathbb{R} \to \mathbb{R}$ be
    locally integrable on $[0, \infty)$ with the saddle curvature bound
    \[ g\bigl(\|z - z^\star\|\bigr) \|v\|^2 \le \bigl\langle D_x \nabla_x \mathcal{L}(z)\, v, v
      \bigr\rangle, \qquad
      g\bigl(\|z - z^\star\|\bigr) \|w\|^2 \le -\bigl\langle D_y \nabla_y \mathcal{L}(z)\, w, w
      \bigr\rangle \]
    for all $z \in X \times \Lambda$, $v \in X$, $w \in \Lambda$: the pointwise saddle curvature
    $\underline{c}(z)$ is at least $g(\|z - z^\star\|)$.  Let $G(r) = \int_0^r g(s) \, ds$.  Every
    trajectory $z$ of $\dot z = \mathsf{F}_{\mathrm{S}}(z)$ on $[0, \infty)$ satisfies, for
    $t \ge 0$,
    \[ D^{+} \|z(t) - z^\star\| \le -G\bigl(\|z(t) - z^\star\|\bigr). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~8.12, equation~(8.14). -/)
  (proof := /-- The Jacobian of $\mathsf{F}_{\mathrm{S}}$ at $z$ has the diagonal blocks
    $-D_x \nabla_x \mathcal{L}(z)$ and $D_y \nabla_y \mathcal{L}(z)$, and its off-diagonal blocks
    are minus the adjoint of each other (the mixed second derivatives of $\mathcal{L}$ are
    symmetric), so they cancel in the quadratic form:
    $\langle D\mathsf{F}_{\mathrm{S}}(z) (v, w), (v, w) \rangle
    \le -g(\|z - z^\star\|) \|(v, w)\|^2$.  Write $z(t) = z^\star + r u$ with $\|u\| = 1$ and
    $r > 0$.  Since $\mathsf{F}_{\mathrm{S}}(z^\star) = 0$
    (\cref{ctds:eq:saddle-point:equilibria}), the integrated radial curvature bound
    (\cref{ctds:fact:gradient-radial:convexity:integrated}, with $F = -\mathsf{F}_{\mathrm{S}}$)
    gives $\langle u, \mathsf{F}_{\mathrm{S}}(z(t)) \rangle \le -G(r)$, and the derivative of
    $r$ at $t$ is $\langle u, \dot z(t) \rangle$.  At $r = 0$ the right derivative of $z$ at $t$
    is $\mathsf{F}_{\mathrm{S}}(z^\star) = 0$, so $\|z(t + h) - z^\star\| = o(h)$ and
    $D^{+} r = 0 = -G(0)$. -/)]
theorem diniDerivRight_norm_sub_le {g : ℝ → ℝ} {z : ℝ → WithLp 2 (X × Λ)}
    {zstar : WithLp 2 (X × Λ)}
    (hF : ∀ t z, s.F t z () = saddleField L z)
    (hL : ContDiff ℝ 2 fun z : WithLp 2 (X × Λ) => L z.fst z.snd)
    (hsaddle : IsSaddlePointOn univ univ L zstar.fst zstar.snd)
    (hg : LocallyIntegrableOn g (Ici 0))
    (hcurv_x : ∀ (z : WithLp 2 (X × Λ)) (v : X),
      g ‖z - zstar‖ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ fun x => L x z.snd) z.fst v, v⟫)
    (hcurv_y : ∀ (z : WithLp 2 (X × Λ)) (w : Λ),
      g ‖z - zstar‖ * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ (∇ (L z.fst)) z.snd w, w⟫)
    (hz : s.IsTrajectoryOn (fun _ => ()) z (Ici 0)) :
    ∀ t ∈ Ici (0 : ℝ),
      D⁺ (fun τ => ‖z τ - zstar‖) t ≤ ((-∫ r in (0 : ℝ)..‖z t - zstar‖, g r : ℝ) : EReal) := by
  -- `z` is a classical solution, so `z - z⋆` has right derivative `F_S(z(t))` at `t`
  have hcurve := (ContinuousSystem.isTrajectoryOn_iff_isIntegralCurveOn ordConnected_Ici
    (by
      simp only [ContinuousSystem.vectorField_apply, hF]
      exact (continuous_saddleField (hL.of_le (by norm_num))).comp_continuousOn
        (hz.continuousOn ordConnected_Ici))).1 hz
  intro t ht
  have hzd : HasDerivWithinAt (fun r => z r - zstar) (saddleField L (z t)) (Ioi t) t := by
    have h : HasDerivWithinAt z (saddleField L (z t)) (Ici 0) t := by
      simpa [hF] using hcurve t ht
    exact (h.mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.2 ht))).sub_const zstar
  rcases eq_or_ne (z t) zstar with h | h
  · -- at the equilibrium the right derivative is `F_S(z⋆) = 0`, so `‖z - z⋆‖ = o(h)`
    rw [h, sub_self, norm_zero, intervalIntegral.integral_same, neg_zero, EReal.coe_zero]
    rw [h, saddleField_eq_zero_of_isSaddlePointOn hsaddle, hasDerivWithinAt_iff_isLittleO] at hzd
    have hd0 : HasDerivWithinAt (fun r => ‖z r - zstar‖) 0 (Ioi t) t := by
      rw [hasDerivWithinAt_iff_isLittleO]
      simpa [h] using hzd.norm_left
    rw [diniDerivRight_of_hasDerivWithinAt (hasDerivWithinAt_Ioi_iff_Ici.1 hd0), EReal.coe_zero]
  -- the integrated saddle curvature bound: `r G(r) ≤ -⟪F_S(z(t)), z(t) - z⋆⟫`
  have hr : 0 < ‖z t - zstar‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  have hG := mul_integral_le_neg_inner_saddleField hL hsaddle hg hcurv_x hcurv_y (z t)
  -- `r D⁺r = ⟪F_S(z(t)), z(t) - z⋆⟫`, the pairing of the inner-product norm
  have heq : (‖z t - zstar‖ : EReal) * D⁺ (fun r => ‖z r - zstar‖) t =
      ((⟪saddleField L (z t), z t - zstar⟫ : ℝ) : EReal) := by
    rw [RegularPairing.norm_mul_diniDerivRight_norm_eq hzd, RegularPairing.normPairing_eq_inner]
  calc D⁺ (fun r => ‖z r - zstar‖) t
      = ((‖z t - zstar‖⁻¹ : ℝ) : EReal) *
          ((‖z t - zstar‖ : EReal) * D⁺ (fun r => ‖z r - zstar‖) t) := by
        rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hr.ne', EReal.coe_one, one_mul]
    _ = ((‖z t - zstar‖⁻¹ * ⟪saddleField L (z t), z t - zstar⟫ : ℝ) : EReal) := by
        rw [heq, EReal.coe_mul]
    _ ≤ ((-∫ r in (0 : ℝ)..‖z t - zstar‖, g r : ℝ) : EReal) :=
        EReal.coe_le_coe_iff.2 ((inv_mul_le_iff₀ hr).2 (by linarith))

/-- **Local saddle curvature gives linear–exponential decay**: for `L` twice continuously
differentiable and convex–concave with a saddle point `z⋆`, and saddle curvature at least `c > 0`
on `B̄(z⋆, δ)`, every trajectory on `[0, ∞)` satisfies
`‖z(t) - z⋆‖ ≤ led(t; ‖z(0) - z⋆‖, δ, c)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.12,
equation (8.15). -/
@[blueprint "ctds:cor:saddle-nonexpansive-hierarchy:linear-exponential"
  (title := "Local saddle curvature gives linear--exponential decay")
  (statement := /-- Let $\mathcal{L} : X \times \Lambda \to \mathbb{R}$ be twice continuously
    differentiable, convex in $x$ and concave in $y$, with a saddle point $z^\star$.  Let
    $c, \delta > 0$ with
    $c \|v\|^2 \le \langle D_x \nabla_x \mathcal{L}(z) v, v \rangle$ and
    $c \|w\|^2 \le -\langle D_y \nabla_y \mathcal{L}(z) w, w \rangle$ for all
    $z \in \overline{B}(z^\star, \delta)$, $v \in X$, $w \in \Lambda$.  Every trajectory $z$ of
    $\dot z = \mathsf{F}_{\mathrm{S}}(z)$ on $[0, \infty)$ satisfies
    \[ \|z(t) - z^\star\| \le \operatorname{led}\bigl(t; \|z(0) - z^\star\|, \delta, c\bigr),
      \qquad t \ge 0 \]
    (\cref{ctds:def:linear-exponential-decay}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~8.12, equation~(8.15). -/)
  (proof := /-- Convexity--concavity gives a nonnegative saddle curvature everywhere: the field is
    nonexpansive (\cref{ctds:cor:saddle-nonexpansive-hierarchy:nonexpansive}), so
    $\langle D\mathsf{F}_{\mathrm{S}}(z) p, p \rangle \le 0$, and on $p = (v, 0)$ and
    $p = (0, w)$ this is $-\langle D_x \nabla_x \mathcal{L}(z) v, v \rangle \le 0$ and
    $\langle D_y \nabla_y \mathcal{L}(z) w, w \rangle \le 0$.  So
    $g(s) = c$ for $s \le \delta$ and $g(s) = 0$ for $s > \delta$ satisfies the saddle curvature
    bound of \cref{ctds:cor:saddle-nonexpansive-hierarchy:comparison}, with
    $G(r) = c \operatorname{sat}_{\delta}(r)$ for $r \ge 0$
    (\cref{lem:integral-indicator-Iic-eq-mul-symmetricSaturation}).  Then
    $D^{+} \|z(t) - z^\star\| \le -c \operatorname{sat}_{\delta}(\|z(t) - z^\star\|)$, and the
    linear--exponential comparison (\cref{ctds:ex:linear-exponential-decay:i:comparison}) gives
    the bound. -/)]
theorem norm_sub_le_linearExponentialDecay {z : ℝ → WithLp 2 (X × Λ)}
    {zstar : WithLp 2 (X × Λ)} {c δ : ℝ}
    (hF : ∀ t z, s.F t z () = saddleField L z)
    (hL : ContDiff ℝ 2 fun z : WithLp 2 (X × Λ) => L z.fst z.snd)
    (hconv : ∀ y, ConvexOn ℝ univ fun x => L x y)
    (hconc : ∀ x, ConcaveOn ℝ univ (L x))
    (hsaddle : IsSaddlePointOn univ univ L zstar.fst zstar.snd)
    (hc : 0 < c)
    (hδ : 0 < δ)
    (hcurv_x : ∀ z ∈ closedBall zstar δ, ∀ v : X,
      c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ fun x => L x z.snd) z.fst v, v⟫)
    (hcurv_y : ∀ z ∈ closedBall zstar δ, ∀ w : Λ,
      c * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ (∇ (L z.fst)) z.snd w, w⟫)
    (hz : s.IsTrajectoryOn (fun _ => ()) z (Ici 0)) :
    ∀ t ∈ Ici (0 : ℝ), ‖z t - zstar‖ ≤ linearExponentialDecay t ‖z 0 - zstar‖ δ c := by
  -- convexity–concavity: the saddle curvature is nonnegative everywhere
  have hpsd := inner_fderiv_saddleField_nonpos hL hconv hconc
  -- `g = c` on `[0, δ]` and `0` beyond is a saddle curvature bound, with `G(r) = c sat_δ(r)`
  set g : ℝ → ℝ := (Iic δ).indicator fun _ => c
  have hD := diniDerivRight_norm_sub_le (g := g) hF hL hsaddle
    (((locallyIntegrable_const c).indicator measurableSet_Iic).locallyIntegrableOn _)
    (fun w v => by
      by_cases hδw : ‖w - zstar‖ ≤ δ
      · simpa [g, indicator_of_mem (mem_Iic.2 hδw)] using
          hcurv_x w (mem_closedBall_iff_norm.2 hδw) v
      · have h := hpsd w (WithLp.toLp 2 (v, 0))
        rw [inner_fderiv_saddleField hL] at h
        simpa [g, indicator_of_notMem (notMem_Iic.2 (not_le.1 hδw))] using h)
    (fun w v => by
      by_cases hδw : ‖w - zstar‖ ≤ δ
      · simpa [g, indicator_of_mem (mem_Iic.2 hδw)] using
          hcurv_y w (mem_closedBall_iff_norm.2 hδw) v
      · have h := hpsd w (WithLp.toLp 2 (0, v))
        rw [inner_fderiv_saddleField hL] at h
        simpa [g, indicator_of_notMem (notMem_Iic.2 (not_le.1 hδw))] using h)
    hz
  -- the linear–exponential comparison
  exact le_linearExponentialDecay_of_diniDerivRight_le (norm_nonneg _) hδ hc
    ((hz.continuousOn ordConnected_Ici).sub continuousOn_const).norm le_rfl fun t ht => by
      simpa [g, integral_indicator_Iic_eq_mul_symmetricSaturation hδ.le (norm_nonneg _)] using
        hD t ht

/-- **A positive integrated saddle curvature makes the saddle point unique**: under the
hypotheses of `diniDerivRight_norm_sub_le` with `G(r) = ∫₀ʳ g > 0` for `r > 0`, `z⋆` is the only
saddle point.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.12. -/
@[blueprint "ctds:cor:saddle-nonexpansive-hierarchy:unique"
  (title := "Positive saddle curvature: the saddle point is unique")
  (statement := /-- Under the hypotheses of
    \cref{ctds:cor:saddle-nonexpansive-hierarchy:comparison}, let also
    $G(r) = \int_0^r g(s) \, ds > 0$ for $r > 0$.  Then $z^\star$ is the only saddle point of
    $\mathcal{L}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~8.12. -/)
  (proof := /-- Let $z'$ be another saddle point and $r = \|z' - z^\star\|$.  Both are
    equilibria (\cref{ctds:eq:saddle-point:equilibria}):
    $\mathsf{F}_{\mathrm{S}}(z') = \mathsf{F}_{\mathrm{S}}(z^\star) = 0$.  As in
    \cref{ctds:cor:saddle-nonexpansive-hierarchy:comparison}, the off-diagonal blocks of the
    Jacobian cancel in the quadratic form, so
    $\langle D(-\mathsf{F}_{\mathrm{S}})(z) v, v \rangle \ge g(\|z - z^\star\|) \|v\|^2$, and
    along the ray from $z^\star$ through $z'$ the radial curvature of $-\mathsf{F}_{\mathrm{S}}$
    at distance $s$ is at least $g(s)$.  The integrated radial curvature bound
    (\cref{ctds:fact:gradient-radial:convexity:integrated}, with $F = -\mathsf{F}_{\mathrm{S}}$
    and $C$ the whole space) gives
    $r \, G(r) \le \langle -\mathsf{F}_{\mathrm{S}}(z') + \mathsf{F}_{\mathrm{S}}(z^\star),
    z' - z^\star \rangle = 0$.  If $r > 0$, then $G(r) > 0$ and $r \, G(r) > 0$, a
    contradiction; so $r = 0$ and $z' = z^\star$. -/)]
theorem eq_of_isSaddlePointOn {g : ℝ → ℝ} {zstar : WithLp 2 (X × Λ)} {x : X} {y : Λ}
    (hL : ContDiff ℝ 2 fun z : WithLp 2 (X × Λ) => L z.fst z.snd)
    (hsaddle : IsSaddlePointOn univ univ L zstar.fst zstar.snd)
    (hg : LocallyIntegrableOn g (Ici 0))
    (hcurv_x : ∀ (z : WithLp 2 (X × Λ)) (v : X),
      g ‖z - zstar‖ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ fun x => L x z.snd) z.fst v, v⟫)
    (hcurv_y : ∀ (z : WithLp 2 (X × Λ)) (w : Λ),
      g ‖z - zstar‖ * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ (∇ (L z.fst)) z.snd w, w⟫)
    (hG : ∀ r, 0 < r → 0 < ∫ s in (0 : ℝ)..r, g s)
    (hxy : IsSaddlePointOn univ univ L x y) :
    WithLp.toLp 2 (x, y) = zstar := by
  -- `r G(r) ≤ -⟪F_S(x, y), (x, y) - z⋆⟫ = 0`, `(x, y)` being an equilibrium
  have h := mul_integral_le_neg_inner_saddleField hL hsaddle hg hcurv_x hcurv_y
    (WithLp.toLp 2 (x, y))
  rw [saddleField_eq_zero_of_isSaddlePointOn (z := WithLp.toLp 2 (x, y)) hxy, inner_zero_left,
    neg_zero] at h
  by_contra hne
  have hr : 0 < ‖WithLp.toLp 2 (x, y) - zstar‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  exact (mul_pos hr (hG _ hr)).not_ge h

/-- **A positive integrated saddle curvature makes the saddle point globally asymptotically
stable**: under the hypotheses of `diniDerivRight_norm_sub_le` on finite-dimensional spaces, with
`G(r) = ∫₀ʳ g > 0` for `r > 0`, `z⋆` is globally asymptotically stable.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 8.12. -/
@[blueprint "ctds:cor:saddle-nonexpansive-hierarchy:gas"
  (title := "Positive saddle curvature: global asymptotic stability")
  (statement := /-- Let $X$, $\Lambda$ be finite-dimensional.  Under the hypotheses of
    \cref{ctds:cor:saddle-nonexpansive-hierarchy:comparison}, let also
    $G(r) = \int_0^r g(s) \, ds > 0$ for $r > 0$.  Then $z^\star$ is globally asymptotically
    stable for $\dot z = \mathsf{F}_{\mathrm{S}}(z)$
    (\cref{def:continuousSystem-globallyAsymptoticallyStable}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~8.12. -/)
  (proof := /-- $G$ is a radial modulus for $(\mathsf{F}_{\mathrm{S}}, \|\cdot\|)$ at $z^\star$
    (\cref{ctds:def:radial-modulus:i}): it is continuous on $[0, \infty)$ ($g$ being locally
    integrable), $G(0) = 0$, $G > 0$ on $(0, \infty)$, the pairing of the inner-product norm is
    the inner product, and, as in \cref{ctds:cor:saddle-nonexpansive-hierarchy:comparison}, the
    integrated radial curvature bound
    (\cref{ctds:fact:gradient-radial:convexity:integrated}, with $F = -\mathsf{F}_{\mathrm{S}}$
    and $C$ the whole space) gives
    $\langle \mathsf{F}_{\mathrm{S}}(z), z - z^\star \rangle
    \le -\|z - z^\star\| \, G(\|z - z^\star\|)$.  The field is continuous, so
    \cref{ctds:thm:radial-modulus:i:gas} applies. -/)]
theorem globallyAsymptoticallyStable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Λ]
    {g : ℝ → ℝ} {zstar : WithLp 2 (X × Λ)}
    (hF : ∀ t z, s.F t z () = saddleField L z)
    (hL : ContDiff ℝ 2 fun z : WithLp 2 (X × Λ) => L z.fst z.snd)
    (hsaddle : IsSaddlePointOn univ univ L zstar.fst zstar.snd)
    (hg : LocallyIntegrableOn g (Ici 0))
    (hcurv_x : ∀ (z : WithLp 2 (X × Λ)) (v : X),
      g ‖z - zstar‖ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ fun x => L x z.snd) z.fst v, v⟫)
    (hcurv_y : ∀ (z : WithLp 2 (X × Λ)) (w : Λ),
      g ‖z - zstar‖ * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ (∇ (L z.fst)) z.snd w, w⟫)
    (hG : ∀ r, 0 < r → 0 < ∫ s in (0 : ℝ)..r, g s) :
    s.GloballyAsymptoticallyStable zstar := by
  -- `G(r) = ∫₀ʳ g` is a radial modulus of the saddle field at `z⋆`
  refine ContinuousSystem.globallyAsymptoticallyStable_of_isRadialModulus hF
    (continuous_saddleField (hL.of_le (by norm_num))) (p := RegularPairing.ofNorm _)
    (G := fun r => ∫ s in (0 : ℝ)..r, g s)
    ⟨fun r hr => ?_, intervalIntegral.integral_same, hG, fun w _ => ?_⟩
  · -- `G` is continuous on `[0, r + 1]`, a neighbourhood of `r` within `[0, ∞)`
    exact (continuousOn_integral_Icc (by linarith [mem_Ici.1 hr])
      (hg.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc) r
      ⟨hr, by linarith⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.2 ⟨Iio (r + 1), isOpen_Iio, lt_add_one r, fun y hy => ⟨hy.2, hy.1.le⟩⟩)
  · -- the integrated saddle curvature bound
    rw [RegularPairing.normPairing_eq_inner]
    linarith [mul_integral_le_neg_inner_saddleField hL hsaddle hg hcurv_x hcurv_y w]

/-! ## Strongly convex–strongly concave saddle functions: contraction -/

/-- **Strongly convex–strongly concave saddle functions give strongly contracting saddle
flows**: for `L` differentiable, `νₓ`-strongly convex in `x` for each `y` and `νy`-strongly
concave in `y` for each `x`, the saddle-point flow is infinitesimally contracting with rate
`min νₓ νy` in the Euclidean product norm.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.13. -/
@[blueprint "ctds:thm:saddle-contractivity:contracting"
  (title := "Contractivity of saddle-point gradient dynamics")
  (statement := /-- Let $\mathcal{L} : X \times \Lambda \to \mathbb{R}$ be differentiable, with
    $x \mapsto \mathcal{L}(x, y)$ $\nu_x$-strongly convex for each $y$ and
    $y \mapsto \mathcal{L}(x, y)$ $\nu_y$-strongly concave for each $x$.  Then the saddle-point
    flow $\dot z = \mathsf{F}_{\mathrm{S}}(z)$ (\cref{ctds:eq:saddle-flow}) is infinitesimally
    contracting with rate $c = \min\{\nu_x, \nu_y\}$
    (\cref{def:continuousSystem-isInfinitesimallyContractingOn}):
    $\operatorname{osL}(\mathsf{F}_{\mathrm{S}}) \le -\min\{\nu_x, \nu_y\}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.13. -/)
  (proof := /-- Write $z = (x, y)$, $z' = (x', y')$.  The first-order strong-convexity inequality
    (\cref{ctds:lemma:convexity+Demidovich:C1-iff-C3})
    $\mathcal{L}(u, y) \ge \mathcal{L}(x, y) + \langle \nabla_x \mathcal{L}(x, y), u - x \rangle
    + \frac{\nu_x}{2} \|u - x\|^2$, at $(x, y)$ with $u = x'$ and at $(x', y')$ with $u = x$,
    added, give
    $\mathcal{L}(x', y) + \mathcal{L}(x, y') \ge \mathcal{L}(x, y) + \mathcal{L}(x', y')
    + \langle \nabla_x \mathcal{L}(x, y) - \nabla_x \mathcal{L}(x', y'), x' - x \rangle
    + \nu_x \|x - x'\|^2$.  The first-order strong-concavity inequality (the strong-convexity one
    for $-\mathcal{L}(x, \cdot)$), at $(x, y)$ with $v = y'$ and at $(x', y')$ with $v = y$,
    added, give
    $\mathcal{L}(x, y') + \mathcal{L}(x', y) \le \mathcal{L}(x, y) + \mathcal{L}(x', y')
    + \langle \nabla_y \mathcal{L}(x, y) - \nabla_y \mathcal{L}(x', y'), y' - y \rangle
    - \nu_y \|y - y'\|^2$.  The left-hand sides agree; cancelling and rearranging,
    $\langle \mathsf{F}_{\mathrm{S}}(z) - \mathsf{F}_{\mathrm{S}}(z'), z - z' \rangle
    \le -\nu_x \|x - x'\|^2 - \nu_y \|y - y'\|^2 \le -\min\{\nu_x, \nu_y\} \|z - z'\|^2$, the
    inner product and the squared norm of the product splitting into the two blocks.  This is the
    one-sided Lipschitz bound, at every time
    (\cref{lem:continuousSystem-isInfinitesimallyContractingOn-of-oneSidedLipschitz-le}). -/)]
theorem isInfinitesimallyContractingOn_of_strongConvexOn {νₓ νy : ℝ}
    (hF : ∀ t z, s.F t z () = saddleField L z)
    (hL : Differentiable ℝ fun z : WithLp 2 (X × Λ) => L z.fst z.snd)
    (hconv : ∀ y, StrongConvexOn univ νₓ fun x => L x y)
    (hconc : ∀ x, StrongConcaveOn univ νy (L x)) :
    s.IsInfinitesimallyContractingOn (fun _ => ()) univ (min νₓ νy) := by
  exact ContinuousSystem.isInfinitesimallyContractingOn_of_oneSidedLipschitz_le hF
    (oneSidedLipschitz_saddleField_le hL hconv hconc)

/-- **A strongly convex–strongly concave saddle function has a unique saddle point**, for `L`
continuously differentiable on finite-dimensional spaces with `νₓ, νy > 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.13. -/
@[blueprint "ctds:thm:saddle-contractivity:unique"
  (title := "Strongly convex--strongly concave saddle functions: the unique saddle point")
  (statement := /-- Let $X$, $\Lambda$ be finite-dimensional, $\mathcal{L} : X \times \Lambda
    \to \mathbb{R}$ continuously differentiable, $\nu_x$-strongly convex in $x$ and
    $\nu_y$-strongly concave in $y$, with $\nu_x, \nu_y > 0$.  Then the min-max problem
    $\min_x \max_y \mathcal{L}(x, y)$ has a unique saddle point $(x^\star, y^\star)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.13. -/)
  (proof := /-- $\mathsf{F}_{\mathrm{S}}$ is continuous with
    $\operatorname{osL}(\mathsf{F}_{\mathrm{S}}) \le -\min\{\nu_x, \nu_y\} < 0$
    (\cref{ctds:thm:saddle-contractivity:contracting}), so it has a unique zero
    (\cref{ctds:thm:main-contractivity-result:ii:equilibrium:whole-space}).  The zeros of
    $\mathsf{F}_{\mathrm{S}}$ are the saddle points (\cref{ctds:eq:saddle-point:equilibria},
    strongly convex and strongly concave functions being convex and concave). -/)]
theorem existsUnique_isSaddlePointOn [FiniteDimensional ℝ X] [FiniteDimensional ℝ Λ] {νₓ νy : ℝ}
    (hL : ContDiff ℝ 1 fun z : WithLp 2 (X × Λ) => L z.fst z.snd)
    (hconv : ∀ y, StrongConvexOn univ νₓ fun x => L x y)
    (hconc : ∀ x, StrongConcaveOn univ νy (L x))
    (hνₓ : 0 < νₓ)
    (hνy : 0 < νy) :
    ∃! zstar : WithLp 2 (X × Λ), IsSaddlePointOn univ univ L zstar.fst zstar.snd := by
  have hd := hL.differentiable one_ne_zero
  -- the continuous, strongly contracting saddle field has a unique zero, a saddle point
  refine (existsUnique_congr fun z => ?_).1 (existsUnique_eq_zero_of_oneSidedLipschitz_le
    (continuous_saddleField hL) (oneSidedLipschitz_saddleField_le hd hconv hconc)
    (lt_min hνₓ hνy))
  exact saddleField_eq_zero_iff ((hconv _).convexOn fun r => by
    simp only [Pi.zero_apply]; positivity) ((hconc _).concaveOn fun r => by
    simp only [Pi.zero_apply]; positivity)
    (differentiableAt_left hd _ _) (differentiableAt_right hd _ _)

/-- **The saddle point is globally exponentially stable with rate `min νₓ νy`**, for `L`
differentiable, `νₓ`-strongly convex in `x` and `νy`-strongly concave in `y`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.13. -/
@[blueprint "ctds:thm:saddle-contractivity:ges"
  (title := "Strongly convex--strongly concave saddle functions: global exponential stability")
  (statement := /-- Let $\mathcal{L} : X \times \Lambda \to \mathbb{R}$ be differentiable,
    $\nu_x$-strongly convex in $x$ and $\nu_y$-strongly concave in $y$, and let $z^\star$ be a
    saddle point.  Then $z^\star$ is globally exponentially stable with
    rate $\min\{\nu_x, \nu_y\}$ for $\dot z = \mathsf{F}_{\mathrm{S}}(z)$
    (\cref{def:continuousSystem-globallyExponentiallyStableWithRate}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.13. -/)
  (proof := /-- $z^\star$ is an equilibrium (\cref{ctds:eq:saddle-point:equilibria}) and
    $\operatorname{osL}(\mathsf{F}_{\mathrm{S}}) \le -\min\{\nu_x, \nu_y\}$
    (\cref{ctds:thm:saddle-contractivity:contracting}); the contraction bound for a trajectory
    and the constant trajectory at $z^\star$
    (\cref{thm:continuousSystem-isInfinitesimallyContractingOn-isContractingOn}) gives the
    exponential estimate with constant $1$, as in \cref{ctds:thm:main-contractivity-result:ii}.
    -/)]
theorem globallyExponentiallyStableWithRate {νₓ νy : ℝ} {zstar : WithLp 2 (X × Λ)}
    (hF : ∀ t z, s.F t z () = saddleField L z)
    (hL : Differentiable ℝ fun z : WithLp 2 (X × Λ) => L z.fst z.snd)
    (hconv : ∀ y, StrongConvexOn univ νₓ fun x => L x y)
    (hconc : ∀ x, StrongConcaveOn univ νy (L x))
    (hsaddle : IsSaddlePointOn univ univ L zstar.fst zstar.snd) :
    s.GloballyExponentiallyStableWithRate zstar (min νₓ νy) := by
  have hs := isInfinitesimallyContractingOn_of_strongConvexOn hF hL hconv hconc
  refine ⟨1, one_pos, fun t₀ _ t₁ z hz _ t ht => ?_⟩
  rw [one_mul, mul_comm]
  rcases ht.1.eq_or_lt with rfl | ht'
  · simp
  -- the contraction bound for `z` and the constant solution at the equilibrium `z⋆`
  exact hs.isContractingOn t₀ t ht' z (fun _ => zstar) (hz.mono (Icc_subset_Icc_right ht.2))
    (ContinuousSystem.isTrajectoryOn_const fun r => by
      rw [ContinuousSystem.vectorField_eq_of_timeInvariant hF,
        saddleField_eq_zero_of_isSaddlePointOn hsaddle])
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) t (right_mem_Icc.2 ht'.le)

end SaddleFlow
