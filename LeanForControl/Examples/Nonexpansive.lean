/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import LeanForControl.Analysis.LambertW
public import LeanForControl.Analysis.OmegaLimit
public import LeanForControl.Comparison.SaturatedDecay
public import LeanForControl.Contraction.Nonexpansive.RadialModulus
public import LeanForControl.Contraction.Systems.Defs
public import LeanForControl.Contraction.Norms.Lp
public import LeanForControl.MatrixAlgebra.Complexify
public import LeanForControl.Stability.Continuous.Defs
public import LeanForControl.Stability.Discrete.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Connected.PathConnected

import LeanForControl.Contraction.Nonexpansive.Convergence
import LeanForControl.Examples.Lipschitz
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Examples: nonexpansive systems

Worked examples on infinitesimally nonexpansive systems that the rest of the library does not
use.

Four affine systems in the Euclidean plane, infinitesimally nonexpansive (`μ₂(A) ≤ 0`), show the
behaviors that nonexpansivity allows: the constant translation has no equilibrium and only
unbounded trajectories; the radial sink `A = -I` is strongly contracting and every trajectory
converges exponentially to the origin; the symmetric Laplacian flow has a line of equilibria,
conserves the average of the two states and converges to the equilibrium this average selects;
the harmonic oscillator moves every state around its circle with period `2π`.

For the harmonic oscillator `ẋ₁ = x₂`, `ẋ₂ = -x₁` in the Euclidean plane, the trajectory from `x₀`
runs around the circle of radius `R = ‖x₀‖₂`, which is its ω-limit set `Ω`, of diameter `2R`.
The intersection of the closed balls of radius `2R` about the points of `Ω` is the disk of
radius `R`, which contains the equilibrium `0`: this is the compact convex invariant set of the
proof of the dichotomy for nonexpansive systems.

On `Fin 2 → ℝ`, whose norm is the ℓ∞ norm, the field `F(x₁, x₂) = (0, g(x₁) - x₂)` with `g`
differentiable and `|g'| ≤ 1` is infinitesimally nonexpansive, and its equilibrium set, the graph
of `g`, is path-connected but not convex unless `g` is affine: in a polyhedral norm the
equilibrium set of a nonexpansive system need not be convex.

The constants of the linear–geometric convergence estimate for a nonexpansive map, the overshoot
delay `m_κ = min {j : κ qʲ ≤ 1}` and the round length `m_ϑ = min {j : κ qʲ ≤ ϑ}`, are ceilings of
logarithms for `q ∈ (0, 1)` and `0` or `1` for `q = 0`.  Without overshoot, the choice `ϑ = q`
makes the general estimate the no-overshoot one; for `q = 0` the no-overshoot estimate is sharper.

Two scalar pairs mark the boundary of strong contractivity.  The flow `ẋ = -x³` and the map
`x ↦ x / (1 + |x|)` are nonexpansive, with the origin globally asymptotically stable, but not
strongly contracting on any neighborhood of it, and their trajectories decay only algebraically.
The saturated flow `ẋ = -c sat_δ(x)` and map `x ↦ x - (1 - q) sat_δ(x)` are strongly contracting
on `[-δ, δ]` but not globally, and their magnitudes are exactly the linear–exponential and
linear–geometric decay profiles.

The biochemical reaction network is nonexpansive in the ℓ₁ norm on its rectangle: two solutions
driven by the same nonnegative input do not move apart.

Four affine maps of the Euclidean plane, nonexpansive, are the discrete-time twins of the four
planar systems: the translation is an isometry with no fixed point and only unbounded orbits;
the radial contraction `x ↦ q x` has the origin as unique fixed point and geometric convergence;
the averaging map has a line of fixed points, conserves the average of the two states and
converges to the fixed point this average selects; the rotation through `θ` samples the harmonic
oscillator and keeps every orbit on its circle, and for `θ / (2π)` irrational its nonzero orbits
are dense on their circles and not periodic.

The saddle flow `ż = (-b tanh x - κ y, κ x - b tanh y)`, `b > 0`, is nonexpansive in the Euclidean
norm.  Its origin is the unique equilibrium, locally exponentially stable and hence globally
asymptotically stable.  On the ball of radius `δ` the flow is strongly contracting with rate
`b sech² δ`, which gives a linear–exponential estimate on the whole plane; the radial profile
`b sech² r` sharpens its rate to `b tanh δ / δ`.  For `b = 0` the flow is a rotation and every
trajectory is periodic.

The flow `ẋ = -sign(x) |x|ᵖ`, `p ∈ (0, 1)`, is strictly contracting but not Lipschitz at the
origin.  Its radial profile `g(r) = p r^{p - 1}` is unbounded, its radial modulus is `G(r) = rᵖ`,
the travel time `r^{1 - p} / (1 - p)` is finite, and the comparison flow, explicit, is the exact
error: trajectories reach the origin in finite time.

The gradient descent `ẋ = -x - a sin x` of the rugged energy `x² / 2 + a (1 - cos x)` expands
near the odd multiples of `π` for `a > 1`, so it is nonexpansive in no norm and has no radial
profile.  Yet `G(r) = r + a sin r` is a radial modulus, the comparison flow is the exact error and
the origin is globally asymptotically stable, as long as `a < a⋆ = (-min_{s > 0} sin s / s)⁻¹`;
at `a⋆` new equilibria appear, and beyond it new local minima of the energy.

Four radial moduli share the equilibrium rate `c`, the limiting speed `c h₁` and the saturation
radius `h₁`: the truncated `c h₁ min {s, 1}`, the hyperbolic-secant `c h₁ tanh s`, the
exponential `c h₁ (1 - e^{-s})` and the inverse-square `c h₁ s / (1 + s)`, with `s = r / h₁`.
Their linearizing coordinates and comparison flows are explicit (the exponential flow is the soft
linear–exponential decay function, the inverse-square one uses the Lambert `W₀`); the extremal
field `-sign(x) G(|x|)` attains the radial modulus inequality and the comparison bound with
equality.  The moduli are ordered pointwise, so their comparison flows are ordered in reverse,
while their profiles cross.

The state error of a nonexpansive map has no decay rate uniform over the maps: the nonexpansive
`T_m(x) = x (1 + |x|ᵐ)^{-1/m}` has the unique fixed point `0`, and from `x(0) = 1` its fixed-point
flow and averaged iteration stay above `(1 + t)^{-1/m}` and `(1 + α k)^{-1/m}`, which tend to `1`
as `m → ∞`.  The linear error bound is sharp for `ℓ id`, and the rotation constant `2 sin(θ/2)`
takes every value in `(0, 2]`.  A local error bound gives no uniform exponential estimate: the
fixed-point flow `ẋ = -sat_δ(x)` of the soft-thresholding map has none, and `x ↦ x / (1 + |x|)`
has no linear error bound near `0` and converges neither exponentially nor geometrically.
-/

@[expose] public section

open Set Metric Real

/-! ## Four affine planar behaviors -/

section FourBehaviors

open Filter Topology

variable {Y : Type*} {s : ContinuousSystem (EuclideanSpace ℝ (Fin 2)) Unit Y}
  {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ}

-- The constant horizontal translation `ẋ₁ = 1`, `ẋ₂ = 0`, (6.8), has `A = 0`, `μ₂(A) = 0`, and is
-- infinitesimally nonexpansive in the Euclidean norm.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.4 (i).
example (hF : ∀ t z, s.F t z () = !₂[1, 0]) :
    (VectorNorm.lpNorm ℝ 2).logNorm (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 ∧
      s.IsInfinitesimallyContractingOn (fun _ => ()) univ 0 := by
  refine ⟨Matrix.logNorm_euclidean_eq_zero_of_transpose_eq_neg (by simp), ?_⟩
  refine Filter.Eventually.of_forall fun t => ?_
  rw [oneSidedLipschitz_le_iff_inner]
  intro a _ b _
  simp [ContinuousSystem.vectorField, hF]

-- The translation has no equilibrium.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.4 (i).
example (hF : ∀ t z, s.F t z () = !₂[1, 0]) : ∀ t z, s.F t z () ≠ 0 := by
  intro t z h
  have := congrArg (· 0) ((hF t z).symm.trans h)
  simp at this

-- Every trajectory of the translation is the straight line `x(t) = x(t₀) + (t - t₀)(1, 0)`, and
-- is unbounded.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.4 (i).
example (hF : ∀ t z, s.F t z () = !₂[1, 0])
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici t₀)) :
    (∀ t ∈ Ici t₀, x t = x t₀ + (t - t₀) • !₂[1, 0]) ∧ ¬ Bornology.IsBounded (x '' Ici t₀) := by
  have hline : ∀ t ∈ Ici t₀, x t = x t₀ + (t - t₀) • !₂[1, 0] := fun t ht => by
    have h := (hx t₀ t ht fun τ hτ => hτ.1).2
    simp only [ContinuousSystem.vectorField_apply, hF, intervalIntegral.integral_const] at h
    rw [← h, add_sub_cancel]
  refine ⟨hline, fun hb => ?_⟩
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
  have hnorm : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hC0 : ‖x t₀‖ ≤ C := hC _ (mem_image_of_mem x (mem_Ici.2 le_rfl))
  -- at time `t₀ + 2C + 1` the state is farther than `C` from the origin
  have ht : t₀ + (2 * C + 1) ∈ Ici t₀ := by
    rw [mem_Ici]; linarith [norm_nonneg (x t₀)]
  have h1 := hC _ (mem_image_of_mem x ht)
  have h2 : 2 * C + 1 ≤ ‖x (t₀ + (2 * C + 1))‖ + ‖x t₀‖ := by
    calc 2 * C + 1 = ‖x (t₀ + (2 * C + 1)) - x t₀‖ := by
          rw [hline _ ht, add_sub_cancel_left, add_sub_cancel_left, norm_smul, hnorm, mul_one,
            Real.norm_eq_abs, abs_of_nonneg (by linarith [norm_nonneg (x t₀)])]
      _ ≤ _ := norm_sub_le _ _
  linarith

-- The radial sink `ẋ₁ = -x₁`, `ẋ₂ = -x₂`, (6.9), has `A = -I₂`, `μ₂(A) = -1`, and is strongly
-- infinitesimally contracting with rate `1` in the Euclidean norm.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.4 (ii).
example (hF : ∀ t z, s.F t z () = !₂[-z 0, -z 1]) :
    (VectorNorm.lpNorm ℝ 2).logNorm (-1 : Matrix (Fin 2) (Fin 2) ℝ) = -1 ∧
      s.IsInfinitesimallyContractingOn (fun _ => ()) univ 1 := by
  refine ⟨?_, Filter.Eventually.of_forall fun t => ?_⟩
  · have h := VectorNorm.logNorm_add_smul_one (VectorNorm.lpNorm ℝ 2)
      (0 : Matrix (Fin 2) (Fin 2) ℝ) (-1)
    rw [Matrix.logNorm_euclidean_eq_zero_of_transpose_eq_neg (A := 0) (by simp)] at h
    simpa using h
  rw [oneSidedLipschitz_le_iff_inner]
  intro a _ b _
  simp only [ContinuousSystem.vectorField, hF, EuclideanSpace.norm_sq_eq, PiLp.inner_apply]
  simp [Fin.sum_univ_two]
  nlinarith

-- The radial sink is infinitesimally nonexpansive.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.4 (ii).
example (hF : ∀ t z, s.F t z () = !₂[-z 0, -z 1]) :
    s.IsInfinitesimallyContractingOn (fun _ => ()) univ 0 := by
  refine Filter.Eventually.of_forall fun t => ?_
  rw [oneSidedLipschitz_le_iff_inner]
  intro a _ b _
  simp only [ContinuousSystem.vectorField, hF, EuclideanSpace.norm_sq_eq, PiLp.inner_apply]
  simp [Fin.sum_univ_two]
  nlinarith [sq_nonneg (a 0 - b 0), sq_nonneg (a 1 - b 1)]

-- The origin is the unique equilibrium of the radial sink.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.4 (ii).
example (hF : ∀ t z, s.F t z () = !₂[-z 0, -z 1]) : ∀ t z, s.F t z () = 0 ↔ z = 0 := by
  intro t z
  rw [hF]
  constructor
  · intro h
    ext i
    fin_cases i
    · simpa using congrArg (· 0) h
    · simpa using congrArg (· 1) h
  · rintro rfl
    ext i
    fin_cases i <;> simp

/-- Along `ẋ = a x` from `t₀`, `x(t) = e^{a (t - t₀)} x(t₀)`. -/
private lemma eq_exp_smul_of_isTrajectoryOn {E Y' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {s' : ContinuousSystem E Unit Y'} {a : ℝ}
    (hF : ∀ t z, s'.F t z () = a • z) {x : ℝ → E} {t₀ : ℝ}
    (hx : s'.IsTrajectoryOn (fun _ => ()) x (Ici t₀)) :
    ∀ t ∈ Ici t₀, x t = Real.exp (a * (t - t₀)) • x t₀ := by
  have hv : s'.vectorField (fun _ => ()) = fun _ z => a • z :=
    funext fun t => funext fun z => hF t z
  -- the exponential is a classical solution
  have hφ : s'.IsTrajectoryOn (fun _ => ()) (fun t => Real.exp (a * (t - t₀)) • x t₀)
      (Ici t₀) := by
    rw [ContinuousSystem.isTrajectoryOn_iff_isIntegralCurveOn_of_continuous
      (by rw [hv]; fun_prop) ordConnected_Ici]
    intro t _
    refine ((((hasDerivAt_id t).sub_const t₀).const_mul a).exp.smul_const (x t₀)
      ).hasDerivWithinAt.congr_deriv ?_
    rw [hv]
    dsimp only
    rw [smul_smul, id]
    congr 1
    ring
  intro t ht
  exact ContinuousSystem.hasUniqueSolutions_of_lipschitz (K := ‖a‖₊)
    (fun _ => by rw [hv]; exact lipschitzWith_smul a) t₀ t x _ (hx.mono Icc_subset_Ici_self)
    (hφ.mono Icc_subset_Ici_self) (mapsTo_univ _ _) (mapsTo_univ _ _) (by simp) ⟨ht, le_rfl⟩

-- Every trajectory of the radial sink converges to the origin exponentially:
-- `‖x(t)‖₂ = e^{-(t - t₀)} ‖x(t₀)‖₂`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.4 (ii).
example (hF : ∀ t z, s.F t z () = !₂[-z 0, -z 1])
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici t₀)) :
    ∀ t ∈ Ici t₀, ‖x t‖ = Real.exp (-(t - t₀)) * ‖x t₀‖ := by
  have hF' : ∀ t z, s.F t z () = (-1 : ℝ) • z := fun t z => by
    rw [hF]
    ext i
    fin_cases i <;> simp
  intro t ht
  rw [eq_exp_smul_of_isTrajectoryOn hF' hx t ht, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), neg_one_mul]

-- The symmetric Laplacian flow `ẋ₁ = x₂ - x₁`, `ẋ₂ = x₁ - x₂`, (6.10), has
-- `A = [[-1, 1], [1, -1]]`, `μ₂(A) = 0`, and is infinitesimally nonexpansive in the Euclidean
-- norm.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.4 (iii).
example (hF : ∀ t z, s.F t z () = !₂[z 1 - z 0, z 0 - z 1]) :
    (VectorNorm.lpNorm ℝ 2).logNorm !![-1, 1; 1, -1] = 0 ∧
      s.IsInfinitesimallyContractingOn (fun _ => ()) univ 0 := by
  refine ⟨?_, Filter.Eventually.of_forall fun t => ?_⟩
  · refine le_antisymm ((Matrix.logNorm_euclidean_le_iff _ 0).2 fun v => ?_) ?_
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (v 0 - v 1)]
    · refine (Matrix.logNorm_euclidean_isGreatest _).2 ?_
      have hT : (!![-1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ).transpose = !![-1, 1; 1, -1] := by
        ext i j
        fin_cases i <;> fin_cases j <;> rfl
      rw [hT, spectrum.zero_mem_iff, Matrix.isUnit_iff_isUnit_det]
      norm_num [Matrix.det_fin_two]
  rw [oneSidedLipschitz_le_iff_inner]
  intro a _ b _
  simp only [ContinuousSystem.vectorField, hF, EuclideanSpace.norm_sq_eq, PiLp.inner_apply]
  simp [Fin.sum_univ_two]
  nlinarith [sq_nonneg (a 0 - b 0 - (a 1 - b 1))]

-- The equilibrium set of the Laplacian flow is the line `{(a, a) : a ∈ ℝ}`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.4 (iii).
example (hF : ∀ t z, s.F t z () = !₂[z 1 - z 0, z 0 - z 1]) :
    ∀ t z, s.F t z () = 0 ↔ ∃ a, z = !₂[a, a] := by
  intro t z
  rw [hF]
  constructor
  · intro h
    refine ⟨z 0, ?_⟩
    have h1 := congrArg (· 0) h
    simp at h1
    ext i
    fin_cases i
    · simp
    · simp; linarith
  · rintro ⟨a, rfl⟩
    ext i
    fin_cases i <;> simp

/-- Along the Laplacian flow `ẋ₁ = x₂ - x₁`, `ẋ₂ = x₁ - x₂`, the sum `x₁ + x₂` is conserved and the
difference `x₁ - x₂` decays as `e^{-2(t - t₀)}`. -/
private lemma laplacian_sum_diff (hF : ∀ t z, s.F t z () = !₂[z 1 - z 0, z 0 - z 1])
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici t₀)) :
    ∀ t ∈ Ici t₀, x t 0 + x t 1 = x t₀ 0 + x t₀ 1 ∧
      x t 0 - x t 1 = Real.exp (-2 * (t - t₀)) * (x t₀ 0 - x t₀ 1) := by
  -- the sum and the difference are trajectories of the scalar flows `ṙ = 0` and `ṙ = -2 r`
  have hsum := hx.semiconj (s' := ContinuousSystem.autonomous (fun _ r => (0 : ℝ) • r)
      (fun _ _ => ())) (u' := fun _ => ())
    (EuclideanSpace.proj (0 : Fin 2) + EuclideanSpace.proj 1) 0 (fun t z => by simp [hF])
  have hdiff := hx.semiconj (s' := ContinuousSystem.autonomous (fun _ r => (-2 : ℝ) • r)
      (fun _ _ => ())) (u' := fun _ => ())
    (EuclideanSpace.proj (0 : Fin 2) - EuclideanSpace.proj 1) 0 (fun t z => by
      simp [hF]; ring)
  intro t ht
  have h1 := eq_exp_smul_of_isTrajectoryOn (fun _ _ => rfl) hsum t ht
  have h2 := eq_exp_smul_of_isTrajectoryOn (fun _ _ => rfl) hdiff t ht
  exact ⟨by simpa using h1, by simpa using h2⟩

-- Along every trajectory of the Laplacian flow the sum `x₁ + x₂`, twice the average `m`, is
-- conserved, while `x₁ - x₂` decays as `e^{-2(t - t₀)}`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.4 (iii).
example (hF : ∀ t z, s.F t z () = !₂[z 1 - z 0, z 0 - z 1])
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici t₀)) :
    ∀ t ∈ Ici t₀, x t 0 + x t 1 = x t₀ 0 + x t₀ 1 ∧
      x t 0 - x t 1 = Real.exp (-2 * (t - t₀)) * (x t₀ 0 - x t₀ 1) := by
  exact laplacian_sum_diff hF hx

-- Every trajectory of the Laplacian flow converges to the equilibrium `(m, m)`, with
-- `m = (x₁(t₀) + x₂(t₀)) / 2`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.4 (iii).
example (hF : ∀ t z, s.F t z () = !₂[z 1 - z 0, z 0 - z 1])
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici t₀)) :
    Tendsto x atTop (𝓝 (((x t₀ 0 + x t₀ 1) / 2) • !₂[1, 1])) := by
  -- `x(t)` is the equilibrium `(m, m)` plus a decaying multiple of `(1, -1)`
  have hdecay : Tendsto (fun t => Real.exp (-2 * (t - t₀))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => 2 * (t - t₀)) atTop atTop :=
      (by simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-t₀) tendsto_id :
        Tendsto (fun t : ℝ => t - t₀) atTop atTop).const_mul_atTop two_pos
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).congr fun t => by
      simp only [Function.comp, neg_mul]
  have hlim := (tendsto_const_nhds (x := ((x t₀ 0 + x t₀ 1) / 2) • !₂[(1 : ℝ), 1])).add
    (((hdecay.mul_const (x t₀ 0 - x t₀ 1)).div_const 2).smul_const !₂[(1 : ℝ), -1])
  rw [zero_mul, zero_div, zero_smul, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  obtain ⟨h1, h2⟩ := laplacian_sum_diff hF hx t ht
  rw [neg_mul] at h2
  ext i
  fin_cases i <;> simp <;> linarith

-- The harmonic oscillator `ẋ₁ = x₂`, `ẋ₂ = -x₁`, (6.11), has the skew-symmetric
-- `A = [[0, 1], [-1, 0]]`, `μ₂(A) = 0`, and is infinitesimally nonexpansive in the Euclidean norm.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.4 (iv).
example (hF : ∀ t z, s.F t z () = !₂[z 1, -z 0]) :
    (VectorNorm.lpNorm ℝ 2).logNorm !![0, 1; -1, 0] = 0 ∧
      s.IsInfinitesimallyContractingOn (fun _ => ()) univ 0 := by
  refine ⟨Matrix.logNorm_euclidean_eq_zero_of_transpose_eq_neg ?_,
    Filter.Eventually.of_forall fun t => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [oneSidedLipschitz_le_iff_inner]
  intro a _ b _
  simp only [ContinuousSystem.vectorField, hF, EuclideanSpace.norm_sq_eq, PiLp.inner_apply]
  simp [Fin.sum_univ_two]
  nlinarith

-- The origin is the unique equilibrium of the harmonic oscillator.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.4 (iv).
example (hF : ∀ t z, s.F t z () = !₂[z 1, -z 0]) : ∀ t z, s.F t z () = 0 ↔ z = 0 := by
  intro t z
  rw [hF]
  constructor
  · intro h
    ext i
    fin_cases i
    · simpa using congrArg (· 1) h
    · simpa using congrArg (· 0) h
  · rintro rfl
    ext i
    fin_cases i <;> simp

-- `e^{At}`, `A = [[0, 1], [-1, 0]]`, is the clockwise rotation through angle `t`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.4 (iv).
example (t : ℝ) :
    NormedSpace.exp (t • !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) =
      !![cos t, sin t; -sin t, cos t] := by
  -- `a + b i ↦ [[a, b], [-b, a]]` is a continuous ring homomorphism sending `t i` to `t J`
  let f : ℂ →+* Matrix (Fin 2) (Fin 2) ℝ :=
    { toFun := fun z => !![z.re, z.im; -z.im, z.re]
      map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
      map_mul' := fun z w => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
      map_add' := fun z w => by
        ext i j; fin_cases i <;> fin_cases j <;> simp; ring }
  have hf : Continuous f := continuous_pi fun i => continuous_pi fun j => by
    fin_cases i <;> fin_cases j
    exacts [Complex.continuous_re, Complex.continuous_im, Complex.continuous_im.neg,
      Complex.continuous_re]
  let _ := Matrix.linftyOpNormedRing (n := Fin 2) (α := ℝ)
  have h1 : (t • !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) = f (t * Complex.I) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [f]
  have h2 := NormedSpace.map_exp f hf (t * Complex.I)
  rw [← Complex.exp_eq_exp_ℂ] at h2
  rw [h1]
  refine Eq.trans ?_ h2.symm |>.trans ?_
  · rfl
  ext i j
  fin_cases i <;> fin_cases j <;> simp [f, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The harmonic oscillator moves `z` to `cos θ z + sin θ (z₂, -z₁)` in time `θ`; this rotation
preserves the Euclidean norm. -/
private lemma norm_rotation (θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    ‖cos θ • z + sin θ • !₂[z 1, -z 0]‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  simp
  linear_combination (z 0 ^ 2 + z 1 ^ 2) * sin_sq_add_cos_sq θ

/-- Along the harmonic oscillator, `x(t) = cos (t - t₀) x(t₀) + sin (t - t₀) (x₂(t₀), -x₁(t₀))`. -/
private lemma harmonic_eq_rotation (hF : ∀ t z, s.F t z () = !₂[z 1, -z 0]) {t₁ : ℝ}
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ t₁)) :
    ∀ t ∈ Icc t₀ t₁, x t = cos (t - t₀) • x t₀ + sin (t - t₀) • !₂[x t₀ 1, -x t₀ 0] := by
  have hv : s.vectorField (fun _ => ()) = fun _ z => !₂[z 1, -z 0] :=
    funext fun t => funext fun z => hF t z
  -- the rotation is a classical solution
  have hφ : s.IsTrajectoryOn (fun _ => ())
      (fun t => cos (t - t₀) • x t₀ + sin (t - t₀) • !₂[x t₀ 1, -x t₀ 0]) (Icc t₀ t₁) := by
    rw [ContinuousSystem.isTrajectoryOn_iff_isIntegralCurveOn_of_continuous
      (by rw [hv]; fun_prop) ordConnected_Icc]
    intro t _
    refine ((((hasDerivAt_id t).sub_const t₀).cos.smul_const (x t₀)).add
      (((hasDerivAt_id t).sub_const t₀).sin.smul_const _)).hasDerivWithinAt.congr_deriv ?_
    rw [hv]
    ext i
    fin_cases i <;> simp
    ring
  -- the field is an isometry, hence `1`-Lipschitz
  have hL : LipschitzWith 1 fun z : EuclideanSpace ℝ (Fin 2) => !₂[z 1, -z 0] :=
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
      refine le_of_eq ?_
      simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      simp
      congr 1
      ring
  intro t ht
  exact ContinuousSystem.hasUniqueSolutions_of_lipschitz (fun _ => by rw [hv]; exact hL) t₀ t₁
    x _ hx hφ (mapsTo_univ _ _) (mapsTo_univ _ _) (by simp) ht

-- Every trajectory of the harmonic oscillator is `2π`-periodic and has constant Euclidean norm.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.4 (iv).
example (hF : ∀ t z, s.F t z () = !₂[z 1, -z 0])
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici t₀)) :
    ∀ t ∈ Ici t₀, x (t + 2 * π) = x t ∧ ‖x t‖ = ‖x t₀‖ := by
  intro t ht
  have hrot := harmonic_eq_rotation hF (hx.mono (Icc_subset_Ici_self : Icc t₀ (t + 2 * π) ⊆ Ici t₀))
  have ht' : t ∈ Icc t₀ (t + 2 * π) := ⟨ht, by linarith [pi_pos]⟩
  refine ⟨?_, by rw [hrot t ht', norm_rotation]⟩
  rw [hrot t ht', hrot (t + 2 * π) ⟨by linarith [pi_pos, mem_Ici.1 ht], le_rfl⟩,
    show t + 2 * π - t₀ = t - t₀ + 2 * π by ring, cos_add_two_pi, sin_add_two_pi]

-- Every circle about the origin is forward invariant for the harmonic oscillator.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.4 (iv).
example (hF : ∀ t z, s.F t z () = !₂[z 1, -z 0]) (r : ℝ) :
    s.IsForwardInvariant (fun _ => ()) (sphere 0 r) := by
  intro t₀ t₁ x hx hx₀ t ht
  rw [mem_sphere_zero_iff_norm] at hx₀ ⊢
  rw [harmonic_eq_rotation hF hx t ht, norm_rotation, hx₀]

end FourBehaviors

/-! ## The harmonic oscillator and the dichotomy -/

/-- Polar coordinates in the plane: `p = ‖p‖ (cos α, sin α)` for some angle `α`. -/
private lemma exists_polar (p : EuclideanSpace ℝ (Fin 2)) :
    ∃ α, p 0 = ‖p‖ * cos α ∧ p 1 = ‖p‖ * sin α := by
  have hn : ‖(⟨p 0, p 1⟩ : ℂ)‖ = ‖p‖ := by
    rw [Complex.norm_def, EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.normSq_mk]
    simp [sq]
  exact ⟨Complex.arg ⟨p 0, p 1⟩, by rw [← hn, Complex.norm_mul_cos_arg],
    by rw [← hn, Complex.norm_mul_sin_arg]⟩

/-- Every point `y` of the circle through `z` is a rotation `cos φ z + sin φ (z₂, -z₁)` of `z`. -/
private lemma exists_rotation_eq {z y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ = ‖z‖) :
    ∃ φ, cos φ • z + sin φ • !₂[z 1, -z 0] = y := by
  obtain ⟨α, ha0, ha1⟩ := exists_polar z
  obtain ⟨β, hb0, hb1⟩ := exists_polar y
  rw [hy] at hb0 hb1
  refine ⟨α - β, ?_⟩
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp [ha0, ha1, hb0, cos_sub, sin_sub]
    linear_combination ‖z‖ * cos β * sin_sq_add_cos_sq α
  · simp [ha0, ha1, hb1, cos_sub, sin_sub]
    linear_combination ‖z‖ * sin β * sin_sq_add_cos_sq α

-- Every trajectory of the harmonic oscillator `ẋ₁ = x₂`, `ẋ₂ = -x₁` has as ω-limit set the circle
-- about the origin through its initial state.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.2.3.
example {Y : Type*} {s : ContinuousSystem (EuclideanSpace ℝ (Fin 2)) Unit Y}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ}
    (hF : ∀ t z, s.F t z () = !₂[z 1, -z 0])
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici t₀)) :
    omegaLimitSet x = sphere 0 ‖x t₀‖ := by
  have hrot : ∀ t ∈ Ici t₀,
      x t = cos (t - t₀) • x t₀ + sin (t - t₀) • !₂[x t₀ 1, -x t₀ 0] := fun t ht =>
    harmonic_eq_rotation hF (hx.mono Icc_subset_Ici_self) t ⟨ht, le_rfl⟩
  refine subset_antisymm (omegaLimitSet_subset_of_eventually_mem isClosed_sphere ?_) ?_
  · -- the trajectory stays on the circle
    filter_upwards [Filter.eventually_ge_atTop t₀] with t ht
    rw [mem_sphere_zero_iff_norm, hrot t ht, norm_rotation]
  · -- every point of the circle is reached once per period
    intro y hy
    obtain ⟨φ, rfl⟩ := exists_rotation_eq (mem_sphere_zero_iff_norm.1 hy)
    rw [mem_omegaLimitSet_iff]
    intro U hU
    rw [Filter.frequently_atTop]
    intro A
    obtain ⟨n, hn⟩ := exists_nat_gt ((max A t₀ - t₀ - φ) / (2 * π))
    have htn : max A t₀ ≤ t₀ + φ + n * (2 * π) := by
      rw [div_lt_iff₀ (by positivity)] at hn; linarith
    refine ⟨_, (le_max_left _ _).trans htn, ?_⟩
    rw [hrot _ ((le_max_right _ _).trans htn), show t₀ + φ + n * (2 * π) - t₀ =
      φ + n * (2 * π) by ring, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]
    exact mem_of_mem_nhds hU

-- The closed balls of radius `2R` about the points of the circle of radius `R` intersect in the
-- disk of radius `R`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.2.3.
example {R : ℝ} (hR : 0 ≤ R) :
    ⋂ p ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) R, closedBall p (2 * R) = closedBall 0 R := by
  ext z
  simp only [mem_iInter, mem_closedBall, mem_sphere, dist_zero_right]
  constructor
  · intro h
    by_contra hz
    push Not at hz
    have hz0 : 0 < ‖z‖ := hR.trans_lt hz
    have h1 := h (-(R / ‖z‖) • z) (by
      rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR hz0.le),
        div_mul_cancel₀ _ hz0.ne'])
    rw [dist_eq_norm, show z - -(R / ‖z‖) • z = (1 + R / ‖z‖) • z by module,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), add_mul,
      div_mul_cancel₀ _ hz0.ne', one_mul] at h1
    linarith
  · intro hz p hp
    calc dist z p ≤ ‖z‖ + ‖p‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
      _ ≤ 2 * R := by linarith

/-! ## A nonconvex equilibrium set in the ℓ∞ norm -/

section PolyhedralNonconvex

open scoped ENNReal

variable {Y : Type*} {s : ContinuousSystem (Fin 2 → ℝ) Unit Y} {g : ℝ → ℝ}

-- The Jacobian `[[0, 0], [b, -1]]` of `F(x₁, x₂) = (0, g(x₁) - x₂)`, with `b = g'(x₁)`, has ℓ∞
-- log norm `max {0, |b| - 1}`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.5 (ii).
example (b : ℝ) : (VectorNorm.lpNorm ℝ ∞).logNorm !![0, 0; b, -1] = max 0 (|b| - 1) := by
  rw [Matrix.logNorm_linfty]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_) (max_le ?_ ?_)
  · fin_cases i
    · simp
    · simp; linarith [le_max_right 0 (|b| - 1)]
  · exact le_trans (by simp) (Finset.le_sup' _ (Finset.mem_univ 0))
  · exact le_trans (by simp) (Finset.le_sup' _ (Finset.mem_univ 1))

-- For `g` differentiable with `|g'| ≤ 1`, the field `F(x₁, x₂) = (0, g(x₁) - x₂)` is
-- infinitesimally nonexpansive in the ℓ∞ norm, the norm of `Fin 2 → ℝ`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.5 (ii).
example (hg : Differentiable ℝ g)
    (hg' : ∀ a, |deriv g a| ≤ 1)
    (hF : ∀ t z, s.F t z () = ![0, g (z 0) - z 1]) :
    s.IsInfinitesimallyContractingOn (fun _ => ()) univ 0 := by
  sorry

-- The equilibrium set of `F(x₁, x₂) = (0, g(x₁) - x₂)` is the graph `{(a, g(a)) : a ∈ ℝ}`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.5 (ii).
example (hF : ∀ t z, s.F t z () = ![0, g (z 0) - z 1]) (t : ℝ) :
    {z | s.F t z () = 0} = {z | z 1 = g (z 0)} := by
  ext z
  simp only [Set.mem_ofPred_eq, hF]
  constructor
  · intro h
    have := congrFun h 1
    simp at this
    linarith
  · intro h
    ext i
    fin_cases i <;> simp [h]

-- The graph of a continuous `g` is path-connected.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.5 (ii).
example (hg : Continuous g) : IsPathConnected {z : Fin 2 → ℝ | z 1 = g (z 0)} := by
  have : {z : Fin 2 → ℝ | z 1 = g (z 0)} = range fun a => ![a, g a] := by
    ext z
    simp only [Set.mem_ofPred_eq, mem_range]
    constructor
    · intro h
      refine ⟨z 0, ?_⟩
      ext i
      fin_cases i <;> simp [h]
    · rintro ⟨a, rfl⟩
      simp
  rw [this, ← image_univ]
  exact isPathConnected_univ.image (by fun_prop)

-- The graph of `g` is not convex unless `g` is affine.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.5 (ii).
example (hg : ¬ ∃ m c : ℝ, ∀ a, g a = m * a + c) :
    ¬ Convex ℝ {z : Fin 2 → ℝ | z 1 = g (z 0)} := by
  intro hconv
  -- convex combinations of points of the graph stay on the graph
  have key : ∀ a b θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      g ((1 - θ) * a + θ * b) = (1 - θ) * g a + θ * g b := by
    intro a b θ h0 h1
    have := hconv (x := ![a, g a]) (y := ![b, g b]) (by simp) (by simp) (by linarith : 0 ≤ 1 - θ)
      h0 (by ring)
    simpa using this.symm
  refine hg ⟨g 1 - g 0, g 0, fun a => ?_⟩
  rcases le_or_gt a 0 with ha | ha
  · -- `0` is a convex combination of `a` and `1`
    have h := key a 1 (-a / (1 - a)) (div_nonneg (by linarith) (by linarith))
      ((div_le_one (by linarith)).2 (by linarith))
    have h1a : (1 - a) ≠ 0 := by linarith
    have e : (1 - -a / (1 - a)) * a + -a / (1 - a) * 1 = 0 := by field_simp; ring
    rw [e] at h
    have e2 : 1 - -a / (1 - a) = 1 / (1 - a) := by field_simp; ring
    rw [e2] at h
    field_simp at h
    linarith
  rcases le_or_gt a 1 with ha1 | ha1
  · have h := key 0 1 a ha.le ha1
    simp only [mul_zero, zero_add, mul_one] at h
    rw [h]; ring
  · -- `1` is a convex combination of `0` and `a`
    have h := key 0 a (1 / a) (by positivity) ((div_le_one (by linarith)).2 ha1.le)
    have e : (1 - 1 / a) * 0 + 1 / a * a = 1 := by field_simp; ring
    rw [e] at h
    field_simp at h
    linarith

end PolyhedralNonconvex

/-! ## Delay and round constants of the discrete-time convergence estimate -/

section DelayRoundConstants

variable {κ ϑ q δ d₀ : ℝ}

/-- The least natural number above a real `x` is `⌈x⌉₊`. -/
private lemma sInf_setOf_le_natCast (x : ℝ) : sInf {j : ℕ | x ≤ j} = ⌈x⌉₊ :=
  le_antisymm (Nat.sInf_le (Nat.le_ceil x))
    (le_csInf ⟨_, Nat.le_ceil x⟩ fun _ hj => Nat.ceil_le.2 hj)

/-- For `κ, ϑ > 0` and `q ∈ (0, 1)`, `κ qʲ ≤ ϑ` iff `j ≥ log (κ / ϑ) / (-log q)`. -/
private lemma mul_pow_le_iff (hκ : 0 < κ) (hϑ : 0 < ϑ) (hq : q ∈ Ioo 0 1) (j : ℕ) :
    κ * q ^ j ≤ ϑ ↔ log (κ / ϑ) / (-log q) ≤ j := by
  have hlog : 0 < -log q := neg_pos.2 (log_neg hq.1 hq.2)
  rw [div_le_iff₀ hlog, ← log_le_log_iff (by have := hq.1; positivity) hϑ, log_mul hκ.ne'
    (pow_ne_zero _ hq.1.ne'), log_pow, log_div hκ.ne' hϑ.ne']
  constructor <;> intro h <;> linarith

/-- A set of natural numbers containing `1` but not `0` has infimum `1`. -/
private lemma sInf_eq_one {S : Set ℕ} (h1 : 1 ∈ S) (h0 : 0 ∉ S) : sInf S = 1 :=
  le_antisymm (Nat.sInf_le h1) (Nat.one_le_iff_ne_zero.2 fun h =>
    (Nat.sInf_eq_zero.1 h).elim h0 fun he => by simp [he] at h1)

/-- For `κ = 1` the overshoot delay is `0`. -/
private lemma sInf_one_mul_pow_le_one : sInf {j : ℕ | 1 * q ^ j ≤ 1} = 0 :=
  Nat.sInf_eq_zero.2 (Or.inl (by simp))

/-- For `κ = 1` and `ϑ = q < 1` the round length is `1`. -/
private lemma sInf_one_mul_pow_le_self (hq : q < 1) : sInf {j : ℕ | 1 * q ^ j ≤ q} = 1 :=
  sInf_eq_one (by simp) (by simp; linarith)

/-- With `q = 0` the linear–geometric decay sequence is `d₀` at `k = 0` and `max {d₀ - k h, 0}`
afterwards. -/
private lemma linearGeometricDecay_zero_right {k : ℕ} {h : ℝ} (hh : 0 < h) :
    linearGeometricDecay k d₀ h 0 = if k = 0 then d₀ else max (d₀ - k * h) 0 := by
  simp only [linearGeometricDecay, linearGeometricDecay.entryIndex, sub_zero, one_mul,
    lt_irrefl, ite_false]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rw [ite_eq_right hk.ne']
  split_ifs with hN
  · -- before the entry index, `d₀ - k h > 0`
    have : ((k - 1 : ℕ) : ℝ) < (d₀ - h) / h := Nat.lt_ceil.1 (by omega)
    rw [Nat.cast_sub hk, Nat.cast_one, lt_div_iff₀ hh] at this
    rw [max_eq_left (by nlinarith)]
  · -- after it, `k h ≥ d₀`
    have h1 := Nat.le_ceil ((d₀ - h) / h)
    have h2 : ((⌈(d₀ - h) / h⌉₊ : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast not_le.1 hN
    rw [div_le_iff₀ hh] at h1
    rw [max_eq_right (by nlinarith)]

-- For `q ∈ (0, 1)`, the overshoot delay `m_κ = min {j ∈ ℕ : κ qʲ ≤ 1}` is
-- `⌈log κ / (-log q)⌉`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.17 (i).
example (hκ : 1 ≤ κ) (hq : q ∈ Ioo 0 1) :
    sInf {j : ℕ | κ * q ^ j ≤ 1} = ⌈log κ / (-log q)⌉₊ := by
  have h := fun j => mul_pow_le_iff (κ := κ) (ϑ := 1) (by linarith) one_pos hq j
  rw [show {j : ℕ | κ * q ^ j ≤ 1} = {j : ℕ | log κ / (-log q) ≤ j} from
    Set.ext fun j => (h j).trans (by rw [div_one]; exact Iff.rfl)]
  exact sInf_setOf_le_natCast _

-- For `q ∈ (0, 1)`, the round length `m_ϑ = min {j ∈ ℕ : κ qʲ ≤ ϑ}` is
-- `⌈log (κ / ϑ) / (-log q)⌉`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.17 (i).
example (hκ : 1 ≤ κ) (hϑ : 0 < ϑ) (hq : q ∈ Ioo 0 1) :
    sInf {j : ℕ | κ * q ^ j ≤ ϑ} = ⌈log (κ / ϑ) / (-log q)⌉₊ := by
  rw [show {j : ℕ | κ * q ^ j ≤ ϑ} = {j : ℕ | log (κ / ϑ) / (-log q) ≤ j} from
    Set.ext (mul_pow_le_iff (by linarith) hϑ hq)]
  exact sInf_setOf_le_natCast _

-- For `q = 0` (with `0⁰ = 1`), the round length is `m_ϑ = 1`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.17 (i).
example (hκ : 1 ≤ κ) (hϑ : ϑ ∈ Ioo 0 1) :
    sInf {j : ℕ | κ * (0 : ℝ) ^ j ≤ ϑ} = 1 := by
  exact sInf_eq_one (by simp [hϑ.1.le]) (by simp; linarith [hϑ.2])

-- For `q = 0`, the overshoot delay `m_κ` is `0` for `κ = 1` and `1` for `κ > 1`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.17 (i).
example (hκ : 1 ≤ κ) :
    sInf {j : ℕ | κ * (0 : ℝ) ^ j ≤ 1} = if κ = 1 then 0 else 1 := by
  split_ifs with h
  · exact Nat.sInf_eq_zero.2 (Or.inl (by simp [h]))
  · exact sInf_eq_one (by simp) (by simpa using lt_of_le_of_ne hκ (Ne.symm h))

-- For `κ = 1`, the overshoot delay is `m_κ = 0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.17 (i).
example : sInf {j : ℕ | 1 * q ^ j ≤ 1} = 0 := by
  exact sInf_one_mul_pow_le_one

-- For `κ = 1` and the comparison factor `ϑ = q`, the round length is `m_ϑ = 1`.  (As a
-- comparison factor, `ϑ = q` must lie in `(0, 1)`, so `q > 0`.)
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.17 (i).
example (hq : q < 1) : sInf {j : ℕ | 1 * q ^ j ≤ q} = 1 := by
  exact sInf_one_mul_pow_le_self hq

-- For `κ = 1` and `ϑ = q`, the effective decay threshold
-- `δ_ϑ = δ (1 - ϑ) / ((1 - q) m_ϑ)` is `δ`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.17 (i).
example (hq : q < 1) :
    δ * (1 - q) / ((1 - q) * ((sInf {j : ℕ | 1 * q ^ j ≤ q} : ℕ) : ℝ)) = δ := by
  rw [sInf_one_mul_pow_le_self hq, Nat.cast_one, mul_one,
    mul_div_cancel_right₀ _ (by linarith : (1 - q) ≠ 0)]

-- For `κ = 1` and `ϑ = q`, the general estimate
-- `lgd((k - m_κ)₊; d₀, δ_ϑ, q)` is exactly the no-overshoot estimate `lgd(k; d₀, δ, q)`
-- (truncated subtraction on `ℕ` is `(k - m_κ)₊`).
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.17 (i).
example (hq : q < 1) (k : ℕ) :
    linearGeometricDecay (k - sInf {j : ℕ | 1 * q ^ j ≤ 1}) d₀
        (δ * (1 - q) / ((1 - q) * ((sInf {j : ℕ | 1 * q ^ j ≤ q} : ℕ) : ℝ))) q =
      linearGeometricDecay k d₀ δ q := by
  rw [sInf_one_mul_pow_le_one, sInf_one_mul_pow_le_self hq, Nat.sub_zero, Nat.cast_one, mul_one,
    mul_div_cancel_right₀ _ (by linarith : (1 - q) ≠ 0)]

-- For `κ = 1` and `q = 0`, the no-overshoot estimate `lgd(k; d₀, δ, 0)` is at least as sharp
-- as the general estimate `lgd((k - m_κ)₊; d₀, δ_ϑ, 0)`, for every `ϑ ∈ (0, 1)`: here
-- `m_κ = 0`, `m_ϑ = 1` and `δ_ϑ = (1 - ϑ) δ < δ`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.17 (i).
example (hδ : 0 < δ) (hϑ : ϑ ∈ Ioo 0 1) (hq : q = 0) (k : ℕ) :
    linearGeometricDecay k d₀ δ q ≤
      linearGeometricDecay (k - sInf {j : ℕ | 1 * q ^ j ≤ 1}) d₀
        (δ * (1 - ϑ) / ((1 - q) * ((sInf {j : ℕ | 1 * q ^ j ≤ ϑ} : ℕ) : ℝ))) q := by
  subst hq
  -- `m_κ = 0`, `m_ϑ = 1` and `δ_ϑ = (1 - ϑ) δ`
  rw [sInf_one_mul_pow_le_one, sInf_eq_one (by simp [hϑ.1.le]) (by simp; linarith [hϑ.2]),
    Nat.sub_zero, Nat.cast_one, sub_zero, mul_one, div_one,
    linearGeometricDecay_zero_right hδ,
    linearGeometricDecay_zero_right (mul_pos hδ (by linarith [hϑ.2]))]
  split_ifs
  · exact le_rfl
  · exact max_le_max
      (by nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hδ.le) hϑ.1.le]) le_rfl

-- For `κ = 1` and `q = 0`, the no-overshoot estimate is strictly sharper at `k = 1` once
-- `d₀ > (1 - ϑ) δ`: `max {d₀ - δ, 0} < d₀ - (1 - ϑ) δ`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.17 (i).
example (hδ : 0 < δ) (hϑ : ϑ ∈ Ioo 0 1) (hq : q = 0) (hd₀ : (1 - ϑ) * δ < d₀) :
    linearGeometricDecay 1 d₀ δ q <
      linearGeometricDecay (1 - sInf {j : ℕ | 1 * q ^ j ≤ 1}) d₀
        (δ * (1 - ϑ) / ((1 - q) * ((sInf {j : ℕ | 1 * q ^ j ≤ ϑ} : ℕ) : ℝ))) q := by
  subst hq
  rw [sInf_one_mul_pow_le_one, sInf_eq_one (by simp [hϑ.1.le]) (by simp; linarith [hϑ.2]),
    Nat.sub_zero, Nat.cast_one, sub_zero, mul_one, div_one,
    linearGeometricDecay_zero_right hδ,
    linearGeometricDecay_zero_right (mul_pos hδ (by linarith [hϑ.2]))]
  simp only [one_ne_zero, ite_false, Nat.cast_one, one_mul]
  rw [max_eq_left (a := d₀ - δ * (1 - ϑ)) (by nlinarith)]
  exact max_lt (by nlinarith [mul_pos hδ hϑ.1]) (by nlinarith)

end DelayRoundConstants

/-! ## Nonexpansivity with algebraic convergence -/

section AlgebraicConvergence

open Filter Topology
open scoped NNReal

/-- Along a scalar flow `ẋ = f(x)` with `r f(r) ≤ 0`, the magnitude does not increase. -/
private lemma abs_le_of_mul_nonpos {Y : Type*} {s : ContinuousSystem ℝ Unit Y} {f : ℝ → ℝ}
    (hF : ∀ t x, s.F t x () = f x)
    (hf : ∀ r, r * f r ≤ 0)
    {x : ℝ → ℝ} {a b : ℝ}
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Icc a b)) :
    ∀ t ∈ Icc a b, |x t| ≤ |x a| := by
  intro t ht
  -- `V(r) = r²` does not increase: `DV(r) f(r) = 2 r f(r) ≤ 0`
  have hV : AntitoneOn (fun t => x t ^ 2) (Icc a b) :=
    hx.antitoneOn_of_fderiv_nonpos (V := fun r => r ^ 2) (D := univ)
      ((contDiff_id (𝕜 := ℝ) (n := 1)).pow 2).locallyLipschitz.locallyLipschitzOn
      (fun _ _ => mem_univ _)
      (Eventually.of_forall fun _ _ => by fun_prop) (Eventually.of_forall fun τ _ => by
        rw [((hasDerivAt_pow 2 (x τ)).hasFDerivAt).fderiv]
        simp only [ContinuousSystem.vectorField_apply, hF,
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
        norm_num
        nlinarith [hf (x τ)])
  exact sq_le_sq.1 (hV ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)

/-- `x(t) = x₀ / √(1 + 2 x₀² (t - t₀))` solves `ẋ = -x³` on `[t₀, ∞)`. -/
private lemma isTrajectoryOn_div_sqrt_of_cubic {Y : Type*} {s : ContinuousSystem ℝ Unit Y}
    (hF : ∀ t x, s.F t x () = -x ^ 3) (x₀ t₀ : ℝ) :
    s.IsTrajectoryOn (fun _ => ()) (fun t => x₀ / √(1 + 2 * x₀ ^ 2 * (t - t₀))) (Ici t₀) := by
  have hv : s.vectorField (fun _ => ()) = fun _ r => -r ^ 3 :=
    funext fun t => funext fun r => hF t r
  rw [ContinuousSystem.isTrajectoryOn_iff_isIntegralCurveOn_of_continuous
    (by rw [hv]; fun_prop) ordConnected_Ici]
  intro t ht
  have hg : 0 < 1 + 2 * x₀ ^ 2 * (t - t₀) := by nlinarith [sq_nonneg x₀, mem_Ici.1 ht]
  have hd : HasDerivAt (fun t => 1 + 2 * x₀ ^ 2 * (t - t₀)) (2 * x₀ ^ 2) t := by
    simpa using (((hasDerivAt_id t).sub_const t₀).const_mul (2 * x₀ ^ 2)).const_add 1
  have hq := Real.sqrt_pos.2 hg
  refine ((hasDerivAt_const t x₀).div (hd.sqrt hg.ne') hq.ne').hasDerivWithinAt.congr_deriv ?_
  rw [hv]
  dsimp only
  rw [div_pow]
  field_simp
  ring

/-- Along `ẋ = -x³`, `x(t) = x(t₀) / √(1 + 2 x(t₀)² (t - t₀))`. -/
private lemma eq_div_sqrt_of_cubic {Y : Type*} {s : ContinuousSystem ℝ Unit Y}
    (hF : ∀ t x, s.F t x () = -x ^ 3) {x : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Icc t₀ t₁)) :
    ∀ t ∈ Icc t₀ t₁, x t = x t₀ / √(1 + 2 * x t₀ ^ 2 * (t - t₀)) :=
  ContinuousSystem.hasUniqueSolutionsOn_of_locallyLipschitzOn_timeInvariant (D := univ) hF
    ((contDiff_id (𝕜 := ℝ) (n := 1)).pow 3).neg.locallyLipschitz.locallyLipschitzOn t₀ t₁ x _
    hx ((isTrajectoryOn_div_sqrt_of_cubic hF (x t₀) t₀).mono Icc_subset_Ici_self)
    (mapsTo_univ _ _) (mapsTo_univ _ _) (by simp)

-- `ẋ = -x³` is not strongly infinitesimally contracting on any neighborhood of the origin,
-- since `(-x³)' = -3x²` vanishes at `0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (6.56).
example {Y : Type*} {s : ContinuousSystem ℝ Unit Y}
    (hF : ∀ t x, s.F t x () = -x ^ 3) :
    ∀ U ∈ 𝓝 (0 : ℝ), ∀ c > 0, ¬ s.IsInfinitesimallyContractingOn (fun _ => ()) U c := by
  intro U hU c hc h
  obtain ⟨t, ht⟩ := h.exists
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  set a := min (ε / 2) (min 1 c / 2) with ha
  have ha0 : 0 < a := lt_min (by positivity) (by positivity)
  have haU : a ∈ U := hball (by
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ha0]
    exact (min_le_left _ _).trans_lt (by linarith))
  -- near the origin `⟪F(a) - F(0), a⟫ = -a⁴` exceeds `-c a²`
  have h1 := (oneSidedLipschitz_le_iff_inner _).1 ht a haU 0 (mem_of_mem_nhds hU)
  simp only [ContinuousSystem.vectorField_apply, hF, RCLike.inner_apply, conj_trivial,
    Real.norm_eq_abs, sq_abs] at h1
  have ha1 : a ≤ 1 / 2 := (min_le_right _ _).trans (by linarith [min_le_left 1 c])
  have hac : a ≤ c / 2 := (min_le_right _ _).trans (by linarith [min_le_right 1 c])
  nlinarith [mul_pos ha0 ha0, mul_pos (mul_pos ha0 ha0) ha0]

-- The origin is the unique, globally asymptotically stable, equilibrium of `ẋ = -x³`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (6.56).
example {Y : Type*} {s : ContinuousSystem ℝ Unit Y}
    (hF : ∀ t x, s.F t x () = -x ^ 3) :
    s.GloballyAsymptoticallyStable 0 := by
  have hmul : ∀ r : ℝ, r * -r ^ 3 ≤ 0 := fun r => by nlinarith [sq_nonneg (r ^ 2)]
  refine ⟨fun ε hε t₀ _ => ⟨ε, hε, fun t₁ x hx _ hx0 t ht => ?_⟩, fun t₀ _ => ⟨?_, ?_⟩⟩
  · rw [sub_zero, Real.norm_eq_abs] at hx0 ⊢
    exact (abs_le_of_mul_nonpos hF hmul hx t ht).trans_lt hx0
  · -- every segment continues as the explicit solution
    intro t₁ x _ hx _
    exact ⟨_, isTrajectoryOn_div_sqrt_of_cubic hF (x t₀) t₀,
      fun t ht => (eq_div_sqrt_of_cubic hF hx t ht).symm⟩
  · intro x hx _
    have hform : ∀ t ∈ Ici t₀, x t = x t₀ / √(1 + 2 * x t₀ ^ 2 * (t - t₀)) := fun t ht =>
      eq_div_sqrt_of_cubic hF (hx.mono Icc_subset_Ici_self) t ⟨ht, le_rfl⟩
    refine Tendsto.congr' (f₁ := fun t => x t₀ / √(1 + 2 * x t₀ ^ 2 * (t - t₀))) ?_ ?_
    · filter_upwards [eventually_ge_atTop t₀] with t ht using (hform t ht).symm
    rcases eq_or_ne (x t₀) 0 with h0 | h0
    · simp [h0]
    · have hlin : Tendsto (fun t => 1 + 2 * x t₀ ^ 2 * (t - t₀)) atTop atTop :=
        tendsto_atTop_add_const_left _ 1 (Tendsto.const_mul_atTop (by positivity)
          (by simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-t₀) tendsto_id))
      exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hlin)

-- The trajectories of `ẋ = -x³` decay algebraically: `|x(t)| = |x(0)| / √(1 + 2 |x(0)|² t)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (6.57).
example {Y : Type*} {s : ContinuousSystem ℝ Unit Y} {x : ℝ → ℝ}
    (hF : ∀ t x, s.F t x () = -x ^ 3)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0)) :
    ∀ t ∈ Ici 0, |x t| = |x 0| / √(1 + 2 * |x 0| ^ 2 * t) := by
  intro t ht
  rw [eq_div_sqrt_of_cubic hF (hx.mono Icc_subset_Ici_self) t ⟨ht, le_rfl⟩, abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _), sq_abs, sub_zero]

/-- Along `x(k + 1) = x(k) / (1 + |x(k)|)` from `k₀`, `|x(k₀ + n)| = |x(k₀)| / (1 + n |x(k₀)|)`. -/
private lemma abs_eq_div_of_rational_step {x : ℕ → ℝ} {k₀ : ℕ}
    (hx : ∀ k ≥ k₀, x (k + 1) = x k / (1 + |x k|)) (n : ℕ) :
    |x (k₀ + n)| = |x k₀| / (1 + n * |x k₀|) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 0 < 1 + n * |x k₀| := by positivity
    rw [← add_assoc, hx _ (Nat.le_add_right _ _), abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 1 + |x (k₀ + n)|), ih]
    field_simp
    push_cast
    ring

-- `x(k + 1) = x(k) / (1 + |x(k)|)` is not strongly contracting on any neighborhood of the
-- origin, since the derivative `(1 + |x|)⁻²` of the map equals one at `0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (6.56).
example {Y : Type*} {s : DiscreteSystem ℝ Unit Y}
    (hF : ∀ k x, s.F k x () = x / (1 + |x|)) :
    ∀ U ∈ 𝓝 (0 : ℝ), ∀ ρ : ℝ≥0, ρ < 1 → ¬ s.IsContractingOn (fun _ => ()) U ρ := by
  intro U hU ρ hρ h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hρ' : (ρ : ℝ) < 1 := by exact_mod_cast hρ
  set a := min (ε / 2) ((1 - ρ) / 2) with ha
  have ha0 : 0 < a := lt_min (by positivity) (by linarith)
  have haU : a ∈ U := hball (by
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ha0]
    exact (min_le_left _ _).trans_lt (by linarith))
  -- the map moves `a` and `0` apart by the factor `1 / (1 + a) > ρ`
  have hlip := (lipschitzConstant_le_iff.1 (h 0)).dist_le_mul a haU 0 (mem_of_mem_nhds hU)
  simp only [DiscreteSystem.vectorField, hF, Real.dist_eq, abs_zero, add_zero, div_one, sub_zero,
    abs_div, abs_of_pos ha0, abs_of_pos (by positivity : (0 : ℝ) < 1 + a)] at hlip
  rw [div_le_iff₀ (by positivity)] at hlip
  have : (ρ : ℝ) * a ≤ a := mul_le_of_le_one_left ha0.le hρ'.le
  nlinarith [min_le_right (ε / 2) ((1 - ρ) / 2)]

-- The origin is the unique, globally asymptotically stable, fixed point of
-- `x(k + 1) = x(k) / (1 + |x(k)|)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (6.56).
example {Y : Type*} {s : DiscreteSystem ℝ Unit Y}
    (hF : ∀ k x, s.F k x () = x / (1 + |x|)) :
    s.GloballyAsymptoticallyStable 0 := by
  have hformula : ∀ (k₀ : ℕ) (x : ℕ → ℝ), s.IsTrajectoryOn (fun _ => ()) x (Ici k₀) →
      ∀ n : ℕ, |x (k₀ + n)| = |x k₀| / (1 + n * |x k₀|) := fun k₀ x hx =>
    abs_eq_div_of_rational_step fun k hk => by rw [hx k hk, DiscreteSystem.vectorField, hF]
  refine ⟨fun ε hε k₀ => ⟨ε, hε, fun x hx _ hx0 k hk => ?_⟩, fun k₀ x hx _ => ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [sub_zero, Real.norm_eq_abs] at hx0 ⊢
    rw [hformula k₀ x hx n]
    exact (div_le_self (abs_nonneg _) (le_add_of_nonneg_right (by positivity))).trans_lt hx0
  · rw [← Filter.tendsto_add_atTop_iff_nat k₀, tendsto_zero_iff_abs_tendsto_zero]
    have hf : (abs ∘ fun n => x (n + k₀)) = fun n : ℕ => |x k₀| / (1 + n * |x k₀|) :=
      funext fun n => by simp [add_comm n k₀, hformula k₀ x hx n]
    rw [hf]
    rcases (abs_nonneg (x k₀)).eq_or_lt with h0 | hpos
    · simp [← h0]
    · exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1
        (tendsto_natCast_atTop_atTop.atTop_mul_const hpos))

-- The trajectories of `x(k + 1) = x(k) / (1 + |x(k)|)` decay algebraically:
-- `|x(k)| = |x(0)| / (1 + k |x(0)|)`, by taking reciprocals in `|x(k+1)| = |x(k)| / (1 + |x(k)|)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (6.57).
example {Y : Type*} {s : DiscreteSystem ℝ Unit Y} {x : ℕ → ℝ}
    (hF : ∀ k x, s.F k x () = x / (1 + |x|))
    (hx : s.IsTrajectory (fun _ => ()) x) :
    ∀ k : ℕ, |x k| = |x 0| / (1 + k * |x 0|) := by
  intro k
  simpa using abs_eq_div_of_rational_step (k₀ := 0)
    (fun k _ => by rw [hx k, DiscreteSystem.vectorField, hF]) k

end AlgebraicConvergence

/-! ## Exact linear–exponential and linear–geometric convergence -/

section SaturatedConvergence

open Filter Topology
open scoped NNReal

variable {c δ : ℝ} {Y : Type*}

/-- The symmetric saturation is `min δ (max (-δ) r)`. -/
private lemma symmetricSaturation_eq_min_max (δ r : ℝ) :
    symmetricSaturation δ r = min δ (max (-δ) r) := by
  rw [symmetricSaturation, saturation_apply, ← EReal.coe_strictMono.monotone.map_max,
    ← EReal.coe_strictMono.monotone.map_min, EReal.toReal_coe]

/-- Along `ẋ = -c sat_δ(x)`, `c, δ > 0`, the magnitude from `t₀` is the linear–exponential decay
profile: `|x(t + t₀)| = led(t; |x(t₀)|, δ, c)` for `t ≥ 0`. -/
private lemma abs_eq_linearExponentialDecay {s : ContinuousSystem ℝ Unit Y} {x : ℝ → ℝ}
    {t₀ : ℝ}
    (hc : 0 < c)
    (hδ : 0 < δ)
    (hF : ∀ t x, s.F t x () = -c * symmetricSaturation δ x)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici t₀)) :
    ∀ t ∈ Ici 0, |x (t + t₀)| = linearExponentialDecay t |x t₀| δ c := by
  -- `σ x(· + t₀)`, with `σ = ±1` the sign of `x(t₀)`, solves `ṙ = -c sat_δ(r)`, `r(0) = |x(t₀)|`
  set σ : ℝ := if 0 ≤ x t₀ then 1 else -1 with hσ
  have hσσ : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
  have hσx : σ * x t₀ = |x t₀| := by
    rw [hσ]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h), neg_one_mul]
  have hodd : ∀ r, symmetricSaturation δ (σ * r) = σ * symmetricSaturation δ r := fun r => by
    rw [hσ]; split_ifs
    · simp
    · simp only [neg_one_mul, symmetricSaturation_eq_min_max, min_def, max_def]
      split_ifs <;> linarith
  have hy := (hx.comp_add_of_mapsTo (fun _ _ => funext fun z => funext fun u => by
      rw [hF, hF]) t₀ (J := Ici 0) fun t (ht : 0 ≤ t) => show t₀ ≤ t + t₀ by linarith).semiconj
    (s' := ContinuousSystem.autonomous (fun _ ρ => -c * symmetricSaturation δ ρ)
      (fun _ _ => ())) (u' := fun _ => ()) (σ • ContinuousLinearMap.id ℝ ℝ) 0
    (fun t r => by simp [hF, hodd]; ring)
  have heq := ContinuousSystem.IsTrajectoryOn.eqOn_linearExponentialDecay (abs_nonneg (x t₀)) hδ hc
    hy (by simp [hσx])
  intro t ht
  have h1 := heq ht
  simp only [zero_add, FunLike.coe_smul, ContinuousLinearMap.coe_id', Pi.smul_apply,
    id_eq, smul_eq_mul] at h1
  rw [← one_mul |x (t + t₀)|, ← hσσ, ← abs_mul, h1, abs_of_nonneg]
  exact (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans
    (mul_exp_le_linearExponentialDecay (abs_nonneg _) hδ hc ht)

-- `ẋ = -c sat_δ(x)` is infinitesimally nonexpansive.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (6.58).
example {s : ContinuousSystem ℝ Unit Y}
    (hc : 0 < c)
    (hF : ∀ t x, s.F t x () = -c * symmetricSaturation δ x) :
    s.IsInfinitesimallyContractingOn (fun _ => ()) univ 0 := by
  refine Eventually.of_forall fun t => ?_
  rw [oneSidedLipschitz_le_iff_inner]
  intro a _ b _
  simp only [ContinuousSystem.vectorField_apply, hF, symmetricSaturation_eq_min_max,
    RCLike.inner_apply, conj_trivial, neg_zero, zero_mul]
  -- the saturation is nondecreasing
  have hm : 0 ≤ (a - b) * (min δ (max (-δ) a) - min δ (max (-δ) b)) := by
    simp only [min_def, max_def]
    split_ifs <;> nlinarith
  nlinarith [mul_nonneg hc.le hm]

-- The origin is the unique equilibrium of `ẋ = -c sat_δ(x)`, and it is globally asymptotically
-- stable.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (6.58).
example {s : ContinuousSystem ℝ Unit Y}
    (hc : 0 < c)
    (hδ : 0 < δ)
    (hF : ∀ t x, s.F t x () = -c * symmetricSaturation δ x) :
    s.GloballyAsymptoticallyStable 0 := by
  have hv : ∀ t, s.vectorField (fun _ => ()) t = fun r => -c * symmetricSaturation δ r :=
    fun t => funext fun r => by rw [ContinuousSystem.vectorField_apply, hF]
  -- `r sat_δ(r) ≥ 0`, so the magnitude does not increase
  have hmul : ∀ r, r * (-c * symmetricSaturation δ r) ≤ 0 := fun r => by
    have : 0 ≤ r * symmetricSaturation δ r := by
      rw [symmetricSaturation_eq_min_max]
      simp only [min_def, max_def]
      split_ifs <;> nlinarith
    nlinarith
  refine ⟨fun ε hε t₀ _ => ⟨ε, hε, fun t₁ x hx _ hx0 t ht => ?_⟩, fun t₀ _ => ⟨?_, ?_⟩⟩
  · rw [sub_zero, Real.norm_eq_abs] at hx0 ⊢
    exact (abs_le_of_mul_nonpos hF hmul hx t ht).trans_lt hx0
  · -- globally Lipschitz, hence forward complete
    refine ContinuousSystem.isForwardComplete_of_lipschitz (K := ‖-c‖₊ * 1) ?_ (fun t => ?_) t₀
    · rw [show s.vectorField (fun _ => ()) = fun _ r => -c * symmetricSaturation δ r from
        funext hv]
      exact (continuous_const.mul (lipschitzWith_symmetricSaturation δ).continuous).comp
        continuous_snd
    · rw [hv]
      exact (lipschitzWith_smul (-c)).comp (lipschitzWith_symmetricSaturation δ)
  · intro x hx _
    -- the magnitude is the linear–exponential decay profile, whose tail is exponential
    set T := max 0 ((|x t₀| / δ - 1) / c)
    have htail : Tendsto (fun t => min |x t₀| δ * Real.exp (-c * (t - T))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t => c * (t - T)) atTop atTop :=
        (tendsto_atTop_add_const_right _ (-T) tendsto_id).const_mul_atTop hc
      simpa [neg_mul] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul
        (min |x t₀| δ)
    have hled : Tendsto (fun t => |x (t + t₀)|) atTop (𝓝 0) := by
      refine htail.congr' ?_
      filter_upwards [eventually_gt_atTop T, eventually_ge_atTop 0] with t hT h0
      rw [abs_eq_linearExponentialDecay hc hδ hF hx t h0, linearExponentialDecay]
      exact (ite_eq_right (not_le.2 hT)).symm
    have := (tendsto_zero_iff_abs_tendsto_zero _).2 hled
    exact (this.comp (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id)).congr fun t => by
      simp

-- `ẋ = -c sat_δ(x)` is strongly infinitesimally contracting with rate `c` on `[-δ, δ]`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (6.58).
example {s : ContinuousSystem ℝ Unit Y}
    (hF : ∀ t x, s.F t x () = -c * symmetricSaturation δ x) :
    s.IsInfinitesimallyContractingOn (fun _ => ()) (Icc (-δ) δ) c := by
  refine Eventually.of_forall fun t => ?_
  rw [oneSidedLipschitz_le_iff_inner]
  intro a ha b hb
  -- on `[-δ, δ]` the saturation is the identity
  simp only [ContinuousSystem.vectorField_apply, hF, symmetricSaturation_eq_min_max,
    max_eq_right ha.1, min_eq_right ha.2, max_eq_right hb.1, min_eq_right hb.2,
    RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
  nlinarith

-- `ẋ = -c sat_δ(x)` is not strongly infinitesimally contracting on `ℝ`: outside `[-δ, δ]` the
-- vector-field derivative is zero.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (6.58).
example {s : ContinuousSystem ℝ Unit Y}
    (hF : ∀ t x, s.F t x () = -c * symmetricSaturation δ x) :
    ∀ c' > 0, ¬ s.IsInfinitesimallyContractingOn (fun _ => ()) univ c' := by
  intro c' hc' h
  obtain ⟨t, ht⟩ := h.exists
  -- beyond `|δ|` the saturation is constant, so the field is constant
  have hsat : ∀ r, |δ| ≤ r → symmetricSaturation δ r = δ := fun r hr => by
    rw [symmetricSaturation_of_nonneg ((abs_nonneg δ).trans hr),
      min_eq_right ((le_abs_self δ).trans hr)]
  have h := (oneSidedLipschitz_le_iff_inner _).1 ht (|δ| + 2) (mem_univ _) (|δ| + 1) (mem_univ _)
  simp only [ContinuousSystem.vectorField_apply, hF, hsat _ (by linarith : |δ| ≤ |δ| + 2),
    hsat _ (by linarith : |δ| ≤ |δ| + 1), sub_self, inner_zero_left] at h
  norm_num at h
  linarith

-- From `r₀ = |x(0)| > δ`, the magnitude `r(t) = |x(t)|` first decreases linearly,
-- `r(t) = r₀ - c δ t` up to `t⋆ = (r₀ - δ) / (c δ)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (6.59).
example {s : ContinuousSystem ℝ Unit Y} {x : ℝ → ℝ}
    (hc : 0 < c)
    (hδ : 0 < δ)
    (hF : ∀ t x, s.F t x () = -c * symmetricSaturation δ x)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hx₀ : δ < |x 0|) :
    ∀ t ∈ Icc 0 ((|x 0| - δ) / (c * δ)), |x t| = |x 0| - c * δ * t := by
  intro t ht
  have hT : max 0 ((|x 0| / δ - 1) / c) = (|x 0| - δ) / (c * δ) := by
    rw [max_eq_right (div_nonneg (by rw [sub_nonneg, one_le_div hδ]; exact hx₀.le) hc.le)]
    field_simp
  have h := abs_eq_linearExponentialDecay hc hδ hF hx t ht.1
  rw [add_zero, linearExponentialDecay] at h
  simp only [hT, ite_eq_left ht.2] at h
  exact h

-- From `r₀ = |x(0)| > δ`, the magnitude then decays exponentially, `r(t) = δ e^{-c (t - t⋆)}` for
-- `t ≥ t⋆`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (6.59).
example {s : ContinuousSystem ℝ Unit Y} {x : ℝ → ℝ}
    (hc : 0 < c)
    (hδ : 0 < δ)
    (hF : ∀ t x, s.F t x () = -c * symmetricSaturation δ x)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hx₀ : δ < |x 0|) :
    ∀ t ∈ Ici ((|x 0| - δ) / (c * δ)),
      |x t| = δ * Real.exp (-c * (t - (|x 0| - δ) / (c * δ))) := by
  intro t ht
  have hT0 : 0 ≤ (|x 0| - δ) / (c * δ) := div_nonneg (by linarith) (by positivity)
  have hT : max 0 ((|x 0| / δ - 1) / c) = (|x 0| - δ) / (c * δ) := by
    rw [max_eq_right (div_nonneg (by rw [sub_nonneg, one_le_div hδ]; exact hx₀.le) hc.le)]
    field_simp
  have h := abs_eq_linearExponentialDecay hc hδ hF hx t (hT0.trans ht)
  rw [add_zero, linearExponentialDecay] at h
  simp only [hT] at h
  rcases (mem_Ici.1 ht).eq_or_lt with heq | hlt
  · -- at the switching time both phases give `δ`
    rw [h, ite_eq_left heq.ge, ← heq, sub_self, mul_zero, Real.exp_zero, mul_one]
    field_simp
    ring
  · rw [h, ite_eq_right (not_le.2 hlt), min_eq_right hx₀.le]

-- From `r₀ = |x(0)| ≤ δ`, the exponential phase starts immediately: `r(t) = r₀ e^{-c t}`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (6.59).
example {s : ContinuousSystem ℝ Unit Y} {x : ℝ → ℝ}
    (hc : 0 < c)
    (hδ : 0 < δ)
    (hF : ∀ t x, s.F t x () = -c * symmetricSaturation δ x)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hx₀ : |x 0| ≤ δ) :
    ∀ t ∈ Ici 0, |x t| = |x 0| * Real.exp (-c * t) := by
  intro t ht
  rw [← linearExponentialDecay_of_le hδ hc hx₀ ht,
    ← abs_eq_linearExponentialDecay hc hδ hF hx t ht, add_zero]

-- The magnitude `|x(t)|` attains the linear–exponential decay profile `led(t; |x(0)|, δ, c)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.5.2.
example {s : ContinuousSystem ℝ Unit Y} {x : ℝ → ℝ}
    (hc : 0 < c)
    (hδ : 0 < δ)
    (hF : ∀ t x, s.F t x () = -c * symmetricSaturation δ x)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0)) :
    ∀ t ∈ Ici 0, |x t| = linearExponentialDecay t |x 0| δ c := by
  intro t ht
  simpa using abs_eq_linearExponentialDecay hc hδ hF hx t ht

/-- The magnitude after one saturated step: for `δ > 0` and `q ≥ 0`,
`|r - (1 - q) sat_δ(r)| = |r| - (1 - q) min {|r|, δ}`. -/
private lemma abs_sub_mul_symmetricSaturation {q : ℝ≥0} (hδ : 0 < δ) (r : ℝ) :
    |r - (1 - q) * symmetricSaturation δ r| = |r| - (1 - q) * min |r| δ := by
  have hq : (0 : ℝ) ≤ q := q.2
  rw [symmetricSaturation_eq_min_max]
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr]
    simp only [min_def, max_def]
    split_ifs <;> rw [abs_of_nonneg (by nlinarith)] <;> nlinarith
  · rw [abs_of_nonpos hr]
    simp only [min_def, max_def]
    split_ifs <;> rw [abs_of_nonpos (by nlinarith)] <;> nlinarith

-- `x(k + 1) = x(k) - (1 - q) sat_δ(x(k))`, `q ∈ [0, 1)`, is nonexpansive.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (6.58).
example {q : ℝ≥0} {s : DiscreteSystem ℝ Unit Y}
    (hq : q < 1)
    (hF : ∀ k x, s.F k x () = x - (1 - q) * symmetricSaturation δ x) :
    s.IsContractingOn (fun _ => ()) univ 1 := by
  have hq' : (q : ℝ) < 1 := by exact_mod_cast hq
  have hq0 : (0 : ℝ) ≤ q := q.2
  intro k
  rw [ENNReal.coe_one, ← ENNReal.coe_one, lipschitzConstant_le_iff]
  refine LipschitzOnWith.of_dist_le_mul fun r _ t _ => ?_
  simp only [DiscreteSystem.vectorField, hF, Real.dist_eq, NNReal.coe_one, one_mul,
    symmetricSaturation_eq_min_max]
  rcases le_total r t with h | h
  · rw [abs_of_nonpos (sub_nonpos.2 h), abs_sub_comm, abs_le]
    simp only [min_def, max_def]
    split_ifs <;> constructor <;> nlinarith
  · rw [abs_of_nonneg (sub_nonneg.2 h), abs_le]
    simp only [min_def, max_def]
    split_ifs <;> constructor <;> nlinarith

-- The origin is the unique fixed point of `x(k + 1) = x(k) - (1 - q) sat_δ(x(k))`, and it is
-- globally asymptotically stable.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (6.58).
example {q : ℝ≥0} {s : DiscreteSystem ℝ Unit Y}
    (hq : q < 1)
    (hδ : 0 < δ)
    (hF : ∀ k x, s.F k x () = x - (1 - q) * symmetricSaturation δ x) :
    s.GloballyAsymptoticallyStable 0 := by
  have hq' : (q : ℝ) < 1 := by exact_mod_cast hq
  -- the magnitude obeys `|x(k + 1)| = |x(k)| - (1 - q) min {|x(k)|, δ}`
  have hstep : ∀ (k₀ : ℕ) (x : ℕ → ℝ), s.IsTrajectoryOn (fun _ => ()) x (Ici k₀) → ∀ k ≥ k₀,
      |x (k + 1)| = |x k| - (1 - q) * min |x k| δ := fun k₀ x hx k hk => by
    rw [hx k hk, DiscreteSystem.vectorField, hF, abs_sub_mul_symmetricSaturation hδ]
  have hdecr : ∀ r δ : ℝ, 0 ≤ r → 0 < δ → 0 ≤ (1 - (q : ℝ)) * min r δ := fun r δ hr hδ =>
    mul_nonneg (by linarith) (le_min hr hδ.le)
  refine ⟨fun ε hε k₀ => ⟨ε, hε, fun x hx _ hx0 k hk => ?_⟩, fun k₀ x hx _ => ?_⟩
  · rw [sub_zero, Real.norm_eq_abs] at hx0 ⊢
    induction k, hk using Nat.le_induction with
    | base => exact hx0
    | succ k hk ih =>
      rw [hstep k₀ x hx k hk]
      linarith [hdecr |x k| δ (abs_nonneg _) hδ]
  · -- the magnitude decreases to a limit `L`, a fixed point of `r ↦ r - (1 - q) min {r, δ}`
    set r : ℕ → ℝ := fun n => |x (n + k₀)| with hr
    have hrs : ∀ n, r (n + 1) = r n - (1 - q) * min (r n) δ := fun n => by
      simp only [hr, add_right_comm n 1 k₀]
      exact hstep k₀ x hx _ (Nat.le_add_left _ _)
    have hanti : Antitone r := antitone_nat_of_succ_le fun n => by
      rw [hrs]; linarith [hdecr (r n) δ (abs_nonneg _) hδ]
    have hbdd : BddBelow (range r) := ⟨0, by rintro _ ⟨n, rfl⟩; exact abs_nonneg _⟩
    have hL := tendsto_atTop_ciInf hanti hbdd
    set L := ⨅ n, r n
    have hL0 : 0 ≤ L := le_ciInf fun n => abs_nonneg _
    have hfix : L = L - (1 - q) * min L δ := by
      refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 hL) ?_
      simp only [hrs]
      exact hL.sub (tendsto_const_nhds.mul (hL.min tendsto_const_nhds))
    have hmin : min L δ = 0 := by
      have : (1 - (q : ℝ)) * min L δ = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (by linarith)
    have hL' : L = 0 := by
      rcases min_choice L δ with h | h <;> rw [h] at hmin
      · exact hmin
      · exact absurd hmin hδ.ne'
    rw [← Filter.tendsto_add_atTop_iff_nat k₀, tendsto_zero_iff_abs_tendsto_zero]
    rw [hL'] at hL
    exact hL

-- `x(k + 1) = x(k) - (1 - q) sat_δ(x(k))` is strongly contracting with factor `q` on `[-δ, δ]`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (6.58).
example {q : ℝ≥0} {s : DiscreteSystem ℝ Unit Y}
    (hF : ∀ k x, s.F k x () = x - (1 - q) * symmetricSaturation δ x) :
    s.IsContractingOn (fun _ => ()) (Icc (-δ) δ) q := by
  intro k
  rw [lipschitzConstant_le_iff]
  -- on `[-δ, δ]` the saturation is the identity, and the map is `r ↦ q r`
  have hlin : ∀ r ∈ Icc (-δ) δ, s.vectorField (fun _ => ()) k r = q * r := fun r hr => by
    rw [DiscreteSystem.vectorField, hF, symmetricSaturation_eq_min_max,
      max_eq_right hr.1, min_eq_right hr.2]
    ring
  refine LipschitzOnWith.of_dist_le_mul fun r hr t ht => ?_
  rw [hlin r hr, hlin t ht, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
    abs_of_nonneg q.coe_nonneg]

-- `x(k + 1) = x(k) - (1 - q) sat_δ(x(k))` is not strongly contracting on `ℝ`: outside `[-δ, δ]`
-- the map has slope one.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (6.58).
example {q : ℝ≥0} {s : DiscreteSystem ℝ Unit Y}
    (hF : ∀ k x, s.F k x () = x - (1 - q) * symmetricSaturation δ x) :
    ∀ ρ : ℝ≥0, ρ < 1 → ¬ s.IsContractingOn (fun _ => ()) univ ρ := by
  intro ρ hρ h
  have hρ' : (ρ : ℝ) < 1 := by exact_mod_cast hρ
  -- beyond `|δ|` the saturation is constant, and the map has slope one
  have hsat : ∀ r, |δ| ≤ r → symmetricSaturation δ r = δ := fun r hr => by
    rw [symmetricSaturation_of_nonneg ((abs_nonneg δ).trans hr),
      min_eq_right ((le_abs_self δ).trans hr)]
  have hlip := (lipschitzConstant_le_iff.1 (h 0)).dist_le_mul (|δ| + 2) (mem_univ _)
    (|δ| + 1) (mem_univ _)
  simp only [DiscreteSystem.vectorField, hF, hsat _ (by linarith : |δ| ≤ |δ| + 2),
    hsat _ (by linarith : |δ| ≤ |δ| + 1), Real.dist_eq] at hlip
  norm_num at hlip
  exact absurd hlip (not_le.2 hρ)

-- The magnitude obeys `|x(k + 1)| = |x(k)| - (1 - q) min {|x(k)|, δ}`: it decreases by
-- `(1 - q) δ` per step until it enters `[0, δ]`, and is then multiplied by `q`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (6.60).
example {q : ℝ≥0} {s : DiscreteSystem ℝ Unit Y} {x : ℕ → ℝ}
    (hδ : 0 < δ)
    (hF : ∀ k x, s.F k x () = x - (1 - q) * symmetricSaturation δ x)
    (hx : s.IsTrajectory (fun _ => ()) x) :
    ∀ k : ℕ, |x (k + 1)| = |x k| - (1 - q) * min |x k| δ := by
  intro k
  rw [hx k, DiscreteSystem.vectorField, hF, abs_sub_mul_symmetricSaturation hδ]

-- The magnitude `|x(k)|` attains the linear–geometric decay profile `lgd(k; |x(0)|, δ, q)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.5.2.
example {q : ℝ≥0} {s : DiscreteSystem ℝ Unit Y} {x : ℕ → ℝ}
    (hq : q < 1)
    (hδ : 0 < δ)
    (hF : ∀ k x, s.F k x () = x - (1 - q) * symmetricSaturation δ x)
    (hx : s.IsTrajectory (fun _ => ()) x) :
    ∀ k : ℕ, |x k| = linearGeometricDecay k |x 0| δ q := by
  have hq' : (q : ℝ) < 1 := by exact_mod_cast hq
  intro k
  induction k with
  | zero => simp [linearGeometricDecay, linearGeometricDecay.entryIndex]
  | succ k ih =>
    have h0 := abs_nonneg (x 0)
    rw [hx k, DiscreteSystem.vectorField, hF, abs_sub_mul_symmetricSaturation hδ, ih,
      linearGeometricDecay_eq_iterate h0 hδ q.coe_nonneg hq' (k + 1),
      Function.iterate_succ_apply', ← linearGeometricDecay_eq_iterate h0 hδ q.coe_nonneg hq' k,
      symmetricSaturation_of_nonneg (linearGeometricDecay_nonneg h0 hδ q.coe_nonneg hq' k)]

end SaturatedConvergence

/-! ## The biochemical network in the ℓ₁ norm -/

-- In the ℓ₁ norm, two solutions of the biochemical network from the rectangle
-- `V = [0, ∞) × [0, yₘₐₓ]`, driven by the same nonnegative input, do not move apart:
-- `‖z(t) - z̄(t)‖₁ ≤ ‖z(0) - z̄(0)‖₁`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.31.
example {k₀ k₁ k₂ yₘₐₓ : ℝ} (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hyₘₐₓ : 0 < yₘₐₓ)
    {Y : Type*}
    {s : ContinuousSystem
      (WithVectorNorm (VectorNorm.lpNorm ℝ 1 : VectorNorm ℝ (Fin 2 → ℝ))) ℝ Y}
    (hF : ∀ t z v, (s.F t z v).vec =
      ![-k₀ * z.vec 0 + k₁ * z.vec 1 - k₂ * (yₘₐₓ - z.vec 1) * z.vec 0 + v,
        -k₁ * z.vec 1 + k₂ * (yₘₐₓ - z.vec 1) * z.vec 0])
    {u : ℝ → ℝ} (hu : ∀ t, 0 ≤ u t)
    {z zbar : ℝ → WithVectorNorm (VectorNorm.lpNorm ℝ 1 : VectorNorm ℝ (Fin 2 → ℝ))} {t₁ : ℝ}
    (hz : s.IsTrajectoryOn u z (Icc 0 t₁))
    (hzbar : s.IsTrajectoryOn u zbar (Icc 0 t₁))
    (hz₀ : (z 0).vec ∈ univ.pi ![Ici 0, Icc 0 yₘₐₓ])
    (hzbar₀ : (zbar 0).vec ∈ univ.pi ![Ici 0, Icc 0 yₘₐₓ]) :
    ∀ t ∈ Icc 0 t₁, ‖z t - zbar t‖ ≤ ‖z 0 - zbar 0‖ := by
  sorry

/-! ## Four affine planar maps -/

section DiscreteFourBehaviors

open Filter Topology
open scoped NNReal

variable {Y : Type*} {s : DiscreteSystem (EuclideanSpace ℝ (Fin 2)) Unit Y}
  {x : ℕ → EuclideanSpace ℝ (Fin 2)} {ε θ : ℝ}

-- The translation `x(k + 1) = x(k) + (1, 0)` is an isometry of the Euclidean plane, and is
-- nonexpansive.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.3.3 (i).
example (hF : ∀ k z, s.F k z () = z + !₂[1, 0]) :
    (∀ k, Isometry fun z => s.F k z ()) ∧ s.IsContractingOn (fun _ => ()) univ 1 := by
  have hiso : ∀ k, Isometry fun z => s.F k z () := fun k =>
    Isometry.of_dist_eq fun a b => by simp only [hF, dist_add_right]
  exact ⟨hiso, fun k => lipschitzConstant_le_iff.2 (hiso k).lipschitzWith.lipschitzOnWith⟩

-- The translation has no fixed point.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.3.3 (i).
example (hF : ∀ k z, s.F k z () = z + !₂[1, 0]) : ∀ k z, s.F k z () ≠ z := by
  intro k z h
  have := congrArg (· 0) (add_eq_left.1 ((hF k z).symm.trans h))
  simp at this

-- Every orbit of the translation is the arithmetic progression `x(k) = x(0) + k (1, 0)`, and is
-- unbounded.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.3.3 (i).
example (hF : ∀ k z, s.F k z () = z + !₂[1, 0])
    (hx : s.IsTrajectory (fun _ => ()) x) :
    (∀ k : ℕ, x k = x 0 + (k : ℝ) • !₂[1, 0]) ∧ ¬ Bornology.IsBounded (range x) := by
  have hprog : ∀ k : ℕ, x k = x 0 + (k : ℝ) • !₂[1, 0] := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hx k, DiscreteSystem.vectorField, hF, ih, add_assoc, Nat.cast_succ, add_smul, one_smul]
  refine ⟨hprog, fun hb => ?_⟩
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
  have hnorm : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  -- the orbit leaves the ball of radius `C`
  obtain ⟨k, hk⟩ := exists_nat_gt (C + ‖x 0‖)
  have h2 : (k : ℝ) ≤ ‖x k‖ + ‖x 0‖ := by
    calc (k : ℝ) = ‖x k - x 0‖ := by
          rw [hprog k, add_sub_cancel_left, norm_smul, hnorm, mul_one, Real.norm_natCast]
      _ ≤ _ := norm_sub_le _ _
  linarith [hC _ (mem_range_self k)]

-- The radial contraction `x(k + 1) = q x(k)` is contracting with factor `q` (strongly
-- contracting for `q < 1`) in the Euclidean norm.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.3.3 (ii).
example {q : ℝ≥0} (hF : ∀ k z, s.F k z () = (q : ℝ) • z) :
    s.IsContractingOn (fun _ => ()) univ q := by
  intro k
  refine lipschitzConstant_le_iff.2 ?_
  have h : s.vectorField (fun _ => ()) k = fun z => (q : ℝ) • z := funext fun z => hF k z
  rw [h]
  simpa using (lipschitzWith_smul (q : ℝ)).lipschitzOnWith (s := univ)

-- For `q < 1` the radial contraction is nonexpansive.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.3.3 (ii).
example {q : ℝ≥0} (hq : q < 1) (hF : ∀ k z, s.F k z () = (q : ℝ) • z) :
    s.IsContractingOn (fun _ => ()) univ 1 := by
  intro k
  refine lipschitzConstant_le_iff.2 ?_
  have h : s.vectorField (fun _ => ()) k = fun z => (q : ℝ) • z := funext fun z => hF k z
  rw [h]
  exact ((lipschitzWith_smul (q : ℝ)).weaken (by simpa using hq.le)).lipschitzOnWith

-- For `q < 1` the origin is the unique fixed point of the radial contraction.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.3.3 (ii).
example {q : ℝ≥0} (hq : q < 1) (hF : ∀ k z, s.F k z () = (q : ℝ) • z) :
    ∀ k z, s.F k z () = z ↔ z = 0 := by
  have hq' : (q : ℝ) - 1 ≠ 0 := by
    have : (q : ℝ) < 1 := by exact_mod_cast hq
    linarith
  intro k z
  rw [hF, ← sub_eq_zero, show (q : ℝ) • z - z = ((q : ℝ) - 1) • z by rw [sub_smul, one_smul],
    smul_eq_zero, or_iff_right hq']

-- Every orbit of the radial contraction converges to the origin geometrically: `x(k) = qᵏ x(0)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.3.3 (ii).
example {q : ℝ≥0} (hF : ∀ k z, s.F k z () = (q : ℝ) • z)
    (hx : s.IsTrajectory (fun _ => ()) x) :
    ∀ k : ℕ, x k = ((q : ℝ) ^ k) • x 0 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [hx k, DiscreteSystem.vectorField, hF, ih, smul_smul, pow_succ']

/-- `‖A z‖₂² ≤ ‖z‖₂²` for the averaging matrix `A = [[1 - ε, ε], [ε, 1 - ε]]`, `ε ∈ [0, 1]`. -/
private lemma averaging_sq_le (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (a b : ℝ) :
    ((1 - ε) * a + ε * b) ^ 2 + (ε * a + (1 - ε) * b) ^ 2 ≤ a ^ 2 + b ^ 2 := by
  nlinarith [mul_nonneg (mul_nonneg hε₀ (sub_nonneg.2 hε₁)) (sq_nonneg (a - b))]

-- The averaging map `x(k + 1) = A x(k)`, `A = [[1 - ε, ε], [ε, 1 - ε]]`, `ε ∈ [0, 1]`, has
-- `‖A‖₂ = 1` and is nonexpansive in the Euclidean norm.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.3.3 (iii).
example (hε₀ : 0 ≤ ε)
    (hε₁ : ε ≤ 1)
    (hF : ∀ k z, s.F k z () = !₂[(1 - ε) * z 0 + ε * z 1, ε * z 0 + (1 - ε) * z 1]) :
    (VectorNorm.lpNorm ℝ 2).opNorm !![1 - ε, ε; ε, 1 - ε] = 1 ∧
      s.IsContractingOn (fun _ => ()) univ 1 := by
  refine ⟨le_antisymm ?_ ?_, fun k => lipschitzConstant_le_iff.2 ?_⟩
  · refine VectorNorm.opNorm_le_bound _ _ zero_le_one fun v => ?_
    rw [one_mul, ← sq_le_sq₀ (by positivity) (by positivity), VectorNorm.lpNorm_two_sq,
      VectorNorm.lpNorm_two_sq]
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using averaging_sq_le hε₀ hε₁ (v 0) (v 1)
  · -- `(1, 1)` is fixed by `A`
    have h := VectorNorm.le_opNorm (VectorNorm.lpNorm ℝ 2) !![1 - ε, ε; ε, 1 - ε] ![1, 1]
    have hv : Matrix.mulVec !![1 - ε, ε; ε, 1 - ε] ![(1 : ℝ), 1] = ![1, 1] := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
    rw [hv] at h
    have hpos : 0 < VectorNorm.lpNorm ℝ 2 ![(1 : ℝ), 1] := by
      rw [VectorNorm.lpNorm_two_apply]; simp [Fin.sum_univ_two]
    nlinarith
  · refine LipschitzOnWith.of_dist_le_mul fun a _ b _ => ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul,
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp only [DiscreteSystem.vectorField, hF, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (le_of_eq (by ring)).trans (averaging_sq_le hε₀ hε₁ (a 0 - b 0) (a 1 - b 1))

-- For `ε > 0` the fixed-point set of the averaging map is the line `{(a, a) : a ∈ ℝ}`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.3.3 (iii).
example (hε₀ : 0 < ε)
    (hF : ∀ k z, s.F k z () = !₂[(1 - ε) * z 0 + ε * z 1, ε * z 0 + (1 - ε) * z 1]) :
    ∀ k z, s.F k z () = z ↔ ∃ a, z = !₂[a, a] := by
  intro k z
  rw [hF]
  constructor
  · intro h
    have h0 := congrArg (· 0) h
    simp only [Matrix.cons_val_zero] at h0
    have : ε * (z 1 - z 0) = 0 := by linarith
    have h10 := sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hε₀.ne')
    refine ⟨z 0, ?_⟩
    ext i
    fin_cases i
    · simp
    · simpa using h10
  · rintro ⟨a, rfl⟩
    ext i
    fin_cases i <;> simp <;> ring

/-- Along the averaging map, `x₁ + x₂` is conserved and `x₁ - x₂` is multiplied by `1 - 2ε` at
each step. -/
private lemma averaging_sum_diff
    (hF : ∀ k z, s.F k z () = !₂[(1 - ε) * z 0 + ε * z 1, ε * z 0 + (1 - ε) * z 1])
    (hx : s.IsTrajectory (fun _ => ()) x) :
    ∀ k : ℕ, x k 0 + x k 1 = x 0 0 + x 0 1 ∧
      x k 0 - x k 1 = (1 - 2 * ε) ^ k * (x 0 0 - x 0 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h0 : x (k + 1) 0 = (1 - ε) * x k 0 + ε * x k 1 := by
      rw [hx k, DiscreteSystem.vectorField, hF]; simp
    have h1 : x (k + 1) 1 = ε * x k 0 + (1 - ε) * x k 1 := by
      rw [hx k, DiscreteSystem.vectorField, hF]; simp
    rw [h0, h1, pow_succ]
    constructor
    · linarith [ih.1]
    · linear_combination (1 - 2 * ε) * ih.2

-- Along every orbit of the averaging map the sum `x₁ + x₂`, twice the average `m`, is conserved,
-- while `x₁ - x₂` is multiplied by `1 - 2ε` at each step.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.3.3 (iii).
example (hF : ∀ k z, s.F k z () = !₂[(1 - ε) * z 0 + ε * z 1, ε * z 0 + (1 - ε) * z 1])
    (hx : s.IsTrajectory (fun _ => ()) x) :
    ∀ k : ℕ, x k 0 + x k 1 = x 0 0 + x 0 1 ∧
      x k 0 - x k 1 = (1 - 2 * ε) ^ k * (x 0 0 - x 0 1) := by
  exact averaging_sum_diff hF hx

-- For `ε ∈ (0, 1)` every orbit of the averaging map converges to the fixed point `(m, m)`, with
-- `m = (x₁(0) + x₂(0)) / 2`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.3.3 (iii).
example (hε₀ : 0 < ε)
    (hε₁ : ε < 1)
    (hF : ∀ k z, s.F k z () = !₂[(1 - ε) * z 0 + ε * z 1, ε * z 0 + (1 - ε) * z 1])
    (hx : s.IsTrajectory (fun _ => ()) x) :
    Tendsto x atTop (𝓝 (((x 0 0 + x 0 1) / 2) • !₂[1, 1])) := by
  -- `x(k)` is the fixed point `(m, m)` plus a geometrically decaying multiple of `(1, -1)`
  have hdecay : Tendsto (fun k : ℕ => (1 - 2 * ε) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (abs_lt.2 ⟨by linarith, by linarith⟩)
  have hlim := (tendsto_const_nhds (x := ((x 0 0 + x 0 1) / 2) • !₂[(1 : ℝ), 1])).add
    (((hdecay.mul_const (x 0 0 - x 0 1)).div_const 2).smul_const !₂[(1 : ℝ), -1])
  rw [zero_mul, zero_div, zero_smul, add_zero] at hlim
  refine hlim.congr fun k => ?_
  obtain ⟨h1, h2⟩ := averaging_sum_diff hF hx k
  ext i
  fin_cases i <;> simp <;> linarith

/-- The rotation through `θ` is `z ↦ cos θ z + sin θ (z₂, -z₁)`. -/
private lemma rotation_eq (z : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    !₂[z 0 * cos θ + z 1 * sin θ, -z 0 * sin θ + z 1 * cos θ] =
      cos θ • z + sin θ • !₂[z 1, -z 0] := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Along the rotation through `θ`, `x(k) = cos (kθ) x(0) + sin (kθ) (x₂(0), -x₁(0))`. -/
private lemma rotation_iterate
    (hF : ∀ k z, s.F k z () = !₂[z 0 * cos θ + z 1 * sin θ, -z 0 * sin θ + z 1 * cos θ])
    (hx : s.IsTrajectory (fun _ => ()) x) (k : ℕ) :
    x k = cos (k * θ) • x 0 + sin (k * θ) • !₂[x 0 1, -x 0 0] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hx k, DiscreteSystem.vectorField, hF, ih]
    ext i
    fin_cases i <;> simp [Nat.cast_succ, add_mul, cos_add, sin_add] <;> ring

/-- A rotation through an angle `φ` with `cos φ ≠ 1` fixes only the origin. -/
private lemma eq_zero_of_rotation_eq {φ : ℝ} {z : EuclideanSpace ℝ (Fin 2)} (hφ : cos φ ≠ 1)
    (h : cos φ • z + sin φ • !₂[z 1, -z 0] = z) : z = 0 := by
  have h0 : cos φ * z 0 + sin φ * z 1 = z 0 := by simpa using congrArg (· 0) h
  have h1 : cos φ * z 1 - sin φ * z 0 = z 1 := by simpa [sub_eq_add_neg] using congrArg (· 1) h
  -- `(cos φ - 1)² + sin² φ = 2 (1 - cos φ) > 0`
  have hpos : 0 < (cos φ - 1) ^ 2 + sin φ ^ 2 := by
    nlinarith [sin_sq_add_cos_sq φ, lt_of_le_of_ne (cos_le_one φ) hφ]
  have hz0 : ((cos φ - 1) ^ 2 + sin φ ^ 2) * z 0 = 0 := by
    linear_combination (cos φ - 1) * h0 - sin φ * h1
  have hz1 : ((cos φ - 1) ^ 2 + sin φ ^ 2) * z 1 = 0 := by
    linear_combination sin φ * h0 + (cos φ - 1) * h1
  ext i
  fin_cases i
  · simpa using (mul_eq_zero.1 hz0).resolve_left hpos.ne'
  · simpa using (mul_eq_zero.1 hz1).resolve_left hpos.ne'

-- The rotation `x₁(k + 1) = x₁(k) cos θ + x₂(k) sin θ`, `x₂(k + 1) = -x₁(k) sin θ + x₂(k) cos θ`
-- is an isometry of the Euclidean plane, and is nonexpansive.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.3.3 (iv).
example (hF : ∀ k z, s.F k z () = !₂[z 0 * cos θ + z 1 * sin θ, -z 0 * sin θ + z 1 * cos θ]) :
    (∀ k, Isometry fun z => s.F k z ()) ∧ s.IsContractingOn (fun _ => ()) univ 1 := by
  have hiso : ∀ k, Isometry fun z => s.F k z () := fun k => Isometry.of_dist_eq fun a b => by
    rw [dist_eq_norm, dist_eq_norm, ← norm_rotation θ (a - b), hF, hF, rotation_eq, rotation_eq]
    congr 1
    ext i
    fin_cases i <;> simp <;> ring
  exact ⟨hiso, fun k => lipschitzConstant_le_iff.2 (hiso k).lipschitzWith.lipschitzOnWith⟩

-- The rotation through `θ ≥ 0` samples the harmonic oscillator `ẋ₁ = x₂`, `ẋ₂ = -x₁`: a
-- trajectory `y` of the oscillator on `[t₀, ∞)`, read at the times `t₀ + kθ`, is an orbit of the
-- rotation.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.3.3 (iv).
example {Y' : Type*} {s' : ContinuousSystem (EuclideanSpace ℝ (Fin 2)) Unit Y'}
    {y : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ}
    (hθ : 0 ≤ θ)
    (hF : ∀ k z, s.F k z () = !₂[z 0 * cos θ + z 1 * sin θ, -z 0 * sin θ + z 1 * cos θ])
    (hF' : ∀ t z, s'.F t z () = !₂[z 1, -z 0])
    (hy : s'.IsTrajectoryOn (fun _ => ()) y (Ici t₀)) :
    s.IsTrajectory (fun _ => ()) fun k => y (t₀ + k * θ) := by
  intro k
  -- the oscillator moves `y(t₀ + kθ)` by the rotation through `θ` in time `θ`
  have hk : t₀ ≤ t₀ + k * θ := le_add_of_nonneg_right (mul_nonneg k.cast_nonneg hθ)
  have h := harmonic_eq_rotation (t₀ := t₀ + k * θ) (t₁ := t₀ + k * θ + θ) hF'
    (hy.mono fun τ hτ => hk.trans hτ.1) (t₀ + k * θ + θ) ⟨by linarith, le_rfl⟩
  rw [add_sub_cancel_left] at h
  simp only [DiscreteSystem.vectorField, hF, rotation_eq]
  rw [Nat.cast_succ, add_one_mul, ← add_assoc, h]

-- For `θ ∉ 2πℤ` the origin is the unique fixed point of the rotation.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.3.3 (iv).
example (hθ : ∀ n : ℤ, θ ≠ 2 * π * n)
    (hF : ∀ k z, s.F k z () = !₂[z 0 * cos θ + z 1 * sin θ, -z 0 * sin θ + z 1 * cos θ]) :
    ∀ k z, s.F k z () = z ↔ z = 0 := by
  have hcos : cos θ ≠ 1 := fun h => by
    obtain ⟨n, hn⟩ := (cos_eq_one_iff θ).1 h
    exact hθ n (by rw [← hn]; ring)
  intro k z
  rw [hF, rotation_eq]
  exact ⟨eq_zero_of_rotation_eq hcos, by rintro rfl; simp⟩

-- Every orbit of the rotation stays on its circle: `‖x(k)‖₂ = ‖x(0)‖₂`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.3.3 (iv).
example (hF : ∀ k z, s.F k z () = !₂[z 0 * cos θ + z 1 * sin θ, -z 0 * sin θ + z 1 * cos θ])
    (hx : s.IsTrajectory (fun _ => ()) x) :
    ∀ k, ‖x k‖ = ‖x 0‖ := by
  intro k
  rw [rotation_iterate hF hx k, norm_rotation]

/-- For `θ / (2π)` irrational, the angles `kθ + 2πl` with `k ∈ ℕ`, `l ∈ ℤ` come arbitrarily
close to every `φ` (Dirichlet's approximation theorem). -/
private lemma exists_nat_int_near (hθ : Irrational (θ / (2 * π))) {δ : ℝ} (hδ : 0 < δ)
    (φ : ℝ) : ∃ (k : ℕ) (l : ℤ), |k * θ + l * (2 * π) - φ| < δ := by
  -- a small nonzero angle `d = kθ - 2πj` with `k > 0`
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * π / δ)
  have hn0 : 0 < n := by exact_mod_cast (by positivity : 0 < 2 * π / δ).trans hn
  obtain ⟨j, k, hk, -, hjk⟩ := Real.exists_int_int_abs_mul_sub_le (θ / (2 * π)) hn0
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
  set d := (k : ℝ) * θ - j * (2 * π) with hdd
  have hd : d = 2 * π * (((k : ℤ) : ℝ) * (θ / (2 * π)) - j) := by
    simp only [d, Int.cast_natCast]
    field_simp
  have hd0 : d ≠ 0 := by
    rw [hd]
    exact mul_ne_zero (by positivity) (sub_ne_zero.2 ((hθ.intCast_mul hk.ne').ne_int j))
  have hdδ : |d| < δ := by
    rw [div_lt_iff₀ hδ] at hn
    rw [hd, abs_mul, abs_of_pos two_pi_pos]
    calc 2 * π * |((k : ℤ) : ℝ) * (θ / (2 * π)) - j| ≤ 2 * π * (1 / (n + 1)) := by gcongr
      _ < δ := by
        rw [mul_one_div, div_lt_iff₀ (by positivity)]
        nlinarith
  -- shift `φ` by a multiple of `2π` to the side of `0` where the multiples of `d` lie
  obtain ⟨L, hL⟩ : ∃ L : ℤ, 0 ≤ (φ - L * (2 * π)) / d := by
    rcases hd0.lt_or_gt with h | h
    · refine ⟨⌈φ / (2 * π)⌉, div_nonneg_of_nonpos (sub_nonpos.2 ?_) h.le⟩
      exact (div_le_iff₀ two_pi_pos).1 (Int.le_ceil _)
    · refine ⟨⌊φ / (2 * π)⌋, div_nonneg (sub_nonneg.2 ?_) h.le⟩
      exact (le_div_iff₀ two_pi_pos).1 (Int.floor_le _)
  set t := (φ - L * (2 * π)) / d
  refine ⟨⌊t⌋₊ * k, L - ⌊t⌋₊ * j, ?_⟩
  have ht : φ - L * (2 * π) = d * t := by simp only [t]; field_simp
  calc |((⌊t⌋₊ * k : ℕ) : ℝ) * θ + ((L - ⌊t⌋₊ * j : ℤ) : ℝ) * (2 * π) - φ|
      = |d| * |(⌊t⌋₊ : ℝ) - t| := by
        rw [← abs_mul]
        congr 1
        push_cast
        linear_combination -ht - (⌊t⌋₊ : ℝ) * hdd
    _ ≤ |d| * 1 := by
        gcongr
        rw [abs_sub_le_iff]
        constructor <;> linarith [Nat.floor_le hL, Nat.lt_floor_add_one t]
    _ < δ := by rwa [mul_one]

-- For `θ / (2π)` irrational every orbit of the rotation is dense on its circle.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.3.3 (iv).
example (hθ : Irrational (θ / (2 * π)))
    (hF : ∀ k z, s.F k z () = !₂[z 0 * cos θ + z 1 * sin θ, -z 0 * sin θ + z 1 * cos θ])
    (hx : s.IsTrajectory (fun _ => ()) x) :
    closure (range x) = sphere 0 ‖x 0‖ := by
  -- the orbit samples the circle `φ ↦ cos φ x(0) + sin φ (x₂(0), -x₁(0))` at the angles `kθ`
  set f : ℝ → EuclideanSpace ℝ (Fin 2) := fun φ => cos φ • x 0 + sin φ • !₂[x 0 1, -x 0 0]
  have hf : Continuous f := by fun_prop
  have hxf : ∀ (k : ℕ) (l : ℤ), x k = f (k * θ + l * (2 * π)) := by
    intro k l
    simp only [f, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
    exact rotation_iterate hF hx k
  refine subset_antisymm (closure_minimal ?_ isClosed_sphere) ?_
  · rintro _ ⟨k, rfl⟩
    rw [mem_sphere_zero_iff_norm, rotation_iterate hF hx k, norm_rotation]
  · intro y hy
    obtain ⟨φ, rfl⟩ := exists_rotation_eq (mem_sphere_zero_iff_norm.1 hy)
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ, hfδ⟩ := Metric.continuous_iff.1 hf φ ε hε
    obtain ⟨k, l, hkl⟩ := exists_nat_int_near hθ hδ φ
    refine ⟨x k, ⟨k, rfl⟩, ?_⟩
    rw [hxf k l, dist_comm]
    exact hfδ _ (by rwa [Real.dist_eq])

-- For `θ / (2π)` irrational no nonzero orbit of the rotation is periodic.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.3.3 (iv).
example (hθ : Irrational (θ / (2 * π)))
    (hF : ∀ k z, s.F k z () = !₂[z 0 * cos θ + z 1 * sin θ, -z 0 * sin θ + z 1 * cos θ])
    (hx : s.IsTrajectory (fun _ => ()) x)
    (hx₀ : x 0 ≠ 0) :
    ∀ p : ℕ, 0 < p → ¬ Function.Periodic x p := by
  intro p hp hper
  -- a period `p` makes `pθ` a multiple of `2π`, so `θ / 2π` would be rational
  have hfix : cos (p * θ) • x 0 + sin (p * θ) • !₂[x 0 1, -x 0 0] = x 0 := by
    rw [← rotation_iterate hF hx p]
    simpa using hper 0
  by_cases hcos : cos (p * θ) = 1
  · obtain ⟨n, hn⟩ := (cos_eq_one_iff _).1 hcos
    refine hθ ⟨(n / p : ℚ), ?_⟩
    have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    push_cast
    field_simp
    linarith
  · exact hx₀ (eq_zero_of_rotation_eq hcos hfix)

end DiscreteFourBehaviors

/-! ## The nonlinear saddle at the strict boundary -/

section CriticalSaddle

open VectorNorm

variable {b κ δ : ℝ} {Y : Type*}
  {s : ContinuousSystem (WithVectorNorm (lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ))) Unit Y}
  {z : ℝ → WithVectorNorm (lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ))} {t₀ : ℝ}

-- The origin is the unique equilibrium of the saddle flow `ż = (-b tanh x - κ y, κ x - b tanh y)`,
-- `b > 0`: at a zero of the field `0 = zᵀ F(z) = -b (x tanh x + y tanh y)`, and `s tanh s > 0`
-- for `s ≠ 0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.27.
example (hb : 0 < b)
    (hF : ∀ t z, (s.F t z ()).vec =
      ![-b * Real.tanh (z.vec 0) - κ * z.vec 1, κ * z.vec 0 - b * Real.tanh (z.vec 1)]) :
    ∀ t z, s.F t z () = 0 ↔ z = 0 := by
  sorry

-- The Jacobian of the field at the origin, `[[-b, -κ], [κ, -b]]` (`hasJacobianAt_descentAscent`
-- at `a = 0`, with `tanh 0 = 0`), has eigenvalues `-b ± iκ`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.27.
example : spectrum ℂ (!![-b, -κ; κ, -b] : Matrix (Fin 2) (Fin 2) ℝ).complexify =
    {-b + κ * Complex.I, -b - κ * Complex.I} := by
  sorry

-- For `b > 0` the Jacobian at the origin is Hurwitz, and the origin is locally exponentially
-- stable.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.27.
example (hb : 0 < b)
    (hF : ∀ t z, (s.F t z ()).vec =
      ![-b * Real.tanh (z.vec 0) - κ * z.vec 1, κ * z.vec 0 - b * Real.tanh (z.vec 1)]) :
    s.LocallyExponentiallyStable 0 := by
  sorry

-- The flow is nonexpansive, `osL₂(F) = 0` (equation (4.54) at `a = 0`), so local asymptotic
-- stability of the origin spreads to global asymptotic stability (Theorem 6.7 (ii)); solutions
-- are forward complete since every closed ball about the origin is compact and forward
-- invariant.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.27.
example (hb : 0 < b)
    (hF : ∀ t z, (s.F t z ()).vec =
      ![-b * Real.tanh (z.vec 0) - κ * z.vec 1, κ * z.vec 0 - b * Real.tanh (z.vec 1)]) :
    s.GloballyAsymptoticallyStable 0 := by
  sorry

-- On the closed Euclidean ball of radius `δ` the flow is strongly infinitesimally contracting
-- with rate `c_δ = b sech² δ = b (1 - tanh² δ)`: `μ₂(DF(x, y)) = -b min {sech² x, sech² y}`, and
-- `|x|, |y| ≤ δ` on the ball.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.27.
example (hb : 0 ≤ b)
    (hF : ∀ t z, (s.F t z ()).vec =
      ![-b * Real.tanh (z.vec 0) - κ * z.vec 1, κ * z.vec 0 - b * Real.tanh (z.vec 1)]) :
    s.IsInfinitesimallyContractingOn (fun _ => ()) (closedBall 0 δ)
      (b * (1 - Real.tanh δ ^ 2)) := by
  sorry

-- The ball is forward invariant, so trajectories starting in it satisfy the local exponential
-- estimate without overshoot, `‖z(t)‖₂ ≤ e^{-c_δ t} ‖z(0)‖₂`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.27.
example (hb : 0 ≤ b)
    (hF : ∀ t z, (s.F t z ()).vec =
      ![-b * Real.tanh (z.vec 0) - κ * z.vec 1, κ * z.vec 0 - b * Real.tanh (z.vec 1)]) :
    ∀ y : ℝ → WithVectorNorm (lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ)),
      s.IsTrajectoryOn (fun _ => ()) y (Ici 0) → ‖y 0‖ ≤ δ →
      ∀ t ∈ Ici (0 : ℝ), ‖y t‖ ≤ Real.exp (-(b * (1 - Real.tanh δ ^ 2)) * t) * ‖y 0‖ := by
  sorry

-- Every trajectory satisfies the global linear–exponential estimate
-- `‖z(t)‖₂ ≤ led(t; ‖z(0)‖₂, δ, c_δ)` (Theorem 6.7 (iii), equation (6.16)).
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.27.
example (hb : 0 < b)
    (hδ : 0 < δ)
    (hF : ∀ t z, (s.F t z ()).vec =
      ![-b * Real.tanh (z.vec 0) - κ * z.vec 1, κ * z.vec 0 - b * Real.tanh (z.vec 1)])
    (hz : s.IsTrajectoryOn (fun _ => ()) z (Ici 0)) :
    ∀ t ∈ Ici (0 : ℝ), ‖z t‖ ≤ linearExponentialDecay t ‖z 0‖ δ (b * (1 - Real.tanh δ ^ 2)) := by
  sorry

-- `g(r) = b sech² r = b (1 - tanh² r)` is a radial profile for the field at the origin in the
-- Euclidean norm: `μ₂(DF(x, y)) = -b min {sech² x, sech² y} ≤ -b sech² ‖(x, y)‖₂`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.27.
example (hb : 0 < b) :
    ∃ DF, IsRadialProfile
      (fun z : WithVectorNorm (lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ)) => WithVectorNorm.of _
        ![-b * Real.tanh (z.vec 0) - κ * z.vec 1, κ * z.vec 0 - b * Real.tanh (z.vec 1)])
      DF 0 (fun r => b * (1 - Real.tanh r ^ 2)) := by
  sorry

-- With this profile `G(δ)/δ = b tanh(δ)/δ`, and the linear–exponential estimate holds with this
-- rate: `‖z(t)‖₂ ≤ led(t; ‖z(0)‖₂, δ, b tanh(δ)/δ)` (Remark 6.25).
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.27.
example (hb : 0 < b)
    (hδ : 0 < δ)
    (hF : ∀ t z, (s.F t z ()).vec =
      ![-b * Real.tanh (z.vec 0) - κ * z.vec 1, κ * z.vec 0 - b * Real.tanh (z.vec 1)])
    (hz : s.IsTrajectoryOn (fun _ => ()) z (Ici 0)) :
    ∀ t ∈ Ici (0 : ℝ), ‖z t‖ ≤ linearExponentialDecay t ‖z 0‖ δ (b * Real.tanh δ / δ) := by
  sorry

-- The rate `b tanh(δ)/δ` exceeds `c_δ = b sech² δ` for every `δ > 0`: `tanh δ / δ > sech² δ`,
-- that is, `sinh 2δ > 2δ`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.27.
example (hb : 0 < b) (hδ : 0 < δ) : b * (1 - Real.tanh δ ^ 2) < b * Real.tanh δ / δ := by
  sorry

-- At `b = 0` the flow is the rotation `ż = (-κ y, κ x)` (the harmonic oscillator for `κ = -1`):
-- every trajectory is periodic, with period `2π/|κ|`, and keeps its Euclidean norm.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.27.
example (hF : ∀ t z, (s.F t z ()).vec = ![-κ * z.vec 1, κ * z.vec 0])
    (hz : s.IsTrajectoryOn (fun _ => ()) z (Ici t₀)) :
    ∀ t ∈ Ici t₀, z (t + 2 * π / |κ|) = z t ∧ ‖z t‖ = ‖z t₀‖ := by
  sorry

end CriticalSaddle

/-! ## Finite-time arrival -/

section FiniteTimeArrival

open Filter Topology

variable {Y : Type*}

-- `ẋ = -sign(x) |x|ᵖ`, `p > 0`: the field is strictly decreasing.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.22.
example {p : ℝ} (hp : 0 < p) : StrictAnti fun x : ℝ => -Real.sign x * |x| ^ p := by
  sorry

-- `ẋ = -sign(x) |x|ᵖ`, `p > 0`, is infinitesimally nonexpansive.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.22.
example {p : ℝ} {s : ContinuousSystem ℝ Unit Y}
    (hp : 0 < p)
    (hF : ∀ t x, s.F t x () = -Real.sign x * |x| ^ p) :
    s.IsInfinitesimallyContractingOn (fun _ => ()) univ 0 := by
  sorry

-- For `p ∈ (0, 1)`, `x ↦ -sign(x) |x|ᵖ` is not Lipschitz on any neighborhood of the origin.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.22.
example {p : ℝ} (hp : p ∈ Ioo 0 1) :
    ∀ U ∈ 𝓝 (0 : ℝ), ∀ K, ¬ LipschitzOnWith K (fun x : ℝ => -Real.sign x * |x| ^ p) U := by
  sorry

-- For `p ∈ (0, 1]`, `g(r) = p r^{p - 1}` is a radial profile for `x ↦ -sign(x) |x|ᵖ` at `0`,
-- with derivative `-p |x|^{p - 1}` away from `0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.22.
example {p : ℝ}
    (hp₀ : 0 < p)
    (hp₁ : p ≤ 1) :
    IsRadialProfile (fun x : ℝ => -Real.sign x * |x| ^ p)
      (fun x => (-(p * |x| ^ (p - 1))) • (1 : ℝ →L[ℝ] ℝ)) 0 (fun r => p * r ^ (p - 1)) := by
  sorry

-- For `p < 1`, the profile `g(r) = p r^{p - 1}` has `g_max = sup_{r > 0} g(r) = +∞`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.22.
example {p : ℝ} (hp : p ∈ Ioo 0 1) :
    ⨆ r ∈ Ioi (0 : ℝ), ((p * r ^ (p - 1) : ℝ) : EReal) = ⊤ := by
  sorry

-- The radial modulus of the profile `g(r) = p r^{p - 1}` is `G(r) = ∫₀ʳ g = rᵖ`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.22.
example {p r : ℝ}
    (hp : 0 < p)
    (hr : 0 ≤ r) :
    ∫ s in (0 : ℝ)..r, p * s ^ (p - 1) = r ^ p := by
  sorry

-- `G(r) = rᵖ` is a radial modulus for `x ↦ -sign(x) |x|ᵖ` at `0`, for every regular pairing.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.22.
example {p : ℝ}
    (hp : 0 < p)
    (q : RegularPairing ℝ) :
    q.IsRadialModulus (fun x => -Real.sign x * |x| ^ p) 0 (fun r => r ^ p) := by
  sorry

-- The travel time of `G(r) = rᵖ`, `p ∈ (0, 1)`, is `T(r) = r^{1 - p} / (1 - p)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.22.
example {p r : ℝ}
    (hp : p ∈ Ioo 0 1)
    (hr : 0 ≤ r) :
    travelTime (fun r => r ^ p) r = ENNReal.ofReal (r ^ (1 - p) / (1 - p)) := by
  sorry

-- The comparison flow of `G(r) = rᵖ`, `p ∈ (0, 1)`, from `r₀ > 0` is
-- `ρ(t) = (r₀^{1 - p} - (1 - p) t)^{1 / (1 - p)}` until the travel time `T(r₀)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.22.
example {p r₀ t : ℝ}
    (hp : p ∈ Ioo 0 1)
    (hr₀ : 0 < r₀)
    (ht : t ∈ Icc 0 (r₀ ^ (1 - p) / (1 - p))) :
    comparisonFlow (fun r => r ^ p) r₀ t = (r₀ ^ (1 - p) - (1 - p) * t) ^ (1 / (1 - p)) := by
  sorry

-- The comparison flow of `G(r) = rᵖ`, `p ∈ (0, 1)`, from `r₀ > 0` is zero after the travel time
-- `T(r₀) = r₀^{1 - p} / (1 - p)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.22.
example {p r₀ t : ℝ}
    (hp : p ∈ Ioo 0 1)
    (hr₀ : 0 < r₀)
    (ht : r₀ ^ (1 - p) / (1 - p) ≤ t) :
    comparisonFlow (fun r => r ^ p) r₀ t = 0 := by
  sorry

-- The field `-sign(x) |x|ᵖ` is odd, so the comparison flow of `G(r) = rᵖ` is the exact error:
-- `|x(t)| = ρ(t)` along every trajectory.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.22.
example {p t₁ : ℝ} {s : ContinuousSystem ℝ Unit Y} {x : ℝ → ℝ}
    (hp : 0 < p)
    (hF : ∀ t z, s.F t z () = -Real.sign z * |z| ^ p)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Icc 0 t₁)) :
    ∀ t ∈ Icc 0 t₁, |x t| = comparisonFlow (fun r => r ^ p) |x 0| t := by
  sorry

-- `ẋ = -sign(x) |x|ᵖ`, `p > 0`, is strictly infinitesimally contracting on `ℝ`, although for
-- `p < 1` its profile has `g_max = +∞`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.22.
example {p : ℝ} {s : ContinuousSystem ℝ Unit Y}
    (hp : 0 < p)
    (hF : ∀ t x, s.F t x () = -Real.sign x * |x| ^ p) :
    s.IsStrictlyInfinitesimallyContractingOn (fun _ => ()) univ := by
  sorry

end FiniteTimeArrival

/-! ## A rugged energy landscape -/

section RuggedLandscape

open scoped LogNorm

variable {Y : Type*}

-- The gradient of the rugged energy `E(x) = x² / 2 + a (1 - cos x)` is `x + a sin x`, so its
-- gradient descent dynamics are `ẋ = -x - a sin x`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.24.
example {a : ℝ} (x : ℝ) :
    HasDerivAt (fun x => x ^ 2 / 2 + a * (1 - cos x)) (x + a * sin x) x := by
  sorry

-- Along the ray, the negative log norm of the Jacobian of `F(x) = -x - a sin x` is
-- `1 + a cos r` at `r = |x|`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.24.
example {a : ℝ} (x : ℝ) :
    -μ (fderiv ℝ (fun x => -x - a * sin x) x) = 1 + a * cos |x| := by
  sorry

-- `1 + a cos r` is the largest `g` allowed by the radial profile inequality
-- `μ(DF(x)) ≤ -g(|x|)` for `F(x) = -x - a sin x`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.24.
example {a : ℝ} {g : ℝ → ℝ}
    (hg : ∀ x ≠ 0, μ (fderiv ℝ (fun x => -x - a * sin x) x) ≤ -g |x|) :
    ∀ r > 0, g r ≤ 1 + a * cos r := by
  sorry

-- The slope of `F(x) = -x - a sin x` is `a - 1` at every odd multiple of `π`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.24.
example {a : ℝ} (k : ℤ) :
    deriv (fun x => -x - a * sin x) ((2 * k + 1) * π) = a - 1 := by
  sorry

-- For `a > 1`, `ẋ = -x - a sin x` is not infinitesimally nonexpansive in any norm.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.24.
example {a : ℝ} {N : VectorNorm ℝ ℝ} {s : ContinuousSystem (WithVectorNorm N) Unit Y}
    (ha : 1 < a)
    (hF : ∀ t x, (s.F t x ()).vec = -x.vec - a * sin x.vec) :
    ¬ s.IsInfinitesimallyContractingOn (fun _ => ()) univ 0 := by
  sorry

-- For `a > 1`, `F(x) = -x - a sin x` admits no radial profile at `0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.24.
example {a : ℝ}
    (ha : 1 < a)
    (DF : ℝ → ℝ →L[ℝ] ℝ) (g : ℝ → ℝ) :
    ¬ IsRadialProfile (fun x => -x - a * sin x) DF 0 g := by
  sorry

-- At `a = 3`, `G(r) = r + 3 sin r` is positive for `r > 0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.24.
example : ∀ r > 0, 0 < r + 3 * sin r := by
  sorry

-- The field is odd: `-x - a sin x = -sign(x) G(|x|)` with `G(r) = r + a sin r`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.24.
example (a x : ℝ) : -x - a * sin x = -Real.sign x * (|x| + a * sin |x|) := by
  sorry

-- The radial modulus inequality holds with equality: `⟦F(x); x⟧ = -|x| G(|x|)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.24.
example (a : ℝ) : ∀ x ≠ (0 : ℝ), ⟦-x - a * sin x; x⟧ = -|x| * (|x| + a * sin |x|) := by
  sorry

-- At `a = 3`, `G(r) = r + 3 sin r` is a radial modulus for `F(x) = -x - 3 sin x` at `0`, for
-- every regular pairing.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.24.
example (p : RegularPairing ℝ) :
    p.IsRadialModulus (fun x => -x - 3 * sin x) 0 (fun r => r + 3 * sin r) := by
  sorry

-- At `a = 3`, the comparison flow of `G(r) = r + 3 sin r` is the exact error: `|x(t)| = ρ(t)`
-- along every trajectory of `ẋ = -x - 3 sin x`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.24.
example {t₁ : ℝ} {s : ContinuousSystem ℝ Unit Y} {x : ℝ → ℝ}
    (hF : ∀ t z, s.F t z () = -z - 3 * sin z)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Icc 0 t₁)) :
    ∀ t ∈ Icc 0 t₁, |x t| = comparisonFlow (fun r => r + 3 * sin r) |x 0| t := by
  sorry

-- At `a = 3`, the origin is globally asymptotically stable for `ẋ = -x - 3 sin x`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.24.
example {s : ContinuousSystem ℝ Unit Y}
    (hF : ∀ t x, s.F t x () = -x - 3 * sin x) :
    s.GloballyAsymptoticallyStable 0 := by
  sorry

-- For `a ≥ 0`, `r + a sin r` is positive on `(0, ∞)` exactly when
-- `a < a⋆ = (-min_{s > 0} sin s / s)⁻¹`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.24.
example {a astar : ℝ}
    (hastar : astar = (-⨅ s : Ioi (0 : ℝ), sin (s : ℝ) / s)⁻¹)
    (ha : 0 ≤ a) :
    (∀ r > 0, 0 < r + a * sin r) ↔ a < astar := by
  sorry

-- When `r + a sin r` is positive on `(0, ∞)`, it is a radial modulus for `F(x) = -x - a sin x`
-- at `0`, for every regular pairing.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.24.
example {a : ℝ} (p : RegularPairing ℝ)
    (hG : ∀ r > 0, 0 < r + a * sin r) :
    p.IsRadialModulus (fun x => -x - a * sin x) 0 (fun r => r + a * sin r) := by
  sorry

-- The minimum of `sin s / s` over `s > 0` is attained, at a root of `tan s = s`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.24.
example : ∃ s₀ > 0, tan s₀ = s₀ ∧ IsMinOn (fun s => sin s / s) (Ioi 0) s₀ := by
  sorry

-- At `a = a⋆`, the first and second derivatives of the energy `E(x) = x² / 2 + a⋆ (1 - cos x)`
-- vanish together at the minimizer of `sin s / s`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.24.
example {astar s₀ : ℝ}
    (hastar : astar = (-⨅ s : Ioi (0 : ℝ), sin (s : ℝ) / s)⁻¹)
    (hs₀ : 0 < s₀)
    (hmin : IsMinOn (fun s => sin s / s) (Ioi 0) s₀) :
    deriv (fun x => x ^ 2 / 2 + astar * (1 - cos x)) s₀ = 0 ∧
      deriv (deriv fun x => x ^ 2 / 2 + astar * (1 - cos x)) s₀ = 0 := by
  sorry

-- At `a = a⋆`, the origin is not globally attractive for `ẋ = -x - a⋆ sin x`: its region of
-- attraction is not all of `ℝ`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.24.
example {astar : ℝ} {s : ContinuousSystem ℝ Unit Y}
    (hastar : astar = (-⨅ s : Ioi (0 : ℝ), sin (s : ℝ) / s)⁻¹)
    (hF : ∀ t x, s.F t x () = -x - astar * sin x) :
    s.regionOfAttraction univ 0 ≠ univ := by
  sorry

-- For `a > a⋆`, the energy `E(x) = x² / 2 + a (1 - cos x)` has a local minimum away from the
-- origin.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.24.
example {a astar : ℝ}
    (hastar : astar = (-⨅ s : Ioi (0 : ℝ), sin (s : ℝ) / s)⁻¹)
    (ha : astar < a) :
    ∃ x ≠ 0, IsLocalMin (fun x => x ^ 2 / 2 + a * (1 - cos x)) x := by
  sorry

end RuggedLandscape

/-! ## Four radial moduli -/

section RadialModuli

open Filter Topology
open scoped LogNorm

variable {c h₁ r₀ : ℝ} {Y : Type*}

-- The extremal field `F(x) = -sign(x) G(|x|)` of a function `G` attains the radial modulus
-- inequality (6.46) at `x⋆ = 0` with equality: `⟦F(x); x⟧ = -|x| G(|x|)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example (G : ℝ → ℝ) (x : ℝ) :
    ⟦-Real.sign x * G |x|; x⟧ = -|x| * G |x| := by
  sorry

-- The extremal field of a radial modulus `G` attains the comparison bound (6.50) with equality:
-- from every `x₀`, `x(t) = sign(x₀) ρ(t)` is a trajectory of `ẋ = -sign(x) G(|x|)`, where `ρ` is
-- the comparison flow of `G` from `|x₀|`, so `|x(t)| = ρ(t)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example {G : ℝ → ℝ} {s : ContinuousSystem ℝ Unit Y}
    (hGc : ContinuousOn G (Ici 0))
    (hG₀ : G 0 = 0)
    (hG : ∀ r > 0, 0 < G r)
    (hF : ∀ t x, s.F t x () = -Real.sign x * G |x|)
    (x₀ : ℝ) :
    s.IsTrajectoryOn (fun _ => ()) (fun t => Real.sign x₀ * comparisonFlow G |x₀| t) (Ici 0) := by
  sorry

-- The saturation radius `h₁` is the smallest radius at which the truncated modulus
-- `c min {r, h₁}` reaches its limiting speed `c h₁`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example (hc : 0 < c) (hh₁ : 0 < h₁) :
    IsLeast {r | 0 ≤ r ∧ c * min r h₁ = c * h₁} h₁ := by
  sorry

/-! ### The truncated modulus `G(r) = c h₁ min {r/h₁, 1}` -/

-- The truncated modulus has equilibrium rate `c`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hh₁ : 0 < h₁) :
    Tendsto (fun r => c * h₁ * min (r / h₁) 1 / r) (𝓝[>] 0) (𝓝 c) := by
  sorry

-- The truncated modulus has limiting speed `c h₁`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hc : 0 < c) (hh₁ : 0 < h₁) :
    IsLUB ((fun r => c * h₁ * min (r / h₁) 1) '' Ioi 0) (c * h₁) := by
  sorry

-- The profile of the truncated modulus is `g(r) = c 1_{r/h₁ ≤ 1}`, its derivative away from
-- `r = h₁`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hh₁ : 0 < h₁) :
    ∀ r ≥ 0, r ≠ h₁ →
      HasDerivAt (fun r => c * h₁ * min (r / h₁) 1) (if r / h₁ ≤ 1 then c else 0) r := by
  sorry

-- The linearizing coordinate of the truncated modulus with rate `c`, normalized so that
-- `Ψ(r)/(r/h₁) → 1` as `r → 0⁺` (base point `h₁`, where `Ψ = 1`), is `Ψ(r) = r/h₁` for
-- `r ≤ h₁` and `e^{r/h₁ - 1}` for `r > h₁`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ r ≥ 0, linearizingCoordinate (fun r => c * h₁ * min (r / h₁) 1) c h₁ r =
      if r / h₁ ≤ 1 then r / h₁ else Real.exp (r / h₁ - 1) := by
  sorry

-- The comparison flow of the truncated modulus from `r₀` is `ρ(t) = h₁ y` for `y ≤ 1` and
-- `h₁ (1 + log y)` for `y > 1`, with `y = Ψ(r₀) e^{-ct}`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hr₀ : 0 ≤ r₀) (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ t ≥ 0,
      let y := (if r₀ / h₁ ≤ 1 then r₀ / h₁ else Real.exp (r₀ / h₁ - 1)) * Real.exp (-c * t)
      comparisonFlow (fun r => c * h₁ * min (r / h₁) 1) r₀ t =
        h₁ * if y ≤ 1 then y else 1 + Real.log y := by
  sorry

-- The comparison flow of the truncated modulus is the linear–exponential decay function
-- `led(t; r₀, h₁, c)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example (hr₀ : 0 ≤ r₀) (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ t ≥ 0, comparisonFlow (fun r => c * h₁ * min (r / h₁) 1) r₀ t =
      linearExponentialDecay t r₀ h₁ c := by
  sorry

-- The comparison flow of the truncated modulus decays at the equilibrium rate:
-- `ρ(t) / (h₁ Ψ(r₀) e^{-ct}) → 1` as `t → ∞`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example (hr₀ : 0 < r₀) (hc : 0 < c) (hh₁ : 0 < h₁) :
    Tendsto (fun t => comparisonFlow (fun r => c * h₁ * min (r / h₁) 1) r₀ t /
      (h₁ * (if r₀ / h₁ ≤ 1 then r₀ / h₁ else Real.exp (r₀ / h₁ - 1)) * Real.exp (-c * t)))
      atTop (𝓝 1) := by
  sorry

-- The extremal field of the truncated modulus is the saturated field `-c sat_{h₁}`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example (hh₁ : 0 < h₁) :
    ∀ x, -Real.sign x * (c * h₁ * min (|x| / h₁) 1) = -c * symmetricSaturation h₁ x := by
  sorry

-- The truncated field `-c sat_{h₁}` is not differentiable at `±h₁`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ x, |x| = h₁ → ¬ DifferentiableAt ℝ (fun x => -c * symmetricSaturation h₁ x) x := by
  sorry

-- Beyond `±h₁` the truncated field `-c sat_{h₁}` is only nonexpansive: it is not strictly
-- infinitesimally contracting on `(h₁, ∞)` nor on `(-∞, -h₁)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example {s : ContinuousSystem ℝ Unit Y} (hh₁ : 0 < h₁)
    (hF : ∀ t x, s.F t x () = -c * symmetricSaturation h₁ x) :
    ¬ s.IsStrictlyInfinitesimallyContractingOn (fun _ => ()) (Ioi h₁) ∧
      ¬ s.IsStrictlyInfinitesimallyContractingOn (fun _ => ()) (Iio (-h₁)) := by
  sorry

/-! ### The hyperbolic-secant modulus `G(r) = c h₁ tanh (r/h₁)` -/

-- The hyperbolic-secant modulus has equilibrium rate `c`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hh₁ : 0 < h₁) :
    Tendsto (fun r => c * h₁ * Real.tanh (r / h₁) / r) (𝓝[>] 0) (𝓝 c) := by
  sorry

-- The hyperbolic-secant modulus has limiting speed `c h₁`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hc : 0 < c) (hh₁ : 0 < h₁) :
    IsLUB ((fun r => c * h₁ * Real.tanh (r / h₁)) '' Ioi 0) (c * h₁) := by
  sorry

-- The profile of the hyperbolic-secant modulus is its derivative `g(r) = c sech² (r/h₁)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hh₁ : 0 < h₁) :
    ∀ r ≥ 0, HasDerivAt (fun r => c * h₁ * Real.tanh (r / h₁)) (c / Real.cosh (r / h₁) ^ 2) r := by
  sorry

-- The linearizing coordinate of the hyperbolic-secant modulus with rate `c`, normalized so that
-- `Ψ(r)/(r/h₁) → 1` as `r → 0⁺` (base point `h₁ arsinh 1`, where `Ψ = 1`), is
-- `Ψ(r) = sinh (r/h₁)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ r ≥ 0, linearizingCoordinate (fun r => c * h₁ * Real.tanh (r / h₁)) c
      (h₁ * Real.arsinh 1) r = Real.sinh (r / h₁) := by
  sorry

-- The comparison flow of the hyperbolic-secant modulus from `r₀` is `ρ(t) = h₁ arsinh y`, with
-- `y = sinh (r₀/h₁) e^{-ct}`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hr₀ : 0 ≤ r₀) (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ t ≥ 0, comparisonFlow (fun r => c * h₁ * Real.tanh (r / h₁)) r₀ t =
      h₁ * Real.arsinh (Real.sinh (r₀ / h₁) * Real.exp (-c * t)) := by
  sorry

-- The comparison flow of the hyperbolic-secant modulus decays at the equilibrium rate:
-- `ρ(t) / (h₁ Ψ(r₀) e^{-ct}) → 1` as `t → ∞`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example (hr₀ : 0 < r₀) (hc : 0 < c) (hh₁ : 0 < h₁) :
    Tendsto (fun t => comparisonFlow (fun r => c * h₁ * Real.tanh (r / h₁)) r₀ t /
      (h₁ * Real.sinh (r₀ / h₁) * Real.exp (-c * t))) atTop (𝓝 1) := by
  sorry

-- The extremal field of the hyperbolic-secant modulus has derivative `F'(x) = -g(|x|)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example (hh₁ : 0 < h₁) :
    ∀ x, HasDerivAt (fun x => -Real.sign x * (c * h₁ * Real.tanh (|x| / h₁)))
      (-(c / Real.cosh (|x| / h₁) ^ 2)) x := by
  sorry

-- The extremal field of the hyperbolic-secant modulus is continuously differentiable.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example (hh₁ : 0 < h₁) :
    ContDiff ℝ 1 fun x => -Real.sign x * (c * h₁ * Real.tanh (|x| / h₁)) := by
  sorry

-- The extremal field of the hyperbolic-secant modulus is strictly infinitesimally contracting.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example {s : ContinuousSystem ℝ Unit Y} (hc : 0 < c) (hh₁ : 0 < h₁)
    (hF : ∀ t x, s.F t x () = -Real.sign x * (c * h₁ * Real.tanh (|x| / h₁))) :
    s.IsStrictlyInfinitesimallyContractingOn (fun _ => ()) univ := by
  sorry

/-! ### The exponential modulus `G(r) = c h₁ (1 - e^{-r/h₁})` -/

-- The exponential modulus has equilibrium rate `c`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hh₁ : 0 < h₁) :
    Tendsto (fun r => c * h₁ * (1 - Real.exp (-(r / h₁))) / r) (𝓝[>] 0) (𝓝 c) := by
  sorry

-- The exponential modulus has limiting speed `c h₁`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hc : 0 < c) (hh₁ : 0 < h₁) :
    IsLUB ((fun r => c * h₁ * (1 - Real.exp (-(r / h₁)))) '' Ioi 0) (c * h₁) := by
  sorry

-- The profile of the exponential modulus is its derivative `g(r) = c e^{-r/h₁}`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hh₁ : 0 < h₁) :
    ∀ r ≥ 0, HasDerivAt (fun r => c * h₁ * (1 - Real.exp (-(r / h₁))))
      (c * Real.exp (-(r / h₁))) r := by
  sorry

-- The linearizing coordinate of the exponential modulus with rate `c`, normalized so that
-- `Ψ(r)/(r/h₁) → 1` as `r → 0⁺` (base point `h₁ log 2`, where `Ψ = 1`), is `Ψ(r) = e^{r/h₁} - 1`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ r ≥ 0, linearizingCoordinate (fun r => c * h₁ * (1 - Real.exp (-(r / h₁)))) c
      (h₁ * Real.log 2) r = Real.exp (r / h₁) - 1 := by
  sorry

-- The comparison flow of the exponential modulus from `r₀` is `ρ(t) = h₁ log (1 + y)`, with
-- `y = (e^{r₀/h₁} - 1) e^{-ct}`: the soft linear–exponential decay function
-- `sle(t; r₀, h₁, c)` (6.55).
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hr₀ : 0 ≤ r₀) (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ t ≥ 0, comparisonFlow (fun r => c * h₁ * (1 - Real.exp (-(r / h₁)))) r₀ t =
      softLinearExponentialDecay t r₀ h₁ c := by
  sorry

-- The comparison flow of the exponential modulus decays at the equilibrium rate:
-- `ρ(t) / (h₁ Ψ(r₀) e^{-ct}) → 1` as `t → ∞`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example (hr₀ : 0 < r₀) (hc : 0 < c) (hh₁ : 0 < h₁) :
    Tendsto (fun t => comparisonFlow (fun r => c * h₁ * (1 - Real.exp (-(r / h₁)))) r₀ t /
      (h₁ * (Real.exp (r₀ / h₁) - 1) * Real.exp (-c * t))) atTop (𝓝 1) := by
  sorry

-- The extremal field of the exponential modulus has derivative `F'(x) = -g(|x|)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example (hh₁ : 0 < h₁) :
    ∀ x, HasDerivAt (fun x => -Real.sign x * (c * h₁ * (1 - Real.exp (-(|x| / h₁)))))
      (-(c * Real.exp (-(|x| / h₁)))) x := by
  sorry

-- The extremal field of the exponential modulus is continuously differentiable.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example (hh₁ : 0 < h₁) :
    ContDiff ℝ 1 fun x => -Real.sign x * (c * h₁ * (1 - Real.exp (-(|x| / h₁)))) := by
  sorry

-- The extremal field of the exponential modulus is strictly infinitesimally contracting.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example {s : ContinuousSystem ℝ Unit Y} (hc : 0 < c) (hh₁ : 0 < h₁)
    (hF : ∀ t x, s.F t x () = -Real.sign x * (c * h₁ * (1 - Real.exp (-(|x| / h₁))))) :
    s.IsStrictlyInfinitesimallyContractingOn (fun _ => ()) univ := by
  sorry

/-! ### The inverse-square modulus `G(r) = c h₁ (r/h₁) / (1 + r/h₁)` -/

-- The inverse-square modulus has equilibrium rate `c`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hh₁ : 0 < h₁) :
    Tendsto (fun r => c * h₁ * (r / h₁ / (1 + r / h₁)) / r) (𝓝[>] 0) (𝓝 c) := by
  sorry

-- The inverse-square modulus has limiting speed `c h₁`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hc : 0 < c) (hh₁ : 0 < h₁) :
    IsLUB ((fun r => c * h₁ * (r / h₁ / (1 + r / h₁))) '' Ioi 0) (c * h₁) := by
  sorry

-- The profile of the inverse-square modulus is its derivative `g(r) = c (1 + r/h₁)⁻²`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hh₁ : 0 < h₁) :
    ∀ r ≥ 0, HasDerivAt (fun r => c * h₁ * (r / h₁ / (1 + r / h₁)))
      (c / (1 + r / h₁) ^ 2) r := by
  sorry

-- The linearizing coordinate of the inverse-square modulus with rate `c`, normalized so that
-- `Ψ(r)/(r/h₁) → 1` as `r → 0⁺` (base point `h₁ W₀(1)`, where `Ψ = 1`), is
-- `Ψ(r) = (r/h₁) e^{r/h₁}`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ r ≥ 0, linearizingCoordinate (fun r => c * h₁ * (r / h₁ / (1 + r / h₁))) c
      (h₁ * Real.lambertW₀ 1) r = r / h₁ * Real.exp (r / h₁) := by
  sorry

-- The comparison flow of the inverse-square modulus from `r₀` is `ρ(t) = h₁ W₀(y)`, with
-- `y = (r₀/h₁) e^{r₀/h₁} e^{-ct}` and `W₀` the principal branch of the Lambert `W` function.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hr₀ : 0 ≤ r₀) (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ t ≥ 0, comparisonFlow (fun r => c * h₁ * (r / h₁ / (1 + r / h₁))) r₀ t =
      h₁ * Real.lambertW₀ (r₀ / h₁ * Real.exp (r₀ / h₁) * Real.exp (-c * t)) := by
  sorry

-- The comparison flow of the inverse-square modulus decays at the equilibrium rate:
-- `ρ(t) / (h₁ Ψ(r₀) e^{-ct}) → 1` as `t → ∞`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example (hr₀ : 0 < r₀) (hc : 0 < c) (hh₁ : 0 < h₁) :
    Tendsto (fun t => comparisonFlow (fun r => c * h₁ * (r / h₁ / (1 + r / h₁))) r₀ t /
      (h₁ * (r₀ / h₁ * Real.exp (r₀ / h₁)) * Real.exp (-c * t))) atTop (𝓝 1) := by
  sorry

-- The extremal field of the inverse-square modulus has derivative `F'(x) = -g(|x|)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example (hh₁ : 0 < h₁) :
    ∀ x, HasDerivAt (fun x => -Real.sign x * (c * h₁ * (|x| / h₁ / (1 + |x| / h₁))))
      (-(c / (1 + |x| / h₁) ^ 2)) x := by
  sorry

-- The extremal field of the inverse-square modulus is continuously differentiable.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example (hh₁ : 0 < h₁) :
    ContDiff ℝ 1 fun x => -Real.sign x * (c * h₁ * (|x| / h₁ / (1 + |x| / h₁))) := by
  sorry

-- The extremal field of the inverse-square modulus is strictly infinitesimally contracting.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example {s : ContinuousSystem ℝ Unit Y} (hc : 0 < c) (hh₁ : 0 < h₁)
    (hF : ∀ t x, s.F t x () = -Real.sign x * (c * h₁ * (|x| / h₁ / (1 + |x| / h₁)))) :
    s.IsStrictlyInfinitesimallyContractingOn (fun _ => ()) univ := by
  sorry

/-! ### Ordering of the four moduli and of their comparison flows -/

-- The truncated modulus dominates the hyperbolic-secant one: `tanh s ≤ min {s, 1}` for `s ≥ 0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example : ∀ s ≥ (0 : ℝ), Real.tanh s ≤ min s 1 := by
  sorry

-- The hyperbolic-secant modulus dominates the exponential one: `1 - e^{-s} ≤ tanh s` for
-- `s ≥ 0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example : ∀ s ≥ (0 : ℝ), 1 - Real.exp (-s) ≤ Real.tanh s := by
  sorry

-- The exponential modulus dominates the inverse-square one: `s / (1 + s) ≤ 1 - e^{-s}` for
-- `s ≥ 0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example : ∀ s ≥ (0 : ℝ), s / (1 + s) ≤ 1 - Real.exp (-s) := by
  sorry

-- From a common `r₀`, the truncated comparison flow lies below the hyperbolic-secant one.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example (hr₀ : 0 ≤ r₀) (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ t ≥ 0, comparisonFlow (fun r => c * h₁ * min (r / h₁) 1) r₀ t ≤
      comparisonFlow (fun r => c * h₁ * Real.tanh (r / h₁)) r₀ t := by
  sorry

-- From a common `r₀`, the hyperbolic-secant comparison flow lies below the exponential one.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example (hr₀ : 0 ≤ r₀) (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ t ≥ 0, comparisonFlow (fun r => c * h₁ * Real.tanh (r / h₁)) r₀ t ≤
      comparisonFlow (fun r => c * h₁ * (1 - Real.exp (-(r / h₁)))) r₀ t := by
  sorry

-- From a common `r₀`, the exponential comparison flow lies below the inverse-square one.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example (hr₀ : 0 ≤ r₀) (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ t ≥ 0, comparisonFlow (fun r => c * h₁ * (1 - Real.exp (-(r / h₁)))) r₀ t ≤
      comparisonFlow (fun r => c * h₁ * (r / h₁ / (1 + r / h₁))) r₀ t := by
  sorry

-- The truncated and hyperbolic-secant profiles `1_{s ≤ 1}` and `sech² s` cross: neither
-- dominates the other on `(0, ∞)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example : ∃ s₁ > (0 : ℝ), ∃ s₂ > (0 : ℝ),
    1 / Real.cosh s₁ ^ 2 < (if s₁ ≤ 1 then 1 else 0) ∧
      (if s₂ ≤ 1 then 1 else 0) < 1 / Real.cosh s₂ ^ 2 := by
  sorry

-- The hyperbolic-secant and exponential profiles `sech² s` and `e^{-s}` cross.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example : ∃ s₁ > (0 : ℝ), ∃ s₂ > (0 : ℝ),
    Real.exp (-s₁) < 1 / Real.cosh s₁ ^ 2 ∧ 1 / Real.cosh s₂ ^ 2 < Real.exp (-s₂) := by
  sorry

-- The exponential and inverse-square profiles `e^{-s}` and `(1 + s)⁻²` cross.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example : ∃ s₁ > (0 : ℝ), ∃ s₂ > (0 : ℝ),
    1 / (1 + s₁) ^ 2 < Real.exp (-s₁) ∧ Real.exp (-s₂) < 1 / (1 + s₂) ^ 2 := by
  sorry

end RadialModuli

/-! ## State errors and error bounds of the fixed-point flow and the averaged iteration -/

section FixedPointErrorBounds

open Filter Topology

variable {Y : Type*} {m : ℕ}

-- For `m ≥ 1`, `T_m(x) = x (1 + |x|ᵐ)^{-1/m}` has the derivative `(1 + |x|ᵐ)^{-1-1/m}`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.26 (ii).
example (hm : 1 ≤ m) (x : ℝ) :
    HasDerivAt (fun z : ℝ => z * (1 + |z| ^ m) ^ (-(1 / (m : ℝ))))
      ((1 + |x| ^ m) ^ (-1 - 1 / (m : ℝ))) x := by
  sorry

-- The derivative `(1 + |x|ᵐ)^{-1-1/m}` of `T_m` lies in `(0, 1]`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.26 (ii).
example (x : ℝ) :
    0 < (1 + |x| ^ m) ^ (-1 - 1 / (m : ℝ)) ∧ (1 + |x| ^ m) ^ (-1 - 1 / (m : ℝ)) ≤ 1 := by
  sorry

-- For `m ≥ 1`, `T_m` is nonexpansive.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.26 (ii).
example (hm : 1 ≤ m) :
    LipschitzWith 1 fun z : ℝ => z * (1 + |z| ^ m) ^ (-(1 / (m : ℝ))) := by
  sorry

-- For `m ≥ 1`, the only fixed point of `T_m` is `0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.26 (ii).
example (hm : 1 ≤ m) :
    Function.fixedPoints (fun z : ℝ => z * (1 + |z| ^ m) ^ (-(1 / (m : ℝ)))) = {0} := by
  sorry

-- From `x(0) = 1`, the fixed-point flow `ẋ = T_m(x) - x` satisfies `x(t) ≥ (1 + t)^{-1/m}`:
-- by Bernoulli's inequality, `d/dt x(t)^{-m} ≤ 1`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.26 (ii).
example {s : ContinuousSystem ℝ Unit Y} {x : ℝ → ℝ}
    (hm : 1 ≤ m)
    (hF : ∀ t z, s.F t z () = z * (1 + |z| ^ m) ^ (-(1 / (m : ℝ))) - z)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hx₀ : x 0 = 1) :
    ∀ t ∈ Ici 0, (1 + t) ^ (-(1 / (m : ℝ))) ≤ x t := by
  sorry

-- From `x(0) = 1`, the averaged iteration `x⁺ = (1 - α) x + α T_m(x)`, `0 ≤ α ≤ 1`, satisfies
-- `x(k) ≥ (1 + α k)^{-1/m}`: by Jensen's inequality, `x(k+1)^{-m} ≤ x(k)^{-m} + α`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.26 (ii).
example {s : DiscreteSystem ℝ Unit Y} {x : ℕ → ℝ} {α : ℝ}
    (hm : 1 ≤ m)
    (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1)
    (hF : ∀ k z, s.F k z () = (1 - α) * z + α * (z * (1 + |z| ^ m) ^ (-(1 / (m : ℝ)))))
    (hx : s.IsTrajectory (fun _ => ()) x)
    (hx₀ : x 0 = 1) :
    ∀ k : ℕ, (1 + α * k) ^ (-(1 / (m : ℝ))) ≤ x k := by
  sorry

-- Both lower bounds tend to `1` as `m → ∞`, for fixed `t` (`a = t`) or `k` (`a = α k`).
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.26 (ii).
example {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun m : ℕ => (1 + a) ^ (-(1 / (m : ℝ)))) atTop (𝓝 1) := by
  sorry

-- For `T = ℓ id`, `ℓ < 1`, the linear error bound with `σ = 1 - ℓ` holds with equality.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.26 (iii).
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ℓ : ℝ}
    (hℓ : ℓ < 1)
    (y : E) :
    ‖ℓ • y - y‖ = (1 - ℓ) * infDist y (Function.fixedPoints fun z : E => ℓ • z) := by
  sorry

-- The rotation constant `σ = 2 sin(θ/2)`, `θ ∈ (0, 2π)`, takes every value in `(0, 2]`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.26 (iii).
example : ∀ σ ∈ Ioc (0 : ℝ) 2, ∃ θ ∈ Ioo 0 (2 * π), 2 * sin (θ / 2) = σ := by
  sorry

-- The fixed-point flow of the soft-thresholding map `T(x) = x - sat_δ(x)` is `ẋ = -sat_δ(x)`,
-- the saturated flow of (6.60) with `c = 1`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.8 (v).
example (δ z : ℝ) : (z - symmetricSaturation δ z) - z = -1 * symmetricSaturation δ z := by
  sorry

-- The averaged iteration of the soft-thresholding map with `α = 1 - q` is
-- `x⁺ = x - (1 - q) sat_δ(x)`, the saturated map of (6.60) with `c = 1`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.8 (v).
example (δ q z : ℝ) :
    (1 - (1 - q)) * z + (1 - q) * (z - symmetricSaturation δ z) =
      z - (1 - q) * symmetricSaturation δ z := by
  sorry

-- For `δ > 0`, no estimate `|x(t)| ≤ M e^{-ct} |x(0)|`, `c > 0`, with `M` and `c` independent of
-- `x(0)`, holds along the fixed-point flow `ẋ = -sat_δ(x)` of the soft-thresholding map, whose
-- fixed-point set is `{0}`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.26 (iii).
example {s : ContinuousSystem ℝ Unit Y} {δ : ℝ}
    (hδ : 0 < δ)
    (hF : ∀ t z, s.F t z () = -symmetricSaturation δ z) :
    ¬ ∃ M c : ℝ, 0 < c ∧ ∀ x : ℝ → ℝ, s.IsTrajectoryOn (fun _ => ()) x (Ici 0) →
      ∀ t ∈ Ici 0, |x t| ≤ M * Real.exp (-c * t) * |x 0| := by
  sorry

-- The map `x ↦ x / (1 + |x|)` has the residual `x² / (1 + |x|)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.26 (iii).
example (z : ℝ) : |z / (1 + |z|) - z| = z ^ 2 / (1 + |z|) := by
  sorry

-- The map `x ↦ x / (1 + |x|)` satisfies no linear error bound on any neighborhood of its fixed
-- point `0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.26 (iii).
example : ∀ σ > 0, ∀ U ∈ 𝓝 (0 : ℝ), ¬ ∀ y ∈ U,
    σ * infDist y (Function.fixedPoints fun z : ℝ => z / (1 + |z|)) ≤ ‖y / (1 + |y|) - y‖ := by
  sorry

-- From `x(0) = 1`, the fixed-point flow of `x ↦ x / (1 + |x|)` does not converge exponentially.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.26 (iii).
example {s : ContinuousSystem ℝ Unit Y} {x : ℝ → ℝ}
    (hF : ∀ t z, s.F t z () = z / (1 + |z|) - z)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hx₀ : x 0 = 1) :
    ¬ ∃ M c : ℝ, 0 < c ∧ ∀ t ∈ Ici 0, |x t| ≤ M * Real.exp (-c * t) := by
  sorry

-- From `x(0) = 1`, the averaged iteration of `x ↦ x / (1 + |x|)`, `0 ≤ α ≤ 1`, does not converge
-- geometrically.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.26 (iii).
example {s : DiscreteSystem ℝ Unit Y} {x : ℕ → ℝ} {α : ℝ}
    (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1)
    (hF : ∀ k z, s.F k z () = (1 - α) * z + α * (z / (1 + |z|)))
    (hx : s.IsTrajectory (fun _ => ()) x)
    (hx₀ : x 0 = 1) :
    ¬ ∃ M q : ℝ, q < 1 ∧ ∀ k : ℕ, |x k| ≤ M * q ^ k := by
  sorry

end FixedPointErrorBounds
