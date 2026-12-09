/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Analysis.SpecialFunctions.LambertW
public import ControlLib.Analysis.OmegaLimit
public import ControlLib.Comparison.SaturatedDecay
public import ControlLib.Contraction.Nonexpansive.RadialModulus
public import ControlLib.Contraction.Systems.Defs
public import ControlLib.Contraction.Norms.Lp
public import ControlLib.MatrixAlgebra.Complexify
public import ControlLib.Stability.Continuous.Defs
public import ControlLib.Stability.Discrete.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Connected.PathConnected

import ControlLib.Analysis.SpecialFunctions.Tanh
import ControlLib.Contraction.Nonexpansive.Convergence
import ControlLib.Examples.Lipschitz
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

-- The constant horizontal translation `ẋ₁ = 1`, `ẋ₂ = 0` has `A = 0`, `μ₂(A) = 0`, and is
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

-- The radial sink `ẋ₁ = -x₁`, `ẋ₂ = -x₂` has `A = -I₂`, `μ₂(A) = -1`, and is strongly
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
  -- `⟪F(a) - F(b), a - b⟫ = -‖a - b‖₂²`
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
  -- `⟪F(a) - F(b), a - b⟫ = -‖a - b‖₂² ≤ 0`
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

-- The symmetric Laplacian flow `ẋ₁ = x₂ - x₁`, `ẋ₂ = x₁ - x₂` has `A = [[-1, 1], [1, -1]]`,
-- `μ₂(A) = 0`, and is infinitesimally nonexpansive in the Euclidean norm.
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
  -- `⟪F(a) - F(b), a - b⟫ = -((a₁ - b₁) - (a₂ - b₂))² ≤ 0`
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

-- The harmonic oscillator `ẋ₁ = x₂`, `ẋ₂ = -x₁` has the skew-symmetric
-- `A = [[0, 1], [-1, 0]]`, `μ₂(A) = 0`, and is infinitesimally nonexpansive in the Euclidean norm.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.4 (iv).
example (hF : ∀ t z, s.F t z () = !₂[z 1, -z 0]) :
    (VectorNorm.lpNorm ℝ 2).logNorm !![0, 1; -1, 0] = 0 ∧
      s.IsInfinitesimallyContractingOn (fun _ => ()) univ 0 := by
  refine ⟨Matrix.logNorm_euclidean_eq_zero_of_transpose_eq_neg ?_,
    Filter.Eventually.of_forall fun t => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  -- `⟪F(a) - F(b), a - b⟫ = 0`: the field is skew-symmetric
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
  -- the Jacobian of `F` at `x` is `[[0, 0], [g'(x₁), -1]]`
  have hJ : ∀ x ∈ (univ : Set (Fin 2 → ℝ)),
      HasFDerivAt (fun z : Fin 2 → ℝ => ![0, g (z 0) - z 1])
        (!![0, 0; deriv g (x 0), -1] : Matrix (Fin 2) (Fin 2) ℝ).toCLM x := by
    intro x _
    rw [hasFDerivAt_pi']
    intro i
    fin_cases i
    · refine (hasFDerivAt_const (0 : ℝ) x).congr_fderiv ?_
      ext v
      simp [dotProduct, Fin.sum_univ_two]
    · refine (((hg (x 0)).hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_apply 0 x)).sub
        (hasFDerivAt_apply 1 x)).congr_fderiv ?_
      ext v
      simp [dotProduct, Fin.sum_univ_two]
      ring
  refine Filter.Eventually.of_forall fun t => ?_
  rw [show s.vectorField (fun _ => ()) t = fun z => ![0, g (z 0) - z 1] from funext (hF t),
    oneSidedLipschitz_le_iff_logNorm_le isOpen_univ convex_univ hJ]
  -- the ℓ∞ log norm of the Jacobian is `max {0, |g'(x₁)| - 1} = 0`
  intro x _
  rw [Matrix.logNorm_toCLM]
  refine Finset.sup'_le _ _ fun i _ => ?_
  fin_cases i
  · simp
  · simpa [neg_add_le_iff_le_add] using hg' (x 0)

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
    rw [max_eq_left (by linarith)]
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
  · -- `k δ (1 - ϑ) ≤ k δ`
    exact max_le_max
      (by linarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hδ.le) hϑ.1.le]) le_rfl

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
  rw [max_eq_left (a := d₀ - δ * (1 - ϑ)) (by linarith)]
  exact max_lt (by linarith [mul_pos hδ hϑ.1]) (by linarith)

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

/-- From `r₀ > δ`, the linear phase of `led(·; r₀, δ, c)` ends at `(r₀ - δ) / (c δ)`. -/
private lemma max_zero_div_sub_one_div_eq {r₀ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hr₀ : δ < r₀) :
    max 0 ((r₀ / δ - 1) / c) = (r₀ - δ) / (c * δ) := by
  rw [max_eq_right (div_nonneg (by rw [sub_nonneg, one_le_div hδ]; exact hr₀.le) hc.le)]
  field_simp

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
  have h := (oneSidedLipschitz_le_iff_inner _).1 ht (|δ| + 2) (mem_univ _) (|δ| + 1) (mem_univ _)
  simp only [ContinuousSystem.vectorField_apply, hF,
    symmetricSaturation_of_abs_le (by linarith : |δ| ≤ |δ| + 2),
    symmetricSaturation_of_abs_le (by linarith : |δ| ≤ |δ| + 1), sub_self, inner_zero_left] at h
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
  have h := abs_eq_linearExponentialDecay hc hδ hF hx t ht.1
  rw [add_zero, linearExponentialDecay, max_zero_div_sub_one_div_eq hc hδ hx₀] at h
  rwa [ite_eq_left ht.2] at h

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
  have h := abs_eq_linearExponentialDecay hc hδ hF hx t (hT0.trans ht)
  rw [add_zero, linearExponentialDecay, max_zero_div_sub_one_div_eq hc hδ hx₀] at h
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
    rw [hx k hk, DiscreteSystem.vectorField, hF,
        abs_sub_mul_symmetricSaturation (sub_le_self _ q.coe_nonneg) hδ.le]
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
  have hlip := (lipschitzConstant_le_iff.1 (h 0)).dist_le_mul (|δ| + 2) (mem_univ _)
    (|δ| + 1) (mem_univ _)
  simp only [DiscreteSystem.vectorField, hF,
    symmetricSaturation_of_abs_le (by linarith : |δ| ≤ |δ| + 2),
    symmetricSaturation_of_abs_le (by linarith : |δ| ≤ |δ| + 1), Real.dist_eq] at hlip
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
  rw [hx k, DiscreteSystem.vectorField, hF,
      abs_sub_mul_symmetricSaturation (sub_le_self _ q.coe_nonneg) hδ.le]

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
    rw [hx k, DiscreteSystem.vectorField, hF,
        abs_sub_mul_symmetricSaturation (sub_le_self _ q.coe_nonneg) hδ.le, ih,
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
  -- `osL₁ = 0` on `V`, whatever the input: the ℓ₁ norm is the weighted one with weights
  -- `(1, 1)`, for which the weighted ℓ₁ bound of the network is `max {-k₀, 0} = 0`
  have h1 : ∀ i, (0 : ℝ) < ![1, 1] i := fun i => by fin_cases i <;> simp
  have hs : s.IsInfinitesimallyContractingOn u
      (WithVectorNorm.of (VectorNorm.lpNorm ℝ 1) '' univ.pi ![Ici 0, Icc 0 yₘₐₓ]) 0 := by
    rw [ContinuousSystem.isInfinitesimallyContractingOn_iff_vectorNorm
      (f := fun z v => ![-k₀ * z 0 + k₁ * z 1 - k₂ * (yₘₐₓ - z 1) * z 0 + v,
        -k₁ * z 1 + k₂ * (yₘₐₓ - z 1) * z 0]) hF]
    refine Filter.Eventually.of_forall fun t => ?_
    rw [← RegularPairing.ofNorm_oneSidedLipschitzVec,
      show (VectorNorm.lpNorm ℝ 1 : VectorNorm ℝ (Fin 2 → ℝ)) = VectorNorm.weightedL1 h1 by
        ext x
        simp [PiLp.norm_eq_of_L1, Fin.sum_univ_two],
      RegularPairing.oneSidedLipschitzVec_weightedL1_biochemical hk₁ hk₂ hyₘₐₓ le_rfl h1 rfl _
        (u t)]
    simp [hk₀.le]
  -- in coordinates `s` is the network on `ℝ²`, for which `V` is forward invariant
  let s₀ : ContinuousSystem (Fin 2 → ℝ) ℝ Unit :=
    ⟨fun _ z v => ![-k₀ * z 0 + k₁ * z 1 - k₂ * (yₘₐₓ - z 1) * z 0 + v,
      -k₁ * z 1 + k₂ * (yₘₐₓ - z 1) * z 0], fun _ _ _ => ()⟩
  have hinv : s.IsForwardInvariant u
      (WithVectorNorm.of (VectorNorm.lpNorm ℝ 1) '' univ.pi ![Ici 0, Icc 0 yₘₐₓ]) :=
    (ContinuousSystem.isForwardInvariant_iff_vectorNorm (s₀ := s₀) hF).2
      (isForwardInvariant_biochemical hk₀.le hk₁.le hk₂.le hyₘₐₓ.le hu fun _ _ => rfl)
  intro t ht
  rcases (ht.1.trans ht.2).lt_or_eq with ht₁ | ht₁
  · simpa using hs.isContractingOn 0 t₁ ht₁ z zbar hz hzbar
      (fun τ hτ => hinv 0 t₁ z hz ⟨_, hz₀, rfl⟩ τ hτ)
      (fun τ hτ => hinv 0 t₁ zbar hzbar ⟨_, hzbar₀, rfl⟩ τ hτ) t ht
  · obtain rfl : t = 0 := le_antisymm (ht.2.trans ht₁.ge) ht.1
    rfl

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

/-- A coordinate of a vector of `ℝ²` is at most its Euclidean norm. -/
private lemma abs_vec_le_norm (w : WithVectorNorm (lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ)))
    (i : Fin 2) : |w.vec i| ≤ ‖w‖ := by
  rw [WithVectorNorm.norm_def, lpNorm_two_apply, Fin.sum_univ_two]
  refine Real.abs_le_sqrt ?_
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, norm_eq_abs, sq_abs, le_add_iff_nonneg_right]
    positivity
  · simp only [Fin.mk_one, Fin.isValue, norm_eq_abs, sq_abs, le_add_iff_nonneg_left]
    positivity

/-- On the closed Euclidean ball of radius `δ`, the saddle flow is infinitesimally contracting
with rate `b sech² δ = b (1 - tanh² δ)`. -/
private lemma isInfinitesimallyContractingOn_closedBall_saddle (hb : 0 ≤ b)
    (hF : ∀ t z, (s.F t z ()).vec =
      ![-b * Real.tanh (z.vec 0) - κ * z.vec 1, κ * z.vec 0 - b * Real.tanh (z.vec 1)]) :
    s.IsInfinitesimallyContractingOn (fun _ => ()) (closedBall 0 δ)
      (b * (1 - Real.tanh δ ^ 2)) := by
  have hball : closedBall (0 : WithVectorNorm (lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ))) δ =
      WithVectorNorm.of _ '' {v | lpNorm ℝ 2 v ≤ δ} := by
    ext w
    refine ⟨fun h => ⟨w.vec, ?_, rfl⟩, ?_⟩
    · rwa [mem_closedBall, dist_zero_right, WithVectorNorm.norm_def] at h
    · rintro ⟨v, hv, rfl⟩
      rwa [mem_closedBall, dist_zero_right, WithVectorNorm.norm_of]
  rw [hball, ContinuousSystem.isInfinitesimallyContractingOn_iff_vectorNorm
    (f := fun z _ => ![-b * Real.tanh (z 0) - κ * z 1, κ * z 0 - b * Real.tanh (z 1)])
    fun t z _ => hF t z]
  refine Filter.Eventually.of_forall fun _ => ?_
  rw [← weightedEuclidean_one, oneSidedLipschitz_weightedEuclidean_le_iff]
  -- `(F z - F z̄)ᵀ (z - z̄) = -b ∑ (zᵢ - z̄ᵢ)(tanh zᵢ - tanh z̄ᵢ)`, with `|zᵢ|, |z̄ᵢ| ≤ δ`
  intro x hx y hy
  rw [weightedEuclidean_one] at hx hy
  have hxi := fun i => (abs_vec_le_norm (WithVectorNorm.of _ x) i).trans (hx : lpNorm ℝ 2 x ≤ δ)
  have hyi := fun i => (abs_vec_le_norm (WithVectorNorm.of _ y) i).trans (hy : lpNorm ℝ 2 y ≤ δ)
  have h0 := one_sub_tanh_sq_mul_sq_le (hxi 0) (hyi 0)
  have h1 := one_sub_tanh_sq_mul_sq_le (hxi 1) (hyi 1)
  simp [dotProduct, Fin.sum_univ_two]
  nlinarith [mul_le_mul_of_nonneg_left h0 hb, mul_le_mul_of_nonneg_left h1 hb]

/-- The saddle field read on `ℝ²` carrying the Euclidean norm. -/
private lemma F_eq_saddle
    (hF : ∀ t z, (s.F t z ()).vec =
      ![-b * Real.tanh (z.vec 0) - κ * z.vec 1, κ * z.vec 0 - b * Real.tanh (z.vec 1)]) :
    ∀ t w, s.F t w () = WithVectorNorm.of (lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ))
      ![-b * Real.tanh (w.vec 0) - κ * w.vec 1, κ * w.vec 0 - b * Real.tanh (w.vec 1)] :=
  fun t w => WithVectorNorm.ext (hF t w)

/-- The saddle flow is infinitesimally nonexpansive in the Euclidean norm, `osL₂(F) = 0`: the
coupling is skew-symmetric and `tanh` is increasing. -/
private lemma oneSidedLipschitz_saddle_nonpos (hb : 0 ≤ b)
    (hF : ∀ t z, (s.F t z ()).vec =
      ![-b * Real.tanh (z.vec 0) - κ * z.vec 1, κ * z.vec 0 - b * Real.tanh (z.vec 1)]) :
    oneSidedLipschitz univ
      (fun z : WithVectorNorm (lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ)) => WithVectorNorm.of _
        ![-b * Real.tanh (z.vec 0) - κ * z.vec 1, κ * z.vec 0 - b * Real.tanh (z.vec 1)]) ≤ 0 := by
  have h : s.IsInfinitesimallyContractingOn (fun _ => ()) univ 0 := by
    rw [← image_withVectorNorm_of_univ,
      ContinuousSystem.isInfinitesimallyContractingOn_iff_vectorNorm
        (f := fun z _ => ![-b * Real.tanh (z 0) - κ * z 1, κ * z 0 - b * Real.tanh (z 1)])
        fun t z _ => hF t z]
    refine Filter.Eventually.of_forall fun _ => ?_
    rw [← weightedEuclidean_one, oneSidedLipschitz_weightedEuclidean_le_iff]
    -- `(F z - F z̄)ᵀ (z - z̄) = -b ∑ (zᵢ - z̄ᵢ)(tanh zᵢ - tanh z̄ᵢ) ≤ 0`
    intro x _ y _
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.sub_apply, Matrix.one_mulVec,
      Matrix.cons_val_zero, Matrix.cons_val_one, neg_zero, zero_mul]
    -- `tanh` is increasing
    have hm (u w : ℝ) : 0 ≤ (u - w) * (Real.tanh u - Real.tanh w) :=
      (monotone_id.monovary tanh_strictMono.monotone).sub_mul_sub_nonneg w u
    nlinarith [mul_nonneg hb (hm (x 0) (y 0)), mul_nonneg hb (hm (x 1) (y 1))]
  obtain ⟨t, ht⟩ := h.exists
  rwa [ContinuousSystem.vectorField_eq_of_timeInvariant (F_eq_saddle hF),
    neg_zero, EReal.coe_zero] at ht

/-- The saddle field has, on `ℝ²` carrying the Euclidean norm, the derivative
`[[-b sech² x, -κ], [κ, -b sech² y]]` at `(x, y)`. -/
private lemma hasFDerivAt_saddle (w : WithVectorNorm (lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ))) :
    HasFDerivAt (fun z : WithVectorNorm (lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ)) =>
        WithVectorNorm.of _
          ![-b * Real.tanh (z.vec 0) - κ * z.vec 1, κ * z.vec 0 - b * Real.tanh (z.vec 1)])
      ((lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ)).toContinuousLinearMap
        !![-b * (1 - Real.tanh (w.vec 0) ^ 2), -κ; κ, -b * (1 - Real.tanh (w.vec 1) ^ 2)]) w := by
  -- the Jacobian of the descent–ascent field at `a = 0`, read in the Euclidean norm
  have h := (hasJacobianAt_descentAscent 0 b κ w.vec).conj
    (WithVectorNorm.continuousLinearEquiv (lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ)))
  have hsymm : ∀ v, (WithVectorNorm.continuousLinearEquiv
      (lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ))).symm v = v.vec := fun _ => rfl
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
  · ext v i
    fin_cases i <;> simp [hsymm, dotProduct, Fin.sum_univ_two]
  · refine WithVectorNorm.ext ?_
    ext i
    fin_cases i <;> simp [hsymm]

/-- The saddle flow is forward complete: by nonexpansiveness, a trajectory from `x₀` stays in the
compact ball `‖z‖ ≤ ‖x₀‖`. -/
private lemma isForwardComplete_saddle (hb : 0 ≤ b)
    (hF : ∀ t z, (s.F t z ()).vec =
      ![-b * Real.tanh (z.vec 0) - κ * z.vec 1, κ * z.vec 0 - b * Real.tanh (z.vec 1)]) :
    s.IsForwardComplete (fun _ => ()) := by
  have hF' := F_eq_saddle hF
  intro t₀
  refine ContinuousSystem.isForwardCompleteOn_of_forall_mapsTo_isCompact ?_ fun x₀ _ T =>
    ⟨closedBall 0 ‖x₀‖, isCompact_closedBall _ _, fun t₁ _ x hx hx₀ τ hτ => ?_⟩
  · -- the field is differentiable, hence continuous
    rw [show Function.uncurry (s.vectorField fun _ => ()) = _ from
      funext fun p => congrFun (ContinuousSystem.vectorField_eq_of_timeInvariant hF' p.1) p.2]
    exact ((continuous_iff_continuousAt.2 fun w => (hasFDerivAt_saddle w).continuousAt).comp
      continuous_snd).continuousOn
  · -- the error to the equilibrium `0` does not increase
    have hdec := ContinuousSystem.IsTrajectoryOn.antitoneOn_norm_sub_of_oneSidedLipschitz_nonpos
      hF' (oneSidedLipschitz_saddle_nonpos hb hF) (mem_univ 0)
      (WithVectorNorm.ext (by simp)) hx (mapsTo_univ _ _)
    have : ‖x τ - 0‖ ≤ ‖x t₀ - 0‖ := hdec ⟨le_rfl, hτ.1.trans hτ.2⟩ hτ hτ.1
    rwa [sub_zero, sub_zero, hx₀, ← dist_zero_right, ← mem_closedBall] at this

/-- For `b > 0` the origin is locally exponentially stable: on the unit ball the flow contracts
with rate `b sech² 1`, and the ball is forward invariant. -/
private lemma locallyExponentiallyStable_saddle (hb : 0 < b)
    (hF : ∀ t z, (s.F t z ()).vec =
      ![-b * Real.tanh (z.vec 0) - κ * z.vec 1, κ * z.vec 0 - b * Real.tanh (z.vec 1)]) :
    s.LocallyExponentiallyStable 0 := by
  refine ⟨1, one_pos, 1, one_pos, b * (1 - Real.tanh 1 ^ 2),
    mul_pos hb (sub_pos.2 (Real.tanh_sq_lt_one 1)), fun t₀ _ t₁ x hx _ hx₀ t ht => ?_⟩
  -- the trajectory stays in the unit ball, where it contracts towards the equilibrium `0`
  have hdec := ContinuousSystem.IsTrajectoryOn.antitoneOn_norm_sub_of_oneSidedLipschitz_nonpos
    (F_eq_saddle hF) (oneSidedLipschitz_saddle_nonpos hb.le hF) (mem_univ 0)
    (WithVectorNorm.ext (by simp)) hx (mapsTo_univ _ _)
  have hxC : ∀ τ ∈ Icc t₀ t₁, x τ ∈ closedBall 0 1 := fun τ hτ => by
    rw [mem_closedBall, dist_eq_norm]
    exact (hdec ⟨le_rfl, hτ.1.trans hτ.2⟩ hτ hτ.1).trans hx₀.le
  rcases ht.1.eq_or_lt with rfl | hlt
  · simp
  have := (isInfinitesimallyContractingOn_closedBall_saddle (δ := 1) hb.le hF).isContractingOn
    t₀ t₁ (hlt.trans_le ht.2) x (fun _ => 0) hx
    (ContinuousSystem.isTrajectoryOn_const fun τ =>
      WithVectorNorm.ext (by simp [ContinuousSystem.vectorField_apply, hF])) hxC
    (fun _ _ => mem_closedBall_self zero_le_one) t ht
  rw [one_mul, mul_comm (‖x t₀ - 0‖)]
  exact this

/-- For `b ≥ 0`, trajectories starting in the ball of radius `δ` satisfy the local exponential
estimate without overshoot, `‖z(t)‖₂ ≤ e^{-c_δ t} ‖z(0)‖₂`, `c_δ = b sech² δ`. -/
private lemma norm_le_exp_mul_saddle (hb : 0 ≤ b)
    (hF : ∀ t z, (s.F t z ()).vec =
      ![-b * Real.tanh (z.vec 0) - κ * z.vec 1, κ * z.vec 0 - b * Real.tanh (z.vec 1)]) :
    ∀ y : ℝ → WithVectorNorm (lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ)),
      s.IsTrajectoryOn (fun _ => ()) y (Ici 0) → ‖y 0‖ ≤ δ →
      ∀ t ∈ Ici (0 : ℝ), ‖y t‖ ≤ Real.exp (-(b * (1 - Real.tanh δ ^ 2)) * t) * ‖y 0‖ := by
  have hF' := F_eq_saddle hF
  -- `osL₂(F) ≤ -c_δ` on the ball, and `osL₂(F) ≤ 0` everywhere: the local exponential
  -- estimate, without overshoot
  have hloc := isInfinitesimallyContractingOn_closedBall_saddle (δ := δ) hb hF
  obtain ⟨t, ht⟩ := hloc.exists
  rw [ContinuousSystem.vectorField_eq_of_timeInvariant hF', ← univ_inter (closedBall 0 δ)] at ht
  intro y hy hy₀
  simpa using ContinuousSystem.norm_sub_le_exp_mul_of_oneSidedLipschitz_le hF'
    (oneSidedLipschitz_saddle_nonpos hb hF) (fun _ _ _ _ _ _ _ => mem_univ _) (mem_univ 0)
    (WithVectorNorm.ext (by simp)) ht y hy (mem_univ _) (by simpa using hy₀)

/-- `g(r) = b sech² r = b (1 - tanh² r)` is a radial profile for the saddle field at the origin, in
the Euclidean norm. -/
private lemma isRadialProfile_saddle (hb : 0 < b) :
    IsRadialProfile
      (fun z : WithVectorNorm (lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ)) => WithVectorNorm.of _
        ![-b * Real.tanh (z.vec 0) - κ * z.vec 1, κ * z.vec 0 - b * Real.tanh (z.vec 1)])
      (fun w => (lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ)).toContinuousLinearMap
        !![-b * (1 - Real.tanh (w.vec 0) ^ 2), -κ; κ, -b * (1 - Real.tanh (w.vec 1) ^ 2)])
      0 (fun r => b * (1 - Real.tanh r ^ 2)) where
  hasFDerivAt w _ := hasFDerivAt_saddle w
  antitoneOn r hr r' _ hrr' := mul_le_mul_of_nonneg_left
    (sub_le_sub_left (tanh_sq_le_tanh_sq_of_abs_le ((abs_of_pos hr).trans_le hrr')) 1) hb.le
  nonneg r _ := mul_nonneg hb.le (sub_nonneg.2 (Real.tanh_sq_lt_one r).le)
  integrableAtFilter := ⟨Ioo 0 1, Ioo_mem_nhdsGT one_pos,
    ((continuous_const.mul (continuous_const.sub (continuous_tanh.pow 2))).integrableOn_Icc
      ).mono_set Ioo_subset_Icc_self⟩
  exists_pos := ⟨1, one_pos, mul_pos hb (sub_pos.2 (Real.tanh_sq_lt_one 1))⟩
  logNorm_le w _ := by
    -- `vᵀ DF v = -b (sech² x v₀² + sech² y v₁²) ≤ -b sech² ‖(x, y)‖₂ ‖v‖²`, as `|x|, |y| ≤ ‖w‖`
    change (lpNorm ℝ 2).logNorm _ ≤ _
    rw [Matrix.logNorm_euclidean_le_iff]
    intro v
    rw [sub_zero]
    have h0 := tanh_sq_le_tanh_sq_of_abs_le (abs_vec_le_norm w 0)
    have h1 := tanh_sq_le_tanh_sq_of_abs_le (abs_vec_le_norm w 1)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [mul_nonneg hb.le (mul_nonneg (sub_nonneg.2 h0) (sq_nonneg (v 0))),
      mul_nonneg hb.le (mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (v 1)))]

-- The origin is the unique equilibrium of the saddle flow `ż = (-b tanh x - κ y, κ x - b tanh y)`,
-- `b > 0`: at a zero of the field `0 = zᵀ F(z) = -b (x tanh x + y tanh y)`, and `s tanh s > 0`
-- for `s ≠ 0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.27.
example (hb : 0 < b)
    (hF : ∀ t z, (s.F t z ()).vec =
      ![-b * Real.tanh (z.vec 0) - κ * z.vec 1, κ * z.vec 0 - b * Real.tanh (z.vec 1)]) :
    ∀ t z, s.F t z () = 0 ↔ z = 0 := by
  intro t w
  constructor
  · intro h
    have hv := hF t w
    rw [h, WithVectorNorm.vec_zero] at hv
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    -- `0 = zᵀ F(z) = -b (x tanh x + y tanh y)`
    have hsum : b * (w.vec 0 * Real.tanh (w.vec 0) + w.vec 1 * Real.tanh (w.vec 1)) = 0 := by
      linear_combination (w.vec 0) * h0 + (w.vec 1) * h1
    have hsum' := (mul_eq_zero.1 hsum).resolve_left hb.ne'
    refine WithVectorNorm.ext (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) <;>
      rw [WithVectorNorm.vec_zero, Pi.zero_apply]
    · by_contra hne
      linarith [mul_tanh_pos hne, mul_tanh_nonneg (w.vec 1)]
    · by_contra hne
      linarith [mul_tanh_pos hne, mul_tanh_nonneg (w.vec 0)]
  · rintro rfl
    refine WithVectorNorm.ext ?_
    rw [hF]
    ext i
    fin_cases i <;> simp [Real.tanh_zero]

-- The Jacobian of the field at the origin, `[[-b, -κ], [κ, -b]]` (`hasJacobianAt_descentAscent`
-- at `a = 0`, with `tanh 0 = 0`), has eigenvalues `-b ± iκ`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.27.
example : spectrum ℂ (!![-b, -κ; κ, -b] : Matrix (Fin 2) (Fin 2) ℝ).complexify =
    {-b + κ * Complex.I, -b - κ * Complex.I} := by
  ext μ
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Matrix.det_fin_two, mem_insert_iff, mem_singleton_iff]
  -- `det (μ I - A) = (μ + b)² + κ² = (μ - (-b + iκ)) (μ - (-b - iκ))`
  simp only [Algebra.algebraMap_eq_smul_one, Fin.isValue, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.complexify_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Complex.ofReal_neg,
    sub_neg_eq_add, Matrix.cons_val_one, ne_eq, zero_ne_one, not_false_eq_true,
    Matrix.one_apply_ne, mul_zero, zero_add, one_ne_zero, zero_sub, mul_neg]
  rw [show (μ + b) * (μ + b) + κ * κ =
      (μ - (-b + κ * Complex.I)) * (μ - (-b - κ * Complex.I)) by
    linear_combination (κ : ℂ) ^ 2 * Complex.I_sq, mul_eq_zero, sub_eq_zero, sub_eq_zero]

-- For `b > 0` the origin is locally exponentially stable: on the closed unit ball the field is
-- strongly infinitesimally contracting with rate `b sech² 1`, and the ball is forward invariant
-- because the distance to the origin never increases.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.27.
example (hb : 0 < b)
    (hF : ∀ t z, (s.F t z ()).vec =
      ![-b * Real.tanh (z.vec 0) - κ * z.vec 1, κ * z.vec 0 - b * Real.tanh (z.vec 1)]) :
    s.LocallyExponentiallyStable 0 := by
  exact locallyExponentiallyStable_saddle hb hF

-- The flow is nonexpansive, `osL₂(F) = 0` (the descent–ascent bound at `a = 0`), so local
-- asymptotic stability of the origin spreads to global asymptotic stability, by the
-- local-to-global stability theorem for nonexpansive systems; solutions are forward complete
-- since every closed ball about the origin is compact and forward invariant.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.27.
example (hb : 0 < b)
    (hF : ∀ t z, (s.F t z ()).vec =
      ![-b * Real.tanh (z.vec 0) - κ * z.vec 1, κ * z.vec 0 - b * Real.tanh (z.vec 1)]) :
    s.GloballyAsymptoticallyStable 0 := by
  have hfc := isForwardComplete_saddle hb.le hF
  exact ContinuousSystem.globallyAsymptoticallyStableOn_of_locallyAsymptoticallyStableOn
    (F_eq_saddle hF) (oneSidedLipschitz_saddle_nonpos hb.le hF)
    convex_univ (fun _ _ _ _ _ _ _ => mem_univ _) (hfc 0) (mem_univ 0)
    (WithVectorNorm.ext (by simp))
    ((locallyExponentiallyStable_saddle hb hF).locallyAsymptoticallyStable hfc)

-- On the closed Euclidean ball of radius `δ` the flow is strongly infinitesimally contracting
-- with rate `c_δ = b sech² δ = b (1 - tanh² δ)`: `μ₂(DF(x, y)) = -b min {sech² x, sech² y}`, and
-- `|x|, |y| ≤ δ` on the ball.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.27.
example (hb : 0 ≤ b)
    (hF : ∀ t z, (s.F t z ()).vec =
      ![-b * Real.tanh (z.vec 0) - κ * z.vec 1, κ * z.vec 0 - b * Real.tanh (z.vec 1)]) :
    s.IsInfinitesimallyContractingOn (fun _ => ()) (closedBall 0 δ)
      (b * (1 - Real.tanh δ ^ 2)) := by
  exact isInfinitesimallyContractingOn_closedBall_saddle hb hF

-- The ball is forward invariant, so trajectories starting in it satisfy the local exponential
-- estimate without overshoot, `‖z(t)‖₂ ≤ e^{-c_δ t} ‖z(0)‖₂`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.27.
example (hb : 0 ≤ b)
    (hF : ∀ t z, (s.F t z ()).vec =
      ![-b * Real.tanh (z.vec 0) - κ * z.vec 1, κ * z.vec 0 - b * Real.tanh (z.vec 1)]) :
    ∀ y : ℝ → WithVectorNorm (lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ)),
      s.IsTrajectoryOn (fun _ => ()) y (Ici 0) → ‖y 0‖ ≤ δ →
      ∀ t ∈ Ici (0 : ℝ), ‖y t‖ ≤ Real.exp (-(b * (1 - Real.tanh δ ^ 2)) * t) * ‖y 0‖ := by
  exact norm_le_exp_mul_saddle hb hF

-- Every trajectory satisfies the global linear–exponential estimate
-- `‖z(t)‖₂ ≤ led(t; ‖z(0)‖₂, δ, c_δ)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.27.
example (hb : 0 < b)
    (hδ : 0 < δ)
    (hF : ∀ t z, (s.F t z ()).vec =
      ![-b * Real.tanh (z.vec 0) - κ * z.vec 1, κ * z.vec 0 - b * Real.tanh (z.vec 1)])
    (hz : s.IsTrajectoryOn (fun _ => ()) z (Ici 0)) :
    ∀ t ∈ Ici (0 : ℝ), ‖z t‖ ≤ linearExponentialDecay t ‖z 0‖ δ (b * (1 - Real.tanh δ ^ 2)) := by
  -- a nonexpansive system with a local exponential estimate on the ball of radius `δ` satisfies
  -- the linear–exponential estimate
  simpa using
    ContinuousSystem.IsTrajectoryOn.norm_sub_le_linearExponentialDecay_of_norm_sub_le_exp_mul
    (F_eq_saddle hF) (oneSidedLipschitz_saddle_nonpos hb.le hF) convex_univ
    (fun _ _ _ _ _ _ _ => mem_univ _) (isForwardComplete_saddle hb.le hF 0) (mem_univ 0)
    (mul_pos hb (sub_pos.2 (Real.tanh_sq_lt_one δ))) hδ
    (fun y hy _ hy₀ => by simpa using norm_le_exp_mul_saddle hb.le hF y hy (by simpa using hy₀))
    hz (mem_univ _)

-- `g(r) = b sech² r = b (1 - tanh² r)` is a radial profile for the field at the origin in the
-- Euclidean norm: `μ₂(DF(x, y)) = -b min {sech² x, sech² y} ≤ -b sech² ‖(x, y)‖₂`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.27.
example (hb : 0 < b) :
    ∃ DF, IsRadialProfile
      (fun z : WithVectorNorm (lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ)) => WithVectorNorm.of _
        ![-b * Real.tanh (z.vec 0) - κ * z.vec 1, κ * z.vec 0 - b * Real.tanh (z.vec 1)])
      DF 0 (fun r => b * (1 - Real.tanh r ^ 2)) := by
  exact ⟨_, isRadialProfile_saddle hb⟩

-- With this profile `G(δ)/δ = b tanh(δ)/δ`, and the linear–exponential estimate of a radial
-- profile holds with this rate: `‖z(t)‖₂ ≤ led(t; ‖z(0)‖₂, δ, b tanh(δ)/δ)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.27.
example (hb : 0 < b)
    (hδ : 0 < δ)
    (hF : ∀ t z, (s.F t z ()).vec =
      ![-b * Real.tanh (z.vec 0) - κ * z.vec 1, κ * z.vec 0 - b * Real.tanh (z.vec 1)])
    (hz : s.IsTrajectoryOn (fun _ => ()) z (Ici 0)) :
    ∀ t ∈ Ici (0 : ℝ), ‖z t‖ ≤ linearExponentialDecay t ‖z 0‖ δ (b * Real.tanh δ / δ) := by
  -- `G(δ) = ∫₀^δ b sech² r dr = b tanh δ`
  have hG : ∫ r in (0 : ℝ)..δ, b * (1 - Real.tanh r ^ 2) = b * Real.tanh δ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => (Real.hasDerivAt_tanh r).const_mul b)
      ((continuous_const.mul (continuous_const.sub (continuous_tanh.pow 2))).intervalIntegrable
        _ _),
      Real.tanh_zero, mul_zero, sub_zero]
  have := ContinuousSystem.IsTrajectoryOn.norm_sub_le_linearExponentialDecay_of_isRadialProfile
    (F_eq_saddle hF) (hasFDerivAt_saddle 0).continuousAt (WithVectorNorm.ext (by simp))
    (isRadialProfile_saddle hb) hδ hz
  simpa [hG] using this

-- The rate `b tanh(δ)/δ` exceeds `c_δ = b sech² δ` for every `δ > 0`: `tanh δ / δ > sech² δ`,
-- that is, `sinh 2δ > 2δ`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.27.
example (hb : 0 < b) (hδ : 0 < δ) : b * (1 - Real.tanh δ ^ 2) < b * Real.tanh δ / δ := by
  have hc := cosh_pos δ
  rw [lt_div_iff₀ hδ, tanh_eq_sinh_div_cosh,
    show 1 - (sinh δ / cosh δ) ^ 2 = 1 / cosh δ ^ 2 by
      field_simp
      linarith [cosh_sq_sub_sinh_sq δ]]
  calc b * (1 / cosh δ ^ 2) * δ = b * δ / cosh δ ^ 2 := by ring
    _ < b * (sinh δ * cosh δ) / cosh δ ^ 2 := by
      gcongr
      exact (self_lt_sinh_iff.2 hδ).trans_le
        (le_mul_of_one_le_right (sinh_pos_iff.2 hδ).le (one_le_cosh δ))
    _ = b * (sinh δ / cosh δ) := by field_simp

-- At `b = 0` the flow is the rotation `ż = (-κ y, κ x)` (the harmonic oscillator for `κ = -1`):
-- every trajectory is periodic, with period `2π/|κ|`, and keeps its Euclidean norm.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.27.
example (hF : ∀ t z, (s.F t z ()).vec = ![-κ * z.vec 1, κ * z.vec 0])
    (hz : s.IsTrajectoryOn (fun _ => ()) z (Ici t₀)) :
    ∀ t ∈ Ici t₀, z (t + 2 * π / |κ|) = z t ∧ ‖z t‖ = ‖z t₀‖ := by
  -- the field is the linear map `[[0, -κ], [κ, 0]]`
  set L := (lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ)).toContinuousLinearMap !![0, -κ; κ, 0]
  have hv : s.vectorField (fun _ => ()) = fun _ => ⇑L := funext fun t => funext fun w =>
    WithVectorNorm.ext (by
      rw [ContinuousSystem.vectorField_apply, hF, VectorNorm.toContinuousLinearMap_apply]
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  -- the rotation `φ(t) = cos (κ (t - t₀)) p + sin (κ (t - t₀)) q`, with `p = z(t₀)` and `q` the
  -- quarter turn of `p`, is a solution: `L p = κ q` and `L q = -κ p`
  set p := z t₀
  set q := WithVectorNorm.of (lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ)) ![-p.vec 1, p.vec 0]
  have hLp : L p = κ • q := WithVectorNorm.ext (by
    ext i
    fin_cases i <;> simp [L, q, dotProduct, Fin.sum_univ_two])
  have hLq : L q = -κ • p := WithVectorNorm.ext (by
    ext i
    fin_cases i <;> simp [L, q, mul_comm])
  have hrot : ∀ t ∈ Ici t₀,
      z t = Real.cos (κ * (t - t₀)) • p + Real.sin (κ * (t - t₀)) • q := by
    intro t ht
    have hφ : s.IsTrajectoryOn (fun _ => ())
        (fun t => Real.cos (κ * (t - t₀)) • p + Real.sin (κ * (t - t₀)) • q) (Icc t₀ t) := by
      rw [ContinuousSystem.isTrajectoryOn_iff_isIntegralCurveOn_of_continuous
        (by rw [hv]; exact L.continuous.comp continuous_snd) ordConnected_Icc]
      intro τ _
      have hθ : HasDerivAt (fun τ => κ * (τ - t₀)) κ τ := by
        simpa using ((hasDerivAt_id τ).sub_const t₀).const_mul κ
      refine ((hθ.cos.smul_const p).add (hθ.sin.smul_const q)).hasDerivWithinAt.congr_deriv ?_
      rw [hv]
      simp only [map_add, map_smul, hLp, hLq, smul_smul]
      module
    -- the field is linear, hence Lipschitz, and solutions are unique
    exact (ContinuousSystem.hasUniqueSolutions_of_lipschitz
      (fun _ => by rw [hv]; exact L.lipschitzWith) t₀ t z _ (hz.mono Icc_subset_Ici_self) hφ
      (mapsTo_univ _ _) (mapsTo_univ _ _) (by simp [p])) ⟨ht, le_rfl⟩
  intro t ht
  have ht' : t + 2 * π / |κ| ∈ Ici t₀ :=
    le_add_of_le_of_nonneg ht (div_nonneg (by positivity) (abs_nonneg κ))
  refine ⟨?_, ?_⟩
  · -- `κ (2π/|κ|) = ±2π`
    rcases eq_or_ne κ 0 with rfl | hκ
    · simp
    rw [hrot _ ht', hrot t ht]
    rcases hκ.lt_or_gt with hκ | hκ
    · rw [abs_of_neg hκ, show κ * (t + 2 * π / -κ - t₀) = κ * (t - t₀) - 2 * π by
        field_simp; ring, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
    · rw [abs_of_pos hκ, show κ * (t + 2 * π / κ - t₀) = κ * (t - t₀) + 2 * π by
        field_simp; ring, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · -- the rotation keeps the Euclidean norm
    rw [hrot t ht, WithVectorNorm.norm_def, WithVectorNorm.norm_def, lpNorm_two_apply,
      lpNorm_two_apply]
    congr 1
    simp only [Fin.sum_univ_two, Fin.isValue, Real.norm_eq_abs, sq_abs, WithVectorNorm.vec_add,
      WithVectorNorm.vec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, q,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (p.vec 0 ^ 2 + p.vec 1 ^ 2) * Real.sin_sq_add_cos_sq (κ * (t - t₀))

end CriticalSaddle

/-! ## The critical two-neuron Hopfield network -/

section CriticalHopfield

open Filter Topology Asymptotics VectorNorm

variable {Y : Type*}
  {s : ContinuousSystem (WithVectorNorm (lpNorm ℝ ⊤ : VectorNorm ℝ (Fin 2 → ℝ))) Unit Y}
  {x : ℝ → WithVectorNorm (lpNorm ℝ ⊤ : VectorNorm ℝ (Fin 2 → ℝ))} {t₀ : ℝ}

/-- The critical two-neuron Hopfield field, coordinatewise. -/
private lemma twoNeuronHopfield_one_one_tanh (z : Fin 2 → ℝ) :
    twoNeuronHopfield 1 1 Real.tanh z 0 = ![-z 0 + Real.tanh (z 1), -z 1 + Real.tanh (z 0)] := by
  ext i
  fin_cases i <;> simp [twoNeuronHopfield, dotProduct, Fin.sum_univ_two, Matrix.vecHead,
    Matrix.vecTail]

/-- The exact one-sided Lipschitz constant of the critical Hopfield field in the ℓ∞ norm is `0`,
for every regular pairing: the two-neuron Hopfield bound in the diagonally weighted ℓ∞ norm at
`η = (1, 1)`. -/
private lemma oneSidedLipschitzVec_twoNeuronHopfield_one_one_tanh
    (p : RegularPairing (WithVectorNorm (lpNorm ℝ ⊤ : VectorNorm ℝ (Fin 2 → ℝ)))) :
    p.oneSidedLipschitzVec univ (fun x => twoNeuronHopfield 1 1 Real.tanh x 0) = 0 := by
  -- the ℓ∞ norm is the diagonally weighted one with `η = 1`
  have h1 : ∀ i, (0 : ℝ) < (1 : Fin 2 → ℝ) i := fun _ => one_pos
  have hN : (lpNorm ℝ ⊤ : VectorNorm ℝ (Fin 2 → ℝ)) = weightedLinfty h1 := by
    ext x
    simp [weightedLinfty]
  revert p
  rw [hN]
  intro p
  rw [RegularPairing.oneSidedLipschitzVec_twoNeuronHopfield_tanh one_pos one_pos h1]
  norm_num

-- The critical two-neuron Hopfield network `ẋ₁ = -x₁ + tanh x₂`, `ẋ₂ = -x₂ + tanh x₁` is the
-- two-neuron Hopfield field at `a = b = 1`, `u = 0`.  Its exact one-sided Lipschitz constant in
-- the ℓ∞ norm is `0`, for every regular pairing (the two-neuron Hopfield ℓ∞ bound at `η = (1, 1)`).
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.28.
example (p : RegularPairing (WithVectorNorm (lpNorm ℝ ⊤ : VectorNorm ℝ (Fin 2 → ℝ)))) :
    p.oneSidedLipschitzVec univ (fun x => twoNeuronHopfield 1 1 Real.tanh x 0) = 0 := by
  exact oneSidedLipschitzVec_twoNeuronHopfield_one_one_tanh p

/-- The origin is the only zero of the critical Hopfield field. -/
private lemma twoNeuronHopfield_one_one_tanh_eq_zero_iff (z : Fin 2 → ℝ) :
    twoNeuronHopfield 1 1 Real.tanh z 0 = 0 ↔ z = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h, twoNeuronHopfield_one_one_tanh, Real.tanh_zero]⟩
  rw [twoNeuronHopfield_one_one_tanh] at h
  have h0 : z 0 = Real.tanh (z 1) := by
    have := congrFun h 0
    simp only [Matrix.cons_val_zero, Pi.zero_apply] at this
    linarith
  have h1 : z 1 = Real.tanh (z 0) := by
    have := congrFun h 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply] at this
    linarith
  -- if `z₀ = 0` then `z₁ = tanh 0 = 0`; otherwise `|z₀| = |tanh z₁| ≤ |z₁| = |tanh z₀| < |z₀|`
  by_cases hz : z 0 = 0
  · ext i
    fin_cases i
    · exact hz
    · simp [h1, hz, Real.tanh_zero]
  · have := abs_tanh_lt_abs hz
    have := abs_tanh_le_abs (z 1)
    rw [← h0, ← h1] at *
    linarith

-- The origin is the only equilibrium: if one coordinate of an equilibrium vanishes, so does the
-- other; otherwise `|x₁| = |tanh x₂| < |x₂|` and `|x₂| = |tanh x₁| < |x₁|`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.28.
example (hF : ∀ t z, (s.F t z ()).vec = twoNeuronHopfield 1 1 Real.tanh z.vec 0) :
    ∀ t z, s.F t z () = 0 ↔ z = 0 := by
  intro t z
  rw [WithVectorNorm.ext_iff, hF, WithVectorNorm.ext_iff, WithVectorNorm.vec_zero,
    twoNeuronHopfield_one_one_tanh_eq_zero_iff]

/-- The critical Hopfield field read on `ℝ²` carrying the ℓ∞ norm. -/
private lemma vectorField_criticalHopfield
    (hF : ∀ t z, (s.F t z ()).vec = twoNeuronHopfield 1 1 Real.tanh z.vec 0) (t : ℝ) :
    s.vectorField (fun _ => ()) t = fun w =>
      WithVectorNorm.of (lpNorm ℝ ⊤ : VectorNorm ℝ (Fin 2 → ℝ))
        (twoNeuronHopfield 1 1 Real.tanh w.vec 0) :=
  ContinuousSystem.vectorField_eq_of_timeInvariant (fun t w => WithVectorNorm.ext (hF t w)) t

/-- The critical Hopfield field is `2`-Lipschitz in the ℓ∞ norm, since `tanh` is `1`-Lipschitz. -/
private lemma lipschitzWith_twoNeuronHopfield_one_one_tanh :
    LipschitzWith 2 fun w : WithVectorNorm (lpNorm ℝ ⊤ : VectorNorm ℝ (Fin 2 → ℝ)) =>
      WithVectorNorm.of (lpNorm ℝ ⊤ : VectorNorm ℝ (Fin 2 → ℝ))
        (twoNeuronHopfield 1 1 Real.tanh w.vec 0) := by
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  -- the ℓ∞ norm is the sup norm of `Fin 2 → ℝ`
  have hnorm (z : WithVectorNorm (lpNorm ℝ ⊤ : VectorNorm ℝ (Fin 2 → ℝ))) : ‖z‖ = ‖z.vec‖ := by
    rw [WithVectorNorm.norm_def, lpNorm_apply, PiLp.norm_toLp]
  -- each coordinate `-a + tanh b` moves by at most `|a - c| + |b - d|`
  have hcoord (a b c d : ℝ) :
      |(-a + Real.tanh b) - (-c + Real.tanh d)| ≤ |a - c| + |b - d| := by
    calc |(-a + Real.tanh b) - (-c + Real.tanh d)|
        = |-(a - c) + (Real.tanh b - Real.tanh d)| := by ring_nf
      _ ≤ |a - c| + |Real.tanh b - Real.tanh d| := (abs_add_le _ _).trans_eq (by rw [abs_neg])
      _ ≤ |a - c| + |b - d| := by
          have : |Real.tanh b - Real.tanh d| ≤ |b - d| := by
            simpa [Real.dist_eq] using lipschitzWith_tanh.dist_le_mul b d
          linarith
  have h0 := norm_le_pi_norm (v.vec - w.vec) 0
  have h1 := norm_le_pi_norm (v.vec - w.vec) 1
  rw [dist_eq_norm, dist_eq_norm, hnorm, hnorm, NNReal.coe_ofNat]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  simp only [WithVectorNorm.vec_sub, twoNeuronHopfield_one_one_tanh, Pi.sub_apply,
    Real.norm_eq_abs] at h0 h1 ⊢
  fin_cases i
  · simpa using (hcoord _ _ _ _).trans (by linarith)
  · simpa using (hcoord _ _ _ _).trans (by linarith)

/-- The critical Hopfield field is continuous in time and state. -/
private lemma continuous_vectorField_criticalHopfield
    (hF : ∀ t z, (s.F t z ()).vec = twoNeuronHopfield 1 1 Real.tanh z.vec 0) :
    Continuous (Function.uncurry (s.vectorField fun _ => ())) := by
  rw [show Function.uncurry (s.vectorField fun _ => ()) = _ from
    funext fun p => congrFun (vectorField_criticalHopfield hF p.1) p.2]
  exact lipschitzWith_twoNeuronHopfield_one_one_tanh.continuous.comp continuous_snd

/-- The critical Hopfield network is forward complete: its field is globally Lipschitz. -/
private lemma isForwardComplete_criticalHopfield
    (hF : ∀ t z, (s.F t z ()).vec = twoNeuronHopfield 1 1 Real.tanh z.vec 0) :
    s.IsForwardComplete (fun _ => ()) :=
  ContinuousSystem.isForwardComplete_of_lipschitz (K := 2)
    (continuous_vectorField_criticalHopfield hF) fun t => by
      rw [vectorField_criticalHopfield hF]
      exact lipschitzWith_twoNeuronHopfield_one_one_tanh

/-- Every trajectory of the critical Hopfield network converges to the origin. -/
private lemma tendsto_zero_criticalHopfield
    (hF : ∀ t z, (s.F t z ()).vec = twoNeuronHopfield 1 1 Real.tanh z.vec 0)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici t₀)) :
    Tendsto x atTop (𝓝 0) := by
  -- the ℓ∞ norm is polyhedral
  have hN : (lpNorm ℝ ⊤ : VectorNorm ℝ (Fin 2 → ℝ)).IsPolyhedral := by
    have := isPolyhedral_comap_lpNorm_top (W := (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (by rw [Matrix.mulVecLin_one]; exact Function.injective_id)
    simp only [Matrix.mulVecLin_one] at this
    rwa [VectorNorm.comap_id] at this
  -- the field is real analytic, since `tanh = sinh / cosh` is
  have htanh (y : ℝ) : AnalyticAt ℝ Real.tanh y := by
    rw [show Real.tanh = fun y => Real.sinh y / Real.cosh y from
      funext Real.tanh_eq_sinh_div_cosh]
    exact Real.analyticAt_sinh.div Real.analyticAt_cosh (Real.cosh_pos y).ne'
  have hFC : AnalyticOnNhd ℝ (fun w : WithVectorNorm (lpNorm ℝ ⊤ : VectorNorm ℝ (Fin 2 → ℝ)) =>
      WithVectorNorm.of (lpNorm ℝ ⊤ : VectorNorm ℝ (Fin 2 → ℝ))
        (twoNeuronHopfield 1 1 Real.tanh w.vec 0)) univ := fun w _ => by
    set e := WithVectorNorm.continuousLinearEquiv (lpNorm ℝ ⊤ : VectorNorm ℝ (Fin 2 → ℝ))
    have hp (j : Fin 2) : AnalyticAt ℝ (fun z : Fin 2 → ℝ => z j) w.vec :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).analyticAt _
    have hf : AnalyticAt ℝ (fun z : Fin 2 → ℝ => twoNeuronHopfield 1 1 Real.tanh z 0) w.vec := by
      simp only [twoNeuronHopfield_one_one_tanh]
      rw [analyticAt_pi_iff]
      intro i
      fin_cases i
      · exact (hp 0).neg.add ((htanh _).comp (hp 1))
      · exact (hp 1).neg.add ((htanh _).comp (hp 0))
    exact (e.analyticAt _).comp (hf.comp (e.symm.analyticAt w))
  -- `osL(F) = 0` for the pairing of the norm
  have hosL := oneSidedLipschitzVec_twoNeuronHopfield_one_one_tanh (RegularPairing.ofNorm _)
  rw [RegularPairing.oneSidedLipschitzVec, image_withVectorNorm_of_univ,
    RegularPairing.ofNorm_oneSidedLipschitz] at hosL
  obtain ⟨xinf, ⟨-, hxinf⟩, hlim⟩ := hx.exists_tendsto_equilibrium_of_isPolyhedral (C := univ) hN
    (fun t w => WithVectorNorm.ext (hF t w)) hFC hosL.le isClosed_univ
    (fun _ _ _ _ _ _ _ => mem_univ _) (isForwardComplete_criticalHopfield hF 0)
    ⟨0, mem_univ _, WithVectorNorm.ext (by simp [Real.tanh_zero])⟩
    (mem_univ _)
  -- the origin is the only equilibrium
  have : xinf = 0 := WithVectorNorm.ext ((twoNeuronHopfield_one_one_tanh_eq_zero_iff _).1
    (congrArg WithVectorNorm.vec hxinf))
  rwa [this] at hlim

-- The field is real analytic and the ℓ∞ norm is polyhedral, so every trajectory converges to the
-- origin (the analytic–polyhedral convergence theorem).
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.28.
example (hF : ∀ t z, (s.F t z ()).vec = twoNeuronHopfield 1 1 Real.tanh z.vec 0)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici t₀)) :
    Tendsto x atTop (𝓝 0) := by
  exact tendsto_zero_criticalHopfield hF hx

/-- The diagonal `x₁ = x₂` is forward invariant: the swap of the coordinates maps solutions to
solutions, and solutions are unique since the field is globally Lipschitz. -/
private lemma isForwardInvariant_diagonal_criticalHopfield
    (hF : ∀ t z, (s.F t z ()).vec = twoNeuronHopfield 1 1 Real.tanh z.vec 0) :
    s.IsForwardInvariant (fun _ => ()) {z | z.vec 0 = z.vec 1} := by
  intro t₀ t₁ x hx hx₀ t ht
  have hv := vectorField_criticalHopfield hF
  -- the swap `P(z₁, z₂) = (z₂, z₁)` commutes with the field
  set P := (lpNorm ℝ ⊤ : VectorNorm ℝ (Fin 2 → ℝ)).toContinuousLinearMap !![0, 1; 1, 0]
  have hP (w : WithVectorNorm (lpNorm ℝ ⊤ : VectorNorm ℝ (Fin 2 → ℝ))) :
      (P w).vec = ![w.vec 1, w.vec 0] := by
    ext i
    fin_cases i <;> simp [P, dotProduct, Fin.sum_univ_two]
  have hPF (τ : ℝ) (w : WithVectorNorm (lpNorm ℝ ⊤ : VectorNorm ℝ (Fin 2 → ℝ))) :
      P (s.vectorField (fun _ => ()) τ w) = s.vectorField (fun _ => ()) τ (P w) := by
    rw [hv]
    refine WithVectorNorm.ext ?_
    rw [hP]
    ext i
    fin_cases i <;> simp [twoNeuronHopfield_one_one_tanh, hP]
  have hy : s.IsTrajectoryOn (fun _ => ()) (fun τ => P (x τ)) (Icc t₀ t₁) := by
    rw [ContinuousSystem.isTrajectoryOn_iff_isIntegralCurveOn_of_continuous
      (continuous_vectorField_criticalHopfield hF) ordConnected_Icc]
      at hx ⊢
    intro τ hτ
    exact (P.hasFDerivAt.comp_hasDerivWithinAt τ (hx τ hτ)).congr_deriv (hPF τ (x τ))
  -- the swapped solution starts at `P x(t₀) = x(t₀)`, so it is `x`
  have hxt := ContinuousSystem.hasUniqueSolutions_of_lipschitz
    (fun τ => by rw [hv]; exact lipschitzWith_twoNeuronHopfield_one_one_tanh) t₀ t₁ _ x hy hx
    (mapsTo_univ _ _) (mapsTo_univ _ _)
    (WithVectorNorm.ext (by
      rw [hP]
      ext i
      fin_cases i
      · exact hx₀.symm
      · exact hx₀)) ht
  have := congrArg (fun w => w.vec 0) hxt
  simp only [hP, Matrix.cons_val_zero] at this
  exact this.symm

-- The diagonal `x₁ = x₂` is invariant.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.28.
example (hF : ∀ t z, (s.F t z ()).vec = twoNeuronHopfield 1 1 Real.tanh z.vec 0) :
    s.IsForwardInvariant (fun _ => ()) {z | z.vec 0 = z.vec 1} := by
  exact isForwardInvariant_diagonal_criticalHopfield hF

-- On the diagonal, `s = x₁ = x₂` solves `ṡ = -s + tanh s`, and `-s + tanh s = -s³/3 + O(s⁵)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.28.
example : (fun s : ℝ => -s + Real.tanh s + s ^ 3 / 3) =O[𝓝 0] fun s => s ^ 5 := by
  -- `|-s + tanh s + s³/3| ≤ 2 |s|⁵`
  exact IsBigO.of_bound 2 (Eventually.of_forall fun s => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow,
      show -s + Real.tanh s + s ^ 3 / 3 = Real.tanh s - (s - s ^ 3 / 3) by ring]
    exact tanh_bound s)

-- Nonzero diagonal trajectories decay algebraically: `|s(t)| ∼ √(3/(2t))` as `t → ∞`, with
-- `s = x₁ = x₂`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.28.
example (hF : ∀ t z, (s.F t z ()).vec = twoNeuronHopfield 1 1 Real.tanh z.vec 0)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici t₀))
    (hdiag : (x t₀).vec 0 = (x t₀).vec 1)
    (hx₀ : x t₀ ≠ 0) :
    (fun t => |(x t).vec 0|) ~[atTop] fun t => √(3 / (2 * t)) := by
  set σ : ℝ → ℝ := fun t => (x t).vec 0 with hσ
  -- `σ = x₁ = x₂` along the trajectory
  have hdiag' (t : ℝ) (ht : t₀ ≤ t) : (x t).vec 1 = σ t :=
    (isForwardInvariant_diagonal_criticalHopfield hF t₀ t x (hx.mono Icc_subset_Ici_self) hdiag
      t ⟨ht, le_rfl⟩).symm
  -- `σ` solves `σ' = -σ + tanh σ`
  set π₀ : WithVectorNorm (lpNorm ℝ ⊤ : VectorNorm ℝ (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).comp
      (WithVectorNorm.continuousLinearEquiv
        (lpNorm ℝ ⊤ : VectorNorm ℝ (Fin 2 → ℝ))).symm.toContinuousLinearMap
  have hσ' (t : ℝ) (ht : t₀ < t) : HasDerivAt σ (-σ t + Real.tanh (σ t)) t := by
    have h := (ContinuousSystem.isTrajectoryOn_iff_isIntegralCurveOn_of_continuous
      (continuous_vectorField_criticalHopfield hF) ordConnected_Ici).1 hx t ht.le
    refine ((π₀.hasFDerivAt.comp_hasDerivWithinAt t h).hasDerivAt
      (Ici_mem_nhds ht)).congr_deriv ?_
    rw [vectorField_criticalHopfield hF]
    change (twoNeuronHopfield 1 1 Real.tanh (x t).vec 0) 0 = _
    simp [twoNeuronHopfield_one_one_tanh, hdiag' t ht.le, σ]
  -- `σ` never vanishes: `σ(t₀) ≠ 0`, and `σ² e^{2t}` is nondecreasing, with derivative
  -- `2 e^{2t} σ tanh σ ≥ 0`
  have hσ₀ : σ t₀ ≠ 0 := fun h => hx₀ (WithVectorNorm.ext (by
    ext i
    fin_cases i
    · exact h
    · simpa [h, σ] using hdiag.symm))
  have hne (t : ℝ) (ht : t₀ ≤ t) : σ t ≠ 0 := by
    have hmono : MonotoneOn (fun t => σ t ^ 2 * Real.exp (2 * t)) (Ici t₀) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t₀)
        (f' := fun τ => 2 * Real.exp (2 * τ) * (σ τ * Real.tanh (σ τ))) ?_ (fun τ hτ => ?_)
        (fun τ _ => mul_nonneg (by positivity) (mul_tanh_nonneg _))
      · exact ((π₀.continuous.comp_continuousOn (hx.continuousOn ordConnected_Ici)).pow 2).mul
          (by fun_prop)
      · rw [interior_Ici] at hτ
        exact (((hσ' τ hτ).pow 2).mul ((hasDerivAt_id' τ).const_mul 2).exp).hasDerivWithinAt
          |>.congr_deriv (by simp only [Pi.pow_apply]; push_cast; ring)
    intro h0
    have h := hmono (mem_Ici.2 le_rfl) ht ht
    dsimp only at h
    rw [h0, zero_pow two_ne_zero, zero_mul] at h
    linarith [show 0 < σ t₀ ^ 2 * Real.exp (2 * t₀) by positivity]
  -- `σ → 0` (every trajectory converges to the origin), through nonzero values
  have hlim : Tendsto σ atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (π₀.continuous.tendsto 0).comp (tendsto_zero_criticalHopfield hF hx)
      rwa [map_zero] at this
    · filter_upwards [eventually_ge_atTop t₀] with t ht using hne t ht
  -- `φ(r) = 2 (r - tanh r) / r³ → 2/3`, since `|φ(r) - 2/3| = 2 |tanh r - (r - r³/3)| / |r|³`
  -- is at most `4 r²`
  have hφ : Tendsto (fun r : ℝ => 2 * (r - Real.tanh r) / r ^ 3) (𝓝[≠] 0) (𝓝 (2 / 3)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun r => norm_nonneg _) ?_
      (tendsto_nhdsWithin_of_tendsto_nhds (by
        simpa using ((continuous_const.mul (continuous_pow 2)).tendsto (0 : ℝ) :
          Tendsto (fun r : ℝ => 4 * r ^ 2) _ _)))
    filter_upwards [self_mem_nhdsWithin] with r (hr : r ≠ 0)
    have h5 := tanh_bound r
    rw [Real.norm_eq_abs, show 2 * (r - Real.tanh r) / r ^ 3 - 2 / 3 =
        -2 * (Real.tanh r - (r - r ^ 3 / 3)) / r ^ 3 by field_simp; ring, abs_div, abs_mul,
      abs_pow, div_le_iff₀ (by positivity)]
    calc |(-2 : ℝ)| * |Real.tanh r - (r - r ^ 3 / 3)| ≤ 2 * (2 * |r| ^ 5) := by
          rw [abs_neg, abs_two]
          gcongr
      _ = 4 * r ^ 2 * |r| ^ 3 := by
          rw [← sq_abs r]
          ring
  -- `u = σ⁻²` has derivative `φ(σ) → 2/3`, so `u(t) / t → 2/3`
  have hratio := tendsto_div_of_tendsto_deriv (u := fun t => (σ t ^ 2)⁻¹)
    (u' := fun t => 2 * (σ t - Real.tanh (σ t)) / σ t ^ 3) (a := t₀)
    (fun t ht => ((hσ' t ht).pow 2).inv (pow_ne_zero 2 (hne t (le_of_lt ht))) |>.congr_deriv (by
      simp only [Pi.pow_apply]
      field_simp [hne t (le_of_lt ht)]
      ring)) (hφ.comp hlim)
  -- `|σ(t)| / √(3/(2t)) = √((2/3) / (u(t) / t)) → 1`
  refine isEquivalent_of_tendsto_one ?_
  have hsqrt : Tendsto (fun t => √((2 / 3) / ((σ t ^ 2)⁻¹ / t))) atTop (𝓝 1) := by
    have := ((tendsto_const_nhds (x := (2 / 3 : ℝ))).div hratio (by norm_num)).sqrt
    rwa [div_self (by norm_num), Real.sqrt_one] at this
  refine hsqrt.congr' ?_
  filter_upwards [eventually_gt_atTop (max t₀ 0)] with t ht
  have hσt := hne t ((le_max_left _ _).trans ht.le)
  have ht0 : 0 < t := (le_max_right _ _).trans_lt ht
  simp only [Pi.div_apply]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_div (sq_nonneg _)]
  congr 1
  field_simp
  rfl

end CriticalHopfield

/-! ## Finite-time arrival -/

section FiniteTimeArrival

open Filter Topology

variable {Y : Type*}

/-- For `p > 0`, `x ↦ -sign(x) |x|ᵖ` is strictly decreasing. -/
private lemma strictAnti_neg_sign_mul_rpow {p : ℝ} (hp : 0 < p) :
    StrictAnti fun x : ℝ => -Real.sign x * |x| ^ p := by
  intro x y hxy
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy <;>
    simp only [Real.sign_of_neg, Real.sign_of_pos, Real.sign_zero, abs_of_neg, abs_of_pos,
      abs_zero, Real.zero_rpow hp.ne', *] <;> norm_num
  all_goals first
    | linarith
    | exact rpow_lt_rpow (by linarith) (by linarith) hp
    | exact rpow_pos_of_pos (by linarith) p
    | linarith [rpow_pos_of_pos (neg_pos.2 hx) p, rpow_pos_of_pos hy p]

/-- A scalar system whose field is strictly decreasing is strictly infinitesimally contracting:
`(F(x) - F(y)) (x - y) < 0` for `x ≠ y`. -/
private lemma isStrictlyInfinitesimallyContractingOn_of_strictAnti {s : ContinuousSystem ℝ Unit Y}
    {F : ℝ → ℝ} (hF : ∀ t x, s.F t x () = F x) (hanti : StrictAnti F) :
    s.IsStrictlyInfinitesimallyContractingOn (fun _ => ()) univ := by
  refine ⟨fun x hx => DifferentiableAt.norm ℝ differentiableAt_id hx,
    fun t x _ y _ hxy => ?_⟩
  simp only [ContinuousSystem.vectorField_apply, hF]
  rw [RegularPairing.normPairing_eq_inner, Real.inner_apply]
  rcases hxy.lt_or_gt with h | h
  · exact mul_neg_of_pos_of_neg (sub_pos.2 (hanti h)) (sub_neg.2 h)
  · exact mul_neg_of_neg_of_pos (sub_neg.2 (hanti h)) (sub_pos.2 h)

/-- For `p < 1`, `∫ₐᵇ ds / sᵖ = (b^{1 - p} - a^{1 - p}) / (1 - p)` for `a, b ≥ 0`. -/
private lemma integral_inv_rpow {p a b : ℝ} (hp : p < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ s in a..b, (s ^ p)⁻¹ = (b ^ (1 - p) - a ^ (1 - p)) / (1 - p) := by
  rw [intervalIntegral.integral_congr (g := fun s => s ^ (-p)) fun s hs =>
    (rpow_neg ((le_min ha hb).trans hs.1) p).symm, integral_rpow (Or.inl (by linarith)),
    neg_add_eq_sub]

/-- For `p ∈ (0, 1)`, the comparison flow of `G(r) = rᵖ` from `r₀ > 0` is
`ρ(t) = (max {r₀^{1 - p} - (1 - p) t, 0})^{1 / (1 - p)}` at `t ≥ 0`: `H(u) = t` reads
`u^{1 - p} = r₀^{1 - p} - (1 - p) t`. -/
private lemma comparisonFlow_rpow {p r₀ t : ℝ} (hp : p ∈ Ioo 0 1) (hr₀ : 0 < r₀) (ht : 0 ≤ t) :
    comparisonFlow (fun r => r ^ p) r₀ t =
      max (r₀ ^ (1 - p) - (1 - p) * t) 0 ^ (1 / (1 - p)) := by
  have h1p : 0 < 1 - p := by linarith [hp.2]
  -- `u ∈ (0, r₀]` has `H(u) = t` exactly when `u^{1 - p} = r₀^{1 - p} - (1 - p) t`
  have hH (u : ℝ) (hu : 0 < u) : ∫ s in u..r₀, (s ^ p)⁻¹ = t ↔
      u ^ (1 - p) = r₀ ^ (1 - p) - (1 - p) * t := by
    rw [integral_inv_rpow hp.2 hu.le hr₀.le, div_eq_iff h1p.ne']
    constructor <;> intro h <;> linarith
  rw [comparisonFlow]
  split_ifs with h
  · obtain ⟨hu, hut⟩ := h.choose_spec
    rw [hH _ hu.1] at hut
    rw [max_eq_left (hut ▸ (rpow_pos_of_pos hu.1 _).le), ← hut, one_div,
      rpow_rpow_inv hu.1.le h1p.ne']
  · -- otherwise `r₀^{1 - p} - (1 - p) t ≤ 0`, else its `(1 - p)`-th root is such a `u`
    have hle : r₀ ^ (1 - p) - (1 - p) * t ≤ 0 := by
      by_contra! hpos
      have hu : 0 < (r₀ ^ (1 - p) - (1 - p) * t) ^ (1 - p)⁻¹ := rpow_pos_of_pos hpos _
      have huX := rpow_inv_rpow hpos.le h1p.ne'
      refine h ⟨_, ⟨hu, ?_⟩, (hH _ hu).2 huX⟩
      rw [← rpow_le_rpow_iff hu.le hr₀.le h1p, huX]
      linarith [mul_nonneg h1p.le ht]
    rw [max_eq_right hle, zero_rpow (one_div_pos.2 h1p).ne']

/-- Along `ẋ = -sign(x) G(|x|)`, with unique solutions, `|x(t)| = ρ(t)`, the comparison flow of
`G` from `|x(0)|`: the trajectory is `sign(x(0)) ρ`. -/
private lemma abs_eq_comparisonFlow_of_hasUniqueSolutionsOn {s : ContinuousSystem ℝ Unit Y}
    {G : ℝ → ℝ} (hGc : ContinuousOn G (Ici 0)) (hG₀ : G 0 = 0) (hG : ∀ r > 0, 0 < G r)
    (hF : ∀ t x, s.F t x () = -Real.sign x * G |x|)
    (huniq : s.HasUniqueSolutionsOn (fun _ => ()) univ)
    {x : ℝ → ℝ} {t₁ : ℝ} (hx : s.IsTrajectoryOn (fun _ => ()) x (Icc 0 t₁)) :
    ∀ t ∈ Icc 0 t₁, |x t| = comparisonFlow G |x 0| t := by
  intro t ht
  have hGc' : ContinuousOn G (Ioi 0) := hGc.mono Ioi_subset_Ici_self
  -- `x = sign(x(0)) ρ`, both being trajectories from `x(0) = sign(x(0)) |x(0)|`
  have h₀ : x 0 = Real.sign (x 0) * comparisonFlow G |x 0| 0 := by
    rw [comparisonFlow_zero hGc' hG (abs_nonneg _)]
    rcases lt_trichotomy (x 0) 0 with h | h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]
      ring
    · simp [h]
    · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]
  rw [huniq 0 t₁ _ _ hx ((ContinuousSystem.isTrajectoryOn_sign_mul_comparisonFlow hGc hG₀ hG hF
    (x 0)).mono Icc_subset_Ici_self) (mapsTo_univ _ _) (mapsTo_univ _ _) h₀ ht, abs_mul]
  rcases eq_or_ne (x 0) 0 with h | h
  · -- from `0`, `ρ = 0`: the travel time from `0` is `0`
    rw [h, abs_zero, (comparisonFlow_eq_zero_iff hGc' hG ht.1).2 (by simp [travelTime])]
    simp
  · -- `|sign(x(0))| = 1`, and `ρ ≥ 0`
    rcases Real.sign_apply_eq_of_ne_zero _ h with hs | hs <;>
      simp [hs, abs_of_nonneg comparisonFlow_nonneg]

-- `ẋ = -sign(x) |x|ᵖ`, `p > 0`: the field is strictly decreasing.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.22.
example {p : ℝ} (hp : 0 < p) : StrictAnti fun x : ℝ => -Real.sign x * |x| ^ p := by
  exact strictAnti_neg_sign_mul_rpow hp

-- `ẋ = -sign(x) |x|ᵖ`, `p > 0`, is infinitesimally nonexpansive.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.22.
example {p : ℝ} {s : ContinuousSystem ℝ Unit Y}
    (hp : 0 < p)
    (hF : ∀ t x, s.F t x () = -Real.sign x * |x| ^ p) :
    s.IsInfinitesimallyContractingOn (fun _ => ()) univ 0 := by
  exact (isStrictlyInfinitesimallyContractingOn_of_strictAnti hF
    (strictAnti_neg_sign_mul_rpow hp)).isInfinitesimallyContractingOn

-- For `p ∈ (0, 1)`, `x ↦ -sign(x) |x|ᵖ` is not Lipschitz on any neighborhood of the origin.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.22.
example {p : ℝ} (hp : p ∈ Ioo 0 1) :
    ∀ U ∈ 𝓝 (0 : ℝ), ∀ K, ¬ LipschitzOnWith K (fun x : ℝ => -Real.sign x * |x| ^ p) U := by
  intro U hU K hK
  -- `x^{p - 1} → ∞` as `x → 0⁺`, so some `x > 0` in `U` has `x^{p - 1} > K`
  obtain ⟨x, ⟨hxK, hxU⟩, hx⟩ := (((tendsto_rpow_neg_nhdsGT_zero (y := p - 1)
    (by linarith [hp.2])).eventually_gt_atTop (K : ℝ)).and (nhdsWithin_le_nhds hU)).and
    eventually_mem_nhdsWithin |>.exists
  have h := hK.dist_le_mul x hxU 0 (mem_of_mem_nhds hU)
  have hx' : 0 < x := hx
  simp [Real.sign_of_pos hx', abs_of_pos hx', Real.zero_rpow hp.1.ne',
    abs_of_pos (rpow_pos_of_pos hx' p)] at h
  rw [rpow_sub hx', rpow_one, lt_div_iff₀ hx'] at hxK
  linarith

-- For `p ∈ (0, 1]`, `g(r) = p r^{p - 1}` is a radial profile for `x ↦ -sign(x) |x|ᵖ` at `0`,
-- with derivative `-p |x|^{p - 1}` away from `0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.22.
example {p : ℝ}
    (hp₀ : 0 < p)
    (hp₁ : p ≤ 1) :
    IsRadialProfile (fun x : ℝ => -Real.sign x * |x| ^ p)
      (fun x => (-(p * |x| ^ (p - 1))) • (1 : ℝ →L[ℝ] ℝ)) 0 (fun r => p * r ^ (p - 1)) := by
  refine ⟨fun x hx => ?_, fun r hr r' _ hrr' => ?_, fun r _ => by positivity, ?_,
    ⟨1, one_pos, by simpa using hp₀⟩, fun x _ => ?_⟩
  · -- near `x ≠ 0` the field is `(-x)ᵖ` (for `x < 0`) or `-xᵖ` (for `x > 0`)
    have hd : HasDerivAt (fun x : ℝ => -Real.sign x * |x| ^ p) (-(p * |x| ^ (p - 1))) x := by
      rcases hx.lt_or_gt with hx | hx
      · refine (((hasDerivAt_rpow_const (p := p) (Or.inl (neg_ne_zero.2 hx.ne))).comp x
          (hasDerivAt_neg x)).congr_of_eventuallyEq ?_).congr_deriv ?_
        · filter_upwards [eventually_lt_nhds hx] with y hy
          simp [Real.sign_of_neg hy, abs_of_neg hy]
        · rw [abs_of_neg hx]
          ring
      · refine ((hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).neg.congr_of_eventuallyEq
          ?_).congr_deriv ?_
        · filter_upwards [eventually_gt_nhds hx] with y hy
          simp [Real.sign_of_pos hy, abs_of_pos hy]
        · rw [abs_of_pos hx]
    convert hd.hasFDerivAt using 1
    ext
    simp
  · exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hr hrr' (by linarith)) hp₀.le
  · exact ⟨Ioo 0 1, Ioo_mem_nhdsGT one_pos, ((intervalIntegral.intervalIntegrable_rpow'
      (r := p - 1) (by linarith)).const_mul p).1.mono_set Ioo_subset_Ioc_self⟩
  · rw [logNorm_smul_one, sub_zero, Real.norm_eq_abs]

-- For `p < 1`, the profile `g(r) = p r^{p - 1}` has `g_max = sup_{r > 0} g(r) = +∞`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.22.
example {p : ℝ} (hp : p ∈ Ioo 0 1) :
    ⨆ r ∈ Ioi (0 : ℝ), ((p * r ^ (p - 1) : ℝ) : EReal) = ⊤ := by
  refine iSup_eq_top.2 fun b hb => ?_
  obtain ⟨M, hbM, -⟩ := EReal.lt_iff_exists_real_btwn.1 hb
  -- `p r^{p - 1} → ∞` as `r → 0⁺`
  obtain ⟨r, hr, hrM⟩ := (eventually_mem_nhdsWithin.and
    (((tendsto_rpow_neg_nhdsGT_zero (y := p - 1) (by linarith [hp.2])).const_mul_atTop
      hp.1).eventually_gt_atTop M)).exists
  exact ⟨r, lt_of_lt_of_le hbM (le_iSup_of_le hr (EReal.coe_le_coe_iff.2 hrM.le))⟩

-- The radial modulus of the profile `g(r) = p r^{p - 1}` is `G(r) = ∫₀ʳ g = rᵖ`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.22.
example {p r : ℝ}
    (hp : 0 < p) :
    ∫ s in (0 : ℝ)..r, p * s ^ (p - 1) = r ^ p := by
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
    sub_add_cancel, Real.zero_rpow hp.ne', sub_zero]
  field_simp

-- `G(r) = rᵖ` is a radial modulus for `x ↦ -sign(x) |x|ᵖ` at `0`, for every regular pairing.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.22.
example {p : ℝ}
    (hp : 0 < p)
    (q : RegularPairing ℝ) :
    q.IsRadialModulus (fun x => -Real.sign x * |x| ^ p) 0 (fun r => r ^ p) := by
  -- the field is continuous: `-xᵖ` for `x ≥ 0` and `(-x)ᵖ` for `x ≤ 0`
  have hc : Continuous fun x : ℝ => -Real.sign x * |x| ^ p := by
    have h : (fun x : ℝ => -Real.sign x * |x| ^ p) =
        fun x => if 0 ≤ x then -x ^ p else (-x) ^ p := by
      funext x
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · simp [hx.not_ge, Real.sign_of_neg hx, abs_of_neg hx]
      · simp [Real.zero_rpow hp.ne']
      · simp [hx.le, Real.sign_of_pos hx, abs_of_pos hx]
    rw [h]
    exact Continuous.if_le (continuous_rpow_const hp.le).neg
      ((continuous_rpow_const hp.le).comp continuous_neg) continuous_const continuous_id
      fun x hx => by simp [← hx, Real.zero_rpow hp.ne']
  -- for the pairing of `|·|` the inequality holds with equality
  refine (RegularPairing.isRadialModulus_iff_forall (p := RegularPairing.ofNorm ℝ) hc).1
    ⟨(continuous_rpow_const hp.le).continuousOn, Real.zero_rpow hp.ne',
      fun r hr => rpow_pos_of_pos hr p, fun x _ => ?_⟩ q
  simpa using (pairing_neg_sign_mul_eq (fun r => r ^ p) x).le

-- The travel time of `G(r) = rᵖ`, `p ∈ (0, 1)`, is `T(r) = r^{1 - p} / (1 - p)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.22.
example {p r : ℝ}
    (hp : p ∈ Ioo 0 1)
    (hr : 0 ≤ r) :
    travelTime (fun r => r ^ p) r = ENNReal.ofReal (r ^ (1 - p) / (1 - p)) := by
  -- `1 / sᵖ = s^{-p}` is integrable on `(0, r]`
  have hi : MeasureTheory.IntegrableOn (fun s : ℝ => (s ^ p)⁻¹) (Ioc 0 r) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r) (r := -p)
      (by linarith [hp.2])).1.congr_fun (fun s hs => rpow_neg hs.1.le p) measurableSet_Ioc
  rw [travelTime, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hi
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
      (inv_pos.2 (rpow_pos_of_pos hs.1 p)).le),
    ← intervalIntegral.integral_of_le hr, integral_inv_rpow hp.2 le_rfl hr,
    zero_rpow (by linarith [hp.2]), sub_zero]

-- The comparison flow of `G(r) = rᵖ`, `p ∈ (0, 1)`, from `r₀ > 0` is
-- `ρ(t) = (r₀^{1 - p} - (1 - p) t)^{1 / (1 - p)}` until the travel time `T(r₀)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.22.
example {p r₀ t : ℝ}
    (hp : p ∈ Ioo 0 1)
    (hr₀ : 0 < r₀)
    (ht : t ∈ Icc 0 (r₀ ^ (1 - p) / (1 - p))) :
    comparisonFlow (fun r => r ^ p) r₀ t = (r₀ ^ (1 - p) - (1 - p) * t) ^ (1 / (1 - p)) := by
  rw [comparisonFlow_rpow hp hr₀ ht.1, max_eq_left]
  have := (le_div_iff₀ (by linarith [hp.2] : (0 : ℝ) < 1 - p)).1 ht.2
  linarith

-- The comparison flow of `G(r) = rᵖ`, `p ∈ (0, 1)`, from `r₀ > 0` is zero after the travel time
-- `T(r₀) = r₀^{1 - p} / (1 - p)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.22.
example {p r₀ t : ℝ}
    (hp : p ∈ Ioo 0 1)
    (hr₀ : 0 < r₀)
    (ht : r₀ ^ (1 - p) / (1 - p) ≤ t) :
    comparisonFlow (fun r => r ^ p) r₀ t = 0 := by
  have h1p : (0 : ℝ) < 1 - p := by linarith [hp.2]
  rw [comparisonFlow_rpow hp hr₀ ((div_nonneg (rpow_pos_of_pos hr₀ _).le h1p.le).trans ht),
    max_eq_right, zero_rpow (one_div_pos.2 h1p).ne']
  have := (div_le_iff₀ h1p).1 ht
  linarith

-- The field `-sign(x) |x|ᵖ` is odd, so the comparison flow of `G(r) = rᵖ` is the exact error:
-- `|x(t)| = ρ(t)` along every trajectory.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.22.
example {p t₁ : ℝ} {s : ContinuousSystem ℝ Unit Y} {x : ℝ → ℝ}
    (hp : 0 < p)
    (hF : ∀ t z, s.F t z () = -Real.sign z * |z| ^ p)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Icc 0 t₁)) :
    ∀ t ∈ Icc 0 t₁, |x t| = comparisonFlow (fun r => r ^ p) |x 0| t := by
  -- the system is nonexpansive, so its solutions are unique
  exact abs_eq_comparisonFlow_of_hasUniqueSolutionsOn (continuous_rpow_const hp.le).continuousOn
    (Real.zero_rpow hp.ne') (fun r hr => rpow_pos_of_pos hr p) hF
    (isStrictlyInfinitesimallyContractingOn_of_strictAnti hF
      (strictAnti_neg_sign_mul_rpow hp)).isInfinitesimallyContractingOn.hasUniqueSolutionsOn hx

-- `ẋ = -sign(x) |x|ᵖ`, `p > 0`, is strictly infinitesimally contracting on `ℝ`, although for
-- `p < 1` its profile has `g_max = +∞`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.22.
example {p : ℝ} {s : ContinuousSystem ℝ Unit Y}
    (hp : 0 < p)
    (hF : ∀ t x, s.F t x () = -Real.sign x * |x| ^ p) :
    s.IsStrictlyInfinitesimallyContractingOn (fun _ => ()) univ := by
  exact isStrictlyInfinitesimallyContractingOn_of_strictAnti hF (strictAnti_neg_sign_mul_rpow hp)

end FiniteTimeArrival

/-! ## A rugged energy landscape -/

section RuggedLandscape

open scoped LogNorm

variable {Y : Type*}

/-- The rugged energy `E(x) = x² / 2 + a (1 - cos x)` has derivative `x + a sin x`. -/
private lemma hasDerivAt_ruggedEnergy (a x : ℝ) :
    HasDerivAt (fun x => x ^ 2 / 2 + a * (1 - cos x)) (x + a * sin x) x := by
  convert ((hasDerivAt_pow 2 x).div_const 2).add (((hasDerivAt_cos x).const_sub 1).const_mul a)
    using 1
  norm_num

/-- `F(x) = -x - a sin x` has slope `-1 - a cos x`. -/
private lemma hasDerivAt_neg_sub_mul_sin (a x : ℝ) :
    HasDerivAt (fun x => -x - a * sin x) (-1 - a * cos x) x :=
  (hasDerivAt_neg' x).sub ((hasDerivAt_sin x).const_mul a)

/-- The log norm of the Jacobian of `F(x) = -x - a sin x` is its slope `-1 - a cos x`. -/
private lemma logNorm_fderiv_neg_sub_mul_sin (a x : ℝ) :
    μ (fderiv ℝ (fun x => -x - a * sin x) x) = -1 - a * cos x := by
  rw [(hasDerivAt_neg_sub_mul_sin a x).hasFDerivAt.fderiv,
    show ContinuousLinearMap.toSpanSingleton ℝ (-1 - a * cos x) = (-1 - a * cos x) • 1 by
      ext; simp,
    logNorm_smul_one]

/-- The field `-x - a sin x` is odd: it is `-sign(x) G(|x|)` with `G(r) = r + a sin r`. -/
private lemma neg_sub_mul_sin_eq (a x : ℝ) :
    -x - a * sin x = -Real.sign x * (|x| + a * sin |x|) := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h, sin_neg]
    ring
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h]
    ring

/-- `r + 3 sin r > 0` for `r > 0`: `sin r ≥ 0` on `(0, π]`, `sin r > π - r` on `(π, 3π / 2]`,
and `r - 3 > 0` beyond, since `π ≥ 2`. -/
private lemma add_three_mul_sin_pos {r : ℝ} (hr : 0 < r) : 0 < r + 3 * sin r := by
  rcases le_or_gt r π with h | h
  · nlinarith [sin_nonneg_of_nonneg_of_le_pi hr.le h]
  rcases le_or_gt r (3 * π / 2) with h' | h'
  · -- `-sin r = sin (r - π) < r - π`
    have h₁ := sin_lt (sub_pos.2 h)
    rw [sin_sub_pi] at h₁
    linarith
  · nlinarith [neg_one_le_sin r, two_le_pi]

/-- When `G(r) = r + a sin r` is positive on `(0, ∞)`, it is a radial modulus for
`F(x) = -x - a sin x` at `0`, for every regular pairing: the field is `-sign(x) G(|x|)`. -/
private lemma isRadialModulus_neg_sub_mul_sin {a : ℝ} (p : RegularPairing ℝ)
    (hG : ∀ r > 0, 0 < r + a * sin r) :
    p.IsRadialModulus (fun x => -x - a * sin x) 0 (fun r => r + a * sin r) :=
  (RegularPairing.isRadialModulus_iff_forall (p := RegularPairing.ofNorm ℝ) (by fun_prop)).1
    ⟨by fun_prop, by simp, hG, fun x _ => by
      rw [sub_zero, Real.norm_eq_abs, neg_sub_mul_sin_eq a x]
      exact (pairing_neg_sign_mul_eq (fun r => r + a * sin r) x).le⟩ p

/-- `sin s / s` attains its minimum over `s > 0`, at a point of `(π, 2π)`. -/
private lemma exists_isMinOn_sin_div :
    ∃ s₀ ∈ Ioo π (2 * π), IsMinOn (fun s => sin s / s) (Ioi 0) s₀ := by
  have hpi := pi_pos
  -- the minimum over `[π, 2π]` is at most `sin (3π / 2) / (3π / 2) = -1 / (3π / 2) < 0`
  have hc : ContinuousOn (fun s => sin s / s) (Icc π (2 * π)) :=
    continuousOn_sin.div (continuousOn_id' _) fun s hs => (hpi.trans_le hs.1).ne'
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by linarith)) hc
  have hneg : sin s₀ / s₀ ≤ -1 / (3 * π / 2) := by
    have h := isMinOn_iff.1 hmin (3 * π / 2) ⟨by linarith, by linarith⟩
    rwa [show sin (3 * π / 2) = -1 by
      rw [show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]] at h
  have hneg' : -1 / (3 * π / 2) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  -- `sin s / s` is `≥ 0` on `(0, π]` and `≥ -1 / s ≥ -1 / (3π / 2)` from `2π` on
  have hge (s : ℝ) (hs : 0 < s) : sin s₀ / s₀ ≤ sin s / s := by
    rcases le_or_gt s π with h | h
    · exact (hneg.trans hneg'.le).trans (div_nonneg (sin_nonneg_of_nonneg_of_le_pi hs.le h) hs.le)
    rcases le_or_gt s (2 * π) with h' | h'
    · exact isMinOn_iff.1 hmin s ⟨h.le, h'⟩
    calc sin s₀ / s₀ ≤ -1 / (3 * π / 2) := hneg
      _ ≤ -1 / s := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      _ ≤ sin s / s := div_le_div_of_nonneg_right (neg_one_le_sin s) hs.le
  -- the endpoints, where `sin s / s = 0`, are not minimizers
  refine ⟨s₀, ⟨lt_of_le_of_ne hs₀.1 ?_, lt_of_le_of_ne hs₀.2 ?_⟩,
    isMinOn_iff.2 fun s hs => hge s hs⟩
  · rintro rfl
    rw [sin_pi, zero_div] at hneg
    linarith
  · rintro rfl
    rw [sin_two_pi, zero_div] at hneg
    linarith

/-- At a minimizer `s₀ > 0` of `sin s / s`, `sin s₀ < 0` and
`a⋆ = (-inf_{s > 0} sin s / s)⁻¹ = -s₀ / sin s₀`. -/
private lemma inv_neg_iInf_sin_div_eq {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hmin : IsMinOn (fun s => sin s / s) (Ioi 0) s₀) :
    sin s₀ < 0 ∧ (-⨅ s : Ioi (0 : ℝ), sin (s : ℝ) / s)⁻¹ = -s₀ / sin s₀ := by
  have hsin : sin s₀ < 0 := by
    have h := isMinOn_iff.1 hmin (3 * π / 2) (show (0 : ℝ) < 3 * π / 2 by positivity)
    rw [show sin (3 * π / 2) = -1 by
      rw [show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]] at h
    by_contra! h'
    linarith [div_nonneg h' hs₀.le, div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0)
      (by positivity : 0 < 3 * π / 2)]
  refine ⟨hsin, ?_⟩
  have hinf : ⨅ s : Ioi (0 : ℝ), sin (s : ℝ) / s = sin s₀ / s₀ :=
    le_antisymm (ciInf_le ⟨sin s₀ / s₀, by rintro _ ⟨s, rfl⟩; exact isMinOn_iff.1 hmin s s.2⟩
      (⟨s₀, hs₀⟩ : Ioi (0 : ℝ))) (le_ciInf fun s => isMinOn_iff.1 hmin s s.2)
  rw [hinf]
  field_simp

/-- At a minimizer `s₀ > 0` of `sin s / s`, the derivative `(s cos s - sin s) / s²` vanishes:
`s₀ cos s₀ = sin s₀`. -/
private lemma mul_cos_eq_sin_of_isMinOn {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hmin : IsMinOn (fun s => sin s / s) (Ioi 0) s₀) :
    s₀ * cos s₀ = sin s₀ := by
  have h := (hmin.isLocalMin (Ioi_mem_nhds hs₀)).hasDerivAt_eq_zero
    ((hasDerivAt_sin s₀).div (hasDerivAt_id' s₀) hs₀.ne')
  rw [div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hs₀.ne')] at h
  linarith

-- The gradient of the rugged energy `E(x) = x² / 2 + a (1 - cos x)` is `x + a sin x`, so its
-- gradient descent dynamics are `ẋ = -x - a sin x`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.24.
example {a : ℝ} (x : ℝ) :
    HasDerivAt (fun x => x ^ 2 / 2 + a * (1 - cos x)) (x + a * sin x) x := by
  exact hasDerivAt_ruggedEnergy a x

-- Along the ray, the negative log norm of the Jacobian of `F(x) = -x - a sin x` is
-- `1 + a cos r` at `r = |x|`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.24.
example {a : ℝ} (x : ℝ) :
    -μ (fderiv ℝ (fun x => -x - a * sin x) x) = 1 + a * cos |x| := by
  rw [logNorm_fderiv_neg_sub_mul_sin, cos_abs]
  ring

-- `1 + a cos r` is the largest `g` allowed by the radial profile inequality
-- `μ(DF(x)) ≤ -g(|x|)` for `F(x) = -x - a sin x`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.24.
example {a : ℝ} {g : ℝ → ℝ}
    (hg : ∀ x ≠ 0, μ (fderiv ℝ (fun x => -x - a * sin x) x) ≤ -g |x|) :
    ∀ r > 0, g r ≤ 1 + a * cos r := by
  intro r hr
  have h := hg r hr.ne'
  rw [logNorm_fderiv_neg_sub_mul_sin, abs_of_pos hr] at h
  linarith

-- The slope of `F(x) = -x - a sin x` is `a - 1` at every odd multiple of `π`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.24.
example {a : ℝ} (k : ℤ) :
    deriv (fun x => -x - a * sin x) ((2 * k + 1) * π) = a - 1 := by
  rw [(hasDerivAt_neg_sub_mul_sin a _).deriv,
    show (2 * k + 1) * π = k * (2 * π) + π by ring, cos_int_mul_two_pi_add_pi]
  ring

-- For `a > 1`, `ẋ = -x - a sin x` is not infinitesimally nonexpansive in any norm.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.24.
example {a : ℝ} {N : VectorNorm ℝ ℝ} {s : ContinuousSystem (WithVectorNorm N) Unit Y}
    (ha : 1 < a)
    (hF : ∀ t x, (s.F t x ()).vec = -x.vec - a * sin x.vec) :
    ¬ s.IsInfinitesimallyContractingOn (fun _ => ()) univ 0 := by
  intro hnon
  obtain ⟨t, ht⟩ := hnon.exists
  -- for `h = (a - 1) / a`, `h < a sin h`, since `sin h > h - h³ / 6`
  obtain ⟨h, hdef⟩ : ∃ h : ℝ, h = (a - 1) / a := ⟨_, rfl⟩
  have hh : 0 < h := hdef ▸ div_pos (by linarith) (by linarith)
  have hh₁ : h < 1 := hdef ▸ (div_lt_one (by linarith)).2 (by linarith)
  have hsin : h < a * sin h :=
    calc h = a * h * (1 - h) := by rw [hdef]; field_simp; ring
      _ ≤ a * h * (1 - h ^ 2 / 6) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = a * (h - h ^ 3 / 6) := by ring
      _ < a * sin h := mul_lt_mul_of_pos_left (sin_gt_sub_cube hh) (by linarith)
  -- at `x = h + π` and `y = π`, `F(x) - F(y) = c (x - y)` with `c = (a sin h - h) / h > 0`
  set x := WithVectorNorm.of N (h + π)
  set y := WithVectorNorm.of N π
  have hc : 0 < (a * sin h - h) / h := div_pos (by linarith) hh
  have hxy : s.vectorField (fun _ => ()) t x - s.vectorField (fun _ => ()) t y =
      ((a * sin h - h) / h) • (x - y) := by
    ext
    simp only [WithVectorNorm.vec_sub, WithVectorNorm.vec_smul, ContinuousSystem.vectorField_apply,
      hF, x, y, sin_add_pi, sin_pi, smul_eq_mul]
    field_simp
    ring
  have hne : x - y ≠ 0 := fun h0 => hh.ne' (by simpa [x, y] using congrArg WithVectorNorm.vec h0)
  have h1 := (oneSidedLipschitz_le_iff _).1 ht x (mem_univ _) y (mem_univ _)
  rw [hxy, RegularPairing.smul_left _ _ hc.le, RegularPairing.self] at h1
  nlinarith [mul_pos hc (pow_pos (norm_pos_iff.2 hne) 2)]

-- For `a > 1`, `F(x) = -x - a sin x` admits no radial profile at `0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.24.
example {a : ℝ}
    (ha : 1 < a)
    (DF : ℝ → ℝ →L[ℝ] ℝ) (g : ℝ → ℝ) :
    ¬ IsRadialProfile (fun x => -x - a * sin x) DF 0 g := by
  -- at `π`, `μ(DF(π)) = a - 1 > 0`, while a radial profile gives `μ(DF(π)) ≤ -g(π) ≤ 0`
  intro hg
  have h := hg.logNorm_le π pi_ne_zero
  rw [← (hg.hasFDerivAt π pi_ne_zero).fderiv, logNorm_fderiv_neg_sub_mul_sin, cos_pi, sub_zero,
    Real.norm_eq_abs, abs_of_pos pi_pos] at h
  linarith [hg.nonneg π pi_pos]

-- At `a = 3`, `G(r) = r + 3 sin r` is positive for `r > 0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.24.
example : ∀ r > 0, 0 < r + 3 * sin r := by
  exact fun r hr => add_three_mul_sin_pos hr

-- The field is odd: `-x - a sin x = -sign(x) G(|x|)` with `G(r) = r + a sin r`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.24.
example (a x : ℝ) : -x - a * sin x = -Real.sign x * (|x| + a * sin |x|) := by
  exact neg_sub_mul_sin_eq a x

-- The radial modulus inequality holds with equality: `⟦F(x); x⟧ = -|x| G(|x|)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.24.
example (a : ℝ) : ∀ x ≠ (0 : ℝ), ⟦-x - a * sin x; x⟧ = -|x| * (|x| + a * sin |x|) := by
  intro x _
  rw [neg_sub_mul_sin_eq]
  exact pairing_neg_sign_mul_eq (fun r => r + a * sin r) x

-- At `a = 3`, `G(r) = r + 3 sin r` is a radial modulus for `F(x) = -x - 3 sin x` at `0`, for
-- every regular pairing.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.24.
example (p : RegularPairing ℝ) :
    p.IsRadialModulus (fun x => -x - 3 * sin x) 0 (fun r => r + 3 * sin r) := by
  exact isRadialModulus_neg_sub_mul_sin p fun r hr => add_three_mul_sin_pos hr

-- At `a = 3`, the comparison flow of `G(r) = r + 3 sin r` is the exact error: `|x(t)| = ρ(t)`
-- along every trajectory of `ẋ = -x - 3 sin x`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.24.
example {t₁ : ℝ} {s : ContinuousSystem ℝ Unit Y} {x : ℝ → ℝ}
    (hF : ∀ t z, s.F t z () = -z - 3 * sin z)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Icc 0 t₁)) :
    ∀ t ∈ Icc 0 t₁, |x t| = comparisonFlow (fun r => r + 3 * sin r) |x 0| t := by
  -- the field is `-sign(x) G(|x|)` and smooth, so its solutions are unique
  refine abs_eq_comparisonFlow_of_hasUniqueSolutionsOn (by fun_prop) (by simp)
    (fun r hr => add_three_mul_sin_pos hr) (fun t z => by rw [hF, neg_sub_mul_sin_eq])
    (ContinuousSystem.hasUniqueSolutionsOn_of_locallyLipschitzOn_timeInvariant hF ?_) hx
  exact (contDiff_id.neg.sub (contDiff_const.mul contDiff_sin) :
    ContDiff ℝ 1 fun z : ℝ => -z - 3 * sin z).locallyLipschitz.locallyLipschitzOn

-- At `a = 3`, the origin is globally asymptotically stable for `ẋ = -x - 3 sin x`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.24.
example {s : ContinuousSystem ℝ Unit Y}
    (hF : ∀ t x, s.F t x () = -x - 3 * sin x) :
    s.GloballyAsymptoticallyStable 0 := by
  exact ContinuousSystem.globallyAsymptoticallyStable_of_isRadialModulus hF (by fun_prop)
    (isRadialModulus_neg_sub_mul_sin (RegularPairing.ofNorm ℝ) fun r hr =>
      add_three_mul_sin_pos hr)

-- For `a ≥ 0`, `r + a sin r` is positive on `(0, ∞)` exactly when
-- `a < a⋆ = (-min_{s > 0} sin s / s)⁻¹`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.24.
example {a astar : ℝ}
    (hastar : astar = (-⨅ s : Ioi (0 : ℝ), sin (s : ℝ) / s)⁻¹)
    (ha : 0 ≤ a) :
    (∀ r > 0, 0 < r + a * sin r) ↔ a < astar := by
  -- with `s₀` the minimizer of `sin s / s`, `a⋆ = -s₀ / sin s₀`, and `a < a⋆` reads
  -- `s₀ + a sin s₀ > 0`
  obtain ⟨s₀, hs₀, hmin⟩ := exists_isMinOn_sin_div
  have hs₀pos : 0 < s₀ := pi_pos.trans hs₀.1
  obtain ⟨hsin, heq⟩ := inv_neg_iInf_sin_div_eq hs₀pos hmin
  rw [hastar, heq, lt_div_iff_of_neg hsin]
  refine ⟨fun h => by linarith [h s₀ hs₀pos], fun h r hr => ?_⟩
  -- `r + a sin r = r (1 + a sin r / r) ≥ r (1 + a sin s₀ / s₀) > 0`
  have hle := mul_le_mul_of_nonneg_left (isMinOn_iff.1 hmin r hr) ha
  have h₀ : 0 < 1 + a * (sin s₀ / s₀) := by
    have h₁ := div_pos (by linarith : 0 < s₀ + a * sin s₀) hs₀pos
    rwa [add_div, div_self hs₀pos.ne', mul_div_assoc] at h₁
  calc 0 < r * (1 + a * (sin r / r)) := mul_pos hr (by linarith)
    _ = r + a * sin r := by field_simp

-- When `r + a sin r` is positive on `(0, ∞)`, it is a radial modulus for `F(x) = -x - a sin x`
-- at `0`, for every regular pairing.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.24.
example {a : ℝ} (p : RegularPairing ℝ)
    (hG : ∀ r > 0, 0 < r + a * sin r) :
    p.IsRadialModulus (fun x => -x - a * sin x) 0 (fun r => r + a * sin r) := by
  exact isRadialModulus_neg_sub_mul_sin p hG

-- The minimum of `sin s / s` over `s > 0` is attained, at a root of `tan s = s`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.24.
example : ∃ s₀ > 0, tan s₀ = s₀ ∧ IsMinOn (fun s => sin s / s) (Ioi 0) s₀ := by
  obtain ⟨s₀, hs₀, hmin⟩ := exists_isMinOn_sin_div
  have hs₀pos : 0 < s₀ := pi_pos.trans hs₀.1
  have hcos := mul_cos_eq_sin_of_isMinOn hs₀pos hmin
  -- `cos s₀ ≠ 0`, since `s₀ cos s₀ = sin s₀ < 0`
  have hcos₀ : cos s₀ ≠ 0 := fun h => (inv_neg_iInf_sin_div_eq hs₀pos hmin).1.ne
    (by rw [← hcos, h, mul_zero])
  refine ⟨s₀, hs₀pos, ?_, hmin⟩
  rw [tan_eq_sin_div_cos, div_eq_iff hcos₀, hcos]

-- At `a = a⋆`, the first and second derivatives of the energy `E(x) = x² / 2 + a⋆ (1 - cos x)`
-- vanish together at the minimizer of `sin s / s`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.24.
example {astar s₀ : ℝ}
    (hastar : astar = (-⨅ s : Ioi (0 : ℝ), sin (s : ℝ) / s)⁻¹)
    (hs₀ : 0 < s₀)
    (hmin : IsMinOn (fun s => sin s / s) (Ioi 0) s₀) :
    deriv (fun x => x ^ 2 / 2 + astar * (1 - cos x)) s₀ = 0 ∧
      deriv (deriv fun x => x ^ 2 / 2 + astar * (1 - cos x)) s₀ = 0 := by
  -- `E' = x + a⋆ sin x` and `E'' = 1 + a⋆ cos x`, with `a⋆ = -s₀ / sin s₀`, `s₀ cos s₀ = sin s₀`
  obtain ⟨hsin, heq⟩ := inv_neg_iInf_sin_div_eq hs₀ hmin
  have hcos := mul_cos_eq_sin_of_isMinOn hs₀ hmin
  have hE'' : HasDerivAt (fun x => x + astar * sin x) (1 + astar * cos s₀) s₀ :=
    (hasDerivAt_id' s₀).add ((hasDerivAt_sin s₀).const_mul astar)
  rw [show deriv (fun x => x ^ 2 / 2 + astar * (1 - cos x)) = fun x => x + astar * sin x from
    funext fun x => (hasDerivAt_ruggedEnergy astar x).deriv, hE''.deriv, hastar, heq]
  have hsin₀ := hsin.ne
  constructor
  · field_simp
    ring
  · field_simp
    linarith

-- At `a = a⋆`, the origin is not globally attractive for `ẋ = -x - a⋆ sin x`: its region of
-- attraction is not all of `ℝ`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.24.
example {astar : ℝ} {s : ContinuousSystem ℝ Unit Y}
    (hastar : astar = (-⨅ s : Ioi (0 : ℝ), sin (s : ℝ) / s)⁻¹)
    (hF : ∀ t x, s.F t x () = -x - astar * sin x) :
    s.regionOfAttraction univ 0 ≠ univ := by
  -- the minimizer `s₀ > 0` of `sin s / s` is an equilibrium: `s₀ + a⋆ sin s₀ = 0`
  obtain ⟨s₀, hs₀, hmin⟩ := exists_isMinOn_sin_div
  have hs₀pos : 0 < s₀ := pi_pos.trans hs₀.1
  obtain ⟨hsin, heq⟩ := inv_neg_iInf_sin_div_eq hs₀pos hmin
  have hF₀ (t : ℝ) : s.vectorField (fun _ => ()) t s₀ = 0 := by
    rw [ContinuousSystem.vectorField_apply, hF, hastar, heq, div_mul_cancel₀ _ hsin.ne]
    ring
  -- the constant trajectory at `s₀` does not converge to `0`
  intro h
  have hs₀mem : s₀ ∈ s.regionOfAttraction univ 0 := by
    rw [h]
    exact mem_univ s₀
  exact hs₀pos.ne' (tendsto_const_nhds_iff.1 ((hs₀mem.2 0 le_rfl).2 (fun _ => s₀)
    (ContinuousSystem.isTrajectoryOn_const hF₀) rfl))

-- For `a > a⋆`, the energy `E(x) = x² / 2 + a (1 - cos x)` has a local minimum away from the
-- origin.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 6.24.
example {a astar : ℝ}
    (hastar : astar = (-⨅ s : Ioi (0 : ℝ), sin (s : ℝ) / s)⁻¹)
    (ha : astar < a) :
    ∃ x ≠ 0, IsLocalMin (fun x => x ^ 2 / 2 + a * (1 - cos x)) x := by
  -- with `s₀ ∈ (π, 2π)` the minimizer of `sin s / s`: `E'(s₀) = s₀ + a sin s₀ < 0 < 2π = E'(2π)`
  obtain ⟨s₀, hs₀, hmin⟩ := exists_isMinOn_sin_div
  have hs₀pos : 0 < s₀ := pi_pos.trans hs₀.1
  obtain ⟨hsin, heq⟩ := inv_neg_iInf_sin_div_eq hs₀pos hmin
  rw [hastar, heq, div_lt_iff_of_neg hsin] at ha
  -- the minimum of `E` over `[s₀, 2π]` is at neither endpoint: `E` decreases to the right of
  -- `s₀` and increases to the left of `2π`
  obtain ⟨x, hx, hxmin⟩ := (isCompact_Icc (a := s₀) (b := 2 * π)).exists_isMinOn
    (nonempty_Icc.2 hs₀.2.le)
    (by fun_prop : ContinuousOn (fun x : ℝ => x ^ 2 / 2 + a * (1 - cos x)) (Icc s₀ (2 * π)))
  have hxs₀ : x ≠ s₀ := by
    intro hxs
    obtain ⟨y, hy, hys⟩ := ((((hasDerivAt_iff_tendsto_slope.1
      (hasDerivAt_ruggedEnergy a s₀)).mono_left (nhdsGT_le_nhdsNE s₀)).eventually
      (gt_mem_nhds (by linarith : s₀ + a * sin s₀ < 0))).and (Ioo_mem_nhdsGT hs₀.2)).exists
    rw [slope_def_field, div_lt_iff₀ (sub_pos.2 hys.1), zero_mul] at hy
    linarith [hxs ▸ isMinOn_iff.1 hxmin y (Ioo_subset_Icc_self hys)]
  have hx2π : x ≠ 2 * π := by
    intro hx2
    obtain ⟨y, hy, hys⟩ := ((((hasDerivAt_iff_tendsto_slope.1
      (hasDerivAt_ruggedEnergy a (2 * π))).mono_left (nhdsLT_le_nhdsNE _)).eventually
      (lt_mem_nhds (by rw [sin_two_pi, mul_zero, add_zero]; positivity :
        (0 : ℝ) < 2 * π + a * sin (2 * π)))).and
      (Ioo_mem_nhdsLT hs₀.2)).exists
    rw [slope_def_field, lt_div_iff_of_neg (sub_neg.2 hys.2), zero_mul] at hy
    linarith [hx2 ▸ isMinOn_iff.1 hxmin y (Ioo_subset_Icc_self hys)]
  exact ⟨x, (hs₀pos.trans_le hx.1).ne', hxmin.isLocalMin (Icc_mem_nhds
    (lt_of_le_of_ne hx.1 hxs₀.symm) (lt_of_le_of_ne hx.2 hx2π))⟩

end RuggedLandscape

/-! ## Four radial moduli -/

section RadialModuli

open Filter Topology
open scoped LogNorm

variable {c h₁ r₀ : ℝ} {Y : Type*}

/-- A bound attained in the limit at `∞` is the least upper bound of the values on `(0, ∞)`. -/
private lemma isLUB_image_Ioi_of_tendsto {f : ℝ → ℝ} {L : ℝ} (hle : ∀ r > 0, f r ≤ L)
    (hf : Tendsto f atTop (𝓝 L)) : IsLUB (f '' Ioi 0) L :=
  ⟨by rintro _ ⟨r, hr, rfl⟩; exact hle r hr, fun b hb => le_of_tendsto hf (by
    filter_upwards [eventually_gt_atTop 0] with r hr
    exact hb ⟨r, hr, rfl⟩)⟩

/-- `A e^{-ct} → 0⁺` as `t → ∞`, for `A, c > 0`. -/
private lemma tendsto_mul_exp_neg_mul_nhdsGT {A : ℝ} (hA : 0 < A) (hc : 0 < c) :
    Tendsto (fun t => A * Real.exp (-c * t)) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => mul_pos hA (Real.exp_pos _)⟩
  simpa using (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc))).const_mul A

-- The saturation radius `h₁` is the smallest radius at which the truncated modulus
-- `c min {r, h₁}` reaches its limiting speed `c h₁`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example (hc : 0 < c) (hh₁ : 0 < h₁) :
    IsLeast {r | 0 ≤ r ∧ c * min r h₁ = c * h₁} h₁ := by
  refine ⟨⟨hh₁.le, by rw [min_self]⟩, fun r ⟨_, hr⟩ => ?_⟩
  exact min_eq_right_iff.1 (mul_left_cancel₀ hc.ne' hr)

/-! ### The truncated modulus `G(r) = c h₁ min {r/h₁, 1}` -/

-- The truncated modulus has equilibrium rate `c`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hh₁ : 0 < h₁) :
    Tendsto (fun r => c * h₁ * min (r / h₁) 1 / r) (𝓝[>] 0) (𝓝 c) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hh₁] with r hr
  rw [min_eq_left ((div_le_one hh₁).2 hr.2.le)]
  field_simp [hr.1.ne']

-- The truncated modulus has limiting speed `c h₁`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hc : 0 < c) (hh₁ : 0 < h₁) :
    IsLUB ((fun r => c * h₁ * min (r / h₁) 1) '' Ioi 0) (c * h₁) := by
  refine ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨r, -, rfl⟩
    exact mul_le_of_le_one_right (by positivity) (min_le_right _ _)
  · simpa [div_self hh₁.ne'] using hb ⟨h₁, hh₁, rfl⟩

-- The profile of the truncated modulus is `g(r) = c 1_{r/h₁ ≤ 1}`, its derivative away from
-- `r = h₁`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hh₁ : 0 < h₁) :
    ∀ r ≥ 0, r ≠ h₁ →
      HasDerivAt (fun r => c * h₁ * min (r / h₁) 1) (if r / h₁ ≤ 1 then c else 0) r := by
  intro r _ hr
  rcases hr.lt_or_gt with hr | hr
  · -- below `h₁` the modulus is `c r`
    rw [ite_eq_left ((div_le_one hh₁).2 hr.le)]
    refine ((hasDerivAt_id r).const_mul c |>.congr_deriv (mul_one c)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hr] with x hx
    rw [min_eq_left ((div_le_one hh₁).2 hx.le), id]
    field_simp
  · -- above `h₁` it is the constant `c h₁`
    rw [ite_eq_right (not_le.2 ((one_lt_div hh₁).2 hr))]
    refine (hasDerivAt_const r (c * h₁)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr] with x hx
    rw [min_eq_right ((one_le_div hh₁).2 hx.le), mul_one]

/-- The truncated modulus is positive on `(0, ∞)`. -/
private lemma truncatedModulus_pos (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ r > 0, 0 < c * h₁ * min (r / h₁) 1 :=
  fun _ hr => mul_pos (mul_pos hc hh₁) (lt_min (div_pos hr hh₁) one_pos)

/-- The linearizing coordinate of the truncated modulus (base point `h₁`). -/
private lemma linearizingCoordinate_truncatedModulus (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ r ≥ 0, linearizingCoordinate (fun r => c * h₁ * min (r / h₁) 1) c h₁ r =
      if r / h₁ ≤ 1 then r / h₁ else Real.exp (r / h₁ - 1) := by
  intro r hr
  rcases hr.eq_or_lt with rfl | hr
  · simp [linearizingCoordinate]
  rw [linearizingCoordinate, ite_eq_left hr]
  split_ifs with h
  · -- on `[r, h₁]` the modulus is `c s`, so `c ∫_{h₁}^r ds / (c s) = log (r / h₁)`
    rw [intervalIntegral.integral_congr (g := fun s => c⁻¹ * s⁻¹) fun s hs => ?_,
      intervalIntegral.integral_const_mul, integral_inv_of_pos hh₁ hr, ← mul_assoc,
      mul_inv_cancel₀ hc.ne', one_mul, Real.exp_log (div_pos hr hh₁)]
    rw [uIcc_of_ge ((div_le_one hh₁).1 h)] at hs
    simp only
    rw [min_eq_left ((div_le_one hh₁).2 hs.2), mul_inv]
    field_simp
  · -- on `[h₁, r]` the modulus is the constant `c h₁`
    have hrh : h₁ < r := (one_lt_div hh₁).1 (not_le.1 h)
    rw [intervalIntegral.integral_congr (g := fun _ => (c * h₁)⁻¹) fun s hs => ?_,
      intervalIntegral.integral_const, smul_eq_mul]
    · congr 1
      field_simp
    rw [uIcc_of_le hrh.le] at hs
    simp only
    rw [min_eq_right ((one_le_div hh₁).2 hs.1), mul_one]

-- The linearizing coordinate of the truncated modulus with rate `c`, normalized so that
-- `Ψ(r)/(r/h₁) → 1` as `r → 0⁺` (base point `h₁`, where `Ψ = 1`), is `Ψ(r) = r/h₁` for
-- `r ≤ h₁` and `e^{r/h₁ - 1}` for `r > h₁`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ r ≥ 0, linearizingCoordinate (fun r => c * h₁ * min (r / h₁) 1) c h₁ r =
      if r / h₁ ≤ 1 then r / h₁ else Real.exp (r / h₁ - 1) := by
  exact linearizingCoordinate_truncatedModulus hc hh₁

/-- The comparison flow of the truncated modulus. -/
private lemma comparisonFlow_truncatedModulus (hr₀ : 0 ≤ r₀) (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ t ≥ 0,
      let y := (if r₀ / h₁ ≤ 1 then r₀ / h₁ else Real.exp (r₀ / h₁ - 1)) * Real.exp (-c * t)
      comparisonFlow (fun r => c * h₁ * min (r / h₁) 1) r₀ t =
        h₁ * if y ≤ 1 then y else 1 + Real.log y := by
  intro t ht y
  have hy : 0 ≤ y := mul_nonneg (by split_ifs <;> positivity) (Real.exp_pos _).le
  have hΨ := linearizingCoordinate_truncatedModulus hc hh₁
  -- `G(s) ≤ c s`: the travel time is infinite
  have h₀ := travelTime_eq_top_of_le_mul hc hh₁ (truncatedModulus_pos hc hh₁) fun s hs =>
    calc c * h₁ * min (s / h₁) 1 ≤ c * h₁ * (s / h₁) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_pos hc hh₁).le
      _ = c * s := by field_simp
  have hGc : ContinuousOn (fun r => c * h₁ * min (r / h₁) 1) (Ioi 0) := by fun_prop
  -- `Ψ(ρ) = y` for `ρ = h₁ y` if `y ≤ 1`, and for `ρ = h₁ (1 + log y)` if `y > 1`
  by_cases hy1 : y ≤ 1
  · rw [ite_eq_left hy1]
    refine comparisonFlow_eq_of_linearizingCoordinate hGc (truncatedModulus_pos hc hh₁) hc h₀
      ht (mul_nonneg hh₁.le hy) ?_
    rw [hΨ _ (mul_nonneg hh₁.le hy), hΨ r₀ hr₀, mul_div_cancel_left₀ _ hh₁.ne', ite_eq_left hy1]
  · have hlog : 0 < Real.log y := Real.log_pos (not_le.1 hy1)
    rw [ite_eq_right hy1]
    refine comparisonFlow_eq_of_linearizingCoordinate hGc (truncatedModulus_pos hc hh₁) hc h₀
      ht (by positivity) ?_
    rw [hΨ _ (by positivity), hΨ r₀ hr₀, mul_div_cancel_left₀ _ hh₁.ne',
      ite_eq_right (by linarith), add_sub_cancel_left, Real.exp_log (by linarith)]

-- The comparison flow of the truncated modulus from `r₀` is `ρ(t) = h₁ y` for `y ≤ 1` and
-- `h₁ (1 + log y)` for `y > 1`, with `y = Ψ(r₀) e^{-ct}`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hr₀ : 0 ≤ r₀) (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ t ≥ 0,
      let y := (if r₀ / h₁ ≤ 1 then r₀ / h₁ else Real.exp (r₀ / h₁ - 1)) * Real.exp (-c * t)
      comparisonFlow (fun r => c * h₁ * min (r / h₁) 1) r₀ t =
        h₁ * if y ≤ 1 then y else 1 + Real.log y := by
  exact comparisonFlow_truncatedModulus hr₀ hc hh₁

-- The comparison flow of the truncated modulus is the linear–exponential decay function
-- `led(t; r₀, h₁, c)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example (hr₀ : 0 ≤ r₀) (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ t ≥ 0, comparisonFlow (fun r => c * h₁ * min (r / h₁) 1) r₀ t =
      linearExponentialDecay t r₀ h₁ c := by
  -- `c h₁ min {r/h₁, 1} = c min {r, h₁}`, which is `c sat_{h₁}(r)` along the flow `ρ ≥ 0`
  have hG : (fun r => c * h₁ * min (r / h₁) 1) = fun r => c * min r h₁ := funext fun r => by
    rw [mul_assoc, mul_min_of_nonneg _ _ hh₁.le, mul_div_cancel₀ _ hh₁.ne', mul_one]
  have hGc : ContinuousOn (fun r => c * min r h₁) (Ici 0) := by fun_prop
  have hGpos : ∀ r > 0, 0 < c * min r h₁ := fun r hr => mul_pos hc (lt_min hr hh₁)
  rw [hG]
  intro t ht
  -- both solve `ρ̇ = -c sat_{h₁}(ρ)` from `r₀`, whose solutions are unique
  refine ContinuousSystem.IsTrajectoryOn.eqOn_linearExponentialDecay hr₀ hh₁ hc
    (fun a b hab hsub => ?_) (comparisonFlow_zero (hGc.mono Ioi_subset_Ici_self) hGpos hr₀) ht
  obtain ⟨hi, he⟩ := isTrajectoryOn_comparisonFlow (r₀ := r₀) hGc (by simp [hh₁.le]) hGpos a b
    hab hsub
  simp only [ContinuousSystem.vectorField_apply, ContinuousSystem.autonomous_F] at hi he ⊢
  simp only [symmetricSaturation_of_nonneg comparisonFlow_nonneg, neg_mul]
  exact ⟨hi, he⟩

-- The comparison flow of the truncated modulus decays at the equilibrium rate:
-- `ρ(t) / (h₁ Ψ(r₀) e^{-ct}) → 1` as `t → ∞`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example (hr₀ : 0 < r₀) (hc : 0 < c) (hh₁ : 0 < h₁) :
    Tendsto (fun t => comparisonFlow (fun r => c * h₁ * min (r / h₁) 1) r₀ t /
      (h₁ * (if r₀ / h₁ ≤ 1 then r₀ / h₁ else Real.exp (r₀ / h₁ - 1)) * Real.exp (-c * t)))
      atTop (𝓝 1) := by
  -- once `y = Ψ(r₀) e^{-ct} ≤ 1`, the flow is exactly `h₁ y`
  have hA : 0 < if r₀ / h₁ ≤ 1 then r₀ / h₁ else Real.exp (r₀ / h₁ - 1) := by
    split_ifs <;> positivity
  have hy := tendsto_mul_exp_neg_mul_nhdsGT hA hc
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 0,
    (tendsto_nhdsWithin_iff.1 hy).1.eventually (Iic_mem_nhds one_pos)] with t ht h1
  have h := comparisonFlow_truncatedModulus hr₀.le hc hh₁ t ht
  dsimp only at h
  rw [h, ite_eq_left h1, mul_assoc h₁, div_self (mul_pos hh₁ (mul_pos hA (Real.exp_pos _))).ne']

/-- On `ℝ`, `sign(x) min {|x|, h₁} = sat_{h₁}(x)` for `h₁ > 0`. -/
private lemma sign_mul_min_abs (hh₁ : 0 < h₁) (x : ℝ) :
    Real.sign x * min |x| h₁ = symmetricSaturation h₁ x := by
  rw [symmetricSaturation_eq_min_max]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx,
      min_eq_right (max_le (by linarith) (by linarith) : max (-h₁) x ≤ h₁)]
    rcases le_total (-x) h₁ with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]
      ring
    · rw [min_eq_right h, max_eq_left (by linarith)]
      ring
  · simp [hh₁.le]
  · rw [Real.sign_of_pos hx, abs_of_pos hx, one_mul, max_eq_right (by linarith), min_comm]

-- The extremal field of the truncated modulus is the saturated field `-c sat_{h₁}`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example (hh₁ : 0 < h₁) :
    ∀ x, -Real.sign x * (c * h₁ * min (|x| / h₁) 1) = -c * symmetricSaturation h₁ x := by
  intro x
  rw [← sign_mul_min_abs hh₁, mul_assoc c, mul_min_of_nonneg _ _ hh₁.le,
    mul_div_cancel₀ _ hh₁.ne', mul_one]
  ring

-- The truncated field `-c sat_{h₁}` is not differentiable at `±h₁`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ x, |x| = h₁ → ¬ DifferentiableAt ℝ (fun x => -c * symmetricSaturation h₁ x) x := by
  -- the one-sided derivatives at `±h₁` are `-c` (inside) and `0` (outside)
  intro x hx hd
  have hd := hd.hasDerivAt
  -- inside `[-h₁, h₁]` the field is `-c x`, outside it is the constant `∓c h₁`
  have hin (y : ℝ) (hy : y ∈ Icc (-h₁) h₁) : -c * symmetricSaturation h₁ y = -c * y := by
    rw [symmetricSaturation_eq_min_max, max_eq_right hy.1, min_eq_right hy.2]
  have hlin : HasDerivAt (fun y => -c * y) (-c) x :=
    (hasDerivAt_id' x).const_mul (-c) |>.congr_deriv (mul_one _)
  have hmem : x ∈ Icc (-h₁) h₁ := abs_le.1 hx.le
  rcases (abs_eq hh₁.le).1 hx with hx | hx
  · have hleft : HasDerivWithinAt (fun x => -c * symmetricSaturation h₁ x) (-c) (Iio x) x :=
      hlin.hasDerivWithinAt.congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhdsLT (by linarith : -h₁ < x)] with y hy
        exact hin y ⟨hy.1.le, hx ▸ hy.2.le⟩) (hin x hmem)
    have hright : HasDerivWithinAt (fun x => -c * symmetricSaturation h₁ x) 0 (Ioi x) x :=
      (hasDerivWithinAt_const x _ (-c * h₁)).congr (fun y (hy : x < y) => by
        rw [symmetricSaturation_eq_min_max, max_eq_right (by linarith), min_eq_left (by linarith)])
        (by rw [hin x hmem, hx])
    have eleft := (uniqueDiffWithinAt_Iio x).eq_deriv _ hd.hasDerivWithinAt hleft
    have eright := (uniqueDiffWithinAt_Ioi x).eq_deriv _ hd.hasDerivWithinAt hright
    linarith
  · have hright : HasDerivWithinAt (fun x => -c * symmetricSaturation h₁ x) (-c) (Ioi x) x :=
      hlin.hasDerivWithinAt.congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhdsGT (by linarith : x < h₁)] with y hy
        exact hin y ⟨hx ▸ hy.1.le, hy.2.le⟩) (hin x hmem)
    have hleft : HasDerivWithinAt (fun x => -c * symmetricSaturation h₁ x) 0 (Iio x) x :=
      (hasDerivWithinAt_const x _ (-c * -h₁)).congr (fun y (hy : y < x) => by
        rw [symmetricSaturation_eq_min_max, max_eq_left (by linarith), min_eq_right (by linarith)])
        (by rw [hin x hmem, hx])
    have eleft := (uniqueDiffWithinAt_Iio x).eq_deriv _ hd.hasDerivWithinAt hleft
    have eright := (uniqueDiffWithinAt_Ioi x).eq_deriv _ hd.hasDerivWithinAt hright
    linarith

-- Beyond `±h₁` the truncated field `-c sat_{h₁}` is only nonexpansive: it is not strictly
-- infinitesimally contracting on `(h₁, ∞)` nor on `(-∞, -h₁)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example {s : ContinuousSystem ℝ Unit Y} (hh₁ : 0 < h₁)
    (hF : ∀ t x, s.F t x () = -c * symmetricSaturation h₁ x) :
    ¬ s.IsStrictlyInfinitesimallyContractingOn (fun _ => ()) (Ioi h₁) ∧
      ¬ s.IsStrictlyInfinitesimallyContractingOn (fun _ => ()) (Iio (-h₁)) := by
  -- the field is constant beyond `±h₁`, so the pairing of two such points vanishes
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h.2 0 (h₁ + 1) (by simp) (h₁ + 2) (by simp) (by norm_num)
    simp only [ContinuousSystem.vectorField_apply, hF, symmetricSaturation_eq_min_max] at this
    rw [max_eq_right (by linarith), max_eq_right (by linarith), min_eq_left (by linarith),
      min_eq_left (by linarith), sub_self, RegularPairing.normPairing_eq_inner, inner_zero_left]
      at this
    exact lt_irrefl _ this
  · have := h.2 0 (-h₁ - 1) (by simp) (-h₁ - 2) (by simp) (by norm_num)
    simp only [ContinuousSystem.vectorField_apply, hF, symmetricSaturation_eq_min_max] at this
    rw [max_eq_left (by linarith), max_eq_left (by linarith), sub_self,
      RegularPairing.normPairing_eq_inner, inner_zero_left] at this
    exact lt_irrefl _ this

/-! ### The hyperbolic-secant modulus `G(r) = c h₁ tanh (r/h₁)` -/

/-- The hyperbolic-secant modulus has derivative `c sech² (r/h₁)`. -/
private lemma hasDerivAt_tanhModulus (hh₁ : h₁ ≠ 0) (r : ℝ) :
    HasDerivAt (fun r => c * h₁ * Real.tanh (r / h₁)) (c / Real.cosh (r / h₁) ^ 2) r := by
  refine ((Real.hasDerivAt_tanh (r / h₁)).comp r ((hasDerivAt_id' r).div_const h₁)).const_mul
    (c * h₁) |>.congr_deriv ?_
  have := Real.cosh_pos (r / h₁)
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, Real.sinh_sq]
  field_simp
  ring

/-- The hyperbolic-secant modulus is positive on `(0, ∞)`. -/
private lemma tanhModulus_pos (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ r > 0, 0 < c * h₁ * Real.tanh (r / h₁) :=
  fun _ hr => mul_pos (mul_pos hc hh₁) (tanh_pos (div_pos hr hh₁))

-- The hyperbolic-secant modulus has equilibrium rate `c`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hh₁ : 0 < h₁) :
    Tendsto (fun r => c * h₁ * Real.tanh (r / h₁) / r) (𝓝[>] 0) (𝓝 c) := by
  have h := tendsto_div_nhdsGT_of_hasDerivAt (by simp) (hasDerivAt_tanhModulus (c := c) hh₁.ne' 0)
  rwa [zero_div, Real.cosh_zero, one_pow, div_one] at h

-- The hyperbolic-secant modulus has limiting speed `c h₁`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hc : 0 < c) (hh₁ : 0 < h₁) :
    IsLUB ((fun r => c * h₁ * Real.tanh (r / h₁)) '' Ioi 0) (c * h₁) := by
  refine isLUB_image_Ioi_of_tendsto
    (fun r _ => mul_le_of_le_one_right (by positivity) (Real.tanh_lt_one _).le) ?_
  -- `tanh x = (1 - e^{-2x}) / (1 + e^{-2x}) → 1` as `x → ∞`
  have h : Tendsto Real.tanh atTop (𝓝 1) := by
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.pow 2
    have h1 : Tendsto (fun x : ℝ => 1 - Real.exp (-x) ^ 2) atTop (𝓝 (1 - 0 ^ 2)) :=
      tendsto_const_nhds.sub he
    have h2 : Tendsto (fun x : ℝ => 1 + Real.exp (-x) ^ 2) atTop (𝓝 (1 + 0 ^ 2)) :=
      tendsto_const_nhds.add he
    have h := h1.div h2 (by norm_num)
    rw [show ((1 : ℝ) - 0 ^ 2) / (1 + 0 ^ 2) = 1 by norm_num] at h
    refine h.congr fun x => ?_
    rw [Pi.div_apply, Real.tanh_eq, Real.exp_neg]
    field_simp
  simpa using (h.comp (tendsto_id.atTop_div_const hh₁)).const_mul (c * h₁)

-- The profile of the hyperbolic-secant modulus is its derivative `g(r) = c sech² (r/h₁)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hh₁ : 0 < h₁) :
    ∀ r ≥ 0, HasDerivAt (fun r => c * h₁ * Real.tanh (r / h₁)) (c / Real.cosh (r / h₁) ^ 2) r := by
  exact fun r _ => hasDerivAt_tanhModulus hh₁.ne' r

/-- The linearizing coordinate of the hyperbolic-secant modulus (base point `h₁ arsinh 1`). -/
private lemma linearizingCoordinate_tanhModulus (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ r ≥ 0, linearizingCoordinate (fun r => c * h₁ * Real.tanh (r / h₁)) c
      (h₁ * Real.arsinh 1) r = Real.sinh (r / h₁) := by
  intro r hr
  rcases hr.eq_or_lt with rfl | hr
  · simp [linearizingCoordinate]
  -- `Φ(s) = log (sinh (s/h₁)) / c` is an antiderivative of `1 / G`
  rw [linearizingCoordinate_eq_of_hasDerivAt (Φ := fun s => Real.log (Real.sinh (s / h₁)) / c)
    (fun r _ => (hasDerivAt_tanhModulus hh₁.ne' r).continuousAt.continuousWithinAt)
    (tanhModulus_pos hc hh₁) (fun s hs => ?_) (mul_pos hh₁ (Real.arsinh_pos_iff.2 one_pos)) hr]
  · rw [mul_div_cancel_left₀ _ hh₁.ne', Real.sinh_arsinh, Real.log_one, zero_div, sub_zero,
      mul_div_cancel₀ _ hc.ne', Real.exp_log (Real.sinh_pos_iff.2 (div_pos hr hh₁))]
  · have hsinh := Real.sinh_pos_iff.2 (div_pos hs hh₁)
    refine ((((hasDerivAt_id' s).div_const h₁).sinh.log hsinh.ne').div_const c).congr_deriv ?_
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp

-- The linearizing coordinate of the hyperbolic-secant modulus with rate `c`, normalized so that
-- `Ψ(r)/(r/h₁) → 1` as `r → 0⁺` (base point `h₁ arsinh 1`, where `Ψ = 1`), is
-- `Ψ(r) = sinh (r/h₁)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ r ≥ 0, linearizingCoordinate (fun r => c * h₁ * Real.tanh (r / h₁)) c
      (h₁ * Real.arsinh 1) r = Real.sinh (r / h₁) := by
  exact linearizingCoordinate_tanhModulus hc hh₁

/-- The comparison flow of the hyperbolic-secant modulus. -/
private lemma comparisonFlow_tanhModulus (hr₀ : 0 ≤ r₀) (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ t ≥ 0, comparisonFlow (fun r => c * h₁ * Real.tanh (r / h₁)) r₀ t =
      h₁ * Real.arsinh (Real.sinh (r₀ / h₁) * Real.exp (-c * t)) := by
  intro t ht
  have hy : 0 ≤ Real.sinh (r₀ / h₁) * Real.exp (-c * t) :=
    mul_nonneg (Real.sinh_nonneg_iff.2 (div_nonneg hr₀ hh₁.le)) (Real.exp_pos _).le
  have hρ := mul_nonneg hh₁.le (Real.arsinh_nonneg_iff.2 hy)
  have hrbar := mul_pos hh₁ (Real.arsinh_pos_iff.2 one_pos)
  -- `G(s) ≤ c s`: the travel time is infinite; `Ψ(h₁ arsinh y) = y`
  refine comparisonFlow_eq_of_linearizingCoordinate
    (fun r _ => (hasDerivAt_tanhModulus hh₁.ne' r).continuousAt.continuousWithinAt)
    (tanhModulus_pos hc hh₁) hc (travelTime_eq_top_of_le_mul hc hrbar
      (tanhModulus_pos hc hh₁) fun s hs => ?_) ht hρ ?_
  · calc c * h₁ * Real.tanh (s / h₁) ≤ c * h₁ * (s / h₁) :=
          mul_le_mul_of_nonneg_left (tanh_le_self (div_nonneg hs.le hh₁.le)) (mul_pos hc hh₁).le
      _ = c * s := by field_simp
  · rw [linearizingCoordinate_tanhModulus hc hh₁ _ hρ,
      linearizingCoordinate_tanhModulus hc hh₁ _ hr₀, mul_div_cancel_left₀ _ hh₁.ne',
      Real.sinh_arsinh]

-- The comparison flow of the hyperbolic-secant modulus from `r₀` is `ρ(t) = h₁ arsinh y`, with
-- `y = sinh (r₀/h₁) e^{-ct}`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hr₀ : 0 ≤ r₀) (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ t ≥ 0, comparisonFlow (fun r => c * h₁ * Real.tanh (r / h₁)) r₀ t =
      h₁ * Real.arsinh (Real.sinh (r₀ / h₁) * Real.exp (-c * t)) := by
  exact comparisonFlow_tanhModulus hr₀ hc hh₁

-- The comparison flow of the hyperbolic-secant modulus decays at the equilibrium rate:
-- `ρ(t) / (h₁ Ψ(r₀) e^{-ct}) → 1` as `t → ∞`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example (hr₀ : 0 < r₀) (hc : 0 < c) (hh₁ : 0 < h₁) :
    Tendsto (fun t => comparisonFlow (fun r => c * h₁ * Real.tanh (r / h₁)) r₀ t /
      (h₁ * Real.sinh (r₀ / h₁) * Real.exp (-c * t))) atTop (𝓝 1) := by
  have h := tendsto_div_nhdsGT_of_hasDerivAt Real.arsinh_zero (Real.hasDerivAt_arsinh 0)
  rw [sq, mul_zero, add_zero, Real.sqrt_one, inv_one] at h
  refine (h.comp (tendsto_mul_exp_neg_mul_nhdsGT (Real.sinh_pos_iff.2 (div_pos hr₀ hh₁)) hc)).congr'
    ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [Function.comp_apply, comparisonFlow_tanhModulus hr₀.le hc hh₁ t ht, mul_assoc h₁,
    mul_div_mul_left _ _ hh₁.ne']

-- The extremal field of the hyperbolic-secant modulus has derivative `F'(x) = -g(|x|)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example (hh₁ : 0 < h₁) :
    ∀ x, HasDerivAt (fun x => -Real.sign x * (c * h₁ * Real.tanh (|x| / h₁)))
      (-(c / Real.cosh (|x| / h₁) ^ 2)) x := by
  exact hasDerivAt_neg_sign_mul_abs (by simp) fun r _ => hasDerivAt_tanhModulus hh₁.ne' r

-- The extremal field of the hyperbolic-secant modulus is continuously differentiable.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example (hh₁ : 0 < h₁) :
    ContDiff ℝ 1 fun x => -Real.sign x * (c * h₁ * Real.tanh (|x| / h₁)) := by
  exact contDiff_one_of_hasDerivAt
    (hasDerivAt_neg_sign_mul_abs (by simp) fun r _ => hasDerivAt_tanhModulus hh₁.ne' r)
    (continuous_const.div ((Real.continuous_cosh.comp (continuous_abs.div_const h₁)).pow 2)
      fun x => pow_ne_zero 2 (Real.cosh_pos _).ne').neg

-- The extremal field of the hyperbolic-secant modulus is strictly infinitesimally contracting.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example {s : ContinuousSystem ℝ Unit Y} (hc : 0 < c) (hh₁ : 0 < h₁)
    (hF : ∀ t x, s.F t x () = -Real.sign x * (c * h₁ * Real.tanh (|x| / h₁))) :
    s.IsStrictlyInfinitesimallyContractingOn (fun _ => ()) univ := by
  exact isStrictlyInfinitesimallyContractingOn_of_strictAnti hF (strictAnti_of_hasDerivAt_neg
    (hasDerivAt_neg_sign_mul_abs (by simp) fun r _ => hasDerivAt_tanhModulus hh₁.ne' r)
    fun x => neg_neg_of_pos (div_pos hc (pow_pos (Real.cosh_pos _) 2)))

/-! ### The exponential modulus `G(r) = c h₁ (1 - e^{-r/h₁})` -/

/-- The exponential modulus has derivative `c e^{-r/h₁}`. -/
private lemma hasDerivAt_expModulus (hh₁ : h₁ ≠ 0) (r : ℝ) :
    HasDerivAt (fun r => c * h₁ * (1 - Real.exp (-(r / h₁)))) (c * Real.exp (-(r / h₁))) r :=
  (((hasDerivAt_id' r).div_const h₁).neg.exp.const_sub 1).const_mul (c * h₁)
    |>.congr_deriv (by simp only [Pi.neg_apply]; field_simp)

/-- The exponential modulus is positive on `(0, ∞)`. -/
private lemma expModulus_pos (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ r > 0, 0 < c * h₁ * (1 - Real.exp (-(r / h₁))) :=
  fun _ hr => mul_pos (mul_pos hc hh₁)
    (sub_pos.2 (Real.exp_lt_one_iff.2 (neg_neg_of_pos (div_pos hr hh₁))))

-- The exponential modulus has equilibrium rate `c`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hh₁ : 0 < h₁) :
    Tendsto (fun r => c * h₁ * (1 - Real.exp (-(r / h₁))) / r) (𝓝[>] 0) (𝓝 c) := by
  have h := tendsto_div_nhdsGT_of_hasDerivAt (by simp) (hasDerivAt_expModulus (c := c) hh₁.ne' 0)
  rwa [zero_div, neg_zero, Real.exp_zero, mul_one] at h

-- The exponential modulus has limiting speed `c h₁`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hc : 0 < c) (hh₁ : 0 < h₁) :
    IsLUB ((fun r => c * h₁ * (1 - Real.exp (-(r / h₁)))) '' Ioi 0) (c * h₁) := by
  refine isLUB_image_Ioi_of_tendsto (fun r _ => mul_le_of_le_one_right (by positivity)
    (sub_le_self _ (Real.exp_pos _).le)) ?_
  have h : Tendsto (fun r => 1 - Real.exp (-(r / h₁))) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_div_const hh₁))
  simpa using h.const_mul (c * h₁)

-- The profile of the exponential modulus is its derivative `g(r) = c e^{-r/h₁}`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hh₁ : 0 < h₁) :
    ∀ r ≥ 0, HasDerivAt (fun r => c * h₁ * (1 - Real.exp (-(r / h₁))))
      (c * Real.exp (-(r / h₁))) r := by
  exact fun r _ => hasDerivAt_expModulus hh₁.ne' r

/-- The linearizing coordinate of the exponential modulus (base point `h₁ log 2`). -/
private lemma linearizingCoordinate_expModulus (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ r ≥ 0, linearizingCoordinate (fun r => c * h₁ * (1 - Real.exp (-(r / h₁)))) c
      (h₁ * Real.log 2) r = Real.exp (r / h₁) - 1 := by
  intro r hr
  rcases hr.eq_or_lt with rfl | hr
  · simp [linearizingCoordinate]
  -- `Φ(s) = log (e^{s/h₁} - 1) / c` is an antiderivative of `1 / G`
  rw [linearizingCoordinate_eq_of_hasDerivAt (Φ := fun s => Real.log (Real.exp (s / h₁) - 1) / c)
    (fun r _ => (hasDerivAt_expModulus hh₁.ne' r).continuousAt.continuousWithinAt)
    (expModulus_pos hc hh₁) (fun s hs => ?_) (mul_pos hh₁ (Real.log_pos one_lt_two)) hr]
  · rw [mul_div_cancel_left₀ _ hh₁.ne', Real.exp_log two_pos, show (2 : ℝ) - 1 = 1 by norm_num,
      Real.log_one, zero_div, sub_zero, mul_div_cancel₀ _ hc.ne',
      Real.exp_log (sub_pos.2 (Real.one_lt_exp_iff.2 (div_pos hr hh₁)))]
  · have he := sub_pos.2 (Real.one_lt_exp_iff.2 (div_pos hs hh₁))
    refine (((((hasDerivAt_id' s).div_const h₁).exp.sub_const 1).log he.ne').div_const
      c).congr_deriv ?_
    rw [Real.exp_neg]
    field_simp

-- The linearizing coordinate of the exponential modulus with rate `c`, normalized so that
-- `Ψ(r)/(r/h₁) → 1` as `r → 0⁺` (base point `h₁ log 2`, where `Ψ = 1`), is `Ψ(r) = e^{r/h₁} - 1`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ r ≥ 0, linearizingCoordinate (fun r => c * h₁ * (1 - Real.exp (-(r / h₁)))) c
      (h₁ * Real.log 2) r = Real.exp (r / h₁) - 1 := by
  exact linearizingCoordinate_expModulus hc hh₁

/-- The comparison flow of the exponential modulus is the soft linear–exponential decay. -/
private lemma comparisonFlow_expModulus (hr₀ : 0 ≤ r₀) (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ t ≥ 0, comparisonFlow (fun r => c * h₁ * (1 - Real.exp (-(r / h₁)))) r₀ t =
      softLinearExponentialDecay t r₀ h₁ c := by
  intro t ht
  have hy : 0 ≤ (Real.exp (r₀ / h₁) - 1) * Real.exp (-c * t) :=
    mul_nonneg (sub_nonneg.2 (Real.one_le_exp (div_nonneg hr₀ hh₁.le))) (Real.exp_pos _).le
  have hρ : 0 ≤ softLinearExponentialDecay t r₀ h₁ c :=
    mul_nonneg hh₁.le (Real.log_nonneg (by linarith))
  have hrbar := mul_pos hh₁ (Real.log_pos one_lt_two)
  -- `G(s) ≤ c s`: the travel time is infinite; `Ψ(h₁ log (1 + y)) = y`
  refine comparisonFlow_eq_of_linearizingCoordinate
    (fun r _ => (hasDerivAt_expModulus hh₁.ne' r).continuousAt.continuousWithinAt)
    (expModulus_pos hc hh₁) hc (travelTime_eq_top_of_le_mul hc hrbar
      (expModulus_pos hc hh₁) fun s hs => ?_) ht hρ ?_
  · calc c * h₁ * (1 - Real.exp (-(s / h₁))) ≤ c * h₁ * (s / h₁) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(s / h₁))])
            (mul_pos hc hh₁).le
      _ = c * s := by field_simp
  · rw [linearizingCoordinate_expModulus hc hh₁ _ hρ, linearizingCoordinate_expModulus hc hh₁ _ hr₀,
      softLinearExponentialDecay, mul_div_cancel_left₀ _ hh₁.ne', Real.exp_log (by linarith),
      add_sub_cancel_left]

-- The comparison flow of the exponential modulus from `r₀` is `ρ(t) = h₁ log (1 + y)`, with
-- `y = (e^{r₀/h₁} - 1) e^{-ct}`: the soft linear–exponential decay function
-- `sle(t; r₀, h₁, c)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hr₀ : 0 ≤ r₀) (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ t ≥ 0, comparisonFlow (fun r => c * h₁ * (1 - Real.exp (-(r / h₁)))) r₀ t =
      softLinearExponentialDecay t r₀ h₁ c := by
  exact comparisonFlow_expModulus hr₀ hc hh₁

-- The comparison flow of the exponential modulus decays at the equilibrium rate:
-- `ρ(t) / (h₁ Ψ(r₀) e^{-ct}) → 1` as `t → ∞`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example (hr₀ : 0 < r₀) (hc : 0 < c) (hh₁ : 0 < h₁) :
    Tendsto (fun t => comparisonFlow (fun r => c * h₁ * (1 - Real.exp (-(r / h₁)))) r₀ t /
      (h₁ * (Real.exp (r₀ / h₁) - 1) * Real.exp (-c * t))) atTop (𝓝 1) := by
  have h := tendsto_div_nhdsGT_of_hasDerivAt (f := fun y => Real.log (1 + y)) (by simp)
    (((hasDerivAt_id' 0).const_add 1).log (by norm_num))
  rw [add_zero, div_one] at h
  refine (h.comp (tendsto_mul_exp_neg_mul_nhdsGT
    (sub_pos.2 (Real.one_lt_exp_iff.2 (div_pos hr₀ hh₁))) hc)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [Function.comp_apply, comparisonFlow_expModulus hr₀.le hc hh₁ t ht,
    softLinearExponentialDecay, mul_assoc h₁, mul_div_mul_left _ _ hh₁.ne']

-- The extremal field of the exponential modulus has derivative `F'(x) = -g(|x|)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example (hh₁ : 0 < h₁) :
    ∀ x, HasDerivAt (fun x => -Real.sign x * (c * h₁ * (1 - Real.exp (-(|x| / h₁)))))
      (-(c * Real.exp (-(|x| / h₁)))) x := by
  exact hasDerivAt_neg_sign_mul_abs (by simp) fun r _ => hasDerivAt_expModulus hh₁.ne' r

-- The extremal field of the exponential modulus is continuously differentiable.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example (hh₁ : 0 < h₁) :
    ContDiff ℝ 1 fun x => -Real.sign x * (c * h₁ * (1 - Real.exp (-(|x| / h₁)))) := by
  exact contDiff_one_of_hasDerivAt
    (hasDerivAt_neg_sign_mul_abs (by simp) fun r _ => hasDerivAt_expModulus hh₁.ne' r)
    (by fun_prop)

-- The extremal field of the exponential modulus is strictly infinitesimally contracting.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example {s : ContinuousSystem ℝ Unit Y} (hc : 0 < c) (hh₁ : 0 < h₁)
    (hF : ∀ t x, s.F t x () = -Real.sign x * (c * h₁ * (1 - Real.exp (-(|x| / h₁))))) :
    s.IsStrictlyInfinitesimallyContractingOn (fun _ => ()) univ := by
  exact isStrictlyInfinitesimallyContractingOn_of_strictAnti hF (strictAnti_of_hasDerivAt_neg
    (hasDerivAt_neg_sign_mul_abs (by simp) fun r _ => hasDerivAt_expModulus hh₁.ne' r)
    fun x => neg_neg_of_pos (mul_pos hc (Real.exp_pos _)))

/-! ### The inverse-square modulus `G(r) = c h₁ (r/h₁) / (1 + r/h₁)` -/

/-- The inverse-square modulus has derivative `c (1 + r/h₁)⁻²` at `r ≥ 0`. -/
private lemma hasDerivAt_inverseSquareModulus (hh₁ : 0 < h₁) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (fun r => c * h₁ * (r / h₁ / (1 + r / h₁))) (c / (1 + r / h₁) ^ 2) r := by
  have h0 : 1 + r / h₁ ≠ 0 := by positivity
  exact ((((hasDerivAt_id' r).div_const h₁).div (((hasDerivAt_id' r).div_const h₁).const_add 1)
    h0).const_mul (c * h₁)).congr_deriv (by field_simp; ring)

/-- The inverse-square modulus is positive on `(0, ∞)`. -/
private lemma inverseSquareModulus_pos (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ r > 0, 0 < c * h₁ * (r / h₁ / (1 + r / h₁)) :=
  fun _ hr => mul_pos (mul_pos hc hh₁) (by have := div_pos hr hh₁; positivity)

-- The inverse-square modulus has equilibrium rate `c`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hh₁ : 0 < h₁) :
    Tendsto (fun r => c * h₁ * (r / h₁ / (1 + r / h₁)) / r) (𝓝[>] 0) (𝓝 c) := by
  have h := tendsto_div_nhdsGT_of_hasDerivAt (by simp)
    (hasDerivAt_inverseSquareModulus (c := c) hh₁ le_rfl)
  rwa [zero_div, add_zero, one_pow, div_one] at h

-- The inverse-square modulus has limiting speed `c h₁`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hc : 0 < c) (hh₁ : 0 < h₁) :
    IsLUB ((fun r => c * h₁ * (r / h₁ / (1 + r / h₁))) '' Ioi 0) (c * h₁) := by
  refine isLUB_image_Ioi_of_tendsto (fun r hr => mul_le_of_le_one_right (by positivity)
    ((div_le_one (by have := div_pos hr hh₁; positivity)).2 (by linarith))) ?_
  -- `x / (1 + x) = 1 - (1 + x)⁻¹ → 1` as `x → ∞`
  have h : Tendsto (fun x : ℝ => 1 - (1 + x)⁻¹) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1
      tendsto_id))
  rw [sub_zero] at h
  have h' : Tendsto (fun x : ℝ => x / (1 + x)) atTop (𝓝 1) := by
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    field_simp
    ring
  simpa using (h'.comp (tendsto_id.atTop_div_const hh₁)).const_mul (c * h₁)

-- The profile of the inverse-square modulus is its derivative `g(r) = c (1 + r/h₁)⁻²`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hh₁ : 0 < h₁) :
    ∀ r ≥ 0, HasDerivAt (fun r => c * h₁ * (r / h₁ / (1 + r / h₁)))
      (c / (1 + r / h₁) ^ 2) r := by
  exact fun r hr => hasDerivAt_inverseSquareModulus hh₁ hr

/-- The linearizing coordinate of the inverse-square modulus (base point `h₁ W₀(1)`). -/
private lemma linearizingCoordinate_inverseSquareModulus (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ r ≥ 0, linearizingCoordinate (fun r => c * h₁ * (r / h₁ / (1 + r / h₁))) c
      (h₁ * Real.lambertW₀ 1) r = r / h₁ * Real.exp (r / h₁) := by
  intro r hr
  rcases hr.eq_or_lt with rfl | hr
  · simp [linearizingCoordinate]
  have hW := lambertW₀_pos one_pos
  -- `log W₀(1) + W₀(1) = log (W₀(1) e^{W₀(1)}) = 0`
  have h0 : Real.log (Real.lambertW₀ 1) + Real.lambertW₀ 1 = 0 := by
    have := congrArg Real.log (lambertW₀_mul_exp_self_of_nonneg zero_le_one)
    rwa [Real.log_mul hW.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_one] at this
  -- `Φ(s) = (log (s/h₁) + s/h₁) / c` is an antiderivative of `1 / G`
  rw [linearizingCoordinate_eq_of_hasDerivAt (Φ := fun s => (Real.log (s / h₁) + s / h₁) / c)
    (fun r (hr : 0 < r) =>
      (hasDerivAt_inverseSquareModulus hh₁ hr.le).continuousAt.continuousWithinAt)
    (inverseSquareModulus_pos hc hh₁) (fun s hs => ?_) (mul_pos hh₁ hW) hr]
  · rw [mul_div_cancel_left₀ _ hh₁.ne', h0, zero_div, sub_zero, mul_div_cancel₀ _ hc.ne',
      Real.exp_add, Real.exp_log (div_pos hr hh₁)]
  · refine (((((hasDerivAt_id' s).div_const h₁).log (div_pos hs hh₁).ne').add
      ((hasDerivAt_id' s).div_const h₁)).div_const c).congr_deriv ?_
    field_simp

-- The linearizing coordinate of the inverse-square modulus with rate `c`, normalized so that
-- `Ψ(r)/(r/h₁) → 1` as `r → 0⁺` (base point `h₁ W₀(1)`, where `Ψ = 1`), is
-- `Ψ(r) = (r/h₁) e^{r/h₁}`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ r ≥ 0, linearizingCoordinate (fun r => c * h₁ * (r / h₁ / (1 + r / h₁))) c
      (h₁ * Real.lambertW₀ 1) r = r / h₁ * Real.exp (r / h₁) := by
  exact linearizingCoordinate_inverseSquareModulus hc hh₁

/-- The comparison flow of the inverse-square modulus. -/
private lemma comparisonFlow_inverseSquareModulus (hr₀ : 0 ≤ r₀) (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ t ≥ 0, comparisonFlow (fun r => c * h₁ * (r / h₁ / (1 + r / h₁))) r₀ t =
      h₁ * Real.lambertW₀ (r₀ / h₁ * Real.exp (r₀ / h₁) * Real.exp (-c * t)) := by
  intro t ht
  have hy : 0 ≤ r₀ / h₁ * Real.exp (r₀ / h₁) * Real.exp (-c * t) := by positivity
  have hρ := mul_nonneg hh₁.le (lambertW₀_nonneg hy)
  have hrbar := mul_pos hh₁ (lambertW₀_pos one_pos)
  -- `G(s) ≤ c s`: the travel time is infinite; `Ψ(h₁ W₀(y)) = W₀(y) e^{W₀(y)} = y`
  refine comparisonFlow_eq_of_linearizingCoordinate
    (fun r (hr : 0 < r) =>
      (hasDerivAt_inverseSquareModulus hh₁ hr.le).continuousAt.continuousWithinAt)
    (inverseSquareModulus_pos hc hh₁) hc (travelTime_eq_top_of_le_mul hc hrbar
      (inverseSquareModulus_pos hc hh₁) fun s hs => ?_) ht hρ ?_
  · have hs' := div_nonneg hs.le hh₁.le
    calc c * h₁ * (s / h₁ / (1 + s / h₁)) ≤ c * h₁ * (s / h₁) :=
          mul_le_mul_of_nonneg_left (div_le_self hs' (by linarith)) (mul_pos hc hh₁).le
      _ = c * s := by field_simp
  · rw [linearizingCoordinate_inverseSquareModulus hc hh₁ _ hρ,
      linearizingCoordinate_inverseSquareModulus hc hh₁ _ hr₀, mul_div_cancel_left₀ _ hh₁.ne',
      lambertW₀_mul_exp_self_of_nonneg hy]

-- The comparison flow of the inverse-square modulus from `r₀` is `ρ(t) = h₁ W₀(y)`, with
-- `y = (r₀/h₁) e^{r₀/h₁} e^{-ct}` and `W₀` the principal branch of the Lambert `W` function.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 6.1.
example (hr₀ : 0 ≤ r₀) (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ t ≥ 0, comparisonFlow (fun r => c * h₁ * (r / h₁ / (1 + r / h₁))) r₀ t =
      h₁ * Real.lambertW₀ (r₀ / h₁ * Real.exp (r₀ / h₁) * Real.exp (-c * t)) := by
  exact comparisonFlow_inverseSquareModulus hr₀ hc hh₁

-- The comparison flow of the inverse-square modulus decays at the equilibrium rate:
-- `ρ(t) / (h₁ Ψ(r₀) e^{-ct}) → 1` as `t → ∞`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example (hr₀ : 0 < r₀) (hc : 0 < c) (hh₁ : 0 < h₁) :
    Tendsto (fun t => comparisonFlow (fun r => c * h₁ * (r / h₁ / (1 + r / h₁))) r₀ t /
      (h₁ * (r₀ / h₁ * Real.exp (r₀ / h₁)) * Real.exp (-c * t))) atTop (𝓝 1) := by
  -- `W₀(y) / y = e^{-W₀(y)} → 1` as `y → 0⁺`, since `0 ≤ W₀(y) ≤ y`
  have hW : Tendsto (fun y => Real.lambertW₀ y / y) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto Real.lambertW₀ (𝓝[>] 0) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
        (eventually_nhdsWithin_of_forall fun y (hy : 0 < y) => lambertW₀_nonneg hy.le)
        (eventually_nhdsWithin_of_forall fun y (hy : 0 < y) => by
          calc Real.lambertW₀ y = Real.lambertW₀ y * 1 := (mul_one _).symm
            _ ≤ Real.lambertW₀ y * Real.exp (Real.lambertW₀ y) :=
              mul_le_mul_of_nonneg_left (Real.one_le_exp (lambertW₀_nonneg hy.le))
                (lambertW₀_nonneg hy.le)
            _ = y := lambertW₀_mul_exp_self_of_nonneg hy.le)
    have h := (Real.continuous_exp.tendsto _).comp h0.neg
    rw [neg_zero, Real.exp_zero] at h
    refine h.congr' (eventually_nhdsWithin_of_forall fun y (hy : 0 < y) => ?_)
    have hw := lambertW₀_mul_exp_self_of_nonneg hy.le
    rw [Function.comp_apply, Real.exp_neg, eq_div_iff hy.ne']
    field_simp
    linarith
  refine (hW.comp (tendsto_mul_exp_neg_mul_nhdsGT (A := r₀ / h₁ * Real.exp (r₀ / h₁))
    (by positivity) hc)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [Function.comp_apply, comparisonFlow_inverseSquareModulus hr₀.le hc hh₁ t ht, mul_assoc h₁,
    mul_div_mul_left _ _ hh₁.ne']

-- The extremal field of the inverse-square modulus has derivative `F'(x) = -g(|x|)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example (hh₁ : 0 < h₁) :
    ∀ x, HasDerivAt (fun x => -Real.sign x * (c * h₁ * (|x| / h₁ / (1 + |x| / h₁))))
      (-(c / (1 + |x| / h₁) ^ 2)) x := by
  exact hasDerivAt_neg_sign_mul_abs (by simp) fun r hr => hasDerivAt_inverseSquareModulus hh₁ hr

-- The extremal field of the inverse-square modulus is continuously differentiable.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example (hh₁ : 0 < h₁) :
    ContDiff ℝ 1 fun x => -Real.sign x * (c * h₁ * (|x| / h₁ / (1 + |x| / h₁))) := by
  exact contDiff_one_of_hasDerivAt
    (hasDerivAt_neg_sign_mul_abs (by simp) fun r hr => hasDerivAt_inverseSquareModulus hh₁ hr)
    (continuous_const.div ((continuous_const.add (continuous_abs.div_const h₁)).pow 2)
      fun x => pow_ne_zero 2 (ne_of_gt (by
        simp only [Pi.add_apply]
        linarith [div_nonneg (abs_nonneg x) hh₁.le]))).neg

-- The extremal field of the inverse-square modulus is strictly infinitesimally contracting.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example {s : ContinuousSystem ℝ Unit Y} (hc : 0 < c) (hh₁ : 0 < h₁)
    (hF : ∀ t x, s.F t x () = -Real.sign x * (c * h₁ * (|x| / h₁ / (1 + |x| / h₁)))) :
    s.IsStrictlyInfinitesimallyContractingOn (fun _ => ()) univ := by
  exact isStrictlyInfinitesimallyContractingOn_of_strictAnti hF (strictAnti_of_hasDerivAt_neg
    (hasDerivAt_neg_sign_mul_abs (by simp) fun r hr => hasDerivAt_inverseSquareModulus hh₁ hr)
    fun x => neg_neg_of_pos
      (div_pos hc (pow_pos (by linarith [div_nonneg (abs_nonneg x) hh₁.le]) 2)))

/-! ### Ordering of the four moduli and of their comparison flows -/

-- The truncated modulus dominates the hyperbolic-secant one: `tanh s ≤ min {s, 1}` for `s ≥ 0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example : ∀ s ≥ (0 : ℝ), Real.tanh s ≤ min s 1 := by
  exact fun s hs => le_min (tanh_le_self hs) (Real.tanh_lt_one s).le

/-- `1 - e^{-s} ≤ tanh s` for `s ≥ 0`. -/
private lemma one_sub_exp_neg_le_tanh {s : ℝ} (hs : 0 ≤ s) : 1 - Real.exp (-s) ≤ Real.tanh s := by
  -- `tanh s - (1 - e^{-s}) = e^{-s} (1 - e^{-s}) / (1 + e^{-2s}) ≥ 0`
  rw [Real.tanh_eq]
  have h1 := Real.exp_pos s
  have h2 := Real.exp_pos (-s)
  have h3 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h4 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [le_div_iff₀ (by positivity)]
  nlinarith

-- The hyperbolic-secant modulus dominates the exponential one: `1 - e^{-s} ≤ tanh s` for
-- `s ≥ 0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example : ∀ s ≥ (0 : ℝ), 1 - Real.exp (-s) ≤ Real.tanh s := by
  exact fun s hs => one_sub_exp_neg_le_tanh hs

/-- `s / (1 + s) ≤ 1 - e^{-s}` for `s ≥ 0`, from `1 + s ≤ e^s`. -/
private lemma div_one_add_le_one_sub_exp_neg {s : ℝ} (hs : 0 ≤ s) :
    s / (1 + s) ≤ 1 - Real.exp (-s) := by
  have h : Real.exp (-s) ≤ 1 / (1 + s) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp s])
  calc s / (1 + s) = 1 - 1 / (1 + s) := by field_simp; ring
    _ ≤ 1 - Real.exp (-s) := by linarith

-- The exponential modulus dominates the inverse-square one: `s / (1 + s) ≤ 1 - e^{-s}` for
-- `s ≥ 0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example : ∀ s ≥ (0 : ℝ), s / (1 + s) ≤ 1 - Real.exp (-s) := by
  exact fun s hs => div_one_add_le_one_sub_exp_neg hs

-- From a common `r₀`, the truncated comparison flow lies below the hyperbolic-secant one.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ t ∈ Ici (0 : ℝ), comparisonFlow (fun r => c * h₁ * min (r / h₁) 1) r₀ t ≤
      comparisonFlow (fun r => c * h₁ * Real.tanh (r / h₁)) r₀ t := by
  -- `comparisonFlow_le_comparisonFlow`, with `tanh s ≤ min {s, 1}` (above) at `s = r / h₁`
  exact comparisonFlow_le_comparisonFlow (by fun_prop) (by simp)
    (fun r _ => (hasDerivAt_tanhModulus hh₁.ne' r).continuousAt.continuousWithinAt) (by simp)
    (tanhModulus_pos hc hh₁) fun r hr => by
      have hs := div_nonneg hr.le hh₁.le
      exact mul_le_mul_of_nonneg_left (le_min (tanh_le_self hs) (Real.tanh_lt_one _).le)
        (mul_pos hc hh₁).le

-- From a common `r₀`, the hyperbolic-secant comparison flow lies below the exponential one.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ t ∈ Ici (0 : ℝ), comparisonFlow (fun r => c * h₁ * Real.tanh (r / h₁)) r₀ t ≤
      comparisonFlow (fun r => c * h₁ * (1 - Real.exp (-(r / h₁)))) r₀ t := by
  -- `comparisonFlow_le_comparisonFlow`, with `1 - e^{-s} ≤ tanh s` (above) at `s = r / h₁`
  exact comparisonFlow_le_comparisonFlow
    (fun r _ => (hasDerivAt_tanhModulus hh₁.ne' r).continuousAt.continuousWithinAt) (by simp)
    (fun r _ => (hasDerivAt_expModulus hh₁.ne' r).continuousAt.continuousWithinAt) (by simp)
    (expModulus_pos hc hh₁) fun r hr => mul_le_mul_of_nonneg_left
      (one_sub_exp_neg_le_tanh (div_nonneg hr.le hh₁.le)) (mul_pos hc hh₁).le

-- From a common `r₀`, the exponential comparison flow lies below the inverse-square one.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example (hc : 0 < c) (hh₁ : 0 < h₁) :
    ∀ t ∈ Ici (0 : ℝ), comparisonFlow (fun r => c * h₁ * (1 - Real.exp (-(r / h₁)))) r₀ t ≤
      comparisonFlow (fun r => c * h₁ * (r / h₁ / (1 + r / h₁))) r₀ t := by
  -- `comparisonFlow_le_comparisonFlow`, with `s / (1 + s) ≤ 1 - e^{-s}` (above) at `s = r / h₁`
  exact comparisonFlow_le_comparisonFlow
    (fun r _ => (hasDerivAt_expModulus hh₁.ne' r).continuousAt.continuousWithinAt) (by simp)
    (fun r hr => (hasDerivAt_inverseSquareModulus hh₁ hr).continuousAt.continuousWithinAt)
    (by simp) (inverseSquareModulus_pos hc hh₁) fun r hr => mul_le_mul_of_nonneg_left
      (div_one_add_le_one_sub_exp_neg (div_nonneg hr.le hh₁.le)) (mul_pos hc hh₁).le

-- The truncated and hyperbolic-secant profiles `1_{s ≤ 1}` and `sech² s` cross: neither
-- dominates the other on `(0, ∞)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example : ∃ s₁ > (0 : ℝ), ∃ s₂ > (0 : ℝ),
    1 / Real.cosh s₁ ^ 2 < (if s₁ ≤ 1 then 1 else 0) ∧
      (if s₂ ≤ 1 then 1 else 0) < 1 / Real.cosh s₂ ^ 2 := by
  refine ⟨1, one_pos, 2, two_pos, ?_, ?_⟩
  · rw [ite_eq_left le_rfl, div_lt_one (by positivity)]
    exact one_lt_pow₀ (Real.one_lt_cosh.2 one_ne_zero) two_ne_zero
  · rw [ite_eq_right (by norm_num)]
    positivity

-- The hyperbolic-secant and exponential profiles `sech² s` and `e^{-s}` cross.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example : ∃ s₁ > (0 : ℝ), ∃ s₂ > (0 : ℝ),
    Real.exp (-s₁) < 1 / Real.cosh s₁ ^ 2 ∧ 1 / Real.cosh s₂ ^ 2 < Real.exp (-s₂) := by
  -- at `s = log 2`, `e^{-s} = 1/2 < 16/25 = sech² s`; at `s = log 4`, `sech² s = 64/289 < 1/4`
  refine ⟨Real.log 2, Real.log_pos one_lt_two, Real.log 4, Real.log_pos (by norm_num), ?_, ?_⟩
  · rw [Real.cosh_eq, Real.exp_neg, Real.exp_log two_pos]
    norm_num
  · rw [Real.cosh_eq, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num

-- The exponential and inverse-square profiles `e^{-s}` and `(1 + s)⁻²` cross.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.4.
example : ∃ s₁ > (0 : ℝ), ∃ s₂ > (0 : ℝ),
    1 / (1 + s₁) ^ 2 < Real.exp (-s₁) ∧ Real.exp (-s₂) < 1 / (1 + s₂) ^ 2 := by
  -- at `s = 1/2`, `(1 + s)⁻² = 4/9 < 1 - s ≤ e^{-s}`; at `s = 6`, `e^{-s} < 1/49` as
  -- `e⁶ ≥ 2⁶ = 64 > 49`
  refine ⟨1 / 2, by norm_num, 6, by norm_num, ?_, ?_⟩
  · calc 1 / (1 + 1 / 2 : ℝ) ^ 2 < -(1 / 2) + 1 := by norm_num
      _ ≤ Real.exp (-(1 / 2)) := Real.add_one_le_exp _
  · rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos 6) (by norm_num),
      show Real.exp 6 = Real.exp 1 ^ 6 by rw [← Real.exp_nat_mul]; norm_num]
    calc ((1 : ℝ) + 6) ^ 2 < 2 ^ 6 := by norm_num
      _ ≤ Real.exp 1 ^ 6 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 6

end RadialModuli

/-! ## State errors and error bounds of the fixed-point flow and the averaged iteration -/

section FixedPointErrorBounds

open Filter Topology

variable {Y : Type*} {m : ℕ}

/-- For `m ≥ 1`, `T_m(x) = x (1 + |x|ᵐ)^{-1/m}` has the derivative `(1 + |x|ᵐ)^{-1-1/m}`. -/
private lemma hasDerivAt_mul_one_add_abs_pow_rpow (hm : 1 ≤ m) (x : ℝ) :
    HasDerivAt (fun z : ℝ => z * (1 + |z| ^ m) ^ (-(1 / (m : ℝ))))
      ((1 + |x| ^ m) ^ (-1 - 1 / (m : ℝ))) x := by
  have hm0 : m ≠ 0 := by omega
  rcases eq_or_ne x 0 with rfl | hx
  · -- at `0` the slope `T_m(z)/z = (1 + |z|ᵐ)^{-1/m}` tends to `1`
    rw [hasDerivAt_iff_tendsto_slope]
    have hw : Continuous fun z : ℝ => (1 + |z| ^ m) ^ (-(1 / (m : ℝ))) :=
      (continuous_const.add (continuous_abs.pow m)).rpow_const fun z =>
        Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + |z| ^ m))
    rw [show (1 + |(0 : ℝ)| ^ m) ^ (-1 - 1 / (m : ℝ)) =
      (1 + |(0 : ℝ)| ^ m) ^ (-(1 / (m : ℝ))) by simp [zero_pow hm0]]
    refine ((hw.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [slope_def_field]
    field_simp [show z ≠ 0 from hz]
    simp
  · -- away from `0`, `|·|` is differentiable with derivative `sign x`
    have hA : 0 < 1 + |x| ^ m := by positivity
    have habs : HasDerivAt (fun z : ℝ => |z|) (SignType.sign x : ℝ) x := by
      refine (((hasDerivAt_id x).const_mul (SignType.sign x : ℝ)).congr_of_eventuallyEq ?_
        ).congr_deriv (mul_one _)
      rcases hx.lt_or_gt with h | h
      · filter_upwards [eventually_lt_nhds h] with z hz
        simp [sign_neg h, abs_of_neg hz]
      · filter_upwards [eventually_gt_nhds h] with z hz
        simp [sign_pos h, abs_of_pos hz]
    have h := (hasDerivAt_id x).mul
      (((habs.pow m).const_add 1).rpow_const (p := -(1 / (m : ℝ)))
        (Or.inl hA.ne'))
    convert h using 1
    · rfl
    simp only [id_eq, one_mul, Pi.pow_apply]
    have hxs : x * (SignType.sign x : ℝ) = |x| := self_mul_sign x
    have hpow : |x| * |x| ^ (m - 1) = |x| ^ m := by
      rw [← pow_succ']; congr 1; omega
    have hsplit : (1 + |x| ^ m) ^ (-(1 / (m : ℝ))) =
        (1 + |x| ^ m) * (1 + |x| ^ m) ^ (-1 - 1 / (m : ℝ)) := by
      rw [show -(1 / (m : ℝ)) = 1 + (-1 - 1 / (m : ℝ)) by ring, rpow_add hA, rpow_one]
    rw [show -(1 / (m : ℝ)) - 1 = -1 - 1 / (m : ℝ) by ring, hsplit]
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm0
    calc (1 + |x| ^ m) ^ (-1 - 1 / (m : ℝ))
        = (1 + |x| ^ m) * (1 + |x| ^ m) ^ (-1 - 1 / (m : ℝ)) +
            (x * (SignType.sign x : ℝ)) * |x| ^ (m - 1) * ((m : ℝ) * -(1 / (m : ℝ))) *
              (1 + |x| ^ m) ^ (-1 - 1 / (m : ℝ)) := by
          rw [hxs, hpow, mul_neg, mul_one_div_cancel hmR]; ring
      _ = _ := by ring

-- For `m ≥ 1`, `T_m(x) = x (1 + |x|ᵐ)^{-1/m}` has the derivative `(1 + |x|ᵐ)^{-1-1/m}`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.26 (ii).
example (hm : 1 ≤ m) (x : ℝ) :
    HasDerivAt (fun z : ℝ => z * (1 + |z| ^ m) ^ (-(1 / (m : ℝ))))
      ((1 + |x| ^ m) ^ (-1 - 1 / (m : ℝ))) x := by
  exact hasDerivAt_mul_one_add_abs_pow_rpow hm x

-- The derivative `(1 + |x|ᵐ)^{-1-1/m}` of `T_m` lies in `(0, 1]`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.26 (ii).
example (x : ℝ) :
    0 < (1 + |x| ^ m) ^ (-1 - 1 / (m : ℝ)) ∧ (1 + |x| ^ m) ^ (-1 - 1 / (m : ℝ)) ≤ 1 := by
  have h1 : 1 ≤ 1 + |x| ^ m := le_add_of_nonneg_right (by positivity)
  exact ⟨by positivity, Real.rpow_le_one_of_one_le_of_nonpos h1 (by
    have : 0 ≤ 1 / (m : ℝ) := by positivity
    linarith)⟩

-- For `m ≥ 1`, `T_m` is nonexpansive.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.26 (ii).
example (hm : 1 ≤ m) :
    LipschitzWith 1 fun z : ℝ => z * (1 + |z| ^ m) ^ (-(1 / (m : ℝ))) := by
  -- the derivative `(1 + |x|ᵐ)^{-1-1/m}` lies in `(0, 1]`
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun x => (hasDerivAt_mul_one_add_abs_pow_rpow hm x).differentiableAt) fun x => ?_
  rw [(hasDerivAt_mul_one_add_abs_pow_rpow hm x).deriv, ← NNReal.coe_le_coe, coe_nnNorm,
    NNReal.coe_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity))
    (by have : 0 ≤ 1 / (m : ℝ) := by positivity
        linarith)

-- For `m ≥ 1`, the only fixed point of `T_m` is `0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.26 (ii).
example (hm : 1 ≤ m) :
    Function.fixedPoints (fun z : ℝ => z * (1 + |z| ^ m) ^ (-(1 / (m : ℝ)))) = {0} := by
  ext z
  simp only [Function.mem_fixedPoints, Function.IsFixedPt, mem_singleton_iff]
  refine ⟨fun h => by_contra fun hz => ?_, fun h => by simp [h]⟩
  -- for `z ≠ 0`, `1 + |z|ᵐ > 1` and the exponent is negative, so the factor is below `1`
  have hlt : (1 + |z| ^ m) ^ (-(1 / (m : ℝ))) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (lt_add_of_pos_right _ (pow_pos (abs_pos.2 hz) m))
      (neg_lt_zero.2 (by have : (1 : ℝ) ≤ m := by exact_mod_cast hm
                         positivity))
  have := mul_left_cancel₀ hz (h.trans (mul_one z).symm)
  exact hlt.ne this

/-- For `x > 0`, `(x ^ m)⁻¹ ≤ a` gives `a^{-1/m} ≤ x`. -/
private lemma rpow_neg_inv_le_of_inv_pow_le {x a : ℝ} (hm : 1 ≤ m) (hx : 0 < x)
    (h : (x ^ m)⁻¹ ≤ a) : a ^ (-(1 / (m : ℝ))) ≤ x := by
  have hm0 : m ≠ 0 := by omega
  calc a ^ (-(1 / (m : ℝ))) ≤ ((x ^ m)⁻¹) ^ (-(1 / (m : ℝ))) :=
        rpow_le_rpow_of_nonpos (by positivity) h
          (neg_nonpos.2 (by positivity))
    _ = x := by
      rw [inv_rpow (by positivity), rpow_neg (by positivity), inv_inv, one_div,
        pow_rpow_inv_natCast hx.le hm0]

/-- From `x(0) = 1`, the fixed-point flow of `T_m` stays above `(1 + t)^{-1/m}`. -/
private lemma one_add_rpow_le_of_isTrajectoryOn {s : ContinuousSystem ℝ Unit Y} {x : ℝ → ℝ}
    (hm : 1 ≤ m)
    (hF : ∀ t z, s.F t z () = z * (1 + |z| ^ m) ^ (-(1 / (m : ℝ))) - z)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hx₀ : x 0 = 1) :
    ∀ t ∈ Ici 0, (1 + t) ^ (-(1 / (m : ℝ))) ≤ x t := by
  have hm0 : m ≠ 0 := by omega
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  -- the factor `w(z) = (1 + |z|ᵐ)^{-1/m}` lies in `(0, 1]`
  have hw : ∀ z : ℝ, 0 < (1 + |z| ^ m) ^ (-(1 / (m : ℝ))) ∧
      (1 + |z| ^ m) ^ (-(1 / (m : ℝ))) ≤ 1 := fun z =>
    ⟨by positivity, rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity))
      (neg_nonpos.2 (by positivity))⟩
  intro t ht
  have htraj := hx.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)
  -- `|ẋ| ≤ |x|`, so `|x(τ)| ≥ e^{-τ}` and the trajectory stays positive
  have hpos : ∀ τ ∈ Icc 0 t, 0 < x τ := by
    have hne : ∀ τ ∈ Icc 0 t, x τ ≠ 0 := fun τ hτ => by
      have := (htraj.norm_exp_bounds (x_c := 0) (L := 1) (Eventually.of_forall fun r _ => by
        rw [ContinuousSystem.vectorField_apply, hF, sub_zero, one_mul, Real.norm_eq_abs,
          Real.norm_eq_abs, show x r * (1 + |x r| ^ m) ^ (-(1 / (m : ℝ))) - x r =
            -(x r * (1 - (1 + |x r| ^ m) ^ (-(1 / (m : ℝ))))) by ring, abs_neg, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (by
          rw [abs_of_nonneg (sub_nonneg.2 (hw _).2)]; linarith [(hw (x r)).1])) hτ).1
      simp only [sub_zero, hx₀, norm_one, one_mul] at this
      exact norm_pos_iff.1 ((exp_pos _).trans_le this)
    intro τ hτ
    by_contra hneg
    obtain ⟨σ, hσ, hσ0⟩ := intermediate_value_Icc' hτ.1
      ((htraj.continuousOn ordConnected_Icc).mono (Icc_subset_Icc_right hτ.2))
      ⟨not_lt.1 hneg, by rw [hx₀]; exact zero_le_one⟩
    exact hne σ ⟨hσ.1, hσ.2.trans hτ.2⟩ hσ0
  -- `V(z) = (zᵐ)⁻¹` grows at rate at most `1` along the trajectory
  have hV : ∀ z : ℝ, 0 < z → HasDerivAt (fun y : ℝ => (y ^ m)⁻¹)
      (-((m : ℝ) * z ^ (m - 1)) / (z ^ m) ^ 2) z := fun z hz =>
    (hasDerivAt_pow m z).inv (pow_ne_zero _ hz.ne')
  have hle := htraj.sub_le_integral_of_fderiv_le (V := fun y : ℝ => (y ^ m)⁻¹) (D := Ioi 0) ht
    (((contDiffOn_id.pow m).inv fun z hz => pow_ne_zero _ (ne_of_gt hz)).locallyLipschitzOn
      (convex_Ioi 0)) hpos
    (Eventually.of_forall fun τ hτ => (hV _ (hpos τ (Ioo_subset_Icc_self hτ))).differentiableAt)
    (h := fun _ => 1) intervalIntegrable_const (Eventually.of_forall fun τ hτ => by
      have hz := hpos τ (Ioo_subset_Icc_self hτ)
      set z := x τ
      set w := (1 + |z| ^ m) ^ (-(1 / (m : ℝ))) with hwdef
      rw [(hV z hz).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply,
        ContinuousSystem.vectorField_apply, hF, smul_eq_mul]
      -- Bernoulli: `(1 + u)^{1/m} ≤ 1 + u/m`, so `m (1 - w) ≤ u` with `u = zᵐ`
      have hu : 0 ≤ z ^ m := by positivity
      have hb : m * (1 - w) ≤ z ^ m := by
        have ha := rpow_one_add_le_one_add_mul_self (s := z ^ m) (by linarith)
          (p := 1 / (m : ℝ)) (by positivity) (div_le_one_of_le₀ hmR (by positivity))
        have ha1 : 1 ≤ (1 + z ^ m) ^ (1 / (m : ℝ)) :=
          one_le_rpow (le_add_of_nonneg_right hu) (by positivity)
        have hwa : w * (1 + z ^ m) ^ (1 / (m : ℝ)) = 1 := by
          rw [hwdef, abs_of_pos hz, rpow_neg (by positivity), inv_mul_cancel₀ (by positivity)]
        have : (m : ℝ) * ((1 + z ^ m) ^ (1 / (m : ℝ)) - 1) ≤ z ^ m := by
          have := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ m)
          field_simp at this ⊢
          linarith
        nlinarith [(hw z).1]
      have hzm : 0 < z ^ m := by positivity
      have hzm1 : z * z ^ (m - 1) = z ^ m := by rw [← pow_succ']; congr 1; omega
      rw [show (z * w - z) * (-((m : ℝ) * z ^ (m - 1)) / (z ^ m) ^ 2) =
          (m * (1 - w)) * (z * z ^ (m - 1)) / (z ^ m) ^ 2 by ring, hzm1, sq,
        mul_div_mul_right _ _ hzm.ne', div_le_one hzm]
      exact hb)
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, hx₀, one_pow,
    inv_one] at hle
  exact rpow_neg_inv_le_of_inv_pow_le hm (hpos t ⟨ht, le_rfl⟩) (by linarith)

/-- From `x(0) = 1`, the averaged iteration of `T_m` stays above `(1 + α k)^{-1/m}`. -/
private lemma one_add_mul_rpow_le_of_isTrajectory {s : DiscreteSystem ℝ Unit Y} {x : ℕ → ℝ}
    {α : ℝ}
    (hm : 1 ≤ m)
    (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1)
    (hF : ∀ k z, s.F k z () = (1 - α) * z + α * (z * (1 + |z| ^ m) ^ (-(1 / (m : ℝ)))))
    (hx : s.IsTrajectory (fun _ => ()) x)
    (hx₀ : x 0 = 1) :
    ∀ k : ℕ, (1 + α * k) ^ (-(1 / (m : ℝ))) ≤ x k := by
  -- by Jensen's inequality for `c ↦ c⁻ᵐ`, `x(k+1)⁻ᵐ ≤ x(k)⁻ᵐ + α`
  have key : ∀ k : ℕ, 0 < x k ∧ (x k ^ m)⁻¹ ≤ 1 + α * k := by
    intro k
    induction k with
    | zero => simp [hx₀]
    | succ k ih =>
      obtain ⟨hpos, hle⟩ := ih
      set z := x k
      set w := (1 + |z| ^ m) ^ (-(1 / (m : ℝ))) with hwdef
      have hA : 0 < 1 + z ^ m := by positivity
      have hw0 : 0 < w := by positivity
      have hc0 : 0 < (1 - α) * 1 + α * w := by
        rcases hα₀.eq_or_lt with h | h
        · rw [← h]; norm_num
        · nlinarith
      have hstep : x (k + 1) = z * ((1 - α) * 1 + α * w) := by
        rw [hx k, DiscreteSystem.vectorField_apply, hF]; ring
      have hwm : (w ^ m)⁻¹ = 1 + z ^ m := by
        rw [hwdef, abs_of_pos hpos, ← rpow_mul_natCast hA.le,
          neg_mul, one_div_mul_cancel (by exact_mod_cast (show m ≠ 0 by omega)), rpow_neg_one,
          inv_inv]
      have hconv := (convexOn_zpow (𝕜 := ℝ) (-(m : ℤ))).2 (mem_Ioi.2 one_pos) (mem_Ioi.2 hw0)
        (sub_nonneg.2 hα₁) hα₀ (by ring)
      simp only [zpow_neg, zpow_natCast, one_pow, inv_one, smul_eq_mul] at hconv
      rw [hwm] at hconv
      refine ⟨by rw [hstep]; positivity, ?_⟩
      rw [hstep, mul_pow, mul_inv]
      calc (z ^ m)⁻¹ * (((1 - α) * 1 + α * w) ^ m)⁻¹
          ≤ (z ^ m)⁻¹ * ((1 - α) * 1 + α * (1 + z ^ m)) := by gcongr
        _ = (z ^ m)⁻¹ + α := by field_simp; ring
        _ ≤ 1 + α * ↑(k + 1) := by push_cast; linarith
  exact fun k => rpow_neg_inv_le_of_inv_pow_le hm (key k).1 (key k).2

-- From `x(0) = 1`, the fixed-point flow `ẋ = T_m(x) - x` satisfies `x(t) ≥ (1 + t)^{-1/m}`:
-- by Bernoulli's inequality, `d/dt x(t)^{-m} ≤ 1`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.26 (ii).
example {s : ContinuousSystem ℝ Unit Y} {x : ℝ → ℝ}
    (hm : 1 ≤ m)
    (hF : ∀ t z, s.F t z () = z * (1 + |z| ^ m) ^ (-(1 / (m : ℝ))) - z)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hx₀ : x 0 = 1) :
    ∀ t ∈ Ici 0, (1 + t) ^ (-(1 / (m : ℝ))) ≤ x t := by
  exact one_add_rpow_le_of_isTrajectoryOn hm hF hx hx₀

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
  exact one_add_mul_rpow_le_of_isTrajectory hm hα₀ hα₁ hF hx hx₀

-- Both lower bounds tend to `1` as `m → ∞`, for fixed `t` (`a = t`) or `k` (`a = α k`).
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.26 (ii).
example {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun m : ℕ => (1 + a) ^ (-(1 / (m : ℝ)))) atTop (𝓝 1) := by
  have h : Tendsto (fun m : ℕ => -(1 / (m : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  have := ((continuous_const_rpow (show (1 + a) ≠ 0 by positivity)).tendsto 0).comp h
  rw [Real.rpow_zero] at this
  exact this

-- For `T = ℓ id`, `ℓ < 1`, the linear error bound with `σ = 1 - ℓ` holds with equality.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.26 (iii).
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ℓ : ℝ}
    (hℓ : ℓ < 1)
    (y : E) :
    ‖ℓ • y - y‖ = (1 - ℓ) * infDist y (Function.fixedPoints fun z : E => ℓ • z) := by
  have hfix : (Function.fixedPoints fun z : E => ℓ • z) = {0} := by
    ext z
    simp only [Function.mem_fixedPoints, Function.IsFixedPt, mem_singleton_iff]
    refine ⟨fun h => ?_, fun h => by simp [h]⟩
    have : (ℓ - 1) • z = 0 := by rw [sub_smul, one_smul, h, sub_self]
    exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hℓ.ne)
  rw [hfix, infDist_singleton, dist_zero_right,
    show ℓ • y - y = (ℓ - 1) • y by rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs,
    abs_of_neg (by linarith), neg_sub]

-- The rotation constant `σ = 2 sin(θ/2)`, `θ ∈ (0, 2π)`, takes every value in `(0, 2]`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.26 (iii).
example : ∀ σ ∈ Ioc (0 : ℝ) 2, ∃ θ ∈ Ioo 0 (2 * π), 2 * sin (θ / 2) = σ := by
  rintro σ ⟨h0, h2⟩
  refine ⟨2 * arcsin (σ / 2), ⟨by have := arcsin_pos.2 (by positivity : 0 < σ / 2); linarith,
    ?_⟩, ?_⟩
  · have := arcsin_le_pi_div_two (σ / 2)
    linarith [pi_pos]
  · rw [mul_div_cancel_left₀ _ two_ne_zero, sin_arcsin (by linarith) (by linarith)]
    ring

-- The fixed-point flow of the soft-thresholding map `T(x) = x - sat_δ(x)` is `ẋ = -sat_δ(x)`,
-- the saturated flow `ẋ = -c sat_δ(x)` with `c = 1`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.8 (v).
example (δ z : ℝ) : (z - symmetricSaturation δ z) - z = -1 * symmetricSaturation δ z := by
  ring

-- The averaged iteration of the soft-thresholding map with `α = 1 - q` is
-- `x⁺ = x - (1 - q) sat_δ(x)`, the saturated map `x⁺ = x - (1 - q) c sat_δ(x)` with `c = 1`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.8 (v).
example (δ q z : ℝ) :
    (1 - (1 - q)) * z + (1 - q) * (z - symmetricSaturation δ z) =
      z - (1 - q) * symmetricSaturation δ z := by
  ring

-- For `δ > 0`, no estimate `|x(t)| ≤ M e^{-ct} |x(0)|`, `c > 0`, with `M` and `c` independent of
-- `x(0)`, holds along the fixed-point flow `ẋ = -sat_δ(x)` of the soft-thresholding map, whose
-- fixed-point set is `{0}`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.26 (iii).
example {s : ContinuousSystem ℝ Unit Y} {δ : ℝ}
    (hδ : 0 < δ)
    (hF : ∀ t z, s.F t z () = -symmetricSaturation δ z) :
    ¬ ∃ M c : ℝ, 0 < c ∧ ∀ x : ℝ → ℝ, s.IsTrajectoryOn (fun _ => ()) x (Ici 0) →
      ∀ t ∈ Ici 0, |x t| ≤ M * Real.exp (-c * t) * |x 0| := by
  rintro ⟨M, c, hc, hM⟩
  -- a time `T` at which the bound has fallen below `1/2`
  have hlim : Tendsto (fun t => M * Real.exp (-c * t)) atTop (𝓝 0) := by
    simpa using ((tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hc)).const_mul M)
  obtain ⟨T, hT, hT0⟩ := ((hlim.eventually (gt_mem_nhds one_half_pos)).and
    (eventually_ge_atTop 0)).exists
  -- from `R = 2δ(T + 1)` the trajectory `led(t; R, δ, 1)` is still `R - δT > R/2` at `T`
  set R := 2 * δ * (T + 1) with hR
  have hR0 : 0 < R := by positivity
  have htraj : s.IsTrajectoryOn (fun _ => ()) (fun t => linearExponentialDecay t R δ 1) (Ici 0) :=
    (isTrajectoryOn_linearExponentialDecay hR0.le hδ one_pos).congr_vectorField fun τ _ => by
      simp [hF]
  have hval : linearExponentialDecay T R δ 1 = R - δ * T := by
    have hle : T ≤ max 0 ((R / δ - 1) / 1) := by
      refine le_max_of_le_right ?_
      rw [hR, div_one, show 2 * δ * (T + 1) / δ = 2 * (T + 1) by field_simp]
      linarith
    dsimp only [linearExponentialDecay]
    rw [ite_eq_left hle]
    ring
  have hhalf : R / 2 < R - δ * T := by rw [hR]; linarith
  -- so `R - δT ≤ M e^{-cT} R < R / 2`, a contradiction
  have := hM _ htraj T hT0
  rw [hval, linearExponentialDecay_zero, abs_of_pos hR0, abs_of_pos (by linarith)] at this
  linarith [mul_lt_mul_of_pos_right hT hR0]

-- The map `x ↦ x / (1 + |x|)` has the residual `x² / (1 + |x|)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.26 (iii).
example (z : ℝ) : |z / (1 + |z|) - z| = z ^ 2 / (1 + |z|) := by
  have hpos : 0 < 1 + |z| := by positivity
  rw [show z / (1 + |z|) - z = -(z * |z|) / (1 + |z|) by field_simp; ring, abs_div, abs_neg,
    abs_mul, abs_abs, abs_of_pos hpos, ← sq, sq_abs]

-- The map `x ↦ x / (1 + |x|)` satisfies no linear error bound on any neighborhood of its fixed
-- point `0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.26 (iii).
example : ∀ σ > 0, ∀ U ∈ 𝓝 (0 : ℝ), ¬ ∀ y ∈ U,
    σ * infDist y (Function.fixedPoints fun z : ℝ => z / (1 + |z|)) ≤ ‖y / (1 + |y|) - y‖ := by
  intro σ hσ U hU h
  have hfix : (Function.fixedPoints fun z : ℝ => z / (1 + |z|)) = {0} := by
    ext z
    simp only [Function.mem_fixedPoints, Function.IsFixedPt, mem_singleton_iff]
    refine ⟨fun hz => ?_, fun hz => by simp [hz]⟩
    rw [div_eq_iff (by positivity)] at hz
    have : z * |z| = 0 := by linarith
    simpa using this
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  set y := min (ε / 2) (σ / 2) with hy
  have hy0 : 0 < y := by positivity
  have hyU : y ∈ U := hεU (by
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hy0]
    exact (min_le_left _ _).trans_lt (half_lt_self hε))
  have := h y hyU
  rw [hfix, infDist_singleton, dist_zero_right, Real.norm_eq_abs, Real.norm_eq_abs,
    show y / (1 + |y|) - y = -(y * |y|) / (1 + |y|) by field_simp; ring, abs_of_pos hy0,
    abs_div, abs_neg, abs_mul, abs_of_pos hy0, abs_of_pos (by positivity : 0 < 1 + y),
    le_div_iff₀ (by positivity)] at this
  have hyσ : y ≤ σ / 2 := min_le_right _ _
  nlinarith [mul_pos hσ hy0, mul_pos hy0 hy0]

-- From `x(0) = 1`, the fixed-point flow of `x ↦ x / (1 + |x|)` does not converge exponentially.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.26 (iii).
example {s : ContinuousSystem ℝ Unit Y} {x : ℝ → ℝ}
    (hF : ∀ t z, s.F t z () = z / (1 + |z|) - z)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (hx₀ : x 0 = 1) :
    ¬ ∃ M c : ℝ, 0 < c ∧ ∀ t ∈ Ici 0, |x t| ≤ M * Real.exp (-c * t) := by
  rintro ⟨M, c, hc, hM⟩
  -- `x ↦ x / (1 + |x|)` is `T₁`, so `x(t) ≥ (1 + t)⁻¹`
  have hlow := one_add_rpow_le_of_isTrajectoryOn (m := 1) le_rfl (fun t z => by
    rw [hF, Nat.cast_one, div_one, pow_one, rpow_neg_one, div_eq_mul_inv]) hx hx₀
  simp only [Nat.cast_one, div_one, rpow_neg_one] at hlow
  -- while `M (1 + t) e^{-ct} → 0`
  have hlim : Tendsto (fun t => M * (Real.exp (-c * t) + c⁻¹ * ((c * t) ^ 1 *
      Real.exp (-(c * t))))) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop hc)
    have h2 := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
    simpa using ((h2.add (h1.const_mul c⁻¹)).const_mul M)
  obtain ⟨t, ht, ht0⟩ := ((hlim.eventually (gt_mem_nhds one_pos)).and
    (eventually_ge_atTop 0)).exists
  have h1 := (hlow t ht0).trans ((le_abs_self _).trans (hM t ht0))
  rw [inv_le_iff_one_le_mul₀ (by linarith : (0 : ℝ) < 1 + t)] at h1
  have : M * (Real.exp (-c * t) + c⁻¹ * ((c * t) ^ 1 * Real.exp (-(c * t)))) =
      (1 + t) * (M * Real.exp (-c * t)) := by
    field_simp
  linarith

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
  rintro ⟨M, q, hq, hM⟩
  -- `x ↦ x / (1 + |x|)` is `T₁`, so `x(k) ≥ (1 + α k)⁻¹ > 0`
  have hlow := one_add_mul_rpow_le_of_isTrajectory (m := 1) le_rfl hα₀ hα₁ (fun k z => by
    rw [hF, Nat.cast_one, div_one, pow_one, rpow_neg_one, div_eq_mul_inv]) hx hx₀
  simp only [Nat.cast_one, div_one, rpow_neg_one] at hlow
  have hbound : ∀ k : ℕ, 1 ≤ M * ((1 + α * k) * q ^ k) := fun k => by
    have hk : 0 < 1 + α * k := by positivity
    have := (hlow k).trans ((le_abs_self _).trans (hM k))
    rw [inv_le_iff_one_le_mul₀ hk] at this
    linarith
  -- `q > 0`: `M q > 0` and `M q² > 0`
  have hq0 : 0 < q := by
    have h1 : 0 < M * q * (1 + α) := by
      linarith [hbound 1, show M * ((1 + α * ((1 : ℕ) : ℝ)) * q ^ 1) = M * q * (1 + α) by
        push_cast; ring]
    have h2 : 0 < M * q * ((1 + α * 2) * q) := by
      linarith [hbound 2, show M * ((1 + α * ((2 : ℕ) : ℝ)) * q ^ 2) =
        M * q * ((1 + α * 2) * q) by push_cast; ring]
    have hMq := pos_of_mul_pos_left h1 (by positivity)
    exact pos_of_mul_pos_right (pos_of_mul_pos_right h2 hMq.le) (by positivity)
  -- while `(1 + α k) qᵏ → 0`
  have hlim : Tendsto (fun k : ℕ => M * ((1 + α * k) * q ^ k)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq).add
      ((tendsto_self_mul_const_pow_of_lt_one hq0.le hq).const_mul α)
    simpa [add_mul, mul_assoc] using this.const_mul M
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds one_pos)).exists
  linarith [hbound k]

end FixedPointErrorBounds
