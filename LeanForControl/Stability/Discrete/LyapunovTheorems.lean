/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import LeanForControl.Analysis.PositiveDefinite
public import LeanForControl.Stability.Discrete.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Architect

/-!
# `Stability.Discrete.LyapunovTheorems` — Lyapunov's direct method in discrete time

Lyapunov's theorems for a time-invariant input-free discrete-time system, a
`DiscreteSystem E Unit Y` with `s.F k x () = f x`, writing `ΔV(x) = V(f x) - V x`:

* `uniformlyStable_of_lyapunov` — `V` positive definite and `ΔV ≤ 0` near `x_eq`;
* `locallyAsymptoticallyStable_of_lyapunov` — `V` positive definite and `ΔV < 0` near `x_eq`;
* `globallyAsymptoticallyStable_of_lyapunov` — the same globally, with compact sublevel sets;
* `locallyExponentiallyStable_of_lyapunov`, `globallyExponentiallyStable_of_lyapunov` —
  `c₁ ‖x - x_eq‖ᵖ ≤ V x ≤ c₂ ‖x - x_eq‖ᵖ` and `ΔV ≤ -c₃ V`.

Each has a version relative to a set `C` that `f` maps into itself (`uniformlyStableOn_of_lyapunov`,
…, `globallyExponentiallyStableOn_of_lyapunov`): the hypotheses are asked only on `C`, near `x_eq`
within `C` for the local ones, and the conclusions are the `…On C` notions.  The stability and
local asymptotic versions ask `C` closed; the global asymptotic one asks `x_eq ∈ C`.  The
theorems above are the case `C = univ`.

For a time-invariant system the bound in the stability theorem does not depend on the initial
time, so it concludes `UniformlyStable`.

`IsWeakLyapunovFunctionOn` is a weak Lyapunov function for a set `S` within `C`: continuous and
nonnegative on `C`, zero exactly on `S`, and nonincreasing along the trajectory segments in `C`.

Reference: Jungers and van de Wouw, *Discrete-time nonlinear control systems*, Encyclopedia of
Systems and Control Engineering (2026), Theorem 2.

## Proof structure

Each theorem is proved first for the iterates `f^[n] x₀`, then transferred to trajectories: a
trajectory from `k₀` is `x(k) = f^[k - k₀] (x(k₀))` (`DiscreteSystem.IsTrajectoryOn.eq_iterate`).

## Continuity of `f`

The reference assumes no continuity of `f`, but every theorem except global exponential
stability needs some.

* **Stability and local exponential stability: continuity at `x_eq`.**  A discrete-time
  trajectory can jump from inside a small ball to far outside it in one step without crossing
  the sphere in between, and nothing in `ΔV ≤ 0` prevents that.  On `ℝ`, with
  `V x = x² / (1 + x⁴)` and `f x = 1 / x²` for `0 < |x| < 1` (`f x = x` otherwise), `V` is
  positive definite and `ΔV ≤ 0` everywhere, yet `x₀ = 10⁻³` jumps to `x₁ = 10⁶`.
* **Asymptotic stability: continuity near `x_eq`, or everywhere.**  `ΔV < 0` gives no rate of
  decrease, so the proof passes to a cluster point `y` of the trajectory and needs
  `V (f y) = V y` there; without continuity at `y` a trajectory can stall where `V` would
  otherwise keep decreasing.

The exponent `p` only needs to be positive; the reference asks for `p ≥ 1`.
-/

@[expose] public section

open Filter Topology Metric Set

namespace DiscreteSystem

variable {E Y : Type*} [NormedAddCommGroup E]

/-! ## From iterates to trajectories -/

omit [NormedAddCommGroup E] in
/-- A trajectory of a time-invariant system from `k₀` is the iterate sequence of its initial
state. -/
private lemma eq_iterate_sub {s : DiscreteSystem E Unit Y} {f : E → E}
    (hF : ∀ k x, s.F k x () = f x) {x : ℕ → E} {k₀ : ℕ}
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici k₀)) {k : ℕ} (hk : k₀ ≤ k) :
    x k = f^[k - k₀] (x k₀) := by
  have h := hx.eq_iterate (f := f) (fun k y => hF k y) (k - k₀)
  rwa [Nat.add_sub_cancel' hk] at h

/-- Convergence of the iterates from `x(k₀)` is convergence of the trajectory. -/
private lemma tendsto_of_iterate {f : E → E} {x : ℕ → E} {k₀ : ℕ} {L : E}
    (h_eq : ∀ k, k₀ ≤ k → x k = f^[k - k₀] (x k₀))
    (h : Tendsto (fun n => f^[n] (x k₀)) atTop (𝓝 L)) : Tendsto x atTop (𝓝 L) := by
  refine (h.comp (tendsto_sub_atTop_nat k₀)).congr' ?_
  filter_upwards [eventually_ge_atTop k₀] with k hk
  exact (h_eq k hk).symm

/-! ## Geometric decay from a Lyapunov sandwich -/

/-- Taking `p`-th roots in a Lyapunov sandwich: `c₁ yᵖ ≤ qᵏ c₂ zᵖ` gives
`y ≤ (c₂ / c₁)^(1/p) (q^(1/p))ᵏ z`. -/
private lemma le_of_rpow_sandwich {c₁ c₂ p q y z : ℝ} (k : ℕ) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (hp : 0 < p) (hq : 0 ≤ q) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : c₁ * y ^ p ≤ q ^ k * (c₂ * z ^ p)) :
    y ≤ (c₂ / c₁) ^ p⁻¹ * (q ^ p⁻¹) ^ k * z := by
  -- Step 1. Divide by `c₁`: `yᵖ ≤ (c₂ / c₁) qᵏ zᵖ`.
  have h_pow : y ^ p ≤ c₂ / c₁ * q ^ k * z ^ p := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc₁]
    linarith
  -- Step 2. `(qᵏ)^(1/p) = (q^(1/p))ᵏ`.
  have h_comm : (q ^ k) ^ p⁻¹ = (q ^ p⁻¹) ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hq, ← Real.rpow_mul hq,
      mul_comm]
  -- Step 3. Take `p`-th roots of both sides.
  calc y = (y ^ p) ^ p⁻¹ := (Real.rpow_rpow_inv hy hp.ne').symm
    _ ≤ (c₂ / c₁ * q ^ k * z ^ p) ^ p⁻¹ :=
      Real.rpow_le_rpow (by positivity) h_pow (by positivity)
    _ = (c₂ / c₁) ^ p⁻¹ * (q ^ p⁻¹) ^ k * z := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity)
        (by positivity), h_comm, Real.rpow_rpow_inv hz hp.ne']

/-- `ΔV ≤ -c₃ V` is the one-step contraction `V (f x) ≤ (1 - c₃) V x`. -/
private lemma le_one_sub_mul_of_deltaV {a b c₃ : ℝ} (h : a - b ≤ -c₃ * b) :
    a ≤ (1 - c₃) * b := by
  linarith

/-! ## The theorems for iterates -/

/-- Global exponential stability of the iterates from a forward invariant set `C`. -/
private lemma iterate_globallyExponentiallyStable {f : E → E} {C : Set E} {x_eq : E}
    {V : E → ℝ} {c₁ c₂ c₃ p : ℝ} (hC : MapsTo f C C) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hp : 0 < p) (hc₃ : 0 < c₃) (hc₃_lt : c₃ < 1)
    (hV_lower : ∀ x ∈ C, c₁ * ‖x - x_eq‖ ^ p ≤ V x)
    (hV_upper : ∀ x ∈ C, V x ≤ c₂ * ‖x - x_eq‖ ^ p)
    (hΔV : ∀ x ∈ C, V (f x) - V x ≤ -c₃ * V x) :
    ∃ C₀ > 0, ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ x₀ ∈ C, ∀ k : ℕ, ‖f^[k] x₀ - x_eq‖ ≤ C₀ * ρ ^ k * ‖x₀ - x_eq‖ := by
  set q := 1 - c₃ with hq_def
  have hq_pos : 0 < q := by linarith
  -- Step 1. `V(x_k) ≤ qᵏ V(x₀)`, by induction on `k`; the iterates stay in `C`.
  have hV_iter : ∀ x₀ ∈ C, ∀ k : ℕ, V (f^[k] x₀) ≤ q ^ k * V x₀ := by
    intro x₀ hx₀ k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      calc V (f (f^[k] x₀)) ≤ q * V (f^[k] x₀) :=
            le_one_sub_mul_of_deltaV (hΔV _ (hC.iterate k hx₀))
        _ ≤ q * (q ^ k * V x₀) := by gcongr
        _ = q * q ^ k * V x₀ := by ring
  -- Step 2. Sandwich and take `p`-th roots.
  refine ⟨(c₂ / c₁) ^ p⁻¹, Real.rpow_pos_of_pos (div_pos (hc₁.trans_le hc₁₂) hc₁) _,
    q ^ p⁻¹, Real.rpow_pos_of_pos hq_pos _,
    Real.rpow_lt_one hq_pos.le (by linarith) (inv_pos.mpr hp), fun x₀ hx₀ k => ?_⟩
  have h_sandwich : c₁ * ‖f^[k] x₀ - x_eq‖ ^ p ≤ q ^ k * (c₂ * ‖x₀ - x_eq‖ ^ p) :=
    (hV_lower _ (hC.iterate k hx₀)).trans
      ((hV_iter x₀ hx₀ k).trans (by gcongr; exact hV_upper x₀ hx₀))
  exact le_of_rpow_sandwich k hc₁ (hc₁.le.trans hc₁₂) hp hq_pos.le (norm_nonneg _)
    (norm_nonneg _) h_sandwich

/-- Local exponential stability of the iterates from a forward invariant set `C`. -/
private lemma iterate_locallyExponentiallyStable {f : E → E} {C : Set E} {x_eq : E}
    {V : E → ℝ} {D : Set E} {c₁ c₂ c₃ p : ℝ} (hC : MapsTo f C C) (hD : D ∈ 𝓝[C] x_eq)
    (hf_eq : f x_eq = x_eq) (hf_cont : ContinuousWithinAt f C x_eq) (hc₁ : 0 < c₁)
    (hc₁₂ : c₁ ≤ c₂) (hp : 0 < p) (hc₃ : 0 < c₃) (hc₃_lt : c₃ < 1)
    (hV_lower : ∀ x ∈ D, c₁ * ‖x - x_eq‖ ^ p ≤ V x)
    (hV_upper : ∀ x ∈ D, V x ≤ c₂ * ‖x - x_eq‖ ^ p)
    (hΔV : ∀ x ∈ D, V (f x) - V x ≤ -c₃ * V x) :
    ∃ δ > 0, ∃ C₀ > 0, ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ x₀ ∈ C, ‖x₀ - x_eq‖ ≤ δ →
      ∀ k : ℕ, ‖f^[k] x₀ - x_eq‖ ≤ C₀ * ρ ^ k * ‖x₀ - x_eq‖ := by
  set q := 1 - c₃ with hq_def
  have hq_pos : 0 < q := by linarith
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  -- Step 1. A radius `r₀` such that `B(x_eq, r₀) ∩ C ⊆ D` and `f (B(x_eq, r₀) ∩ C) ⊆ D`.
  obtain ⟨r, hr, h_ball_D⟩ := Metric.mem_nhdsWithin_iff.mp hD
  obtain ⟨r', hr', h_step⟩ := Metric.continuousWithinAt_iff.mp hf_cont r hr
  set r₀ := min r r' with hr₀_def
  have hr₀ : 0 < r₀ := lt_min hr hr'
  have h_mem_D : ∀ x ∈ C, ‖x - x_eq‖ < r₀ → x ∈ D := fun x hxC hx =>
    h_ball_D ⟨mem_ball_iff_norm.mpr (hx.trans_le (min_le_left _ _)), hxC⟩
  have h_step_D : ∀ x ∈ C, ‖x - x_eq‖ < r₀ → f x ∈ D := fun x hxC hx => by
    have h := h_step hxC (by rw [dist_eq_norm]; exact hx.trans_le (min_le_right _ _))
    rw [hf_eq] at h
    exact h_ball_D ⟨h, hC hxC⟩
  -- Step 2. The constants `C₀ = (c₂ / c₁)^(1/p) ≥ 1`, `ρ = q^(1/p) < 1` and `δ = r₀ / (2C₀)`.
  set C₀ := (c₂ / c₁) ^ p⁻¹ with hC₀_def
  set ρ := q ^ p⁻¹ with hρ_def
  have hC₀_one : 1 ≤ C₀ := Real.one_le_rpow ((one_le_div hc₁).mpr hc₁₂) (inv_pos.mpr hp).le
  have hC₀_pos : 0 < C₀ := one_pos.trans_le hC₀_one
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hq_pos _
  have hρ_lt : ρ < 1 := Real.rpow_lt_one hq_pos.le (by linarith) (inv_pos.mpr hp)
  set δ := r₀ / (2 * C₀) with hδ_def
  have hδ_pos : 0 < δ := div_pos hr₀ (by positivity)
  have hC₀δ : C₀ * δ = r₀ / 2 := by rw [hδ_def]; field_simp
  have hδ_lt : δ < r₀ := by
    calc δ ≤ C₀ * δ := le_mul_of_one_le_left hδ_pos.le hC₀_one
      _ = r₀ / 2 := hC₀δ
      _ < r₀ := half_lt_self hr₀
  -- Step 3. From a `δ`-start in `C` the iterates stay in `B(x_eq, r₀) ∩ C` and `V` contracts
  -- by `q`.
  have h_traj : ∀ x₀ ∈ C, ‖x₀ - x_eq‖ ≤ δ → ∀ k : ℕ,
      ‖f^[k] x₀ - x_eq‖ < r₀ ∧ V (f^[k] x₀) ≤ q ^ k * V x₀ := by
    intro x₀ hx₀C hx₀ k
    have hx₀_D : x₀ ∈ D := h_mem_D x₀ hx₀C (hx₀.trans_lt hδ_lt)
    induction k with
    | zero => exact ⟨by simpa using hx₀.trans_lt hδ_lt, by simp⟩
    | succ k ih =>
      obtain ⟨h_in, h_V⟩ := ih
      have h_kC : f^[k] x₀ ∈ C := hC.iterate k hx₀C
      rw [Function.iterate_succ_apply']
      -- the decrease applies at `x_k ∈ D`
      have h_V_succ : V (f (f^[k] x₀)) ≤ q ^ (k + 1) * V x₀ := by
        rw [pow_succ']
        calc V (f (f^[k] x₀)) ≤ q * V (f^[k] x₀) :=
              le_one_sub_mul_of_deltaV (hΔV _ (h_mem_D _ h_kC h_in))
          _ ≤ q * (q ^ k * V x₀) := by gcongr
          _ = q * q ^ k * V x₀ := by ring
      -- `x_{k+1} = f x_k ∈ D`, so the sandwich bounds its distance by `C₀ ρ^(k+1) δ ≤ r₀ / 2`
      have h_sandwich : c₁ * ‖f (f^[k] x₀) - x_eq‖ ^ p ≤ q ^ (k + 1) * (c₂ * ‖x₀ - x_eq‖ ^ p) :=
        (hV_lower _ (h_step_D _ h_kC h_in)).trans
          (h_V_succ.trans (by gcongr; exact hV_upper x₀ hx₀_D))
      have h_dist := le_of_rpow_sandwich (k + 1) hc₁ hc₂.le hp hq_pos.le (norm_nonneg _)
        (norm_nonneg _) h_sandwich
      refine ⟨?_, h_V_succ⟩
      calc ‖f (f^[k] x₀) - x_eq‖ ≤ C₀ * ρ ^ (k + 1) * ‖x₀ - x_eq‖ := h_dist
        _ ≤ C₀ * 1 * δ := by
          gcongr
          exact pow_le_one₀ hρ_pos.le hρ_lt.le
        _ = r₀ / 2 := by rw [mul_one, hC₀δ]
        _ < r₀ := half_lt_self hr₀
  -- Step 4. The geometric bound, from the sandwich at `x_k ∈ D`.
  refine ⟨δ, hδ_pos, C₀, hC₀_pos, ρ, hρ_pos, hρ_lt, fun x₀ hx₀C hx₀ k => ?_⟩
  obtain ⟨h_in, h_V⟩ := h_traj x₀ hx₀C hx₀ k
  have hx₀_D : x₀ ∈ D := h_mem_D x₀ hx₀C (hx₀.trans_lt hδ_lt)
  exact le_of_rpow_sandwich k hc₁ hc₂.le hp hq_pos.le (norm_nonneg _) (norm_nonneg _)
    ((hV_lower _ (h_mem_D _ (hC.iterate k hx₀C) h_in)).trans
      (h_V.trans (by gcongr; exact hV_upper x₀ hx₀_D)))

/-- Stability of the iterates from a closed forward invariant set `C`, with `δ` depending only
on `ε`. -/
private lemma iterate_stable [ProperSpace E] {f : E → E} {C : Set E} {x_eq : E} {V : E → ℝ}
    {D : Set E} (hC : MapsTo f C C) (hC_closed : IsClosed C) (hD : D ∈ 𝓝[C] x_eq)
    (hf_eq : f x_eq = x_eq) (hf_cont : ContinuousWithinAt f C x_eq)
    (hV : IsPositiveDefiniteOn V x_eq D) (hΔV : ∀ x ∈ D, x ≠ x_eq → V (f x) - V x ≤ 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ x₀ ∈ C, ‖x₀ - x_eq‖ ≤ δ → ∀ k : ℕ, ‖f^[k] x₀ - x_eq‖ < ε := by
  /- The continuous-time argument stops a trajectory at the first time it reaches a sphere; in
     discrete time it could jump over the sphere instead.  Continuity of `f` at `x_eq` rules
     that out for one step from a small ball, and a level set of `V` below its minimum on an
     annulus then traps the trajectory in that ball.  Everything happens inside `C`, which the
     iterates never leave; closedness of `C` makes the annulus within `C` compact. -/
  obtain ⟨hV_cont, hV_zero, hV_pos⟩ := hV
  intro ε hε
  -- Step 1. Radii `s ≤ ε' ≤ ε` with `closedBall x_eq ε' ∩ C ⊆ D` and
  -- `f (ball x_eq s ∩ C) ⊆ ball x_eq ε'`.
  obtain ⟨r, hr, h_ball_D⟩ := Metric.mem_nhdsWithin_iff.mp hD
  set ε' := min ε (r / 2) with hε'_def
  have hε' : 0 < ε' := lt_min hε (half_pos hr)
  have h_closedBall_D : closedBall x_eq ε' ∩ C ⊆ D := fun x hx =>
    h_ball_D ⟨(mem_closedBall.mp hx.1).trans_lt
      ((min_le_right _ _).trans_lt (half_lt_self hr)), hx.2⟩
  obtain ⟨r', hr', h_step⟩ := Metric.continuousWithinAt_iff.mp hf_cont ε' hε'
  set s := min r' ε' / 2 with hs_def
  have hs : 0 < s := half_pos (lt_min hr' hε')
  have hs_lt_r' : s < r' := (half_lt_self (lt_min hr' hε')).trans_le (min_le_left _ _)
  have hs_lt_ε' : s < ε' := (half_lt_self (lt_min hr' hε')).trans_le (min_le_right _ _)
  -- Step 2. `V` has a positive lower bound `m` on the annulus within `C`,
  -- `A = {s ≤ ‖x - x_eq‖ ≤ ε'} ∩ C`, which is compact since `C` is closed.
  set A := (closedBall x_eq ε' \ ball x_eq s) ∩ C with hA_def
  have hA_D : A ⊆ D := fun x hx => h_closedBall_D ⟨hx.1.1, hx.2⟩
  have hA_ne : ∀ x ∈ A, x ≠ x_eq := fun x hx h_eq => hx.1.2 (h_eq ▸ mem_ball_self hs)
  obtain ⟨m, hm_pos, hm_le⟩ : ∃ m > 0, ∀ x ∈ A, m ≤ V x := by
    by_cases hA : A.Nonempty
    · obtain ⟨x_min, hx_min, h_min⟩ :=
        ((isCompact_closedBall x_eq ε').diff isOpen_ball |>.inter_right hC_closed).exists_isMinOn
          hA (hV_cont.mono hA_D)
      exact ⟨V x_min, hV_pos _ (hA_D hx_min) (hA_ne _ hx_min), fun x hx => h_min hx⟩
    · exact ⟨1, one_pos, fun x hx => absurd ⟨x, hx⟩ hA⟩
  -- Step 3. `δ < s` such that `V < m` on `closedBall x_eq δ ∩ C`, by continuity of `V` at
  -- `x_eq` within `C`.  If `x_eq ∉ C`, it is not in the closure of the closed set `C`, and
  -- continuity within `C` holds trivially.
  have hV_at : ContinuousWithinAt V C x_eq := by
    by_cases h : x_eq ∈ C
    · exact (hV_cont x_eq (mem_of_mem_nhdsWithin h hD)).mono_of_mem_nhdsWithin hD
    · exact continuousWithinAt_of_notMem_closure (by rwa [hC_closed.closure_eq])
  obtain ⟨η, hη, h_V_small⟩ := Metric.continuousWithinAt_iff.mp hV_at m hm_pos
  set δ := min η s / 2 with hδ_def
  have hδ : 0 < δ := half_pos (lt_min hη hs)
  have hδ_lt_η : δ < η := (half_lt_self (lt_min hη hs)).trans_le (min_le_left _ _)
  have hδ_lt_s : δ < s := (half_lt_self (lt_min hη hs)).trans_le (min_le_right _ _)
  refine ⟨δ, hδ, fun x₀ hx₀C hx₀ k => ?_⟩
  -- Step 4. By induction, `‖x_k - x_eq‖ < s` and `V(x_k) < m`.
  have h_trap : ∀ k : ℕ, ‖f^[k] x₀ - x_eq‖ < s ∧ V (f^[k] x₀) < m := by
    intro k
    induction k with
    | zero =>
      have h_V₀ := h_V_small hx₀C (by rw [dist_eq_norm]; exact hx₀.trans_lt hδ_lt_η)
      rw [hV_zero, Real.dist_eq, sub_zero] at h_V₀
      exact ⟨by simpa using hx₀.trans_lt hδ_lt_s, by simpa using (le_abs_self _).trans_lt h_V₀⟩
    | succ k ih =>
      obtain ⟨h_in, h_V⟩ := ih
      have hyC : f^[k] x₀ ∈ C := hC.iterate k hx₀C
      rw [Function.iterate_succ_apply']
      set y := f^[k] x₀ with hy_def
      have hy_D : y ∈ D :=
        h_closedBall_D ⟨mem_closedBall_iff_norm.mpr (h_in.trans hs_lt_ε').le, hyC⟩
      -- one step from the ball of radius `s` within `C` lands within `ε'` of `x_eq`
      have h_fy_near : ‖f y - x_eq‖ < ε' := by
        have h := h_step hyC (by rw [dist_eq_norm]; exact h_in.trans hs_lt_r')
        rwa [hf_eq, dist_eq_norm] at h
      -- `V` does not increase along the step
      have h_V_fy : V (f y) < m := by
        rcases eq_or_ne y x_eq with h_eq | h_ne
        · rw [h_eq, hf_eq, hV_zero]; exact hm_pos
        · linarith [hΔV y hy_D h_ne]
      -- so `f y ∈ C` is not in the annulus, hence within `s` of `x_eq`
      refine ⟨?_, h_V_fy⟩
      by_contra h_far
      have h_fy_A : f y ∈ A :=
        ⟨⟨mem_closedBall_iff_norm.mpr h_fy_near.le, fun h => h_far (mem_ball_iff_norm.mp h)⟩,
          hC hyC⟩
      exact (hm_le _ h_fy_A).not_gt h_V_fy
  exact (h_trap k).1.trans (hs_lt_ε'.trans_le (min_le_left _ _))

/-- **The ω-limit argument.**  If the iterates stay in a compact set `K` on which `f` and `V` are
continuous, `V` does not increase along `f`, and strictly decreases away from `x_eq`, then the
iterates converge to `x_eq`.

`V(x_k)` is nonincreasing and bounded below on `K`, so it converges to some `L`.  Any cluster
point `y` has `V y = L`, and by continuity of `f` at `y` so does `f y`; strict decrease away from
`x_eq` then forces `y = x_eq`.  A sequence in a compact set whose only cluster point is `x_eq`
converges to it. -/
private lemma tendsto_of_lyapunov_strict_decrease {f : E → E} {x_eq : E}
    {V : E → ℝ} {K : Set E} (hK : IsCompact K) (hf_cont : ContinuousOn f K)
    (hV_cont : ContinuousOn V K) (h_dec : ∀ x ∈ K, V (f x) ≤ V x)
    (h_strict : ∀ x ∈ K, x ≠ x_eq → V (f x) < V x) {x₀ : E}
    (h_in : ∀ k : ℕ, f^[k] x₀ ∈ K) :
    Tendsto (fun k : ℕ => f^[k] x₀) atTop (𝓝 x_eq) := by
  set x : ℕ → E := fun k => f^[k] x₀ with hx_def
  have hx_succ : ∀ k, x (k + 1) = f (x k) := fun k => Function.iterate_succ_apply' f k x₀
  -- Step 1. `V(x_k)` is nonincreasing and bounded below, so it converges to `L`.
  have hVx_anti : Antitone (fun k => V (x k)) :=
    antitone_nat_of_succ_le fun k => by rw [hx_succ]; exact h_dec _ (h_in k)
  have hVx_bdd : BddBelow (Set.range fun k => V (x k)) := by
    obtain ⟨b, hb⟩ := hK.bddBelow_image hV_cont
    exact ⟨b, by rintro _ ⟨k, rfl⟩; exact hb ⟨x k, h_in k, rfl⟩⟩
  set L := ⨅ k, V (x k) with hL_def
  have hL : Tendsto (fun k => V (x k)) atTop (𝓝 L) := tendsto_atTop_ciInf hVx_anti hVx_bdd
  -- Step 2. Every cluster point of the iterates is `x_eq`.
  refine hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall h_in) fun y hyK hy => ?_
  obtain ⟨ψ, hψ, hψ_tendsto⟩ := hy.tendsto_subseq
  have hψ_K : Tendsto (x ∘ ψ) atTop (𝓝[K] y) :=
    tendsto_nhdsWithin_iff.mpr ⟨hψ_tendsto, Eventually.of_forall fun j => h_in _⟩
  -- `V y = L`: along the subsequence, `V(x_{ψ j}) → V y` and `→ L`
  have hVy : V y = L :=
    tendsto_nhds_unique ((hV_cont y hyK).tendsto.comp hψ_K) (hL.comp hψ.tendsto_atTop)
  -- the next states `x_{ψ j + 1} = f(x_{ψ j})` converge to `f y`, which lies in `K`
  have hfy_tendsto : Tendsto (fun j => x (ψ j + 1)) atTop (𝓝 (f y)) := by
    simp_rw [hx_succ]
    exact (hf_cont y hyK).tendsto.comp hψ_K
  have hfyK : f y ∈ K :=
    hK.isClosed.mem_of_tendsto hfy_tendsto (Eventually.of_forall fun j => h_in _)
  -- `V (f y) = L`: along the shifted subsequence, `V(x_{ψ j + 1}) → V (f y)` and `→ L`
  have hVfy : V (f y) = L :=
    tendsto_nhds_unique ((hV_cont _ hfyK).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hfy_tendsto, Eventually.of_forall fun j => h_in _⟩))
      ((hL.comp (tendsto_add_atTop_nat 1)).comp hψ.tendsto_atTop)
  -- so `V` does not decrease at `y`, which forces `y = x_eq`
  by_contra hne
  exact (h_strict y hyK hne).ne (hVfy.trans hVy.symm)

/-- Local attractivity of the iterates from a closed forward invariant set `C`. -/
private lemma iterate_attractive [ProperSpace E] {f : E → E} {C : Set E} {x_eq : E} {V : E → ℝ}
    {D : Set E} (hC : MapsTo f C C) (hC_closed : IsClosed C) (hD : D ∈ 𝓝[C] x_eq)
    (hf_eq : f x_eq = x_eq) (hf_cont : ContinuousOn f D) (hf_at : ContinuousWithinAt f C x_eq)
    (hV : IsPositiveDefiniteOn V x_eq D) (hΔV : ∀ x ∈ D, x ≠ x_eq → V (f x) - V x < 0) :
    ∃ δ > 0, ∀ x₀ ∈ C, ‖x₀ - x_eq‖ ≤ δ →
      Tendsto (fun k : ℕ => f^[k] x₀) atTop (𝓝 x_eq) := by
  have h_stable := iterate_stable hC hC_closed hD hf_eq hf_at hV
    fun x hx hne => (hΔV x hx hne).le
  -- A closed ball whose part `K` in `C` lies in `D`; `K` is compact since `C` is closed.
  obtain ⟨r, hr, h_ball_D⟩ := Metric.mem_nhdsWithin_iff.mp hD
  set K := closedBall x_eq (r / 2) ∩ C with hK_def
  have hK_D : K ⊆ D := fun y hy =>
    h_ball_D ⟨(mem_closedBall.mp hy.1).trans_lt (half_lt_self hr), hy.2⟩
  -- By stability, a `δ` whose iterates stay in `K`; then the ω-limit argument on `K`.
  obtain ⟨δ, hδ, h_stay⟩ := h_stable (r / 2) (half_pos hr)
  refine ⟨δ, hδ, fun x₀ hx₀C hx₀ => ?_⟩
  refine tendsto_of_lyapunov_strict_decrease
    ((isCompact_closedBall x_eq (r / 2)).inter_right hC_closed) (hf_cont.mono hK_D)
    (hV.1.mono hK_D) (fun x hx => ?_) (fun x hx hne => by linarith [hΔV x (hK_D hx) hne])
    (fun k => ⟨mem_closedBall_iff_norm.mpr (h_stay x₀ hx₀C hx₀ k).le, hC.iterate k hx₀C⟩)
  -- `V` does not increase on `K`: at `x_eq` it is fixed, elsewhere it strictly decreases
  rcases eq_or_ne x x_eq with rfl | hne
  · rw [hf_eq]
  · linarith [hΔV x (hK_D hx) hne]

/-! ## Lyapunov's theorems for a time-invariant system -/

variable {s : DiscreteSystem E Unit Y} {f : E → E} {x_eq : E} {V : E → ℝ}

/-- **Lyapunov's stability theorem relative to a set (discrete time).**  For `x⁺ = f(x)` in a
proper space, let `C` be closed and forward invariant (`f` maps `C` into `C`), `x_eq` a fixed
point, and `f` continuous at `x_eq` within `C`.  Let `D` be a neighbourhood of `x_eq` within
`C`.  If `V` is positive definite on `D` about `x_eq` and `ΔV x ≤ 0` on `D \ {x_eq}`, then
`x_eq` is uniformly stable relative to `C`.

Closedness of `C` makes the annulus within `C` compact, so that `V` has a positive minimum
there; continuity of `f` at `x_eq` is needed as in `uniformlyStable_of_lyapunov`.

Reference: Jungers and van de Wouw (2026), Theorem 2, row 1. -/
@[blueprint "thm:discreteSystem-uniformlyStableOn-of-lyapunov"
  (title := "Lyapunov's stability theorem relative to a set, discrete time")
  (statement := /-- Let $E$ be proper, let $C \subseteq E$ be closed, and let the system be
    $x^{+} = f(x)$ with $f(C) \subseteq C$, $f(x_{\mathrm{eq}}) = x_{\mathrm{eq}}$ and $f$
    continuous at $x_{\mathrm{eq}}$ relative to $C$.  Let $\mathcal{D}$ be a neighbourhood of
    $x_{\mathrm{eq}}$ relative to $C$ (it contains $U \cap C$ for a neighbourhood $U$ of
    $x_{\mathrm{eq}}$) and $V$ positive definite on $\mathcal{D}$ about $x_{\mathrm{eq}}$
    (\cref{def:isPositiveDefiniteOn}), with
    \[
      \Delta V(x) = V(f(x)) - V(x) \le 0
      \qquad \forall\, x \in \mathcal{D} \setminus \{x_{\mathrm{eq}}\}.
    \]
    Then $x_{\mathrm{eq}}$ is uniformly stable relative to $C$
    (\cref{def:discreteSystem-uniformlyStableOn}).

    Reference: Jungers and van de Wouw (2026), Theorem 2, row 1. -/)
  (proof := /-- A trajectory starting in $C$ stays in $C$.  Given $\varepsilon$, shrink it so
    that the points of $C$ in the closed ball of radius $\varepsilon'$ lie in $\mathcal{D}$, and
    choose $s \le \varepsilon'$ so that $f$ maps the points of $C$ in the ball of radius $s$
    into the ball of radius $\varepsilon'$.  On the points of $C$ in the annulus
    $s \le \|x - x_{\mathrm{eq}}\| \le \varepsilon'$, a compact set since $C$ is closed, $V$ has
    a positive minimum $m$; choose $\delta < s$ with $V < m$ on the points of $C$ in the ball of
    radius $\delta$, by continuity of $V$ at $x_{\mathrm{eq}}$ relative to $C$ (if
    $x_{\mathrm{eq}} \notin C$, no point of $C$ is close to it).  By induction, a trajectory with
    $x(k_0) \in C$ and $\|x(k_0) - x_{\mathrm{eq}}\| < \delta$ keeps
    $\|x(k) - x_{\mathrm{eq}}\| < s$ and $V(x(k)) < m$: the next state lies in $C$, is within
    $\varepsilon'$ by the choice of $s$, has $V(x(k + 1)) \le V(x(k)) < m$, and so cannot lie in
    the annulus.  Nothing depends on $k_0$, since a trajectory from $k_0$ is the iterate
    sequence of $x(k_0)$ (\cref{lem:discreteSystem-isTrajectoryOn-eq-iterate}). -/)]
theorem uniformlyStableOn_of_lyapunov [ProperSpace E]
    (hF : ∀ k x, s.F k x () = f x)
    {C D : Set E}
    (hC : MapsTo f C C)
    (hC_closed : IsClosed C)
    (hD : D ∈ 𝓝[C] x_eq)
    (hf_eq : f x_eq = x_eq)
    (hf_cont : ContinuousWithinAt f C x_eq)
    (hV : IsPositiveDefiniteOn V x_eq D)
    (hΔV : ∀ x ∈ D, x ≠ x_eq → V (f x) - V x ≤ 0) :
    s.UniformlyStableOn C x_eq := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := iterate_stable hC hC_closed hD hf_eq hf_cont hV hΔV ε hε
  exact ⟨δ, hδ, fun k₀ x hx hx₀C hx₀ k hk => by
    rw [eq_iterate_sub hF hx hk]; exact h _ hx₀C hx₀.le _⟩

/-- **Lyapunov's stability theorem (discrete time).**  For `x⁺ = f(x)`, let `D` be a
neighbourhood of the fixed point `x_eq` in a proper space, with `f` continuous at `x_eq`.  If `V`
is positive definite on `D` about `x_eq` and `ΔV x ≤ 0` on `D \ {x_eq}`, then `x_eq` is uniformly
stable.

Continuity of `f` at `x_eq` is not in the reference but is needed: see the module docstring.

Reference: Jungers and van de Wouw (2026), Theorem 2, row 1. -/
@[blueprint "thm:discreteSystem-uniformlyStable-of-lyapunov"
  (title := "Lyapunov's stability theorem, discrete time")
  (statement := /-- Let $E$ be proper, and let the system be $x^{+} = f(x)$ with
    $f(x_{\mathrm{eq}}) = x_{\mathrm{eq}}$ and $f$ continuous at $x_{\mathrm{eq}}$.  Let
    $\mathcal{D}$ be a neighbourhood of $x_{\mathrm{eq}}$ and $V$ positive definite on
    $\mathcal{D}$ about $x_{\mathrm{eq}}$ (\cref{def:isPositiveDefiniteOn}), with
    \[
      \Delta V(x) = V(f(x)) - V(x) \le 0
      \qquad \forall\, x \in \mathcal{D} \setminus \{x_{\mathrm{eq}}\}.
    \]
    Then $x_{\mathrm{eq}}$ is uniformly stable (\cref{def:discreteSystem-uniformlyStable}).

    Continuity of $f$ at $x_{\mathrm{eq}}$ is not among the hypotheses of the reference, but it
    cannot be dropped: on $\mathbb{R}$, $V(x) = x^2/(1 + x^4)$ and $f(x) = 1/x^2$ for
    $0 < |x| < 1$ ($f(x) = x$ otherwise) satisfy everything else, yet $x_0 = 10^{-3}$ jumps to
    $x_1 = 10^{6}$.

    Reference: Jungers and van de Wouw (2026), Theorem 2, row 1. -/)
  (proof := /-- The case $C = E$ of \cref{thm:discreteSystem-uniformlyStableOn-of-lyapunov}. -/)]
theorem uniformlyStable_of_lyapunov [ProperSpace E] (hF : ∀ k x, s.F k x () = f x)
    {D : Set E} (hD : D ∈ 𝓝 x_eq) (hf_eq : f x_eq = x_eq) (hf_cont : ContinuousAt f x_eq)
    (hV : IsPositiveDefiniteOn V x_eq D) (hΔV : ∀ x ∈ D, x ≠ x_eq → V (f x) - V x ≤ 0) :
    s.UniformlyStable x_eq :=
  uniformlyStableOn_of_lyapunov hF (mapsTo_univ f univ) isClosed_univ
    (by rwa [nhdsWithin_univ]) hf_eq hf_cont.continuousWithinAt hV hΔV

/-- **Lyapunov's theorem for local asymptotic stability relative to a set (discrete time).**
For `x⁺ = f(x)` in a proper space, let `C` be closed and forward invariant, `x_eq` a fixed point,
and `D` a neighbourhood of `x_eq` within `C` on which `f` is continuous.  If `V` is positive
definite on `D` about `x_eq` and `ΔV x < 0` on `D \ {x_eq}`, then `x_eq` is locally
asymptotically stable relative to `C`.

Continuity of `f` on `D` is needed as in `locallyAsymptoticallyStable_of_lyapunov`.

Reference: Jungers and van de Wouw (2026), Theorem 2, row 2. -/
@[blueprint "thm:discreteSystem-locallyAsymptoticallyStableOn-of-lyapunov"
  (title := "Lyapunov's theorem for local asymptotic stability relative to a set, discrete time")
  (statement := /-- Let $E$ be proper, let $C \subseteq E$ be closed, and let the system be
    $x^{+} = f(x)$ with $f(C) \subseteq C$ and $f(x_{\mathrm{eq}}) = x_{\mathrm{eq}}$.  Let
    $\mathcal{D}$ be a neighbourhood of $x_{\mathrm{eq}}$ relative to $C$ on which $f$ is
    continuous, and $V$ positive definite on $\mathcal{D}$ about $x_{\mathrm{eq}}$
    (\cref{def:isPositiveDefiniteOn}), with
    \[
      \Delta V(x) = V(f(x)) - V(x) < 0
      \qquad \forall\, x \in \mathcal{D} \setminus \{x_{\mathrm{eq}}\}.
    \]
    Then $x_{\mathrm{eq}}$ is locally asymptotically stable relative to $C$
    (\cref{def:discreteSystem-locallyAsymptoticallyStableOn}).

    Reference: Jungers and van de Wouw (2026), Theorem 2, row 2. -/)
  (proof := /-- Stability is \cref{thm:discreteSystem-uniformlyStableOn-of-lyapunov}.  For
    attractivity, choose a closed ball whose points in $C$ form a set $K \subseteq \mathcal{D}$,
    compact since $C$ is closed, and, by stability, a $\delta$ whose trajectories from $C$ stay
    in $K$.  Along such a trajectory $V(x(k))$ is nonincreasing and bounded below, so it
    converges to some $L$.  A cluster point $y$ of the trajectory, which exists in $K$, has
    $V(y) = L$; by continuity of $f$ at $y$, $x(k + 1) = f(x(k))$ clusters at $f(y)$, so
    $V(f(y)) = L$ too.  Then $\Delta V(y) = 0$, so $y = x_{\mathrm{eq}}$.  A sequence in a
    compact set whose only cluster point is $x_{\mathrm{eq}}$ converges to it. -/)]
theorem locallyAsymptoticallyStableOn_of_lyapunov [ProperSpace E]
    (hF : ∀ k x, s.F k x () = f x)
    {C D : Set E}
    (hC : MapsTo f C C)
    (hC_closed : IsClosed C)
    (hD : D ∈ 𝓝[C] x_eq)
    (hf_eq : f x_eq = x_eq)
    (hf_cont : ContinuousOn f D)
    (hV : IsPositiveDefiniteOn V x_eq D)
    (hΔV : ∀ x ∈ D, x ≠ x_eq → V (f x) - V x < 0) :
    s.LocallyAsymptoticallyStableOn C x_eq := by
  -- `f` is continuous at `x_eq` within `C`; if `x_eq ∉ C`, it is not in the closure of `C`
  have hf_at : ContinuousWithinAt f C x_eq := by
    by_cases h : x_eq ∈ C
    · exact (hf_cont x_eq (mem_of_mem_nhdsWithin h hD)).mono_of_mem_nhdsWithin hD
    · exact continuousWithinAt_of_notMem_closure (by rwa [hC_closed.closure_eq])
  obtain ⟨δ, hδ, h⟩ := iterate_attractive hC hC_closed hD hf_eq hf_cont hf_at hV hΔV
  exact ⟨(uniformlyStableOn_of_lyapunov hF hC hC_closed hD hf_eq hf_at hV
      fun x hx hne => (hΔV x hx hne).le).stableOn,
    fun _ => ⟨δ, hδ, fun x hx hx₀C hx₀ =>
      tendsto_of_iterate (fun _ hk => eq_iterate_sub hF hx hk) (h _ hx₀C hx₀.le)⟩⟩

/-- **Lyapunov's theorem for local asymptotic stability (discrete time).**  For `x⁺ = f(x)`, let
`D` be a neighbourhood of the fixed point `x_eq` in a proper space, with `f` continuous on `D`.
If `V` is positive definite on `D` about `x_eq` and `ΔV x < 0` on `D \ {x_eq}`, then `x_eq` is
locally asymptotically stable.

Continuity of `f` on `D` is not in the reference but cannot be dropped: a discontinuity lets a
trajectory stall at a point where `V` would otherwise keep decreasing.  On `ℝ` with
`V x = |x|`, let `f` be odd with `f 0 = 0`, `f x = x / 2` for `x > 1`, and
`f x = (2⁻ⁿ⁻¹ + x) / 2` on each interval `(2⁻ⁿ⁻¹, 2⁻ⁿ]`.  Then `|f x| < |x|` for `x ≠ 0`, but a
trajectory starting in `(2⁻ⁿ⁻¹, 2⁻ⁿ]` stays there and converges to `2⁻ⁿ⁻¹`, at every scale.

Reference: Jungers and van de Wouw (2026), Theorem 2, row 2. -/
@[blueprint "thm:discreteSystem-locallyAsymptoticallyStable-of-lyapunov"
  (title := "Lyapunov's theorem for local asymptotic stability, discrete time")
  (statement := /-- Let $E$ be proper, and let the system be $x^{+} = f(x)$ with
    $f(x_{\mathrm{eq}}) = x_{\mathrm{eq}}$.  Let $\mathcal{D}$ be a neighbourhood of
    $x_{\mathrm{eq}}$ on which $f$ is continuous, and $V$ positive definite on $\mathcal{D}$
    about $x_{\mathrm{eq}}$ (\cref{def:isPositiveDefiniteOn}), with
    \[
      \Delta V(x) = V(f(x)) - V(x) < 0
      \qquad \forall\, x \in \mathcal{D} \setminus \{x_{\mathrm{eq}}\}.
    \]
    Then $x_{\mathrm{eq}}$ is locally asymptotically stable
    (\cref{def:discreteSystem-locallyAsymptoticallyStable}).

    Continuity of $f$ on $\mathcal{D}$ is not among the hypotheses of the reference, but it
    cannot be dropped.  With $V(x) = |x|$ on $\mathbb{R}$, let $f$ be odd with $f(0) = 0$ and
    $f(x) = (2^{-n-1} + x)/2$ on each interval $(2^{-n-1}, 2^{-n}]$: then $\Delta V < 0$ away
    from $0$, but a trajectory starting in $(2^{-n-1}, 2^{-n}]$ converges to $2^{-n-1}$, at
    every scale.

    Reference: Jungers and van de Wouw (2026), Theorem 2, row 2. -/)
  (proof := /-- The case $C = E$ of
    \cref{thm:discreteSystem-locallyAsymptoticallyStableOn-of-lyapunov}. -/)]
theorem locallyAsymptoticallyStable_of_lyapunov [ProperSpace E] (hF : ∀ k x, s.F k x () = f x)
    {D : Set E} (hD : D ∈ 𝓝 x_eq) (hf_eq : f x_eq = x_eq) (hf_cont : ContinuousOn f D)
    (hV : IsPositiveDefiniteOn V x_eq D) (hΔV : ∀ x ∈ D, x ≠ x_eq → V (f x) - V x < 0) :
    s.LocallyAsymptoticallyStable x_eq :=
  locallyAsymptoticallyStableOn_of_lyapunov hF (mapsTo_univ f univ) isClosed_univ
    (by rwa [nhdsWithin_univ]) hf_eq hf_cont hV hΔV

/-- **Lyapunov's theorem for global asymptotic stability relative to a set (discrete time).**
For `x⁺ = f(x)` in a proper space, let `C` be forward invariant, containing the fixed point
`x_eq`, with `f` continuous on `C`.  If `V` is positive definite on `C` about `x_eq`, the
sublevel sets `{x ∈ C | V x ≤ c}` are compact, and `ΔV x < 0` on `C \ {x_eq}`, then `x_eq` is
globally asymptotically stable relative to `C`.  No closedness of `C` is needed: the compact
sublevel sets take its place.

Reference: Jungers and van de Wouw (2026), Theorem 2, row 3. -/
@[blueprint "thm:discreteSystem-globallyAsymptoticallyStableOn-of-lyapunov"
  (title := "Lyapunov's theorem for global asymptotic stability relative to a set, discrete time")
  (statement := /-- Let $E$ be proper, let $C \subseteq E$, and let the system be
    $x^{+} = f(x)$ with $f(C) \subseteq C$, $f$ continuous on $C$, and
    $f(x_{\mathrm{eq}}) = x_{\mathrm{eq}}$ for some $x_{\mathrm{eq}} \in C$.  Let $V$ be positive
    definite on $C$ about $x_{\mathrm{eq}}$ (\cref{def:isPositiveDefiniteOn}), with compact
    sublevel sets $\{x \in C \mid V(x) \le c\}$, and
    \[
      \Delta V(x) = V(f(x)) - V(x) < 0
      \qquad \forall\, x \in C \setminus \{x_{\mathrm{eq}}\}.
    \]
    Then $x_{\mathrm{eq}}$ is globally asymptotically stable relative to $C$
    (\cref{def:discreteSystem-globallyAsymptoticallyStableOn}).  No closedness of $C$ is
    needed.

    Reference: Jungers and van de Wouw (2026), Theorem 2, row 3. -/)
  (proof := /-- $V$ does not increase along $f$ on $C$.  The sublevel set
    $K = \{x \in C \mid V(x) \le 1\}$ is compact, hence closed, and $f(K) \subseteq K$; by
    \cref{thm:discreteSystem-uniformlyStableOn-of-lyapunov} with $\mathcal{D} = C$,
    $x_{\mathrm{eq}}$ is stable relative to $K$.  By continuity of $V$ at $x_{\mathrm{eq}}$
    relative to $C$, the points of $C$ near $x_{\mathrm{eq}}$ lie in $K$, which gives stability
    relative to $C$.  From any $x(k_0) \in C$, the trajectory stays in the compact set
    $\{x \in C \mid V(x) \le V(x(k_0))\}$, and the $\omega$-limit argument of
    \cref{thm:discreteSystem-locallyAsymptoticallyStableOn-of-lyapunov} applies there. -/)]
theorem globallyAsymptoticallyStableOn_of_lyapunov [ProperSpace E]
    (hF : ∀ k x, s.F k x () = f x)
    {C : Set E}
    (hC : MapsTo f C C)
    (hx_eq : x_eq ∈ C)
    (hf_eq : f x_eq = x_eq)
    (hf_cont : ContinuousOn f C)
    (hV : IsPositiveDefiniteOn V x_eq C)
    (hV_sub : ∀ c, IsCompact {x | x ∈ C ∧ V x ≤ c})
    (hΔV : ∀ x ∈ C, x ≠ x_eq → V (f x) - V x < 0) :
    s.GloballyAsymptoticallyStableOn C x_eq := by
  -- `V` does not increase on `C`: at `x_eq` it is fixed, elsewhere it strictly decreases
  have h_dec : ∀ x ∈ C, V (f x) ≤ V x := fun x hx => by
    rcases eq_or_ne x x_eq with rfl | hne
    · rw [hf_eq]
    · linarith [hΔV x hx hne]
  -- Step 1. Uniform stability relative to the closed sublevel set `{x ∈ C | V x ≤ 1}`.
  have hK : MapsTo f {x | x ∈ C ∧ V x ≤ 1} {x | x ∈ C ∧ V x ≤ 1} := fun x hx =>
    ⟨hC hx.1, (h_dec x hx.1).trans hx.2⟩
  have h_stable := uniformlyStableOn_of_lyapunov hF (D := C) hK (hV_sub 1).isClosed
    (nhdsWithin_mono x_eq (sep_subset C _) self_mem_nhdsWithin) hf_eq
    ((hf_cont x_eq hx_eq).mono fun x hx => hx.1) hV fun x hx hne => (hΔV x hx hne).le
  -- Step 2. Near `x_eq`, every point of `C` has `V < 1`, by continuity of `V` at `x_eq`.
  obtain ⟨η, hη, h_V_small⟩ := Metric.continuousWithinAt_iff.mp (hV.1 x_eq hx_eq) 1 one_pos
  have hS : {x | x ∈ C ∧ V x ≤ 1} ∈ 𝓝[C] x_eq := by
    refine Metric.mem_nhdsWithin_iff.mpr ⟨η, hη, fun x hx => ⟨hx.2, ?_⟩⟩
    have h_V₀ := h_V_small hx.2 (Metric.mem_ball.1 hx.1)
    rw [hV.2.1, Real.dist_eq, sub_zero] at h_V₀
    exact ((le_abs_self _).trans_lt h_V₀).le
  refine ⟨(h_stable.mono_of_mem_nhdsWithin hS).stableOn, fun k₀ x hx hx₀C => ?_⟩
  -- Step 3. The iterates from `x(k₀)` stay in the compact sublevel set
  -- `{x ∈ C | V x ≤ V (x k₀)}`, where the ω-limit argument applies.
  have hV_traj : ∀ k : ℕ, f^[k] (x k₀) ∈ {y | y ∈ C ∧ V y ≤ V (x k₀)} := by
    intro k
    induction k with
    | zero => exact ⟨hx₀C, le_rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨hC ih.1, (h_dec _ ih.1).trans ih.2⟩
  exact tendsto_of_iterate (fun _ hk => eq_iterate_sub hF hx hk)
    (tendsto_of_lyapunov_strict_decrease (hV_sub (V (x k₀))) (hf_cont.mono fun y hy => hy.1)
      (hV.1.mono fun y hy => hy.1) (fun y hy => h_dec y hy.1)
      (fun y hy hne => by linarith [hΔV y hy.1 hne]) hV_traj)

/-- **Lyapunov's theorem for global asymptotic stability (discrete time).**  For `x⁺ = f(x)` in
a proper space, let `f` be continuous with `f x_eq = x_eq`.  If `V` is positive definite on the
whole space about `x_eq`, has compact sublevel sets, and `ΔV x < 0` for `x ≠ x_eq`, then `x_eq`
is globally asymptotically stable.  Compact sublevel sets follow from radial unboundedness
(`isCompact_sublevel_set`).

Continuity of `f` is not in the reference but cannot be dropped.  On `ℝ` with `V x = |x|`, take
`f x = x / 2` for `|x| ≤ 1` and `f x = sign x · (1 + |x|) / 2` otherwise: `ΔV < 0` away from
`0`, yet the trajectory from `2` converges to `1`.

Reference: Jungers and van de Wouw (2026), Theorem 2, row 3. -/
@[blueprint "thm:discreteSystem-globallyAsymptoticallyStable-of-lyapunov"
  (title := "Lyapunov's theorem for global asymptotic stability, discrete time")
  (statement := /-- Let $E$ be proper, and let the system be $x^{+} = f(x)$ with $f$ continuous
    and $f(x_{\mathrm{eq}}) = x_{\mathrm{eq}}$.  Let $V$ be positive definite on $E$ about
    $x_{\mathrm{eq}}$ (\cref{def:isPositiveDefiniteOn}), with compact sublevel sets
    $\{V \le c\}$ (equivalently, for continuous $V$, radially unbounded:
    \cref{lem:isCompact-sublevel-set}), and
    \[
      \Delta V(x) = V(f(x)) - V(x) < 0 \qquad \forall\, x \ne x_{\mathrm{eq}}.
    \]
    Then $x_{\mathrm{eq}}$ is globally asymptotically stable
    (\cref{def:discreteSystem-globallyAsymptoticallyStable}).

    Continuity of $f$ is not among the hypotheses of the reference but cannot be dropped: with
    $V(x) = |x|$ on $\mathbb{R}$, the map $f(x) = x/2$ for $|x| \le 1$,
    $f(x) = \operatorname{sign}(x)(1 + |x|)/2$ otherwise, has $\Delta V < 0$ away from $0$, yet
    the trajectory from $2$ converges to $1$.

    Reference: Jungers and van de Wouw (2026), Theorem 2, row 3. -/)
  (proof := /-- The case $C = E$ of
    \cref{thm:discreteSystem-globallyAsymptoticallyStableOn-of-lyapunov}. -/)]
theorem globallyAsymptoticallyStable_of_lyapunov [ProperSpace E] (hF : ∀ k x, s.F k x () = f x)
    (hf_eq : f x_eq = x_eq) (hf_cont : Continuous f) (hV : IsPositiveDefiniteOn V x_eq univ)
    (hV_sub : ∀ c, IsCompact {x | V x ≤ c}) (hΔV : ∀ x, x ≠ x_eq → V (f x) - V x < 0) :
    s.GloballyAsymptoticallyStable x_eq :=
  globallyAsymptoticallyStableOn_of_lyapunov hF (mapsTo_univ f univ) (mem_univ x_eq) hf_eq
    hf_cont.continuousOn hV (fun c => by simpa using hV_sub c) fun x _ => hΔV x

/-- **Lyapunov's theorem for local exponential stability relative to a set (discrete time).**
For `x⁺ = f(x)`, let `C` be forward invariant, `x_eq` a fixed point with `f` continuous at
`x_eq` within `C`, and `D` a neighbourhood of `x_eq` within `C`.  If
`c₁ ‖x - x_eq‖ᵖ ≤ V x ≤ c₂ ‖x - x_eq‖ᵖ` and `ΔV x ≤ -c₃ V x` for every `x ∈ D`, with
`0 < c₁ ≤ c₂`, `p > 0` and `0 < c₃ < 1`, then `x_eq` is locally exponentially stable relative
to `C`.  No closedness of `C` is needed.

Reference: Jungers and van de Wouw (2026), Theorem 2, row 4. -/
@[blueprint "thm:discreteSystem-locallyExponentiallyStableOn-of-lyapunov"
  (title := "Lyapunov's theorem for local exponential stability relative to a set, discrete time")
  (statement := /-- Let $C \subseteq E$, and let the system be $x^{+} = f(x)$ with
    $f(C) \subseteq C$, $f(x_{\mathrm{eq}}) = x_{\mathrm{eq}}$ and $f$ continuous at
    $x_{\mathrm{eq}}$ relative to $C$, and let $\mathcal{D}$ be a neighbourhood of
    $x_{\mathrm{eq}}$ relative to $C$.  Let $0 < c_1 \le c_2$, $p > 0$ and $0 < c_3 < 1$, and
    let $V : E \to \mathbb{R}$ satisfy, for every $x \in \mathcal{D}$,
    \[
      c_1 \|x - x_{\mathrm{eq}}\|^{p} \le V(x) \le c_2 \|x - x_{\mathrm{eq}}\|^{p},
      \qquad
      \Delta V(x) \le -c_3 V(x).
    \]
    Then $x_{\mathrm{eq}}$ is locally exponentially stable relative to $C$
    (\cref{def:discreteSystem-locallyExponentiallyStableOn}).  No closedness of $C$ is needed.

    Reference: Jungers and van de Wouw (2026), Theorem 2, row 4. -/)
  (proof := /-- A trajectory starting in $C$ stays in $C$.  Choose $r_0 > 0$ so that the points
    of $C$ in the ball $B(x_{\mathrm{eq}}, r_0)$ lie in $\mathcal{D}$ and $f$ maps them into
    $\mathcal{D}$, and let $C_0 = (c_2/c_1)^{1/p} \ge 1$ and $\delta = r_0 / (2C_0)$.  By
    induction, a trajectory starting in $C$ within $\delta$ stays in $B(x_{\mathrm{eq}}, r_0)$
    and satisfies $V(x(k)) \le (1 - c_3)^{k - k_0} V(x(k_0))$: the decrease applies at
    $x(k) \in \mathcal{D}$, and $x(k + 1) = f(x(k)) \in \mathcal{D}$, so the sandwich gives
    $\|x(k + 1) - x_{\mathrm{eq}}\| \le C_0\delta = r_0/2$.  The geometric bound with
    $\rho = (1 - c_3)^{1/p}$ then follows as in
    \cref{thm:discreteSystem-globallyExponentiallyStableOn-of-lyapunov}. -/)]
theorem locallyExponentiallyStableOn_of_lyapunov
    (hF : ∀ k x, s.F k x () = f x)
    {C D : Set E}
    {c₁ c₂ c₃ p : ℝ}
    (hC : MapsTo f C C)
    (hD : D ∈ 𝓝[C] x_eq)
    (hf_eq : f x_eq = x_eq)
    (hf_cont : ContinuousWithinAt f C x_eq)
    (hc₁ : 0 < c₁)
    (hc₁₂ : c₁ ≤ c₂)
    (hp : 0 < p)
    (hc₃ : 0 < c₃)
    (hc₃_lt : c₃ < 1)
    (hV_lower : ∀ x ∈ D, c₁ * ‖x - x_eq‖ ^ p ≤ V x)
    (hV_upper : ∀ x ∈ D, V x ≤ c₂ * ‖x - x_eq‖ ^ p)
    (hΔV : ∀ x ∈ D, V (f x) - V x ≤ -c₃ * V x) :
    s.LocallyExponentiallyStableOn C x_eq := by
  obtain ⟨δ, hδ, C₀, hC₀, ρ, hρ, hρ_lt, h⟩ := iterate_locallyExponentiallyStable hC hD hf_eq
    hf_cont hc₁ hc₁₂ hp hc₃ hc₃_lt hV_lower hV_upper hΔV
  exact ⟨δ, hδ, C₀, hC₀, ρ, hρ.le, hρ_lt, fun k₀ x hx hx₀C hx₀ k hk => by
    rw [eq_iterate_sub hF hx hk]
    exact (h _ hx₀C hx₀.le _).trans_eq (by ring)⟩

/-- **Lyapunov's theorem for local exponential stability (discrete time).**  For `x⁺ = f(x)`,
let `D` be a neighbourhood of the fixed point `x_eq`, with `f` continuous at `x_eq`.  If
`c₁ ‖x - x_eq‖ᵖ ≤ V x ≤ c₂ ‖x - x_eq‖ᵖ` and `ΔV x ≤ -c₃ V x` for every `x ∈ D`, with
`0 < c₁ ≤ c₂`, `p > 0` and `0 < c₃ < 1`, then `x_eq` is locally exponentially stable.

Continuity of `f` at `x_eq` is not in the reference but is needed: see the module docstring.

Reference: Jungers and van de Wouw (2026), Theorem 2, row 4. -/
@[blueprint "thm:discreteSystem-locallyExponentiallyStable-of-lyapunov"
  (title := "Lyapunov's theorem for local exponential stability, discrete time")
  (statement := /-- Let the system be $x^{+} = f(x)$ with $f(x_{\mathrm{eq}}) = x_{\mathrm{eq}}$
    and $f$ continuous at $x_{\mathrm{eq}}$, and let $\mathcal{D}$ be a neighbourhood of
    $x_{\mathrm{eq}}$.  Let $0 < c_1 \le c_2$, $p > 0$ and $0 < c_3 < 1$, and let
    $V : E \to \mathbb{R}$ satisfy, for every $x \in \mathcal{D}$,
    \[
      c_1 \|x - x_{\mathrm{eq}}\|^{p} \le V(x) \le c_2 \|x - x_{\mathrm{eq}}\|^{p},
      \qquad
      \Delta V(x) \le -c_3 V(x).
    \]
    Then $x_{\mathrm{eq}}$ is locally exponentially stable
    (\cref{def:discreteSystem-locallyExponentiallyStable}).

    Continuity of $f$ at $x_{\mathrm{eq}}$ is not among the hypotheses of the reference, but
    without it a trajectory can leave $\mathcal{D}$ in a single step.

    Reference: Jungers and van de Wouw (2026), Theorem 2, row 4. -/)
  (proof := /-- The case $C = E$ of
    \cref{thm:discreteSystem-locallyExponentiallyStableOn-of-lyapunov}. -/)]
theorem locallyExponentiallyStable_of_lyapunov (hF : ∀ k x, s.F k x () = f x)
    {D : Set E} {c₁ c₂ c₃ p : ℝ} (hD : D ∈ 𝓝 x_eq) (hf_eq : f x_eq = x_eq)
    (hf_cont : ContinuousAt f x_eq) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hp : 0 < p)
    (hc₃ : 0 < c₃) (hc₃_lt : c₃ < 1)
    (hV_lower : ∀ x ∈ D, c₁ * ‖x - x_eq‖ ^ p ≤ V x)
    (hV_upper : ∀ x ∈ D, V x ≤ c₂ * ‖x - x_eq‖ ^ p)
    (hΔV : ∀ x ∈ D, V (f x) - V x ≤ -c₃ * V x) :
    s.LocallyExponentiallyStable x_eq :=
  locallyExponentiallyStableOn_of_lyapunov hF (mapsTo_univ f univ) (by rwa [nhdsWithin_univ])
    hf_eq hf_cont.continuousWithinAt hc₁ hc₁₂ hp hc₃ hc₃_lt hV_lower hV_upper hΔV

/-- **Lyapunov's theorem for global exponential stability relative to a set (discrete time).**
For `x⁺ = f(x)`, let `C` be forward invariant.  If `c₁ ‖x - x_eq‖ᵖ ≤ V x ≤ c₂ ‖x - x_eq‖ᵖ` and
`ΔV x ≤ -c₃ V x` for every `x ∈ C`, with `0 < c₁ ≤ c₂`, `p > 0` and `0 < c₃ < 1`, then `x_eq`
is globally exponentially stable relative to `C`, with rate `ρ = (1 - c₃)^(1/p)` and constant
`C₀ = (c₂ / c₁)^(1/p)`.  No continuity of `f` and no closedness of `C` is needed.

Reference: Jungers and van de Wouw (2026), Theorem 2, row 4, on the whole space.  They ask for
`p ≥ 1`; `p > 0` suffices. -/
@[blueprint "thm:discreteSystem-globallyExponentiallyStableOn-of-lyapunov"
  (title := "Lyapunov's theorem for global exponential stability relative to a set, discrete time")
  (statement := /-- Let $C \subseteq E$, let the system be $x^{+} = f(x)$ with
    $f(C) \subseteq C$, let $0 < c_1 \le c_2$, $p > 0$ and $0 < c_3 < 1$, and let
    $V : E \to \mathbb{R}$ satisfy, for every $x \in C$,
    \[
      c_1 \|x - x_{\mathrm{eq}}\|^{p} \le V(x) \le c_2 \|x - x_{\mathrm{eq}}\|^{p},
      \qquad
      \Delta V(x) = V(f(x)) - V(x) \le -c_3 V(x).
    \]
    Then $x_{\mathrm{eq}}$ is globally exponentially stable relative to $C$
    (\cref{def:discreteSystem-globallyExponentiallyStableOn}), with $C_0 = (c_2/c_1)^{1/p}$ and
    $\rho = (1 - c_3)^{1/p}$.  No continuity of $f$ and no closedness of $C$ is needed.

    Reference: Jungers and van de Wouw (2026), Theorem 2, row 4, on the whole space.  They ask
    for $p \ge 1$; $p > 0$ suffices. -/)
  (proof := /-- A trajectory starting in $C$ stays in $C$, where the decrease condition is
    $V(f(x)) \le (1 - c_3) V(x)$, so by induction
    $V(x(k)) \le (1 - c_3)^{k - k_0} V(x(k_0))$.  Sandwiching,
    \[
      c_1 \|x(k) - x_{\mathrm{eq}}\|^{p}
        \le (1 - c_3)^{k - k_0} c_2 \|x(k_0) - x_{\mathrm{eq}}\|^{p},
    \]
    and taking $p$-th roots gives the geometric bound. -/)]
theorem globallyExponentiallyStableOn_of_lyapunov
    (hF : ∀ k x, s.F k x () = f x)
    {C : Set E}
    {c₁ c₂ c₃ p : ℝ}
    (hC : MapsTo f C C)
    (hc₁ : 0 < c₁)
    (hc₁₂ : c₁ ≤ c₂)
    (hp : 0 < p)
    (hc₃ : 0 < c₃)
    (hc₃_lt : c₃ < 1)
    (hV_lower : ∀ x ∈ C, c₁ * ‖x - x_eq‖ ^ p ≤ V x)
    (hV_upper : ∀ x ∈ C, V x ≤ c₂ * ‖x - x_eq‖ ^ p)
    (hΔV : ∀ x ∈ C, V (f x) - V x ≤ -c₃ * V x) :
    s.GloballyExponentiallyStableOn C x_eq := by
  obtain ⟨C₀, hC₀, ρ, hρ, hρ_lt, h⟩ := iterate_globallyExponentiallyStable hC hc₁ hc₁₂ hp hc₃
    hc₃_lt hV_lower hV_upper hΔV
  exact ⟨C₀, hC₀, ρ, hρ.le, hρ_lt, fun k₀ x hx hx₀C k hk => by
    rw [eq_iterate_sub hF hx hk]
    exact (h _ hx₀C _).trans_eq (by ring)⟩

/-- **Lyapunov's theorem for global exponential stability (discrete time).**  For `x⁺ = f(x)`,
if `c₁ ‖x - x_eq‖ᵖ ≤ V x ≤ c₂ ‖x - x_eq‖ᵖ` and `ΔV x ≤ -c₃ V x` for every `x`, with
`0 < c₁ ≤ c₂`, `p > 0` and `0 < c₃ < 1`, then `x_eq` is globally exponentially stable, with
rate `ρ = (1 - c₃)^(1/p)` and constant `C = (c₂ / c₁)^(1/p)`.  No continuity is needed.

Reference: Jungers and van de Wouw (2026), Theorem 2, row 4, on the whole space.  They ask for
`p ≥ 1`; `p > 0` suffices. -/
@[blueprint "thm:discreteSystem-globallyExponentiallyStable-of-lyapunov"
  (title := "Lyapunov's theorem for global exponential stability, discrete time")
  (statement := /-- Let the system be $x^{+} = f(x)$, let $0 < c_1 \le c_2$, $p > 0$ and
    $0 < c_3 < 1$, and let $V : E \to \mathbb{R}$ satisfy, for every $x$,
    \[
      c_1 \|x - x_{\mathrm{eq}}\|^{p} \le V(x) \le c_2 \|x - x_{\mathrm{eq}}\|^{p},
      \qquad
      \Delta V(x) = V(f(x)) - V(x) \le -c_3 V(x).
    \]
    Then $x_{\mathrm{eq}}$ is globally exponentially stable
    (\cref{def:discreteSystem-globallyExponentiallyStable}), with $C = (c_2/c_1)^{1/p}$ and
    $\rho = (1 - c_3)^{1/p}$.  No continuity of $f$ is needed.

    Reference: Jungers and van de Wouw (2026), Theorem 2, row 4, on the whole space.  They ask
    for $p \ge 1$; $p > 0$ suffices. -/)
  (proof := /-- The case $C = E$ of
    \cref{thm:discreteSystem-globallyExponentiallyStableOn-of-lyapunov}. -/)]
theorem globallyExponentiallyStable_of_lyapunov (hF : ∀ k x, s.F k x () = f x)
    {c₁ c₂ c₃ p : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hp : 0 < p) (hc₃ : 0 < c₃)
    (hc₃_lt : c₃ < 1)
    (hV_lower : ∀ x, c₁ * ‖x - x_eq‖ ^ p ≤ V x) (hV_upper : ∀ x, V x ≤ c₂ * ‖x - x_eq‖ ^ p)
    (hΔV : ∀ x, V (f x) - V x ≤ -c₃ * V x) :
    s.GloballyExponentiallyStable x_eq :=
  globallyExponentiallyStableOn_of_lyapunov hF (mapsTo_univ f univ) hc₁ hc₁₂ hp hc₃ hc₃_lt
    (fun x _ => hV_lower x) (fun x _ => hV_upper x) fun x _ => hΔV x

/-! ## Weak Lyapunov functions for a set -/

/-- A **weak Lyapunov function for a set** `S` within `C` (discrete time): continuous and
nonnegative on `C`, zero exactly on `S` (so `S ⊆ C`, and `S` is closed relative to `C`), and
nonincreasing along every trajectory segment `x(k₀), …, x(k₁)` with values in `C` (the recursion
holding for `k₀ ≤ k < k₁`).  For a fixed point `x⋆` it is the case `S = {x⋆}`, where `V` is
positive definite on `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 6.1. -/
@[blueprint "ctds:sec:weakly-contracting:intro:weak-lyapunov:discrete"
  (title := "Weak Lyapunov function for a set, discrete time")
  (statement := /-- Let $C \subseteq E$ and $S \subseteq C$.  A function $V : E \to \mathbb{R}$
    is a \emph{weak Lyapunov function for} $S$ within $C$ for a discrete-time system when $V$ is
    continuous on $C$, nonnegative on $C$, vanishes exactly on $S$,
    \[ \{x \in C : V(x) = 0\} = S, \]
    and is nonincreasing along the trajectories in $C$: for every trajectory segment
    $x(k_0), \dots, x(k_1)$, satisfying the recursion for $k_0 \le k < k_1$
    (\cref{def:discreteSystem-isTrajectoryOn}), with $x(k) \in C$ for $k_0 \le k \le k_1$, the
    sequence $k \mapsto V(x(k))$ is nonincreasing on $[k_0, k_1]$.  The set $S$ is then closed
    relative to $C$.  A weak Lyapunov function for a point $x^\star$ is one for
    $S = \{x^\star\}$; it is positive definite on $C$ about $x^\star$.  This is the
    discrete-time counterpart of \cref{ctds:sec:weakly-contracting:intro:weak-lyapunov}.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~6.1. -/)]
structure IsWeakLyapunovFunctionOn (s : DiscreteSystem E Unit Y) (V : E → ℝ) (S C : Set E) :
    Prop where
  /-- `V` is continuous on `C`. -/
  continuousOn : ContinuousOn V C
  /-- `V` is nonnegative on `C`. -/
  nonneg : ∀ x ∈ C, 0 ≤ V x
  /-- `V` vanishes exactly on `S`. -/
  zero_set : {x ∈ C | V x = 0} = S
  /-- `V` does not increase along trajectory segments in `C`. -/
  antitoneOn : ∀ (k₀ k₁ : ℕ) (x : ℕ → E), s.IsTrajectoryOn (fun _ => ()) x (Ico k₀ k₁) →
    MapsTo x (Icc k₀ k₁) C → AntitoneOn (fun k => V (x k)) (Icc k₀ k₁)

end DiscreteSystem
