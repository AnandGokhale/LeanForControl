/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import LeanForControl.Contraction.Systems.ContractionBound
public import LeanForControl.Analysis.Metric.HilbertMetric
public import LeanForControl.MatrixAlgebra.PerronFrobenius
public import LeanForControl.LinearSystems.Stability.Discrete.LyapunovEquation
public import Mathlib.Analysis.Calculus.LHopital

/-!
# Examples: Lipschitz and one-sided Lipschitz dynamical systems

Worked examples that the rest of the library does not use (no blueprint nodes).

The scalar field `f(x) = -sign(x) √|x|` is continuous and nonincreasing, so its one-sided Lipschitz
constant is at most `0`.  A system with this field is forward complete and has unique solutions
forward in time, but not backward: the solution from `x₀ > 0` is `(√x₀ - t/2)²` until it reaches
`0` at time `2√x₀`, and then stays at `0`, so the solutions from `1` and from `-1` meet at `0` at
time `2`.

Five families of examples (scalar, affine, a regularized saddle-point flow, a two-neuron Hopfield
network, a biochemical network) are classified by grade of contractivity.  The Hopfield field, its
Jacobian matrix and its weighted ℓ∞ log norm are named declarations with blueprint nodes, since
the ReLU Hopfield network reuses them; so are the `tanh` Jacobian and the exact weighted ℓ∞
one-sided Lipschitz constant, which the regime examples use.
-/

@[expose] public section

open Set
open scoped LogNorm

/-! ## Lipschitz and one-sided Lipschitz maps -/

section Maps

open scoped Lipschitz

-- One-sided Lipschitz bounds of a scalar function, increment form: `f x - f y ≤ b (x - y)` for
-- `x > y` and `≥` for `x < y` iff `(f x - f y)(x - y) ≤ b (x - y)²`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equations (4.3) and (4.4).
example (f : ℝ → ℝ) (b : ℝ) :
    ((∀ x y, y < x → f x - f y ≤ b * (x - y)) ∧ ∀ x y, x < y → b * (x - y) ≤ f x - f y) ↔
      ∀ x y, (f x - f y) * (x - y) ≤ b * (x - y) ^ 2 := by
  -- multiply, or divide, by `x - y`, positive in the first case and negative in the second
  constructor
  · rintro ⟨hgt, hlt⟩ x y
    rcases lt_trichotomy y x with hyx | rfl | hxy
    · nlinarith [hgt x y hyx]
    · simp
    · nlinarith [hlt x y hxy]
  · intro h
    exact ⟨fun x y _ => by nlinarith [h x y], fun x y _ => by nlinarith [h x y]⟩

/-- On `ℝ` the pairing of the norm is the product: `osL f ≤ b` iff
`(f x - f y)(x - y) ≤ b (x - y)²`. -/
private lemma oneSidedLipschitz_le_iff_mul (f : ℝ → ℝ) (b : ℝ) :
    osL f ≤ b ↔ ∀ x y, (f x - f y) * (x - y) ≤ b * (x - y) ^ 2 := by
  simpa only [mem_univ, forall_const, Real.inner_apply, Real.norm_eq_abs, sq_abs] using
    oneSidedLipschitz_le_iff_inner (C := univ) (F := f) b

/-- The Jacobian test on `ℝ`: `osL f = sup f'`, the log norm of `v ↦ f'(x) v` being `f'(x)`. -/
private lemma oneSidedLipschitz_eq_iSup_deriv {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    osL f = ⨆ x, ((deriv f x : ℝ) : EReal) := by
  rw [oneSidedLipschitz_eq_iSup_logNorm isOpen_univ convex_univ
    (DF := fun x => deriv f x • (1 : ℝ →L[ℝ] ℝ)) fun x _ => ?_]
  · simp [logNorm_smul_one]
  · convert (hf x).hasDerivAt.hasFDerivAt using 1
    ext; simp

-- One-sided Lipschitz bounds of a differentiable scalar function: `f' ≤ b` everywhere iff
-- `(f x - f y)(x - y) ≤ b (x - y)²`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equations (4.2) and (4.4).
example {f : ℝ → ℝ} (hf : Differentiable ℝ f) (b : ℝ) :
    (∀ x, deriv f x ≤ b) ↔ ∀ x y, (f x - f y) * (x - y) ≤ b * (x - y) ^ 2 := by
  -- both sides say `osL f ≤ b`, with `osL f = sup f'`
  rw [← oneSidedLipschitz_le_iff_mul, oneSidedLipschitz_eq_iSup_deriv hf, iSup_le_iff]
  simp only [EReal.coe_le_coe_iff]

-- `x ↦ -x³` is one-sided Lipschitz with constant `0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 4.2.1.
example : osL (fun x : ℝ => -x ^ 3) ≤ 0 := by
  -- `(-x³ + y³)(x - y) = -(x² + x y + y²)(x - y)² ≤ 0`
  rw [← EReal.coe_zero, oneSidedLipschitz_le_iff_mul]
  intro x y
  nlinarith [pow_nonneg (sq_nonneg (x - y)) 2, mul_nonneg (sq_nonneg (x - y)) (sq_nonneg (x + y))]

-- `x ↦ -x³` is not Lipschitz: its derivative `-3x²` is unbounded.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 4.2.1.
example : Lip (fun x : ℝ => -x ^ 3) = ⊤ := by
  -- a finite constant `K` would give `(K + 1)³ ≤ K (K + 1)`
  by_contra hL
  set K := (Lip (fun x : ℝ => -x ^ 3)).toNNReal
  have h : |(K : ℝ) + 1| ^ 3 ≤ K * |(K : ℝ) + 1| := by
    simpa [Real.dist_eq, abs_neg, abs_pow] using
      (lipschitzOnWith_lipschitzConstant hL).dist_le_mul (K + 1 : ℝ) (mem_univ _) 0 (mem_univ _)
  have hK : (0 : ℝ) ≤ K := K.2
  rw [abs_of_pos (by positivity)] at h
  nlinarith [mul_nonneg hK (sq_nonneg (K : ℝ))]

-- A differentiable scalar function has a one-sided Lipschitz bound `b < 0` iff `sup f' < 0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 4.2.1.
example {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    (∃ b < 0, ∀ x y, (f x - f y) * (x - y) ≤ b * (x - y) ^ 2) ↔
      ⨆ x, ((deriv f x : ℝ) : EReal) < 0 := by
  -- the left side says `osL f < 0` for a real bound, with `osL f = sup f'`
  simp only [← oneSidedLipschitz_le_iff_mul, ← oneSidedLipschitz_eq_iSup_deriv hf]
  constructor
  · rintro ⟨b, hb, h⟩
    exact h.trans_lt (by exact_mod_cast hb)
  · intro h
    obtain ⟨b, hb, hb0⟩ := EReal.lt_iff_exists_real_btwn.1 h
    exact ⟨b, by exact_mod_cast hb0, hb.le⟩

-- A scalar function with a one-sided Lipschitz bound `b < 0` is strictly decreasing.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 4.2.1.
example {f : ℝ → ℝ} {b : ℝ} (hb : b < 0)
    (h : ∀ x y, (f x - f y) * (x - y) ≤ b * (x - y) ^ 2) :
    StrictAnti f := by
  intro x y hxy
  -- `(f y - f x)(y - x) ≤ b (y - x)² < 0` with `y - x > 0`
  nlinarith [h y x, sq_pos_of_pos (sub_pos.2 hxy)]

-- The converse fails: `x ↦ -x³` is strictly decreasing but has no one-sided Lipschitz bound
-- `b < 0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 4.2.1.
example : StrictAnti (fun x : ℝ => -x ^ 3) ∧
    ¬ ∃ b < 0, ∀ x y : ℝ, (-x ^ 3 - -y ^ 3) * (x - y) ≤ b * (x - y) ^ 2 := by
  refine ⟨fun x y hxy => neg_lt_neg (Odd.strictMono_pow (by decide) hxy), ?_⟩
  -- at `x = ε`, `y = 0` the bound reads `-ε² ≤ b`, false for `ε² = -b / 2`
  rintro ⟨b, hb, h⟩
  have hε : √(-b / 2) ^ 2 = -b / 2 := Real.sq_sqrt (by linarith)
  have := h √(-b / 2) 0
  nlinarith

-- `Lip(id) = osL(id) = 1`, for every regular pairing: the affine map `x ↦ A x + d` at `A = 1`,
-- `d = 0` (`lipschitzConstant_affine`, `RegularPairing.oneSidedLipschitz_affine`).
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.5(i).
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (p : RegularPairing E) :
    Lip (fun x : E => x) = 1 ∧ p.oneSidedLipschitz univ (fun x : E => x) = 1 := by
  have hLip := lipschitzConstant_affine (ContinuousLinearMap.id ℝ E) 0
  have hosL := p.oneSidedLipschitz_affine ((1 : ℝ) • 1) 0
  rw [logNorm_smul_one] at hosL
  simp only [ContinuousLinearMap.id_apply, add_zero, ContinuousLinearMap.norm_id,
    ENNReal.ofReal_one, one_apply_eq_self, one_smul, EReal.coe_one] at hLip hosL
  exact ⟨hLip, hosL⟩

-- `Lip(-id) = 1`, whereas `osL(-id) = -1`, for every regular pairing: the affine map
-- `x ↦ A x + d` at `A = -1`, `d = 0` (`lipschitzConstant_affine`,
-- `RegularPairing.oneSidedLipschitz_affine`).
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.5(i).
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (p : RegularPairing E) :
    Lip (fun x : E => -x) = 1 ∧ p.oneSidedLipschitz univ (fun x : E => -x) = -1 := by
  have hLip := lipschitzConstant_affine (-ContinuousLinearMap.id ℝ E) 0
  have hosL := p.oneSidedLipschitz_affine ((-1 : ℝ) • 1) 0
  rw [logNorm_smul_one] at hosL
  simp only [neg_apply, ContinuousLinearMap.id_apply, add_zero, norm_neg,
    ContinuousLinearMap.norm_id, ENNReal.ofReal_one, one_apply_eq_self, neg_smul,
    one_smul] at hLip hosL
  exact ⟨hLip, hosL.trans (by norm_num)⟩

end Maps

/-! ## A forward unique field whose solutions merge -/

/-- The field `-sign(x) √|x|` in pieces: `√(-x)` for `x ≤ 0` and `-√x` for `x > 0`. -/
private lemma neg_sign_mul_sqrt_abs_eq_ite :
    (fun x : ℝ => -Real.sign x * √|x|) = fun x => if x ≤ 0 then √(-x) else -√x := by
  funext x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [Real.sign_of_neg hx, abs_of_neg hx, hx.le]
  · simp
  · simp [Real.sign_of_pos hx, abs_of_pos hx, not_le.2 hx]

/-- The field `-sign(x) √|x|` is continuous: its two pieces are both `0` at `0`. -/
private lemma continuous_neg_sign_mul_sqrt_abs : Continuous fun x : ℝ => -Real.sign x * √|x| := by
  rw [neg_sign_mul_sqrt_abs_eq_ite]
  exact Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
    fun x hx => by simp [hx]

/-- The field `-sign(x) √|x|` is nonincreasing, so one-sided Lipschitz with constant `0`. -/
private lemma oneSidedLipschitz_neg_sign_mul_sqrt_abs_le :
    osL (fun x : ℝ => -Real.sign x * √|x|) ≤ 0 := by
  -- the field is antitone: each piece is, and the left piece is `≥ 0 ≥` the right one
  have hanti : Antitone fun x : ℝ => -Real.sign x * √|x| := by
    rw [neg_sign_mul_sqrt_abs_eq_ite]
    intro x y hxy
    dsimp only
    split_ifs with hy hx hx
    · exact Real.sqrt_le_sqrt (by linarith)
    · linarith
    · linarith [Real.sqrt_nonneg (-x), Real.sqrt_nonneg y]
    · exact neg_le_neg (Real.sqrt_le_sqrt hxy)
  -- an antitone scalar map has `(f x - f y)(x - y) ≤ 0`
  rw [← EReal.coe_zero, oneSidedLipschitz_le_iff_mul]
  intro x y
  rcases le_total x y with hxy | hxy <;> nlinarith [hanti hxy]

-- The field `-sign(x) √|x|` is nonincreasing, so one-sided Lipschitz with constant `0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 4.10(iv).
example : osL (fun x : ℝ => -Real.sign x * √|x|) ≤ 0 := by
  exact oneSidedLipschitz_neg_sign_mul_sqrt_abs_le

-- A system with the field `-sign(x) √|x|` is forward complete.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 4.10(iv).
example {U Y : Type*} {s : ContinuousSystem ℝ U Y} {u : ℝ → U}
    (hs : ∀ t x, s.vectorField u t x = -Real.sign x * √|x|) :
    s.IsForwardComplete u := by
  set f : ℝ → ℝ := fun x => -Real.sign x * √|x|
  have hosL : osL f ≤ ((0 : ℝ) : EReal) := by
    rw [EReal.coe_zero]
    exact oneSidedLipschitz_neg_sign_mul_sqrt_abs_le
  intro t₀ t₁ x _ hx _
  -- the autonomous system `ẋ = f(x)` has a trajectory on `[0, ∞)` from `x(t₀)`: `f` is
  -- continuous with `osL f ≤ 0`
  let s₀ : ContinuousSystem ℝ Unit Unit :=
    ContinuousSystem.timeInvariant (fun x _ => f x) (fun _ _ => ())
  obtain ⟨y, hy, hy₀⟩ := ContinuousSystem.exists_isTrajectoryOn_Ici_of_oneSidedLipschitz_le
    (s := s₀) (u := fun _ => ()) (continuous_neg_sign_mul_sqrt_abs.comp continuous_snd).continuousOn
    (b := 0) continuousOn_const (fun _ _ => hosL) le_rfl (x t₀)
  -- shifted to start at `t₀`, it is a trajectory of `s` on `[t₀, ∞)`
  have hz : s.IsTrajectoryOn u (fun t => y (t + -t₀)) (Ici t₀) :=
    (hy.comp_add_of_mapsTo (fun _ _ => rfl) (-t₀) fun t ht => by
      simpa [sub_nonneg] using ht).congr_vectorField fun τ _ => (hs τ _).symm
  -- by forward uniqueness (`osL ≤ 0`) it extends `x`
  refine ⟨_, hz, ContinuousSystem.IsTrajectoryOn.eqOn_of_oneSidedLipschitz_le
    (p := RegularPairing.ofNorm ℝ) (b := 0) continuousOn_const (fun r _ => ?_)
    (hz.mono Icc_subset_Ici_self) hx (by simp [hy₀])⟩
  rw [RegularPairing.ofNorm_oneSidedLipschitz, show s.vectorField u r = f from funext (hs r)]
  exact hosL

-- A system with the field `-sign(x) √|x|` has unique solutions forward in time.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 4.10(iv).
example {U Y : Type*} {s : ContinuousSystem ℝ U Y} {u : ℝ → U}
    (hs : ∀ t x, s.vectorField u t x = -Real.sign x * √|x|) :
    s.HasUniqueSolutions u := by
  -- `osL ≤ 0`: the system is infinitesimally nonexpansive
  refine ContinuousSystem.IsInfinitesimallyContractingOn.hasUniqueSolutions (c := 0)
    (Filter.Eventually.of_forall fun t => ?_)
  rw [show s.vectorField u t = fun x : ℝ => -Real.sign x * √|x| from funext (hs t), neg_zero,
    EReal.coe_zero]
  exact oneSidedLipschitz_neg_sign_mul_sqrt_abs_le

-- The solutions from `1` and from `-1` at time `0` reach `0` at time `2` and stay there: two
-- distinct trajectories merge in finite time, so solutions are not unique backward in time.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 4.10(iv).
example {U Y : Type*} {s : ContinuousSystem ℝ U Y} {u : ℝ → U}
    (hs : ∀ t x, s.vectorField u t x = -Real.sign x * √|x|) :
    s.IsTrajectoryOn u (fun t => if t ≤ 2 then (1 - t / 2) ^ 2 else 0) (Ici 0) ∧
      s.IsTrajectoryOn u (fun t => if t ≤ 2 then -(1 - t / 2) ^ 2 else 0) (Ici 0) := by
  set f : ℝ → ℝ := fun x => -Real.sign x * √|x|
  -- a map `X` with `X'(t) = f(X(t))` at every `t` is a trajectory: integrate the derivative
  have htraj (X : ℝ → ℝ) (hX : ∀ t, HasDerivAt X (f (X t)) t) :
      s.IsTrajectoryOn u X (Ici 0) := by
    have hg : Continuous fun τ => s.vectorField u τ (X τ) := by
      simp only [hs]
      exact continuous_neg_sign_mul_sqrt_abs.comp
        (continuous_iff_continuousAt.2 fun t => (hX t).continuousAt)
    intro a b _ _
    refine ⟨hg.intervalIntegrable a b, ?_⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ?_) (hg.intervalIntegrable a b)]
    rw [hs]
    exact hX t
  -- the solution from `1`: `(1 - t/2)²` has derivative `-(1 - t/2) = f((1 - t/2)²)` for `t ≤ 2`
  set X : ℝ → ℝ := fun t => if t ≤ 2 then (1 - t / 2) ^ 2 else 0
  have hq (t : ℝ) : HasDerivAt (fun t => (1 - t / 2) ^ 2) (-(1 - t / 2)) t :=
    ((((hasDerivAt_id t).div_const 2).const_sub 1).pow 2).congr_deriv (by norm_num; ring)
  have hfq (t : ℝ) (ht : t ≤ 2) : f ((1 - t / 2) ^ 2) = -(1 - t / 2) := by
    rcases (show 0 ≤ 1 - t / 2 by linarith).eq_or_lt with h | h
    · simp [f, ← h]
    · simp [f, Real.sign_of_pos (pow_pos h 2), Real.sqrt_sq h.le]
  have hXd (t : ℝ) : HasDerivAt X (f (X t)) t := by
    rcases lt_trichotomy t 2 with ht | rfl | ht
    · rw [show X t = (1 - t / 2) ^ 2 by simp [X, ht.le], hfq t ht.le]
      exact (hq t).congr_of_eventuallyEq (by
        filter_upwards [Iio_mem_nhds ht] with r (hr : r < 2)
        simp [X, hr.le])
    · -- at `t = 2` the one-sided derivatives are both `0`
      have h₁ : HasDerivWithinAt X 0 (Iic 2) 2 :=
        ((hq 2).hasDerivWithinAt.congr_deriv (by norm_num)).congr
          (fun r (hr : r ≤ 2) => by simp [X, hr]) (by simp [X])
      have h₂ : HasDerivWithinAt X 0 (Ici 2) 2 :=
        (hasDerivWithinAt_const 2 _ (0 : ℝ)).congr (fun r (hr : 2 ≤ r) => by
          rcases hr.eq_or_lt with rfl | hr
          · norm_num [X]
          · simp [X, not_le.2 hr]) (by norm_num [X])
      have h := h₁.union h₂
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at h
      simpa [X, f] using h
    · rw [show X t = 0 by simp [X, not_le.2 ht]]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds ht] with r (hr : 2 < r)
        simp [X, not_le.2 hr]) |>.congr_deriv (by simp [f])
  refine ⟨htraj X hXd, ?_⟩
  -- the solution from `-1` is `-X`, since `f` is odd
  have hodd (x : ℝ) : f (-x) = -f x := by simp [f, Real.sign_neg]
  have hneg : (fun t => if t ≤ 2 then -(1 - t / 2) ^ 2 else 0) = fun t => -X t := by
    funext t
    simp only [X]
    split_ifs <;> simp
  rw [hneg]
  exact htraj _ fun t => by rw [hodd]; exact (hXd t).neg

/-! ## Five families of examples

Scalar systems, affine systems, a regularized saddle-point flow, a two-neuron Hopfield network and
a biochemical reaction network, each classified by its grade of contractivity: nonexpansive,
strict or strong.  The Hopfield field, its Jacobian matrix and its weighted ℓ∞ log norm are named
(with blueprint nodes), since the ReLU network reuses them; so are the `tanh` Jacobian and the
exact weighted ℓ∞ one-sided Lipschitz constant, which the regime examples use. -/

section FamiliesOfExamples

open Matrix VectorNorm Filter Topology
open scoped NNReal ENNReal Lipschitz ContinuousSystem

/-! ### Scalar systems -/

/-- **The one-sided Lipschitz constant of the scalar family**: the one-sided Lipschitz constant
of `f(x) = -a x - b x³`, `b ≥ 0`, is `sup_x f'(x) = sup_x (-a - 3 b x²) = -a`, for every regular
pairing of `ℝ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.18,
equation (4.45). -/
theorem RegularPairing.oneSidedLipschitz_neg_mul_sub_mul_cube {a b : ℝ} (hb : 0 ≤ b)
    (p : RegularPairing ℝ) :
    p.oneSidedLipschitz univ (fun x => -a * x - b * x ^ 3) = ((-a : ℝ) : EReal) := by
  -- the Jacobian test: `osL f = sup_x μ(f'(x))`, and the log norm of `v ↦ f'(x) v` is `f'(x)`
  rw [p.oneSidedLipschitz_eq_iSup_logNorm convex_univ (by simp)
    (DF := fun x => (-a - 3 * b * x ^ 2) • (1 : ℝ →L[ℝ] ℝ)) (fun x _ => ?_)
    (by fun_prop : Continuous fun x : ℝ => (-a - 3 * b * x ^ 2) • (1 : ℝ →L[ℝ] ℝ)).continuousOn]
  · -- `sup_x (-a - 3 b x²) = -a`, attained at `x = 0`
    simp only [mem_univ, iSup_pos, logNorm_smul_one]
    refine le_antisymm (iSup_le fun x => EReal.coe_le_coe_iff.2 ?_) (le_iSup_of_le 0 (by simp))
    nlinarith [sq_nonneg x]
  · have h : HasDerivAt (fun x => -a * x - b * x ^ 3) (-a - 3 * b * x ^ 2) x := by
      refine (((hasDerivAt_id x).const_mul (-a)).sub
        ((hasDerivAt_pow 3 x).const_mul b)).congr_deriv ?_
      simp; ring
    convert h.hasFDerivAt using 1
    ext; simp

-- The one-sided Lipschitz constant of `f(x) = -a x - b x³`, `b ≥ 0`, is
-- `sup_x f'(x) = sup_x (-a - 3 b x²) = -a`, for every regular pairing of `ℝ`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.18.
example {a b : ℝ} (hb : 0 ≤ b) (p : RegularPairing ℝ) :
    p.oneSidedLipschitz univ (fun x => -a * x - b * x ^ 3) = ((-a : ℝ) : EReal) := by
  exact RegularPairing.oneSidedLipschitz_neg_mul_sub_mul_cube hb p

-- `a = b = 0`: the zero vector field is infinitesimally nonexpansive but not strictly
-- infinitesimally contracting.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.18.
example {Y : Type*} {s : ContinuousSystem ℝ Unit Y}
    (hF : ∀ t x, s.F t x () = 0) :
    s.IsInfinitesimallyContractingOn (fun _ => ()) univ 0 ∧
      ¬ s.IsStrictlyInfinitesimallyContractingOn (fun _ => ()) univ := by
  refine ⟨ContinuousSystem.IsInfinitesimallyContractingOn.of_affine 0 (fun _ => 0)
    (fun t x => by simp [hF]) ((logNorm_le_norm 0).trans (by simp)),
    fun ⟨_, h⟩ => ?_⟩
  -- the pairing `⟦0 - 0; 1 - 0⟧` is `0`, not negative
  have := h 0 1 (mem_univ _) 0 (mem_univ _) one_ne_zero
  rw [RegularPairing.normPairing_eq_inner] at this
  simp [hF] at this

-- `q = 1`, `b = 0`: the identity map is nonexpansive but not strictly contracting.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.18.
example {Y : Type*} {s : DiscreteSystem ℝ Unit Y}
    (hF : ∀ k x, s.F k x () = x) :
    s.IsContractingOn (fun _ => ()) univ 1 ∧ ¬ s.IsStrictlyContractingOn (fun _ => ()) univ := by
  have hv (k : ℕ) : s.vectorField (fun _ => ()) k = id := funext (hF k)
  refine ⟨fun k => ?_, fun h => ?_⟩
  · rw [hv, _root_.lipschitzConstant_le_iff]
    exact LipschitzWith.id.lipschitzOnWith
  · -- `dist 1 0 < dist 1 0` is false
    simpa [hF] using h 0 1 (mem_univ _) 0 (mem_univ _) one_ne_zero

/-- For `b > 0` and distinct `x, y`, `(-b x³ + b y³)(x - y) < 0`. -/
private lemma neg_mul_cube_pairing_neg {b : ℝ} (hb : 0 < b) {x y : ℝ} (hxy : x ≠ y) :
    (-b * x ^ 3 - -b * y ^ 3) * (x - y) < 0 := by
  -- `(-b x³ + b y³)(x - y) = -b (x² + x y + y²)(x - y)²`, and
  -- `4 (x² + x y + y²) = (x - y)² + 3 (x + y)² > 0`
  have hd : 0 < (x - y) ^ 2 := by positivity [sub_ne_zero.2 hxy]
  have hq : 0 < x ^ 2 + x * y + y ^ 2 := by nlinarith [sq_nonneg (x + y)]
  nlinarith [mul_pos (mul_pos hb hq) hd]

-- For `b > 0` and distinct `x, y`, `(f(x) - f(y))(x - y) = -b (x² + x y + y²)(x - y)² < 0`, with
-- `f(x) = -b x³`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.18.
example {b : ℝ} (hb : 0 < b) {x y : ℝ} (hxy : x ≠ y) :
    (-b * x ^ 3 - -b * y ^ 3) * (x - y) = -b * (x ^ 2 + x * y + y ^ 2) * (x - y) ^ 2 ∧
      (-b * x ^ 3 - -b * y ^ 3) * (x - y) < 0 := by
  exact ⟨by ring, neg_mul_cube_pairing_neg hb hxy⟩

-- `a = 0`, `b > 0`: `ẋ = -b x³` is strictly but not strongly infinitesimally contracting; its
-- one-sided Lipschitz constant is `0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.18.
example {b : ℝ} (hb : 0 < b) {Y : Type*} {s : ContinuousSystem ℝ Unit Y}
    (hF : ∀ t x, s.F t x () = -b * x ^ 3) :
    s.IsStrictlyInfinitesimallyContractingOn (fun _ => ()) univ ∧
      ∀ c > 0, ¬ s.IsInfinitesimallyContractingOn (fun _ => ()) univ c := by
  have hv (t : ℝ) : s.vectorField (fun _ => ()) t = fun x => -0 * x - b * x ^ 3 :=
    funext fun x => by simp [hF]
  refine ⟨⟨fun x hx => DifferentiableAt.norm ℝ differentiableAt_id hx,
    fun t x _ y _ hxy => ?_⟩, fun c hc h => ?_⟩
  · -- strict: `(-b x³ + b y³)(x - y) < 0`
    rw [hv, RegularPairing.normPairing_eq_inner, Real.inner_apply]
    linarith [neg_mul_cube_pairing_neg hb hxy]
  · -- not strong: `osL(-b x³) = 0` (the case `a = 0` above) is not `≤ -c < 0`
    obtain ⟨t, ht⟩ := h.exists
    rw [hv, ← RegularPairing.ofNorm_oneSidedLipschitz,
      RegularPairing.oneSidedLipschitz_neg_mul_sub_mul_cube hb.le, EReal.coe_le_coe_iff] at ht
    linarith

/-- `g(x) = q x / (1 + b |x|)` has derivative `g'(x) = q / (1 + b |x|)²` everywhere, the origin
included. -/
private lemma hasDerivAt_mul_div_one_add_mul_abs (q : ℝ) {b : ℝ} (hb : 0 ≤ b) (x : ℝ) :
    HasDerivAt (fun x => q * x / (1 + b * |x|)) (q / (1 + b * |x|) ^ 2) x := by
  -- on `x ≥ 0` the map is `q x / (1 + b x)`, on `x ≤ 0` it is `q x / (1 - b x)`
  have hpos (x : ℝ) (hx : 0 ≤ x) :
      HasDerivAt (fun x => q * x / (1 + b * x)) (q / (1 + b * x) ^ 2) x := by
    have h0 : 0 < 1 + b * x := by nlinarith [mul_nonneg hb hx]
    exact (((hasDerivAt_id' x).const_mul q).div (((hasDerivAt_id' x).const_mul b).const_add 1)
      h0.ne').congr_deriv (by field_simp; ring)
  have hneg (x : ℝ) (hx : x ≤ 0) :
      HasDerivAt (fun x => q * x / (1 + b * -x)) (q / (1 + b * -x) ^ 2) x := by
    have h0 : 0 < 1 + b * -x := by nlinarith [mul_nonneg hb (neg_nonneg.2 hx)]
    exact (((hasDerivAt_id' x).const_mul q).div
      (((hasDerivAt_neg' x).const_mul b).const_add 1) h0.ne').congr_deriv (by field_simp; ring)
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [abs_of_neg hx]
    exact (hneg x hx.le).congr_of_eventuallyEq (by
      filter_upwards [Iio_mem_nhds hx] with r (hr : r < 0)
      rw [abs_of_neg hr])
  · -- at the origin the one-sided derivatives are both `q`
    have h₁ : HasDerivWithinAt (fun x => q * x / (1 + b * |x|)) q (Iic 0) 0 :=
      ((hneg 0 le_rfl).hasDerivWithinAt.congr_deriv (by simp)).congr
        (fun r (hr : r ≤ 0) => by rw [abs_of_nonpos hr]) (by simp)
    have h₂ : HasDerivWithinAt (fun x => q * x / (1 + b * |x|)) q (Ici 0) 0 :=
      ((hpos 0 le_rfl).hasDerivWithinAt.congr_deriv (by simp)).congr
        (fun r (hr : 0 ≤ r) => by rw [abs_of_nonneg hr]) (by simp)
    have h := h₁.union h₂
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at h
    simpa using h
  · rw [abs_of_pos hx]
    exact (hpos x hx.le).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hx] with r (hr : 0 < r)
      rw [abs_of_pos hr])

/-- **The Lipschitz constant of the discrete scalar family**: `Lip(g) = q` for
`g(x) = q x / (1 + b |x|)`, `b ≥ 0`, the value of `g'` at the origin.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.18,
equation (4.46). -/
theorem lipschitzConstant_mul_div_one_add_mul_abs (q : ℝ≥0) {b : ℝ} (hb : 0 ≤ b) :
    Lip (fun x : ℝ => q * x / (1 + b * |x|)) = q := by
  -- `Lip(g) = sup |g'|`, and `0 ≤ g' ≤ g'(0) = q`
  rw [lipschitzConstant_eq_iSup_norm convex_univ (by simp)
    (DF := fun x => (q / (1 + b * |x|) ^ 2 : ℝ) • (1 : ℝ →L[ℝ] ℝ)) (fun x _ => ?_)
    (Continuous.continuousOn (by
      refine (continuous_const.div (by fun_prop : Continuous fun x : ℝ => (1 + b * |x|) ^ 2)
        fun x => ?_).smul continuous_const
      positivity))]
  · refine le_antisymm (iSup₂_le fun x _ => ?_) (le_iSup₂_of_le 0 (mem_univ _) (by simp))
    rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (div_le_self q.2 (one_le_pow₀ (by
      nlinarith [mul_nonneg hb (abs_nonneg x)])))
  · convert (hasDerivAt_mul_div_one_add_mul_abs q hb x).hasFDerivAt using 1
    ext; simp

-- `q = 1`, `b > 0`: `x(k + 1) = x(k) / (1 + b |x(k)|)` is strictly but not strongly contracting;
-- `g'(0) = 1`, so its Lipschitz constant is `1`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.18.
example {b : ℝ} (hb : 0 < b) {Y : Type*} {s : DiscreteSystem ℝ Unit Y}
    (hF : ∀ k x, s.F k x () = x / (1 + b * |x|)) :
    s.IsStrictlyContractingOn (fun _ => ()) univ ∧
      ∀ ρ : ℝ≥0, ρ < 1 → ¬ s.IsContractingOn (fun _ => ()) univ ρ := by
  have hv (k : ℕ) : s.vectorField (fun _ => ()) k = fun x => x / (1 + b * |x|) := funext (hF k)
  refine ⟨fun k x _ y _ hxy => ?_, fun ρ hρ h => ?_⟩
  · -- strict: for `y < x`, `0 ≤ g(x) - g(y) < x - y`; clear the denominators, by the signs of
    -- `x` and `y`
    have key (x y : ℝ) (hyx : y < x) :
        0 ≤ x / (1 + b * |x|) - y / (1 + b * |y|) ∧
          x / (1 + b * |x|) - y / (1 + b * |y|) < x - y := by
      have hx : 0 < 1 + b * |x| := by positivity
      have hy : 0 < 1 + b * |y| := by positivity
      rw [div_sub_div _ _ hx.ne' hy.ne', le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity),
        zero_mul]
      rcases le_or_gt 0 y with h0y | hy0
      · rw [abs_of_nonneg h0y, abs_of_nonneg (h0y.trans hyx.le)]
        have hP : 0 < b * x + b * y + b * x * (b * y) := by
          have := h0y.trans_lt hyx
          positivity
        constructor <;> nlinarith [mul_pos (sub_pos.2 hyx) hP]
      rcases le_or_gt x 0 with hx0 | h0x
      · rw [abs_of_neg hy0, abs_of_nonpos hx0]
        have hP : 0 < b * -x + b * -y + b * -x * (b * -y) := by
          have := neg_pos.2 hy0
          have := neg_nonneg.2 hx0
          positivity
        constructor <;> nlinarith [mul_pos (sub_pos.2 hyx) hP]
      · rw [abs_of_neg hy0, abs_of_pos h0x]
        constructor <;> nlinarith [mul_pos hb (pow_pos h0x 2),
          mul_pos hb (mul_pos h0x (neg_pos.2 hy0)),
          mul_pos (mul_pos (mul_pos hb hb) (mul_pos h0x (neg_pos.2 hy0))) (sub_pos.2 hyx)]
    rw [hv, Real.dist_eq, Real.dist_eq]
    rcases hxy.lt_or_gt with h | h
    · rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (key y x h).1, abs_of_pos (sub_pos.2 h)]
      exact (key y x h).2
    · rw [abs_of_nonneg (key x y h).1, abs_of_pos (sub_pos.2 h)]
      exact (key x y h).2
  · -- not strong: `Lip(g) = g'(0) = 1` is not `≤ ρ < 1`
    have h0 := h 0
    rw [hv, show (fun x : ℝ => x / (1 + b * |x|)) = fun x => ((1 : ℝ≥0) : ℝ) * x / (1 + b * |x|)
      by simp, lipschitzConstant_mul_div_one_add_mul_abs 1 hb.le, ENNReal.coe_le_coe] at h0
    exact not_le.2 hρ h0

-- `ẋ = -a x - b x³` is infinitesimally contracting with rate `a`: strongly when `a > 0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.18.
example {a b : ℝ} (hb : 0 ≤ b) {Y : Type*} {s : ContinuousSystem ℝ Unit Y}
    (hF : ∀ t x, s.F t x () = -a * x - b * x ^ 3) :
    s.IsInfinitesimallyContractingOn (fun _ => ()) univ a := by
  -- `osL f = -a` (the computation above)
  refine Filter.Eventually.of_forall fun t => ?_
  rw [show s.vectorField (fun _ => ()) t = fun x => -a * x - b * x ^ 3 from funext (hF t),
    ← RegularPairing.ofNorm_oneSidedLipschitz,
    RegularPairing.oneSidedLipschitz_neg_mul_sub_mul_cube hb]

-- `x(k + 1) = q x(k) / (1 + b |x(k)|)` is contracting with factor `q`: strongly when `q < 1`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.18.
example {q : ℝ≥0} {b : ℝ} (hb : 0 ≤ b) {Y : Type*} {s : DiscreteSystem ℝ Unit Y}
    (hF : ∀ k x, s.F k x () = q * x / (1 + b * |x|)) :
    s.IsContractingOn (fun _ => ()) univ q := by
  -- every next-state map is `g`, with `Lip(g) = q`
  intro k
  rw [show s.vectorField (fun _ => ()) k = fun x => q * x / (1 + b * |x|) from funext (hF k),
    lipschitzConstant_mul_div_one_add_mul_abs q hb]

-- `g(x) = q x / (1 + b |x|)` is differentiable everywhere, the origin included, with
-- `g'(x) = q / (1 + b |x|)²`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.18.
example (q : ℝ) {b : ℝ} (hb : 0 ≤ b) (x : ℝ) :
    HasDerivAt (fun x => q * x / (1 + b * |x|)) (q / (1 + b * |x|) ^ 2) x := by
  exact hasDerivAt_mul_div_one_add_mul_abs q hb x

-- `Lip(g) = q`, the value of `g'` at the origin.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.18.
example (q : ℝ≥0) {b : ℝ} (hb : 0 ≤ b) :
    Lip (fun x : ℝ => q * x / (1 + b * |x|)) = q := by
  exact lipschitzConstant_mul_div_one_add_mul_abs q hb

/-! ### Affine systems -/

-- The discrete-time affine system `x(k + 1) = T x(k) + e(k)` has `Lip = ‖T‖`
-- (`lipschitzConstant_affine`): it is nonexpansive when `‖T‖ ≤ 1` and strongly contracting with
-- factor `ρ` when `‖T‖ ≤ ρ < 1`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.19.
example {E U Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : DiscreteSystem E U Y}
    {u : ℕ → U} (T : E →L[ℝ] E) (e : ℕ → E)
    (hF : ∀ k x, s.vectorField u k x = T x + e k)
    {ρ : ℝ≥0} (hT : ‖T‖ ≤ ρ) :
    s.IsContractingOn u univ ρ := by
  intro k
  rw [show s.vectorField u k = fun x => T x + e k from funext (hF k), lipschitzConstant_affine,
    ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal]
  exact hT

/-- **Every vector of `WithVectorNorm N` is a vector of `V`**: `of N '' univ = univ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.19. -/
lemma image_withVectorNorm_of_univ {V : Type*} [AddCommGroup V] [Module ℝ V]
    (N : VectorNorm ℝ V) : WithVectorNorm.of N '' univ = univ :=
  image_univ_of_surjective fun z => ⟨z.vec, rfl⟩

-- For a Hurwitz `A` and every sufficiently small `ε > 0` there is `P ≻ 0` with
-- `osL_{2,P^{1/2}}(x ↦ A x + d) = μ_{2,P^{1/2}}(A) ≤ α(A) + ε < 0`, for every regular pairing.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.19.
example {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] (A : Matrix n n ℝ) (d : n → ℝ)
    (hA : LinearSystems.IsHurwitz A) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ P : Matrix n n ℝ, ∃ hP : P.PosDef,
      (∀ p : RegularPairing (WithVectorNorm (weightedEuclidean hP)),
        p.oneSidedLipschitzVec univ (fun x => A *ᵥ x + d) ≤
          ((A.spectralAbscissa + ε : ℝ) : EReal)) ∧
      A.spectralAbscissa + ε < 0 := by
  -- `α(A) < 0`; take `0 < ε < -α(A)`
  have hα := (isHurwitz_iff_spectralAbscissa_neg A).1 hA
  filter_upwards [Ioo_mem_nhdsGT (neg_pos.2 hα)] with ε hε
  -- every eigenvalue has real part `≤ α(A) < α(A) + ε`, so some `P ≻ 0` has
  -- `μ_{2,P^{1/2}}(A) < α(A) + ε`
  obtain ⟨P, hP, hPA⟩ := (isHurwitzWithRate_iff_exists_logNorm_weightedEuclidean_lt A
    (A.spectralAbscissa + ε)).1 fun ν v hv hAv => by
      have := re_le_spectralAbscissa A ((mem_spectrum_iff_exists_eigenpair _ _).2 ⟨v, hv, hAv⟩)
      linarith [hε.1]
  refine ⟨P, hP, fun p => ?_, by linarith [hε.2]⟩
  -- `osL(x ↦ A x + d) = μ(A)` for every pairing (`RegularPairing.oneSidedLipschitz_affine`)
  have h := p.oneSidedLipschitz_affine ((weightedEuclidean hP).toContinuousLinearMap A)
    (WithVectorNorm.of _ d)
  rw [RegularPairing.oneSidedLipschitzVec, image_withVectorNorm_of_univ]
  exact h.le.trans (EReal.coe_le_coe_iff.2 hPA.le)

-- For a Schur `T` some norm on `ℝⁿ` gives `Lip(x ↦ T x + e) = ‖T‖ < 1`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.19.
example {n : Type*} [Fintype n] [DecidableEq n] (T : Matrix n n ℝ) (e : n → ℝ)
    (hT : LinearSystems.IsSchur T) :
    ∃ N : VectorNorm ℝ (n → ℝ), N.lipschitzConstant univ (fun x => T *ᵥ x + e) < 1 := by
  -- a discrete Lyapunov certificate: `S ≻ 0` with `S - Tᵀ S T ≻ 0`
  obtain ⟨S, hS, hres⟩ := (LinearSystems.isSchur_iff_exists_posDef_discreteLyapunovResidual T).1 hT
  refine ⟨weightedEuclidean hS, ?_⟩
  -- the induced norm of `T` in `√(xᵀ S x)` is less than one
  have hTS : (weightedEuclidean hS).opNorm T < 1 := by
    rcases isEmpty_or_nonempty n with hn | hn
    · -- on `ℝ⁰` every operator is `0`
      rw [VectorNorm.opNorm_of_isEmpty]
      exact one_pos
    -- it is attained at some `x` with `xᵀ S x = 1`, where `xᵀ Tᵀ S T x < xᵀ S x = 1`
    obtain ⟨⟨x, hx1, hxT⟩, -⟩ := opNorm_weightedEuclidean_isGreatest_quadratic hS T
    have hx : x ≠ 0 := by
      rintro rfl
      simp at hx1
    have h := hres.dotProduct_mulVec_pos hx
    simp only [star_trivial, neg_sub, sub_mulVec, dotProduct_sub] at h
    rw [← hxT, Real.sqrt_lt' one_pos]
    simp only [mem_ofPred_eq] at hx1
    linarith
  -- so is the Lipschitz constant: `N(T x + e - (T y + e)) = N(T (x - y)) ≤ ‖T‖ N(x - y)`
  refine lt_of_le_of_lt ((weightedEuclidean hS).lipschitzConstant_le_iff
    (ℓ := ⟨(weightedEuclidean hS).opNorm T, norm_nonneg _⟩) |>.2 fun x _ y _ => ?_) ?_
  · rw [show T *ᵥ x + e - (T *ᵥ y + e) = T *ᵥ (x - y) by rw [mulVec_sub]; abel]
    exact (weightedEuclidean hS).le_opNorm T (x - y)
  · exact ENNReal.coe_lt_one_iff.2 hTS

/-- For a Schur `N`, `N - I` is Hurwitz: an eigenvalue `ν` of `N - I` has
`Re ν ≤ |ν + 1| - 1 < 0`. -/
private lemma isHurwitz_sub_one_of_isSchur {n : Type*} [Fintype n] [DecidableEq n]
    {N : Matrix n n ℝ} (hS : LinearSystems.IsSchur N) : LinearSystems.IsHurwitz (N - 1) := by
  intro ν v hv hAv
  -- `v` is an eigenvector of `N` for `ν + 1`
  have hNv : N.complexify *ᵥ v = (ν + 1) • v := by
    rw [complexify_sub, complexify_one, sub_mulVec, one_mulVec] at hAv
    rw [add_smul, one_smul, ← hAv]
    abel
  have h := hS (ν + 1) v hv hNv
  have := Complex.re_le_norm (ν + 1)
  simp only [Complex.add_re, Complex.one_re] at this
  linarith

-- A Schur nonnegative matrix `N` admits positive weights with `ηᵀ N < ηᵀ`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.19.
example {n : Type*} [Fintype n] (N : Matrix n n ℝ) (hN : N.IsNonnegative)
    (hS : LinearSystems.IsSchur N) :
    ∃ η : n → ℝ, (∀ i, 0 < η i) ∧ ∀ j, (η ᵥ* N) j < η j := by
  classical
  -- `N - I` is Metzler, and Hurwitz
  have hM : (N - 1).IsMetzler := fun i j hij => by simp [one_apply_ne hij, hN i j]
  -- Theorem A.20 (v) for `N - I`: `ηᵀ (N - I) < 0`
  obtain ⟨η, hη, h⟩ :=
    hM.isHurwitz_iff_exists_pos_vecMul_neg.1 (isHurwitz_sub_one_of_isSchur hS)
  exact ⟨η, hη, fun j => by simpa [vecMul_sub] using h j⟩

-- A Schur nonnegative matrix `N` admits positive weights with `N η' < η'`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.19.
example {n : Type*} [Fintype n] (N : Matrix n n ℝ) (hN : N.IsNonnegative)
    (hS : LinearSystems.IsSchur N) :
    ∃ η' : n → ℝ, (∀ i, 0 < η' i) ∧ ∀ i, (N *ᵥ η') i < η' i := by
  classical
  -- `N - I` is Metzler, and Hurwitz
  have hM : (N - 1).IsMetzler := fun i j hij => by simp [one_apply_ne hij, hN i j]
  -- Theorem A.20 (iv) for `N - I`: `(N - I) η' < 0`
  obtain ⟨η', hη', h⟩ :=
    hM.isHurwitz_iff_exists_pos_mulVec_neg.1 (isHurwitz_sub_one_of_isSchur hS)
  exact ⟨η', hη', fun i => by simpa [sub_mulVec] using h i⟩

/-! ### A regularized saddle-point flow

The penalty `χ(s) = a s² / 2 + b log cosh s`, the saddle function
`L(x, y) = χ(x) + κ x y - χ(y)` and its descent–ascent field
`F(x, y) = (-a x - b tanh x - κ y, κ x - a y - b tanh y)` on `ℝ²`.  The Euclidean norm is
`lpNorm ℝ 2`; the systems live on `ℝ²` carrying it. -/

/-- `(log cosh)' = sinh / cosh = tanh`. -/
private lemma hasDerivAt_log_cosh (s : ℝ) :
    HasDerivAt (fun s => Real.log (Real.cosh s)) (Real.tanh s) s := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact (Real.hasDerivAt_cosh s).log (Real.cosh_pos s).ne'

-- The descent–ascent field is `(-∂ₓL, ∂ᵧL)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.20.
example (a b κ x y : ℝ) :
    HasDerivAt (fun x => a / 2 * x ^ 2 + b * Real.log (Real.cosh x) + κ * x * y -
        (a / 2 * y ^ 2 + b * Real.log (Real.cosh y))) (a * x + b * Real.tanh x + κ * y) x ∧
      HasDerivAt (fun y => a / 2 * x ^ 2 + b * Real.log (Real.cosh x) + κ * x * y -
        (a / 2 * y ^ 2 + b * Real.log (Real.cosh y))) (κ * x - a * y - b * Real.tanh y) y := by
  constructor
  · exact (((((hasDerivAt_pow 2 x).const_mul (a / 2)).add ((hasDerivAt_log_cosh x).const_mul b)).add
      (((hasDerivAt_id' x).const_mul κ).mul_const y)).sub_const _).congr_deriv (by push_cast; ring)
  · exact ((((hasDerivAt_id' y).const_mul (κ * x)).const_add _).sub
      (((hasDerivAt_pow 2 y).const_mul (a / 2)).add
        ((hasDerivAt_log_cosh y).const_mul b))).congr_deriv (by push_cast; ring)

-- `log cosh s ∼ s² / 2` near the origin.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.20.
example : Tendsto (fun s => Real.log (Real.cosh s) / (s ^ 2 / 2)) (𝓝[≠] 0) (𝓝 1) := by
  -- L'Hôpital: `(log cosh)' / (s² / 2)' = tanh s / s → tanh'(0) = 1`
  have hsq (s : ℝ) : HasDerivAt (fun s : ℝ => s ^ 2 / 2) s s :=
    ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by push_cast; ring)
  refine HasDerivAt.lhopital_zero_nhdsNE (Eventually.of_forall hasDerivAt_log_cosh)
    (Eventually.of_forall hsq) self_mem_nhdsWithin ?_ ?_ ?_
  · simpa using (hasDerivAt_log_cosh 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · simpa using (hsq 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · simpa [div_eq_inv_mul] using (Real.hasDerivAt_tanh 0).tendsto_slope_zero

-- `log cosh s ∼ |s| - log 2` as `|s| → ∞`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.20.
example :
    Tendsto (fun s => Real.log (Real.cosh s) - (|s| - Real.log 2)) (cocompact ℝ) (𝓝 0) := by
  -- `cosh s = e^{|s|} (1 + e^{-2|s|}) / 2`, so the difference is `log (1 + e^{-2|s|})`
  have hid (s : ℝ) : Real.log (Real.cosh s) - (|s| - Real.log 2) =
      Real.log (1 + Real.exp (-2 * |s|)) := by
    have hc : Real.cosh s = Real.exp |s| * (1 + Real.exp (-2 * |s|)) / 2 := by
      rw [← Real.cosh_abs, Real.cosh_eq, mul_add, mul_one, ← Real.exp_add]
      ring_nf
    rw [hc, Real.log_div (by positivity) two_ne_zero, Real.log_mul (by positivity) (by positivity),
      Real.log_exp]
    ring
  simp only [hid]
  -- `|s| → ∞` along the cocompact filter, so `e^{-2|s|} → 0`
  have hexp : Tendsto (fun s : ℝ => Real.exp (-2 * |s|)) (cocompact ℝ) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp <|
      ((tendsto_norm_cocompact_atTop (E := ℝ)).congr Real.norm_eq_abs).const_mul_atTop_of_neg
        (by norm_num)
  have hlog : Tendsto (fun s : ℝ => 1 + Real.exp (-2 * |s|)) (cocompact ℝ) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hexp
  simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hlog

/-- **The Jacobian of the descent–ascent field**, with `sech² = 1 - tanh²`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.20. -/
lemma hasJacobianAt_descentAscent (a b κ : ℝ) (z : Fin 2 → ℝ) :
    HasJacobianAt
      (fun z => ![-a * z 0 - b * Real.tanh (z 0) - κ * z 1,
        κ * z 0 - a * z 1 - b * Real.tanh (z 1)])
      !![-a - b * (1 - Real.tanh (z 0) ^ 2), -κ; κ, -a - b * (1 - Real.tanh (z 1) ^ 2)] z := by
  -- componentwise, from the derivatives of the coordinates and of `tanh`
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 0 z
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 1 z
  have t0 := (Real.hasDerivAt_tanh (z 0)).comp_hasFDerivAt z h0
  have t1 := (Real.hasDerivAt_tanh (z 1)).comp_hasFDerivAt z h1
  rw [HasJacobianAt, hasFDerivAt_pi']
  intro i
  fin_cases i
  · refine (((h0.const_mul (-a)).sub (t0.const_mul b)).sub (h1.const_mul κ)).congr_fderiv ?_
    ext v
    simp [dotProduct, Fin.sum_univ_two]
    ring
  · refine (((h0.const_mul κ).sub (h1.const_mul a)).sub (t1.const_mul b)).congr_fderiv ?_
    ext v
    simp [dotProduct, Fin.sum_univ_two]
    ring

-- The Jacobian of the descent–ascent field, with `sech² = 1 - tanh²`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.20.
example (a b κ : ℝ) (z : Fin 2 → ℝ) :
    HasJacobianAt
      (fun z => ![-a * z 0 - b * Real.tanh (z 0) - κ * z 1,
        κ * z 0 - a * z 1 - b * Real.tanh (z 1)])
      !![-a - b * (1 - Real.tanh (z 0) ^ 2), -κ; κ, -a - b * (1 - Real.tanh (z 1) ^ 2)] z := by
  exact hasJacobianAt_descentAscent a b κ z

-- The coupling is skew-symmetric and drops out of the Euclidean log norm:
-- `μ₂(DF(x, y)) = -a - b min {sech² x, sech² y}`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.20.
example (a κ : ℝ) {b : ℝ} (hb : 0 ≤ b) (z : Fin 2 → ℝ) :
    (lpNorm ℝ 2).logNorm
        !![-a - b * (1 - Real.tanh (z 0) ^ 2), -κ; κ, -a - b * (1 - Real.tanh (z 1) ^ 2)] =
      -a - b * min (1 - Real.tanh (z 0) ^ 2) (1 - Real.tanh (z 1) ^ 2) := by
  -- `vᵀ A v = (-a - b s₀) v₀² + (-a - b s₁) v₁²`: the coupling `κ` cancels
  set s₀ := 1 - Real.tanh (z 0) ^ 2
  set s₁ := 1 - Real.tanh (z 1) ^ 2
  apply le_antisymm
  · rw [logNorm_euclidean_le_iff]
    intro v
    simp [dotProduct, mulVec, Fin.sum_univ_two]
    nlinarith [mul_nonneg (mul_nonneg hb (sub_nonneg.2 (min_le_left s₀ s₁))) (sq_nonneg (v 0)),
      mul_nonneg (mul_nonneg hb (sub_nonneg.2 (min_le_right s₀ s₁))) (sq_nonneg (v 1))]
  · -- at the basis vectors, `μ₂(A) ≥ -a - b s₀` and `μ₂(A) ≥ -a - b s₁`
    refine le_of_forall_ge fun c hc => ?_
    have h₀ := (logNorm_euclidean_le_iff _ c).1 hc ![1, 0]
    have h₁ := (logNorm_euclidean_le_iff _ c).1 hc ![0, 1]
    simp [dotProduct, mulVec, Fin.sum_univ_two] at h₀ h₁
    rcases min_cases s₀ s₁ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

/-- **The Euclidean one-sided Lipschitz constant of the descent–ascent field**:
`osL₂(F) = -a` for `F(x, y) = (-a x - b tanh x - κ y, κ x - a y - b tanh y)`, `b ≥ 0`, for every
regular pairing of the Euclidean norm.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.20,
equation (4.54). -/
theorem RegularPairing.oneSidedLipschitzVec_descentAscent (a κ : ℝ) {b : ℝ} (hb : 0 ≤ b)
    (p : RegularPairing (WithVectorNorm (lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ)))) :
    p.oneSidedLipschitzVec univ
        (fun z => ![-a * z 0 - b * Real.tanh (z 0) - κ * z 1,
          κ * z 0 - a * z 1 - b * Real.tanh (z 1)]) =
      ((-a : ℝ) : EReal) := by
  -- the Jacobian test, with the Jacobian continuous in `z` since `tanh` is
  have hJc : ContinuousOn (fun z : Fin 2 → ℝ =>
      !![-a - b * (1 - Real.tanh (z 0) ^ 2), -κ; κ, -a - b * (1 - Real.tanh (z 1) ^ 2)]) univ := by
    have hcont : Continuous Real.tanh :=
      continuous_iff_continuousAt.2 fun x => (Real.hasDerivAt_tanh x).continuousAt
    refine Continuous.continuousOn (continuous_pi fun i => continuous_pi fun j => ?_)
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, of_apply, cons_val', cons_val_zero,
        cons_val_one, cons_val_fin_one] <;>
      fun_prop
  rw [p.oneSidedLipschitzVec_eq_iSup_logNorm convex_univ (by simp)
    (fun z _ => hasJacobianAt_descentAscent a b κ z) hJc]
  apply le_antisymm
  · -- `vᵀ DF(z) v = -a ‖v‖² - b (sech² z₀ v₀² + sech² z₁ v₁²) ≤ -a ‖v‖²`
    refine iSup₂_le fun z _ => EReal.coe_le_coe_iff.2 ((logNorm_euclidean_le_iff _ _).2 fun v => ?_)
    simp [dotProduct, mulVec, Fin.sum_univ_two]
    nlinarith [mul_nonneg (mul_nonneg hb (sub_nonneg.2 (Real.tanh_sq_lt_one (z 0)).le))
        (sq_nonneg (v 0)),
      mul_nonneg (mul_nonneg hb (sub_nonneg.2 (Real.tanh_sq_lt_one (z 1)).le)) (sq_nonneg (v 1))]
  · -- `μ₂(DF(t, t)) ≥ -a - b sech² t → -a` as `t → ∞`, since `tanh t → 1`
    have htanh : Tendsto Real.tanh atTop (𝓝 1) := by
      -- `tanh t = (1 - e^{-2t}) / (1 + e^{-2t})`
      have h : Tendsto (fun t => (1 - Real.exp (-t) ^ 2) / (1 + Real.exp (-t) ^ 2)) atTop
          (𝓝 ((1 - 0 ^ 2) / (1 + 0 ^ 2))) :=
        (tendsto_const_nhds.sub (Real.tendsto_exp_neg_atTop_nhds_zero.pow 2)).div
          (tendsto_const_nhds.add (Real.tendsto_exp_neg_atTop_nhds_zero.pow 2)) (by norm_num)
      rw [show ((1 : ℝ) - 0 ^ 2) / (1 + 0 ^ 2) = 1 by norm_num] at h
      refine h.congr fun t => ?_
      have h1 : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [Real.tanh_eq, div_eq_div_iff (by positivity) (by positivity)]
      linear_combination (-2 * Real.exp (-t)) * h1
    have hlim : Tendsto (fun t => ((-a - b * (1 - Real.tanh t ^ 2) : ℝ) : EReal)) atTop
        (𝓝 ((-a : ℝ) : EReal)) := by
      have h := (((htanh.pow 2).const_sub 1).const_mul b).const_sub (-a)
      rw [one_pow, sub_self, mul_zero, sub_zero] at h
      exact (continuous_coe_real_ereal.tendsto _).comp h
    refine le_of_tendsto hlim (Eventually.of_forall fun t => ?_)
    -- at `![t, t]`, `μ₂(DF) ≥ e₀ᵀ DF e₀ = -a - b sech² t`
    refine le_iSup₂_of_le ![t, t] (mem_univ _) (EReal.coe_le_coe_iff.2 ?_)
    refine le_of_forall_ge fun c hc => ?_
    have h₀ := (logNorm_euclidean_le_iff _ c).1 hc ![1, 0]
    simpa [dotProduct, mulVec, Fin.sum_univ_two] using h₀

-- `osL₂(F) = -a`, for every regular pairing of the Euclidean norm.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.20.
example (a κ : ℝ) {b : ℝ} (hb : 0 ≤ b)
    (p : RegularPairing (WithVectorNorm (lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ)))) :
    p.oneSidedLipschitzVec univ
        (fun z => ![-a * z 0 - b * Real.tanh (z 0) - κ * z 1,
          κ * z 0 - a * z 1 - b * Real.tanh (z 1)]) =
      ((-a : ℝ) : EReal) := by
  exact RegularPairing.oneSidedLipschitzVec_descentAscent a κ hb p

-- `a = b = 0`: the rotation (the zero field when `κ = 0`) is infinitesimally nonexpansive but not
-- strictly infinitesimally contracting.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.20.
example (κ : ℝ) {Y : Type*}
    {s : ContinuousSystem (WithVectorNorm (lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ))) Unit Y}
    (hF : ∀ t z, (s.F t z ()).vec = ![-κ * z.vec 1, κ * z.vec 0]) :
    s.IsInfinitesimallyContractingOn (fun _ => ()) univ 0 ∧
      ¬ s.IsStrictlyInfinitesimallyContractingOn (fun _ => ()) univ := by
  constructor
  · -- `(F z - F z̄) ⬝ (z - z̄) = 0`: the rotation is skew-symmetric
    rw [← image_withVectorNorm_of_univ,
      ContinuousSystem.isInfinitesimallyContractingOn_iff_vectorNorm
        (f := fun z _ => ![-κ * z 1, κ * z 0]) fun t z _ => hF t z]
    refine Eventually.of_forall fun _ => ?_
    rw [← weightedEuclidean_one, oneSidedLipschitz_weightedEuclidean_le_iff]
    intro z _ zbar _
    simp [dotProduct, Fin.sum_univ_two]
    linarith
  · -- at `z = e₀`, `z̄ = 0` the pairing is `0`, not negative
    revert s
    rw [← weightedEuclidean_one]
    intro s hF h
    have := h.2 0 (WithVectorNorm.of _ ![1, 0]) (mem_univ _) 0 (mem_univ _)
      (fun h0 => by simpa using congrArg (fun z => z.vec 0) h0)
    rw [RegularPairing.normPairing_eq_inner, WithVectorNorm.inner_weightedEuclidean] at this
    simp [hF, dotProduct, Fin.sum_univ_two] at this

/-- `tanh` is increasing: `(u - w)(tanh u - tanh w) ≥ 0`. -/
private lemma mul_tanh_sub_tanh_nonneg (u w : ℝ) :
    0 ≤ (u - w) * (Real.tanh u - Real.tanh w) := by
  rcases le_total u w with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h)
      (sub_nonpos.2 (Real.tanh_strictMono.monotone h))
  · exact mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (Real.tanh_strictMono.monotone h))

/-- For `b > 0` and distinct `z, z̄`, `(z - z̄)ᵀ (F(z) - F(z̄)) < 0`, with
`F(x, y) = (-b tanh x - κ y, κ x - b tanh y)`. -/
private lemma dotProduct_sub_tanh_field_neg (κ : ℝ) {b : ℝ} (hb : 0 < b)
    {z zbar : Fin 2 → ℝ} (hz : z ≠ zbar) :
    (z - zbar) ⬝ᵥ (![-b * Real.tanh (z 0) - κ * z 1, κ * z 0 - b * Real.tanh (z 1)] -
        ![-b * Real.tanh (zbar 0) - κ * zbar 1, κ * zbar 0 - b * Real.tanh (zbar 1)]) < 0 := by
  -- the coupling cancels: the product is `-b ∑ (zᵢ - z̄ᵢ)(tanh zᵢ - tanh z̄ᵢ)`
  have hid : (z - zbar) ⬝ᵥ (![-b * Real.tanh (z 0) - κ * z 1, κ * z 0 - b * Real.tanh (z 1)] -
        ![-b * Real.tanh (zbar 0) - κ * zbar 1, κ * zbar 0 - b * Real.tanh (zbar 1)]) =
      -(b * ((z 0 - zbar 0) * (Real.tanh (z 0) - Real.tanh (zbar 0)) +
        (z 1 - zbar 1) * (Real.tanh (z 1) - Real.tanh (zbar 1)))) := by
    simp [dotProduct, Fin.sum_univ_two]
    ring
  rw [hid, neg_lt_zero]
  refine mul_pos hb ?_
  -- each term is `≥ 0`, and `> 0` in a coordinate where `z ≠ z̄`, as `tanh` is strictly increasing
  have hpos {u w : ℝ} (h : u ≠ w) : 0 < (u - w) * (Real.tanh u - Real.tanh w) := by
    rcases h.lt_or_gt with h | h
    · exact mul_pos_of_neg_of_neg (sub_neg.2 h) (sub_neg.2 (Real.tanh_strictMono h))
    · exact mul_pos (sub_pos.2 h) (sub_pos.2 (Real.tanh_strictMono h))
  have hi : z 0 ≠ zbar 0 ∨ z 1 ≠ zbar 1 := by
    by_contra h
    push Not at h
    exact hz (funext (Fin.forall_fin_two.2 h))
  rcases hi with hi | hi
  · exact add_pos_of_pos_of_nonneg (hpos hi) (mul_tanh_sub_tanh_nonneg _ _)
  · exact add_pos_of_nonneg_of_pos (mul_tanh_sub_tanh_nonneg _ _) (hpos hi)

-- `a = 0`, `b > 0`: for distinct `z = (x, y)` and `z̄ = (x̄, ȳ)`,
-- `(z - z̄)ᵀ (F(z) - F(z̄)) = -b ((x - x̄)(tanh x - tanh x̄) + (y - ȳ)(tanh y - tanh ȳ)) < 0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.20.
example (κ : ℝ) {b : ℝ} (hb : 0 < b) {z zbar : Fin 2 → ℝ} (hz : z ≠ zbar) :
    (z - zbar) ⬝ᵥ (![-b * Real.tanh (z 0) - κ * z 1, κ * z 0 - b * Real.tanh (z 1)] -
        ![-b * Real.tanh (zbar 0) - κ * zbar 1, κ * zbar 0 - b * Real.tanh (zbar 1)]) =
      -b * ((z 0 - zbar 0) * (Real.tanh (z 0) - Real.tanh (zbar 0)) +
        (z 1 - zbar 1) * (Real.tanh (z 1) - Real.tanh (zbar 1))) ∧
    (z - zbar) ⬝ᵥ (![-b * Real.tanh (z 0) - κ * z 1, κ * z 0 - b * Real.tanh (z 1)] -
        ![-b * Real.tanh (zbar 0) - κ * zbar 1, κ * zbar 0 - b * Real.tanh (zbar 1)]) < 0 := by
  refine ⟨?_, dotProduct_sub_tanh_field_neg κ hb hz⟩
  simp [dotProduct, Fin.sum_univ_two]
  ring

-- `a = 0`, `b > 0`: the flow is strictly but not strongly infinitesimally contracting.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.20.
example (κ : ℝ) {b : ℝ} (hb : 0 < b) {Y : Type*}
    {s : ContinuousSystem (WithVectorNorm (lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ))) Unit Y}
    (hF : ∀ t z, (s.F t z ()).vec =
      ![-b * Real.tanh (z.vec 0) - κ * z.vec 1, κ * z.vec 0 - b * Real.tanh (z.vec 1)]) :
    s.IsStrictlyInfinitesimallyContractingOn (fun _ => ()) univ ∧
      ∀ c > 0, ¬ s.IsInfinitesimallyContractingOn (fun _ => ()) univ c := by
  constructor
  · -- strict: the Euclidean norm is differentiable away from `0`, and the pairing is
    -- `(z - z̄)ᵀ (F(z) - F(z̄)) < 0`
    revert s
    rw [← weightedEuclidean_one]
    intro s hF
    refine ⟨fun z hz => differentiableAt_id.norm ℝ hz, fun t z _ zbar _ hz => ?_⟩
    rw [RegularPairing.normPairing_eq_inner, WithVectorNorm.inner_weightedEuclidean]
    simp only [ContinuousSystem.vectorField_apply, WithVectorNorm.vec_sub, hF, one_mulVec]
    rw [dotProduct_comm]
    exact dotProduct_sub_tanh_field_neg κ hb fun h => hz (WithVectorNorm.ext h)
  · -- not strong: at `z = (T, 0)`, `z̄ = (-T, 0)` with `T = b / c` the rate `c` would force
    -- `tanh T ≥ 1`
    intro c hc h
    rw [← image_withVectorNorm_of_univ,
      ContinuousSystem.isInfinitesimallyContractingOn_iff_vectorNorm
        (f := fun z _ => ![-b * Real.tanh (z 0) - κ * z 1, κ * z 0 - b * Real.tanh (z 1)])
        fun t z _ => hF t z] at h
    obtain ⟨t, ht⟩ := h.exists
    rw [← weightedEuclidean_one, oneSidedLipschitz_weightedEuclidean_le_iff] at ht
    have hT : 0 < b / c := div_pos hb hc
    have hcT : c * (b / c) = b := mul_div_cancel₀ b hc.ne'
    have := ht ![b / c, 0] (mem_univ _) ![-(b / c), 0] (mem_univ _)
    simp [dotProduct, Fin.sum_univ_two, Real.tanh_neg] at this
    nlinarith [mul_pos hb hT, Real.tanh_lt_one (b / c)]

-- The flow is infinitesimally contracting with rate `a`: strongly when `a > 0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.20.
example (κ : ℝ) {a b : ℝ} (hb : 0 ≤ b) {Y : Type*}
    {s : ContinuousSystem (WithVectorNorm (lpNorm ℝ 2 : VectorNorm ℝ (Fin 2 → ℝ))) Unit Y}
    (hF : ∀ t z, (s.F t z ()).vec =
      ![-a * z.vec 0 - b * Real.tanh (z.vec 0) - κ * z.vec 1,
        κ * z.vec 0 - a * z.vec 1 - b * Real.tanh (z.vec 1)]) :
    s.IsInfinitesimallyContractingOn (fun _ => ()) univ a := by
  -- `(F z - F z̄) ⬝ (z - z̄) = -a ‖z - z̄‖² - b ∑ (zᵢ - z̄ᵢ)(tanh zᵢ - tanh z̄ᵢ) ≤ -a ‖z - z̄‖²`,
  -- as `tanh` is increasing
  rw [← image_withVectorNorm_of_univ,
    ContinuousSystem.isInfinitesimallyContractingOn_iff_vectorNorm
      (f := fun z _ => ![-a * z 0 - b * Real.tanh (z 0) - κ * z 1,
        κ * z 0 - a * z 1 - b * Real.tanh (z 1)]) fun t z _ => hF t z]
  refine Eventually.of_forall fun _ => ?_
  rw [← weightedEuclidean_one, oneSidedLipschitz_weightedEuclidean_le_iff]
  intro z _ zbar _
  simp [dotProduct, Fin.sum_univ_two]
  nlinarith [mul_nonneg hb (mul_tanh_sub_tanh_nonneg (z 0) (zbar 0)),
    mul_nonneg hb (mul_tanh_sub_tanh_nonneg (z 1) (zbar 1))]

/-! ### A two-neuron Hopfield network -/

/-- **The two-neuron Hopfield field** with activation `φ`: `f(x, u) = -x + A Φ(x) + u`, with
`A = [[0, a], [b, 0]]` and `Φ(x) = (φ(x₁), φ(x₂))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.22,
equation (4.55). -/
@[blueprint "ctds:eq:two-neuron-Hopfield"
  (title := "Two-neuron Hopfield field")
  (statement := /-- For $a, b \in \mathbb{R}$ and an activation function
    $\varphi : \mathbb{R} \to \mathbb{R}$, the two-neuron Hopfield field on $\mathbb{R}^2$ with
    input $u \in \mathbb{R}^2$ is
    \[ f_{\mathrm{HNN}}(x, u) = -x + A \Phi(x) + u, \qquad
      A = \begin{bmatrix} 0 & a \\ b & 0 \end{bmatrix}, \qquad
      \Phi(x) = \begin{bmatrix} \varphi(x_1) \\ \varphi(x_2) \end{bmatrix}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Example~4.22,
    equation~(4.55). -/)]
def twoNeuronHopfield (a b : ℝ) (φ : ℝ → ℝ) (x u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  -x + !![0, a; b, 0] *ᵥ (fun i => φ (x i)) + u

/-- **The two-neuron Hopfield Jacobian** for the activation slopes `d = (d₁, d₂)`:
`-I₂ + A diag(d₁, d₂) = [[-1, a d₂], [b d₁, -1]]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.22,
equation (4.56). -/
@[blueprint "ctds:eq:two-neuron-Hopfield-Jacobian:matrix"
  (title := "Two-neuron Hopfield Jacobian matrix")
  (statement := /-- For $a, b \in \mathbb{R}$ and $d = (d_1, d_2) \in \mathbb{R}^2$, the matrix
    \[ -I_2 + A \operatorname{diag}(d_1, d_2)
      = \begin{bmatrix} -1 & a d_2 \\ b d_1 & -1 \end{bmatrix}, \qquad
      A = \begin{bmatrix} 0 & a \\ b & 0 \end{bmatrix}. \]
    For $\varphi = \tanh$ and $d_i = 1 - \tanh^2 x_i$ it is the Jacobian of the two-neuron
    Hopfield field (\cref{ctds:eq:two-neuron-Hopfield-Jacobian}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Example~4.22,
    equation~(4.56). -/)]
def twoNeuronHopfieldJacobian (a b : ℝ) (d : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  -1 + !![0, a; b, 0] * diagonal d

/-- The two-neuron Hopfield Jacobian entrywise: `[[-1, a d₂], [b d₁, -1]]`. -/
theorem twoNeuronHopfieldJacobian_eq (a b : ℝ) (d : Fin 2 → ℝ) :
    twoNeuronHopfieldJacobian a b d = !![-1, a * d 1; b * d 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoNeuronHopfieldJacobian, vecMul_diagonal]

/-- **The Jacobian of the Hopfield field**: if the activation `φ` has derivative `dᵢ` at `xᵢ` for
each `i`, the Hopfield field has at `x` the two-neuron Hopfield Jacobian with the slopes `d`. -/
@[blueprint "lem:hasJacobianAt-twoNeuronHopfield"
  (title := "Jacobian of the two-neuron Hopfield field for a differentiable activation")
  (latexEnv := "lemma")
  (statement := /-- Let $a, b \in \mathbb{R}$, $u, x \in \mathbb{R}^2$, and
    $\varphi : \mathbb{R} \to \mathbb{R}$ with derivative $d_i$ at $x_i$ for $i = 1, 2$.  The
    two-neuron Hopfield field (\cref{ctds:eq:two-neuron-Hopfield}) has at $x$ the Jacobian matrix
    (\cref{def:hasJacobianAt}) $-I_2 + A \operatorname{diag}(d_1, d_2)$
    (\cref{ctds:eq:two-neuron-Hopfield-Jacobian:matrix}). -/)
  (proof := /-- The map $\Phi$ acts entrywise, so its derivative at $x$ is
    $\operatorname{diag}(d_1, d_2)$; the field $-x + A \Phi(x) + u$ then has derivative
    $-I_2 + A \operatorname{diag}(d_1, d_2)$ by linearity and the chain rule. -/)]
theorem hasJacobianAt_twoNeuronHopfield (a b : ℝ) {φ : ℝ → ℝ} {d : Fin 2 → ℝ} (u : Fin 2 → ℝ)
    {x : Fin 2 → ℝ}
    (hφ : ∀ i, HasDerivAt φ (d i) (x i)) :
    HasJacobianAt (fun x => twoNeuronHopfield a b φ x u) (twoNeuronHopfieldJacobian a b d) x := by
  -- `Φ` acts entrywise, so its derivative at `x` is `diag(d)`
  have hΦ : HasFDerivAt (fun x i => φ (x i)) (diagonal d).toCLM x := by
    rw [hasFDerivAt_pi']
    intro i
    refine ((hφ i).comp_hasFDerivAt x
      (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ => ℝ) i x)).congr_fderiv ?_
    ext v
    simp [mulVec_diagonal]
  refine (((hasFDerivAt_id x).neg.add
    ((!![0, a; b, 0] : Matrix (Fin 2) (Fin 2) ℝ).toCLM.hasFDerivAt.comp x hΦ)).add_const
      u).congr_fderiv ?_
  ext v i
  fin_cases i <;> simp [twoNeuronHopfieldJacobian_eq, mulVec, dotProduct,
    Fin.sum_univ_two, vecMul_diagonal, add_comm]

/-- **The Jacobian of the `tanh` Hopfield field**: at `x`, the two-neuron Hopfield Jacobian with
the slopes `dᵢ = 1 - tanh² xᵢ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.22,
equation (4.56). -/
@[blueprint "ctds:eq:two-neuron-Hopfield-Jacobian"
  (title := "Jacobian of the two-neuron Hopfield field")
  (latexEnv := "example")
  (statement := /-- For $a, b \in \mathbb{R}$ and an input $u \in \mathbb{R}^2$, the two-neuron
    Hopfield field with $\varphi = \tanh$ (\cref{ctds:eq:two-neuron-Hopfield}) has, at every
    $x \in \mathbb{R}^2$, the Jacobian matrix (\cref{def:hasJacobianAt})
    $-I_2 + A \operatorname{diag}(d_1(x_1), d_2(x_2))$
    (\cref{ctds:eq:two-neuron-Hopfield-Jacobian:matrix}) with
    $d_i(x_i) = 1 - \tanh^2(x_i)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Example~4.22,
    equation~(4.56). -/)
  (proof := /-- $\tanh' = 1 - \tanh^2$ (\cref{lem:real-hasDerivAt-tanh}); the field is
    $-x + A \Phi(x) + u$ with $\Phi$ acting entrywise, so its derivative is
    $-I_2 + A \operatorname{diag}(\tanh'(x_1), \tanh'(x_2))$
    (\cref{lem:hasJacobianAt-twoNeuronHopfield}). -/)]
theorem hasJacobianAt_twoNeuronHopfield_tanh (a b : ℝ) (u x : Fin 2 → ℝ) :
    HasJacobianAt (fun x => twoNeuronHopfield a b Real.tanh x u)
      (twoNeuronHopfieldJacobian a b fun i => 1 - Real.tanh (x i) ^ 2) x :=
  hasJacobianAt_twoNeuronHopfield a b u fun i => Real.hasDerivAt_tanh (x i)

/-- **The weighted ℓ∞ log norm of the Hopfield Jacobian**: for `a, b ≥ 0`, slopes `d ≥ 0` and
`η > 0`, `μ_{∞,[η]⁻¹}(-I₂ + A diag(d)) = max {-1 + a d₂ η₂ / η₁, -1 + b d₁ η₁ / η₂}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.22,
equation (4.57). -/
@[blueprint "ctds:eq:two-neuron-Hopfield-lognorm"
  (title := "Weighted $\\ell_\\infty$ log norm of the two-neuron Hopfield Jacobian")
  (latexEnv := "example")
  (statement := /-- Let $a, b \ge 0$, $d \in \mathbb{R}^2_{\ge 0}$ and
    $\eta \in \mathbb{R}^2_{>0}$.  The log norm (\cref{def:vectorNorm-logNorm}) of the
    two-neuron Hopfield Jacobian matrix (\cref{ctds:eq:two-neuron-Hopfield-Jacobian:matrix}) in
    the diagonally weighted $\ell_\infty$ norm (\cref{def:vectorNorm-weightedLinfty}) is
    \[ \mu_{\infty,[\eta]^{-1}}\bigl(-I_2 + A \operatorname{diag}(d)\bigr)
      = \max\Bigl\{-1 + a d_2 \frac{\eta_2}{\eta_1},\ -1 + b d_1 \frac{\eta_1}{\eta_2}\Bigr\}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Example~4.22,
    equation~(4.57). -/)
  (proof := /-- The weighted $\ell_\infty$ log norm is the largest of the row terms
    $m_{ii} + \sum_{j \ne i} |m_{ij}| \eta_j / \eta_i$ (\cref{thm:logNorm-linfty-diagonal}).  The
    off-diagonal entries $a d_2$ and $b d_1$ are nonnegative, so the rows give
    $-1 + a d_2 \eta_2 / \eta_1$ and $-1 + b d_1 \eta_1 / \eta_2$. -/)]
theorem logNorm_weightedLinfty_twoNeuronHopfieldJacobian {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {d : Fin 2 → ℝ} (hd : ∀ i, 0 ≤ d i)
    {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) :
    (weightedLinfty hη).logNorm (twoNeuronHopfieldJacobian a b d) =
      max (-1 + a * d 1 * (η 1 / η 0)) (-1 + b * d 0 * (η 0 / η 1)) := by
  -- row `i` contributes `Mᵢᵢ + ∑_{j ≠ i} |Mᵢⱼ| ηⱼ / ηᵢ`, and the off-diagonal entries are `≥ 0`
  rw [logNorm_linfty_diagonal hη]
  simp [Fin.univ_succ, twoNeuronHopfieldJacobian_eq,
    abs_of_nonneg (mul_nonneg ha (hd 1)), abs_of_nonneg (mul_nonneg hb (hd 0))]
  ring_nf

/-- **The exact one-sided Lipschitz constant of the `tanh` Hopfield field** in the diagonally
weighted ℓ∞ norm, for every regular pairing of it and every input value `u`:
`osL_{∞,[η]⁻¹}(f) = -1 + max {a η₂ / η₁, b η₁ / η₂}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.22,
equation (4.58). -/
@[blueprint "ctds:eq:two-neuron-Hopfield-osL"
  (title := "One-sided Lipschitz constant of the two-neuron Hopfield field")
  (latexEnv := "example")
  (statement := /-- Let $a, b > 0$, $\eta \in \mathbb{R}^2_{>0}$, $u \in \mathbb{R}^2$, and
    $\pair{\cdot}{\cdot}$ a regular pairing (\cref{def:regularPairing}) on $\mathbb{R}^2$
    carrying the diagonally weighted $\ell_\infty$ norm (\cref{def:vectorNorm-weightedLinfty}).
    The one-sided Lipschitz constant (\cref{def:regularPairing-oneSidedLipschitzVec}) on
    $\mathbb{R}^2$ of the two-neuron Hopfield field with $\varphi = \tanh$
    (\cref{ctds:eq:two-neuron-Hopfield}) is
    \[ \operatorname{osL}_{\infty,[\eta]^{-1}}\bigl(f_{\mathrm{HNN}}(\cdot, u)\bigr)
      = -1 + \max\Bigl\{a \frac{\eta_2}{\eta_1},\ b \frac{\eta_1}{\eta_2}\Bigr\}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Example~4.22,
    equation~(4.58). -/)
  (proof := /-- The field is continuously differentiable with Jacobian
    $-I_2 + A \operatorname{diag}(d_1(x_1), d_2(x_2))$, $d_i = 1 - \tanh^2 \in (0, 1]$
    (\cref{ctds:eq:two-neuron-Hopfield-Jacobian}), so its one-sided Lipschitz constant is the
    supremum over $x$ of the log norm of the Jacobian (\cref{ctds:eq:osLip:norm-Jacobian}).  By
    \cref{ctds:eq:two-neuron-Hopfield-lognorm} that log norm is
    $\max\{-1 + a d_2(x_2) \eta_2 / \eta_1,\ -1 + b d_1(x_1) \eta_1 / \eta_2\}$, increasing in
    $d_1, d_2 \le 1$; both reach $1$ at $x = 0$, where the supremum is attained. -/)]
theorem RegularPairing.oneSidedLipschitzVec_twoNeuronHopfield_tanh {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b)
    {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i)
    (p : RegularPairing (WithVectorNorm (weightedLinfty hη)))
    (u : Fin 2 → ℝ) :
    p.oneSidedLipschitzVec univ (fun x => twoNeuronHopfield a b Real.tanh x u) =
      ((-1 + Max.max (a * (η 1 / η 0)) (b * (η 0 / η 1)) : ℝ) : EReal) := by
  -- the Jacobian `-I₂ + A diag(d(x))`, `dᵢ(xᵢ) = 1 - tanh² xᵢ`, is continuous in `x`
  have htanh : Continuous Real.tanh :=
    continuous_iff_continuousAt.2 fun x => (Real.hasDerivAt_tanh x).continuousAt
  rw [p.oneSidedLipschitzVec_eq_iSup_logNorm convex_univ (by simp)
    (fun x _ => hasJacobianAt_twoNeuronHopfield_tanh a b u x)
    (by simp only [twoNeuronHopfieldJacobian_eq]; fun_prop)]
  -- each log norm is `max {-1 + a d₂ η₂ / η₁, -1 + b d₁ η₁ / η₂}` with `0 ≤ dᵢ ≤ 1`, and `d = 1`
  -- at `x = 0`
  rw [← max_add_add_left]
  refine le_antisymm (iSup₂_le fun x _ => ?_) (le_iSup₂_of_le 0 (mem_univ _) ?_)
  · rw [logNorm_weightedLinfty_twoNeuronHopfieldJacobian ha.le hb.le
      (fun i => sub_nonneg.2 (Real.tanh_sq_lt_one (x i)).le) hη, EReal.coe_le_coe_iff]
    refine max_le_max ?_ ?_
    · nlinarith [mul_nonneg ha.le (div_pos (hη 1) (hη 0)).le, sq_nonneg (Real.tanh (x 1))]
    · nlinarith [mul_nonneg hb.le (div_pos (hη 0) (hη 1)).le, sq_nonneg (Real.tanh (x 0))]
  · simp only [Pi.zero_apply, Real.tanh_zero]
    rw [logNorm_weightedLinfty_twoNeuronHopfieldJacobian ha.le hb.le (fun _ => by norm_num) hη]
    norm_num

/-- The vector `(√a, √b)` is an eigenvector of `-I₂ + A` for the eigenvalue `-1 + √(a b)`. -/
private lemma twoNeuronHopfieldJacobian_one_mulVec_sqrt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    twoNeuronHopfieldJacobian a b 1 *ᵥ ![√a, √b] = (-1 + √(a * b)) • ![√a, √b] := by
  ext i
  fin_cases i <;> simp [twoNeuronHopfieldJacobian_eq, mulVec, dotProduct, Fin.sum_univ_two,
    Real.sqrt_mul ha.le]
  · linear_combination (-√b) * Real.mul_self_sqrt ha.le
  · linear_combination (-√a) * Real.mul_self_sqrt hb.le

/-- **The log norm of the Hopfield Jacobian at the origin**: in every norm,
`μ(-I₂ + A) ≥ -1 + √(a b)`, since `-1 + √(a b)` is an eigenvalue of `-I₂ + A`, with eigenvector
`(√a, √b)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.22. -/
theorem neg_one_add_sqrt_le_logNorm_twoNeuronHopfieldJacobian {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b)
    (N : VectorNorm ℝ (Fin 2 → ℝ)) :
    -1 + √(a * b) ≤ N.logNorm (twoNeuronHopfieldJacobian a b 1) := by
  -- Lumer's inequality at the eigenvector `v = (√a, √b)`: `λ ‖v‖² = ⟦J v; v⟧ ≤ μ(J) ‖v‖²`
  have h := (RegularPairing.ofNorm (WithVectorNorm N)).pairing_le_logNorm
    (N.toContinuousLinearMap (twoNeuronHopfieldJacobian a b 1)) (WithVectorNorm.of N ![√a, √b])
  rw [VectorNorm.toContinuousLinearMap_apply, twoNeuronHopfieldJacobian_one_mulVec_sqrt ha hb,
    WithVectorNorm.of_smul, RegularPairing.smul_self] at h
  have hv0 : WithVectorNorm.of N ![√a, √b] ≠ 0 := fun h0 =>
    (Real.sqrt_pos.2 ha).ne' (congrFun (congrArg WithVectorNorm.vec h0) 0)
  exact le_of_mul_le_mul_right h (pow_pos (norm_pos_iff.2 hv0) 2)

/-- **The Hopfield terms at the weight `η = (√a, √b)`**: both terms `a η₂ / η₁` and `b η₁ / η₂`
are `√(a b)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.22. -/
lemma max_hopfield_terms_at_sqrt_weight {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    max (a * (√b / √a)) (b * (√a / √b)) = √(a * b) := by
  have hab : a * (√b / √a) = √(a * b) := by
    rw [Real.sqrt_mul ha.le]
    field_simp
    rw [Real.sq_sqrt ha.le]
  have hba : b * (√a / √b) = √(a * b) := by
    rw [Real.sqrt_mul ha.le]
    field_simp
    rw [Real.sq_sqrt hb.le]
  rw [hab, hba, max_self]

/-- For every weight `η > 0`, the larger of `a η₂ / η₁` and `b η₁ / η₂` is at least `√(a b)`:
the two terms multiply to `a b`. -/
private lemma sqrt_mul_le_max_hopfield_terms {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) :
    √(a * b) ≤ max (a * (η 1 / η 0)) (b * (η 0 / η 1)) := by
  have hx : 0 ≤ a * (η 1 / η 0) := mul_nonneg ha.le (div_pos (hη 1) (hη 0)).le
  have hy : 0 ≤ b * (η 0 / η 1) := mul_nonneg hb.le (div_pos (hη 0) (hη 1)).le
  have hxy : a * (η 1 / η 0) * (b * (η 0 / η 1)) = a * b := by
    field_simp [(hη 0).ne', (hη 1).ne']
  rw [Real.sqrt_le_left (hx.trans (le_max_left _ _)), sq, ← hxy]
  exact mul_le_mul (le_max_left _ _) (le_max_right _ _) hy (hx.trans (le_max_left _ _))

-- The optimal diagonally weighted ℓ∞ one-sided Lipschitz constant of the `tanh` Hopfield field:
-- `inf_{η > 0} osL_{∞,[η]⁻¹}(f) = -1 + √(a b)`, for every input `u`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (4.59).
example {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b)
    (u : Fin 2 → ℝ) :
    ⨅ (η : Fin 2 → ℝ) (hη : ∀ i, 0 < η i),
        (weightedLinfty hη).oneSidedLipschitz univ (fun x => twoNeuronHopfield a b Real.tanh x u) =
      ((-1 + √(a * b) : ℝ) : EReal) := by
  -- each weight gives `-1 + max {a η₂ / η₁, b η₁ / η₂}`
  simp_rw [← RegularPairing.ofNorm_oneSidedLipschitzVec,
    RegularPairing.oneSidedLipschitzVec_twoNeuronHopfield_tanh ha hb]
  refine le_antisymm (iInf₂_le_of_le ![√a, √b] (by simp [ha, hb]) (le_of_eq ?_))
    (le_iInf₂ fun η hη => EReal.coe_le_coe_iff.2 ?_)
  · -- at `η = (√a, √b)` both terms are `√(a b)`
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, max_hopfield_terms_at_sqrt_weight ha hb]
  · -- the two terms multiply to `a b`, so the larger one is at least `√(a b)`
    linarith [sqrt_mul_le_max_hopfield_terms ha hb hη]

-- `a b < 1`: with `η = (√a, √b)` the network is strongly infinitesimally contracting with rate
-- `1 - √(a b)`, for every input; no diagonally weighted ℓ∞ norm gives a better rate ((4.59)
-- above).
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.22.
example {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b < 1)
    {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) (hη_eq : η = ![√a, √b])
    {Y : Type*} {s : ContinuousSystem (WithVectorNorm (weightedLinfty hη)) (Fin 2 → ℝ) Y}
    (hF : ∀ t x v, (s.F t x v).vec = twoNeuronHopfield a b Real.tanh x.vec v)
    (u : ℝ → Fin 2 → ℝ) :
    0 < 1 - √(a * b) ∧ s.IsInfinitesimallyContractingOn u univ (1 - √(a * b)) := by
  subst hη_eq
  refine ⟨sub_pos.2 ((Real.sqrt_lt' one_pos).2 (by simpa using hab)), ?_⟩
  rw [← image_withVectorNorm_of_univ,
    ContinuousSystem.isInfinitesimallyContractingOn_iff_vectorNorm hF]
  -- at every time, the constant at `η = (√a, √b)` is `-1 + √(a b)`
  refine Eventually.of_forall fun t => ?_
  rw [← RegularPairing.ofNorm_oneSidedLipschitzVec,
    RegularPairing.oneSidedLipschitzVec_twoNeuronHopfield_tanh ha hb hη, EReal.coe_le_coe_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, max_hopfield_terms_at_sqrt_weight ha hb]
  linarith

-- `a b = 1`: with `η = (√a, √b)` the network is infinitesimally nonexpansive but not strongly
-- infinitesimally contracting.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.22.
example {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b = 1)
    {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) (hη_eq : η = ![√a, √b])
    {Y : Type*} {s : ContinuousSystem (WithVectorNorm (weightedLinfty hη)) (Fin 2 → ℝ) Y}
    (hF : ∀ t x v, (s.F t x v).vec = twoNeuronHopfield a b Real.tanh x.vec v)
    (u : ℝ → Fin 2 → ℝ) :
    s.IsInfinitesimallyContractingOn u univ 0 ∧
      ∀ c > 0, ¬ s.IsInfinitesimallyContractingOn u univ c := by
  subst hη_eq
  -- at every time, the constant at `η = (√a, √b)` is `-1 + √(a b) = 0`
  have hosL (t : ℝ) : (weightedLinfty hη).oneSidedLipschitz univ
      (fun x => twoNeuronHopfield a b Real.tanh x (u t)) = 0 := by
    rw [← RegularPairing.ofNorm_oneSidedLipschitzVec,
      RegularPairing.oneSidedLipschitzVec_twoNeuronHopfield_tanh ha hb hη]
    simp [max_hopfield_terms_at_sqrt_weight ha hb, hab]
  simp only [← image_withVectorNorm_of_univ,
    ContinuousSystem.isInfinitesimallyContractingOn_iff_vectorNorm hF, hosL]
  refine ⟨.of_forall fun t => by simp, fun c hc h => ?_⟩
  obtain ⟨t, ht⟩ := h.exists
  linarith [EReal.coe_nonneg.1 ht]

-- The Jacobian at the origin, `-I₂ + A`, has the eigenvalue `-1 + √(a b)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.22.
example {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ v : Fin 2 → ℝ, v ≠ 0 ∧
      twoNeuronHopfieldJacobian a b 1 *ᵥ v = (-1 + √(a * b)) • v := by
  -- the eigenvector `(√a, √b)`
  exact ⟨![√a, √b], fun h => (Real.sqrt_pos.2 ha).ne' (congrFun h 0),
    twoNeuronHopfieldJacobian_one_mulVec_sqrt ha hb⟩

/-- In every norm, the one-sided Lipschitz constant of the `tanh` Hopfield field is at least the
log norm of its Jacobian at the origin, `-I₂ + A`. -/
private lemma logNorm_le_oneSidedLipschitz_twoNeuronHopfield_tanh (a b : ℝ)
    (N : VectorNorm ℝ (Fin 2 → ℝ)) (u : Fin 2 → ℝ) :
    (N.logNorm (twoNeuronHopfieldJacobian a b 1) : EReal) ≤
      N.oneSidedLipschitz univ (fun x => twoNeuronHopfield a b Real.tanh x u) := by
  rw [N.oneSidedLipschitz_eq_iSup_logNorm isOpen_univ convex_univ
    (fun x _ => hasJacobianAt_twoNeuronHopfield_tanh a b u x)]
  refine le_iSup₂_of_le (0 : Fin 2 → ℝ) (mem_univ _) (le_of_eq ?_)
  simp [Pi.one_def]

-- `a b = 1`: in no norm is the network strongly infinitesimally contracting.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.22.
example {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b = 1)
    (N : VectorNorm ℝ (Fin 2 → ℝ))
    {Y : Type*} {s : ContinuousSystem (WithVectorNorm N) (Fin 2 → ℝ) Y}
    (hF : ∀ t x v, (s.F t x v).vec = twoNeuronHopfield a b Real.tanh x.vec v)
    (u : ℝ → Fin 2 → ℝ) :
    ∀ c > 0, ¬ s.IsInfinitesimallyContractingOn u univ c := by
  intro c hc h
  rw [← image_withVectorNorm_of_univ,
    ContinuousSystem.isInfinitesimallyContractingOn_iff_vectorNorm hF] at h
  obtain ⟨t, ht⟩ := h.exists
  -- the constant is at least the log norm of the Jacobian at `0`, `-I₂ + A`, which is at least
  -- `-1 + √(a b) = 0`
  have h0 := EReal.coe_le_coe_iff.1
    ((logNorm_le_oneSidedLipschitz_twoNeuronHopfield_tanh a b N (u t)).trans ht)
  have := neg_one_add_sqrt_le_logNorm_twoNeuronHopfieldJacobian ha hb N
  rw [hab, Real.sqrt_one] at this
  linarith

-- `a b > 1`: in no norm is the network infinitesimally nonexpansive.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.22.
example {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : 1 < a * b)
    (N : VectorNorm ℝ (Fin 2 → ℝ))
    {Y : Type*} {s : ContinuousSystem (WithVectorNorm N) (Fin 2 → ℝ) Y}
    (hF : ∀ t x v, (s.F t x v).vec = twoNeuronHopfield a b Real.tanh x.vec v)
    (u : ℝ → Fin 2 → ℝ) :
    ¬ s.IsInfinitesimallyContractingOn u univ 0 := by
  intro h
  rw [← image_withVectorNorm_of_univ,
    ContinuousSystem.isInfinitesimallyContractingOn_iff_vectorNorm hF] at h
  obtain ⟨t, ht⟩ := h.exists
  -- the constant is at least the log norm of the Jacobian at `0`, `-I₂ + A`, which is at least
  -- `-1 + √(a b) > 0`
  have h0 := EReal.coe_le_coe_iff.1
    ((logNorm_le_oneSidedLipschitz_twoNeuronHopfield_tanh a b N (u t)).trans ht)
  have h1 : 1 < √(a * b) := by rw [Real.lt_sqrt zero_le_one]; simpa using hab
  linarith [neg_one_add_sqrt_le_logNorm_twoNeuronHopfieldJacobian ha hb N]

-- `a = 2`, `b = 1/8`: in the ℓ∞ norm, `osL_∞(f) = -1 + max {a, b} = 1`, for every regular pairing.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.22.
example (p : RegularPairing (WithVectorNorm (lpNorm ℝ ⊤ : VectorNorm ℝ (Fin 2 → ℝ))))
    (u : Fin 2 → ℝ) :
    p.oneSidedLipschitzVec univ (fun x => twoNeuronHopfield 2 (1 / 8) Real.tanh x u) = 1 := by
  -- the ℓ∞ norm is the diagonally weighted one with `η = 1`
  have h1 : ∀ i, (0 : ℝ) < (1 : Fin 2 → ℝ) i := fun _ => one_pos
  have hN : (lpNorm ℝ ⊤ : VectorNorm ℝ (Fin 2 → ℝ)) = weightedLinfty h1 := by
    ext x
    simp [weightedLinfty]
  revert p
  rw [hN]
  intro p
  rw [RegularPairing.oneSidedLipschitzVec_twoNeuronHopfield_tanh (by norm_num) (by norm_num) h1]
  norm_num

/-! ### A biochemical reaction network

The field `f(x, y) = (-k₀ x + k₁ y - k₂ (yₘₐₓ - y) x, -k₁ y + k₂ (yₘₐₓ - y) x)` on `ℝ²`, written
in the coordinates `z = (z 0, z 1) = (x, y)`, with the input entering the first equation, on the
rectangle `V = [0, ∞) × [0, yₘₐₓ]`. -/

/-- **The Jacobian of the biochemical field**, with a constant input `v` added to the first
equation: `[[-k₀ - k₂ (yₘₐₓ - y), k₁ + k₂ x], [k₂ (yₘₐₓ - y), -k₁ - k₂ x]]` at `z = (x, y)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.24. -/
theorem hasJacobianAt_biochemical (k₀ k₁ k₂ yₘₐₓ v : ℝ) (z : Fin 2 → ℝ) :
    HasJacobianAt
      (fun z => ![-k₀ * z 0 + k₁ * z 1 - k₂ * (yₘₐₓ - z 1) * z 0 + v,
        -k₁ * z 1 + k₂ * (yₘₐₓ - z 1) * z 0])
      !![-k₀ - k₂ * (yₘₐₓ - z 1), k₁ + k₂ * z 0; k₂ * (yₘₐₓ - z 1), -k₁ - k₂ * z 0] z := by
  -- each entry is a polynomial in `z 0` and `z 1`
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 0 z
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 1 z
  rw [HasJacobianAt, hasFDerivAt_pi']
  intro i
  fin_cases i
  · refine ((((h0.const_mul (-k₀)).add (h1.const_mul k₁)).sub
      (((h1.const_sub yₘₐₓ).const_mul k₂).mul h0)).add_const v).congr_fderiv ?_
    ext w
    simp [dotProduct, Fin.sum_univ_two]
    ring
  · refine (((h1.const_mul (-k₁)).add
      (((h1.const_sub yₘₐₓ).const_mul k₂).mul h0))).congr_fderiv ?_
    ext w
    simp [dotProduct, Fin.sum_univ_two]
    ring

-- The Jacobian of the biochemical field.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.24.
example (k₀ k₁ k₂ yₘₐₓ : ℝ) (z : Fin 2 → ℝ) :
    HasJacobianAt
      (fun z => ![-k₀ * z 0 + k₁ * z 1 - k₂ * (yₘₐₓ - z 1) * z 0,
        -k₁ * z 1 + k₂ * (yₘₐₓ - z 1) * z 0])
      !![-k₀ - k₂ * (yₘₐₓ - z 1), k₁ + k₂ * z 0; k₂ * (yₘₐₓ - z 1), -k₁ - k₂ * z 0] z := by
  simpa using hasJacobianAt_biochemical k₀ k₁ k₂ yₘₐₓ 0 z

/-- The Jacobian of the biochemical field is Metzler on `V`: its off-diagonal entries
`k₁ + k₂ x` and `k₂ (yₘₐₓ - y)` are nonnegative there. -/
private lemma isMetzler_jacobian_biochemical (k₀ : ℝ) {k₁ k₂ yₘₐₓ : ℝ} (hk₁ : 0 < k₁)
    (hk₂ : 0 < k₂) {z : Fin 2 → ℝ} (hz : z ∈ univ.pi ![Ici 0, Icc 0 yₘₐₓ]) :
    (!![-k₀ - k₂ * (yₘₐₓ - z 1), k₁ + k₂ * z 0; k₂ * (yₘₐₓ - z 1), -k₁ - k₂ * z 0] :
      Matrix (Fin 2) (Fin 2) ℝ).IsMetzler := by
  intro i j hij
  have hx : 0 ≤ z 0 := hz 0 (mem_univ _)
  have hy : z 1 ≤ yₘₐₓ := (hz 1 (mem_univ _)).2
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ne_eq, not_true_eq_false, zero_ne_one,
      one_ne_zero, not_false_eq_true, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one, ge_iff_le] at hij ⊢
  · positivity
  · nlinarith

-- The Jacobian is Metzler on `V`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.24.
example (k₀ : ℝ) {k₁ k₂ yₘₐₓ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    ∀ z ∈ univ.pi ![Ici 0, Icc 0 yₘₐₓ],
      (!![-k₀ - k₂ * (yₘₐₓ - z 1), k₁ + k₂ * z 0; k₂ * (yₘₐₓ - z 1), -k₁ - k₂ * z 0] :
        Matrix (Fin 2) (Fin 2) ℝ).IsMetzler := by
  exact fun z hz => isMetzler_jacobian_biochemical k₀ hk₁ hk₂ hz

/-- **Invariance of the rectangle for the biochemical network**: the rectangle
`V = [0, ∞) × [0, yₘₐₓ]` is forward invariant whenever the input `w(t)` entering the first
equation is nonnegative.  The penalty `W(z) = (min z₀ 0)² + (min z₁ 0)² + (min (yₘₐₓ - z₁) 0)²`,
zero exactly on `V`, satisfies `Ẇ ≤ L W` along a trajectory (bounded on a segment), so it stays
zero.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.24(i). -/
theorem isForwardInvariant_biochemical {k₀ k₁ k₂ yₘₐₓ : ℝ} (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁)
    (hk₂ : 0 ≤ k₂) (hyₘₐₓ : 0 ≤ yₘₐₓ) {U Y : Type*} {s : ContinuousSystem (Fin 2 → ℝ) U Y}
    {u : ℝ → U} {w : ℝ → ℝ} (hw : ∀ t, 0 ≤ w t)
    (hF : ∀ t z, s.F t z (u t) = ![-k₀ * z 0 + k₁ * z 1 - k₂ * (yₘₐₓ - z 1) * z 0 + w t,
      -k₁ * z 1 + k₂ * (yₘₐₓ - z 1) * z 0]) :
    s.IsForwardInvariant u (univ.pi ![Ici 0, Icc 0 yₘₐₓ]) := by
  intro t₀ t₁ x hx hx₀ t ht
  -- the penalty `W(z) = (min z₀ 0)² + (min z₁ 0)² + (min (yₘₐₓ - z₁) 0)²` vanishes exactly on `V`;
  -- `r ↦ (min r 0)²` has derivative `2 min r 0`, also at `0`, where it is `O(r²)`
  have hg (r : ℝ) : HasDerivAt (fun r : ℝ => min r 0 ^ 2) (2 * min r 0) r := by
    rcases lt_trichotomy r 0 with h | rfl | h
    · refine ((hasDerivAt_pow 2 r).congr_of_eventuallyEq ((eventually_lt_nhds h).mono
        fun q hq => by simp [min_eq_left hq.le])).congr_deriv (by simp [min_eq_left h.le])
    · rw [hasDerivAt_iff_isLittleO_nhds_zero]
      refine (Asymptotics.IsBigO.of_bound 1 (.of_forall fun q => ?_)).trans_isLittleO
        (Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two)
      have : min q 0 ^ 2 ≤ q ^ 2 := by
        rcases le_total q 0 with hq | hq
        · rw [min_eq_left hq]
        · rw [min_eq_right hq]; nlinarith [sq_nonneg q]
      simpa using this
    · exact ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ((eventually_gt_nhds h).mono
        fun q hq => by simp [min_eq_right hq.le])).congr_deriv (by simp [min_eq_right h.le])
  set W : (Fin 2 → ℝ) → ℝ := fun z => min (z 0) 0 ^ 2 + min (z 1) 0 ^ 2 + min (yₘₐₓ - z 1) 0 ^ 2
  have hW (z : Fin 2 → ℝ) : HasFDerivAt W
      ((2 * min (z 0) 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
        (2 * min (z 1) 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1 -
        (2 * min (yₘₐₓ - z 1) 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)
      z := by
    have h0 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 0 z
    have h1 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 1 z
    refine ((((hg (z 0)).comp_hasFDerivAt z h0).add ((hg (z 1)).comp_hasFDerivAt z h1)).add
      ((hg (yₘₐₓ - z 1)).comp_hasFDerivAt z (h1.const_sub yₘₐₓ))).congr_fderiv ?_
    ext v
    simp
    ring
  have hgc : ContDiff ℝ 1 fun r : ℝ => min r 0 ^ 2 := by
    refine contDiff_one_iff_deriv.2 ⟨fun r => (hg r).differentiableAt, ?_⟩
    rw [show deriv (fun r : ℝ => min r 0 ^ 2) = fun r => 2 * min r 0 from
      funext fun r => (hg r).deriv]
    exact continuous_const.mul (continuous_id.min continuous_const)
  have hWl : LocallyLipschitz W :=
    (((hgc.comp (by fun_prop : ContDiff ℝ 1 fun z : Fin 2 → ℝ => z 0)).add
      (hgc.comp (by fun_prop : ContDiff ℝ 1 fun z : Fin 2 → ℝ => z 1))).add
      (hgc.comp (by fun_prop : ContDiff ℝ 1 fun z : Fin 2 → ℝ => yₘₐₓ - z 1))).locallyLipschitz
  -- along the trajectory, bounded by `B`, the derivative of `W` is at most `L W`
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hx.continuousOn ordConnected_Icc)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB t ht)
  have hrate (z : Fin 2 → ℝ) (hz0 : |z 0| ≤ B) (hz1 : |z 1| ≤ B) (v : ℝ) (hv : 0 ≤ v) :
      2 * min (z 0) 0 * (-k₀ * z 0 + k₁ * z 1 - k₂ * (yₘₐₓ - z 1) * z 0 + v) +
        2 * min (z 1) 0 * (-k₁ * z 1 + k₂ * (yₘₐₓ - z 1) * z 0) -
        2 * min (yₘₐₓ - z 1) 0 * (-k₁ * z 1 + k₂ * (yₘₐₓ - z 1) * z 0) ≤
      (k₁ + k₂ * (yₘₐₓ + 3 * B)) * W z := by
    obtain ⟨hz0l, hz0u⟩ := abs_le.1 hz0
    obtain ⟨hz1l, hz1u⟩ := abs_le.1 hz1
    have hL : 0 ≤ k₁ + k₂ * (yₘₐₓ + B) := add_nonneg hk₁ (mul_nonneg hk₂ (by linarith))
    simp only [W]
    by_cases h0 : z 0 < 0
    · by_cases h1 : z 1 < 0
      · rw [min_eq_left h0.le, min_eq_left h1.le, min_eq_right (by linarith : 0 ≤ yₘₐₓ - z 1)]
        nlinarith [mul_nonneg hk₀ (sq_nonneg (z 0)), mul_nonneg hk₁ (sq_nonneg (z 0 - z 1)),
          mul_nonneg hk₁ (sq_nonneg (z 1)), mul_nonpos_of_nonpos_of_nonneg h0.le hv,
          mul_nonneg (mul_nonneg hk₂ (by linarith : 0 ≤ yₘₐₓ - z 1)) (sq_nonneg (z 0)),
          mul_nonneg (mul_nonneg hk₂ (by linarith : 0 ≤ yₘₐₓ - z 1)) (sq_nonneg (z 0 - z 1)),
          mul_nonneg (mul_nonneg hk₂ (by linarith : 0 ≤ 3 * B + z 1))
            (add_nonneg (sq_nonneg (z 0)) (sq_nonneg (z 1)))]
      by_cases h2 : yₘₐₓ < z 1
      · rw [min_eq_left h0.le, min_eq_right (not_lt.1 h1),
          min_eq_left (by linarith : yₘₐₓ - z 1 ≤ 0)]
        nlinarith [mul_nonneg hk₀ (sq_nonneg (z 0)), mul_nonpos_of_nonpos_of_nonneg h0.le hv,
          mul_nonneg hk₁ (mul_nonneg (by linarith : 0 ≤ -z 0) (not_lt.1 h1)),
          mul_nonneg hk₁ (mul_nonneg (by linarith : 0 ≤ z 1 - yₘₐₓ) (not_lt.1 h1)),
          mul_nonneg (mul_nonneg hk₂ (by linarith : 0 ≤ B - z 1 + yₘₐₓ)) (sq_nonneg (z 0)),
          mul_nonneg (mul_nonneg hk₂ (by linarith : 0 ≤ B + z 0)) (sq_nonneg (z 1 - yₘₐₓ)),
          mul_nonneg hL (add_nonneg (sq_nonneg (z 0)) (sq_nonneg (yₘₐₓ - z 1)))]
      · rw [min_eq_left h0.le, min_eq_right (not_lt.1 h1),
          min_eq_right (by linarith : 0 ≤ yₘₐₓ - z 1)]
        nlinarith [mul_nonneg hk₀ (sq_nonneg (z 0)), mul_nonpos_of_nonpos_of_nonneg h0.le hv,
          mul_nonneg hk₁ (mul_nonneg (by linarith : 0 ≤ -z 0) (not_lt.1 h1)),
          mul_nonneg (mul_nonneg hk₂ (by linarith : 0 ≤ yₘₐₓ - z 1)) (sq_nonneg (z 0)),
          mul_nonneg (add_nonneg hL (mul_nonneg hk₂ (by linarith : 0 ≤ 2 * B))) (sq_nonneg (z 0))]
    · by_cases h1 : z 1 < 0
      · rw [min_eq_right (not_lt.1 h0), min_eq_left h1.le,
          min_eq_right (by linarith : 0 ≤ yₘₐₓ - z 1)]
        nlinarith [mul_nonneg hk₁ (sq_nonneg (z 1)),
          mul_nonneg (mul_nonneg hk₂ (by linarith : 0 ≤ yₘₐₓ - z 1))
            (mul_nonneg (not_lt.1 h0) (by linarith : 0 ≤ -z 1)),
          mul_nonneg (add_nonneg hL (mul_nonneg hk₂ (by linarith : 0 ≤ 2 * B))) (sq_nonneg (z 1))]
      by_cases h2 : yₘₐₓ < z 1
      · rw [min_eq_right (not_lt.1 h0), min_eq_right (not_lt.1 h1),
          min_eq_left (by linarith : yₘₐₓ - z 1 ≤ 0)]
        nlinarith [mul_nonneg hk₁ (mul_nonneg (by linarith : 0 ≤ z 1 - yₘₐₓ) (not_lt.1 h1)),
          mul_nonneg (mul_nonneg hk₂ (not_lt.1 h0)) (sq_nonneg (z 1 - yₘₐₓ)),
          mul_nonneg (add_nonneg hL (mul_nonneg hk₂ (by linarith : 0 ≤ 2 * B)))
            (sq_nonneg (yₘₐₓ - z 1))]
      · rw [min_eq_right (not_lt.1 h0), min_eq_right (not_lt.1 h1),
          min_eq_right (by linarith : 0 ≤ yₘₐₓ - z 1)]
        simp
  -- so `W(x(t)) ≤ W(x(t₀)) e^{L (t - t₀)} = 0`
  have hdecay := hx.le_mul_exp_of_lieDerivative_le (V := fun _ => W) (S := univ)
    (by
      rw [← preimage_univ (f := Prod.snd)]
      exact hWl.locallyLipschitzOn.comp_snd) (fun _ _ => mem_univ _)
    (.of_forall fun τ _ => (hW (x τ)).differentiableAt.comp (τ, x τ) differentiableAt_snd)
    (c := -(k₁ + k₂ * (yₘₐₓ + 3 * B))) (.of_forall fun τ hτ => ?_) t ht
  · have hW0 : W (x t₀) = 0 := by
      have h0 : 0 ≤ x t₀ 0 := hx₀ 0 (mem_univ _)
      have h1 : x t₀ 1 ∈ Icc 0 yₘₐₓ := hx₀ 1 (mem_univ _)
      simp [W, h0, h1.1, h1.2]
    rw [hW0, zero_mul] at hdecay
    have h0 := sq_nonneg (min (x t 0) 0)
    have h1 := sq_nonneg (min (x t 1) 0)
    have h2 := sq_nonneg (min (yₘₐₓ - x t 1) 0)
    intro i _
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, mem_Ici]
      nlinarith [min_le_left (x t 0) 0, min_le_right (x t 0) 0]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, mem_Icc]
      constructor
      · nlinarith [min_le_left (x t 1) 0, min_le_right (x t 1) 0]
      · nlinarith [min_le_left (yₘₐₓ - x t 1) 0, min_le_right (yₘₐₓ - x t 1) 0]
  · -- the rate bound, at the point `x(τ)` of norm at most `B`
    have hτ' := Ioo_subset_Icc_self hτ
    rw [ContinuousSystem.lieDerivative_eq_fderiv _ _ (hW (x τ)).differentiableAt,
      (hW (x τ)).fderiv, hF, neg_neg]
    convert hrate (x τ) (by simpa using (norm_le_pi_norm (x τ) 0).trans (hB τ hτ'))
      (by simpa using (norm_le_pi_norm (x τ) 1).trans (hB τ hτ')) (w τ) (hw τ) using 1
    simp

/-- **Forward completeness of the biochemical network on its rectangle**: for a continuous
nonnegative input `w(t)` entering the first equation, solutions from `V = [0, ∞) × [0, yₘₐₓ]` are
forward complete: they stay in `V`, where `ẋ ≤ k₁ yₘₐₓ + w(t)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.24(i). -/
theorem isForwardCompleteOn_biochemical {k₀ k₁ k₂ yₘₐₓ : ℝ} (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁)
    (hk₂ : 0 ≤ k₂) (hyₘₐₓ : 0 ≤ yₘₐₓ) {U Y : Type*} {s : ContinuousSystem (Fin 2 → ℝ) U Y}
    {u : ℝ → U} {w : ℝ → ℝ} (hw : ∀ t, 0 ≤ w t) (hwc : Continuous w)
    (hF : ∀ t z, s.F t z (u t) = ![-k₀ * z 0 + k₁ * z 1 - k₂ * (yₘₐₓ - z 1) * z 0 + w t,
      -k₁ * z 1 + k₂ * (yₘₐₓ - z 1) * z 0])
    (t₀ : ℝ) :
    s.IsForwardCompleteOn u t₀ (univ.pi ![Ici 0, Icc 0 yₘₐₓ]) := by
  have hinv := isForwardInvariant_biochemical hk₀ hk₁ hk₂ hyₘₐₓ hw hF
  refine ContinuousSystem.isForwardCompleteOn_of_forall_mapsTo_isCompact ?_ fun x₀ hx₀ T => ?_
  · -- the field `(t, z) ↦ f(z) + (w(t), 0)` is continuous
    have hv : Function.uncurry (s.vectorField u) = fun p : ℝ × (Fin 2 → ℝ) =>
        ![-k₀ * p.2 0 + k₁ * p.2 1 - k₂ * (yₘₐₓ - p.2 1) * p.2 0 + w p.1,
          -k₁ * p.2 1 + k₂ * (yₘₐₓ - p.2 1) * p.2 0] :=
      funext fun p => hF p.1 p.2
    rw [hv]
    fun_prop
  -- on `[t₀, T]`, with `w ≤ M` there, `x` stays in `V` and `ẋ ≤ k₁ yₘₐₓ + M`
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hwc.continuousOn (s := Icc t₀ T)
  refine ⟨univ.pi ![Icc 0 (x₀ 0 + (k₁ * yₘₐₓ + M) * (T - t₀)), Icc 0 yₘₐₓ],
    isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc,
    fun t₁ hT x hx hx₀' t ht => ?_⟩
  have hxV := hinv t₀ t₁ x hx (hx₀' ▸ hx₀) t ht
  have hTt : t ≤ T := ht.2.trans hT
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM t₀ ⟨le_rfl, ht.1.trans hTt⟩)
  -- the first coordinate grows at most linearly, at the rate `k₁ yₘₐₓ + M`
  have hgrow : x t 0 - x t₀ 0 ≤ ∫ _ in t₀..t, (k₁ * yₘₐₓ + M) := by
    refine (hx.mono (Icc_subset_Icc_right ht.2)).sub_le_integral_of_fderiv_le ht.1
      (V := fun z => z 0) (D := univ)
      (by fun_prop : ContDiff ℝ 1 fun z : Fin 2 → ℝ => z 0).locallyLipschitz.locallyLipschitzOn
      (fun _ _ => mem_univ _)
      (.of_forall fun τ _ => (by fun_prop : Differentiable ℝ fun z : Fin 2 → ℝ => z 0) _)
      intervalIntegrable_const (.of_forall fun τ hτ => ?_)
    have hτV := hinv t₀ t₁ x hx (hx₀' ▸ hx₀) τ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩
    have hz0 : 0 ≤ x τ 0 := hτV 0 (mem_univ _)
    have hz1 : x τ 1 ∈ Icc 0 yₘₐₓ := hτV 1 (mem_univ _)
    have hwM : w τ ≤ M :=
      (le_abs_self _).trans (by simpa using hM τ ⟨hτ.1.le, hτ.2.le.trans hTt⟩)
    rw [(hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 0 (x τ)).fderiv]
    simp only [ContinuousLinearMap.proj_apply, ContinuousSystem.vectorField_apply, hF,
      Matrix.cons_val_zero]
    nlinarith [mul_nonneg hk₀ hz0, mul_nonneg hk₁ (sub_nonneg.2 hz1.2),
      mul_nonneg (mul_nonneg hk₂ (sub_nonneg.2 hz1.2)) hz0]
  rw [intervalIntegral.integral_const, smul_eq_mul, hx₀'] at hgrow
  intro i _
  fin_cases i
  · have hc : 0 ≤ k₁ * yₘₐₓ + M := add_nonneg (mul_nonneg hk₁ hyₘₐₓ) hM0
    refine ⟨hxV 0 (mem_univ _), show x t 0 ≤ _ by
      nlinarith [mul_le_mul_of_nonneg_right (sub_le_sub_right hTt t₀) hc]⟩
  · exact hxV 1 (mem_univ _)

-- For a constant input `ū ≥ 0` the system is monotone on `V`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.24(i).
example {k₀ k₁ k₂ yₘₐₓ ū : ℝ} (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hyₘₐₓ : 0 < yₘₐₓ)
    (hū : 0 ≤ ū) {Y : Type*} {s : ContinuousSystem (Fin 2 → ℝ) Unit Y}
    (hF : ∀ t z, s.F t z () = ![-k₀ * z 0 + k₁ * z 1 - k₂ * (yₘₐₓ - z 1) * z 0 + ū,
      -k₁ * z 1 + k₂ * (yₘₐₓ - z 1) * z 0]) :
    ∀ t ≥ 0, MonotoneOn (fun z => φ[s]_t z) (univ.pi ![Ici 0, Icc 0 yₘₐₓ]) := by
  -- the Kamke–Müller theorem on the rectangle `V`, where the Jacobian is Metzler; `V` is forward
  -- invariant and solutions from it are forward complete
  refine ((ContinuousSystem.kamke_muller hF
    (fun i => by fin_cases i <;> simp [ordConnected_Ici, ordConnected_Icc])
    (fun i => by fin_cases i <;> simp [hyₘₐₓ])
    (fun z _ => hasJacobianAt_biochemical k₀ k₁ k₂ yₘₐₓ ū z) (by fun_prop)
    (isForwardInvariant_biochemical hk₀.le hk₁.le hk₂.le hyₘₐₓ.le (fun _ => hū) fun t z => hF t z)
    (isForwardCompleteOn_biochemical hk₀.le hk₁.le hk₂.le hyₘₐₓ.le (fun _ => hū) continuous_const
      (fun t z => hF t z) 0)).out 3 1).1 fun z hz => isMetzler_jacobian_biochemical k₀ hk₁ hk₂ hz

-- `V` is forward invariant for every nonnegative input: on `x = 0`, `ẋ = k₁ y + u(t) ≥ 0`; on
-- `y = 0`, `ẏ = k₂ yₘₐₓ x ≥ 0`; on `y = yₘₐₓ`, `ẏ = -k₁ yₘₐₓ ≤ 0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.24(i).
example {k₀ k₁ k₂ yₘₐₓ : ℝ} (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hyₘₐₓ : 0 < yₘₐₓ)
    {Y : Type*} {s : ContinuousSystem (Fin 2 → ℝ) ℝ Y}
    (hF : ∀ t z v, s.F t z v = ![-k₀ * z 0 + k₁ * z 1 - k₂ * (yₘₐₓ - z 1) * z 0 + v,
      -k₁ * z 1 + k₂ * (yₘₐₓ - z 1) * z 0])
    {u : ℝ → ℝ} (hu : ∀ t, 0 ≤ u t) :
    s.IsForwardInvariant u (univ.pi ![Ici 0, Icc 0 yₘₐₓ]) := by
  exact isForwardInvariant_biochemical hk₀.le hk₁.le hk₂.le hyₘₐₓ.le hu fun t z => hF t z (u t)

-- Solutions in `V` are forward complete, since `ẋ ≤ k₁ yₘₐₓ + u(t)` there.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.24(i).
example {k₀ k₁ k₂ yₘₐₓ : ℝ} (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hyₘₐₓ : 0 < yₘₐₓ)
    {Y : Type*} {s : ContinuousSystem (Fin 2 → ℝ) ℝ Y}
    (hF : ∀ t z v, s.F t z v = ![-k₀ * z 0 + k₁ * z 1 - k₂ * (yₘₐₓ - z 1) * z 0 + v,
      -k₁ * z 1 + k₂ * (yₘₐₓ - z 1) * z 0])
    {u : ℝ → ℝ} (hu : ∀ t, 0 ≤ u t) (hu_cont : Continuous u) (t₀ : ℝ) :
    s.IsForwardCompleteOn u t₀ (univ.pi ![Ici 0, Icc 0 yₘₐₓ]) := by
  exact isForwardCompleteOn_biochemical hk₀.le hk₁.le hk₂.le hyₘₐₓ.le hu hu_cont
    (fun t z => hF t z (u t)) t₀

/-- **The exact weighted ℓ¹ one-sided Lipschitz constant of the biochemical network** on the
rectangle `V = [0, ∞) × [0, yₘₐₓ]`: for `q ≥ 1`, in the norm `‖·‖_{1,[(1, q)]}` and for every
regular pairing of it, `osL(f) = max {-k₀ + k₂ yₘₐₓ (q - 1), -k₁ (1 - 1/q)}`; a constant input `v`
added to the first equation does not change it.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.24(iii),
equation (4.63). -/
theorem RegularPairing.oneSidedLipschitzVec_weightedL1_biochemical {k₀ k₁ k₂ yₘₐₓ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hyₘₐₓ : 0 < yₘₐₓ)
    {q : ℝ} (hq : 1 ≤ q)
    {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) (hη_eq : η = ![1, q])
    (p : RegularPairing (WithVectorNorm (weightedL1 hη)))
    (v : ℝ) :
    p.oneSidedLipschitzVec (univ.pi ![Ici 0, Icc 0 yₘₐₓ])
        (fun z => ![-k₀ * z 0 + k₁ * z 1 - k₂ * (yₘₐₓ - z 1) * z 0 + v,
          -k₁ * z 1 + k₂ * (yₘₐₓ - z 1) * z 0]) =
      ((Max.max (-k₀ + k₂ * yₘₐₓ * (q - 1)) (-k₁ * (1 - 1 / q)) : ℝ) : EReal) := by
  subst hη_eq
  set V : Set (Fin 2 → ℝ) := univ.pi ![Ici 0, Icc 0 yₘₐₓ]
  set J : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun z =>
    !![-k₀ - k₂ * (yₘₐₓ - z 1), k₁ + k₂ * z 0; k₂ * (yₘₐₓ - z 1), -k₁ - k₂ * z 0]
  -- the Jacobian `J`, continuous; `V` is convex with nonempty interior
  have hJ (z : Fin 2 → ℝ) (_ : z ∈ V) : HasJacobianAt
      (fun z => ![-k₀ * z 0 + k₁ * z 1 - k₂ * (yₘₐₓ - z 1) * z 0 + v,
        -k₁ * z 1 + k₂ * (yₘₐₓ - z 1) * z 0]) (J z) z :=
    hasJacobianAt_biochemical k₀ k₁ k₂ yₘₐₓ v z
  have hJc : ContinuousOn J V := by fun_prop
  have hVc : Convex ℝ V := convex_pi fun i _ => by
    fin_cases i
    exacts [convex_Ici 0, convex_Icc 0 yₘₐₓ]
  have hVi : (interior V).Nonempty := ⟨![1, yₘₐₓ / 2], by
    rw [interior_pi_set finite_univ]
    intro i _
    fin_cases i
    · simp
    · change yₘₐₓ / 2 ∈ interior (Icc 0 yₘₐₓ)
      rw [interior_Icc]
      exact ⟨half_pos hyₘₐₓ, half_lt_self hyₘₐₓ⟩⟩
  rw [p.oneSidedLipschitzVec_eq_iSup_logNorm hVc hVi hJ hJc]
  -- the weighted column sums of `J(x, y)` are `-k₀ + (q - 1) a(y)` and `-(1 - 1/q) b(x)`, with
  -- `a(y) = k₂ (yₘₐₓ - y) ∈ [0, k₂ yₘₐₓ]` and `b(x) = k₁ + k₂ x ≥ k₁`, both extreme at `0`
  have hcol (z : Fin 2 → ℝ) (hz : z ∈ V) : (weightedL1 hη).logNorm (J z) =
      Max.max (-k₀ + (q - 1) * (k₂ * (yₘₐₓ - z 1))) (-(1 - 1 / q) * (k₁ + k₂ * z 0)) := by
    have hx : 0 ≤ z 0 := hz 0 (mem_univ _)
    have hy : z 1 ≤ yₘₐₓ := (hz 1 (mem_univ _)).2
    rw [logNorm_l1_diagonal hη]
    simp [Fin.univ_succ, J, abs_of_nonneg (mul_nonneg hk₂.le (sub_nonneg.2 hy)),
      abs_of_nonneg (add_nonneg hk₁.le (mul_nonneg hk₂.le hx))]
    field_simp
    ring_nf
  have hq' : 0 ≤ 1 - 1 / q := sub_nonneg.2 ((div_le_one (zero_lt_one.trans_le hq)).2 hq)
  have h0V : (0 : Fin 2 → ℝ) ∈ V := by
    intro i _
    fin_cases i <;> simp [hyₘₐₓ.le]
  refine le_antisymm (iSup₂_le fun z hz => ?_) (le_iSup₂_of_le 0 h0V ?_)
  · have hx : 0 ≤ z 0 := hz 0 (mem_univ _)
    have hy : 0 ≤ z 1 := (hz 1 (mem_univ _)).1
    rw [hcol z hz, EReal.coe_le_coe_iff]
    exact max_le_max (by nlinarith [mul_nonneg (sub_nonneg.2 hq) (mul_nonneg hk₂.le hy)])
      (by nlinarith [mul_nonneg hq' (mul_nonneg hk₂.le hx)])
  · rw [hcol 0 h0V, EReal.coe_le_coe_iff]
    exact le_of_eq (by simp only [Pi.zero_apply]; congr 1 <;> ring)

/-- The ℓ₁ norm of `ℝ²` is the weighted ℓ₁ norm with the weight `(1, 1)`. -/
private lemma lpNorm_one_eq_weightedL1 (h1 : ∀ i, (0 : ℝ) < ![1, 1] i) :
    (lpNorm ℝ 1 : VectorNorm ℝ (Fin 2 → ℝ)) = weightedL1 h1 := by
  ext x
  simp [PiLp.norm_eq_of_L1, Fin.sum_univ_two]

-- In the unweighted ℓ₁ norm the column sums of the Jacobian are `-k₀` and `0`, so
-- `osL₁(f) = 0` on `V`, for every regular pairing.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.24(ii).
example {k₀ k₁ k₂ yₘₐₓ : ℝ} (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hyₘₐₓ : 0 < yₘₐₓ)
    (p : RegularPairing (WithVectorNorm (lpNorm ℝ 1 : VectorNorm ℝ (Fin 2 → ℝ)))) :
    p.oneSidedLipschitzVec (univ.pi ![Ici 0, Icc 0 yₘₐₓ])
        (fun z => ![-k₀ * z 0 + k₁ * z 1 - k₂ * (yₘₐₓ - z 1) * z 0,
          -k₁ * z 1 + k₂ * (yₘₐₓ - z 1) * z 0]) = 0 := by
  -- the ℓ₁ norm is the weighted one with `q = 1`, where the constant is `max {-k₀, 0} = 0`
  have h1 : ∀ i, (0 : ℝ) < ![1, 1] i := fun i => by fin_cases i <;> simp
  revert p
  rw [lpNorm_one_eq_weightedL1 h1]
  intro p
  simpa [hk₀.le] using RegularPairing.oneSidedLipschitzVec_weightedL1_biochemical (k₀ := k₀)
    hk₁ hk₂ hyₘₐₓ le_rfl h1 rfl p 0

-- In the unweighted ℓ₁ norm the network is infinitesimally nonexpansive on `V`, under every
-- input: the input cancels from increments.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.24(ii).
example {k₀ k₁ k₂ yₘₐₓ : ℝ} (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hyₘₐₓ : 0 < yₘₐₓ)
    {Y : Type*}
    {s : ContinuousSystem (WithVectorNorm (lpNorm ℝ 1 : VectorNorm ℝ (Fin 2 → ℝ))) ℝ Y}
    (hF : ∀ t z v, (s.F t z v).vec =
      ![-k₀ * z.vec 0 + k₁ * z.vec 1 - k₂ * (yₘₐₓ - z.vec 1) * z.vec 0 + v,
        -k₁ * z.vec 1 + k₂ * (yₘₐₓ - z.vec 1) * z.vec 0])
    (u : ℝ → ℝ) :
    s.IsInfinitesimallyContractingOn u
      (WithVectorNorm.of (lpNorm ℝ 1) '' univ.pi ![Ici 0, Icc 0 yₘₐₓ]) 0 := by
  rw [ContinuousSystem.isInfinitesimallyContractingOn_iff_vectorNorm
    (f := fun z v => ![-k₀ * z 0 + k₁ * z 1 - k₂ * (yₘₐₓ - z 1) * z 0 + v,
    -k₁ * z 1 + k₂ * (yₘₐₓ - z 1) * z 0]) hF]
  -- at every time, the ℓ₁ constant is the weighted one with `q = 1`, `max {-k₀, 0} = 0`
  refine Eventually.of_forall fun t => ?_
  have h1 : ∀ i, (0 : ℝ) < ![1, 1] i := fun i => by fin_cases i <;> simp
  rw [← RegularPairing.ofNorm_oneSidedLipschitzVec, lpNorm_one_eq_weightedL1 h1,
    RegularPairing.oneSidedLipschitzVec_weightedL1_biochemical hk₁ hk₂ hyₘₐₓ le_rfl h1 rfl _ (u t)]
  simp [hk₀.le]

-- The Jacobian scaled by the weight `(1, q)`: with `a(y) = k₂ (yₘₐₓ - y)` and `b(x) = k₁ + k₂ x`,
-- `[(1, q)] J(x, y) [(1, q)]⁻¹ = [[-k₀ - a(y), b(x) / q], [q a(y), -b(x)]]`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.24(iii).
example (k₀ k₁ k₂ yₘₐₓ : ℝ) {q : ℝ} (hq : 0 < q) (z : Fin 2 → ℝ) :
    diagonal ![1, q] *
        !![-k₀ - k₂ * (yₘₐₓ - z 1), k₁ + k₂ * z 0; k₂ * (yₘₐₓ - z 1), -k₁ - k₂ * z 0] *
        (diagonal ![1, q])⁻¹ =
      !![-k₀ - k₂ * (yₘₐₓ - z 1), (k₁ + k₂ * z 0) / q;
        q * (k₂ * (yₘₐₓ - z 1)), -(k₁ + k₂ * z 0)] := by
  have hd : (diagonal ![1, q])⁻¹ = diagonal ![1, q⁻¹] := by
    refine inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext i
    fin_cases i <;> simp [hq.ne']
  rw [hd]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_diagonal, Matrix.diagonal_mul, div_eq_mul_inv]
  field_simp
  ring

-- For `q ≥ 1`, in the weighted norm `‖·‖_{1,[(1, q)]}`,
-- `osL_{1,[(1, q)]}(f) = max {-k₀ + k₂ yₘₐₓ (q - 1), -k₁ (1 - 1/q)}` on `V`, for every regular
-- pairing.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.24(iii).
example {k₀ k₁ k₂ yₘₐₓ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hyₘₐₓ : 0 < yₘₐₓ)
    {q : ℝ} (hq : 1 ≤ q)
    {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) (hη_eq : η = ![1, q])
    (p : RegularPairing (WithVectorNorm (weightedL1 hη))) :
    p.oneSidedLipschitzVec (univ.pi ![Ici 0, Icc 0 yₘₐₓ])
        (fun z => ![-k₀ * z 0 + k₁ * z 1 - k₂ * (yₘₐₓ - z 1) * z 0,
          -k₁ * z 1 + k₂ * (yₘₐₓ - z 1) * z 0]) =
      ((max (-k₀ + k₂ * yₘₐₓ * (q - 1)) (-k₁ * (1 - 1 / q)) : ℝ) : EReal) := by
  simpa using
    RegularPairing.oneSidedLipschitzVec_weightedL1_biochemical hk₁ hk₂ hyₘₐₓ hq hη hη_eq p 0

/-- **Strong infinitesimal contractivity of the biochemical network**: for
`1 < q < 1 + k₀ / (k₂ yₘₐₓ)`, in the weighted norm `‖·‖_{1,[(1, q)]}` the network is strongly
infinitesimally contracting on `V` with rate `c_q = min {k₀ - k₂ yₘₐₓ (q - 1), k₁ (1 - 1/q)} > 0`,
under every input.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.24(iii). -/
theorem isInfinitesimallyContractingOn_biochemical {k₀ k₁ k₂ yₘₐₓ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hyₘₐₓ : 0 < yₘₐₓ)
    {q : ℝ} (hq : 1 < q) (hq' : q < 1 + k₀ / (k₂ * yₘₐₓ))
    {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) (hη_eq : η = ![1, q])
    {c : ℝ} (hc : c = min (k₀ - k₂ * yₘₐₓ * (q - 1)) (k₁ * (1 - 1 / q)))
    {Y : Type*} {s : ContinuousSystem (WithVectorNorm (weightedL1 hη)) ℝ Y}
    (hF : ∀ t z v, (s.F t z v).vec =
      ![-k₀ * z.vec 0 + k₁ * z.vec 1 - k₂ * (yₘₐₓ - z.vec 1) * z.vec 0 + v,
        -k₁ * z.vec 1 + k₂ * (yₘₐₓ - z.vec 1) * z.vec 0])
    (u : ℝ → ℝ) :
    0 < c ∧
      s.IsInfinitesimallyContractingOn u
        (WithVectorNorm.of (weightedL1 hη) '' univ.pi ![Ici 0, Icc 0 yₘₐₓ]) c := by
  refine ⟨hc ▸ lt_min ?_ (mul_pos hk₁ (sub_pos.2 ((div_lt_one (zero_lt_one.trans hq)).2 hq))),
    ?_⟩
  · have := (lt_div_iff₀ (mul_pos hk₂ hyₘₐₓ)).1 (by linarith : q - 1 < k₀ / (k₂ * yₘₐₓ))
    linarith
  -- at every time, the constant is `max {-k₀ + k₂ yₘₐₓ (q - 1), -k₁ (1 - 1/q)} = -c_q`
  rw [ContinuousSystem.isInfinitesimallyContractingOn_iff_vectorNorm
    (f := fun z v => ![-k₀ * z 0 + k₁ * z 1 - k₂ * (yₘₐₓ - z 1) * z 0 + v,
    -k₁ * z 1 + k₂ * (yₘₐₓ - z 1) * z 0]) hF]
  refine Eventually.of_forall fun t => ?_
  rw [← RegularPairing.ofNorm_oneSidedLipschitzVec,
    RegularPairing.oneSidedLipschitzVec_weightedL1_biochemical hk₁ hk₂ hyₘₐₓ hq.le hη hη_eq _ (u t),
    EReal.coe_le_coe_iff, hc]
  exact max_le (by linarith [min_le_left (k₀ - k₂ * yₘₐₓ * (q - 1)) (k₁ * (1 - 1 / q))])
    (by linarith [min_le_right (k₀ - k₂ * yₘₐₓ * (q - 1)) (k₁ * (1 - 1 / q))])

-- For `1 < q < 1 + k₀ / (k₂ yₘₐₓ)`, in the weighted norm `‖·‖_{1,[(1, q)]}` the network is
-- strongly infinitesimally contracting on `V` with rate
-- `c_q = min {k₀ - k₂ yₘₐₓ (q - 1), k₁ (1 - 1/q)} > 0`, under every input.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.24(iii).
example {k₀ k₁ k₂ yₘₐₓ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hyₘₐₓ : 0 < yₘₐₓ)
    {q : ℝ} (hq : 1 < q) (hq' : q < 1 + k₀ / (k₂ * yₘₐₓ))
    {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) (hη_eq : η = ![1, q])
    {c : ℝ} (hc : c = min (k₀ - k₂ * yₘₐₓ * (q - 1)) (k₁ * (1 - 1 / q)))
    {Y : Type*} {s : ContinuousSystem (WithVectorNorm (weightedL1 hη)) ℝ Y}
    (hF : ∀ t z v, (s.F t z v).vec =
      ![-k₀ * z.vec 0 + k₁ * z.vec 1 - k₂ * (yₘₐₓ - z.vec 1) * z.vec 0 + v,
        -k₁ * z.vec 1 + k₂ * (yₘₐₓ - z.vec 1) * z.vec 0])
    (u : ℝ → ℝ) :
    0 < c ∧
      s.IsInfinitesimallyContractingOn u
        (WithVectorNorm.of (weightedL1 hη) '' univ.pi ![Ici 0, Icc 0 yₘₐₓ]) c := by
  exact isInfinitesimallyContractingOn_biochemical hk₁ hk₂ hyₘₐₓ hq hq' hη hη_eq hc hF u

end FamiliesOfExamples

/-! ## The ReLU Hopfield network -/

section HopfieldReLU

open Matrix VectorNorm WithVectorNorm

-- The two-neuron Hopfield field with the ReLU activation `max(·, 0)` is locally Lipschitz.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.30.
example (a b : ℝ) (u : Fin 2 → ℝ) :
    LocallyLipschitz fun x => twoNeuronHopfield a b (fun r => max r 0) x u := by
  -- it is Lipschitz: ReLU is 1-Lipschitz in each entry, and the rest is affine
  have hΦ : LipschitzWith 1 fun x : Fin 2 → ℝ => fun i => max (x i) 0 :=
    LipschitzWith.of_dist_le_mul fun x y => by
      simpa using (dist_pi_le_iff dist_nonneg).2 fun i =>
        (abs_max_sub_max_le_abs (x i) (y i) 0).trans (dist_le_pi_dist x y i)
  exact ((LipschitzWith.id.neg.add
    ((!![0, a; b, 0] : Matrix (Fin 2) (Fin 2) ℝ).toCLM.lipschitzWith.comp hΦ)).add
      (LipschitzWith.const u)).locallyLipschitz

-- At every `x` with `x₁ x₂ ≠ 0`, the Jacobian of the ReLU Hopfield field is `-I₂ + A diag(d(x))`,
-- with `dᵢ(xᵢ) = 0` for `xᵢ < 0` and `1` for `xᵢ > 0`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.30.
example (a b : ℝ) (u : Fin 2 → ℝ) {x : Fin 2 → ℝ} (hx : x 0 * x 1 ≠ 0) :
    HasJacobianAt (fun x => twoNeuronHopfield a b (fun r => max r 0) x u)
      (twoNeuronHopfieldJacobian a b fun i => if 0 < x i then 1 else 0) x := by
  -- near `xᵢ ≠ 0`, ReLU is the identity or zero
  refine hasJacobianAt_twoNeuronHopfield a b u fun i => ?_
  have hxi : x i ≠ 0 := by
    fin_cases i
    exacts [left_ne_zero_of_mul hx, right_ne_zero_of_mul hx]
  split_ifs with h
  · exact (hasDerivAt_id (x i)).congr_of_eventuallyEq
      ((eventually_gt_nhds h).mono fun r hr => max_eq_left hr.le)
  · exact (hasDerivAt_const (x i) (0 : ℝ)).congr_of_eventuallyEq
      ((eventually_lt_nhds ((not_lt.1 h).lt_of_ne hxi)).mono fun r hr => max_eq_right hr.le)

/-- For every regular pairing, the one-sided Lipschitz constant on `ℝ²` of the ReLU Hopfield field
is at least the log norm of `-I₂ + A`: on the open positive orthant the field is affine, with
Jacobian `-I₂ + A`. -/
private lemma logNorm_le_oneSidedLipschitzVec_twoNeuronHopfield_relu
    {N : VectorNorm ℝ (Fin 2 → ℝ)} (p : RegularPairing (WithVectorNorm N)) (a b : ℝ)
    (u : Fin 2 → ℝ) :
    (N.logNorm (twoNeuronHopfieldJacobian a b 1) : EReal) ≤
      p.oneSidedLipschitzVec univ (fun x => twoNeuronHopfield a b (fun r => max r 0) x u) := by
  -- on the open positive orthant `O` the constant is the log norm of the constant Jacobian
  set O : Set (Fin 2 → ℝ) := univ.pi fun _ => Ioi 0
  have hO := p.oneSidedLipschitzVec_eq_iSup_logNorm (C := O)
    (J := fun _ => twoNeuronHopfieldJacobian a b 1) (convex_pi fun _ _ => convex_Ioi 0)
    ⟨1, by rw [(isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi).interior_eq]; simp⟩
    (fun x hx => hasJacobianAt_twoNeuronHopfield a b u fun i =>
      (hasDerivAt_id (x i)).congr_of_eventuallyEq
        ((eventually_gt_nhds (show (0 : ℝ) < x i from hx i (mem_univ i))).mono
          fun r hr => max_eq_left hr.le))
    continuousOn_const
  rw [biSup_const ⟨1, by simp [O]⟩] at hO
  -- the constant on `O` is at most the constant on `ℝ²`
  rw [← hO]
  exact iSup₂_le fun X hX => iSup₂_le fun Y hY =>
    le_iSup₂_of_le X (image_mono (subset_univ O) hX)
      (le_iSup₂_of_le Y (image_mono (subset_univ O) hY) le_rfl)

/-- **The exact one-sided Lipschitz constant of the ReLU Hopfield field** in the diagonally
weighted ℓ∞ norm, for every regular pairing of it and every input value `u`:
`osL_{∞,[η]⁻¹}(f) = -1 + max {a η₂ / η₁, b η₁ / η₂}`, as for the `tanh` field.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.30,
equation (4.75). -/
theorem RegularPairing.oneSidedLipschitzVec_twoNeuronHopfield_relu {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b)
    {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i)
    (p : RegularPairing (WithVectorNorm (weightedLinfty hη)))
    (u : Fin 2 → ℝ) :
    p.oneSidedLipschitzVec univ (fun x => twoNeuronHopfield a b (fun r => Max.max r 0) x u) =
      ((-1 + Max.max (a * (η 1 / η 0)) (b * (η 0 / η 1)) : ℝ) : EReal) := by
  rw [← max_add_add_left]
  refine le_antisymm ?_ ?_
  · -- upper bound: `f x - f y = (-I₂ + A diag(δ)) (x - y)` with the secant slopes `δᵢ ∈ [0, 1]`
    -- of ReLU, and Lumer's inequality bounds the pairing by the log norm of that matrix
    refine (p.oneSidedLipschitz_le_iff _).2 ?_
    rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩
    have hsec (r t : ℝ) : ∃ δ ∈ Icc (0 : ℝ) 1, Max.max r 0 - Max.max t 0 = δ * (r - t) := by
      rcases eq_or_ne r t with rfl | hrt
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
      refine ⟨(Max.max r 0 - Max.max t 0) / (r - t), ⟨?_, ?_⟩,
        (div_mul_cancel₀ _ (sub_ne_zero.2 hrt)).symm⟩
      · -- ReLU is nondecreasing
        rcases hrt.lt_or_gt with h | h
        · exact div_nonneg_of_nonpos (sub_nonpos.2 (max_le_max h.le le_rfl)) (sub_neg.2 h).le
        · exact div_nonneg (sub_nonneg.2 (max_le_max h.le le_rfl)) (sub_pos.2 h).le
      · -- ReLU is 1-Lipschitz
        refine (le_abs_self _).trans ?_
        rw [abs_div]
        exact div_le_one_of_le₀ (abs_max_sub_max_le_abs r t 0) (abs_nonneg _)
    choose δ hδ hδeq using fun i => hsec (x i) (y i)
    have hfxy : WithVectorNorm.of _ (twoNeuronHopfield a b (fun r => Max.max r 0) x u) -
        WithVectorNorm.of _ (twoNeuronHopfield a b (fun r => Max.max r 0) y u) =
        (weightedLinfty hη).toContinuousLinearMap (twoNeuronHopfieldJacobian a b δ)
          (WithVectorNorm.of _ x - WithVectorNorm.of _ y) := by
      ext i
      fin_cases i <;> simp [twoNeuronHopfield, twoNeuronHopfieldJacobian_eq, dotProduct,
        Fin.sum_univ_two, vecHead, vecTail]
      · linear_combination a * hδeq 1
      · linear_combination b * hδeq 0
    rw [hfxy]
    refine (p.pairing_le_logNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    change (weightedLinfty hη).logNorm _ ≤ _
    rw [logNorm_weightedLinfty_twoNeuronHopfieldJacobian ha.le hb.le (fun i => (hδ i).1) hη]
    exact max_le_max (by nlinarith [(hδ 1).2, mul_nonneg ha.le (div_pos (hη 1) (hη 0)).le])
      (by nlinarith [(hδ 0).2, mul_nonneg hb.le (div_pos (hη 0) (hη 1)).le])
  · -- lower bound: on the open positive orthant the field is affine, with Jacobian `-I₂ + A`,
    -- whose log norm is the value
    have h := logNorm_le_oneSidedLipschitzVec_twoNeuronHopfield_relu p a b u
    rw [logNorm_weightedLinfty_twoNeuronHopfieldJacobian ha.le hb.le (d := 1)
      (fun _ => zero_le_one) hη] at h
    simpa using h

-- Over the positive weights, the smallest diagonally weighted ℓ∞ one-sided Lipschitz constant of
-- the ReLU Hopfield field is `-1 + √(a b)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.30.
example {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u : Fin 2 → ℝ) :
    ⨅ (η : Fin 2 → ℝ) (hη : ∀ i, 0 < η i), (weightedLinfty hη).oneSidedLipschitz univ
        (fun x => twoNeuronHopfield a b (fun r => max r 0) x u) =
      ((-1 + √(a * b) : ℝ) : EReal) := by
  -- each weight gives `-1 + max {a η₂ / η₁, b η₁ / η₂}`
  simp_rw [← RegularPairing.ofNorm_oneSidedLipschitzVec,
    RegularPairing.oneSidedLipschitzVec_twoNeuronHopfield_relu ha hb]
  refine le_antisymm (iInf₂_le_of_le ![√a, √b] (by simp [ha, hb]) (le_of_eq ?_))
    (le_iInf₂ fun η hη => EReal.coe_le_coe_iff.2 ?_)
  · -- at `η = (√a, √b)` both terms are `√(a b)`
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, max_hopfield_terms_at_sqrt_weight ha hb]
  · -- the two terms multiply to `a b`, so the larger one is at least `√(a b)`
    linarith [sqrt_mul_le_max_hopfield_terms ha hb hη]

-- `a b < 1`: with `η = (√a, √b)` the ReLU network is strongly infinitesimally contracting with
-- rate `1 - √(a b)`, for every input.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.30.
example {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b < 1)
    {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) (hη_eq : η = ![√a, √b])
    {Y : Type*} {s : ContinuousSystem (WithVectorNorm (weightedLinfty hη)) (Fin 2 → ℝ) Y}
    (hF : ∀ t x v, (s.F t x v).vec = twoNeuronHopfield a b (fun r => max r 0) x.vec v)
    (u : ℝ → Fin 2 → ℝ) :
    0 < 1 - √(a * b) ∧ s.IsInfinitesimallyContractingOn u univ (1 - √(a * b)) := by
  subst hη_eq
  refine ⟨sub_pos.2 ((Real.sqrt_lt' one_pos).2 (by simpa using hab)), ?_⟩
  rw [← image_withVectorNorm_of_univ,
    ContinuousSystem.isInfinitesimallyContractingOn_iff_vectorNorm hF]
  -- at every time, the constant at `η = (√a, √b)` is `-1 + √(a b)`
  refine Filter.Eventually.of_forall fun t => ?_
  rw [← RegularPairing.ofNorm_oneSidedLipschitzVec,
    RegularPairing.oneSidedLipschitzVec_twoNeuronHopfield_relu ha hb hη, EReal.coe_le_coe_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, max_hopfield_terms_at_sqrt_weight ha hb]
  linarith

-- `a b = 1`: with `η = (√a, √b)` the ReLU network is infinitesimally nonexpansive.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.30.
example {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b = 1)
    {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) (hη_eq : η = ![√a, √b])
    {Y : Type*} {s : ContinuousSystem (WithVectorNorm (weightedLinfty hη)) (Fin 2 → ℝ) Y}
    (hF : ∀ t x v, (s.F t x v).vec = twoNeuronHopfield a b (fun r => max r 0) x.vec v)
    (u : ℝ → Fin 2 → ℝ) :
    s.IsInfinitesimallyContractingOn u univ 0 := by
  subst hη_eq
  rw [← image_withVectorNorm_of_univ,
    ContinuousSystem.isInfinitesimallyContractingOn_iff_vectorNorm hF]
  -- at every time, the constant at `η = (√a, √b)` is `-1 + √(a b) = 0`
  refine Filter.Eventually.of_forall fun t => ?_
  rw [← RegularPairing.ofNorm_oneSidedLipschitzVec,
    RegularPairing.oneSidedLipschitzVec_twoNeuronHopfield_relu ha hb hη]
  simp [max_hopfield_terms_at_sqrt_weight ha hb, hab]

-- `a b = 1`: points of the positive orthant whose difference is parallel to `(√a, √b)` have the
-- same value of the ReLU Hopfield field.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.30.
example {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b = 1) (u : Fin 2 → ℝ)
    {x y : Fin 2 → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) {c : ℝ}
    (hxy : x - y = c • ![√a, √b]) :
    twoNeuronHopfield a b (fun r => max r 0) x u =
      twoNeuronHopfield a b (fun r => max r 0) y u := by
  -- on the positive orthant the field is `(-I₂ + A) x + u`, and `(√a, √b)` spans the kernel of
  -- `-I₂ + A` when `a b = 1`
  have h0 := congrFun hxy 0
  have h1 := congrFun hxy 1
  simp only [Pi.sub_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul] at h0 h1
  have ha' := Real.mul_self_sqrt ha.le
  have hb' := Real.mul_self_sqrt hb.le
  have hs : √a * √b = 1 := by rw [← Real.sqrt_mul ha.le, hab, Real.sqrt_one]
  ext i
  fin_cases i <;> simp [twoNeuronHopfield, dotProduct, Fin.sum_univ_two, vecHead, vecTail,
    max_eq_left (hx _).le, max_eq_left (hy _).le]
  · linear_combination (-1 : ℝ) * h0 + a * h1 - c * √b * ha' + c * √a * hs
  · linear_combination b * h0 - h1 - c * √a * hb' + c * √b * hs

-- `a b > 1`: in no norm is the ReLU network infinitesimally nonexpansive.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.30.
example {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : 1 < a * b)
    (N : VectorNorm ℝ (Fin 2 → ℝ))
    {Y : Type*} {s : ContinuousSystem (WithVectorNorm N) (Fin 2 → ℝ) Y}
    (hF : ∀ t x v, (s.F t x v).vec = twoNeuronHopfield a b (fun r => max r 0) x.vec v)
    (u : ℝ → Fin 2 → ℝ) :
    ¬ s.IsInfinitesimallyContractingOn u univ 0 := by
  intro h
  rw [← image_withVectorNorm_of_univ,
    ContinuousSystem.isInfinitesimallyContractingOn_iff_vectorNorm hF] at h
  obtain ⟨t, ht⟩ := h.exists
  -- the constant is at least the log norm of `-I₂ + A`, the Jacobian on the positive orthant,
  -- which is at least `-1 + √(a b) > 0`
  have h0 := EReal.coe_le_coe_iff.1 ((logNorm_le_oneSidedLipschitzVec_twoNeuronHopfield_relu
    (RegularPairing.ofNorm (WithVectorNorm N)) a b (u t)).trans ht)
  have h1 : 1 < √(a * b) := by rw [Real.lt_sqrt zero_le_one]; simpa using hab
  linarith [neg_one_add_sqrt_le_logNorm_twoNeuronHopfieldJacobian ha hb N]

end HopfieldReLU
