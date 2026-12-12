/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Analysis.LeastSquares
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-!
# Examples: adjoints and least squares for signals on `[0, 1]`

Worked examples in the signal space `C([0,1])` with the `L²` inner product
`⟪u, v⟫ = ∫₀¹ u(t) v(t) dt`, the type `ContinuousL2` below:
* the adjoint of `𝓛(u) = ∫₀¹ g(t) u(t) dt : C([0,1]) → ℝⁿ` is `𝓛*(z)(t) = g(t)ᵀz`, and
  `𝓛𝓛* = ∫₀¹ g gᵀ`;
* the minimum-energy input steering a unit-mass cart from rest at the origin to `(1, 0)` in unit
  time is `u*(t) = 6 - 12t`, of energy `12`;
* the best `L²` approximation of `t²` by a line `a + bt` is `t - 1/6`.
-/

@[expose] public section

open intervalIntegral MeasureTheory Matrix

/-! ## The signal space -/

/-- The space `C([0,1])` of continuous real signals on `[0, 1]`, to be given the `L²` inner product
`⟪u, v⟫ = ∫₀¹ u(t) v(t) dt` (`ContinuousL2.inner_def`). A type synonym of `C(Set.Icc 0 1, ℝ)`,
whose own norm is the supremum norm. -/
def ContinuousL2 : Type := C(Set.Icc (0 : ℝ) 1, ℝ)

namespace ContinuousL2

/-- The additive group of `ContinuousL2`, that of `C(Set.Icc 0 1, ℝ)`. -/
instance : AddCommGroup ContinuousL2 := inferInstanceAs (AddCommGroup C(Set.Icc (0 : ℝ) 1, ℝ))

/-- The real vector space `ContinuousL2`, that of `C(Set.Icc 0 1, ℝ)`. -/
instance : Module ℝ ContinuousL2 := inferInstanceAs (Module ℝ C(Set.Icc (0 : ℝ) 1, ℝ))

/-- A continuous map on `[0, 1]` as a signal in `ContinuousL2`. -/
def ofC (f : C(Set.Icc (0 : ℝ) 1, ℝ)) : ContinuousL2 := f

/-- A signal of `ContinuousL2` as a continuous map on `[0, 1]`. -/
def toC (u : ContinuousL2) : C(Set.Icc (0 : ℝ) 1, ℝ) := u

/-- `toC` undoes `ofC`. -/
@[simp] theorem toC_ofC (f : C(Set.Icc (0 : ℝ) 1, ℝ)) : toC (ofC f) = f := rfl

/-- `ofC` undoes `toC`. -/
@[simp] theorem ofC_toC (u : ContinuousL2) : ofC (toC u) = u := rfl

/-- Two signals are equal when their continuous maps are. -/
theorem ext_toC {u v : ContinuousL2} (h : toC u = toC v) : u = v := h

/-- `toC` is additive. -/
@[simp] theorem toC_add (u v : ContinuousL2) : toC (u + v) = toC u + toC v := rfl

/-- `toC` commutes with subtraction. -/
@[simp] theorem toC_sub (u v : ContinuousL2) : toC (u - v) = toC u - toC v := rfl

/-- `toC` is homogeneous. -/
@[simp] theorem toC_smul (c : ℝ) (u : ContinuousL2) : toC (c • u) = c • toC u := rfl

/-- `toC` maps `0` to `0`. -/
@[simp] theorem toC_zero : toC 0 = 0 := rfl

/-- The signal `u` as a function on `ℝ`, extended to be constant outside `[0, 1]`. -/
noncomputable def signal (u : ContinuousL2) : ℝ → ℝ := Set.IccExtend zero_le_one (toC u)

/-- A signal is continuous on `ℝ`. -/
theorem continuous_signal (u : ContinuousL2) : Continuous (signal u) :=
  (toC u).continuous.Icc_extend'

/-- On `[0, 1]` the signal of `u` is `u`. -/
theorem signal_of_mem (u : ContinuousL2) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    signal u t = toC u ⟨t, ht⟩ :=
  Set.IccExtend_of_mem _ _ ht

/-- `signal` is additive. -/
@[simp] theorem signal_add (u v : ContinuousL2) (t : ℝ) :
    signal (u + v) t = signal u t + signal v t := by
  simp [signal, Set.IccExtend_apply]

/-- `signal` commutes with subtraction. -/
@[simp] theorem signal_sub (u v : ContinuousL2) (t : ℝ) :
    signal (u - v) t = signal u t - signal v t := by
  simp [signal, Set.IccExtend_apply]

/-- `signal` is homogeneous. -/
@[simp] theorem signal_smul (c : ℝ) (u : ContinuousL2) (t : ℝ) :
    signal (c • u) t = c * signal u t := by
  simp [signal, Set.IccExtend_apply]

/-- A continuous nonnegative function with zero integral over `[0, 1]` vanishes on `[0, 1]`. -/
private lemma eq_zero_of_integral_eq_zero {g : ℝ → ℝ} (hg : Continuous g) (h0 : ∀ t, 0 ≤ g t)
    (hI : ∫ t in (0 : ℝ)..1, g t = 0) : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t = 0 := by
  intro t ht
  by_contra hne
  have hopen : IsOpen (Function.support g) := hg.isOpen_support
  have hmem : t ∈ closure (Set.Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact ht
  obtain ⟨s, hs1, hs2⟩ := mem_closure_iff.1 hmem _ hopen (Function.mem_support.2 hne)
  have hm : 0 < volume (Function.support g ∩ Set.Ioc 0 1) := by
    have : 0 < volume (Function.support g ∩ Set.Ioo 0 1) :=
      (hopen.inter isOpen_Ioo).measure_pos volume ⟨s, hs1, hs2⟩
    exact this.trans_le (measure_mono (Set.inter_subset_inter_right _ Set.Ioo_subset_Ioc_self))
  have := (intervalIntegral.integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall h0) (hg.intervalIntegrable 0 1)).2 ⟨zero_lt_one, hm⟩
  linarith

/-- The `L²` inner product `⟪u, v⟫ = ∫₀¹ u(t) v(t) dt` on `ContinuousL2`. -/
@[instance_reducible]
noncomputable def innerCore : InnerProductSpace.Core ℝ ContinuousL2 where
  inner u v := ∫ t in (0 : ℝ)..1, signal u t * signal v t
  conj_inner_symm u v := by
    simp only [conj_trivial]
    congr 1
    funext t
    ring
  re_inner_nonneg u := by
    simpa using intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ mul_self_nonneg _
  add_left u v w := by
    simp only [signal_add, add_mul]
    exact intervalIntegral.integral_add
      (((continuous_signal u).mul (continuous_signal w)).intervalIntegrable 0 1)
      (((continuous_signal v).mul (continuous_signal w)).intervalIntegrable 0 1)
  smul_left u v c := by
    simp only [signal_smul, conj_trivial, mul_assoc]
    exact intervalIntegral.integral_const_mul c _
  definite u hu := by
    apply ext_toC
    ext t
    have h : signal u t * signal u t = 0 :=
      eq_zero_of_integral_eq_zero ((continuous_signal u).mul (continuous_signal u))
        (fun t ↦ mul_self_nonneg _) hu t t.2
    rw [signal_of_mem u t.2] at h
    exact mul_self_eq_zero.1 h

/-- The norm of `ContinuousL2`, `‖u‖ = (∫₀¹ u(t)² dt)^{1/2}`, from the `L²` inner product. -/
noncomputable instance : NormedAddCommGroup ContinuousL2 :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ _ _ _ _ innerCore

/-- The `L²` inner product space `ContinuousL2`. -/
noncomputable instance : InnerProductSpace ℝ ContinuousL2 :=
  InnerProductSpace.ofCore innerCore.toCore

/-- The inner product of `ContinuousL2` is `⟪u, v⟫ = ∫₀¹ u(t) v(t) dt`. -/
theorem inner_def (u v : ContinuousL2) :
    inner ℝ u v = ∫ t in (0 : ℝ)..1, signal u t * signal v t := rfl

/-- A continuous function on `ℝ`, restricted to `[0, 1]`, as a signal in `ContinuousL2`. -/
def ofFun (f : ℝ → ℝ) (hf : Continuous f) : ContinuousL2 :=
  ofC ⟨fun t ↦ f t, hf.comp continuous_subtype_val⟩

/-- The signal `ofFun f` is `f` on `[0, 1]`. -/
@[simp] theorem toC_ofFun (f : ℝ → ℝ) (hf : Continuous f) (t : Set.Icc (0 : ℝ) 1) :
    toC (ofFun f hf) t = f t := rfl

/-- The squared `L²` norm is `‖u‖² = ∫₀¹ u(t)² dt`. -/
theorem norm_sq_eq (u : ContinuousL2) : ‖u‖ ^ 2 = ∫ t in (0 : ℝ)..1, signal u t ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_def]
  simp only [sq]

end ContinuousL2

open ContinuousL2

/-! ## Integrals on `[0, 1]` -/

/-- Two integrands that agree on `[0, 1]` have the same integral over `[0, 1]`. -/
private lemma integral_congr_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f h : ℝ → E} (hfh : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = h t) :
    ∫ t in (0 : ℝ)..1, f t = ∫ t in (0 : ℝ)..1, h t :=
  intervalIntegral.integral_congr fun t ht ↦ hfh t (by rwa [Set.uIcc_of_le zero_le_one] at ht)

/-- The integral over `[0, 1]` of a polynomial of degree at most four. -/
private lemma integral_poly4 (a b c d e : ℝ) :
    ∫ t in (0 : ℝ)..1, (a + b * t + c * t ^ 2 + d * t ^ 3 + e * t ^ 4) =
      a + b / 2 + c / 3 + d / 4 + e / 5 := by
  have hi : ∀ (k : ℕ) (r : ℝ), IntervalIntegrable (fun t : ℝ ↦ r * t ^ k) volume 0 1 :=
    fun k r ↦ (continuous_const.mul (continuous_pow k)).intervalIntegrable 0 1
  have h1 : IntervalIntegrable (fun t : ℝ ↦ b * t) volume 0 1 := by simpa using hi 1 b
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const]
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num
    ring
  all_goals first
    | exact hi _ _
    | exact h1
    | exact (Continuous.intervalIntegrable (by fun_prop) 0 1)

/-- The integral over `[0, 1]` of a function that agrees on `[0, 1]` with a polynomial of degree at
most four. -/
private lemma integral_eq_poly4 {f : ℝ → ℝ} (a b c d e : ℝ)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = a + b * t + c * t ^ 2 + d * t ^ 3 + e * t ^ 4) :
    ∫ t in (0 : ℝ)..1, f t = a + b / 2 + c / 3 + d / 4 + e / 5 := by
  rw [integral_congr_Icc hf, integral_poly4]

/-- The `i`-th component of an integral of a continuous `ℝᵏ`-valued function is the integral of
its `i`-th component. -/
private lemma integral_apply {k : ℕ} {f : ℝ → Fin k → ℝ} (hf : Continuous f) (a b : ℝ)
    (i : Fin k) : (∫ t in a..b, f t) i = ∫ t in a..b, f t i :=
  ((ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ).intervalIntegral_comp_comm
    (hf.intervalIntegrable a b)).symm

/-- A dot product commutes with the integral of a continuous `ℝᵏ`-valued function. -/
private lemma dotProduct_integral {k : ℕ} (z : Fin k → ℝ) {f : ℝ → Fin k → ℝ}
    (hf : Continuous f) (a b : ℝ) : z ⬝ᵥ (∫ t in a..b, f t) = ∫ t in a..b, z ⬝ᵥ f t := by
  simp only [dotProduct, integral_apply hf]
  rw [intervalIntegral.integral_finsetSum]
  · simp [intervalIntegral.integral_const_mul]
  · intro i _
    exact (continuous_const.mul ((continuous_apply i).comp hf)).intervalIntegrable a b

/-! ## The adjoint of an integral map -/

section IntegralMap

variable {n : ℕ} {g : ℝ → Fin n → ℝ}

/-- The integrand `u(t) g(t)` of `𝓛(u)` is continuous. -/
private lemma continuous_signal_smul (hg : Continuous g) (u : ContinuousL2) :
    Continuous fun t ↦ signal u t • g t :=
  (continuous_signal u).smul hg

/-- `zᵀ𝓛(u) = ∫₀¹ (g(t)ᵀz) u(t) dt`. -/
private lemma dotProduct_integral_signal_smul (hg : Continuous g) (z : Fin n → ℝ)
    (u : ContinuousL2) :
    z ⬝ᵥ (∫ t in (0 : ℝ)..1, signal u t • g t) =
      ∫ t in (0 : ℝ)..1, (g t ⬝ᵥ z) * signal u t := by
  rw [dotProduct_integral z (continuous_signal_smul hg u)]
  congr 1
  funext t
  rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
  ring

/-- `t ↦ g(t)ᵀz` is the adjoint of `𝓛` applied to `z`: `⟪g(·)ᵀz, u⟫ = zᵀ𝓛(u)`. -/
private lemma inner_ofFun_dotProduct (hg : Continuous g) (z : Fin n → ℝ) (u : ContinuousL2) :
    inner ℝ (ofFun (fun t ↦ g t ⬝ᵥ z) (hg.dotProduct continuous_const)) u =
      z ⬝ᵥ ∫ t in (0 : ℝ)..1, signal u t • g t := by
  rw [dotProduct_integral_signal_smul hg, inner_def]
  exact integral_congr_Icc fun t ht ↦ by rw [signal_of_mem _ ht, toC_ofFun]

/-- A map `𝓛'` is an adjoint of `𝓛` iff `𝓛'(z)(t) = g(t)ᵀz`. -/
private lemma isAdjoint_integral_iff (hg : Continuous g) (L' : (Fin n → ℝ) → ContinuousL2) :
    (∀ z u, inner ℝ (L' z) u = z ⬝ᵥ ∫ t in (0 : ℝ)..1, signal u t • g t) ↔
      ∀ z (t : Set.Icc (0 : ℝ) 1), toC (L' z) t = g t ⬝ᵥ z := by
  constructor
  · intro h z t
    have : L' z = ofFun (fun t ↦ g t ⬝ᵥ z) (hg.dotProduct continuous_const) :=
      ext_inner_right ℝ fun u ↦ by rw [h, inner_ofFun_dotProduct hg]
    rw [this, toC_ofFun]
  · intro h z u
    have : L' z = ofFun (fun t ↦ g t ⬝ᵥ z) (hg.dotProduct continuous_const) :=
      ext_toC (ContinuousMap.ext fun t ↦ by rw [h, toC_ofFun])
    rw [this, inner_ofFun_dotProduct hg]

-- For continuous `g : [0, 1] → ℝⁿ`, the map `𝓛(u) = ∫₀¹ g(t) u(t) dt` from `C([0,1])` to `ℝⁿ` is
-- linear.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.4.
example (hg : Continuous g) :
    IsLinearMap ℝ fun u : ContinuousL2 ↦ ∫ t in (0 : ℝ)..1, signal u t • g t := by
  refine ⟨fun u v ↦ ?_, fun c u ↦ ?_⟩
  · simp only [signal_add, add_smul]
    exact intervalIntegral.integral_add
      ((continuous_signal_smul hg u).intervalIntegrable 0 1)
      ((continuous_signal_smul hg v).intervalIntegrable 0 1)
  · simp only [signal_smul, mul_smul]
    exact intervalIntegral.integral_smul c _

-- `zᵀ𝓛(u) = ∫₀¹ (g(t)ᵀz) u(t) dt`, the inner product of `u` with the signal `t ↦ g(t)ᵀz`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.4.
example (hg : Continuous g) (z : Fin n → ℝ) (u : ContinuousL2) :
    z ⬝ᵥ (∫ t in (0 : ℝ)..1, signal u t • g t) =
      ∫ t in (0 : ℝ)..1, (g t ⬝ᵥ z) * signal u t :=
  dotProduct_integral_signal_smul hg z u

-- The adjoint of `𝓛` is `𝓛*(z)(t) = g(t)ᵀz`: a map `𝓛' : ℝⁿ → C([0,1])` satisfies
-- `⟪𝓛'(z), u⟫ = zᵀ𝓛(u)` for all `z`, `u` iff `𝓛'(z)(t) = g(t)ᵀz`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.4.
example (hg : Continuous g) (L' : (Fin n → ℝ) → ContinuousL2) :
    (∀ z u, inner ℝ (L' z) u = z ⬝ᵥ ∫ t in (0 : ℝ)..1, signal u t • g t) ↔
      ∀ z (t : Set.Icc (0 : ℝ) 1), toC (L' z) t = g t ⬝ᵥ z :=
  isAdjoint_integral_iff hg L'

-- Then `𝓛𝓛*(z) = (∫₀¹ g(t)g(t)ᵀ dt) z`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.4.
example (hg : Continuous g) (L' : (Fin n → ℝ) → ContinuousL2)
    (hL' : ∀ z u, inner ℝ (L' z) u = z ⬝ᵥ ∫ t in (0 : ℝ)..1, signal u t • g t) (z : Fin n → ℝ) :
    ∫ t in (0 : ℝ)..1, signal (L' z) t • g t =
      (of fun i j ↦ ∫ t in (0 : ℝ)..1, g t i * g t j) *ᵥ z := by
  have hL := (isAdjoint_integral_iff hg L').1 hL'
  ext i
  rw [integral_apply (continuous_signal_smul hg _)]
  simp only [mulVec, dotProduct, of_apply, ← intervalIntegral.integral_mul_const]
  rw [← intervalIntegral.integral_finsetSum]
  · refine integral_congr_Icc fun t ht ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, signal_of_mem _ ht, hL, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only
    ring
  · intro j _
    exact ((((continuous_apply i).comp hg).mul ((continuous_apply j).comp hg)).mul
      continuous_const).intervalIntegrable 0 1

end IntegralMap

/-! ## Minimum-energy control of a cart -/

section MinEnergy

/-- `𝓛(u) = ∫₀¹ (1 - t, 1) u(t) dt` in components. -/
private lemma integral_cart (u : ContinuousL2) :
    ∫ t in (0 : ℝ)..1, signal u t • (![1 - t, 1] : Fin 2 → ℝ) =
      ![∫ t in (0 : ℝ)..1, (1 - t) * signal u t, ∫ t in (0 : ℝ)..1, signal u t] := by
  ext i
  rw [integral_apply (f := fun t ↦ signal u t • (![1 - t, 1] : Fin 2 → ℝ))
    ((continuous_signal u).smul (by fun_prop))]
  fin_cases i
  · simp [mul_comm]
  · simp

/-- The velocity of the cart is the integral of the input. -/
private lemma cart_velocity (u : ContinuousL2) {qd : ℝ → ℝ} (hqd0 : qd 0 = 0)
    (hder : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt qd (signal u t) (Set.Icc 0 1) t) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..s, signal u t = qd s := by
  have hqdc : ContinuousOn qd (Set.Icc 0 1) := fun t ht ↦ (hder t ht).continuousWithinAt
  intro s hs
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
    (hqdc.mono (Set.Icc_subset_Icc le_rfl hs.2))
    (fun x hx ↦ (hder x ⟨hx.1.le, hx.2.le.trans hs.2⟩).hasDerivAt
      (Icc_mem_nhds hx.1 (hx.2.trans_le hs.2)))
    ((continuous_signal u).intervalIntegrable 0 s), hqd0, sub_zero]

/-- The position of the cart at time `1` is the integral of its velocity. -/
private lemma cart_position {q qd : ℝ → ℝ} (hq0 : q 0 = 0)
    (hqdc : ContinuousOn qd (Set.Icc 0 1))
    (hder : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt q (qd t) (Set.Icc 0 1) t) :
    q 1 = ∫ t in (0 : ℝ)..1, qd t := by
  have hqc : ContinuousOn q (Set.Icc 0 1) := fun t ht ↦ (hder t ht).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hqc
    (fun x hx ↦ (hder x (Set.Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    (hqdc.intervalIntegrable_of_Icc zero_le_one), hq0, sub_zero]

/-- `∫₀¹ ∫₀ˢ u(t) dt ds = ∫₀¹ (1 - t) u(t) dt`, by parts. -/
private lemma integral_integral_eq (u : ContinuousL2) :
    ∫ s in (0 : ℝ)..1, (∫ t in (0 : ℝ)..s, signal u t) =
      ∫ t in (0 : ℝ)..1, (1 - t) * signal u t := by
  set F : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, signal u t with hFdef
  have hF : ∀ s, HasDerivAt F (signal u s) s :=
    fun s ↦ ((continuous_signal u).integral_hasStrictDerivAt 0 s).hasDerivAt
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun s ↦ (hF s).continuousAt
  have hH : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ (s - 1) * F s) (1 * F s + (s - 1) * signal u s) s :=
    fun s _ ↦ ((hasDerivAt_id s).sub_const 1).mul (hF s)
  have hI1 : IntervalIntegrable (fun s ↦ 1 * F s + (s - 1) * signal u s) volume 0 1 :=
    ((continuous_const.mul hFc).add
      ((continuous_id.sub continuous_const).mul (continuous_signal u))).intervalIntegrable 0 1
  have hsum := intervalIntegral.integral_eq_sub_of_hasDerivAt hH hI1
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  simp only [hF0] at hsum
  have hIF : IntervalIntegrable F volume 0 1 := hFc.intervalIntegrable 0 1
  have hrw : (∫ t in (0 : ℝ)..1, (1 - t) * signal u t) =
      ∫ t in (0 : ℝ)..1, (F t - (1 * F t + (t - 1) * signal u t)) :=
    integral_congr_Icc fun t _ ↦ by ring
  rw [hrw, intervalIntegral.integral_sub hIF hI1, hsum]
  ring

-- A unit-mass cart `q̈ = u` on `[0, 1]`, from rest at the origin, has velocity `q̇(1) = ∫₀¹ u` and
-- position `q(1) = ∫₀¹ q̇(s) ds = ∫₀¹ ∫₀ˢ u(t) dt ds`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.7.
example (u : ContinuousL2) (qd : ℝ → ℝ) (hqd0 : qd 0 = 0)
    (hqd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt qd (signal u t) (Set.Icc 0 1) t) :
    qd 1 = ∫ t in (0 : ℝ)..1, signal u t :=
  (cart_velocity u hqd0 hqd 1 (Set.right_mem_Icc.2 zero_le_one)).symm

example (u : ContinuousL2) (q qd : ℝ → ℝ) (hq0 : q 0 = 0) (hqd0 : qd 0 = 0)
    (hq : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt q (qd t) (Set.Icc 0 1) t)
    (hqd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt qd (signal u t) (Set.Icc 0 1) t) :
    q 1 = ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s, signal u t := by
  rw [cart_position hq0 (fun t ht ↦ (hqd t ht).continuousWithinAt) hq]
  exact integral_congr_Icc fun s hs ↦ (cart_velocity u hqd0 hqd s hs).symm

-- Exchanging the order of integration: `∫₀¹ ∫₀ˢ u(t) dt ds = ∫₀¹ (1 - t) u(t) dt`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.7.
example (u : ContinuousL2) :
    ∫ s in (0 : ℝ)..1, (∫ t in (0 : ℝ)..s, signal u t) =
      ∫ t in (0 : ℝ)..1, (1 - t) * signal u t :=
  integral_integral_eq u

-- So the final state is `(q(1), q̇(1)) = 𝓛(u) = ∫₀¹ g(t) u(t) dt` with `g(t) = (1 - t, 1)`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.7.
example (u : ContinuousL2) (q qd : ℝ → ℝ) (hq0 : q 0 = 0) (hqd0 : qd 0 = 0)
    (hq : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt q (qd t) (Set.Icc 0 1) t)
    (hqd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt qd (signal u t) (Set.Icc 0 1) t) :
    ![q 1, qd 1] = ∫ t in (0 : ℝ)..1, signal u t • (![1 - t, 1] : Fin 2 → ℝ) := by
  rw [integral_cart, cart_position hq0 (fun t ht ↦ (hqd t ht).continuousWithinAt) hq,
    integral_congr_Icc fun s hs ↦ (cart_velocity u hqd0 hqd s hs).symm, integral_integral_eq,
    ← cart_velocity u hqd0 hqd 1 (Set.right_mem_Icc.2 zero_le_one)]

-- Infinitely many inputs steer the cart to `(1, 0)`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.7.
example : {u : ContinuousL2 |
    ∫ t in (0 : ℝ)..1, signal u t • (![1 - t, 1] : Fin 2 → ℝ) = ![1, 0]}.Infinite := by
  let us0 : ContinuousL2 := ofFun (fun t ↦ 6 - 12 * t) (by fun_prop)
  let w0 : ContinuousL2 := ofFun (fun t ↦ t ^ 2 - t + 1 / 6) (by fun_prop)
  refine Set.infinite_of_injective_forall_mem (f := fun c : ℝ ↦ us0 + c • w0) ?_ ?_
  · intro c d hcd
    have := congrArg (fun f : ContinuousL2 ↦ toC f ⟨0, Set.left_mem_Icc.2 zero_le_one⟩) hcd
    simp [us0, w0] at this
    linarith
  · intro c
    have hv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        signal (us0 + c • w0) t = 6 - 12 * t + c * (t ^ 2 - t + 1 / 6) := fun t ht ↦ by
      rw [signal_add, signal_smul, signal_of_mem _ ht, signal_of_mem _ ht]
      simp [us0, w0]
    simp only [Set.mem_ofPred_eq, integral_cart]
    rw [integral_eq_poly4 (6 + c / 6) (-18 - 7 * c / 6) (12 + 2 * c) (-c) 0
        (fun t ht ↦ by rw [hv t ht]; ring),
      integral_eq_poly4 (6 + c / 6) (-12 - c) c 0 0 (fun t ht ↦ by rw [hv t ht]; ring)]
    ext i
    fin_cases i <;> norm_num <;> ring

-- The adjoint `𝓛*(z)(t) = g(t)ᵀz` (Example 3.4) at `z = (12, -6)` is `u*(t) = 6 - 12t`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.7.
example (L' : (Fin 2 → ℝ) → ContinuousL2)
    (hL' : ∀ z u, inner ℝ (L' z) u =
      z ⬝ᵥ ∫ t in (0 : ℝ)..1, signal u t • (![1 - t, 1] : Fin 2 → ℝ))
    (t : Set.Icc (0 : ℝ) 1) : toC (L' ![12, -6]) t = 6 - 12 * t := by
  rw [(isAdjoint_integral_iff (g := fun t : ℝ ↦ (![1 - t, 1] : Fin 2 → ℝ)) (by fun_prop) L').1 hL']
  simp [dotProduct, Fin.sum_univ_two]
  ring

-- The Gram matrix `𝓛𝓛* = ∫₀¹ g gᵀ = [⅓ ½; ½ 1]`, with determinant `⅓ - ¼ = 1/12` and inverse
-- `[12 -6; -6 4]`; `(𝓛𝓛*)⁻¹(1, 0) = (12, -6)`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.7.
example : (of fun i j ↦ ∫ t in (0 : ℝ)..1,
    (![1 - t, 1] : Fin 2 → ℝ) i * (![1 - t, 1] : Fin 2 → ℝ) j) = !![1 / 3, 1 / 2; 1 / 2, 1] := by
  have g1 : (∫ t in (0 : ℝ)..1, (1 - t) * (1 - t)) = 1 / 3 := by
    rw [integral_eq_poly4 1 (-2) 1 0 0 (fun t _ ↦ by ring)]
    norm_num
  have g2 : (∫ t in (0 : ℝ)..1, (1 - t)) = 1 / 2 := by
    rw [integral_eq_poly4 1 (-1) 0 0 0 (fun t _ ↦ by ring)]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;> simp [g1, g2]

example : (!![1 / 3, 1 / 2; 1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 / 12 := by
  rw [det_fin_two_of]
  norm_num

example : (!![1 / 3, 1 / 2; 1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![12, -6; -6, 4] := by
  apply inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

example : (!![12, -6; -6, 4] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0] = ![12, -6] := by
  ext i
  fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]

/-- `⟪u*, v⟫ = 12 ∫₀¹ (1 - t) v - 6 ∫₀¹ v` for `u*(t) = 6 - 12t`. -/
private lemma inner_minEnergy (us : ContinuousL2) (hus : ∀ t, toC us t = 6 - 12 * (t : ℝ))
    (v : ContinuousL2) :
    inner ℝ us v =
      12 * (∫ t in (0 : ℝ)..1, (1 - t) * signal v t) - 6 * ∫ t in (0 : ℝ)..1, signal v t := by
  have hi1 : IntervalIntegrable (fun t ↦ 12 * ((1 - t) * signal v t)) volume 0 1 :=
    (continuous_const.mul
      ((continuous_const.sub continuous_id).mul (continuous_signal v))).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun t ↦ 6 * signal v t) volume 0 1 :=
    (continuous_const.mul (continuous_signal v)).intervalIntegrable 0 1
  rw [inner_def, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hi1 hi2]
  exact integral_congr_Icc fun t ht ↦ by rw [signal_of_mem _ ht, hus]; ring

/-- `u*(t) = 6 - 12t` steers the cart to `(1, 0)`. -/
private lemma integral_minEnergy (us : ContinuousL2) (hus : ∀ t, toC us t = 6 - 12 * (t : ℝ)) :
    ∫ t in (0 : ℝ)..1, signal us t • (![1 - t, 1] : Fin 2 → ℝ) = ![1, 0] := by
  rw [integral_cart,
    integral_eq_poly4 6 (-18) 12 0 0 (fun t ht ↦ by rw [signal_of_mem _ ht, hus]; ring),
    integral_eq_poly4 6 (-12) 0 0 0 (fun t ht ↦ by rw [signal_of_mem _ ht, hus]; ring)]
  norm_num

-- The input `u*(t) = 6 - 12t` steers the cart to `(1, 0)`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.7.
example (us : ContinuousL2) (hus : ∀ t, toC us t = 6 - 12 * (t : ℝ)) :
    ∫ t in (0 : ℝ)..1, signal us t • (![1 - t, 1] : Fin 2 → ℝ) = ![1, 0] :=
  integral_minEnergy us hus

-- Its energy is `‖u*‖² = ∫₀¹ (6 - 12t)² dt = 12 = (1, 0)(𝓛𝓛*)⁻¹(1, 0)ᵀ`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.7.
example (us : ContinuousL2) (hus : ∀ t, toC us t = 6 - 12 * (t : ℝ)) : ‖us‖ ^ 2 = 12 := by
  rw [norm_sq_eq,
    integral_eq_poly4 36 (-144) 144 0 0 (fun t ht ↦ by rw [signal_of_mem _ ht, hus]; ring)]
  norm_num

example : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ (!![12, -6; -6, 4] *ᵥ ![1, 0]) = 12 := by
  norm_num [mulVec, dotProduct, Fin.sum_univ_two]

-- `u*` is the minimum-energy input: every other input steering the cart to `(1, 0)` has larger
-- energy.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.7.
example (us : ContinuousL2) (hus : ∀ t, toC us t = 6 - 12 * (t : ℝ)) (u : ContinuousL2)
    (hu : ∫ t in (0 : ℝ)..1, signal u t • (![1 - t, 1] : Fin 2 → ℝ) = ![1, 0]) (hne : u ≠ us) :
    ‖us‖ < ‖u‖ := by
  have hval : ∀ v : ContinuousL2,
      ∫ t in (0 : ℝ)..1, signal v t • (![1 - t, 1] : Fin 2 → ℝ) = ![1, 0] → inner ℝ us v = 12 := by
    intro v hv
    rw [integral_cart] at hv
    have h1 : ∫ t in (0 : ℝ)..1, (1 - t) * signal v t = 1 := by simpa using congrFun hv 0
    have h0 : ∫ t in (0 : ℝ)..1, signal v t = 0 := by simpa using congrFun hv 1
    rw [inner_minEnergy us hus, h1, h0]
    norm_num
  have horth : inner ℝ us (u - us) = 0 := by
    rw [inner_sub_right, hval u hu, hval us (integral_minEnergy us hus), sub_self]
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  rw [add_sub_cancel] at hpy
  have hpos : 0 < ‖u - us‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  nlinarith [norm_nonneg us, norm_nonneg u]

end MinEnergy

/-! ## The best line through `t²` -/

section LineFit

variable {A : (Fin 2 → ℝ) → ContinuousL2}

/-- On `[0, 1]` the signal of `A(c)` is `c₀ + c₁t`. -/
private lemma signal_line (hA : ∀ c (t : Set.Icc (0 : ℝ) 1), toC (A c) t = c 0 + c 1 * t)
    (c : Fin 2 → ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : signal (A c) t = c 0 + c 1 * t := by
  rw [signal_of_mem _ ht, hA]

/-- `∫₀¹ f(t)(a + bt) dt = a ∫₀¹ f + b ∫₀¹ t f(t) dt`. -/
private lemma integral_mul_line (f : ContinuousL2) (a b : ℝ) :
    ∫ t in (0 : ℝ)..1, signal f t * (a + b * t) =
      a * (∫ t in (0 : ℝ)..1, signal f t) + b * ∫ t in (0 : ℝ)..1, t * signal f t := by
  have hia : IntervalIntegrable (fun t ↦ a * signal f t) volume 0 1 :=
    (continuous_const.mul (continuous_signal f)).intervalIntegrable 0 1
  have hib : IntervalIntegrable (fun t ↦ b * (t * signal f t)) volume 0 1 :=
    (continuous_const.mul (continuous_id.mul (continuous_signal f))).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hia hib]
  congr 1
  funext t
  ring

/-- `⟪A(c), f⟫ = cᵀ(∫₀¹ f, ∫₀¹ t f(t) dt)`. -/
private lemma inner_line (hA : ∀ c (t : Set.Icc (0 : ℝ) 1), toC (A c) t = c 0 + c 1 * t)
    (c : Fin 2 → ℝ) (f : ContinuousL2) :
    inner ℝ (A c) f = c ⬝ᵥ ![∫ t in (0 : ℝ)..1, signal f t, ∫ t in (0 : ℝ)..1, t * signal f t] := by
  rw [inner_def, integral_congr_Icc (h := fun t ↦ signal f t * (c 0 + c 1 * t))
    (fun t ht ↦ by rw [signal_line hA c ht, mul_comm]), integral_mul_line]
  simp [dotProduct, Fin.sum_univ_two]

/-- `1/(2√3)` squared is `1/12`. -/
private lemma sq_root_offset : (1 / (2 * Real.sqrt 3)) ^ 2 = 1 / 12 := by
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The residual factors as `(t - (½ + 1/(2√3)))(t - (½ - 1/(2√3)))`. -/
private lemma residual_factor (t : ℝ) : t ^ 2 - t + 1 / 6 =
    (t - (1 / 2 + 1 / (2 * Real.sqrt 3))) * (t - (1 / 2 - 1 / (2 * Real.sqrt 3))) := by
  linear_combination sq_root_offset

-- The map `A(a, b) = a + bt` from `ℝ²` to `C([0,1])` is linear.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.9.
example (A : (Fin 2 → ℝ) → ContinuousL2)
    (hA : ∀ c (t : Set.Icc (0 : ℝ) 1), toC (A c) t = c 0 + c 1 * t) : IsLinearMap ℝ A := by
  refine ⟨fun c d ↦ ext_toC (ContinuousMap.ext fun t ↦ ?_),
    fun a c ↦ ext_toC (ContinuousMap.ext fun t ↦ ?_)⟩
  · simp [hA]
    ring
  · simp [hA]
    ring

-- `A` is one-to-one.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.9.
example (A : (Fin 2 → ℝ) → ContinuousL2)
    (hA : ∀ c (t : Set.Icc (0 : ℝ) 1), toC (A c) t = c 0 + c 1 * t) : Function.Injective A := by
  intro c d hcd
  have h0 := congrArg (fun f : ContinuousL2 ↦ toC f ⟨0, Set.left_mem_Icc.2 zero_le_one⟩) hcd
  have h1 := congrArg (fun f : ContinuousL2 ↦ toC f ⟨1, Set.right_mem_Icc.2 zero_le_one⟩) hcd
  simp only [hA] at h0 h1
  ext i
  fin_cases i
  · simpa using h0
  · simp at h0 h1 ⊢
    linarith

-- The range of `A` is the span of the signals `1` and `t`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.9.
example (A : (Fin 2 → ℝ) → ContinuousL2)
    (hA : ∀ c (t : Set.Icc (0 : ℝ) 1), toC (A c) t = c 0 + c 1 * t) :
    Set.range A = (Submodule.span ℝ {A ![1, 0], A ![0, 1]} : Set ContinuousL2) := by
  ext f
  simp only [Set.mem_range, SetLike.mem_coe, Submodule.mem_span_pair]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c 0, c 1, ext_toC (ContinuousMap.ext fun t ↦ by simp [hA])⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨![a, b], ext_toC (ContinuousMap.ext fun t ↦ by simp [hA])⟩

-- The adjoint of `A` is `A*(f) = (∫₀¹ f, ∫₀¹ t f(t) dt)`: `⟪A(c), f⟫ = cᵀA*(f)`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.9.
example (A : (Fin 2 → ℝ) → ContinuousL2)
    (hA : ∀ c (t : Set.Icc (0 : ℝ) 1), toC (A c) t = c 0 + c 1 * t) (c : Fin 2 → ℝ)
    (f : ContinuousL2) :
    inner ℝ (A c) f = c ⬝ᵥ ![∫ t in (0 : ℝ)..1, signal f t, ∫ t in (0 : ℝ)..1, t * signal f t] := by
  exact inner_line hA c f

-- It is the only adjoint.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.9.
example (A : (Fin 2 → ℝ) → ContinuousL2)
    (hA : ∀ c (t : Set.Icc (0 : ℝ) 1), toC (A c) t = c 0 + c 1 * t)
    (As : ContinuousL2 → Fin 2 → ℝ) (hAs : ∀ c f, inner ℝ (A c) f = c ⬝ᵥ As f) :
    As = fun f ↦ ![∫ t in (0 : ℝ)..1, signal f t, ∫ t in (0 : ℝ)..1, t * signal f t] := by
  funext f
  have hc : ∀ c, As f ⬝ᵥ c = ![∫ t in (0 : ℝ)..1, signal f t,
      ∫ t in (0 : ℝ)..1, t * signal f t] ⬝ᵥ c := fun c ↦ by
    rw [dotProduct_comm, ← hAs, inner_line hA, dotProduct_comm]
  have := hc (As f - ![∫ t in (0 : ℝ)..1, signal f t, ∫ t in (0 : ℝ)..1, t * signal f t])
  rw [← sub_eq_zero, ← sub_dotProduct] at this
  exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 this)

-- The normal equations: `A*A = [1 ½; ½ ⅓]` and `A*(t²) = (⅓, ¼)`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.9.
example (A : (Fin 2 → ℝ) → ContinuousL2)
    (hA : ∀ c (t : Set.Icc (0 : ℝ) 1), toC (A c) t = c 0 + c 1 * t) :
    (of fun i j ↦ (![∫ t in (0 : ℝ)..1, signal (A (Pi.single j 1)) t,
      ∫ t in (0 : ℝ)..1, t * signal (A (Pi.single j 1)) t] : Fin 2 → ℝ) i) =
      !![1, 1 / 2; 1 / 2, 1 / 3] := by
  have h1 : ∀ c, ∫ t in (0 : ℝ)..1, signal (A c) t = c 0 + c 1 / 2 := fun c ↦ by
    rw [integral_eq_poly4 (c 0) (c 1) 0 0 0 (fun t ht ↦ by rw [signal_line hA c ht]; ring)]
    ring
  have h2 : ∀ c, ∫ t in (0 : ℝ)..1, t * signal (A c) t = c 0 / 2 + c 1 / 3 := fun c ↦ by
    rw [integral_eq_poly4 0 (c 0) (c 1) 0 0 (fun t ht ↦ by rw [signal_line hA c ht]; ring)]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [h1, h2]

example (y : ContinuousL2) (hy : ∀ t : Set.Icc (0 : ℝ) 1, toC y t = (t : ℝ) ^ 2) :
    ![∫ t in (0 : ℝ)..1, signal y t, ∫ t in (0 : ℝ)..1, t * signal y t] = ![1 / 3, 1 / 4] := by
  have hy' : ∀ t ∈ Set.Icc (0 : ℝ) 1, signal y t = t ^ 2 := fun t ht ↦ by
    rw [signal_of_mem _ ht, hy]
  rw [integral_eq_poly4 0 0 1 0 0 (fun t ht ↦ by rw [hy' t ht]; ring),
    integral_eq_poly4 0 0 0 1 0 (fun t ht ↦ by rw [hy' t ht]; ring)]
  ext i
  fin_cases i <;> norm_num

-- The normal equations `a + ½b = ⅓`, `½a + ⅓b = ¼` have the unique solution `a = -1/6`, `b = 1`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.9.
example (a b : ℝ) :
    (a + 1 / 2 * b = 1 / 3 ∧ 1 / 2 * a + 1 / 3 * b = 1 / 4) ↔ (a = -1 / 6 ∧ b = 1) := by
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    norm_num

-- `t - 1/6` is the closest line to `t²` in `L²`: every other line is farther.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.9.
example (A : (Fin 2 → ℝ) → ContinuousL2)
    (hA : ∀ c (t : Set.Icc (0 : ℝ) 1), toC (A c) t = c 0 + c 1 * t)
    (y : ContinuousL2) (hy : ∀ t : Set.Icc (0 : ℝ) 1, toC y t = (t : ℝ) ^ 2)
    (c : Fin 2 → ℝ) (hc : c ≠ ![-1 / 6, 1]) :
    ‖y - A ![-1 / 6, 1]‖ < ‖y - A c‖ := by
  have hval : ∀ c : Fin 2 → ℝ, ‖y - A c‖ ^ 2 =
      c 0 ^ 2 + c 0 * c 1 + (c 1 ^ 2 - 2 * c 0) / 3 - c 1 / 2 + 1 / 5 := fun c ↦ by
    rw [norm_sq_eq, integral_eq_poly4 (c 0 ^ 2) (2 * c 0 * c 1) (c 1 ^ 2 - 2 * c 0) (-2 * c 1) 1
      (fun t ht ↦ by rw [signal_sub, signal_of_mem y ht, hy, signal_line hA c ht]; ring)]
    ring
  have hsq : ‖y - A ![-1 / 6, 1]‖ ^ 2 < ‖y - A c‖ ^ 2 := by
    rw [hval, hval]
    have hne : c 0 ≠ -1 / 6 ∨ c 1 ≠ 1 := by
      by_contra h
      rw [not_or, not_ne_iff, not_ne_iff] at h
      apply hc
      ext i
      fin_cases i <;> simp [h.1, h.2]
    simp only [cons_val_zero, cons_val_one]
    rcases hne with h | h
    · by_cases h1 : c 1 = 1
      · have : (c 0 + 1 / 6 + (c 1 - 1) / 2) ^ 2 > 0 := by
          rw [h1]
          have := sq_pos_of_ne_zero (sub_ne_zero.2 h)
          nlinarith
        nlinarith [sq_nonneg (c 1 - 1)]
      · have := sq_pos_of_ne_zero (sub_ne_zero.2 h1)
        nlinarith [sq_nonneg (c 0 + 1 / 6 + (c 1 - 1) / 2)]
    · have := sq_pos_of_ne_zero (sub_ne_zero.2 h)
      nlinarith [sq_nonneg (c 0 + 1 / 6 + (c 1 - 1) / 2)]
  nlinarith [norm_nonneg (y - A ![-1 / 6, 1]), norm_nonneg (y - A c)]

-- The residual `r(t) = t² - t + 1/6` is orthogonal to `1` and `t`.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.9.
example (A : (Fin 2 → ℝ) → ContinuousL2)
    (hA : ∀ c (t : Set.Icc (0 : ℝ) 1), toC (A c) t = c 0 + c 1 * t)
    (y : ContinuousL2) (hy : ∀ t : Set.Icc (0 : ℝ) 1, toC y t = (t : ℝ) ^ 2)
    (t : Set.Icc (0 : ℝ) 1) :
    toC (y - A ![-1 / 6, 1]) t = (t : ℝ) ^ 2 - t + 1 / 6 := by
  simp [hy, hA]
  ring

example : ∫ t in (0 : ℝ)..1, (t ^ 2 - t + 1 / 6) = 0 := by
  rw [integral_eq_poly4 (1 / 6) (-1) 1 0 0 (fun t _ ↦ by ring)]
  norm_num

example : ∫ t in (0 : ℝ)..1, t * (t ^ 2 - t + 1 / 6) = 0 := by
  rw [integral_eq_poly4 0 (1 / 6) (-1) 1 0 (fun t _ ↦ by ring)]
  norm_num

-- `t - 1/6` is not the tangent line of `t²` at any point.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.9.
example (s : ℝ) : ¬∀ t : ℝ, s ^ 2 + 2 * s * (t - s) = t - 1 / 6 := by
  intro hs
  have h1 := hs s
  have h2 := hs (s + 1)
  nlinarith

-- The residual vanishes exactly at `t = ½ ± 1/(2√3)`, both in `(0, 1)`, and is negative strictly
-- between them.
-- Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
-- (1st ed.), Example 3.9.
example (t : ℝ) : t ^ 2 - t + 1 / 6 = 0 ↔
    t = 1 / 2 + 1 / (2 * Real.sqrt 3) ∨ t = 1 / 2 - 1 / (2 * Real.sqrt 3) := by
  rw [residual_factor, mul_eq_zero, sub_eq_zero, sub_eq_zero]

example (t : ℝ) : t ^ 2 - t + 1 / 6 < 0 ↔
    1 / 2 - 1 / (2 * Real.sqrt 3) < t ∧ t < 1 / 2 + 1 / (2 * Real.sqrt 3) := by
  have hr : 0 < 1 / (2 * Real.sqrt 3) := by positivity
  rw [residual_factor, mul_neg_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exfalso
      linarith
    · constructor <;> linarith
  · rintro ⟨h1, h2⟩
    exact Or.inr ⟨by linarith, by linarith⟩

example : 0 < 1 / 2 - 1 / (2 * Real.sqrt 3) ∧ 1 / 2 + 1 / (2 * Real.sqrt 3) < 1 := by
  have hr : 0 < 1 / (2 * Real.sqrt 3) := by positivity
  have := sq_root_offset
  constructor <;> nlinarith

end LineFit
