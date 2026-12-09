/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import LeanForControl.Analysis.MonotoneFunctions
public import LeanForControl.Comparison.ClassK
public import LeanForControl.Analysis.PositiveDefinite
public import Architect

/-!
# Class K∞ comparison functions

Class K∞ functions (class K functions on `[0, ∞)` that are unbounded), their inverses, sums,
compositions and powers, and the integral of a class K∞ function.
-/


@[expose] public section

open Set Filter Topology MeasureTheory intervalIntegral


-- ─── Class K∞ ─────────────────────────────────────────────────────────────────

/-! ### Class K∞

A *class K∞* function is like class K but defined globally on `[0, ∞)` and satisfying
`f(r) → ∞` as `r → ∞`.  It is the natural comparison function for global stability
certificates and ISS bounds. -/

/-- A class K∞ function: continuous, strictly increasing, `f(0) = 0`, radially unbounded
    (`f(r) → ∞`), all on `[0, ∞)`. 
    
    Reference: Khalil, *Nonlinear Systems* (3rd ed.), Definition 4.2 (class `K∞`). The inverse is
    bundled as data rather than derived. -/
@[ext, blueprint "def:isClassKInfty"
  (title := "Class $\\mathcal{K}_{\\infty}$ function")
  (statement := /-- A \emph{class $\mathcal{K}_{\infty}$} function is a continuous
    strictly increasing map $\alpha : [0,\infty) \to [0,\infty)$ with $\alpha(0) = 0$
    and $\alpha(r) \to \infty$ as $r \to \infty$.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), Definition 4.2 (class
    $\mathcal{K}_{\infty}$).  The inverse is bundled as data rather than derived.
  -/)]
structure ClassKInfty where
  /-- The forward function of a class K∞ function. -/
  toFun : ℝ → ℝ
  /-- The inverse function of a class K∞ function. -/
  invFun  : ℝ → ℝ
  map_zero      : toFun 0 = 0
  continuous    : ContinuousOn toFun (Ici 0)
  strict_mono   : StrictMonoOn toFun (Ici 0)
  tendsto_atTop : Tendsto toFun atTop atTop
  maps_to       : MapsTo toFun (Ici 0) (Ici 0)
  inv_maps_to   : MapsTo invFun (Ici 0) (Ici 0)
  left_inv      : LeftInvOn invFun toFun (Ici 0)
  right_inv     : RightInvOn invFun toFun (Ici 0)

/-- Allows writing `α r` instead of `α.toFun r`. -/
instance : CoeFun ClassKInfty (fun _ => ℝ → ℝ) where
  coe α := α.toFun

attribute [simp] ClassKInfty.map_zero



@[fun_prop]
theorem ClassKInfty.continuousOn (α : ClassKInfty) :
    ContinuousOn α.toFun (Set.Ici 0) := α.continuous



@[simp]
theorem ClassKInfty.zero_iff (α : ClassKInfty) {x : ℝ} (hx : 0 ≤ x) :
    α.toFun x = 0 ↔ x = 0 := by
  constructor
  · intro h
    exact α.strict_mono.injOn hx self_mem_Ici (by rw [h, α.map_zero])
  · rintro rfl; exact α.map_zero

@[simp]
theorem ClassKInfty.pos_iff (α : ClassKInfty) {x : ℝ} (hx : 0 ≤ x) :
    0 < α.toFun x ↔ 0 < x := by
  constructor
  · intro h
    rcases eq_or_lt_of_le hx with rfl | hpos
    · rw [α.map_zero] at h; exact absurd h (lt_irrefl 0)
    · exact hpos
  · intro hpos
    have := α.strict_mono self_mem_Ici hx hpos
    rwa [α.map_zero] at this

@[simp]
theorem ClassKInfty.strict_mono_iff (α : ClassKInfty) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    α.toFun x < α.toFun y ↔ x < y :=
  α.strict_mono.lt_iff_lt hx hy

@[simp]
theorem ClassKInfty.mono_iff (α : ClassKInfty) {x y : ℝ}
    (hx : x ∈ Set.Ici 0) (hy : y ∈ Set.Ici 0) :
    α.toFun x ≤ α.toFun y ↔ x ≤ y :=
  α.strict_mono.le_iff_le hx hy

/-- A class `K∞` function is nondecreasing on `[0, ∞)`. -/
@[gcongr]
theorem ClassKInfty.mono (α : ClassKInfty) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    α.toFun x ≤ α.toFun y :=
  (α.mono_iff hx (Set.mem_Ici.2 (hx.trans h))).2 h

/-- A class `K∞` function is positive definite about `0` on `[0, ∞)`. -/
theorem ClassKInfty.isPositiveDefiniteOn (α : ClassKInfty) :
    IsPositiveDefiniteOn α.toFun 0 (Set.Ici 0) :=
  ⟨α.continuous, α.map_zero, fun _ hr hne => (α.pos_iff hr).2 (lt_of_le_of_ne hr hne.symm)⟩

@[simp]
theorem ClassKInfty.left_inv_apply (α : ClassKInfty) {x : ℝ} (hx : 0 ≤ x) :
    α.invFun (α.toFun x) = x :=
  α.left_inv hx

@[simp]
theorem ClassKInfty.right_inv_apply (α : ClassKInfty) {y : ℝ} (hy : 0 ≤ y) :
    α.toFun (α.invFun y) = y :=
  α.right_inv hy

@[simp]
theorem ClassKInfty.inv_mono_iff (α : ClassKInfty) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    α.invFun x ≤ α.invFun y ↔ x ≤ y := by
  rw [← α.strict_mono.le_iff_le (α.inv_maps_to hx) (α.inv_maps_to hy),
      α.right_inv hx, α.right_inv hy]



-- ─── ClassKInfty Construction ─────────────────────────────────────────────────

/-- `f` maps `[0, ∞)` into `[0, ∞)` when `f(0) = 0` and `f` is strictly monotone on
    `[0, ∞)`: either `x = 0` (giving `f(0) = 0`) or `x > 0` (giving `f(x) > f(0) = 0`). -/
lemma ClassKInfty.mapsTo_of_basic (f : ℝ → ℝ) (hf_zero : f 0 = 0)
    (hf_mono : StrictMonoOn f (Set.Ici 0)) : Set.MapsTo f (Set.Ici 0) (Set.Ici 0) := by
  intro x hx
  have hx_le : 0 ≤ x := hx
  rcases eq_or_lt_of_le hx_le with h_eq | hpos
  · rw [← h_eq, hf_zero]; exact Set.mem_Ici.mpr (le_refl 0)
  · have h0_mem : (0 : ℝ) ∈ Set.Ici 0 := Set.mem_Ici.mpr (le_refl 0)
    have hfx_pos : f 0 < f x := hf_mono h0_mem hx hpos
    rw [hf_zero] at hfx_pos; exact hfx_pos.le

/-- `f` maps `[0, ∞)` surjectively onto `[0, ∞)` when `f(0) = 0`, `f` is continuous on
    `[0, ∞)`, and `f(x) → ∞`. Given `y ≥ 0`, coercivity provides `b` with `f(b) ≥ y`;
    IVT on `[0, b]` then yields the preimage. -/
lemma ClassKInfty.surjOn_of_basic (f : ℝ → ℝ) (hf_zero : f 0 = 0)
    (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_tendsto : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Set.SurjOn f (Set.Ici 0) (Set.Ici 0) := by
  intro y hy
  -- Tendsto gives an upper bound a with f(b) ≥ y for b = max 0 a
  obtain ⟨a, ha⟩ := Filter.tendsto_atTop_atTop.mp hf_tendsto y
  let b := max 0 a
  have h0_le_b : (0 : ℝ) ≤ b := le_max_left 0 a
  have ha_le_b : a ≤ b := le_max_right 0 a
  have hy_le_fb : y ≤ f b := ha b ha_le_b
  have h0_le_y : f 0 ≤ y := by rw [hf_zero]; exact hy
  have hy_mem_Icc : y ∈ Set.Icc (f 0) (f b) := ⟨h0_le_y, hy_le_fb⟩
  have hcont_Icc : ContinuousOn f (Set.Icc 0 b) := hf_cont.mono Set.Icc_subset_Ici_self
  have hy_in_image : y ∈ f '' Set.Icc 0 b :=
    intermediate_value_Icc h0_le_b hcont_Icc hy_mem_Icc
  obtain ⟨x, hx_icc, hxy⟩ := hy_in_image
  exact ⟨x, hx_icc.1, hxy⟩

/-- Smart constructor for `ClassKInfty`: requires only `f(0) = 0`, continuity on `[0,∞)`,
    strict monotonicity on `[0,∞)`, and `f(r) → ∞`. -/
@[simps, blueprint "lem:classKInfty-of-strictMono"
  (title := "Class $\\mathcal{K}_{\\infty}$ from a strictly increasing function")
  (statement := /-- Let $f : \mathbb{R} \to \mathbb{R}$ satisfy $f(0) = 0$, be continuous and
    strictly increasing on $[0, \infty)$, and have $f(r) \to \infty$ as $r \to \infty$.  Then
    $f$ is a class $\mathcal{K}_{\infty}$ function, its inverse being the inverse of $f$ on
    $[0,\infty)$. -/)]
noncomputable def ClassKInfty.ofStrictMono (f : ℝ → ℝ)
    (hf_zero : f 0 = 0) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_mono : StrictMonoOn f (Set.Ici 0))
    (hf_tendsto : Filter.Tendsto f Filter.atTop Filter.atTop) : ClassKInfty where
  toFun         := f
  invFun        := Function.invFunOn f (Set.Ici 0)
  map_zero      := hf_zero
  continuous    := hf_cont
  strict_mono   := hf_mono
  tendsto_atTop := hf_tendsto
  maps_to       := ClassKInfty.mapsTo_of_basic f hf_zero hf_mono
  inv_maps_to   := Set.SurjOn.mapsTo_invFunOn
    (ClassKInfty.surjOn_of_basic f hf_zero hf_cont hf_tendsto)
  right_inv     := Set.SurjOn.rightInvOn_invFunOn
    (ClassKInfty.surjOn_of_basic f hf_zero hf_cont hf_tendsto)
  left_inv      := Set.InjOn.leftInvOn_invFunOn hf_mono.injOn

-- ─── ClassKInfty Operations ───────────────────────────────────────────────────

/-- The inverse of a class K∞ function is strictly monotone on `[0, ∞)`. -/
lemma ClassKInfty.invFun_strictMono (α : ClassKInfty) :
    StrictMonoOn α.invFun (Set.Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hy_lt
  apply lt_of_not_ge
  intro h_ge
  rcases eq_or_lt_of_le h_ge with h_eq | h_gt
  · have h_apply : α.toFun (α.invFun y₁) = α.toFun (α.invFun y₂) := by rw [h_eq]
    rw [α.right_inv hy₁, α.right_inv hy₂] at h_apply; linarith
  · have h_apply := α.strict_mono (α.inv_maps_to hy₂) (α.inv_maps_to hy₁) h_gt
    rw [α.right_inv hy₂, α.right_inv hy₁] at h_apply; linarith

/-- `invFun 0 = 0` for any class K∞ function: follows from `left_inv` at `0` and `map_zero`. -/
@[simp]
lemma ClassKInfty.invFun_zero (α : ClassKInfty) : α.invFun 0 = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Ici 0 := self_mem_Ici
  have h_left := α.left_inv h0
  rw [α.map_zero] at h_left; exact h_left

/-- The inverse of a class K∞ function is again class K∞. 

Reference: Khalil, *Nonlinear Systems* (3rd ed.), Lemma 4.2, second bullet. -/
@[simps, blueprint "lem:classKInfty-symm"
  (title := "Inverse of a class $\\mathcal{K}_{\\infty}$ function")
  (statement := /-- Class $\mathcal{K}_{\infty}$ is closed under inversion: if $\alpha$ is class
    $\mathcal{K}_{\infty}$, so is $\alpha^{-1}$.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), Lemma 4.2, second bullet.
  -/)]
def ClassKInfty.symm (α : ClassKInfty) : ClassKInfty where
  toFun       := α.invFun
  invFun      := α.toFun
  maps_to     := α.inv_maps_to
  inv_maps_to := α.maps_to
  left_inv    := α.right_inv
  right_inv   := α.left_inv
  map_zero    := α.invFun_zero
  strict_mono := α.invFun_strictMono
  -- `α⁻¹` is strictly increasing and maps `[0, ∞)` onto `[0, ∞)` (it is a left inverse of `α`).
  continuous  := continuousOn_of_strictMonoOn_of_surjOn α.invFun_strictMono α.inv_maps_to
    (α.left_inv.surjOn α.maps_to)
  tendsto_atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    by_cases hb : b ≤ 0
    · -- invFun y ≥ 0 ≥ b for any y ≥ 0
      exact ⟨0, fun y hy => le_trans hb (α.inv_maps_to hy)⟩
    · -- For y ≥ toFun b, monotonicity gives invFun y ≥ invFun (toFun b) = b
      have hb_pos : 0 < b := not_le.mp hb
      have hb_ici : (b : ℝ) ∈ Set.Ici 0 := le_of_lt hb_pos
      refine ⟨α.toFun b, fun y hy => ?_⟩
      have hy_ici : y ∈ Set.Ici 0 := le_trans (α.maps_to hb_ici) hy
      have hmono : α.invFun (α.toFun b) ≤ α.invFun y :=
        α.invFun_strictMono.monotoneOn (α.maps_to hb_ici) hy_ici hy
      have hinv_b : α.invFun (α.toFun b) = b := α.left_inv hb_ici
      linarith

/-- Composition of two class K∞ functions is class K∞. 

Reference: Khalil, *Nonlinear Systems* (3rd ed.), Lemma 4.2, fourth bullet. -/
@[simps +simpRhs, blueprint "lem:classKInfty-comp"
  (title := "Composition of class $\\mathcal{K}_{\\infty}$ functions")
  (statement := /-- Class $\mathcal{K}_{\infty}$ is closed under composition: if $\alpha$ and
    $\beta$ are class $\mathcal{K}_{\infty}$, so is $\beta \circ \alpha$, with inverse
    $\alpha^{-1} \circ \beta^{-1}$.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), Lemma 4.2, fourth bullet.
  -/)]
def ClassKInfty.comp (β α : ClassKInfty) : ClassKInfty where
  toFun         := β.toFun ∘ α.toFun
  invFun        := α.invFun ∘ β.invFun
  map_zero      := by change β.toFun (α.toFun 0) = 0; rw [α.map_zero, β.map_zero]
  continuous    := β.continuous.comp α.continuous α.maps_to
  strict_mono   := by
    intro x hx y hy hxy
    exact β.strict_mono (α.maps_to hx) (α.maps_to hy) (α.strict_mono hx hy hxy)
  tendsto_atTop := β.tendsto_atTop.comp α.tendsto_atTop
  maps_to       := β.maps_to.comp α.maps_to
  inv_maps_to   := α.inv_maps_to.comp β.inv_maps_to
  left_inv := by
    intro x hx
    change α.invFun (β.invFun (β.toFun (α.toFun x))) = x
    rw [β.left_inv (α.maps_to hx)]; exact α.left_inv hx
  right_inv := by
    intro y hy
    change β.toFun (α.toFun (α.invFun (β.invFun y))) = y
    rw [α.right_inv (β.inv_maps_to hy)]; exact β.right_inv hy




-- ─── ClassKInfty Closure Properties ─────────────────────────────────────────

/-- The power function `r ↦ r ^ p` is class K∞ for any `p > 0`. -/
@[simps! toFun, blueprint "lem:classKInfty-power"
  (title := "Powers of a class $\\mathcal{K}_{\\infty}$ function")
  (statement := /-- For every $p > 0$, the map $r \mapsto r^{p}$ is class
    $\mathcal{K}_{\infty}$. -/)]
noncomputable def ClassKInfty.power (p : ℝ) (hp : 0 < p) : ClassKInfty :=
  ClassKInfty.ofStrictMono (fun r => r ^ p)
    (Real.zero_rpow hp.ne')
    (continuousOn_id.rpow_const fun _ _ => Or.inr hp.le)
    (fun _ hx _ _ hxy => Real.rpow_lt_rpow hx hxy hp)
    (tendsto_rpow_atTop hp)

/-- Any class K∞ function restricts to a class K function on `[0, a)`. -/
@[simps! toFun, blueprint "lem:classKInfty-toClassK"
  (title := "A class $\\mathcal{K}_{\\infty}$ function restricts to class $\\mathcal{K}$")
  (statement := /-- Every class $\mathcal{K}_{\infty}$ function $\alpha$ restricts, for each
    $a > 0$, to a class $\mathcal{K}$ function on $[0, a) \to [0, \alpha(a))$. -/)]
noncomputable def ClassKInfty.toClassK (α : ClassKInfty) {a : ℝ} (ha : 0 < a) :
    ClassK a (α.toFun a) :=
  ClassK.ofStrictMono ha
    ((α.pos_iff (Set.mem_Ici.mpr ha.le)).mpr ha)
    α.toFun
    α.map_zero
    rfl
    (α.continuous.mono Set.Icc_subset_Ici_self)
    (α.strict_mono.mono Set.Icc_subset_Ici_self)

/-- `ClassKInfty.toClassK` keeps the inverse: on the range `[0, α(a))` of the restriction, its
inverse agrees with that of `α`.  The restriction stores its own inverse, so this is a theorem,
not a definitional equality. -/
theorem ClassKInfty.toClassK_invFun (α : ClassKInfty) {a : ℝ} (ha : 0 < a) {y : ℝ}
    (hy : y ∈ Set.Ico 0 (α.toFun a)) : (α.toClassK ha).invFun y = α.invFun y := by
  have h_mem := (α.toClassK ha).inv_maps_to hy
  calc (α.toClassK ha).invFun y
      = α.invFun (α.toFun ((α.toClassK ha).invFun y)) := (α.left_inv h_mem.1).symm
    _ = α.invFun y := congrArg α.invFun ((α.toClassK ha).right_inv hy)


/-- Pointwise sum of two class K∞ functions is class K∞. -/
@[simps! toFun, blueprint "lem:classKInfty-add"
  (title := "Sum of class $\\mathcal{K}_{\\infty}$ functions")
  (statement := /-- Class $\mathcal{K}_{\infty}$ is closed under pointwise addition: if
    $\alpha$ and $\beta$ are class $\mathcal{K}_{\infty}$, so is $\alpha + \beta$. -/)]
noncomputable def ClassKInfty.add (α : ClassKInfty) (β : ClassKInfty) :
    ClassKInfty :=
  ClassKInfty.ofStrictMono (fun x => α x + β x)
    (by simp)
    (α.continuous.add β.continuous)
    (α.strict_mono.add β.strict_mono)
    (Filter.Tendsto.atTop_add_atTop α.tendsto_atTop β.tendsto_atTop)

/-- A class `K∞` function plus a continuous, nondecreasing function vanishing at `0` is class
`K∞`: the sum is strictly increasing because the first summand is, and unbounded because the
second is nonnegative. -/
@[blueprint "lem:classKInfty-addMonotone"
  (title := "Class $\\mathcal{K}_{\\infty}$ plus a nondecreasing function")
  (statement := /-- If $\alpha$ is class $\mathcal{K}_{\infty}$ and $f$ is continuous and
    nondecreasing on $[0, \infty)$ with $f(0) = 0$, then $\alpha + f$ is class
    $\mathcal{K}_{\infty}$. -/)]
noncomputable def ClassKInfty.addMonotone (α : ClassKInfty) (f : ℝ → ℝ) (hf0 : f 0 = 0)
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_mono : MonotoneOn f (Set.Ici 0)) : ClassKInfty :=
  ClassKInfty.ofStrictMono (fun x => α x + f x)
    (by simp [hf0])
    (α.continuous.add hf_cont)
    (fun x hx y hy hxy => add_lt_add_of_lt_of_le (α.strict_mono hx hy hxy) (hf_mono hx hy hxy.le))
    (Filter.tendsto_atTop_mono' _ (by
      filter_upwards [Filter.eventually_ge_atTop 0] with x hx
      exact le_add_of_nonneg_right (hf0 ▸ hf_mono (Set.mem_Ici.2 le_rfl) hx hx))
      α.tendsto_atTop)

@[simp] theorem ClassKInfty.addMonotone_apply (α : ClassKInfty) (f : ℝ → ℝ) (hf0 : f 0 = 0)
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_mono : MonotoneOn f (Set.Ici 0)) (x : ℝ) :
    (α.addMonotone f hf0 hf_cont hf_mono).toFun x = α x + f x := rfl

/-- Positive scalar multiple of a class K∞ function is class K∞. -/
@[simps! toFun, blueprint "lem:classKInfty-smul"
  (title := "Positive multiple of a class $\\mathcal{K}_{\\infty}$ function")
  (statement := /-- Class $\mathcal{K}_{\infty}$ is closed under multiplication by a positive
    constant: if $\alpha$ is class $\mathcal{K}_{\infty}$ and $c > 0$, so is $c\alpha$. -/)]
noncomputable def ClassKInfty.smul (α : ClassKInfty) (c : ℝ) (hc : 0 < c) :
    ClassKInfty :=
  ClassKInfty.ofStrictMono (fun x => c * α x)
    (by simp)
    (continuousOn_const.mul α.continuous)
    (fun x hx y hy hxy => mul_lt_mul_of_pos_left (α.strict_mono hx hy hxy) hc)
    (Filter.Tendsto.const_mul_atTop hc α.tendsto_atTop)

/-- Pointwise minimum of two class K∞ functions is class K∞. -/
@[simps! toFun, blueprint "lem:classKInfty-min-fn"
  (title := "Minimum of class $\\mathcal{K}_{\\infty}$ functions")
  (statement := /-- Class $\mathcal{K}_{\infty}$ is closed under pointwise minimum: if $\alpha$
    and $\beta$ are class $\mathcal{K}_{\infty}$, so is $\min(\alpha, \beta)$. -/)]
noncomputable def ClassKInfty.minFn (α : ClassKInfty) (β : ClassKInfty) :
    ClassKInfty :=
  ClassKInfty.ofStrictMono (fun x => min (α x) (β x))
    (by simp)
    (continuous_min.comp_continuousOn (α.continuous.prodMk β.continuous))
    (fun x hx y hy hxy => lt_min
      ((min_le_left _ _).trans_lt (α.strict_mono hx hy hxy))
      ((min_le_right _ _).trans_lt (β.strict_mono hx hy hxy)))
    (Filter.tendsto_atTop_atTop.mpr fun b =>
          let ⟨N₁, h₁⟩ := Filter.tendsto_atTop_atTop.mp α.tendsto_atTop b
          let ⟨N₂, h₂⟩ := Filter.tendsto_atTop_atTop.mp β.tendsto_atTop b
          ⟨max N₁ N₂, fun x hx => le_min
            (h₁ x (le_of_max_le_left hx))
            (h₂ x (le_of_max_le_right hx))⟩)



/-- Any function on `[0, ∞)` that is monotone, vanishes at `0` and is continuous there is
    dominated by a class K∞ function. -/
@[blueprint "lem:exists-classKInfty-upper-bound"
  (title := "Class $\\mathcal{K}_{\\infty}$ majorant of a monotone function")
  (latexEnv := "lemma")
  (statement := /-- Let $\omega : \mathbb{R} \to \mathbb{R}$ satisfy $\omega(0) = 0$, be
    monotone on $[0, \infty)$, and be continuous at $0$ from the right.  Then there is a class
    $\mathcal{K}_{\infty}$ function $\alpha$ with $\omega(r) \le \alpha(r)$ for all $r \ge 0$. -/)
  (proof := /-- \cref{lem:exists-strictMono-upper-bound-global} supplies a continuous, strictly
    increasing $f$ with $f(0) = 0$, $f(r) \to \infty$ and $\omega \le f$ on $[0,\infty)$; by
    \cref{lem:classKInfty-of-strictMono} that $f$ is class $\mathcal{K}_{\infty}$. -/)]
lemma exists_classKInfty_upper_bound (ω : ℝ → ℝ)
    (hω_zero : ω 0 = 0)
    (hω_mono : MonotoneOn ω (Set.Ici 0))
    (hω_cont : ContinuousWithinAt ω (Set.Ici 0) 0) :
    ∃ α : ClassKInfty, ∀ r ≥ 0, ω r ≤ α.toFun r := by
  obtain ⟨f, hf_zero, hf_cont, hf_mono, hf_top, hf_bound⟩ :=
    exists_strictMono_upper_bound_global ω hω_zero hω_mono hω_cont
  exact ⟨ClassKInfty.ofStrictMono f hf_zero hf_cont hf_mono hf_top,
         fun r hr => hf_bound r hr⟩

/-! ### The integral of a class `K∞` function -/

/-- `s ↦ α(max s 0)`: `α`, read as `α(0) = 0` below `0`, is continuous on all of `ℝ`. -/
lemma ClassKInfty.continuous_max (α : ClassKInfty) : Continuous fun s => α (max s 0) :=
  α.continuous.comp_continuous (continuous_id.max continuous_const) fun s => le_max_right s 0

lemma ClassKInfty.hasDerivAt_integral_max (α : ClassKInfty) (r : ℝ) :
    HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, α (max s 0)) (α (max r 0)) r :=
  (α.continuous_max.integral_hasStrictDerivAt 0 r).hasDerivAt

/-- **The integral of a class `K∞` function is class `K∞`**: `r ↦ ∫_0^r α`.  Below `0` the
integrand is read as `α(0) = 0`, so the integral is `0` there and differentiable at `0`. -/
@[blueprint "def:classKInfty-integral"
  (title := "The integral of a class $\\mathcal{K}_\\infty$ function")
  (statement := /-- For a class $\mathcal{K}_\infty$ function $\alpha$
    (\cref{def:isClassKInfty}), $r \mapsto \int_0^r \alpha(s)\,ds$ is class
    $\mathcal{K}_\infty$, with derivative $\alpha$ on $[0, \infty)$. -/)
  (proof := /-- Its derivative $\alpha$ is positive on $(0, \infty)$, so it is strictly
    increasing; since $\alpha$ is increasing,
    $\int_0^r \alpha \ge \int_0^1 \alpha + (r - 1)\alpha(1) \to \infty$. -/)]
noncomputable def ClassKInfty.integral (α : ClassKInfty) : ClassKInfty :=
  have h_cont : Continuous fun r => ∫ s in (0 : ℝ)..r, α (max s 0) :=
    continuous_iff_continuousAt.2 fun r => (α.hasDerivAt_integral_max r).continuousAt
  ClassKInfty.ofStrictMono (fun r => ∫ s in (0 : ℝ)..r, α (max s 0)) integral_same
    h_cont.continuousOn
    (strictMonoOn_of_deriv_pos (convex_Ici 0) h_cont.continuousOn fun r hr => by
      rw [interior_Ici] at hr
      rw [(α.hasDerivAt_integral_max r).deriv, max_eq_left (le_of_lt hr)]
      exact (α.pos_iff (le_of_lt hr)).2 hr)
    (by
      -- Since `α` is increasing, `∫_0^r α ≥ ∫_0^1 α + (r - 1) α(1)` for `r ≥ 1`.
      have h_lin : ∀ r, 1 ≤ r → (∫ s in (0 : ℝ)..1, α (max s 0)) + (r - 1) * α 1 ≤
          ∫ s in (0 : ℝ)..r, α (max s 0) := fun r hr => by
        have h_split := integral_add_adjacent_intervals
          (α.continuous_max.intervalIntegrable (μ := volume) 0 1)
          (α.continuous_max.intervalIntegrable (μ := volume) 1 r)
        have h_int : (r - 1) * α 1 ≤ ∫ s in (1 : ℝ)..r, α (max s 0) :=
          calc (r - 1) * α 1
              = ∫ _s in (1 : ℝ)..r, α 1 := by simp
            _ ≤ ∫ s in (1 : ℝ)..r, α (max s 0) :=
                integral_mono_on hr intervalIntegrable_const
                  (α.continuous_max.intervalIntegrable 1 r)
                  fun s hs => α.mono zero_le_one (hs.1.trans (le_max_left s 0))
        linarith
      refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_left _
        (∫ s in (0 : ℝ)..1, α (max s 0))
        ((tendsto_atTop_add_const_right _ (-1) tendsto_id).atTop_mul_const
          ((α.pos_iff zero_le_one).2 one_pos)))
      filter_upwards [eventually_ge_atTop 1] with r hr
      simpa [sub_eq_add_neg] using h_lin r hr)

/-- On `[0, ∞)`, the integral of `α` is `r ↦ ∫_0^r α`. -/
theorem ClassKInfty.integral_apply (α : ClassKInfty) {r : ℝ} (hr : 0 ≤ r) :
    α.integral r = ∫ s in (0 : ℝ)..r, α s :=
  integral_congr fun s hs => by
    rw [uIcc_of_le hr] at hs
    simp only [max_eq_left hs.1]

/-- The derivative of the integral of `α` is `α`. -/
theorem ClassKInfty.hasDerivAt_integral (α : ClassKInfty) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt α.integral (α r) r := by
  have h := α.hasDerivAt_integral_max r
  rw [max_eq_left hr] at h
  exact h
