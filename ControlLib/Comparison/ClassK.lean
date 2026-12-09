/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Architect

/-!
# Class K comparison functions

Class K comparison functions; class K∞ and KL live in `Comparison.ClassKInfty` and
`Comparison.ClassKL`.

Reference: Khalil, *Nonlinear Systems* (3rd ed.).

Comparison functions are the standard vocabulary for quantitative stability estimates
(Lyapunov sandwich bounds, ISS gains, asymptotic decay rates, etc.).

* `ClassK a b`  — strictly increasing continuous bijection `[0, a) → [0, b)`, zero at zero.
* `ClassKInfty` — same but on all of `[0, ∞)`, with `f(r) → ∞` as `r → ∞`.
* `ClassKL a`   — class K in the first argument, strictly decreasing to zero in the second.

Each structure stores both `toFun` and its inverse `invFun` so that `symm` and `comp`
never require re-proving the inverse properties.
-/


@[expose] public section

open Set Filter Topology MeasureTheory intervalIntegral

-- ─── Class K ──────────────────────────────────────────────────────────────────

/-! ### Class K

A *class K* function is a strictly increasing continuous bijection `f : [0,a) → [0,b)`
satisfying `f(0) = 0`. -/

/-- A class K function on `[0,a)`: continuous, strictly increasing, zero at zero,
    together with a stored inverse that witnesses the bijection `[0,a) ↔ [0,b)`. 
    
    Reference: Khalil, *Nonlinear Systems* (3rd ed.), Definition 4.2 (class `K`). Differences:
    - Khalil writes the codomain as `[0, ∞)`; here the bound `b` is tracked in the type.
    - The inverse is bundled as data rather than derived. -/
@[ext, blueprint "def:isClassK"
  (title := "Class $\\mathcal{K}$ function")
  (statement := /-- A \emph{class $\mathcal{K}$} function on $[0,a)$ is a
    continuous strictly increasing map $\alpha : [0,a) \to [0,b)$ with
    $\alpha(0) = 0$. All class K functions have an inverse
    $\alpha^{-1} : [0,b) \to [0,a)$.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), Definition 4.2 (class $\mathcal{K}$).
    Differences: \begin{itemize} \item Khalil writes the codomain as $[0,\infty)$; here the bound
    $b$ is tracked in the type. \item The inverse is bundled as data rather than derived.
    \end{itemize}
  -/)]
structure ClassK (a b : ℝ) where
  ha : 0 < a
  hb : 0 < b
  /-- The forward function of a class K function. -/
  toFun  : ℝ → ℝ
  /-- The inverse function of a class K function. -/
  invFun : ℝ → ℝ
  map_zero    : toFun 0 = 0
  continuous  : ContinuousOn toFun (Set.Ico 0 a)
  strict_mono : StrictMonoOn toFun (Set.Ico 0 a)
  maps_to     : Set.MapsTo toFun (Set.Ico 0 a) (Set.Ico 0 b)
  inv_maps_to : Set.MapsTo invFun (Set.Ico 0 b) (Set.Ico 0 a)
  left_inv    : Set.LeftInvOn invFun toFun (Set.Ico 0 a)
  right_inv   : Set.RightInvOn invFun toFun (Set.Ico 0 b)

/-- Allows writing `α x` instead of `α.toFun x`. -/
instance {a b : ℝ} : CoeFun (ClassK a b) (fun _ => ℝ → ℝ) where
  coe α := α.toFun

attribute [simp] ClassK.map_zero


@[fun_prop]
theorem ClassK.continuousOn {a b : ℝ} (α : ClassK a b) :
    ContinuousOn α.toFun (Set.Ico 0 a) := α.continuous


-- ─── ClassK Basic API ─────────────────────────────────────────────────────────

@[simp]
theorem ClassK.zero_iff {a b : ℝ} (α : ClassK a b) {x : ℝ} (hx : x ∈ Set.Ico 0 a) :
    α.toFun x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h0 : (0 : ℝ) ∈ Set.Ico 0 a := ⟨le_refl 0, α.ha⟩
    exact α.strict_mono.injOn hx h0 (by rw [h, α.map_zero])
  · rintro rfl; exact α.map_zero

@[simp]
theorem ClassK.pos_iff {a b : ℝ} (α : ClassK a b) {x : ℝ} (hx : x ∈ Set.Ico 0 a) :
    0 < α.toFun x ↔ 0 < x := by
  constructor
  · intro h
    rcases eq_or_lt_of_le hx.1 with rfl | hpos
    · rw [α.map_zero] at h; exact absurd h (lt_irrefl 0)
    · exact hpos
  · intro hpos
    have h0 : (0 : ℝ) ∈ Set.Ico 0 a := ⟨le_refl 0, α.ha⟩
    have := α.strict_mono h0 hx hpos
    rwa [α.map_zero] at this

@[simp]
theorem ClassK.strict_mono_iff {a b : ℝ} (α : ClassK a b) {x y : ℝ}
    (hx : x ∈ Set.Ico 0 a) (hy : y ∈ Set.Ico 0 a) :
    α.toFun x < α.toFun y ↔ x < y :=
  α.strict_mono.lt_iff_lt hx hy

@[simp]
theorem ClassK.mono_iff {a b : ℝ} (α : ClassK a b) {x y : ℝ}
    (hx : x ∈ Set.Ico 0 a) (hy : y ∈ Set.Ico 0 a) :
    α.toFun x ≤ α.toFun y ↔ x ≤ y :=
  α.strict_mono.le_iff_le hx hy

@[simp]
theorem ClassK.left_inv_apply {a b : ℝ} (α : ClassK a b) {x : ℝ} (hx : x ∈ Set.Ico 0 a) :
    α.invFun (α.toFun x) = x :=
  α.left_inv hx

@[simp]
theorem ClassK.right_inv_apply {a b : ℝ} (α : ClassK a b) {y : ℝ} (hy : y ∈ Set.Ico 0 b) :
    α.toFun (α.invFun y) = y :=
  α.right_inv hy

@[simp]
theorem ClassK.inv_mono_iff {a b : ℝ} (α : ClassK a b) {x y : ℝ}
    (hx : x ∈ Set.Ico 0 b) (hy : y ∈ Set.Ico 0 b) :
    α.invFun x ≤ α.invFun y ↔ x ≤ y := by
  rw [← α.strict_mono.le_iff_le (α.inv_maps_to hx) (α.inv_maps_to hy),
      α.right_inv hx, α.right_inv hy]




-- ─── ClassK Construction ──────────────────────────────────────────────────────

/-- `f` maps `[0, a)` into `[0, b)` when `f(0) = 0`, `f(a) = b`, and `f` is strictly
    monotone on `[0, a]`. Monotonicity from `0` gives `f(x) ≥ 0`; strict monotonicity
    before `a` gives `f(x) < b`. -/
lemma ClassK.mapsTo_of_boundary {a b : ℝ} (ha : 0 < a)
    (f : ℝ → ℝ) (hf_zero : f 0 = 0) (hf_a : f a = b)
    (hf_mono : StrictMonoOn f (Set.Icc 0 a)) :
    Set.MapsTo f (Set.Ico 0 a) (Set.Ico 0 b) := by
  intro x hx
  have h0_icc : (0 : ℝ) ∈ Set.Icc 0 a := ⟨le_refl 0, ha.le⟩
  have ha_icc : a ∈ Set.Icc 0 a := ⟨ha.le, le_refl a⟩
  have hx_icc : x ∈ Set.Icc 0 a := ⟨hx.1, hx.2.le⟩
  constructor
  · -- f x ≥ 0: monotonicity from 0
    have h_lo := hf_mono.monotoneOn h0_icc hx_icc hx.1
    rwa [hf_zero] at h_lo
  · -- f x < b: strict monotonicity before endpoint
    have h_hi := hf_mono hx_icc ha_icc hx.2
    rwa [hf_a] at h_hi

/-- `f` maps `[0, a)` surjectively onto `[0, b)` when `f(0) = 0`, `f(a) = b`, and `f` is
    continuous on `[0, a]`. Given `y ∈ [0, b)`, IVT on `[0, a]` finds a preimage `x`;
    strict monotonicity before `a` ensures `x < a`. -/
lemma ClassK.surjOn_of_boundary {a b : ℝ} (ha : 0 < a)
    (f : ℝ → ℝ) (hf_zero : f 0 = 0) (hf_a : f a = b)
    (hf_cont : ContinuousOn f (Set.Icc 0 a)) :
    Set.SurjOn f (Set.Ico 0 a) (Set.Ico 0 b) := by
  intro y hy
  have h0_le_y : f 0 ≤ y := by rw [hf_zero]; exact hy.1
  have hy_le_a : y ≤ f a := by rw [hf_a]; exact hy.2.le
  have hy_mem_Icc : y ∈ Set.Icc (f 0) (f a) := ⟨h0_le_y, hy_le_a⟩
  have hy_in_image : y ∈ f '' Set.Icc 0 a :=
    intermediate_value_Icc ha.le hf_cont hy_mem_Icc
  obtain ⟨x, hx_icc, hxy⟩ := hy_in_image
  -- x < a because y < b = f a, so x cannot equal a
  have hx_lt_a : x < a := by
    apply lt_of_le_of_ne hx_icc.2
    intro h_eq; rw [h_eq, hf_a] at hxy; exact ne_of_lt hy.2 hxy.symm
  exact ⟨x, ⟨hx_icc.1, hx_lt_a⟩, hxy⟩

/-- Smart constructor: given `f : ℝ → ℝ` with `f(0) = 0`, `f(a) = b`, continuity and strict
    monotonicity on `[0, a]`, builds the full `ClassK a b` structure (inverse included). -/
@[simps, blueprint "lem:classK-of-strictMono"
  (title := "Class $\\mathcal{K}$ from a strictly increasing function")
  (statement := /-- Let $f : \mathbb{R} \to \mathbb{R}$ satisfy $f(0) = 0$ and $f(a) = b$ and be
    continuous and strictly increasing on $[0, a]$, with $a, b > 0$.  Then $f$ is a class
    $\mathcal{K}$. -/)]
noncomputable def ClassK.ofStrictMono {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (f : ℝ → ℝ) (hf_zero : f 0 = 0) (hf_a : f a = b)
    (hf_cont : ContinuousOn f (Set.Icc 0 a))
    (hf_mono : StrictMonoOn f (Set.Icc 0 a)) : ClassK a b where
  ha := ha
  hb := hb
  toFun    := f
  invFun   := Function.invFunOn f (Set.Ico 0 a)
  map_zero    := hf_zero
  continuous  := hf_cont.mono Set.Ico_subset_Icc_self
  strict_mono := hf_mono.mono Set.Ico_subset_Icc_self
  maps_to     := ClassK.mapsTo_of_boundary ha f hf_zero hf_a hf_mono
  inv_maps_to := Set.SurjOn.mapsTo_invFunOn
    (ClassK.surjOn_of_boundary ha f hf_zero hf_a hf_cont)
  right_inv   := Set.SurjOn.rightInvOn_invFunOn
    (ClassK.surjOn_of_boundary ha f hf_zero hf_a hf_cont)
  left_inv    := Set.InjOn.leftInvOn_invFunOn
    (hf_mono.mono Set.Ico_subset_Icc_self).injOn

/-- Restrict a class K function `α : [0, a) → [0, b)` to the smaller domain `[0, c)`,
producing a class K function `[0, c) → [0, α(c))`. -/
@[blueprint "lem:classK-restrict"
  (title := "Restriction of a class $\\mathcal{K}$ function")
  (statement := /-- If $\alpha$ is class $\mathcal{K}$ on $[0, a) \to [0, b)$ and
    $0 < c < a$, then $\alpha$ restricted to $[0, c)$ is class $\mathcal{K}$ on
    $[0, c) \to [0, \alpha(c))$. -/)]
noncomputable def ClassK.restrict {a b : ℝ} (α : ClassK a b) {c : ℝ}
    (hc_pos : 0 < c) (hc_lt : c < a) : ClassK c (α.toFun c) := by
  have hd_pos : 0 < α.toFun c := by
    calc 0 = α.toFun 0 := α.map_zero.symm
         _ < α.toFun c := α.strict_mono ⟨le_rfl, α.ha⟩ ⟨hc_pos.le, hc_lt⟩ hc_pos
  have h_sub : Set.Icc 0 c ⊆ Set.Ico 0 a := fun x hx => ⟨hx.1, hx.2.trans_lt hc_lt⟩
  exact ClassK.ofStrictMono hc_pos hd_pos α.toFun α.map_zero rfl
    (α.continuous.mono h_sub) (α.strict_mono.mono h_sub)

/-- `ClassK.restrict` does not change the function. -/
@[simp]
theorem ClassK.restrict_toFun {a b : ℝ} (α : ClassK a b) {c : ℝ} (hc_pos : 0 < c) (hc_lt : c < a)
    (x : ℝ) : (α.restrict hc_pos hc_lt).toFun x = α.toFun x :=
  rfl

/-- Variant of `ClassK.restrict` where the upper bound `e` is given explicitly via a proof
that `α(c) = e`, avoiding a type-level `Eq.rec`. -/
@[blueprint "lem:classK-restrictTo"
  (title := "Restriction to a prescribed codomain")
  (statement := /-- \cref{lem:classK-restrict} with the codomain bound named: if
    $\alpha(c) = e$, the restriction of $\alpha$ to $[0, c)$ is class $\mathcal{K}$ on
    $[0, c) \to [0, e)$. -/)]
noncomputable def ClassK.restrictTo {a b : ℝ} (α : ClassK a b) {c e : ℝ}
    (hc_pos : 0 < c) (hc_lt : c < a) (h_eq : α.toFun c = e) : ClassK c e :=
  h_eq ▸ α.restrict hc_pos hc_lt


-- ─── ClassK Operations ────────────────────────────────────────────────────────

/-- A function that is strictly increasing on an order-connected set `s ⊆ ℝ` and maps `s`
onto an order-connected set `t` is continuous on `s`.

Such a function restricts to an order isomorphism `s ≃o t`, and an order isomorphism between
order-connected subsets of `ℝ` (each carrying the order topology) is continuous.  This is the
continuity half of "the inverse of a class K / K∞ function is class K / K∞", used by
`ClassK.symm` and `ClassKInfty.symm`. -/
theorem continuousOn_of_strictMonoOn_of_surjOn {g : ℝ → ℝ} {s t : Set ℝ}
    [OrdConnected s] [ht : OrdConnected t] (hg_mono : StrictMonoOn g s)
    (hg_maps : MapsTo g s t) (hg_surj : SurjOn g s t) : ContinuousOn g s := by
  have h_image : g '' s = t := hg_surj.image_eq_of_mapsTo hg_maps
  have : OrdConnected (g '' s) := h_image ▸ ht
  -- `g` restricted to `s` is the order isomorphism `s ≃o g '' s`, followed by `Subtype.val`.
  let e : s ≃o g '' s := hg_mono.orderIso g s
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp e.continuous

/-- The inverse of a class K function is zero at zero: `α⁻¹ 0 = α⁻¹ (α 0) = 0`. -/
@[simp]
lemma ClassK.invFun_zero {a b : ℝ} (α : ClassK a b) : α.invFun 0 = 0 := by
  have h_left : α.invFun (α.toFun 0) = 0 := α.left_inv ⟨le_refl 0, α.ha⟩
  rwa [α.map_zero] at h_left

/-- The inverse of a class K function is strictly increasing on `[0, b)`: applying the
strictly increasing `α` to `α⁻¹ y₁, α⁻¹ y₂` gives back `y₁ < y₂`. -/
lemma ClassK.invFun_strictMonoOn {a b : ℝ} (α : ClassK a b) :
    StrictMonoOn α.invFun (Set.Ico 0 b) := by
  intro y₁ hy₁ y₂ hy₂ hy_lt
  rw [← α.strict_mono.lt_iff_lt (α.inv_maps_to hy₁) (α.inv_maps_to hy₂),
    α.right_inv hy₁, α.right_inv hy₂]
  exact hy_lt

/-- The inverse of a class K function `[0,a) → [0,b)` is class K on `[0,b) → [0,a)`. 

Reference: Khalil, *Nonlinear Systems* (3rd ed.), Lemma 4.2, first bullet. Khalil's domain
`[0, α(a))` is the codomain bound `b` carried by the type. -/
@[simps, blueprint "lem:classK-symm"
  (title := "Inverse of a class $\\mathcal{K}$ function")
  (statement := /-- Class $\mathcal{K}$ is closed under inversion. The inverse
  of a class K function is also class K.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), Lemma 4.2, first bullet.  Khalil's domain
    $[0, \alpha(a))$ is the codomain bound $b$ carried by the type.
  -/)]
def ClassK.symm {a b : ℝ} (α : ClassK a b) : ClassK b a where
  ha          := α.hb
  hb          := α.ha
  toFun       := α.invFun
  invFun      := α.toFun
  maps_to     := α.inv_maps_to
  inv_maps_to := α.maps_to
  left_inv    := α.right_inv
  right_inv   := α.left_inv
  map_zero    := α.invFun_zero
  strict_mono := α.invFun_strictMonoOn
  -- `α⁻¹` is strictly increasing and maps `[0, b)` onto `[0, a)` (it is a left inverse of `α`).
  continuous  := continuousOn_of_strictMonoOn_of_surjOn α.invFun_strictMonoOn α.inv_maps_to
    (α.left_inv.surjOn α.maps_to)

/-- Composition of two class K functions is class K
    (the composed inverse is the reverse composition of inverses). 
    
    Reference: Khalil, *Nonlinear Systems* (3rd ed.), Lemma 4.2, third bullet. -/
@[simps +simpRhs, blueprint "lem:classK-comp"
  (title := "Composition of class $\\mathcal{K}$ functions")
  (statement := /-- Class $\mathcal{K}$ is closed under composition: if $\alpha$ is class
    $\mathcal{K}$ on $[0, a) \to [0, b)$ and $\beta$ is class $\mathcal{K}$ on
    $[0, b) \to [0, c)$, then $\beta \circ \alpha$ is class $\mathcal{K}$ on
    $[0, a) \to [0, c)$.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), Lemma 4.2, third bullet.
  -/)]
def ClassK.comp {a b c : ℝ} (β : ClassK b c) (α : ClassK a b) : ClassK a c where
  ha          := α.ha
  hb          := β.hb
  toFun       := β.toFun ∘ α.toFun
  invFun      := α.invFun ∘ β.invFun
  map_zero    := by change β.toFun (α.toFun 0) = 0; rw [α.map_zero, β.map_zero]
  continuous  := β.continuous.comp α.continuous α.maps_to
  strict_mono := by
    intro x hx y hy hxy
    exact β.strict_mono (α.maps_to hx) (α.maps_to hy) (α.strict_mono hx hy hxy)
  maps_to     := β.maps_to.comp α.maps_to
  inv_maps_to := α.inv_maps_to.comp β.inv_maps_to
  left_inv := by
    intro x hx
    change α.invFun (β.invFun (β.toFun (α.toFun x))) = x
    rw [β.left_inv (α.maps_to hx)]; exact α.left_inv hx
  right_inv := by
    intro y hy
    change β.toFun (α.toFun (α.invFun (β.invFun y))) = y
    rw [α.right_inv (β.inv_maps_to hy)]; exact β.right_inv hy

/-! ### Lipschitz minorants -/

/-- Every class K function `α` on `[0, a)` has a class K minorant `β ≤ α` (onto some `[0, b')`)
that is Lipschitz on all of `ℝ`, and hence satisfies a linear bound `β(x) ≤ L x`.

The range `b'` cannot in general be taken equal to `b`: `α(x) = 1 - √(1 - x)` on `[0, 1)`
approaches `1` more slowly than any Lipschitz function can. -/
@[blueprint "lem:exists-classK-minorant-lipschitz"
  (title := "Lipschitz class $\\mathcal{K}$ minorant") (latexEnv := "lemma")
  (statement := /-- Let $\alpha$ be a class $\mathcal{K}$ function on $[0, a)$.  Then there are
    $b' > 0$, $L > 0$ and a class $\mathcal{K}$ function $\beta : [0, a) \to [0, b')$ with
    $\beta(x) \le \alpha(x)$ for $x \in [0, a)$, $\beta(x) \le L x$ for $x \ge 0$, and
    $\beta$ $L$-Lipschitz on all of $\mathbb{R}$.

    The range of $\beta$ cannot in general be the range $[0, b)$ of $\alpha$:
    $\alpha(x) = 1 - \sqrt{1 - x}$ on $[0, 1)$ approaches $1$ more slowly than any
    Lipschitz function can. -/)
  (proof := /-- Extend $\alpha$ to a nondecreasing $g : \mathbb{R} \to [0, b]$ by $0$ on the
    left and $b$ from $a$ on, and set $\beta(x) = a^{-1} \int_0^x g$, so $b' = \beta(a)$.
    Since $0 \le g \le b$, $\beta$ is $(b/a)$-Lipschitz, and with $\beta(0) = 0$ this gives
    $\beta(x) \le (b/a)\,x$.  Since $g > 0$ on $(0, \infty)$, $\beta$ is strictly increasing,
    hence class $\mathcal{K}$ by \cref{lem:classK-of-strictMono}.  Finally $g$ is
    nondecreasing, so for $x \in [0, a)$,
    $\int_0^x g \le x\,\alpha(x) \le a\,\alpha(x)$, i.e.\ $\beta(x) \le \alpha(x)$. -/)]
theorem exists_classK_minorant_lipschitz {a b : ℝ} (α : ClassK a b) :
    ∃ (b' L : ℝ) (β : ClassK a b') (hL : 0 < L),
      (∀ x ∈ Ico 0 a, β.toFun x ≤ α.toFun x) ∧
      (∀ x ≥ 0, β.toFun x ≤ L * x) ∧
      LipschitzWith ⟨L, hL.le⟩ β.toFun := by
  /- We take `β x = a⁻¹ ∫₀ˣ g`, where `g` is `α` on `[0, a)`, `0` to the left and `b` to the
     right.  Since `0 ≤ g ≤ b`, `β` is `(b / a)`-Lipschitz; since `g` is nondecreasing,
     `∫₀ˣ g ≤ x α(x) ≤ a α(x)`, so `β ≤ α`; and since `g > 0` on `(0, ∞)`, `β` is strictly
     increasing. -/
  -- Step 1. Extend `α` to a monotone function `g` on all of `ℝ`, with values in `[0, b]`.
  set g : ℝ → ℝ := fun t => if t < a then α.toFun (max t 0) else b
  have hα_mem : ∀ t < a, max t 0 ∈ Ico 0 a := fun t ht =>
    ⟨le_max_right t 0, max_lt ht α.ha⟩
  have hg_eq : ∀ x ∈ Ico 0 a, g x = α.toFun x := fun x hx => by
    simp [g, hx.2, max_eq_left hx.1]
  have hg_mono : Monotone g := by
    intro x y hxy
    simp only [g]
    split_ifs with hx hy hy
    · exact α.strict_mono.monotoneOn (hα_mem x hx) (hα_mem y hy) (max_le_max hxy le_rfl)
    · exact (α.maps_to (hα_mem x hx)).2.le
    · exact absurd (hxy.trans_lt hy) hx
    · exact le_rfl
  have hg_bounds : ∀ t, 0 ≤ g t ∧ g t ≤ b := by
    intro t
    simp only [g]
    split_ifs with ht
    · exact ⟨(α.maps_to (hα_mem t ht)).1, (α.maps_to (hα_mem t ht)).2.le⟩
    · exact ⟨α.hb.le, le_rfl⟩
  have hg_pos : ∀ t > 0, 0 < g t := by
    intro t ht
    simp only [g]
    split_ifs with hta
    · rw [max_eq_left ht.le, ← α.map_zero]
      exact α.strict_mono ⟨le_rfl, α.ha⟩ ⟨ht.le, hta⟩ ht
    · exact α.hb
  have hg_int : ∀ x y, IntervalIntegrable g volume x y := fun _ _ =>
    hg_mono.intervalIntegrable
  -- Step 2. The normalised primitive `f x = a⁻¹ ∫₀ˣ g`.
  set f : ℝ → ℝ := fun x => a⁻¹ * ∫ t in (0 : ℝ)..x, g t
  have hf_zero : f 0 = 0 := by simp [f]
  have hf_sub : ∀ x y, f x - f y = a⁻¹ * ∫ t in y..x, g t := fun x y => by
    simp only [f]
    rw [← mul_sub, intervalIntegral.integral_interval_sub_left (hg_int 0 x) (hg_int 0 y)]
  -- Lipschitz with constant `b / a`, because `0 ≤ g ≤ b`.
  have hL : 0 < a⁻¹ * b := mul_pos (inv_pos.mpr α.ha) α.hb
  have hf_lip : LipschitzWith ⟨a⁻¹ * b, hL.le⟩ f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x)
      fun t _ => (by rw [Real.norm_of_nonneg (hg_bounds t).1]; exact (hg_bounds t).2 :
        ‖g t‖ ≤ b)
    rw [Real.dist_eq, Real.dist_eq, hf_sub, abs_mul, abs_of_pos (inv_pos.mpr α.ha)]
    change a⁻¹ * _ ≤ a⁻¹ * b * _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa using h) (inv_pos.mpr α.ha).le
  -- Strictly increasing: `f y - f x = a⁻¹ ∫ₓʸ g`, and `g > 0` on `(x, y)`.
  have hf_mono : StrictMonoOn f (Icc 0 a) := by
    intro x hx y _ hxy
    have h_pos : 0 < ∫ t in x..y, g t :=
      intervalIntegral.intervalIntegral_pos_of_pos_on (hg_int x y)
        (fun t ht => hg_pos t (hx.1.trans_lt ht.1)) hxy
    have := hf_sub y x
    have : 0 < f y - f x := by rw [this]; exact mul_pos (inv_pos.mpr α.ha) h_pos
    linarith
  -- Below `α`: `∫₀ˣ g ≤ ∫₀ˣ g(x) = x α(x) ≤ a α(x)`, because `g` is nondecreasing.
  have hf_le : ∀ x ∈ Ico 0 a, f x ≤ α.toFun x := fun x hx => by
    have h_int : ∫ t in (0 : ℝ)..x, g t ≤ x * α.toFun x := by
      have h := intervalIntegral.integral_mono_on hx.1 (hg_int 0 x)
        intervalIntegrable_const fun t ht => hg_mono ht.2
      simpa [hg_eq x hx] using h
    have h_nonneg : 0 ≤ α.toFun x := (α.maps_to hx).1
    simp only [f]
    rw [inv_mul_le_iff₀ α.ha]
    exact h_int.trans (mul_le_mul_of_nonneg_right hx.2.le h_nonneg)
  -- Step 3. Package `f` as a class `K` function onto `[0, f a)`.
  have hb' : 0 < f a :=
    hf_zero ▸ hf_mono (left_mem_Icc.mpr α.ha.le) (right_mem_Icc.mpr α.ha.le) α.ha
  refine ⟨f a, a⁻¹ * b, ClassK.ofStrictMono α.ha hb' f hf_zero rfl
    hf_lip.continuous.continuousOn hf_mono, hL, hf_le, fun x hx => ?_, hf_lip⟩
  -- the linear bound is the Lipschitz bound against `f 0 = 0`
  have h := hf_lip.dist_le_mul x 0
  rw [Real.dist_eq, Real.dist_eq, hf_zero, sub_zero, sub_zero, abs_of_nonneg hx] at h
  exact (le_abs_self _).trans h


/-! ### Bookkeeping lemmas -/

/-- `ClassK.restrictTo` does not change the function: the cast along `α(c) = e` only retypes
the bound on the range. -/
@[simp]
theorem ClassK.restrictTo_toFun {a b : ℝ} (α : ClassK a b) {c e : ℝ} (hc_pos : 0 < c)
    (hc_lt : c < a) (h_eq : α.toFun c = e) (x : ℝ) :
    (α.restrictTo hc_pos hc_lt h_eq).toFun x = α.toFun x := by
  -- `e` is a variable, so `cases` can substitute it away and remove the cast.
  cases h_eq
  rfl

/-- A class `K` function maps `[0, c)` into `[0, α(c))`, written here with `α(c) = d`. -/
theorem ClassK.toFun_mem_Ico {a b c d : ℝ} (α : ClassK a b) (hc_lt : c < a)
    (h_eq : α.toFun c = d) {ρ : ℝ} (hρ : ρ ∈ Set.Ico 0 c) :
    α.toFun ρ ∈ Set.Ico 0 d := by
  have hρ_in : ρ ∈ Set.Ico 0 a := ⟨hρ.1, hρ.2.trans hc_lt⟩
  have hc_in : c ∈ Set.Ico 0 a := ⟨hρ.1.trans hρ.2.le, hc_lt⟩
  exact ⟨(α.maps_to hρ_in).1, h_eq ▸ α.strict_mono hρ_in hc_in hρ.2⟩

/-- **The inverse is an order adjoint**: `x ≤ α⁻¹(y) ↔ α(x) ≤ y`.  Applying `α⁻¹` to both sides
of an inequality. -/
@[blueprint "lem:classK-le-invFun-iff"
  (title := "Applying the inverse of a class $\\mathcal{K}$ function")
  (latexEnv := "lemma")
  (statement := /-- If $\alpha$ is class $\mathcal{K}$ on $[0, a) \to [0, b)$, $x \in [0, a)$
    and $y \in [0, b)$, then $x \le \alpha^{-1}(y)$ if and only if $\alpha(x) \le y$. -/)]
theorem ClassK.le_invFun_iff {a b : ℝ} (α : ClassK a b) {x y : ℝ} (hx : x ∈ Set.Ico 0 a)
    (hy : y ∈ Set.Ico 0 b) : x ≤ α.invFun y ↔ α.toFun x ≤ y := by
  rw [← α.mono_iff hx (α.inv_maps_to hy), α.right_inv hy]

/-- `α⁻¹(y) ≤ x ↔ y ≤ α(x)`: the other half of `ClassK.le_invFun_iff`. -/
theorem ClassK.invFun_le_iff {a b : ℝ} (α : ClassK a b) {x y : ℝ} (hx : x ∈ Set.Ico 0 a)
    (hy : y ∈ Set.Ico 0 b) : α.invFun y ≤ x ↔ y ≤ α.toFun x := by
  rw [← α.mono_iff (α.inv_maps_to hy) hx, α.right_inv hy]

/-- The inverse of a class `K` function commutes with `max`. -/
theorem ClassK.invFun_max {a b : ℝ} (α : ClassK a b) {y z : ℝ} (hy : y ∈ Set.Ico 0 b)
    (hz : z ∈ Set.Ico 0 b) : α.invFun (max y z) = max (α.invFun y) (α.invFun z) :=
  α.symm.strict_mono.monotoneOn.map_max hy hz

/-- **A value sandwiched between two class `K` functions is in range**: if
`α₁(ρ) ≤ v ≤ α₂(ρ)` then `v ∈ [0, b₂)`. -/
theorem ClassK.mem_Ico_of_sandwich {r b₁ b₂ : ℝ} (α₁ : ClassK r b₁) (α₂ : ClassK r b₂)
    {ρ v : ℝ} (hρ : ρ ∈ Set.Ico 0 r) (h₁ : α₁.toFun ρ ≤ v) (h₂ : v ≤ α₂.toFun ρ) :
    v ∈ Set.Ico 0 b₂ :=
  ⟨(α₁.maps_to hρ).1.trans h₁, h₂.trans_lt (α₂.maps_to hρ).2⟩

/-- **Khalil's composite `α₃ ∘ α₂⁻¹`** on `[0, α₂(c))`, with values in `[0, α₃(c))`: the rate
function of the comparison argument in Khalil's Theorems 4.9 and 4.18. -/
@[blueprint "def:classK-compSymm"
  (title := "The composite $\\alpha_3 \\circ \\alpha_2^{-1}$")
  (statement := /-- If $\alpha_2, \alpha_3$ are class $\mathcal{K}$ on $[0, r)$ and
    $0 < c < r$, then $\alpha_3 \circ \alpha_2^{-1}$ is class $\mathcal{K}$ on
    $[0, \alpha_2(c)) \to [0, \alpha_3(c))$.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), proofs of Theorems 4.9 and 4.18. -/)]
noncomputable def ClassK.compSymm {r b₂ b₃ : ℝ} (α₃ : ClassK r b₃) (α₂ : ClassK r b₂) {c : ℝ}
    (hc_pos : 0 < c) (hcr : c < r) : ClassK (α₂.toFun c) (α₃.toFun c) :=
  have hinv : α₂.symm.toFun (α₂.toFun c) = c := α₂.left_inv ⟨hc_pos.le, hcr⟩
  (α₃.restrictTo (c := α₂.symm.toFun (α₂.toFun c))
    (by rw [hinv]; exact hc_pos) (by rw [hinv]; exact hcr) (congrArg α₃.toFun hinv)).comp
    (α₂.symm.restrict ((α₂.pos_iff ⟨hc_pos.le, hcr⟩).mpr hc_pos)
      (α₂.maps_to ⟨hc_pos.le, hcr⟩).2)

@[simp] theorem ClassK.compSymm_toFun {r b₂ b₃ : ℝ} (α₃ : ClassK r b₃) (α₂ : ClassK r b₂)
    {c : ℝ} (hc_pos : 0 < c) (hcr : c < r) (y : ℝ) :
    (α₃.compSymm α₂ hc_pos hcr).toFun y = α₃.toFun (α₂.invFun y) := by
  simp [ClassK.compSymm]

/-- If `v ≤ α₂(ρ)` then `α₃(α₂⁻¹(v)) ≤ α₃(ρ)`, since both `α₂⁻¹` and `α₃` are increasing. -/
theorem ClassK.toFun_invFun_le {r b₂ b₃ : ℝ} (α₂ : ClassK r b₂) (α₃ : ClassK r b₃)
    {ρ v : ℝ} (hρ : ρ ∈ Set.Ico 0 r) (hv : v ∈ Set.Ico 0 b₂) (hv_le : v ≤ α₂.toFun ρ) :
    α₃.toFun (α₂.invFun v) ≤ α₃.toFun ρ :=
  α₃.strict_mono.monotoneOn (α₂.inv_maps_to hv) hρ ((α₂.invFun_le_iff hρ hv).mpr hv_le)
