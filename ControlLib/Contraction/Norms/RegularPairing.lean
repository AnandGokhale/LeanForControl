/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Contraction.Norms.Defs
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import ControlLib.Analysis.Norm
public import ControlLib.Analysis.DiniDeriv
public import Architect

/-!
# `Contraction.Norms.RegularPairing` — the algebra of regular pairings, and constructions

Facts that follow from the axioms of a regular pairing alone, the two regular pairings every
space of interest carries, the one-sided Lipschitz constant for the pairing of the norm, and the
pairing read along a linear isometry.

* `abs_le_norm_mul_norm`, `abs_sub_le`, `continuous_left` — the two-sided Cauchy–Schwarz
  inequality, Lipschitz continuity in the first argument, and the continuity it gives.
* `add_smul_self` — partial linearity, `⟦x + a y; y⟧ = ⟦x; y⟧ + a ‖y‖²` for every real `a`.
* `RegularPairing.ofInner` — the inner product of an inner product space.
* `RegularPairing.ofNorm` — the regular pairing of the norm, on every normed space: the right
  derivative of the norm, `⟦x; y⟧ = ‖y‖ · d⁺/dh ‖y + h x‖ |_{h = 0}`.
* `oneSidedLipschitz` (notation `osL F on C`) — the one-sided Lipschitz constant for `ofNorm`,
  `(ofNorm E).oneSidedLipschitz C F`; `VectorNorm.oneSidedLipschitz` — the same for a map of a real
  vector space in a norm `N`; `RegularPairing.oneSidedLipschitzVec` — for a map of `ℝⁿ` and a
  regular pairing `p` of `ℝⁿ` carrying `N`, `p.oneSidedLipschitzVec C F`.
* `RegularPairing.comap` — a regular pairing read through a linear isometry `e`,
  `⟦x; y⟧ = ⟦e x; e y⟧`; with the isometries of the norm API (`WithVectorNorm`), it carries a
  pairing of one space to the space carrying an isometric norm.
* `RegularPairing.Core` — a regular pairing on a real vector space without a norm (positive
  definite, two-sided Cauchy–Schwarz); it induces the norm `x ↦ ⟦x; x⟧^{1/2}`
  (`Core.toVectorNorm`), for which it is a `RegularPairing` (`Core.toRegularPairing`).

References: A. V. Proskurnikov and F. Bullo, *Regular Pairings for Nonquadratic Lyapunov
Functions and Contraction Analysis*, SIAM J. Control Optim. 64(1):496–521 (2026),
doi:10.1137/24M1689685, Lemma 2.6, Definitions 2.3 and 3.3, Theorem 3.5 and Corollary 3.9.
-/

@[expose] public section

open Set Filter Topology
open scoped RealInnerProductSpace LogNorm

namespace RegularPairing

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : RegularPairing E)

@[simp] lemma zero_left (y : E) : ⟦0; y⟧_p = 0 := by
  simpa using p.smul_left 0 le_rfl 0 y

@[simp] lemma zero_right (x : E) : ⟦x; 0⟧_p = 0 := by
  simpa using p.smul_right 0 le_rfl x 0

/-- **The two-sided Cauchy–Schwarz inequality** `|⟦x; y⟧| ≤ ‖x‖ ‖y‖`: the lower bound follows from
subadditivity, `0 = ⟦0; y⟧ ≤ ⟦x; y⟧ + ⟦-x; y⟧`. -/
@[blueprint "lem:regularPairing-abs-le-norm-mul-norm"
  (title := "Cauchy--Schwarz inequality for a regular pairing")
  (latexEnv := "lemma")
  (statement := /-- For a regular pairing (\cref{def:regularPairing}),
    $|\pair{x}{y}| \le \|x\| \, \|y\|$ for all $x, y$. -/)
  (proof := /-- The upper bound is an axiom.  For the lower bound,
    $0 = \pair{0}{y} \le \pair{x}{y} + \pair{-x}{y} \le \pair{x}{y} + \|x\| \, \|y\|$. -/)]
lemma abs_le_norm_mul_norm (x y : E) : |⟦x; y⟧_p| ≤ ‖x‖ * ‖y‖ := by
  have h := p.add_left_le x (-x) y
  rw [add_neg_cancel, zero_left] at h
  have h' := p.le_norm_mul_norm (-x) y
  rw [norm_neg] at h'
  exact abs_le.2 ⟨by linarith, p.le_norm_mul_norm x y⟩

/-- **A regular pairing is Lipschitz in its first argument**, with constant `‖y‖`. -/
@[blueprint "lem:regularPairing-abs-sub-le"
  (title := "Lipschitz continuity in the first argument")
  (latexEnv := "lemma")
  (statement := /-- For a regular pairing (\cref{def:regularPairing}),
    $|\pair{x_1}{y} - \pair{x_2}{y}| \le \|x_1 - x_2\| \, \|y\|$ for all $x_1, x_2, y$.

    Reference: Proskurnikov and Bullo, SIAM J. Control Optim. (2026), Lemma 2.6. -/)
  (proof := /-- By subadditivity and Cauchy--Schwarz,
    $\pair{x_1}{y} \le \pair{x_1 - x_2}{y} + \pair{x_2}{y} \le \|x_1 - x_2\| \|y\|
    + \pair{x_2}{y}$; exchange $x_1$ and $x_2$. -/)]
lemma abs_sub_le (x₁ x₂ y : E) : |⟦x₁; y⟧_p - ⟦x₂; y⟧_p| ≤ ‖x₁ - x₂‖ * ‖y‖ := by
  have h₁ := p.add_left_le (x₁ - x₂) x₂ y
  have h₂ := p.add_left_le (x₂ - x₁) x₁ y
  rw [sub_add_cancel] at h₁ h₂
  have h₃ := p.le_norm_mul_norm (x₁ - x₂) y
  have h₄ := p.le_norm_mul_norm (x₂ - x₁) y
  rw [norm_sub_rev] at h₄
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- **A regular pairing is continuous in its first argument**: `x ↦ ⟦x; y⟧` is Lipschitz with
constant `‖y‖`. -/
@[blueprint "lem:regularPairing-continuous-left"
  (title := "Continuity in the first argument")
  (latexEnv := "lemma")
  (statement := /-- For a regular pairing (\cref{def:regularPairing}) and every $y$, the map
    $x \mapsto \pair{x}{y}$ is continuous. -/)
  (proof := /-- The map is Lipschitz with constant $\|y\|$
    (\cref{lem:regularPairing-abs-sub-le}). -/)]
lemma continuous_left (y : E) : Continuous fun x => ⟦x; y⟧_p :=
  (LipschitzWith.of_dist_le' (K := ‖y‖) fun x₁ x₂ => by
    rw [Real.dist_eq, dist_eq_norm, mul_comm]
    exact p.abs_sub_le x₁ x₂ y).continuous

attribute [fun_prop] continuous_left

/-- `⟦a y; y⟧ = a ‖y‖²` for every real `a`: for `a ≥ 0` by homogeneity, for `a < 0` by the
straight-angle property. -/
lemma smul_self (a : ℝ) (y : E) : ⟦a • y; y⟧_p = a * ‖y‖ ^ 2 := by
  rcases le_total 0 a with ha | ha
  · rw [p.smul_left a ha, p.self]
  · have h : a • y = (-a) • -y := by rw [smul_neg, neg_smul, _root_.neg_neg]
    rw [h, p.smul_left (-a) (by linarith), p.neg_self]
    ring

/-- **Partial linearity**: `⟦x + a y; y⟧ = ⟦x; y⟧ + a ‖y‖²` for every real `a`. -/
@[blueprint "lem:regularPairing-add-smul-self"
  (title := "Partial linearity of a regular pairing")
  (latexEnv := "lemma")
  (statement := /-- For a regular pairing (\cref{def:regularPairing}),
    $\pair{x + a y}{y} = \pair{x}{y} + a \|y\|^2$ for all $x, y$ and every $a \in \mathbb{R}$.

    Reference: Proskurnikov and Bullo, SIAM J. Control Optim. (2026), Definition 3.3 and
    Theorem 3.5, (i) $\Rightarrow$ (ii). -/)
  (proof := /-- The straight-angle property gives $\pair{a y}{y} = a \|y\|^2$ for every real $a$.
    Subadditivity gives $\pair{x + a y}{y} \le \pair{x}{y} + a\|y\|^2$, and, applied to
    $x = (x + a y) + (-a) y$, the reverse inequality. -/)]
lemma add_smul_self (x y : E) (a : ℝ) : ⟦x + a • y; y⟧_p = ⟦x; y⟧_p + a * ‖y‖ ^ 2 := by
  have h₁ := p.add_left_le x (a • y) y
  have h₂ := p.add_left_le (x + a • y) ((-a) • y) y
  rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero] at h₂
  rw [p.smul_self] at h₁ h₂
  linarith

end Algebra

/-! ### The inner product -/

section Inner

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The inner product is a regular pairing**, `⟦x; y⟧ = ⟪x, y⟫`. -/
@[blueprint "def:regularPairing-ofInner"
  (title := "The inner product as a regular pairing")
  (statement := /-- On a real inner product space, $\pair{x}{y} = \langle x, y \rangle$ is a
    regular pairing (\cref{def:regularPairing}). -/)]
noncomputable def ofInner : RegularPairing E where
  toFun x y := ⟪x, y⟫
  add_left_le x₁ x₂ y := (inner_add_left x₁ x₂ y).le
  smul_left a _ x y := real_inner_smul_left x y a
  smul_right a _ x y := real_inner_smul_right x y a
  neg_neg x y := inner_neg_neg x y
  self x := real_inner_self_eq_norm_sq x
  le_norm_mul_norm x y := real_inner_le_norm x y
  neg_self x := by rw [inner_neg_left, real_inner_self_eq_norm_sq]

@[simp] lemma ofInner_apply (x y : E) : ofInner E x y = ⟪x, y⟫ := rfl

end Inner

/-! ### The regular pairing of the norm -/

section Norm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `∂⁺‖y‖[x]`: the right derivative of the norm at `y` in the direction `x`. -/
local notation "∂⁺‖" y "‖[" x "]" => derivWithin (fun h : ℝ => ‖y + h • x‖) (Ioi 0) 0

/-- The chain rule for `h ↦ a h`: `h ↦ ‖y + (a h) x‖` has right derivative `a ∂⁺‖y‖[x]`. -/
lemma hasDerivWithinAt_norm_add_mul_smul {a : ℝ} (ha : 0 < a) (x y : E) :
    HasDerivWithinAt (fun h : ℝ => ‖y + (a * h) • x‖) (a * ∂⁺‖y‖[x]) (Ioi 0) 0 := by
  have := HasDerivWithinAt.scomp (g₁ := fun h : ℝ => ‖y + h • x‖) 0
    (by simp only [mul_zero]; exact hasDerivWithinAt_norm_add_smul x y)
    ((hasDerivAt_id' 0).const_mul a).hasDerivWithinAt
    (show MapsTo (a * ·) (Ioi 0) (Ioi 0) from fun _ hh => mul_pos ha hh)
  simp only [Function.comp_def, mul_one, smul_eq_mul] at this
  exact this

/-- **The regular pairing of the norm**, on every normed space: its right derivative,
`⟦x; y⟧ = ‖y‖ · d⁺/dh ‖y + h x‖ |_{h = 0}`, the upper James–Miličić–Tapia pairing. -/
@[blueprint "def:regularPairing-ofNorm"
  (title := "The regular pairing of a norm")
  (statement := /-- On a real normed space,
    \[ \pair{x}{y} = \|y\| \lim_{h \to 0^+} \frac{\|y + h x\| - \|y\|}{h} \]
    is a regular pairing (\cref{def:regularPairing}); the limit exists because
    $h \mapsto \|y + h x\|$ is convex.

    Reference: Proskurnikov and Bullo, SIAM J. Control Optim. (2026), Definition 2.3 and
    Corollary 3.9. -/)
  (proof := /-- Each axiom is a property of the right derivative of $h \mapsto \|y + h x\|$,
    obtained by comparing that function with one whose derivative is known.
    Subadditivity: $y + h(x_1 + x_2)$ is the midpoint of $y + 2h x_1$ and $y + 2h x_2$.
    Cauchy--Schwarz: $\|y + h x\| \le \|y\| + h \|x\|$.  Compatibility with the norm and the
    straight-angle property: $\|x \pm h x\| = (1 \pm h)\|x\|$ for $0 \le h < 1$. -/)]
noncomputable def ofNorm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    RegularPairing E where
  toFun := normPairing
  add_left_le x₁ x₂ y := by
    unfold normPairing
    -- `y + h (x₁ + x₂)` is the midpoint of `y + 2h x₁` and `y + 2h x₂`
    have hle := (hasDerivWithinAt_norm_add_smul (x₁ + x₂) y).le_of_le_of_eq
      (((hasDerivWithinAt_norm_add_mul_smul two_pos x₁ y).div_const 2).add
        ((hasDerivWithinAt_norm_add_mul_smul two_pos x₂ y).div_const 2)) (by simp)
      (Eventually.of_forall fun h => by
        simp only [Pi.add_apply]
        rw [show y + h • (x₁ + x₂) = (1 / 2 : ℝ) • (y + (2 * h) • x₁) +
          (1 / 2 : ℝ) • (y + (2 * h) • x₂) by module]
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
        ring)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hle.trans_eq (by ring)) (norm_nonneg y)
  smul_left a ha x y := by
    unfold normPairing
    rcases ha.eq_or_lt with rfl | ha
    · simp
    -- `‖y + h (a x)‖ = ‖y + (a h) x‖`
    rw [((hasDerivWithinAt_norm_add_mul_smul ha x y).congr (fun h _ => by
      rw [smul_smul, mul_comm]) (by simp)).derivWithin (uniqueDiffWithinAt_Ioi 0)]
    ring
  smul_right a ha x y := by
    unfold normPairing
    rcases ha.eq_or_lt with rfl | ha
    · simp
    -- `‖a y + h x‖ = a ‖y + (a⁻¹ h) x‖`
    have hscale (h : ℝ) : ‖a • y + h • x‖ = a * ‖y + (a⁻¹ * h) • x‖ := by
      rw [show a • y + h • x = a • (y + (a⁻¹ * h) • x) by
        rw [smul_add, smul_smul, mul_inv_cancel_left₀ ha.ne'], norm_smul,
        Real.norm_of_nonneg ha.le]
    rw [(((hasDerivWithinAt_norm_add_mul_smul (inv_pos.2 ha) x y).const_mul a).congr
      (fun h _ => hscale h) (hscale 0)).derivWithin (uniqueDiffWithinAt_Ioi 0), norm_smul,
      Real.norm_of_nonneg ha.le]
    field_simp
  neg_neg x y := by simp only [normPairing, smul_neg, ← neg_add, norm_neg]
  self x := by
    unfold normPairing
    -- along the ray through `x`, `‖x + h x‖ = (1 + h) ‖x‖`
    have hray : HasDerivWithinAt (fun h : ℝ => ‖x + h • x‖) ‖x‖ (Ioi 0) 0 := by
      refine ((((hasDerivAt_id' (0 : ℝ)).const_add 1).mul_const ‖x‖).hasDerivWithinAt
        |>.congr_of_eventuallyEq ?_ (by simp)).congr_deriv (one_mul _)
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      rw [show x + h • x = (1 + h) • x by module, norm_smul, Real.norm_of_nonneg (by linarith)]
    rw [hray.derivWithin (uniqueDiffWithinAt_Ioi 0), sq]
  le_norm_mul_norm x y := by
    unfold normPairing
    -- `‖y + h x‖ ≤ ‖y‖ + h ‖x‖`
    have hle := (hasDerivWithinAt_norm_add_smul x y).le_of_le_of_eq
      (((hasDerivAt_id' (0 : ℝ)).mul_const ‖x‖).const_add ‖y‖).hasDerivWithinAt (by simp)
      (eventually_mem_nhdsWithin.mono fun h (hh : 0 < h) => by
        simpa [norm_smul, abs_of_pos hh] using norm_add_le y (h • x))
    rw [mul_comm ‖x‖]
    exact mul_le_mul_of_nonneg_left (hle.trans_eq (one_mul _)) (norm_nonneg y)
  neg_self x := by
    unfold normPairing
    -- the straight angle: `‖x - h x‖ = (1 - h) ‖x‖` for `0 < h < 1`
    have hray : HasDerivWithinAt (fun h : ℝ => ‖x + h • -x‖) (-‖x‖) (Ioi 0) 0 := by
      refine ((((hasDerivAt_id' (0 : ℝ)).const_sub 1).mul_const ‖x‖).hasDerivWithinAt
        |>.congr_of_eventuallyEq ?_ (by simp)).congr_deriv (by ring)
      filter_upwards [Ioo_mem_nhdsGT one_pos] with h hh
      rw [show x + h • -x = (1 - h) • x by module, norm_smul,
        Real.norm_of_nonneg (by linarith [hh.2])]
    rw [hray.derivWithin (uniqueDiffWithinAt_Ioi 0)]
    ring

lemma ofNorm_apply (x y : E) :
    ofNorm E x y = ‖y‖ * derivWithin (fun h : ℝ => ‖y + h • x‖) (Ioi 0) 0 := rfl

/-- `ofNorm` is the function `normPairing`, with its axioms proved. -/
@[simp] lemma ofNorm_eq_normPairing (x y : E) : ofNorm E x y = normPairing x y := rfl

end Norm

end RegularPairing

/-! ### The one-sided Lipschitz constant for the pairing of the norm -/

section OneSidedLipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The one-sided Lipschitz constant** of `F` on `C`,
`osL(F) = sup_{x ≠ y ∈ C} ⟦F x - F y; x - y⟧ / ‖x - y‖²`: the one-sided Lipschitz constant for a
regular pairing, `RegularPairing.oneSidedLipschitz`, taken for the pairing of the norm,
`RegularPairing.ofNorm`.  It extends the log norm from linear to nonlinear maps; it can be
negative, and it is `+∞` when the quotients are unbounded (`F x = x³`), so it takes values in
`EReal`.  It is defined on every set: on a set with fewer than two points the supremum is empty
and `osL = ⊥`.  Theorems that need two points assume `C.Nontrivial`. -/
@[blueprint "def:oneSidedLipschitz"
  (title := "One-sided Lipschitz constant")
  (statement := /-- On a real normed space $E$, the \emph{one-sided Lipschitz constant} of a map
    $F : E \to E$ on $C \subseteq E$ is the one-sided Lipschitz constant for a regular pairing
    (\cref{ctds:eq:osLip}) taken for the regular pairing of the norm
    (\cref{def:regularPairing-ofNorm}):
    \[ \operatorname{osL}(F) = \sup_{x \ne y \in C} \frac{\pair{F(x) - F(y)}{x - y}}{\|x - y\|^2}
      \in \mathbb{R} \cup \{\pm\infty\}, \]
    which is $-\infty$ when $C$ has fewer than two points.  For a linear map it is the log norm
    (\cref{def:logNorm}). -/)]
noncomputable def oneSidedLipschitz (C : Set E) (F : E → E) : EReal :=
  (RegularPairing.ofNorm E).oneSidedLipschitz C F

end OneSidedLipschitz

namespace VectorNorm

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **The one-sided Lipschitz constant** on `C` of a map `F` of a real vector space `V`, in the
norm `N`: the one-sided Lipschitz constant of `F` read on `V` carrying `N`. -/
@[blueprint "def:vectorNorm-oneSidedLipschitz"
  (title := "One-sided Lipschitz constant in a norm")
  (statement := /-- The one-sided Lipschitz constant (\cref{def:oneSidedLipschitz}) of
    $F : V \to V$ on $C$, for a real vector space $V$ and a norm $N$ on $V$, read on $V$ carrying
    $N$ (\cref{def:withVectorNorm}). -/)]
noncomputable def oneSidedLipschitz (N : VectorNorm ℝ V) (C : Set V) (F : V → V) : EReal :=
  _root_.oneSidedLipschitz (WithVectorNorm.equiv N '' C)
    fun x => WithVectorNorm.equiv N (F x.vec)

/-- **The one-sided Lipschitz constant in a norm, on the whole space**: `osL` of `F` on `V` in the
norm `N` is `osL` on the whole of `V` carrying `N` of `F` read there. -/
@[blueprint "lem:vectorNorm-oneSidedLipschitz-univ"
  (title := "One-sided Lipschitz constant in a norm, on the whole space")
  (latexEnv := "lemma")
  (statement := /-- For a norm $N$ on a real vector space $V$ and $F : V \to V$, the one-sided
    Lipschitz constant of $F$ on $V$ in the norm $N$ (\cref{def:vectorNorm-oneSidedLipschitz}) is
    the one-sided Lipschitz constant (\cref{def:oneSidedLipschitz}) on the whole of $V$ carrying
    $N$ (\cref{def:withVectorNorm}) of $z \mapsto F(z)$. -/)
  (proof := /-- The identity of $V$ onto $V$ carrying $N$ is onto. -/)]
theorem oneSidedLipschitz_univ (N : VectorNorm ℝ V) (F : V → V) :
    N.oneSidedLipschitz univ F =
      _root_.oneSidedLipschitz univ fun z : WithVectorNorm N => WithVectorNorm.of N (F z.vec) := by
  rw [VectorNorm.oneSidedLipschitz, image_univ_of_surjective (WithVectorNorm.equiv N).surjective]
  rfl

end VectorNorm

namespace RegularPairing

variable {n : Type*}

/-- **The one-sided Lipschitz constant on `ℝⁿ` for a pairing**: for a regular pairing `p` of `ℝⁿ`
carrying the norm `N`, the one-sided Lipschitz constant for `p` of a map `F` of `ℝⁿ` on `C`,
`sup_{x ≠ y ∈ C} ⟦F x - F y; x - y⟧_p / N(x - y)²`. -/
@[blueprint "def:regularPairing-oneSidedLipschitzVec"
  (title := "One-sided Lipschitz constant on $\\mathbb{R}^n$ for a regular pairing")
  (statement := /-- Let $N$ be a norm on $\mathbb{R}^n$ (\cref{def:vectorNorm}) and
    $\pair{\cdot}{\cdot}$ a regular pairing (\cref{def:regularPairing}) on $\mathbb{R}^n$ carrying
    $N$ (\cref{def:withVectorNorm}).  The one-sided Lipschitz constant of
    $F : \mathbb{R}^n \to \mathbb{R}^n$ on $C \subseteq \mathbb{R}^n$ for this pairing is the one
    of \cref{ctds:eq:osLip} on $\mathbb{R}^n$ carrying $N$:
    \[ \operatorname{osL}(F) = \sup_{x \ne y \in C}
      \frac{\pair{F(x) - F(y)}{x - y}}{N(x - y)^2}. \] -/)]
noncomputable def oneSidedLipschitzVec {N : VectorNorm ℝ (n → ℝ)}
    (p : RegularPairing (WithVectorNorm N)) (C : Set (n → ℝ)) (F : (n → ℝ) → n → ℝ) : EReal :=
  p.oneSidedLipschitz (WithVectorNorm.of N '' C) fun x => WithVectorNorm.of N (F x.vec)

/-- **The norm's own pairing gives `N.oneSidedLipschitz`**: on `ℝⁿ` carrying `N`, the one-sided
Lipschitz constant for the pairing of the norm is the one-sided Lipschitz constant in `N`. -/
@[simp, blueprint "lem:regularPairing-ofNorm-oneSidedLipschitzVec"
  (title := "One-sided Lipschitz constant on $\\mathbb{R}^n$ for the pairing of the norm")
  (latexEnv := "lemma")
  (statement := /-- For the regular pairing of the norm (\cref{def:regularPairing-ofNorm}) on
    $\mathbb{R}^n$ carrying a norm $N$, the one-sided Lipschitz constant of
    \cref{def:regularPairing-oneSidedLipschitzVec} is the one-sided Lipschitz constant in $N$
    (\cref{def:vectorNorm-oneSidedLipschitz}). -/)
  (proof := /-- This is the definition (\cref{def:vectorNorm-oneSidedLipschitz}). -/)]
lemma ofNorm_oneSidedLipschitzVec {N : VectorNorm ℝ (n → ℝ)} (C : Set (n → ℝ))
    (F : (n → ℝ) → n → ℝ) :
    (ofNorm (WithVectorNorm N)).oneSidedLipschitzVec C F = N.oneSidedLipschitz C F := rfl

end RegularPairing

namespace LogNorm

/-- `osL F` and `osL F on C`: the one-sided Lipschitz constant, on all of the space or on `C`. -/
scoped syntax:max "osL " term:max (" on " term:max)? : term

scoped macro_rules
  | `(osL $F on $C) => `(oneSidedLipschitz $C $F)
  | `(osL $F) => `(oneSidedLipschitz Set.univ $F)

end LogNorm

namespace RegularPairing

section Norm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The norm's own pairing gives `osL`**: the one-sided Lipschitz constant for `ofNorm` is
`osL F on C`, by definition; as a `simp` lemma it folds the former into the latter. -/
@[simp, blueprint "lem:regularPairing-ofNorm-oneSidedLipschitz"
  (title := "One-sided Lipschitz constant for the pairing of the norm")
  (latexEnv := "lemma")
  (statement := /-- For the regular pairing of the norm (\cref{def:regularPairing-ofNorm}), the
    one-sided Lipschitz constant of \cref{ctds:eq:osLip} is the one-sided Lipschitz constant of
    \cref{def:oneSidedLipschitz}. -/)
  (proof := /-- This is the definition (\cref{def:oneSidedLipschitz}). -/)]
lemma ofNorm_oneSidedLipschitz (C : Set E) (F : E → E) :
    (ofNorm E).oneSidedLipschitz C F = osL F on C := rfl

end Norm

/-- `⟦x; y⟧` for the pairing of the norm, `RegularPairing.ofNorm`; available after
`open scoped LogNorm`. -/
scoped[LogNorm] notation:max "⟦" x "; " y "⟧" => RegularPairing.toFun (RegularPairing.ofNorm _) x y

section InnerNorm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **On an inner product space the pairing of the norm is the inner product**,
`⟦x; y⟧ = ⟪x, y⟫`: away from `0` the norm is differentiable, with derivative `⟪y, ·⟫ / ‖y‖`. -/
@[blueprint "lem:normPairing-eq-inner"
  (title := "The pairing of a Hilbert norm is the inner product")
  (latexEnv := "lemma")
  (statement := /-- On a real inner product space, the regular pairing of the norm
    (\cref{def:regularPairing-ofNorm}) is the inner product:
    $\pair{x}{y} = \langle x, y \rangle$. -/)
  (proof := /-- For $y = 0$ both sides vanish.  For $y \ne 0$,
    $h \mapsto \|y + h x\| = \sqrt{\|y + h x\|^2}$ is differentiable at $0$ with derivative
    $\langle y, x \rangle / \|y\|$, so
    $\pair{x}{y} = \|y\| \cdot \langle y, x \rangle / \|y\|$. -/)]
lemma normPairing_eq_inner (x y : E) : ⟦x; y⟧ = ⟪x, y⟫ := by
  rw [ofNorm_eq_normPairing]
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hd : HasDerivAt (fun h : ℝ => ‖y + h • x‖) (⟪y, x⟫ / ‖y‖) 0 := by
    have h1 : HasDerivAt (fun h : ℝ => y + h • x) x 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x).const_add y
    convert h1.norm_sq.sqrt (by simpa using hy) using 1
    · funext h
      rw [Real.sqrt_sq (norm_nonneg _)]
    · simp only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg _)]
      field_simp
  unfold normPairing
  rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0),
    mul_div_cancel₀ _ (norm_ne_zero_iff.2 hy), real_inner_comm]

end InnerNorm

/-! ### Pairings along a linear isometry -/

section Comap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **A regular pairing read through a linear isometry**: a regular pairing on `F` and a linear
isometric isomorphism `e : E → F` give the regular pairing `⟦x; y⟧ = ⟦e x; e y⟧` on `E`. -/
@[blueprint "def:regularPairing-comap"
  (title := "Regular pairing along a linear isometry")
  (statement := /-- Let $\pair{\cdot}{\cdot}$ be a regular pairing (\cref{def:regularPairing}) on
    $F$ and $e : E \to F$ a linear isometric isomorphism.  Then $(x, y) \mapsto \pair{e x}{e y}$
    is a regular pairing on $E$. -/)
  (proof := /-- $e$ is linear and $\|e x\| = \|x\|$, so each axiom at $x$, $y$ is the same axiom
    for $\pair{\cdot}{\cdot}$ at $e x$, $e y$. -/)]
def comap (p : RegularPairing F) (e : E ≃ₗᵢ[ℝ] F) : RegularPairing E where
  toFun x y := p (e x) (e y)
  add_left_le x₁ x₂ y := by rw [map_add]; exact p.add_left_le _ _ _
  smul_left a ha x y := by rw [map_smul]; exact p.smul_left a ha _ _
  smul_right a ha x y := by rw [map_smul]; exact p.smul_right a ha _ _
  neg_neg x y := by rw [map_neg, map_neg]; exact p.neg_neg _ _
  self x := by rw [p.self, LinearIsometryEquiv.norm_map]
  le_norm_mul_norm x y := by
    simpa only [LinearIsometryEquiv.norm_map] using p.le_norm_mul_norm (e x) (e y)
  neg_self x := by rw [map_neg, p.neg_self, LinearIsometryEquiv.norm_map]

@[simp] lemma comap_apply (p : RegularPairing F) (e : E ≃ₗᵢ[ℝ] F) (x y : E) :
    ⟦x; y⟧_(p.comap e) = ⟦e x; e y⟧_p := rfl

end Comap

/-! ### A regular pairing without a norm -/

section Core

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **A regular pairing on a real vector space, without a norm**: a map `⟦x; y⟧` that is
subadditive and weakly homogeneous, positive definite, satisfies the Cauchy–Schwarz inequality
`|⟦x; y⟧| ≤ ⟦x; x⟧^{1/2} ⟦y; y⟧^{1/2}` and the straight-angle property `⟦-x; x⟧ = -⟦x; x⟧`.  It
induces the norm `x ↦ ⟦x; x⟧^{1/2}` (`Core.toVectorNorm`) and is a regular pairing for that norm
(`Core.toRegularPairing`); every result about regular pairings is stated for `RegularPairing`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Definition 3.27. -/
@[blueprint "ctds:def:regular-pairing"
  (title := "Regular pairing, without a norm")
  (statement := /-- A \emph{regular pairing} on a real vector space $V$ is a map
    $\pair{\cdot}{\cdot} : V \times V \to \mathbb{R}$ such that, for all
    $x, x_1, x_2, y \in V$ and $\alpha \ge 0$,
    \begin{itemize}
      \item (RP1) $\pair{x_1 + x_2}{y} \le \pair{x_1}{y} + \pair{x_2}{y}$ (subadditivity);
      \item (RP2) $\pair{\alpha x}{y} = \pair{x}{\alpha y} = \alpha \pair{x}{y}$ and
        $\pair{-x}{-y} = \pair{x}{y}$ (weak homogeneity);
      \item (RP3) $\pair{x}{x} > 0$ for $x \ne 0$ (positive definiteness);
      \item (RP4) $|\pair{x}{y}| \le \pair{x}{x}^{1/2} \pair{y}{y}^{1/2}$ (Cauchy--Schwarz);
      \item (RP5) $\pair{-x}{x} = -\pair{x}{x}$ (straight angle).
    \end{itemize}

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Definition~3.27. -/)]
structure Core (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The pairing `⟦x; y⟧`. -/
  toFun : V → V → ℝ
  /-- Subadditivity in the first argument. -/
  add_left_le : ∀ x₁ x₂ y, toFun (x₁ + x₂) y ≤ toFun x₁ y + toFun x₂ y
  /-- Homogeneity in the first argument, for nonnegative scalars. -/
  smul_left : ∀ a : ℝ, 0 ≤ a → ∀ x y, toFun (a • x) y = a * toFun x y
  /-- Homogeneity in the second argument, for nonnegative scalars. -/
  smul_right : ∀ a : ℝ, 0 ≤ a → ∀ x y, toFun x (a • y) = a * toFun x y
  /-- Negating both arguments changes nothing. -/
  neg_neg : ∀ x y, toFun (-x) (-y) = toFun x y
  /-- Positive definiteness. -/
  self_pos : ∀ x, x ≠ 0 → 0 < toFun x x
  /-- The Cauchy–Schwarz inequality. -/
  abs_le_sqrt_mul_sqrt : ∀ x y, |toFun x y| ≤ √(toFun x x) * √(toFun y y)
  /-- The straight-angle property. -/
  neg_self : ∀ x, toFun (-x) x = -toFun x x

instance : CoeFun (Core V) (fun _ => V → V → ℝ) := ⟨Core.toFun⟩

/-- `⟦0; y⟧ = 0`. -/
lemma Core.zero_left (c : Core V) (y : V) : c 0 y = 0 := by
  simpa using c.smul_left 0 le_rfl 0 y

/-- `⟦x; x⟧ ≥ 0`. -/
lemma Core.self_nonneg (c : Core V) (x : V) : 0 ≤ c x x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact (c.zero_left 0).ge
  · exact (c.self_pos x hx).le

/-- **A regular pairing induces a norm**, `‖x‖ = ⟦x; x⟧^{1/2}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.6.1. -/
@[blueprint "ctds:def:regular-pairing:induced-norm"
  (title := "The norm induced by a regular pairing")
  (statement := /-- For a regular pairing $\pair{\cdot}{\cdot}$ on $V$
    (\cref{ctds:def:regular-pairing}), $x \mapsto \pair{x}{x}^{1/2}$ is a norm on $V$
    (\cref{def:vectorNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.6.1. -/)
  (proof := /-- Positive definiteness is (RP3), and $\pair{0}{0} = 0$ by (RP2) with
    $\alpha = 0$.  Homogeneity: by (RP2), using $\pair{-x}{-y} = \pair{x}{y}$ for negative
    scalars, $\pair{\alpha x}{\alpha x} = \alpha^2 \pair{x}{x}$.  Triangle inequality: by (RP1)
    and (RP4), $\pair{x + y}{x + y} \le \pair{x}{x + y} + \pair{y}{x + y}
    \le (\pair{x}{x}^{1/2} + \pair{y}{y}^{1/2}) \pair{x + y}{x + y}^{1/2}$; divide by
    $\pair{x + y}{x + y}^{1/2}$ when $x + y \ne 0$. -/)]
noncomputable def Core.toVectorNorm (c : Core V) : VectorNorm ℝ V where
  toFun x := √(c x x)
  map_zero' := by simp [c.zero_left]
  add_le' x y := by
    -- `⟦x + y; x + y⟧ ≤ ⟦x; x + y⟧ + ⟦y; x + y⟧ ≤ (√⟦x; x⟧ + √⟦y; y⟧) √⟦x + y; x + y⟧`
    set s := √(c (x + y) (x + y))
    have hs : s ^ 2 ≤ (√(c x x) + √(c y y)) * s := by
      rw [Real.sq_sqrt (c.self_nonneg _), add_mul]
      exact (c.add_left_le x y (x + y)).trans (add_le_add
        ((le_abs_self _).trans (c.abs_le_sqrt_mul_sqrt _ _))
        ((le_abs_self _).trans (c.abs_le_sqrt_mul_sqrt _ _)))
    nlinarith [Real.sqrt_nonneg (c x x), Real.sqrt_nonneg (c y y),
      Real.sqrt_nonneg (c (x + y) (x + y))]
  neg' x := by simp only [c.neg_neg]
  smul' a x := by
    -- `⟦a x; a x⟧ = a² ⟦x; x⟧`, through `a x = (-a) (-x)` when `a < 0`
    have h : c (a • x) (a • x) = a ^ 2 * c x x := by
      rcases le_total 0 a with ha | ha
      · rw [c.smul_left a ha, c.smul_right a ha]
        ring
      · rw [show a • x = (-a) • -x by rw [smul_neg, neg_smul, _root_.neg_neg],
          c.smul_left _ (neg_nonneg.2 ha), c.smul_right _ (neg_nonneg.2 ha), c.neg_neg]
        ring
    rw [h, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
  eq_zero_of_map_eq_zero' x h := by
    by_contra hx
    exact (Real.sqrt_pos.2 (c.self_pos x hx)).ne' h

@[simp] lemma Core.toVectorNorm_apply (c : Core V) (x : V) : c.toVectorNorm x = √(c x x) := rfl

/-- **A regular pairing is compatible with the norm it induces**: on `V` carrying the norm
`x ↦ ⟦x; x⟧^{1/2}`, the pairing is a regular pairing.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.6.1. -/
@[blueprint "ctds:def:regular-pairing:compatible"
  (title := "A regular pairing is compatible with its induced norm")
  (statement := /-- For a regular pairing $\pair{\cdot}{\cdot}$ on $V$
    (\cref{ctds:def:regular-pairing}), the same map is a regular pairing
    (\cref{def:regularPairing}) on $V$ carrying the norm $\|x\| = \pair{x}{x}^{1/2}$
    (\cref{ctds:def:regular-pairing:induced-norm}, \cref{def:withVectorNorm}); in particular
    $\pair{x}{x} = \|x\|^2$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.6.1. -/)
  (proof := /-- Subadditivity, weak homogeneity and the straight-angle property are (RP1),
    (RP2), (RP5).  Compatibility: $\|x\|^2 = (\pair{x}{x}^{1/2})^2 = \pair{x}{x}$, as
    $\pair{x}{x} \ge 0$ by (RP3) and $\pair{0}{0} = 0$.  Cauchy--Schwarz: (RP4) reads
    $|\pair{x}{y}| \le \|x\| \, \|y\|$. -/)]
noncomputable def Core.toRegularPairing (c : Core V) :
    RegularPairing (WithVectorNorm c.toVectorNorm) where
  toFun x y := c x.vec y.vec
  add_left_le x₁ x₂ y := c.add_left_le x₁.vec x₂.vec y.vec
  smul_left a ha x y := c.smul_left a ha x.vec y.vec
  smul_right a ha x y := c.smul_right a ha x.vec y.vec
  neg_neg x y := c.neg_neg x.vec y.vec
  self x := (Real.sq_sqrt (c.self_nonneg x.vec)).symm
  le_norm_mul_norm x y := (le_abs_self _).trans (c.abs_le_sqrt_mul_sqrt x.vec y.vec)
  neg_self x := by
    rw [WithVectorNorm.norm_def, Core.toVectorNorm_apply, Real.sq_sqrt (c.self_nonneg x.vec)]
    exact c.neg_self x.vec

@[simp] lemma Core.toRegularPairing_apply (c : Core V) (x y : WithVectorNorm c.toVectorNorm) :
    c.toRegularPairing x y = c x.vec y.vec := rfl

end Core

end RegularPairing

namespace LogNorm

/-- Print the pairing of the norm as `⟦x; y⟧`, and any other pairing as `⟦x; y⟧_p`. -/
@[scoped app_unexpander RegularPairing.toFun]
meta def unexpandPairing : Lean.PrettyPrinter.Unexpander
  | `($_ (RegularPairing.ofNorm $_) $x $y) => `(⟦$x; $y⟧)
  | `($_ $p:ident $x $y) => `(⟦$x; $y⟧_$p)
  | `($_ $p $x $y) => `(⟦$x; $y⟧_($p))
  | _ => throw ()

end LogNorm
