/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Contraction.Norms.Lp
public import ControlLib.Contraction.Norms.LpPairings
public import ControlLib.Analysis.FrechetDerivative
public import ControlLib.Analysis.ConvexAnalysis.Subdifferential
public import Mathlib.Basic.Real.Sign
public import Architect

/-!
# `Contraction.Norms.OneSidedLipschitz` — one-sided Lipschitz constants

The one-sided Lipschitz constant `osL F on C` (`oneSidedLipschitz`, in `RegularPairing.lean`)
extends the log norm from linear to nonlinear maps,
`osL(F) = sup_{x ≠ y ∈ C} ⟦F x - F y; x - y⟧ / ‖x - y‖²`.

* `oneSidedLipschitz_le_iff` — `osL F on C ≤ b` iff `⟦F x - F y; x - y⟧ ≤ b ‖x - y‖²` on `C`;
  `RegularPairing.oneSidedLipschitz_le_iff` — the same for `p.oneSidedLipschitz C F` and a chosen
  regular pairing `p`; `RegularPairing.pairing_le_of_oneSidedLipschitz_le` — a bound on `osL F on C`
  holds for every regular pairing; `oneSidedLipschitz_le_iff_inner` — on an inner product space,
  the pairing is `⟪·,·⟫`; `StrongConvexOn.oneSidedLipschitz_neg_gradient_le` — the negative
  gradient of a `ν`-strongly convex function has `osL ≤ -ν`.
* `RegularPairing.pairing_sub_le_of_oneSidedLipschitz_le` — for `osL f on C ≤ -c` and any map
  `g`, `⟦f x - g y; x - y⟧ ≤ -c ‖x - y‖² + ‖f y - g y‖ ‖x - y‖` on `C`.
* `RegularPairing.oneSidedLipschitz_mem_Icc_lipschitzConstant` — `-Lip(F) ≤ osL(F) ≤ Lip(F)`;
  `LipschitzOnWith.oneSidedLipschitz_le` — a `K`-Lipschitz map has `osL(F) ≤ K`.
* Affine maps: `Lip(x ↦ A x + d) = ‖A‖`, `osL(x ↦ A x + d) = μ(A)`; `c • id` is the case
  `A = c • 1`.
* **The Jacobian test**: for `F` differentiable on a convex set with nonempty interior, with
  continuous derivative, `Lip F on C = sup_{x ∈ C} ‖DF(x)‖` (`lipschitzConstant_eq_iSup_norm`) and
  `osL(F) = sup_{x ∈ C} μ(DF(x))` for every regular pairing
  (`RegularPairing.oneSidedLipschitz_eq_iSup_logNorm`); on an open convex set, for `F` merely
  differentiable, `osL F on C = sup_{x ∈ C} μ(DF(x))` (`oneSidedLipschitz_eq_iSup_logNorm`), so
  `osL F on C ≤ b` iff `μ(DF(x)) ≤ b` on `C` (`oneSidedLipschitz_le_iff_logNorm_le`), and every
  regular pairing gives the same condition (`RegularPairing.logNorm_fderiv_le_iff`).  Pointwise,
  `osL F on C ≤ b` bounds `μ(DF(x)) ≤ b` at every point `x` of the interior of `C` where `F` is
  differentiable (`RegularPairing.logNorm_le_of_oneSidedLipschitz_le`).
* Properties, as for the log norm: positive homogeneity, subadditivity, translation, the lower
  bound `‖F x - F y‖ ≥ max {-osL(F), -osL(-F)} ‖x - y‖`, the perturbation property, and, when
  `min {osL(F), osL(-F)} < 0`, injectivity with a Lipschitz inverse.
* `norm_sub_le_exp_integral_of_oneSidedLipschitz` — two absolutely continuous curves driven by a
  field one-sided Lipschitz with `b(t)` satisfy `‖x(t) - y(t)‖ ≤ exp (∫ b) ‖x(t₀) - y(t₀)‖`.
* Maps of `ℝⁿ` with Jacobian matrix `J`, in a norm `N : VectorNorm ℝ (n → ℝ)`:
  `N.oneSidedLipschitz C F = sup_x N.logNorm (J x)`
  (`VectorNorm.oneSidedLipschitz_eq_iSup_logNorm`);
  the increment forms for `weightedEuclidean hP` (`√(xᵀ P x)`) and for any regular pairing of
  `N` (the sign and max pairings for the ℓ¹ and ℓ∞ norms); and, for weighted ℓ¹ and ℓ∞
  conditions, the tests `ηᵀ J ≤ b ηᵀ` and `J η ≤ b η` as increments along ordered pairs;
  `Lip` in a norm as `sup_x N.opNorm (J x)`
  (`VectorNorm.lipschitzConstant_eq_iSup_opNorm`); and the Demidovich conditions
  `P J + Jᵀ P ⪯ 2 b P` and `Jᵀ P J ⪯ ℓ² P` as increment conditions in `√(xᵀ P x)`.
* Monotone maps on a rectangular set `univ.pi I`, with a Metzler Jacobian: `osL` is a supremum over
  ordered pairs `y ≤ x` for a monotonic norm and a pairing with the invariance property
  (`RegularPairing.oneSidedLipschitzVec_eq_iSup_ordered_of_isMetzler`), the weighted ℓ¹ and ℓ∞
  Demidovich conditions as three-way equivalences, and the explicit weighted ℓ¹ and ℓ∞ formulas;
  the ℓ¹ and ℓ∞ conditions through the sign and max pairings.
* `VectorNorm.oneSidedLipschitz_induced_refl` — the norm of `E` read as a norm on `E`,
  `induced (LinearEquiv.refl ℝ E)`, gives `osL F on C`.

Reference: A. V. Proskurnikov and F. Bullo, *Regular Pairings for Nonquadratic Lyapunov Functions
and Contraction Analysis*, SIAM J. Control Optim. 64(1):496–521 (2026), doi:10.1137/24M1689685.
-/

@[expose] public section

open Set Filter Topology
open scoped LogNorm Lipschitz ENNReal NNReal RealInnerProductSpace

/-! ### General normed spaces -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {F G : E → E}

/-- **`osL` for a regular pairing through the pairing**: `p.oneSidedLipschitz C F ≤ b` iff
`⟦F x - F y; x - y⟧_p ≤ b ‖x - y‖²` for all `x, y ∈ C`. -/
@[blueprint "thm:regularPairing-oneSidedLipschitz-le-iff"
  (title := "One-sided Lipschitz bounds for a regular pairing")
  (statement := /-- For a regular pairing $\pair{\cdot}{\cdot}$ (\cref{def:regularPairing}) and
    $b \in \mathbb{R}$, $\operatorname{osL}(F) \le b$ on $C$ (\cref{ctds:eq:osLip}) if and only if
    $\pair{F(x) - F(y)}{x - y} \le b \|x - y\|^2$ for all $x, y \in C$. -/)
  (proof := /-- $\operatorname{osL}(F) \le b$ means that every quotient over $x \ne y$ in $C$ is
    at most $b$; multiply through by $\|x - y\|^2 > 0$.  At $x = y$ both sides vanish. -/)]
theorem RegularPairing.oneSidedLipschitz_le_iff (p : RegularPairing E) (b : ℝ) :
    p.oneSidedLipschitz C F ≤ b ↔
      ∀ x ∈ C, ∀ y ∈ C, ⟦F x - F y; x - y⟧_p ≤ b * ‖x - y‖ ^ 2 := by
  simp only [RegularPairing.oneSidedLipschitz, iSup_le_iff, EReal.coe_le_coe_iff]
  refine forall₂_congr fun x _ => forall₂_congr fun y _ => ?_
  rcases eq_or_ne x y with rfl | hxy
  · simp
  -- for `x ≠ y`, clear the denominator `‖x - y‖² > 0`
  simpa [hxy] using div_le_iff₀ (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hxy)) 2)

/-- **`osL` through the pairing of the norm**: `osL F on C ≤ b` iff
`⟦F x - F y; x - y⟧ ≤ b ‖x - y‖²` for all `x, y ∈ C`. -/
@[blueprint "thm:oneSidedLipschitz-le-iff"
  (title := "One-sided Lipschitz bounds through the pairing")
  (statement := /-- $\operatorname{osL}(F) \le b$ on $C$ (\cref{def:oneSidedLipschitz}) if and only
    if $\pair{F(x) - F(y)}{x - y} \le b \|x - y\|^2$ for all $x, y \in C$, for the regular
    pairing of the norm (\cref{def:regularPairing-ofNorm}). -/)]
theorem oneSidedLipschitz_le_iff (b : ℝ) :
    osL F on C ≤ b ↔
      ∀ x ∈ C, ∀ y ∈ C, ⟦F x - F y; x - y⟧ ≤ b * ‖x - y‖ ^ 2 :=
  (RegularPairing.ofNorm E).oneSidedLipschitz_le_iff b

/-- Each quotient `⟦F x - F y; x - y⟧ / ‖x - y‖²` is at most `osL F on C`. -/
lemma le_oneSidedLipschitz {x y : E} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    ((⟦F x - F y; x - y⟧ / ‖x - y‖ ^ 2 : ℝ) : EReal) ≤ osL F on C :=
  le_iSup₂_of_le x hx (le_iSup₂_of_le y hy (le_iSup_of_le hxy le_rfl))

/-- `osL F on C ≤ X` as soon as every quotient `⟦F x - F y; x - y⟧ / ‖x - y‖²` is. -/
lemma oneSidedLipschitz_le_of_forall {X : EReal}
    (h : ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
      ((⟦F x - F y; x - y⟧ / ‖x - y‖ ^ 2 : ℝ) : EReal) ≤ X) :
    osL F on C ≤ X :=
  iSup₂_le fun x hx => iSup₂_le fun y hy => iSup_le fun hxy => h x hx y hy hxy

/-- Each quotient `⟦F x - F y; x - y⟧_p / ‖x - y‖²` is at most `p.oneSidedLipschitz C F`. -/
private lemma RegularPairing.le_oneSidedLipschitz (p : RegularPairing E) {x y : E}
    (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    ((⟦F x - F y; x - y⟧_p / ‖x - y‖ ^ 2 : ℝ) : EReal) ≤ p.oneSidedLipschitz C F :=
  le_iSup₂_of_le x hx (le_iSup₂_of_le y hy (le_iSup_of_le hxy le_rfl))

/-- `p.oneSidedLipschitz C F ≤ X` as soon as every quotient `⟦F x - F y; x - y⟧_p / ‖x - y‖²`
is. -/
private lemma RegularPairing.oneSidedLipschitz_le_of_forall (p : RegularPairing E) {X : EReal}
    (h : ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
      ((⟦F x - F y; x - y⟧_p / ‖x - y‖ ^ 2 : ℝ) : EReal) ≤ X) :
    p.oneSidedLipschitz C F ≤ X :=
  iSup₂_le fun x hx => iSup₂_le fun y hy => iSup_le fun hxy => h x hx y hy hxy

/-- Two extended reals with the same real upper bounds are equal. -/
private lemma EReal.eq_of_forall_le_coe_iff {X Y : EReal} (h : ∀ b : ℝ, X ≤ b ↔ Y ≤ b) :
    X = Y :=
  le_antisymm (EReal.le_of_forall_lt_iff_le.1 fun b hb => (h b).2 hb.le)
    (EReal.le_of_forall_lt_iff_le.1 fun b hb => (h b).1 hb.le)

/-- A convex set with nonempty interior lies in the closure of its interior. -/
private lemma Convex.subset_closure_interior (hCc : Convex ℝ C) (hCi : (interior C).Nonempty) :
    C ⊆ closure (interior C) := by
  rw [hCc.closure_interior_eq_closure_of_nonempty_interior hCi]
  exact subset_closure

/-- A box `I₁ × ⋯ × Iₙ` whose sides have nonempty interiors has nonempty interior. -/
private lemma interior_univ_pi_nonempty {ι : Type*} [Finite ι] {I : ι → Set ℝ}
    (hI : ∀ i, (interior (I i)).Nonempty) : (interior (univ.pi I)).Nonempty := by
  rw [interior_pi_set finite_univ]
  exact univ_pi_nonempty_iff.2 hI

/-- A map continuous at `u` tends to its value at `u` along the segment from `u` towards `z`. -/
private lemma ContinuousAt.tendsto_add_smul_sub {X : Type*} [TopologicalSpace X] {f : E → X}
    {u : E} (hf : ContinuousAt f u) (z : E) :
    Tendsto (fun t : ℝ => f (u + t • (z - u))) (𝓝[>] 0) (𝓝 (f u)) :=
  (hf.tendsto.comp ((by fun_prop : Continuous fun t : ℝ => u + t • (z - u)).tendsto' 0 u
    (by simp))).mono_left nhdsWithin_le_nhds

/-- `(1 - t) c → c` as `t → 0⁺`. -/
private lemma tendsto_one_sub_mul (c : ℝ) : Tendsto (fun t : ℝ => (1 - t) * c) (𝓝[>] 0) (𝓝 c) :=
  ((by fun_prop : Continuous fun t : ℝ => (1 - t) * c).tendsto' 0 c (by simp)).mono_left
    nhdsWithin_le_nhds

/-- **Every regular pairing obeys a one-sided Lipschitz bound**: if `osL F on C ≤ b`, then
`p (F x - F y) (x - y) ≤ b ‖x - y‖²` for every regular pairing `p` of the norm. -/
@[blueprint "thm:regularPairing-pairing-le-of-oneSidedLipschitz-le"
  (title := "One-sided Lipschitz bounds for every pairing")
  (statement := /-- If $\operatorname{osL}(F) \le b$ on $C$ (\cref{def:oneSidedLipschitz}), then
    $\pair{F(x) - F(y)}{x - y} \le b \|x - y\|^2$ for all $x, y \in C$ and every regular pairing
    (\cref{def:regularPairing}). -/)]
theorem RegularPairing.pairing_le_of_oneSidedLipschitz_le (p : RegularPairing E)
    {b : ℝ}
    (h : osL F on C ≤ b) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    ⟦F x - F y; x - y⟧_p ≤ b * ‖x - y‖ ^ 2 :=
  (p.le_ofNorm _ _).trans ((_root_.oneSidedLipschitz_le_iff b).1 h x hx y hy)

/-- **Splitting the pairing through `f y`**: if `osL f on C ≤ -c`, then
`⟦f x - g y; x - y⟧_p ≤ -c ‖x - y‖² + ‖f y - g y‖ ‖x - y‖` for all `x, y ∈ C` and every map `g`,
for every regular pairing `p` of the norm. -/
@[blueprint "thm:regularPairing-pairing-sub-le-of-oneSidedLipschitz-le"
  (title := "Splitting the pairing of two maps")
  (statement := /-- Let $f, g : E \to E$ with $\operatorname{osL}(f) \le -c$ on $C$
    (\cref{def:oneSidedLipschitz}).  Then, for every regular pairing
    (\cref{def:regularPairing}) and all $x, y \in C$,
    \[ \pair{f(x) - g(y)}{x - y} \le -c\, \|x - y\|^2 + \|f(y) - g(y)\|\, \|x - y\|. \] -/)
  (proof := /-- Write $f(x) - g(y) = (f(x) - f(y)) + (f(y) - g(y))$.  By subadditivity of the
    pairing in its first argument, the pairing is at most
    $\pair{f(x) - f(y)}{x - y} + \pair{f(y) - g(y)}{x - y}$.  The first term is at most
    $-c \|x - y\|^2$ (\cref{thm:regularPairing-pairing-le-of-oneSidedLipschitz-le}); the second
    is at most $\|f(y) - g(y)\| \|x - y\|$, by the Cauchy--Schwarz inequality of the
    pairing. -/)]
theorem RegularPairing.pairing_sub_le_of_oneSidedLipschitz_le (p : RegularPairing E)
    {f g : E → E} {c : ℝ}
    (hf : osL f on C ≤ ((-c : ℝ) : EReal))
    {x y : E}
    (hx : x ∈ C)
    (hy : y ∈ C) :
    ⟦f x - g y; x - y⟧_p ≤ -c * ‖x - y‖ ^ 2 + ‖f y - g y‖ * ‖x - y‖ :=
  calc ⟦f x - g y; x - y⟧_p
      = ⟦(f x - f y) + (f y - g y); x - y⟧_p := by rw [sub_add_sub_cancel]
    _ ≤ ⟦f x - f y; x - y⟧_p + ⟦f y - g y; x - y⟧_p := p.add_left_le _ _ _
    _ ≤ -c * ‖x - y‖ ^ 2 + ‖f y - g y‖ * ‖x - y‖ :=
        add_le_add (p.pairing_le_of_oneSidedLipschitz_le hf hx hy) (p.le_norm_mul_norm _ _)

/-- **`osL` of an affine map is the log norm**: `osL(x ↦ A x + d) = μ(A)`. -/
@[blueprint "thm:oneSidedLipschitz-affine"
  (title := "One-sided Lipschitz constant of an affine map")
  (statement := /-- For a bounded linear operator $A$ on a nontrivial normed space and a vector
    $d$, $\operatorname{osL}(x \mapsto A x + d) = \mu(A)$
    (\cref{def:oneSidedLipschitz} and \cref{def:logNorm}). -/)]
theorem oneSidedLipschitz_affine [Nontrivial E] (A : E →L[ℝ] E) (d : E) :
    osL (fun x => A x + d) = (μ A : EReal) := by
  have hinc (x y : E) : A x + d - (A y + d) = A (x - y) := by rw [map_sub]; abel
  refine le_antisymm ((oneSidedLipschitz_le_iff _).2 fun x _ y _ => ?_) ?_
  · -- Lumer's inequality for the increment `A (x - y)`
    rw [hinc]
    exact (RegularPairing.ofNorm E).pairing_le_logNorm A (x - y)
  · -- every real bound `b ≥ osL` bounds `⟦A z; z⟧ ≤ b ‖z‖²` (take `x = z`, `y = 0`), so `μ(A) ≤ b`
    refine EReal.le_of_forall_lt_iff_le.1 fun b hb => EReal.coe_le_coe_iff.2 ?_
    refine (RegularPairing.ofNorm E).logNorm_le fun z => ?_
    simpa [hinc] using
      (oneSidedLipschitz_le_iff b).1 hb.le z (mem_univ z) 0 (mem_univ 0)

/-- **Affine maps, Lipschitz constant**: `Lip (x ↦ A x + d) = ‖A‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.5(ii). -/
@[blueprint "ctds:exa:Lipschitz-osLip:ii:Lip"
  (title := "Minimal Lipschitz constant of an affine map")
  (latexEnv := "example")
  (statement := /-- For a bounded linear operator $A$ on a real normed space and a vector $d$,
    the minimal Lipschitz constant (\cref{def:lipschitzConstant}) of $x \mapsto A x + d$ is the
    induced norm, $\operatorname{Lip}(x \mapsto A x + d) = \|A\|$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Example~4.5(ii). -/)
  (proof := /-- $\|A\|$ is a Lipschitz constant of $x \mapsto A x + d$, since
    $\|(A x + d) - (A y + d)\| = \|A (x - y)\| \le \|A\| \|x - y\|$.  Conversely, if
    $\operatorname{Lip}(x \mapsto A x + d)$ is finite, it is a Lipschitz constant
    (\cref{lem:lipschitzOnWith-lipschitzConstant}), and the pair $z$, $0$ gives
    $\|A z\| \le \operatorname{Lip}(x \mapsto A x + d) \, \|z\|$ for every $z$, so $\|A\|$ is at
    most this constant. -/)]
theorem lipschitzConstant_affine (A : E →L[ℝ] E) (d : E) :
    Lip (fun x => A x + d) = ENNReal.ofReal ‖A‖ := by
  refine le_antisymm ?_ ?_
  · -- `‖A‖` is a Lipschitz constant of `x ↦ A x + d`
    rw [ofReal_norm, eNorm_eq_nnNorm, lipschitzConstant_le_iff, lipschitzOnWith_univ]
    exact .of_dist_le_mul fun x y => by
      rw [dist_add_right]
      exact A.lipschitzWith.dist_le_mul x y
  · -- a finite Lipschitz constant `K` bounds `‖A z‖ = ‖(A z + d) - (A 0 + d)‖ ≤ K ‖z‖`
    rcases eq_or_ne (Lip (fun x => A x + d)) ⊤ with hL | hL
    · simp [hL]
    rw [← ENNReal.ofReal_toReal hL]
    refine ENNReal.ofReal_le_ofReal (A.opNorm_le_bound ENNReal.toReal_nonneg fun z => ?_)
    simpa [dist_eq_norm, ENNReal.coe_toNNReal_eq_toReal] using
      (lipschitzOnWith_lipschitzConstant hL).dist_le_mul z (mem_univ z) 0 (mem_univ 0)

/-- **Affine maps, one-sided Lipschitz constant**: `osL(x ↦ A x + d) = μ(A)` for every regular
pairing.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 4.5(ii). -/
@[blueprint "ctds:exa:Lipschitz-osLip:ii:osL"
  (title := "One-sided Lipschitz constant of an affine map")
  (latexEnv := "example")
  (statement := /-- For a regular pairing (\cref{def:regularPairing}) on a nontrivial real normed
    space, a bounded linear operator $A$ and a vector $d$, the one-sided Lipschitz constant
    (\cref{ctds:eq:osLip}) of $x \mapsto A x + d$ is the log norm,
    $\operatorname{osL}(x \mapsto A x + d) = \mu(A)$ (\cref{def:logNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Example~4.5(ii). -/)
  (proof := /-- The quotient at $x \ne y$ is $\pair{A z}{z} / \|z\|^2$ with $z = x - y$, which
    ranges over all nonzero vectors; the supremum is $\mu(A)$ by Lumer's equality
    (\cref{ctds:fact:regular-pairing:quadratic-equality:quotient}), in its two halves: each
    quotient is at most $\mu(A)$ (\cref{thm:regularPairing-pairing-le-logNorm}), and a real
    $b$ above every quotient satisfies $\pair{A z}{z} \le b \|z\|^2$ for all $z$, hence
    $\mu(A) \le b$ (\cref{thm:regularPairing-logNorm-le}). -/)]
theorem RegularPairing.oneSidedLipschitz_affine [Nontrivial E] (p : RegularPairing E)
    (A : E →L[ℝ] E) (d : E) :
    p.oneSidedLipschitz univ (fun x => A x + d) = μ A := by
  have hinc (x y : E) : A x + d - (A y + d) = A (x - y) := by rw [map_sub]; abel
  refine le_antisymm ((p.oneSidedLipschitz_le_iff _).2 fun x _ y _ => ?_) ?_
  · -- Lumer's inequality for the increment `z = x - y`
    rw [hinc]
    exact p.pairing_le_logNorm A (x - y)
  · -- a real `b` above every quotient bounds `⟦A z; z⟧ ≤ b ‖z‖²` (take `x = z`, `y = 0`)
    refine EReal.le_of_forall_lt_iff_le.1 fun b hb => EReal.coe_le_coe_iff.2 ?_
    refine p.logNorm_le fun z => ?_
    simpa [hinc] using (p.oneSidedLipschitz_le_iff b).1 hb.le z (mem_univ z) 0 (mem_univ 0)

/-- **Comparison of `osL` and `Lip`**: `-Lip(F) ≤ osL(F) ≤ Lip(F)` on a set with two points or
more, for every regular pairing.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 4.4(iii),
equation (4.15). -/
@[blueprint "ctds:eq:osLip:product"
  (title := "The one-sided Lipschitz constant is bounded by the Lipschitz constant")
  (statement := /-- For a regular pairing (\cref{def:regularPairing}), a set $C$ with two points
    or more and $F : E \to E$,
    \[ -\operatorname{Lip}(F) \le \operatorname{osL}(F) \le \operatorname{Lip}(F) \]
    on $C$ (\cref{def:lipschitzConstant} and \cref{ctds:eq:osLip}), in
    $\mathbb{R} \cup \{\pm\infty\}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Remark~4.4(iii),
    equation~(4.15). -/)
  (proof := /-- If $\operatorname{Lip}(F) = +\infty$ there is nothing to prove.  Otherwise
    $\ell = \operatorname{Lip}(F)$ is a Lipschitz constant of $F$ on $C$
    (\cref{lem:lipschitzOnWith-lipschitzConstant}), and for $x, y \in C$ the two-sided
    Cauchy--Schwarz inequality (\cref{lem:regularPairing-abs-le-norm-mul-norm}) gives
    $|\pair{F(x) - F(y)}{x - y}| \le \|F(x) - F(y)\| \|x - y\| \le \ell \|x - y\|^2$.  So each
    quotient of $\operatorname{osL}(F)$ lies in $[-\ell, \ell]$; the lower bound uses one pair
    $x \ne y$. -/)]
theorem RegularPairing.oneSidedLipschitz_mem_Icc_lipschitzConstant (p : RegularPairing E)
    (hC : C.Nontrivial) :
    p.oneSidedLipschitz C F ∈ Icc (-((Lip F on C : ℝ≥0∞) : EReal)) (Lip F on C : ℝ≥0∞) := by
  rcases eq_or_ne (Lip F on C) ⊤ with hL | hL
  · simp [hL]
  -- a finite `Lip F on C = K` is a Lipschitz constant on `C`
  set K := (Lip F on C).toNNReal
  have hK : ((Lip F on C : ℝ≥0∞) : EReal) = ((K : ℝ) : EReal) := by
    rw [← ENNReal.coe_toNNReal hL]; rfl
  rw [hK]
  -- two-sided Cauchy–Schwarz for the pairing, then the Lipschitz bound
  have hCS (x : E) (hx : x ∈ C) (y : E) (hy : y ∈ C) :
      |⟦F x - F y; x - y⟧_p| ≤ K * ‖x - y‖ ^ 2 := by
    have hFxy : ‖F x - F y‖ ≤ K * ‖x - y‖ := by
      simpa [dist_eq_norm] using (lipschitzOnWith_lipschitzConstant hL).dist_le_mul x hx y hy
    calc _ ≤ ‖F x - F y‖ * ‖x - y‖ := p.abs_le_norm_mul_norm _ _
      _ ≤ K * ‖x - y‖ * ‖x - y‖ := mul_le_mul_of_nonneg_right hFxy (norm_nonneg _)
      _ = K * ‖x - y‖ ^ 2 := by ring
  -- the upper bound: every pairing is at most `K ‖x - y‖²`
  refine ⟨?_, (p.oneSidedLipschitz_le_iff K).2 fun x hx y hy => (abs_le.1 (hCS x hx y hy)).2⟩
  -- the lower bound: the quotient at one pair `x ≠ y` is already `≥ -K`
  obtain ⟨x, hx, y, hy, hxy⟩ := hC
  refine le_trans ?_ (p.le_oneSidedLipschitz hx hy hxy)
  rw [← EReal.coe_neg, EReal.coe_le_coe_iff,
    le_div_iff₀ (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hxy)) 2), neg_mul]
  exact (abs_le.1 (hCS x hx y hy)).1

/-- **A Lipschitz map has one-sided Lipschitz constant at most its Lipschitz constant**: if `F`
is `K`-Lipschitz on `C`, then `osL(F) ≤ K` on `C`, for every regular pairing. -/
@[blueprint "lem:lipschitzOnWith-oneSidedLipschitz-le"
  (title := "A Lipschitz constant bounds the one-sided Lipschitz constant")
  (latexEnv := "lemma")
  (statement := /-- For a regular pairing (\cref{def:regularPairing}), if $F : E \to E$ is
    Lipschitz on $C$ with constant $K \ge 0$, then $\operatorname{osL}(F) \le K$ on $C$
    (\cref{ctds:eq:osLip}). -/)
  (proof := /-- If $C$ has fewer than two points, $\operatorname{osL}(F) = -\infty$.  Otherwise
    $\operatorname{osL}(F) \le \operatorname{Lip}(F) \le K$ (\cref{ctds:eq:osLip:product} and
    \cref{lem:lipschitzConstant-le-iff}). -/)]
theorem LipschitzOnWith.oneSidedLipschitz_le {K : ℝ≥0} (hF : LipschitzOnWith K F C)
    (p : RegularPairing E) :
    p.oneSidedLipschitz C F ≤ ((K : ℝ) : EReal) := by
  rcases C.subsingleton_or_nontrivial with hC | hC
  · -- fewer than two points: `osL(F) = -∞`
    exact p.oneSidedLipschitz_le_of_forall fun x hx y hy hxy => absurd (hC hx hy) hxy
  -- `osL(F) ≤ Lip(F) ≤ K`
  calc p.oneSidedLipschitz C F ≤ ((Lip F on C : ℝ≥0∞) : EReal) :=
        (p.oneSidedLipschitz_mem_Icc_lipschitzConstant hC).2
    _ ≤ ((K : ℝ≥0∞) : EReal) :=
        EReal.coe_ennreal_le_coe_ennreal_iff.2 (lipschitzConstant_le_iff.2 hF)
    _ = ((K : ℝ) : EReal) := rfl

/-- **The mean value step for a regular pairing along a segment**: let `t ↦ F (y + t w)` be
continuous at `t = a` from the left, and let `F` have derivative `DF z` at every `z = y + t w`,
`t ∈ [0, a)`, with `⟦DF z w; w⟧_p ≤ β t`.  If `B` is continuous on `[0, a]` and its right slopes
at each `t ∈ [0, a)` are eventually above `β t - ρ` for every `ρ > 0`, then
`⟦F (y + a w) - F y; w⟧_p ≤ B a - B 0`. -/
@[blueprint "lem:regularPairing-pairing-sub-le-of-hasFDerivAt-segment"
  (title := "Mean value step for a regular pairing along a segment")
  (latexEnv := "lemma")
  (statement := /-- Let $\pair{\cdot}{\cdot}$ be a regular pairing (\cref{def:regularPairing}),
    $y, w \in E$, $a \ge 0$ and $z(t) = y + t w$.  Suppose $t \mapsto F(z(t))$ is continuous at
    $a$ from the left, and for every $t \in [0, a)$, $F$ is differentiable at $z(t)$ with
    $\pair{DF(z(t)) w}{w} \le \beta(t)$.  Let $B$ be continuous on $[0, a]$ with
    $\liminf_{s \to t^+} \bigl(B(s) - B(t)\bigr) / (s - t) \ge \beta(t)$ for every
    $t \in [0, a)$.  Then
    \[ \pair{F(z(a)) - F(y)}{w} \le B(a) - B(0) . \] -/)
  (proof := /-- The function $\psi(t) = \pair{F(z(t)) - F(y)}{w} - \bigl(B(t) - B(0)\bigr)$ is
    continuous on $[0, a]$ and vanishes at $0$.  At $t \in [0, a)$, subadditivity and homogeneity
    of the pairing bound the right difference quotient of its first term by
    $\pair{\bigl(F(z(s)) - F(z(t))\bigr) / (s - t)}{w}$, which tends to
    $\pair{DF(z(t)) w}{w} \le \beta(t)$ by continuity of the pairing in its first argument
    (\cref{lem:regularPairing-continuous-left}); the difference quotients of $B$ are eventually
    above $\beta(t) - \rho$.  So the right slopes of $\psi$ are eventually below every
    positive number, and the mean value inequality gives $\psi(a) \le 0$. -/)]
theorem RegularPairing.pairing_sub_le_of_hasFDerivAt_segment (p : RegularPairing E)
    {DF : E → E →L[ℝ] E} {β B : ℝ → ℝ} {a : ℝ} {y w : E} (ha : 0 ≤ a)
    (hc : ContinuousWithinAt (fun t : ℝ => F (y + t • w)) (Icc 0 a) a)
    (hF : ∀ t ∈ Ico (0 : ℝ) a, HasFDerivAt F (DF (y + t • w)) (y + t • w))
    (hβ : ∀ t ∈ Ico (0 : ℝ) a, ⟦DF (y + t • w) w; w⟧_p ≤ β t)
    (hBc : ContinuousOn B (Icc 0 a))
    (hB : ∀ t ∈ Ico (0 : ℝ) a, ∀ ρ > 0, ∀ᶠ s in 𝓝[>] t, β t - ρ < slope B t s) :
    ⟦F (y + a • w) - F y; w⟧_p ≤ B a - B 0 := by
  have hd (t : ℝ) (ht : t ∈ Ico (0 : ℝ) a) :
      HasDerivAt (fun s : ℝ => F (y + s • w)) (DF (y + t • w) w) t := by
    simpa [Function.comp_def] using (hF t ht).comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const w).const_add y)
  -- along the segment, `ψ t = ⟦F (y + t w) - F y; w⟧ - (B t - B 0)` starts at `0` and has right
  -- slopes eventually below every positive number, so the mean value inequality gives `ψ a ≤ 0`
  let ψ : ℝ → ℝ := fun t => p (F (y + t • w) - F y) w - (B t - B 0)
  have hψ : ∀ t ∈ Icc (0 : ℝ) a, ψ t ≤ 0 := by
    refine image_le_of_liminf_slope_right_le_deriv_boundary (B := fun _ => 0) (B' := fun _ => 0)
      (fun t ht => ?_) (by simp [ψ]) continuousOn_const
      (fun _ _ => hasDerivWithinAt_const _ _ _) fun t ht r hr => ?_
    · refine ((p.continuous_left w).continuousAt.comp_continuousWithinAt
        (ContinuousWithinAt.sub ?_ continuousWithinAt_const)).sub
        ((hBc t ht).sub continuousWithinAt_const)
      rcases ht.2.lt_or_eq with hta | rfl
      · exact (hd t ⟨ht.1, hta⟩).continuousAt.continuousWithinAt
      · exact hc
    · -- the difference quotients of `s ↦ F (y + s w)` tend to `DF (y + t w) w`, whose pairing
      -- with `w` is at most `β t`; those of `B` are eventually above `β t - r / 2`
      have hlim := ((p.continuous_left w).tendsto _).comp
        ((hd t ht).tendsto_slope.mono_left (nhdsGT_le_nhdsNE t))
      have hL : p (DF (y + t • w) w) w < β t + r / 2 := (hβ t ht).trans_lt (by linarith)
      refine (Filter.Eventually.frequently ?_)
      filter_upwards [hlim.eventually (gt_mem_nhds hL), hB t ht (r / 2) (half_pos hr),
        self_mem_nhdsWithin] with s hs hBs (hst : t < s)
      have hst' : 0 < s - t := sub_pos.2 hst
      -- subadditivity and homogeneity of the pairing in its first argument
      have hsub : p (F (y + s • w) - F y) w ≤
          (s - t) * p (slope (fun s : ℝ => F (y + s • w)) t s) w + p (F (y + t • w) - F y) w := by
        rw [slope_def_module, ← p.smul_left _ hst'.le, smul_inv_smul₀ hst'.ne']
        simpa using p.add_left_le (F (y + s • w) - F (y + t • w)) (F (y + t • w) - F y) w
      simp only [Function.comp_apply] at hs
      rw [slope_def_field] at hBs ⊢
      rw [lt_div_iff₀ hst'] at hBs
      rw [div_lt_iff₀ hst']
      simp only [ψ]
      nlinarith [mul_lt_mul_of_pos_left hs hst']
  simpa [ψ, sub_nonpos] using hψ a ⟨ha, le_rfl⟩

/-- The mean value step with a constant bound `μ(DF z) ≤ b` along the segment. -/
private lemma RegularPairing.pairing_sub_le_of_logNorm_le_segment (p : RegularPairing E)
    {DF : E → E →L[ℝ] E} {b a : ℝ} {y w : E} (ha : 0 ≤ a)
    (hc : ContinuousWithinAt (fun t : ℝ => F (y + t • w)) (Icc 0 a) a)
    (hF : ∀ t ∈ Ico (0 : ℝ) a, HasFDerivAt F (DF (y + t • w)) (y + t • w))
    (hb : ∀ t ∈ Ico (0 : ℝ) a, μ (DF (y + t • w)) ≤ b) :
    ⟦F (y + a • w) - F y; w⟧_p ≤ a * (b * ‖w‖ ^ 2) := by
  -- Lumer's inequality, and `B t = t b ‖w‖²`, whose slopes are `b ‖w‖²`
  have h := p.pairing_sub_le_of_hasFDerivAt_segment (B := fun t => t * (b * ‖w‖ ^ 2)) ha hc hF
    (fun t ht => (p.pairing_le_logNorm _ w).trans
      (mul_le_mul_of_nonneg_right (hb t ht) (sq_nonneg _)))
    (by fun_prop) fun t _ ρ hρ => ?_
  · simpa using h
  filter_upwards [self_mem_nhdsWithin] with s (hst : t < s)
  rw [slope_def_field, ← sub_mul, mul_div_cancel_left₀ _ (sub_pos.2 hst).ne']
  linarith

/-- **The Jacobian test with one excised point**: on a convex set `C`, if `F` has derivative
`DF x` with `μ(DF x) ≤ b` at every `x ∈ C` other than one point `xstar`, and `F` is continuous
within `C` at `xstar`, then `⟦F x - F y; x - y⟧_p ≤ b ‖x - y‖²` for all `x, y ∈ C`, for every
regular pairing `p`.  Neither openness of `C` nor differentiability of `F` at `xstar` is needed. -/
@[blueprint "thm:regularPairing-pairing-le-of-logNorm-le"
  (title := "Jacobian test with one excised point")
  (statement := /-- Let $\pair{\cdot}{\cdot}$ be a regular pairing (\cref{def:regularPairing}),
    $C \subseteq E$ convex, $x^\star \in E$ and $b \in \mathbb{R}$.  Suppose $F : E \to E$ is
    differentiable at every $x \in C$ with $x \ne x^\star$, with derivative $DF(x)$ satisfying
    $\mu\bigl(DF(x)\bigr) \le b$ (\cref{def:logNorm}), and $F$ is continuous within $C$ at
    $x^\star$.  Then
    \[ \pair{F(x) - F(y)}{x - y} \le b \, \|x - y\|^2, \qquad x, y \in C . \] -/)
  (proof := /-- Fix $x, y \in C$, write $d = x - y$ and $z(t) = y + t d$, which lies in $C$ for
    $t \in [0, 1]$.  \emph{Mean value step.}  Let $a \ge 0$ be such that $F$ is differentiable at
    $z(t)$ with $\mu\bigl(DF(z(t))\bigr) \le b$ for $t \in [0, a)$, and $t \mapsto F(z(t))$ is
    continuous at $a$ from the left.  Then
    $\psi(t) = \pair{F(z(t)) - F(y)}{d} - t \, b \, \|d\|^2$ is continuous on $[0, a]$, vanishes
    at $0$, and its right slopes on $[0, a)$ are eventually below every positive number, by
    subadditivity and homogeneity of the pairing, continuity of the pairing in its first argument
    (\cref{lem:regularPairing-continuous-left}) and Lumer's inequality
    $\pair{DF(z) d}{d} \le \mu(DF(z)) \|d\|^2 \le b \|d\|^2$
    (\cref{thm:regularPairing-pairing-le-logNorm}).  The mean value inequality gives
    \[ \pair{F(z(a)) - F(y)}{d} \le a \, b \, \|d\|^2 . \]
    If the segment avoids $x^\star$, take $a = 1$.  Otherwise $x^\star = z(\theta)$ for one
    $\theta \in [0, 1]$, and $d \ne 0$ (else both sides vanish), so $z(t) \ne x^\star$ for
    $t \ne \theta$.  The step from $y$ with $a = \theta$, and the step from $x$ in the direction
    $-d$ with $a = 1 - \theta$ (the point $x - t d = z(1 - t)$), both end at $x^\star$, where
    $F$ is continuous within $C$; they give
    $\pair{F(x^\star) - F(y)}{d} \le \theta \, b \, \|d\|^2$ and
    $\pair{F(x^\star) - F(x)}{-d} \le (1 - \theta) \, b \, \|d\|^2$.  Since
    $\pair{u}{v} = \pair{-u}{-v}$, subadditivity of the pairing at $F(x^\star)$ adds the two
    bounds to the claim. -/)]
theorem RegularPairing.pairing_le_of_logNorm_le_of_continuousWithinAt (p : RegularPairing E)
    {DF : E → E →L[ℝ] E} {xstar : E} {b : ℝ}
    (hCc : Convex ℝ C)
    (hF : ∀ x ∈ C, x ≠ xstar → HasFDerivAt F (DF x) x)
    (hFc : ContinuousWithinAt F C xstar)
    (hb : ∀ x ∈ C, x ≠ xstar → μ (DF x) ≤ b) :
    ∀ x ∈ C, ∀ y ∈ C, ⟦F x - F y; x - y⟧_p ≤ b * ‖x - y‖ ^ 2 := by
  intro x hx y hy
  set d := x - y
  have hz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : y + t • d ∈ C := hCc.add_smul_sub_mem hy hx ht
  by_cases hs : ∃ θ ∈ Icc (0 : ℝ) 1, y + θ • d = xstar
  · obtain ⟨θ, hθ, rfl⟩ := hs
    rcases eq_or_ne d 0 with hd | hd
    · -- `x = y`: both sides vanish
      have hxy : x = y := sub_eq_zero.1 hd
      simp [hxy, hd]
    -- the points `y + t d` and `x - t d` before `x⋆` are not `x⋆`
    have hne {t : ℝ} (ht : t ≠ θ) : y + t • d ≠ y + θ • d := fun h =>
      ht (smul_left_injective ℝ hd (add_left_cancel h))
    have hx' (t : ℝ) : x + t • -d = y + (1 - t) • d := by
      simp only [d, smul_neg, sub_smul, one_smul]; abel
    -- the mean value step from `y` up to `x⋆`, and from `x` back down to `x⋆`
    have h₁ : ⟦F (y + θ • d) - F y; d⟧_p ≤ θ * (b * ‖d‖ ^ 2) :=
      p.pairing_sub_le_of_logNorm_le_segment hθ.1
        (hFc.comp_of_eq (by fun_prop : Continuous fun t : ℝ => y + t • d).continuousWithinAt
          (fun t ht => hz t ⟨ht.1, ht.2.trans hθ.2⟩) rfl)
        (fun t ht => hF _ (hz t ⟨ht.1, ht.2.le.trans hθ.2⟩) (hne ht.2.ne))
        (fun t ht => hb _ (hz t ⟨ht.1, ht.2.le.trans hθ.2⟩) (hne ht.2.ne))
    have h₂ : ⟦F (x + (1 - θ) • -d) - F x; -d⟧_p ≤ (1 - θ) * (b * ‖-d‖ ^ 2) := by
      -- for `t ∈ [0, 1 - θ)`, the point `x - t d = y + (1 - t) d` lies in `C` and is not `x⋆`
      have h1t (t : ℝ) (ht : t ∈ Ico (0 : ℝ) (1 - θ)) :
          y + (1 - t) • d ∈ C ∧ y + (1 - t) • d ≠ y + θ • d :=
        ⟨hz _ ⟨by linarith [ht.2, hθ.1], by linarith [ht.1]⟩, hne (by linarith [ht.2])⟩
      refine p.pairing_sub_le_of_logNorm_le_segment (DF := DF) (sub_nonneg.2 hθ.2) ?_
        (fun t ht => hx' t ▸ hF _ (h1t t ht).1 (h1t t ht).2)
        (fun t ht => hx' t ▸ hb _ (h1t t ht).1 (h1t t ht).2)
      simp_rw [hx']
      exact hFc.comp_of_eq ((by fun_prop : Continuous fun t : ℝ => y + (1 - t) • d)
        ).continuousWithinAt (fun t ht => hz _ ⟨by linarith [ht.2, hθ.1], by linarith [ht.1]⟩)
        (by simp)
    rw [hx', sub_sub_cancel, norm_neg] at h₂
    -- subadditivity of the pairing at `x⋆`, and `⟦u; v⟧ = ⟦-u; -v⟧`
    calc ⟦F x - F y; d⟧_p
        ≤ ⟦F x - F (y + θ • d); d⟧_p + ⟦F (y + θ • d) - F y; d⟧_p := by
          simpa using p.add_left_le (F x - F (y + θ • d)) (F (y + θ • d) - F y) d
      _ = ⟦F (y + θ • d) - F x; -d⟧_p + ⟦F (y + θ • d) - F y; d⟧_p := by
          rw [← p.neg_neg, neg_sub]
      _ ≤ (1 - θ) * (b * ‖d‖ ^ 2) + θ * (b * ‖d‖ ^ 2) := add_le_add h₂ h₁
      _ = b * ‖d‖ ^ 2 := by ring
  · -- the segment avoids `x⋆`: one mean value step from `y` to `x`
    simp only [not_exists, not_and] at hs
    have h := p.pairing_sub_le_of_logNorm_le_segment zero_le_one
      (((hF _ (hz 1 ⟨zero_le_one, le_rfl⟩) (hs 1 ⟨zero_le_one, le_rfl⟩)).continuousAt.comp_of_eq
        (by fun_prop : Continuous fun t : ℝ => y + t • d).continuousAt rfl).continuousWithinAt)
      (fun t ht => hF _ (hz t (Ico_subset_Icc_self ht)) (hs t (Ico_subset_Icc_self ht)))
      (fun t ht => hb _ (hz t (Ico_subset_Icc_self ht)) (hs t (Ico_subset_Icc_self ht)))
    simpa [d] using h

section Jacobian

variable [Nontrivial E] {DF : E → E →L[ℝ] E}

/-- **A one-sided Lipschitz bound bounds the log norm of the Jacobian**: for a regular pairing, if
the one-sided Lipschitz constant of `F` on `C` is at most `b`, `C` is a neighbourhood of `x` and `F`
has derivative `A` at `x`, then `μ(A) ≤ b`. -/
@[blueprint "lem:logNorm-le-of-oneSidedLipschitz-le"
  (title := "A one-sided Lipschitz bound bounds the log norm of the Jacobian")
  (latexEnv := "lemma")
  (statement := /-- Let $E$ be nontrivial, $\pair{\cdot}{\cdot}$ a regular pairing
    (\cref{def:regularPairing}) and $C$ a neighbourhood of $x$.  If
    $\operatorname{osL}(F) \le b$ on $C$ for this pairing (\cref{ctds:eq:osLip}) and $F$ has
    derivative $A$ at $x$, then $\mu(A) \le b$ (\cref{def:logNorm}). -/)
  (proof := /-- Fix $v \in E$.  For small $h > 0$ the point $x + h v$ lies in $C$, and the bound
    on $\operatorname{osL}(F)$ (\cref{thm:regularPairing-oneSidedLipschitz-le-iff}) at the pair
    $x + h v$, $x$, with homogeneity of the pairing in both arguments, gives
    \[ \pair{\tfrac{1}{h} \bigl(F(x + h v) - F(x)\bigr)}{v} \le b \|v\|^2 . \]
    As $h \to 0^+$ the quotient tends to $A v$, and the pairing is continuous in its first argument
    (\cref{lem:regularPairing-continuous-left}), so $\pair{A v}{v} \le b \|v\|^2$
    (\cref{lem:hasFDerivAt-apply-le-of-increment-le}).  This holds for every $v$, and the converse
    of Lumer's inequality (\cref{thm:regularPairing-logNorm-le}) gives $\mu(A) \le b$. -/)]
theorem RegularPairing.logNorm_le_of_oneSidedLipschitz_le (p : RegularPairing E) {x : E}
    {A : E →L[ℝ] E} {b : ℝ}
    (hosL : p.oneSidedLipschitz C F ≤ b)
    (hC : C ∈ 𝓝 x)
    (hF : HasFDerivAt F A x) :
    μ A ≤ b := by
  -- `⟦A v; v⟧` is the limit of `⟦(F (x + t v) - F x) / t; v⟧ ≤ b ‖v‖²` as `t → 0⁺`
  refine p.logNorm_le fun v => hF.apply_le_of_increment_le hC (p.continuous_left v)
    (fun a ha u => p.smul_left a ha u v) v fun t ht hmem => ?_
  have hb := (p.oneSidedLipschitz_le_iff b).1 hosL _ hmem x (mem_of_mem_nhds hC)
  rw [show x + t • v - x = t • v by abel, p.smul_right t ht.le, norm_smul,
    Real.norm_of_nonneg ht.le] at hb
  exact le_of_mul_le_mul_left (hb.trans_eq (by ring)) ht

/-- **The Jacobian test for any pairing**: on an open convex set, for `F` differentiable on `C`,
`μ(DF(x)) ≤ b` on `C` iff `⟦F x - F y; x - y⟧ ≤ b ‖x - y‖²` on `C`, for every regular pairing of
the norm.  So the increment condition does not depend on the pairing. -/
@[blueprint "thm:regularPairing-logNorm-fderiv-le-iff"
  (title := "The Jacobian test for any regular pairing")
  (statement := /-- Let $C$ be open and convex and $F$ differentiable on $C$.  For
    every regular pairing (\cref{def:regularPairing}),
    \[ \mu(DF(x)) \le b \text{ for all } x \in C \iff
      \pair{F(x) - F(y)}{x - y} \le b \|x - y\|^2 \text{ for all } x, y \in C. \] -/)
  (proof := /-- The pairing is continuous in its first argument
    (\cref{lem:regularPairing-continuous-left}).

    ($\Rightarrow$) This is \cref{thm:regularPairing-pairing-le-of-logNorm-le} with the
    excised point $x^\star = x$, where $F$ is differentiable, hence continuous.  Its mean value
    argument is, with $w = x - y$, the integral argument
    $\pair{\int_0^1 DF(y + s w) w \, ds}{w} \le \int_0^1 \pair{DF(y + s w) w}{w} \, ds$ carried out
    one step at a time: subadditivity replaces the inequality for the integral, and the mean value
    inequality replaces integration.  It uses neither completeness of $E$ nor continuity of $DF$.

    ($\Leftarrow$) The hypothesis says $\operatorname{osL}(F) \le b$ on $C$ for the pairing
    (\cref{thm:regularPairing-oneSidedLipschitz-le-iff}), and $C$ is a neighbourhood of each of its
    points since it is open; so $\mu(DF(x)) \le b$ at every $x \in C$
    (\cref{lem:logNorm-le-of-oneSidedLipschitz-le}). -/)]
theorem RegularPairing.logNorm_fderiv_le_iff (p : RegularPairing E) (hCo : IsOpen C)
    (hCc : Convex ℝ C) (hF : ∀ x ∈ C, HasFDerivAt F (DF x) x)
    (b : ℝ) :
    (∀ x ∈ C, μ (DF x) ≤ b) ↔ ∀ x ∈ C, ∀ y ∈ C, ⟦F x - F y; x - y⟧_p ≤ b * ‖x - y‖ ^ 2 := by
  constructor
  · intro hb x hx
    exact p.pairing_le_of_logNorm_le_of_continuousWithinAt hCc (fun z hz _ => hF z hz)
      (hF x hx).continuousAt.continuousWithinAt (fun z hz _ => hb z hz) x hx
  · intro hb x hx
    exact p.logNorm_le_of_oneSidedLipschitz_le ((p.oneSidedLipschitz_le_iff b).2 hb)
      (hCo.mem_nhds hx) (hF x hx)

/-- **The Jacobian test**: on an open convex set, for `F` differentiable on `C`,
`osL F on C = sup_{x ∈ C} μ(DF(x))`. -/
@[blueprint "thm:oneSidedLipschitz-eq-iSup-logNorm"
  (title := "The Jacobian test for one-sided Lipschitz constants")
  (statement := /-- Let $C$ be open and convex and $F$ differentiable on $C$, with
    derivative $DF$.  Then
    \[ \operatorname{osL}(F) = \sup_{x \in C} \mu(DF(x)) \]
    on $C$ (\cref{def:oneSidedLipschitz} and \cref{def:logNorm}). -/)
  (proof := /-- For a real $b$, $\operatorname{osL}(F) \le b$ on $C$ if and only if
    $\pair{F(x) - F(y)}{x - y} \le b \|x - y\|^2$ on $C$ for the pairing of the norm
    (\cref{thm:oneSidedLipschitz-le-iff}), which holds if and only if $\mu(DF(x)) \le b$ on $C$
    (\cref{thm:regularPairing-logNorm-fderiv-le-iff}).  Two extended reals with the same real
    upper bounds are equal. -/)]
theorem oneSidedLipschitz_eq_iSup_logNorm (hCo : IsOpen C) (hCc : Convex ℝ C)
    (hF : ∀ x ∈ C, HasFDerivAt F (DF x) x) :
    osL F on C = ⨆ x ∈ C, (μ (DF x) : EReal) := by
  have h := (RegularPairing.ofNorm E).logNorm_fderiv_le_iff hCo hCc hF
  refine le_antisymm (EReal.le_of_forall_lt_iff_le.1 fun b hb => ?_) (iSup₂_le fun x hx => ?_)
  · -- `μ (DF) < b` on `C` gives the pairing bound with `b`
    exact (oneSidedLipschitz_le_iff b).2 <| (h b).1 fun x hx =>
      EReal.coe_le_coe_iff.1 ((le_iSup₂ (f := fun x _ => (μ (DF x) : EReal)) x hx).trans hb.le)
  · -- every real `b > osL` bounds the pairing, hence `μ (DF x) ≤ b`
    refine EReal.le_of_forall_lt_iff_le.1 fun b hb => EReal.coe_le_coe_iff.2 ?_
    exact (h b).2 ((oneSidedLipschitz_le_iff b).1 hb.le) x hx

/-- **The Jacobian test as a bound**: on an open convex set, for `F` differentiable on `C`,
`osL F on C ≤ b` iff `μ(DF(x)) ≤ b` for all `x ∈ C`. -/
theorem oneSidedLipschitz_le_iff_logNorm_le (hCo : IsOpen C) (hCc : Convex ℝ C)
    (hF : ∀ x ∈ C, HasFDerivAt F (DF x) x) (b : ℝ) :
    osL F on C ≤ b ↔ ∀ x ∈ C, μ (DF x) ≤ b := by
  simp [oneSidedLipschitz_eq_iSup_logNorm hCo hCc hF]

omit [Nontrivial E] in
/-- **The Jacobian test for `Lip`**: on a convex set `C` with nonempty interior, for `F`
differentiable at every point of `C` with derivative `DF` continuous on `C`,
`Lip F on C = sup_{x ∈ C} ‖DF(x)‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 4.6,
equation (4.16). -/
@[blueprint "ctds:eq:Lip:norm-Jacobian"
  (title := "Minimal Lipschitz constant of a continuously differentiable map")
  (statement := /-- Let $C \subseteq E$ be convex with nonempty interior, and let
    $F : E \to E$ be differentiable at every point of $C$, with derivative $DF$ continuous on
    $C$.  Then, with $+\infty$ allowed,
    \[ \operatorname{Lip}(F) = \sup_{x \in C} \|DF(x)\| \]
    on $C$ (\cref{def:lipschitzConstant}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~4.6,
    equation~(4.16). -/)
  (proof := /-- Upper bound: let $M = \sup_{w \in C} \|DF(w)\|$; there is nothing to prove if
    $M = +\infty$.  Otherwise, since $C$ is convex and $\|DF(w)\| \le M$ on $C$, the mean value
    inequality gives $\|F(x) - F(y)\| \le M \|x - y\|$ for all $x, y \in C$.  Lower bound: for
    $y$ in the interior of $C$ and $\|v\| = 1$, $y + h v \in C$ for small $h > 0$, and
    $\operatorname{Lip}(F) \ge \|F(y + h v) - F(y)\| / h \to \|DF(y) v\|$; the supremum over unit
    $v$ gives $\operatorname{Lip}(F) \ge \|DF(y)\|$.  The interior of a convex set with nonempty
    interior is dense in it, and $DF$ is continuous, so the bound holds at every $y \in C$. -/)]
theorem lipschitzConstant_eq_iSup_norm (hCc : Convex ℝ C) (hCi : (interior C).Nonempty)
    (hF : ∀ x ∈ C, HasFDerivAt F (DF x) x) (hDF : ContinuousOn DF C) :
    Lip F on C = ⨆ x ∈ C, ENNReal.ofReal ‖DF x‖ := by
  refine le_antisymm ?_ (iSup₂_le fun x hx => ?_)
  · -- upper bound: the mean value inequality on the convex set `C`, with `‖DF‖ ≤ M` on `C`
    set M := ⨆ x ∈ C, ENNReal.ofReal ‖DF x‖
    rcases eq_or_ne M ⊤ with hM | hM
    · simp [hM]
    rw [← ENNReal.coe_toNNReal hM, lipschitzConstant_le_iff]
    refine hCc.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun x hx => (hF x hx).hasFDerivWithinAt) fun x hx => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, ENNReal.coe_toNNReal_eq_toReal,
      ← ENNReal.ofReal_le_iff_le_toReal hM]
    exact le_iSup₂ (f := fun x _ => ENNReal.ofReal ‖DF x‖) x hx
  · -- lower bound: a finite `Lip F on C = K` bounds `‖DF y‖ ≤ K` at interior points `y`
    rcases eq_or_ne (Lip F on C) ⊤ with hL | hL
    · simp [hL]
    rw [← ENNReal.ofReal_toReal hL]
    refine ENNReal.ofReal_le_ofReal ?_
    have hint : ∀ y ∈ interior C, ‖DF y‖ ≤ (Lip F on C).toReal := fun y hy =>
      (hF y (interior_subset hy)).le_of_lipschitzOn (mem_interior_iff_mem_nhds.1 hy)
        (lipschitzOnWith_lipschitzConstant hL)
    -- the interior is dense in `C`, and `DF` is continuous on `C`
    exact ContinuousWithinAt.closure_le (hCc.subset_closure_interior hCi hx)
      (((hDF x hx).mono interior_subset).norm) continuousWithinAt_const hint

/-- **The Jacobian test for `osL`, for every regular pairing**: on a convex set `C` with nonempty
interior, for `F` differentiable at every point of `C` with derivative `DF` continuous on `C`,
`p.oneSidedLipschitz C F = sup_{x ∈ C} μ(DF(x))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 4.6,
equation (4.17). -/
@[blueprint "ctds:eq:osLip:norm-Jacobian"
  (title := "One-sided Lipschitz constant of a continuously differentiable map")
  (statement := /-- Let $E$ be a nontrivial real normed space with a regular pairing
    (\cref{def:regularPairing}), $C \subseteq E$ convex with nonempty interior, and
    $F : E \to E$ differentiable at every point of $C$, with derivative $DF$ continuous on $C$.
    Then, with $+\infty$ allowed,
    \[ \operatorname{osL}(F) = \sup_{x \in C} \mu(DF(x)) \]
    on $C$ (\cref{ctds:eq:osLip} and \cref{def:logNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~4.6,
    equation~(4.17). -/)
  (proof := /-- Fix a real $b$.  The bound $\mu(DF(x)) \le b$ for all $x \in C$ and the bound
    $\pair{F(x) - F(y)}{x - y} \le b \|x - y\|^2$ for all $x, y \in C$ are each equivalent to the
    same bound on the interior $C^\circ$ of $C$, an open convex set, where the two are equivalent
    by \cref{thm:regularPairing-logNorm-fderiv-le-iff}.  Since $\operatorname{osL}(F) \le b$ is the
    pairing bound on $C$ (\cref{thm:regularPairing-oneSidedLipschitz-le-iff}), both sides have the
    same real upper bounds, so they are equal.

    The Jacobian bound: $x \mapsto \mu(DF(x))$ is continuous on $C$, by continuity of $DF$ and of
    the log norm (\cref{lem:abs-logNorm-sub-logNorm-le}), and the interior of a convex set with
    nonempty interior is dense in it, so a bound on $C^\circ$ holds on $C$.

    The pairing bound: let $x, y \in C$ and $z \in C^\circ$.  For $t \in (0, 1)$ the points
    $x_t = x + t (z - x)$ and $y_t = y + t (z - y)$ lie in $C^\circ$, and
    $x_t - y_t = (1 - t)(x - y)$.  The bound at $x_t, y_t$, with homogeneity of the pairing in its
    second argument, gives $\pair{F(x_t) - F(y_t)}{x - y} \le (1 - t) b \|x - y\|^2$.  As
    $t \to 0^+$, $F(x_t) - F(y_t) \to F(x) - F(y)$, since $F$ is differentiable, hence continuous,
    at $x$ and $y$; the pairing is continuous in its first argument
    (\cref{lem:regularPairing-continuous-left}), so
    $\pair{F(x) - F(y)}{x - y} \le b \|x - y\|^2$. -/)]
theorem RegularPairing.oneSidedLipschitz_eq_iSup_logNorm (p : RegularPairing E)
    (hCc : Convex ℝ C) (hCi : (interior C).Nonempty)
    (hF : ∀ x ∈ C, HasFDerivAt F (DF x) x) (hDF : ContinuousOn DF C) :
    p.oneSidedLipschitz C F = ⨆ x ∈ C, (μ (DF x) : EReal) := by
  -- for a real `b`, the Jacobian bound on `C` and the pairing bound on `C` are both equivalent to
  -- their restrictions to the interior, an open convex set where the Jacobian test applies
  have key (b : ℝ) : (∀ x ∈ C, μ (DF x) ≤ b) ↔
      ∀ x ∈ C, ∀ y ∈ C, ⟦F x - F y; x - y⟧_p ≤ b * ‖x - y‖ ^ 2 := by
    have hint := p.logNorm_fderiv_le_iff isOpen_interior hCc.interior
      (fun x hx => hF x (interior_subset hx)) b
    constructor
    · intro hb x hx y hy
      have h := hint.1 fun x hx => hb x (interior_subset hx)
      -- move `x` and `y` towards an interior point `z`: for `t ∈ (0, 1)` the points
      -- `x + t (z - x)` and `y + t (z - y)` are interior, with difference `(1 - t) (x - y)`
      obtain ⟨z, hz⟩ := hCi
      -- `F` is continuous at `x` and `y`, and the pairing in its first argument
      have hlim : Tendsto (fun t : ℝ => ⟦F (x + t • (z - x)) - F (y + t • (z - y)); x - y⟧_p)
          (𝓝[>] 0) (𝓝 ⟦F x - F y; x - y⟧_p) :=
        ((p.continuous_left (x - y)).tendsto _).comp
          (((hF x hx).continuousAt.tendsto_add_smul_sub z).sub
            ((hF y hy).continuousAt.tendsto_add_smul_sub z))
      refine le_of_tendsto_of_tendsto hlim (tendsto_one_sub_mul _) ?_
      filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      have hxy := h _ (hCc.add_smul_sub_mem_interior hx hz ⟨ht.1, ht.2.le⟩)
        _ (hCc.add_smul_sub_mem_interior hy hz ⟨ht.1, ht.2.le⟩)
      have h1t : 0 < 1 - t := sub_pos.2 ht.2
      rw [show x + t • (z - x) - (y + t • (z - y)) = (1 - t) • (x - y) by module,
        p.smul_right _ h1t.le, norm_smul, Real.norm_of_nonneg h1t.le] at hxy
      exact le_of_mul_le_mul_left (hxy.trans_eq (by ring)) h1t
    · -- `μ ∘ DF` is continuous on `C`, at most `b` on the interior, which is dense in `C`
      intro hb x hx
      have h := hint.2 fun x hx y hy => hb x (interior_subset hx) y (interior_subset hy)
      have hμ := ((lipschitzWith_logNorm.continuous.comp_continuousOn hDF) x hx).mono
        interior_subset
      exact isClosed_Iic.closure_subset
        (hμ.mem_closure (hCc.subset_closure_interior hCi hx) fun y hy => h y hy)
  -- the two sides have the same real upper bounds
  refine EReal.eq_of_forall_le_coe_iff fun b => ?_
  simp only [p.oneSidedLipschitz_le_iff, iSup₂_le_iff, EReal.coe_le_coe_iff, key]

end Jacobian

/-- **A negative log norm at a point persists nearby**: if `F` is continuously differentiable
near `x⋆` and `μ(DF(x⋆)) < 0`, then `osL(F) ≤ -c` on some open ball `B(x⋆, r)`, for some
`c > 0` and `r > 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 6.8 (iii). -/
@[blueprint "ctds:rem:convergence:iii:neighborhood"
  (title := "A negative log norm at a point persists nearby")
  (latexEnv := "lemma")
  (statement := /-- Let $F : E \to E$ be continuously differentiable near $x^\star$, with
    $\mu(DF(x^\star)) < 0$ (\cref{def:logNorm}).  Then there are $c > 0$ and $r > 0$ such that
    $\operatorname{osL}(F) \le -c$ on the open ball $B(x^\star, r)$
    (\cref{def:oneSidedLipschitz}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~6.8~(iii). -/)
  (proof := /-- If $E = \{0\}$, $\operatorname{osL}(F) = -\infty$ on every set, and any $c, r > 0$
    do.  Otherwise let $c = -\mu(DF(x^\star))/2 > 0$.  On a neighborhood of $x^\star$, $F$ is
    differentiable with derivative $DF$ continuous at $x^\star$.  Since
    $|\mu(A) - \mu(B)| \le \|A - B\|$ (\cref{lem:abs-logNorm-sub-logNorm-le}), there is $r > 0$
    such that $F$ is differentiable on $B(x^\star, r)$ and $\mu(DF(x)) \le -c$ there.  The ball
    is open and convex, so the Jacobian test (\cref{thm:oneSidedLipschitz-eq-iSup-logNorm})
    gives $\operatorname{osL}(F) \le -c$ on it. -/)]
theorem exists_oneSidedLipschitz_ball_le_of_logNorm_fderiv_neg {xstar : E}
    (hF₁ : ContDiffAt ℝ 1 F xstar)
    (hμ : μ (fderiv ℝ F xstar) < 0) :
    ∃ c > 0, ∃ r > 0, osL F on (Metric.ball xstar r) ≤ ((-c : ℝ) : EReal) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨1, one_pos, 1, one_pos, oneSidedLipschitz_le_of_forall fun x _ y _ hxy =>
      absurd (Subsingleton.elim x y) hxy⟩
  -- near `x⋆`, `F` has a derivative `f'`, continuous at `x⋆`, with `f'(x⋆) = DF(x⋆)`
  obtain ⟨f', ⟨u, hu, hf'⟩, hcont⟩ :=
    contDiffAt_succ_iff_hasFDerivAt.1 (by simpa using hF₁ : ContDiffAt ℝ (0 + 1) F xstar)
  have hf'x : f' xstar = fderiv ℝ F xstar := (hf' xstar (mem_of_mem_nhds hu)).fderiv.symm
  -- `μ(f'(x)) → μ(DF(x⋆)) < -c` with `c = -μ(DF(x⋆))/2`
  set c := -μ (fderiv ℝ F xstar) / 2 with hc
  have hlim : Tendsto (fun x => μ (f' x)) (𝓝 xstar) (𝓝 (μ (fderiv ℝ F xstar))) :=
    hf'x ▸ (lipschitzWith_logNorm.continuous.tendsto _).comp hcont.continuousAt.tendsto
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hlim.eventually (gt_mem_nhds (by linarith : μ (fderiv ℝ F xstar) < -c))).and hu)
  -- the Jacobian test on the open convex ball
  refine ⟨c, by linarith, r, hr, ?_⟩
  exact (oneSidedLipschitz_le_iff_logNorm_le Metric.isOpen_ball (convex_ball xstar r)
    (fun x hx => hf' x (hball x hx).2) _).2 fun x hx => (hball x hx).1.le


/-! #### Properties -/

/-- **Positive homogeneity of `osL`**: `osL(a F) = |a| osL(sign(a) F)` on a set with two points
or more.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 4.7 (OL1). -/
@[blueprint "ctds:eq:osLip:scaling"
  (title := "Positive homogeneity of the one-sided Lipschitz constant")
  (latexEnv := "lemma")
  (statement := /-- For a regular pairing (\cref{def:regularPairing}), a set $C$ with two points
    or more, $F : E \to E$ and $a \in \mathbb{R}$, the one-sided Lipschitz constants on $C$
    (\cref{ctds:eq:osLip}) satisfy
    $\operatorname{osL}(a F) = |a| \operatorname{osL}(\operatorname{sign}(a) F)$, with
    $\operatorname{sign}(0) = 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~4.7
    (OL1). -/)
  (proof := /-- For $a > 0$, each quotient of $\operatorname{osL}(a F)$ is $a$ times that of
    $\operatorname{osL}(F)$, by positive homogeneity of the pairing in its first argument.  For
    $a < 0$, write $a F = |a| (-F)$.  For $a = 0$ both sides are $0$, since $C$ has two
    distinct points. -/)]
theorem RegularPairing.oneSidedLipschitz_smul (p : RegularPairing E) (hC : C.Nontrivial)
    (a : ℝ) :
    p.oneSidedLipschitz C (a • F) =
      ((|a| : ℝ) : EReal) * p.oneSidedLipschitz C (Real.sign a • F) := by
  -- `osL (c G) ≤ c osL G` for `c ≥ 0`, quotient by quotient, by homogeneity of the pairing
  have hle (G : E → E) {c : ℝ} (hc : 0 ≤ c) :
      p.oneSidedLipschitz C (c • G) ≤ (c : EReal) * p.oneSidedLipschitz C G := by
    refine p.oneSidedLipschitz_le_of_forall fun x hx y hy hxy => ?_
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, p.smul_left c hc, mul_div_assoc,
      EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left (p.le_oneSidedLipschitz hx hy hxy) (EReal.coe_nonneg.2 hc)
  -- for `c > 0`, equality: `osL G = osL (c⁻¹ (c G)) ≤ c⁻¹ osL (c G)`
  have hpos (G : E → E) {c : ℝ} (hc : 0 < c) :
      p.oneSidedLipschitz C (c • G) = (c : EReal) * p.oneSidedLipschitz C G := by
    refine le_antisymm (hle G hc.le) ?_
    have h := hle (c • G) (inv_nonneg.2 hc.le)
    rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h
    calc (c : EReal) * p.oneSidedLipschitz C G
        ≤ (c : EReal) * ((c⁻¹ : ℝ) * p.oneSidedLipschitz C (c • G)) :=
          mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.2 hc.le)
      _ = p.oneSidedLipschitz C (c • G) := by
          rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc.ne', EReal.coe_one, one_mul]
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · -- `a < 0`: `a F = |a| (-F)`
    rw [Real.sign_of_neg ha, abs_of_neg ha, ← hpos _ (neg_pos.2 ha), smul_smul]
    congr 2
    ring
  · -- `a = 0`: every quotient of `osL 0` is `0`, and `C` has two distinct points
    rw [Real.sign_zero, abs_zero, EReal.coe_zero, zero_mul]
    obtain ⟨x, hx, y, hy, hxy⟩ := hC
    exact le_antisymm (p.oneSidedLipschitz_le_of_forall fun _ _ _ _ _ => by simp)
      (le_trans (by simp) (p.le_oneSidedLipschitz hx hy hxy))
  · -- `a > 0`
    rw [Real.sign_of_pos ha, abs_of_pos ha, one_smul, hpos F ha]

/-- **Subadditivity of `osL`**: `osL(F + G) ≤ osL(F) + osL(G)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 4.7 (OL2). -/
@[blueprint "ctds:eq:osLip:subadd"
  (title := "Subadditivity of the one-sided Lipschitz constant")
  (latexEnv := "lemma")
  (statement := /-- For a regular pairing (\cref{def:regularPairing}) and $F, G : E \to E$, the
    one-sided Lipschitz constants on $C$ (\cref{ctds:eq:osLip}) satisfy
    $\operatorname{osL}(F + G) \le \operatorname{osL}(F) + \operatorname{osL}(G)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~4.7
    (OL2). -/)
  (proof := /-- Subadditivity of the pairing in its first argument at the increments
    $F(x) - F(y)$ and $G(x) - G(y)$ bounds each quotient of $\operatorname{osL}(F + G)$ by the sum
    of the corresponding quotients. -/)]
theorem RegularPairing.oneSidedLipschitz_add_le (p : RegularPairing E) :
    p.oneSidedLipschitz C (F + G) ≤ p.oneSidedLipschitz C F + p.oneSidedLipschitz C G := by
  refine p.oneSidedLipschitz_le_of_forall fun x hx y hy hxy => ?_
  calc ((⟦(F + G) x - (F + G) y; x - y⟧_p / ‖x - y‖ ^ 2 : ℝ) : EReal)
      ≤ ((⟦F x - F y; x - y⟧_p / ‖x - y‖ ^ 2 : ℝ) : EReal) +
          ((⟦G x - G y; x - y⟧_p / ‖x - y‖ ^ 2 : ℝ) : EReal) := by
        -- subadditivity of the pairing at the increments `F x - F y` and `G x - G y`
        rw [← EReal.coe_add, EReal.coe_le_coe_iff, ← add_div, Pi.add_apply, Pi.add_apply,
          add_sub_add_comm]
        gcongr
        exact p.add_left_le _ _ _
    _ ≤ p.oneSidedLipschitz C F + p.oneSidedLipschitz C G :=
        add_le_add (p.le_oneSidedLipschitz hx hy hxy) (p.le_oneSidedLipschitz hx hy hxy)

/-- **Translation property of `osL`**: `osL(F + a id) = osL(F) + a`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 4.7 (OL3). -/
@[blueprint "ctds:eq:osLip:translation"
  (title := "Translation property of the one-sided Lipschitz constant")
  (latexEnv := "lemma")
  (statement := /-- For a regular pairing (\cref{def:regularPairing}), $F : E \to E$ and
    $a \in \mathbb{R}$, the one-sided Lipschitz constants on $C$ (\cref{ctds:eq:osLip}) satisfy
    $\operatorname{osL}(F + a \operatorname{id}) = \operatorname{osL}(F) + a$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~4.7
    (OL3). -/)
  (proof := /-- By partial linearity (\cref{lem:regularPairing-add-smul-self}),
    $\pair{F(x) - F(y) + a(x - y)}{x - y} = \pair{F(x) - F(y)}{x - y} + a \|x - y\|^2$, so each
    quotient increases by $a$. -/)]
theorem RegularPairing.oneSidedLipschitz_add_smul_id (p : RegularPairing E) (a : ℝ) :
    p.oneSidedLipschitz C (fun x => F x + a • x) = p.oneSidedLipschitz C F + a := by
  -- `osL (G + c id) ≤ osL G + c`, quotient by quotient, by partial linearity of the pairing
  have hle (G : E → E) (c : ℝ) :
      p.oneSidedLipschitz C (fun x => G x + c • x) ≤ p.oneSidedLipschitz C G + c := by
    refine p.oneSidedLipschitz_le_of_forall fun x hx y hy hxy => ?_
    rw [show G x + c • x - (G y + c • y) = G x - G y + c • (x - y) by rw [smul_sub]; abel,
      p.add_smul_self, add_div,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hxy))),
      EReal.coe_add]
    exact add_le_add (p.le_oneSidedLipschitz hx hy hxy) le_rfl
  refine le_antisymm (hle F a) ?_
  -- the reverse: `F = (F + a id) - a id`
  have h := hle (fun x => F x + a • x) (-a)
  simp only [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero] at h
  calc p.oneSidedLipschitz C F + a
      ≤ p.oneSidedLipschitz C (fun x => F x + a • x) + ((-a : ℝ) : EReal) + a :=
        add_le_add h le_rfl
    _ = p.oneSidedLipschitz C (fun x => F x + a • x) := by
        rw [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero]

/-- **`osL` ignores constant offsets**: `osL (fun x => F x + d) on C = osL F on C`. -/
@[blueprint "lem:oneSidedLipschitz-add-const"
  (title := "The one-sided Lipschitz constant ignores constant offsets")
  (latexEnv := "lemma")
  (statement := /-- For $F : E \to E$, $d \in E$ and $C \subseteq E$, the one-sided Lipschitz
    constants on $C$ (\cref{def:oneSidedLipschitz}) satisfy
    $\operatorname{osL}(F + d) = \operatorname{osL}(F)$. -/)
  (proof := /-- The offset cancels from every increment:
    $(F(x) + d) - (F(y) + d) = F(x) - F(y)$. -/)]
theorem oneSidedLipschitz_add_const (d : E) :
    osL (fun x => F x + d) on C = osL F on C := by
  simp only [oneSidedLipschitz, RegularPairing.oneSidedLipschitz, add_sub_add_right_eq_sub]

/-- **Lower bound property of `osL`**: `‖F x - F y‖ ≥ max {-osL(F), -osL(-F)} ‖x - y‖` on `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 4.7 (OL4). -/
@[blueprint "ctds:eq:osLip:lower-bound"
  (title := "Lower bound property of the one-sided Lipschitz constant")
  (latexEnv := "lemma")
  (statement := /-- For a regular pairing (\cref{def:regularPairing}), $F : E \to E$ and
    $x, y \in C$, the one-sided Lipschitz constants on $C$ (\cref{ctds:eq:osLip}) satisfy
    \[ \|F(x) - F(y)\| \ge \max\{-\operatorname{osL}(F), -\operatorname{osL}(-F)\} \|x - y\|, \]
    in $\mathbb{R} \cup \{\pm\infty\}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~4.7
    (OL4). -/)
  (proof := /-- For $x \ne y$, the two-sided Cauchy--Schwarz inequality
    (\cref{lem:regularPairing-abs-le-norm-mul-norm}) gives
    $-\|F(x) - F(y)\| \|x - y\| \le \pair{\pm(F(x) - F(y))}{x - y}
      \le \operatorname{osL}(\pm F) \|x - y\|^2$; divide by $\|x - y\|$.  At $x = y$ both sides
    vanish. -/)]
theorem RegularPairing.oneSidedLipschitz_lower_bound (p : RegularPairing E)
    {x y : E}
    (hx : x ∈ C) (hy : y ∈ C) :
    (-p.oneSidedLipschitz C F ⊔ -p.oneSidedLipschitz C (-F)) * ((‖x - y‖ : ℝ) : EReal) ≤
      ((‖F x - F y‖ : ℝ) : EReal) := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  -- for each map `G`: `-osL(G) ‖x - y‖ ≤ ‖G x - G y‖`
  have hG (G : E → E) :
      -p.oneSidedLipschitz C G * ((‖x - y‖ : ℝ) : EReal) ≤ ((‖G x - G y‖ : ℝ) : EReal) := by
    -- by Cauchy–Schwarz, the quotient at `x, y` is at least `-‖G x - G y‖ / ‖x - y‖`
    have hq : ((-(‖G x - G y‖ / ‖x - y‖) : ℝ) : EReal) ≤ p.oneSidedLipschitz C G := by
      refine le_trans ?_ (p.le_oneSidedLipschitz hx hy hxy)
      rw [EReal.coe_le_coe_iff, le_div_iff₀ (pow_pos hr 2)]
      calc -(‖G x - G y‖ / ‖x - y‖) * ‖x - y‖ ^ 2 = -(‖G x - G y‖ * ‖x - y‖) := by
            field_simp
        _ ≤ ⟦G x - G y; x - y⟧_p := (abs_le.1 (p.abs_le_norm_mul_norm _ _)).1
    calc -p.oneSidedLipschitz C G * ((‖x - y‖ : ℝ) : EReal)
        ≤ ((‖G x - G y‖ / ‖x - y‖ : ℝ) : EReal) * ((‖x - y‖ : ℝ) : EReal) :=
          mul_le_mul_of_nonneg_right (EReal.neg_le.2 (by rwa [← EReal.coe_neg]))
            (EReal.coe_nonneg.2 hr.le)
      _ = ((‖G x - G y‖ : ℝ) : EReal) := by rw [← EReal.coe_mul, div_mul_cancel₀ _ hr.ne']
  rcases le_total (-p.oneSidedLipschitz C F) (-p.oneSidedLipschitz C (-F)) with h | h
  · -- `G = -F` has the same increments up to sign
    rw [sup_eq_right.2 h]
    simpa only [Pi.neg_apply, neg_sub_neg, norm_sub_rev (F y)] using hG (-F)
  · rw [sup_eq_left.2 h]
    exact hG F

/-- **Perturbation property of `osL`**: `osL(F) ≤ osL(G) + Lip(F - G)`; with `F` and `G`
exchanged, `|osL(F) - osL(G)| ≤ Lip(F - G)` whenever the constants are finite.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 4.7 (OL5). -/
@[blueprint "ctds:eq:osLip:difference-Lip"
  (title := "Perturbation property of the one-sided Lipschitz constant")
  (latexEnv := "lemma")
  (statement := /-- For a regular pairing (\cref{def:regularPairing}) and $F, G : E \to E$, the
    one-sided Lipschitz constants (\cref{ctds:eq:osLip}) and the minimal Lipschitz constant
    (\cref{def:lipschitzConstant}) on $C$ satisfy
    \[ \operatorname{osL}(F) \le \operatorname{osL}(G) + \operatorname{Lip}(F - G), \]
    in $\mathbb{R} \cup \{\pm\infty\}$.  Exchanging $F$ and $G$, with
    $\operatorname{Lip}(G - F) = \operatorname{Lip}(F - G)$ (\cref{ctds:eq:Lip:homogeneity} with
    $a = -1$), gives
    $|\operatorname{osL}(F) - \operatorname{osL}(G)| \le \operatorname{Lip}(F - G)$ when both
    one-sided Lipschitz constants are finite.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~4.7
    (OL5). -/)
  (proof := /-- Write $F = G + (F - G)$.  Subadditivity (\cref{ctds:eq:osLip:subadd}) and the
    comparison with the Lipschitz constant (\cref{ctds:eq:osLip:product}) give
    $\operatorname{osL}(F) \le \operatorname{osL}(G) + \operatorname{osL}(F - G)
      \le \operatorname{osL}(G) + \operatorname{Lip}(F - G)$.  On a set with fewer than two
    points, $\operatorname{osL}(F) = -\infty$. -/)]
theorem RegularPairing.oneSidedLipschitz_le_add_lipschitzConstant (p : RegularPairing E) :
    p.oneSidedLipschitz C F ≤ p.oneSidedLipschitz C G + ((Lip (F - G) on C : ℝ≥0∞) : EReal) := by
  rcases C.subsingleton_or_nontrivial with hC | hC
  · -- fewer than two points: `osL(F) = -∞`
    exact p.oneSidedLipschitz_le_of_forall fun x hx y hy hxy => absurd (hC hx hy) hxy
  -- `F = G + (F - G)`: subadditivity, then `osL(F - G) ≤ Lip(F - G)`
  calc p.oneSidedLipschitz C F = p.oneSidedLipschitz C (G + (F - G)) := by rw [add_sub_cancel]
    _ ≤ p.oneSidedLipschitz C G + p.oneSidedLipschitz C (F - G) := p.oneSidedLipschitz_add_le
    _ ≤ p.oneSidedLipschitz C G + ((Lip (F - G) on C : ℝ≥0∞) : EReal) :=
        add_le_add le_rfl (p.oneSidedLipschitz_mem_Icc_lipschitzConstant hC).2

/-- **Uniform monotonicity, injectivity**: a map with `min (osL F) (osL (-F)) < 0` on `C`, that
is, with `osL(F) < 0` or `osL(-F) < 0`, is injective on `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 4.7 (OL6). -/
@[blueprint "ctds:eq:osLip:Lip-inv-prop:injective"
  (title := "A map with a negative one-sided Lipschitz constant is injective")
  (latexEnv := "lemma")
  (statement := /-- For a regular pairing (\cref{def:regularPairing}) and $F : E \to E$, if
    $\min\{\operatorname{osL}(F), \operatorname{osL}(-F)\} < 0$ on $C$ (\cref{ctds:eq:osLip}),
    then $F$ is injective on $C$.  This covers both $\operatorname{osL}(F) < 0$ and the
    uniformly expanding case $\operatorname{osL}(-F) < 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~4.7
    (OL6). -/)
  (proof := /-- Since $-\min\{\operatorname{osL}(F), \operatorname{osL}(-F)\}
    = \max\{-\operatorname{osL}(F), -\operatorname{osL}(-F)\} > 0$, the lower bound property
    (\cref{ctds:eq:osLip:lower-bound}) gives $\|F(x) - F(y)\| > 0$ for $x \ne y$, so
    $F(x) = F(y)$ forces $x = y$. -/)]
theorem RegularPairing.injOn_of_min_oneSidedLipschitz_neg (p : RegularPairing E)
    (h : min (p.oneSidedLipschitz C F) (p.oneSidedLipschitz C (-F)) < 0) :
    InjOn F C := by
  intro x hx y hy hxy
  by_contra hne
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  -- the lower bound property: `0 < max (-osL F) (-osL (-F)) ‖x - y‖ ≤ ‖F x - F y‖ = 0`
  have hlow := p.oneSidedLipschitz_lower_bound (F := F) hx hy
  have hm : -p.oneSidedLipschitz C F ⊔ -p.oneSidedLipschitz C (-F) =
      -min (p.oneSidedLipschitz C F) (p.oneSidedLipschitz C (-F)) :=
    EReal.neg_strictAnti.antitone.map_min.symm
  rw [hxy, sub_self, norm_zero, EReal.coe_zero, hm] at hlow
  exact (EReal.mul_pos (EReal.neg_pos.2 h) (EReal.coe_pos.2 hr)).not_ge hlow

/-- **Uniform monotonicity, Lipschitz inverse**: if `min (osL F) (osL (-F)) < 0` on `C`, the
inverse of `F` from `F(C)` to `C` satisfies `Lip(F⁻¹) ≤ -1 / min (osL F) (osL (-F))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 4.7 (OL6). -/
@[blueprint "ctds:eq:osLip:Lip-inv-prop:inverse"
  (title := "Uniform monotonicity property of the one-sided Lipschitz constant")
  (latexEnv := "lemma")
  (statement := /-- For a regular pairing (\cref{def:regularPairing}) and $F : E \to E$, if
    $\min\{\operatorname{osL}(F), \operatorname{osL}(-F)\} < 0$ on $C$ (\cref{ctds:eq:osLip}),
    then the inverse $F^{-1} : F(C) \to C$, which exists by
    \cref{ctds:eq:osLip:Lip-inv-prop:injective}, has minimal Lipschitz constant on $F(C)$
    (\cref{def:lipschitzConstant})
    \[ \operatorname{Lip}(F^{-1})
      \le -\frac{1}{\min\{\operatorname{osL}(F), \operatorname{osL}(-F)\}}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~4.7
    (OL6). -/)
  (proof := /-- For $u = F(x)$ and $v = F(y)$ in $F(C)$, the lower bound property
    (\cref{ctds:eq:osLip:lower-bound}), with
    $\max\{-\operatorname{osL}(F), -\operatorname{osL}(-F)\}
      = -\min\{\operatorname{osL}(F), \operatorname{osL}(-F)\}$, gives
    $\|x - y\| \le -\frac{1}{\min\{\operatorname{osL}(F), \operatorname{osL}(-F)\}} \|u - v\|$.
    -/)]
theorem RegularPairing.lipschitzConstant_invFunOn_le_of_min (p : RegularPairing E)
    (h : min (p.oneSidedLipschitz C F) (p.oneSidedLipschitz C (-F)) < 0) :
    ((Lip (Function.invFunOn F C) on (F '' C) : ℝ≥0∞) : EReal) ≤
      -1 / min (p.oneSidedLipschitz C F) (p.oneSidedLipschitz C (-F)) := by
  rcases C.subsingleton_or_nontrivial with hC | hC
  · -- fewer than two points: `osL(F) = -∞`, so the minimum is `-∞`, and `F(C)` has fewer than
    -- two points, so `Lip(F⁻¹) = 0 = -1 / (-∞)`
    have hbot : p.oneSidedLipschitz C F = ⊥ :=
      le_bot_iff.1 (p.oneSidedLipschitz_le_of_forall fun x hx y hy hxy => absurd (hC hx hy) hxy)
    rw [hbot, min_eq_left bot_le,
      lipschitzConstant_eq_zero_iff.2 fun u hu v hv => by rw [hC.image F hu hv]]
    simp
  -- two points or more: the minimum `l` is a negative real
  have hbot : min (p.oneSidedLipschitz C F) (p.oneSidedLipschitz C (-F)) ≠ ⊥ := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hC
    rcases min_choice (p.oneSidedLipschitz C F) (p.oneSidedLipschitz C (-F)) with hm | hm <;>
      rw [hm] <;>
      exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (p.le_oneSidedLipschitz hx hy hxy)
  set l := (min (p.oneSidedLipschitz C F) (p.oneSidedLipschitz C (-F))).toReal
  have hl : min (p.oneSidedLipschitz C F) (p.oneSidedLipschitz C (-F)) = l :=
    (EReal.coe_toReal (h.trans EReal.zero_lt_top).ne hbot).symm
  have hl0 : l < 0 := EReal.coe_lt_coe_iff.1 (hl ▸ h)
  rw [hl, ← EReal.coe_one, ← EReal.coe_neg, ← EReal.coe_div,
    ← max_eq_left (div_nonneg_of_nonpos (by norm_num) hl0.le), ← EReal.coe_ennreal_ofReal,
    EReal.coe_ennreal_le_coe_ennreal_iff, ENNReal.ofReal, lipschitzConstant_le_iff]
  -- for `u = F x` and `v = F y`, the lower bound gives `-l ‖x - y‖ ≤ ‖F x - F y‖`
  refine LipschitzOnWith.of_dist_le_mul ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have hinv := (p.injOn_of_min_oneSidedLipschitz_neg h).leftInvOn_invFunOn
  rw [hinv hx, hinv hy, Real.coe_toNNReal _ (div_nonneg_of_nonpos (by norm_num) hl0.le),
    dist_eq_norm, dist_eq_norm]
  have hlow := p.oneSidedLipschitz_lower_bound (F := F) hx hy
  have hm : -p.oneSidedLipschitz C F ⊔ -p.oneSidedLipschitz C (-F) =
      -min (p.oneSidedLipschitz C F) (p.oneSidedLipschitz C (-F)) :=
    EReal.neg_strictAnti.antitone.map_min.symm
  rw [hm, hl, ← EReal.coe_neg, ← EReal.coe_mul,
    EReal.coe_le_coe_iff] at hlow
  rw [neg_div, ← div_neg, div_mul_eq_mul_div, one_mul, le_div_iff₀ (neg_pos.2 hl0)]
  linarith

/-- **The distance between curves of a one-sided Lipschitz field**: if `v t` is one-sided
Lipschitz with `b(t)` on `C` for almost every `t`, two absolutely continuous curves, in `C` at
almost every time, with derivatives `v t (x t)` and `v t (y t)` at almost every `t` satisfy
`‖x(t) - y(t)‖ ≤ exp (∫_{t₀}^t b) ‖x(t₀) - y(t₀)‖`, in any norm.  The one-sided Lipschitz
counterpart of Mathlib's `dist_le_of_isIntegralCurveOn_Icc`, for Carathéodory solutions; `b` need
only be integrable. -/
@[blueprint "thm:norm-sub-le-exp-integral-of-oneSidedLipschitz"
  (title := "Distance between curves of a one-sided Lipschitz field")
  (statement := /-- Let $b$ be integrable on $[t_0, t_1]$ and $v : \mathbb{R} \times E \to E$ with
    $\operatorname{osL}(v(t, \cdot)) \le b(t)$ on $C$ (\cref{def:oneSidedLipschitz}) for almost
    every $t \in (t_0, t_1)$.  If $x, y$ are absolutely continuous on $[t_0, t_1]$ and, at almost
    every $t \in (t_0, t_1)$, take values in $C$ and have derivatives $v(t, x(t))$ and
    $v(t, y(t))$, then for $t \in [t_0, t_1]$
    \[ \|x(t) - y(t)\| \le \exp\Bigl( \int_{t_0}^{t} b(\tau) \, d\tau \Bigr)
      \|x(t_0) - y(t_0)\|. \] -/)
  (proof := /-- \cref{thm:norm-le-exp-integral-of-pairing-le} for $x - y$ and the pairing of
    the norm, whose pairing with its derivative is bounded by
    \cref{thm:oneSidedLipschitz-le-iff}. -/)]
theorem norm_sub_le_exp_integral_of_oneSidedLipschitz {v : ℝ → E → E} {b : ℝ → ℝ}
    {x y : ℝ → E} {t₀ t₁ : ℝ} (hb : IntervalIntegrable b MeasureTheory.volume t₀ t₁)
    (hv : ∀ᵐ t, t ∈ Ioo t₀ t₁ → osL (v t) on C ≤ b t)
    (hx : AbsolutelyContinuousOnInterval x t₀ t₁)
    (hx' : ∀ᵐ t, t ∈ Ioo t₀ t₁ → HasDerivAt x (v t (x t)) t)
    (hy : AbsolutelyContinuousOnInterval y t₀ t₁)
    (hy' : ∀ᵐ t, t ∈ Ioo t₀ t₁ → HasDerivAt y (v t (y t)) t)
    (hxC : ∀ᵐ t, t ∈ Ioo t₀ t₁ → x t ∈ C) (hyC : ∀ᵐ t, t ∈ Ioo t₀ t₁ → y t ∈ C) :
    ∀ t ∈ Icc t₀ t₁, ‖x t - y t‖ ≤ Real.exp (∫ τ in t₀..t, b τ) * ‖x t₀ - y t₀‖ :=
  (RegularPairing.ofNorm E).norm_le_exp_integral_of_pairing_le hb (hx.sub hy)
    (by filter_upwards [hx', hy'] with t hxt hyt ht using (hxt ht).sub (hyt ht))
    (by filter_upwards [hv, hxC, hyC] with t hvt hxt hyt ht using
      (oneSidedLipschitz_le_iff (b t)).1 (hvt ht) _ (hxt ht) _ (hyt ht))

end General

/-! ### Inner product spaces -/

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {C : Set E} {F : E → E}

/-- **`osL` on an inner product space**: `osL F on C ≤ b` iff
`⟪F x - F y, x - y⟫ ≤ b ‖x - y‖²` for all `x, y ∈ C`. -/
@[blueprint "thm:oneSidedLipschitz-le-iff-inner"
  (title := "One-sided Lipschitz bounds on an inner product space")
  (statement := /-- On a real inner product space, $\operatorname{osL}(F) \le b$ on $C$
    (\cref{def:oneSidedLipschitz}) if and only if
    $\langle F(x) - F(y), x - y \rangle \le b \|x - y\|^2$ for all $x, y \in C$. -/)
  (proof := /-- The pairing of the norm is the inner product: for $w \ne 0$ the norm is
    differentiable at $w$ with derivative $\langle \cdot, w \rangle / \|w\|$; apply
    \cref{thm:oneSidedLipschitz-le-iff}. -/)]
theorem oneSidedLipschitz_le_iff_inner (b : ℝ) :
    osL F on C ≤ b ↔ ∀ x ∈ C, ∀ y ∈ C, ⟪F x - F y, x - y⟫ ≤ b * ‖x - y‖ ^ 2 := by
  simp only [oneSidedLipschitz_le_iff, RegularPairing.normPairing_eq_inner]

open scoped Gradient in
-- Port: `../predictiveCoding/Research/Foundations/Convex/Strong.lean`,
-- `strongConvexOn_iff_inner_gradient_sub_ge` (line 453), read through
-- `oneSidedLipschitz_le_iff_inner`.
/-- **Strong convexity is strong infinitesimal contractivity of the negative gradient**: for `f`
differentiable at every point of the convex set `C`, `f` is `ν`-strongly convex on `C` if and only
if `osL(-∇f) ≤ -ν` on `C`.  Any real `ν`; `ν = 0` says that `f` is convex if and only if `-∇f` is
infinitesimally nonexpansive on `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 8.1 (C1), (C4). -/
@[blueprint "ctds:lemma:convexity+Demidovich:C1-iff-C4:osL"
  (title := "Strong convexity and strong contractivity of the negative gradient")
  (latexEnv := "lemma")
  (statement := /-- Let $E$ be a real Hilbert space, $C \subseteq E$ convex,
    $f : E \to \mathbb{R}$ differentiable at every point of $C$, and $\nu \in \mathbb{R}$.  Then
    $f$ is strongly convex on $C$ with parameter $\nu$ if and only if
    $\operatorname{osL}(-\nabla f) \le -\nu$ on $C$ (\cref{def:oneSidedLipschitz}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~8.1, (C1) and (C4). -/)
  (proof := /-- By \cref{thm:oneSidedLipschitz-le-iff-inner},
    $\operatorname{osL}(-\nabla f) \le -\nu$ on $C$ is
    $\langle -\nabla f(x) + \nabla f(y), x - y \rangle \le -\nu \|x - y\|^2$ for $x, y \in C$,
    which is the strong monotonicity of the gradient; apply
    \cref{ctds:lemma:convexity+Demidovich:C1-iff-C4}. -/)]
theorem strongConvexOn_iff_oneSidedLipschitz_neg_gradient_le [CompleteSpace E] {f : E → ℝ}
    {ν : ℝ}
    (hC : Convex ℝ C)
    (hd : ∀ x ∈ C, DifferentiableAt ℝ f x) :
    StrongConvexOn C ν f ↔ osL (fun x => -∇ f x) on C ≤ ((-ν : ℝ) : EReal) := by
  rw [strongConvexOn_iff_mul_norm_sub_sq_le_inner_gradient_sub hC hd,
    oneSidedLipschitz_le_iff_inner]
  refine forall₄_congr fun x _ y _ => ?_
  rw [neg_sub_neg, ← neg_sub (∇ f x), inner_neg_left]
  constructor <;> intro h <;> linarith

open scoped Gradient in
/-- **The negative gradient of a strongly convex function is strongly contracting**: if `f` is
`ν`-strongly convex on `C` and differentiable at every point of `C`, then
`osL(-∇f) ≤ -ν` on `C`. -/
@[blueprint "thm:strongConvexOn-oneSidedLipschitz-neg-gradient-le"
  (title := "One-sided Lipschitz bound of a strongly convex negative gradient")
  (statement := /-- Let $E$ be a real Hilbert space and $f$ strongly convex with parameter
    $\nu$ on a convex set $C \subseteq E$ and differentiable at every point of $C$.  Then
    $\operatorname{osL}(-\nabla f) \le -\nu$ on $C$ (\cref{def:oneSidedLipschitz}). -/)
  (proof := /-- The forward direction of
    \cref{ctds:lemma:convexity+Demidovich:C1-iff-C4:osL}. -/)]
theorem StrongConvexOn.oneSidedLipschitz_neg_gradient_le [CompleteSpace E] {f : E → ℝ} {ν : ℝ}
    (hf : StrongConvexOn C ν f)
    (hd : ∀ x ∈ C, DifferentiableAt ℝ f x) :
    osL (fun x => -∇ f x) on C ≤ ((-ν : ℝ) : EReal) :=
  (strongConvexOn_iff_oneSidedLipschitz_neg_gradient_le hf.1 hd).1 hf

end Inner

/-! ### Maps of `ℝⁿ` -/

namespace VectorNorm

open Matrix WithVectorNorm

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {C : Set (n → ℝ)}
  {F : (n → ℝ) → n → ℝ} {J : (n → ℝ) → Matrix n n ℝ}

omit [Fintype n] [DecidableEq n] [Nonempty n] in
/-- The one-sided Lipschitz constant on `ℝⁿ` for a pairing `p` of `ℝⁿ` carrying `N` is the
supremum of `⟦F x - F y; x - y⟧_p / N(x - y)²` over distinct `x, y ∈ C`. -/
theorem _root_.RegularPairing.oneSidedLipschitzVec_eq_iSup {N : VectorNorm ℝ (n → ℝ)}
    (p : RegularPairing (WithVectorNorm N)) :
    p.oneSidedLipschitzVec C F =
      ⨆ (x ∈ C) (y ∈ C) (_ : x ≠ y),
        ((⟦of N (F x - F y); of N (x - y)⟧_p / N (x - y) ^ 2 : ℝ) : EReal) := by
  simp only [RegularPairing.oneSidedLipschitzVec, RegularPairing.oneSidedLipschitz, iSup_image,
    ne_eq, WithVectorNorm.of.injEq, ← of_sub, norm_of]

omit [Fintype n] [DecidableEq n] [Nonempty n] in
/-- The one-sided Lipschitz constant on `ℝⁿ` for a pairing `p` of `ℝⁿ` carrying `N` is at most
`b` iff `⟦F x - F y; x - y⟧_p ≤ b N(x - y)²` for all `x, y ∈ C`. -/
theorem _root_.RegularPairing.oneSidedLipschitzVec_le_iff {N : VectorNorm ℝ (n → ℝ)}
    (p : RegularPairing (WithVectorNorm N)) (b : ℝ) :
    p.oneSidedLipschitzVec C F ≤ b ↔
      ∀ x ∈ C, ∀ y ∈ C, ⟦of N (F x - F y); of N (x - y)⟧_p ≤ b * N (x - y) ^ 2 := by
  rw [RegularPairing.oneSidedLipschitzVec, RegularPairing.oneSidedLipschitz_le_iff]
  simp only [forall_mem_image, ← of_sub, norm_of]

/-- **The Jacobian test in a norm of `ℝⁿ`**: on an open convex set, for `F` differentiable with
Jacobian matrix `J`, the one-sided Lipschitz constant of `F` on `C` in the norm `N` is
`sup_{x ∈ C} μ(J x)`, with `μ` the log norm in `N`. -/
@[blueprint "thm:vectorNorm-oneSidedLipschitz-eq-iSup-logNorm"
  (title := "The Jacobian test in a norm of $\\mathbb{R}^n$")
  (statement := /-- Let $N$ be a norm on $\mathbb{R}^n$ (\cref{def:vectorNorm}),
    $C \subseteq \mathbb{R}^n$ open and convex, and $F$ differentiable on $C$ with Jacobian matrix
    $J$ (\cref{def:hasJacobianAt}).  The one-sided Lipschitz constant
    (\cref{def:vectorNorm-oneSidedLipschitz}) and the log norm (\cref{def:vectorNorm-logNorm}) in
    $N$ satisfy
    \[ \operatorname{osL}(F) = \sup_{x \in C} \mu(J(x)). \] -/)
  (proof := /-- \cref{thm:oneSidedLipschitz-eq-iSup-logNorm} on $\mathbb{R}^n$ carrying $N$
    (\cref{def:withVectorNorm-continuousLinearEquiv}), where the derivative of $F$ is the matrix
    $J(x)$ acting on $\mathbb{R}^n$. -/)]
theorem oneSidedLipschitz_eq_iSup_logNorm (N : VectorNorm ℝ (n → ℝ)) (hCo : IsOpen C)
    (hCc : Convex ℝ C) (hF : ∀ x ∈ C, HasJacobianAt F (J x) x) :
    N.oneSidedLipschitz C F = ⨆ x ∈ C, (N.logNorm (J x) : EReal) := by
  -- the identity of `ℝⁿ`, from the sup norm to `N`, carries the derivative across
  let e := WithVectorNorm.continuousLinearEquiv N
  have key := _root_.oneSidedLipschitz_eq_iSup_logNorm (C := e '' C)
    (F := fun z => e (F (e.symm z)))
    (DF := fun z => (e : (n → ℝ) →L[ℝ] _).comp ((J (e.symm z)).toCLM.comp (e.symm : _ →L[ℝ] n → ℝ)))
    (e.isOpenMap C hCo) (hCc.linear_image e.toLinearEquiv.toLinearMap)
    (by rintro _ ⟨x, hx, rfl⟩; simpa using (hF x hx).conj e)
  rw [iSup_image] at key
  simp only [e.symm_apply_apply] at key
  exact key

/-- **The Jacobian formula on `ℝⁿ` for a regular pairing**: on a convex set `C` with nonempty
interior, for `F` with a Jacobian matrix `J` continuous on `C`, the one-sided Lipschitz constant of
`F` on `C` for a regular pairing `p` of `ℝⁿ` carrying `N` is `sup_{x ∈ C} μ(J x)`, with `μ` the
log norm in `N`. -/
@[blueprint "thm:regularPairing-oneSidedLipschitzVec-eq-iSup-logNorm"
  (title := "The Jacobian formula on $\\mathbb{R}^n$ for a regular pairing")
  (statement := /-- Let $N$ be a norm on $\mathbb{R}^n$ (\cref{def:vectorNorm}),
    $\pair{\cdot}{\cdot}$ a regular pairing (\cref{def:regularPairing}) on $\mathbb{R}^n$
    carrying $N$ (\cref{def:withVectorNorm}), $C \subseteq \mathbb{R}^n$ convex with nonempty
    interior, and $F$ differentiable at every point of $C$ with Jacobian matrix $J$
    (\cref{def:hasJacobianAt}), $J$ continuous on $C$.  The one-sided Lipschitz constant
    (\cref{def:regularPairing-oneSidedLipschitzVec}) of $F$ on $C$ and the log norm
    (\cref{def:vectorNorm-logNorm}) in $N$ satisfy, with $+\infty$ allowed,
    \[ \operatorname{osL}(F) = \sup_{x \in C} \mu(J(x)). \] -/)
  (proof := /-- \cref{ctds:eq:osLip:norm-Jacobian} on $\mathbb{R}^n$ carrying $N$
    (\cref{def:withVectorNorm-continuousLinearEquiv}), where the derivative of $F$ at $x$ is the
    matrix $J(x)$ acting on $\mathbb{R}^n$ (\cref{def:vectorNorm-toContinuousLinearMap}),
    continuous in $x$. -/)]
theorem _root_.RegularPairing.oneSidedLipschitzVec_eq_iSup_logNorm {N : VectorNorm ℝ (n → ℝ)}
    (p : RegularPairing (WithVectorNorm N))
    (hCc : Convex ℝ C)
    (hCi : (interior C).Nonempty)
    (hF : ∀ x ∈ C, HasJacobianAt F (J x) x)
    (hJc : ContinuousOn J C) :
    p.oneSidedLipschitzVec C F = ⨆ x ∈ C, (N.logNorm (J x) : EReal) := by
  -- the identity of `ℝⁿ` onto `ℝⁿ` carrying `N`, under which the derivative of `F` at `x` is
  -- the matrix `J x` acting on `ℝⁿ` carrying `N`
  let e := WithVectorNorm.continuousLinearEquiv N
  have key := p.oneSidedLipschitz_eq_iSup_logNorm (C := e '' C)
    (F := fun z => e (F (e.symm z))) (DF := fun z => N.toContinuousLinearMap (J (e.symm z)))
    (hCc.linear_image e.toLinearEquiv.toLinearMap)
    ((hCi.image e).mono
      ((e.isOpenMap _ isOpen_interior).subset_interior_iff.2 (image_mono interior_subset)))
    (by
      rintro _ ⟨x, hx, rfl⟩
      convert (hF x hx).conj e using 1
      ext z
      rfl)
    (((N.toContinuousLinearMap.toLinearMap).continuous_of_finiteDimensional.comp_continuousOn
      (hJc.comp e.symm.continuous.continuousOn (by
        rintro _ ⟨x, hx, rfl⟩
        simpa using hx))))
  rw [iSup_image] at key
  exact key

omit [Nonempty n] in
/-- **The Jacobian test for `Lip` in a norm of `ℝⁿ`**: on an open convex set, for `F`
differentiable with Jacobian matrix `J`, the minimal Lipschitz constant of `F` on `C` in the norm
`N` is `sup_{x ∈ C} ‖J x‖`, with `‖·‖` the induced norm in `N`. -/
@[blueprint "thm:vectorNorm-lipschitzConstant-eq-iSup-opNorm"
  (title := "The Jacobian test for Lipschitz constants in a norm of $\\mathbb{R}^n$")
  (statement := /-- Let $N$ be a norm on $\mathbb{R}^n$ (\cref{def:vectorNorm}),
    $C \subseteq \mathbb{R}^n$ open and convex, and $F$ differentiable on $C$ with Jacobian matrix
    $J$ (\cref{def:hasJacobianAt}).  The minimal Lipschitz constant
    (\cref{def:vectorNorm-lipschitzConstant}) and the induced norm (\cref{def:vectorNorm-opNorm})
    in $N$ satisfy
    \[ \operatorname{Lip}(F) = \sup_{x \in C} \|J(x)\|. \] -/)
  (proof := /-- On $\mathbb{R}^n$ carrying $N$
    (\cref{def:withVectorNorm-continuousLinearEquiv}), the derivative of $F$ is the matrix
    $J(x)$ acting on $\mathbb{R}^n$, whose operator norm is $\|J(x)\|$.  The upper bound is the
    mean value inequality on the segments of $C$; for the lower bound, $C$ is open, so
    $\operatorname{Lip}(F) \ge \|F(x + h v) - F(x)\| / h \to \|J(x) v\|$ for $\|v\| = 1$.  This
    is \cref{ctds:eq:Lip:norm-Jacobian} without continuity of $J$, which is not needed on an open
    set. -/)]
theorem lipschitzConstant_eq_iSup_opNorm (N : VectorNorm ℝ (n → ℝ)) (hCo : IsOpen C)
    (hCc : Convex ℝ C) (hF : ∀ x ∈ C, HasJacobianAt F (J x) x) :
    N.lipschitzConstant C F = ⨆ x ∈ C, ENNReal.ofReal (N.opNorm (J x)) := by
  -- on `ℝⁿ` carrying `N`, `F` is `z ↦ F z` on the image `e '' C` of `C`, with derivative `J z`
  let e := WithVectorNorm.continuousLinearEquiv N
  have hG (x : n → ℝ) (hx : x ∈ C) :
      HasFDerivAt (fun z => e (F (e.symm z))) (N.toContinuousLinearMap (J x)) (e x) :=
    (hF x hx).conj e
  change Lip (fun z => e (F (e.symm z))) on (e '' C) = _
  refine le_antisymm ?_ (iSup₂_le fun x hx => ?_)
  · -- upper bound: the mean value inequality on the convex set `e '' C`, with `‖J‖ ≤ M` on it
    set M := ⨆ x ∈ C, ENNReal.ofReal (N.opNorm (J x))
    rcases eq_or_ne M ⊤ with hM | hM
    · simp [hM]
    rw [← ENNReal.coe_toNNReal hM, _root_.lipschitzConstant_le_iff]
    have hD : Convex ℝ (e '' C) := hCc.linear_image (e : (n → ℝ) →ₗ[ℝ] WithVectorNorm N)
    refine hD.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (f' := fun z => N.toContinuousLinearMap (J z.vec))
      (by rintro _ ⟨x, hx, rfl⟩; exact (hG x hx).hasFDerivWithinAt) ?_
    rintro _ ⟨x, hx, rfl⟩
    -- `‖J x‖ ≤ M`, in the induced norm `N.opNorm (J x)`
    rw [← NNReal.coe_le_coe, coe_nnNorm, ENNReal.coe_toNNReal_eq_toReal,
      ← ENNReal.ofReal_le_iff_le_toReal hM]
    exact le_iSup₂ (f := fun x _ => ENNReal.ofReal (N.opNorm (J x))) x hx
  · -- lower bound: `e '' C` is open, so a finite `Lip = K` bounds `‖J x‖ ≤ K` at every `x ∈ C`
    rcases eq_or_ne (Lip (fun z => e (F (e.symm z))) on (e '' C)) ⊤ with hL | hL
    · simp [hL]
    rw [← ENNReal.ofReal_toReal hL]
    exact ENNReal.ofReal_le_ofReal ((hG x hx).le_of_lipschitzOn
      ((e.isOpenMap C hCo).mem_nhds (mem_image_of_mem e hx))
      (lipschitzOnWith_lipschitzConstant hL))

/-- **`osL` of an affine map of `ℝⁿ` in a norm**: `osL(x ↦ A x + d) = μ(A)` on `ℝⁿ`, with `μ` the
log norm in `N`. -/
@[blueprint "lem:vectorNorm-oneSidedLipschitz-mulVec-add"
  (title := "One-sided Lipschitz constant of an affine map in a norm of $\\mathbb{R}^n$")
  (latexEnv := "lemma")
  (statement := /-- Let $N$ be a norm on $\mathbb{R}^n$ (\cref{def:vectorNorm}), $n \ge 1$,
    $A \in \mathbb{R}^{n \times n}$ and $d \in \mathbb{R}^n$.  The one-sided Lipschitz constant
    (\cref{def:vectorNorm-oneSidedLipschitz}) of $x \mapsto A x + d$ on $\mathbb{R}^n$ in $N$ is
    the log norm (\cref{def:vectorNorm-logNorm}): $\operatorname{osL}(x \mapsto A x + d) = \mu(A)$.
    -/)
  (proof := /-- \cref{thm:oneSidedLipschitz-affine} on $\mathbb{R}^n$ carrying $N$
    (\cref{def:withVectorNorm}), where $A$ acts as a bounded linear operator. -/)]
theorem oneSidedLipschitz_mulVec_add (N : VectorNorm ℝ (n → ℝ)) (A : Matrix n n ℝ)
    (d : n → ℝ) :
    N.oneSidedLipschitz univ (fun x => A *ᵥ x + d) = N.logNorm A := by
  rw [VectorNorm.oneSidedLipschitz, image_univ_of_surjective (WithVectorNorm.equiv N).surjective,
    VectorNorm.logNorm, ← oneSidedLipschitz_affine]
  rfl

omit [Nonempty n] in
/-- **`Lip` of an affine map of `ℝⁿ` in a norm**: `Lip(x ↦ A x + d) = ‖A‖` on `ℝⁿ`, with `‖·‖` the
induced norm in `N`. -/
@[blueprint "lem:vectorNorm-lipschitzConstant-mulVec-add"
  (title := "Minimal Lipschitz constant of an affine map in a norm of $\\mathbb{R}^n$")
  (latexEnv := "lemma")
  (statement := /-- Let $N$ be a norm on $\mathbb{R}^n$ (\cref{def:vectorNorm}),
    $A \in \mathbb{R}^{n \times n}$ and $d \in \mathbb{R}^n$.  The minimal Lipschitz constant
    (\cref{def:vectorNorm-lipschitzConstant}) of $x \mapsto A x + d$ on $\mathbb{R}^n$ in $N$ is
    the induced norm (\cref{def:vectorNorm-opNorm}):
    $\operatorname{Lip}(x \mapsto A x + d) = \|A\|$. -/)
  (proof := /-- \cref{ctds:exa:Lipschitz-osLip:ii:Lip} on $\mathbb{R}^n$ carrying $N$
    (\cref{def:withVectorNorm}), where $A$ acts as a bounded linear operator. -/)]
theorem lipschitzConstant_mulVec_add (N : VectorNorm ℝ (n → ℝ)) (A : Matrix n n ℝ)
    (d : n → ℝ) :
    N.lipschitzConstant univ (fun x => A *ᵥ x + d) = ENNReal.ofReal (N.opNorm A) := by
  rw [VectorNorm.lipschitzConstant, image_univ_of_surjective (WithVectorNorm.equiv N).surjective,
    VectorNorm.opNorm_def, ← lipschitzConstant_affine]
  rfl

/-- **`osL` in a norm of `ℝⁿ` through any pairing**: on an open convex set, for `F` differentiable
on `C`, the one-sided Lipschitz constant of `F` in the norm `N` is at most `b` iff
`⟦F x - F y; x - y⟧_q ≤ b N(x - y)²` on `C`, for every regular pairing `q` of `N`; with the sign
(ℓ¹) or max (ℓ∞) pairing it is explicit. -/
@[blueprint "thm:vectorNorm-oneSidedLipschitz-weighted-le-iff-pairing"
  (title := "One-sided Lipschitz bounds in a norm through a pairing")
  (statement := /-- Let $N$ be a norm on $\mathbb{R}^n$ (\cref{def:vectorNorm}),
    $\pair{\cdot}{\cdot}$ a regular pairing (\cref{def:regularPairing}) on $\mathbb{R}^n$
    carrying $N$ (\cref{def:withVectorNorm}), for instance the sign pairing
    (\cref{def:regularPairing-sign}) of an $\ell_1$ norm or the max pairing
    (\cref{def:regularPairing-max}) of an $\ell_\infty$ norm, $C$ open and convex and $F$
    differentiable on $C$ with Jacobian matrix $J$ (\cref{def:hasJacobianAt}).  The one-sided
    Lipschitz constant (\cref{def:vectorNorm-oneSidedLipschitz}) of $F$ on $C$ in $N$ is at most
    $b$ if and only if $\pair{F(x) - F(y)}{x - y} \le b \, N(x - y)^2$ for all $x, y \in C$. -/)
  (proof := /-- \cref{thm:vectorNorm-oneSidedLipschitz-eq-iSup-logNorm} and
    \cref{thm:regularPairing-logNorm-fderiv-le-iff} on $\mathbb{R}^n$ carrying $N$
    (\cref{def:withVectorNorm-continuousLinearEquiv}). -/)]
theorem oneSidedLipschitz_le_iff_pairing (N : VectorNorm ℝ (n → ℝ))
    (q : RegularPairing (WithVectorNorm N))
    (hCo : IsOpen C) (hCc : Convex ℝ C)
    (hF : ∀ x ∈ C, HasJacobianAt F (J x) x) (b : ℝ) :
    N.oneSidedLipschitz C F ≤ b ↔ ∀ x ∈ C, ∀ y ∈ C,
      ⟦of N (F x - F y); of N (x - y)⟧_q ≤ b * N (x - y) ^ 2 := by
  -- the identity of `ℝⁿ` onto `ℝⁿ` carrying `N`
  let e := WithVectorNorm.continuousLinearEquiv N
  -- `μ(J x) ≤ b` on `C` is the any-pairing Jacobian test for `e F e⁻¹` on `e C`
  have key := q.logNorm_fderiv_le_iff (C := e '' C)
    (F := fun z => e (F (e.symm z)))
    (DF := fun z => (e : (n → ℝ) →L[ℝ] _).comp ((J (e.symm z)).toCLM.comp (e.symm : _ →L[ℝ] n → ℝ)))
    (e.isOpenMap C hCo) (hCc.linear_image e.toLinearEquiv.toLinearMap)
    (by rintro _ ⟨x, hx, rfl⟩; simpa using (hF x hx).conj e) b
  simp only [forall_mem_image, e.symm_apply_apply, ← map_sub] at key
  rw [oneSidedLipschitz_eq_iSup_logNorm N hCo hCc hF]
  simp only [iSup₂_le_iff, EReal.coe_le_coe_iff]
  exact key

omit [DecidableEq n] [Nonempty n] in
/-- **`osL` in the weighted Euclidean norm as an increment condition**: for `P ≻ 0`, the one-sided
Lipschitz constant of `F` on `C` in `√(xᵀ P x)` is at most `b` iff
`(F x - F y)ᵀ P (x - y) ≤ b (x - y)ᵀ P (x - y)` for all `x, y ∈ C`. -/
@[blueprint "thm:oneSidedLipschitz-weightedEuclidean-le-iff"
  (title := "Weighted Euclidean one-sided Lipschitz bounds")
  (statement := /-- For $P \succ 0$, the one-sided Lipschitz constant
    (\cref{def:vectorNorm-oneSidedLipschitz}) of $F$ on $C$ in the weighted Euclidean norm
    (\cref{def:vectorNorm-weightedEuclidean}) satisfies $\operatorname{osL}_{2,P^{1/2}}(F) \le b$
    if and only if $(F(x) - F(y))^\top P (x - y) \le b \, (x - y)^\top P (x - y)$ for all
    $x, y \in C$. -/)
  (proof := /-- \cref{thm:oneSidedLipschitz-le-iff-inner} in the inner product $x^\top P y$
    (\cref{def:withVectorNorm-innerProductSpace}). -/)]
theorem oneSidedLipschitz_weightedEuclidean_le_iff {P : Matrix n n ℝ} (hP : P.PosDef) (b : ℝ) :
    (weightedEuclidean hP).oneSidedLipschitz C F ≤ b ↔
      ∀ x ∈ C, ∀ y ∈ C, (F x - F y) ⬝ᵥ (P *ᵥ (x - y)) ≤ b * ((x - y) ⬝ᵥ (P *ᵥ (x - y))) := by
  -- the inner-product form in `xᵀ P y`, whose norm squared is `xᵀ P x`
  rw [VectorNorm.oneSidedLipschitz, oneSidedLipschitz_le_iff_inner b]
  simp only [forall_mem_image]
  refine forall₂_congr fun x _ => forall₂_congr fun y _ => ?_
  rw [← real_inner_self_eq_norm_sq, WithVectorNorm.inner_weightedEuclidean,
    WithVectorNorm.inner_weightedEuclidean]
  exact Iff.rfl

/-- A log-norm bound on the Jacobian gives the one-sided Lipschitz bound
`(Q (x - y))ᵀ Q (G x - G y) ≤ β ‖Q (x - y)‖₂²`. -/
@[blueprint "lem:vectorNorm-dotProduct-sub-le-of-logNorm-weighted-le"
  (title := "One-sided Lipschitz bound from a weighted log norm")
  (latexEnv := "lemma")
  (statement := /-- Let $Q \in \mathbb{R}^{d \times d}$ be invertible and
    $G : \mathbb{R}^d \to \mathbb{R}^d$ have the Jacobian $J_G(x)$ at every $x$, with
    $\mu_{2,Q}(J_G(x)) \le \beta$ for all $x$.  Then, for all $x, y \in \mathbb{R}^d$,
    \[ \bigl(Q (x - y)\bigr)^\top Q \bigl(G(x) - G(y)\bigr) \le \beta \|Q (x - y)\|_2^2. \] -/)
  (proof := /-- The one-sided Lipschitz constant of $G$ in $\|Q \cdot\|_2$ is the supremum of
    the log norms of its Jacobian, hence at most $\beta$.  In the weighted Euclidean norm with
    weight $Q^\top Q$, this bound is the stated inequality. -/)]
theorem dotProduct_sub_le_of_logNorm_weighted_le {Q : Matrix n n ℝ} (hQ : IsUnit Q)
    {G : (n → ℝ) → n → ℝ} {JG : (n → ℝ) → Matrix n n ℝ} (hG : ∀ x, HasJacobianAt G (JG x) x)
    {β : ℝ} (hβ : ∀ x, ((lpNorm ℝ 2).weighted hQ).logNorm (JG x) ≤ β) (x y : n → ℝ) :
    (Q *ᵥ (x - y)) ⬝ᵥ (Q *ᵥ (G x - G y)) ≤ β * ((Q *ᵥ (x - y)) ⬝ᵥ (Q *ᵥ (x - y))) := by
  have h := VectorNorm.oneSidedLipschitz_eq_iSup_logNorm ((lpNorm ℝ 2).weighted hQ) isOpen_univ
    convex_univ fun x (_ : x ∈ univ) => hG x
  have hle : ((lpNorm ℝ 2).weighted hQ).oneSidedLipschitz univ G ≤ β := by
    rw [h]
    exact iSup₂_le fun x _ => EReal.coe_le_coe_iff.2 (hβ x)
  rw [weighted_lpNorm_two_eq_weightedEuclidean hQ, oneSidedLipschitz_weightedEuclidean_le_iff]
    at hle
  have := hle x trivial y trivial
  rw [conjTranspose_eq_transpose_of_trivial, ← mulVec_mulVec, dotProduct_mulVec (G x - G y),
    dotProduct_mulVec (x - y), vecMul_transpose, vecMul_transpose] at this
  rwa [dotProduct_comm (Q *ᵥ (x - y))]

end VectorNorm

namespace Matrix

open VectorNorm (weightedEuclidean)

variable {n : Type*} [Fintype n] [DecidableEq n] {C : Set (n → ℝ)}
  {F : (n → ℝ) → n → ℝ} {J : (n → ℝ) → Matrix n n ℝ}

/-! #### Weighted ℓ¹ and ℓ∞ tests along ordered increments -/

/-- **The weighted ℓ¹ test along ordered increments**: on an open convex set, for `F`
differentiable on `C` with Jacobian matrix `J`, `ηᵀ J(x) ≤ b ηᵀ` on `C` iff
`ηᵀ (F x - F y) ≤ b ηᵀ (x - y)` for all
`y ≤ x` in `C`.  For a Metzler `J` and `η > 0`, the left side is
`(weightedL1 hη).logNorm (J x) ≤ b`. -/
@[blueprint "thm:row-test-iff-ordered-increments"
  (title := "Weighted $\\ell_1$ and $\\ell_\\infty$ tests along ordered increments")
  (statement := /-- Let $C \subseteq \mathbb{R}^n$ be open and convex and $F$
    differentiable on $C$ with Jacobian matrix $J$, and let $\eta \in \mathbb{R}^n$ and
    $b \in \mathbb{R}$.  Then
    \[ \eta^\top J(x) \le b \eta^\top \text{ on } C \iff
      \eta^\top (F(x) - F(y)) \le b \eta^\top (x - y) \text{ for all } y \le x \text{ in } C, \]
    \[ J(x) \eta \le b \eta \text{ on } C \iff
      F(y + \beta \eta) - F(y) \le b \beta \eta
      \text{ for all } \beta > 0,\ y, y + \beta\eta \in C. \]
    For a Metzler $J$ and $\eta > 0$, the left sides are $\mu_{1,[\eta]}(J(x)) \le b$ and
    $\mu_{\infty,[\eta]^{-1}}(J(x)) \le b$
    (\cref{thm:logNorm-l1-diagonal-le-iff} and \cref{thm:logNorm-linfty-diagonal-le-iff}). -/)
  (proof := /-- $\Rightarrow$: by the mean value theorem for the real function
    $t \mapsto \eta^\top F(y + t(x - y))$, $\eta^\top (F(x) - F(y)) = \eta^\top J(c)(x - y)$
    for some $c$ on the segment, and $\eta^\top J(c)(x - y) \le b \eta^\top (x - y)$ since
    $x - y \ge 0$; for the second test, apply it to each component $F_i$ along
    $y + t \beta \eta$.  $\Leftarrow$: divide the increment condition at $x = y + h e_j$ (resp.
    $y + \beta \eta$) by $h$ (resp. $\beta$) and let it tend to $0^+$. -/)]
theorem row_le_iff_ordered_increments (η : n → ℝ) (b : ℝ) (hCo : IsOpen C) (hCc : Convex ℝ C)
    (hF : ∀ x ∈ C, HasJacobianAt F (J x) x) :
    (∀ x ∈ C, η ᵥ* J x ≤ b • η) ↔
      ∀ x ∈ C, ∀ y ∈ C, y ≤ x → η ⬝ᵥ (F x - F y) ≤ b * (η ⬝ᵥ (x - y)) := by
  -- `η ⬝ᵥ F` has derivative `v ↦ η ⬝ᵥ J(x) v`
  let ℓ : (n → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ η)
  constructor
  · -- Lagrange's mean value theorem on the segment `[y, x]`, where `x - y ≥ 0`
    intro h x hx y hy hyx
    obtain ⟨z, hz, hmvt⟩ := domain_mvt (f := fun z => η ⬝ᵥ F z)
      (f' := fun z => ℓ.comp (J z).toCLM)
      (fun z hz => (ℓ.hasFDerivAt.comp z (hF z hz)).hasFDerivWithinAt) hCc hy hx
    simp only [ℓ, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      dotProductBilin_apply_apply, toCLM_apply] at hmvt
    rw [dotProduct_sub, hmvt, dotProduct_mulVec, ← smul_eq_mul, ← smul_dotProduct]
    exact dotProduct_le_dotProduct_of_nonneg_right (h z (hCc.segment_subset hy hx hz))
      (sub_nonneg.2 hyx)
  · -- the increment condition at `x + t eⱼ ≥ x`, divided by `t → 0⁺`
    intro h x hx j
    have key := (hF x hx).apply_le_of_increment_le (hCo.mem_nhds hx) ℓ.continuous
      (fun a _ u => by rw [map_smul, smul_eq_mul]) (Pi.single j 1) (c := b * η j)
      fun t ht hmem => by
        have hinc := h _ hmem x hx (le_add_of_nonneg_right
          (smul_nonneg ht.le (Pi.single_nonneg.2 zero_le_one)))
        rw [add_sub_cancel_left, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul] at hinc
        simpa [ℓ, mul_left_comm] using hinc
    -- the `j`-th entry of `ηᵀ J x` is `η ⬝ᵥ (J x).col j`
    have key' : η ⬝ᵥ (J x).col j ≤ b * η j := by
      simpa [ℓ, dotProduct_mulVec, dotProduct_single] using key
    exact key'

/-- **The weighted ℓ∞ test along increments in the direction `η`**: on an open convex set, for `F`
differentiable on `C` with Jacobian matrix `J`, `J(x) η ≤ b η` on `C` iff
`F(y + β η) - F(y) ≤ b β η` whenever `β > 0` and `y, y + β η ∈ C`.  For a Metzler `J` and
`η > 0`, the left side is `(weightedLinfty hη).logNorm (J x) ≤ b`. -/
theorem col_le_iff_increments_along (η : n → ℝ) (b : ℝ) (hCo : IsOpen C) (hCc : Convex ℝ C)
    (hF : ∀ x ∈ C, HasJacobianAt F (J x) x) :
    (∀ x ∈ C, J x *ᵥ η ≤ b • η) ↔
      ∀ y ∈ C, ∀ β > 0, y + β • η ∈ C → F (y + β • η) - F y ≤ (b * β) • η := by
  -- `Fᵢ` has derivative `v ↦ (J(x) v)ᵢ`
  let πᵢ (i : n) : (n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  constructor
  · -- Lagrange's mean value theorem for `Fᵢ` on the segment `[y, y + β η]`
    intro h y hy β hβ hyβ i
    obtain ⟨z, hz, hmvt⟩ := domain_mvt (f := fun z => F z i)
      (f' := fun z => (πᵢ i).comp (J z).toCLM)
      (fun z hz => ((πᵢ i).hasFDerivAt.comp z (hF z hz)).hasFDerivWithinAt) hCc hy hyβ
    simp only [πᵢ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, toCLM_apply,
      add_sub_cancel_left, mulVec_smul, Pi.smul_apply, smul_eq_mul] at hmvt
    have hJ := h z (hCc.segment_subset hy hyβ hz) i
    simp only [Pi.smul_apply, smul_eq_mul] at hJ ⊢
    rw [Pi.sub_apply, hmvt]
    nlinarith
  · -- the increment condition at `x + t η`, divided by `t → 0⁺`
    intro h x hx i
    have key := (hF x hx).apply_le_of_increment_le (hCo.mem_nhds hx) (πᵢ i).continuous
      (fun a _ u => by rw [map_smul, smul_eq_mul]) η (c := b * η i) fun t ht hmem => by
        have hinc := h x hx t ht hmem i
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hinc
        simpa [πᵢ, mul_comm, mul_left_comm] using hinc
    simpa [πᵢ] using key

end Matrix

/-! ### The Demidovich conditions -/

section Demidovich

open Matrix
open VectorNorm (weightedEuclidean)

open scoped MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n] {C : Set (n → ℝ)}
  {F : (n → ℝ) → n → ℝ} {J : (n → ℝ) → Matrix n n ℝ}

/-- **The continuous-time Demidovich equivalence**: on an open convex set, for `F` differentiable
with Jacobian matrix `J` and `P ≻ 0`, the Demidovich condition `P J(x) + J(x)ᵀ P ⪯ 2 b P` on `C`
holds iff the one-sided Lipschitz condition `(F x - F y)ᵀ P (x - y) ≤ b (x - y)ᵀ P (x - y)` holds on
`C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 4.1. -/
@[blueprint "ctds:lemma:Demidovich-ct:ii-iii"
  (title := "Continuous-time Demidovich equivalence")
  (latexEnv := "lemma")
  (statement := /-- Let $C \subseteq \mathbb{R}^n$ be open and convex, $F$ differentiable on $C$
    with Jacobian matrix $J$ (\cref{def:hasJacobianAt}), $P = P^\top \succ 0$ and
    $b \in \mathbb{R}$.  Then
    \[ P J(x) + J(x)^\top P \preceq 2 b P \text{ for all } x \in C \]
    if and only if
    \[ (F(x) - F(y))^\top P (x - y) \le b \, (x - y)^\top P (x - y) \text{ for all }
      x, y \in C. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~4.1. -/)
  (proof := /-- The Demidovich condition at $x$ is $\mu_{2,P^{1/2}}(J(x)) \le b$
    (\cref{thm:logNorm-weightedEuclidean-le-iff-lmi}).  For all $x \in C$ this is
    $\operatorname{osL}_{2,P^{1/2}}(F) \le b$ on $C$
    (\cref{thm:vectorNorm-oneSidedLipschitz-eq-iSup-logNorm}), which is the increment condition
    (\cref{thm:oneSidedLipschitz-weightedEuclidean-le-iff}). -/)]
theorem demidovich_iff_integral_demidovich [Nonempty n] {P : Matrix n n ℝ} (hP : P.PosDef)
    (b : ℝ) (hCo : IsOpen C) (hCc : Convex ℝ C) (hF : ∀ x ∈ C, HasJacobianAt F (J x) x) :
    (∀ x ∈ C, P * J x + (J x)ᵀ * P ≤ (2 * b) • P) ↔
      ∀ x ∈ C, ∀ y ∈ C, (F x - F y) ⬝ᵥ (P *ᵥ (x - y)) ≤ b * ((x - y) ⬝ᵥ (P *ᵥ (x - y))) := by
  -- the Demidovich condition at `x` is `μ_{2,P^½}(J x) ≤ b`, and the supremum of these log norms
  -- over `C` is the one-sided Lipschitz constant in `√(xᵀ P x)`
  rw [← VectorNorm.oneSidedLipschitz_weightedEuclidean_le_iff hP,
    VectorNorm.oneSidedLipschitz_eq_iSup_logNorm _ hCo hCc hF]
  simp only [iSup₂_le_iff, EReal.coe_le_coe_iff, logNorm_weightedEuclidean_le_iff_lmi, add_comm]

/-- **The discrete-time Demidovich equivalence**: on an open convex set, for `F` differentiable
with Jacobian matrix `J`, `P ≻ 0` and `ℓ ≥ 0`, the discrete-time Demidovich condition
`J(x)ᵀ P J(x) ⪯ ℓ² P` on `C` holds iff `F` is Lipschitz on `C` with constant `ℓ` in `√(xᵀ P x)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 4.2. -/
@[blueprint "ctds:lemma:Demidovich-dt:ii-iii"
  (title := "Discrete-time Demidovich equivalence")
  (latexEnv := "lemma")
  (statement := /-- Let $C \subseteq \mathbb{R}^n$ be open and convex, $F$ differentiable on $C$
    with Jacobian matrix $J$ (\cref{def:hasJacobianAt}), $P = P^\top \succ 0$ and $\ell \ge 0$.
    Then
    \[ J(x)^\top P J(x) \preceq \ell^2 P \text{ for all } x \in C \]
    if and only if the minimal Lipschitz constant of $F$ on $C$ in the weighted Euclidean norm
    (\cref{def:vectorNorm-lipschitzConstant} and \cref{def:vectorNorm-weightedEuclidean}) is at
    most $\ell$, that is, $\|F(x) - F(y)\|_{2,P^{1/2}} \le \ell \|x - y\|_{2,P^{1/2}}$ for all
    $x, y \in C$ (\cref{lem:vectorNorm-lipschitzConstant-le-iff}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~4.2. -/)
  (proof := /-- The discrete-time Demidovich condition at $x$ is
    $\|J(x)\|_{2,P^{1/2}} \le \ell$ (\cref{ctds:eq:equivalence:Stein-contractivity-LMI} with
    $|\ell| = \ell$).  For all $x \in C$ this is $\operatorname{Lip}_{2,P^{1/2}}(F) \le \ell$ on
    $C$ (\cref{thm:vectorNorm-lipschitzConstant-eq-iSup-opNorm}). -/)]
theorem discrete_demidovich_iff_lipschitzConstant_le {P : Matrix n n ℝ} (hP : P.PosDef)
    (ℓ : ℝ≥0) (hCo : IsOpen C) (hCc : Convex ℝ C) (hF : ∀ x ∈ C, HasJacobianAt F (J x) x) :
    (∀ x ∈ C, (J x)ᵀ * P * J x ≤ ((ℓ : ℝ) ^ 2) • P) ↔
      (weightedEuclidean hP).lipschitzConstant C F ≤ ℓ := by
  -- the discrete-time Demidovich condition at `x` is `‖J x‖_{2,P^½} ≤ ℓ`, and the supremum of
  -- these induced norms over `C` is the minimal Lipschitz constant in `√(xᵀ P x)`
  rw [VectorNorm.lipschitzConstant_eq_iSup_opNorm _ hCo hCc hF]
  simp only [iSup₂_le_iff, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal]
  refine forall₂_congr fun x _ => ?_
  rw [← opNorm_weightedEuclidean_le_iff_lmi hP, NNReal.abs_eq]

end Demidovich

/-! ### Demidovich in an operator-weighted Euclidean norm -/

section WeightedInner

namespace VectorNorm

open ContinuousLinearMap
open scoped RealInnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {C : Set X} {F : X → X}
  {P : X →L[ℝ] X}

/-- **`osL` in an operator-weighted Euclidean norm as an increment condition**: for a strictly
positive `P`, the one-sided Lipschitz constant of `F` on `C` in `‖·‖_P` is at most `b` iff
`⟪P (F x - F y), x - y⟫ ≤ b ⟪P (x - y), x - y⟫` for all `x, y ∈ C`. -/
@[blueprint "thm:oneSidedLipschitz-weightedInner-le-iff"
  (title := "One-sided Lipschitz bounds in an operator-weighted Euclidean norm")
  (statement := /-- Let $P$ be a strictly positive operator on a real inner product space $X$.
    The one-sided Lipschitz constant (\cref{def:vectorNorm-oneSidedLipschitz}) of $F : X \to X$ on
    $C$ in $\|\cdot\|_{P}$ (\cref{def:vectorNorm-weightedInner}) satisfies
    $\operatorname{osL}_{P}(F) \le b$ if and only if
    $\langle P (F(x) - F(y)), x - y \rangle \le b \, \langle P (x - y), x - y \rangle$ for all
    $x, y \in C$. -/)
  (proof := /-- \cref{thm:oneSidedLipschitz-le-iff-inner} in the inner product
    $\langle P z, w \rangle$ of $X$ carrying $\|\cdot\|_{P}$
    (\cref{def:withVectorNorm-innerProductSpaceWeightedInner}). -/)]
theorem oneSidedLipschitz_weightedInner_le_iff (hP : IsStrictlyPositive P) (b : ℝ) :
    (weightedInner hP).oneSidedLipschitz C F ≤ b ↔
      ∀ x ∈ C, ∀ y ∈ C, ⟪P (F x - F y), x - y⟫ ≤ b * ⟪P (x - y), x - y⟫ := by
  -- the inner-product form in `⟪P z, w⟫`, whose norm squared is `⟪P z, z⟫`
  rw [VectorNorm.oneSidedLipschitz, oneSidedLipschitz_le_iff_inner b]
  simp only [forall_mem_image]
  refine forall₂_congr fun x _ => forall₂_congr fun y _ => ?_
  rw [← real_inner_self_eq_norm_sq, WithVectorNorm.inner_weightedInner,
    WithVectorNorm.inner_weightedInner]
  exact Iff.rfl

/-- **Demidovich in an operator-weighted Euclidean norm**: on an open convex subset of a
finite-dimensional real inner product space, for `F` differentiable on `C` with derivative `DF`
and `P` strictly positive, `DF(x)† P + P DF(x) ⪯ 2 b P` for all `x ∈ C` iff
`osL F ≤ b` on `C` in `‖·‖_P`. -/
@[blueprint "thm:oneSidedLipschitz-weightedInner-le-iff-lmi"
  (title := "Demidovich in an operator-weighted Euclidean norm")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space, $P$ a strictly
    positive operator on $X$, $C \subseteq X$ open and convex, and $F$ differentiable on
    $C$ with derivative $DF$.  Then
    \[ DF(x)^{\dagger} P + P \, DF(x) \preceq 2 b P \quad \text{for all } x \in C \]
    if and only if $\operatorname{osL}_{P}(F) \le b$ on $C$
    (\cref{def:vectorNorm-oneSidedLipschitz}, \cref{def:vectorNorm-weightedInner}). -/)
  (proof := /-- If $X = \{0\}$, both sides hold: every operator is $0$, and so is every
    increment (\cref{thm:oneSidedLipschitz-weightedInner-le-iff}).  Otherwise read $F$ on $X$
    carrying $\|\cdot\|_{P}$ through the identity
    $e$ (\cref{def:withVectorNorm-continuousLinearEquiv}); the field $e \circ F \circ e^{-1}$ has
    derivative $e \, DF(e^{-1} z) \, e^{-1}$, and its one-sided Lipschitz constant on $e(C)$, which
    is open and convex, is $\operatorname{osL}_{P}(F)$ on $C$.  By the Jacobian test
    (\cref{thm:oneSidedLipschitz-eq-iSup-logNorm}), $\operatorname{osL}_{P}(F) \le b$ if and only
    if $\mu_{P}(DF(x)) \le b$ for all $x \in C$, which is the LMI at $x$
    (\cref{thm:logNorm-weightedInner-le-iff-lmi}). -/)]
theorem oneSidedLipschitz_weightedInner_le_iff_lmi [FiniteDimensional ℝ X]
    {DF : X → X →L[ℝ] X}
    (hP : IsStrictlyPositive P)
    (b : ℝ)
    (hCo : IsOpen C)
    (hCc : Convex ℝ C)
    (hF : ∀ x ∈ C, HasFDerivAt F (DF x) x) :
    (∀ x ∈ C, adjoint (DF x) ∘L P + P ∘L DF x ≤ (2 * b) • P) ↔
      (weightedInner hP).oneSidedLipschitz C F ≤ b := by
  -- on `X = {0}` both sides hold: every operator is `0`, and so is every increment
  cases subsingleton_or_nontrivial X
  · refine iff_of_true (fun x _ => (Subsingleton.elim _ _).le)
      ((oneSidedLipschitz_weightedInner_le_iff hP b).2 fun x _ y _ => ?_)
    simp [Subsingleton.elim (F x - F y) 0, Subsingleton.elim (x - y) 0]
  -- read `F` on `X` carrying `‖·‖_P` through the identity `e`, and apply the Jacobian test
  let e := WithVectorNorm.continuousLinearEquiv (weightedInner hP)
  have key := _root_.oneSidedLipschitz_eq_iSup_logNorm (C := e '' C)
    (F := fun z => e (F (e.symm z)))
    (DF := fun z => (e : X →L[ℝ] _) ∘L DF (e.symm z) ∘L (e.symm : _ →L[ℝ] X))
    (e.isOpenMap C hCo) (hCc.linear_image e.toLinearEquiv.toLinearMap)
    (by
      rintro _ ⟨x, hx, rfl⟩
      rw [e.symm_apply_apply]
      refine e.hasFDerivAt.comp _ (HasFDerivAt.comp _ ?_ e.symm.hasFDerivAt)
      rw [e.symm_apply_apply]
      exact hF x hx)
  rw [iSup_image] at key
  simp only [e.symm_apply_apply] at key
  change _ ↔ _root_.oneSidedLipschitz (e '' C) (fun z => e (F (e.symm z))) ≤ b
  rw [key, iSup₂_le_iff]
  simp only [EReal.coe_le_coe_iff]
  -- at each `x`, `μ_P(DF x) ≤ b` is the LMI
  exact forall₂_congr fun x _ => (logNorm_weightedInner_le_iff_lmi hP (DF x) b).symm

end VectorNorm

end WeightedInner

/-! ### Monotone maps -/

section Monotone

open Matrix VectorNorm WithVectorNorm

variable {n : Type*} [Fintype n] [DecidableEq n]
  {F : (n → ℝ) → n → ℝ} {J : (n → ℝ) → Matrix n n ℝ}

omit [Fintype n] [DecidableEq n] in
/-- **Monotonicity of a pairing with the invariance property**: for a monotonic norm `N` on `ℝⁿ`,
a regular pairing `p` of `ℝⁿ` carrying `N` with the invariance property, and `w ≥ 0`,
`⟦u; w⟧ ≤ ⟦v; w⟧` whenever `u ≤ v` and `|uₖ| ≤ vₖ` at every `k` with `wₖ = 0`. -/
@[blueprint "lem:regularPairing-pairing-le-pairing-of-isSignInvariant"
  (title := "Monotonicity of a pairing with the invariance property")
  (latexEnv := "lemma")
  (statement := /-- Let $N$ be a monotonic norm on $\mathbb{R}^n$
    (\cref{ctds:fact:weighted-norm:monotonic}) and $\pair{\cdot}{\cdot}$ a regular pairing
    (\cref{def:regularPairing}) on $\mathbb{R}^n$ carrying $N$ (\cref{def:withVectorNorm}) with the
    invariance property (\cref{ctds:fact:RPmon:invariance}).  Let $w \ge 0$ and
    $u, v \in \mathbb{R}^n$ with $u \le v$ and $|u_k| \le v_k$ for every $k$ with $w_k = 0$.  Then
    $\pair{u}{w} \le \pair{v}{w}$. -/)
  (proof := /-- Raise the entries of $u$ to those of $v$ one coordinate at a time.  It suffices
    that replacing the $k$-th entry $t$ of a vector $c$ by $t' \ge t$, with $|t| \le t'$ if
    $w_k = 0$, does not decrease $\pair{c}{w}$; write $c_s$ for $c$ with $k$-th entry $s$.

    If $w_k = 0$ and $t' > 0$, then $c_t = \lambda c_{t'} + (1 - \lambda) c_{-t'}$ with
    $\lambda = (t' + t) / (2 t') \in [0, 1]$.  Subadditivity and positive homogeneity give
    $\pair{c_t}{w} \le \lambda \pair{c_{t'}}{w} + (1 - \lambda) \pair{c_{-t'}}{w}$, and the
    invariance property for the sign matrix that flips only the $k$-th entry, which fixes $w$,
    gives $\pair{c_{-t'}}{w} = \pair{c_{t'}}{w}$.  (If $t' = 0$ then $t = 0$.)

    If $w_k > 0$, then $c_t = c_{t'} + \frac{t' - t}{w_k} (-w_k e_k)$, and by partial linearity
    (\cref{lem:regularPairing-add-smul-self}), the Cauchy--Schwarz inequality and monotonicity
    of $N$,
    \[ \pair{-w_k e_k}{w} = \pair{w - w_k e_k}{w} - N(w)^2 \le N(w - w_k e_k) N(w) - N(w)^2
      \le 0; \]
    subadditivity and positive homogeneity give $\pair{c_t}{w} \le \pair{c_{t'}}{w}$. -/)]
theorem RegularPairing.pairing_le_pairing_of_isSignInvariant [Finite n]
    {N : VectorNorm ℝ (n → ℝ)}
    (hN : N.IsMonotone)
    (p : RegularPairing (WithVectorNorm N))
    (hp : p.IsSignInvariant)
    {u v w : n → ℝ}
    (hw : 0 ≤ w)
    (huv : u ≤ v)
    (hZ : ∀ k, w k = 0 → -u k ≤ v k) :
    ⟦of N u; of N w⟧_p ≤ ⟦of N v; of N w⟧_p := by
  classical
  cases nonempty_fintype n
  -- one coordinate at a time: raising the `k`-th entry from `t` to `t'` does not decrease the
  -- pairing, if `t ≤ t'` and, where `w` vanishes, `|t| ≤ t'`
  have hstep (c : n → ℝ) (k : n) {t t' : ℝ} (ht : t ≤ t') (htZ : w k = 0 → -t ≤ t') :
      ⟦of N (Function.update c k t); of N w⟧_p ≤ ⟦of N (Function.update c k t'); of N w⟧_p := by
    rcases (hw k).eq_or_lt with hwk | hwk <;> simp only [Pi.zero_apply] at hwk
    · -- `w k = 0`: `t` is a convex combination of `t'` and `-t'`, and flipping the sign of the
      -- `k`-th entry changes neither `w` nor the pairing
      have htZ := htZ hwk.symm
      rcases (show 0 ≤ t' by linarith).eq_or_lt with ht' | ht'
      · obtain rfl : t = 0 := by linarith
        rw [← ht']
      set σ : n → ℝ := Function.update 1 k (-1)
      have hσ : ∀ i, σ i = 1 ∨ σ i = -1 := fun i => by
        by_cases hi : i = k
        · subst hi; simp [σ]
        · simp [σ, hi]
      have hflip := hp σ hσ (of N (Function.update c k t')) (of N w)
      have hσc : σ * Function.update c k t' = Function.update c k (-t') := by
        ext i; by_cases hi : i = k
        · subst hi; simp [σ]
        · simp [σ, hi]
      have hσw : σ * w = w := by
        ext i; by_cases hi : i = k
        · subst hi; simp [σ, ← hwk]
        · simp [σ, hi]
      simp only [hσc, hσw] at hflip
      have hcomb : Function.update c k t =
          ((t' + t) / (2 * t')) • Function.update c k t' +
            ((t' - t) / (2 * t')) • Function.update c k (-t') := by
        ext i; by_cases hi : i = k
        · subst hi; simp; field_simp; ring
        · simp [hi]; field_simp; ring
      have h1 : 0 ≤ (t' + t) / (2 * t') := div_nonneg (by linarith) (by linarith)
      have h2 : 0 ≤ (t' - t) / (2 * t') := div_nonneg (by linarith) (by linarith)
      calc ⟦of N (Function.update c k t); of N w⟧_p
          ≤ (t' + t) / (2 * t') * ⟦of N (Function.update c k t'); of N w⟧_p +
            (t' - t) / (2 * t') * ⟦of N (Function.update c k (-t')); of N w⟧_p := by
            rw [hcomb, of_add, of_smul, of_smul, ← p.smul_left _ h1, ← p.smul_left _ h2]
            exact p.add_left_le _ _ _
        _ = ⟦of N (Function.update c k t'); of N w⟧_p := by
            rw [hflip]; field_simp; ring
    · -- `w k > 0`: lowering the `k`-th entry by `δ` adds `⟦-δ eₖ; w⟧ ≤ 0`, since
      -- `⟦-(wₖ eₖ); w⟧ = ⟦w - wₖ eₖ; w⟧ - N(w)² ≤ N(w - wₖ eₖ) N(w) - N(w)² ≤ 0`
      set e : n → ℝ := Pi.single k 1
      have hdecomp : Function.update c k t =
          Function.update c k t' + ((t' - t) / w k) • (-(w k • e)) := by
        ext i; by_cases hi : i = k
        · subst hi; simp [e]; field_simp [hwk.ne']; ring
        · simp [e, hi]
      have hle : N (w - w k • e) ≤ N w := hN _ _ fun i => by
        by_cases hi : i = k
        · subst hi; simp [e]
        · simp [e, hi]
      have hneg : ⟦of N (-(w k • e)); of N w⟧_p ≤ 0 := by
        have h := p.add_smul_self (of N (w - w k • e)) (of N w) (-1)
        rw [show of N (w - w k • e) + (-1 : ℝ) • of N w = of N (-(w k • e)) by
          rw [← of_smul, ← of_add]; congr 1; module] at h
        rw [h, norm_of]
        nlinarith [p.le_norm_mul_norm (of N (w - w k • e)) (of N w), norm_of N (w - w k • e),
          norm_of N w, norm_nonneg (of N w)]
      rw [hdecomp, of_add, of_smul]
      refine (p.add_left_le _ _ _).trans ?_
      rw [p.smul_left _ (div_nonneg (by linarith) hwk.le)]
      nlinarith [div_nonneg (sub_nonneg.2 ht) hwk.le]
  -- raise the entries of `u` to those of `v`, one coordinate of a finite set `T` at a time
  have key : ∀ T : Finset n, ∀ u' : n → ℝ, u' ≤ v → (∀ k, w k = 0 → -u' k ≤ v k) →
      (∀ k ∉ T, u' k = v k) → ⟦of N u'; of N w⟧_p ≤ ⟦of N v; of N w⟧_p := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro u' _ _ h
      rw [show u' = v from funext fun k => h k (Finset.notMem_empty k)]
    | insert k T hk ih =>
      intro u' hu'v hu'Z h
      calc ⟦of N u'; of N w⟧_p
          = ⟦of N (Function.update u' k (u' k)); of N w⟧_p := by rw [Function.update_eq_self]
        _ ≤ ⟦of N (Function.update u' k (v k)); of N w⟧_p :=
            hstep u' k (hu'v k) (hu'Z k)
        _ ≤ ⟦of N v; of N w⟧_p := by
            refine ih _ (fun i => ?_) (fun i hi => ?_) (fun i hi => ?_)
            · by_cases hik : i = k
              · subst hik; simp
              · simpa [hik] using hu'v i
            · by_cases hik : i = k
              · subst hik; simp; linarith [hu'v i, hu'Z i hi]
              · simpa [hik] using hu'Z i hi
            · by_cases hik : i = k
              · subst hik; simp
              · simpa [hik] using h i (by simp [hik, hi])
  exact key Finset.univ u huv hZ fun k hk => absurd (Finset.mem_univ k) hk

/-- **`osL` of a monotone map over ordered pairs**: on a product of intervals `C = univ.pi I`, for
`F` with a Metzler Jacobian `J` on `C`, in a monotonic norm `N` and for a regular pairing `p` with
the invariance property, the one-sided Lipschitz constant of `F` on `C` is the supremum of
`⟦F x - F y; x - y⟧_p / N(x - y)²` over the ordered pairs `y ≤ x`, `x ≠ y`, of `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 4.8,
equation (4.19). -/
@[blueprint "ctds:eq:osL-monotone"
  (title := "One-sided Lipschitz constant of a monotone map")
  (latexEnv := "lemma")
  (statement := /-- Let $C = I_1 \times \dots \times I_n \subseteq \mathbb{R}^n$ be a product of
    intervals, and let $F : \mathbb{R}^n \to \mathbb{R}^n$ be differentiable at every point of $C$
    with Jacobian $J(x)$ (\cref{def:hasJacobianAt}) Metzler (\cref{def:isMetzler}) for every
    $x \in C$.  Let $N$ be a monotonic norm on $\mathbb{R}^n$
    (\cref{ctds:fact:weighted-norm:monotonic}) and $\pair{\cdot}{\cdot}$ a regular pairing
    (\cref{def:regularPairing}) on $\mathbb{R}^n$ carrying $N$ (\cref{def:withVectorNorm}) with the
    invariance property (\cref{ctds:fact:RPmon:invariance}).  Then the one-sided Lipschitz
    constant (\cref{def:regularPairing-oneSidedLipschitzVec}) of $F$ on $C$ for this pairing is
    \[ \operatorname{osL}(F) = \sup_{x \ge y,\ x \ne y,\ x, y \in C}
      \frac{\pair{F(x) - F(y)}{x - y}}{N(x - y)^2}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~4.8,
    equation~(4.19). -/)
  (proof := /-- The supremum over ordered pairs is at most $\operatorname{osL}(F)$.  Conversely,
    let $x \ne y$ in $C$; we find an ordered pair $\bar x \ge \bar y$, $\bar x \ne \bar y$, in $C$
    whose quotient is at least that of $(x, y)$.  Let $\bar x$ and $\bar y$ be the entrywise
    maximum and minimum of $x$ and $y$; they lie in $C$, a product of intervals, and
    $w = \bar x - \bar y$ has entries $w_k = |x_k - y_k|$, so $w \ge 0$, $w \ne 0$.  Let $S$ be
    diagonal with $S_{kk} = -1$ if $x_k < y_k$ and $S_{kk} = 1$ otherwise, so $S(x - y) = w$.
    By the invariance property, $N(x - y)^2 = \pair{x - y}{x - y} = \pair{w}{w} = N(w)^2$, and the
    quotient of $(x, y)$ is $\pair{a}{w} / N(w)^2$ with $a = S(F(x) - F(y))$.  With
    $d = F(\bar x) - F(\bar y)$, it remains to show $\pair{a}{w} \le \pair{d}{w}$.

    \emph{Entrywise comparison.}  The Metzler Jacobian on the convex set $C$ gives the integral
    Kamke--M\"uller condition (\cref{lem:integral-kamke-muller-of-isMetzler}): if $z \ge z'$ in
    $C$ and $z_k = z'_k$, then $F_k(z') \le F_k(z)$.  Apply it to the ordered pairs
    $\bar x \ge x$, $\bar x \ge y$, $x \ge \bar y$, $y \ge \bar y$: in each coordinate $\bar x$
    agrees with one of $x, y$ and $\bar y$ with the other.  If $x_k < y_k$,
    $d_k - a_k = (F_k(\bar x) - F_k(y)) + (F_k(x) - F_k(\bar y)) \ge 0$; if $x_k \ge y_k$,
    $d_k - a_k = (F_k(\bar x) - F_k(x)) + (F_k(y) - F_k(\bar y)) \ge 0$.  On
    $Z = \{k : x_k = y_k\}$ all four points share their $k$-th entry, so
    $F_k(\bar y) \le \min(F_k(x), F_k(y))$ and $\max(F_k(x), F_k(y)) \le F_k(\bar x)$.  Hence
    $a \le d$, and $|a_k| \le d_k$ for $k \in Z$, where $w_k = 0$.

    \emph{Comparison of the pairings.}  Since $w \ge 0$, the monotonicity of a pairing with the
    invariance property (\cref{lem:regularPairing-pairing-le-pairing-of-isSignInvariant}) gives
    $\pair{a}{w} \le \pair{d}{w}$. -/)]
theorem RegularPairing.oneSidedLipschitzVec_eq_iSup_ordered_of_isMetzler
    {N : VectorNorm ℝ (n → ℝ)}
    (hN : N.IsMonotone)
    (p : RegularPairing (WithVectorNorm N))
    (hp : p.IsSignInvariant)
    {I : n → Set ℝ}
    (hI : ∀ i, (I i).OrdConnected)
    (hJ : ∀ x ∈ univ.pi I, HasJacobianAt F (J x) x)
    (hM : ∀ x ∈ univ.pi I, (J x).IsMetzler) :
    p.oneSidedLipschitzVec (univ.pi I) F =
      ⨆ (x ∈ univ.pi I) (y ∈ univ.pi I) (_ : y ≤ x) (_ : x ≠ y),
        ((⟦of N (F x - F y); of N (x - y)⟧_p / N (x - y) ^ 2 : ℝ) : EReal) := by
  -- `osL` as a supremum over the pairs `x ≠ y` of `C`
  rw [p.oneSidedLipschitzVec_eq_iSup]
  -- the supremum over ordered pairs is at most `osL`
  refine le_antisymm ?_ (iSup₂_le fun x hx => iSup₂_le fun y hy => iSup₂_le fun _ hxy =>
    le_iSup₂_of_le x hx (le_iSup₂_of_le y hy (le_iSup_of_le hxy le_rfl)))
  -- conversely, the quotient of `x ≠ y` is at most that of `x̄ = x ⊔ y ≥ ȳ = x ⊓ y`
  refine iSup₂_le fun x hx => iSup₂_le fun y hy => iSup_le fun hxy => ?_
  have hxbar : x ⊔ y ∈ univ.pi I := fun k _ => by
    rcases max_choice (x k) (y k) with h | h
    · simpa [h] using hx k trivial
    · simpa [h] using hy k trivial
  have hybar : x ⊓ y ∈ univ.pi I := fun k _ => by
    rcases min_choice (x k) (y k) with h | h
    · simpa [h] using hx k trivial
    · simpa [h] using hy k trivial
  have hne : x ⊔ y ≠ x ⊓ y := fun h => hxy (funext fun k => by
    simpa using congrFun h k)
  refine le_iSup₂_of_le (x ⊔ y) hxbar (le_iSup₂_of_le (x ⊓ y) hybar
    (le_iSup₂_of_le inf_le_sup hne (EReal.coe_le_coe_iff.2 ?_)))
  -- `w = x̄ - ȳ = S (x - y)`, with `S` the sign flip of the entries where `x k < y k`
  set w := x ⊔ y - x ⊓ y
  set S : n → ℝ := fun k => if x k < y k then -1 else 1
  have hS : ∀ k, S k = 1 ∨ S k = -1 := fun k => by
    by_cases h : x k < y k <;> simp [S, h]
  have hSw : S * (x - y) = w := funext fun k => by
    by_cases h : x k < y k
    · simp [S, w, h, max_eq_right h.le, min_eq_left h.le]
    · simp [S, w, h, max_eq_left (not_lt.1 h), min_eq_right (not_lt.1 h)]
  -- by the invariance property, `N(x - y) = N(w)` and the quotient of `(x, y)` is
  -- `⟦a; w⟧ / N(w)²` with `a = S (F x - F y)`
  have hnorm := hp S hS (of N (x - y)) (of N (x - y))
  have hpair := hp S hS (of N (F x - F y)) (of N (x - y))
  rw [p.self, p.self, norm_of, norm_of] at hnorm
  simp only [hSw] at hnorm hpair
  rw [← hnorm, ← hpair]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  -- the integral Kamke–Müller condition, at the four ordered pairs `x̄ ≥ x, y` and `x, y ≥ ȳ`
  have hKM := integral_kamke_muller_of_isMetzler (convex_pi fun i _ => (hI i).convex) hJ hM
  have hx₁ (k : n) (h : y k ≤ x k) : F x k ≤ F (x ⊔ y) k :=
    hKM _ hxbar x hx le_sup_left k (by simp [h])
  have hy₁ (k : n) (h : x k ≤ y k) : F y k ≤ F (x ⊔ y) k :=
    hKM _ hxbar y hy le_sup_right k (by simp [h])
  have hx₂ (k : n) (h : x k ≤ y k) : F (x ⊓ y) k ≤ F x k :=
    hKM x hx _ hybar inf_le_left k (by simp [h])
  have hy₂ (k : n) (h : y k ≤ x k) : F (x ⊓ y) k ≤ F y k :=
    hKM y hy _ hybar inf_le_right k (by simp [h])
  -- so `a ≤ d = F x̄ - F ȳ`, and `|a_k| ≤ d_k` where `w` vanishes
  refine p.pairing_le_pairing_of_isSignInvariant hN hp (fun k => ?_) (fun k => ?_) fun k hk => ?_
  · simp [w]
  · by_cases h : x k < y k
    · simp only [S, h, Pi.mul_apply, Pi.sub_apply, ite_true]
      linarith [hy₁ k h.le, hx₂ k h.le]
    · simp only [S, h, Pi.mul_apply, Pi.sub_apply, ite_false]
      linarith [hx₁ k (not_lt.1 h), hy₂ k (not_lt.1 h)]
  · have hxy : x k = y k := by simpa [w, sub_eq_zero] using hk
    simp only [S, hxy, lt_irrefl, Pi.mul_apply, Pi.sub_apply, ite_false]
    linarith [hx₁ k hxy.ge, hy₁ k hxy.le, hx₂ k hxy.le, hy₂ k hxy.ge]

/-- **Demidovich conditions for monotone maps, weighted ℓ¹**: on a rectangular set
`C = univ.pi I`, for `F` with a Metzler Jacobian `J` continuous on `C`, `η > 0` and `b ∈ ℝ`, the
following are equivalent: `μ_{1,[η]}(J x) ≤ b` on `C`; `ηᵀ J(x) ≤ b ηᵀ` on `C`; and
`ηᵀ (F x - F y) ≤ b ηᵀ (x - y)` for all `y ≤ x` in `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 4.9. -/
@[blueprint "ctds:lemma:Demidovich-Metzler:ell1"
  (title := "Weighted $\\ell_1$ Demidovich conditions for monotone maps")
  (latexEnv := "lemma")
  (statement := /-- Let $C = I_1 \times \dots \times I_n \subseteq \mathbb{R}^n$ be rectangular
    and $F$ differentiable at every point of $C$ with Jacobian $J(x)$
    (\cref{def:hasJacobianAt}), $J$ continuous on $C$ and $J(x)$ Metzler (\cref{def:isMetzler})
    for every $x \in C$.  For $\eta \in \mathbb{R}^n_{>0}$ and $b \in \mathbb{R}$, the following
    are equivalent, with the log norm (\cref{def:vectorNorm-logNorm}) in the diagonally weighted
    $\ell_1$ norm (\cref{def:vectorNorm-weightedL1}):
    \begin{enumerate}
      \item $\mu_{1,[\eta]}(J(x)) \le b$ for all $x \in C$;
      \item $\eta^\top J(x) \le b \, \eta^\top$ for all $x \in C$;
      \item $\eta^\top (F(x) - F(y)) \le b \, \eta^\top (x - y)$ for all $x, y \in C$ with
        $x \ge y$.
    \end{enumerate}

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~4.9. -/)
  (proof := /-- (i)$\iff$(ii): a Metzler matrix is its own Metzler majorant, and
    $\mu_{1,[\eta]}(A) \le b$ if and only if $\eta^\top |A|_{\mathrm{M}} \le b \, \eta^\top$
    (\cref{thm:logNorm-l1-diagonal-le-iff}).  (ii)$\implies$(iii): for $x \ge y$ in $C$ the
    segment from $y$ to $x$ lies in $C$, and by the integral mean value formula
    \[ \eta^\top (F(x) - F(y)) = \eta^\top \Bigl(\int_0^1 J(y + s(x - y)) \, ds\Bigr)(x - y)
      \le b \, \eta^\top (x - y), \]
    since $\eta^\top J(z) (x - y) \le b \, \eta^\top (x - y)$ for $x - y \ge 0$.
    (iii)$\implies$(ii): for $y$ in the interior of $C$, $v \ge 0$ and small $h > 0$,
    $y + h v \in C$ and $\eta^\top (F(y + h v) - F(y)) \le b \, \eta^\top (h v)$; dividing by $h$
    and letting $h \to 0^+$ gives $\eta^\top J(y) v \le b \, \eta^\top v$, and $v = e_i$ gives the
    $i$-th entry.  Both implications are \cref{thm:row-test-iff-ordered-increments} on the
    interior of $C$, which is open and convex.  $J$ is continuous on $C$ and the interior is dense
    in $C$, so (ii) extends to every $y \in C$; likewise $F$ is continuous on $C$, so (iii) on the
    interior extends to $C$. -/)]
theorem demidovich_weightedL1_tfae_of_isMetzler [Nonempty n]
    {I : n → Set ℝ}
    (hI : ∀ i, (I i).OrdConnected)
    (hI_int : ∀ i, (interior (I i)).Nonempty)
    (hJ : ∀ x ∈ univ.pi I, HasJacobianAt F (J x) x)
    (hJc : ContinuousOn J (univ.pi I))
    (hM : ∀ x ∈ univ.pi I, (J x).IsMetzler)
    {η : n → ℝ} (hη : ∀ i, 0 < η i)
    (b : ℝ) :
    List.TFAE
      [∀ x ∈ univ.pi I, (weightedL1 hη).logNorm (J x) ≤ b,
        ∀ x ∈ univ.pi I, η ᵥ* J x ≤ b • η,
        ∀ x ∈ univ.pi I, ∀ y ∈ univ.pi I, y ≤ x → η ⬝ᵥ (F x - F y) ≤ b * (η ⬝ᵥ (x - y))] := by
  have hCc : Convex ℝ (univ.pi I) := convex_pi fun i _ => (hI i).convex
  have hCi : (interior (univ.pi I)).Nonempty := interior_univ_pi_nonempty hI_int
  -- the weighted ℓ¹ test along ordered increments on the interior, which is open and convex
  have hrow := row_le_iff_ordered_increments η b isOpen_interior hCc.interior
    fun x hx => hJ x (interior_subset hx)
  tfae_have 1 ↔ 2 := forall₂_congr fun x hx => by
    -- a Metzler matrix is its own Metzler majorant
    rw [logNorm_l1_diagonal_le_iff hη, metzlerMajorant_eq_self (hM x hx), Pi.le_def]
    simp [vecMul, dotProduct]
  tfae_have 3 → 2 := fun h3 x hx => by
    -- (ii) on the interior, extended to `C`, where `J` is continuous and the interior is dense
    have h2 := hrow.2 fun x hx y hy hyx => h3 x (interior_subset hx) y (interior_subset hy) hyx
    have hclosed : IsClosed {A : Matrix n n ℝ | η ᵥ* A ≤ b • η} :=
      isClosed_le (continuous_const.matrix_vecMul continuous_id) continuous_const
    exact hclosed.closure_subset
      (((hJc x hx).mono interior_subset).mem_closure (hCc.subset_closure_interior hCi hx)
        fun z hz => h2 z hz)
  tfae_have 2 → 3 := fun h2 x hx y hy hyx => by
    -- (iii) on the interior, extended to `C`: for `t ∈ (0, 1)` the points `x + t (z - x)` and
    -- `y + t (z - y)`, for an interior point `z`, are interior, ordered, with difference
    -- `(1 - t) (x - y)`; let `t → 0⁺`
    have h3 := hrow.1 fun x hx => h2 x (interior_subset hx)
    obtain ⟨z, hz⟩ := hCi
    refine le_of_tendsto_of_tendsto
      ((continuous_const.dotProduct continuous_id).continuousAt.tendsto.comp
        (((hJ x hx).continuousAt.tendsto_add_smul_sub z).sub
          ((hJ y hy).continuousAt.tendsto_add_smul_sub z)))
      (tendsto_one_sub_mul _) ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have hsub : x + t • (z - x) - (y + t • (z - y)) = (1 - t) • (x - y) := by module
    have h := h3 _ (hCc.add_smul_sub_mem_interior hx hz ⟨ht.1, ht.2.le⟩)
      _ (hCc.add_smul_sub_mem_interior hy hz ⟨ht.1, ht.2.le⟩)
      (sub_nonneg.1 (hsub ▸ smul_nonneg (sub_pos.2 ht.2).le (sub_nonneg.2 hyx)))
    rw [hsub, dotProduct_smul, smul_eq_mul] at h
    simpa [Function.comp_def, mul_left_comm] using h
  tfae_finish

/-- **Demidovich conditions for monotone maps, weighted ℓ∞**: on a rectangular set
`C = univ.pi I`, for `F` with a Metzler Jacobian `J` continuous on `C`, `η > 0` and `b ∈ ℝ`, the
following are equivalent: `μ_{∞,[η]⁻¹}(J x) ≤ b` on `C`; `J(x) η ≤ b η` on `C`; and
`F x - F y ≤ b (x - y)` whenever `x = y + β η` with `β > 0`, `x, y ∈ C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 4.9. -/
@[blueprint "ctds:lemma:Demidovich-Metzler:ellinfty"
  (title := "Weighted $\\ell_\\infty$ Demidovich conditions for monotone maps")
  (latexEnv := "lemma")
  (statement := /-- Let $C = I_1 \times \dots \times I_n \subseteq \mathbb{R}^n$ be rectangular
    and $F$ differentiable at every point of $C$ with Jacobian $J(x)$
    (\cref{def:hasJacobianAt}), $J$ continuous on $C$ and $J(x)$ Metzler (\cref{def:isMetzler})
    for every $x \in C$.  For $\eta \in \mathbb{R}^n_{>0}$ and $b \in \mathbb{R}$, the following
    are equivalent, with the log norm (\cref{def:vectorNorm-logNorm}) in the diagonally weighted
    $\ell_\infty$ norm (\cref{def:vectorNorm-weightedLinfty}):
    \begin{enumerate}
      \item $\mu_{\infty,[\eta]^{-1}}(J(x)) \le b$ for all $x \in C$;
      \item $J(x) \eta \le b \eta$ for all $x \in C$;
      \item $F(x) - F(y) \le b (x - y)$ for all $x, y \in C$ with $x = y + \beta \eta$ for some
        $\beta > 0$.
    \end{enumerate}

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~4.9. -/)
  (proof := /-- (i)$\iff$(ii): a Metzler matrix is its own Metzler majorant, and
    $\mu_{\infty,[\eta]^{-1}}(A) \le b$ if and only if $|A|_{\mathrm{M}} \eta \le b \eta$
    (\cref{thm:logNorm-linfty-diagonal-le-iff}).  (ii)$\implies$(iii): for $x = y + \beta \eta$,
    the integral mean value formula gives
    \[ F(x) - F(y) = \int_0^1 J(y + s \beta \eta) \, \beta \eta \, ds \le b \beta \eta
      = b (x - y). \]
    (iii)$\implies$(ii): for $y$ in the interior of $C$, $y + \beta \eta \in C$ for small
    $\beta > 0$, and $(F(y + \beta \eta) - F(y)) / \beta \le b \eta$ tends to $J(y) \eta$ as
    $\beta \to 0^+$.  Both implications are the second part of
    \cref{thm:row-test-iff-ordered-increments} on the interior of $C$, which is open and convex.
    $J$ is continuous on $C$ and the interior is dense in $C$, so (ii) extends to every $y \in C$;
    likewise $F$ is continuous on $C$, so (iii) on the interior extends to $C$. -/)]
theorem demidovich_weightedLinfty_tfae_of_isMetzler [Nonempty n]
    {I : n → Set ℝ}
    (hI : ∀ i, (I i).OrdConnected)
    (hI_int : ∀ i, (interior (I i)).Nonempty)
    (hJ : ∀ x ∈ univ.pi I, HasJacobianAt F (J x) x)
    (hJc : ContinuousOn J (univ.pi I))
    (hM : ∀ x ∈ univ.pi I, (J x).IsMetzler)
    {η : n → ℝ} (hη : ∀ i, 0 < η i)
    (b : ℝ) :
    List.TFAE
      [∀ x ∈ univ.pi I, (weightedLinfty hη).logNorm (J x) ≤ b,
        ∀ x ∈ univ.pi I, J x *ᵥ η ≤ b • η,
        ∀ x ∈ univ.pi I, ∀ y ∈ univ.pi I, (∃ β > (0 : ℝ), x = y + β • η) →
          F x - F y ≤ b • (x - y)] := by
  have hCc : Convex ℝ (univ.pi I) := convex_pi fun i _ => (hI i).convex
  have hCi : (interior (univ.pi I)).Nonempty := interior_univ_pi_nonempty hI_int
  -- the weighted ℓ∞ test along `η` on the interior, which is open and convex
  have hcol := col_le_iff_increments_along η b isOpen_interior hCc.interior
    fun x hx => hJ x (interior_subset hx)
  tfae_have 1 ↔ 2 := forall₂_congr fun x hx => by
    -- a Metzler matrix is its own Metzler majorant
    rw [logNorm_linfty_diagonal_le_iff hη, metzlerMajorant_eq_self (hM x hx), Pi.le_def]
    simp [mulVec, dotProduct]
  tfae_have 3 → 2 := fun h3 x hx => by
    -- (ii) on the interior, extended to `C`, where `J` is continuous and the interior is dense
    have h2 := hcol.2 fun y hy β hβ hyβ => by
      simpa [smul_smul] using
        h3 _ (interior_subset hyβ) y (interior_subset hy) ⟨β, hβ, rfl⟩
    have hclosed : IsClosed {A : Matrix n n ℝ | A *ᵥ η ≤ b • η} :=
      isClosed_le (continuous_id.matrix_mulVec continuous_const) continuous_const
    exact hclosed.closure_subset
      (((hJc x hx).mono interior_subset).mem_closure (hCc.subset_closure_interior hCi hx)
        fun z hz => h2 z hz)
  tfae_have 2 → 3 := by
    -- (iii) on the interior, extended to `C`: for `t ∈ (0, 1)` the points `x + t (z - x)` and
    -- `y + t (z - y)`, for an interior point `z`, are interior and differ by `(1 - t) β η`; let
    -- `t → 0⁺`
    rintro h2 x hx y hy ⟨β, hβ, rfl⟩
    have h3 := hcol.1 fun x hx => h2 x (interior_subset hx)
    obtain ⟨z, hz⟩ := hCi
    rw [add_sub_cancel_left, smul_smul]
    refine le_of_tendsto_of_tendsto
      (((hJ _ hx).continuousAt.tendsto_add_smul_sub z).sub
        ((hJ y hy).continuousAt.tendsto_add_smul_sub z))
      ((tendsto_one_sub_mul _).smul_const η) ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have hshift : y + β • η + t • (z - (y + β • η)) = y + t • (z - y) + ((1 - t) * β) • η := by
      module
    have hyt := hCc.add_smul_sub_mem_interior hy hz ⟨ht.1, ht.2.le⟩
    have hxt := hCc.add_smul_sub_mem_interior hx hz ⟨ht.1, ht.2.le⟩
    rw [hshift] at hxt ⊢
    have h := h3 _ hyt _ (mul_pos (sub_pos.2 ht.2) hβ) hxt
    rwa [show b * ((1 - t) * β) = (1 - t) * (b * β) by ring] at h
  tfae_finish

/-- **`osL` of a monotone map in a weighted ℓ¹ norm**: on a rectangular set `C = univ.pi I`, for
`F` with a Metzler Jacobian `J` continuous on `C` and `η > 0`, the one-sided Lipschitz constant of
`F` on `C` for any regular pairing `p` of `ℝⁿ` carrying `‖·‖_{1,[η]}` is the supremum of
`ηᵀ (F x - F y) / ηᵀ (x - y)` over the ordered pairs `y ≤ x`, `x ≠ y`, of `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 4.8,
equation (4.20). -/
@[blueprint "ctds:eq:osL-monotone:ell1"
  (title := "One-sided Lipschitz constant of a monotone map in a weighted $\\ell_1$ norm")
  (latexEnv := "lemma")
  (statement := /-- Let $C = I_1 \times \dots \times I_n \subseteq \mathbb{R}^n$ be rectangular
    and $F$ differentiable at every point of $C$ with Jacobian $J(x)$
    (\cref{def:hasJacobianAt}), $J$ continuous on $C$ and $J(x)$ Metzler (\cref{def:isMetzler})
    for every $x \in C$.  Let $\eta \in \mathbb{R}^n_{>0}$ and $\pair{\cdot}{\cdot}$ a regular
    pairing (\cref{def:regularPairing}) on $\mathbb{R}^n$ carrying the diagonally weighted $\ell_1$
    norm (\cref{def:vectorNorm-weightedL1}).  The one-sided Lipschitz constant
    (\cref{def:regularPairing-oneSidedLipschitzVec}) of $F$ on $C$ for this pairing is
    \[ \operatorname{osL}_{1,[\eta]}(F) = \sup_{x \ge y,\ x \ne y,\ x, y \in C}
      \frac{\eta^\top (F(x) - F(y))}{\eta^\top (x - y)}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~4.8,
    equation~(4.20). -/)
  (proof := /-- The two sides have the same real upper bounds.  For $b \in \mathbb{R}$,
    $\operatorname{osL}_{1,[\eta]}(F) \le b$ if and only if $\mu_{1,[\eta]}(J(x)) \le b$ for all
    $x \in C$, by \cref{ctds:eq:osLip:norm-Jacobian} for the pairing on $\mathbb{R}^n$ carrying
    the norm ($C$ is convex with nonempty interior); by \cref{ctds:lemma:Demidovich-Metzler:ell1}
    this is $\eta^\top (F(x) - F(y)) \le b \, \eta^\top (x - y)$ for all $y \le x$ in $C$, that
    is, the supremum is at most $b$, since $\eta^\top (x - y) > 0$ whenever $y \le x$ and
    $x \ne y$. -/)]
theorem RegularPairing.oneSidedLipschitzVec_weightedL1_eq_iSup_of_isMetzler
    {I : n → Set ℝ}
    (hI : ∀ i, (I i).OrdConnected)
    (hI_int : ∀ i, (interior (I i)).Nonempty)
    (hJ : ∀ x ∈ univ.pi I, HasJacobianAt F (J x) x)
    (hJc : ContinuousOn J (univ.pi I))
    (hM : ∀ x ∈ univ.pi I, (J x).IsMetzler)
    {η : n → ℝ} (hη : ∀ i, 0 < η i)
    (p : RegularPairing (WithVectorNorm (weightedL1 hη))) :
    p.oneSidedLipschitzVec (univ.pi I) F =
      ⨆ (x ∈ univ.pi I) (y ∈ univ.pi I) (_ : y ≤ x) (_ : x ≠ y),
        ((η ⬝ᵥ (F x - F y) / η ⬝ᵥ (x - y) : ℝ) : EReal) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · -- on `ℝ⁰` there are no two distinct points: both sides are `⊥`
    simp [p.oneSidedLipschitzVec_eq_iSup]
  have hCc : Convex ℝ (univ.pi I) := convex_pi fun i _ => (hI i).convex
  have hCi : (interior (univ.pi I)).Nonempty := interior_univ_pi_nonempty hI_int
  have htfae := demidovich_weightedL1_tfae_of_isMetzler hI hI_int hJ hJc hM hη
  -- the two sides have the same real upper bounds
  have key (b : ℝ) : p.oneSidedLipschitzVec (univ.pi I) F ≤ b ↔
      (⨆ (x ∈ univ.pi I) (y ∈ univ.pi I) (_ : y ≤ x) (_ : x ≠ y),
        ((η ⬝ᵥ (F x - F y) / η ⬝ᵥ (x - y) : ℝ) : EReal)) ≤ b := by
    rw [p.oneSidedLipschitzVec_eq_iSup_logNorm hCc hCi hJ hJc]
    simp only [iSup_le_iff, EReal.coe_le_coe_iff]
    refine ((htfae b).out 1 3).trans (forall₂_congr fun x hx => forall₂_congr fun y hy =>
      forall_congr' fun hyx => ?_)
    -- both sides hold at `x = y`; otherwise `ηᵀ (x - y) > 0`
    rcases eq_or_ne x y with rfl | hxy
    · simp
    obtain ⟨k, hk⟩ := (Pi.lt_def.1 (lt_of_le_of_ne hyx (Ne.symm hxy))).2
    have hpos : 0 < η ⬝ᵥ (x - y) := Finset.sum_pos'
      (fun i _ => mul_nonneg (hη i).le (sub_nonneg.2 (hyx i)))
      ⟨k, Finset.mem_univ k, mul_pos (hη k) (sub_pos.2 hk)⟩
    rw [div_le_iff₀ hpos, mul_comm b]
    exact ⟨fun h _ => h, fun h => h hxy⟩
  exact EReal.eq_of_forall_le_coe_iff key

/-- **`osL` of a monotone map in a weighted ℓ∞ norm**: on a rectangular set `C = univ.pi I`, for
`F` with a Metzler Jacobian `J` continuous on `C` and `η > 0`, the one-sided Lipschitz constant of
`F` on `C` for any regular pairing `p` of `ℝⁿ` carrying `‖·‖_{∞,[η]⁻¹}` is the supremum of
`(Fᵢ(y + β η) - Fᵢ(y)) / (β ηᵢ)` over `i`, `β > 0` and `y, y + β η ∈ C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 4.8,
equation (4.21). -/
@[blueprint "ctds:eq:osL-monotone:ellinfty"
  (title := "One-sided Lipschitz constant of a monotone map in a weighted $\\ell_\\infty$ norm")
  (latexEnv := "lemma")
  (statement := /-- Let $C = I_1 \times \dots \times I_n \subseteq \mathbb{R}^n$ be rectangular
    and $F$ differentiable at every point of $C$ with Jacobian $J(x)$
    (\cref{def:hasJacobianAt}), $J$ continuous on $C$ and $J(x)$ Metzler (\cref{def:isMetzler})
    for every $x \in C$.  Let $\eta \in \mathbb{R}^n_{>0}$ and $\pair{\cdot}{\cdot}$ a regular
    pairing (\cref{def:regularPairing}) on $\mathbb{R}^n$ carrying the diagonally weighted
    $\ell_\infty$ norm (\cref{def:vectorNorm-weightedLinfty}).  The one-sided Lipschitz constant
    (\cref{def:regularPairing-oneSidedLipschitzVec}) of $F$ on $C$ for this pairing is
    \[ \operatorname{osL}_{\infty,[\eta]^{-1}}(F) =
      \sup_{y \in C,\ \beta > 0,\ y + \beta \eta \in C} \ \max_{i \in \{1, \dots, n\}}
      \frac{F_i(y + \beta \eta) - F_i(y)}{\beta \eta_i}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~4.8,
    equation~(4.21). -/)
  (proof := /-- The two sides have the same real upper bounds.  For $b \in \mathbb{R}$,
    $\operatorname{osL}_{\infty,[\eta]^{-1}}(F) \le b$ if and only if
    $\mu_{\infty,[\eta]^{-1}}(J(x)) \le b$ for all $x \in C$, by
    \cref{ctds:eq:osLip:norm-Jacobian} for the pairing on $\mathbb{R}^n$ carrying the norm ($C$ is
    convex with nonempty interior); by \cref{ctds:lemma:Demidovich-Metzler:ellinfty} this is
    $F(y + \beta \eta) - F(y) \le b \beta \eta$ whenever $\beta > 0$ and $y, y + \beta \eta \in C$,
    that is, the supremum is at most $b$, since $\beta \eta_i > 0$. -/)]
theorem RegularPairing.oneSidedLipschitzVec_weightedLinfty_eq_iSup_of_isMetzler
    {I : n → Set ℝ}
    (hI : ∀ i, (I i).OrdConnected)
    (hI_int : ∀ i, (interior (I i)).Nonempty)
    (hJ : ∀ x ∈ univ.pi I, HasJacobianAt F (J x) x)
    (hJc : ContinuousOn J (univ.pi I))
    (hM : ∀ x ∈ univ.pi I, (J x).IsMetzler)
    {η : n → ℝ} (hη : ∀ i, 0 < η i)
    (p : RegularPairing (WithVectorNorm (weightedLinfty hη))) :
    p.oneSidedLipschitzVec (univ.pi I) F =
      ⨆ (y ∈ univ.pi I) (β > 0) (_ : y + β • η ∈ univ.pi I) (i : n),
        (((F (y + β • η) i - F y i) / (β * η i) : ℝ) : EReal) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · -- on `ℝ⁰` there is no index `i` and no two distinct points: both sides are `⊥`
    simp [p.oneSidedLipschitzVec_eq_iSup]
  have hCc : Convex ℝ (univ.pi I) := convex_pi fun i _ => (hI i).convex
  have hCi : (interior (univ.pi I)).Nonempty := interior_univ_pi_nonempty hI_int
  have htfae := demidovich_weightedLinfty_tfae_of_isMetzler hI hI_int hJ hJc hM hη
  -- the two sides have the same real upper bounds
  have key (b : ℝ) : p.oneSidedLipschitzVec (univ.pi I) F ≤ b ↔
      (⨆ (y ∈ univ.pi I) (β > 0) (_ : y + β • η ∈ univ.pi I) (i : n),
        (((F (y + β • η) i - F y i) / (β * η i) : ℝ) : EReal)) ≤ b := by
    rw [p.oneSidedLipschitzVec_eq_iSup_logNorm hCc hCi hJ hJc]
    simp only [iSup_le_iff, EReal.coe_le_coe_iff]
    refine ((htfae b).out 1 3).trans ⟨fun h y hy β hβ hyβ i => ?_, fun h x hx y hy => ?_⟩
    · -- `β ηᵢ > 0`
      have := h _ hyβ y hy ⟨β, hβ, rfl⟩ i
      rw [div_le_iff₀ (mul_pos hβ (hη i))]
      simpa [smul_smul, mul_assoc] using this
    · rintro ⟨β, hβ, rfl⟩ i
      have := h y hy β hβ hx i
      rw [div_le_iff₀ (mul_pos hβ (hη i))] at this
      simpa [smul_smul, mul_assoc] using this
  exact EReal.eq_of_forall_le_coe_iff key

/-! #### Summary: the ℓ¹ and ℓ∞ conditions -/

/-- **The ℓ¹ log norm, Demidovich and one-sided Lipschitz conditions**: on a convex set `C` with
nonempty interior, for `F` with Jacobian `J` continuous on `C` and `b ∈ ℝ`, the following are
equivalent: `μ₁(J x) ≤ b` on `C`; `sign(v)ᵀ J(x) v ≤ b ‖v‖₁` for all `v` and `x ∈ C`; and
`sign(x - y)ᵀ (F x - F y) ≤ b ‖x - y‖₁` on `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 4.1. -/
@[blueprint "ctds:table:Demidovich:l1"
  (title := "The $\\ell_1$ log norm, Demidovich and one-sided Lipschitz conditions")
  (statement := /-- Let $C \subseteq \mathbb{R}^n$ be convex with nonempty interior, $F$
    differentiable at every point of $C$ with Jacobian $J(x)$ (\cref{def:hasJacobianAt}), $J$
    continuous on $C$, and $b \in \mathbb{R}$.  The following are equivalent, with the log norm
    (\cref{def:vectorNorm-logNorm}) in the $\ell_1$ norm (\cref{def:vectorNorm-lpNorm}):
    \begin{enumerate}
      \item $\mu_1(J(x)) \le b$ for all $x \in C$;
      \item $\operatorname{sign}(v)^\top J(x) v \le b \|v\|_1$ for all $v \in \mathbb{R}^n$ and
        $x \in C$;
      \item $\operatorname{sign}(x - y)^\top (F(x) - F(y)) \le b \|x - y\|_1$ for all
        $x, y \in C$.
    \end{enumerate}

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Table~4.1. -/)
  (proof := /-- The sign pairing $\pair{x}{y}_1 = \|y\|_1 \operatorname{sign}(y)^\top x$
    (\cref{def:regularPairing-sign}), read on $\mathbb{R}^n$ carrying the $\ell_1$ norm
    (\cref{def:regularPairing-comap}), is a regular pairing for it.  So (ii) is
    $\pair{J(x) v}{v}_1 \le b \|v\|_1^2$ and (iii) is
    $\pair{F(x) - F(y)}{x - y}_1 \le b \|x - y\|_1^2$, after multiplying by $\|v\|_1$, resp.
    $\|x - y\|_1$ (both sides vanish when it is $0$); that is, (iii) says that the one-sided
    Lipschitz constant of $F$ on $C$ for the sign pairing is at most $b$
    (\cref{thm:regularPairing-oneSidedLipschitz-le-iff}).  (i)$\iff$(ii) is Lumer's equality
    $\mu_1(A) = \sup_{\|v\|_1 = 1} \pair{A v}{v}_1$
    (\cref{ctds:fact:regular-pairing:quadratic-equality:unit-sphere}) at each $x$, and
    (i)$\iff$(iii) is \cref{ctds:eq:osLip:norm-Jacobian} for the sign pairing. -/)]
theorem demidovich_l1_tfae [Nonempty n]
    {C : Set (n → ℝ)}
    (hCc : Convex ℝ C)
    (hCi : (interior C).Nonempty)
    (hJ : ∀ x ∈ C, HasJacobianAt F (J x) x)
    (hJc : ContinuousOn J C)
    (b : ℝ) :
    List.TFAE
      [∀ x ∈ C, (lpNorm ℝ 1).logNorm (J x) ≤ b,
        ∀ x ∈ C, ∀ v, ∑ i, Real.sign (v i) * (J x *ᵥ v) i ≤ b * lpNorm ℝ 1 v,
        ∀ x ∈ C, ∀ y ∈ C, ∑ i, Real.sign (x i - y i) * (F x - F y) i ≤ b * lpNorm ℝ 1 (x - y)] := by
  -- the sign pairing `⟦u; w⟧₁ = ‖w‖₁ Σᵢ sign(wᵢ) uᵢ`, read on `ℝⁿ` carrying the ℓ¹ norm
  let q := (RegularPairing.sign n).comap
    { (WithVectorNorm.equiv (lpNorm ℝ 1)).symm.trans (WithLp.linearEquiv 1 ℝ (n → ℝ)).symm with
      norm_map' := fun _ => rfl : WithVectorNorm (lpNorm ℝ 1) ≃ₗᵢ[ℝ] WithLp 1 (n → ℝ) }
  have hq (u w : n → ℝ) :
      ⟦of _ u; of _ w⟧_q = lpNorm ℝ 1 w * ∑ i, Real.sign (w i) * u i := by
    have hsign (r : ℝ) : (SignType.sign r : ℝ) = Real.sign r := by
      rcases lt_trichotomy r 0 with h | rfl | h
      · simp [h, Real.sign_of_neg h]
      · simp [Real.sign_zero]
      · simp [h, Real.sign_of_pos h]
    change RegularPairing.sign n (WithLp.toLp 1 u) (WithLp.toLp 1 w) = _
    simp only [RegularPairing.sign_apply, hsign, lpNorm_apply]
  -- so `⟦u; w⟧₁ ≤ b ‖w‖₁²` iff `Σᵢ sign(wᵢ) uᵢ ≤ b ‖w‖₁`: divide by `‖w‖₁`; at `w = 0` both
  -- sides vanish
  have hdiv (u w : n → ℝ) : ⟦of _ u; of _ w⟧_q ≤ b * lpNorm ℝ 1 w ^ 2 ↔
      ∑ i, Real.sign (w i) * u i ≤ b * lpNorm ℝ 1 w := by
    rw [hq]
    rcases eq_or_ne w 0 with rfl | hw
    · simp [Real.sign_zero]
    have hpos : 0 < lpNorm ℝ 1 w := by
      have hw' : of (lpNorm ℝ 1) w ≠ 0 := fun h => hw (congrArg WithVectorNorm.vec h)
      simpa using norm_pos_iff.2 hw'
    rw [show b * lpNorm ℝ 1 w ^ 2 = lpNorm ℝ 1 w * (b * lpNorm ℝ 1 w) by ring,
      mul_le_mul_iff_right₀ hpos]
  tfae_have 1 ↔ 2 := forall₂_congr fun x hx => by
    -- Lumer's equality for the sign pairing, at `J x`
    refine ⟨fun h v => (hdiv _ v).1 ?_, fun h => q.logNorm_le fun v => (hdiv _ v.vec).2 (h v.vec)⟩
    exact (q.pairing_le_logNorm ((lpNorm ℝ 1).toContinuousLinearMap (J x)) (of _ v)).trans
      (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  tfae_have 1 ↔ 3 := by
    -- the Jacobian formula for `osL` with the sign pairing
    have h := q.oneSidedLipschitzVec_eq_iSup_logNorm hCc hCi hJ hJc
    have hle : q.oneSidedLipschitzVec C F ≤ b ↔ ∀ x ∈ C, (lpNorm ℝ 1).logNorm (J x) ≤ b := by
      simp only [h, iSup₂_le_iff, EReal.coe_le_coe_iff]
    rw [← hle, q.oneSidedLipschitzVec_le_iff]
    simp only [hdiv, Pi.sub_apply]
  tfae_finish

/-- **The ℓ∞ log norm, Demidovich and one-sided Lipschitz conditions**: on a convex set `C` with
nonempty interior, for `F` with Jacobian `J` continuous on `C` and `b ∈ ℝ`, the following are
equivalent: `μ∞(J x) ≤ b` on `C`; `sign(vᵢ) (J(x) v)ᵢ ≤ b ‖v‖∞` at every `i` with
`|vᵢ| = ‖v‖∞`, for all `v` and `x ∈ C`; and `(xᵢ - yᵢ) (F x - F y)ᵢ ≤ b ‖x - y‖∞²` at every `i`
with `|xᵢ - yᵢ| = ‖x - y‖∞`, on `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 4.1. -/
@[blueprint "ctds:table:Demidovich:linfty"
  (title := "The $\\ell_\\infty$ log norm, Demidovich and one-sided Lipschitz conditions")
  (statement := /-- Let $C \subseteq \mathbb{R}^n$ be convex with nonempty interior, $F$
    differentiable at every point of $C$ with Jacobian $J(x)$ (\cref{def:hasJacobianAt}), $J$
    continuous on $C$, and $b \in \mathbb{R}$.  With
    $I_\infty(v) = \{ i : |v_i| = \|v\|_\infty \}$, the following are equivalent, with the log
    norm (\cref{def:vectorNorm-logNorm}) in the $\ell_\infty$ norm
    (\cref{def:vectorNorm-lpNorm}):
    \begin{enumerate}
      \item $\mu_\infty(J(x)) \le b$ for all $x \in C$;
      \item $\max_{i \in I_\infty(v)} \operatorname{sign}(v_i) (J(x) v)_i \le b \|v\|_\infty$ for
        all $v \in \mathbb{R}^n$ and $x \in C$;
      \item $\max_{i \in I_\infty(x - y)} (x_i - y_i) (F(x) - F(y))_i \le b \|x - y\|_\infty^2$
        for all $x, y \in C$.
    \end{enumerate}

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Table~4.1. -/)
  (proof := /-- The max pairing $\pair{x}{y}_\infty = \max_{i \in I_\infty(y)} y_i x_i$
    (\cref{def:regularPairing-max}) is the regular pairing of the $\ell_\infty$ norm
    (\cref{ctds:prop:regular-exists:max}), so (iii) is
    $\pair{F(x) - F(y)}{x - y}_\infty \le b \|x - y\|_\infty^2$, that is,
    $\operatorname{osL}_\infty(F) \le b$ on $C$ (\cref{thm:oneSidedLipschitz-le-iff}); and, since
    $v_i = \operatorname{sign}(v_i) \|v\|_\infty$ for $i \in I_\infty(v)$, (ii) is
    $\pair{J(x) v}{v}_\infty \le b \|v\|_\infty^2$ after multiplying by $\|v\|_\infty$ (both sides
    vanish at $v = 0$).  (i)$\iff$(ii) is Lumer's equality
    (\cref{ctds:fact:regular-pairing:quadratic-equality:unit-sphere}) at each $x$, and
    (i)$\iff$(iii) is \cref{ctds:eq:osLip:norm-Jacobian} on $\mathbb{R}^n$ carrying the
    $\ell_\infty$ norm. -/)]
theorem demidovich_linfty_tfae [Nonempty n]
    {C : Set (n → ℝ)}
    (hCc : Convex ℝ C)
    (hCi : (interior C).Nonempty)
    (hJ : ∀ x ∈ C, HasJacobianAt F (J x) x)
    (hJc : ContinuousOn J C)
    (b : ℝ) :
    List.TFAE
      [∀ x ∈ C, (lpNorm ℝ ⊤).logNorm (J x) ≤ b,
        ∀ x ∈ C, ∀ v, ∀ i, |v i| = lpNorm ℝ ⊤ v →
          Real.sign (v i) * (J x *ᵥ v) i ≤ b * lpNorm ℝ ⊤ v,
        ∀ x ∈ C, ∀ y ∈ C, ∀ i, |x i - y i| = lpNorm ℝ ⊤ (x - y) →
          (x i - y i) * (F x - F y) i ≤ b * lpNorm ℝ ⊤ (x - y) ^ 2] := by
  -- the max pairing `⟦u; w⟧∞ = max_{i ∈ I∞(w)} wᵢ uᵢ`, read on `ℝⁿ` carrying the ℓ∞ norm
  let q := (RegularPairing.max n).comap
    { (WithVectorNorm.equiv (lpNorm ℝ ⊤)).symm.trans (WithLp.linearEquiv ⊤ ℝ (n → ℝ)).symm with
      norm_map' := fun _ => rfl : WithVectorNorm (lpNorm ℝ ⊤) ≃ₗᵢ[ℝ] WithLp ⊤ (n → ℝ) }
  -- `⟦u; w⟧∞ ≤ b ‖w‖∞²` iff `wᵢ uᵢ ≤ b ‖w‖∞²` at every `i` with `|wᵢ| = ‖w‖∞`
  have hq (u w : n → ℝ) : ⟦of _ u; of _ w⟧_q ≤ b * lpNorm ℝ ⊤ w ^ 2 ↔
      ∀ i, |w i| = lpNorm ℝ ⊤ w → w i * u i ≤ b * lpNorm ℝ ⊤ w ^ 2 := by
    change RegularPairing.max n (WithLp.toLp ⊤ u) (WithLp.toLp ⊤ w) ≤
      b * ‖WithLp.toLp ⊤ w‖ ^ 2 ↔ _
    simp only [RegularPairing.max_apply, Finset.sup'_le_iff, RegularPairing.mem_maxIndices,
      lpNorm_apply]
  tfae_have 1 ↔ 2 := forall₂_congr fun x hx => by
    -- Lumer's equality for the max pairing, at `J x`; for `|vᵢ| = ‖v‖∞`,
    -- `vᵢ = sign(vᵢ) ‖v‖∞`, so `vᵢ (J v)ᵢ ≤ b ‖v‖∞²` iff `sign(vᵢ) (J v)ᵢ ≤ b ‖v‖∞`
    have hdiv (v : n → ℝ) (i : n) (hi : |v i| = lpNorm ℝ ⊤ v) :
        v i * (J x *ᵥ v) i ≤ b * lpNorm ℝ ⊤ v ^ 2 ↔
          Real.sign (v i) * (J x *ᵥ v) i ≤ b * lpNorm ℝ ⊤ v := by
      rcases eq_or_ne (v i) 0 with h0 | h0
      · have hv : lpNorm ℝ ⊤ v = 0 := by rw [← hi, h0, abs_zero]
        simp [h0, hv, Real.sign_zero]
      have hvi : v i = Real.sign (v i) * lpNorm ℝ ⊤ v := by
        rcases lt_or_gt_of_ne h0 with h | h
        · rw [Real.sign_of_neg h, ← hi, abs_of_neg h]; ring
        · rw [Real.sign_of_pos h, ← hi, abs_of_pos h]; ring
      have hpos : 0 < lpNorm ℝ ⊤ v := by rw [← hi]; exact abs_pos.2 h0
      have hprod : v i * (J x *ᵥ v) i = lpNorm ℝ ⊤ v * (Real.sign (v i) * (J x *ᵥ v) i) := by
        nth_rewrite 1 [hvi]
        ring
      rw [hprod, show b * lpNorm ℝ ⊤ v ^ 2 = lpNorm ℝ ⊤ v * (b * lpNorm ℝ ⊤ v) by ring,
        mul_le_mul_iff_right₀ hpos]
    constructor
    · intro h v i hi
      refine (hdiv v i hi).1 ((hq (J x *ᵥ v) v).1 ?_ i hi)
      exact (q.pairing_le_logNorm ((lpNorm ℝ ⊤).toContinuousLinearMap (J x)) (of _ v)).trans
        (mul_le_mul_of_nonneg_right h (sq_nonneg _))
    · intro h
      exact q.logNorm_le fun v => (hq _ v.vec).2 fun i hi => (hdiv v.vec i hi).2 (h v.vec i hi)
  tfae_have 1 ↔ 3 := by
    -- the Jacobian formula for `osL` with the max pairing
    have h := q.oneSidedLipschitzVec_eq_iSup_logNorm hCc hCi hJ hJc
    have hle : q.oneSidedLipschitzVec C F ≤ b ↔ ∀ x ∈ C, (lpNorm ℝ ⊤).logNorm (J x) ≤ b := by
      simp only [h, iSup₂_le_iff, EReal.coe_le_coe_iff]
    rw [← hle, q.oneSidedLipschitzVec_le_iff]
    simp only [hq, Pi.sub_apply]
  tfae_finish

end Monotone

/-! ## The norm of the space as a norm -/

namespace VectorNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The one-sided Lipschitz constant in the norm of the space**: for the norm of `E` read as a
norm on `E`, `induced (LinearEquiv.refl ℝ E)`, the one-sided Lipschitz constant in it is
`osL F on C`. -/
@[blueprint "lem:vectorNorm-oneSidedLipschitz-induced-refl"
  (title := "One-sided Lipschitz constant in the norm of the space")
  (latexEnv := "lemma")
  (statement := /-- Let $E$ be a real normed space and $N$ its norm read as a norm on $E$, the
    induced norm (\cref{def:vectorNorm-induced}) of the identity of $E$.  For every
    $C \subseteq E$ and $F : E \to E$, the one-sided Lipschitz constant of $F$ on $C$ in $N$
    (\cref{def:vectorNorm-oneSidedLipschitz}) is the one-sided Lipschitz constant of $F$ on $C$
    (\cref{def:oneSidedLipschitz}). -/)
  (proof := /-- The identity is a linear isometry from $E$ carrying $N$ onto $E$
    (\cref{def:withVectorNorm-inducedLinearIsometryEquiv}), and a linear isometry preserves the
    one-sided Lipschitz constant (\cref{lem:oneSidedLipschitz-conj}). -/)]
theorem oneSidedLipschitz_induced_refl (C : Set E) (F : E → E) :
    (induced (LinearEquiv.refl ℝ E)).oneSidedLipschitz C F = osL F on C := by
  -- the identity is an isometry from `E` carrying the induced norm onto `E`
  rw [oneSidedLipschitz,
    ← oneSidedLipschitz_conj (WithVectorNorm.inducedLinearIsometryEquiv (LinearEquiv.refl ℝ E)),
    Set.image_image]
  exact congrArg₂ _ (Set.image_id' C) rfl

end VectorNorm
