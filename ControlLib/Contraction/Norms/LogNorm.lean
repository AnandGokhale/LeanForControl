/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Contraction.Norms.CurveNormDerivative
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Architect

/-!
# `Contraction.Norms.LogNorm` — the logarithmic norm and Lumer's property

The log norm `μ(A) = lim_{h → 0⁺} (‖I + h A‖ - 1) / h` is defined in `Defs.lean`.

* `RegularPairing.pairing_le_logNorm` — Lumer's inequality, `⟦A x; x⟧ ≤ μ(A) ‖x‖²`.
* `RegularPairing.logNorm_le` — conversely, `⟦A x; x⟧ ≤ c ‖x‖²` for all `x` implies `μ(A) ≤ c`.

Together they say that `μ(A)` is the least `c` with `⟦A x; x⟧ ≤ c ‖x‖²` for all `x`: Lumer's
equality `μ(A) = sup_{x ≠ 0} ⟦A x; x⟧ / ‖x‖²`, for every regular pairing.

The basic properties of `μ` then follow from those of a pairing, through the regular pairing of the
norm: subadditivity, positive homogeneity, the translation property `μ(A + c I) = μ(A) + c`, the
perturbation property `μ(A) ≤ μ(B) + ‖A - B‖`, and the product property
`-μ(A) ‖x‖ ≤ ‖A x‖`.  A change of coordinates that preserves the norm preserves the log norm
(`logNorm_conj`) and the one-sided Lipschitz constant (`oneSidedLipschitz_conj`).  It is convex,
so on a polytope of operators it is at most its largest value at a vertex
(`logNorm_le_sup'_of_mem_convexHull`), and `μ(A) < 0` bounds the inverse, `‖A⁻¹‖ ≤ -1/μ(A)`
(`opNorm_symm_le_of_logNorm_neg`); for a matrix, `min {μ(A), μ(-A)} < 0` makes `A` invertible
(`VectorNorm.isUnit_of_min_logNorm_neg`, `VectorNorm.opNorm_inv_le_of_min_logNorm_neg`).

On a Banach space, `μ(A)` is also the right derivative of `h ↦ ‖e^{hA}‖` at `0`
(`hasDerivWithinAt_norm_exp_smul`) and of `h ↦ log ‖e^{hA}‖` (`hasDerivWithinAt_log_norm_exp_smul`).
In finite dimension it is the largest right derivative at `0` of `h ↦ ‖e^{hA} x‖` over unit
vectors `x` (`logNorm_isGreatest_hasDerivWithinAt_norm_exp_smul_apply`).

Along a curve, `norm_le_exp_mul_of_hasDerivWithinAt_of_logNorm_le` is Coppel's inequality: if
`v̇ = J(t) v` on `[t₀, t₁]`, with a continuous derivative, and `μ(J(t)) ≤ -c`, then
`‖v(t)‖ ≤ e^{-c(t - t₀)} ‖v(t₀)‖`.

On a real inner product space the pairing is the inner product, so:

* `logNorm_le_iff_inner_le` — `μ(A) ≤ c` iff `⟪A v, v⟫ ≤ c ‖v‖²` for all `v`;
* `logNorm_isGreatest_inner` — in finite dimension, `μ(A)` is the largest eigenvalue of the
  symmetric part `(A + A*) / 2`, with `A*` the adjoint for that inner product.
* `logNorm_neg_of_inner_symmetricPart_neg` — hence a negative definite symmetric part gives
  `μ(A) < 0`.

References: F. Bullo, *Contraction Theory for Dynamical Systems* (ed. 1.0, 2022), equation (2.22),
Remark 2.9, Lemma 2.10 and Definition 2.17; A. V. Proskurnikov and F. Bullo, *Regular Pairings for
Nonquadratic Lyapunov Functions and Contraction Analysis*, SIAM J. Control Optim. 64(1):496–521
(2026), doi:10.1137/24M1689685, Definitions 2.1 and 3.1 and Theorem 3.5.
-/

@[expose] public section

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped LogNorm

/-- The log norm is the right derivative of `h ↦ ‖I + h A‖` at `0`, and that derivative exists. -/
lemma hasDerivWithinAt_norm_one_add_smul (A : E →L[ℝ] E) :
    HasDerivWithinAt (fun h : ℝ => ‖1 + h • A‖) (μ A) (Ioi 0) 0 :=
  hasDerivWithinAt_norm_add_smul A 1

namespace RegularPairing

/-- **Lumer's inequality**: `⟦A x; x⟧ ≤ μ(A) ‖x‖²`, for every regular pairing. -/
@[blueprint "thm:regularPairing-pairing-le-logNorm"
  (title := "Lumer's inequality")
  (statement := /-- For a regular pairing (\cref{def:regularPairing}) and a bounded linear operator
    $A$, $\pair{A x}{x} \le \mu(A) \|x\|^2$ for all $x$ (\cref{def:logNorm}).

    Reference: Proskurnikov and Bullo, SIAM J. Control Optim. (2026), Theorem 3.5 (iv). -/)
  (proof := /-- By Deimling's inequality (\cref{thm:regularPairing-le-ofNorm}),
    $\pair{Ax}{x}$ is at most $\|x\|$ times the right derivative of $h \mapsto \|x + h A x\|$
    at $0$.  That function lies below $h \mapsto \|I + h A\| \, \|x\|$ and touches it at $0$, so
    its right derivative is at most $\mu(A) \|x\|$
    (\cref{lem:hasDerivWithinAt-le-of-le-of-eq}). -/)]
theorem pairing_le_logNorm (p : RegularPairing E) (A : E →L[ℝ] E) (x : E) :
    ⟦A x; x⟧_p ≤ μ A * ‖x‖ ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have : Nontrivial E := ⟨⟨x, 0, hx⟩⟩
  -- `‖x + h A x‖ ≤ ‖I + h A‖ ‖x‖`, with equality at `h = 0`
  have hle := (hasDerivWithinAt_norm_add_smul (A x) x).le_of_le_of_eq
    ((hasDerivWithinAt_norm_one_add_smul A).mul_const ‖x‖) (by simp)
    (Eventually.of_forall fun h => by simpa using ((1 : E →L[ℝ] E) + h • A).le_opNorm x)
  calc p (A x) x ≤ ofNorm E (A x) x := p.le_ofNorm _ _
    _ ≤ ‖x‖ * (μ A * ‖x‖) := by
        rw [ofNorm_apply]
        exact mul_le_mul_of_nonneg_left hle (norm_nonneg x)
    _ = μ A * ‖x‖ ^ 2 := by ring

/-- **The converse of Lumer's inequality**: if `⟦A x; x⟧ ≤ c ‖x‖²` for all `x`, then `μ(A) ≤ c`. -/
@[blueprint "thm:regularPairing-logNorm-le"
  (title := "Converse of Lumer's inequality")
  (statement := /-- For a regular pairing (\cref{def:regularPairing}) on a nontrivial space, if
    $\pair{A x}{x} \le c \|x\|^2$ for all $x$, then $\mu(A) \le c$ (\cref{def:logNorm}).  With
    \cref{thm:regularPairing-pairing-le-logNorm}, this is Lumer's equality
    $\mu(A) = \sup_{x \ne 0} \pair{Ax}{x} / \|x\|^2$.

    Reference: Proskurnikov and Bullo, SIAM J. Control Optim. (2026), Theorem 3.5 (vii). -/)
  (proof := /-- Fix $x$, $h > 0$ with $hc < 1$, and $y = x + h A x$.  The right derivative of
    $s \mapsto \|y - s A x\|$ at $0$ is at most its difference quotient at $s = h$, which is
    $(\|x\| - \|y\|)/h$; by the lower Deimling inequality
    (\cref{thm:regularPairing-le-ofNorm}) this gives
    $\|y\|(\|y\| - \|x\|) \le h \pair{A x}{y}$.  Since $A x = A y - h A^2 x$, subadditivity and
    Cauchy--Schwarz give $\pair{Ax}{y} \le c \|y\|^2 + h \|A\|^2 \|x\| \|y\|$.  Hence
    $(1 - hc)\|y\| \le (1 + h^2 \|A\|^2)\|x\|$, that is,
    $\|I + h A\| \le (1 + h^2 \|A\|^2)/(1 - h c)$, a function equal to $1$ at $h = 0$ with right
    derivative $c$ there (\cref{lem:hasDerivWithinAt-le-of-le-of-eq}). -/)]
theorem logNorm_le [Nontrivial E] (p : RegularPairing E) {A : E →L[ℝ] E} {c : ℝ}
    (hc : ∀ x, ⟦A x; x⟧_p ≤ c * ‖x‖ ^ 2) : μ A ≤ c := by
  set K := ‖A‖ ^ 2
  -- for small `h > 0`, `‖I + h A‖ ≤ (1 + h² ‖A‖²) / (1 - h c)`, which has right derivative `c`
  have hg : HasDerivWithinAt (fun h : ℝ => (1 + h * h * K) / (1 - h * c)) c (Ioi 0) 0 :=
    (HasDerivAt.fun_div
      ((((hasDerivAt_id' (0 : ℝ)).mul (hasDerivAt_id' 0)).mul_const K).const_add 1)
      (((hasDerivAt_id' (0 : ℝ)).mul_const c).const_sub 1) (by norm_num)).hasDerivWithinAt
      |>.congr_deriv (by simp)
  have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), h * c < 1 := nhdsWithin_le_nhds
    (((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).eventually (gt_mem_nhds one_pos))
  refine (hasDerivWithinAt_norm_one_add_smul A).le_of_le_of_eq hg (by simp) ?_
  filter_upwards [self_mem_nhdsWithin, hsmall] with h (hh : 0 < h) hhc
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (by positivity) (by linarith))
    fun x => ?_
  set y := x + h • A x with hy
  rw [show ((1 : E →L[ℝ] E) + h • A) x = y by simp [hy], div_mul_eq_mul_div,
    le_div_iff₀ (by linarith)]
  -- `‖y‖ (‖y‖ - ‖x‖) ≤ h ⟦A x; y⟧`: the slope of `s ↦ ‖y - s A x‖` and the lower Deimling bound
  have hslope := derivWithin_norm_add_smul_le (-(A x)) y hh
  rw [show y + h • -(A x) = x by simp [hy], le_div_iff₀ hh] at hslope
  have hdeim := p.neg_ofNorm_neg_le (A x) y
  rw [ofNorm_apply] at hdeim
  -- `⟦A x; y⟧ ≤ c ‖y‖² + h ‖A‖² ‖x‖ ‖y‖`, from `A x = A y - h A² x`
  have hAx : A x = A y + (-h) • A (A x) := by
    rw [hy, map_add, map_smul]
    module
  have hpair : p (A x) y ≤ c * ‖y‖ ^ 2 + ‖(-h) • A (A x)‖ * ‖y‖ := by
    conv_lhs => rw [hAx]
    exact (p.add_left_le _ _ _).trans (add_le_add (hc y) (p.le_norm_mul_norm _ _))
  have hA2 : ‖(-h) • A (A x)‖ ≤ h * (K * ‖x‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hh]
    gcongr
    calc ‖A (A x)‖ ≤ ‖A‖ * ‖A x‖ := A.le_opNorm _
      _ ≤ ‖A‖ * (‖A‖ * ‖x‖) := by gcongr; exact A.le_opNorm x
      _ = K * ‖x‖ := by ring
  rcases (norm_nonneg y).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    positivity
  have key : ‖y‖ * ((1 - h * c) * ‖y‖) ≤ ‖y‖ * ((1 + h * h * K) * ‖x‖) := by
    nlinarith [mul_le_mul_of_nonneg_left hslope (norm_nonneg y),
      mul_le_mul_of_nonneg_left hdeim hh.le, mul_le_mul_of_nonneg_left hpair hh.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA2 (norm_nonneg y)) hh.le]
  linarith [le_of_mul_le_mul_left key h0]

/-- **Lumer's equality**: `μ(A) = sup_{x ≠ 0} ⟦A x; x⟧ / ⟦x; x⟧`, for every regular pairing.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 3.28 (RP7). -/
@[blueprint "ctds:fact:regular-pairing:quadratic-equality:quotient"
  (title := "Lumer's equality")
  (statement := /-- For a regular pairing $\pair{\cdot}{\cdot}$ (\cref{def:regularPairing}) on a
    nontrivial real normed space and a bounded linear operator $A$ (\cref{def:logNorm}),
    \[ \mu(A) = \sup_{x \ne 0} \frac{\pair{A x}{x}}{\pair{x}{x}}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~3.28
    (RP7). -/)
  (proof := /-- For $x \ne 0$, $\pair{x}{x} = \|x\|^2 > 0$, so by Lumer's inequality
    (\cref{thm:regularPairing-pairing-le-logNorm}) every quotient is at most $\mu(A)$, so the
    supremum $s$ over this nonempty set is a real number and $s \le \mu(A)$.  Conversely
    $\pair{A x}{x} \le s \|x\|^2$ for every $x$ (for $x = 0$ both sides vanish), so
    $\mu(A) \le s$ by the converse of Lumer's inequality
    (\cref{thm:regularPairing-logNorm-le}). -/)]
theorem logNorm_eq_iSup_div [Nontrivial E] (p : RegularPairing E) (A : E →L[ℝ] E) :
    μ A = ⨆ x : {x : E // x ≠ 0}, ⟦A x; x⟧_p / ⟦x; x⟧_p := by
  have : Nonempty {x : E // x ≠ 0} := nonempty_subtype.2 (exists_ne 0)
  -- every quotient is at most `μ A`, by Lumer's inequality
  have hle (x : {x : E // x ≠ 0}) : ⟦A x; x⟧_p / ⟦x; x⟧_p ≤ μ A := by
    rw [p.self, div_le_iff₀ (pow_pos (norm_pos_iff.2 x.2) 2)]
    exact p.pairing_le_logNorm A x
  -- conversely `⟦A x; x⟧ ≤ (⨆ quotients) ‖x‖²`, so `μ A` is at most the supremum
  refine le_antisymm (p.logNorm_le fun x => ?_) (ciSup_le hle)
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have h := le_ciSup ⟨μ A, forall_mem_range.2 hle⟩ (⟨x, hx⟩ : {x : E // x ≠ 0})
  rwa [p.self, div_le_iff₀ (pow_pos (norm_pos_iff.2 hx) 2)] at h

/-- **Lumer's equality on the unit sphere**: `μ(A) = sup_{‖x‖ = 1} ⟦A x; x⟧`, for every regular
pairing.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 3.28 (RP7). -/
@[blueprint "ctds:fact:regular-pairing:quadratic-equality:unit-sphere"
  (title := "Lumer's equality on the unit sphere")
  (statement := /-- For a regular pairing $\pair{\cdot}{\cdot}$ (\cref{def:regularPairing}) on a
    nontrivial real normed space and a bounded linear operator $A$ (\cref{def:logNorm}),
    \[ \mu(A) = \sup_{\|x\| = 1} \pair{A x}{x}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~3.28
    (RP7). -/)
  (proof := /-- For $x \ne 0$ and $u = x / \|x\|$, weak homogeneity in both arguments and
    $\pair{x}{x} = \|x\|^2$ give $\pair{A x}{x} / \pair{x}{x} = \pair{A u}{u}$, and every unit
    vector is such a $u$.  So the two suprema are over the same values
    (\cref{ctds:fact:regular-pairing:quadratic-equality:quotient}). -/)]
theorem logNorm_eq_iSup_norm_eq_one [Nontrivial E] (p : RegularPairing E) (A : E →L[ℝ] E) :
    μ A = ⨆ x : {x : E // ‖x‖ = 1}, ⟦A x; x⟧_p := by
  -- the two suprema are over the same values: the quotient at `x ≠ 0` is the value at
  -- `x / ‖x‖`, and the value at a unit vector `u` is the quotient at `u`
  rw [p.logNorm_eq_iSup_div A]
  refine congrArg sSup (Set.ext fun c => ⟨?_, ?_⟩)
  · rintro ⟨⟨x, hx⟩, rfl⟩
    refine ⟨⟨‖x‖⁻¹ • x, norm_smul_inv_norm hx⟩, ?_⟩
    have hn : 0 ≤ ‖x‖⁻¹ := inv_nonneg.2 (norm_nonneg x)
    simp only [map_smul, p.smul_left _ hn, p.smul_right _ hn, p.self]
    field_simp
  · rintro ⟨⟨u, hu⟩, rfl⟩
    exact ⟨⟨u, norm_ne_zero_iff.1 (hu ▸ one_ne_zero)⟩, by simp [p.self, hu]⟩

end RegularPairing

/-! ### Basic properties -/

open RegularPairing

@[simp] lemma logNorm_zero : μ (0 : E →L[ℝ] E) = 0 := by
  simp [logNorm]

section Properties

variable [Nontrivial E]

/-- **Subadditivity of the log norm**, `μ(A + B) ≤ μ(A) + μ(B)`. -/
@[blueprint "lem:logNorm-add-le"
  (title := "Subadditivity of the log norm")
  (latexEnv := "lemma")
  (statement := /-- $\mu(A + B) \le \mu(A) + \mu(B)$ (\cref{def:logNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~1.0), Lemma 2.10,
    (2.29b). -/)
  (proof := /-- For the regular pairing of the norm, subadditivity and Lumer's inequality give
    $\pair{(A + B)x}{x} \le \pair{Ax}{x} + \pair{Bx}{x} \le (\mu(A) + \mu(B))\|x\|^2$; apply
    \cref{thm:regularPairing-logNorm-le}. -/)]
theorem logNorm_add_le (A B : E →L[ℝ] E) : μ (A + B) ≤ μ A + μ B :=
  RegularPairing.logNorm_le (ofNorm E) fun x => by
    rw [add_apply, add_mul]
    exact ((ofNorm E).add_left_le _ _ _).trans (add_le_add
      ((ofNorm E).pairing_le_logNorm A x) ((ofNorm E).pairing_le_logNorm B x))

/-- **Perturbations that cannot decrease the log norm**: adding `B` never decreases the log norm,
`μ(A) ≤ μ(A + B)` for every `A`, exactly when `μ(-B) ≤ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E3.23,
equation (3.86). -/
@[blueprint "ctds:eq:equivalence:mu-monotone-perturbation"
  (title := "Perturbations that cannot decrease a log norm")
  (latexEnv := "lemma")
  (statement := /-- For every bounded linear operator $B$ (\cref{def:logNorm}),
    \[ \mu(A) \le \mu(A + B) \ \text{ for all } A \qquad\iff\qquad \mu(-B) \le 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E3.23, equation~(3.86). -/)
  (proof := /-- If $\mu(-B) \le 0$, subadditivity (\cref{lem:logNorm-add-le}) gives
    $\mu(A) = \mu(A + B - B) \le \mu(A + B) + \mu(-B) \le \mu(A + B)$.  Conversely, take
    $A = -B$: $\mu(-B) \le \mu(0) = 0$. -/)]
theorem logNorm_le_logNorm_add_iff (B : E →L[ℝ] E) :
    (∀ A : E →L[ℝ] E, μ A ≤ μ (A + B)) ↔ μ (-B) ≤ 0 := by
  refine ⟨fun h => by simpa using h (-B), fun h A => ?_⟩
  calc μ A = μ (A + B + -B) := by rw [add_neg_cancel_right]
    _ ≤ μ (A + B) + μ (-B) := logNorm_add_le _ _
    _ ≤ μ (A + B) := add_le_of_nonpos_right h

/-- **Positive homogeneity of the log norm**, `μ(a A) = a μ(A)` for `a ≥ 0`.  For `a < 0`,
`μ(a A) = |a| μ(-A)`. -/
@[blueprint "lem:logNorm-smul"
  (title := "Positive homogeneity of the log norm")
  (latexEnv := "lemma")
  (statement := /-- $\mu(a A) = a \, \mu(A)$ for $a \ge 0$ (\cref{def:logNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~1.0), Lemma 2.10,
    (2.29a). -/)
  (proof := /-- $\pair{aAx}{x} = a \pair{Ax}{x} \le a \mu(A) \|x\|^2$ gives $\mu(aA) \le a\mu(A)$;
    for $a > 0$, apply this to $a^{-1}$ and $aA$ for the reverse. -/)]
theorem logNorm_smul (A : E →L[ℝ] E) {a : ℝ} (ha : 0 ≤ a) : μ (a • A) = a * μ A := by
  have hle : ∀ {a : ℝ}, 0 ≤ a → ∀ B : E →L[ℝ] E, μ (a • B) ≤ a * μ B := fun ha B =>
    RegularPairing.logNorm_le (ofNorm E) fun x => by
      rw [smul_apply, (ofNorm E).smul_left _ ha, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((ofNorm E).pairing_le_logNorm B x) ha
  refine le_antisymm (hle ha A) ?_
  rcases ha.eq_or_lt with rfl | ha
  · simp
  calc a * μ A = a * μ (a⁻¹ • a • A) := by
        rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    _ ≤ a * (a⁻¹ * μ (a • A)) :=
        mul_le_mul_of_nonneg_left (hle (inv_nonneg.2 ha.le) _) ha.le
    _ = μ (a • A) := by field_simp

/-- **Homogeneity of the log norm for `a ≤ 0`**, `μ(a A) = |a| μ(-A)`. -/
lemma logNorm_smul_of_nonpos (A : E →L[ℝ] E) {a : ℝ} (ha : a ≤ 0) : μ (a • A) = -a * μ (-A) := by
  rw [← logNorm_smul _ (neg_nonneg.2 ha), smul_neg, neg_smul, _root_.neg_neg]

/-- **The translation property of the log norm**, `μ(A + c I) = μ(A) + c`. -/
@[blueprint "lem:logNorm-add-smul-one"
  (title := "Translation property of the log norm")
  (latexEnv := "lemma")
  (statement := /-- $\mu(A + c I) = \mu(A) + c$ for every $c \in \mathbb{R}$
    (\cref{def:logNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~1.0), Lemma 2.10,
    (2.29c). -/)
  (proof := /-- By partial linearity (\cref{lem:regularPairing-add-smul-self}),
    $\pair{Ax + cx}{x} = \pair{Ax}{x} + c\|x\|^2 \le (\mu(A) + c)\|x\|^2$, so
    $\mu(A + cI) \le \mu(A) + c$; apply this to $A + cI$ and $-c$ for the reverse. -/)]
theorem logNorm_add_smul_one (A : E →L[ℝ] E) (c : ℝ) :
    μ (A + c • (1 : E →L[ℝ] E)) = μ A + c := by
  have hle (B : E →L[ℝ] E) (c : ℝ) : μ (B + c • (1 : E →L[ℝ] E)) ≤ μ B + c :=
    RegularPairing.logNorm_le (ofNorm E) fun x => by
      rw [add_apply, smul_apply, one_apply_eq_self, (ofNorm E).add_smul_self, add_mul]
      exact add_le_add_left ((ofNorm E).pairing_le_logNorm B x) _
  refine le_antisymm (hle A c) ?_
  have h := hle (A + c • 1) (-c)
  rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero] at h
  linarith

/-- `μ(c I) = c`. -/
lemma logNorm_smul_one (c : ℝ) : μ (c • (1 : E →L[ℝ] E)) = c := by
  simpa using logNorm_add_smul_one (0 : E →L[ℝ] E) c

/-- **The log norm is at most the norm**, `μ(A) ≤ ‖A‖`. -/
lemma logNorm_le_norm (A : E →L[ℝ] E) : μ A ≤ ‖A‖ :=
  RegularPairing.logNorm_le (ofNorm E) fun x => by
    calc ofNorm E (A x) x ≤ ‖A x‖ * ‖x‖ := (ofNorm E).le_norm_mul_norm _ _
      _ ≤ ‖A‖ * ‖x‖ * ‖x‖ := by gcongr; exact A.le_opNorm x
      _ = ‖A‖ * ‖x‖ ^ 2 := by ring

/-- **The perturbation property of the log norm**, `μ(A) ≤ μ(B) + ‖A - B‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.3 (LN5). -/
@[blueprint "ctds:eq:lognorm:difference-norm"
  (title := "Perturbation property of the log norm")
  (latexEnv := "lemma")
  (statement := /-- $\mu(A) \le \mu(B) + \|A - B\|$ (\cref{def:logNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~3.3
    (LN5). -/)
  (proof := /-- By subadditivity (\cref{lem:logNorm-add-le}),
    $\mu(A) \le \mu(B) + \mu(A - B) \le \mu(B) + \|A - B\|$, since $\mu(C) \le \|C\|$ by
    Cauchy--Schwarz. -/)]
theorem logNorm_le_logNorm_add_norm_sub (A B : E →L[ℝ] E) : μ A ≤ μ B + ‖A - B‖ := by
  have := logNorm_add_le B (A - B)
  rw [add_sub_cancel] at this
  linarith [logNorm_le_norm (A - B)]

/-- **The log norm is `1`-Lipschitz**, `|μ(A) - μ(B)| ≤ ‖A - B‖`: the perturbation property
`logNorm_le_logNorm_add_norm_sub` applied with `A` and `B` in both orders. -/
@[blueprint "lem:abs-logNorm-sub-logNorm-le"
  (title := "Two-sided perturbation bound for the log norm")
  (latexEnv := "lemma")
  (statement := /-- $|\mu(A) - \mu(B)| \le \|A - B\|$ (\cref{def:logNorm}). -/)
  (proof := /-- Apply \cref{ctds:eq:lognorm:difference-norm} to $(A, B)$ and to $(B, A)$,
    using $\|B - A\| = \|A - B\|$. -/)]
theorem abs_logNorm_sub_logNorm_le (A B : E →L[ℝ] E) :
    |μ A - μ B| ≤ ‖A - B‖ := by
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · linarith [logNorm_le_logNorm_add_norm_sub A B]
  · linarith [logNorm_le_logNorm_add_norm_sub B A, norm_sub_rev A B]

/-- The log norm is `1`-Lipschitz, by the perturbation property; in particular it is
continuous. -/
lemma lipschitzWith_logNorm : LipschitzWith 1 (logNorm : (E →L[ℝ] E) → ℝ) :=
  LipschitzWith.of_dist_le_mul fun A B => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    exact abs_logNorm_sub_logNorm_le A B

/-- **The log norm is convex**, by subadditivity and positive homogeneity. -/
lemma convexOn_logNorm : ConvexOn ℝ univ (logNorm : (E →L[ℝ] E) → ℝ) :=
  ⟨convex_univ, fun A _ B _ a b ha hb _ => by
    simp only [smul_eq_mul]
    calc μ (a • A + b • B) ≤ μ (a • A) + μ (b • B) := logNorm_add_le _ _
      _ = a * μ A + b * μ B := by rw [logNorm_smul _ ha, logNorm_smul _ hb]⟩

/-- **The log norm on a polytope of operators** is at most its largest value at a vertex:
`μ(A) ≤ maxⱼ μ(Aⱼ)` for `A` in the convex hull of `A₁, …, Aₘ`.  For the norm, this is Mathlib's
`convexOn_norm` with `ConvexOn.le_sup_of_mem_convexHull`. -/
@[blueprint "thm:logNorm-le-sup-of-mem-convexHull"
  (title := "Log norm on a polytope of matrices")
  (statement := /-- If $A$ lies in the convex hull of $A_1, \dots, A_m$, then
    $\mu(A) \le \max_j \mu(A_j)$ (\cref{def:logNorm}). -/)
  (proof := /-- $\mu$ is convex, by subadditivity (\cref{lem:logNorm-add-le}) and positive
    homogeneity (\cref{lem:logNorm-smul}); a convex function on a polytope is at most its
    largest value at a vertex. -/)]
theorem logNorm_le_sup'_of_mem_convexHull {t : Finset (E →L[ℝ] E)} {A : E →L[ℝ] E}
    (hA : A ∈ convexHull ℝ (t : Set (E →L[ℝ] E))) :
    μ A ≤ t.sup' (Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨A, hA⟩)) logNorm :=
  convexOn_logNorm.le_sup_of_mem_convexHull (subset_univ _) hA

end Properties

/-- **The product property of the log norm**, `-μ(A) ‖x‖ ≤ ‖A x‖`.  Applied to `-A` it gives
`-μ(-A) ‖x‖ ≤ ‖A x‖` as well. -/
@[blueprint "lem:neg-logNorm-mul-norm-le"
  (title := "Product property of the log norm")
  (latexEnv := "lemma")
  (statement := /-- $-\mu(A) \|x\| \le \|Ax\|$ for all $x$ (\cref{def:logNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~1.0), Lemma 2.10,
    (2.29d). -/)
  (proof := /-- For the regular pairing of the norm, Cauchy--Schwarz and Lumer's inequality give
    $-\|Ax\| \|x\| \le \pair{Ax}{x} \le \mu(A)\|x\|^2$; divide by $\|x\|$. -/)]
theorem neg_logNorm_mul_norm_le (A : E →L[ℝ] E) (x : E) : -logNorm A * ‖x‖ ≤ ‖A x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have h₁ := (ofNorm E).pairing_le_logNorm A x
  have h₂ := (abs_le.1 ((ofNorm E).abs_le_norm_mul_norm (A x) x)).1
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  nlinarith

/-- The product property for `-A`, `-μ(-A) ‖x‖ ≤ ‖A x‖`. -/
lemma neg_logNorm_neg_mul_norm_le (A : E →L[ℝ] E) (x : E) : -μ (-A) * ‖x‖ ≤ ‖A x‖ := by
  simpa using neg_logNorm_mul_norm_le (-A) x

/-- **The lower bound property of the log norm**, `‖A x‖ ≥ max {-μ(A), -μ(-A)} ‖x‖`, written as
`-min {μ(A), μ(-A)} ‖x‖ ≤ ‖A x‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.3 (LN4). -/
@[blueprint "ctds:eq:lognorm:product"
  (title := "Lower bound property of the log norm")
  (latexEnv := "lemma")
  (statement := /-- $\|A x\| \ge \max\{-\mu(A), -\mu(-A)\} \|x\|$ for all $x$
    (\cref{def:logNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~3.3
    (LN4). -/)
  (proof := /-- Apply \cref{lem:neg-logNorm-mul-norm-le} to $A$ and to $-A$, using
    $\|(-A) x\| = \|A x\|$. -/)]
theorem neg_min_logNorm_mul_norm_le (A : E →L[ℝ] E) (x : E) :
    -min (μ A) (μ (-A)) * ‖x‖ ≤ ‖A x‖ := by
  rcases min_choice (μ A) (μ (-A)) with h | h <;> rw [h]
  · exact neg_logNorm_mul_norm_le A x
  · exact neg_logNorm_neg_mul_norm_le A x

/-- **An operator with negative log norm is invertible**: on a finite-dimensional space, if
`μ(A) < 0`, then `A` is invertible.  The operator form of `VectorNorm.isUnit_of_min_logNorm_neg`. -/
@[blueprint "lem:isInvertible-of-logNorm-neg"
  (title := "An operator with negative log norm is invertible")
  (latexEnv := "lemma")
  (statement := /-- Let $E$ be finite-dimensional and $A : E \to E$ linear.  If $\mu(A) < 0$
    (\cref{def:logNorm}), then $A$ is invertible. -/)
  (proof := /-- By the product property (\cref{lem:neg-logNorm-mul-norm-le}),
    $\|A x\| \ge -\mu(A) \|x\| > 0$ for every $x \ne 0$, so $A$ is injective; an injective
    linear map of a finite-dimensional space into itself is invertible. -/)]
theorem isInvertible_of_logNorm_neg [FiniteDimensional ℝ E] {A : E →L[ℝ] E} (hA : μ A < 0) :
    A.IsInvertible := by
  -- the product property: `-μ(A) ‖x‖ ≤ ‖A x‖ = 0` forces `x = 0`
  have hinj : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun x hx => norm_eq_zero.1 ?_
    have h := neg_logNorm_mul_norm_le A x
    rw [hx, norm_zero] at h
    exact le_antisymm (nonpos_of_mul_nonpos_right h (neg_pos.2 hA)) (norm_nonneg x)
  exact ⟨(LinearEquiv.ofInjectiveEndo (A : E →ₗ[ℝ] E) hinj).toContinuousLinearEquiv, by ext; rfl⟩

/-- **The uniform monotonicity property of the log norm**: if `μ(A) < 0`, then
`‖A⁻¹‖ ≤ -1 / μ(A)`. -/
@[blueprint "lem:opNorm-symm-le-of-logNorm-neg"
  (title := "Uniform monotonicity property of the log norm")
  (latexEnv := "lemma")
  (statement := /-- If $A$ is invertible and $\mu(A) < 0$, then
    $\|A^{-1}\| \le -1/\mu(A)$ (\cref{def:logNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~1.0), Lemma 2.10. -/)
  (proof := /-- The product property (\cref{lem:neg-logNorm-mul-norm-le}) at $x = A^{-1} y$ gives
    $-\mu(A) \|A^{-1} y\| \le \|y\|$. -/)]
theorem opNorm_symm_le_of_logNorm_neg (A : E ≃L[ℝ] E) (hA : μ (A : E →L[ℝ] E) < 0) :
    ‖(A.symm : E →L[ℝ] E)‖ ≤ -1 / μ (A : E →L[ℝ] E) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (div_pos_of_neg_of_neg (by norm_num) hA).le
    fun y => ?_
  have h := neg_logNorm_mul_norm_le (A : E →L[ℝ] E) (A.symm y)
  rw [ContinuousLinearEquiv.coe_coe, A.apply_symm_apply] at h
  rw [ContinuousLinearEquiv.coe_coe, div_mul_eq_mul_div, le_div_iff_of_neg hA]
  linarith

/-- **Inverse bound from the log norms of `A` and `-A`**: if `A` is invertible and
`min {μ(A), μ(-A)} < 0`, then `‖A⁻¹‖ ≤ -1 / min {μ(A), μ(-A)}`.  The case `μ(A) < 0` is
`opNorm_symm_le_of_logNorm_neg`. -/
@[blueprint "lem:opNorm-symm-le-of-min-logNorm-neg"
  (title := "Inverse bound from the log norms of A and -A")
  (latexEnv := "lemma")
  (statement := /-- If $A$ is invertible and $\min\{\mu(A), \mu(-A)\} < 0$
    (\cref{def:logNorm}), then $\|A^{-1}\| \le -1/\min\{\mu(A), \mu(-A)\}$. -/)
  (proof := /-- The lower bound property (\cref{ctds:eq:lognorm:product}) at $x = A^{-1} y$
    gives $-\min\{\mu(A), \mu(-A)\} \|A^{-1} y\| \le \|y\|$. -/)]
theorem opNorm_symm_le_of_min_logNorm_neg (A : E ≃L[ℝ] E)
    (hA : min (μ (A : E →L[ℝ] E)) (μ (-(A : E →L[ℝ] E))) < 0) :
    ‖(A.symm : E →L[ℝ] E)‖ ≤ -1 / min (μ (A : E →L[ℝ] E)) (μ (-(A : E →L[ℝ] E))) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (div_pos_of_neg_of_neg (by norm_num) hA).le
    fun y => ?_
  have h := neg_min_logNorm_mul_norm_le (A : E →L[ℝ] E) (A.symm y)
  rw [ContinuousLinearEquiv.coe_coe, A.apply_symm_apply] at h
  rw [ContinuousLinearEquiv.coe_coe, div_mul_eq_mul_div, le_div_iff_of_neg hA]
  linarith

namespace VectorNorm

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The log norm of `-A`**: in a norm `N` on `ℝⁿ`, `μ(-A)` is the log norm of the operator
`-A`. -/
@[blueprint "lem:vectorNorm-logNorm-neg-eq"
  (title := "Log norm of the negative of a matrix")
  (latexEnv := "lemma")
  (statement := /-- For a norm $N$ on $\mathbb{R}^n$ and $A \in \mathbb{R}^{n \times n}$, the log
    norm of $-A$ in $N$ (\cref{def:vectorNorm-logNorm}) is the log norm of the operator
    $x \mapsto -A x$ on $\mathbb{R}^n$ carrying $N$
    (\cref{def:vectorNorm-toContinuousLinearMap}). -/)
  (proof := /-- The map from matrices to operators is linear, so it sends $-A$ to $-A$. -/)]
theorem logNorm_neg_eq (N : VectorNorm ℝ (n → ℝ)) (A : Matrix n n ℝ) :
    N.logNorm (-A) = μ (-N.toContinuousLinearMap A) := by
  rw [VectorNorm.logNorm, map_neg]

/-- The log norm in `N` is the right derivative of `h ↦ ‖I + h A‖` at `0`, the induced norm. -/
lemma hasDerivWithinAt_opNorm_one_add_smul (N : VectorNorm ℝ (n → ℝ)) (A : Matrix n n ℝ) :
    HasDerivWithinAt (fun h : ℝ => N.opNorm (1 + h • A)) (N.logNorm A) (Ioi 0) 0 := by
  simpa only [logNorm, opNorm_def, map_add, map_one, map_smul] using
    hasDerivWithinAt_norm_one_add_smul (N.toContinuousLinearMap A)

/-- **The translation property of the matrix log norm**, `μ(A + γ I) = μ(A) + γ` in a norm `N` on
`ℝⁿ`. -/
@[blueprint "lem:vectorNorm-logNorm-add-smul-one"
  (title := "Translation property of the matrix log norm")
  (latexEnv := "lemma")
  (statement := /-- For $n \ge 1$, a norm $N$ on $\mathbb{R}^n$, $A \in \mathbb{R}^{n \times n}$
    and $\gamma \in \mathbb{R}$, the log norm in $N$ (\cref{def:vectorNorm-logNorm}) satisfies
    $\mu(A + \gamma I_n) = \mu(A) + \gamma$. -/)
  (proof := /-- The matrix $A + \gamma I_n$ acts as the operator $A + \gamma I$
    (\cref{def:vectorNorm-toContinuousLinearMap}); apply \cref{lem:logNorm-add-smul-one}. -/)]
theorem logNorm_add_smul_one [Nonempty n] (N : VectorNorm ℝ (n → ℝ)) (A : Matrix n n ℝ)
    (γ : ℝ) :
    N.logNorm (A + γ • 1) = N.logNorm A + γ := by
  rw [VectorNorm.logNorm, VectorNorm.logNorm, map_add, map_smul, map_one,
    _root_.logNorm_add_smul_one]

/-- **Uniform monotonicity, invertibility**: if `min {μ(A), μ(-A)} < 0` in a norm `N` on `ℝⁿ`,
then `A` is invertible.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.3 (LN6). -/
@[blueprint "ctds:eq:lognorm:uniform-monotonicity:isUnit"
  (title := "Uniform monotonicity of the log norm: invertibility")
  (latexEnv := "lemma")
  (statement := /-- Let $N$ be a norm on $\mathbb{R}^n$ and $A \in \mathbb{R}^{n \times n}$.  If
    $\min\{\mu(A), \mu(-A)\} < 0$ in $N$ (\cref{def:vectorNorm-logNorm}), then $A$ is
    invertible.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~3.3
    (LN6). -/)
  (proof := /-- By the lower bound property (\cref{lem:neg-logNorm-mul-norm-le}), applied to $A$
    and to $-A$, on $\mathbb{R}^n$ carrying $N$,
    $N(A x) \ge -\min\{\mu(A), \mu(-A)\} N(x) > 0$ for every $x \ne 0$, so $A$ has trivial
    kernel; a square matrix with trivial kernel is invertible. -/)]
theorem isUnit_of_min_logNorm_neg (N : VectorNorm ℝ (n → ℝ)) {A : Matrix n n ℝ}
    (hA : min (N.logNorm A) (N.logNorm (-A)) < 0) : IsUnit A := by
  rw [logNorm_neg_eq] at hA
  refine Matrix.mulVec_injective_iff_isUnit.1 fun x y hxy => ?_
  -- the lower bound property: `-min {μ(A), μ(-A)} N(x - y) ≤ N(A x - A y) = 0`
  have h := neg_min_logNorm_mul_norm_le (N.toContinuousLinearMap A) (WithVectorNorm.of N (x - y))
  rw [toContinuousLinearMap_apply, WithVectorNorm.norm_of, WithVectorNorm.norm_of,
    Matrix.mulVec_sub, hxy, sub_self, map_zero] at h
  exact sub_eq_zero.1 ((map_eq_zero_iff_eq_zero N).1 (le_antisymm
    (nonpos_of_mul_nonpos_right h (neg_pos.2 hA)) (apply_nonneg N _)))

/-- **The uniform monotonicity property of the log norm**: if `min {μ(A), μ(-A)} < 0` in a norm
`N` on `ℝⁿ`, the inverse of `A`, which exists by `isUnit_of_min_logNorm_neg`, satisfies
`‖A⁻¹‖ ≤ -1 / min {μ(A), μ(-A)}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.3 (LN6). -/
@[blueprint "ctds:eq:lognorm:uniform-monotonicity"
  (title := "Uniform monotonicity property of the log norm")
  (latexEnv := "lemma")
  (statement := /-- Let $N$ be a norm on $\mathbb{R}^n$ and $A \in \mathbb{R}^{n \times n}$.  If
    $\min\{\mu(A), \mu(-A)\} < 0$ in $N$ (\cref{def:vectorNorm-logNorm}), then the inverse of
    $A$, which exists by \cref{ctds:eq:lognorm:uniform-monotonicity:isUnit}, has induced norm
    (\cref{def:vectorNorm-opNorm})
    \[ \|A^{-1}\| \le -\frac{1}{\min\{\mu(A), \mu(-A)\}}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~3.3
    (LN6). -/)
  (proof := /-- $A$ is invertible (\cref{ctds:eq:lognorm:uniform-monotonicity:isUnit}), so the
    operator $x \mapsto A x$ on $\mathbb{R}^n$ carrying $N$ is invertible with inverse
    $x \mapsto A^{-1} x$.  The lower bound property (\cref{lem:neg-logNorm-mul-norm-le}),
    applied to $A$ and to $-A$ at $x = A^{-1} y$, gives
    $-\min\{\mu(A), \mu(-A)\} \|A^{-1} y\| \le \|y\|$. -/)]
theorem opNorm_inv_le_of_min_logNorm_neg (N : VectorNorm ℝ (n → ℝ)) {A : Matrix n n ℝ}
    (hA : min (N.logNorm A) (N.logNorm (-A)) < 0) :
    N.opNorm A⁻¹ ≤ -1 / min (N.logNorm A) (N.logNorm (-A)) := by
  -- `x ↦ A x` is invertible, with inverse `x ↦ A⁻¹ x`
  have hdet := (Matrix.isUnit_iff_isUnit_det A).1 (isUnit_of_min_logNorm_neg N hA)
  rw [logNorm_neg_eq] at hA ⊢
  exact opNorm_symm_le_of_min_logNorm_neg (.equivOfInverse' (N.toContinuousLinearMap A)
    (N.toContinuousLinearMap A⁻¹)
    (by rw [← ContinuousLinearMap.mul_def, ← map_mul, Matrix.mul_nonsing_inv _ hdet, map_one]; rfl)
    (by rw [← ContinuousLinearMap.mul_def, ← map_mul, Matrix.nonsing_inv_mul _ hdet, map_one]; rfl))
    hA

end VectorNorm

/-- The log norm is continuous. -/
@[fun_prop]
lemma continuous_logNorm : Continuous (logNorm : (E →L[ℝ] E) → ℝ) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact continuous_of_const fun A B => by
      congr 1
      ext x
      exact Subsingleton.elim _ _
  · exact lipschitzWith_logNorm.continuous

/-- **A norm-preserving change of coordinates preserves the operator norm**: if `e : E → F` is
linear, invertible and `‖e x‖ = ‖x‖`, then `‖e B e⁻¹‖ = ‖B‖`. -/
theorem opNorm_conj {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F)
    (he : ∀ x, ‖e x‖ = ‖x‖) (B : E →L[ℝ] E) : ‖(e ∘L B ∘L e.symm : F →L[ℝ] F)‖ = ‖B‖ := by
  rw [← e.conjContinuousAlgEquiv_apply]
  have he' (y : F) : ‖e.symm y‖ = ‖y‖ := by rw [← he, e.apply_symm_apply]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_)
  · rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply, he, ← he' y]
    exact B.le_opNorm _
  · calc ‖B x‖ = ‖e.conjContinuousAlgEquiv B (e x)‖ := by simp [he]
      _ ≤ ‖e.conjContinuousAlgEquiv B‖ * ‖e x‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖e.conjContinuousAlgEquiv B‖ * ‖x‖ := by rw [he]

/-- **A norm-preserving change of coordinates preserves the log norm**: if `e : E → F` is linear,
invertible and `‖e x‖ = ‖x‖`, then `μ(e A e⁻¹) = μ(A)`. -/
@[blueprint "lem:logNorm-conj"
  (title := "Log norm under a norm-preserving change of coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $e : E \to F$ be an invertible bounded linear map with $\|e x\| = \|x\|$
    for all $x$.  Then $\mu(e A e^{-1}) = \mu(A)$ for every bounded linear operator $A$ on $E$
    (\cref{def:logNorm}). -/)
  (proof := /-- Conjugation by $e$ preserves operator norms (both $\|e B e^{-1} y\| \le \|B\|
    \|y\|$ and $\|B x\| = \|e B e^{-1} (e x)\| \le \|e B e^{-1}\| \|x\|$), and
    $e(I + hA)e^{-1} = I + h \, eAe^{-1}$, so $\|I + h \, eAe^{-1}\| = \|I + hA\|$ for every
    $h$. -/)]
theorem logNorm_conj {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F)
    (he : ∀ x, ‖e x‖ = ‖x‖) (A : E →L[ℝ] E) :
    μ (e ∘L A ∘L e.symm : F →L[ℝ] F) = μ A := by
  rw [← e.conjContinuousAlgEquiv_apply]
  unfold logNorm
  congr 1
  ext h
  rw [← opNorm_conj e he (1 + h • A), ← e.conjContinuousAlgEquiv_apply, map_add, map_one,
    map_smul]

/-- **A linear isometry preserves the one-sided Lipschitz constant**: in the coordinates `z = e x`,
the map `G` on `C` becomes `z ↦ e (G (e⁻¹ z))` on `e C`, with the same constant. -/
@[blueprint "lem:oneSidedLipschitz-conj"
  (title := "One-sided Lipschitz constant under a norm-preserving change of coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $e : E \to F$ be a linear isometric isomorphism of real normed spaces,
    $C \subseteq E$ and $G : E \to E$.  The one-sided Lipschitz constant
    (\cref{def:oneSidedLipschitz}) of $z \mapsto e(G(e^{-1} z))$ on $e(C)$ equals that of $G$
    on $C$. -/)
  (proof := /-- $e$ is linear and preserves the norm, so it preserves the pairing of the norm,
    $\pair{e x}{e y} = \pair{x}{y}$, and the norm of differences.  Each quotient in the supremum
    over pairs of distinct points of $e(C)$ is the corresponding quotient over $C$. -/)]
theorem oneSidedLipschitz_conj {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (C : Set E) (G : E → E) :
    oneSidedLipschitz (e '' C) (fun z => e (G (e.symm z))) = oneSidedLipschitz C G := by
  have hp (x y : E) : normPairing (e x) (e y) = normPairing x y := by
    simp only [normPairing, ← map_smul, ← map_add, LinearIsometryEquiv.norm_map]
  simp only [_root_.oneSidedLipschitz, RegularPairing.oneSidedLipschitz,
    RegularPairing.ofNorm_eq_normPairing, iSup_image, e.symm_apply_apply, ← map_sub, hp,
    LinearIsometryEquiv.norm_map, e.injective.ne_iff]

/-! ### The log norm and the exponential -/

section Exponential

open NormedSpace

/-- Two functions that agree at `0` and differ by at most a multiple of the remainder
`‖e^{hA} - I - h A‖ = o(h)` of the exponential have the same right derivative at `0`. -/
private lemma hasDerivWithinAt_congr_exp_remainder [CompleteSpace E] (A : E →L[ℝ] E)
    {f g : ℝ → ℝ} {d C : ℝ} (hg : HasDerivWithinAt g d (Ioi 0) 0) (h0 : f 0 = g 0)
    (hfg : ∀ h, |f h - g h| ≤ C * ‖exp (h • A) - 1 - h • A‖) :
    HasDerivWithinAt f d (Ioi 0) 0 := by
  -- `e^{hA} = I + h A + o(h)`
  have hexp : HasDerivAt (fun h : ℝ => exp (h • A)) A 0 := by
    simpa using hasDerivAt_exp_smul_const' (𝕂 := ℝ) A 0
  rw [hasDerivWithinAt_iff_isLittleO] at hg ⊢
  rw [hasDerivAt_iff_isLittleO] at hexp
  refine (hg.add (Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound C
    (f := fun h => f h - g h) (Eventually.of_forall fun h => ?_))
    (hexp.mono nhdsWithin_le_nhds))).congr_left fun h => ?_
  · simpa using hfg h
  · rw [h0]
    ring

/-- **The log norm is the right derivative of the norm of the exponential at `0`**:
`d⁺/dh ‖e^{hA}‖ |_{h = 0} = μ(A)`. -/
@[blueprint "thm:hasDerivWithinAt-norm-exp-smul"
  (title := "The log norm as the right derivative of the norm of the exponential")
  (statement := /-- For a bounded linear operator $A$ on a real Banach space, the function
    $h \mapsto \|e^{hA}\|$ has right derivative $\mu(A)$ at $h = 0$ (\cref{def:logNorm}):
    \[ \frac{d}{dh} \|e^{hA}\| \Big|_{h = 0^+} = \mu(A). \] -/)
  (proof := /-- The exponential has derivative $A$ at $0$, so $e^{hA} = I + hA + R(h)$ with
    $\|R(h)\|/h \to 0$ as $h \to 0$.  By the triangle inequality
    $\bigl| \|e^{hA}\| - \|I + hA\| \bigr| \le \|R(h)\|$: the functions $h \mapsto \|e^{hA}\|$
    and $h \mapsto \|I + hA\|$ agree at $h = 0$ and differ by $o(h)$, so they have the same
    right derivative at $0$.  That of $h \mapsto \|I + hA\|$ exists
    (\cref{lem:hasDerivWithinAt-norm-add-smul}) and is $\mu(A)$ by definition. -/)]
theorem hasDerivWithinAt_norm_exp_smul [CompleteSpace E] (A : E →L[ℝ] E) :
    HasDerivWithinAt (fun h : ℝ => ‖exp (h • A)‖) (μ A) (Ioi 0) 0 := by
  -- `‖I + h A‖` has right derivative `μ A`, and `|‖e^{hA}‖ - ‖I + h A‖| ≤ ‖e^{hA} - I - h A‖`
  refine hasDerivWithinAt_congr_exp_remainder A (C := 1) (hasDerivWithinAt_norm_one_add_smul A)
    (by simp) fun h => ?_
  rw [one_mul, sub_sub]
  exact abs_norm_sub_norm_le _ _

/-- **The growth rate of the norm of a solution exists**: for every `x`, the limit
`lim_{h → 0⁺} (‖e^{hA} x‖ - ‖x‖) / h` exists, and equals the right derivative of `h ↦ ‖x + h A x‖`
at `0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 3.2,
equation (3.9). -/
@[blueprint "ctds:eq:lognorm:equivalent:limit"
  (title := "The growth rate of the norm of a solution exists")
  (statement := /-- For a bounded linear operator $A$ on a real Banach space and every vector
    $x$, the limit
    \[ \lim_{h \to 0^+} \frac{\|e^{hA} x\| - \|x\|}{h} \]
    exists and equals the right derivative of $h \mapsto \|x + h A x\|$ at $h = 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Remark~3.2,
    equation~(3.9). -/)
  (proof := /-- The function $h \mapsto \|x + h A x\|$ is convex, so it has a right derivative at
    $0$ (\cref{lem:hasDerivWithinAt-norm-add-smul}).  The exponential has derivative $A$ at $0$,
    so $e^{hA} x = x + h A x + R(h) x$ with $\|R(h)\|/h \to 0$ as $h \to 0$, and by the triangle
    inequality $\bigl| \|e^{hA} x\| - \|x + h A x\| \bigr| \le \|R(h)\| \, \|x\|$.  The two
    functions agree at $h = 0$ and differ by $o(h)$, so they have the same right derivative
    at $0$, as in \cref{thm:hasDerivWithinAt-norm-exp-smul}. -/)]
theorem hasDerivWithinAt_norm_exp_smul_apply [CompleteSpace E] (A : E →L[ℝ] E) (x : E) :
    HasDerivWithinAt (fun h : ℝ => ‖exp (h • A) x‖)
      (derivWithin (fun h : ℝ => ‖x + h • A x‖) (Ioi 0) 0) (Ioi 0) 0 := by
  -- `‖x + h A x‖` has a right derivative, and
  -- `|‖e^{hA} x‖ - ‖x + h A x‖| ≤ ‖e^{hA} - I - h A‖ ‖x‖`
  refine hasDerivWithinAt_congr_exp_remainder A (C := ‖x‖) (hasDerivWithinAt_norm_add_smul (A x) x)
    (by simp) fun h => ?_
  rw [mul_comm]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  simpa [sub_sub] using (exp (h • A) - 1 - h • A).le_opNorm x

/-- **The log norm is the largest growth rate of the norm of a unit vector** under `x ↦ e^{hA} x`:
`μ(A) = max_{‖x‖ = 1} lim_{h → 0⁺} (‖e^{hA} x‖ - ‖x‖) / h`, and the maximum is attained.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 3.2,
equation (3.9). -/
@[blueprint "ctds:eq:lognorm:equivalent"
  (title := "The log norm as the largest growth rate of the norm")
  (statement := /-- For a bounded linear operator $A$ on a nonzero finite-dimensional real normed
    space,
    \[ \mu(A) = \max_{\|x\| = 1} \lim_{h \to 0^+} \frac{\|e^{hA} x\| - \|x\|}{h} \]
    (\cref{def:logNorm}): for every unit vector $x$, the right derivative at $h = 0$ of
    $h \mapsto \|e^{hA} x\|$ (\cref{ctds:eq:lognorm:equivalent:limit}) is at most $\mu(A)$, and
    it equals $\mu(A)$ for some unit vector $x$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Remark~3.2,
    equation~(3.9). -/)
  (proof := /-- Write $d(x)$ for that right derivative.  Upper bound: for $\|x\| = 1$,
    $\|e^{hA} x\| \le \|e^{hA}\|$, with equality at $h = 0$, so $d(x) \le \mu(A)$
    (\cref{thm:hasDerivWithinAt-norm-exp-smul}, \cref{lem:hasDerivWithinAt-le-of-le-of-eq}).
    Lower bound: for $h > 0$ let $K_h$ be the set of unit vectors $x$ with
    $\|x + h A x\| \ge 1 + h \mu(A)$, a compact set.  It is nonempty: $\|I + h A\|$ is attained
    at a unit vector, since the unit sphere is compact, and $\|I + h A\| \ge 1 + h \mu(A)$, since
    the difference quotients of $h \mapsto \|I + h A\|$ lie above its right derivative
    (\cref{lem:derivWithin-norm-add-smul-le}).  By the triangle inequality, for $\|x\| = 1$ the
    quotient $(\|x + h A x\| - 1)/h$ is nondecreasing in $h > 0$, so $K_{h'} \subseteq K_h$ for
    $h' \le h$.  By Cantor's intersection theorem some unit vector $x_\star$ lies in every $K_h$:
    $\|x_\star + h A x_\star\| \ge 1 + h \mu(A)$ for all $h > 0$, with equality at $h = 0$.  Hence
    the right derivative of $h \mapsto \|x_\star + h A x_\star\|$ at $0$, which is $d(x_\star)$
    (\cref{ctds:eq:lognorm:equivalent:limit}), is at least $\mu(A)$. -/)]
theorem logNorm_isGreatest_hasDerivWithinAt_norm_exp_smul_apply [FiniteDimensional ℝ E]
    [Nontrivial E] (A : E →L[ℝ] E) :
    IsGreatest {d | ∃ x : E, ‖x‖ = 1 ∧
      HasDerivWithinAt (fun h : ℝ => ‖exp (h • A) x‖) d (Ioi 0) 0} (μ A) := by
  -- upper bound: `‖e^{hA} x‖ ≤ ‖e^{hA}‖`, with equality at `h = 0`
  have hub : μ A ∈ upperBounds {d | ∃ x : E, ‖x‖ = 1 ∧
      HasDerivWithinAt (fun h : ℝ => ‖exp (h • A) x‖) d (Ioi 0) 0} := by
    rintro d ⟨x, hx, hd⟩
    exact hd.le_of_le_of_eq (hasDerivWithinAt_norm_exp_smul A) (by simp [hx])
      (Eventually.of_forall fun h => by simpa [hx] using (exp (h • A)).le_opNorm x)
  refine ⟨?_, hub⟩
  -- lower bound: `K h`, the unit vectors `x` with `1 + h μ(A) ≤ ‖x + h A x‖`, for `h > 0`
  let K (h : Ioi (0 : ℝ)) : Set E :=
    Metric.sphere 0 1 ∩ {x | 1 + h * μ A ≤ ‖x + (h : ℝ) • A x‖}
  have hclosed (h : Ioi (0 : ℝ)) : IsClosed {x : E | 1 + h * μ A ≤ ‖x + (h : ℝ) • A x‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  -- the slopes `(‖x + h A x‖ - 1) / h` are nondecreasing in `h`, so `K` is monotone
  have hmono : ∀ a b : Ioi (0 : ℝ), (a : ℝ) ≤ b → K a ⊆ K b := by
    rintro ⟨a, ha : 0 < a⟩ ⟨b, hb : 0 < b⟩ (hab : a ≤ b) x
      ⟨hx, hxa : 1 + a * μ A ≤ ‖x + a • A x‖⟩
    rw [mem_sphere_zero_iff_norm] at hx
    have htri : b * ‖x + a • A x‖ ≤ (b - a) + a * ‖x + b • A x‖ := by
      calc b * ‖x + a • A x‖ = ‖(b - a) • x + a • (x + b • A x)‖ := by
            rw [← norm_smul_of_nonneg hb.le]
            congr 1
            module
        _ ≤ (b - a) + a * ‖x + b • A x‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, hx, Real.norm_of_nonneg (by linarith),
              Real.norm_of_nonneg ha.le, mul_one]
    refine ⟨mem_sphere_zero_iff_norm.2 hx, show 1 + b * μ A ≤ ‖x + b • A x‖ from ?_⟩
    nlinarith
  -- Cantor's intersection theorem: some unit vector `xstar` lies in every `K h`
  obtain ⟨xstar, hxstar⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K
    (fun h₁ h₂ => ⟨⟨min h₁ h₂, mem_Ioi.2 (lt_min h₁.2 h₂.2)⟩, hmono _ _ (min_le_left _ _),
      hmono _ _ (min_le_right _ _)⟩)
    (fun ⟨h, (hh : 0 < h)⟩ => by
      -- `‖I + h A‖` is attained at a unit vector, and `1 + h μ(A) ≤ ‖I + h A‖`
      obtain ⟨x, hx, hTx⟩ := ((isCompact_sphere (0 : E) 1).image
        ((1 + h • A).continuous.norm)).sSup_mem
        ((NormedSpace.sphere_nonempty.2 zero_le_one).image _)
      rw [ContinuousLinearMap.sSup_sphere_eq_norm] at hTx
      simp only [add_apply, one_apply_eq_self, smul_apply] at hTx
      have hμ : μ A ≤ (‖1 + h • A‖ - ‖(1 : E →L[ℝ] E)‖) / h :=
        derivWithin_norm_add_smul_le A 1 hh
      rw [norm_one, le_div_iff₀ hh] at hμ
      exact ⟨x, hx, show 1 + h * μ A ≤ ‖x + h • A x‖ by linarith⟩)
    (fun h => (isCompact_sphere 0 1).inter_right (hclosed h))
    (fun h => Metric.isClosed_sphere.inter (hclosed h))
  rw [mem_iInter] at hxstar
  have hxstar1 : ‖xstar‖ = 1 := mem_sphere_zero_iff_norm.1 (hxstar ⟨1, mem_Ioi.2 one_pos⟩).1
  refine ⟨xstar, hxstar1, ?_⟩
  -- `d(xstar)` is the right derivative of `‖xstar + h A xstar‖`, which lies above `1 + h μ(A)`
  have hd := hasDerivWithinAt_norm_exp_smul_apply A xstar
  convert hd using 1
  refine le_antisymm ?_ (hub ⟨xstar, hxstar1, hd⟩)
  simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (μ A)).const_add 1).hasDerivWithinAt
    |>.le_of_le_of_eq (hasDerivWithinAt_norm_add_smul (A xstar) xstar) (by simp [hxstar1])
    (eventually_nhdsWithin_of_forall fun h hh => (hxstar ⟨h, hh⟩).2)

/-- **The log norm is the right derivative of the logarithm of the norm of the exponential** at
`0`: `μ(A) = lim_{h → 0⁺} log ‖e^{hA}‖ / h`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 3.2. -/
@[blueprint "ctds:rem:lognorm-interpretation:log-derivative"
  (title := "The log norm as a logarithmic derivative")
  (statement := /-- For a bounded linear operator $A$ on a real Banach space, the function
    $h \mapsto \log \|e^{hA}\|$ has right derivative $\mu(A)$ at $h = 0$ (\cref{def:logNorm}):
    \[ \mu(A) = \lim_{h \to 0^+} \frac{\log \|e^{hA}\|}{h}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Remark~3.2. -/)
  (proof := /-- The function $h \mapsto \|e^{hA}\|$ equals $1$ at $h = 0$ and has right
    derivative $\mu(A)$ there (\cref{thm:hasDerivWithinAt-norm-exp-smul}); the logarithm has
    derivative $1$ at $1$.  By the chain rule, $h \mapsto \log \|e^{hA}\|$ has right derivative
    $\mu(A)$ at $0$, where its value is $\log 1 = 0$.  On the zero space both sides are $0$. -/)]
theorem hasDerivWithinAt_log_norm_exp_smul [CompleteSpace E] (A : E →L[ℝ] E) :
    HasDerivWithinAt (fun h : ℝ => Real.log ‖exp (h • A)‖) (μ A) (Ioi 0) 0 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- on the zero space every operator is `0`
    simp only [Subsingleton.elim _ (0 : E →L[ℝ] E), norm_zero, Real.log_zero, logNorm_zero]
    exact hasDerivWithinAt_const _ _ _
  · simpa using (hasDerivWithinAt_norm_exp_smul A).log (by simp)

end Exponential

/-! ### Growth along a curve -/

section Curve

open Real MeasureTheory

/-- **Coppel's inequality along a curve**: if a curve `v` satisfies `v̇ = J(t) v` within
`[t₀, t₁]`, with `J(t) v(t)` continuous, and `μ(J(t)) ≤ -c` on `[t₀, t₁)`, then
`‖v(t)‖ ≤ e^{-c(t - t₀)} ‖v(t₀)‖` on `[t₀, t₁]`.  The operators `J(t)` need not depend
continuously on `t`. -/
@[blueprint "lem:norm-le-exp-mul-of-hasDerivWithinAt-of-logNorm-le"
  (title := "Coppel's inequality along a curve")
  (latexEnv := "lemma")
  (statement := /-- Let $c \in \mathbb{R}$, $J : \mathbb{R} \to L(E)$, and let
    $v : \mathbb{R} \to E$ have, at every $t \in [t_0, t_1]$, the derivative
    $\dot v(t) = J(t)\, v(t)$ within $[t_0, t_1]$, with $t \mapsto J(t)\, v(t)$ continuous on
    $[t_0, t_1]$.  If $\mu(J(t)) \le -c$ (\cref{def:logNorm}) for $t \in [t_0, t_1)$, then
    \[ \|v(t)\| \le e^{-c (t - t_0)} \|v(t_0)\|, \qquad t \in [t_0, t_1]. \] -/)
  (proof := /-- The derivative $\dot v$ is continuous, so $v$ is locally Lipschitz on
    $[t_0, t_1]$ (\cref{lem:locallyLipschitzOn-of-hasDerivWithinAt}), hence Lipschitz on the
    compact $[t_0, t_1]$ and absolutely continuous there.  At every $t \in (t_0, t_1)$, Lumer's
    inequality (\cref{thm:regularPairing-pairing-le-logNorm}) gives
    \[ \pair{J v}{v} \le \mu(J)\, \|v\|^2 \le -c \|v\|^2 . \]
    The exponential bound from a pairing bound (\cref{thm:norm-le-exp-integral-of-pairing-le})
    with $b = -c$ gives $\|v(t)\| \le e^{-c (t - t_0)} \|v(t_0)\|$ on $[t_0, t_1]$. -/)]
theorem norm_le_exp_mul_of_hasDerivWithinAt_of_logNorm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : ℝ → E} {J : ℝ → E →L[ℝ] E} {c t₀ t₁ : ℝ}
    (hv : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt v (J t (v t)) (Icc t₀ t₁) t)
    (hJv : ContinuousOn (fun t => J t (v t)) (Icc t₀ t₁))
    (hJ : ∀ t ∈ Ico t₀ t₁, μ (J t) ≤ -c) :
    ∀ t ∈ Icc t₀ t₁, ‖v t‖ ≤ exp (-c * (t - t₀)) * ‖v t₀‖ := by
  intro t ht
  -- the derivative `J v` is continuous, so `v` is Lipschitz, hence absolutely continuous, on
  -- `[t₀, t₁]`
  have hab : t₀ ≤ t₁ := ht.1.trans ht.2
  obtain ⟨K, hK⟩ := ((locallyLipschitzOn_of_hasDerivWithinAt (convex_Icc t₀ t₁) hv hJv).mono
    (uIcc_of_le hab).subset).exists_lipschitzOnWith_of_compact isCompact_uIcc
  -- Lumer's inequality: `⟦J v; v⟧ ≤ μ(J) ‖v‖² ≤ -c ‖v‖²` on `(t₀, t₁)`; then the exponential
  -- bound from a pairing bound, with `b = -c`
  have h := (RegularPairing.ofNorm E).norm_le_exp_integral_of_pairing_le (b := fun _ => -c)
    intervalIntegrable_const hK.absolutelyContinuousOnInterval
    (ae_of_all _ fun r hr => (hv r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2))
    (ae_of_all _ fun r hr => ((RegularPairing.ofNorm E).pairing_le_logNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hJ r (Ioo_subset_Ico_self hr)) (sq_nonneg _))) t ht
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - t₀)] at h

end Curve

/-! ### Inner product spaces -/

section InnerProduct

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]

/-- **The log norm on a real inner product space is a quadratic-form bound**: `μ(A) ≤ c` iff
`⟪A v, v⟫ ≤ c ‖v‖²` for all `v`. -/
@[blueprint "thm:logNorm-le-iff-inner-le"
  (title := "The log norm on an inner product space")
  (statement := /-- On a real inner product space, $\mu(A) \le c$ if and only if
    $\langle A v, v \rangle \le c \|v\|^2$ for all $v$ (\cref{def:logNorm}). -/)
  (proof := /-- Lumer's property (\cref{thm:regularPairing-pairing-le-logNorm},
    \cref{thm:regularPairing-logNorm-le}) for the inner product
    (\cref{def:regularPairing-ofInner}). -/)]
theorem logNorm_le_iff_inner_le (A : E →L[ℝ] E) (c : ℝ) :
    μ A ≤ c ↔ ∀ v, ⟪A v, v⟫ ≤ c * ‖v‖ ^ 2 :=
  ⟨fun h v => ((RegularPairing.ofInner E).pairing_le_logNorm A v).trans
    (mul_le_mul_of_nonneg_right h (sq_nonneg _)), (RegularPairing.ofInner E).logNorm_le⟩

/-- **The log norm on a finite-dimensional real inner product space** is the largest eigenvalue of
the symmetric part `(A + A*) / 2`.  Here `A*` is the adjoint for *this* inner product: on `ℝⁿ` with
the standard inner product it is `Aᵀ` (`Matrix.logNorm_euclidean_isGreatest`); for a weighted
inner product `xᵀ P y` it is `P⁻¹ Aᵀ P`, and `Matrix.logNorm_weightedEuclidean_isGreatest` states
that case with `P` explicit. -/
theorem logNorm_isGreatest_inner [FiniteDimensional ℝ E] (A : E →L[ℝ] E) :
    IsGreatest {a | Module.End.HasEigenvalue
      (((2⁻¹ : ℝ) • (A + ContinuousLinearMap.adjoint A) : E →L[ℝ] E) : E →ₗ[ℝ] E) a}
      (μ A) := by
  set S : E →L[ℝ] E := (2⁻¹ : ℝ) • (A + ContinuousLinearMap.adjoint A)
  have hS (x : E) : ⟪S x, x⟫ = ⟪A x, x⟫ := by
    simp only [S, smul_apply, add_apply, real_inner_smul_left, inner_add_left,
      ContinuousLinearMap.adjoint_inner_left, real_inner_comm (A x)]
    ring
  have hsymm : (S : E →ₗ[ℝ] E).IsSymmetric := fun x y => by
    simp only [ContinuousLinearMap.coe_coe, S, smul_apply, add_apply, real_inner_smul_left,
      real_inner_smul_right, inner_add_left, inner_add_right,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
      real_inner_comm (A y)]
    ring
  -- every eigenvalue of `S` is at most `μ(A)`
  have hub (a : ℝ) (ha : Module.End.HasEigenvalue (S : E →ₗ[ℝ] E) a) : a ≤ μ A := by
    obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
    have h := (RegularPairing.ofInner E).pairing_le_logNorm A v
    rw [RegularPairing.ofInner_apply, ← hS, show S v = a • v from hv.apply_eq_smul,
      real_inner_smul_left, real_inner_self_eq_norm_sq] at h
    exact le_of_mul_le_mul_right h (pow_pos (norm_pos_iff.2 hv.2) 2)
  -- `μ(A)` is at most the supremum of the Rayleigh quotient of `S`, an eigenvalue of `S`
  have hev := hsymm.hasEigenvalue_iSup_of_finiteDimensional
  have hle : μ A ≤ ⨆ x : { x : E // x ≠ 0 },
      RCLike.re ⟪(S : E →ₗ[ℝ] E) x, x⟫ / ‖(x : E)‖ ^ 2 := by
    refine (RegularPairing.ofInner E).logNorm_le fun x => ?_
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hb : BddAbove (Set.range fun x : { x : E // x ≠ 0 } =>
        RCLike.re ⟪(S : E →ₗ[ℝ] E) x, x⟫ / ‖(x : E)‖ ^ 2) := by
      refine ⟨‖S‖, ?_⟩
      rintro _ ⟨⟨y, hy⟩, rfl⟩
      have hy' : 0 < ‖y‖ ^ 2 := by positivity
      simp only [ContinuousLinearMap.coe_coe, RCLike.re_to_real]
      rw [div_le_iff₀ hy']
      calc ⟪S y, y⟫ ≤ ‖S y‖ * ‖y‖ := real_inner_le_norm _ _
        _ ≤ ‖S‖ * ‖y‖ * ‖y‖ := by gcongr; exact S.le_opNorm y
        _ = ‖S‖ * ‖y‖ ^ 2 := by ring
    have h := le_ciSup hb ⟨x, hx⟩
    simp only [ContinuousLinearMap.coe_coe, RCLike.re_to_real] at h
    rw [div_le_iff₀ (by positivity)] at h
    rw [RegularPairing.ofInner_apply, ← hS]
    simpa only [ContinuousLinearMap.coe_coe, RCLike.re_to_real] using h
  exact ⟨le_antisymm (hub _ hev) hle ▸ hev, hub⟩

/-- **A negative definite symmetric part gives a negative log norm**: on a nontrivial
finite-dimensional real inner product space, if `⟪(A + A*) / 2 z, z⟫ < 0` for every `z ≠ 0`, then
`μ(A) < 0`.  With the Euclidean norm on the plant state this is the plant condition `μ_z(A) < 0`
of online feedback optimization.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remarks 7.10 (i). -/
@[blueprint "ctds:cor:OFO:euclidean-plant"
  (title := "Negative log norm from a negative symmetric part")
  (latexEnv := "lemma")
  (statement := /-- Let $Z$ be a nontrivial finite-dimensional real inner product space and
    $A : Z \to Z$ linear, with adjoint $A^*$.  If the symmetric part of $A$ is negative definite,
    $\langle \tfrac12 (A + A^*) z, z \rangle < 0$ for every $z \ne 0$, then $\mu(A) < 0$
    (\cref{def:logNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remarks~7.10~(i). -/)
  (proof := /-- On a finite-dimensional real inner product space, $\mu(A)$ is the largest
    eigenvalue of the symmetric part $S = \tfrac12 (A + A^*)$; in particular it is an eigenvalue
    of $S$.  For an eigenvector $v \ne 0$,
    $\mu(A) \|v\|^2 = \langle S v, v \rangle < 0$, so $\mu(A) < 0$. -/)]
theorem logNorm_neg_of_inner_symmetricPart_neg {Z : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] [Nontrivial Z] {A : Z →L[ℝ] Z}
    (hA : ∀ z ≠ 0, ⟪((2⁻¹ : ℝ) • (A + ContinuousLinearMap.adjoint A)) z, z⟫ < 0) :
    μ A < 0 := by
  -- `μ(A)` is an eigenvalue of the symmetric part; test `hA` on an eigenvector `v`
  obtain ⟨v, hv⟩ := (logNorm_isGreatest_inner A).1.exists_hasEigenvector
  have h := hA v hv.2
  rw [← ContinuousLinearMap.coe_coe, hv.apply_eq_smul, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at h
  exact neg_of_mul_neg_left h (by positivity)

end InnerProduct
