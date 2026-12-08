/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import LeanForControl.Contraction.Norms.Lp
public import Architect

/-!
# `Contraction.Norms.LpPairings` — the regular pairings of the weighted ℓ¹, ℓ², ℓ∞ norms

The regular pairings of the diagonally weighted ℓ¹ and ℓ∞ norms on `ℝⁿ`, in closed form, for a
weight `η > 0`:

* `RegularPairing.weightedSign hη` — the sign pairing `⟦x; y⟧ = ‖y‖_{1,[η]} Σᵢ sign(yᵢ) ηᵢ xᵢ`
  on `ℝⁿ` carrying `weightedL1 hη`;
* `RegularPairing.weightedMax hη` — the max pairing `⟦x; y⟧ = max_{i ∈ I} ηᵢ⁻² yᵢ xᵢ` on `ℝⁿ`
  carrying `weightedLinfty hη`, where `I = {i : |yᵢ| / ηᵢ = ‖y‖_{∞,[η]⁻¹}}`; it is the regular
  pairing of the norm, `RegularPairing.ofNorm_eq_weightedMax`.

The unweighted pairings `RegularPairing.sign` and `RegularPairing.max`, on Mathlib's ℓ¹ and ℓ∞
spaces `WithLp 1 (n → ℝ)` and `WithLp ∞ (n → ℝ)`, are the case `η = 1`, read through
`RegularPairing.comap`.  For `P ≻ 0`, the only regular pairing of `weightedEuclidean hP` is
`⟦x; y⟧ = xᵀ P y` (`RegularPairing.apply_eq_dotProduct_mulVec`).

Along a curve, the squared norm has the right derivative `2 ⟦ẋ; x⟧` for the max pairing
(`RegularPairing.hasDerivWithinAt_weightedLinfty_sq`), and `2 ⟦ẋ; x⟧` plus a term from the zero
entries of `x` for the sign pairing (`RegularPairing.hasDerivWithinAt_weightedL1_sq`).  The
pairings also make explicit the pairing tests for any regular pairing,
`VectorNorm.logNorm_weighted_le_iff_pairing` (`Lp.lean`) and
`VectorNorm.oneSidedLipschitz_le_iff_pairing` (`OneSidedLipschitz.lean`).

References:
A. V. Proskurnikov and F. Bullo, *Regular Pairings for Nonquadratic Lyapunov Functions and
Contraction Analysis*, SIAM J. Control Optim. 64(1):496–521 (2026), doi:10.1137/24M1689685.
-/

@[expose] public section

open scoped LogNorm ENNReal

namespace RegularPairing

open Set VectorNorm WithVectorNorm

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The weighted Euclidean norm -/

omit [DecidableEq n] in
open Matrix in
/-- **The regular pairing of a weighted Euclidean norm is its inner product**: for `P ≻ 0`, every
regular pairing of the norm `x ↦ √(xᵀ P x)` is `⟦x; y⟧ = xᵀ P y`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.6.1. -/
@[blueprint "ctds:def:regular-pairing:euclidean"
  (title := "The regular pairing of a weighted Euclidean norm")
  (statement := /-- For $P \succ 0$, every regular pairing (\cref{def:regularPairing}) on
    $\mathbb{R}^n$ carrying the weighted Euclidean norm $\|x\|_{2,P^{1/2}} = \sqrt{x^\top P x}$
    (\cref{def:vectorNorm-weightedEuclidean}, \cref{def:withVectorNorm}) is
    \[ \pair{x}{y}_{2,P^{1/2}} = x^\top P y. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.6.1. -/)
  (proof := /-- $\mathbb{R}^n$ carrying $\|\cdot\|_{2,P^{1/2}}$ is an inner product space with
    $\langle x, y \rangle = x^\top P y$ (\cref{def:withVectorNorm-innerProductSpace}), whose norm
    is differentiable away from $0$.  So the regular pairing is unique
    (\cref{ctds:rem:regular-unique:unique}) and equals the inner product, itself a regular
    pairing (\cref{def:regularPairing-ofInner}). -/)]
theorem apply_eq_dotProduct_mulVec {P : Matrix n n ℝ} (hP : P.PosDef)
    (q : RegularPairing (WithVectorNorm (weightedEuclidean hP)))
    (x y : WithVectorNorm (weightedEuclidean hP)) :
    ⟦x; y⟧_q = x.vec ⬝ᵥ (P *ᵥ y.vec) := by
  -- the norm of the inner product space is differentiable away from `0`
  rw [eq_of_differentiableAt_norm q (ofInner _) fun y hy => differentiableAt_id.norm ℝ hy]
  rfl

/-! ### The sign pairing -/

/-- `|sign(y) x| ≤ |x|`. -/
lemma sign_mul_le_abs (y x : ℝ) : (SignType.sign y : ℝ) * x ≤ |x| := by
  rcases lt_trichotomy y 0 with h | rfl | h
  · simp [sign_neg h, neg_le_abs]
  · simp
  · simp [sign_pos h, le_abs_self]

/-- **The weighted sign pairing** `⟦x; y⟧ = ‖y‖_{1,[η]} Σᵢ sign(yᵢ) ηᵢ xᵢ`, a regular pairing for
the diagonally weighted ℓ¹ norm. -/
@[blueprint "def:regularPairing-weightedSign"
  (title := "The weighted sign pairing")
  (statement := /-- For $\eta \in \mathbb{R}^n_{>0}$, on $\mathbb{R}^n$ carrying the diagonally
    weighted $\ell_1$ norm $\|x\|_{1,[\eta]} = \sum_i \eta_i |x_i|$
    (\cref{def:vectorNorm-weightedL1}, \cref{def:withVectorNorm}),
    \[ \pair{x}{y}_{1,[\eta]} = \|y\|_{1,[\eta]} \sum_i \operatorname{sign}(y_i) \, \eta_i x_i \]
    is a regular pairing (\cref{def:regularPairing}). -/)
  (proof := /-- It is linear in $x$, and $\operatorname{sign}(a y) = \operatorname{sign}(y)$ for
    $a > 0$.  Since $\operatorname{sign}(x_i) x_i = |x_i|$,
    $\pair{\pm x}{x}_{1,[\eta]} = \pm \|x\|_{1,[\eta]}^2$; since
    $\operatorname{sign}(y_i) x_i \le |x_i|$ and $\eta_i > 0$,
    $\pair{x}{y}_{1,[\eta]} \le \|x\|_{1,[\eta]} \|y\|_{1,[\eta]}$. -/)]
noncomputable def weightedSign {η : n → ℝ} (hη : ∀ i, 0 < η i) :
    RegularPairing (WithVectorNorm (weightedL1 hη)) where
  toFun x y := ‖y‖ * ∑ i, (SignType.sign (y.vec i) : ℝ) * (η i * x.vec i)
  add_left_le x₁ x₂ y := by
    simp only [vec_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, le_refl]
  smul_left a _ x y := by
    simp only [vec_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  smul_right a ha x y := by
    rcases ha.eq_or_lt with rfl | ha
    · simp
    simp only [vec_smul, Pi.smul_apply, smul_eq_mul, sign_mul, sign_pos ha, norm_smul,
      Real.norm_of_nonneg ha.le]
    simp [mul_assoc]
  neg_neg x y := by simp [Left.sign_neg]
  self x := by
    rw [sq]
    congr 1
    rw [norm_def, weightedL1_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm, sign_mul_self]
  le_norm_mul_norm x y := by
    rw [mul_comm ‖x‖]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg y)
    rw [norm_def, weightedL1_apply]
    exact Finset.sum_le_sum fun i _ => by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (sign_mul_le_abs _ _) (hη i).le
  neg_self x := by
    rw [sq, ← mul_neg]
    congr 1
    rw [norm_def, weightedL1_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [vec_neg, Pi.neg_apply, mul_neg, mul_neg, mul_left_comm, sign_mul_self]

@[simp]
lemma weightedSign_apply {η : n → ℝ} (hη : ∀ i, 0 < η i) (x y : WithVectorNorm (weightedL1 hη)) :
    weightedSign hη x y = ‖y‖ * ∑ i, (SignType.sign (y.vec i) : ℝ) * (η i * x.vec i) := rfl

variable (n) in
/-- **The sign pairing** `⟦x; y⟧₁ = ‖y‖₁ Σᵢ sign(yᵢ) xᵢ`, a regular pairing for the ℓ¹ norm: the
weighted sign pairing with `η = 1`, read on Mathlib's ℓ¹ space. -/
@[blueprint "def:regularPairing-sign"
  (title := "The sign pairing")
  (statement := /-- On $\mathbb{R}^n$ with the $\ell_1$ norm,
    \[ \pair{x}{y}_1 = \|y\|_1 \sum_i \operatorname{sign}(y_i) \, x_i \]
    is a regular pairing (\cref{def:regularPairing}). -/)
  (proof := /-- The weighted sign pairing (\cref{def:regularPairing-weightedSign}) with
    $\eta = \mathbb{1}_n$, read through the identity of $\mathbb{R}^n$, an isometry from the
    $\ell_1$ space onto $\mathbb{R}^n$ carrying $\sum_i |x_i|$
    (\cref{def:regularPairing-comap}). -/)]
noncomputable def sign : RegularPairing (WithLp 1 (n → ℝ)) :=
  (weightedSign fun _ : n => one_pos).comap
    { (WithLp.linearEquiv 1 ℝ (n → ℝ)).trans (WithVectorNorm.equiv _) with
      norm_map' := fun x => by simp [norm_def, PiLp.norm_eq_of_L1] }

@[simp]
lemma sign_apply (x y : WithLp 1 (n → ℝ)) :
    sign n x y = ‖y‖ * ∑ i, (SignType.sign (y i) : ℝ) * x i := by
  simp [sign, norm_def, PiLp.norm_eq_of_L1]

/-- **The squared weighted ℓ¹ norm along a curve**: if `x` has right derivative `v` at `t`, the
right derivative of `‖x‖²_{1,[η]}` at `t` is `2 (⟦v; x(t)⟧ + ‖x(t)‖ Σ_{i : xᵢ(t) = 0} ηᵢ |vᵢ|)`,
for the sign pairing.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 3.31. -/
@[blueprint "ctds:rem:curve-norm-derivative:sign"
  (title := "The weighted $\\ell_1$ norm along a curve")
  (statement := /-- For $\eta \in \mathbb{R}^n_{>0}$, if a curve $x : \mathbb{R} \to \mathbb{R}^n$
    has right derivative $\dot x(t)$ at $t$, then $s \mapsto \|x(s)\|_{1,[\eta]}^2$
    (\cref{def:vectorNorm-weightedL1}) has a right derivative $\frac{d^+}{dt}$ at $t$, and
    \[ \tfrac{d^+}{dt} \|x(t)\|_{1,[\eta]}^2 = 2 \Bigl( \pair{\dot x(t)}{x(t)}_{1,[\eta]}
      + \|x(t)\|_{1,[\eta]} \sum_{i : x_i(t) = 0} \eta_i |\dot x_i(t)| \Bigr), \]
    for the weighted sign pairing (\cref{def:regularPairing-weightedSign}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~3.31. -/)
  (proof := /-- By \cref{lem:hasDerivWithinAt-norm-sq} the right derivative is
    $2 \pair{\dot x(t)}{x(t)}_+$ for the regular pairing of the norm
    (\cref{def:regularPairing-ofNorm}).  For $y = x(t)$ and $v = \dot x(t)$ and small $h > 0$,
    $\eta_i |y_i + h v_i| = \eta_i |y_i| + h \eta_i \operatorname{sign}(y_i) v_i$ if $y_i \ne 0$ and
    $= h \eta_i |v_i|$ if $y_i = 0$, so
    $\pair{v}{y}_+ = \|y\|_{1,[\eta]} \bigl(\sum_i \operatorname{sign}(y_i) \eta_i v_i
    + \sum_{i : y_i = 0} \eta_i |v_i|\bigr)$, the sign pairing plus the stated term. -/)]
theorem hasDerivWithinAt_weightedL1_sq {η : n → ℝ} (hη : ∀ i, 0 < η i) {x : ℝ → n → ℝ}
    {v : n → ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x v (Ioi t) t) :
    HasDerivWithinAt (fun s => weightedL1 hη (x s) ^ 2)
      (2 * (⟦of _ v; of _ (x t)⟧_(weightedSign hη) +
        weightedL1 hη (x t) * ∑ i with x t i = 0, η i * |v i|)) (Ioi t) t := by
  -- along the line `h ↦ y + h v`, `|yᵢ + h vᵢ|` has right derivative `sign(yᵢ) vᵢ` at `0`, plus
  -- `|vᵢ|` when `yᵢ = 0`
  have hline (y : n → ℝ) : HasDerivWithinAt (fun h : ℝ => ∑ i, η i * |y i + h * v i|)
      (∑ i, η i * ((SignType.sign (y i) : ℝ) * v i + if y i = 0 then |v i| else 0)) (Ioi 0) 0 := by
    refine HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.const_mul (η i) ?_
    rcases eq_or_ne (y i) 0 with h0 | h0
    · -- `|0 + h vᵢ| = h |vᵢ|` for `h > 0`
      refine (((hasDerivAt_id (0 : ℝ)).mul_const |v i|).hasDerivWithinAt.congr
        (fun h (hh : 0 < h) => ?_) (by simp [h0])).congr_deriv (by simp [h0])
      simp [h0, abs_mul, abs_of_pos hh]
    · have hlin : HasDerivAt (fun h : ℝ => y i + h * v i) (v i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (y i)
      -- `|a| = √(a²)`, differentiable where `a ≠ 0`
      have hd := ((hlin.pow 2).sqrt (by simpa using h0)).hasDerivWithinAt (s := Ioi 0)
      simp only [Pi.pow_apply, Real.sqrt_sq_eq_abs] at hd
      refine hd.congr_deriv ?_
      rcases h0.lt_or_gt with h | h
      · simp [h, h.ne, abs_of_neg]
        field_simp
      · simp [h, h.ne', abs_of_pos]
  -- so the pairing of the norm is the sign pairing plus the term of the zero entries
  have hpair : ⟦of (weightedL1 hη) v; of _ (x t)⟧ = ⟦of _ v; of _ (x t)⟧_(weightedSign hη) +
      weightedL1 hη (x t) * ∑ i with x t i = 0, η i * |v i| := by
    have hnorm : (fun h : ℝ => ‖of (weightedL1 hη) (x t) + h • of _ v‖) =
        fun h => ∑ i, η i * |x t i + h * v i| := by
      funext h
      simp [norm_def]
    rw [ofNorm_apply, hnorm, (hline (x t)).derivWithin (uniqueDiffWithinAt_Ioi 0),
      weightedSign_apply, Finset.sum_filter]
    simp only [norm_of, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, mul_left_comm (η _)]
  exact (hasDerivWithinAt_norm_sq ((continuousLinearEquiv (weightedL1 hη)).hasFDerivAt
    |>.comp_hasDerivWithinAt t hx)).congr_deriv (congrArg (2 * ·) hpair)

/-! ### The max pairing -/

/-- `I = {i : |yᵢ| / ηᵢ = ‖y‖_{∞,[η]⁻¹}}`, the coordinates where `y` attains its diagonally weighted
sup norm. -/
noncomputable def weightedMaxIndices {η : n → ℝ} (hη : ∀ i, 0 < η i)
    (y : WithVectorNorm (weightedLinfty hη)) : Finset n :=
  Finset.univ.filter fun i => |y.vec i| / η i = ‖y‖

/-- `i` is an active coordinate of `y` iff `|yᵢ| / ηᵢ = ‖y‖_{∞,[η]⁻¹}`. -/
@[simp] lemma mem_weightedMaxIndices {η : n → ℝ} {hη : ∀ i, 0 < η i}
    {y : WithVectorNorm (weightedLinfty hη)} {i : n} :
    i ∈ weightedMaxIndices hη y ↔ |y.vec i| / η i = ‖y‖ := by
  simp [weightedMaxIndices]

omit [DecidableEq n] in
/-- `|yᵢ| / ηᵢ ≤ ‖y‖_{∞,[η]⁻¹}`. -/
lemma abs_div_le_norm_weightedLinfty [DecidableEq n] {η : n → ℝ} (hη : ∀ i, 0 < η i)
    (y : WithVectorNorm (weightedLinfty hη)) (i : n) : |y.vec i| / η i ≤ ‖y‖ := by
  rw [norm_def, weightedLinfty_apply]
  exact le_ciSup (f := fun i => |y.vec i| / η i) (Finite.bddAbove_range _) i

lemma weightedMaxIndices_nonempty [Nonempty n] {η : n → ℝ} (hη : ∀ i, 0 < η i)
    (y : WithVectorNorm (weightedLinfty hη)) : (weightedMaxIndices hη y).Nonempty := by
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => |y.vec i| / η i)
  exact ⟨i, mem_weightedMaxIndices.2 (by rw [norm_def, weightedLinfty_apply, hi])⟩

/-- The active coordinates do not change when `y` is scaled by `a > 0`. -/
lemma weightedMaxIndices_smul {η : n → ℝ} (hη : ∀ i, 0 < η i) {a : ℝ} (ha : 0 < a)
    (y : WithVectorNorm (weightedLinfty hη)) :
    weightedMaxIndices hη (a • y) = weightedMaxIndices hη y := by
  ext i
  simp only [mem_weightedMaxIndices, vec_smul, Pi.smul_apply, smul_eq_mul, norm_smul,
    Real.norm_of_nonneg ha.le, abs_mul, abs_of_pos ha, mul_div_assoc]
  exact mul_right_inj' ha.ne'

lemma weightedMaxIndices_neg {η : n → ℝ} (hη : ∀ i, 0 < η i)
    (y : WithVectorNorm (weightedLinfty hη)) :
    weightedMaxIndices hη (-y) = weightedMaxIndices hη y := by
  ext i
  simp

variable [Nonempty n]

/-- **The weighted max pairing** `⟦x; y⟧ = max_{i ∈ I} ηᵢ⁻² yᵢ xᵢ`, with
`I = {i : |yᵢ| / ηᵢ = ‖y‖_{∞,[η]⁻¹}}`, a regular pairing for the diagonally weighted ℓ∞ norm. -/
@[blueprint "def:regularPairing-weightedMax"
  (title := "The weighted max pairing")
  (statement := /-- For $\eta \in \mathbb{R}^n_{>0}$, on $\mathbb{R}^n$ carrying the diagonally
    weighted $\ell_\infty$ norm $\|x\|_{\infty,[\eta]^{-1}} = \max_i |x_i| / \eta_i$
    (\cref{def:vectorNorm-weightedLinfty}, \cref{def:withVectorNorm}),
    \[ \pair{x}{y}_{\infty,[\eta]^{-1}} = \max_{i \in I(y)} \eta_i^{-2} y_i x_i, \qquad
      I(y) = \{ i : |y_i| / \eta_i = \|y\|_{\infty,[\eta]^{-1}} \}, \]
    is a regular pairing (\cref{def:regularPairing}). -/)
  (proof := /-- A maximum of linear functions of $x$ is subadditive and positively homogeneous in
    $x$, and $I(a y) = I(y)$ for $a > 0$.  For $i \in I(x)$,
    $\pm \eta_i^{-2} x_i x_i = \pm \|x\|_{\infty,[\eta]^{-1}}^2$; and
    $\eta_i^{-2} y_i x_i \le (|y_i| / \eta_i)(|x_i| / \eta_i) \le \|y\|_{\infty,[\eta]^{-1}}
    \|x\|_{\infty,[\eta]^{-1}}$. -/)]
noncomputable def weightedMax {η : n → ℝ} (hη : ∀ i, 0 < η i) :
    RegularPairing (WithVectorNorm (weightedLinfty hη)) where
  toFun x y := (weightedMaxIndices hη y).sup' (weightedMaxIndices_nonempty hη y)
    fun i => y.vec i * x.vec i / η i ^ 2
  add_left_le x₁ x₂ y := Finset.sup'_le _ _ fun i hi => by
    rw [vec_add, Pi.add_apply, mul_add, add_div]
    exact add_le_add (Finset.le_sup' (fun i => y.vec i * x₁.vec i / η i ^ 2) hi)
      (Finset.le_sup' (fun i => y.vec i * x₂.vec i / η i ^ 2) hi)
  smul_left a ha x y := by
    rw [Finset.apply_sup'_eq_sup'_comp _ (a * ·) fun _ _ => mul_max_of_nonneg _ _ ha]
    exact Finset.sup'_congr _ rfl fun i _ => by
      simp only [vec_smul, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
      ring
  smul_right a ha x y := by
    rcases ha.eq_or_lt with rfl | ha
    · simp
    rw [Finset.apply_sup'_eq_sup'_comp _ (a * ·) fun _ _ => mul_max_of_nonneg _ _ ha.le]
    -- generalize the index set rather than use `Finset.sup'_congr` with a nontrivial set equality,
    -- whose cast of the nonemptiness proof makes the kernel time out
    have h : ∀ (s : Finset n) (H : s.Nonempty), s = weightedMaxIndices hη y →
        s.sup' H (fun i => (a • y).vec i * x.vec i / η i ^ 2) =
          (weightedMaxIndices hη y).sup' (weightedMaxIndices_nonempty hη y)
            ((a * ·) ∘ fun i => y.vec i * x.vec i / η i ^ 2) := by
      rintro s H rfl
      exact Finset.sup'_congr _ rfl fun i _ => by
        simp only [vec_smul, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
        ring
    exact h _ _ (weightedMaxIndices_smul hη ha y)
  neg_neg x y := by
    have h : ∀ (s : Finset n) (H : s.Nonempty), s = weightedMaxIndices hη y →
        s.sup' H (fun i => (-y).vec i * (-x).vec i / η i ^ 2) =
          (weightedMaxIndices hη y).sup' (weightedMaxIndices_nonempty hη y)
            fun i => y.vec i * x.vec i / η i ^ 2 := by
      rintro s H rfl
      simp only [vec_neg, Pi.neg_apply, mul_neg, neg_mul, _root_.neg_neg]
    exact h _ _ (weightedMaxIndices_neg hη y)
  self x := by
    rw [← Finset.sup'_const (weightedMaxIndices_nonempty hη x) (‖x‖ ^ 2)]
    exact Finset.sup'_congr _ rfl fun i hi => by
      rw [← mem_weightedMaxIndices.1 hi, div_pow, sq_abs, sq (x.vec i)]
  le_norm_mul_norm x y := Finset.sup'_le _ _ fun i _ => by
    have hi := (hη i).ne'
    calc y.vec i * x.vec i / η i ^ 2 = (y.vec i / η i) * (x.vec i / η i) := by
          field_simp
      _ ≤ |y.vec i / η i| * |x.vec i / η i| := by rw [← abs_mul]; exact le_abs_self _
      _ = (|y.vec i| / η i) * (|x.vec i| / η i) := by rw [abs_div, abs_div, abs_of_pos (hη i)]
      _ ≤ ‖y‖ * ‖x‖ := mul_le_mul (abs_div_le_norm_weightedLinfty hη y i)
          (abs_div_le_norm_weightedLinfty hη x i) (div_nonneg (abs_nonneg _) (hη i).le)
          (norm_nonneg _)
      _ = ‖x‖ * ‖y‖ := mul_comm _ _
  neg_self x := by
    rw [← Finset.sup'_const (weightedMaxIndices_nonempty hη x) (-‖x‖ ^ 2)]
    exact Finset.sup'_congr _ rfl fun i hi => by
      rw [← mem_weightedMaxIndices.1 hi, vec_neg, Pi.neg_apply, mul_neg, neg_div, div_pow, sq_abs,
        sq (x.vec i)]

@[simp]
lemma weightedMax_apply {η : n → ℝ} (hη : ∀ i, 0 < η i) (x y : WithVectorNorm (weightedLinfty hη)) :
    weightedMax hη x y = (weightedMaxIndices hη y).sup' (weightedMaxIndices_nonempty hη y)
      fun i => y.vec i * x.vec i / η i ^ 2 := rfl

/-- **The max pairing is the regular pairing of the weighted ℓ∞ norm**: the right derivative of
the norm, `‖y‖ · d⁺/dh ‖y + h x‖ |_{h = 0}`, is `max_{i ∈ I} ηᵢ⁻² yᵢ xᵢ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 3.32. -/
@[blueprint "ctds:prop:regular-exists:max"
  (title := "The max pairing is the upper pairing")
  (statement := /-- For $\eta \in \mathbb{R}^n_{>0}$, the upper pairing
    $\pair{x}{y}_+ = \|y\| \lim_{h \to 0^+} (\|y + h x\| - \|y\|)/h$
    (\cref{def:regularPairing-ofNorm}) of $\mathbb{R}^n$ carrying the diagonally weighted
    $\ell_\infty$ norm (\cref{def:vectorNorm-weightedLinfty}) is the weighted max pairing
    (\cref{def:regularPairing-weightedMax}):
    $\pair{x}{y}_+ = \max_{i \in I(y)} \eta_i^{-2} y_i x_i$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~3.32. -/)
  (proof := /-- If $y = 0$ both pairings vanish.  Every regular pairing lies below the upper
    pairing (\cref{thm:regularPairing-le-ofNorm}), so for $y \ne 0$ it remains to show
    $\pair{x}{y}_+ \le \max_{i \in I(y)} \eta_i^{-2} y_i x_i$.  Write
    $\|y + h x\|_{\infty,[\eta]^{-1}}$ as the maximum, over pairs $(i, s)$ of a coordinate $i$
    and a sign $s \in \{-1, 0, 1\}$, of the affine functions $h \mapsto s (y_i + h x_i) / \eta_i$,
    with derivatives $s x_i / \eta_i$.  Danskin's lemma (\cref{ctds:lemma:Dini-properties:iii})
    gives the upper right Dini derivative of $h \mapsto \|y + h x\|_{\infty,[\eta]^{-1}}$ at $0$:
    the largest $s x_i / \eta_i$ over the active pairs, those with
    $s y_i / \eta_i = \|y\|_{\infty,[\eta]^{-1}} > 0$.  The right derivative exists, by convexity
    (\cref{lem:hasDerivWithinAt-norm-add-smul}), and equals this Dini derivative
    (\cref{lem:diniDerivRight-of-hasDerivWithinAt}).  An active pair has $s = \pm 1$,
    $i \in I(y)$ and $y_i = s \eta_i \|y\|_{\infty,[\eta]^{-1}}$, so
    $\|y\|_{\infty,[\eta]^{-1}} \, s x_i / \eta_i = \eta_i^{-2} y_i x_i$; multiplying by
    $\|y\|_{\infty,[\eta]^{-1}}$ gives the bound. -/)]
theorem ofNorm_eq_weightedMax {η : n → ℝ} (hη : ∀ i, 0 < η i) :
    ofNorm (WithVectorNorm (weightedLinfty hη)) = weightedMax hη := by
  ext x y
  -- `≥` is Deimling's inequality; `≤` bounds the right derivative of the norm by Danskin's lemma
  refine le_antisymm ?_ ((weightedMax hη).le_ofNorm x y)
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hsign (s : SignType) (a : ℝ) : (s : ℝ) * a ≤ |a| := by
    rcases s with _ | _ | _ <;> simp [le_abs_self, neg_le_abs]
  -- `‖y + h x‖` is the largest of the affine functions `h ↦ s (yᵢ + h xᵢ) / ηᵢ`, `s` a sign
  set f : n × SignType → ℝ → ℝ := fun p h => p.2 * (y.vec p.1 + h * x.vec p.1) / η p.1
  have hf (h : ℝ) : ‖y + h • x‖ = ⨆ p, f p h := by
    rw [norm_def, weightedLinfty_apply]
    refine le_antisymm (ciSup_le fun i => ?_) (ciSup_le fun p => ?_)
    · refine le_ciSup_of_le (Finite.bddAbove_range _) (i, SignType.sign (y.vec i + h * x.vec i))
        (le_of_eq ?_)
      simp [f, sign_mul_self]
    · refine le_ciSup_of_le (Finite.bddAbove_range _) p.1 ?_
      exact div_le_div_of_nonneg_right (hsign _ _) (hη _).le
  have hD := (diniDeriv_iSup_eq (f := f) (f' := fun p => p.2 * x.vec p.1 / η p.1) (t := 0)
    fun p => ((((hasDerivAt_id 0).mul_const (x.vec p.1)).const_add (y.vec p.1)).const_mul
      (p.2 : ℝ)).div_const (η p.1) |>.congr_deriv (by simp)).1
  rw [← funext hf, diniDerivRight_of_hasDerivWithinAt
    (hasDerivWithinAt_Ioi_iff_Ici.1 (hasDerivWithinAt_norm_add_smul x y))] at hD
  -- each active pair `(i, s)` has `s yᵢ / ηᵢ = ‖y‖`, so `i ∈ I(y)` and `yᵢ = s ηᵢ ‖y‖`
  have hle : derivWithin (fun h : ℝ => ‖y + h • x‖) (Ioi 0) 0 ≤ weightedMax hη x y / ‖y‖ := by
    rw [← EReal.coe_le_coe_iff, hD]
    refine iSup₂_le fun ⟨i, s⟩ hp => EReal.coe_le_coe_iff.2 ?_
    have hp' : (s : ℝ) * y.vec i / η i = ‖y‖ := by
      have h0 : ⨆ j, f j 0 = ‖y‖ := by rw [← hf 0, zero_smul, add_zero]
      simpa [f] using (show f (i, s) 0 = _ from hp).trans h0
    have hmem : i ∈ weightedMaxIndices hη y := mem_weightedMaxIndices.2 <|
      le_antisymm (abs_div_le_norm_weightedLinfty hη y i)
        (hp' ▸ div_le_div_of_nonneg_right (hsign s _) (hη i).le)
    rw [le_div_iff₀ hy']
    refine le_trans (le_of_eq ?_) (Finset.le_sup' (fun i => y.vec i * x.vec i / η i ^ 2) hmem)
    -- `s = ±1`, as `s yᵢ / ηᵢ = ‖y‖ ≠ 0`
    rw [← hp']
    rcases s with _ | _ | _
    · simp [hy'.ne] at hp'
    all_goals
      simp only [SignType.neg_eq_neg_one, SignType.pos_eq_one, SignType.coe_neg,
        SignType.coe_one]
      field_simp
  rw [ofNorm_apply, ← le_div_iff₀' hy']
  exact hle

/-- **The squared weighted ℓ∞ norm along a curve**: if `x` has right derivative `v` at `t`, the
right derivative of `‖x‖²_{∞,[η]⁻¹}` at `t` is twice the max pairing `⟦v; x(t)⟧`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 3.31. -/
@[blueprint "ctds:rem:curve-norm-derivative:max"
  (title := "The weighted $\\ell_\\infty$ norm along a curve")
  (statement := /-- For $\eta \in \mathbb{R}^n_{>0}$, if a curve $x : \mathbb{R} \to \mathbb{R}^n$
    has right derivative $\dot x(t)$ at $t$, then $s \mapsto \|x(s)\|_{\infty,[\eta]^{-1}}^2$
    (\cref{def:vectorNorm-weightedLinfty}) has a right derivative $\frac{d^+}{dt}$ at $t$, and
    \[ \tfrac{d^+}{dt} \|x(t)\|_{\infty,[\eta]^{-1}}^2
      = 2 \pair{\dot x(t)}{x(t)}_{\infty,[\eta]^{-1}}, \]
    for the weighted max pairing (\cref{def:regularPairing-weightedMax}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~3.31. -/)
  (proof := /-- The right derivative is $2 \pair{\dot x(t)}{x(t)}_+$ for the regular pairing of
    the norm (\cref{lem:hasDerivWithinAt-norm-sq}), which is the max pairing
    (\cref{ctds:prop:regular-exists:max}). -/)]
theorem hasDerivWithinAt_weightedLinfty_sq {η : n → ℝ} (hη : ∀ i, 0 < η i) {x : ℝ → n → ℝ}
    {v : n → ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x v (Ioi t) t) :
    HasDerivWithinAt (fun s => weightedLinfty hη (x s) ^ 2)
      (2 * ⟦of _ v; of _ (x t)⟧_(weightedMax hη)) (Ioi t) t := by
  rw [← ofNorm_eq_weightedMax]
  exact hasDerivWithinAt_norm_sq
    ((continuousLinearEquiv (weightedLinfty hη)).hasFDerivAt.comp_hasDerivWithinAt t hx)

/-! #### The unweighted max pairing -/

omit [DecidableEq n] [Nonempty n] in
variable (n) in
/-- `I∞(y) = {i : |yᵢ| = ‖y‖∞}`, the coordinates where `y` attains its sup norm. -/
noncomputable def maxIndices (y : WithLp ∞ (n → ℝ)) : Finset n :=
  Finset.univ.filter fun i => |y i| = ‖y‖

omit [DecidableEq n] [Nonempty n] in
/-- `i` is an active coordinate of `y` iff `|yᵢ| = ‖y‖∞`. -/
@[simp] lemma mem_maxIndices {y : WithLp ∞ (n → ℝ)} {i : n} : i ∈ maxIndices n y ↔ |y i| = ‖y‖ := by
  simp [maxIndices]

omit [DecidableEq n] [Nonempty n] in
lemma abs_le_norm_of_top (y : WithLp ∞ (n → ℝ)) (i : n) : |y i| ≤ ‖y‖ := by
  simpa using PiLp.norm_apply_le y i

omit [DecidableEq n] in
lemma maxIndices_nonempty (y : WithLp ∞ (n → ℝ)) : (maxIndices n y).Nonempty := by
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => ‖y i‖)
  exact ⟨i, mem_maxIndices.2 (by rw [PiLp.norm_eq_ciSup]; simpa using hi)⟩

/-- The identity of `ℝⁿ`, from Mathlib's ℓ∞ space onto `ℝⁿ` carrying `maxᵢ |xᵢ| / 1`. -/
noncomputable def linftyLinearIsometryEquiv :
    WithLp ∞ (n → ℝ) ≃ₗᵢ[ℝ] WithVectorNorm (weightedLinfty fun _ : n => one_pos) :=
  { (WithLp.linearEquiv ∞ ℝ (n → ℝ)).trans (WithVectorNorm.equiv _) with
    norm_map' := fun x => by simp [norm_def, PiLp.norm_eq_ciSup] }

variable (n) in
/-- **The max pairing** `⟦x; y⟧∞ = max_{i ∈ I∞(y)} yᵢ xᵢ`, a regular pairing for the ℓ∞ norm: the
weighted max pairing with `η = 1`, read on Mathlib's ℓ∞ space. -/
@[blueprint "def:regularPairing-max"
  (title := "The max pairing")
  (statement := /-- On $\mathbb{R}^n$ with the $\ell_\infty$ norm,
    \[ \pair{x}{y}_\infty = \max_{i \in I_\infty(y)} y_i x_i, \qquad
      I_\infty(y) = \{ i : |y_i| = \|y\|_\infty \}, \]
    is a regular pairing (\cref{def:regularPairing}). -/)
  (proof := /-- The weighted max pairing (\cref{def:regularPairing-weightedMax}) with
    $\eta = \mathbb{1}_n$, read through the identity of $\mathbb{R}^n$, an isometry from the
    $\ell_\infty$ space onto $\mathbb{R}^n$ carrying $\max_i |x_i|$
    (\cref{def:regularPairing-comap}). -/)]
noncomputable def max : RegularPairing (WithLp ∞ (n → ℝ)) :=
  (weightedMax fun _ : n => one_pos).comap linftyLinearIsometryEquiv

@[simp]
lemma max_apply (x y : WithLp ∞ (n → ℝ)) :
    max n x y = (maxIndices n y).sup' (maxIndices_nonempty y) fun i => y i * x i := by
  -- the active coordinates of `y` for the weight `η = 1` are those for the sup norm
  have h : ∀ (s : Finset n) (H : s.Nonempty), s = maxIndices n y →
      s.sup' H (fun i => y i * x i / (1 : ℝ) ^ 2) =
        (maxIndices n y).sup' (maxIndices_nonempty y) fun i => y i * x i := by
    rintro s H rfl
    simp
  refine h _ (weightedMaxIndices_nonempty _ _) ?_
  ext i
  simp only [mem_weightedMaxIndices, mem_maxIndices, LinearIsometryEquiv.norm_map, div_one]
  rfl

/-! ### The invariance property -/

omit [Nonempty n] in
/-- **The weighted sign pairing has the invariance property**: changing the signs of the same
entries of `x` and `y` changes neither `‖y‖_{1,[η]}` nor the products `sign(yᵢ) xᵢ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 4.2.4. -/
@[blueprint "ctds:fact:RPmon:invariance:weightedSign"
  (title := "The weighted sign pairing has the invariance property")
  (statement := /-- For $\eta \in \mathbb{R}^n_{>0}$, the weighted sign pairing
    (\cref{def:regularPairing-weightedSign}) has the invariance property
    (\cref{ctds:fact:RPmon:invariance}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~4.2.4. -/)
  (proof := /-- Let $\Pi = \operatorname{diag}(s)$ with $s_i \in \{-1, +1\}$.  Then
    $|s_i y_i| = |y_i|$, so $\|\Pi y\|_{1,[\eta]} = \|y\|_{1,[\eta]}$, and
    $\operatorname{sign}(s_i y_i) \, s_i x_i = s_i^2 \operatorname{sign}(y_i) \, x_i
    = \operatorname{sign}(y_i) \, x_i$ for each $i$. -/)]
theorem weightedSign_isSignInvariant {η : n → ℝ} (hη : ∀ i, 0 < η i) :
    (weightedSign hη).IsSignInvariant := by
  intro s hs x y
  rw [weightedSign_apply, weightedSign_apply]
  congr 1
  · -- `|sᵢ yᵢ| = |yᵢ|`
    have habs (i : n) : |s i| = 1 := (abs_eq zero_le_one).2 (hs i)
    simp [norm_def, abs_mul, habs]
  · -- `sign(sᵢ yᵢ) sᵢ xᵢ = sᵢ² sign(yᵢ) xᵢ = sign(yᵢ) xᵢ`
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hs i with h | h <;> simp [h, Left.sign_neg]

/-- **The weighted max pairing has the invariance property**: changing the signs of the same
entries of `x` and `y` changes neither the active coordinates of `y` nor the products `yᵢ xᵢ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 4.2.4. -/
@[blueprint "ctds:fact:RPmon:invariance:weightedMax"
  (title := "The weighted max pairing has the invariance property")
  (statement := /-- For $\eta \in \mathbb{R}^n_{>0}$, the weighted max pairing
    (\cref{def:regularPairing-weightedMax}) has the invariance property
    (\cref{ctds:fact:RPmon:invariance}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~4.2.4. -/)
  (proof := /-- Let $\Pi = \operatorname{diag}(s)$ with $s_i \in \{-1, +1\}$.  Then
    $|s_i y_i| / \eta_i = |y_i| / \eta_i$, so $\Pi y$ has the same norm and the same set $I(y)$ of
    active coordinates as $y$, and $\eta_i^{-2} (s_i y_i)(s_i x_i) = \eta_i^{-2} y_i x_i$ for
    each $i$. -/)]
theorem weightedMax_isSignInvariant {η : n → ℝ} (hη : ∀ i, 0 < η i) :
    (weightedMax hη).IsSignInvariant := by
  intro s hs x y
  have habs (i : n) : |s i| = 1 := (abs_eq zero_le_one).2 (hs i)
  -- `|sᵢ yᵢ| / ηᵢ = |yᵢ| / ηᵢ`, so `s y` has the norm and the active coordinates of `y`
  have hnorm : ‖of (weightedLinfty hη) (s * y.vec)‖ = ‖y‖ := by
    simp [norm_def, abs_mul, habs]
  have hI : weightedMaxIndices hη (of _ (s * y.vec)) = weightedMaxIndices hη y := by
    ext i
    simp [hnorm, abs_mul, habs]
  -- generalize the index set, as in `weightedMax`, rather than cast the nonemptiness proof
  have h : ∀ (I : Finset n) (H : I.Nonempty), I = weightedMaxIndices hη y →
      I.sup' H (fun i => (s * y.vec) i * (s * x.vec) i / η i ^ 2) =
        (weightedMaxIndices hη y).sup' (weightedMaxIndices_nonempty hη y)
          fun i => y.vec i * x.vec i / η i ^ 2 := by
    rintro I H rfl
    refine Finset.sup'_congr _ rfl fun i _ => ?_
    rcases hs i with h | h <;> simp [h]
  exact h _ (weightedMaxIndices_nonempty hη _) hI

end RegularPairing
