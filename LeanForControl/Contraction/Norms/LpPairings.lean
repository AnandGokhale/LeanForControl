import LeanForControl.Contraction.Norms.Lp
import Architect

/-!
# `Contraction.Norms.LpPairings` — the sign and max pairings

The regular pairings of the diagonally weighted ℓ¹ and ℓ∞ norms on `ℝⁿ`, in closed form, for a
weight `η > 0`:

* `RegularPairing.weightedSign hη` — the sign pairing `⟦x; y⟧ = ‖y‖_{1,[η]} Σᵢ sign(yᵢ) ηᵢ xᵢ`
  on `ℝⁿ` carrying `weightedL1 hη`;
* `RegularPairing.weightedMax hη` — the max pairing `⟦x; y⟧ = max_{i ∈ I} ηᵢ⁻² yᵢ xᵢ` on `ℝⁿ`
  carrying `weightedLinfty hη`, where `I = {i : |yᵢ| / ηᵢ = ‖y‖_{∞,[η]⁻¹}}`.

The unweighted pairings `RegularPairing.sign` and `RegularPairing.max`, on Mathlib's ℓ¹ and ℓ∞
spaces `WithLp 1 (n → ℝ)` and `WithLp ∞ (n → ℝ)`, are the case `η = 1`, read through
`RegularPairing.comap`.  The pairings make explicit the pairing tests for any regular pairing,
`VectorNorm.logNorm_weighted_le_iff_pairing` (`Lp.lean`) and
`VectorNorm.oneSidedLipschitz_weighted_le_iff_pairing` (`OneSidedLipschitz.lean`).  Nothing else
depends on this file.

References: F. Bullo, *Contraction Theory for Dynamical Systems* (ed. 1.0, 2022), Section 2.4;
A. V. Proskurnikov and F. Bullo, *Regular Pairings for Nonquadratic Lyapunov Functions and
Contraction Analysis*, SIAM J. Control Optim. 64(1):496–521 (2026), doi:10.1137/24M1689685.
-/

open scoped LogNorm ENNReal

namespace RegularPairing

open VectorNorm WithVectorNorm

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The sign pairing -/

/-- `|sign(y) x| ≤ |x|`. -/
private lemma sign_mul_le_abs (y x : ℝ) : (SignType.sign y : ℝ) * x ≤ |x| := by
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

lemma weightedSign_apply {η : n → ℝ} (hη : ∀ i, 0 < η i) (x y : WithVectorNorm (weightedL1 hη)) :
    weightedSign hη x y = ‖y‖ * ∑ i, (SignType.sign (y.vec i) : ℝ) * (η i * x.vec i) := rfl

variable (n) in
/-- **The sign pairing** `⟦x; y⟧₁ = ‖y‖₁ Σᵢ sign(yᵢ) xᵢ`, a regular pairing for the ℓ¹ norm: the
weighted sign pairing with `η = 1`, read on Mathlib's ℓ¹ space. -/
@[blueprint "def:regularPairing-sign"
  (title := "The sign pairing")
  (statement := /-- On $\mathbb{R}^n$ with the $\ell_1$ norm,
    \[ \pair{x}{y}_1 = \|y\|_1 \sum_i \operatorname{sign}(y_i) \, x_i \]
    is a regular pairing (\cref{def:regularPairing}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~1.0),
    Section 2.4. -/)
  (proof := /-- The weighted sign pairing (\cref{def:regularPairing-weightedSign}) with
    $\eta = \mathbb{1}_n$, read through the identity of $\mathbb{R}^n$, an isometry from the
    $\ell_1$ space onto $\mathbb{R}^n$ carrying $\sum_i |x_i|$
    (\cref{def:regularPairing-comap}). -/)]
noncomputable def sign : RegularPairing (WithLp 1 (n → ℝ)) :=
  (weightedSign fun _ : n => one_pos).comap
    { (WithLp.linearEquiv 1 ℝ (n → ℝ)).trans (WithVectorNorm.equiv _) with
      norm_map' := fun x => by simp [norm_def, PiLp.norm_eq_of_L1] }

lemma sign_apply (x y : WithLp 1 (n → ℝ)) :
    sign n x y = ‖y‖ * ∑ i, (SignType.sign (y i) : ℝ) * x i := by
  simp [sign, weightedSign_apply, norm_def, PiLp.norm_eq_of_L1]

/-! ### The max pairing -/

/-- `I = {i : |yᵢ| / ηᵢ = ‖y‖_{∞,[η]⁻¹}}`, the coordinates where `y` attains its diagonally weighted
sup norm. -/
noncomputable def weightedMaxIndices {η : n → ℝ} (hη : ∀ i, 0 < η i)
    (y : WithVectorNorm (weightedLinfty hη)) : Finset n :=
  Finset.univ.filter fun i => |y.vec i| / η i = ‖y‖

omit [DecidableEq n] in
/-- `|yᵢ| / ηᵢ ≤ ‖y‖_{∞,[η]⁻¹}`. -/
private lemma abs_div_le_norm_weightedLinfty [DecidableEq n] {η : n → ℝ} (hη : ∀ i, 0 < η i)
    (y : WithVectorNorm (weightedLinfty hη)) (i : n) : |y.vec i| / η i ≤ ‖y‖ := by
  rw [norm_def, weightedLinfty_apply]
  exact le_ciSup (f := fun i => |y.vec i| / η i) (Finite.bddAbove_range _) i

lemma weightedMaxIndices_nonempty [Nonempty n] {η : n → ℝ} (hη : ∀ i, 0 < η i)
    (y : WithVectorNorm (weightedLinfty hη)) : (weightedMaxIndices hη y).Nonempty := by
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => |y.vec i| / η i)
  exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, by rw [norm_def, weightedLinfty_apply, hi]⟩⟩

/-- The active coordinates do not change when `y` is scaled by `a > 0`. -/
private lemma weightedMaxIndices_smul {η : n → ℝ} (hη : ∀ i, 0 < η i) {a : ℝ} (ha : 0 < a)
    (y : WithVectorNorm (weightedLinfty hη)) :
    weightedMaxIndices hη (a • y) = weightedMaxIndices hη y := by
  ext i
  simp only [weightedMaxIndices, Finset.mem_filter, Finset.mem_univ, true_and, vec_smul,
    Pi.smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg ha.le, abs_mul, abs_of_pos ha,
    mul_div_assoc]
  exact mul_right_inj' ha.ne'

private lemma weightedMaxIndices_neg {η : n → ℝ} (hη : ∀ i, 0 < η i)
    (y : WithVectorNorm (weightedLinfty hη)) :
    weightedMaxIndices hη (-y) = weightedMaxIndices hη y := by
  ext i
  simp [weightedMaxIndices]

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
      rw [← (Finset.mem_filter.1 hi).2, div_pow, sq_abs, sq (x.vec i)]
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
      rw [← (Finset.mem_filter.1 hi).2, vec_neg, Pi.neg_apply, mul_neg, neg_div, div_pow, sq_abs,
        sq (x.vec i)]

lemma weightedMax_apply {η : n → ℝ} (hη : ∀ i, 0 < η i) (x y : WithVectorNorm (weightedLinfty hη)) :
    weightedMax hη x y = (weightedMaxIndices hη y).sup' (weightedMaxIndices_nonempty hη y)
      fun i => y.vec i * x.vec i / η i ^ 2 := rfl

/-! #### The unweighted max pairing -/

omit [DecidableEq n] [Nonempty n] in
variable (n) in
/-- `I∞(y) = {i : |yᵢ| = ‖y‖∞}`, the coordinates where `y` attains its sup norm. -/
noncomputable def maxIndices (y : WithLp ∞ (n → ℝ)) : Finset n :=
  Finset.univ.filter fun i => |y i| = ‖y‖

omit [DecidableEq n] [Nonempty n] in
lemma abs_le_norm_of_top (y : WithLp ∞ (n → ℝ)) (i : n) : |y i| ≤ ‖y‖ := by
  simpa using PiLp.norm_apply_le y i

omit [DecidableEq n] in
lemma maxIndices_nonempty (y : WithLp ∞ (n → ℝ)) : (maxIndices n y).Nonempty := by
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => ‖y i‖)
  exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, by
    rw [PiLp.norm_eq_ciSup]; simpa using hi⟩⟩

/-- The identity of `ℝⁿ`, from Mathlib's ℓ∞ space onto `ℝⁿ` carrying `maxᵢ |xᵢ| / 1`. -/
private noncomputable def linftyLinearIsometryEquiv :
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
    is a regular pairing (\cref{def:regularPairing}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~1.0),
    Section 2.4. -/)
  (proof := /-- The weighted max pairing (\cref{def:regularPairing-weightedMax}) with
    $\eta = \mathbb{1}_n$, read through the identity of $\mathbb{R}^n$, an isometry from the
    $\ell_\infty$ space onto $\mathbb{R}^n$ carrying $\max_i |x_i|$
    (\cref{def:regularPairing-comap}). -/)]
noncomputable def max : RegularPairing (WithLp ∞ (n → ℝ)) :=
  (weightedMax fun _ : n => one_pos).comap linftyLinearIsometryEquiv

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
  simp only [weightedMaxIndices, maxIndices, Finset.mem_filter, Finset.mem_univ, true_and,
    LinearIsometryEquiv.norm_map, div_one]
  rfl

end RegularPairing
