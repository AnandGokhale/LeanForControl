/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import ControlLib.Contraction.Norms.NormDesign.HurwitzSchur
public import Architect

/-!
# Properties of Hurwitz diagonally stable matrices

Facts about Hurwitz diagonally stable matrices (`Matrix.IsHurwitzDiagonallyStable`), the class
also called Lyapunov diagonally stable, beyond the inclusions and log-norm characterizations of
`HurwitzSchur.lean`.  A diagonal Lyapunov certificate of `A` is `P = diagonal p` with
`-(Aᵀ P + P A) ≻ 0`.

* `Matrix.posDef_neg_diagonalLyapunov_iff_sum`, `Matrix.isHurwitzDiagonallyStable_iff_sum`: the
  certificate condition as a weighted sum, `∑ᵢ pᵢ zᵢ (Az)ᵢ < 0` for `z ≠ 0`.
* `Matrix.IsHurwitzDiagonallyStable.diag_neg`: the diagonal entries are negative.
* `Matrix.isHurwitzDiagonallyStable_transpose_iff`, `Matrix.IsHurwitzDiagonallyStable.inv`: the
  class is closed under transpose and inverse, with certificates `P⁻¹` and `P`
  (`Matrix.posDef_neg_diagonalLyapunov_transpose`, `Matrix.posDef_neg_diagonalLyapunov_inv`).
* `Matrix.isHurwitzDiagonallyStable_diagonal_mul_iff`,
  `Matrix.isHurwitzDiagonallyStable_mul_diagonal_iff`, `Matrix.isHurwitzDiagonallyStable_smul_iff`:
  invariance under positive diagonal scaling on either side and under positive scaling, with
  certificates `K⁻¹ P` and `P K` (`Matrix.posDef_neg_diagonalLyapunov_diagonal_mul`,
  `Matrix.posDef_neg_diagonalLyapunov_mul_diagonal`).
* `Matrix.IsHurwitzDiagonallyStable.sub_diagonal`: additive diagonal stability, `A - D` for every
  diagonal `D ⪰ 0`, with the certificate of `A`
  (`Matrix.posDef_neg_diagonalLyapunov_sub_diagonal`).
* `Matrix.IsHurwitzDiagonallyStable.isHurwitz_diagonal_mul`,
  `Matrix.IsHurwitzDiagonallyStable.isHurwitz_mul_diagonal`: D-stability.
* `Matrix.IsHurwitzDiagonallyStable.submatrix`: principal submatrices.
* `Matrix.posDef_neg_diagonalLyapunov_sub_smul_one`,
  `Matrix.posDef_neg_diagonalLyapunov_add_of_logNorm`, `Matrix.posDef_neg_diagonalLyapunov_smul`,
  `Matrix.convex_setOf_posDef_neg_diagonalLyapunov`: for a fixed certificate, a shift by `α I`
  beyond the weighted log norm, robustness to perturbations measured by the weighted log norm,
  and the certified matrices, a convex set closed under positive scaling.
* `Matrix.isHurwitzDiagonallyStable_fin_two_iff`: a `2 × 2` matrix is Hurwitz diagonally stable
  if and only if its diagonal is negative and its determinant positive.
* `Matrix.IsHurwitzDiagonallyStable.det_sub_diagonal_mul_ne_zero`: `E - K A` is nonsingular for
  nonnegative diagonal `E`, `K` with `E + K ≻ 0`.
* `Matrix.IsHurwitzDiagonallyStable.exists_forall_le_norm_mulVec`: over a compact set of such
  pairs `(E, K)`, the matrices `E - K A` are uniformly bounded below.

The last two facts give unique equilibria, with a uniform bound on the secant gain, for recurrent
networks `ẋ = -D x + Φ(W x + u)` with slope-restricted activations and `W - D` diagonally stable.
-/

@[expose] public section

open Matrix

namespace Matrix

open VectorNorm (weightedEuclidean)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The diagonal Lyapunov quadratic form as a weighted sum**: with `P = diagonal p`,
`zᵀ (Aᵀ P + P A) z = 2 ∑ᵢ pᵢ zᵢ (A z)ᵢ`. -/
@[blueprint "lem:dotProduct-diagonalLyapunov-mulVec"
  (title := "The diagonal Lyapunov quadratic form as a weighted sum")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$, $p, z \in \mathbb{R}^n$ and $P = [p]$,
    $z^\top (A^\top P + P A) z = 2 \sum_i p_i z_i (A z)_i$. -/)
  (proof := /-- $z^\top A^\top P z = (A z)^\top P z = \sum_i p_i z_i (A z)_i$, and
    $z^\top P A z$ is the same sum. -/)]
theorem dotProduct_diagonalLyapunov_mulVec (A : Matrix n n ℝ) (p z : n → ℝ) :
    z ⬝ᵥ ((Aᵀ * diagonal p + diagonal p * A) *ᵥ z) = 2 * ∑ i, p i * z i * (A *ᵥ z) i := by
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_add, dotProduct_mulVec,
    vecMul_transpose]
  simp only [dotProduct, mulVec_diagonal]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **A diagonal Lyapunov certificate as a weighted sum**: for `P = diagonal p`,
`-(Aᵀ P + P A) ≻ 0` if and only if `∑ᵢ pᵢ zᵢ (Az)ᵢ < 0` for every `z ≠ 0`. -/
@[blueprint "lem:posDef-neg-diagonalLyapunov-iff-sum"
  (title := "A diagonal Lyapunov certificate as a weighted sum")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$, $p \in \mathbb{R}^n$ and $P = [p]$,
    $-(A^\top P + P A) \succ 0$ if and only if $\sum_i p_i z_i (A z)_i < 0$ for every
    $z \in \mathbb{R}^n \setminus \{0\}$. -/)
  (proof := /-- The matrix $-(A^\top P + P A)$ is symmetric, so it is positive definite if and
    only if its quadratic form is positive on nonzero vectors, and
    $z^\top (A^\top P + P A) z = 2 \sum_i p_i z_i (A z)_i$
    (\cref{lem:dotProduct-diagonalLyapunov-mulVec}). -/)]
theorem posDef_neg_diagonalLyapunov_iff_sum {A : Matrix n n ℝ} {p : n → ℝ} :
    (-(Aᵀ * diagonal p + diagonal p * A)).PosDef ↔
      ∀ z : n → ℝ, z ≠ 0 → ∑ i, p i * z i * (A *ᵥ z) i < 0 := by
  have hherm : (-(Aᵀ * diagonal p + diagonal p * A)).IsHermitian := by
    simp only [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_neg, transpose_add,
      transpose_mul, transpose_transpose, diagonal_transpose, add_comm]
  rw [posDef_iff_dotProduct_mulVec]
  simp only [hherm, true_and, star_trivial, neg_mulVec, dotProduct_neg, neg_pos,
    dotProduct_diagonalLyapunov_mulVec]
  exact forall_congr' fun z => imp_congr_right fun _ => by constructor <;> intro h <;> linarith

/-- **Hurwitz diagonal stability as a weighted sum**: `A` is Hurwitz diagonally stable if and only
if some `p > 0` gives `∑ᵢ pᵢ zᵢ (Az)ᵢ < 0` for every `z ≠ 0`. -/
@[blueprint "lem:isHurwitzDiagonallyStable-iff-sum"
  (title := "Hurwitz diagonal stability as a weighted sum")
  (statement := /-- A matrix $A \in \mathbb{R}^{n \times n}$ is Hurwitz diagonally stable
    (\cref{ctds:sec:stability-notions:hurwitz-diagonally-stable}) if and only if some
    $p \in \mathbb{R}^n_{>0}$ satisfies $\sum_i p_i z_i (A z)_i < 0$ for every
    $z \in \mathbb{R}^n \setminus \{0\}$. -/)
  (proof := /-- \cref{lem:posDef-neg-diagonalLyapunov-iff-sum} for each $p$. -/)]
theorem isHurwitzDiagonallyStable_iff_sum {A : Matrix n n ℝ} :
    A.IsHurwitzDiagonallyStable ↔
      ∃ p : n → ℝ, (∀ i, 0 < p i) ∧ ∀ z : n → ℝ, z ≠ 0 → ∑ i, p i * z i * (A *ᵥ z) i < 0 :=
  exists_congr fun _ => and_congr Iff.rfl posDef_neg_diagonalLyapunov_iff_sum

/-- **The diagonal entries of a Hurwitz diagonally stable matrix are negative.**

Reference: Kaszkurewicz and Bhaya, *Matrix Diagonal Stability in Systems and Computation*
(2000), Lemma 2.1.16 (i). -/
@[blueprint "lem:isHurwitzDiagonallyStable-diag-neg"
  (title := "Negative diagonal entries")
  (statement := /-- If $A \in \mathbb{R}^{n \times n}$ is Hurwitz diagonally stable
    (\cref{ctds:sec:stability-notions:hurwitz-diagonally-stable}), then $a_{ii} < 0$ for every
    $i$.

    Reference: Kaszkurewicz and Bhaya, \emph{Matrix Diagonal Stability in Systems and Computation}
    (2000), Lemma~2.1.16 (i). -/)
  (proof := /-- Take $z = e_i$ in \cref{lem:isHurwitzDiagonallyStable-iff-sum}:
    $p_i a_{ii} < 0$ with $p_i > 0$. -/)]
theorem IsHurwitzDiagonallyStable.diag_neg {A : Matrix n n ℝ}
    (hA : A.IsHurwitzDiagonallyStable) (i : n) :
    A i i < 0 := by
  obtain ⟨p, hp, hneg⟩ := isHurwitzDiagonallyStable_iff_sum.1 hA
  have h := hneg (Pi.single i 1) (by simp)
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)] at h
  have hAi : (A *ᵥ Pi.single i 1) i = A i i := by simp [mulVec, dotProduct, Pi.single_apply]
  simp only [Pi.single_eq_same, mul_one, hAi] at h
  exact neg_of_mul_neg_right h (hp i).le

/-- **Left multiplication by a positive diagonal matrix preserves Hurwitz diagonal stability**:
for `ℓ > 0`, `diagonal ℓ * A` is Hurwitz diagonally stable if and only if `A` is.

Reference: Kaszkurewicz and Bhaya, *Matrix Diagonal Stability in Systems and Computation*
(2000), Lemma 2.1.4. -/
@[blueprint "lem:isHurwitzDiagonallyStable-diagonal-mul-iff"
  (title := "Positive diagonal scaling")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$ and $\ell \in \mathbb{R}^n_{>0}$, the
    matrix $[\ell] A$ is Hurwitz diagonally stable
    (\cref{ctds:sec:stability-notions:hurwitz-diagonally-stable}) if and only if $A$ is.

    Reference: Kaszkurewicz and Bhaya, \emph{Matrix Diagonal Stability in Systems and Computation}
    (2000), Lemma~2.1.4. -/)
  (proof := /-- $\sum_i p_i z_i ([\ell] A z)_i = \sum_i (\ell_i p_i) z_i (A z)_i$, so $p$ certifies
    $[\ell] A$ if and only if $(\ell_i p_i)_i$ certifies $A$
    (\cref{lem:isHurwitzDiagonallyStable-iff-sum}). -/)]
theorem isHurwitzDiagonallyStable_diagonal_mul_iff {A : Matrix n n ℝ} {ℓ : n → ℝ}
    (hℓ : ∀ i, 0 < ℓ i) :
    (diagonal ℓ * A).IsHurwitzDiagonallyStable ↔ A.IsHurwitzDiagonallyStable := by
  have key (p z : n → ℝ) : ∑ i, p i * z i * ((diagonal ℓ * A) *ᵥ z) i =
      ∑ i, (ℓ i * p i) * z i * (A *ᵥ z) i := by
    rw [← mulVec_mulVec]
    exact Finset.sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring
  simp only [isHurwitzDiagonallyStable_iff_sum, key]
  constructor
  · rintro ⟨p, hp, h⟩
    exact ⟨fun i => ℓ i * p i, fun i => mul_pos (hℓ i) (hp i), h⟩
  · rintro ⟨q, hq, h⟩
    refine ⟨fun i => q i / ℓ i, fun i => div_pos (hq i) (hℓ i), ?_⟩
    simpa only [mul_div_cancel₀ _ (hℓ _).ne'] using h

/-- **Positive scaling preserves Hurwitz diagonal stability**: for `c > 0`, `c • A` is Hurwitz
diagonally stable if and only if `A` is.

Reference: Kaszkurewicz and Bhaya, *Matrix Diagonal Stability in Systems and Computation*
(2000), Lemma 2.1.4. -/
@[blueprint "lem:isHurwitzDiagonallyStable-smul-iff"
  (title := "Positive scalar scaling")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$ and $c > 0$, the matrix $c A$ is Hurwitz
    diagonally stable (\cref{ctds:sec:stability-notions:hurwitz-diagonally-stable}) if and only
    if $A$ is.

    Reference: Kaszkurewicz and Bhaya, \emph{Matrix Diagonal Stability in Systems and Computation}
    (2000), Lemma~2.1.4. -/)
  (proof := /-- $c A = [c \mathbb{1}_n] A$ and
    \cref{lem:isHurwitzDiagonallyStable-diagonal-mul-iff}. -/)]
theorem isHurwitzDiagonallyStable_smul_iff {A : Matrix n n ℝ} {c : ℝ} (hc : 0 < c) :
    (c • A).IsHurwitzDiagonallyStable ↔ A.IsHurwitzDiagonallyStable := by
  rw [show c • A = diagonal (fun _ => c) * A by rw [smul_eq_diagonal_mul]]
  exact isHurwitzDiagonallyStable_diagonal_mul_iff fun _ => hc

/-- **`E - K A` is nonsingular**: if `A` is Hurwitz diagonally stable and `E = diagonal e`,
`K = diagonal k` satisfy `e, k ≥ 0` and `e + k > 0`, then `E - K A` is nonsingular. -/
@[blueprint "lem:isHurwitzDiagonallyStable-det-sub-diagonal-mul-ne-zero"
  (title := "Nonsingularity of $E - K A$")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$ be Hurwitz diagonally stable
    (\cref{ctds:sec:stability-notions:hurwitz-diagonally-stable}) and let
    $e, k \in \mathbb{R}^n_{\ge 0}$ with $e_i + k_i > 0$ for every $i$.  Then $[e] - [k] A$ is
    nonsingular. -/)
  (proof := /-- Let $([e] - [k] A) v = 0$, so $e_i v_i = k_i (A v)_i$ for every $i$.  If
    $k_i = 0$, then $e_i > 0$ and $v_i = 0$.  If $k_i > 0$, then
    $v_i (A v)_i = e_i v_i^2 / k_i \ge 0$.  So $\sum_i p_i v_i (A v)_i \ge 0$ for every
    $p > 0$, and $v = 0$ by \cref{lem:isHurwitzDiagonallyStable-iff-sum}. -/)]
theorem IsHurwitzDiagonallyStable.det_sub_diagonal_mul_ne_zero {A : Matrix n n ℝ}
    (hA : A.IsHurwitzDiagonallyStable) {e k : n → ℝ} (he : ∀ i, 0 ≤ e i) (hk : ∀ i, 0 ≤ k i)
    (hek : ∀ i, 0 < e i + k i) :
    (diagonal e - diagonal k * A).det ≠ 0 := by
  obtain ⟨p, hp, hneg⟩ := isHurwitzDiagonallyStable_iff_sum.1 hA
  intro hdet
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 hdet
  -- each term `pᵢ vᵢ (A v)ᵢ` is nonnegative
  have hterm (i : n) : 0 ≤ p i * v i * (A *ᵥ v) i := by
    have hi := congrFun hv i
    simp only [sub_mulVec, ← mulVec_mulVec, mulVec_diagonal, Pi.sub_apply, Pi.zero_apply] at hi
    rcases (hk i).eq_or_lt with hk0 | hk0
    · rw [← hk0, zero_mul, sub_zero] at hi
      have hvi : v i = 0 := (mul_eq_zero.1 hi).resolve_left (by linarith [hek i, hk0.symm])
      simp [hvi]
    · -- `k_i v_i (A v)_i = e_i v_i² ≥ 0`
      have h1 : k i * (v i * (A *ᵥ v) i) = e i * v i ^ 2 := by linear_combination (-(v i)) * hi
      have h2 : 0 ≤ v i * (A *ᵥ v) i :=
        nonneg_of_mul_nonneg_right (h1 ▸ mul_nonneg (he i) (sq_nonneg _)) hk0
      rw [mul_assoc]
      exact mul_nonneg (hp i).le h2
  exact absurd (Finset.sum_nonneg fun i _ => hterm i) (not_le.2 (hneg v hv0))

/-- **A compact family of nonsingular matrices is uniformly bounded below**: if `M` is continuous
on a compact set `S` and `M x` is nonsingular for every `x ∈ S`, then some `m > 0` gives
`m ‖v‖ ≤ ‖M x v‖` for every `x ∈ S` and every `v`. -/
@[blueprint "lem:isCompact-exists-forall-le-norm-mulVec"
  (title := "Uniform lower bound for a compact family of nonsingular matrices")
  (statement := /-- Let $S$ be a compact subset of a topological space and let
    $M : S \to \mathbb{R}^{n \times n}$ be continuous with $\det M(x) \ne 0$ for every
    $x \in S$.  Then there is $m > 0$ with $m \|v\|_\infty \le \|M(x) v\|_\infty$ for every
    $x \in S$ and $v \in \mathbb{R}^n$. -/)
  (proof := /-- The continuous function $(x, v) \mapsto \|M(x) v\|_\infty$ attains its minimum
    $m$ on the compact set $S \times \{\|v\|_\infty = 1\}$, and $m > 0$ because each $M(x)$ is
    nonsingular.  The bound for general $v$ follows by homogeneity. -/)]
theorem _root_.IsCompact.exists_forall_le_norm_mulVec {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsCompact S) {M : X → Matrix n n ℝ} (hM : ContinuousOn M S)
    (hdet : ∀ x ∈ S, (M x).det ≠ 0) :
    ∃ m > (0 : ℝ), ∀ x ∈ S, ∀ v : n → ℝ, m * ‖v‖ ≤ ‖M x *ᵥ v‖ := by
  set T := S ×ˢ Metric.sphere (0 : n → ℝ) 1
  -- normalizing a nonzero vector lands in the sphere
  have hunit {v : n → ℝ} (hv : v ≠ 0) : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : n → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  -- the bound by homogeneity, from the bound on the sphere
  have hhom {m : ℝ} (hm : ∀ x ∈ S, ∀ v ∈ Metric.sphere (0 : n → ℝ) 1, m ≤ ‖M x *ᵥ v‖) :
      ∀ x ∈ S, ∀ v : n → ℝ, m * ‖v‖ ≤ ‖M x *ᵥ v‖ := by
    intro x hx v
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have := hm x hx _ (hunit hv)
    rw [mulVec_smul, norm_smul, norm_inv, norm_norm, ← div_eq_inv_mul, le_div_iff₀ hvn] at this
    exact this
  rcases T.eq_empty_or_nonempty with hT | hT
  · -- `S` is empty or `n` is empty: every bound holds
    refine ⟨1, one_pos, hhom fun x hx v hv => ?_⟩
    have hxv : (x, v) ∈ T := Set.mk_mem_prod hx hv
    simp [hT] at hxv
  have hmul : Continuous fun p : Matrix n n ℝ × (n → ℝ) => ‖p.1 *ᵥ p.2‖ :=
    (continuous_fst.matrix_mulVec continuous_snd).norm
  have hMfst : ContinuousOn (fun q : X × (n → ℝ) => M q.1) T :=
    hM.comp continuousOn_fst fun q hq => hq.1
  have hcont : ContinuousOn (fun q : X × (n → ℝ) => ‖M q.1 *ᵥ q.2‖) T :=
    hmul.comp_continuousOn (f := fun q : X × (n → ℝ) => (M q.1, q.2))
      (hMfst.prodMk continuousOn_snd)
  obtain ⟨⟨x₀, v₀⟩, ⟨hx₀, hv₀⟩, hmin⟩ :=
    (hS.prod (isCompact_sphere 0 1)).exists_isMinOn hT hcont
  have hv₀0 : v₀ ≠ 0 := by
    rintro rfl
    simp at hv₀
  refine ⟨‖M x₀ *ᵥ v₀‖, norm_pos_iff.2 fun h => hdet x₀ hx₀ ?_, hhom fun x hx v hv => ?_⟩
  · exact exists_mulVec_eq_zero_iff.1 ⟨v₀, hv₀0, h⟩
  · exact isMinOn_iff.1 hmin (x, v) ⟨hx, hv⟩

/-- **A uniform lower bound for `E - K A`**: if `A` is Hurwitz diagonally stable and `S` is a
compact set of pairs `(e, k)` with `e, k ≥ 0` and `e + k > 0`, then some `m > 0` gives
`m ‖v‖ ≤ ‖(diagonal e - diagonal k * A) v‖` for every `(e, k) ∈ S` and every `v`. -/
@[blueprint "lem:isHurwitzDiagonallyStable-exists-forall-le-norm-mulVec"
  (title := "Uniform lower bound for $E - K A$")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$ be Hurwitz diagonally stable
    (\cref{ctds:sec:stability-notions:hurwitz-diagonally-stable}) and let $S$ be a compact set of
    pairs $(e, k) \in \mathbb{R}^n \times \mathbb{R}^n$ with $e, k \ge 0$ and $e_i + k_i > 0$
    for every $i$.  Then there is $m > 0$ with $m \|v\|_\infty \le \|([e] - [k] A) v\|_\infty$
    for every $(e, k) \in S$ and $v \in \mathbb{R}^n$. -/)
  (proof := /-- Each $[e] - [k] A$ is nonsingular
    (\cref{lem:isHurwitzDiagonallyStable-det-sub-diagonal-mul-ne-zero}) and depends continuously
    on $(e, k)$, so \cref{lem:isCompact-exists-forall-le-norm-mulVec} applies. -/)]
theorem IsHurwitzDiagonallyStable.exists_forall_le_norm_mulVec {A : Matrix n n ℝ}
    (hA : A.IsHurwitzDiagonallyStable) {S : Set ((n → ℝ) × (n → ℝ))} (hS : IsCompact S)
    (he : ∀ q ∈ S, ∀ i, 0 ≤ q.1 i) (hk : ∀ q ∈ S, ∀ i, 0 ≤ q.2 i)
    (hek : ∀ q ∈ S, ∀ i, 0 < q.1 i + q.2 i) :
    ∃ m > (0 : ℝ), ∀ q ∈ S, ∀ v : n → ℝ, m * ‖v‖ ≤ ‖(diagonal q.1 - diagonal q.2 * A) *ᵥ v‖ := by
  refine hS.exists_forall_le_norm_mulVec ?_ fun q hq => ?_
  · exact (continuous_fst.matrix_diagonal.sub
      (continuous_snd.matrix_diagonal.matrix_mul continuous_const)).continuousOn
  · exact hA.det_sub_diagonal_mul_ne_zero (he q hq) (hk q hq) (hek q hq)

/-! ### Transpose and inverse -/

/-- **Transpose of a diagonal Lyapunov certificate**: if `P = diagonal p`, with every `pᵢ ≠ 0`,
certifies `A`, then `P⁻¹` certifies `Aᵀ`.

Reference: Kaszkurewicz and Bhaya, *Matrix Diagonal Stability in Systems and Computation*
(2000), Lemma 2.1.7. -/
@[blueprint "lem:posDef-neg-diagonalLyapunov-transpose"
  (title := "Diagonal Lyapunov certificate of the transpose")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$ and $p \in \mathbb{R}^n$ with $p_i \ne 0$
    for every $i$, $P = [p]$ and $-(A^\top P + P A) \succ 0$.  Then
    $-(A P^{-1} + P^{-1} A^\top) \succ 0$, that
    is, $P^{-1}$ is a diagonal Lyapunov certificate for $A^\top$.

    Reference: Kaszkurewicz and Bhaya, \emph{Matrix Diagonal Stability in Systems and Computation}
    (2000), Lemma~2.1.7. -/)
  (proof := /-- For $z \ne 0$ let $w = P^{-1} z \ne 0$.  Then
    $\sum_i p_i^{-1} z_i (A^\top z)_i = w^\top A^\top z = (A w)^\top P w
    = \sum_i p_i w_i (A w)_i < 0$, and \cref{lem:posDef-neg-diagonalLyapunov-iff-sum}
    applies. -/)]
theorem posDef_neg_diagonalLyapunov_transpose {A : Matrix n n ℝ} {p : n → ℝ}
    (hp : ∀ i, p i ≠ 0) (hA : (-(Aᵀ * diagonal p + diagonal p * A)).PosDef) :
    (-(Aᵀᵀ * diagonal p⁻¹ + diagonal p⁻¹ * Aᵀ)).PosDef := by
  rw [posDef_neg_diagonalLyapunov_iff_sum] at hA ⊢
  intro z hz
  set w : n → ℝ := fun i => z i / p i with hwdef
  have hzw : z = fun i => p i * w i := funext fun i => by
    rw [hwdef, mul_div_cancel₀ _ (hp i)]
  have hw : w ≠ 0 := by
    intro h
    apply hz
    rw [hzw, h]
    funext i
    simp
  calc ∑ i, p⁻¹ i * z i * (Aᵀ *ᵥ z) i = w ⬝ᵥ (Aᵀ *ᵥ z) := by
        rw [dotProduct]
        exact Finset.sum_congr rfl fun i _ => by simp only [hwdef, Pi.inv_apply]; ring
    _ = (A *ᵥ w) ⬝ᵥ z := by rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    _ = ∑ i, p i * w i * (A *ᵥ w) i := by
        conv_lhs => rw [hzw]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ < 0 := hA w hw

/-- **The transpose of a Hurwitz diagonally stable matrix**: `Aᵀ` is Hurwitz diagonally stable if
and only if `A` is.

Reference: Kaszkurewicz and Bhaya, *Matrix Diagonal Stability in Systems and Computation*
(2000), Lemma 2.1.7. -/
@[blueprint "lem:isHurwitzDiagonallyStable-transpose-iff"
  (title := "Hurwitz diagonal stability of the transpose")
  (statement := /-- A matrix $A \in \mathbb{R}^{n \times n}$ is Hurwitz diagonally stable
    (\cref{ctds:sec:stability-notions:hurwitz-diagonally-stable}) if and only if $A^\top$ is.

    Reference: Kaszkurewicz and Bhaya, \emph{Matrix Diagonal Stability in Systems and Computation}
    (2000), Lemma~2.1.7. -/)
  (proof := /-- \cref{lem:posDef-neg-diagonalLyapunov-transpose} in both directions, with
    $(A^\top)^\top = A$. -/)]
theorem isHurwitzDiagonallyStable_transpose_iff {A : Matrix n n ℝ} :
    Aᵀ.IsHurwitzDiagonallyStable ↔ A.IsHurwitzDiagonallyStable := by
  constructor
  · rintro ⟨p, hp, h⟩
    have h' := posDef_neg_diagonalLyapunov_transpose (fun i => (hp i).ne') h
    rw [transpose_transpose] at h'
    exact ⟨p⁻¹, fun i => inv_pos.2 (hp i), h'⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨p⁻¹, fun i => inv_pos.2 (hp i),
      posDef_neg_diagonalLyapunov_transpose (fun i => (hp i).ne') h⟩

/-- **Inverse of a diagonal Lyapunov certificate**: if `P = diagonal p` certifies `A`, then `P`
certifies `A⁻¹`.

Reference: Kaszkurewicz and Bhaya, *Matrix Diagonal Stability in Systems and Computation*
(2000), Lemma 2.1.5. -/
@[blueprint "lem:posDef-neg-diagonalLyapunov-inv"
  (title := "Diagonal Lyapunov certificate of the inverse")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$ and $p \in \mathbb{R}^n$ with
    $P = [p]$ and $-(A^\top P + P A) \succ 0$.  Then $-(A^{-\top} P + P A^{-1}) \succ 0$.

    Reference: Kaszkurewicz and Bhaya, \emph{Matrix Diagonal Stability in Systems and Computation}
    (2000), Lemma~2.1.5. -/)
  (proof := /-- If $A v = 0$ with $v \ne 0$, then $\sum_i p_i v_i (A v)_i = 0$, contradicting
    \cref{lem:posDef-neg-diagonalLyapunov-iff-sum}; so $A$ is nonsingular.  For $z \ne 0$ let
    $w = A^{-1} z \ne 0$.  Then $\sum_i p_i z_i (A^{-1} z)_i = \sum_i p_i w_i (A w)_i < 0$. -/)]
theorem posDef_neg_diagonalLyapunov_inv {A : Matrix n n ℝ} {p : n → ℝ}
    (hA : (-(Aᵀ * diagonal p + diagonal p * A)).PosDef) :
    (-(A⁻¹ᵀ * diagonal p + diagonal p * A⁻¹)).PosDef := by
  rw [posDef_neg_diagonalLyapunov_iff_sum] at hA ⊢
  have hdet : A.det ≠ 0 := by
    intro h
    obtain ⟨v, hv, hAv⟩ := exists_mulVec_eq_zero_iff.2 h
    have := hA v hv
    simp [hAv] at this
  intro z hz
  have hAw : A *ᵥ (A⁻¹ *ᵥ z) = z := by
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), one_mulVec]
  have hw : A⁻¹ *ᵥ z ≠ 0 := by
    intro h
    rw [h, mulVec_zero] at hAw
    exact hz hAw.symm
  have h := hA _ hw
  rw [hAw] at h
  calc ∑ i, p i * z i * (A⁻¹ *ᵥ z) i = ∑ i, p i * (A⁻¹ *ᵥ z) i * z i :=
        Finset.sum_congr rfl fun i _ => by ring
    _ < 0 := h

/-- **The inverse of a Hurwitz diagonally stable matrix** is Hurwitz diagonally stable.

Reference: Kaszkurewicz and Bhaya, *Matrix Diagonal Stability in Systems and Computation*
(2000), Lemma 2.1.5. -/
@[blueprint "lem:isHurwitzDiagonallyStable-inv"
  (title := "Hurwitz diagonal stability of the inverse")
  (statement := /-- If $A \in \mathbb{R}^{n \times n}$ is Hurwitz diagonally stable
    (\cref{ctds:sec:stability-notions:hurwitz-diagonally-stable}), then $A^{-1}$ is Hurwitz
    diagonally stable.

    Reference: Kaszkurewicz and Bhaya, \emph{Matrix Diagonal Stability in Systems and Computation}
    (2000), Lemma~2.1.5. -/)
  (proof := /-- A certificate of $A$ is a certificate of $A^{-1}$
    (\cref{lem:posDef-neg-diagonalLyapunov-inv}). -/)]
theorem IsHurwitzDiagonallyStable.inv {A : Matrix n n ℝ} (hA : A.IsHurwitzDiagonallyStable) :
    A⁻¹.IsHurwitzDiagonallyStable := by
  obtain ⟨p, hp, h⟩ := hA
  exact ⟨p, hp, posDef_neg_diagonalLyapunov_inv h⟩

/-! ### Diagonal scaling and additive diagonal perturbations -/

/-- **Left diagonal scaling of a certificate**: if `P = diagonal p` certifies `A` and every
`kᵢ ≠ 0`, then `diagonal (p / k)` certifies `diagonal k * A`.

Reference: Kaszkurewicz and Bhaya, *Matrix Diagonal Stability in Systems and Computation*
(2000), Lemma 2.1.4. -/
@[blueprint "lem:posDef-neg-diagonalLyapunov-diagonal-mul"
  (title := "Certificate under left diagonal scaling")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$, $p \in \mathbb{R}^n$ with
    $-(A^\top [p] + [p] A) \succ 0$, and $k \in \mathbb{R}^n$ with $k_i \ne 0$ for every $i$.
    Then $K^{-1} [p]$, with
    $K = [k]$, is a diagonal Lyapunov certificate for $K A$.

    Reference: Kaszkurewicz and Bhaya, \emph{Matrix Diagonal Stability in Systems and Computation}
    (2000), Lemma~2.1.4. -/)
  (proof := /-- $\sum_i (p_i / k_i) z_i (K A z)_i = \sum_i p_i z_i (A z)_i$, and
    \cref{lem:posDef-neg-diagonalLyapunov-iff-sum} applies. -/)]
theorem posDef_neg_diagonalLyapunov_diagonal_mul {A : Matrix n n ℝ} {p k : n → ℝ}
    (hk : ∀ i, k i ≠ 0) (hA : (-(Aᵀ * diagonal p + diagonal p * A)).PosDef) :
    (-((diagonal k * A)ᵀ * diagonal (p / k) + diagonal (p / k) * (diagonal k * A))).PosDef := by
  rw [posDef_neg_diagonalLyapunov_iff_sum] at hA ⊢
  intro z hz
  convert hA z hz using 1
  rw [← mulVec_mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal, Pi.div_apply]
  field_simp [hk i]

/-- **Right diagonal scaling of a certificate**: if `P = diagonal p` certifies `A` and every
`kᵢ ≠ 0`, then `diagonal (p * k)` certifies `A * diagonal k`.

Reference: Kaszkurewicz and Bhaya, *Matrix Diagonal Stability in Systems and Computation*
(2000), Lemma 2.1.4. -/
@[blueprint "lem:posDef-neg-diagonalLyapunov-mul-diagonal"
  (title := "Certificate under right diagonal scaling")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$, $p \in \mathbb{R}^n$ with
    $-(A^\top [p] + [p] A) \succ 0$, and $k \in \mathbb{R}^n$ with $k_i \ne 0$ for every $i$.
    Then $[p] K$, with
    $K = [k]$, is a diagonal Lyapunov certificate for $A K$.

    Reference: Kaszkurewicz and Bhaya, \emph{Matrix Diagonal Stability in Systems and Computation}
    (2000), Lemma~2.1.4. -/)
  (proof := /-- For $z \ne 0$ let $w = K z \ne 0$.  Then
    $\sum_i p_i k_i z_i (A K z)_i = \sum_i p_i w_i (A w)_i < 0$, and
    \cref{lem:posDef-neg-diagonalLyapunov-iff-sum} applies. -/)]
theorem posDef_neg_diagonalLyapunov_mul_diagonal {A : Matrix n n ℝ} {p k : n → ℝ}
    (hk : ∀ i, k i ≠ 0) (hA : (-(Aᵀ * diagonal p + diagonal p * A)).PosDef) :
    (-((A * diagonal k)ᵀ * diagonal (p * k) + diagonal (p * k) * (A * diagonal k))).PosDef := by
  rw [posDef_neg_diagonalLyapunov_iff_sum] at hA ⊢
  intro z hz
  have hw : diagonal k *ᵥ z ≠ 0 := by
    intro h
    apply hz
    funext i
    have := congrFun h i
    rw [mulVec_diagonal, Pi.zero_apply] at this
    exact (mul_eq_zero.1 this).resolve_left (hk i)
  convert hA _ hw using 1
  rw [← mulVec_mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal, Pi.mul_apply]
  ring

/-- **Right multiplication by a positive diagonal matrix preserves Hurwitz diagonal stability**:
for `k > 0`, `A * diagonal k` is Hurwitz diagonally stable if and only if `A` is.

Reference: Kaszkurewicz and Bhaya, *Matrix Diagonal Stability in Systems and Computation*
(2000), Lemma 2.1.4. -/
@[blueprint "lem:isHurwitzDiagonallyStable-mul-diagonal-iff"
  (title := "Positive diagonal scaling on the right")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$ and $k \in \mathbb{R}^n_{>0}$, the
    matrix $A [k]$ is Hurwitz diagonally stable
    (\cref{ctds:sec:stability-notions:hurwitz-diagonally-stable}) if and only if $A$ is.

    Reference: Kaszkurewicz and Bhaya, \emph{Matrix Diagonal Stability in Systems and Computation}
    (2000), Lemma~2.1.4. -/)
  (proof := /-- \cref{lem:posDef-neg-diagonalLyapunov-mul-diagonal} with $k$, and with $k^{-1}$
    applied to $A [k]$, since $A [k] [k^{-1}] = A$. -/)]
theorem isHurwitzDiagonallyStable_mul_diagonal_iff {A : Matrix n n ℝ} {k : n → ℝ}
    (hk : ∀ i, 0 < k i) :
    (A * diagonal k).IsHurwitzDiagonallyStable ↔ A.IsHurwitzDiagonallyStable := by
  constructor
  · rintro ⟨q, hq, h⟩
    have h' :=
      posDef_neg_diagonalLyapunov_mul_diagonal (k := k⁻¹) (fun i => inv_ne_zero (hk i).ne') h
    have hkk : (fun i => k i * k⁻¹ i) = fun _ => (1 : ℝ) :=
      funext fun i => mul_inv_cancel₀ (hk i).ne'
    rw [mul_assoc, diagonal_mul_diagonal, hkk, diagonal_one, mul_one] at h'
    exact ⟨q * k⁻¹, fun i => mul_pos (hq i) (inv_pos.2 (hk i)), h'⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨p * k, fun i => mul_pos (hp i) (hk i),
      posDef_neg_diagonalLyapunov_mul_diagonal (fun i => (hk i).ne') h⟩

/-- **Subtracting a nonnegative diagonal matrix keeps a certificate**: if `P = diagonal p ≻ 0`
certifies `A` and `d ≥ 0`, then `P` certifies `A - diagonal d`.

Reference: Kaszkurewicz and Bhaya, *Matrix Diagonal Stability in Systems and Computation*
(2000), Lemma 2.1.4. -/
@[blueprint "lem:posDef-neg-diagonalLyapunov-sub-diagonal"
  (title := "Certificate under a nonnegative diagonal shift")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$ and $p \in \mathbb{R}^n_{>0}$ with
    $P = [p]$ and $-(A^\top P + P A) \succ 0$, and let $d \in \mathbb{R}^n_{\ge 0}$.  Then
    $-((A - [d])^\top P + P (A - [d])) \succ 0$.

    Reference: Kaszkurewicz and Bhaya, \emph{Matrix Diagonal Stability in Systems and Computation}
    (2000), Lemma~2.1.4. -/)
  (proof := /-- $(A - [d])^\top P + P (A - [d]) = A^\top P + P A - 2 [d] P$ and $[d] P \succeq 0$;
    in sums, $\sum_i p_i z_i ((A - [d]) z)_i
    = \sum_i p_i z_i (A z)_i - \sum_i p_i d_i z_i^2$. -/)]
theorem posDef_neg_diagonalLyapunov_sub_diagonal {A : Matrix n n ℝ} {p d : n → ℝ}
    (hp : ∀ i, 0 < p i) (hd : ∀ i, 0 ≤ d i)
    (hA : (-(Aᵀ * diagonal p + diagonal p * A)).PosDef) :
    (-((A - diagonal d)ᵀ * diagonal p + diagonal p * (A - diagonal d))).PosDef := by
  rw [posDef_neg_diagonalLyapunov_iff_sum] at hA ⊢
  intro z hz
  have h1 := hA z hz
  have h2 : 0 ≤ ∑ i, p i * d i * z i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hp i).le (hd i)) (sq_nonneg _)
  have h3 : ∑ i, p i * z i * ((A - diagonal d) *ᵥ z) i =
      ∑ i, p i * z i * (A *ᵥ z) i - ∑ i, p i * d i * z i ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_mulVec, Pi.sub_apply, mulVec_diagonal]
    ring
  linarith

/-- **Additive diagonal stability**: if `A` is Hurwitz diagonally stable and `d ≥ 0`, then
`A - diagonal d` is Hurwitz diagonally stable.

Reference: Kaszkurewicz and Bhaya, *Matrix Diagonal Stability in Systems and Computation*
(2000), Lemma 2.1.4. -/
@[blueprint "lem:isHurwitzDiagonallyStable-sub-diagonal"
  (title := "Additive diagonal stability")
  (statement := /-- If $A \in \mathbb{R}^{n \times n}$ is Hurwitz diagonally stable
    (\cref{ctds:sec:stability-notions:hurwitz-diagonally-stable}) and $d \in \mathbb{R}^n_{\ge 0}$,
    then $A - [d]$ is Hurwitz diagonally stable.

    Reference: Kaszkurewicz and Bhaya, \emph{Matrix Diagonal Stability in Systems and Computation}
    (2000), Lemma~2.1.4. -/)
  (proof := /-- A certificate of $A$ is a certificate of $A - [d]$
    (\cref{lem:posDef-neg-diagonalLyapunov-sub-diagonal}). -/)]
theorem IsHurwitzDiagonallyStable.sub_diagonal {A : Matrix n n ℝ}
    (hA : A.IsHurwitzDiagonallyStable) {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (A - diagonal d).IsHurwitzDiagonallyStable := by
  obtain ⟨p, hp, h⟩ := hA
  exact ⟨p, hp, posDef_neg_diagonalLyapunov_sub_diagonal hp hd h⟩

/-! ### D-stability and principal submatrices -/

/-- **D-stability, left factor**: if `A` is Hurwitz diagonally stable and `d > 0`, then
`diagonal d * A` is Hurwitz.

Reference: Kaszkurewicz and Bhaya, *Matrix Diagonal Stability in Systems and Computation*
(2000), Lemma 2.1.4. -/
@[blueprint "lem:isHurwitzDiagonallyStable-isHurwitz-diagonal-mul"
  (title := "D-stability, left factor")
  (statement := /-- If $A \in \mathbb{R}^{n \times n}$ is Hurwitz diagonally stable
    (\cref{ctds:sec:stability-notions:hurwitz-diagonally-stable}) and $d \in \mathbb{R}^n_{>0}$,
    then $[d] A$ is Hurwitz (\cref{def:stability-isHurwitz}).

    Reference: Kaszkurewicz and Bhaya, \emph{Matrix Diagonal Stability in Systems and Computation}
    (2000), Lemma~2.1.4. -/)
  (proof := /-- $[d] A$ is Hurwitz diagonally stable
    (\cref{lem:isHurwitzDiagonallyStable-diagonal-mul-iff}), hence totally Hurwitz
    (\cref{ctds:fact:matrix-classes:diagonal-to-totally}) and Hurwitz
    (\cref{ctds:fact:matrix-classes:totally-to-Hurwitz}). -/)]
theorem IsHurwitzDiagonallyStable.isHurwitz_diagonal_mul {A : Matrix n n ℝ}
    (hA : A.IsHurwitzDiagonallyStable) {d : n → ℝ} (hd : ∀ i, 0 < d i) :
    LinearSystems.IsHurwitz (diagonal d * A) :=
  ((isHurwitzDiagonallyStable_diagonal_mul_iff hd).2 hA).isTotallyHurwitz.isHurwitz

/-- **D-stability, right factor**: if `A` is Hurwitz diagonally stable and `d > 0`, then
`A * diagonal d` is Hurwitz.

Reference: Kaszkurewicz and Bhaya, *Matrix Diagonal Stability in Systems and Computation*
(2000), Lemma 2.1.4. -/
@[blueprint "lem:isHurwitzDiagonallyStable-isHurwitz-mul-diagonal"
  (title := "D-stability, right factor")
  (statement := /-- If $A \in \mathbb{R}^{n \times n}$ is Hurwitz diagonally stable
    (\cref{ctds:sec:stability-notions:hurwitz-diagonally-stable}) and $d \in \mathbb{R}^n_{>0}$,
    then $A [d]$ is Hurwitz (\cref{def:stability-isHurwitz}).

    Reference: Kaszkurewicz and Bhaya, \emph{Matrix Diagonal Stability in Systems and Computation}
    (2000), Lemma~2.1.4. -/)
  (proof := /-- $A [d]$ is Hurwitz diagonally stable
    (\cref{lem:isHurwitzDiagonallyStable-mul-diagonal-iff}), hence totally Hurwitz
    (\cref{ctds:fact:matrix-classes:diagonal-to-totally}) and Hurwitz
    (\cref{ctds:fact:matrix-classes:totally-to-Hurwitz}). -/)]
theorem IsHurwitzDiagonallyStable.isHurwitz_mul_diagonal {A : Matrix n n ℝ}
    (hA : A.IsHurwitzDiagonallyStable) {d : n → ℝ} (hd : ∀ i, 0 < d i) :
    LinearSystems.IsHurwitz (A * diagonal d) :=
  ((isHurwitzDiagonallyStable_mul_diagonal_iff hd).2 hA).isTotallyHurwitz.isHurwitz

/-- **Principal submatrices**: if `A` is Hurwitz diagonally stable and `e : m → n` is injective,
then `A.submatrix e e` is Hurwitz diagonally stable.

Reference: Kaszkurewicz and Bhaya, *Matrix Diagonal Stability in Systems and Computation*
(2000), Lemma 2.1.8. -/
@[blueprint "lem:isHurwitzDiagonallyStable-submatrix"
  (title := "Principal submatrices are Hurwitz diagonally stable")
  (statement := /-- If $A \in \mathbb{R}^{n \times n}$ is Hurwitz diagonally stable
    (\cref{ctds:sec:stability-notions:hurwitz-diagonally-stable}) and $e : \{1, \dots, m\} \to
    \{1, \dots, n\}$ is injective, then the matrix $(a_{e(i) e(j)})_{i,j}$ is Hurwitz diagonally
    stable.  In particular, every principal submatrix of $A$ is Hurwitz diagonally stable.

    Reference: Kaszkurewicz and Bhaya, \emph{Matrix Diagonal Stability in Systems and Computation}
    (2000), Lemma~2.1.8. -/)
  (proof := /-- If $[p]$ certifies $A$, then $[p \circ e]$ certifies $(a_{e(i) e(j)})$: its
    Lyapunov matrix is the submatrix $(A^\top [p] + [p] A)_{e,e}$ of a negative definite matrix,
    taken at the injective index map $e$, hence negative definite. -/)]
theorem IsHurwitzDiagonallyStable.submatrix {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzDiagonallyStable) {e : m → n}
    (he : Function.Injective e) :
    (A.submatrix e e).IsHurwitzDiagonallyStable := by
  obtain ⟨p, hp, hneg⟩ := hA
  refine ⟨p ∘ e, fun i => hp (e i), ?_⟩
  convert hneg.submatrix he using 1
  ext i j
  simp [diagonal_mul, mul_diagonal]

/-! ### The set of matrices with a given certificate -/

/-- **A shift makes any matrix diagonally stable**: for `P = diagonal p ≻ 0` and `α` larger than
the log norm of `A` in the weighted Euclidean norm of `P`, `P` certifies `A - α I`.

Reference: Kaszkurewicz and Bhaya, *Matrix Diagonal Stability in Systems and Computation*
(2000), Fact 2.1.13. -/
@[blueprint "lem:posDef-neg-diagonalLyapunov-sub-smul-one"
  (title := "A shift makes any matrix diagonally stable")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$ and $p \in \mathbb{R}^n_{>0}$ with
    $P = [p]$.  If $\alpha > \mu_{2,P^{1/2}}(A)$, the log norm of $A$ in the weighted Euclidean
    norm $\|x\|_{2,P^{1/2}} = (x^\top P x)^{1/2}$ (\cref{def:vectorNorm-weightedEuclidean}),
    then $-((A - \alpha I_n)^\top P + P (A - \alpha I_n)) \succ 0$.

    Reference: Kaszkurewicz and Bhaya, \emph{Matrix Diagonal Stability in Systems and Computation}
    (2000), Fact~2.1.13. -/)
  (proof := /-- $z^\top P A z \le \mu_{2,P^{1/2}}(A) \, z^\top P z$
    (\cref{thm:logNorm-weightedEuclidean-le-iff}), so
    $\sum_i p_i z_i ((A - \alpha I_n) z)_i \le (\mu_{2,P^{1/2}}(A) - \alpha) \, z^\top P z < 0$
    for $z \ne 0$. -/)]
theorem posDef_neg_diagonalLyapunov_sub_smul_one {A : Matrix n n ℝ} {p : n → ℝ}
    (hP : (diagonal p).PosDef) {α : ℝ} (hα : (weightedEuclidean hP).logNorm A < α) :
    (-((A - α • 1)ᵀ * diagonal p + diagonal p * (A - α • 1))).PosDef := by
  have hp := posDef_diagonal_iff.1 hP
  rw [posDef_neg_diagonalLyapunov_iff_sum]
  intro z hz
  rcases isEmpty_or_nonempty n with hn | hn
  · exact absurd (Subsingleton.elim z 0) hz
  have hle := (logNorm_weightedEuclidean_le_iff hP A _).1 le_rfl
  have h1 := hle z
  have hq1 : z ⬝ᵥ ((diagonal p * A) *ᵥ z) = ∑ i, p i * z i * (A *ᵥ z) i := by
    rw [← mulVec_mulVec]
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hq2 : z ⬝ᵥ (diagonal p *ᵥ z) = ∑ i, p i * z i ^ 2 := by
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (funext h)
  have hpos : 0 < ∑ i, p i * z i ^ 2 :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hp i).le (sq_nonneg _))
      ⟨j, Finset.mem_univ _, mul_pos (hp j) (lt_of_le_of_ne (sq_nonneg _)
        (Ne.symm (pow_ne_zero 2 hj)))⟩
  have h3 : ∑ i, p i * z i * ((A - α • 1) *ᵥ z) i =
      ∑ i, p i * z i * (A *ᵥ z) i - α * ∑ i, p i * z i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [hq1, hq2] at h1
  rw [h3]
  nlinarith [mul_lt_mul_of_pos_right hα hpos]

/-- **Robustness of a certificate**: if `P = diagonal p ≻ 0` and the log norms of `A` and `E` in
the weighted Euclidean norm of `P` add up to a negative number, then `P` certifies `A + E`.  Since
a log norm is at most the induced norm, this holds whenever the induced norm of `E` is less than
minus the log norm of `A`.

Reference: Kaszkurewicz and Bhaya, *Matrix Diagonal Stability in Systems and Computation*
(2000), Section 2.4. -/
@[blueprint "lem:posDef-neg-diagonalLyapunov-add-of-logNorm"
  (title := "Robustness of a diagonal Lyapunov certificate")
  (statement := /-- Let $A, E \in \mathbb{R}^{n \times n}$ and $p \in \mathbb{R}^n_{>0}$ with
    $P = [p]$.  If $\mu_{2,P^{1/2}}(A) + \mu_{2,P^{1/2}}(E) < 0$, in the weighted Euclidean norm
    $\|x\|_{2,P^{1/2}} = (x^\top P x)^{1/2}$ (\cref{def:vectorNorm-weightedEuclidean}), then
    $-((A + E)^\top P + P (A + E)) \succ 0$.

    Reference: Kaszkurewicz and Bhaya, \emph{Matrix Diagonal Stability in Systems and Computation}
    (2000), Section~2.4. -/)
  (proof := /-- $z^\top P (A + E) z \le (\mu_{2,P^{1/2}}(A) + \mu_{2,P^{1/2}}(E)) \, z^\top P z$
    (\cref{thm:logNorm-weightedEuclidean-le-iff}), which is negative for $z \ne 0$. -/)]
theorem posDef_neg_diagonalLyapunov_add_of_logNorm {A E : Matrix n n ℝ} {p : n → ℝ}
    (hP : (diagonal p).PosDef)
    (h : (weightedEuclidean hP).logNorm A + (weightedEuclidean hP).logNorm E < 0) :
    (-((A + E)ᵀ * diagonal p + diagonal p * (A + E))).PosDef := by
  have hp := posDef_diagonal_iff.1 hP
  rw [posDef_neg_diagonalLyapunov_iff_sum]
  intro z hz
  rcases isEmpty_or_nonempty n with hn | hn
  · exact absurd (Subsingleton.elim z 0) hz
  have hleA := (logNorm_weightedEuclidean_le_iff hP A _).1 le_rfl
  have hleE := (logNorm_weightedEuclidean_le_iff hP E _).1 le_rfl
  have hq (B : Matrix n n ℝ) : z ⬝ᵥ ((diagonal p * B) *ᵥ z) = ∑ i, p i * z i * (B *ᵥ z) i := by
    rw [← mulVec_mulVec]
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hq2 : z ⬝ᵥ (diagonal p *ᵥ z) = ∑ i, p i * z i ^ 2 := by
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (funext h)
  have hpos : 0 < ∑ i, p i * z i ^ 2 :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hp i).le (sq_nonneg _))
      ⟨j, Finset.mem_univ _, mul_pos (hp j) (lt_of_le_of_ne (sq_nonneg _)
        (Ne.symm (pow_ne_zero 2 hj)))⟩
  have hA' := hleA z
  have hE' := hleE z
  rw [hq, hq2] at hA' hE'
  have h3 : ∑ i, p i * z i * ((A + E) *ᵥ z) i =
      ∑ i, p i * z i * (A *ᵥ z) i + ∑ i, p i * z i * (E *ᵥ z) i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_mulVec, Pi.add_apply]
    ring
  rw [h3]
  nlinarith [mul_neg_of_neg_of_pos h hpos]

/-- **Positive scaling of a certificate**: if `P = diagonal p` certifies `A` and `c > 0`, then `P`
certifies `c • A`.

Reference: Kaszkurewicz and Bhaya, *Matrix Diagonal Stability in Systems and Computation*
(2000), Lemma 2.1.4. -/
@[blueprint "lem:posDef-neg-diagonalLyapunov-smul"
  (title := "Certificate under positive scaling")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$ and $p \in \mathbb{R}^n$ with
    $P = [p]$ and $-(A^\top P + P A) \succ 0$, and let $c > 0$.  Then
    $-((c A)^\top P + P (c A)) \succ 0$.

    Reference: Kaszkurewicz and Bhaya, \emph{Matrix Diagonal Stability in Systems and Computation}
    (2000), Lemma~2.1.4. -/)
  (proof := /-- $\sum_i p_i z_i (c A z)_i = c \sum_i p_i z_i (A z)_i$, and
    \cref{lem:posDef-neg-diagonalLyapunov-iff-sum} applies. -/)]
theorem posDef_neg_diagonalLyapunov_smul {A : Matrix n n ℝ} {p : n → ℝ} {c : ℝ} (hc : 0 < c)
    (hA : (-(Aᵀ * diagonal p + diagonal p * A)).PosDef) :
    (-((c • A)ᵀ * diagonal p + diagonal p * (c • A))).PosDef := by
  rw [posDef_neg_diagonalLyapunov_iff_sum] at hA ⊢
  intro z hz
  have h : ∑ i, p i * z i * ((c • A) *ᵥ z) i = c * ∑ i, p i * z i * (A *ᵥ z) i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mulVec, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h]
  exact mul_neg_of_pos_of_neg hc (hA z hz)

/-- **The matrices with a given certificate form a convex set**: for every `p`, the set of `A`
with `-(Aᵀ P + P A) ≻ 0`, `P = diagonal p`, is convex.

Reference: Kaszkurewicz and Bhaya, *Matrix Diagonal Stability in Systems and Computation*
(2000), Section 2.4. -/
@[blueprint "lem:convex-setOf-posDef-neg-diagonalLyapunov"
  (title := "Matrices with a given diagonal certificate form a convex set")
  (statement := /-- For $p \in \mathbb{R}^n$ and $P = [p]$, the set
    $\{A \in \mathbb{R}^{n \times n} : -(A^\top P + P A) \succ 0\}$ is convex.

    Reference: Kaszkurewicz and Bhaya, \emph{Matrix Diagonal Stability in Systems and Computation}
    (2000), Section~2.4. -/)
  (proof := /-- $\sum_i p_i z_i ((a A + b B) z)_i
    = a \sum_i p_i z_i (A z)_i + b \sum_i p_i z_i (B z)_i$, which is negative for $z \ne 0$
    when $a, b \ge 0$ and $a + b = 1$ (\cref{lem:posDef-neg-diagonalLyapunov-iff-sum}). -/)]
theorem convex_setOf_posDef_neg_diagonalLyapunov (p : n → ℝ) :
    Convex ℝ {A : Matrix n n ℝ | (-(Aᵀ * diagonal p + diagonal p * A)).PosDef} := by
  intro A hA B hB a b ha hb hab
  simp only [Set.mem_ofPred_eq, posDef_neg_diagonalLyapunov_iff_sum] at hA hB ⊢
  intro z hz
  have h : ∑ i, p i * z i * ((a • A + b • B) *ᵥ z) i =
      a * ∑ i, p i * z i * (A *ᵥ z) i + b * ∑ i, p i * z i * (B *ᵥ z) i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h]
  have hA' := hA z hz
  have hB' := hB z hz
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab
    rw [hab]
    linarith
  · nlinarith [mul_neg_of_pos_of_neg ha' hA', mul_nonneg hb (le_of_lt (neg_pos.2 hB'))]

/-! ### Two-by-two matrices -/

/-- **Two-by-two Hurwitz diagonally stable matrices**: a `2 × 2` matrix is Hurwitz diagonally
stable if and only if its diagonal entries are negative and its determinant is positive.

Reference: Kaszkurewicz and Bhaya, *Matrix Diagonal Stability in Systems and Computation*
(2000), Fact 2.8.1. -/
@[blueprint "lem:isHurwitzDiagonallyStable-fin-two-iff"
  (title := "Two-by-two Hurwitz diagonally stable matrices")
  (statement := /-- A matrix $A \in \mathbb{R}^{2 \times 2}$ is Hurwitz diagonally stable
    (\cref{ctds:sec:stability-notions:hurwitz-diagonally-stable}) if and only if its diagonal
    entries are negative and $\det A > 0$.

    Reference: Kaszkurewicz and Bhaya, \emph{Matrix Diagonal Stability in Systems and Computation}
    (2000), Fact~2.8.1. -/)
  (proof := /-- With $p = (p_1, p_2)$, $\sum_i p_i z_i (A z)_i = \alpha z_1^2 + \beta z_1 z_2
    + \gamma z_2^2$ with $\alpha = p_1 a_{11}$, $\beta = p_1 a_{12} + p_2 a_{21}$,
    $\gamma = p_2 a_{22}$, which is negative definite if and only if $\alpha < 0$ and
    $4 \alpha \gamma > \beta^2$.  ($\Rightarrow$) $\beta^2 \ge 4 p_1 p_2 a_{12} a_{21}$, so
    $4 p_1 p_2 (a_{11} a_{22} - a_{12} a_{21}) > 0$.  ($\Leftarrow$) Take $p = (1, s)$ with
    $s = -a_{12}/a_{21}$ if $a_{12} a_{21} < 0$, $s = a_{12}/a_{21}$ if $a_{12} a_{21} > 0$,
    $s = a_{11} a_{22} / a_{21}^2$ if $a_{12} = 0 \ne a_{21}$, and
    $s = (a_{12}^2 + 1)/(4 a_{11} a_{22})$ if $a_{21} = 0$. -/)]
theorem isHurwitzDiagonallyStable_fin_two_iff {A : Matrix (Fin 2) (Fin 2) ℝ} :
    A.IsHurwitzDiagonallyStable ↔ (∀ i, A i i < 0) ∧ 0 < A.det := by
  rw [isHurwitzDiagonallyStable_iff_sum, det_fin_two]
  have hsum (p z : Fin 2 → ℝ) : ∑ i, p i * z i * (A *ᵥ z) i =
      p 0 * A 0 0 * z 0 ^ 2 + (p 0 * A 0 1 + p 1 * A 1 0) * z 0 * z 1 +
        p 1 * A 1 1 * z 1 ^ 2 := by
    simp only [Fin.sum_univ_two, mulVec, dotProduct]
    ring
  simp only [hsum]
  constructor
  · rintro ⟨p, hp, h⟩
    have h0 := h ![1, 0] (by simp [funext_iff, Fin.forall_fin_two])
    have h1 := h ![0, 1] (by simp [funext_iff, Fin.forall_fin_two])
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    have ha0 : p 0 * A 0 0 < 0 := by nlinarith
    have ha1 : p 1 * A 1 1 < 0 := by nlinarith
    set β := p 0 * A 0 1 + p 1 * A 1 0 with hβ
    have h2 := h ![β, -2 * (p 0 * A 0 0)]
      (by simp [funext_iff, Fin.forall_fin_two, ha0.ne])
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h2
    have h3 : 0 < 4 * (p 0 * A 0 0) * (p 1 * A 1 1) - β ^ 2 := by nlinarith
    have h4 : 0 < 4 * (p 0 * p 1) * (A 0 0 * A 1 1 - A 0 1 * A 1 0) := by
      nlinarith [sq_nonneg (p 0 * A 0 1 - p 1 * A 1 0)]
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact neg_of_mul_neg_right ha0 (hp 0).le
      · exact neg_of_mul_neg_right ha1 (hp 1).le
    · have hpp : 0 < 4 * (p 0 * p 1) := by have := hp 0; have := hp 1; positivity
      exact (pos_iff_pos_of_mul_pos h4).1 hpp
  · rintro ⟨hdiag, hdet⟩
    have ha0 := hdiag 0
    have ha1 := hdiag 1
    have hD : 0 < A 0 0 * A 1 1 := mul_pos_of_neg_of_neg ha0 ha1
    -- a weight `s > 0` with `(a₁₂ + s a₂₁)² < 4 a₁₁ (s a₂₂)`
    obtain ⟨s, hs, hdisc⟩ : ∃ s > 0, (A 0 1 + s * A 1 0) ^ 2 < 4 * A 0 0 * (s * A 1 1) := by
      rcases lt_trichotomy (A 0 1 * A 1 0) 0 with hc | hc | hc
      · -- opposite signs: cancel the cross term
        have h10 : A 1 0 ≠ 0 := by rintro h; rw [h, mul_zero] at hc; exact lt_irrefl _ hc
        have hs : 0 < -A 0 1 / A 1 0 := by
          rcases lt_or_gt_of_ne h10 with h | h
          · exact div_pos_of_neg_of_neg (by nlinarith) h
          · exact div_pos (by nlinarith) h
        refine ⟨-A 0 1 / A 1 0, hs, ?_⟩
        rw [div_mul_cancel₀ _ h10, add_neg_cancel]
        nlinarith [mul_pos hs hD]
      · rcases mul_eq_zero.1 hc with h01 | h10
        · by_cases h10 : A 1 0 = 0
          · refine ⟨(A 0 1 ^ 2 + 1) / (4 * (A 0 0 * A 1 1)), by positivity, ?_⟩
            have : 4 * A 0 0 * ((A 0 1 ^ 2 + 1) / (4 * (A 0 0 * A 1 1)) * A 1 1) =
                A 0 1 ^ 2 + 1 := by field_simp [ha0.ne, ha1.ne]
            rw [this, h10, mul_zero, add_zero]
            linarith
          · have hsq : 0 < A 1 0 ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h10))
            set x := A 0 0 * A 1 1 / A 1 0 ^ 2 with hxdef
            have hx0 : 0 < x := div_pos hD hsq
            have hx : x * A 1 0 ^ 2 = A 0 0 * A 1 1 := div_mul_cancel₀ _ hsq.ne'
            refine ⟨x, hx0, ?_⟩
            have e : (x * A 1 0) ^ 2 = x * (A 0 0 * A 1 1) := by rw [← hx]; ring
            rw [h01, zero_add, e]
            nlinarith [mul_pos hx0 hD]
        · refine ⟨(A 0 1 ^ 2 + 1) / (4 * (A 0 0 * A 1 1)), by positivity, ?_⟩
          have : 4 * A 0 0 * ((A 0 1 ^ 2 + 1) / (4 * (A 0 0 * A 1 1)) * A 1 1) =
              A 0 1 ^ 2 + 1 := by field_simp [ha0.ne, ha1.ne]
          rw [this, h10, mul_zero, add_zero]
          linarith
      · -- equal signs: `s = a₁₂ / a₂₁`
        have h10 : A 1 0 ≠ 0 := by rintro h; rw [h, mul_zero] at hc; exact lt_irrefl _ hc
        have hs : 0 < A 0 1 / A 1 0 := by
          rcases lt_or_gt_of_ne h10 with h | h
          · exact div_pos_of_neg_of_neg (by nlinarith) h
          · exact div_pos (by nlinarith) h
        set s := A 0 1 / A 1 0 with hsdef
        have hk : s * A 1 0 = A 0 1 := div_mul_cancel₀ _ h10
        refine ⟨s, hs, ?_⟩
        have : (A 0 1 + s * A 1 0) ^ 2 = 4 * s * (A 0 1 * A 1 0) := by
          rw [← hk]
          ring
        rw [this]
        nlinarith [mul_lt_mul_of_pos_left hdet hs]
    refine ⟨![1, s], fun i => by fin_cases i <;> simp [hs], fun z hz => ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]
    have hγ : s * A 1 1 < 0 := mul_neg_of_pos_of_neg hs ha1
    by_cases hz1 : z 1 = 0
    · have hz0 : z 0 ≠ 0 := by
        intro h0
        apply hz
        funext i
        fin_cases i <;> simp [h0, hz1]
      rw [hz1]
      have : 0 < z 0 ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hz0))
      nlinarith
    · have : 0 < z 1 ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hz1))
      nlinarith [sq_nonneg (2 * A 0 0 * z 0 + (A 0 1 + s * A 1 0) * z 1),
        mul_pos this (by linarith : 0 < 4 * A 0 0 * (s * A 1 1) - (A 0 1 + s * A 1 0) ^ 2)]

end Matrix
