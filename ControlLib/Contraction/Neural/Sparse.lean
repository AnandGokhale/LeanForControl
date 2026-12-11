/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import ControlLib.Contraction.Neural.Defs
public import ControlLib.NeuralNetworks.Basic
public import ControlLib.Analysis.DiniDeriv
public import ControlLib.Comparison.SaturatedDecay
public import ControlLib.Stability.Continuous.Defs
import ControlLib.Contraction.Nonexpansive.FixedPointIteration
import ControlLib.Contraction.Norms.CurveNormDerivative
import ControlLib.Contraction.Norms.OneSidedLipschitz

/-!
# Recurrent neural networks: sparse reconstruction

The sparse reconstruction network, a firing-rate network solving the LASSO or the nonnegative
LASSO: nonexpansivity in the norm weighted by `I + HᵀH`, equilibria and convergence, local
contraction on a ball around the minimizer under a rank assumption, linear-exponential decay,
restricted isometry bounds, the Euclidean rate on a fixed support, and an example without local
contraction.
-/

@[expose] public section

open Matrix Set
open scoped MatrixOrder

namespace Neural

variable {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]

/-! ### Global convergence -/

/-- Firm nonexpansivity of the activation: `(φ(a) - φ(b))² ≤ (φ(a) - φ(b)) (a - b)`. -/
@[blueprint "lem:neural-sparse-activation-firmly-nonexpansive"
  (title := "The sparse activations are firmly nonexpansive")
  (latexEnv := "lemma")
  (statement := /-- For $\lambda \ge 0$, the activation $\varphi$ of either variant
    (\cref{def:neural-sparseVariant-activation}) satisfies $(\varphi(a) - \varphi(b))^2 \le
    (\varphi(a) - \varphi(b))(a - b)$ for all $a, b$. -/)
  (proof := /-- The activation is a sum of nondecreasing $1$-Lipschitz pieces; case analysis on the
    positions of $a$ and $b$ relative to $\pm\lambda$. -/)]
theorem SparseVariant.sq_sub_activation_le (V : SparseVariant) {lam : ℝ} (hlam : 0 ≤ lam)
    (a b : ℝ) :
    (V.activation lam a - V.activation lam b) ^ 2 ≤
      (V.activation lam a - V.activation lam b) * (a - b) := by
  cases V
  · simp only [SparseVariant.activation, softThreshold_eq_max_add_min hlam]
    simp only [max_def, min_def]; split_ifs <;> nlinarith
  · simp only [SparseVariant.activation, shiftedReLU, relu]
    simp only [max_def]; split_ifs <;> nlinarith

omit [DecidableEq ι] in
/-- `(Hᵀ r) ⬝ d = r ⬝ (H d)`. -/
@[blueprint "lem:neural-sparse-transpose-mulVec-dotProduct"
  (title := "Moving a matrix across the dot product")
  (latexEnv := "lemma")
  (statement := /-- For $H \in \mathbb{R}^{m \times n}$, $(H^\top r)^\top d = r^\top (H d)$. -/)
  (proof := /-- Associativity of the matrix products. -/)]
theorem transpose_mulVec_dotProduct (H : Matrix m ι ℝ) (r : m → ℝ) (d : ι → ℝ) :
    (Hᵀ *ᵥ r) ⬝ᵥ d = r ⬝ᵥ (H *ᵥ d) := by
  rw [mulVec_transpose, dotProduct_mulVec]

omit [DecidableEq ι] in
/-- `0 ≤ v ⬝ v` for real vectors. -/
@[blueprint "lem:neural-sparse-dotProduct-self-nonneg"
  (title := "Real dot products of a vector with itself")
  (latexEnv := "lemma")
  (statement := /-- For $v \in \mathbb{R}^n$, $v^\top v \ge 0$. -/)
  (proof := /-- A sum of squares. -/)]
theorem dotProduct_self_nonneg (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- With `P = I + HᵀH`, `(F x - F y)ᵀ P (x - y) ≤ -‖H(x - y)‖² - ‖F x - F y‖²`. -/
@[blueprint "lem:neural-sparse-sparseField-sub-dotProduct-le"
  (title := "The dissipation inequality of sparse reconstruction networks")
  (latexEnv := "lemma")
  (statement := /-- For $\lambda \ge 0$, $P = I_n + H^\top H$ and all $x, y$, $(F(x) - F(y))^\top P
    (x - y) \le -\|H (x - y)\|_2^2 - \|F(x) - F(y)\|_2^2$. -/)
  (proof := /-- With $v = x - y$, $u = F(x) - F(y)$ and $\delta = \varphi(z(x)) - \varphi(z(y)) = u
    + v$, firm nonexpansivity (\cref{lem:neural-sparse-activation-firmly-nonexpansive}) gives
    $\|\delta\|^2 \le \delta^\top (I - H^\top H) v$; expand. -/)]
theorem sparseField_sub_dotProduct_le (V : SparseVariant) (H : Matrix m ι ℝ) (b : m → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (x y : ι → ℝ) :
    (sparseField V H b lam x - sparseField V H b lam y) ⬝ᵥ ((1 + Hᵀ * H) *ᵥ (x - y)) ≤
      -((H *ᵥ (x - y)) ⬝ᵥ (H *ᵥ (x - y))) -
        (sparseField V H b lam x - sparseField V H b lam y) ⬝ᵥ
          (sparseField V H b lam x - sparseField V H b lam y) := by
  have hg : (x - y) ⬝ᵥ ((Hᵀ * H) *ᵥ (x - y)) = (H *ᵥ (x - y)) ⬝ᵥ (H *ᵥ (x - y)) := by
    rw [dotProduct_comm, ← mulVec_mulVec, transpose_mulVec_dotProduct]
  rw [← hg, add_mulVec, one_mulVec]
  simp only [dotProduct, Pi.sub_apply, Pi.add_apply, sparseField_sub_apply]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hz := congrFun (input_sub H b x y) i
  have hf := V.sq_sub_activation_le hlam ((x + Hᵀ *ᵥ (b - H *ᵥ x)) i)
    ((y + Hᵀ *ᵥ (b - H *ᵥ y)) i)
  simp only [Pi.sub_apply, Pi.add_apply] at hz hf
  rw [hz] at hf
  nlinarith

/-- **Nonexpansivity**: for every dictionary, the sparse reconstruction network is infinitesimally
nonexpansive with respect to `‖·‖_{2,P^{1/2}}`, `P = I + HᵀH`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.14 (i). -/
@[blueprint "ctds:thm:neural-sparse:global:nonexpansive"
  (title := "Sparse reconstruction networks are nonexpansive")
  (statement := /-- Let $H \in \mathbb{R}^{m \times n}$, $b \in \mathbb{R}^m$, $\lambda > 0$, let
    the problem be
    the LASSO or the nonnegative LASSO (\cref{ctds:eq:neural-sparse-cost:variant}), and let
    $P = I_n + H^\top H$.  For every dictionary $H$, the sparse reconstruction network
    (\cref{ctds:eq:neural-sparse-flow}) is infinitesimally nonexpansive with respect to
    $\|\cdot\|_{2,P^{1/2}}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.14 (i). -/)
  (proof := /-- With the diagonal matrix $D$ of secant slopes of the activation, $0 \preceq D
    \preceq I_n$,
    increments are $(-I_n + D(I_n - H^\top H)) v$, and $-v^\top P J v \ge 0$ by expanding
    $-P J = (I_n + H^\top H)(I_n - D + D H^\top H)$. -/)]
theorem oneSidedLipschitz_sparseField_le_zero (V : SparseVariant) {H : Matrix m ι ℝ} {b : m → ℝ}
    {lam : ℝ} (hlam : 0 < lam) (hP : (1 + Hᵀ * H).PosDef) :
    (VectorNorm.weightedEuclidean hP).oneSidedLipschitz univ (sparseField V H b lam) ≤ 0 := by
  rw [← EReal.coe_zero, VectorNorm.oneSidedLipschitz_weightedEuclidean_le_iff]
  intro x _ y _
  have h := sparseField_sub_dotProduct_le V H b hlam.le x y
  have h1 := dotProduct_self_nonneg (H *ᵥ (x - y))
  have h2 := dotProduct_self_nonneg (sparseField V H b lam x - sparseField V H b lam y)
  rw [zero_mul]; linarith

/-- If `0 ≤ a s + K` for all `s ∈ (0, 1]`, then `0 ≤ K`. -/
@[blueprint "lem:neural-sparse-nonneg-of-forall-mul-add-nonneg"
  (title := "A limit of affine lower bounds")
  (latexEnv := "lemma")
  (statement := /-- If $0 \le a s + K$ for every $s \in (0, 1]$, then $0 \le K$. -/)
  (proof := /-- Otherwise take $s$ small enough that $|a| s < -K$. -/)]
theorem nonneg_of_forall_mul_add_nonneg {a K : ℝ}
    (h : ∀ s : ℝ, 0 < s → s ≤ 1 → 0 ≤ a * s + K) : 0 ≤ K := by
  by_contra hK
  push Not at hK
  have hd : 0 < |a| + 1 := by positivity
  have hs : 0 < min 1 (-K / (|a| + 1)) := lt_min one_pos (div_pos (by linarith) hd)
  have h1 := h _ hs (min_le_left _ _)
  have h2 : min 1 (-K / (|a| + 1)) * (|a| + 1) ≤ -K :=
    (le_div_iff₀ hd).1 (min_le_right _ _)
  have h3 : a * min 1 (-K / (|a| + 1)) ≤ |a| * min 1 (-K / (|a| + 1)) :=
    mul_le_mul_of_nonneg_right (le_abs_self a) hs.le
  nlinarith

/-- Scalar optimality condition: `x = soft_λ(x + g)` iff `g (y - x) ≤ λ (|y| - |x|)` for every `y`.
-/
@[blueprint "lem:neural-sparse-eq-softThreshold-iff"
  (title := "Fixed points of soft thresholding")
  (latexEnv := "lemma")
  (statement := /-- For $\lambda > 0$, $x = \operatorname{soft}_\lambda(x + g)$ if and only if $g (y
    - x) \le \lambda (|y| - |x|)$ for every $y \in \mathbb{R}$. -/)
  (proof := /-- Both conditions say $g = \lambda \operatorname{sign}(x)$ for $x \ne 0$ and $|g| \le
    \lambda$ for $x = 0$. -/)]
theorem eq_softThreshold_iff {lam : ℝ} (hlam : 0 < lam) (x g : ℝ) :
    x = softThreshold lam (x + g) ↔ ∀ y, g * (y - x) ≤ lam * (|y| - |x|) := by
  rw [softThreshold_eq_max_add_min hlam.le]
  constructor
  · intro hx y
    have hy1 := le_abs_self y
    have hy2 := neg_abs_le y
    rcases le_or_gt (x + g) lam with h1 | h1 <;> rcases le_or_gt (x + g) (-lam) with h2 | h2
    · rw [max_eq_right (by linarith), min_eq_left (by linarith)] at hx
      rw [abs_of_nonpos (show x ≤ 0 by linarith)]; nlinarith
    · rw [max_eq_right (by linarith), min_eq_right (by linarith)] at hx
      simp only [add_zero] at hx; subst hx
      rw [abs_zero]
      rcases le_or_gt 0 y with hy | hy
      · rw [abs_of_nonneg hy]; nlinarith
      · rw [abs_of_neg hy]; nlinarith
    · linarith
    · rw [max_eq_left (by linarith), min_eq_right (by linarith)] at hx
      rw [abs_of_nonneg (show 0 ≤ x by linarith)]; nlinarith
  · intro h
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have h1 := h (2 * x)
      have h2 := h 0
      rw [abs_of_neg hx, abs_of_neg (by linarith)] at h1
      rw [abs_of_neg hx, abs_zero] at h2
      have hg : g = -lam := by nlinarith
      subst hg
      rw [max_eq_right (by linarith), min_eq_left (by linarith)]; ring
    · have h1 := h 1
      have h2 := h (-1)
      simp only [abs_one, abs_zero, abs_neg] at h1 h2
      rw [max_eq_right (by linarith), min_eq_right (by linarith)]; ring
    · have h1 := h (2 * x)
      have h2 := h 0
      rw [abs_of_pos hx, abs_of_pos (by linarith)] at h1
      rw [abs_of_pos hx, abs_zero] at h2
      have hg : g = lam := by nlinarith
      subst hg
      rw [max_eq_left (by linarith), min_eq_right (by linarith)]; ring

/-- Scalar optimality condition for the nonnegative variant. -/
@[blueprint "lem:neural-sparse-eq-shiftedReLU-iff"
  (title := "Fixed points of the shifted ReLU")
  (latexEnv := "lemma")
  (statement := /-- For $\lambda > 0$ and $x \ge 0$, $x = \max\{x + g - \lambda, 0\}$ if and only if
    $g (y - x) \le \lambda (|y| - |x|)$ for every $y \ge 0$. -/)
  (proof := /-- Both conditions say $g = \lambda$ for $x > 0$ and $g \le \lambda$ for $x = 0$. -/)]
theorem eq_shiftedReLU_iff {lam x : ℝ} (hlam : 0 < lam) (hx : 0 ≤ x) (g : ℝ) :
    x = shiftedReLU lam (x + g) ↔ ∀ y, 0 ≤ y → g * (y - x) ≤ lam * (|y| - |x|) := by
  simp only [shiftedReLU, relu]
  constructor
  · intro h y hy
    rw [abs_of_nonneg hy, abs_of_nonneg hx]
    rcases le_or_gt (x + g - lam) 0 with h1 | h1
    · rw [max_eq_left h1] at h; subst h; nlinarith
    · rw [max_eq_right h1.le] at h
      have : g = lam := by linarith
      subst this; exact le_rfl
  · intro h
    rcases hx.lt_or_eq with hx | rfl
    · have h1 := h (2 * x) (by linarith)
      have h2 := h 0 le_rfl
      rw [abs_of_pos hx, abs_of_pos (by linarith)] at h1
      rw [abs_of_pos hx, abs_zero] at h2
      have hg : g = lam := by nlinarith
      subst hg
      rw [max_eq_right (by linarith)]; ring
    · have h1 := h 1 zero_le_one
      simp only [abs_one, abs_zero] at h1
      rw [max_eq_left (by linarith)]

omit [DecidableEq ι] in
/-- Exact second-order expansion of the cost around `x`. -/
@[blueprint "lem:neural-sparse-sparseCost-eq"
  (title := "Expansion of the sparse reconstruction cost")
  (latexEnv := "lemma")
  (statement := /-- For all $x, y$, the cost (\cref{ctds:eq:neural-sparse-cost}) satisfies $f(y) =
    f(x) + \frac12 \|H(y - x)\|_2^2 - (H^\top (b - H x))^\top (y - x) + \lambda (\|y\|_1 -
    \|x\|_1)$. -/)
  (proof := /-- Expand the square $\|H y - b\|_2^2$ around $H x - b$. -/)]
theorem sparseCost_eq (H : Matrix m ι ℝ) (b : m → ℝ) (lam : ℝ) (x y : ι → ℝ) :
    sparseCost H b lam y = sparseCost H b lam x + (H *ᵥ (y - x)) ⬝ᵥ (H *ᵥ (y - x)) / 2 -
      (Hᵀ *ᵥ (b - H *ᵥ x)) ⬝ᵥ (y - x) + lam * (∑ i, |y i| - ∑ i, |x i|) := by
  rw [mulVec_transpose, ← dotProduct_mulVec]
  have h : ∑ k, (H *ᵥ y - b) k ^ 2 = ∑ k, ((H *ᵥ x - b) k ^ 2 +
      (H *ᵥ (y - x)) k * (H *ᵥ (y - x)) k - 2 * ((b - H *ᵥ x) k * (H *ᵥ (y - x)) k)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mulVec_sub, Pi.sub_apply]; ring
  rw [sparseCost, sparseCost, h, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  simp only [dotProduct]
  ring

/-- Equilibria are the points satisfying the componentwise optimality conditions. -/
@[blueprint "lem:neural-sparse-sparseField-eq-zero-iff-forall"
  (title := "Equilibria through componentwise optimality conditions")
  (latexEnv := "lemma")
  (statement := /-- For $\lambda > 0$, $F(x) = 0$ if and only if $x \in X$ and $(H^\top (b - H x))_i
    (y_i - x_i) \le \lambda (|y_i| - |x_i|)$ for every $y \in X$ and every $i$. -/)
  (proof := /-- Componentwise, \cref{lem:neural-sparse-eq-softThreshold-iff} and
    \cref{lem:neural-sparse-eq-shiftedReLU-iff}. -/)]
theorem sparseField_eq_zero_iff_forall (V : SparseVariant) {H : Matrix m ι ℝ} {b : m → ℝ}
    {lam : ℝ} (hlam : 0 < lam) (x : ι → ℝ) :
    sparseField V H b lam x = 0 ↔ x ∈ V.domain ∧ ∀ y ∈ V.domain, ∀ i,
      (Hᵀ *ᵥ (b - H *ᵥ x)) i * (y i - x i) ≤ lam * (|y i| - |x i|) := by
  have hF : sparseField V H b lam x = 0 ↔
      ∀ i, x i = V.activation lam (x i + (Hᵀ *ᵥ (b - H *ᵥ x)) i) := by
    simp only [funext_iff, sparseField_apply, Pi.zero_apply, neg_add_eq_zero]
  rw [hF]
  cases V
  · simp only [SparseVariant.domain, SparseVariant.activation, mem_univ, true_and,
      forall_const]
    constructor
    · intro h y i
      exact (eq_softThreshold_iff hlam _ _).1 (h i) (y i)
    · intro h i
      exact (eq_softThreshold_iff hlam _ _).2 fun t => by simpa using h (Function.update x i t) i
  · simp only [SparseVariant.domain, SparseVariant.activation, mem_ofPred_eq]
    constructor
    · intro h
      have hx : ∀ i, 0 ≤ x i := fun i => (h i).symm ▸ le_max_left _ _
      exact ⟨hx, fun y hy i => (eq_shiftedReLU_iff hlam (hx i) _).1 (h i) (y i) (hy i)⟩
    · rintro ⟨hx, h⟩ i
      refine (eq_shiftedReLU_iff hlam (hx i) _).2 fun t ht => ?_
      have hu : ∀ j, 0 ≤ Function.update x i t j := fun j => by
        rcases eq_or_ne j i with rfl | hj
        · simpa using ht
        · simpa [hj] using hx j
      simpa using h (Function.update x i t) hu i

/-- **Equilibria**: the equilibria of the sparse reconstruction network are the minimizers of the
sparse reconstruction problem.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.14 (i). -/
@[blueprint "ctds:thm:neural-sparse:global:equilibria"
  (title := "Equilibria of sparse reconstruction networks are the minimizers")
  (statement := /-- Let $H \in \mathbb{R}^{m \times n}$, $b \in \mathbb{R}^m$, $\lambda > 0$, let
    the problem be
    the LASSO or the nonnegative LASSO (\cref{ctds:eq:neural-sparse-cost:variant}), and let
    $P = I_n + H^\top H$.  The equilibria of the network (\cref{ctds:eq:neural-sparse-flow}) are the
    minimizers
    of the problem (\cref{ctds:eq:neural-sparse-cost}) over $X$
    (\cref{def:neural-sparseVariant-domain}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.14 (i). -/)
  (proof := /-- The activation is $\operatorname{prox}_{\mathcal{R}}$ with $\mathcal{R} = \lambda
    \|\cdot\|_1$,
    plus the indicator of $\mathbb{R}^n_{\ge 0}$ for the nonnegative LASSO, so the network is
    proximal gradient dynamics with $\gamma = 1$
    (\cref{ctds:prop:proximal-gradient-basics:iii:fixed-points}). -/)]
theorem sparseField_eq_zero_iff (V : SparseVariant) {H : Matrix m ι ℝ} {b : m → ℝ} {lam : ℝ}
    (hlam : 0 < lam) (x : ι → ℝ) :
    sparseField V H b lam x = 0 ↔ x ∈ V.domain ∧ IsMinOn (sparseCost H b lam) V.domain x := by
  rw [sparseField_eq_zero_iff_forall V hlam x]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, isMinOn_iff.2 fun y hy => ?_⟩
    rw [sparseCost_eq H b lam x y]
    have h1 : 0 ≤ (H *ᵥ (y - x)) ⬝ᵥ (H *ᵥ (y - x)) :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h2 : (Hᵀ *ᵥ (b - H *ᵥ x)) ⬝ᵥ (y - x) ≤ lam * (∑ i, |y i| - ∑ i, |x i|) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => h y hy i
    linarith
  · rintro ⟨hx, hmin⟩
    refine ⟨hx, fun y hy i => sub_nonneg.1 ?_⟩
    set g := Hᵀ *ᵥ (b - H *ᵥ x)
    refine nonneg_of_forall_mul_add_nonneg
      (a := (y i - x i) ^ 2 * (∑ k, H k i ^ 2) / 2) fun s hs hs1 => ?_
    set p := Function.update x i (x i + s * (y i - x i)) with hp_def
    have hp : p ∈ V.domain := by
      cases V
      · trivial
      · intro j
        rcases eq_or_ne j i with rfl | hj
        · simp only [hp_def, Function.update_self]
          nlinarith [hx j, hy j]
        · simpa [hp_def, hj] using hx j
    have hle := isMinOn_iff.1 hmin p hp
    rw [sparseCost_eq H b lam x p] at hle
    have hpx : p - x = Pi.single i (s * (y i - x i)) := by
      ext j
      rcases eq_or_ne j i with rfl | hj <;> simp [p, *]
    have hsum : ∑ j, |p j| - ∑ j, |x j| = |x i + s * (y i - x i)| - |x i| := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp [hp_def]
      · intro j _ hj; simp [hp_def, hj]
      · simp
    have hHd : (H *ᵥ Pi.single i (s * (y i - x i))) ⬝ᵥ (H *ᵥ Pi.single i (s * (y i - x i))) =
        (s * (y i - x i)) ^ 2 * ∑ k, H k i ^ 2 := by
      have hcol : H *ᵥ Pi.single i (s * (y i - x i)) = fun k => s * (y i - x i) * H k i := by
        ext k; simp only [mulVec, dotProduct_single]; ring
      simp only [hcol, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hgd : g ⬝ᵥ Pi.single i (s * (y i - x i)) = g i * (s * (y i - x i)) :=
      dotProduct_single _ _ _
    have habs : |x i + s * (y i - x i)| ≤ (1 - s) * |x i| + s * |y i| := by
      calc |x i + s * (y i - x i)| = |(1 - s) * x i + s * y i| := by congr 1; ring
      _ ≤ |(1 - s) * x i| + |s * y i| := abs_add_le _ _
      _ = (1 - s) * |x i| + s * |y i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_pos hs]
    rw [hpx, hsum, hHd, hgd] at hle
    have hl : lam * (|x i + s * (y i - x i)| - |x i|) ≤ lam * (s * (|y i| - |x i|)) :=
      mul_le_mul_of_nonneg_left (by linarith) hlam.le
    have hA : 0 ≤ ∑ k, H k i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have : 0 ≤ s * ((y i - x i) ^ 2 * (∑ k, H k i ^ 2) / 2 * s +
        (lam * (|y i| - |x i|) - g i * (y i - x i))) := by nlinarith
    exact (mul_nonneg_iff_of_pos_left hs).1 this

omit [DecidableEq ι] [Fintype ι] in
/-- `I + HᵀH` is positive definite. -/
@[blueprint "lem:neural-sparse-posDef-one-add-transpose-mul-self"
  (title := "The weight matrix is positive definite")
  (latexEnv := "lemma")
  (statement := /-- For $H \in \mathbb{R}^{m \times n}$, $I_n + H^\top H$ is positive definite. -/)
  (proof := /-- $H^\top H$ is positive semidefinite. -/)]
theorem posDef_one_add_transpose_mul_self [DecidableEq ι] (H : Matrix m ι ℝ) :
    (1 + Hᵀ * H).PosDef := by
  have h := posSemidef_conjTranspose_mul_self H
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact PosDef.one.add_posSemidef h

/-- `‖H u‖² ≤ λ_max(HᵀH) ‖u‖²`. -/
@[blueprint "lem:neural-sparse-dotProduct-mulVec-self-le-lambdaMax"
  (title := "The induced two-norm bound")
  (latexEnv := "lemma")
  (statement := /-- $\|H u\|_2^2 \le \lambda_{\max}(H^\top H) \|u\|_2^2$ for every $u$. -/)
  (proof := /-- $H^\top H \preceq \lambda_{\max}(H^\top H) I_n$ (\cref{lem:le-lambdaMax-smul-one}).
    -/)]
theorem dotProduct_mulVec_self_le_lambdaMax (H : Matrix m ι ℝ) (u : ι → ℝ) :
    (H *ᵥ u) ⬝ᵥ (H *ᵥ u) ≤ (Hᵀ * H).lambdaMax * (u ⬝ᵥ u) := by
  have hh : (Hᵀ * H).IsHermitian := by
    have h := (posSemidef_conjTranspose_mul_self H).isHermitian
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have h := (le_lambdaMax_smul_one hh).dotProduct_mulVec_nonneg u
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at h
  rw [← mulVec_mulVec, dotProduct_comm u (Hᵀ *ᵥ _), transpose_mulVec_dotProduct] at h
  linarith

omit [DecidableEq ι] in
/-- The sparse reconstruction problem has a minimizer. -/
@[blueprint "lem:neural-sparse-exists-isMinOn"
  (title := "Existence of a minimizer")
  (latexEnv := "lemma")
  (statement := /-- For $\lambda > 0$, the cost (\cref{ctds:eq:neural-sparse-cost}) has a minimizer
    over $X$ (\cref{def:neural-sparseVariant-domain}). -/)
  (proof := /-- The cost is continuous and at least $\lambda \|x\|_1$, so it can be minimized over
    the compact set $X \cap \{\|x\|_1 \le f(0)/\lambda\}$, and outside this set it exceeds $f(0)$.
    -/)]
theorem exists_isMinOn_sparseCost (V : SparseVariant) (H : Matrix m ι ℝ) (b : m → ℝ) {lam : ℝ}
    (hlam : 0 < lam) : ∃ xs ∈ V.domain, IsMinOn (sparseCost H b lam) V.domain xs := by
  set R := sparseCost H b lam 0 / lam
  set K := V.domain ∩ {x : ι → ℝ | ∑ i, |x i| ≤ R}
  have hcont : Continuous (sparseCost H b lam) := by
    unfold sparseCost
    have : Continuous fun x : ι → ℝ => H *ᵥ x := continuous_const.matrix_mulVec continuous_id
    fun_prop
  have hdom : IsClosed (V.domain : Set (ι → ℝ)) := by
    cases V
    · exact isClosed_univ
    · change IsClosed {x : ι → ℝ | ∀ i, 0 ≤ x i}
      rw [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have hK : IsCompact K := by
    refine (isCompact_closedBall (0 : ι → ℝ) R).of_isClosed_subset
      (hdom.inter (isClosed_le (by fun_prop) continuous_const)) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg]
    · intro i
      rw [Real.norm_eq_abs]
      exact (Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)).trans hx.2
    · exact (Finset.sum_nonneg fun j _ => abs_nonneg (x j)).trans hx.2
  have h0 : (0 : ι → ℝ) ∈ K := by
    refine ⟨?_, ?_⟩
    · cases V
      · exact mem_univ _
      · exact fun _ => le_rfl
    · simp only [mem_ofPred_eq, Pi.zero_apply, abs_zero, Finset.sum_const_zero, R]
      refine div_nonneg ?_ hlam.le
      unfold sparseCost
      positivity
  obtain ⟨xs, hxsK, hxs⟩ := hK.exists_isMinOn ⟨0, h0⟩ hcont.continuousOn
  refine ⟨xs, hxsK.1, fun y hy => ?_⟩
  by_cases hyK : y ∈ K
  · exact hxs hyK
  · have hR : R < ∑ i, |y i| := by
      by_contra h; push Not at h; exact hyK ⟨hy, h⟩
    have h1 : lam * ∑ i, |y i| ≤ sparseCost H b lam y := by
      unfold sparseCost
      have : 0 ≤ (∑ k, (H *ᵥ y - b) k ^ 2) / 2 := by positivity
      linarith
    have h2 : sparseCost H b lam 0 < lam * ∑ i, |y i| := by
      rwa [div_lt_iff₀' hlam] at hR
    exact (hxs h0).trans (h2.trans_le h1).le

/-- **Convergence**: every trajectory of the sparse reconstruction network converges to a
minimizer.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.14 (i). -/
@[blueprint "ctds:thm:neural-sparse:global:convergence"
  (title := "Trajectories of sparse reconstruction networks converge to minimizers")
  (statement := /-- Let $H \in \mathbb{R}^{m \times n}$, $b \in \mathbb{R}^m$, $\lambda > 0$, let
    the problem be
    the LASSO or the nonnegative LASSO (\cref{ctds:eq:neural-sparse-cost:variant}), and let
    $P = I_n + H^\top H$.  Every trajectory of the network on $[0, \infty)$ converges to a
    minimizer.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.14 (i). -/)
  (proof := /-- Nonexpansivity (\cref{ctds:thm:neural-sparse:global:nonexpansive}) in a Euclidean
    norm and
    the convergence theorem for nonexpansive systems (\cref{ctds:thm:convergence:iii:vectorNorm}).
    -/)]
theorem tendsto_minimizer_sparseField (V : SparseVariant) {H : Matrix m ι ℝ} {b : m → ℝ} {lam : ℝ}
    (hlam : 0 < lam) {x : ℝ → ι → ℝ}
    (hx :
        (ContinuousSystem.timeInvariant (fun z _ => sparseField V H b lam z)
          fun _ _ => ()).IsTrajectoryOn (fun _ => ()) x (Ici 0)) :
    ∃ xs ∈ V.domain, IsMinOn (sparseCost H b lam) V.domain xs ∧
      Filter.Tendsto x Filter.atTop (nhds xs) := by
  have hP := posDef_one_add_transpose_mul_self H
  set L := (Hᵀ * H).lambdaMax
  have hL : 0 ≤ L := by
    refine lambdaMax_nonneg ?_
    have h := posSemidef_conjTranspose_mul_self H
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  set α : ℝ := (1 + L) / 2
  have hα : 0 < α := by positivity
  set N := VectorNorm.weightedEuclidean hP
  let T : WithVectorNorm N → WithVectorNorm N :=
    fun z => WithVectorNorm.of N (z.vec + α⁻¹ • sparseField V H b lam z.vec)
  -- `T` is nonexpansive
  have hT : LipschitzWith 1 T := by
    refine LipschitzWith.of_dist_le_mul fun z z' => ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, WithVectorNorm.norm_def,
      WithVectorNorm.norm_def]
    simp only [WithVectorNorm.vec_sub, T]
    set v := z.vec - z'.vec
    set u := sparseField V H b lam z.vec - sparseField V H b lam z'.vec
    have he : z.vec + α⁻¹ • sparseField V H b lam z.vec -
        (z'.vec + α⁻¹ • sparseField V H b lam z'.vec) = v + α⁻¹ • u := by
      simp only [v, u, smul_sub]; abel
    rw [he]
    refine (sq_le_sq₀ (apply_nonneg _ _) (apply_nonneg _ _)).1 ?_
    rw [VectorNorm.weightedEuclidean_sq, VectorNorm.weightedEuclidean_sq]
    have h1 : u ⬝ᵥ ((1 + Hᵀ * H) *ᵥ v) ≤ -((H *ᵥ v) ⬝ᵥ (H *ᵥ v)) - u ⬝ᵥ u :=
      sparseField_sub_dotProduct_le V H b hlam.le z.vec z'.vec
    have h2 := dotProduct_mulVec_self_le_lambdaMax H u
    have hPs : (1 + Hᵀ * H)ᵀ = 1 + Hᵀ * H := by
      rw [transpose_add, transpose_one, transpose_mul, transpose_transpose]
    have huu : u ⬝ᵥ ((1 + Hᵀ * H) *ᵥ u) = u ⬝ᵥ u + (H *ᵥ u) ⬝ᵥ (H *ᵥ u) := by
      rw [add_mulVec, one_mulVec, dotProduct_add, ← mulVec_mulVec, dotProduct_comm u (Hᵀ *ᵥ _),
        transpose_mulVec_dotProduct]
    have hvu : u ⬝ᵥ ((1 + Hᵀ * H) *ᵥ v) = v ⬝ᵥ ((1 + Hᵀ * H) *ᵥ u) :=
      IsSymm.dotProduct_mulVec_comm hPs (x := u) (y := v)
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    rw [← hvu, huu]
    have hu0 := dotProduct_self_nonneg u
    have hv0 := dotProduct_self_nonneg (H *ᵥ v)
    have hαi : α⁻¹ * α⁻¹ * (1 + L) = 2 * α⁻¹ := by
      field_simp; ring
    nlinarith [inv_pos.2 hα]
  -- fixed points of `T` are the minimizers
  have hfix : ∀ z : WithVectorNorm N, z ∈ Function.fixedPoints T ↔
      z.vec ∈ V.domain ∧ IsMinOn (sparseCost H b lam) V.domain z.vec := by
    intro z
    rw [Function.mem_fixedPoints, Function.IsFixedPt, ← sparseField_eq_zero_iff V hlam]
    constructor
    · intro h
      have h' := congrArg WithVectorNorm.vec h
      simp only [T, add_eq_left, smul_eq_zero, inv_eq_zero, hα.ne', false_or] at h'
      exact h'
    · intro h
      refine WithVectorNorm.ext ?_
      simp only [T, h, smul_zero, add_zero]
  obtain ⟨xs, hxs, hmin⟩ := exists_isMinOn_sparseCost V H b hlam
  have hE : (Function.fixedPoints T).Nonempty :=
    ⟨WithVectorNorm.of N xs, (hfix _).2 ⟨hxs, hmin⟩⟩
  -- rescale time by `α⁻¹` and read the trajectory in the weighted space
  have hv : ∀ t,
      (ContinuousSystem.timeInvariant (fun y _ => α⁻¹ • sparseField V H b lam y)
        fun _ _ => ()).vectorField (fun _ => ()) t =
      α⁻¹ •
          (ContinuousSystem.timeInvariant (fun z _ => sparseField V H b lam z)
            fun _ _ => ()).vectorField (fun _ => ()) (α⁻¹ * t) := fun t => by
    funext y; rfl
  have hy1 := hx.comp_mul_of_vectorField_eq (inv_pos.2 hα) hv
  have hy2 :
      (ContinuousSystem.timeInvariant (fun y _ => α⁻¹ • sparseField V H b lam y)
        fun _ _ => ()).IsTrajectoryOn (fun _ => ())
      (fun t => x (α⁻¹ * t)) (Ici 0) :=
    hy1.mono fun t ht => mul_nonneg (inv_nonneg.2 hα.le) ht
  have hy3 : (ContinuousSystem.fixedPointFlow T).IsTrajectoryOn (fun _ => ())
      (fun t => WithVectorNorm.of N (x (α⁻¹ * t))) (Ici 0) := by
    refine (ContinuousSystem.isTrajectoryOn_withVectorNorm_iff
      (s₀ := ContinuousSystem.timeInvariant (fun y _ => α⁻¹ • sparseField V H b lam y)
          fun _ _ => ()) fun t z v => ?_).2 hy2
    simp [ContinuousSystem.fixedPointFlow, ContinuousSystem.timeInvariant, T]
  obtain ⟨zinf, hzinf, hlim⟩ := hy3.exists_mem_fixedPoints_tendsto hT hE
  obtain ⟨hzd, hzm⟩ := (hfix zinf).1 hzinf
  refine ⟨zinf.vec, hzd, hzm, ?_⟩
  have hc : Continuous fun z : WithVectorNorm N => z.vec :=
    (WithVectorNorm.continuousLinearEquiv N).symm.continuous
  have h := (hc.tendsto zinf).comp (hlim.comp (Filter.tendsto_id.const_mul_atTop hα))
  refine h.congr fun t => ?_
  simp [inv_mul_cancel_left₀ hα.ne']

/-! ### The equicorrelation set, the rate and the radius -/

omit [DecidableEq ι] in
/-- Any two minimizers `x`, `y` satisfy `H x = H y`. -/
@[blueprint "lem:neural-sparse-mulVec-eq-of-isMinOn"
  (title := "All minimizers have the same fitted values")
  (latexEnv := "lemma")
  (statement := /-- For $\lambda > 0$, any two minimizers $x, y$ of the cost over $X$ satisfy $H x =
    H y$. -/)
  (proof := /-- The midpoint is feasible; by convexity of $\lambda\|\cdot\|_1$ and strict convexity
    of the quadratic term in $H x$, its cost is below the common minimum unless $H x = H y$. -/)]
theorem mulVec_eq_of_isMinOn (V : SparseVariant) {H : Matrix m ι ℝ} {b : m → ℝ} {lam : ℝ}
    (hlam : 0 < lam) {x y : ι → ℝ} (hx : x ∈ V.domain)
    (hxm : IsMinOn (sparseCost H b lam) V.domain x) (hy : y ∈ V.domain)
    (hym : IsMinOn (sparseCost H b lam) V.domain y) : H *ᵥ x = H *ᵥ y := by
  set z : ι → ℝ := (1 / 2 : ℝ) • (x + y) with hz_def
  have hz : z ∈ V.domain := by
    cases V
    · trivial
    · intro i
      have := hx i; have := hy i
      simp only [hz_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; positivity
  have hzx : z - x = (1 / 2 : ℝ) • (y - x) := by
    ext i; simp only [hz_def, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  have h1 := isMinOn_iff.1 hxm z hz
  have h2 := isMinOn_iff.1 hym x hx
  have ey := sparseCost_eq H b lam x y
  have ez := sparseCost_eq H b lam x z
  rw [hzx, mulVec_smul, smul_dotProduct, dotProduct_smul, dotProduct_smul] at ez
  have habs : ∑ i, |z i| ≤ (∑ i, |x i| + ∑ i, |y i|) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    have := abs_add_le (x i) (y i)
    simp only [hz_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul, abs_mul]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  have hQ : (H *ᵥ (y - x)) ⬝ᵥ (H *ᵥ (y - x)) ≤ 0 := by
    simp only [smul_eq_mul] at ez
    nlinarith [mul_le_mul_of_nonneg_left habs hlam.le]
  have hw : H *ᵥ (y - x) = 0 := by
    ext k
    have h0 := le_antisymm hQ (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).1 h0 k
      (Finset.mem_univ _)
    simpa using this
  rw [mulVec_sub, sub_eq_zero] at hw
  exact hw.symm

omit [DecidableEq ι] in
/-- The correlation vector `s`, hence the equicorrelation set, is the same at every minimizer.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.14. -/
@[blueprint "ctds:thm:neural-sparse:correlation:unique"
  (title := "The correlations are the same at every minimizer")
  (statement := /-- In the setting of \cref{ctds:thm:neural-sparse:global:equilibria}, the vector
    $s$
    (\cref{ctds:thm:neural-sparse:correlation}) is the same at every minimizer, and so is the
    equicorrelation set (\cref{ctds:thm:neural-sparse:equicorrelation}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.14. -/)
  (proof := /-- The fitted values $H x$ are the same at all minimizers, by strict convexity of
    $\frac12 \|\cdot - b\|_2^2$ and convexity of the problem. -/)]
theorem correlation_eq_of_isMinOn (V : SparseVariant) {H : Matrix m ι ℝ} {b : m → ℝ} {lam : ℝ}
    (hlam : 0 < lam) {x y : ι → ℝ} (hx : x ∈ V.domain)
    (hxm : IsMinOn (sparseCost H b lam) V.domain x) (hy : y ∈ V.domain)
    (hym : IsMinOn (sparseCost H b lam) V.domain y) :
    V.correlation H b x = V.correlation H b y := by
  have h := mulVec_eq_of_isMinOn V hlam hx hxm hy hym
  cases V <;> simp [SparseVariant.correlation, h]

/-- `P (P⁻¹ y) = y` for positive definite `P`. -/
@[blueprint "lem:neural-sparse-mulVec-inv-mulVec"
  (title := "A positive definite matrix times its inverse")
  (latexEnv := "lemma")
  (statement := /-- For positive definite $P$, $P (P^{-1} y) = y$. -/)
  (proof := /-- $P$ is invertible. -/)]
theorem mulVec_inv_mulVec {P : Matrix ι ι ℝ} (hP : P.PosDef) (y : ι → ℝ) :
    P *ᵥ (P⁻¹ *ᵥ y) = y := by
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det P).1 hP.isUnit), one_mulVec]

/-- With `w = (I + HᵀH)⁻¹ y`, `‖y‖² = yᵀ w + ‖H w‖² + ‖HᵀH w‖²`. -/
@[blueprint "lem:neural-sparse-dotProduct-self-eq-inv"
  (title := "A splitting of the squared norm")
  (latexEnv := "lemma")
  (statement := /-- For $y \in \mathbb{R}^n$ and $w = (I_n + H^\top H)^{-1} y$, $\|y\|_2^2 = y^\top
    w + \|H w\|_2^2 + \|H^\top H w\|_2^2$. -/)
  (proof := /-- Substitute $y = w + H^\top H w$ and expand. -/)]
theorem dotProduct_self_eq_inv (H : Matrix m ι ℝ) (y : ι → ℝ) :
    y ⬝ᵥ y = y ⬝ᵥ ((1 + Hᵀ * H)⁻¹ *ᵥ y) +
      (H *ᵥ ((1 + Hᵀ * H)⁻¹ *ᵥ y)) ⬝ᵥ (H *ᵥ ((1 + Hᵀ * H)⁻¹ *ᵥ y)) +
      ((Hᵀ * H) *ᵥ ((1 + Hᵀ * H)⁻¹ *ᵥ y)) ⬝ᵥ ((Hᵀ * H) *ᵥ ((1 + Hᵀ * H)⁻¹ *ᵥ y)) := by
  have hP : (1 + Hᵀ * H).PosDef := by
    have h := posSemidef_conjTranspose_mul_self H
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact PosDef.one.add_posSemidef h
  set w := (1 + Hᵀ * H)⁻¹ *ᵥ y
  have hy : y = w + (Hᵀ * H) *ᵥ w := by
    rw [← mulVec_inv_mulVec hP y, add_mulVec, one_mulVec]
  have hg : ((Hᵀ * H) *ᵥ w) ⬝ᵥ w = (H *ᵥ w) ⬝ᵥ (H *ᵥ w) := by
    rw [← mulVec_mulVec, transpose_mulVec_dotProduct]
  conv_lhs => rw [hy]
  conv_rhs => rw [show y ⬝ᵥ w = (w + (Hᵀ * H) *ᵥ w) ⬝ᵥ w by rw [← hy]]
  simp only [add_dotProduct, dotProduct_add, hg, dotProduct_comm w ((Hᵀ * H) *ᵥ w)]
  ring

omit [DecidableEq ι] in
/-- The quadratic form of a principal submatrix is the quadratic form of the extension by zero. -/
@[blueprint "lem:neural-sparse-submatrix-dotProduct-mulVec"
  (title := "Quadratic forms of principal submatrices")
  (latexEnv := "lemma")
  (statement := /-- For $Q \in \mathbb{R}^{n \times n}$, a set $E$ of indices and $v \in
    \mathbb{R}^n$, $v_E^\top Q_{EE} v_E = \tilde v^\top Q \tilde v$, where $\tilde v$ agrees with
    $v$ on $E$ and vanishes off $E$. -/)
  (proof := /-- Rewrite the sums over $E$ as sums over all indices of terms vanishing off $E$. -/)]
theorem submatrix_dotProduct_mulVec (Q : Matrix ι ι ℝ) (E : Set ι) [DecidablePred (· ∈ E)]
    (v : ι → ℝ) :
    (fun a : E => v a.1) ⬝ᵥ (Q.submatrix (Subtype.val : E → ι) Subtype.val *ᵥ
      fun a : E => v a.1) =
      (fun i => if i ∈ E then v i else 0) ⬝ᵥ (Q *ᵥ fun i => if i ∈ E then v i else 0) := by
  have key : ∀ f : ι → ℝ, ∑ a : E, f a.1 = ∑ i, if i ∈ E then f i else 0 := by
    intro f
    rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ E)) (by simp), Finset.sum_filter]
  simp only [dotProduct, mulVec, submatrix_apply]
  rw [key fun i => v i * ∑ a : E, Q i a.1 * v a.1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [key fun j => Q i j * v j]
  split_ifs <;> simp [mul_ite]

omit [Fintype ι] [DecidableEq ι] in
/-- Every vector indexed by `E` is the restriction of a vector vanishing off `E`. -/
@[blueprint "lem:neural-sparse-exists-extension-of-subtype"
  (title := "Extension by zero of a vector on a subset")
  (latexEnv := "lemma")
  (statement := /-- For $z \in \mathbb{R}^E$ there is $v \in \mathbb{R}^n$ with $v_E = z$ and $v_i =
    0$ for $i \notin E$. -/)
  (proof := /-- Extend $z$ by zero. -/)]
theorem exists_extension_of_subtype {E : Set ι} [DecidablePred (· ∈ E)] (z : E → ℝ) :
    ∃ v : ι → ℝ, (fun a : E => v a.1) = z ∧ (fun i => if i ∈ E then v i else 0) = v := by
  refine ⟨fun i => if h : i ∈ E then z ⟨i, h⟩ else 0, ?_, ?_⟩
  · funext a; simp [a.2]
  · funext i; split_ifs with h <;> simp [h]

/-- `c ∈ [0, 1]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (10.21a). -/
@[blueprint "ctds:eq:neural-sparse-rate:range"
  (title := "The local rate lies in the unit interval")
  (latexEnv := "lemma")
  (statement := /-- The rate of \cref{ctds:eq:neural-sparse-rate} satisfies $c \in [0, 1]$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(10.21a). -/)
  (proof := /-- $0 \prec P^{-1} \preceq I_n$, so the eigenvalues of its principal submatrices lie in
    $(0, 1]$. -/)]
theorem sparseRate_mem_Icc (H : Matrix m ι ℝ) (E : Set ι) [DecidablePred (· ∈ E)] :
    sparseRate H E ∈ Icc (0 : ℝ) 1 := by
  have hP : (1 + Hᵀ * H).PosDef := by
    have h := posSemidef_conjTranspose_mul_self H
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact PosDef.one.add_posSemidef h
  set M := ((1 + Hᵀ * H)⁻¹).submatrix (Subtype.val : E → ι) (Subtype.val : E → ι)
  have hL0 : 0 ≤ M.lambdaMax := lambdaMax_nonneg (hP.inv.posSemidef.submatrix _)
  have hL1 : M.lambdaMax ≤ 1 := by
    refine Real.sSup_le (fun μ hμ => ?_) zero_le_one
    obtain ⟨z, hz, hMz⟩ := (mem_spectrum_iff_exists_eigenpair M μ).1 hμ
    obtain ⟨v, hv1, hv2⟩ := exists_extension_of_subtype z
    have h1 := submatrix_dotProduct_mulVec ((1 + Hᵀ * H)⁻¹) E v
    rw [hv1, hv2, hMz, dotProduct_smul, smul_eq_mul] at h1
    have h2 := submatrix_dotProduct_mulVec 1 E v
    rw [submatrix_one _ Subtype.val_injective, one_mulVec, one_mulVec, hv1, hv2] at h2
    have h3 := dotProduct_self_eq_inv H v
    have h4 := dotProduct_self_nonneg (H *ᵥ ((1 + Hᵀ * H)⁻¹ *ᵥ v))
    have h5 := dotProduct_self_nonneg ((Hᵀ * H) *ᵥ ((1 + Hᵀ * H)⁻¹ *ᵥ v))
    have hpos : 0 < z ⬝ᵥ z :=
      lt_of_le_of_ne (dotProduct_self_nonneg z) fun h => hz (dotProduct_self_eq_zero.1 h.symm)
    nlinarith
  exact ⟨by simp only [sparseRate]; linarith, by simp only [sparseRate]; linarith⟩

/-- At a minimizer, `(Hᵀ(b - Hx))ᵢ (t - xᵢ) ≤ λ (|t| - |xᵢ|)` for feasible one-coordinate moves. -/
@[blueprint "lem:neural-sparse-kkt-of-isMinOn"
  (title := "Componentwise optimality at a minimizer")
  (latexEnv := "lemma")
  (statement := /-- At a minimizer $x$ over $X$, for every $i$ and every $t$ such that the vector
    obtained from $x$ by replacing $x_i$ with $t$ lies in $X$, $(H^\top (b - H x))_i (t - x_i) \le
    \lambda (|t| - |x_i|)$. -/)
  (proof := /-- Compare the cost at $x$ with the cost at $x + s (t - x_i) e_i$ for $s \in (0, 1]$
    using \cref{lem:neural-sparse-sparseCost-eq}, and let $s \to 0$
    (\cref{lem:neural-sparse-nonneg-of-forall-mul-add-nonneg}). -/)]
theorem kkt_of_isMinOn (V : SparseVariant) {H : Matrix m ι ℝ} {b : m → ℝ} {lam : ℝ}
    (hlam : 0 < lam) {x : ι → ℝ} (hx : x ∈ V.domain)
    (hxm : IsMinOn (sparseCost H b lam) V.domain x) (i : ι) {t : ℝ}
    (ht : Function.update x i t ∈ V.domain) :
    (Hᵀ *ᵥ (b - H *ᵥ x)) i * (t - x i) ≤ lam * (|t| - |x i|) := by
  obtain ⟨-, h⟩ := (sparseField_eq_zero_iff_forall V hlam x).1
    ((sparseField_eq_zero_iff V hlam x).2 ⟨hx, hxm⟩)
  simpa using h _ ht i

omit [Fintype ι] in
/-- Replacing one coordinate of a feasible point by a nonnegative number keeps it feasible. -/
@[blueprint "lem:neural-sparse-update-mem-domain"
  (title := "Nonnegative coordinate moves stay feasible")
  (latexEnv := "lemma")
  (statement := /-- If $x \in X$ (\cref{def:neural-sparseVariant-domain}) and $t \ge 0$, then
    replacing $x_i$ by $t$ gives a point of $X$. -/)
  (proof := /-- Immediate for both variants. -/)]
theorem update_mem_domain (V : SparseVariant) {x : ι → ℝ} (hx : x ∈ V.domain) (i : ι) {t : ℝ}
    (ht : 0 ≤ t) : Function.update x i t ∈ V.domain := by
  cases V
  · trivial
  · intro j
    rcases eq_or_ne j i with rfl | hj
    · simpa using ht
    · simpa [hj] using hx j

omit [DecidableEq ι] in
/-- At a minimizer every correlation is at most `λ`. -/
@[blueprint "lem:neural-sparse-correlation-le-of-isMinOn"
  (title := "Correlations are at most the regularization weight")
  (latexEnv := "lemma")
  (statement := /-- At a minimizer $x$ over $X$, $s_i \le \lambda$ for every $i$
    (\cref{ctds:thm:neural-sparse:correlation}). -/)
  (proof := /-- \cref{lem:neural-sparse-kkt-of-isMinOn} with $t = x_i \pm 1$ or $t = x_i + 1$. -/)]
theorem correlation_le_of_isMinOn (V : SparseVariant) {H : Matrix m ι ℝ} {b : m → ℝ} {lam : ℝ}
    (hlam : 0 < lam) {x : ι → ℝ} (hx : x ∈ V.domain)
    (hxm : IsMinOn (sparseCost H b lam) V.domain x) (i : ι) :
    V.correlation H b x i ≤ lam := by
  classical
  have h1 := kkt_of_isMinOn V hlam hx hxm i (t := x i + 1)
  have h2 := kkt_of_isMinOn V hlam hx hxm i (t := x i - 1)
  have a1 := abs_add_le (x i) 1
  have a2 := abs_sub (x i) 1
  cases V
  · have h1 := h1 trivial
    have h2 := h2 trivial
    simp only [abs_one] at a1 a2
    simp only [SparseVariant.correlation]
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  · have hxi : 0 ≤ x i := hx i
    have h1 := h1 (update_mem_domain .nonnegLasso hx i (by linarith))
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hxi] at h1
    simp only [SparseVariant.correlation]
    nlinarith

/-- At a minimizer, the radius `r` is positive (possibly `+∞`).

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (10.21b). -/
@[blueprint "ctds:eq:neural-sparse-radius:pos"
  (title := "The radius is positive")
  (latexEnv := "lemma")
  (statement := /-- At a minimizer, the radius of \cref{ctds:eq:neural-sparse-radius} satisfies $r
    \in (0, +\infty]$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(10.21b). -/)
  (proof := /-- Optimality gives $s_i \le \lambda$ for every $i$, with $s_i < \lambda$ off $E$. -/)]
theorem sparseRadius_pos (V : SparseVariant) {H : Matrix m ι ℝ} {b : m → ℝ} {lam : ℝ}
    (hlam : 0 < lam) {xs : ι → ℝ} (hxs : xs ∈ V.domain)
    (hmin : IsMinOn (sparseCost H b lam) V.domain xs) :
    0 < sparseRadius V H b lam xs := by
  have hPi := (posDef_one_add_transpose_mul_self H).inv
  set f : ι → EReal := fun i => ⨅ (_ : i ∉ equicorrelationSet V H b lam xs)
    (_ : (1 - Hᵀ * H) *ᵥ Pi.single i 1 ⬝ᵥ
      ((1 + Hᵀ * H)⁻¹ *ᵥ ((1 - Hᵀ * H) *ᵥ Pi.single i 1)) ≠ 0),
    (((lam - V.correlation H b xs i) /
      √((1 - Hᵀ * H) *ᵥ Pi.single i 1 ⬝ᵥ
        ((1 + Hᵀ * H)⁻¹ *ᵥ ((1 - Hᵀ * H) *ᵥ Pi.single i 1))) : ℝ) : EReal) with hf
  have hpos : ∀ i, 0 < f i := by
    intro i
    simp only [hf]
    by_cases h1 : i ∉ equicorrelationSet V H b lam xs
    · by_cases h2 : (1 - Hᵀ * H) *ᵥ Pi.single i 1 ⬝ᵥ
          ((1 + Hᵀ * H)⁻¹ *ᵥ ((1 - Hᵀ * H) *ᵥ Pi.single i 1)) ≠ 0
      · rw [iInf_pos h1, iInf_pos h2, EReal.coe_pos]
        have hs : V.correlation H b xs i < lam :=
          lt_of_le_of_ne (correlation_le_of_isMinOn V hlam hxs hmin i) h1
        have hq := hPi.posSemidef.dotProduct_mulVec_nonneg ((1 - Hᵀ * H) *ᵥ Pi.single i 1)
        simp only [star_trivial] at hq
        exact div_pos (by linarith) (Real.sqrt_pos.2 (lt_of_le_of_ne hq (Ne.symm h2)))
      · rw [iInf_pos h1, iInf_neg h2]; exact EReal.zero_lt_top
    · rw [iInf_neg h1]; exact EReal.zero_lt_top
  change 0 < ⨅ i, f i
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [iInf_of_empty]; exact EReal.zero_lt_top
  · obtain ⟨i, hi⟩ := (Set.range_nonempty f).csInf_mem (Set.finite_range f)
    rw [iInf, ← hi]
    exact hpos i

/-! ### Local contraction -/

omit [DecidableEq ι] [Fintype m] in
/-- If the columns indexed by `E` are independent and `v` is supported in `E` with `H v = 0`, then
`v_E = 0`. -/
@[blueprint "lem:neural-sparse-mulVec-eq-zero-of-linearIndependent"
  (title := "Injectivity on vectors supported in a set")
  (latexEnv := "lemma")
  (statement := /-- If the columns of $H$ indexed by $E$ are linearly independent, $v$ vanishes off
    $E$ and $H v = 0$, then $v_E = 0$. -/)
  (proof := /-- $H v = \sum_{i \in E} v_i H_{:,i}$. -/)]
theorem mulVec_eq_zero_of_linearIndependent {H : Matrix m ι ℝ} {E : Set ι}
    [DecidablePred (· ∈ E)] (hrank : LinearIndependent ℝ (fun i : E => Hᵀ i.1)) {z : E → ℝ}
    {v : ι → ℝ} (hv1 : (fun a : E => v a.1) = z) (hv2 : (fun i => if i ∈ E then v i else 0) = v)
    (hHv : H *ᵥ v = 0) : z = 0 := by
  rw [Fintype.linearIndependent_iff] at hrank
  funext a
  refine hrank z ?_ a
  funext k
  have hk := congrFun hHv k
  simp only [mulVec, dotProduct, Pi.zero_apply] at hk
  have hsum : (∑ c, z c • Hᵀ c.1) k = ∑ c : E, z c * H k c.1 := by
    rw [Finset.sum_apply]; simp
  rw [hsum, Pi.zero_apply, ← hv1, ← Finset.sum_subtype (Finset.univ.filter (· ∈ E)) (by simp)
    (fun i => v i * H k i), Finset.sum_filter]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hk
  have : (if i ∈ E then v i else 0) = v i := congrFun hv2 i
  split_ifs at this ⊢ with h
  · ring
  · rw [← this]; ring

/-- If the columns of `H` indexed by `E` are linearly independent, the rate is positive. -/
@[blueprint "lem:neural-sparse-sparseRate-pos-of-linearIndependent"
  (title := "Positivity of the rate for independent columns")
  (latexEnv := "lemma")
  (statement := /-- If the columns of $H$ indexed by $E$ are linearly independent, then $c = 1 -
    \lambda_{\max}((P^{-1})_{EE}) > 0$ (\cref{ctds:eq:neural-sparse-rate}). -/)
  (proof := /-- For an eigenvector $z$ of $(P^{-1})_{EE}$ of the largest eigenvalue, extended by
    zero to $v$, \cref{lem:neural-sparse-dotProduct-self-eq-inv} gives $(1 - \lambda_{\max}) \|z\|^2
    = \|H w\|^2 + \|H^\top H w\|^2$ with $w = P^{-1} v$, and $H w = 0$ would force $v = w$ and $H v
    = 0$, so $z = 0$ (\cref{lem:neural-sparse-mulVec-eq-zero-of-linearIndependent}). -/)]
theorem sparseRate_pos_of_linearIndependent {H : Matrix m ι ℝ} {E : Set ι}
    [DecidablePred (· ∈ E)] (hrank : LinearIndependent ℝ (fun i : E => Hᵀ i.1)) :
    0 < sparseRate H E := by
  have hP : (1 + Hᵀ * H).PosDef := by
    have h := posSemidef_conjTranspose_mul_self H
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact PosDef.one.add_posSemidef h
  set M := ((1 + Hᵀ * H)⁻¹).submatrix (Subtype.val : E → ι) (Subtype.val : E → ι)
  simp only [sparseRate, sub_pos]
  rcases (spectrum ℝ M).eq_empty_or_nonempty with he | hne
  · rw [lambdaMax, he, Real.sSup_empty]; exact one_pos
  have hmem : M.lambdaMax ∈ spectrum ℝ M := hne.csSup_mem M.finite_real_spectrum
  obtain ⟨z, hz, hMz⟩ := (mem_spectrum_iff_exists_eigenpair M _).1 hmem
  obtain ⟨v, hv1, hv2⟩ := exists_extension_of_subtype z
  have h1 := submatrix_dotProduct_mulVec ((1 + Hᵀ * H)⁻¹) E v
  rw [hv1, hv2, hMz, dotProduct_smul, smul_eq_mul] at h1
  have h2 := submatrix_dotProduct_mulVec 1 E v
  rw [submatrix_one _ Subtype.val_injective, one_mulVec, one_mulVec, hv1, hv2] at h2
  have h3 := dotProduct_self_eq_inv H v
  set w := (1 + Hᵀ * H)⁻¹ *ᵥ v
  have h4 := dotProduct_self_nonneg (H *ᵥ w)
  have h5 := dotProduct_self_nonneg ((Hᵀ * H) *ᵥ w)
  have hpos : 0 < z ⬝ᵥ z :=
    lt_of_le_of_ne (dotProduct_self_nonneg z) fun h => hz (dotProduct_self_eq_zero.1 h.symm)
  have hA : 0 < (H *ᵥ w) ⬝ᵥ (H *ᵥ w) := by
    refine lt_of_le_of_ne h4 fun h0 => hz ?_
    have hw : H *ᵥ w = 0 := dotProduct_self_eq_zero.1 h0.symm
    have hvw : v = w := by
      have := mulVec_inv_mulVec hP v
      rw [add_mulVec, one_mulVec, ← mulVec_mulVec, hw, mulVec_zero, add_zero] at this
      exact this.symm
    exact mulVec_eq_zero_of_linearIndependent hrank hv1 hv2 (hvw ▸ hw)
  nlinarith

/-- Under the rank assumption, `c > 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.14 (ii). -/
@[blueprint "ctds:thm:neural-sparse:rate:pos"
  (title := "The local rate is positive")
  (statement := /-- If the columns of $H$ indexed by $E$ are linearly independent, then $c > 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.14 (ii). -/)
  (proof := /-- By \cref{ctds:rem:neural-sparse-rank:formula},
    $c = \lambda_{\min}(H_E^\top (I_m + H H^\top)^{-1} H_E) > 0$ when $H_E$ has full column rank.
    -/)]
theorem sparseRate_pos (V : SparseVariant) {H : Matrix m ι ℝ} {b : m → ℝ} {lam : ℝ}
    {xs : ι → ℝ} [DecidablePred (· ∈ equicorrelationSet V H b lam xs)]
    (hrank : LinearIndependent ℝ (fun i : equicorrelationSet V H b lam xs => Hᵀ i.1)) :
    0 < (sparseRate H (equicorrelationSet V H b lam xs)) := by
  exact sparseRate_pos_of_linearIndependent hrank

omit [DecidableEq ι] in
/-- At a minimizer, `sᵢ = λ` wherever `xᵢ ≠ 0`. -/
@[blueprint "lem:neural-sparse-correlation-eq-of-ne-zero"
  (title := "Correlations on the support equal the regularization weight")
  (latexEnv := "lemma")
  (statement := /-- At a minimizer $x$ over $X$, $s_i = \lambda$ for every $i$ with $x_i \ne 0$. -/)
  (proof := /-- \cref{lem:neural-sparse-kkt-of-isMinOn} with $t = 0$ and $t = 2 x_i$. -/)]
theorem correlation_eq_of_ne_zero (V : SparseVariant) {H : Matrix m ι ℝ} {b : m → ℝ} {lam : ℝ}
    (hlam : 0 < lam) {x : ι → ℝ} (hx : x ∈ V.domain)
    (hxm : IsMinOn (sparseCost H b lam) V.domain x) {i : ι} (hi : x i ≠ 0) :
    V.correlation H b x i = lam := by
  classical
  have hle := correlation_le_of_isMinOn V hlam hx hxm i
  have h1 := kkt_of_isMinOn V hlam hx hxm i (t := 0)
  have h2 := kkt_of_isMinOn V hlam hx hxm i (t := 2 * x i)
  rw [abs_zero] at h1
  rw [abs_mul, abs_two] at h2
  cases V
  · have h1 := h1 trivial
    have h2 := h2 trivial
    simp only [SparseVariant.correlation] at hle ⊢
    have hpos : 0 < |x i| := abs_pos.2 hi
    have h3 : (Hᵀ *ᵥ (b - H *ᵥ x)) i * x i ≤ |(Hᵀ *ᵥ (b - H *ᵥ x)) i| * |x i| := by
      rw [← abs_mul]; exact le_abs_self _
    refine le_antisymm hle ?_
    nlinarith
  · have hxi : 0 < x i := lt_of_le_of_ne (hx i) (Ne.symm hi)
    have h1 := h1 (update_mem_domain .nonnegLasso hx i le_rfl)
    have h2 := h2 (update_mem_domain .nonnegLasso hx i (by linarith))
    rw [abs_of_pos hxi] at h1 h2
    simp only [SparseVariant.correlation] at hle ⊢
    nlinarith

omit [DecidableEq ι] in
/-- Under the rank assumption, the minimizer is unique.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.14 (ii). -/
@[blueprint "ctds:thm:neural-sparse:rate:unique"
  (title := "Unique minimizer of the sparse reconstruction problem")
  (statement := /-- Under the rank assumption of \cref{ctds:thm:neural-sparse:rate:pos}, $x^\star$
    is the unique
    minimizer.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.14 (ii). -/)
  (proof := /-- Every minimizer is supported in $E$ and has the same fitted values $H x$; $H_E$ is
    injective. -/)]
theorem eq_of_isMinOn_sparseCost (V : SparseVariant) {H : Matrix m ι ℝ} {b : m → ℝ} {lam : ℝ}
    (hlam : 0 < lam) {xs : ι → ℝ} (hxs : xs ∈ V.domain)
    (hmin : IsMinOn (sparseCost H b lam) V.domain xs)
    (hrank : LinearIndependent ℝ (fun i : equicorrelationSet V H b lam xs => Hᵀ i.1)) {y : ι → ℝ}
    (hy : y ∈ V.domain)
    (hym : IsMinOn (sparseCost H b lam) V.domain y) : y = xs := by
  classical
  have hH := mulVec_eq_of_isMinOn V hlam hy hym hxs hmin
  have hc := correlation_eq_of_isMinOn V hlam hy hym hxs hmin
  set E := equicorrelationSet V H b lam xs
  have hoff : ∀ i, i ∉ E → y i - xs i = 0 := by
    intro i hi
    have h1 : y i = 0 := by
      by_contra h
      exact hi ((congrFun hc i).symm.trans (correlation_eq_of_ne_zero V hlam hy hym h))
    have h2 : xs i = 0 := by
      by_contra h
      exact hi (correlation_eq_of_ne_zero V hlam hxs hmin h)
    rw [h1, h2, sub_zero]
  rw [linearIndependent_iff'] at hrank
  have hE := hrank Finset.univ (fun a => y a.1 - xs a.1) (by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, transpose_apply, smul_eq_mul, Pi.zero_apply]
    rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ E)) (by simp)
      (fun i => (y i - xs i) * H k i)]
    rw [Finset.sum_filter_of_ne (fun i _ h => by
      by_contra hi; exact h (by rw [hoff i hi, zero_mul]))]
    have := congrFun hH k
    simp only [mulVec, dotProduct] at this
    rw [← sub_eq_zero.2 this, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring)
  ext i
  by_cases hi : i ∈ E
  · exact sub_eq_zero.1 (hE ⟨i, hi⟩ (Finset.mem_univ _))
  · exact sub_eq_zero.1 (hoff i hi)

/-- `soft_λ(z) = 0` for `|z| ≤ λ`. -/
@[blueprint "lem:neural-sparse-softThreshold-eq-zero"
  (title := "Soft thresholding vanishes on the dead zone")
  (latexEnv := "lemma")
  (statement := /-- If $|z| \le \lambda$, then $\operatorname{soft}_\lambda(z) = 0$. -/)
  (proof := /-- $\max\{|z| - \lambda, 0\} = 0$. -/)]
theorem softThreshold_eq_zero_of_abs_le {lam z : ℝ} (h : |z| ≤ lam) : softThreshold lam z = 0 := by
  rw [softThreshold_eq_max_add_min ((abs_nonneg z).trans h)]
  rw [abs_le] at h
  rw [max_eq_right (by linarith), min_eq_right (by linarith)]; simp

/-- `relu(z - λ) = 0` for `z ≤ λ`. -/
@[blueprint "lem:neural-sparse-shiftedReLU-eq-zero"
  (title := "The shifted ReLU vanishes below the threshold")
  (latexEnv := "lemma")
  (statement := /-- If $z \le \lambda$, then $\max\{z - \lambda, 0\} = 0$. -/)
  (proof := /-- Immediate. -/)]
theorem shiftedReLU_eq_zero_of_le {lam z : ℝ} (h : z ≤ lam) : shiftedReLU lam z = 0 := by
  simp [shiftedReLU, relu, h]

/-- `‖v_E‖² ≤ λ_max((P⁻¹)_EE) vᵀPv`. -/
@[blueprint "lem:neural-sparse-sum-sq-le-lambdaMax-mul"
  (title := "The squared norm on a support against a weighted norm")
  (latexEnv := "lemma")
  (statement := /-- For positive definite $P$, a set $E$ of indices and $v \in \mathbb{R}^n$,
    $\sum_{i \in E} v_i^2 \le \lambda_{\max}((P^{-1})_{EE})\, v^\top P v$ (\cref{def:lambdaMax}).
    -/)
  (proof := /-- With $\tilde v$ the restriction of $v$ to $E$ extended by zero, $\tilde v^\top
    P^{-1} \tilde v \le \lambda_{\max} \|\tilde v\|^2$, and the quadratic $t \mapsto (t P^{-1}\tilde
    v - v)^\top P (t P^{-1} \tilde v - v) \ge 0$ gives $\|\tilde v\|^4 \le (\tilde v^\top P^{-1}
    \tilde v)(v^\top P v)$. -/)]
theorem sum_sq_le_lambdaMax_mul {P : Matrix ι ι ℝ} (hP : P.PosDef) (E : Set ι)
    [DecidablePred (· ∈ E)] (v : ι → ℝ) :
    ∑ i, (if i ∈ E then v i ^ 2 else 0) ≤
      ((P⁻¹).submatrix (Subtype.val : E → ι) Subtype.val).lambdaMax * (v ⬝ᵥ (P *ᵥ v)) := by
  set y : ι → ℝ := fun i => if i ∈ E then v i else 0 with hy_def
  set z : E → ℝ := fun a => v a.1 with hz_def
  set M := (P⁻¹).submatrix (Subtype.val : E → ι) Subtype.val with hM_def
  set L := M.lambdaMax
  have hPs : Pᵀ = P := by
    have := hP.isHermitian; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hS1 : ∑ i, (if i ∈ E then v i ^ 2 else 0) = y ⬝ᵥ v := by
    simp only [hy_def, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  have hS2 : z ⬝ᵥ z = y ⬝ᵥ v := by
    have h := submatrix_dotProduct_mulVec 1 E v
    rw [submatrix_one _ Subtype.val_injective, one_mulVec, one_mulVec] at h
    rw [h, ← hS1]
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  rw [hS1]
  set S := y ⬝ᵥ v
  set R := v ⬝ᵥ (P *ᵥ v)
  set Q := y ⬝ᵥ (P⁻¹ *ᵥ y)
  have hSnn : 0 ≤ S := by
    rw [← hS2]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hRnn : 0 ≤ R := by
    have := hP.posSemidef.dotProduct_mulVec_nonneg v; simpa using this
  have hMh : M.IsHermitian := hP.inv.isHermitian.submatrix _
  have hL0 : 0 ≤ L := lambdaMax_nonneg (hP.inv.posSemidef.submatrix _)
  have hQ : Q ≤ L * S := by
    have h := (le_lambdaMax_smul_one hMh).dotProduct_mulVec_nonneg z
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul] at h
    have hzM : z ⬝ᵥ (M *ᵥ z) = Q := submatrix_dotProduct_mulVec _ E v
    rw [hzM, hS2] at h
    linarith
  have key : ∀ t : ℝ, 0 ≤ t ^ 2 * Q - 2 * t * S + R := by
    intro t
    have h := hP.posSemidef.dotProduct_mulVec_nonneg (t • (P⁻¹ *ᵥ y) - v)
    simp only [star_trivial, mulVec_sub, mulVec_smul, mulVec_inv_mulVec hP, sub_dotProduct,
      dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h
    have e1 : (P⁻¹ *ᵥ y) ⬝ᵥ y = Q := dotProduct_comm _ _
    have e2 : (P⁻¹ *ᵥ y) ⬝ᵥ (P *ᵥ v) = S := by
      rw [IsSymm.dotProduct_mulVec_comm hPs, mulVec_inv_mulVec hP, dotProduct_comm]
    have e3 : v ⬝ᵥ y = S := dotProduct_comm _ _
    rw [e1, e2, e3] at h
    nlinarith
  rcases hL0.eq_or_lt with hL | hL
  · rw [← hL, zero_mul]
    by_contra hS
    push Not at hS
    have := key ((R + 1) / (2 * S))
    have hQ0 : Q ≤ 0 := by rw [← hL, zero_mul] at hQ; exact hQ
    have : ((R + 1) / (2 * S)) ^ 2 * Q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hQ0
    have : 2 * ((R + 1) / (2 * S)) * S = R + 1 := by field_simp
    linarith
  · have h := key (1 / L)
    have h2 : (1 / L) ^ 2 * Q ≤ (1 / L) ^ 2 * (L * S) :=
      mul_le_mul_of_nonneg_left hQ (sq_nonneg _)
    have h3 : (1 / L) ^ 2 * (L * S) = S / L := by field_simp
    have h4 : 2 * (1 / L) * S = 2 * (S / L) := by ring
    have h5 : S / L ≤ R := by linarith
    rw [div_le_iff₀ hL] at h5
    linarith

/-- If the activation values of `x` and `y` agree off `E`, `(F x - F y)ᵀ P (x - y) ≤ -(x - y)ᵀP(x -
y) + ‖(x - y)_E‖²`. -/
@[blueprint "lem:neural-sparse-sparseField-sub-dotProduct-le-of-eq"
  (title := "Dissipation when the activations agree off a set")
  (latexEnv := "lemma")
  (statement := /-- If $\varphi(z_i(x)) = \varphi(z_i(y))$ for every $i \notin E$, then $(F(x) -
    F(y))^\top P (x - y) \le -(x - y)^\top P (x - y) + \sum_{i \in E} (x_i - y_i)^2$. -/)
  (proof := /-- As in \cref{lem:neural-sparse-sparseField-sub-dotProduct-le}, with $\delta_i = 0$
    off $E$ and $\|\delta\|^2 \le \delta^\top v_E$ by firm nonexpansivity. -/)]
theorem sparseField_sub_dotProduct_le_of_eq (V : SparseVariant) (H : Matrix m ι ℝ) (b : m → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (E : Set ι) [DecidablePred (· ∈ E)] {x y : ι → ℝ}
    (hE : ∀ i ∉ E, V.activation lam ((x + Hᵀ *ᵥ (b - H *ᵥ x)) i) =
      V.activation lam ((y + Hᵀ *ᵥ (b - H *ᵥ y)) i)) :
    (sparseField V H b lam x - sparseField V H b lam y) ⬝ᵥ ((1 + Hᵀ * H) *ᵥ (x - y)) ≤
      -((x - y) ⬝ᵥ ((1 + Hᵀ * H) *ᵥ (x - y))) +
        ∑ i, (if i ∈ E then (x - y) i ^ 2 else 0) := by
  rw [add_mulVec, one_mulVec]
  simp only [dotProduct, Pi.sub_apply, Pi.add_apply, sparseField_sub_apply]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hz := congrFun (input_sub H b x y) i
  have hf := V.sq_sub_activation_le hlam ((x + Hᵀ *ᵥ (b - H *ᵥ x)) i)
    ((y + Hᵀ *ᵥ (b - H *ᵥ y)) i)
  simp only [Pi.sub_apply, Pi.add_apply] at hz hf
  rw [hz] at hf
  split_ifs with h
  · nlinarith [sq_nonneg (x i - y i - (V.activation lam (x i + (Hᵀ *ᵥ (b - H *ᵥ x)) i) -
      V.activation lam (y i + (Hᵀ *ᵥ (b - H *ᵥ y)) i)))]
  · have := hE i h
    simp only [Pi.add_apply] at this
    rw [this, sub_self]; nlinarith

/-- `|a ⬝ w| ≤ √(aᵀ P⁻¹ a) ‖w‖_{2,P^{1/2}}`. -/
@[blueprint "lem:neural-sparse-abs-dotProduct-le"
  (title := "Cauchy--Schwarz in a weighted Euclidean norm")
  (latexEnv := "lemma")
  (statement := /-- For positive definite $P$, $|a^\top w| \le \sqrt{a^\top P^{-1} a}\,
    \|w\|_{2,P^{1/2}}$. -/)
  (proof := /-- Cauchy--Schwarz for the inner product $x^\top P y$ applied to $P^{-1} a$ and $w$.
    -/)]
theorem abs_dotProduct_le {P : Matrix ι ι ℝ} (hP : P.PosDef) (a w : ι → ℝ) :
    |a ⬝ᵥ w| ≤ √(a ⬝ᵥ (P⁻¹ *ᵥ a)) * VectorNorm.weightedEuclidean hP w := by
  have hPs : Pᵀ = P := by
    have := hP.isHermitian; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have h := abs_real_inner_le_norm
    (WithVectorNorm.of (VectorNorm.weightedEuclidean hP) (P⁻¹ *ᵥ a))
    (WithVectorNorm.of (VectorNorm.weightedEuclidean hP) w)
  rw [WithVectorNorm.inner_weightedEuclidean, WithVectorNorm.norm_of,
    WithVectorNorm.norm_of] at h
  simp only at h
  rw [IsSymm.dotProduct_mulVec_comm hPs, mulVec_inv_mulVec hP, dotProduct_comm] at h
  rw [VectorNorm.weightedEuclidean_apply (P := P) hP (P⁻¹ *ᵥ a),
    mulVec_inv_mulVec hP] at h
  rwa [dotProduct_comm (P⁻¹ *ᵥ a) a] at h

/-- On the ball of radius `r` around a minimizer, the activations vanish off the equicorrelation
set. -/
@[blueprint "lem:neural-sparse-activation-input-eq-zero"
  (title := "Off the equicorrelation set the activations vanish on the ball")
  (latexEnv := "lemma")
  (statement := /-- Let $x^\star$ be a minimizer, $P = I_n + H^\top H$ and $r$ the radius
    (\cref{ctds:eq:neural-sparse-radius}).  If $\|x - x^\star\|_{2,P^{1/2}} \le r$ and $i \notin E$,
    then $\varphi(z_i(x)) = 0$. -/)
  (proof := /-- $x^\star_i = 0$ and $s_i < \lambda$; $z_i(x) - z_i(x^\star) = ((I - H^\top H)
    e_i)^\top (x - x^\star)$ is at most $\lambda - s_i$ in absolute value by
    \cref{lem:neural-sparse-abs-dotProduct-le} and the definition of $r$, so $z_i(x)$ lies in the
    dead zone. -/)]
theorem activation_input_eq_zero (V : SparseVariant) {H : Matrix m ι ℝ} {b : m → ℝ} {lam : ℝ}
    (hlam : 0 < lam) {xs : ι → ℝ} (hxs : xs ∈ V.domain)
    (hmin : IsMinOn (sparseCost H b lam) V.domain xs) (hP : (1 + Hᵀ * H).PosDef) {x : ι → ℝ}
    (hx : (((VectorNorm.weightedEuclidean hP) (x - xs) : ℝ) : EReal) ≤
      sparseRadius V H b lam xs) {i : ι} (hi : i ∉ equicorrelationSet V H b lam xs) :
    V.activation lam ((x + Hᵀ *ᵥ (b - H *ᵥ x)) i) = 0 := by
  have hxi : xs i = 0 := by
    by_contra h; exact hi (correlation_eq_of_ne_zero V hlam hxs hmin h)
  have hs : V.correlation H b xs i < lam :=
    lt_of_le_of_ne (correlation_le_of_isMinOn V hlam hxs hmin i) hi
  set a := (1 - Hᵀ * H) *ᵥ Pi.single i 1 with ha
  set q := a ⬝ᵥ ((1 + Hᵀ * H)⁻¹ *ᵥ a) with hq_def
  have hA : (1 - Hᵀ * H)ᵀ = 1 - Hᵀ * H := by
    rw [transpose_sub, transpose_one, transpose_mul, transpose_transpose]
  have hΔ : (x + Hᵀ *ᵥ (b - H *ᵥ x)) i =
      (Hᵀ *ᵥ (b - H *ᵥ xs)) i + a ⬝ᵥ (x - xs) := by
    have h := congrFun (input_sub H b x xs) i
    have h2 : ((x - xs) - (Hᵀ * H) *ᵥ (x - xs)) i = a ⬝ᵥ (x - xs) := by
      rw [ha, dotProduct_comm, IsSymm.dotProduct_mulVec_comm hA, single_dotProduct, one_mul,
        sub_mulVec, one_mulVec]
    simp only [Pi.sub_apply, Pi.add_apply] at h h2
    rw [hxi] at h h2
    simp only [Pi.add_apply]
    linarith
  have hbound : |a ⬝ᵥ (x - xs)| ≤ lam - V.correlation H b xs i := by
    have hcs := abs_dotProduct_le hP a (x - xs)
    by_cases hq : q = 0
    · rw [← hq_def, hq, Real.sqrt_zero, zero_mul] at hcs; linarith
    · have hqpos : 0 < q := by
        have := hP.inv.posSemidef.dotProduct_mulVec_nonneg a
        simp only [star_trivial] at this
        exact lt_of_le_of_ne this (Ne.symm hq)
      have hr : sparseRadius V H b lam xs ≤
          (((lam - V.correlation H b xs i) / √q : ℝ) : EReal) := by
        dsimp only [sparseRadius]
        exact iInf_le_of_le i (iInf_le_of_le hi (iInf_le_of_le hq le_rfl))
      have hle := EReal.coe_le_coe_iff.1 (hx.trans hr)
      have hsq := Real.sqrt_pos.2 hqpos
      rw [le_div_iff₀ hsq] at hle
      rw [← hq_def] at hcs
      nlinarith
  rw [hΔ]
  cases V
  · simp only [SparseVariant.correlation] at hs hbound
    exact softThreshold_eq_zero_of_abs_le ((abs_add_le _ _).trans (by linarith))
  · simp only [SparseVariant.correlation] at hs hbound
    exact shiftedReLU_eq_zero_of_le (by linarith [le_abs_self (a ⬝ᵥ (x - xs))])

/-- On the ball of radius `r`, `(F x - F y)ᵀ P (x - y) ≤ -c (x - y)ᵀ P (x - y)`. -/
@[blueprint "lem:neural-sparse-sparseField-sub-dotProduct-le-ball"
  (title := "Dissipation on the ball around a minimizer")
  (latexEnv := "lemma")
  (statement := /-- For $x, y$ in the ball $\|\cdot - x^\star\|_{2,P^{1/2}} \le r$, $(F(x) -
    F(y))^\top P (x - y) \le -c\,(x - y)^\top P (x - y)$, with $c$ the rate
    (\cref{ctds:eq:neural-sparse-rate}). -/)
  (proof := /-- \cref{lem:neural-sparse-activation-input-eq-zero},
    \cref{lem:neural-sparse-sparseField-sub-dotProduct-le-of-eq} and
    \cref{lem:neural-sparse-sum-sq-le-lambdaMax-mul}. -/)]
theorem sparseField_sub_dotProduct_le_ball (V : SparseVariant) {H : Matrix m ι ℝ} {b : m → ℝ}
    {lam : ℝ} (hlam : 0 < lam) {xs : ι → ℝ} (hxs : xs ∈ V.domain)
    (hmin : IsMinOn (sparseCost H b lam) V.domain xs)
    [DecidablePred (· ∈ equicorrelationSet V H b lam xs)] (hP : (1 + Hᵀ * H).PosDef)
    {x y : ι → ℝ}
    (hx : (((VectorNorm.weightedEuclidean hP) (x - xs) : ℝ) : EReal) ≤
      sparseRadius V H b lam xs)
    (hy : (((VectorNorm.weightedEuclidean hP) (y - xs) : ℝ) : EReal) ≤
      sparseRadius V H b lam xs) :
    (sparseField V H b lam x - sparseField V H b lam y) ⬝ᵥ ((1 + Hᵀ * H) *ᵥ (x - y)) ≤
      -(sparseRate H (equicorrelationSet V H b lam xs)) *
        ((x - y) ⬝ᵥ ((1 + Hᵀ * H) *ᵥ (x - y))) := by
  have hE : ∀ i ∉ equicorrelationSet V H b lam xs,
      V.activation lam ((x + Hᵀ *ᵥ (b - H *ᵥ x)) i) =
        V.activation lam ((y + Hᵀ *ᵥ (b - H *ᵥ y)) i) := fun i hi => by
    rw [activation_input_eq_zero V hlam hxs hmin hP hx hi,
      activation_input_eq_zero V hlam hxs hmin hP hy hi]
  have h1 := sparseField_sub_dotProduct_le_of_eq V H b hlam.le _ hE
  have h2 := sum_sq_le_lambdaMax_mul hP (equicorrelationSet V H b lam xs) (x - y)
  simp only [sparseRate]
  linarith

/-- **Local contraction**: under the rank assumption, the network is strongly infinitesimally
contracting with rate `c` on the closed ball of radius `r` centred at the minimizer, in
`‖·‖_{2,P^{1/2}}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.14 (ii). -/
@[blueprint "ctds:thm:neural-sparse:rate:contracting"
  (title := "Local contraction of sparse reconstruction networks")
  (statement := /-- Under the rank assumption of \cref{ctds:thm:neural-sparse:rate:pos}, the network
    is strongly
    infinitesimally contracting with rate $c$ (\cref{ctds:eq:neural-sparse-rate}) on the closed ball
    $\{x : \|x - x^\star\|_{2,P^{1/2}} \le r\}$ (\cref{ctds:eq:neural-sparse-radius}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.14 (ii). -/)
  (proof := /-- On the ball the inputs of the neurons outside $E$ stay in the dead zone of the
    activation,
    so the secant slopes vanish off $E$; the dissipation inequality then has rate
    $1 - \lambda_{\max}((P^{-1})_{EE})$. -/)]
theorem oneSidedLipschitz_sparseField_ball_le (V : SparseVariant) {H : Matrix m ι ℝ} {b : m → ℝ}
    {lam : ℝ} (hlam : 0 < lam) {xs : ι → ℝ} (hxs : xs ∈ V.domain)
    (hmin : IsMinOn (sparseCost H b lam) V.domain xs)
    [DecidablePred (· ∈ equicorrelationSet V H b lam xs)]
      (hP : (1 + Hᵀ * H).PosDef) :
    (VectorNorm.weightedEuclidean hP).oneSidedLipschitz
        {x | (((VectorNorm.weightedEuclidean hP) (x - xs) : ℝ) : EReal) ≤ sparseRadius V H b lam xs}
          (sparseField V H b lam) ≤
      ((-(sparseRate H (equicorrelationSet V H b lam xs)) : ℝ) : EReal) := by
  rw [VectorNorm.oneSidedLipschitz_weightedEuclidean_le_iff]
  intro x hx y hy
  exact sparseField_sub_dotProduct_le_ball V hlam hxs hmin hP hx hy

/-! ### Linear-exponential convergence -/

/-- `F(x)ᵀ P (x - x⋆) ≤ -c min {d, ρ} d` for `0 < ρ ≤ r`, `d = ‖x - x⋆‖_{2,P^{1/2}}`. -/
@[blueprint "lem:neural-sparse-sparseField-dotProduct-le"
  (title := "Dissipation along the segment to the minimizer")
  (latexEnv := "lemma")
  (statement := /-- If $0 < \rho \le r$, then for every $x$, with $d = \|x - x^\star\|_{2,P^{1/2}}$,
    $F(x)^\top P (x - x^\star) \le -c \min\{d, \rho\}\, d$. -/)
  (proof := /-- For $d \le \rho$, \cref{lem:neural-sparse-sparseField-sub-dotProduct-le-ball} with
    $y = x^\star$.  For $d > \rho$, let $z = x^\star + (\rho/d)(x - x^\star)$: monotonicity
    (\cref{lem:neural-sparse-sparseField-sub-dotProduct-le}) gives $(F(x) - F(z))^\top P (x -
    x^\star) \le 0$ and the ball estimate at $z$ gives $F(z)^\top P (x - x^\star) \le -c \rho d$.
    -/)]
theorem sparseField_dotProduct_le (V : SparseVariant) {H : Matrix m ι ℝ} {b : m → ℝ}
    {lam : ℝ} (hlam : 0 < lam) {xs : ι → ℝ} (hxs : xs ∈ V.domain)
    (hmin : IsMinOn (sparseCost H b lam) V.domain xs)
    [DecidablePred (· ∈ equicorrelationSet V H b lam xs)] (hP : (1 + Hᵀ * H).PosDef)
    {ρ : ℝ} (hρ : 0 < ρ) (hρr : (ρ : EReal) ≤ sparseRadius V H b lam xs) (x : ι → ℝ) :
    sparseField V H b lam x ⬝ᵥ ((1 + Hᵀ * H) *ᵥ (x - xs)) ≤
      -(sparseRate H (equicorrelationSet V H b lam xs) *
        min ((VectorNorm.weightedEuclidean hP) (x - xs)) ρ *
          (VectorNorm.weightedEuclidean hP) (x - xs)) := by
  have hF0 : sparseField V H b lam xs = 0 := (sparseField_eq_zero_iff V hlam xs).2 ⟨hxs, hmin⟩
  have hc : 0 ≤ sparseRate H (equicorrelationSet V H b lam xs) := (sparseRate_mem_Icc H _).1
  have hsq : ∀ v : ι → ℝ, v ⬝ᵥ ((1 + Hᵀ * H) *ᵥ v) = VectorNorm.weightedEuclidean hP v ^ 2 :=
    fun v => (VectorNorm.weightedEuclidean_sq hP v).symm
  have hxs0 : ((VectorNorm.weightedEuclidean hP (xs - xs) : ℝ) : EReal) ≤
      sparseRadius V H b lam xs := by
    rw [sub_self, map_zero]; exact (EReal.coe_le_coe_iff.2 hρ.le).trans hρr
  rcases le_or_gt (VectorNorm.weightedEuclidean hP (x - xs)) ρ with hd | hd
  · have hx : ((VectorNorm.weightedEuclidean hP (x - xs) : ℝ) : EReal) ≤
        sparseRadius V H b lam xs := (EReal.coe_le_coe_iff.2 hd).trans hρr
    have h := sparseField_sub_dotProduct_le_ball V hlam hxs hmin hP hx hxs0
    rw [hF0, sub_zero, hsq] at h
    rw [min_eq_left hd]
    nlinarith
  · have hd0 : 0 < VectorNorm.weightedEuclidean hP (x - xs) := hρ.trans hd
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = ρ / VectorNorm.weightedEuclidean hP (x - xs) := ⟨_, rfl⟩
    have hθ0 : 0 < θ := hθ ▸ div_pos hρ hd0
    have hθ1 : θ < 1 := hθ ▸ (div_lt_one hd0).2 hd
    have hθd : θ * VectorNorm.weightedEuclidean hP (x - xs) = ρ := by
      rw [hθ]; exact div_mul_cancel₀ ρ hd0.ne'
    obtain ⟨z, hz⟩ : ∃ z, z = xs + θ • (x - xs) := ⟨_, rfl⟩
    have hzx : x - z = (1 - θ) • (x - xs) := by
      rw [hz, sub_smul, one_smul]; abel
    have hzs : z - xs = θ • (x - xs) := by rw [hz]; abel
    have hNz : VectorNorm.weightedEuclidean hP (z - xs) = ρ := by
      rw [hzs, map_smul_eq_mul, Real.norm_of_nonneg hθ0.le, hθd]
    have hzr : ((VectorNorm.weightedEuclidean hP (z - xs) : ℝ) : EReal) ≤
        sparseRadius V H b lam xs := by rw [hNz]; exact hρr
    have h1 := sparseField_sub_dotProduct_le V H b hlam.le x z
    rw [hzx, mulVec_smul, dotProduct_smul, smul_eq_mul] at h1
    have h1a := dotProduct_self_nonneg (H *ᵥ ((1 - θ) • (x - xs)))
    have h1b := dotProduct_self_nonneg (sparseField V H b lam x - sparseField V H b lam z)
    have h1' : (sparseField V H b lam x - sparseField V H b lam z) ⬝ᵥ
        ((1 + Hᵀ * H) *ᵥ (x - xs)) ≤ 0 := by
      by_contra hcon; push Not at hcon
      have : 0 < (1 - θ) * ((sparseField V H b lam x - sparseField V H b lam z) ⬝ᵥ
          ((1 + Hᵀ * H) *ᵥ (x - xs))) := mul_pos (by linarith) hcon
      linarith
    have h2 := sparseField_sub_dotProduct_le_ball V hlam hxs hmin hP hzr hxs0
    rw [hF0, sub_zero, hsq, hNz, hzs, mulVec_smul, dotProduct_smul, smul_eq_mul] at h2
    have h2' : sparseField V H b lam z ⬝ᵥ ((1 + Hᵀ * H) *ᵥ (x - xs)) ≤
        -(sparseRate H (equicorrelationSet V H b lam xs) * ρ *
          VectorNorm.weightedEuclidean hP (x - xs)) := by
      have : θ * (sparseField V H b lam z ⬝ᵥ ((1 + Hᵀ * H) *ᵥ (x - xs))) ≤
          θ * (-(sparseRate H (equicorrelationSet V H b lam xs) * ρ *
            VectorNorm.weightedEuclidean hP (x - xs))) := by
        rw [← hθd] at h2 ⊢; nlinarith
      exact le_of_mul_le_mul_left this hθ0
    rw [sub_dotProduct] at h1'
    rw [min_eq_right hd.le]
    linarith

omit [DecidableEq ι] in
/-- A trajectory of a continuous autonomous field on `[0, ∞)` has right derivative `F(x(t))`. -/
@[blueprint "lem:neural-sparse-hasDerivWithinAt-of-isTrajectoryOn"
  (title := "Right derivatives of trajectories of a continuous field")
  (latexEnv := "lemma")
  (statement := /-- If $F$ is continuous and $x$ is a trajectory of $\dot x = F(x)$ on $[0,
    \infty)$, then $x$ has right derivative $F(x(t))$ at every $t \ge 0$. -/)
  (proof := /-- A trajectory of a continuous field is an integral curve
    (\cref{thm:continuousSystem-isTrajectoryOn-iff-isIntegralCurveOn-of-continuous}). -/)]
theorem hasDerivWithinAt_of_isTrajectoryOn {F : (ι → ℝ) → ι → ℝ} (hF : Continuous F)
    {x : ℝ → ι → ℝ} (hx :
        (ContinuousSystem.timeInvariant (fun z _ => F z)
          fun _ _ => ()).IsTrajectoryOn (fun _ => ()) x (Ici 0)) {t : ℝ}
    (ht : 0 ≤ t) : HasDerivWithinAt x (F (x t)) (Ici t) t :=
  ((ContinuousSystem.isTrajectoryOn_iff_isIntegralCurveOn_of_continuous
      (s := ContinuousSystem.timeInvariant (fun z _ => F z) fun _ _ => ())
    (u := fun _ => ()) (by exact hF.comp continuous_snd) ordConnected_Ici).1 hx t ht).mono
      (Ici_subset_Ici.2 ht)

/-- `D⁺d(t) ≤ -c min {d(t), ρ}` for `0 < ρ ≤ r`. -/
@[blueprint "lem:neural-sparse-diniDerivRight-dist-le"
  (title := "Dini derivative of the distance to a minimizer")
  (latexEnv := "lemma")
  (statement := /-- If $0 < \rho \le r$, then along every trajectory on $[0, \infty)$ the distance
    $d(t) = \|x(t) - x^\star\|_{2,P^{1/2}}$ satisfies $D^+ d(t) \le -c \min\{d(t), \rho\}$ for $t
    \ge 0$ (\cref{def:diniDerivRight}). -/)
  (proof := /-- For $d(t) > 0$, the Dini derivative of a Euclidean norm along a curve is the inner
    product with the unit vector, and \cref{lem:neural-sparse-sparseField-dotProduct-le} applies; at
    $d(t) = 0$, $F(x(t)) = 0$ and $D^+ d(t) \le \|F(x(t))\| = 0$. -/)]
theorem diniDerivRight_dist_le (V : SparseVariant) {H : Matrix m ι ℝ} {b : m → ℝ}
    {lam : ℝ} (hlam : 0 < lam) {xs : ι → ℝ} (hxs : xs ∈ V.domain)
    (hmin : IsMinOn (sparseCost H b lam) V.domain xs)
    [DecidablePred (· ∈ equicorrelationSet V H b lam xs)] (hP : (1 + Hᵀ * H).PosDef)
    {ρ : ℝ} (hρ : 0 < ρ) (hρr : (ρ : EReal) ≤ sparseRadius V H b lam xs) {x : ℝ → ι → ℝ}
    (hx :
        (ContinuousSystem.timeInvariant (fun z _ => sparseField V H b lam z)
          fun _ _ => ()).IsTrajectoryOn (fun _ => ()) x (Ici 0)) {t : ℝ}
    (ht : 0 ≤ t) :
    diniDerivRight (fun τ => (VectorNorm.weightedEuclidean hP) (x τ - xs)) t ≤
      ((-(sparseRate H (equicorrelationSet V H b lam xs) *
        min ((VectorNorm.weightedEuclidean hP) (x t - xs)) ρ) : ℝ) : EReal) := by
  set N := VectorNorm.weightedEuclidean hP
  let e := WithVectorNorm.continuousLinearEquiv N
  have hd := hasDerivWithinAt_of_isTrajectoryOn (continuous_sparseField V H b hlam.le) hx ht
  have hw : HasDerivWithinAt (fun τ => e (x τ - xs)) (e (sparseField V H b lam (x t)))
      (Ici t) t := e.hasFDerivAt.comp_hasDerivWithinAt t (hd.sub_const xs)
  rcases (apply_nonneg N (x t - xs)).eq_or_lt with h0 | h0
  · have hxt : x t = xs := sub_eq_zero.1 (eq_zero_of_map_eq_zero N h0.symm)
    have hF0 : sparseField V H b lam (x t) = 0 := by
      rw [hxt]; exact (sparseField_eq_zero_iff V hlam xs).2 ⟨hxs, hmin⟩
    have h := diniDerivRight_le_norm_of_hasDerivWithinAt hw
      (f := fun τ => N (x τ - xs)) fun s => norm_sub_norm_le (e (x s - xs)) (e (x t - xs))
    rw [hF0, map_zero, norm_zero] at h
    rw [← h0, min_eq_left hρ.le, mul_zero, neg_zero]
    exact h
  · refine RegularPairing.diniDerivRight_norm_le_of_pairing_le (w := fun τ => e (x τ - xs))
      (hw.mono Ioi_subset_Ici_self) h0 ?_
    rw [RegularPairing.normPairing_eq_inner]
    have h := sparseField_dotProduct_le V hlam hxs hmin hP hρ hρr (x t)
    change sparseField V H b lam (x t) ⬝ᵥ ((1 + Hᵀ * H) *ᵥ (x t - xs)) ≤ _
    change _ ≤ _ * N (x t - xs)
    linarith

/-- Along every trajectory, `D⁺d(t) ≤ -c min {d(t), r}` (finite radius).

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.14 (iii), equation
(10.22). -/
@[blueprint "ctds:thm:neural-sparse:linexp:dini:finite"
  (title := "Dini derivative of the distance to the minimizer, finite radius")
  (statement := /-- Under the rank assumption of \cref{ctds:thm:neural-sparse:rate:pos}, with $r <
    +\infty$, along every
    trajectory the distance $d(t) = \|x(t) - x^\star\|_{2,P^{1/2}}$ satisfies
    $D^+ d(t) \le -c \min\{d(t), r\}$ (\cref{def:diniDerivRight}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.14 (iii), equation (10.22). -/)
  (proof := /-- Contraction on the ball (\cref{ctds:thm:neural-sparse:rate:contracting}) and
    nonexpansivity outside it (\cref{ctds:thm:neural-sparse:global:nonexpansive}), combined along
    the
    segment from $x^\star$ to $x(t)$. -/)]
theorem diniDerivRight_dist_sparseField_le_finite (V : SparseVariant) {H : Matrix m ι ℝ} {b : m → ℝ}
    {lam : ℝ} (hlam : 0 < lam) {xs : ι → ℝ} (hxs : xs ∈ V.domain)
    (hmin : IsMinOn (sparseCost H b lam) V.domain xs)
    [DecidablePred (· ∈ equicorrelationSet V H b lam xs)]
      (hP : (1 + Hᵀ * H).PosDef) {r : ℝ} (hr : sparseRadius V H b lam xs = (r : EReal))
      {x : ℝ → ι → ℝ} (hx :
          (ContinuousSystem.timeInvariant (fun z _ => sparseField V H b lam z)
            fun _ _ => ()).IsTrajectoryOn (fun _ => ()) x (Ici 0))
      {t : ℝ}
    (ht : 0 ≤ t) :
    diniDerivRight (fun τ => (VectorNorm.weightedEuclidean hP) (x τ - xs)) t ≤
      ((-((sparseRate H (equicorrelationSet V H b lam xs)) * min
        ((VectorNorm.weightedEuclidean hP) (x t - xs)) r) : ℝ) : EReal) := by
  have hr0 : 0 < r := EReal.coe_pos.1 (hr ▸ sparseRadius_pos V hlam hxs hmin)
  exact diniDerivRight_dist_le V hlam hxs hmin hP hr0 hr.ge hx ht

/-- Along every trajectory, `D⁺d(t) ≤ -c min {d(t), r}` (infinite radius).

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.14 (iii), equation
(10.22). -/
@[blueprint "ctds:thm:neural-sparse:linexp:dini:infinite"
  (title := "Dini derivative of the distance to the minimizer, infinite radius")
  (statement := /-- Under the rank assumption of \cref{ctds:thm:neural-sparse:rate:pos}, with $r =
    +\infty$, along every
    trajectory the distance $d(t) = \|x(t) - x^\star\|_{2,P^{1/2}}$ satisfies
    $D^+ d(t) \le -c \min\{d(t), r\}$ (\cref{def:diniDerivRight}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.14 (iii), equation (10.22). -/)
  (proof := /-- Contraction on the ball (\cref{ctds:thm:neural-sparse:rate:contracting}) and
    nonexpansivity outside it (\cref{ctds:thm:neural-sparse:global:nonexpansive}), combined along
    the
    segment from $x^\star$ to $x(t)$. -/)]
theorem diniDerivRight_dist_sparseField_le_infinite (V : SparseVariant) {H : Matrix m ι ℝ}
    {b : m → ℝ} {lam : ℝ} (hlam : 0 < lam) {xs : ι → ℝ} (hxs : xs ∈ V.domain)
    (hmin : IsMinOn (sparseCost H b lam) V.domain xs)
    [DecidablePred (· ∈ equicorrelationSet V H b lam xs)]
      (hP : (1 + Hᵀ * H).PosDef) (hr : sparseRadius V H b lam xs = ⊤) {x : ℝ → ι → ℝ}
      (hx :
          (ContinuousSystem.timeInvariant (fun z _ => sparseField V H b lam z)
            fun _ _ => ()).IsTrajectoryOn (fun _ => ()) x (Ici 0)) {t : ℝ}
    (ht : 0 ≤ t) :
    diniDerivRight (fun τ => (VectorNorm.weightedEuclidean hP) (x τ - xs)) t ≤
      ((-((sparseRate H (equicorrelationSet V H b lam xs)) * (VectorNorm.weightedEuclidean hP)
        (x t - xs)) : ℝ) : EReal) := by
  rcases (apply_nonneg (VectorNorm.weightedEuclidean hP) (x t - xs)).eq_or_lt with h0 | h0
  · have h := diniDerivRight_dist_le V hlam hxs hmin hP one_pos (by rw [hr]; exact le_top) hx ht
    rw [← h0, min_eq_left zero_le_one] at h
    rwa [← h0]
  · have h := diniDerivRight_dist_le V hlam hxs hmin hP h0 (by rw [hr]; exact le_top) hx ht
    rwa [min_self] at h

/-- `c min {d, ρ} ≤ ‖F(x)‖_{2,P^{1/2}}` for `0 < ρ ≤ r`. -/
@[blueprint "lem:neural-sparse-le-speed"
  (title := "Lower bound on the speed")
  (latexEnv := "lemma")
  (statement := /-- If $0 < \rho \le r$, then $c \min\{\|x - x^\star\|_{2,P^{1/2}}, \rho\} \le
    \|F(x)\|_{2,P^{1/2}}$ for every $x$. -/)
  (proof := /-- \cref{lem:neural-sparse-sparseField-dotProduct-le} and Cauchy--Schwarz. -/)]
theorem le_speed (V : SparseVariant) {H : Matrix m ι ℝ} {b : m → ℝ}
    {lam : ℝ} (hlam : 0 < lam) {xs : ι → ℝ} (hxs : xs ∈ V.domain)
    (hmin : IsMinOn (sparseCost H b lam) V.domain xs)
    [DecidablePred (· ∈ equicorrelationSet V H b lam xs)] (hP : (1 + Hᵀ * H).PosDef)
    {ρ : ℝ} (hρ : 0 < ρ) (hρr : (ρ : EReal) ≤ sparseRadius V H b lam xs) (x : ι → ℝ) :
    sparseRate H (equicorrelationSet V H b lam xs) *
        min ((VectorNorm.weightedEuclidean hP) (x - xs)) ρ ≤
      (VectorNorm.weightedEuclidean hP) (sparseField V H b lam x) := by
  have h := sparseField_dotProduct_le V hlam hxs hmin hP hρ hρr x
  have hcs := abs_real_inner_le_norm
    (WithVectorNorm.of (VectorNorm.weightedEuclidean hP) (sparseField V H b lam x))
    (WithVectorNorm.of (VectorNorm.weightedEuclidean hP) (x - xs))
  rw [WithVectorNorm.inner_weightedEuclidean, WithVectorNorm.norm_of,
    WithVectorNorm.norm_of] at hcs
  rcases (apply_nonneg (VectorNorm.weightedEuclidean hP) (x - xs)).eq_or_lt with h0 | h0
  · rw [← h0, min_eq_left hρ.le, mul_zero]; exact apply_nonneg _ _
  · have := (abs_le.1 hcs).1
    have h3 : sparseRate H (equicorrelationSet V H b lam xs) *
        min (VectorNorm.weightedEuclidean hP (x - xs)) ρ *
          VectorNorm.weightedEuclidean hP (x - xs) ≤
        VectorNorm.weightedEuclidean hP (sparseField V H b lam x) *
          VectorNorm.weightedEuclidean hP (x - xs) := by
      simp only at this; linarith
    exact le_of_mul_le_mul_right h3 h0

/-- The speed is at least `c min {d, r}` (finite radius).

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.14 (iii), equation
(10.22). -/
@[blueprint "ctds:thm:neural-sparse:linexp:speed:finite"
  (title := "Speed of sparse reconstruction networks, finite radius")
  (statement := /-- Under the rank assumption of \cref{ctds:thm:neural-sparse:rate:pos}, with $r <
    +\infty$, for every
    $x$, $c \min\{\|x - x^\star\|_{2,P^{1/2}}, r\} \le \|\mathsf{F}(x)\|_{2,P^{1/2}}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.14 (iii), equation (10.22). -/)
  (proof := /-- $\mathsf{F}(x^\star) = 0$ and the one-sided Lipschitz bounds give
    $\llbracket \mathsf{F}(x), x - x^\star \rrbracket \le -c \min\{d, r\} d$; Cauchy--Schwarz. -/)]
theorem le_speed_sparseField_finite (V : SparseVariant) {H : Matrix m ι ℝ} {b : m → ℝ} {lam : ℝ}
    (hlam : 0 < lam) {xs : ι → ℝ} (hxs : xs ∈ V.domain)
    (hmin : IsMinOn (sparseCost H b lam) V.domain xs)
    [DecidablePred (· ∈ equicorrelationSet V H b lam xs)]
      (hP : (1 + Hᵀ * H).PosDef) {r : ℝ} (hr : sparseRadius V H b lam xs = (r : EReal))
      (x : ι → ℝ) :
    (sparseRate H (equicorrelationSet V H b lam xs)) * min
      ((VectorNorm.weightedEuclidean hP) (x - xs)) r ≤ (VectorNorm.weightedEuclidean hP)
      (sparseField V H b lam x) := by
  have hr0 : 0 < r := EReal.coe_pos.1 (hr ▸ sparseRadius_pos V hlam hxs hmin)
  exact le_speed V hlam hxs hmin hP hr0 hr.ge x

/-- The speed is at least `c min {d, r}` (infinite radius).

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.14 (iii), equation
(10.22). -/
@[blueprint "ctds:thm:neural-sparse:linexp:speed:infinite"
  (title := "Speed of sparse reconstruction networks, infinite radius")
  (statement := /-- Under the rank assumption of \cref{ctds:thm:neural-sparse:rate:pos}, with $r =
    +\infty$, for every
    $x$, $c \min\{\|x - x^\star\|_{2,P^{1/2}}, r\} \le \|\mathsf{F}(x)\|_{2,P^{1/2}}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.14 (iii), equation (10.22). -/)
  (proof := /-- $\mathsf{F}(x^\star) = 0$ and the one-sided Lipschitz bounds give
    $\llbracket \mathsf{F}(x), x - x^\star \rrbracket \le -c \min\{d, r\} d$; Cauchy--Schwarz. -/)]
theorem le_speed_sparseField_infinite (V : SparseVariant) {H : Matrix m ι ℝ} {b : m → ℝ} {lam : ℝ}
    (hlam : 0 < lam) {xs : ι → ℝ} (hxs : xs ∈ V.domain)
    (hmin : IsMinOn (sparseCost H b lam) V.domain xs)
    [DecidablePred (· ∈ equicorrelationSet V H b lam xs)]
      (hP : (1 + Hᵀ * H).PosDef) (hr : sparseRadius V H b lam xs = ⊤) (x : ι → ℝ) :
    (sparseRate H (equicorrelationSet V H b lam xs)) * (VectorNorm.weightedEuclidean hP) (x - xs) ≤
      (VectorNorm.weightedEuclidean hP) (sparseField V H b lam x) := by
  rcases (apply_nonneg (VectorNorm.weightedEuclidean hP) (x - xs)).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact apply_nonneg _ _
  · have h := le_speed V hlam hxs hmin hP h0 (by rw [hr]; exact le_top) x
    rwa [min_self] at h

omit [DecidableEq ι] in
/-- `t ↦ ‖x(t) - x⋆‖_{2,P^{1/2}}` is continuous on `[0, ∞)`. -/
@[blueprint "lem:neural-sparse-continuousOn-dist-of-isTrajectoryOn"
  (title := "Continuity of the distance along a trajectory")
  (latexEnv := "lemma")
  (statement := /-- For a trajectory $x$ on $[0, \infty)$ and a positive definite $P$, $t \mapsto
    \|x(t) - x^\star\|_{2,P^{1/2}}$ is continuous on $[0, \infty)$. -/)
  (proof := /-- Trajectories are continuous
    (\cref{lem:continuousSystem-isTrajectoryOn-continuousOn}) and norms are continuous. -/)]
theorem continuousOn_dist_of_isTrajectoryOn {F : (ι → ℝ) → ι → ℝ} {P : Matrix ι ι ℝ}
    (hP : P.PosDef) {x : ℝ → ι → ℝ} (hx :
        (ContinuousSystem.timeInvariant (fun z _ => F z)
          fun _ _ => ()).IsTrajectoryOn (fun _ => ()) x (Ici 0))
    (xs : ι → ℝ) :
    ContinuousOn (fun τ => (VectorNorm.weightedEuclidean hP) (x τ - xs)) (Ici 0) := by
  let e := WithVectorNorm.continuousLinearEquiv (VectorNorm.weightedEuclidean hP)
  have h : ContinuousOn (fun τ => ‖e (x τ - xs)‖) (Ici 0) :=
    (e.continuous.comp_continuousOn ((hx.continuousOn ordConnected_Ici).sub
      continuousOn_const)).norm
  exact h

/-- For finite `r`, `d(t) ≤ led(t; d(0), r, c)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.14 (iii), equation
(10.23). -/
@[blueprint "ctds:thm:neural-sparse:linexp:led"
  (title := "Linear-exponential decay of the distance to the minimizer")
  (statement := /-- Under the rank assumption of \cref{ctds:thm:neural-sparse:rate:pos}, if $r <
    +\infty$, then
    $d(t) \le \operatorname{led}(t; d(0), r, c)$ for all $t \ge 0$
    (\cref{ctds:def:linear-exponential-decay}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.14 (iii), equation (10.23). -/)
  (proof := /-- Comparison lemma applied to \cref{ctds:thm:neural-sparse:linexp:dini:finite}. -/)]
theorem dist_sparseField_le_led (V : SparseVariant) {H : Matrix m ι ℝ} {b : m → ℝ} {lam : ℝ}
    (hlam : 0 < lam) {xs : ι → ℝ} (hxs : xs ∈ V.domain)
    (hmin : IsMinOn (sparseCost H b lam) V.domain xs)
    [DecidablePred (· ∈ equicorrelationSet V H b lam xs)]
    (hrank : LinearIndependent ℝ (fun i : equicorrelationSet V H b lam xs => Hᵀ i.1))
      (hP : (1 + Hᵀ * H).PosDef) {r : ℝ} (hr : sparseRadius V H b lam xs = (r : EReal))
    {x : ℝ → ι → ℝ} (hx :
        (ContinuousSystem.timeInvariant (fun z _ => sparseField V H b lam z)
          fun _ _ => ()).IsTrajectoryOn (fun _ => ()) x (Ici 0))
      {t : ℝ} (ht : 0 ≤ t) :
    (VectorNorm.weightedEuclidean hP) (x t - xs) ≤
      linearExponentialDecay t ((VectorNorm.weightedEuclidean hP) (x 0 - xs)) r
        (sparseRate H (equicorrelationSet V H b lam xs)) := by
  have hr0 : 0 < r := EReal.coe_pos.1 (hr ▸ sparseRadius_pos V hlam hxs hmin)
  refine le_linearExponentialDecay_of_diniDerivRight_le (apply_nonneg _ _) hr0
    (sparseRate_pos_of_linearIndependent hrank) (continuousOn_dist_of_isTrajectoryOn hP hx xs)
    le_rfl (fun τ hτ => ?_) t ht
  have h := diniDerivRight_dist_sparseField_le_finite V hlam hxs hmin hP hr hx hτ
  rwa [symmetricSaturation_of_nonneg (apply_nonneg _ _), neg_mul]

/-- For `r = +∞`, `d(t) ≤ e^{-ct} d(0)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.14 (iii), equation
(10.23). -/
@[blueprint "ctds:thm:neural-sparse:linexp:exp"
  (title := "Exponential decay for an infinite radius")
  (statement := /-- Under the rank assumption of \cref{ctds:thm:neural-sparse:rate:pos}, if $r =
    +\infty$, then
    $d(t) \le e^{-ct} d(0)$ for all $t \ge 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.14 (iii), equation (10.23). -/)
  (proof := /-- Grönwall's inequality applied to \cref{ctds:thm:neural-sparse:linexp:dini:infinite}.
    -/)]
theorem dist_sparseField_le_exp (V : SparseVariant) {H : Matrix m ι ℝ} {b : m → ℝ} {lam : ℝ}
    (hlam : 0 < lam) {xs : ι → ℝ} (hxs : xs ∈ V.domain)
    (hmin : IsMinOn (sparseCost H b lam) V.domain xs)
    [DecidablePred (· ∈ equicorrelationSet V H b lam xs)]
      (hP : (1 + Hᵀ * H).PosDef) (hr : sparseRadius V H b lam xs = ⊤) {x : ℝ → ι → ℝ}
      (hx :
          (ContinuousSystem.timeInvariant (fun z _ => sparseField V H b lam z)
            fun _ _ => ()).IsTrajectoryOn (fun _ => ()) x (Ici 0)) {t : ℝ}
    (ht : 0 ≤ t) :
    (VectorNorm.weightedEuclidean hP) (x t - xs) ≤
      Real.exp (-(sparseRate H (equicorrelationSet V H b lam xs)) * t) *
        (VectorNorm.weightedEuclidean hP) (x 0 - xs) := by
  have h := le_mul_exp_of_diniDerivRight_le (K := -(sparseRate H (equicorrelationSet V H b lam xs)))
    ((continuousOn_dist_of_isTrajectoryOn hP hx xs).mono Icc_subset_Ici_self)
    (fun τ hτ => by
      have h := diniDerivRight_dist_sparseField_le_infinite V hlam hxs hmin hP hr hx hτ.1
      rwa [neg_mul]) t ⟨ht, le_rfl⟩
  rwa [sub_zero, mul_comm] at h

/-- `led(t; h₀, h₁, c) ≤ h₁` for `t ≥ (h₀ - h₁)₊/(c h₁)`. -/
@[blueprint "lem:neural-sparse-linearExponentialDecay-le"
  (title := "Entry time of linear-exponential decay")
  (latexEnv := "lemma")
  (statement := /-- For $h_0 \ge 0$, $h_1 > 0$, $c > 0$ and $t \ge (h_0 - h_1)_+/(c h_1)$,
    $\operatorname{led}(t; h_0, h_1, c) \le h_1$ (\cref{ctds:def:linear-exponential-decay}). -/)
  (proof := /-- At the switching time the value is $\min\{h_0, h_1\}$; afterwards it decays
    exponentially. -/)]
theorem linearExponentialDecay_le_of_le {h₀ h₁ c t : ℝ} (hh₀ : 0 ≤ h₀) (hh₁ : 0 < h₁)
    (hc : 0 < c) (ht : max 0 (h₀ - h₁) / (c * h₁) ≤ t) :
    linearExponentialDecay t h₀ h₁ c ≤ h₁ := by
  have hts : max 0 ((h₀ / h₁ - 1) / c) = max 0 (h₀ - h₁) / (c * h₁) := by
    rw [show (h₀ / h₁ - 1) / c = (h₀ - h₁) / (c * h₁) by field_simp,
      ← max_div_div_right (by positivity), zero_div]
  dsimp only [linearExponentialDecay]
  rw [hts]
  split_ifs with h
  · have htt : t = max 0 (h₀ - h₁) / (c * h₁) := le_antisymm h ht
    rw [htt]
    rcases le_total h₀ h₁ with hle | hle
    · rw [max_eq_left (by linarith), zero_div, mul_zero, sub_zero]; exact hle
    · rw [max_eq_right (by linarith)]
      field_simp
      linarith
  · push Not at h
    have hexp : Real.exp (-c * (t - max 0 (h₀ - h₁) / (c * h₁))) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith)
    calc min h₀ h₁ * Real.exp (-c * (t - max 0 (h₀ - h₁) / (c * h₁)))
        ≤ min h₀ h₁ * 1 := mul_le_mul_of_nonneg_left hexp (le_min hh₀ hh₁.le)
      _ ≤ h₁ := by rw [mul_one]; exact min_le_right _ _

/-- For finite `r`, the trajectory enters the ball of radius `r` by time `(d(0) - r)₊/(cr)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.14 (iii). -/
@[blueprint "ctds:thm:neural-sparse:linexp:entry"
  (title := "Entry time into the ball of contraction")
  (statement := /-- Under the rank assumption of \cref{ctds:thm:neural-sparse:rate:pos}, if $r <
    +\infty$, every
    trajectory satisfies $d(t) \le r$ for $t \ge (d(0) - r)_+/(c r)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.14 (iii). -/)
  (proof := /-- Linear decay at speed $c r$ outside the ball
    (\cref{ctds:thm:neural-sparse:linexp:dini:finite}). -/)]
theorem dist_sparseField_le_radius (V : SparseVariant) {H : Matrix m ι ℝ} {b : m → ℝ} {lam : ℝ}
    (hlam : 0 < lam) {xs : ι → ℝ} (hxs : xs ∈ V.domain)
    (hmin : IsMinOn (sparseCost H b lam) V.domain xs)
    [DecidablePred (· ∈ equicorrelationSet V H b lam xs)]
    (hrank : LinearIndependent ℝ (fun i : equicorrelationSet V H b lam xs => Hᵀ i.1))
      (hP : (1 + Hᵀ * H).PosDef) {r : ℝ}
    (hr : sparseRadius V H b lam xs = (r : EReal)) {x : ℝ → ι → ℝ}
      (hx :
          (ContinuousSystem.timeInvariant (fun z _ => sparseField V H b lam z)
            fun _ _ => ()).IsTrajectoryOn (fun _ => ()) x (Ici 0)) {t : ℝ}
    (ht : max 0 ((VectorNorm.weightedEuclidean hP) (x 0 - xs) - r) /
      ((sparseRate H (equicorrelationSet V H b lam xs)) * r) ≤ t) :
    (VectorNorm.weightedEuclidean hP) (x t - xs) ≤ r := by
  have hr0 : 0 < r := EReal.coe_pos.1 (hr ▸ sparseRadius_pos V hlam hxs hmin)
  have hc := sparseRate_pos_of_linearIndependent hrank
  have ht0 : 0 ≤ t := (div_nonneg (le_max_left _ _) (mul_pos hc hr0).le).trans ht
  exact (dist_sparseField_le_led V hlam hxs hmin hrank hP hr hx ht0).trans
    (linearExponentialDecay_le_of_le (apply_nonneg _ _) hr0 hc ht)

/-! ### Sufficient conditions for the rank assumption -/

/-- `(I + HᵀH)⁻¹ = I - Hᵀ (I + HHᵀ)⁻¹ H`. -/
@[blueprint "lem:neural-sparse-inv-one-add-transpose-mul-self"
  (title := "The Woodbury identity for the weight matrix")
  (latexEnv := "lemma")
  (statement := /-- $(I_n + H^\top H)^{-1} = I_n - H^\top (I_m + H H^\top)^{-1} H$. -/)
  (proof := /-- $(I_n + H^\top H) H^\top = H^\top (I_m + H H^\top)$, so the product of $I_n + H^\top
    H$ with the right side is $I_n$. -/)]
theorem inv_one_add_transpose_mul_self [DecidableEq m] (H : Matrix m ι ℝ) :
    (1 + Hᵀ * H)⁻¹ = 1 - Hᵀ * (1 + H * Hᵀ)⁻¹ * H := by
  have hQ : (1 + H * Hᵀ).PosDef := by
    have h := posDef_one_add_transpose_mul_self Hᵀ
    rwa [transpose_transpose] at h
  have hu := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hQ.isUnit)
  have hc : (1 + Hᵀ * H) * Hᵀ = Hᵀ * (1 + H * Hᵀ) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  refine inv_eq_right_inv ?_
  rw [mul_sub, mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, Matrix.mul_assoc Hᵀ,
    hu, Matrix.mul_one, add_sub_cancel_right]

/-- For `E ≠ ∅`, `c = λ_min(H_Eᵀ (I + HHᵀ)⁻¹ H_E)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 10.15. -/
@[blueprint "ctds:rem:neural-sparse-rank:formula"
  (title := "The local rate as a smallest eigenvalue")
  (latexEnv := "lemma")
  (statement := /-- For $E \neq \emptyset$, with $H_E$ the columns of $H$ indexed by $E$,
    $c = \lambda_{\min}(H_E^\top (I_m + H H^\top)^{-1} H_E)$ (\cref{def:lambdaMin}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~10.15. -/)
  (proof := /-- $P^{-1} = I_n - H^\top (I_m + H H^\top)^{-1} H$ by the Woodbury identity; restrict
    to
    $E$. -/)]
theorem sparseRate_eq_lambdaMin (H : Matrix m ι ℝ) (E : Set ι) [DecidablePred (· ∈ E)]
    [DecidableEq m] (hE : E.Nonempty) :
    sparseRate H E =
      ((H.submatrix id (Subtype.val : E → ι))ᵀ * (1 + H * Hᵀ)⁻¹ *
      (H.submatrix id (Subtype.val : E → ι))).lambdaMin := by
  set G := (H.submatrix id (Subtype.val : E → ι))ᵀ * (1 + H * Hᵀ)⁻¹ *
      (H.submatrix id (Subtype.val : E → ι))
  have hP := posDef_one_add_transpose_mul_self H
  have hM : ((1 + Hᵀ * H)⁻¹).submatrix (Subtype.val : E → ι) (Subtype.val : E → ι) = 1 - G := by
    have hsub : ∀ A B : Matrix ι ι ℝ,
        (A - B).submatrix (Subtype.val : E → ι) (Subtype.val : E → ι) =
          A.submatrix (Subtype.val : E → ι) (Subtype.val : E → ι) -
            B.submatrix (Subtype.val : E → ι) (Subtype.val : E → ι) := fun _ _ => rfl
    rw [inv_one_add_transpose_mul_self, hsub, submatrix_one _ Subtype.val_injective,
      submatrix_mul _ _ _ id _ Function.bijective_id,
      submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id, ← transpose_submatrix]
  have hspec : spectrum ℝ (((1 + Hᵀ * H)⁻¹).submatrix (Subtype.val : E → ι)
      (Subtype.val : E → ι)) = (fun μ => 1 - μ) '' spectrum ℝ G := by
    rw [hM, ← Set.singleton_sub, spectrum.singleton_sub_eq, map_one]
  have : Nonempty E := hE.to_subtype
  have hMh : (((1 + Hᵀ * H)⁻¹).submatrix (Subtype.val : E → ι)
      (Subtype.val : E → ι)).IsHermitian := hP.inv.isHermitian.submatrix _
  have hne : (spectrum ℝ G).Nonempty := by
    have h := (⟨_, hMh.eigenvalues_mem_spectrum_real (Classical.arbitrary E)⟩ :
      (spectrum ℝ (((1 + Hᵀ * H)⁻¹).submatrix (Subtype.val : E → ι)
        (Subtype.val : E → ι))).Nonempty)
    rw [hspec] at h
    exact Set.Nonempty.of_image h
  have hanti : Antitone fun μ : ℝ => 1 - μ := fun a b hab => by simp only; linarith
  have hcont : Continuous fun μ : ℝ => 1 - μ := by fun_prop
  have h := hanti.map_csInf_of_continuousAt hcont.continuousAt hne G.finite_real_spectrum.bddBelow
  have hL : (((1 + Hᵀ * H)⁻¹).submatrix (Subtype.val : E → ι)
      (Subtype.val : E → ι)).lambdaMax = 1 - G.lambdaMin := by
    rw [lambdaMax, hspec, ← h, lambdaMin]
  simp only [sparseRate]
  rw [hL]
  ring

omit [DecidableEq ι] in
/-- A vector vanishing off `E` has at most `|E|` nonzero entries. -/
@[blueprint "lem:neural-sparse-card-support-le"
  (title := "Supports inside a set")
  (latexEnv := "lemma")
  (statement := /-- If $v_i = 0$ for $i \notin E$, then $v$ has at most $|E|$ nonzero entries. -/)
  (proof := /-- The support is contained in $E$. -/)]
theorem card_filter_ne_zero_le {E : Set ι} [DecidablePred (· ∈ E)] {v : ι → ℝ}
    (hv : (fun i => if i ∈ E then v i else 0) = v) :
    (Finset.univ.filter fun i => v i ≠ 0).card ≤ Fintype.card E := by
  rw [Fintype.card_subtype]
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  by_contra h
  have := congrFun hv i
  simp only [h, ite_false] at this
  exact hi this.symm

omit [DecidableEq ι] in
/-- If `‖Hv‖₂² ≥ (1 - δ_k)‖v‖₂²` for every `k`-sparse `v`, `δ_k < 1` and `1 ≤ |E| ≤ k`, then the
columns of `H` indexed by `E` are linearly independent.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 10.15. -/
@[blueprint "ctds:rem:neural-sparse-rank:rank"
  (title := "A restricted isometry bound gives the rank assumption")
  (latexEnv := "lemma")
  (statement := /-- If $1 \le |E| \le k$ and some $\delta_k < 1$ satisfies $\|Hv\|_2^2 \ge (1 -
    \delta_k) \|v\|_2^2$
    for every $v$ with at most $k$ nonzero entries, then $H_E^\top H_E \succeq (1 - \delta_k) I$, so
    $H_E$ has full column rank.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~10.15. -/)
  (proof := /-- Apply the inequality to vectors supported in $E$. -/)]
theorem linearIndependent_of_restrictedIsometry {H : Matrix m ι ℝ} {E : Set ι}
    [DecidablePred (· ∈ E)] {k : ℕ} {δ : ℝ} (hδ : δ < 1)
    (hrip : ∀ v : ι → ℝ, (Finset.univ.filter fun i => v i ≠ 0).card ≤ k →
      (1 - δ) * (v ⬝ᵥ v) ≤ (H *ᵥ v) ⬝ᵥ (H *ᵥ v))
    (hEk : Fintype.card E ≤ k) :
    LinearIndependent ℝ (fun i : E => Hᵀ i.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨v, hv1, hv2⟩ := exists_extension_of_subtype g
  have hHv : H *ᵥ v = 0 := by
    funext k
    have hk := congrFun hg k
    have hsum : (∑ c, g c • Hᵀ c.1) k = ∑ c : E, g c * H k c.1 := by
      rw [Finset.sum_apply]; simp
    rw [hsum, ← hv1, ← Finset.sum_subtype (Finset.univ.filter (· ∈ E)) (by simp)
      (fun i => v i * H k i), Finset.sum_filter] at hk
    simp only [mulVec, dotProduct, Pi.zero_apply]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hk
    have : (if i ∈ E then v i else 0) = v i := congrFun hv2 i
    split_ifs at this ⊢ with h
    · ring
    · rw [← this]; ring
  have h := hrip v ((card_filter_ne_zero_le hv2).trans hEk)
  rw [hHv, dotProduct_zero] at h
  have hv0 : v ⬝ᵥ v = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right h (by linarith)) (dotProduct_self_nonneg v)
  have hv : v = 0 := dotProduct_self_eq_zero.1 hv0
  intro i
  rw [← hv1, hv]
  rfl

/-- `‖H (I + HᵀH) w‖² ≤ (1 + ‖H‖²) (‖Hw‖² + ‖HᵀH w‖²)`. -/
@[blueprint "lem:neural-sparse-dotProduct-mulVec-one-add-le"
  (title := "A bound on the image of the weight matrix")
  (latexEnv := "lemma")
  (statement := /-- With $\Lambda = \lambda_{\max}(H^\top H)$, $\|H (I_n + H^\top H) w\|_2^2 \le (1
    + \Lambda)(\|H w\|_2^2 + \|H^\top H w\|_2^2)$ for every $w$. -/)
  (proof := /-- With $a = H w$, $\|H (I + H^\top H) w\|^2 = \|a\|^2 + 2 \|H^\top a\|^2 + \|H H^\top
    a\|^2$; $\|H H^\top a\|^2 \le \Lambda \|H^\top a\|^2$
    (\cref{lem:neural-sparse-dotProduct-mulVec-self-le-lambdaMax}) and Cauchy--Schwarz gives
    $\|H^\top a\|^2 \le \Lambda \|a\|^2$. -/)]
theorem dotProduct_mulVec_one_add_le (H : Matrix m ι ℝ) (w : ι → ℝ) :
    (H *ᵥ ((1 + Hᵀ * H) *ᵥ w)) ⬝ᵥ (H *ᵥ ((1 + Hᵀ * H) *ᵥ w)) ≤
      (1 + (Hᵀ * H).lambdaMax) *
        ((H *ᵥ w) ⬝ᵥ (H *ᵥ w) + ((Hᵀ * H) *ᵥ w) ⬝ᵥ ((Hᵀ * H) *ᵥ w)) := by
  set a := H *ᵥ w
  set L := (Hᵀ * H).lambdaMax
  have hL : 0 ≤ L := by
    refine lambdaMax_nonneg ?_
    have h := posSemidef_conjTranspose_mul_self H
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have e1 : H *ᵥ ((1 + Hᵀ * H) *ᵥ w) = a + H *ᵥ (Hᵀ *ᵥ a) := by
    rw [add_mulVec, one_mulVec, mulVec_add, ← mulVec_mulVec]
  have e2 : (Hᵀ * H) *ᵥ w = Hᵀ *ᵥ a := by rw [← mulVec_mulVec]
  rw [e1, e2]
  have hT : a ⬝ᵥ (H *ᵥ (Hᵀ *ᵥ a)) = (Hᵀ *ᵥ a) ⬝ᵥ (Hᵀ *ᵥ a) := by
    rw [← transpose_mulVec_dotProduct, dotProduct_comm]
  have hB := dotProduct_mulVec_self_le_lambdaMax H (Hᵀ *ᵥ a)
  have hCS : (a ⬝ᵥ (H *ᵥ (Hᵀ *ᵥ a))) ^ 2 ≤
      (a ⬝ᵥ a) * ((H *ᵥ (Hᵀ *ᵥ a)) ⬝ᵥ (H *ᵥ (Hᵀ *ᵥ a))) := by
    simp only [dotProduct]
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (H *ᵥ (Hᵀ *ᵥ a))
    simpa [sq] using this
  rw [hT] at hCS
  have hA := dotProduct_self_nonneg a
  have hT0 := dotProduct_self_nonneg (Hᵀ *ᵥ a)
  have hTL : (Hᵀ *ᵥ a) ⬝ᵥ (Hᵀ *ᵥ a) ≤ L * (a ⬝ᵥ a) := by
    rcases hT0.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · have : (Hᵀ *ᵥ a) ⬝ᵥ (Hᵀ *ᵥ a) * (Hᵀ *ᵥ a) ⬝ᵥ (Hᵀ *ᵥ a) ≤
          L * (a ⬝ᵥ a) * ((Hᵀ *ᵥ a) ⬝ᵥ (Hᵀ *ᵥ a)) := by nlinarith
      exact le_of_mul_le_mul_right this h0
  simp only [dotProduct_add, add_dotProduct]
  rw [hT, dotProduct_comm (H *ᵥ (Hᵀ *ᵥ a)) a, hT]
  nlinarith

/-- Under the restricted isometry bound, `c ≥ (1 - δ_k)/(1 + ‖H‖₂²)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 10.15. -/
@[blueprint "ctds:rem:neural-sparse-rank:bound"
  (title := "A restricted isometry bound on the local rate")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:rem:neural-sparse-rank:rank},
    $c \ge (1 - \delta_k)/(1 + \|H\|_2^2)$, with $\|H\|_2^2 = \lambda_{\max}(H^\top H)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~10.15. -/)
  (proof := /-- $(I_m + H H^\top)^{-1} \succeq I_m/(1 + \|H\|_2^2)$ and
    \cref{ctds:rem:neural-sparse-rank:formula}. -/)]
theorem sparseRate_ge_of_restrictedIsometry {H : Matrix m ι ℝ} {E : Set ι}
    [DecidablePred (· ∈ E)] {k : ℕ} {δ : ℝ} (hδ : δ < 1)
    (hrip : ∀ v : ι → ℝ, (Finset.univ.filter fun i => v i ≠ 0).card ≤ k →
      (1 - δ) * (v ⬝ᵥ v) ≤ (H *ᵥ v) ⬝ᵥ (H *ᵥ v))
    (hE₁ : 1 ≤ Fintype.card E) (hEk : Fintype.card E ≤ k) :
    (1 - δ) / (1 + (Hᵀ * H).lambdaMax) ≤ sparseRate H E := by
  have hP := posDef_one_add_transpose_mul_self H
  set M := ((1 + Hᵀ * H)⁻¹).submatrix (Subtype.val : E → ι) (Subtype.val : E → ι)
  set L := (Hᵀ * H).lambdaMax
  have hL : 0 ≤ L := by
    refine lambdaMax_nonneg ?_
    have h := posSemidef_conjTranspose_mul_self H
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  set κ := (1 - δ) / (1 + L)
  have hκ : κ * (1 + L) = 1 - δ := div_mul_cancel₀ _ (by linarith)
  have : Nonempty E := Fintype.card_pos_iff.1 hE₁
  have hMh : M.IsHermitian := hP.inv.isHermitian.submatrix _
  have hne : (spectrum ℝ M).Nonempty :=
    ⟨_, hMh.eigenvalues_mem_spectrum_real (Classical.arbitrary E)⟩
  have hle : M.lambdaMax ≤ 1 - κ := by
    rw [lambdaMax_le_iff hne]
    intro μ hμ
    obtain ⟨z, hz, hMz⟩ := (mem_spectrum_iff_exists_eigenpair M μ).1 hμ
    obtain ⟨v, hv1, hv2⟩ := exists_extension_of_subtype z
    have h1 := submatrix_dotProduct_mulVec ((1 + Hᵀ * H)⁻¹) E v
    rw [hv1, hv2, hMz, dotProduct_smul, smul_eq_mul] at h1
    have h2 := submatrix_dotProduct_mulVec 1 E v
    rw [submatrix_one _ Subtype.val_injective, one_mulVec, one_mulVec, hv1, hv2] at h2
    have h3 := dotProduct_self_eq_inv H v
    have h4 := dotProduct_mulVec_one_add_le H ((1 + Hᵀ * H)⁻¹ *ᵥ v)
    rw [mulVec_inv_mulVec hP] at h4
    have h5 := hrip v ((card_filter_ne_zero_le hv2).trans hEk)
    have hpos : 0 < z ⬝ᵥ z :=
      lt_of_le_of_ne (dotProduct_self_nonneg z) fun h => hz (dotProduct_self_eq_zero.1 h.symm)
    set D := (H *ᵥ ((1 + Hᵀ * H)⁻¹ *ᵥ v)) ⬝ᵥ (H *ᵥ ((1 + Hᵀ * H)⁻¹ *ᵥ v)) +
      ((Hᵀ * H) *ᵥ ((1 + Hᵀ * H)⁻¹ *ᵥ v)) ⬝ᵥ ((Hᵀ * H) *ᵥ ((1 + Hᵀ * H)⁻¹ *ᵥ v))
    have hD : κ * (v ⬝ᵥ v) ≤ D := by
      have : (1 + L) * (κ * (v ⬝ᵥ v)) ≤ (1 + L) * D := by nlinarith
      exact le_of_mul_le_mul_left this (by linarith)
    have : μ * (z ⬝ᵥ z) ≤ (1 - κ) * (z ⬝ᵥ z) := by nlinarith
    exact le_of_mul_le_mul_right this hpos
  simp only [sparseRate]
  linarith

/-! ### The Euclidean rate on a fixed support -/

/-- **Local Euclidean rate**: at a strictly complementary minimizer with support `E`, if `H_E` has
full column rank and `β = ‖Π_E H_{Eᶜ}‖₂ < 2`, the network is strongly infinitesimally contracting
in `ℓ₂` near the minimizer with rate `c₂ = (1 + ν - √((1 - ν)² + νβ²))/2`,
`ν = λ_min(H_EᵀH_E)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.16 (i). -/
@[blueprint "ctds:ex:neural-sparse-Euclidean:rate"
  (title := "The Euclidean local rate on a fixed support")
  (latexEnv := "lemma")
  (statement := /-- At a strictly complementary minimizer $x^\star$ with support the equicorrelation
    set $E$, with
    $E$ and its complement nonempty and $H_E$ of full column rank, let
    $\nu = \lambda_{\min}(H_E^\top H_E)$ and $\beta = \|\Pi_E H_{E^c}\|_2$, with
    $\Pi_E = H_E (H_E^\top H_E)^{-1} H_E^\top$.  If $\beta < 2$, the network is strongly
    infinitesimally contracting in the $\ell_2$ norm on a neighborhood of $x^\star$ with rate
    $c_2 = \frac12 (1 + \nu - \sqrt{(1 - \nu)^2 + \nu \beta^2})$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.16 (i). -/)
  (proof := /-- Near $x^\star$ the slopes are $1$ on $E$ and $0$ off $E$; the symmetric part of the
    resulting constant Jacobian is a $2 \times 2$ block matrix whose largest eigenvalue is $-c_2$.
    -/)]
theorem exists_nhds_oneSidedLipschitz_sparseField_le (V : SparseVariant) {H : Matrix m ι ℝ}
    {b : m → ℝ} {lam : ℝ} (hlam : 0 < lam) {xs : ι → ℝ} (hxs : xs ∈ V.domain)
    (hmin : IsMinOn (sparseCost H b lam) V.domain xs)
    (hsupp : {i | xs i ≠ 0} = equicorrelationSet V H b lam xs)
    (hEne : (equicorrelationSet V H b lam xs).Nonempty)
      (hEc : (equicorrelationSet V H b lam xs)ᶜ.Nonempty)
      [DecidablePred (· ∈ equicorrelationSet V H b lam xs)]
    (hrank : LinearIndependent ℝ (fun i : equicorrelationSet V H b lam xs => Hᵀ i.1))
    {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ : β ^ 2 = (((H.submatrix id (Subtype.val : equicorrelationSet V H b lam xs → ι)) *
      ((H.submatrix id (Subtype.val : equicorrelationSet V H b lam xs → ι))ᵀ * H.submatrix id
        (Subtype.val : equicorrelationSet V H b lam xs → ι))⁻¹ *
      (H.submatrix id (Subtype.val : equicorrelationSet V H b lam xs → ι))ᵀ * H.submatrix id
        (Subtype.val : ((equicorrelationSet V H b lam xs)ᶜ : Set ι) → ι))ᵀ *
      ((H.submatrix id (Subtype.val : equicorrelationSet V H b lam xs → ι)) *
      ((H.submatrix id (Subtype.val : equicorrelationSet V H b lam xs → ι))ᵀ * H.submatrix id
        (Subtype.val : equicorrelationSet V H b lam xs → ι))⁻¹ *
      (H.submatrix id (Subtype.val : equicorrelationSet V H b lam xs → ι))ᵀ * H.submatrix id
        (Subtype.val : ((equicorrelationSet V H b lam xs)ᶜ : Set ι) → ι))).lambdaMax)
    (hβ2 : β < 2) :
    ∃ U ∈ nhds xs, (VectorNorm.lpNorm ℝ 2).oneSidedLipschitz U (sparseField V H b lam) ≤
      ((-((1 + ((H.submatrix id (Subtype.val : equicorrelationSet V H b lam xs → ι))ᵀ *
          H.submatrix id (Subtype.val : equicorrelationSet V H b lam xs → ι)).lambdaMin -
        √((1 - ((H.submatrix id (Subtype.val : equicorrelationSet V H b lam xs → ι))ᵀ *
          H.submatrix id (Subtype.val : equicorrelationSet V H b lam xs → ι)).lambdaMin) ^ 2 +
          ((H.submatrix id (Subtype.val : equicorrelationSet V H b lam xs → ι))ᵀ *
            H.submatrix id (Subtype.val : equicorrelationSet V H b lam xs → ι)).lambdaMin * β ^ 2))
              / 2) : ℝ) : EReal) := by
  sorry

/-- For `H = [1 ε]`, the network written entrywise. -/
@[blueprint "lem:neural-sparse-example-two-apply"
  (title := "The network for a two-variable example")
  (latexEnv := "lemma")
  (statement := /-- For the LASSO with $H = [1\ \varepsilon]$, $b \in \mathbb{R}$ and
    $x \in \mathbb{R}^2$,
    $F(x) = \bigl(-x_1 + \operatorname{soft}_\lambda(b - \varepsilon x_2),\,
    -x_2 + \operatorname{soft}_\lambda(x_2 + \varepsilon (b - x_1 - \varepsilon x_2))\bigr)$. -/)
  (proof := /-- Expand $x + H^\top (b - Hx)$ entrywise. -/)]
theorem sparseField_example_two_apply {ε lam bb : ℝ} (x : Fin 2 → ℝ) :
    sparseField .lasso !![(1 : ℝ), ε] ![bb] lam x =
      ![-x 0 + softThreshold lam (bb - ε * x 1),
        -x 1 + softThreshold lam (x 1 + ε * (bb - (x 0 + ε * x 1)))] := by
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, sparseField_apply, SparseVariant.activation, mulVec,
      dotProduct, Finset.univ_unique, Fin.default_eq_zero, transpose_apply, of_apply, cons_val',
      cons_val_zero, cons_val_fin_one, cons_mulVec, Fin.sum_univ_two, one_mul, cons_val_one,
      empty_mulVec, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_singleton,
      one_smul, smul_add, Nat.succ_eq_add_one, Nat.reduceAdd, add_right_inj]
    ring_nf
  · simp [sparseField_apply, SparseVariant.activation, mulVec, dotProduct, Fin.sum_univ_two]

/-- For `H = [1 ε]`, `0 < ε < 1` and `b > λ > 0`, the minimizer is `(b - λ, 0)`. -/
@[blueprint "lem:neural-sparse-example-eq-of-isMinOn"
  (title := "The minimizer of a two-variable example")
  (latexEnv := "lemma")
  (statement := /-- For the LASSO with $H = [1\ \varepsilon]$, $0 < \varepsilon < 1$ and
    $b > \lambda > 0$, every
    minimizer equals $(b - \lambda, 0)$. -/)
  (proof := /-- The point $(b - \lambda, 0)$ is an equilibrium of the network, hence a minimizer,
    so every
    minimizer has the same image under $H$; a nonzero second entry would give correlation
    $\varepsilon \lambda = \lambda$. -/)]
theorem eq_of_isMinOn_sparseCost_example {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    {lam bb : ℝ} (hlam : 0 < lam) (hb : lam < bb) {xs : Fin 2 → ℝ}
    (hmin : IsMinOn (sparseCost !![(1 : ℝ), ε] ![bb] lam) univ xs) :
    xs = ![bb - lam, 0] := by
  have hs : ∀ w : ℝ, lam ≤ w → softThreshold lam w = w - lam := fun w hw => by
    rw [softThreshold_eq_max_add_min hlam.le, max_eq_left (by linarith), min_eq_right (by linarith)]
    ring
  have hF0 : sparseField .lasso !![(1 : ℝ), ε] ![bb] lam ![bb - lam, 0] = 0 := by
    rw [sparseField_example_two_apply]
    funext i
    fin_cases i
    · simp [hs bb hb.le]
    · simp only [Fin.mk_one, Fin.isValue, cons_val_one, cons_val_fin_one, cons_val_zero,
        Pi.zero_apply]
      rw [softThreshold_eq_zero_of_abs_le]
      · ring
      · rw [abs_le]; constructor <;> nlinarith [hε.1, hε.2]
  have hx0 := ((sparseField_eq_zero_iff .lasso hlam _).1 hF0).2
  have hH := mulVec_eq_of_isMinOn .lasso hlam (mem_univ _) hmin (mem_univ _) hx0
  have hH0 := congrFun hH 0
  simp only [mulVec, dotProduct, Fin.isValue, of_apply, cons_val', cons_val_fin_one,
    Fin.sum_univ_two, cons_val_zero, one_mul, cons_val_one, mul_zero, add_zero] at hH0
  have h1 : xs 1 = 0 := by
    by_contra h
    have hc := correlation_eq_of_ne_zero .lasso hlam (mem_univ _) hmin h
    simp only [SparseVariant.correlation] at hc
    rw [hH] at hc
    simp only [mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      transpose_apply, of_apply, cons_val', cons_val_one, cons_val_fin_one, mulVec_cons,
      Nat.succ_eq_add_one, Nat.reduceAdd, zero_smul, mulVec_empty, add_zero, Pi.sub_apply,
      Pi.smul_apply, Function.comp_apply, head_cons, smul_eq_mul, mul_one, sub_sub_cancel,
      Finset.sum_const, Finset.card_singleton, one_smul, abs_mul, abs_of_pos hε.1,
      abs_of_pos hlam] at hc
    nlinarith [hε.2]
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, cons_val_zero]
    rw [h1] at hH0; linarith
  · simp [h1]

/-- For `H = [1 ε]`, `0 < ε < 1` and `b > λ`, no rate larger than `c₂ = 1 - ε/2` holds near the
minimizer in `ℓ₂`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.16 (ii). -/
@[blueprint "ctds:ex:neural-sparse-Euclidean:sharp"
  (title := "The Euclidean rate is sharp")
  (latexEnv := "lemma")
  (statement := /-- For the LASSO with $H = [1\ \varepsilon]$, $0 < \varepsilon < 1$ and $b >
    \lambda$, the rate
    $c_2 = 1 - \varepsilon/2$ of \cref{ctds:ex:neural-sparse-Euclidean:rate} is the largest rate of
    strong infinitesimal contractivity in $\ell_2$ on a neighborhood of the minimizer.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.16 (ii). -/)
  (proof := /-- The Jacobian near $x^\star$ is constant, and the largest eigenvalue of its symmetric
    part
    is $-(1 - \varepsilon/2)$. -/)]
theorem le_of_oneSidedLipschitz_sparseField_example {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    {lam bb : ℝ} (hlam : 0 < lam) (hb : lam < bb) {xs : Fin 2 → ℝ}
    (hmin : IsMinOn (sparseCost !![(1 : ℝ), ε] ![bb] lam) univ xs) {c : ℝ}
    (hc : ∃ U ∈ nhds xs, (VectorNorm.lpNorm ℝ 2).oneSidedLipschitz U
      (sparseField .lasso !![(1 : ℝ), ε] ![bb] lam) ≤ ((-c : ℝ) : EReal)) :
    c ≤ 1 - ε / 2 := by
  obtain ⟨U, hU, hosl⟩ := hc
  have hxs := eq_of_isMinOn_sparseCost_example hε hlam hb hmin
  rw [← VectorNorm.weightedEuclidean_one, VectorNorm.oneSidedLipschitz_weightedEuclidean_le_iff]
    at hosl
  have hcurve : Filter.Tendsto (fun t : ℝ => xs + t • ![(1 : ℝ), -1]) (nhdsWithin 0 (Ioi 0))
      (nhds xs) := by
    have hcont : Continuous fun t : ℝ => xs + t • ![(1 : ℝ), -1] := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨hxU, htl⟩, ht⟩ := (((hcurve.eventually hU).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < lam / 2 by positivity))).and self_mem_nhdsWithin).exists
  have ht0 : (0 : ℝ) < t := ht
  have key := hosl _ hxU xs (mem_of_mem_nhds hU)
  have hs : ∀ w : ℝ, lam ≤ w → softThreshold lam w = w - lam := fun w hw => by
    rw [softThreshold_eq_max_add_min hlam.le, max_eq_left (by linarith), min_eq_right (by linarith)]
    ring
  rw [sparseField_example_two_apply, sparseField_example_two_apply, hxs] at key
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, smul_cons, smul_eq_mul, mul_one, mul_neg,
    Matrix.smul_empty, Fin.isValue, Pi.add_apply, cons_val_zero, neg_add_rev, neg_sub, cons_val_one,
    cons_val_fin_one, zero_add, sub_neg_eq_add, neg_neg, mul_zero, sub_zero, neg_zero, add_zero,
    sub_sub_cancel, sub_cons, head_cons, tail_cons, sub_self, zero_empty, add_cons, empty_add_empty,
    add_sub_cancel_left, one_mulVec, dotProduct_cons, dotProduct_of_isEmpty, neg_mul,
    add_neg_le_iff_le_add, le_neg_add_iff_add_le] at key
  have hε0 := hε.1
  have hε1 := hε.2
  have htl2 := htl.2
  have p1 := mul_pos hε0 ht0
  have p2 := mul_pos hε0 hlam
  have p3 := mul_lt_mul_of_pos_right hε1 ht0
  have p4 := mul_lt_mul_of_pos_right hε1 hlam
  have p5 := mul_lt_mul_of_pos_right hε1 p1
  have p6 := mul_pos hε0 p1
  rw [hs _ (by nlinarith), hs _ hb.le,
    softThreshold_eq_zero_of_abs_le (abs_le.2 ⟨by nlinarith, by nlinarith⟩),
    softThreshold_eq_zero_of_abs_le (abs_le.2 ⟨by nlinarith, by nlinarith⟩)] at key
  have h2 : c * (2 * t ^ 2) ≤ (1 - ε / 2) * (2 * t ^ 2) := by nlinarith
  exact le_of_mul_le_mul_right h2 (by positivity)

/-- Each entry is bounded by the `(1 + HᵀH)`-weighted Euclidean norm. -/
@[blueprint "lem:neural-sparse-abs-apply-le-weightedEuclidean"
  (title := "Entries bounded by the weighted norm")
  (latexEnv := "lemma")
  (statement := /-- For $P = I_n + H^\top H$, $v \in \mathbb{R}^n$ and each index $i$,
    $|v_i| \le \|v\|_{2,P^{1/2}}$. -/)
  (proof := /-- $v^\top P v = \|v\|_2^2 + \|Hv\|_2^2 \ge v_i^2$. -/)]
theorem abs_apply_le_weightedEuclidean {H : Matrix m ι ℝ} (hP : (1 + Hᵀ * H).PosDef)
    (v : ι → ℝ) (i : ι) : |v i| ≤ VectorNorm.weightedEuclidean hP v := by
  have h1 : v ⬝ᵥ ((1 + Hᵀ * H) *ᵥ v) = v ⬝ᵥ v + (H *ᵥ v) ⬝ᵥ (H *ᵥ v) := by
    rw [add_mulVec, one_mulVec, dotProduct_add, ← mulVec_mulVec, dotProduct_comm v (Hᵀ *ᵥ _),
      transpose_mulVec_dotProduct]
  have h2 : v i ^ 2 ≤ v ⬝ᵥ v := by
    simp only [dotProduct, ← sq]
    exact Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg (v j))
      (Finset.mem_univ i)
  have h3 : v i ^ 2 ≤ VectorNorm.weightedEuclidean hP v ^ 2 := by
    rw [VectorNorm.weightedEuclidean_sq, h1]
    linarith [dotProduct_self_nonneg (H *ᵥ v)]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (apply_nonneg (VectorNorm.weightedEuclidean hP) v)]
  exact Real.sqrt_le_sqrt h3

/-- Along a trajectory, the weighted distance to a minimizer does not increase. -/
@[blueprint "lem:neural-sparse-dist-le"
  (title := "The distance to a minimizer does not increase")
  (latexEnv := "lemma")
  (statement := /-- For a minimizer $x^\star$ and a trajectory $x$ on $[0, \infty)$,
    $\|x(t) - x^\star\|_{2,P^{1/2}} \le \|x(0) - x^\star\|_{2,P^{1/2}}$ for $t \ge 0$. -/)
  (proof := /-- The upper right Dini derivative of the distance is nonpositive; apply the comparison
    lemma with rate zero. -/)]
theorem dist_le_of_isTrajectoryOn (V : SparseVariant) {H : Matrix m ι ℝ} {b : m → ℝ} {lam : ℝ}
    (hlam : 0 < lam) {xs : ι → ℝ} (hxs : xs ∈ V.domain)
    (hmin : IsMinOn (sparseCost H b lam) V.domain xs) (hP : (1 + Hᵀ * H).PosDef)
    {x : ℝ → ι → ℝ} (hx :
        (ContinuousSystem.timeInvariant (fun z _ => sparseField V H b lam z)
          fun _ _ => ()).IsTrajectoryOn (fun _ => ()) x (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    VectorNorm.weightedEuclidean hP (x t - xs) ≤ VectorNorm.weightedEuclidean hP (x 0 - xs) := by
  classical
  obtain ⟨ρ, hρ0, hρR⟩ := EReal.lt_iff_exists_real_btwn.1 (sparseRadius_pos V hlam hxs hmin)
  have hc := (sparseRate_mem_Icc H (equicorrelationSet V H b lam xs)).1
  have h := le_mul_exp_of_diniDerivRight_le (K := 0) (a := 0) (b := t)
    ((continuousOn_dist_of_isTrajectoryOn hP hx xs).mono Icc_subset_Ici_self)
    (fun τ hτ => (diniDerivRight_dist_le V hlam hxs hmin hP (EReal.coe_pos.1 hρ0) hρR.le hx
      hτ.1).trans (EReal.coe_le_coe_iff.2 (by
        rw [zero_mul, neg_nonpos]
        exact mul_nonneg hc (le_min (apply_nonneg _ _) (EReal.coe_pos.1 hρ0).le))))
    t ⟨ht, le_rfl⟩
  simpa using h

/-- A bound on the Euclidean norm of the solution of a `2 × 2` Jordan-block system. -/
@[blueprint "lem:neural-sparse-example-sqrt-le"
  (title := "A bound for a Jordan-block solution")
  (latexEnv := "lemma")
  (statement := /-- For $\varepsilon > 0$, $c' < 1$, $t \ge 0$ and $a, b \in \mathbb{R}$,
    $\sqrt{(e^{-t}(a - \varepsilon b t))^2 + (e^{-t} b)^2} \le
    \sqrt2 \, (1 + \varepsilon/(1 - c')) \, e^{-c' t} \sqrt{a^2 + b^2}$. -/)
  (proof := /-- Bound the left side by $e^{-t}(|a| + |b| + \varepsilon t |b|)$, then use
    $|a| + |b| \le \sqrt2 \sqrt{a^2 + b^2}$, $e^{-t} \le e^{-c' t}$ and
    $(1 - c') t e^{-t} \le e^{-c' t}$. -/)]
theorem sqrt_example_le {ε c' t : ℝ} (hε0 : 0 < ε) (hc' : c' < 1) (ht : 0 ≤ t) (a b : ℝ) :
    √((Real.exp (-t) * (a - ε * b * t)) ^ 2 + (Real.exp (-t) * b) ^ 2) ≤
      √2 * (1 + ε / (1 - c')) * Real.exp (-c' * t) * √(a ^ 2 + b ^ 2) := by
  have ha : 0 < 1 - c' := by linarith
  set E := Real.exp (-t) with hE
  set F := Real.exp (-c' * t) with hF
  have hE0 : 0 < E := Real.exp_pos _
  have hF0 : 0 < F := Real.exp_pos _
  set r := √(a ^ 2 + b ^ 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have habs : |a - ε * b * t| ≤ |a| + ε * t * |b| := by
    calc |a - ε * b * t| ≤ |a| + |ε * b * t| := abs_sub _ _
      _ = |a| + ε * t * |b| := by
        rw [abs_mul, abs_mul, abs_of_pos hε0, abs_of_nonneg ht]; ring
  have hnn : 0 ≤ |a| + ε * t * |b| :=
    add_nonneg (abs_nonneg a) (mul_nonneg (mul_nonneg hε0.le ht) (abs_nonneg b))
  have hq : (a - ε * b * t) ^ 2 ≤ (|a| + ε * t * |b|) ^ 2 :=
    sq_le_sq.2 (by rw [abs_of_nonneg hnn]; exact habs)
  have hS : √((E * (a - ε * b * t)) ^ 2 + (E * b) ^ 2) ≤ E * (|a| + |b| + ε * t * |b|) := by
    refine le_trans (Real.sqrt_le_sqrt ?_) (le_of_eq (Real.sqrt_sq
      (mul_nonneg hE0.le (by linarith [abs_nonneg b]))))
    have h1 := mul_le_mul_of_nonneg_left hq (sq_nonneg E)
    have h2 : 0 ≤ E ^ 2 * ((|a| + ε * t * |b|) * |b|) :=
      mul_nonneg (sq_nonneg E) (mul_nonneg hnn (abs_nonneg b))
    nlinarith [sq_abs b]
  have hs2 : 1 ≤ √2 := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 by norm_num)
    rwa [Real.sqrt_one] at this
  have hab : |a| + |b| ≤ √2 * r := by
    rw [hr, ← Real.sqrt_mul (by norm_num)]
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  have hbr : |b| ≤ r := Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg a))
  have hEF : E ≤ F := Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_right hc'.le ht])
  have htE : t * E ≤ F / (1 - c') := by
    rw [le_div_iff₀ ha]
    have h1 := Real.add_one_le_exp ((1 - c') * t)
    have h2 : E * Real.exp ((1 - c') * t) = F := by
      rw [hE, hF, ← Real.exp_add]; ring_nf
    linarith [mul_le_mul_of_nonneg_left h1 hE0.le]
  have k1 : E * (|a| + |b|) ≤ F * (√2 * r) :=
    mul_le_mul hEF hab (by positivity) hF0.le
  have k2 : t * E * |b| ≤ F / (1 - c') * r :=
    mul_le_mul htE hbr (abs_nonneg _) (by positivity)
  have hq0 : 0 ≤ ε / (1 - c') := by positivity
  have k3 := mul_le_mul_of_nonneg_left hs2 (mul_nonneg (mul_nonneg hq0 hF0.le) hr0)
  have k4 := mul_le_mul_of_nonneg_left k2 hε0.le
  calc √((E * (a - ε * b * t)) ^ 2 + (E * b) ^ 2) ≤ E * (|a| + |b| + ε * t * |b|) := hS
    _ ≤ F * (√2 * r) + ε * (F / (1 - c') * r) := by linarith
    _ ≤ √2 * (1 + ε / (1 - c')) * F * r := by
      have : ε * (F / (1 - c') * r) = ε / (1 - c') * F * r := by ring
      linarith

/-- For `H = [1 ε]`, the network is affine near `(b - λ, 0)`. -/
@[blueprint "lem:neural-sparse-example-affine"
  (title := "A two-variable example is affine near its minimizer")
  (latexEnv := "lemma")
  (statement := /-- For the LASSO with $H = [1\ \varepsilon]$, $0 < \varepsilon < 1$ and
    $\lambda > 0$, if
    $\eta \le (1 - \varepsilon)\lambda/3$, $\varepsilon \eta \le b - \lambda$,
    $|x_1 - (b - \lambda)| < \eta$ and $|x_2| < \eta$, then
    $F(x) = (-(x_1 - (b - \lambda)) - \varepsilon x_2, -x_2)$. -/)
  (proof := /-- The first activation input is at least $\lambda$ and the second lies in
    $[-\lambda, \lambda]$. -/)]
theorem sparseField_example_eq_of_abs_lt {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) {lam bb : ℝ}
    (hlam : 0 < lam) {η : ℝ} (hη1 : η ≤ (1 - ε) * lam / 3) (hη2 : ε * η ≤ bb - lam)
    {y : Fin 2 → ℝ} (h0 : |y 0 - (bb - lam)| < η) (h1 : |y 1| < η) :
    sparseField .lasso !![(1 : ℝ), ε] ![bb] lam y = ![-(y 0 - (bb - lam)) - ε * y 1, -y 1] := by
  have hε0 := hε.1
  have hε1 := hε.2
  have hs : ∀ w : ℝ, lam ≤ w → softThreshold lam w = w - lam := fun w hw => by
    rw [softThreshold_eq_max_add_min hlam.le, max_eq_left (by linarith), min_eq_right (by linarith)]
    ring
  rw [abs_lt] at h0 h1
  have p1 : ε * y 1 < ε * η := mul_lt_mul_of_pos_left h1.2 hε0
  have p2 : -(ε * η) < ε * y 1 := by nlinarith
  have p3 : ε * (y 0 - (bb - lam)) < ε * η := mul_lt_mul_of_pos_left h0.2 hε0
  have p4 : -(ε * η) < ε * (y 0 - (bb - lam)) := by nlinarith
  have p5 : ε ^ 2 * y 1 < ε ^ 2 * η := mul_lt_mul_of_pos_left h1.2 (by positivity)
  have p6 : -(ε ^ 2 * η) < ε ^ 2 * y 1 := by nlinarith
  have p7 : ε * η < η := by nlinarith
  have p8 : ε ^ 2 * η < η := by nlinarith
  have p9 : ε * lam < lam := by nlinarith
  rw [sparseField_example_two_apply, hs _ (by nlinarith),
    softThreshold_eq_zero_of_abs_le (abs_le.2 ⟨by nlinarith, by nlinarith⟩)]
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, cons_val_zero]; ring
  · simp only [Fin.mk_one, Fin.isValue, cons_val_one, cons_val_fin_one]; ring

/-- For each `c' < 1`, trajectories near the minimizer satisfy a uniform estimate
`‖x(t) - x⋆‖₂ ≤ κ e^{-c't} ‖x(0) - x⋆‖₂`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.16 (ii). -/
@[blueprint "ctds:ex:neural-sparse-Euclidean:sharp:estimate"
  (title := "Exponential estimates below rate one")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:ex:neural-sparse-Euclidean:sharp}, for each $c' <
    1$ there is
    $\kappa$ such that $\|x(t) - x^\star\|_2 \le \kappa e^{-c' t} \|x(0) - x^\star\|_2$ for all
    $t \ge 0$, uniformly over initial conditions in a small neighborhood of $x^\star$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.16 (ii). -/)
  (proof := /-- Near $x^\star$ the network is linear with a Hurwitz matrix whose eigenvalues are
    $-1$
    and $-1$. -/)]
theorem exists_estimate_sparseField_example {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    {lam bb : ℝ} (hlam : 0 < lam) (hb : lam < bb) {xs : Fin 2 → ℝ}
    (hmin : IsMinOn (sparseCost !![(1 : ℝ), ε] ![bb] lam) univ xs) {c' : ℝ} (hc' : c' < 1) :
    ∃ κ : ℝ, ∃ U ∈ nhds xs, ∀ x : ℝ → Fin 2 → ℝ,
      (ContinuousSystem.timeInvariant (fun z _ => sparseField .lasso !![(1 : ℝ), ε] ![bb] lam z)
          fun _ _ => ()).IsTrajectoryOn (fun _ => ()) x (Ici 0) →
      x 0 ∈ U → ∀ t, 0 ≤ t →
        (VectorNorm.lpNorm ℝ 2) (x t - xs) ≤
          κ * Real.exp (-c' * t) * (VectorNorm.lpNorm ℝ 2) (x 0 - xs) := by
  have hε0 := hε.1
  have hε1 := hε.2
  obtain rfl := eq_of_isMinOn_sparseCost_example hε hlam hb hmin
  have hP := posDef_one_add_transpose_mul_self (!![(1 : ℝ), ε] : Matrix (Fin 1) (Fin 2) ℝ)
  set N := VectorNorm.weightedEuclidean hP
  set η := min ((1 - ε) * lam / 3) ((bb - lam) / ε)
  have hη : 0 < η := lt_min (by nlinarith) (div_pos (by linarith) hε0)
  have hη1 : η ≤ (1 - ε) * lam / 3 := min_le_left _ _
  have hη2 : ε * η ≤ bb - lam := by
    have := min_le_right ((1 - ε) * lam / 3) ((bb - lam) / ε)
    rw [le_div_iff₀ hε0] at this; linarith
  have hreg : ∀ y : Fin 2 → ℝ, N (y - ![bb - lam, 0]) < η →
      sparseField .lasso !![(1 : ℝ), ε] ![bb] lam y =
        ![-(y 0 - (bb - lam)) - ε * y 1, -y 1] := by
    intro y hy
    refine sparseField_example_eq_of_abs_lt hε hlam hη1 hη2 ?_ ?_
    · have := abs_apply_le_weightedEuclidean hP (y - ![bb - lam, 0]) 0
      simp only [Pi.sub_apply, Fin.isValue, cons_val_zero] at this
      linarith
    · have := abs_apply_le_weightedEuclidean hP (y - ![bb - lam, 0]) 1
      simp only [Pi.sub_apply, Fin.isValue, cons_val_one, cons_val_fin_one, sub_zero] at this
      linarith
  have hNc : Continuous fun y : Fin 2 → ℝ => N (y - ![bb - lam, 0]) :=
    ((WithVectorNorm.continuousLinearEquiv N).continuous.comp
      (continuous_id.sub continuous_const)).norm
  refine ⟨√2 * (1 + ε / (1 - c')), {y | N (y - ![bb - lam, 0]) < η},
    (isOpen_lt hNc continuous_const).mem_nhds
      (by change N (_ - _) < η; rw [sub_self, map_zero]; exact hη), fun x hx hx0 t ht => ?_⟩
  have ha : 0 < 1 - c' := by linarith
  have hF : ∀ τ, 0 ≤ τ → sparseField .lasso !![(1 : ℝ), ε] ![bb] lam (x τ) =
      ![-(x τ 0 - (bb - lam)) - ε * x τ 1, -x τ 1] := fun τ hτ =>
    hreg _ ((dist_le_of_isTrajectoryOn .lasso hlam (mem_univ _) hmin hP hx hτ).trans_lt hx0)
  have hcont : ContinuousOn x (Ici 0) := hx.continuousOn ordConnected_Ici
  have hcomp : ∀ i, ∀ τ, 0 ≤ τ → HasDerivWithinAt (fun s => x s i)
      (sparseField .lasso !![(1 : ℝ), ε] ![bb] lam (x τ) i) (Ici τ) τ := fun i τ hτ =>
    hasDerivWithinAt_pi.1
      (hasDerivWithinAt_of_isTrajectoryOn (continuous_sparseField .lasso _ _ hlam.le) hx hτ) i
  have he1 : ∀ τ, 0 ≤ τ → Real.exp τ * x τ 1 = x 0 1 := by
    intro τ hτ
    have h := constant_of_has_deriv_right_zero (f := fun s => Real.exp s * x s 1) (a := 0)
      (b := τ) (Real.continuous_exp.continuousOn.mul
        ((continuous_apply 1).comp_continuousOn (hcont.mono Icc_subset_Ici_self)))
      (fun s hs => by
        have h := (Real.hasDerivAt_exp s).hasDerivWithinAt.mul (hcomp 1 s hs.1)
        rw [hF s hs.1] at h
        convert h using 1
        simp only [Fin.isValue, cons_val_one, cons_val_fin_one]
        ring) τ ⟨hτ, le_rfl⟩
    simpa using h
  have he0 : ∀ τ, 0 ≤ τ →
      Real.exp τ * (x τ 0 - (bb - lam)) + ε * x 0 1 * τ = x 0 0 - (bb - lam) := by
    intro τ hτ
    have h := constant_of_has_deriv_right_zero
      (f := fun s => Real.exp s * (x s 0 - (bb - lam)) + ε * x 0 1 * s) (a := 0)
      (b := τ) ((Real.continuous_exp.continuousOn.mul
        (((continuous_apply 0).comp_continuousOn (hcont.mono Icc_subset_Ici_self)).sub
          continuousOn_const)).add (continuousOn_const.mul continuousOn_id))
      (fun s hs => by
        have h := ((Real.hasDerivAt_exp s).hasDerivWithinAt.mul
          ((hcomp 0 s hs.1).sub_const (bb - lam))).add
          ((hasDerivAt_id' s).hasDerivWithinAt.const_mul (ε * x 0 1))
        rw [hF s hs.1] at h
        convert h using 1
        have := he1 s hs.1
        simp only [Fin.isValue, cons_val_zero]
        linear_combination ε * this) τ ⟨hτ, le_rfl⟩
    simpa using h
  have hnorm : ∀ v : Fin 2 → ℝ, VectorNorm.lpNorm ℝ 2 v = √(v 0 ^ 2 + v 1 ^ 2) := by
    intro v
    rw [VectorNorm.lpNorm_two_apply, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
  have hEe : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have hx1 : x t 1 = Real.exp (-t) * x 0 1 := by
    rw [← he1 t ht, ← mul_assoc, hEe, one_mul]
  have hx0 : x t 0 - (bb - lam) = Real.exp (-t) * (x 0 0 - (bb - lam) - ε * x 0 1 * t) := by
    have h := he0 t ht
    calc x t 0 - (bb - lam) = Real.exp (-t) * (Real.exp t * (x t 0 - (bb - lam))) := by
          rw [← mul_assoc, hEe, one_mul]
      _ = _ := by rw [show Real.exp t * (x t 0 - (bb - lam)) =
          x 0 0 - (bb - lam) - ε * x 0 1 * t by linarith]
  rw [hnorm, hnorm]
  simp only [Pi.sub_apply, Fin.isValue, cons_val_zero, cons_val_one, cons_val_fin_one,
    sub_zero]
  rw [hx0, hx1]
  exact sqrt_example_le hε0 hc' ht _ _

/-- For `c' ≥ 1` no such uniform estimate holds.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.16 (ii). -/
@[blueprint "ctds:ex:neural-sparse-Euclidean:sharp:no-estimate"
  (title := "No uniform estimate at rate one")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:ex:neural-sparse-Euclidean:sharp}, no uniform
    estimate of the form
    of \cref{ctds:ex:neural-sparse-Euclidean:sharp:estimate} holds for $c' \ge 1$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.16 (ii). -/)
  (proof := /-- The linear part has a Jordan block for the eigenvalue $-1$, giving a factor $t
    e^{-t}$. -/)]
theorem not_exists_estimate_sparseField_example {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    {lam bb : ℝ} (hlam : 0 < lam) (hb : lam < bb) {xs : Fin 2 → ℝ}
    (hmin : IsMinOn (sparseCost !![(1 : ℝ), ε] ![bb] lam) univ xs) {c' : ℝ} (hc' : 1 ≤ c') :
    ¬ ∃ κ : ℝ, ∃ U ∈ nhds xs, ∀ x : ℝ → Fin 2 → ℝ,
      (ContinuousSystem.timeInvariant (fun z _ => sparseField .lasso !![(1 : ℝ), ε] ![bb] lam z)
          fun _ _ => ()).IsTrajectoryOn (fun _ => ()) x (Ici 0) →
      x 0 ∈ U → ∀ t, 0 ≤ t →
        (VectorNorm.lpNorm ℝ 2) (x t - xs) ≤
          κ * Real.exp (-c' * t) * (VectorNorm.lpNorm ℝ 2) (x 0 - xs) := by
  rintro ⟨κ, U, hU, hest⟩
  have hε0 := hε.1
  have hε1 := hε.2
  obtain rfl := eq_of_isMinOn_sparseCost_example hε hlam hb hmin
  have hcurve : Filter.Tendsto (fun δ : ℝ => ![bb - lam, δ]) (nhdsWithin 0 (Ioi 0))
      (nhds ![bb - lam, 0]) := by
    have hcont : Continuous fun δ : ℝ => ![bb - lam, δ] := by fun_prop
    exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hpos : 0 < min ((1 - ε) * lam / 2) ((bb - lam) / ε) :=
    lt_min (by nlinarith) (div_pos (by linarith) hε0)
  obtain ⟨δ, ⟨hδU, hδs⟩, hδ⟩ := (((hcurve.eventually hU).and
    (Ioo_mem_nhdsGT hpos)).and self_mem_nhdsWithin).exists
  have hδ0 : (0 : ℝ) < δ := hδ
  have hδ1 : δ ≤ (1 - ε) * lam / 2 := hδs.2.le.trans (min_le_left _ _)
  have hδ2 : ε * δ ≤ bb - lam := by
    have := hδs.2.le.trans (min_le_right _ _)
    rw [le_div_iff₀ hε0] at this; linarith
  have hs : ∀ w : ℝ, lam ≤ w → softThreshold lam w = w - lam := fun w hw => by
    rw [softThreshold_eq_max_add_min hlam.le, max_eq_left (by linarith), min_eq_right (by linarith)]
    ring
  have hderiv : ∀ t, 0 ≤ t →
      HasDerivAt (fun t => ![bb - lam - ε * δ * t * Real.exp (-t), δ * Real.exp (-t)])
        (sparseField .lasso !![(1 : ℝ), ε] ![bb] lam
          ![bb - lam - ε * δ * t * Real.exp (-t), δ * Real.exp (-t)]) t := by
    intro t ht
    have he : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have hte : t * Real.exp (-t) ≤ 1 := by
      have := Real.add_one_le_exp t
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos t)]; linarith
    have hE0 := Real.exp_pos (-t)
    have hE1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have q1 := mul_pos hδ0 hE0
    have q2 : 0 ≤ ε ^ 2 * δ * (t * Real.exp (-t)) :=
      mul_nonneg (mul_nonneg (sq_nonneg ε) hδ0.le) (mul_nonneg ht hE0.le)
    have q3 : ε ^ 2 * δ * (t * Real.exp (-t)) ≤ ε ^ 2 * δ := by
      have := mul_le_mul_of_nonneg_left hte (mul_nonneg (sq_nonneg ε) hδ0.le)
      linarith
    have q4 : δ * Real.exp (-t) ≤ δ := by nlinarith
    rw [sparseField_example_two_apply, hasDerivAt_pi]
    intro i
    fin_cases i
    · change HasDerivAt (fun τ => bb - lam - ε * δ * τ * Real.exp (-τ))
        (-(bb - lam - ε * δ * t * Real.exp (-t)) +
          softThreshold lam (bb - ε * (δ * Real.exp (-t)))) t
      have h0 := (((hasDerivAt_id' t).mul he).const_mul (ε * δ)).const_sub (bb - lam)
      rw [hs _ (by nlinarith)]
      convert h0 using 1
      · funext τ; simp only [Pi.mul_apply]; ring
      · ring
    · change HasDerivAt (fun τ => δ * Real.exp (-τ))
        (-(δ * Real.exp (-t)) + softThreshold lam (δ * Real.exp (-t) +
          ε * (bb - (bb - lam - ε * δ * t * Real.exp (-t) + ε * (δ * Real.exp (-t)))))) t
      have h1 := he.const_mul δ
      have r1 : ε ^ 2 * (δ * Real.exp (-t)) ≤ δ * Real.exp (-t) := by
        have : ε ^ 2 ≤ 1 := by nlinarith
        nlinarith
      have r2 : 0 ≤ ε * lam := by positivity
      have r3 : ε ^ 2 * δ ≤ δ := by nlinarith
      have hlo : -lam ≤ δ * Real.exp (-t) +
          ε * (bb - (bb - lam - ε * δ * t * Real.exp (-t) + ε * (δ * Real.exp (-t)))) := by
        nlinarith
      have hhi : δ * Real.exp (-t) +
          ε * (bb - (bb - lam - ε * δ * t * Real.exp (-t) + ε * (δ * Real.exp (-t)))) ≤ lam := by
        nlinarith
      rw [softThreshold_eq_zero_of_abs_le (abs_le.2 ⟨hlo, hhi⟩)]
      convert h1 using 1
      ring
  have htraj :
      (ContinuousSystem.timeInvariant (fun z _ => sparseField .lasso !![(1 : ℝ), ε] ![bb] lam z)
        fun _ _ => ()).IsTrajectoryOn (fun _ => ())
      (fun t => ![bb - lam - ε * δ * t * Real.exp (-t), δ * Real.exp (-t)]) (Ici 0) :=
    (ContinuousSystem.isTrajectoryOn_iff_isIntegralCurveOn_of_continuous
      (s := ContinuousSystem.timeInvariant
          (fun z _ => sparseField .lasso !![(1 : ℝ), ε] ![bb] lam z) fun _ _ => ())
      (u := fun _ => ())
      (by exact (continuous_sparseField .lasso _ _ hlam.le).comp continuous_snd)
      ordConnected_Ici).2 fun t ht => (hderiv t ht).hasDerivWithinAt
  have hX0 : (![bb - lam - ε * δ * 0 * Real.exp (-0), δ * Real.exp (-0)] : Fin 2 → ℝ) =
      ![bb - lam, δ] := by
    simp
  set T := (|κ| + 1) / ε with hT
  have hT0 : 0 ≤ T := by positivity
  have h := hest _ htraj (by rw [hX0]; exact hδU) T hT0
  rw [hX0] at h
  have hn0 : VectorNorm.lpNorm ℝ 2 (![bb - lam, δ] - ![bb - lam, 0]) = δ := by
    rw [VectorNorm.lpNorm_two_apply, Fin.sum_univ_two]
    simp [Real.sqrt_sq hδ0.le]
  have hlow : ε * δ * T * Real.exp (-T) ≤ VectorNorm.lpNorm ℝ 2
      (![bb - lam - ε * δ * T * Real.exp (-T), δ * Real.exp (-T)] - ![bb - lam, 0]) := by
    rw [VectorNorm.lpNorm_two_apply, Fin.sum_univ_two]
    have hET := Real.exp_pos (-T)
    refine le_trans (le_of_eq (Real.sqrt_sq (show 0 ≤ ε * δ * T * Real.exp (-T) by
      positivity)).symm) (Real.sqrt_le_sqrt ?_)
    simp only [Pi.sub_apply, Fin.isValue, cons_val_zero, cons_val_one, cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (δ * Real.exp (-T) - 0)]
  rw [hn0] at h
  have hexp : Real.exp (-c' * T) ≤ Real.exp (-T) := Real.exp_le_exp.2 (by nlinarith)
  have hET := Real.exp_pos (-T)
  have hk : κ * Real.exp (-c' * T) ≤ |κ| * Real.exp (-T) :=
    (mul_le_mul_of_nonneg_right (le_abs_self κ) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left hexp (abs_nonneg κ))
  have h2 : ε * T * (δ * Real.exp (-T)) ≤ |κ| * (δ * Real.exp (-T)) := by
    have := hlow.trans h
    nlinarith [mul_le_mul_of_nonneg_right hk hδ0.le]
  have h3 := le_of_mul_le_mul_right h2 (mul_pos hδ0 hET)
  rw [hT, mul_div_cancel₀ _ hε0.ne'] at h3
  linarith

/-! ### Exponential convergence to a unique minimizer -/

/-- **Unique minimizer**: if the minimizer is unique, there are `r > 0` and `c > 0` with local
exponential convergence in the ball of radius `r` and global linear-exponential decay.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.17 (i). -/
@[blueprint "ctds:ex:neural-sparse-unique:local"
  (title := "Exponential convergence to a unique minimizer")
  (latexEnv := "lemma")
  (statement := /-- If $x^\star$ is the unique minimizer of the sparse reconstruction problem, there
    exist $r > 0$
    and $c > 0$ such that every trajectory with $\|x(0) - x^\star\|_{2,P^{1/2}} \le r$ satisfies
    $\|x(t) - x^\star\|_{2,P^{1/2}} \le e^{-ct} \|x(0) - x^\star\|_{2,P^{1/2}}$ for $t \ge 0$, and
    every
    trajectory satisfies $\|x(t) - x^\star\|_{2,P^{1/2}} \le
    \operatorname{led}(t; \|x(0) - x^\star\|_{2,P^{1/2}}, r, c)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.17 (i). -/)
  (proof := /-- Near $x^\star$ the network is piecewise affine with finitely many Hurwitz pieces
    sharing a
    quadratic dissipation; nonexpansivity extends the local estimate. -/)]
theorem exists_exp_led_sparseField (V : SparseVariant) {H : Matrix m ι ℝ} {b : m → ℝ} {lam : ℝ}
    (hlam : 0 < lam) {xs : ι → ℝ} (hxs : xs ∈ V.domain)
    (hmin : IsMinOn (sparseCost H b lam) V.domain xs)
    (huniq : ∀ y ∈ V.domain, IsMinOn (sparseCost H b lam) V.domain y → y = xs)
      (hP : (1 + Hᵀ * H).PosDef) :
    ∃ r > 0, ∃ c > 0,
      (∀ x : ℝ → ι → ℝ,
          (ContinuousSystem.timeInvariant (fun z _ => sparseField V H b lam z)
            fun _ _ => ()).IsTrajectoryOn (fun _ => ()) x (Ici 0) →
        (VectorNorm.weightedEuclidean hP) (x 0 - xs) ≤ r → ∀ t, 0 ≤ t →
          (VectorNorm.weightedEuclidean hP) (x t - xs) ≤
            Real.exp (-c * t) * (VectorNorm.weightedEuclidean hP) (x 0 - xs)) ∧
      ∀ x : ℝ → ι → ℝ,
          (ContinuousSystem.timeInvariant (fun z _ => sparseField V H b lam z)
            fun _ _ => ()).IsTrajectoryOn (fun _ => ()) x (Ici 0) → ∀ t,
        0 ≤ t →
        (VectorNorm.weightedEuclidean hP) (x t - xs) ≤
          linearExponentialDecay t ((VectorNorm.weightedEuclidean hP) (x 0 - xs)) r c := by
  sorry

/-- The cost for `H = [1 1]`, `b = λ`. -/
@[blueprint "lem:neural-sparse-example-sparseCost-eq"
  (title := "The cost of a two-variable example")
  (latexEnv := "lemma")
  (statement := /-- For $H = [1\ 1]$ and $b = \lambda$, the cost is $\frac12 (x_1 + x_2 - \lambda)^2
    + \lambda (|x_1| + |x_2|)$. -/)
  (proof := /-- Expand the definition. -/)]
theorem sparseCost_example_eq (lam : ℝ) (x : Fin 2 → ℝ) :
    sparseCost !![(1 : ℝ), 1] ![lam] lam x = (x 0 + x 1 - lam) ^ 2 / 2 + lam * (|x 0| + |x 1|) := by
  simp [sparseCost, Fin.sum_univ_two, dotProduct]

/-- For the LASSO with `H = [1 1]` and `b = λ`, the minimizer `0` is unique.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.17 (ii). -/
@[blueprint "ctds:ex:neural-sparse-unique:no-contraction:unique"
  (title := "A LASSO with a unique minimizer at the origin")
  (latexEnv := "lemma")
  (statement := /-- For the LASSO with $H = [1\ 1]$ and $b = \lambda$, the minimizer $x^\star = 0$
    is unique.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.17 (ii). -/)
  (proof := /-- $\frac12 (x_1 + x_2 - \lambda)^2 + \lambda (|x_1| + |x_2|) \ge \frac12 \lambda^2$,
    with
    equality only at $0$. -/)]
theorem isMinOn_sparseCost_example_iff {lam : ℝ} (hlam : 0 < lam) (x : Fin 2 → ℝ) :
    IsMinOn (sparseCost !![(1 : ℝ), 1] ![lam] lam) univ x ↔ x = 0 := by
  have hlow : ∀ y : Fin 2 → ℝ, lam ^ 2 / 2 + (y 0 + y 1) ^ 2 / 2 +
      lam * (|y 0| + |y 1| - (y 0 + y 1)) = sparseCost !![(1 : ℝ), 1] ![lam] lam y := by
    intro y; rw [sparseCost_example_eq]; ring
  have hA : ∀ y : Fin 2 → ℝ, 0 ≤ |y 0| + |y 1| - (y 0 + y 1) := fun y => by
    linarith [le_abs_self (y 0), le_abs_self (y 1)]
  constructor
  · intro h
    have h0 := h (mem_univ 0)
    simp only [mem_ofPred_eq] at h0
    rw [← hlow, ← hlow] at h0
    simp only [Pi.zero_apply, add_zero, abs_zero, sub_zero, mul_zero] at h0
    have hs : (x 0 + x 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 0 + x 1), mul_nonneg hlam.le (hA x)]
    have hs' : x 0 + x 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hs
    have habs : |x 0| + |x 1| = 0 := by
      have : lam * (|x 0| + |x 1| - (x 0 + x 1)) ≤ 0 := by nlinarith
      have h2 : |x 0| + |x 1| - (x 0 + x 1) ≤ 0 := by
        by_contra hc; push Not at hc; nlinarith
      linarith [hA x]
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.zero_apply]
      exact abs_eq_zero.1 (by linarith [abs_nonneg (x 0), abs_nonneg (x 1)])
    · simp only [Fin.mk_one, Pi.zero_apply]
      exact abs_eq_zero.1 (by linarith [abs_nonneg (x 0), abs_nonneg (x 1)])
  · rintro rfl y -
    simp only [mem_ofPred_eq]
    rw [← hlow, ← hlow]
    simp only [Pi.zero_apply, add_zero, abs_zero, sub_zero, mul_zero]
    nlinarith [sq_nonneg (y 0 + y 1), mul_nonneg hlam.le (hA y)]

/-- For `H = [1 1]`, `b = λ`, the network takes the same value at `(-2t, -t)` and `(-t, -2t)`. -/
@[blueprint "lem:neural-sparse-example-sparseField-eq"
  (title := "Two points with the same velocity")
  (latexEnv := "lemma")
  (statement := /-- For the LASSO with $H = [1\ 1]$, $b = \lambda > 0$ and $t > 0$, $F(-2t, -t) =
    F(-t, -2t)$. -/)
  (proof := /-- Both activation inputs exceed $\lambda$, and both values equal $(3t, 3t)$. -/)]
theorem sparseField_example_eq {lam : ℝ} (hlam : 0 < lam) {t : ℝ} (ht : 0 < t) :
    sparseField .lasso !![(1 : ℝ), 1] ![lam] lam ![-2 * t, -t] =
      sparseField .lasso !![(1 : ℝ), 1] ![lam] lam ![-t, -2 * t] := by
  have hs : ∀ w : ℝ, lam ≤ w → softThreshold lam w = w - lam := fun w hw => by
    rw [softThreshold_eq_max_add_min hlam.le, max_eq_left (by linarith), min_eq_right (by linarith)]
    ring
  funext i
  fin_cases i <;>
  · simp only [sparseField_apply, SparseVariant.activation, mulVec, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_one, transpose_apply, Pi.sub_apply]
    simp only [neg_mul, Fin.zero_eta, Fin.mk_one, Fin.isValue, cons_val_zero, cons_val_one, neg_neg,
      of_apply, cons_val', cons_val_fin_one, mul_neg, one_mul]
    rw [hs _ (by linarith), hs _ (by linarith)]
    ring

/-- For the LASSO with `H = [1 1]` and `b = λ`, the network is not strongly infinitesimally
contracting on any neighborhood of the minimizer, in any norm.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.17 (ii). -/
@[blueprint "ctds:ex:neural-sparse-unique:no-contraction"
  (title := "No local contraction at a unique minimizer")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:ex:neural-sparse-unique:no-contraction:unique}, the
    network is not
    strongly infinitesimally contracting on any neighborhood of $0$, with respect to any norm.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.17 (ii). -/)
  (proof := /-- Arbitrarily close to $0$ there are open sets on which the Jacobian has eigenvalue
    $0$. -/)]
theorem not_oneSidedLipschitz_sparseField_example_lt {lam : ℝ} (hlam : 0 < lam)
    (N : VectorNorm ℝ (Fin 2 → ℝ)) {U : Set (Fin 2 → ℝ)} (hU : U ∈ nhds 0) {c : ℝ}
    (hc : 0 < c) :
    ¬ N.oneSidedLipschitz U (sparseField .lasso !![(1 : ℝ), 1] ![lam] lam) ≤ ((-c : ℝ) : EReal) :=
      by
  intro hle
  have hcurve : ∀ a b : ℝ, Filter.Tendsto (fun t : ℝ => ![a * t, b * t])
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    intro a b
    have hc : Continuous fun t : ℝ => ![a * t, b * t] := by fun_prop
    have h0 : (![a * 0, b * 0] : Fin 2 → ℝ) = 0 := by
      funext i; fin_cases i <;> simp
    exact (h0 ▸ hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨hx, hy⟩, ht⟩ := (((hcurve (-2) (-1)).eventually hU).and
    ((hcurve (-1) (-2)).eventually hU) |>.and self_mem_nhdsWithin).exists
  have hx' : (![-2 * t, -t] : Fin 2 → ℝ) ∈ U := by simpa using hx
  have hy' : (![-t, -2 * t] : Fin 2 → ℝ) ∈ U := by simpa using hy
  have hne : (![-2 * t, -t] : Fin 2 → ℝ) ≠ ![-t, -2 * t] := by
    intro h
    have := congrFun h 0
    simp at this
    linarith [show (0 : ℝ) < t from ht]
  have h := le_oneSidedLipschitz (F := fun z : WithVectorNorm N =>
      WithVectorNorm.equiv N (sparseField .lasso !![(1 : ℝ), 1] ![lam] lam z.vec))
    (mem_image_of_mem (WithVectorNorm.equiv N) hx') (mem_image_of_mem (WithVectorNorm.equiv N) hy')
    ((WithVectorNorm.equiv N).injective.ne hne)
  simp only [WithVectorNorm.equiv_apply] at h
  rw [sparseField_example_eq hlam ht, sub_self] at h
  simp only [RegularPairing.zero_left, zero_div] at h
  have := h.trans hle
  rw [EReal.coe_le_coe_iff] at this
  linarith

end Neural
