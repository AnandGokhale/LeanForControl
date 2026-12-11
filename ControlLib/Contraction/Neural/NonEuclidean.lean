/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import ControlLib.Contraction.Neural.Vertices
public import ControlLib.NeuralNetworks.Basic
public import ControlLib.Contraction.Norms.NormDesign.HurwitzSchur
public import ControlLib.Contraction.Properties.Equilibrium
public import ControlLib.Contraction.Norms.NormDesign.Perron
public import ControlLib.Stability.Continuous.Defs
public import ControlLib.Contraction.Nonexpansive.Convergence
public import ControlLib.Stability.Continuous.Linearization
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

/-!
# Recurrent neural networks: non-Euclidean contractivity

One-sided Lipschitz bounds for the Hopfield model in diagonally weighted `ℓ₁` norms and for the
firing-rate model in diagonally weighted `ℓ∞` norms, their optimization over the weights through
the Metzler majorant of the synaptic matrix, contractivity and exponential stability under a
Metzler majorant condition, and the dual norms, unbounded slopes, three further models and a
multi-agent decision network.
-/

@[expose] public section

open Matrix Set
open scoped NNReal

namespace Neural

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Auxiliary lemmas -/

/-- If every increment of `F` is a matrix with log norm at most `b` times the increment of the
argument, the one-sided Lipschitz constant of `F` is at most `b`. -/
@[blueprint "lem:neural-oneSidedLipschitz-le-of-secant"
  (title := "One-sided Lipschitz bound from secant matrices")
  (latexEnv := "lemma")
  (statement := /-- Let $N$ be a norm on $\mathbb{R}^n$, $F : \mathbb{R}^n \to \mathbb{R}^n$ and $b
    \in \mathbb{R}$.  If for all $x, y$ there is $B$ with $F(x) - F(y) = B (x - y)$ and $\mu_N(B)
    \le b$, then $\operatorname{osL}_N(F) \le b$. -/)
  (proof := /-- Lumer's inequality gives $\pair{B(x - y)}{x - y} \le \mu_N(B) \|x - y\|^2 \le b \|x
    - y\|^2$ for the pairing of the norm. -/)]
theorem oneSidedLipschitz_le_of_secant (N : VectorNorm ℝ (ι → ℝ)) {F : (ι → ℝ) → ι → ℝ}
    {b : ℝ} (h : ∀ x y, ∃ B : Matrix ι ι ℝ, F x - F y = B *ᵥ (x - y) ∧ N.logNorm B ≤ b) :
    N.oneSidedLipschitz univ F ≤ b := by
  rw [VectorNorm.oneSidedLipschitz, oneSidedLipschitz_le_iff]
  rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩
  obtain ⟨B, hB, hb⟩ := h x y
  have key := RegularPairing.pairing_le_logNorm (RegularPairing.ofNorm _)
    (N.toContinuousLinearMap B)
    (WithVectorNorm.equiv N x - WithVectorNorm.equiv N y)
  have hFB : WithVectorNorm.equiv N (F (WithVectorNorm.equiv N x).vec) -
      WithVectorNorm.equiv N (F (WithVectorNorm.equiv N y).vec) =
      N.toContinuousLinearMap B (WithVectorNorm.equiv N x - WithVectorNorm.equiv N y) := by
    simp only [WithVectorNorm.equiv_apply, VectorNorm.toContinuousLinearMap_apply,
      WithVectorNorm.vec_sub]
    rw [← WithVectorNorm.of_sub, hB]
  rw [hFB]
  refine key.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))

/-- For nonnegative slopes, the Metzler majorant of `-C + A[d]` is `-C + ⌈A⌉_Mzr [d]`. -/
@[blueprint "lem:neural-metzlerMajorant-hopfieldVertex-apply"
  (title := "Metzler majorant of a Hopfield vertex matrix")
  (latexEnv := "lemma")
  (statement := /-- For $d \ge 0$, $\lceil -C + A[d] \rceil_{\mathrm{Mzr}} = -C + \lceil A
    \rceil_{\mathrm{Mzr}} [d]$. -/)
  (proof := /-- Compare entries: the diagonal is unchanged and $|a_{ij} d_j| = |a_{ij}| d_j$ off the
    diagonal. -/)]
theorem metzlerMajorant_hopfieldVertex_apply (c : ι → ℝ) (A : Matrix ι ι ℝ) {d : ι → ℝ}
    (hd : ∀ j, 0 ≤ d j) (i j : ι) :
    metzlerMajorant (hopfieldVertex c A d) i j = -diagonal c i j + metzlerMajorant A i j * d j := by
  rcases eq_or_ne i j with rfl | h
  · simp [hopfieldVertex, metzlerMajorant_apply_eq]
  · simp [hopfieldVertex, metzlerMajorant_apply_ne _ h, diagonal_apply_ne _ h, abs_mul,
      abs_of_nonneg (hd j)]

/-- For nonnegative slopes, the Metzler majorant of `-C + [d]A` is `-C + [d] ⌈A⌉_Mzr`. -/
@[blueprint "lem:neural-metzlerMajorant-firingRateVertex-apply"
  (title := "Metzler majorant of a firing-rate vertex matrix")
  (latexEnv := "lemma")
  (statement := /-- For $d \ge 0$, $\lceil -C + [d] A \rceil_{\mathrm{Mzr}} = -C + [d] \lceil A
    \rceil_{\mathrm{Mzr}}$. -/)
  (proof := /-- Compare entries: the diagonal is unchanged and $|d_i a_{ij}| = d_i |a_{ij}|$ off the
    diagonal. -/)]
theorem metzlerMajorant_firingRateVertex_apply (c : ι → ℝ) (A : Matrix ι ι ℝ) {d : ι → ℝ}
    (hd : ∀ i, 0 ≤ d i) (i j : ι) :
    metzlerMajorant (firingRateVertex c A d) i j =
      -diagonal c i j + d i * metzlerMajorant A i j := by
  rcases eq_or_ne i j with rfl | h
  · simp [firingRateVertex, metzlerMajorant_apply_eq]
  · simp [firingRateVertex, metzlerMajorant_apply_ne _ h, diagonal_apply_ne _ h, abs_mul,
      abs_of_nonneg (hd i)]

/-- With a uniform slope `δ`, the Hopfield vertex matrix is `-C + δ A`. -/
@[blueprint "lem:neural-hopfieldVertex-const"
  (title := "Hopfield vertex matrix with a uniform slope")
  (latexEnv := "lemma")
  (statement := /-- $-C + A [\delta \mathbb{1}_n] = -C + \delta A$. -/)
  (proof := /-- Compare entries. -/)]
theorem hopfieldVertex_const (c : ι → ℝ) (A : Matrix ι ι ℝ) (δ : ℝ) :
    hopfieldVertex c A (fun _ => δ) = -diagonal c + δ • A := by
  ext i j
  simp [hopfieldVertex, mul_comm]

/-- With a uniform slope `δ`, the firing-rate vertex matrix is `-C + δ A`. -/
@[blueprint "lem:neural-firingRateVertex-const"
  (title := "Firing-rate vertex matrix with a uniform slope")
  (latexEnv := "lemma")
  (statement := /-- $-C + [\delta \mathbb{1}_n] A = -C + \delta A$. -/)
  (proof := /-- Compare entries. -/)]
theorem firingRateVertex_const (c : ι → ℝ) (A : Matrix ι ι ℝ) (δ : ℝ) :
    firingRateVertex c A (fun _ => δ) = -diagonal c + δ • A := by
  ext i j
  simp [firingRateVertex]

/-- The weighted column sums of the Metzler majorant of a Hopfield vertex matrix. -/
@[blueprint "lem:neural-sum-mul-metzlerMajorant-hopfieldVertex"
  (title := "Weighted column sums of a Hopfield vertex matrix")
  (latexEnv := "lemma")
  (statement := /-- For $d \ge 0$ and $\eta \in \mathbb{R}^n$, $\sum_i \eta_i \lceil -C + A[d]
    \rceil_{\mathrm{Mzr}, ij} = -c_j \eta_j + d_j \sum_i \eta_i \lceil A \rceil_{\mathrm{Mzr}, ij}$.
    -/)
  (proof := /-- Expand the entries (\cref{lem:neural-metzlerMajorant-hopfieldVertex-apply}). -/)]
theorem sum_mul_metzlerMajorant_hopfieldVertex (c : ι → ℝ) (A : Matrix ι ι ℝ) {d : ι → ℝ}
    (hd : ∀ j, 0 ≤ d j) (η : ι → ℝ) (j : ι) :
    ∑ i, η i * metzlerMajorant (hopfieldVertex c A d) i j =
      -(c j * η j) + d j * ∑ i, η i * metzlerMajorant A i j := by
  simp only [metzlerMajorant_hopfieldVertex_apply c A hd, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  · simp [diagonal_apply, mul_comm]
  · exact Finset.sum_congr rfl fun i _ => by ring

/-- The weighted row sums of the Metzler majorant of a firing-rate vertex matrix. -/
@[blueprint "lem:neural-sum-metzlerMajorant-firingRateVertex-mul"
  (title := "Weighted row sums of a firing-rate vertex matrix")
  (latexEnv := "lemma")
  (statement := /-- For $d \ge 0$ and $\eta \in \mathbb{R}^n$, $\sum_j \lceil -C + [d] A
    \rceil_{\mathrm{Mzr}, ij} \eta_j = -c_i \eta_i + d_i \sum_j \lceil A \rceil_{\mathrm{Mzr}, ij}
    \eta_j$. -/)
  (proof := /-- Expand the entries (\cref{lem:neural-metzlerMajorant-firingRateVertex-apply}). -/)]
theorem sum_metzlerMajorant_firingRateVertex_mul (c : ι → ℝ) (A : Matrix ι ι ℝ) {d : ι → ℝ}
    (hd : ∀ i, 0 ≤ d i) (η : ι → ℝ) (i : ι) :
    ∑ j, metzlerMajorant (firingRateVertex c A d) i j * η j =
      -(c i * η i) + d i * ∑ j, metzlerMajorant A i j * η j := by
  simp only [metzlerMajorant_firingRateVertex_apply c A hd, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  · simp [diagonal_apply]
  · exact Finset.sum_congr rfl fun j _ => by ring

/-- A product `s t` with `s ∈ [d_min, d_max]` is at most `max (d_min t) (d_max t)`. -/
@[blueprint "lem:neural-mul-le-max-mul"
  (title := "A product with a factor in an interval")
  (latexEnv := "lemma")
  (statement := /-- If $s \in [d_{\min}, d_{\max}]$, then $s t \le \max\{d_{\min} t, d_{\max} t\}$.
    -/)
  (proof := /-- Split on the sign of $t$. -/)]
theorem mul_le_max_mul {s t dmin dmax : ℝ} (hs : s ∈ Icc dmin dmax) :
    s * t ≤ max (dmin * t) (dmax * t) := by
  rcases le_total 0 t with ht | ht
  · exact (mul_le_mul_of_nonneg_right hs.2 ht).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_right hs.1 ht).trans (le_max_left _ _)

omit [Fintype ι] in
/-- Subtracting a diagonal matrix commutes with the Metzler majorant. -/
@[blueprint "lem:neural-metzlerMajorant-neg-diagonal-add"
  (title := "Metzler majorant after a diagonal shift")
  (latexEnv := "lemma")
  (statement := /-- $\lceil -C + B \rceil_{\mathrm{Mzr}} = -C + \lceil B \rceil_{\mathrm{Mzr}}$ for
    diagonal $C$. -/)
  (proof := /-- Compare entries. -/)]
theorem metzlerMajorant_neg_diagonal_add (c : ι → ℝ) (B : Matrix ι ι ℝ) :
    metzlerMajorant (-diagonal c + B) = -diagonal c + metzlerMajorant B := by
  ext i j
  rcases eq_or_ne i j with rfl | h
  · simp [metzlerMajorant_apply_eq]
  · simp [metzlerMajorant_apply_ne _ h, diagonal_apply_ne _ h]

/-- The weighted `ℓ₁` log norm of a Hopfield vertex matrix with slopes in `[d_min, d_max]` is at
most the larger of those of `-C + d_min A` and `-C + d_max A`. -/
@[blueprint "lem:neural-logNorm-weightedL1-hopfieldVertex-le"
  (title := "Weighted $\\ell_1$ log norm of a Hopfield vertex matrix")
  (latexEnv := "lemma")
  (statement := /-- For $0 \le d_{\min}$, $d \in [d_{\min}, d_{\max}]^n$ and $\eta > 0$,
    $\mu_{1,[\eta]}(-C + A[d]) \le \max\{\mu_{1,[\eta]}(-C + d_{\min} A), \mu_{1,[\eta]}(-C +
    d_{\max} A)\}$. -/)
  (proof := /-- Use the column-sum characterization of the weighted $\ell_1$ log norm; each column
    sum is affine in $d_j$, so it is at most its value at an endpoint
    (\cref{lem:neural-mul-le-max-mul}). -/)]
theorem logNorm_weightedL1_hopfieldVertex_le {c : ι → ℝ} {A : Matrix ι ι ℝ} {η : ι → ℝ}
    (hη : ∀ i, 0 < η i) {dmin dmax : ℝ} (hmin : 0 ≤ dmin) {d : ι → ℝ}
    (hd : ∀ j, d j ∈ Icc dmin dmax) :
    (VectorNorm.weightedL1 hη).logNorm (hopfieldVertex c A d) ≤
      max ((VectorNorm.weightedL1 hη).logNorm (-diagonal c + dmin • A))
        ((VectorNorm.weightedL1 hη).logNorm (-diagonal c + dmax • A)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have hd0 : ∀ j, 0 ≤ d j := fun j => hmin.trans (hd j).1
  have hmax : 0 ≤ dmax := hd0 (Classical.arbitrary ι) |>.trans (hd _).2
  rw [← hopfieldVertex_const, ← hopfieldVertex_const, logNorm_l1_diagonal_le_iff]
  intro j
  have h1 := (logNorm_l1_diagonal_le_iff hη (hopfieldVertex c A fun _ => dmin) _).1
    (le_max_left _ ((VectorNorm.weightedL1 hη).logNorm (hopfieldVertex c A fun _ => dmax))) j
  have h2 := (logNorm_l1_diagonal_le_iff hη (hopfieldVertex c A fun _ => dmax) _).1
    (le_max_right ((VectorNorm.weightedL1 hη).logNorm (hopfieldVertex c A fun _ => dmin)) _) j
  rw [sum_mul_metzlerMajorant_hopfieldVertex c A (fun _ => hmin)] at h1
  rw [sum_mul_metzlerMajorant_hopfieldVertex c A (fun _ => hmax)] at h2
  rw [sum_mul_metzlerMajorant_hopfieldVertex c A hd0]
  rcases le_max_iff.1 (mul_le_max_mul (t := ∑ i, η i * metzlerMajorant A i j) (hd j)) with h | h
  · linarith
  · linarith

/-- The weighted `ℓ∞` log norm of a firing-rate vertex matrix with slopes in `[d_min, d_max]` is at
most the larger of those of `-C + d_min A` and `-C + d_max A`. -/
@[blueprint "lem:neural-logNorm-weightedLinfty-firingRateVertex-le"
  (title := "Weighted $\\ell_\\infty$ log norm of a firing-rate vertex matrix")
  (latexEnv := "lemma")
  (statement := /-- For $0 \le d_{\min}$, $d \in [d_{\min}, d_{\max}]^n$ and $\eta > 0$,
    $\mu_{\infty,[\eta]^{-1}}(-C + [d] A) \le \max\{\mu_{\infty,[\eta]^{-1}}(-C + d_{\min} A),
    \mu_{\infty,[\eta]^{-1}}(-C + d_{\max} A)\}$. -/)
  (proof := /-- Use the row-sum characterization of the weighted $\ell_\infty$ log norm; each row
    sum is affine in $d_i$ (\cref{lem:neural-mul-le-max-mul}). -/)]
theorem logNorm_weightedLinfty_firingRateVertex_le {c : ι → ℝ} {A : Matrix ι ι ℝ} {η : ι → ℝ}
    (hη : ∀ i, 0 < η i) {dmin dmax : ℝ} (hmin : 0 ≤ dmin) {d : ι → ℝ}
    (hd : ∀ i, d i ∈ Icc dmin dmax) :
    (VectorNorm.weightedLinfty hη).logNorm (firingRateVertex c A d) ≤
      max ((VectorNorm.weightedLinfty hη).logNorm (-diagonal c + dmin • A))
        ((VectorNorm.weightedLinfty hη).logNorm (-diagonal c + dmax • A)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have hd0 : ∀ i, 0 ≤ d i := fun i => hmin.trans (hd i).1
  have hmax : 0 ≤ dmax := hd0 (Classical.arbitrary ι) |>.trans (hd _).2
  rw [← firingRateVertex_const, ← firingRateVertex_const, logNorm_linfty_diagonal_le_iff]
  intro i
  have h1 := (logNorm_linfty_diagonal_le_iff hη (firingRateVertex c A fun _ => dmin) _).1
    (le_max_left _ ((VectorNorm.weightedLinfty hη).logNorm (firingRateVertex c A fun _ => dmax))) i
  have h2 := (logNorm_linfty_diagonal_le_iff hη (firingRateVertex c A fun _ => dmax) _).1
    (le_max_right ((VectorNorm.weightedLinfty hη).logNorm (firingRateVertex c A fun _ => dmin)) _) i
  rw [sum_metzlerMajorant_firingRateVertex_mul c A (fun _ => hmin)] at h1
  rw [sum_metzlerMajorant_firingRateVertex_mul c A (fun _ => hmax)] at h2
  rw [sum_metzlerMajorant_firingRateVertex_mul c A hd0]
  rcases le_max_iff.1 (mul_le_max_mul (t := ∑ j, metzlerMajorant A i j * η j) (hd i)) with h | h
  · linarith
  · linarith

/-- An extended-real infimum of real values that are at least `r` and come within every `ε > 0` of
`r` equals `r`. -/
@[blueprint "lem:neural-iInf-coe-eq"
  (title := "An infimum attained up to every tolerance")
  (latexEnv := "lemma")
  (statement := /-- If $f(a) \ge r$ for all admissible $a$ and for every $\varepsilon > 0$ some
    admissible $a$ has $f(a) \le r + \varepsilon$, then $\inf_a f(a) = r$ in
    $\overline{\mathbb{R}}$. -/)
  (proof := /-- Both inequalities from the definition of the infimum. -/)]
theorem iInf₂_coe_eq {α : Type*} {P : α → Prop} {f : ∀ a, P a → ℝ} {r : ℝ}
    (hle : ∀ a ha, r ≤ f a ha) (happrox : ∀ ε > 0, ∃ a ha, f a ha ≤ r + ε) :
    ⨅ (a) (ha : P a), (f a ha : EReal) = r := by
  refine le_antisymm (EReal.le_of_forall_lt_iff_le.1 fun z hz => ?_)
    (le_iInf₂ fun a ha => EReal.coe_le_coe_iff.2 (hle a ha))
  have hz' : r < z := EReal.coe_lt_coe_iff.1 hz
  obtain ⟨a, ha, h⟩ := happrox (z - r) (sub_pos.2 hz')
  exact (iInf₂_le a ha).trans (EReal.coe_le_coe_iff.2 (by linarith))

/-- For every `ε > 0` some diagonally weighted `ℓ₁` log norm of `A` is within `ε` of `α(⌈A⌉_Mzr)`.
-/
@[blueprint "lem:neural-exists-logNorm-weightedL1-le"
  (title := "Nearly optimal weighted $\\ell_1$ norms")
  (latexEnv := "lemma")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$ and $\varepsilon > 0$ there is $\eta > 0$
    with $\mu_{1,[\eta]}(A) \le \alpha(\lceil A \rceil_{\mathrm{Mzr}}) + \varepsilon$. -/)
  (proof := /-- $\alpha(\lceil A \rceil_{\mathrm{Mzr}})$ is the infimum of these log norms
    (\cref{ctds:fact:Hurwitz-matrices:chain:ell1}). -/)]
theorem exists_logNorm_weightedL1_le (A : Matrix ι ι ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ι → ℝ) (hη : ∀ i, 0 < η i),
      (VectorNorm.weightedL1 hη).logNorm A ≤ (metzlerMajorant A).spectralAbscissa + ε := by
  have : Nonempty {η : ι → ℝ // ∀ i, 0 < η i} := ⟨⟨1, fun _ => one_pos⟩⟩
  have hlt : ⨅ η : {η : ι → ℝ // ∀ i, 0 < η i}, (VectorNorm.weightedL1 η.2).logNorm A <
      (metzlerMajorant A).spectralAbscissa + ε := by
    rw [← spectralAbscissa_metzlerMajorant_eq_iInf_logNorm_weightedL1]
    exact lt_add_of_pos_right _ hε
  obtain ⟨⟨η, hη⟩, h⟩ := exists_lt_of_ciInf_lt hlt
  exact ⟨η, hη, h.le⟩

/-- For every `ε > 0` some diagonally weighted `ℓ∞` log norm of `A` is within `ε` of `α(⌈A⌉_Mzr)`.
-/
@[blueprint "lem:neural-exists-logNorm-weightedLinfty-le"
  (title := "Nearly optimal weighted $\\ell_\\infty$ norms")
  (latexEnv := "lemma")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$ and $\varepsilon > 0$ there is $\eta > 0$
    with $\mu_{\infty,[\eta]^{-1}}(A) \le \alpha(\lceil A \rceil_{\mathrm{Mzr}}) + \varepsilon$. -/)
  (proof := /-- $\alpha(\lceil A \rceil_{\mathrm{Mzr}})$ is the infimum of these log norms
    (\cref{ctds:fact:Hurwitz-matrices:chain:ellinfty}). -/)]
theorem exists_logNorm_weightedLinfty_le (A : Matrix ι ι ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ι → ℝ) (hη : ∀ i, 0 < η i),
      (VectorNorm.weightedLinfty hη).logNorm A ≤ (metzlerMajorant A).spectralAbscissa + ε := by
  have : Nonempty {η : ι → ℝ // ∀ i, 0 < η i} := ⟨⟨1, fun _ => one_pos⟩⟩
  have hlt : ⨅ η : {η : ι → ℝ // ∀ i, 0 < η i}, (VectorNorm.weightedLinfty η.2).logNorm A <
      (metzlerMajorant A).spectralAbscissa + ε := by
    rw [← spectralAbscissa_metzlerMajorant_eq_iInf_logNorm_weightedLinfty]
    exact lt_add_of_pos_right _ hε
  obtain ⟨⟨η, hη⟩, h⟩ := exists_lt_of_ciInf_lt hlt
  exact ⟨η, hη, h.le⟩

/-- Every diagonally weighted `ℓ₁` log norm of `A` is at least `α(⌈A⌉_Mzr)`. -/
@[blueprint "lem:neural-spectralAbscissa-metzlerMajorant-le-logNorm-weightedL1"
  (title := "Lower bound for weighted $\\ell_1$ log norms")
  (latexEnv := "lemma")
  (statement := /-- For $\eta > 0$, $\alpha(\lceil A \rceil_{\mathrm{Mzr}}) \le \mu_{1,[\eta]}(A)$.
    -/)
  (proof := /-- $\mu_{1,[\eta]}(A) = \mu_{1,[\eta]}(\lceil A \rceil_{\mathrm{Mzr}})$, and the
    spectral abscissa is at most every log norm. -/)]
theorem spectralAbscissa_metzlerMajorant_le_logNorm_weightedL1 (A : Matrix ι ι ℝ) {η : ι → ℝ}
    (hη : ∀ i, 0 < η i) :
    (metzlerMajorant A).spectralAbscissa ≤ (VectorNorm.weightedL1 hη).logNorm A := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  rw [logNorm_l1_diagonal_eq_logNorm_metzlerMajorant]
  exact spectralAbscissa_le_logNorm _ _

/-- Every diagonally weighted `ℓ∞` log norm of `A` is at least `α(⌈A⌉_Mzr)`. -/
@[blueprint "lem:neural-spectralAbscissa-metzlerMajorant-le-logNorm-weightedLinfty"
  (title := "Lower bound for weighted $\\ell_\\infty$ log norms")
  (latexEnv := "lemma")
  (statement := /-- For $\eta > 0$, $\alpha(\lceil A \rceil_{\mathrm{Mzr}}) \le
    \mu_{\infty,[\eta]^{-1}}(A)$. -/)
  (proof := /-- $\mu_{\infty,[\eta]^{-1}}(A) = \mu_{\infty,[\eta]^{-1}}(\lceil A
    \rceil_{\mathrm{Mzr}})$, and the spectral abscissa is at most every log norm. -/)]
theorem spectralAbscissa_metzlerMajorant_le_logNorm_weightedLinfty (A : Matrix ι ι ℝ)
    {η : ι → ℝ} (hη : ∀ i, 0 < η i) :
    (metzlerMajorant A).spectralAbscissa ≤ (VectorNorm.weightedLinfty hη).logNorm A := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  rw [logNorm_linfty_diagonal_eq_logNorm_metzlerMajorant]
  exact spectralAbscissa_le_logNorm _ _

/-- A diagonally weighted `ℓ₁` norm is monotonic. -/
@[blueprint "lem:neural-isMonotone-weightedL1"
  (title := "Weighted $\\ell_1$ norms are monotonic")
  (latexEnv := "lemma")
  (statement := /-- For $\eta > 0$, $\|\cdot\|_{1,[\eta]}$ is monotonic. -/)
  (proof := /-- A diagonally weighted $\ell_p$ norm is monotonic. -/)]
theorem isMonotone_weightedL1 {η : ι → ℝ} (hη : ∀ i, 0 < η i) :
    (VectorNorm.weightedL1 hη).IsMonotone :=
  VectorNorm.isMonotone_weighted_lpNorm_diagonal 1 _

/-- A diagonally weighted `ℓ∞` norm is monotonic. -/
@[blueprint "lem:neural-isMonotone-weightedLinfty"
  (title := "Weighted $\\ell_\\infty$ norms are monotonic")
  (latexEnv := "lemma")
  (statement := /-- For $\eta > 0$, $\|\cdot\|_{\infty,[\eta]^{-1}}$ is monotonic. -/)
  (proof := /-- A diagonally weighted $\ell_p$ norm is monotonic. -/)]
theorem isMonotone_weightedLinfty {η : ι → ℝ} (hη : ∀ i, 0 < η i) :
    (VectorNorm.weightedLinfty hη).IsMonotone :=
  VectorNorm.isMonotone_weighted_lpNorm_diagonal ⊤ _

/-- In a monotonic norm, the log norm of `-C` is its spectral abscissa. -/
@[blueprint "lem:neural-logNorm-neg-diagonal"
  (title := "Log norm of a negative diagonal matrix")
  (latexEnv := "lemma")
  (statement := /-- For a monotonic norm $N$ and diagonal $C$, $\mu_N(-C) = \alpha(-C)$. -/)
  (proof := /-- Both equal $\max_i (-c_i)$ for a diagonal matrix. -/)]
theorem logNorm_neg_diagonal {N : VectorNorm ℝ (ι → ℝ)} (hN : N.IsMonotone) (c : ι → ℝ) :
    N.logNorm (-diagonal c) = (-diagonal c).spectralAbscissa := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have h : (-diagonal c).IsDiag := (isDiag_diagonal c).neg
  rw [logNorm_eq_sup'_of_isDiag hN h, spectralAbscissa_eq_sup'_of_isDiag h]

omit [Fintype ι] in
/-- The Metzler majorant commutes with multiplication by `δ ≥ 0`. -/
@[blueprint "lem:neural-metzlerMajorant-smul"
  (title := "Metzler majorant of a nonnegative multiple")
  (latexEnv := "lemma")
  (statement := /-- For $\delta \ge 0$, $\lceil \delta A \rceil_{\mathrm{Mzr}} = \delta \lceil A
    \rceil_{\mathrm{Mzr}}$. -/)
  (proof := /-- Compare entries. -/)]
theorem metzlerMajorant_smul (A : Matrix ι ι ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    metzlerMajorant (δ • A) = δ • metzlerMajorant A := by
  ext i j
  rcases eq_or_ne i j with rfl | h
  · simp [metzlerMajorant_apply_eq]
  · simp [metzlerMajorant_apply_ne _ h, abs_mul, abs_of_nonneg hδ]

/-- The log norm of `-γ I + d A`, `d ≥ 0`, is `-γ + d μ(A)`. -/
@[blueprint "lem:neural-logNorm-neg-diagonal-const-add-smul"
  (title := "Log norm of a scalar shift")
  (latexEnv := "lemma")
  (statement := /-- For a norm $N$ on $\mathbb{R}^n$, $n \ge 1$, and $d \ge 0$, $\mu_N(-\gamma I_n +
    d A) = -\gamma + d \mu_N(A)$. -/)
  (proof := /-- Translation and positive homogeneity of the log norm. -/)]
theorem logNorm_neg_diagonal_const_add_smul [Nonempty ι] (N : VectorNorm ℝ (ι → ℝ)) (γ : ℝ)
    {d : ℝ} (hd : 0 ≤ d) (A : Matrix ι ι ℝ) :
    N.logNorm (-diagonal (fun _ => γ) + d • A) = -γ + d * N.logNorm A := by
  have h : -diagonal (fun _ => γ) + d • A = d • A + (-γ) • (1 : Matrix ι ι ℝ) := by
    ext i j
    rcases eq_or_ne i j with rfl | hij <;> simp [*, add_comm]
  rw [h, VectorNorm.logNorm_add_smul_one, VectorNorm.logNorm, VectorNorm.logNorm, map_smul,
    logNorm_smul _ hd]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- On `ℝ⁰` every one-sided Lipschitz constant is `⊥`. -/
@[blueprint "lem:neural-oneSidedLipschitz-of-isEmpty"
  (title := "One-sided Lipschitz constant on the zero space")
  (latexEnv := "lemma")
  (statement := /-- For $n = 0$, $\operatorname{osL}_N(F) = -\infty$ on every set. -/)
  (proof := /-- There are no two distinct points. -/)]
theorem oneSidedLipschitz_of_isEmpty [IsEmpty ι] (N : VectorNorm ℝ (ι → ℝ)) (C : Set (ι → ℝ))
    (F : (ι → ℝ) → ι → ℝ) : N.oneSidedLipschitz C F = ⊥ := by
  rw [VectorNorm.oneSidedLipschitz]
  exact le_bot_iff.1 (oneSidedLipschitz_le_of_forall fun x _ y _ hxy =>
    (hxy ((WithVectorNorm.equiv N).symm.injective (Subsingleton.elim _ _))).elim)

omit [Fintype ι] in
/-- If `aᵢᵢ ≥ 0`, row `i` of the Metzler majorant is nonnegative. -/
@[blueprint "lem:neural-metzlerMajorant-apply-nonneg-of-diag-nonneg"
  (title := "A nonnegative row of the Metzler majorant")
  (latexEnv := "lemma")
  (statement := /-- If $a_{ii} \ge 0$, then $\lceil A \rceil_{\mathrm{Mzr}, ij} \ge 0$ for all $j$.
    -/)
  (proof := /-- Compare entries. -/)]
theorem metzlerMajorant_apply_nonneg_of_diag_nonneg {A : Matrix ι ι ℝ} {i : ι}
    (hA : 0 ≤ A i i) (j : ι) : 0 ≤ metzlerMajorant A i j := by
  rcases eq_or_ne i j with rfl | h
  · simpa [metzlerMajorant_apply_eq] using hA
  · simp [metzlerMajorant_apply_ne _ h]

omit [Fintype ι] in
/-- If `aⱼⱼ ≥ 0`, column `j` of the Metzler majorant is nonnegative. -/
@[blueprint "lem:neural-metzlerMajorant-apply-nonneg-of-diag-nonneg-col"
  (title := "A nonnegative column of the Metzler majorant")
  (latexEnv := "lemma")
  (statement := /-- If $a_{jj} \ge 0$, then $\lceil A \rceil_{\mathrm{Mzr}, ij} \ge 0$ for all $i$.
    -/)
  (proof := /-- Compare entries. -/)]
theorem metzlerMajorant_apply_nonneg_of_diag_nonneg' {A : Matrix ι ι ℝ} {j : ι}
    (hA : 0 ≤ A j j) (i : ι) : 0 ≤ metzlerMajorant A i j := by
  rcases eq_or_ne i j with rfl | h
  · simpa [metzlerMajorant_apply_eq] using hA
  · simp [metzlerMajorant_apply_ne _ h]

/-- The weighted `ℓ∞` log norm of a Hopfield vertex matrix with slopes in `[d_min, d_max]` is at
most the larger of those of `-C + d_max A` and `-C + Â`. -/
@[blueprint "lem:neural-logNorm-weightedLinfty-hopfieldVertex-le"
  (title := "Weighted $\\ell_\\infty$ log norm of a Hopfield vertex matrix")
  (latexEnv := "lemma")
  (statement := /-- For $0 \le d_{\min}$, $d \in [d_{\min}, d_{\max}]^n$ and $\eta > 0$,
    $\mu_{\infty,[\eta]^{-1}}(-C + A[d]) \le \max\{\mu_{\infty,[\eta]^{-1}}(-C + d_{\max} A),
    \mu_{\infty,[\eta]^{-1}}(-C + \widehat A)\}$. -/)
  (proof := /-- Row by row: a row with $a_{ii} \ge 0$ has a nonnegative Metzler majorant and is
    dominated by the row of $-C + d_{\max} A$; a row with $a_{ii} < 0$ is dominated entrywise by the
    row of $-C + \widehat A$. -/)]
theorem logNorm_weightedLinfty_hopfieldVertex_le {c : ι → ℝ} {A : Matrix ι ι ℝ} {η : ι → ℝ}
    (hη : ∀ i, 0 < η i) {dmin dmax : ℝ} (hmin : 0 ≤ dmin) {d : ι → ℝ}
    (hd : ∀ j, d j ∈ Icc dmin dmax) :
    (VectorNorm.weightedLinfty hη).logNorm (hopfieldVertex c A d) ≤
      max ((VectorNorm.weightedLinfty hη).logNorm (-diagonal c + dmax • A))
        ((VectorNorm.weightedLinfty hη).logNorm (-diagonal c + mixedSlopeMatrix dmin dmax A)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have hd0 : ∀ j, 0 ≤ d j := fun j => hmin.trans (hd j).1
  have hmax : 0 ≤ dmax := hd0 (Classical.arbitrary ι) |>.trans (hd _).2
  rw [← hopfieldVertex_const, logNorm_linfty_diagonal_le_iff]
  intro i
  rcases le_or_gt 0 (A i i) with ha | ha
  · refine le_trans (Finset.sum_le_sum fun j _ => ?_) ((logNorm_linfty_diagonal_le_iff hη
      (hopfieldVertex c A fun _ => dmax) _).1 (le_max_left _ ((VectorNorm.weightedLinfty
        hη).logNorm (-diagonal c + mixedSlopeMatrix dmin dmax A))) i)
    rw [metzlerMajorant_hopfieldVertex_apply c A hd0,
      metzlerMajorant_hopfieldVertex_apply c A fun _ => hmax]
    refine mul_le_mul_of_nonneg_right ?_ (hη j).le
    linarith [mul_le_mul_of_nonneg_left (hd j).2 (metzlerMajorant_apply_nonneg_of_diag_nonneg ha j)]
  · refine le_trans (Finset.sum_le_sum fun j _ => ?_) ((logNorm_linfty_diagonal_le_iff hη
      (-diagonal c + mixedSlopeMatrix dmin dmax A) _).1 (le_max_right ((VectorNorm.weightedLinfty
        hη).logNorm (hopfieldVertex c A fun _ => dmax)) _) i)
    rw [metzlerMajorant_hopfieldVertex_apply c A hd0, metzlerMajorant_neg_diagonal_add,
      Matrix.add_apply]
    refine mul_le_mul_of_nonneg_right ?_ (hη j).le
    suffices h : metzlerMajorant A i j * d j ≤ metzlerMajorant (mixedSlopeMatrix dmin dmax A) i j by
      rw [Matrix.neg_apply]
      linarith
    rcases eq_or_ne i j with rfl | h
    · simp only [metzlerMajorant_apply_eq, mixedSlopeMatrix, ↓reduceIte]
      nlinarith [(hd i).1]
    · simp only [metzlerMajorant_apply_ne _ h, mixedSlopeMatrix, h, ↓reduceIte, abs_mul,
        abs_of_nonneg hmax]
      nlinarith [(hd j).2, abs_nonneg (A i j)]

/-- The weighted `ℓ₁` log norm of a firing-rate vertex matrix with slopes in `[d_min, d_max]` is at
most the larger of those of `-C + d_max A` and `-C + Â`. -/
@[blueprint "lem:neural-logNorm-weightedL1-firingRateVertex-le"
  (title := "Weighted $\\ell_1$ log norm of a firing-rate vertex matrix")
  (latexEnv := "lemma")
  (statement := /-- For $0 \le d_{\min}$, $d \in [d_{\min}, d_{\max}]^n$ and $\eta > 0$,
    $\mu_{1,[\eta]}(-C + [d] A) \le \max\{\mu_{1,[\eta]}(-C + d_{\max} A), \mu_{1,[\eta]}(-C +
    \widehat A)\}$. -/)
  (proof := /-- Column by column: a column with $a_{jj} \ge 0$ is dominated by the column of $-C +
    d_{\max} A$; a column with $a_{jj} < 0$ is dominated entrywise by the column of $-C + \widehat
    A$. -/)]
theorem logNorm_weightedL1_firingRateVertex_le {c : ι → ℝ} {A : Matrix ι ι ℝ} {η : ι → ℝ}
    (hη : ∀ i, 0 < η i) {dmin dmax : ℝ} (hmin : 0 ≤ dmin) {d : ι → ℝ}
    (hd : ∀ i, d i ∈ Icc dmin dmax) :
    (VectorNorm.weightedL1 hη).logNorm (firingRateVertex c A d) ≤
      max ((VectorNorm.weightedL1 hη).logNorm (-diagonal c + dmax • A))
        ((VectorNorm.weightedL1 hη).logNorm (-diagonal c + mixedSlopeMatrix dmin dmax A)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have hd0 : ∀ i, 0 ≤ d i := fun i => hmin.trans (hd i).1
  have hmax : 0 ≤ dmax := hd0 (Classical.arbitrary ι) |>.trans (hd _).2
  rw [← firingRateVertex_const, logNorm_l1_diagonal_le_iff]
  intro j
  rcases le_or_gt 0 (A j j) with ha | ha
  · refine le_trans (Finset.sum_le_sum fun i _ => ?_) ((logNorm_l1_diagonal_le_iff hη
      (firingRateVertex c A fun _ => dmax) _).1 (le_max_left _ ((VectorNorm.weightedL1
        hη).logNorm (-diagonal c + mixedSlopeMatrix dmin dmax A))) j)
    rw [metzlerMajorant_firingRateVertex_apply c A hd0,
      metzlerMajorant_firingRateVertex_apply c A fun _ => hmax]
    refine mul_le_mul_of_nonneg_left ?_ (hη i).le
    linarith [mul_le_mul_of_nonneg_right (hd i).2
      (metzlerMajorant_apply_nonneg_of_diag_nonneg' ha i)]
  · refine le_trans (Finset.sum_le_sum fun i _ => ?_) ((logNorm_l1_diagonal_le_iff hη
      (-diagonal c + mixedSlopeMatrix dmin dmax A) _).1 (le_max_right ((VectorNorm.weightedL1
        hη).logNorm (firingRateVertex c A fun _ => dmax)) _) j)
    rw [metzlerMajorant_firingRateVertex_apply c A hd0, metzlerMajorant_neg_diagonal_add,
      Matrix.add_apply]
    refine mul_le_mul_of_nonneg_left ?_ (hη i).le
    suffices h : d i * metzlerMajorant A i j ≤ metzlerMajorant (mixedSlopeMatrix dmin dmax A) i j by
      rw [Matrix.neg_apply]
      linarith
    rcases eq_or_ne i j with rfl | h
    · simp only [metzlerMajorant_apply_eq, mixedSlopeMatrix, ↓reduceIte]
      nlinarith [(hd i).1]
    · simp only [metzlerMajorant_apply_ne _ h, mixedSlopeMatrix, h, ↓reduceIte, abs_mul,
        abs_of_nonneg hmax]
      nlinarith [(hd i).2, abs_nonneg (A i j)]

/-- The `ℓ∞` norm weighted by `𝟙` is the `ℓ∞` norm. -/
@[blueprint "lem:neural-weightedLinfty-one-eq"
  (title := "The unit-weighted $\\ell_\\infty$ norm")
  (latexEnv := "lemma")
  (statement := /-- $\|\cdot\|_{\infty,[\mathbb{1}_n]^{-1}} = \|\cdot\|_\infty$. -/)
  (proof := /-- Compare values. -/)]
theorem weightedLinfty_one_eq :
    VectorNorm.weightedLinfty (fun _ => one_pos : ∀ _ : ι, (0 : ℝ) < 1) =
      VectorNorm.lpNorm ℝ ⊤ := by
  ext x
  rw [VectorNorm.weightedLinfty_apply, VectorNorm.lpNorm_top_apply]
  simp

omit [Fintype ι] in
/-- For slopes in `[0, 1]`, `-I + Â = -I + (A - (I ∘ A))`. -/
@[blueprint "lem:neural-neg-one-add-mixedSlopeMatrix-zero-one"
  (title := "The mixed-slope matrix for slopes between 0 and 1")
  (latexEnv := "lemma")
  (statement := /-- For $d_{\min} = 0$ and $d_{\max} = 1$, $-I_n + \widehat A = -I_n + (A - I_n
    \circ A)$. -/)
  (proof := /-- Compare entries. -/)]
theorem neg_one_add_mixedSlopeMatrix_zero_one (A : Matrix ι ι ℝ) :
    -diagonal (fun _ => (1 : ℝ)) + mixedSlopeMatrix 0 1 A =
      -diagonal (fun _ => 1) + (1 : ℝ) • (A - diagonal fun i => A i i) := by
  ext i j
  rcases eq_or_ne i j with rfl | h <;> simp [mixedSlopeMatrix, *]

omit [Fintype ι] [DecidableEq ι] in
/-- If `φᵢ(y) - φᵢ(x) ≥ d_min (y - x)` for `x < y`, every secant slope is at least `d_min`. -/
@[blueprint "lem:neural-secant-mem-Ici"
  (title := "Secant slopes bounded below")
  (latexEnv := "lemma")
  (statement := /-- If $\varphi_i(y) - \varphi_i(x) \ge d_{\min}(y - x)$ for $x < y$, then
    $(\varphi_i(y_1) - \varphi_i(y_2))/(y_1 - y_2) \ge d_{\min}$ for $y_1 \ne y_2$. -/)
  (proof := /-- Order the two points. -/)]
theorem secant_mem_Ici {dmin : ℝ} {φ : ι → ℝ → ℝ}
    (hφ : ∀ i x y, x < y → dmin * (y - x) ≤ φ i y - φ i x) (i : ι) (y₁ y₂ : ℝ) (h : y₁ ≠ y₂) :
    (φ i y₁ - φ i y₂) / (y₁ - y₂) ∈ Ici dmin := by
  rcases h.lt_or_gt with h | h
  · rw [mem_Ici, ← neg_div_neg_eq, neg_sub, neg_sub, le_div_iff₀ (sub_pos.2 h)]
    exact hφ i _ _ h
  · rw [mem_Ici, le_div_iff₀ (sub_pos.2 h)]
    exact hφ i _ _ h

/-- If `Φ(x) - Φ(y) = [d](x - y)`, the increment of `Ax - CΦ(x)` is `(A - C[d])(x - y)`. -/
@[blueprint "lem:neural-dissipationField-sub-eq"
  (title := "Increments of the model with nonlinear dissipation")
  (latexEnv := "lemma")
  (statement := /-- If $\Phi(x) - \Phi(y) = [d](x - y)$ coordinatewise, then
    $(Ax - C\Phi(x)) - (Ay - C\Phi(y)) =
    (A - C[d])(x - y)$. -/)
  (proof := /-- Expand. -/)]
theorem dissipationField_sub_eq (c : ι → ℝ) (A : Matrix ι ι ℝ) {φ : ι → ℝ → ℝ} {d : ι → ℝ}
    (x y : ι → ℝ) (hΦ : ∀ i, φ i (x i) - φ i (y i) = d i * (x i - y i)) :
    dissipationField c A φ x - dissipationField c A φ y =
      (A - diagonal c * diagonal d) *ᵥ (x - y) := by
  have hΦ' : elementwiseMap φ x - elementwiseMap φ y = diagonal d *ᵥ (x - y) := by
    ext i
    simp [elementwiseMap, mulVec_diagonal, hΦ i]
  rw [sub_mulVec, ← mulVec_mulVec, ← hΦ']
  simp only [dissipationField, mulVec_sub]
  abel

/-- For `C ⪰ 0` and `d ≥ d_min`, the Metzler majorant of `A - C[d]` is entrywise at most `⌈A⌉_Mzr -
d_min C`. -/
@[blueprint "lem:neural-metzlerMajorant-dissipation-le"
  (title := "Metzler majorant of the dissipation Jacobian")
  (latexEnv := "lemma")
  (statement := /-- For $C \succeq 0$ diagonal and $d \ge d_{\min}$ entrywise, $\lceil A - C[d]
    \rceil_{\mathrm{Mzr}} \le \lceil A \rceil_{\mathrm{Mzr}} - d_{\min} C$ entrywise. -/)
  (proof := /-- The off-diagonal entries agree and $a_{ii} - c_i d_i \le a_{ii} - d_{\min} c_i$.
    -/)]
theorem metzlerMajorant_dissipation_le {c : ι → ℝ} (hc : 0 ≤ c) (A : Matrix ι ι ℝ)
    {dmin : ℝ} {d : ι → ℝ} (hd : ∀ i, dmin ≤ d i) (i j : ι) :
    metzlerMajorant (A - diagonal c * diagonal d) i j ≤
      (metzlerMajorant A - dmin • diagonal c) i j := by
  rcases eq_or_ne i j with rfl | h
  · simp only [metzlerMajorant_apply_eq, Matrix.sub_apply, diagonal_mul_diagonal,
      diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
    have h1 : c i * dmin ≤ c i * d i := mul_le_mul_of_nonneg_left (hd i) (hc i)
    linarith
  · simp [metzlerMajorant_apply_ne _ h, diagonal_apply_ne _ h]

omit [DecidableEq ι] in
/-- The increment of `xᵢ ↦ Σⱼ aᵢⱼ φᵢⱼ(xⱼ)` is `(aᵢⱼ sᵢⱼ)(x - y)` with secant slopes `sᵢⱼ ∈ [d_min,
d_max]`. -/
@[blueprint "lem:neural-exists-synapticField-sub-eq"
  (title := "Increments of the model with activation functions on the synapses")
  (latexEnv := "lemma")
  (statement := /-- For $(d_{\min}, d_{\max})$ slope-restricted $\varphi_{ij}$ and $x, y \in
    \mathbb{R}^n$ there is $S \in [d_{\min}, d_{\max}]^{n \times n}$ with $f(x) - f(y) = (a_{ij}
    s_{ij})_{ij} (x - y)$. -/)
  (proof := /-- Apply \cref{lem:neural-exists-diagonal-secant} to each row. -/)]
theorem exists_synapticField_sub_eq (A : Matrix ι ι ℝ) {φ : ι → ι → ℝ → ℝ} {dmin dmax : ℝ}
    (hd : dmin ≤ dmax) (hφ : ∀ i j, SlopeRestricted dmin dmax (φ i j)) (x y : ι → ℝ) :
    ∃ S : Matrix ι ι ℝ, (∀ i j, S i j ∈ Icc dmin dmax) ∧
      synapticField A φ x - synapticField A φ y =
        (Matrix.of fun i j => A i j * S i j) *ᵥ (x - y) := by
  classical
  have h := fun i => exists_diagonal_secant ⟨dmin, left_mem_Icc.2 hd⟩
      (fun j => slopeRestricted_iff_secant.1 (hφ i j)) x y
  choose S hS hSeq using h
  refine ⟨Matrix.of S, fun i j => hS i j, ?_⟩
  ext i
  simp only [synapticField, Pi.sub_apply, mulVec, dotProduct, ← Finset.sum_sub_distrib, of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub, hSeq i j]
  ring

omit [Fintype ι] in
/-- For `0 ≤ d_min`, `sᵢⱼ ∈ [d_min, d_max]` and `aⱼⱼ ≤ 0`, the `(i, j)` entry of the Metzler
majorant of `(aᵢⱼ sᵢⱼ)` is at most that of `⌈Â⌉_Mzr`. -/
@[blueprint "lem:neural-metzlerMajorant-synaptic-le"
  (title := "Metzler majorant of the synaptic Jacobian")
  (latexEnv := "lemma")
  (statement := /-- If $0 \le d_{\min}$, $s_{ij} \in [d_{\min}, d_{\max}]$ and $a_{jj} \le 0$, then
    $\lceil (a_{kl} s_{kl}) \rceil_{\mathrm{Mzr}, ij} \le \lceil \widehat A \rceil_{\mathrm{Mzr},
    ij}$. -/)
  (proof := /-- On the diagonal $a_{jj} s_{jj} \le d_{\min} a_{jj}$; off the diagonal $|a_{ij}|
    s_{ij} \le d_{\max} |a_{ij}|$. -/)]
theorem metzlerMajorant_synaptic_le {A S : Matrix ι ι ℝ} {dmin dmax : ℝ} (hmin : 0 ≤ dmin)
    {i j : ι} (hS : S i j ∈ Icc dmin dmax) (hdiag : A j j ≤ 0) :
    metzlerMajorant (Matrix.of fun i j => A i j * S i j) i j ≤
      metzlerMajorant (mixedSlopeMatrix dmin dmax A) i j := by
  have hS0 : 0 ≤ S i j := hmin.trans hS.1
  have hmax : 0 ≤ dmax := hS0.trans hS.2
  rcases eq_or_ne i j with rfl | h
  · simp only [metzlerMajorant_apply_eq, of_apply, mixedSlopeMatrix, ↓reduceIte]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hS.1) hdiag]
  · simp only [metzlerMajorant_apply_ne _ h, of_apply, mixedSlopeMatrix, h, ↓reduceIte,
      abs_mul, abs_of_nonneg hS0, abs_of_nonneg hmax]
    nlinarith [mul_le_mul_of_nonneg_left hS.2 (abs_nonneg (A i j))]

/-- For `d ∈ [0, 1]ⁿ`, `|A|₊ - ⌈[d] A⌉_Mzr` is nonnegative. -/
@[blueprint "lem:neural-isNonnegative-nonnegMajorant-sub-metzlerMajorant-diagonal-mul"
  (title := "Nonnegative majorant dominates a row-scaled Metzler majorant")
  (latexEnv := "lemma")
  (statement := /-- For $d \in [0, 1]^n$, $\lceil [d] A \rceil_{\mathrm{Mzr}} \le \lceil A
    \rceil_{+}$ entrywise. -/)
  (proof := /-- Compare entries. -/)]
theorem isNonnegative_nonnegMajorant_sub_metzlerMajorant_diagonal_mul (A : Matrix ι ι ℝ)
    {d : ι → ℝ} (hd : ∀ i, d i ∈ Icc (0 : ℝ) 1) :
    (nonnegMajorant A - metzlerMajorant (diagonal d * A)).IsNonnegative := by
  intro i j
  rcases eq_or_ne i j with rfl | h
  · simp only [Matrix.sub_apply, nonnegMajorant, ↓reduceIte, metzlerMajorant_apply_eq,
      diagonal_mul]
    rcases le_total 0 (A i i) with ha | ha
    · nlinarith [(hd i).2, le_max_left (A i i) 0]
    · nlinarith [(hd i).1, le_max_right (A i i) 0]
  · simp only [Matrix.sub_apply, nonnegMajorant, h, ↓reduceIte, metzlerMajorant_apply_ne _ h,
      diagonal_mul, abs_mul, abs_of_nonneg (hd i).1]
    nlinarith [(hd i).2, abs_nonneg (A i j)]

/-- For `d ∈ [0, 1]ⁿ`, `|A|₊ - ⌈A [d]⌉_Mzr` is nonnegative. -/
@[blueprint "lem:neural-isNonnegative-nonnegMajorant-sub-metzlerMajorant-mul-diagonal"
  (title := "Nonnegative majorant dominates a column-scaled Metzler majorant")
  (latexEnv := "lemma")
  (statement := /-- For $d \in [0, 1]^n$, $\lceil A [d] \rceil_{\mathrm{Mzr}} \le \lceil A
    \rceil_{+}$ entrywise. -/)
  (proof := /-- Compare entries. -/)]
theorem isNonnegative_nonnegMajorant_sub_metzlerMajorant_mul_diagonal (A : Matrix ι ι ℝ)
    {d : ι → ℝ} (hd : ∀ i, d i ∈ Icc (0 : ℝ) 1) :
    (nonnegMajorant A - metzlerMajorant (A * diagonal d)).IsNonnegative := by
  intro i j
  rcases eq_or_ne i j with rfl | h
  · simp only [Matrix.sub_apply, nonnegMajorant, ↓reduceIte, metzlerMajorant_apply_eq,
      mul_diagonal]
    rcases le_total 0 (A i i) with ha | ha
    · nlinarith [(hd i).2, le_max_left (A i i) 0]
    · nlinarith [(hd i).1, le_max_right (A i i) 0]
  · simp only [Matrix.sub_apply, nonnegMajorant, h, ↓reduceIte, metzlerMajorant_apply_ne _ h,
      mul_diagonal, abs_mul, abs_of_nonneg (hd j).1]
    nlinarith [(hd j).2, abs_nonneg (A i j)]

/-- In a monotonic norm, `‖[d]‖ ≤ 1` for `d ∈ [0, 1]ⁿ`. -/
@[blueprint "lem:neural-opNorm-diagonal-le-one"
  (title := "Induced norm of a diagonal contraction")
  (latexEnv := "lemma")
  (statement := /-- For a monotonic norm $N$ and $d \in [0, 1]^n$, $\|[d]\|_N \le 1$. -/)
  (proof := /-- $|d_i x_i| \le |x_i|$ entrywise. -/)]
theorem opNorm_diagonal_le_one {N : VectorNorm ℝ (ι → ℝ)} (hN : N.IsMonotone) {d : ι → ℝ}
    (hd : ∀ i, d i ∈ Icc (0 : ℝ) 1) : N.opNorm (diagonal d) ≤ 1 := by
  refine N.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  refine hN _ _ fun i => ?_
  simp only [mulVec_diagonal, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hd i).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (hd i).2

omit [Fintype ι] in
/-- The nonnegative majorant is Metzler. -/
@[blueprint "lem:neural-isMetzler-nonnegMajorant"
  (title := "The nonnegative majorant is Metzler")
  (latexEnv := "lemma")
  (statement := /-- $\lceil A \rceil_{+}$ is Metzler. -/)
  (proof := /-- Its off-diagonal entries are $|a_{ij}| \ge 0$. -/)]
theorem isMetzler_nonnegMajorant (A : Matrix ι ι ℝ) : (nonnegMajorant A).IsMetzler := by
  intro i j h
  simp [nonnegMajorant, h]

omit [Fintype ι] [DecidableEq ι] in
/-- The secant slopes of `ν φᵢ`, `φᵢ` `(0, 1)` slope-restricted and `ν ≥ 0`, lie in `[0, ν]`. -/
@[blueprint "lem:neural-decision-secant-mem-Icc"
  (title := "Secant slopes of a scaled activation function")
  (latexEnv := "lemma")
  (statement := /-- If $\varphi_i$ is $(0, 1)$ slope-restricted and $\nu \ge 0$, the secant slopes
    of $\nu \varphi_i$ lie in $[0, \nu]$. -/)
  (proof := /-- Scale the secant slopes of $\varphi_i$. -/)]
theorem decision_secant_mem_Icc {φ : ι → ℝ → ℝ} (hφ : ∀ i, SlopeRestricted 0 1 (φ i)) {ν : ℝ}
    (hν₀ : 0 ≤ ν) (i : ι) (y₁ y₂ : ℝ) (h : y₁ ≠ y₂) :
    (ν * φ i y₁ - ν * φ i y₂) / (y₁ - y₂) ∈ Icc 0 ν := by
  have hs := slopeRestricted_iff_secant.1 (hφ i) y₁ y₂ h
  rw [← mul_sub, mul_div_assoc]
  exact ⟨mul_nonneg hν₀ hs.1, mul_le_of_le_one_right hν₀ hs.2⟩

omit [DecidableEq ι] in
/-- The smallest row sum is at most every row sum. -/
@[blueprint "lem:neural-iInf-mulVec-one-le"
  (title := "The smallest row sum")
  (latexEnv := "lemma")
  (statement := /-- $\min_k (A \mathbb{1}_n)_k \le (A \mathbb{1}_n)_i$. -/)
  (proof := /-- Finite infimum. -/)]
theorem iInf_mulVec_one_le {A : Matrix ι ι ℝ} (i : ι) : ⨅ k, (A *ᵥ 1) k ≤ (A *ᵥ 1) i :=
  ciInf_le (Finite.bddBelow_range _) i

omit [DecidableEq ι] in
/-- The row sums of a nonnegative matrix are nonnegative. -/
@[blueprint "lem:neural-mulVec-one-nonneg"
  (title := "Row sums of a nonnegative matrix")
  (latexEnv := "lemma")
  (statement := /-- If $A \ge 0$, then $A \mathbb{1}_n \ge 0$. -/)
  (proof := /-- Sum of nonnegative entries. -/)]
theorem mulVec_one_nonneg {A : Matrix ι ι ℝ} (hA : A.IsNonnegative) (i : ι) :
    0 ≤ (A *ᵥ 1) i := by
  simp only [mulVec, dotProduct, Pi.one_apply, mul_one]
  exact Finset.sum_nonneg fun j _ => hA i j

omit [Fintype ι] [DecidableEq ι] in
/-- A nonnegative matrix is Metzler. -/
@[blueprint "lem:neural-isMetzler-of-isNonnegative"
  (title := "A nonnegative matrix is Metzler")
  (latexEnv := "lemma")
  (statement := /-- If $A \ge 0$, then $A$ is Metzler. -/)
  (proof := /-- Its off-diagonal entries are nonnegative. -/)]
theorem isMetzler_of_isNonnegative {A : Matrix ι ι ℝ} (hA : A.IsNonnegative) : A.IsMetzler :=
  fun i j _ => hA i j

/-- For `A ≥ 0` and `0 ≤ ν ≤ 1`, the firing-rate decision network has one-sided Lipschitz constant
at most `-(1 - ν) minᵢ Dᵢᵢ` in `‖·‖_∞`. -/
@[blueprint "lem:neural-oneSidedLipschitz-decisionFiringRateField-le-of-isNonnegative"
  (title := "One-sided Lipschitz bound for the firing-rate decision network")
  (latexEnv := "lemma")
  (statement := /-- Let $A \ge 0$, $D = [A \mathbb{1}_n]$, let the activation functions be $(0, 1)$
    slope-restricted and $0 \le \nu \le 1$.  Then $\operatorname{osL}_\infty(f_{\mathrm{FR},\nu})
    \le -(1 - \nu) \min_i D_{ii}$. -/)
  (proof := /-- Secant matrices $-D + [d] A$ with $d \in [0, \nu]^n$ have row sums $-(1 - d_i)
    D_{ii} \le -(1 - \nu) \min_k D_{kk}$ (\cref{lem:neural-oneSidedLipschitz-le-of-secant}). -/)]
theorem oneSidedLipschitz_decisionFiringRateField_le_of_isNonnegative {A : Matrix ι ι ℝ}
    (hA : A.IsNonnegative) {φ : ι → ℝ → ℝ} (hφ : ∀ i, SlopeRestricted 0 1 (φ i)) {ν : ℝ}
    (hν₀ : 0 ≤ ν) (hν : ν ≤ 1) :
    (VectorNorm.lpNorm ℝ ⊤).oneSidedLipschitz univ (decisionFiringRateField A φ ν) ≤
      ((-((1 - ν) * ⨅ i, (A *ᵥ 1) i) : ℝ) : EReal) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [oneSidedLipschitz_of_isEmpty]
    exact bot_le
  rw [← weightedLinfty_one_eq]
  refine oneSidedLipschitz_le_of_secant _ fun x y => ?_
  obtain ⟨d, hdI, hΦ⟩ := exists_diagonal_secant ⟨0, left_mem_Icc.2 hν₀⟩
    (decision_secant_mem_Icc hφ hν₀) (A *ᵥ x + 0) (A *ᵥ y + 0)
  refine ⟨firingRateVertex (A *ᵥ 1) A d, firingRateField_sub hΦ, ?_⟩
  rw [logNorm_linfty_diagonal_le_iff]
  intro i
  have hd0 : ∀ i, 0 ≤ d i := fun i => (hdI i).1
  rw [sum_metzlerMajorant_firingRateVertex_mul _ A hd0,
    metzlerMajorant_eq_self (isMetzler_of_isNonnegative hA)]
  have hrow : ∑ j, A i j * 1 = (A *ᵥ 1) i := by simp [mulVec, dotProduct]
  rw [hrow]
  have h1 := iInf_mulVec_one_le (A := A) i
  have h2 := mulVec_one_nonneg hA i
  have h3 : d i * (A *ᵥ 1) i ≤ ν * (A *ᵥ 1) i := mul_le_mul_of_nonneg_right (hdI i).2 h2
  have h4 : (1 - ν) * ⨅ k, (A *ᵥ 1) k ≤ (1 - ν) * (A *ᵥ 1) i :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  linarith

/-- If `vᵀ(D - A) = 0` with `D = [A 𝟙]`, then `Σᵢ vᵢ aᵢⱼ = vⱼ Dⱼⱼ`. -/
@[blueprint "lem:neural-vecMul-sub-eq-zero-apply"
  (title := "Left kernel vector of a Laplacian")
  (latexEnv := "lemma")
  (statement := /-- If $v^\top (D - A) = 0$ with $D = [A \mathbb{1}_n]$, then $\sum_i v_i a_{ij} =
    v_j D_{jj}$ for all $j$. -/)
  (proof := /-- Read the $j$-th entry. -/)]
theorem vecMul_sub_eq_zero_apply {A : Matrix ι ι ℝ} {v : ι → ℝ}
    (hvL : v ᵥ* (diagonal (A *ᵥ 1) - A) = 0) (j : ι) :
    ∑ i, v i * A i j = v j * (A *ᵥ 1) j := by
  rw [vecMul_sub, sub_eq_zero] at hvL
  have h := congrFun hvL j
  rw [vecMul_diagonal] at h
  simpa [vecMul, dotProduct] using h.symm

/-- For `A ≥ 0`, `vᵀ(D - A) = 0` with `v > 0`, and `0 ≤ ν ≤ 1`, the Hopfield decision network has
one-sided Lipschitz constant at most `-(1 - ν) minᵢ Dᵢᵢ` in `‖·‖_{1,[v]}`. -/
@[blueprint "lem:neural-oneSidedLipschitz-decisionHopfieldField-le-of-isNonnegative"
  (title := "One-sided Lipschitz bound for the Hopfield decision network")
  (latexEnv := "lemma")
  (statement := /-- Let $A \ge 0$, $D = [A \mathbb{1}_n]$, $v > 0$ with $v^\top (D - A) = 0$, let
    the activation functions be $(0, 1)$ slope-restricted and $0 \le \nu \le 1$.  Then
    $\operatorname{osL}_{1,[v]}(f_{\mathrm{HNN},\nu}) \le -(1 - \nu) \min_i D_{ii}$. -/)
  (proof := /-- Secant matrices $-D + A [d]$ with $d \in [0, \nu]^n$ have weighted column sums $-(1
    - d_j) D_{jj} v_j$ (\cref{lem:neural-vecMul-sub-eq-zero-apply}). -/)]
theorem oneSidedLipschitz_decisionHopfieldField_le_of_isNonnegative {A : Matrix ι ι ℝ}
    (hA : A.IsNonnegative) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hvL : v ᵥ* (diagonal (A *ᵥ 1) - A) = 0) {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, SlopeRestricted 0 1 (φ i)) {ν : ℝ} (hν₀ : 0 ≤ ν) (hν : ν ≤ 1) :
    (VectorNorm.weightedL1 hv).oneSidedLipschitz univ (decisionHopfieldField A φ ν) ≤
      ((-((1 - ν) * ⨅ i, (A *ᵥ 1) i) : ℝ) : EReal) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [oneSidedLipschitz_of_isEmpty]
    exact bot_le
  refine oneSidedLipschitz_le_of_secant _ fun x y => ?_
  obtain ⟨d, hdI, hΦ⟩ := exists_diagonal_secant ⟨0, left_mem_Icc.2 hν₀⟩
    (decision_secant_mem_Icc hφ hν₀) x y
  refine ⟨hopfieldVertex (A *ᵥ 1) A d, hopfieldField_sub hΦ, ?_⟩
  rw [logNorm_l1_diagonal_le_iff]
  intro j
  have hd0 : ∀ i, 0 ≤ d i := fun i => (hdI i).1
  rw [sum_mul_metzlerMajorant_hopfieldVertex _ A hd0,
    metzlerMajorant_eq_self (isMetzler_of_isNonnegative hA), vecMul_sub_eq_zero_apply hvL]
  have h1 := iInf_mulVec_one_le (A := A) j
  have h2 := mul_nonneg (hv j).le (mulVec_one_nonneg hA j)
  have h3 : d j * (v j * (A *ᵥ 1) j) ≤ ν * (v j * (A *ᵥ 1) j) :=
    mul_le_mul_of_nonneg_right (hdI j).2 h2
  have h4 : (1 - ν) * (⨅ k, (A *ᵥ 1) k) * v j ≤ (1 - ν) * (A *ᵥ 1) j * v j :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hν)) (hv j).le
  nlinarith

omit [DecidableEq ι] in
/-- An irreducible matrix of size at least two has positive row sums. -/
@[blueprint "lem:neural-mulVec-one-pos"
  (title := "Positive row sums of an irreducible matrix")
  (latexEnv := "lemma")
  (statement := /-- If $A$ is irreducible and $n \ge 2$, then $A \mathbb{1}_n > 0$. -/)
  (proof := /-- Every row of $A$ has a positive entry. -/)]
theorem mulVec_one_pos {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) (hn : 1 < Fintype.card ι)
    (i : ι) : 0 < (A *ᵥ 1) i := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 hn
  obtain ⟨j, hj⟩ := hA.exists_pos i
  simp only [mulVec, dotProduct, Pi.one_apply, mul_one]
  exact hj.trans_le (Finset.single_le_sum (fun k _ => hA.nonneg i k) (Finset.mem_univ j))

omit [DecidableEq ι] in
/-- An irreducible matrix of size at least two has a positive smallest row sum. -/
@[blueprint "lem:neural-iInf-mulVec-one-pos"
  (title := "Positive smallest row sum")
  (latexEnv := "lemma")
  (statement := /-- If $A$ is irreducible and $n \ge 2$, then $\min_i (A \mathbb{1}_n)_i > 0$. -/)
  (proof := /-- The minimum is attained (\cref{lem:neural-mulVec-one-pos}). -/)]
theorem iInf_mulVec_one_pos {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    (hn : 1 < Fintype.card ι) : 0 < ⨅ i, (A *ᵥ 1) i := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i => (A *ᵥ 1) i)
  rw [← hi]
  exact mulVec_one_pos hA hn i

omit [DecidableEq ι] in
/-- An equilibrium of a nonexpansive vector field is stable. -/
@[blueprint "lem:neural-stable-flow-of-oneSidedLipschitz-le-zero"
  (title := "Stability from nonexpansiveness")
  (latexEnv := "lemma")
  (statement := /-- If $\operatorname{osL}_N(f) \le 0$ and $f(x_e) = 0$, then $x_e$ is a stable
    equilibrium of $\dot x = f(x)$. -/)
  (proof := /-- The contraction estimate with rate $0$ bounds $\|x(t) - x_e\|$ by a constant times
    $\|x(t_0) - x_e\|$. -/)]
theorem stable_flow_of_oneSidedLipschitz_le_zero (N : VectorNorm ℝ (ι → ℝ))
    {f : (ι → ℝ) → ι → ℝ} {xe : ι → ℝ} (hosL : N.oneSidedLipschitz univ f ≤ 0)
    (hfix : f xe = 0) :
        (ContinuousSystem.timeInvariant (fun z _ => f z) fun _ _ => ()).Stable xe := by
  obtain ⟨k, hk, h⟩ :=
    ContinuousSystem.globallyExponentiallyStableWithRateOn_of_vectorNorm_oneSidedLipschitz_le
      (s := ContinuousSystem.timeInvariant (fun z _ => f z)
          fun _ _ => ()) (F := f) (c := 0) (fun _ _ => rfl) (by rwa [neg_zero, EReal.coe_zero])
      (fun _ _ _ _ _ _ _ => mem_univ _) (mem_univ xe) hfix
  intro ε hε t₀ ht₀
  refine ⟨ε / k, div_pos hε hk, fun t₁ x hx _ hx0 t ht => ?_⟩
  have := h t₀ ht₀ t₁ x hx (mem_univ _) t ht
  rw [neg_zero, zero_mul, Real.exp_zero, mul_one] at this
  calc ‖x t - xe‖ ≤ k * ‖x t₀ - xe‖ := this
    _ < k * (ε / k) := mul_lt_mul_of_pos_left hx0 hk
    _ = ε := mul_div_cancel₀ _ hk.ne'

/-- If `osL_N(F) ≤ b` and `F` has derivative `B` at some point, then `μ_N(B) ≤ b`. -/
@[blueprint "lem:neural-logNorm-le-of-oneSidedLipschitz-le-of-hasFDerivAt"
  (title := "Log norm of a Jacobian from a one-sided Lipschitz bound")
  (latexEnv := "lemma")
  (statement := /-- Let $n \ge 1$.  If $\operatorname{osL}_N(F) \le b$ on $\mathbb{R}^n$ and $F$ has
    derivative $B$ at a point, then $\mu_N(B) \le b$. -/)
  (proof := /-- Transport to $\mathbb{R}^n$ carrying $N$ and apply
    \cref{lem:logNorm-le-of-oneSidedLipschitz-le}. -/)]
theorem logNorm_le_of_oneSidedLipschitz_le_of_hasFDerivAt [Nonempty ι] (N : VectorNorm ℝ (ι → ℝ))
    {F : (ι → ℝ) → ι → ℝ} {B : Matrix ι ι ℝ} {x : ι → ℝ} {b : ℝ}
    (hosL : N.oneSidedLipschitz univ F ≤ b)
    (hF : HasFDerivAt F (LinearMap.toContinuousLinearMap (toLin' B)) x) :
    N.logNorm B ≤ b := by
  have : Nontrivial (WithVectorNorm N) := (WithVectorNorm.equiv N).symm.nontrivial
  set e := WithVectorNorm.continuousLinearEquiv N
  have h1 : HasFDerivAt (e ∘ F) ((e : (ι → ℝ) →L[ℝ] WithVectorNorm N).comp
      (LinearMap.toContinuousLinearMap (toLin' B))) (e.symm (e x)) := by
    rw [e.symm_apply_apply]
    exact e.hasFDerivAt.comp x hF
  have h2 := h1.comp (e x) e.symm.hasFDerivAt
  rw [VectorNorm.oneSidedLipschitz, Set.image_univ_of_surjective
    (WithVectorNorm.equiv N).surjective] at hosL
  refine RegularPairing.logNorm_le_of_oneSidedLipschitz_le (RegularPairing.ofNorm _) hosL
    Filter.univ_mem (h2.congr_fderiv ?_)
  ext z
  simp [VectorNorm.toContinuousLinearMap_apply, e]
  rfl

/-- The nilpotent `2 × 2` Jordan block has a positive log norm in every norm. -/
@[blueprint "lem:neural-not-logNorm-nilpotent-le-zero"
  (title := "The nilpotent Jordan block has positive log norm")
  (latexEnv := "lemma")
  (statement := /-- For every norm $N$ on $\mathbb{R}^2$, $\mu_N\bigl(\begin{smallmatrix} 0 & 1 \\ 0
    & 0 \end{smallmatrix}\bigr) > 0$. -/)
  (proof := /-- If $\mu_N(J) \le 0$, Coppel's inequality
    (\cref{lem:norm-le-exp-mul-of-hasDerivWithinAt-of-logNorm-le}) along $t \mapsto e^{tJ} e_2 = e_2
    + t e_1$ gives $N(e_2 + t e_1) \le N(e_2)$ for all $t \ge 0$, which fails for large $t$. -/)]
theorem not_logNorm_nilpotent_le_zero (N : VectorNorm ℝ (Fin 2 → ℝ)) :
    ¬ N.logNorm !![(0 : ℝ), 1; 0, 0] ≤ 0 := by
  intro hμ
  set A' : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; 0, 0]
  set w : Fin 2 → ℝ := ![0, 1]
  have hAA : ∀ z, A' *ᵥ (A' *ᵥ z) = 0 := fun z => by
    ext i
    fin_cases i <;> simp [A', mulVec, dotProduct, Fin.sum_univ_two]
  have hAw : A' *ᵥ w ≠ 0 := fun h => by
    have := congrFun h 0
    simp [A', w, mulVec, dotProduct, Fin.sum_univ_two] at this
  set e := WithVectorNorm.continuousLinearEquiv N
  set J := N.toContinuousLinearMap A'
  set v : ℝ → WithVectorNorm N := fun t => e (w + t • (A' *ᵥ w))
  have hJv : ∀ t, J (v t) = e (A' *ᵥ w) := fun t => by
    simp [v, J, e, VectorNorm.toContinuousLinearMap_apply, mulVec_add, mulVec_smul, hAA]
  have hder : ∀ t, HasDerivAt v (J (v t)) t := fun t => by
    rw [hJv]
    have h := ((hasDerivAt_id t).smul_const (A' *ᵥ w)).const_add w
    have h2 := e.hasFDerivAt.comp_hasDerivAt t h
    rw [one_smul] at h2
    exact h2
  have hbound : ∀ t, 0 ≤ t → ‖v t‖ ≤ ‖v 0‖ := fun t ht => by
    have := norm_le_exp_mul_of_hasDerivWithinAt_of_logNorm_le (c := 0) (t₀ := 0) (t₁ := t)
      (J := fun _ => J) (fun s _ => (hder s).hasDerivWithinAt)
      (by simp only [hJv]; exact continuousOn_const) (fun _ _ => by rw [neg_zero]; exact hμ) t
      ⟨ht, le_rfl⟩
    simpa using this
  have hpos : 0 < ‖e (A' *ᵥ w)‖ := norm_pos_iff.2 (by simpa using hAw)
  set t := 2 * ‖v 0‖ / ‖e (A' *ᵥ w)‖ + 1
  have ht : 0 ≤ t := by positivity
  have htri : t * ‖e (A' *ᵥ w)‖ ≤ ‖v t‖ + ‖v 0‖ := by
    have h : t • e (A' *ᵥ w) = v t - v 0 := by simp [v, map_add, map_smul]
    have := norm_sub_le (v t) (v 0)
    rw [← h, norm_smul, Real.norm_of_nonneg ht] at this
    exact this
  have h1 := hbound t ht
  have h2 : t * ‖e (A' *ᵥ w)‖ = 2 * ‖v 0‖ + ‖e (A' *ᵥ w)‖ := by
    simp only [t]
    field_simp
  linarith

/-! ### One-sided Lipschitz bounds in weighted `ℓ₁` and `ℓ∞` norms -/

/-- **One-sided Lipschitz bound, Hopfield model**: for a diagonal `C ⪰ 0`, `(d_min, d_max)`
slope-restricted activation functions with `0 ≤ d_min`, every weight `η > 0` and every input,
the one-sided Lipschitz constant in `‖·‖_{1,[η]}` is at most the larger of the log norms of
`-C + d_min A` and `-C + d_max A`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.6 (i), equation
(10.9). -/
@[blueprint "ctds:thm:neural-non-Euclidean:bounds:Hopfield"
  (title := "One-sided Lipschitz bound for the Hopfield model")
  (statement := /-- Let $C \succeq 0$ be diagonal, $0 \le d_{\min} \le d_{\max}$, and let the
    activation
    functions be $(d_{\min}, d_{\max})$ slope-restricted
    (\cref{ctds:eq:Corless-slope-restricted:increment}).  For all $\eta \in \mathbb{R}^n_{>0}$
    and $u \in \mathbb{R}^n$,
    \[ \operatorname{osL}_{1,[\eta]}(f_{\mathrm{HNN}}) \le \max\bigl\{\mu_{1,[\eta]}(-C + d_{\min}
    A),
    \mu_{1,[\eta]}(-C + d_{\max} A)\bigr\} \]
    (\cref{ctds:eq:Hopfield}, \cref{def:vectorNorm-oneSidedLipschitz}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.6 (i), equation (10.9). -/)
  (proof := /-- The exact vertex criterion (\cref{ctds:cor:neural-vertices:Hopfield}) and the
    column-sum formulas for the log norms of a matrix with a diagonal
    uncertainty reduce the vertex maximum to the two uniform slopes. -/)]
theorem oneSidedLipschitz_hopfieldField_weightedL1_le {c : ι → ℝ} {A : Matrix ι ι ℝ}
    {dmin dmax : ℝ} (hmin : 0 ≤ dmin) (hd : dmin ≤ dmax)
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, SlopeRestricted dmin dmax (φ i)) {η : ι → ℝ}
    (hη : ∀ i, 0 < η i) (u : ι → ℝ) :
    (VectorNorm.weightedL1 hη).oneSidedLipschitz univ (hopfieldField c A φ u) ≤
      ((max ((VectorNorm.weightedL1 hη).logNorm (-diagonal c + dmin • A))
        ((VectorNorm.weightedL1 hη).logNorm (-diagonal c + dmax • A)) : ℝ) : EReal) := by
  refine oneSidedLipschitz_le_of_secant _ fun x y => ?_
  obtain ⟨d, hdI, hΦ⟩ := exists_diagonal_secant ⟨dmin, left_mem_Icc.2 hd⟩
      (fun i => slopeRestricted_iff_secant.1 (hφ i)) x y
  exact ⟨hopfieldVertex c A d, hopfieldField_sub hΦ,
    logNorm_weightedL1_hopfieldVertex_le hη hmin hdI⟩

/-- **One-sided Lipschitz bound, firing-rate model**: for a diagonal `C ⪰ 0`, `(d_min, d_max)`
slope-restricted activation functions with `0 ≤ d_min`, every weight `η > 0` and every input,
the one-sided Lipschitz constant in `‖·‖_{∞,[η]⁻¹}` is at most the larger of the log norms of
`-C + d_min A` and `-C + d_max A`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.6 (i), equation
(10.10). -/
@[blueprint "ctds:thm:neural-non-Euclidean:bounds:firing-rate"
  (title := "One-sided Lipschitz bound for the firing-rate model")
  (statement := /-- Let $C \succeq 0$ be diagonal, $0 \le d_{\min} \le d_{\max}$, and let the
    activation
    functions be $(d_{\min}, d_{\max})$ slope-restricted
    (\cref{ctds:eq:Corless-slope-restricted:increment}).  For all $\eta \in \mathbb{R}^n_{>0}$
    and $u \in \mathbb{R}^n$,
    \[ \operatorname{osL}_{\infty,[\eta]^{-1}}(f_{\mathrm{FR}}) \le
    \max\bigl\{\mu_{\infty,[\eta]^{-1}}(-C + d_{\min} A),
    \mu_{\infty,[\eta]^{-1}}(-C + d_{\max} A)\bigr\} \]
    (\cref{ctds:eq:firing-rate}, \cref{def:vectorNorm-oneSidedLipschitz}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.6 (i), equation (10.10). -/)
  (proof := /-- The exact vertex criterion (\cref{ctds:cor:neural-vertices:firing-rate}) and the
    row-sum formulas for the log norms of a matrix with a diagonal
    uncertainty reduce the vertex maximum to the two uniform slopes. -/)]
theorem oneSidedLipschitz_firingRateField_weightedLinfty_le
    {c : ι → ℝ} {A : Matrix ι ι ℝ}
    {dmin dmax : ℝ} (hmin : 0 ≤ dmin) (hd : dmin ≤ dmax)
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, SlopeRestricted dmin dmax (φ i)) {η : ι → ℝ}
    (hη : ∀ i, 0 < η i) (u : ι → ℝ) :
    (VectorNorm.weightedLinfty hη).oneSidedLipschitz univ (firingRateField c A φ u) ≤
      ((max ((VectorNorm.weightedLinfty hη).logNorm (-diagonal c + dmin • A))
        ((VectorNorm.weightedLinfty hη).logNorm (-diagonal c + dmax • A)) : ℝ) : EReal) := by
  refine oneSidedLipschitz_le_of_secant _ fun x y => ?_
  obtain ⟨d, hdI, hΦ⟩ := exists_diagonal_secant ⟨dmin, left_mem_Icc.2 hd⟩
      (fun i => slopeRestricted_iff_secant.1 (hφ i))
    (A *ᵥ x + u) (A *ᵥ y + u)
  exact ⟨firingRateVertex c A d, firingRateField_sub hΦ,
    logNorm_weightedLinfty_firingRateVertex_le hη hmin hdI⟩

/-- **Linear activations**: with the linear activation `Φ(x) = δ x` the Hopfield field is affine
with
matrix `-C + δ A`, so its one-sided Lipschitz constant is the log norm of `-C + δ A`, in any
norm.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.6 (i). -/
@[blueprint "ctds:thm:neural-non-Euclidean:bounds:linear-Hopfield"
  (title := "Linear activations attain the Hopfield bound")
  (statement := /-- For every norm $N$ on $\mathbb{R}^n$ and $\delta \in \mathbb{R}$, the Hopfield
    field
    with the linear activation $\Phi(x) = \delta x$ has one-sided Lipschitz constant
    $\mu_N(-C + \delta A)$ (\cref{def:vectorNorm-logNorm}); with $\delta \in \{d_{\min},
    d_{\max}\}$ the right-hand sides of \cref{ctds:thm:neural-non-Euclidean:bounds:Hopfield} are
    attained.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.6 (i). -/)
  (proof := /-- The field is $x \mapsto (-C + \delta A) x + b$; the one-sided Lipschitz constant
    of a linear map is its log norm (\cref{def:vectorNorm-oneSidedLipschitz}). -/)]
theorem oneSidedLipschitz_hopfieldField_linear [Nonempty ι]
    (N : VectorNorm ℝ (ι → ℝ)) (c : ι → ℝ) (A : Matrix ι ι ℝ)
    (δ : ℝ) (u : ι → ℝ) :
    N.oneSidedLipschitz univ (hopfieldField c A (fun _ y => δ * y) u) =
      ((N.logNorm (-diagonal c + δ • A) : ℝ) : EReal) := by
  have h : hopfieldField c A (fun _ y => δ * y) u = fun x => (-diagonal c + δ • A) *ᵥ x + u := by
    funext x
    have hΦ : elementwiseMap (fun _ y => δ * y) x = δ • x := by
      ext i; simp [elementwiseMap]
    rw [hopfieldField, hopfieldMap, hΦ, add_mulVec, neg_mulVec, smul_mulVec, mulVec_smul,
      add_assoc]
  rw [h, VectorNorm.oneSidedLipschitz_mulVec_add]

/-- **Linear activations**: with the linear activation `Φ(x) = δ x` the firing-rate field is affine
with
matrix `-C + δ A`, so its one-sided Lipschitz constant is the log norm of `-C + δ A`, in any
norm.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.6 (i). -/
@[blueprint "ctds:thm:neural-non-Euclidean:bounds:linear-firing-rate"
  (title := "Linear activations attain the firing-rate bound")
  (statement := /-- For every norm $N$ on $\mathbb{R}^n$ and $\delta \in \mathbb{R}$, the
    firing-rate field
    with the linear activation $\Phi(x) = \delta x$ has one-sided Lipschitz constant
    $\mu_N(-C + \delta A)$ (\cref{def:vectorNorm-logNorm}); with $\delta \in \{d_{\min},
    d_{\max}\}$ the right-hand sides of \cref{ctds:thm:neural-non-Euclidean:bounds:firing-rate} are
    attained.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.6 (i). -/)
  (proof := /-- The field is $x \mapsto (-C + \delta A) x + b$; the one-sided Lipschitz constant
    of a linear map is its log norm (\cref{def:vectorNorm-oneSidedLipschitz}). -/)]
theorem oneSidedLipschitz_firingRateField_linear [Nonempty ι]
    (N : VectorNorm ℝ (ι → ℝ)) (c : ι → ℝ) (A : Matrix ι ι ℝ)
    (δ : ℝ) (u : ι → ℝ) :
    N.oneSidedLipschitz univ (firingRateField c A (fun _ y => δ * y) u) =
      ((N.logNorm (-diagonal c + δ • A) : ℝ) : EReal) := by
  have h : firingRateField c A (fun _ y => δ * y) u =
      fun x => (-diagonal c + δ • A) *ᵥ x + δ • u := by
    funext x
    have hΦ : elementwiseMap (fun _ y => δ * y) (A *ᵥ x + u) = δ • (A *ᵥ x + u) := by
      ext i; simp [elementwiseMap]
    rw [firingRateField, firingRateMap, hΦ, add_mulVec, neg_mulVec, smul_mulVec, smul_add,
      add_assoc]
  rw [h, VectorNorm.oneSidedLipschitz_mulVec_add]

/-! ### Optimal weights -/

/-- **Optimal weights for zero minimal slope, Hopfield model**: for `d_min = 0`, the infimum over
weights `η > 0` of the bound of the Hopfield model is `max {α(-C), α(-C + d_max M)}`, with `M` the
Metzler majorant of `A`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.6 (ii). -/
@[blueprint "ctds:thm:neural-non-Euclidean:zero-slope:Hopfield"
  (title := "Optimal weights for zero minimal slope, Hopfield model")
  (statement := /-- In the setting of \cref{ctds:thm:neural-non-Euclidean:bounds:Hopfield} with
    $d_{\min} = 0$,
    \[ \inf_{\eta > 0} \max\bigl\{\mu_{1,[\eta]}(-C), \mu_{1,[\eta]}(-C + d_{\max} A)\bigr\}
    = \max\{\alpha(-C), \alpha(-C + d_{\max} M)\}, \]
    with $M = \lceil A \rceil_{\mathrm{Mzr}}$ (\cref{def:metzlerMajorant}) and $\alpha$ the
    spectral abscissa (\cref{ctds:sec:spectral:spectral-abscissa}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.6 (ii). -/)
  (proof := /-- The first term is $\alpha(-C)$ for every weight; the second is the log norm of the
    Metzler matrix $-C + d_{\max} M$, whose infimum over diagonal weights is its spectral abscissa
    (\cref{ctds:fact:optimal-norms-nonnegative:epsilon-optimal}). -/)]
theorem iInf_logNorm_weightedL1_zero_slope
    {c : ι → ℝ} {A : Matrix ι ι ℝ} {dmax : ℝ} (hmax : 0 ≤ dmax) :
    ⨅ (η : ι → ℝ) (hη : ∀ i, 0 < η i),
        ((max ((VectorNorm.weightedL1 hη).logNorm (-diagonal c + (0 : ℝ) • A))
          ((VectorNorm.weightedL1 hη).logNorm (-diagonal c + dmax • A)) : ℝ) : EReal) =
      ((max (-diagonal c).spectralAbscissa
        (-diagonal c + dmax • metzlerMajorant A).spectralAbscissa : ℝ) : EReal) := by
  have hM : metzlerMajorant (-diagonal c + dmax • A) = -diagonal c + dmax • metzlerMajorant A := by
    rw [metzlerMajorant_neg_diagonal_add, metzlerMajorant_smul _ hmax]
  simp only [zero_smul, add_zero, logNorm_neg_diagonal (isMonotone_weightedL1 _)]
  refine iInf₂_coe_eq (fun η hη => max_le_max le_rfl ?_) fun ε hε => ?_
  · rw [← hM]
    exact spectralAbscissa_metzlerMajorant_le_logNorm_weightedL1 _ hη
  · obtain ⟨η, hη, h⟩ := exists_logNorm_weightedL1_le (-diagonal c + dmax • A) hε
    refine ⟨η, hη, ?_⟩
    rw [hM] at h
    rw [max_le_iff]
    constructor
    · linarith [le_max_left (-diagonal c).spectralAbscissa
        (-diagonal c + dmax • metzlerMajorant A).spectralAbscissa]
    · linarith [le_max_right (-diagonal c).spectralAbscissa
        (-diagonal c + dmax • metzlerMajorant A).spectralAbscissa]

/-- **Eigenvector weights, Hopfield model**: for `d_min = 0` and `d_max > 0`, a positive left
eigenvector of `-C + d_max M` for its spectral abscissa attains the infimum of the bound. -/
@[blueprint "lem:neural-zero-slope-Hopfield-attained-of-eigenvector"
  (title := "Eigenvector weights for zero minimal slope, Hopfield model")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:thm:neural-non-Euclidean:zero-slope:Hopfield} with
    $d_{\max} > 0$, if $w \in \mathbb{R}^n_{>0}$ is a left eigenvector of the Metzler
    matrix $-C + d_{\max} M$ for its spectral abscissa, the bound at $\eta = w$ equals
    $\max\{\alpha(-C), \alpha(-C + d_{\max} M)\}$. -/)
  (proof := /-- The log norm of a Metzler matrix in the norm weighted by a positive left
    eigenvector is its spectral abscissa
    (\cref{ctds:fact:optimal-norms-nonnegative:irreducible:metzler}); the log
    norm of $-C + d_{\max} A$ depends only on its Metzler majorant $-C + d_{\max} M$. -/)]
theorem max_logNorm_weightedL1_zero_slope_eq {c : ι → ℝ} {A : Matrix ι ι ℝ}
    {dmax : ℝ} (hmax : 0 < dmax) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hwM : w ᵥ* (-diagonal c + dmax • metzlerMajorant A) =
      (-diagonal c + dmax • metzlerMajorant A).spectralAbscissa • w) :
    max ((VectorNorm.weightedL1 hw).logNorm (-diagonal c + (0 : ℝ) • A))
        ((VectorNorm.weightedL1 hw).logNorm (-diagonal c + dmax • A)) =
      max (-diagonal c).spectralAbscissa
        (-diagonal c + dmax • metzlerMajorant A).spectralAbscissa := by
  have hM : metzlerMajorant (-diagonal c + dmax • A) = -diagonal c + dmax • metzlerMajorant A := by
    rw [metzlerMajorant_neg_diagonal_add, metzlerMajorant_smul _ hmax.le]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  simp only [zero_smul, add_zero, logNorm_neg_diagonal (isMonotone_weightedL1 _)]
  rw [logNorm_l1_diagonal_eq_logNorm_metzlerMajorant, hM,
    logNorm_weightedL1_eq_spectralAbscissa (hM ▸ isMetzler_metzlerMajorant _) hw hwM]

/-- **Dominant eigenvector weights, Hopfield model**: for `d_min = 0`, `d_max > 0` and an
irreducible Metzler majorant `M`, the left dominant eigenvector `w > 0` of `-C + d_max M` attains
the infimum of the bound.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.6 (ii). -/
@[blueprint "ctds:thm:neural-non-Euclidean:zero-slope:Hopfield-attained"
  (title := "Dominant eigenvector weights for zero minimal slope, Hopfield model")
  (statement := /-- In the setting of \cref{ctds:thm:neural-non-Euclidean:zero-slope:Hopfield},
    let $M$ be irreducible (\cref{ctds:thm:pf:Metzler:iv}) and $d_{\max} > 0$.  Then the Metzler
    matrix $-C + d_{\max} M$ has a left dominant eigenvector $w \in \mathbb{R}^n_{>0}$,
    $w^\top (-C + d_{\max} M) = \alpha(-C + d_{\max} M) w^\top$, and the bound at $\eta = w$
    equals $\max\{\alpha(-C), \alpha(-C + d_{\max} M)\}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.6 (ii). -/)
  (proof := /-- The off-diagonal part of $-C + d_{\max} M$ is $d_{\max}$ times that of $M$, so
    $-C + d_{\max} M$ is irreducible
    (\cref{lem:isIrreducible-diagonal-add-smul-sub-diagonal-diag}) and has a positive left
    eigenvector for its spectral abscissa (\cref{lem:exists-pos-vecMul-eq-spectralAbscissa-smul});
    apply \cref{lem:neural-zero-slope-Hopfield-attained-of-eigenvector}. -/)]
theorem exists_max_logNorm_weightedL1_zero_slope_eq_of_isIrreducible {c : ι → ℝ}
    {A : Matrix ι ι ℝ} {dmax : ℝ} (hmax : 0 < dmax)
    (hM : (metzlerMajorant A - diagonal (metzlerMajorant A).diag).IsIrreducible) :
    ∃ (w : ι → ℝ) (hw : ∀ i, 0 < w i),
      w ᵥ* (-diagonal c + dmax • metzlerMajorant A) =
        (-diagonal c + dmax • metzlerMajorant A).spectralAbscissa • w ∧
      max ((VectorNorm.weightedL1 hw).logNorm (-diagonal c + (0 : ℝ) • A))
          ((VectorNorm.weightedL1 hw).logNorm (-diagonal c + dmax • A)) =
        max (-diagonal c).spectralAbscissa
          (-diagonal c + dmax • metzlerMajorant A).spectralAbscissa := by
  have hirr := isIrreducible_diagonal_add_smul_sub_diagonal_diag hM (-c) hmax
  rw [show diagonal (-c) = -diagonal c from (diagonal_neg c).symm] at hirr
  obtain ⟨w, hw, hwM⟩ := exists_pos_vecMul_eq_spectralAbscissa_smul hirr
  exact ⟨w, hw, hwM, max_logNorm_weightedL1_zero_slope_eq hmax hw hwM⟩

/-- **Optimal weights for zero minimal slope, firing-rate model**: for `d_min = 0`, the infimum over
weights `η > 0` of the bound of the firing-rate model is `max {α(-C), α(-C + d_max M)}`, with `M`
the
Metzler majorant of `A`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.6 (ii). -/
@[blueprint "ctds:thm:neural-non-Euclidean:zero-slope:firing-rate"
  (title := "Optimal weights for zero minimal slope, firing-rate model")
  (statement := /-- In the setting of \cref{ctds:thm:neural-non-Euclidean:bounds:firing-rate} with
    $d_{\min} = 0$,
    \[ \inf_{\eta > 0} \max\bigl\{\mu_{\infty,[\eta]^{-1}}(-C), \mu_{\infty,[\eta]^{-1}}(-C +
    d_{\max} A)\bigr\}
    = \max\{\alpha(-C), \alpha(-C + d_{\max} M)\}, \]
    with $M = \lceil A \rceil_{\mathrm{Mzr}}$ (\cref{def:metzlerMajorant}) and $\alpha$ the
    spectral abscissa (\cref{ctds:sec:spectral:spectral-abscissa}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.6 (ii). -/)
  (proof := /-- The first term is $\alpha(-C)$ for every weight; the second is the log norm of the
    Metzler matrix $-C + d_{\max} M$, whose infimum over diagonal weights is its spectral abscissa
    (\cref{ctds:fact:optimal-norms-nonnegative:epsilon-optimal}). -/)]
theorem iInf_logNorm_weightedLinfty_zero_slope
    {c : ι → ℝ} {A : Matrix ι ι ℝ} {dmax : ℝ} (hmax : 0 ≤ dmax) :
    ⨅ (η : ι → ℝ) (hη : ∀ i, 0 < η i),
        ((max ((VectorNorm.weightedLinfty hη).logNorm (-diagonal c + (0 : ℝ) • A))
          ((VectorNorm.weightedLinfty hη).logNorm (-diagonal c + dmax • A)) : ℝ) : EReal) =
      ((max (-diagonal c).spectralAbscissa
        (-diagonal c + dmax • metzlerMajorant A).spectralAbscissa : ℝ) : EReal) := by
  have hM : metzlerMajorant (-diagonal c + dmax • A) = -diagonal c + dmax • metzlerMajorant A := by
    rw [metzlerMajorant_neg_diagonal_add, metzlerMajorant_smul _ hmax]
  simp only [zero_smul, add_zero, logNorm_neg_diagonal (isMonotone_weightedLinfty _)]
  refine iInf₂_coe_eq (fun η hη => max_le_max le_rfl ?_) fun ε hε => ?_
  · rw [← hM]
    exact spectralAbscissa_metzlerMajorant_le_logNorm_weightedLinfty _ hη
  · obtain ⟨η, hη, h⟩ := exists_logNorm_weightedLinfty_le (-diagonal c + dmax • A) hε
    refine ⟨η, hη, ?_⟩
    rw [hM] at h
    rw [max_le_iff]
    constructor
    · linarith [le_max_left (-diagonal c).spectralAbscissa
        (-diagonal c + dmax • metzlerMajorant A).spectralAbscissa]
    · linarith [le_max_right (-diagonal c).spectralAbscissa
        (-diagonal c + dmax • metzlerMajorant A).spectralAbscissa]

/-- **Eigenvector weights, firing-rate model**: for `d_min = 0` and `d_max > 0`, a positive right
eigenvector of `-C + d_max M` for its spectral abscissa attains the infimum of the bound. -/
@[blueprint "lem:neural-zero-slope-firing-rate-attained-of-eigenvector"
  (title := "Eigenvector weights for zero minimal slope, firing-rate model")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:thm:neural-non-Euclidean:zero-slope:firing-rate}
    with $d_{\max} > 0$, if $v \in \mathbb{R}^n_{>0}$ is a right eigenvector of the Metzler
    matrix $-C + d_{\max} M$ for its spectral abscissa, the bound at $\eta = v$ equals
    $\max\{\alpha(-C), \alpha(-C + d_{\max} M)\}$. -/)
  (proof := /-- The log norm of a Metzler matrix in the norm weighted by a positive right
    eigenvector is its spectral abscissa
    (\cref{ctds:fact:optimal-norms-nonnegative:irreducible:metzler}); the log
    norm of $-C + d_{\max} A$ depends only on its Metzler majorant $-C + d_{\max} M$. -/)]
theorem max_logNorm_weightedLinfty_zero_slope_eq {c : ι → ℝ} {A : Matrix ι ι ℝ}
    {dmax : ℝ} (hmax : 0 < dmax) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hwM : (-diagonal c + dmax • metzlerMajorant A) *ᵥ w =
      (-diagonal c + dmax • metzlerMajorant A).spectralAbscissa • w) :
    max ((VectorNorm.weightedLinfty hw).logNorm (-diagonal c + (0 : ℝ) • A))
        ((VectorNorm.weightedLinfty hw).logNorm (-diagonal c + dmax • A)) =
      max (-diagonal c).spectralAbscissa
        (-diagonal c + dmax • metzlerMajorant A).spectralAbscissa := by
  have hM : metzlerMajorant (-diagonal c + dmax • A) = -diagonal c + dmax • metzlerMajorant A := by
    rw [metzlerMajorant_neg_diagonal_add, metzlerMajorant_smul _ hmax.le]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  simp only [zero_smul, add_zero, logNorm_neg_diagonal (isMonotone_weightedLinfty _)]
  rw [logNorm_linfty_diagonal_eq_logNorm_metzlerMajorant, hM,
    logNorm_weightedLinfty_eq_spectralAbscissa (hM ▸ isMetzler_metzlerMajorant _) hw hwM]

/-- **Dominant eigenvector weights, firing-rate model**: for `d_min = 0`, `d_max > 0` and an
irreducible Metzler majorant `M`, the right dominant eigenvector `v > 0` of `-C + d_max M` attains
the infimum of the bound.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.6 (ii). -/
@[blueprint "ctds:thm:neural-non-Euclidean:zero-slope:firing-rate-attained"
  (title := "Dominant eigenvector weights for zero minimal slope, firing-rate model")
  (statement := /-- In the setting of \cref{ctds:thm:neural-non-Euclidean:zero-slope:firing-rate},
    let $M$ be irreducible (\cref{ctds:thm:pf:Metzler:iv}) and $d_{\max} > 0$.  Then the Metzler
    matrix $-C + d_{\max} M$ has a right dominant eigenvector $v \in \mathbb{R}^n_{>0}$,
    $(-C + d_{\max} M) v = \alpha(-C + d_{\max} M) v$, and the bound at $\eta = v$ equals
    $\max\{\alpha(-C), \alpha(-C + d_{\max} M)\}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.6 (ii). -/)
  (proof := /-- The off-diagonal part of $-C + d_{\max} M$ is $d_{\max}$ times that of $M$, so
    $-C + d_{\max} M$ is irreducible
    (\cref{lem:isIrreducible-diagonal-add-smul-sub-diagonal-diag}) and has a positive right
    eigenvector for its spectral abscissa (\cref{lem:exists-pos-mulVec-eq-spectralAbscissa-smul});
    apply \cref{lem:neural-zero-slope-firing-rate-attained-of-eigenvector}. -/)]
theorem exists_max_logNorm_weightedLinfty_zero_slope_eq_of_isIrreducible {c : ι → ℝ}
    {A : Matrix ι ι ℝ} {dmax : ℝ} (hmax : 0 < dmax)
    (hM : (metzlerMajorant A - diagonal (metzlerMajorant A).diag).IsIrreducible) :
    ∃ (v : ι → ℝ) (hv : ∀ i, 0 < v i),
      (-diagonal c + dmax • metzlerMajorant A) *ᵥ v =
        (-diagonal c + dmax • metzlerMajorant A).spectralAbscissa • v ∧
      max ((VectorNorm.weightedLinfty hv).logNorm (-diagonal c + (0 : ℝ) • A))
          ((VectorNorm.weightedLinfty hv).logNorm (-diagonal c + dmax • A)) =
        max (-diagonal c).spectralAbscissa
          (-diagonal c + dmax • metzlerMajorant A).spectralAbscissa := by
  have hirr := isIrreducible_diagonal_add_smul_sub_diagonal_diag hM (-c) hmax
  rw [show diagonal (-c) = -diagonal c from (diagonal_neg c).symm] at hirr
  obtain ⟨v, hv, hMv⟩ := exists_pos_mulVec_eq_spectralAbscissa_smul hirr
  exact ⟨v, hv, hMv, max_logNorm_weightedLinfty_zero_slope_eq hmax hv hMv⟩

/-- **Optimal weights for scalar dissipation, Hopfield model**: for `C = γ I`, the infimum over
weights `η > 0` of the bound is `-γ + max {d_min α(M), d_max α(M)}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.6 (iii). -/
@[blueprint "ctds:thm:neural-non-Euclidean:scalar:Hopfield"
  (title := "Optimal weights for scalar dissipation, Hopfield model")
  (statement := /-- In the setting of \cref{ctds:thm:neural-non-Euclidean:bounds:Hopfield} with $C =
    \gamma I_n$,
    \[ \inf_{\eta > 0} \max\bigl\{\mu_{1,[\eta]}(-\gamma I_n + d_{\min} A),
    \mu_{1,[\eta]}(-\gamma I_n + d_{\max} A)\bigr\}
    = -\gamma + \max\{d_{\min} \alpha(M), d_{\max} \alpha(M)\}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.6 (iii). -/)
  (proof := /-- $\mu(-\gamma I_n + d A) = -\gamma + d \mu(A)$ for $d \ge 0$; $\mu(A) = \mu(M)$ in
    both norms, with infimum $\alpha(M)$ over the weights, and $s \mapsto \max\{d_{\min} s,
    d_{\max} s\}$ is continuous and nondecreasing. -/)]
theorem iInf_logNorm_weightedL1_scalar [Nonempty ι] (A : Matrix ι ι ℝ) {γ dmin dmax : ℝ}
    (hmin : 0 ≤ dmin) (hd : dmin ≤ dmax) :
    ⨅ (η : ι → ℝ) (hη : ∀ i, 0 < η i),
        ((max ((VectorNorm.weightedL1 hη).logNorm (-diagonal (fun _ => γ) + dmin • A))
          ((VectorNorm.weightedL1 hη).logNorm (-diagonal (fun _ => γ) + dmax • A)) : ℝ) : EReal) =
      ((-γ + max (dmin * (metzlerMajorant A).spectralAbscissa)
        (dmax * (metzlerMajorant A).spectralAbscissa) : ℝ) : EReal) := by
  have hmax : 0 ≤ dmax := hmin.trans hd
  simp only [logNorm_neg_diagonal_const_add_smul _ _ hmin,
    logNorm_neg_diagonal_const_add_smul _ _ hmax, max_add_add_left]
  set a := (metzlerMajorant A).spectralAbscissa
  refine iInf₂_coe_eq (fun η hη => ?_) fun ε hε => ?_
  · have h := spectralAbscissa_metzlerMajorant_le_logNorm_weightedL1 A hη
    linarith [max_le_max (mul_le_mul_of_nonneg_left h hmin) (mul_le_mul_of_nonneg_left h hmax)]
  · have hε' : 0 < ε / (dmax + 1) := div_pos hε (by linarith)
    obtain ⟨η, hη, h⟩ := exists_logNorm_weightedL1_le A hε'
    refine ⟨η, hη, ?_⟩
    have hdε : dmax * (ε / (dmax + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    have h1 : dmin * (VectorNorm.weightedL1 hη).logNorm A ≤ dmin * a + ε := by
      have := mul_le_mul_of_nonneg_left h hmin
      have := mul_le_mul_of_nonneg_right hd hε'.le
      nlinarith
    have h2 : dmax * (VectorNorm.weightedL1 hη).logNorm A ≤ dmax * a + ε := by
      have := mul_le_mul_of_nonneg_left h hmax
      nlinarith
    have h1' : dmin * (VectorNorm.weightedL1 hη).logNorm A ≤ max (dmin * a) (dmax * a) + ε := by
      linarith [le_max_left (dmin * a) (dmax * a)]
    have h2' : dmax * (VectorNorm.weightedL1 hη).logNorm A ≤ max (dmin * a) (dmax * a) + ε := by
      linarith [le_max_right (dmin * a) (dmax * a)]
    linarith [max_le h1' h2']

/-- **Eigenvector weights for scalar dissipation, Hopfield model**: a positive left eigenvector of
`M` for its spectral abscissa attains the infimum. -/
@[blueprint "lem:neural-scalar-Hopfield-attained-of-eigenvector"
  (title := "Eigenvector weights for scalar dissipation, Hopfield model")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:thm:neural-non-Euclidean:scalar:Hopfield}, if
    $w \in \mathbb{R}^n_{>0}$ is a left eigenvector of $M$ for $\alpha(M)$, the bound at
    $\eta = w$ equals $-\gamma + \max\{d_{\min} \alpha(M), d_{\max} \alpha(M)\}$. -/)
  (proof := /-- As for \cref{lem:neural-zero-slope-Hopfield-attained-of-eigenvector}, with
    \cref{ctds:fact:optimal-norms-nonnegative:irreducible:metzler} applied to $M$. -/)]
theorem max_logNorm_weightedL1_scalar_eq [Nonempty ι] (A : Matrix ι ι ℝ) {γ dmin dmax : ℝ}
    (hmin : 0 ≤ dmin) (hd : dmin ≤ dmax) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hwM : w ᵥ* metzlerMajorant A = (metzlerMajorant A).spectralAbscissa • w) :
    max ((VectorNorm.weightedL1 hw).logNorm (-diagonal (fun _ => γ) + dmin • A))
        ((VectorNorm.weightedL1 hw).logNorm (-diagonal (fun _ => γ) + dmax • A)) =
      -γ + max (dmin * (metzlerMajorant A).spectralAbscissa)
        (dmax * (metzlerMajorant A).spectralAbscissa) := by
  rw [logNorm_neg_diagonal_const_add_smul _ _ hmin, logNorm_neg_diagonal_const_add_smul _ _
    (hmin.trans hd), max_add_add_left, logNorm_l1_diagonal_eq_logNorm_metzlerMajorant,
    logNorm_weightedL1_eq_spectralAbscissa (isMetzler_metzlerMajorant A) hw hwM]

/-- **Dominant eigenvector weights for scalar dissipation, Hopfield model**: for an irreducible
Metzler majorant `M`, the left dominant eigenvector `w > 0` of `M` attains the infimum.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.6 (iii). -/
@[blueprint "ctds:thm:neural-non-Euclidean:scalar:Hopfield-attained"
  (title := "Dominant eigenvector weights for scalar dissipation, Hopfield model")
  (statement := /-- In the setting of \cref{ctds:thm:neural-non-Euclidean:scalar:Hopfield}, let
    $M$ be irreducible (\cref{ctds:thm:pf:Metzler:iv}).  Then $M$ has a left dominant
    eigenvector $w \in \mathbb{R}^n_{>0}$, $w^\top M = \alpha(M) w^\top$, and the bound at
    $\eta = w$ equals $-\gamma + \max\{d_{\min} \alpha(M), d_{\max} \alpha(M)\}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.6 (iii). -/)
  (proof := /-- Perron--Frobenius gives a positive left eigenvector of $M$ for $\alpha(M)$
    (\cref{lem:exists-pos-vecMul-eq-spectralAbscissa-smul}); apply
    \cref{lem:neural-scalar-Hopfield-attained-of-eigenvector}. -/)]
theorem exists_max_logNorm_weightedL1_scalar_eq_of_isIrreducible [Nonempty ι]
    (A : Matrix ι ι ℝ) {γ dmin dmax : ℝ} (hmin : 0 ≤ dmin) (hd : dmin ≤ dmax)
    (hM : (metzlerMajorant A - diagonal (metzlerMajorant A).diag).IsIrreducible) :
    ∃ (w : ι → ℝ) (hw : ∀ i, 0 < w i),
      w ᵥ* metzlerMajorant A = (metzlerMajorant A).spectralAbscissa • w ∧
      max ((VectorNorm.weightedL1 hw).logNorm (-diagonal (fun _ => γ) + dmin • A))
          ((VectorNorm.weightedL1 hw).logNorm (-diagonal (fun _ => γ) + dmax • A)) =
        -γ + max (dmin * (metzlerMajorant A).spectralAbscissa)
          (dmax * (metzlerMajorant A).spectralAbscissa) := by
  obtain ⟨w, hw, hwM⟩ := exists_pos_vecMul_eq_spectralAbscissa_smul hM
  exact ⟨w, hw, hwM, max_logNorm_weightedL1_scalar_eq A hmin hd hw hwM⟩

/-- **Optimal weights for scalar dissipation, firing-rate model**: for `C = γ I`, the infimum over
weights `η > 0` of the bound is `-γ + max {d_min α(M), d_max α(M)}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.6 (iii). -/
@[blueprint "ctds:thm:neural-non-Euclidean:scalar:firing-rate"
  (title := "Optimal weights for scalar dissipation, firing-rate model")
  (statement := /-- In the setting of \cref{ctds:thm:neural-non-Euclidean:bounds:firing-rate} with
    $C = \gamma I_n$,
    \[ \inf_{\eta > 0} \max\bigl\{\mu_{\infty,[\eta]^{-1}}(-\gamma I_n + d_{\min} A),
    \mu_{\infty,[\eta]^{-1}}(-\gamma I_n + d_{\max} A)\bigr\}
    = -\gamma + \max\{d_{\min} \alpha(M), d_{\max} \alpha(M)\}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.6 (iii). -/)
  (proof := /-- $\mu(-\gamma I_n + d A) = -\gamma + d \mu(A)$ for $d \ge 0$; $\mu(A) = \mu(M)$ in
    both norms, with infimum $\alpha(M)$ over the weights, and $s \mapsto \max\{d_{\min} s,
    d_{\max} s\}$ is continuous and nondecreasing. -/)]
theorem iInf_logNorm_weightedLinfty_scalar [Nonempty ι] (A : Matrix ι ι ℝ) {γ dmin dmax : ℝ}
    (hmin : 0 ≤ dmin) (hd : dmin ≤ dmax) :
    ⨅ (η : ι → ℝ) (hη : ∀ i, 0 < η i),
        ((max ((VectorNorm.weightedLinfty hη).logNorm (-diagonal (fun _ => γ) + dmin • A))
          ((VectorNorm.weightedLinfty hη).logNorm (-diagonal (fun _ => γ) + dmax • A)) : ℝ) :
            EReal) =
      ((-γ + max (dmin * (metzlerMajorant A).spectralAbscissa)
        (dmax * (metzlerMajorant A).spectralAbscissa) : ℝ) : EReal) := by
  have hmax : 0 ≤ dmax := hmin.trans hd
  simp only [logNorm_neg_diagonal_const_add_smul _ _ hmin,
    logNorm_neg_diagonal_const_add_smul _ _ hmax, max_add_add_left]
  set a := (metzlerMajorant A).spectralAbscissa
  refine iInf₂_coe_eq (fun η hη => ?_) fun ε hε => ?_
  · have h := spectralAbscissa_metzlerMajorant_le_logNorm_weightedLinfty A hη
    linarith [max_le_max (mul_le_mul_of_nonneg_left h hmin) (mul_le_mul_of_nonneg_left h hmax)]
  · have hε' : 0 < ε / (dmax + 1) := div_pos hε (by linarith)
    obtain ⟨η, hη, h⟩ := exists_logNorm_weightedLinfty_le A hε'
    refine ⟨η, hη, ?_⟩
    have hdε : dmax * (ε / (dmax + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    have h1 : dmin * (VectorNorm.weightedLinfty hη).logNorm A ≤ dmin * a + ε := by
      have := mul_le_mul_of_nonneg_left h hmin
      have := mul_le_mul_of_nonneg_right hd hε'.le
      nlinarith
    have h2 : dmax * (VectorNorm.weightedLinfty hη).logNorm A ≤ dmax * a + ε := by
      have := mul_le_mul_of_nonneg_left h hmax
      nlinarith
    have h1' : dmin * (VectorNorm.weightedLinfty hη).logNorm A ≤ max (dmin * a) (dmax * a) + ε := by
      linarith [le_max_left (dmin * a) (dmax * a)]
    have h2' : dmax * (VectorNorm.weightedLinfty hη).logNorm A ≤ max (dmin * a) (dmax * a) + ε := by
      linarith [le_max_right (dmin * a) (dmax * a)]
    linarith [max_le h1' h2']

/-- **Eigenvector weights for scalar dissipation, firing-rate model**: a positive right eigenvector
of `M` for its spectral abscissa attains the infimum. -/
@[blueprint "lem:neural-scalar-firing-rate-attained-of-eigenvector"
  (title := "Eigenvector weights for scalar dissipation, firing-rate model")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:thm:neural-non-Euclidean:scalar:firing-rate}, if
    $v \in \mathbb{R}^n_{>0}$ is a right eigenvector of $M$ for $\alpha(M)$, the bound at
    $\eta = v$ equals $-\gamma + \max\{d_{\min} \alpha(M), d_{\max} \alpha(M)\}$. -/)
  (proof := /-- As for \cref{lem:neural-zero-slope-Hopfield-attained-of-eigenvector}, with
    \cref{ctds:fact:optimal-norms-nonnegative:irreducible:metzler} applied to $M$. -/)]
theorem max_logNorm_weightedLinfty_scalar_eq [Nonempty ι] (A : Matrix ι ι ℝ)
    {γ dmin dmax : ℝ} (hmin : 0 ≤ dmin) (hd : dmin ≤ dmax) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hwM : metzlerMajorant A *ᵥ w = (metzlerMajorant A).spectralAbscissa • w) :
    max ((VectorNorm.weightedLinfty hw).logNorm (-diagonal (fun _ => γ) + dmin • A))
        ((VectorNorm.weightedLinfty hw).logNorm (-diagonal (fun _ => γ) + dmax • A)) =
      -γ + max (dmin * (metzlerMajorant A).spectralAbscissa)
        (dmax * (metzlerMajorant A).spectralAbscissa) := by
  rw [logNorm_neg_diagonal_const_add_smul _ _ hmin, logNorm_neg_diagonal_const_add_smul _ _
    (hmin.trans hd), max_add_add_left, logNorm_linfty_diagonal_eq_logNorm_metzlerMajorant,
    logNorm_weightedLinfty_eq_spectralAbscissa (isMetzler_metzlerMajorant A) hw hwM]

/-- **Dominant eigenvector weights for scalar dissipation, firing-rate model**: for an irreducible
Metzler majorant `M`, the right dominant eigenvector `v > 0` of `M` attains the infimum.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.6 (iii). -/
@[blueprint "ctds:thm:neural-non-Euclidean:scalar:firing-rate-attained"
  (title := "Dominant eigenvector weights for scalar dissipation, firing-rate model")
  (statement := /-- In the setting of \cref{ctds:thm:neural-non-Euclidean:scalar:firing-rate}, let
    $M$ be irreducible (\cref{ctds:thm:pf:Metzler:iv}).  Then $M$ has a right dominant
    eigenvector $v \in \mathbb{R}^n_{>0}$, $M v = \alpha(M) v$, and the bound at $\eta = v$
    equals $-\gamma + \max\{d_{\min} \alpha(M), d_{\max} \alpha(M)\}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.6 (iii). -/)
  (proof := /-- Perron--Frobenius gives a positive right eigenvector of $M$ for $\alpha(M)$
    (\cref{lem:exists-pos-mulVec-eq-spectralAbscissa-smul}); apply
    \cref{lem:neural-scalar-firing-rate-attained-of-eigenvector}. -/)]
theorem exists_max_logNorm_weightedLinfty_scalar_eq_of_isIrreducible [Nonempty ι]
    (A : Matrix ι ι ℝ) {γ dmin dmax : ℝ} (hmin : 0 ≤ dmin) (hd : dmin ≤ dmax)
    (hM : (metzlerMajorant A - diagonal (metzlerMajorant A).diag).IsIrreducible) :
    ∃ (v : ι → ℝ) (hv : ∀ i, 0 < v i),
      metzlerMajorant A *ᵥ v = (metzlerMajorant A).spectralAbscissa • v ∧
      max ((VectorNorm.weightedLinfty hv).logNorm (-diagonal (fun _ => γ) + dmin • A))
          ((VectorNorm.weightedLinfty hv).logNorm (-diagonal (fun _ => γ) + dmax • A)) =
        -γ + max (dmin * (metzlerMajorant A).spectralAbscissa)
          (dmax * (metzlerMajorant A).spectralAbscissa) := by
  obtain ⟨v, hv, hMv⟩ := exists_pos_mulVec_eq_spectralAbscissa_smul hM
  exact ⟨v, hv, hMv, max_logNorm_weightedLinfty_scalar_eq A hmin hd hv hMv⟩

open scoped LogNorm in
/-- A lower bound `‖y + t x‖ ≥ ‖y‖ + t K` for all `t > 0` gives `⟦x; y⟧ ≥ ‖y‖ K`. -/
@[blueprint "lem:neural-mul-le-normPairing-of-forall-le"
  (title := "Lower bounds on the pairing of a norm")
  (latexEnv := "lemma")
  (statement := /-- In a real normed space, if $\|y + t x\| \ge \|y\| + t K$ for every $t > 0$,
    then $\|y\| K \le \pair{x}{y}$ for the pairing of the norm
    (\cref{def:regularPairing-ofNorm}). -/)
  (proof := /-- The right derivative of $t \mapsto \|y + t x\|$ at $0$ is the limit of difference
    quotients, each at least $K$. -/)]
theorem mul_le_normPairing_of_forall_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} {K : ℝ} (h : ∀ t > 0, ‖y‖ + t * K ≤ ‖y + t • x‖) : ‖y‖ * K ≤ ⟦x; y⟧ := by
  rw [RegularPairing.ofNorm_apply]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg y)
  refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope'
    (show (0 : ℝ) ∉ Ioi 0 from lt_irrefl (0 : ℝ))).1 (hasDerivWithinAt_norm_add_smul x y)) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  rw [slope_def_field, sub_zero, zero_smul, add_zero, le_div_iff₀ ht']
  linarith [h t ht']



open scoped LogNorm in
/-- If `i` is a coordinate where `x - y` attains its weighted `ℓ∞` norm, the quotient
`(F x - F y)ᵢ / (x - y)ᵢ` is a lower bound on `osL_{∞,[η]⁻¹}(F)`. -/
@[blueprint "lem:neural-div-le-oneSidedLipschitz-weightedLinfty"
  (title := "Coordinate lower bounds, weighted $\\ell_\\infty$ norm")
  (latexEnv := "lemma")
  (statement := /-- Let $\eta \in \mathbb{R}^n_{>0}$, $F : \mathbb{R}^n \to \mathbb{R}^n$ and
    $x, y \in \mathbb{R}^n$ with $x_i \ne y_i$ and $|x_j - y_j| / \eta_j \le |x_i - y_i| / \eta_i$
    for every $j$. Then $(F(x) - F(y))_i / (x_i - y_i) \le \operatorname{osL}_{\infty,
    [\eta]^{-1}}(F)$ (\cref{def:vectorNorm-oneSidedLipschitz}). -/)
  (proof := /-- With $w = x - y$, $z = F(x) - F(y)$ and $t > 0$,
    $\|w + t z\|_{\infty,[\eta]^{-1}} \ge |w_i + t z_i| / \eta_i \ge \|w\| (1 + t z_i / w_i)$;
    apply \cref{lem:neural-mul-le-normPairing-of-forall-le}. -/)]
theorem div_le_oneSidedLipschitz_weightedLinfty {η : ι → ℝ} (hη : ∀ i, 0 < η i)
    (F : (ι → ℝ) → ι → ℝ) {x y : ι → ℝ} {i : ι} (hi : x i ≠ y i)
    (hmax : ∀ j, |x j - y j| / η j ≤ |x i - y i| / η i) :
    (((F x - F y) i / (x i - y i) : ℝ) : EReal) ≤
      (VectorNorm.weightedLinfty hη).oneSidedLipschitz univ F := by
  set N := VectorNorm.weightedLinfty hη
  rw [VectorNorm.oneSidedLipschitz_univ]
  have hxy : WithVectorNorm.of N x ≠ WithVectorNorm.of N y := fun h => hi (by
    simpa using congrArg (fun z : WithVectorNorm N => z.vec i) h)
  refine (EReal.coe_le_coe_iff.2 ?_).trans (le_oneSidedLipschitz (mem_univ _) (mem_univ _) hxy)
  set w : WithVectorNorm N := WithVectorNorm.of N x - WithVectorNorm.of N y
  set z : WithVectorNorm N := WithVectorNorm.of N (F x) - WithVectorNorm.of N (F y)
  have hwi : w.vec i = x i - y i := rfl
  have hzi : z.vec i = (F x - F y) i := rfl
  have hw0 : x i - y i ≠ 0 := sub_ne_zero.2 hi
  have : Nonempty ι := ⟨i⟩
  have hnw : ‖w‖ = |x i - y i| / η i := by
    rw [WithVectorNorm.norm_def, VectorNorm.weightedLinfty_apply]
    exact le_antisymm (ciSup_le hmax)
      (le_ciSup (f := fun j => |w.vec j| / η j) (Finite.bddAbove_range _) i)
  have ha : 0 < ‖w‖ := by rw [hnw]; exact div_pos (abs_pos.2 hw0) (hη i)
  have key : ‖w‖ * (‖w‖ * ((F x - F y) i / (x i - y i))) ≤ ⟦z; w⟧ := by
    refine mul_le_normPairing_of_forall_le fun t ht => ?_
    have h1 : |(w + t • z).vec i| / η i ≤ ‖w + t • z‖ := by
      rw [WithVectorNorm.norm_def, VectorNorm.weightedLinfty_apply]
      exact le_ciSup (f := fun j => |(w + t • z).vec j| / η j) (Finite.bddAbove_range _) i
    refine le_trans ?_ h1
    rw [WithVectorNorm.vec_add, WithVectorNorm.vec_smul, Pi.add_apply, Pi.smul_apply, hwi, hzi,
      smul_eq_mul, hnw]
    rw [show ∀ a q : ℝ, a / η i + t * (a / η i * q) = (a + t * (a * q)) / η i by
      intro a q; ring]
    refine div_le_div_of_nonneg_right ?_ (hη i).le
    rcases hw0.lt_or_gt with h | h
    · rw [abs_of_neg h]
      have : -(x i - y i) + t * (-(x i - y i) * ((F x - F y) i / (x i - y i))) =
          -(x i - y i + t * (F x - F y) i) := by field_simp; ring
      rw [this]; exact neg_le_abs _
    · rw [abs_of_pos h]
      have : x i - y i + t * ((x i - y i) * ((F x - F y) i / (x i - y i))) =
          x i - y i + t * (F x - F y) i := by field_simp
      rw [this]; exact le_abs_self _
  rw [le_div_iff₀ (by positivity)]
  nlinarith [key]


open scoped LogNorm in
/-- If `x - y` is supported on the coordinate `j`, the weighted column expression of the increment
is a lower bound on `osL_{1,[η]}(F)`. -/
@[blueprint "lem:neural-le-oneSidedLipschitz-weightedL1-of-eq"
  (title := "Coordinate lower bounds, weighted $\\ell_1$ norm")
  (latexEnv := "lemma")
  (statement := /-- Let $\eta \in \mathbb{R}^n_{>0}$, $F : \mathbb{R}^n \to \mathbb{R}^n$ and
    $x, y \in \mathbb{R}^n$ with $x_j \ne y_j$ and $x_k = y_k$ for $k \ne j$. With
    $z = F(x) - F(y)$,
    \[ \frac{z_j}{x_j - y_j} + \sum_{k \ne j} \frac{\eta_k |z_k|}{\eta_j |x_j - y_j|}
      \le \operatorname{osL}_{1,[\eta]}(F) \]
    (\cref{def:vectorNorm-oneSidedLipschitz}). -/)
  (proof := /-- With $w = x - y$ and $t > 0$, $\|w + t z\|_{1,[\eta]} = \eta_j |w_j + t z_j| +
    t \sum_{k \ne j} \eta_k |z_k|$, and $|w_j + t z_j| \ge |w_j| (1 + t z_j / w_j)$; apply
    \cref{lem:neural-mul-le-normPairing-of-forall-le}. -/)]
theorem le_oneSidedLipschitz_weightedL1_of_eq {η : ι → ℝ} (hη : ∀ i, 0 < η i)
    (F : (ι → ℝ) → ι → ℝ) {x y : ι → ℝ} {j : ι} (hj : x j ≠ y j)
    (hk : ∀ k ≠ j, x k = y k) :
    (((F x - F y) j / (x j - y j) +
        ∑ k ∈ Finset.univ.erase j, η k * |(F x - F y) k| / (η j * |x j - y j|) : ℝ) : EReal) ≤
      (VectorNorm.weightedL1 hη).oneSidedLipschitz univ F := by
  set N := VectorNorm.weightedL1 hη
  rw [VectorNorm.oneSidedLipschitz_univ]
  have hxy : WithVectorNorm.of N x ≠ WithVectorNorm.of N y := fun h => hj (by
    simpa using congrArg (fun z : WithVectorNorm N => z.vec j) h)
  refine (EReal.coe_le_coe_iff.2 ?_).trans (le_oneSidedLipschitz (mem_univ _) (mem_univ _) hxy)
  set w : WithVectorNorm N := WithVectorNorm.of N x - WithVectorNorm.of N y
  set z : WithVectorNorm N := WithVectorNorm.of N (F x) - WithVectorNorm.of N (F y)
  have hwk : ∀ k, w.vec k = x k - y k := fun _ => rfl
  have hzk : ∀ k, z.vec k = (F x - F y) k := fun _ => rfl
  have hw0 : x j - y j ≠ 0 := sub_ne_zero.2 hj
  have hsplit : ∀ v : ι → ℝ, ∑ k, η k * |v k| =
      η j * |v j| + ∑ k ∈ Finset.univ.erase j, η k * |v k| := fun v =>
    (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
  have hnw : ‖w‖ = η j * |x j - y j| := by
    rw [WithVectorNorm.norm_def, VectorNorm.weightedL1_apply, hsplit, Finset.sum_eq_zero,
      add_zero, hwk]
    intro k hk'
    rw [hwk, hk k (Finset.ne_of_mem_erase hk'), sub_self, abs_zero, mul_zero]
  have ha : 0 < ‖w‖ := by rw [hnw]; exact mul_pos (hη j) (abs_pos.2 hw0)
  set S := ∑ k ∈ Finset.univ.erase j, η k * |(F x - F y) k|
  have hQ : (F x - F y) j / (x j - y j) +
      ∑ k ∈ Finset.univ.erase j, η k * |(F x - F y) k| / (η j * |x j - y j|) =
      (‖w‖ * ((F x - F y) j / (x j - y j)) + S) / ‖w‖ := by
    rw [← Finset.sum_div, add_div, mul_div_cancel_left₀ _ ha.ne', hnw]
  have key : ‖w‖ * (‖w‖ * ((F x - F y) j / (x j - y j)) + S) ≤ ⟦z; w⟧ := by
    refine mul_le_normPairing_of_forall_le fun t ht => ?_
    rw [WithVectorNorm.norm_def (x := w + t • z), VectorNorm.weightedL1_apply, hsplit]
    simp only [WithVectorNorm.vec_add, WithVectorNorm.vec_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hwk, hzk]
    have hrest : t * S ≤ ∑ k ∈ Finset.univ.erase j, η k * |x k - y k + t * (F x - F y) k| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk' => ?_
      rw [hk k (Finset.ne_of_mem_erase hk'), sub_self, zero_add, abs_mul, abs_of_pos ht]
      linarith
    have hmain : ‖w‖ + t * (‖w‖ * ((F x - F y) j / (x j - y j))) ≤
        η j * |x j - y j + t * (F x - F y) j| := by
      rw [hnw, show ∀ a q : ℝ, η j * a + t * (η j * a * q) = η j * (a + t * (a * q)) by
        intro a q; ring]
      refine mul_le_mul_of_nonneg_left ?_ (hη j).le
      rcases hw0.lt_or_gt with h | h
      · rw [abs_of_neg h]
        have : -(x j - y j) + t * (-(x j - y j) * ((F x - F y) j / (x j - y j))) =
            -(x j - y j + t * (F x - F y) j) := by field_simp; ring
        rw [this]; exact neg_le_abs _
      · rw [abs_of_pos h]
        have : x j - y j + t * ((x j - y j) * ((F x - F y) j / (x j - y j))) =
            x j - y j + t * (F x - F y) j := by field_simp
        rw [this]; exact le_abs_self _
    linarith
  rw [hQ, div_le_div_iff₀ ha (by positivity)]
  nlinarith [key]


/-- A bound `g s ≤ X` for all `s ∈ S`, with `g` continuous, holds on the closure of `S`. -/
@[blueprint "lem:neural-coe-le-of-mem-closure"
  (title := "Extended-real bounds extend to the closure")
  (latexEnv := "lemma")
  (statement := /-- Let $g : \mathbb{R} \to \mathbb{R}$ be continuous, $S \subseteq \mathbb{R}$ and
    $X \in \overline{\mathbb{R}}$ with $g(s) \le X$ for every $s \in S$. Then $g(d) \le X$ for
    every $d$ in the closure of $S$. -/)
  (proof := /-- $\{s : g(s) \le X\}$ is closed and contains $S$. -/)]
theorem coe_le_of_mem_closure {S : Set ℝ} {g : ℝ → ℝ} (hg : Continuous g) {X : EReal}
    (h : ∀ s ∈ S, ((g s : ℝ) : EReal) ≤ X) {d : ℝ} (hd : d ∈ closure S) :
    ((g d : ℝ) : EReal) ≤ X :=
  closure_minimal (s := S) (t := {s | ((g s : ℝ) : EReal) ≤ X}) h
    (isClosed_le (continuous_coe_real_ereal.comp hg) continuous_const) hd

/-- For every secant slope `s` of `φ_j`, the weighted column `j` of `-C + s A` in the column-sum
formula of `μ_{1,[η]}` is a lower bound on `osL_{1,[η]}` of the Hopfield field. -/
@[blueprint "lem:neural-column-le-oneSidedLipschitz-hopfieldField"
  (title := "Columns of secant matrices bound the Hopfield constant")
  (latexEnv := "lemma")
  (statement := /-- Let $\eta \in \mathbb{R}^n_{>0}$, $a \ne b$ and
    $s = (\varphi_j(a) - \varphi_j(b))/(a - b)$. With $B = -C + s A$,
    $b_{jj} + \sum_{k \ne j} |b_{kj}| \eta_k / \eta_j \le
    \operatorname{osL}_{1,[\eta]}(f_{\mathrm{HNN}}(\cdot, u))$
    (\cref{ctds:eq:Hopfield}). -/)
  (proof := /-- At $x = a e_j$, $y = b e_j$ the increment of the field is $(a - b) B e_j$
    (\cref{lem:neural-hopfieldField-sub}); apply
    \cref{lem:neural-le-oneSidedLipschitz-weightedL1-of-eq}. -/)]
theorem column_le_oneSidedLipschitz_hopfieldField (c : ι → ℝ) (A : Matrix ι ι ℝ) (φ : ι → ℝ → ℝ)
    {η : ι → ℝ} (hη : ∀ i, 0 < η i)
    (u : ι → ℝ) (j : ι) {a b : ℝ} (hab : a ≠ b) :
    (((-diagonal c + ((φ j a - φ j b) / (a - b)) • A) j j +
        ∑ k ∈ Finset.univ.erase j,
          |(-diagonal c + ((φ j a - φ j b) / (a - b)) • A) k j| * η k / η j : ℝ) : EReal) ≤
      (VectorNorm.weightedL1 hη).oneSidedLipschitz univ (hopfieldField c A φ u) := by
  set s := (φ j a - φ j b) / (a - b)
  set B := -diagonal c + s • A
  have hab' : a - b ≠ 0 := sub_ne_zero.2 hab
  have hxy : Pi.single j a - Pi.single j b = (Pi.single j (a - b) : ι → ℝ) := by
    rw [Pi.single_sub]
  have hinc : hopfieldField c A φ u (Pi.single j a) - hopfieldField c A φ u (Pi.single j b) =
      fun k => B k j * (a - b) := by
    rw [hopfieldField_sub (d := fun _ => s) fun k => ?_, hopfieldVertex_const, hxy]
    · ext k; simp [B, mulVec, dotProduct, Pi.single_apply]
    · rcases eq_or_ne k j with rfl | hk
      · simp [s, div_mul_cancel₀ _ hab']
      · simp [hk]
  have h := le_oneSidedLipschitz_weightedL1_of_eq hη (hopfieldField c A φ u)
    (x := Pi.single j a) (y := Pi.single j b) (j := j) (by simpa using hab)
    (fun k hk => by simp [hk])
  refine le_trans (le_of_eq ?_) h
  congr 1
  simp only [hinc, Pi.single_eq_same]
  congr 1
  · field_simp
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [abs_mul]
    field_simp


/-- For every nonnegative secant slope `s` of `φ_i`, the weighted row `i` of `-C + s A` in the
row-sum formula of `μ_{∞,[η]⁻¹}` is a lower bound on `osL_{∞,[η]⁻¹}` of the firing-rate field. -/
@[blueprint "lem:neural-row-le-oneSidedLipschitz-firingRateField"
  (title := "Rows of secant matrices bound the firing-rate constant")
  (latexEnv := "lemma")
  (statement := /-- Let $\eta \in \mathbb{R}^n_{>0}$, $a \ne b$ and
    $s = (\varphi_i(a) - \varphi_i(b))/(a - b) \ge 0$. With $B = -C + s A$,
    $b_{ii} + \sum_{j \ne i} |b_{ij}| \eta_j / \eta_i \le
    \operatorname{osL}_{\infty,[\eta]^{-1}}(f_{\mathrm{FR}}(\cdot, u))$
    (\cref{ctds:eq:firing-rate}). -/)
  (proof := /-- Let $v_i = \eta_i$ and $v_j = \eta_j \operatorname{sign}(a_{ij})$ for $j \ne i$, so
    that $(A v)_i = \eta_i (a_{ii} + \sum_{j \ne i} |a_{ij}| \eta_j / \eta_i)$. Choose $x, y$ on
    the line of $v$ with $x - y = t v$, $(Ay + u)_i = b$ and $(Ax + u)_i = a$ (any $t \ne 0$ if
    $(A v)_i = 0$); the coordinate $i$ attains the weighted norm of $x - y$, and
    \cref{lem:neural-div-le-oneSidedLipschitz-weightedLinfty} gives the bound. -/)]
theorem row_le_oneSidedLipschitz_firingRateField (c : ι → ℝ) (A : Matrix ι ι ℝ) (φ : ι → ℝ → ℝ)
    {η : ι → ℝ} (hη : ∀ i, 0 < η i)
    (u : ι → ℝ) (i : ι) {a b : ℝ} (hab : a ≠ b) (hs : 0 ≤ (φ i a - φ i b) / (a - b)) :
    (((-diagonal c + ((φ i a - φ i b) / (a - b)) • A) i i +
        ∑ j ∈ Finset.univ.erase i,
          |(-diagonal c + ((φ i a - φ i b) / (a - b)) • A) i j| * η j / η i : ℝ) : EReal) ≤
      (VectorNorm.weightedLinfty hη).oneSidedLipschitz univ (firingRateField c A φ u) := by
  set s := (φ i a - φ i b) / (a - b)
  have hab' : a - b ≠ 0 := sub_ne_zero.2 hab
  set v : ι → ℝ := fun j => if j = i then η i else η j * (SignType.sign (A i j) : ℝ)
  set m := (A *ᵥ v) i
  -- a pair of points with increment `t v` whose `i`-th secant is `s`
  obtain ⟨x, y, t, ht, hxy, hsec⟩ : ∃ (x y : ι → ℝ) (t : ℝ), t ≠ 0 ∧ x - y = t • v ∧
      φ i ((A *ᵥ x + u) i) - φ i ((A *ᵥ y + u) i) = s * (t * m) := by
    by_cases hm : m = 0
    · refine ⟨v, 0, 1, one_ne_zero, by simp, ?_⟩
      simp [hm, m]
    · refine ⟨((b - u i) / m + (a - b) / m) • v, ((b - u i) / m) • v, (a - b) / m,
        div_ne_zero hab' hm, by rw [← sub_smul]; ring_nf, ?_⟩
      simp only [mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [show ((b - u i) / m + (a - b) / m) * m + u i = a by field_simp; ring,
        show (b - u i) / m * m + u i = b by field_simp; ring,
        show s * ((a - b) / m * m) = φ i a - φ i b by
          rw [div_mul_cancel₀ _ hm]; exact div_mul_cancel₀ _ hab']
  have hvi : v i = η i := by simp [v]
  have hxyi : x i - y i = t * η i := by rw [← Pi.sub_apply, hxy, Pi.smul_apply, hvi, smul_eq_mul]
  have hxi : x i ≠ y i := sub_ne_zero.1 (by rw [hxyi]; exact mul_ne_zero ht (hη i).ne')
  have hmax : ∀ j, |x j - y j| / η j ≤ |x i - y i| / η i := by
    intro j
    rw [hxyi, abs_mul, abs_of_pos (hη i), mul_div_cancel_right₀ _ (hη i).ne', ← Pi.sub_apply, hxy,
      Pi.smul_apply, smul_eq_mul, abs_mul, mul_div_assoc]
    refine mul_le_of_le_one_right (abs_nonneg t) ?_
    rw [div_le_one (hη j)]
    by_cases hj : j = i
    · simp [v, hj, abs_of_pos (hη i)]
    · simp only [v, hj, ite_false, abs_mul, abs_of_pos (hη j)]
      refine mul_le_of_le_one_right (hη j).le ?_
      rcases SignType.sign (A i j) with _ | _ | _ <;> simp
  have h := div_le_oneSidedLipschitz_weightedLinfty hη (firingRateField c A φ u) hxi hmax
  refine le_trans (le_of_eq ?_) h
  congr 1
  have hzi : (firingRateField c A φ u x - firingRateField c A φ u y) i =
      -c i * (t * η i) + s * (t * m) := by
    have e : ∀ z, firingRateField c A φ u z i = -(c i * z i) + φ i ((A *ᵥ z + u) i) := fun z => by
      rw [firingRateField, firingRateMap, Pi.add_apply, Pi.neg_apply, mulVec_diagonal,
        elementwiseMap_apply]
    rw [Pi.sub_apply, e, e, ← hxyi]
    linear_combination hsec
  have hm : m = A i i * η i + ∑ j ∈ Finset.univ.erase i, |A i j| * η j := by
    simp only [m, mulVec, dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hvi]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [v, Finset.ne_of_mem_erase hj, ite_false]
    rw [show A i j * (η j * (SignType.sign (A i j) : ℝ)) =
      ((SignType.sign (A i j) : ℝ) * A i j) * η j by ring, sign_mul_self]
  have hBii : (-diagonal c + s • A) i i = -c i + s * A i i := by simp
  have hsum : ∑ j ∈ Finset.univ.erase i, |(-diagonal c + s • A) i j| * η j / η i =
      s * (∑ j ∈ Finset.univ.erase i, |A i j| * η j) / η i := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [diagonal_apply_ne _ (Finset.ne_of_mem_erase hj).symm, abs_mul, abs_of_nonneg hs]
    ring
  rw [hzi, hxyi, hm, hBii, hsum]
  have := (hη i).ne'
  field_simp
  ring

/-! ### Sharpness -/

/-- **Equality for a given activation function, Hopfield model**: if the secant slopes of each
activation function have infimum `d_min` and supremum `d_max`, the bound of the Hopfield model holds
with equality, for every input and every synaptic matrix.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 10.7. -/
@[blueprint "ctds:rem:neural-sharpness:Hopfield"
  (title := "Equality for a given activation function, Hopfield model")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:thm:neural-non-Euclidean:bounds:Hopfield}, if the
    secant
    slopes $(\varphi_i(x) - \varphi_i(y))/(x - y)$, $x \neq y$, of each activation function have
    infimum $d_{\min}$ and supremum $d_{\max}$, the bound holds with equality for every
    $u$ and every $A$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~10.7. -/)
  (proof := /-- The upper bound is \cref{ctds:thm:neural-non-Euclidean:bounds:Hopfield}.
    Increments along a coordinate
    direction (Hopfield) or along a sign pattern (firing-rate) bound the one-sided Lipschitz
    constant below by the column (row) expression of the log norm of $-C + s A$ for every secant
    slope $s$; pass to the closure of the secant slopes, which contains $d_{\min}$ and
    $d_{\max}$. -/)]
theorem oneSidedLipschitz_hopfieldField_weightedL1_eq [Nonempty ι] {c : ι → ℝ}
    {A : Matrix ι ι ℝ}
    {dmin dmax : ℝ} (hmin : 0 ≤ dmin) (hd : dmin ≤ dmax)
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, SlopeRestricted dmin dmax (φ i))
    (hinf : ∀ i, IsGLB {s | ∃ x y, x ≠ y ∧ s = (φ i x - φ i y) / (x - y)} dmin)
    (hsup : ∀ i, IsLUB {s | ∃ x y, x ≠ y ∧ s = (φ i x - φ i y) / (x - y)} dmax)
    {η : ι → ℝ} (hη : ∀ i, 0 < η i) (u : ι → ℝ) :
    (VectorNorm.weightedL1 hη).oneSidedLipschitz univ (hopfieldField c A φ u) =
      ((max ((VectorNorm.weightedL1 hη).logNorm (-diagonal c + dmin • A))
        ((VectorNorm.weightedL1 hη).logNorm (-diagonal c + dmax • A)) : ℝ) : EReal) := by
  refine le_antisymm (oneSidedLipschitz_hopfieldField_weightedL1_le hmin hd hφ hη u) ?_
  -- the column of `j` in `-C + d A`, `d` a limit of secant slopes of `φ_j`, is a lower bound
  have hd' : ∀ d, (∀ j, d ∈ closure {s | ∃ x y, x ≠ y ∧ s = (φ j x - φ j y) / (x - y)}) →
      (((VectorNorm.weightedL1 hη).logNorm (-diagonal c + d • A) : ℝ) : EReal) ≤
        (VectorNorm.weightedL1 hη).oneSidedLipschitz univ (hopfieldField c A φ u) := by
    intro d hdS
    rw [logNorm_l1_diagonal]
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      fun j => (-diagonal c + d • A) j j +
        ∑ k ∈ Finset.univ.erase j, |(-diagonal c + d • A) k j| * η k / η j
    rw [hj]
    refine coe_le_of_mem_closure (g := fun s => (-diagonal c + s • A) j j +
        ∑ k ∈ Finset.univ.erase j, |(-diagonal c + s • A) k j| * η k / η j)
      (by simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
          fun_prop) ?_ (hdS j)
    rintro s ⟨a, b, hab, rfl⟩
    exact column_le_oneSidedLipschitz_hopfieldField c A φ hη u j hab
  have hne : ∀ j, {s | ∃ x y, x ≠ y ∧ s = (φ j x - φ j y) / (x - y)}.Nonempty := fun j =>
    ⟨_, 1, 0, one_ne_zero, rfl⟩
  rw [Monotone.map_max EReal.coe_strictMono.monotone]
  exact max_le (hd' _ fun j => (hinf j).mem_closure (hne j))
    (hd' _ fun j => (hsup j).mem_closure (hne j))

/-- **Equality for a given activation function, firing-rate model**: if the secant slopes of each
activation function have infimum `d_min` and supremum `d_max`, the bound of the firing-rate model
holds
with equality, for every input and every synaptic matrix.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 10.7. -/
@[blueprint "ctds:rem:neural-sharpness:firing-rate"
  (title := "Equality for a given activation function, firing-rate model")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:thm:neural-non-Euclidean:bounds:firing-rate}, if
    the secant
    slopes $(\varphi_i(x) - \varphi_i(y))/(x - y)$, $x \neq y$, of each activation function have
    infimum $d_{\min}$ and supremum $d_{\max}$, the bound holds with equality for every
    $u$ and every $A$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~10.7. -/)
  (proof := /-- The upper bound is \cref{ctds:thm:neural-non-Euclidean:bounds:firing-rate}.
    Increments along a coordinate
    direction (Hopfield) or along a sign pattern (firing-rate) bound the one-sided Lipschitz
    constant below by the column (row) expression of the log norm of $-C + s A$ for every secant
    slope $s$; pass to the closure of the secant slopes, which contains $d_{\min}$ and
    $d_{\max}$. -/)]
theorem oneSidedLipschitz_firingRateField_weightedLinfty_eq [Nonempty ι]
    {c : ι → ℝ} {A : Matrix ι ι ℝ}
    {dmin dmax : ℝ} (hmin : 0 ≤ dmin) (hd : dmin ≤ dmax)
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, SlopeRestricted dmin dmax (φ i))
    (hinf : ∀ i, IsGLB {s | ∃ x y, x ≠ y ∧ s = (φ i x - φ i y) / (x - y)} dmin)
    (hsup : ∀ i, IsLUB {s | ∃ x y, x ≠ y ∧ s = (φ i x - φ i y) / (x - y)} dmax)
    {η : ι → ℝ} (hη : ∀ i, 0 < η i) (u : ι → ℝ) :
    (VectorNorm.weightedLinfty hη).oneSidedLipschitz univ (firingRateField c A φ u) =
      ((max ((VectorNorm.weightedLinfty hη).logNorm (-diagonal c + dmin • A))
        ((VectorNorm.weightedLinfty hη).logNorm (-diagonal c + dmax • A)) : ℝ) : EReal) := by
  refine le_antisymm (oneSidedLipschitz_firingRateField_weightedLinfty_le hmin hd hφ hη u) ?_
  -- the row of `i` in `-C + d A`, `d` a limit of secant slopes of `φ_i`, is a lower bound
  have hd' : ∀ d, (∀ i, d ∈ closure {s | ∃ x y, x ≠ y ∧ s = (φ i x - φ i y) / (x - y)}) →
      (((VectorNorm.weightedLinfty hη).logNorm (-diagonal c + d • A) : ℝ) : EReal) ≤
        (VectorNorm.weightedLinfty hη).oneSidedLipschitz univ (firingRateField c A φ u) := by
    intro d hdS
    rw [logNorm_linfty_diagonal]
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      fun i => (-diagonal c + d • A) i i +
        ∑ j ∈ Finset.univ.erase i, |(-diagonal c + d • A) i j| * η j / η i
    rw [hi]
    refine coe_le_of_mem_closure (g := fun s => (-diagonal c + s • A) i i +
        ∑ j ∈ Finset.univ.erase i, |(-diagonal c + s • A) i j| * η j / η i)
      (by simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
          fun_prop) ?_ (hdS i)
    rintro s ⟨a, b, hab, rfl⟩
    exact row_le_oneSidedLipschitz_firingRateField c A φ hη u i hab
      (hmin.trans (slopeRestricted_iff_secant.1 (hφ i) a b hab).1)
  have hne : ∀ i, {s | ∃ x y, x ≠ y ∧ s = (φ i x - φ i y) / (x - y)}.Nonempty := fun i =>
    ⟨_, 1, 0, one_ne_zero, rfl⟩
  rw [Monotone.map_max EReal.coe_strictMono.monotone]
  exact max_le (hd' _ fun i => (hinf i).mem_closure (hne i))
    (hd' _ fun i => (hsup i).mem_closure (hne i))

/-! ### Contractivity under a Metzler majorant condition -/

/-- **Eigenvector weights under a Metzler majorant condition, Hopfield model**: for `C = I`,
`(0, 1)` slope-restricted activations and `α(M) < 1`, the Hopfield model is strongly
infinitesimally contracting with rate `c⋆ = 1 - max {0, α(M)}` in the norm weighted by a positive
left eigenvector of `M`. -/
@[blueprint "lem:neural-Metzler-Hopfield-of-eigenvector"
  (title := "Contractivity in eigenvector-weighted norms, Hopfield model")
  (latexEnv := "lemma")
  (statement := /-- Let $C = I_n$, let the activation functions be $(0, 1)$ slope-restricted, let
    $M = \lceil A \rceil_{\mathrm{Mzr}}$ satisfy $\alpha(M) < 1$, and let
    $c^\star = 1 - \max\{0, \alpha(M)\}$.  If $w \in \mathbb{R}^n_{>0}$ is a left
    eigenvector of $M$ for $\alpha(M)$, then
    for every input the Hopfield model is strongly infinitesimally contracting with respect to
    $\|\cdot\|_{1,[w]}$ with rate $c^\star$: its one-sided Lipschitz constant is at most
    $-c^\star$. -/)
  (proof := /-- \cref{ctds:thm:neural-non-Euclidean:bounds:Hopfield} and
    \cref{lem:neural-scalar-Hopfield-attained-of-eigenvector} with $\gamma = 1$, $d_{\min} = 0$,
    $d_{\max} = 1$. -/)]
theorem oneSidedLipschitz_hopfieldField_le_of_metzlerMajorant {A : Matrix ι ι ℝ}
    {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hwM : w ᵥ* metzlerMajorant A = (metzlerMajorant A).spectralAbscissa • w) {φ : ι → ℝ → ℝ}
      (hφ : ∀ i, SlopeRestricted 0 1 (φ i)) (u : ι → ℝ) :
    (VectorNorm.weightedL1 hw).oneSidedLipschitz univ (hopfieldField 1 A φ u) ≤
      ((-(1 - max 0 (metzlerMajorant A).spectralAbscissa) : ℝ) : EReal) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [oneSidedLipschitz_of_isEmpty]
    exact bot_le
  refine (oneSidedLipschitz_hopfieldField_weightedL1_le (c := 1)
    le_rfl zero_le_one hφ hw u).trans ?_
  rw [EReal.coe_le_coe_iff, Pi.one_def, logNorm_neg_diagonal_const_add_smul _ _ le_rfl,
    logNorm_neg_diagonal_const_add_smul _ _ zero_le_one,
    logNorm_l1_diagonal_eq_logNorm_metzlerMajorant,
    logNorm_weightedL1_eq_spectralAbscissa (isMetzler_metzlerMajorant A) hw hwM]
  simp only [zero_mul, one_mul, max_add_add_left]
  rw [max_comm]
  linarith

/-- **Irreducible majorant, Hopfield model**: for `C = I`, `(0, 1)` slope-restricted activations,
`α(M) < 1` and an irreducible `M`, the Hopfield model is strongly infinitesimally contracting with
rate `c⋆ = 1 - max {0, α(M)}` in the norm weighted by the left dominant eigenvector of `M`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 10.8 (i). -/
@[blueprint "ctds:cor:neural-Metzler:irreducible:Hopfield"
  (title := "Contractivity under an irreducible Metzler majorant, Hopfield model")
  (latexEnv := "corollary")
  (statement := /-- Let $C = I_n$, let $M = \lceil A \rceil_{\mathrm{Mzr}}$ satisfy
    $\alpha(M) < 1$, and let $c^\star = 1 - \max\{0, \alpha(M)\}$.  If $M$ is irreducible
    (\cref{ctds:thm:pf:Metzler:iv}), then $M$ has a left dominant eigenvector
    $w \in \mathbb{R}^n_{>0}$, $w^\top M = \alpha(M) w^\top$, and for $(0, 1)$ slope-restricted
    activation functions and every input the Hopfield model is strongly infinitesimally
    contracting with respect to $\|\cdot\|_{1,[w]}$ with rate $c^\star$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~10.8 (i). -/)
  (proof := /-- Perron--Frobenius gives a positive left eigenvector of $M$ for $\alpha(M)$
    (\cref{lem:exists-pos-vecMul-eq-spectralAbscissa-smul}); apply
    \cref{lem:neural-Metzler-Hopfield-of-eigenvector}. -/)]
theorem exists_oneSidedLipschitz_hopfieldField_le_of_isIrreducible {A : Matrix ι ι ℝ}
    (hM : (metzlerMajorant A - diagonal (metzlerMajorant A).diag).IsIrreducible) :
    ∃ (w : ι → ℝ) (hw : ∀ i, 0 < w i),
      w ᵥ* metzlerMajorant A = (metzlerMajorant A).spectralAbscissa • w ∧
      ∀ φ : ι → ℝ → ℝ, (∀ i, SlopeRestricted 0 1 (φ i)) → ∀ u : ι → ℝ,
        (VectorNorm.weightedL1 hw).oneSidedLipschitz univ (hopfieldField 1 A φ u) ≤
          ((-(1 - max 0 (metzlerMajorant A).spectralAbscissa) : ℝ) : EReal) := by
  obtain ⟨w, hw, hwM⟩ := exists_pos_vecMul_eq_spectralAbscissa_smul hM
  exact ⟨w, hw, hwM, fun φ hφ u =>
    oneSidedLipschitz_hopfieldField_le_of_metzlerMajorant hw hwM hφ u⟩

/-- **Eigenvector weights under a Metzler majorant condition, firing-rate model**: for `C = I`,
`(0, 1)` slope-restricted activations and `α(M) < 1`, the firing-rate model is strongly
infinitesimally contracting with rate `c⋆ = 1 - max {0, α(M)}` in the norm weighted by a positive
right eigenvector of `M`. -/
@[blueprint "lem:neural-Metzler-firing-rate-of-eigenvector"
  (title := "Contractivity in eigenvector-weighted norms, firing-rate model")
  (latexEnv := "lemma")
  (statement := /-- Let $C = I_n$, let the activation functions be $(0, 1)$ slope-restricted, let
    $M = \lceil A \rceil_{\mathrm{Mzr}}$ satisfy $\alpha(M) < 1$, and let
    $c^\star = 1 - \max\{0, \alpha(M)\}$.  If $v \in \mathbb{R}^n_{>0}$ is a right
    eigenvector of $M$ for $\alpha(M)$, then
    for every input the firing-rate model is strongly infinitesimally contracting with respect to
    $\|\cdot\|_{\infty,[v]^{-1}}$ with rate $c^\star$: its one-sided Lipschitz constant is at most
    $-c^\star$. -/)
  (proof := /-- \cref{ctds:thm:neural-non-Euclidean:bounds:firing-rate} and
    \cref{lem:neural-scalar-firing-rate-attained-of-eigenvector} with $\gamma = 1$,
    $d_{\min} = 0$, $d_{\max} = 1$. -/)]
theorem oneSidedLipschitz_firingRateField_le_of_metzlerMajorant {A : Matrix ι ι ℝ}
    {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hwM : metzlerMajorant A *ᵥ w = (metzlerMajorant A).spectralAbscissa • w) {φ : ι → ℝ → ℝ}
      (hφ : ∀ i, SlopeRestricted 0 1 (φ i)) (u : ι → ℝ) :
    (VectorNorm.weightedLinfty hw).oneSidedLipschitz univ (firingRateField 1 A φ u) ≤
      ((-(1 - max 0 (metzlerMajorant A).spectralAbscissa) : ℝ) : EReal) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [oneSidedLipschitz_of_isEmpty]
    exact bot_le
  refine (oneSidedLipschitz_firingRateField_weightedLinfty_le (c := 1)
    le_rfl zero_le_one hφ hw u).trans ?_
  rw [EReal.coe_le_coe_iff, Pi.one_def, logNorm_neg_diagonal_const_add_smul _ _ le_rfl,
    logNorm_neg_diagonal_const_add_smul _ _ zero_le_one,
    logNorm_linfty_diagonal_eq_logNorm_metzlerMajorant,
    logNorm_weightedLinfty_eq_spectralAbscissa (isMetzler_metzlerMajorant A) hw hwM]
  simp only [zero_mul, one_mul, max_add_add_left]
  rw [max_comm]
  linarith

/-- **Irreducible majorant, firing-rate model**: for `C = I`, `(0, 1)` slope-restricted
activations, `α(M) < 1` and an irreducible `M`, the firing-rate model is strongly infinitesimally
contracting with rate `c⋆ = 1 - max {0, α(M)}` in the norm weighted by the right dominant
eigenvector of `M`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 10.8 (i). -/
@[blueprint "ctds:cor:neural-Metzler:irreducible:firing-rate"
  (title := "Contractivity under an irreducible Metzler majorant, firing-rate model")
  (latexEnv := "corollary")
  (statement := /-- Let $C = I_n$, let $M = \lceil A \rceil_{\mathrm{Mzr}}$ satisfy
    $\alpha(M) < 1$, and let $c^\star = 1 - \max\{0, \alpha(M)\}$.  If $M$ is irreducible
    (\cref{ctds:thm:pf:Metzler:iv}), then $M$ has a right dominant eigenvector
    $v \in \mathbb{R}^n_{>0}$, $M v = \alpha(M) v$, and for $(0, 1)$ slope-restricted activation
    functions and every input the firing-rate model is strongly infinitesimally contracting with
    respect to $\|\cdot\|_{\infty,[v]^{-1}}$ with rate $c^\star$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~10.8 (i). -/)
  (proof := /-- Perron--Frobenius gives a positive right eigenvector of $M$ for $\alpha(M)$
    (\cref{lem:exists-pos-mulVec-eq-spectralAbscissa-smul}); apply
    \cref{lem:neural-Metzler-firing-rate-of-eigenvector}. -/)]
theorem exists_oneSidedLipschitz_firingRateField_le_of_isIrreducible {A : Matrix ι ι ℝ}
    (hM : (metzlerMajorant A - diagonal (metzlerMajorant A).diag).IsIrreducible) :
    ∃ (v : ι → ℝ) (hv : ∀ i, 0 < v i),
      metzlerMajorant A *ᵥ v = (metzlerMajorant A).spectralAbscissa • v ∧
      ∀ φ : ι → ℝ → ℝ, (∀ i, SlopeRestricted 0 1 (φ i)) → ∀ u : ι → ℝ,
        (VectorNorm.weightedLinfty hv).oneSidedLipschitz univ (firingRateField 1 A φ u) ≤
          ((-(1 - max 0 (metzlerMajorant A).spectralAbscissa) : ℝ) : EReal) := by
  obtain ⟨v, hv, hMv⟩ := exists_pos_mulVec_eq_spectralAbscissa_smul hM
  exact ⟨v, hv, hMv, fun φ hφ u =>
    oneSidedLipschitz_firingRateField_le_of_metzlerMajorant hv hMv hφ u⟩

/-- **Every majorant, Hopfield model**: for `C = I`, `α(M) < 1` and every `c ∈ (0, c⋆)`, some
weight `η > 0` makes the Hopfield model strongly infinitesimally contracting with rate `c`, for
every `(0, 1)` slope-restricted activation and every input.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 10.8 (ii). -/
@[blueprint "ctds:cor:neural-Metzler:reducible:Hopfield"
  (title := "Contractivity under a Metzler majorant condition, Hopfield model")
  (latexEnv := "corollary")
  (statement := /-- In the setting of \cref{ctds:cor:neural-Metzler:irreducible:Hopfield}, without
    irreducibility, for every $c \in (0, c^\star)$ there exists $\eta \in \mathbb{R}^n_{>0}$ such
    that the Hopfield model is strongly infinitesimally contracting with respect to
    $\|\cdot\|_{1,[\eta]}$ with
    rate $c$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~10.8 (ii). -/)
  (proof := /-- By \cref{ctds:thm:neural-non-Euclidean:scalar:Hopfield} the infimum over the weights
    of the bound is $-c^\star < -c$; pick a weight with bound at most $-c$ and apply
    \cref{ctds:thm:neural-non-Euclidean:bounds:Hopfield}. -/)]
theorem exists_weight_oneSidedLipschitz_hopfieldField_le {A : Matrix ι ι ℝ}
    {c : ℝ}
    (hcs : c < 1 - max 0 (metzlerMajorant A).spectralAbscissa) :
    ∃ (η : ι → ℝ) (hη : ∀ i, 0 < η i), ∀ φ : ι → ℝ → ℝ, (∀ i, SlopeRestricted 0 1 (φ i)) →
      ∀ u, (VectorNorm.weightedL1 hη).oneSidedLipschitz univ (hopfieldField 1 A φ u) ≤
        ((-c : ℝ) : EReal) := by
  set a := (metzlerMajorant A).spectralAbscissa
  obtain ⟨η, hη, h⟩ := exists_logNorm_weightedL1_le A (sub_pos.2 hcs)
  refine ⟨η, hη, fun φ hφ u => ?_⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [oneSidedLipschitz_of_isEmpty]
    exact bot_le
  refine (oneSidedLipschitz_hopfieldField_weightedL1_le (c := 1)
    le_rfl zero_le_one hφ hη u).trans ?_
  rw [EReal.coe_le_coe_iff, Pi.one_def, logNorm_neg_diagonal_const_add_smul _ _ le_rfl,
    logNorm_neg_diagonal_const_add_smul _ _ zero_le_one, max_le_iff]
  constructor <;> linarith [le_max_left 0 a, le_max_right 0 a]

/-- **Every majorant, firing-rate model**: for `C = I`, `α(M) < 1` and every `c ∈ (0, c⋆)`, some
weight `η > 0` makes the firing-rate model strongly infinitesimally contracting with rate `c`, for
every `(0, 1)` slope-restricted activation and every input.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 10.8 (ii). -/
@[blueprint "ctds:cor:neural-Metzler:reducible:firing-rate"
  (title := "Contractivity under a Metzler majorant condition, firing-rate model")
  (latexEnv := "corollary")
  (statement := /-- In the setting of \cref{ctds:cor:neural-Metzler:irreducible:firing-rate},
    without
    irreducibility, for every $c \in (0, c^\star)$ there exists $\eta \in \mathbb{R}^n_{>0}$ such
    that the firing-rate model is strongly infinitesimally contracting with respect to
    $\|\cdot\|_{\infty,[\eta]^{-1}}$ with
    rate $c$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~10.8 (ii). -/)
  (proof := /-- By \cref{ctds:thm:neural-non-Euclidean:scalar:firing-rate} the infimum over the
    weights
    of the bound is $-c^\star < -c$; pick a weight with bound at most $-c$ and apply
    \cref{ctds:thm:neural-non-Euclidean:bounds:firing-rate}. -/)]
theorem exists_weight_oneSidedLipschitz_firingRateField_le {A : Matrix ι ι ℝ}
    {c : ℝ}
    (hcs : c < 1 - max 0 (metzlerMajorant A).spectralAbscissa) :
    ∃ (η : ι → ℝ) (hη : ∀ i, 0 < η i), ∀ φ : ι → ℝ → ℝ, (∀ i, SlopeRestricted 0 1 (φ i)) →
      ∀ u, (VectorNorm.weightedLinfty hη).oneSidedLipschitz univ (firingRateField 1 A φ u) ≤
        ((-c : ℝ) : EReal) := by
  set a := (metzlerMajorant A).spectralAbscissa
  obtain ⟨η, hη, h⟩ := exists_logNorm_weightedLinfty_le A (sub_pos.2 hcs)
  refine ⟨η, hη, fun φ hφ u => ?_⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [oneSidedLipschitz_of_isEmpty]
    exact bot_le
  refine (oneSidedLipschitz_firingRateField_weightedLinfty_le (c := 1)
    le_rfl zero_le_one hφ hη u).trans ?_
  rw [EReal.coe_le_coe_iff, Pi.one_def, logNorm_neg_diagonal_const_add_smul _ _ le_rfl,
    logNorm_neg_diagonal_const_add_smul _ _ zero_le_one, max_le_iff]
  constructor <;> linarith [le_max_left 0 a, le_max_right 0 a]

/-- **Unique equilibrium, Hopfield model**: for `C = I`, `(0, 1)` slope-restricted activations and
`α(M) < 1`, the Hopfield model has a unique equilibrium for each constant input.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 10.8 (iii). -/
@[blueprint "ctds:cor:neural-Metzler:equilibrium:Hopfield-unique"
  (title := "Unique equilibrium under a Metzler majorant condition, Hopfield model")
  (latexEnv := "corollary")
  (statement := /-- In the setting of \cref{ctds:cor:neural-Metzler:reducible:Hopfield}, for each
    constant input
    $u$ the Hopfield model has a unique equilibrium.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~10.8 (iii). -/)
  (proof := /-- Strong infinitesimal contractivity
    (\cref{ctds:cor:neural-Metzler:reducible:Hopfield},
    \cref{ctds:cor:neural-Metzler:reducible:firing-rate}) and the contraction theorem
    (\cref{ctds:thm:main-contractivity-result:ii:equilibrium}). -/)]
theorem existsUnique_hopfieldField_eq_zero_of_metzlerMajorant {A : Matrix ι ι ℝ}
    (hα : (metzlerMajorant A).spectralAbscissa < 1) {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, SlopeRestricted 0 1 (φ i)) (u : ι → ℝ) :
    ∃! x, hopfieldField 1 A φ u x = 0 := by
  have hc : 0 < (1 - max 0 (metzlerMajorant A).spectralAbscissa) / 2 := by
    have := max_lt one_pos hα
    linarith
  obtain ⟨η, hη, h⟩ := exists_weight_oneSidedLipschitz_hopfieldField_le
    (A := A) (c := (1 - max 0 (metzlerMajorant A).spectralAbscissa) / 2) (by linarith)
  exact existsUnique_eq_zero_of_vectorNorm_oneSidedLipschitz_le
    (continuous_hopfieldField _ _ (fun i => (hφ i).lipschitzWith.continuous) u) (h φ hφ u) hc

/-- **Exponential stability, Hopfield model**: the equilibrium of the Hopfield model is globally
exponentially stable.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 10.8 (iii). -/
@[blueprint "ctds:cor:neural-Metzler:equilibrium:Hopfield-GES"
  (title := "Exponential stability under a Metzler majorant condition, Hopfield model")
  (latexEnv := "corollary")
  (statement := /-- In the setting of \cref{ctds:cor:neural-Metzler:equilibrium:Hopfield-unique},
    the
    equilibrium is globally exponentially stable
    (\cref{def:continuousSystem-globallyExponentiallyStable},
    \cref{def:continuousSystem-timeInvariant}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~10.8 (iii). -/)
  (proof := /-- Strong infinitesimal contractivity and the contraction theorem
    (\cref{ctds:thm:main-contractivity-result:ii:equilibrium}). -/)]
theorem globallyExponentiallyStable_hopfieldField_of_metzlerMajorant {A : Matrix ι ι ℝ}
    (hα : (metzlerMajorant A).spectralAbscissa < 1) {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, SlopeRestricted 0 1 (φ i)) {u xe : ι → ℝ} (hxe : hopfieldField 1 A φ u xe = 0) :
    (ContinuousSystem.timeInvariant (fun z _ => hopfieldField 1 A φ u z)
        fun _ _ => ()).GloballyExponentiallyStable xe := by
  have hc : 0 < (1 - max 0 (metzlerMajorant A).spectralAbscissa) / 2 := by
    have := max_lt one_pos hα
    linarith
  obtain ⟨η, hη, h⟩ := exists_weight_oneSidedLipschitz_hopfieldField_le
    (A := A) (c := (1 - max 0 (metzlerMajorant A).spectralAbscissa) / 2) (by linarith)
  open ContinuousSystem in
  exact globallyExponentiallyStableOn_iff_exists_globallyExponentiallyStableWithRateOn.2
    ⟨_, hc, globallyExponentiallyStableWithRateOn_of_vectorNorm_oneSidedLipschitz_le
      (fun _ _ => rfl) (h φ hφ u) (fun _ _ _ _ _ _ _ => mem_univ _) (mem_univ _) hxe⟩

/-- **Unique equilibrium, firing-rate model**: for `C = I`, `(0, 1)` slope-restricted activations
and
`α(M) < 1`, the firing-rate model has a unique equilibrium for each constant input.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 10.8 (iii). -/
@[blueprint "ctds:cor:neural-Metzler:equilibrium:firing-rate-unique"
  (title := "Unique equilibrium under a Metzler majorant condition, firing-rate model")
  (latexEnv := "corollary")
  (statement := /-- In the setting of \cref{ctds:cor:neural-Metzler:reducible:firing-rate}, for each
    constant input
    $u$ the firing-rate model has a unique equilibrium.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~10.8 (iii). -/)
  (proof := /-- Strong infinitesimal contractivity
    (\cref{ctds:cor:neural-Metzler:reducible:Hopfield},
    \cref{ctds:cor:neural-Metzler:reducible:firing-rate}) and the contraction theorem
    (\cref{ctds:thm:main-contractivity-result:ii:equilibrium}). -/)]
theorem existsUnique_firingRateField_eq_zero_of_metzlerMajorant {A : Matrix ι ι ℝ}
    (hα : (metzlerMajorant A).spectralAbscissa < 1) {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, SlopeRestricted 0 1 (φ i)) (u : ι → ℝ) :
    ∃! x, firingRateField 1 A φ u x = 0 := by
  have hc : 0 < (1 - max 0 (metzlerMajorant A).spectralAbscissa) / 2 := by
    have := max_lt one_pos hα
    linarith
  obtain ⟨η, hη, h⟩ := exists_weight_oneSidedLipschitz_firingRateField_le
    (A := A) (c := (1 - max 0 (metzlerMajorant A).spectralAbscissa) / 2) (by linarith)
  exact existsUnique_eq_zero_of_vectorNorm_oneSidedLipschitz_le
    (continuous_firingRateField _ _ (fun i => (hφ i).lipschitzWith.continuous) u) (h φ hφ u) hc

/-- **Exponential stability, firing-rate model**: the equilibrium of the firing-rate model is
globally
exponentially stable.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 10.8 (iii). -/
@[blueprint "ctds:cor:neural-Metzler:equilibrium:firing-rate-GES"
  (title := "Exponential stability under a Metzler majorant condition, firing-rate model")
  (latexEnv := "corollary")
  (statement := /-- In the setting of \cref{ctds:cor:neural-Metzler:equilibrium:firing-rate-unique},
    the
    equilibrium is globally exponentially stable
    (\cref{def:continuousSystem-globallyExponentiallyStable},
    \cref{def:continuousSystem-timeInvariant}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~10.8 (iii). -/)
  (proof := /-- Strong infinitesimal contractivity and the contraction theorem
    (\cref{ctds:thm:main-contractivity-result:ii:equilibrium}). -/)]
theorem globallyExponentiallyStable_firingRateField_of_metzlerMajorant {A : Matrix ι ι ℝ}
    (hα : (metzlerMajorant A).spectralAbscissa < 1) {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, SlopeRestricted 0 1 (φ i)) {u xe : ι → ℝ} (hxe : firingRateField 1 A φ u xe = 0) :
    (ContinuousSystem.timeInvariant (fun z _ => firingRateField 1 A φ u z)
        fun _ _ => ()).GloballyExponentiallyStable xe := by
  have hc : 0 < (1 - max 0 (metzlerMajorant A).spectralAbscissa) / 2 := by
    have := max_lt one_pos hα
    linarith
  obtain ⟨η, hη, h⟩ := exists_weight_oneSidedLipschitz_firingRateField_le
    (A := A) (c := (1 - max 0 (metzlerMajorant A).spectralAbscissa) / 2) (by linarith)
  open ContinuousSystem in
  exact globallyExponentiallyStableOn_iff_exists_globallyExponentiallyStableWithRateOn.2
    ⟨_, hc, globallyExponentiallyStableWithRateOn_of_vectorNorm_oneSidedLipschitz_le
      (fun _ _ => rfl) (h φ hφ u) (fun _ _ _ _ _ _ _ => mem_univ _) (mem_univ _) hxe⟩

/-! ### A reducible majorant -/

/-- For `A = [0, 1; 0, 0]`, the Metzler majorant is `A` and `c⋆ = 1 - max {0, α(A)} = 1`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 10.9. -/
@[blueprint "ctds:rem:neural-Metzler-endpoint:rate"
  (title := "The rate for a nilpotent majorant")
  (latexEnv := "lemma")
  (statement := /-- For $A = \left[\begin{smallmatrix} 0 & 1 \\ 0 & 0 \end{smallmatrix}\right]$,
    $\lceil A \rceil_{\mathrm{Mzr}} = A$ and $c^\star = 1 - \max\{0, \alpha(A)\} = 1$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~10.9. -/)
  (proof := /-- $A$ is nonnegative, hence its own Metzler majorant, and nilpotent, so
    $\alpha(A) = 0$. -/)]
theorem nilpotent_endpoint_rate :
    1 - max 0 (metzlerMajorant !![(0 : ℝ), 1; 0, 0]).spectralAbscissa = 1 := by
  have hM : metzlerMajorant !![(0 : ℝ), 1; 0, 0] = !![(0 : ℝ), 1; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [metzlerMajorant]
  rw [hM, spectralAbscissa_fin_two_of_discrim_nonneg _ (by simp [Matrix.trace_fin_two,
    Matrix.det_fin_two])]
  simp [Matrix.trace_fin_two, Matrix.det_fin_two]

/-- For `A = [0, 1; 0, 0]` and the identity activation, which is `(0, 1)` slope-restricted, the
Hopfield model is not strongly infinitesimally contracting with rate `c⋆ = 1` in any norm.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 10.9. -/
@[blueprint "ctds:rem:neural-Metzler-endpoint:no-norm-Hopfield"
  (title := "No norm attains the endpoint rate, Hopfield model")
  (latexEnv := "lemma")
  (statement := /-- For $A = \left[\begin{smallmatrix} 0 & 1 \\ 0 & 0 \end{smallmatrix}\right]$, $C
    = I_2$
    and the identity activation, the Hopfield model is not strongly infinitesimally contracting with
    rate $1$ with respect to any norm on $\mathbb{R}^2$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~10.9. -/)
  (proof := /-- The model is $\dot x = (-I_2 + A) x + u$; increments evolve by
    $e^{(-I_2 + A) t} = e^{-t}(I_2 + t A)$, and rate $1$ would give $\|I_2 + t A\| \le 1$ for all
    $t \ge 0$, which fails for large $t$. -/)]
theorem not_oneSidedLipschitz_hopfieldField_nilpotent_le (N : VectorNorm ℝ (Fin 2 → ℝ))
    (u : Fin 2 → ℝ) :
    ¬ N.oneSidedLipschitz univ (hopfieldField 1 !![(0 : ℝ), 1; 0, 0] (fun _ => id) u) ≤
      ((-1 : ℝ) : EReal) := by
  intro h
  set A' : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; 0, 0]
  have hB : -diagonal (1 : Fin 2 → ℝ) + A' = A' + (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A']
  have hF : HasFDerivAt (hopfieldField 1 A' (fun _ => id) u)
      (LinearMap.toContinuousLinearMap (toLin' (-diagonal (1 : Fin 2 → ℝ) + A'))) 0 := by
    have h := ((LinearMap.toContinuousLinearMap
      (toLin' (-diagonal (1 : Fin 2 → ℝ) + A'))).hasFDerivAt
      (x := (0 : Fin 2 → ℝ))).add_const u
    convert h using 1
    funext x
    ext i
    have hE : elementwiseMap (fun _ : Fin 2 => (id : ℝ → ℝ)) x = x := rfl
    simp [hopfieldField, hopfieldMap, hE, add_assoc]
  have hμ := logNorm_le_of_oneSidedLipschitz_le_of_hasFDerivAt N h hF
  rw [hB, VectorNorm.logNorm_add_smul_one] at hμ
  exact not_logNorm_nilpotent_le_zero N (by linarith)

/-- For `A = [0, 1; 0, 0]` and the identity activation, which is `(0, 1)` slope-restricted, the
firing-rate model is not strongly infinitesimally contracting with rate `c⋆ = 1` in any norm.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 10.9. -/
@[blueprint "ctds:rem:neural-Metzler-endpoint:no-norm-firing-rate"
  (title := "No norm attains the endpoint rate, firing-rate model")
  (latexEnv := "lemma")
  (statement := /-- For $A = \left[\begin{smallmatrix} 0 & 1 \\ 0 & 0 \end{smallmatrix}\right]$, $C
    = I_2$
    and the identity activation, the firing-rate model is not strongly infinitesimally contracting
    with
    rate $1$ with respect to any norm on $\mathbb{R}^2$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~10.9. -/)
  (proof := /-- The model is $\dot x = (-I_2 + A) x + u$; increments evolve by
    $e^{(-I_2 + A) t} = e^{-t}(I_2 + t A)$, and rate $1$ would give $\|I_2 + t A\| \le 1$ for all
    $t \ge 0$, which fails for large $t$. -/)]
theorem not_oneSidedLipschitz_firingRateField_nilpotent_le (N : VectorNorm ℝ (Fin 2 → ℝ))
    (u : Fin 2 → ℝ) :
    ¬ N.oneSidedLipschitz univ (firingRateField 1 !![(0 : ℝ), 1; 0, 0] (fun _ => id) u) ≤
      ((-1 : ℝ) : EReal) := by
  intro h
  set A' : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; 0, 0]
  have hB : -diagonal (1 : Fin 2 → ℝ) + A' = A' + (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A']
  have hF : HasFDerivAt (firingRateField 1 A' (fun _ => id) u)
      (LinearMap.toContinuousLinearMap (toLin' (-diagonal (1 : Fin 2 → ℝ) + A'))) 0 := by
    have h := ((LinearMap.toContinuousLinearMap
      (toLin' (-diagonal (1 : Fin 2 → ℝ) + A'))).hasFDerivAt
      (x := (0 : Fin 2 → ℝ))).add_const u
    convert h using 1
    funext x
    ext i
    simp [firingRateField, firingRateMap]
    ring
  have hμ := logNorm_le_of_oneSidedLipschitz_le_of_hasFDerivAt N h hF
  rw [hB, VectorNorm.logNorm_add_smul_one] at hμ
  exact not_logNorm_nilpotent_le_zero N (by linarith)

/-! ### Log norms under a diagonal uncertainty in monotonic norms -/

/-- **Diagonal weights preserve monotonicity**: `x ↦ N([η] x)` is monotonic when `N` is.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.3. -/
@[blueprint "ctds:ex:lognorm-diagonal-uncertainty-monotonic:weighted"
  (title := "Diagonally weighted monotonic norms are monotonic")
  (latexEnv := "lemma")
  (statement := /-- If $\|\cdot\|$ is a monotonic norm on $\mathbb{R}^n$
    (\cref{ctds:fact:weighted-norm:monotonic}) and $[\eta]$ is an invertible diagonal matrix, then
    $\|x\|_{[\eta]} = \|[\eta] x\|$ is monotonic.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.3. -/)
  (proof := /-- $|v_i| \le |w_i|$ gives $|\eta_i v_i| \le |\eta_i w_i|$. -/)]
theorem _root_.VectorNorm.IsMonotone.weighted_diagonal {N : VectorNorm ℝ (ι → ℝ)}
    (hN : N.IsMonotone) {η : ι → ℝ} (hη : IsUnit (diagonal η)) :
    (N.weighted hη).IsMonotone := by
  intro v w hvw
  simp only [VectorNorm.weighted_apply]
  refine hN _ _ fun i => ?_
  simp only [mulVec_diagonal, norm_mul]
  exact mul_le_mul_of_nonneg_left (hvw i) (norm_nonneg _)

/-- In a monotonic norm, `μ([d] A) ≤ μ(⌈A⌉₊)` for every `d ∈ [0, 1]ⁿ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.3 (i). -/
@[blueprint "ctds:ex:lognorm-diagonal-uncertainty-monotonic:Metzler-plus-bound:left"
  (title := "Nonnegative-majorant bound on the log norm, left diagonal scaling")
  (latexEnv := "lemma")
  (statement := /-- For a monotonic norm (in particular a diagonally weighted one,
    \cref{ctds:ex:lognorm-diagonal-uncertainty-monotonic:weighted}) and every $d \in [0, 1]^n$,
    $\mu([d] A) \le \mu(\lceil A \rceil_+)$
    (\cref{ctds:ex:lognorm-diagonal-uncertainty-monotonic:majorant}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.3 (i). -/)
  (proof := /-- The monotonicity inequalities for log norms in monotonic norms:
    $\mu(B) \le \mu(\lceil B \rceil_{\mathrm{Mzr}})$ and $\mu$ is entrywise nondecreasing on
    Metzler matrices. -/)]
theorem logNorm_diagonal_mul_le_nonnegMajorant {N : VectorNorm ℝ (ι → ℝ)}
    (hN : N.IsMonotone) (A : Matrix ι ι ℝ) {d : ι → ℝ} (hd : ∀ i, d i ∈ Icc (0 : ℝ) 1) :
    N.logNorm (diagonal d * A) ≤ N.logNorm (nonnegMajorant A) := by
  have h := logNorm_metzlerMajorant_le_logNorm_add hN (diagonal d * A)
    (isNonnegative_nonnegMajorant_sub_metzlerMajorant_diagonal_mul A hd)
  rw [add_sub_cancel] at h
  exact (logNorm_le_logNorm_metzlerMajorant hN _).trans h

/-- In a monotonic norm, `μ(A [d]) ≤ μ(⌈A⌉₊)` for every `d ∈ [0, 1]ⁿ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.3 (i). -/
@[blueprint "ctds:ex:lognorm-diagonal-uncertainty-monotonic:Metzler-plus-bound:right"
  (title := "Nonnegative-majorant bound on the log norm, right diagonal scaling")
  (latexEnv := "lemma")
  (statement := /-- For a monotonic norm (in particular a diagonally weighted one,
    \cref{ctds:ex:lognorm-diagonal-uncertainty-monotonic:weighted}) and every $d \in [0, 1]^n$,
    $\mu(A [d]) \le \mu(\lceil A \rceil_+)$
    (\cref{ctds:ex:lognorm-diagonal-uncertainty-monotonic:majorant}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.3 (i). -/)
  (proof := /-- The monotonicity inequalities for log norms in monotonic norms:
    $\mu(B) \le \mu(\lceil B \rceil_{\mathrm{Mzr}})$ and $\mu$ is entrywise nondecreasing on
    Metzler matrices. -/)]
theorem logNorm_mul_diagonal_le_nonnegMajorant {N : VectorNorm ℝ (ι → ℝ)}
    (hN : N.IsMonotone) (A : Matrix ι ι ℝ) {d : ι → ℝ} (hd : ∀ i, d i ∈ Icc (0 : ℝ) 1) :
    N.logNorm (A * diagonal d) ≤ N.logNorm (nonnegMajorant A) := by
  have h := logNorm_metzlerMajorant_le_logNorm_add hN (A * diagonal d)
    (isNonnegative_nonnegMajorant_sub_metzlerMajorant_mul_diagonal A hd)
  rw [add_sub_cancel] at h
  exact (logNorm_le_logNorm_metzlerMajorant hN _).trans h

/-- `inf_{η > 0} max_{d ∈ [0,1]ⁿ} μ_{p,[η]}([d]A) ≤ α(⌈A⌉₊)` for every `p ∈ [1, ∞]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.3 (ii). -/
@[blueprint "ctds:ex:lognorm-diagonal-uncertainty-monotonic:ellp-equality"
  (title := "Optimal weighted $\\ell_p$ bound under a diagonal uncertainty")
  (latexEnv := "lemma")
  (statement := /-- For every $p \in [1, \infty]$,
    $\inf_{\eta > 0} \sup_{d \in [0,1]^n} \mu_{p,[\eta]}([d] A) \le \alpha(\lceil A \rceil_+)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.3 (ii). -/)
  (proof := /-- \cref{ctds:ex:lognorm-diagonal-uncertainty-monotonic:Metzler-plus-bound:left} and
    the
    $\varepsilon$-optimal weights of the nonnegative matrix $\lceil A \rceil_+$
    (\cref{ctds:fact:optimal-norms-nonnegative:epsilon-optimal}). -/)]
theorem iInf_iSup_logNorm_diagonal_mul_le (p : ENNReal) [Fact (1 ≤ p)] (A : Matrix ι ι ℝ) :
    ⨅ (η : ι → ℝ) (_ : ∀ i, 0 < η i) (hη : IsUnit (diagonal η)),
        ⨆ (d : ι → ℝ) (_ : ∀ i, d i ∈ Icc (0 : ℝ) 1),
          ((((VectorNorm.lpNorm ℝ p).weighted hη).logNorm (diagonal d * A) : ℝ) : EReal) ≤
      (((nonnegMajorant A).spectralAbscissa : ℝ) : EReal) := by
  set M := nonnegMajorant A
  have hM : M.IsMetzler := isMetzler_nonnegMajorant A
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz => ?_
  have hε : 0 < z - M.spectralAbscissa := sub_pos.2 (EReal.coe_lt_coe_iff.1 hz)
  obtain ⟨δ, hδ, hδpos⟩ := ((eventually_isLogEpsilonOptimal_weighted_lpNorm_diagonal hM p
    (ENNReal.conjExponent p) hε).and self_mem_nhdsWithin).exists
  obtain ⟨v, hv, hMv⟩ := hM.exists_pos_eigenvector_add_smul_vecMulVec_one hδpos
  obtain ⟨w, hw, hwM⟩ := hM.exists_pos_left_eigenvector_add_smul_vecMulVec_one hδpos
  have hη : ∀ i, 0 < w i ^ (p⁻¹).toReal / v i ^ ((ENNReal.conjExponent p)⁻¹).toReal :=
    fun i => div_pos (Real.rpow_pos_of_pos (hw i) _) (Real.rpow_pos_of_pos (hv i) _)
  have hηunit := isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => (hη i).ne'.isUnit)
  have hopt := hδ v w hv hw hMv hwM hηunit
  refine (iInf₂_le _ hη).trans ((iInf_le _ hηunit).trans (iSup₂_le fun d hd => ?_))
  refine EReal.coe_le_coe_iff.2 ((logNorm_diagonal_mul_le_nonnegMajorant
    (VectorNorm.isMonotone_weighted_lpNorm_diagonal p hηunit)
    A hd).trans (hopt.2.trans ?_))
  linarith

/-- In a monotonic norm, `μ([d] A) ≤ ‖A‖` for every `d ∈ [0, 1]ⁿ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.3 (iii). -/
@[blueprint "ctds:ex:lognorm-diagonal-uncertainty-monotonic:norm-bound:left"
  (title := "Norm bound on the log norm, left diagonal scaling")
  (latexEnv := "lemma")
  (statement := /-- For a monotonic norm and every $d \in [0, 1]^n$, $\mu([d] A) \le \|A\|$
    (\cref{def:vectorNorm-opNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.3 (iii). -/)
  (proof := /-- $\mu(B) \le \|B\|$, submultiplicativity, and $\|[d]\| = \max_i |d_i| \le 1$ in a
    monotonic norm. -/)]
theorem logNorm_diagonal_mul_le_opNorm {N : VectorNorm ℝ (ι → ℝ)}
    (hN : N.IsMonotone) (A : Matrix ι ι ℝ) {d : ι → ℝ} (hd : ∀ i, d i ∈ Icc (0 : ℝ) 1) :
    N.logNorm (diagonal d * A) ≤ N.opNorm A := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have : Nontrivial (WithVectorNorm N) := (WithVectorNorm.equiv N).symm.nontrivial
  exact (logNorm_le_norm _).trans ((N.opNorm_mul_le _ _).trans
    (mul_le_of_le_one_left (N.opNorm_nonneg _) (opNorm_diagonal_le_one hN hd)))

/-- In a monotonic norm, `μ(A [d]) ≤ ‖A‖` for every `d ∈ [0, 1]ⁿ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.3 (iii). -/
@[blueprint "ctds:ex:lognorm-diagonal-uncertainty-monotonic:norm-bound:right"
  (title := "Norm bound on the log norm, right diagonal scaling")
  (latexEnv := "lemma")
  (statement := /-- For a monotonic norm and every $d \in [0, 1]^n$, $\mu(A [d]) \le \|A\|$
    (\cref{def:vectorNorm-opNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.3 (iii). -/)
  (proof := /-- $\mu(B) \le \|B\|$, submultiplicativity, and $\|[d]\| = \max_i |d_i| \le 1$ in a
    monotonic norm. -/)]
theorem logNorm_mul_diagonal_le_opNorm {N : VectorNorm ℝ (ι → ℝ)}
    (hN : N.IsMonotone) (A : Matrix ι ι ℝ) {d : ι → ℝ} (hd : ∀ i, d i ∈ Icc (0 : ℝ) 1) :
    N.logNorm (A * diagonal d) ≤ N.opNorm A := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have : Nontrivial (WithVectorNorm N) := (WithVectorNorm.equiv N).symm.nontrivial
  exact (logNorm_le_norm _).trans ((N.opNorm_mul_le _ _).trans
    (mul_le_of_le_one_right (N.opNorm_nonneg _) (opNorm_diagonal_le_one hN hd)))

/-! ### Hopfield networks in weighted `ℓ∞` norms, firing-rate networks in weighted `ℓ₁` -/

/-- **Dual bound, Hopfield model**: the one-sided Lipschitz constant of the Hopfield model in the
dual weighted norm is at most the larger of the log norms of `-C + d_max A` and `-C + Â`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.4 (i). -/
@[blueprint "ctds:ex:neural-non-Euclidean-dual:bounds:Hopfield"
  (title := "Dual one-sided Lipschitz bound, Hopfield model")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:thm:neural-non-Euclidean:bounds:Hopfield}, for all
    $\eta > 0$ and $u$,
    $\operatorname{osL}_{\infty,[\eta]^{-1}}(f_{\mathrm{HNN}}) \le \max\{\mu_{\infty,[\eta]^{-1}}(-C
    + d_{\max} A),
    \mu_{\infty,[\eta]^{-1}}(-C + \widehat A)\}$, with $\widehat A$ the mixed-slope matrix
    (\cref{ctds:ex:neural-non-Euclidean-dual:hat}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.4 (i). -/)
  (proof := /-- The vertex criterion (\cref{ctds:cor:neural-vertices:Hopfield}) and the
    row-sum formulas for log norms under a diagonal
    uncertainty. -/)]
theorem oneSidedLipschitz_hopfieldField_weightedLinfty_le
    {c : ι → ℝ} {A : Matrix ι ι ℝ}
    {dmin dmax : ℝ} (hmin : 0 ≤ dmin) (hd : dmin ≤ dmax)
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, SlopeRestricted dmin dmax (φ i)) {η : ι → ℝ}
    (hη : ∀ i, 0 < η i) (u : ι → ℝ) :
    (VectorNorm.weightedLinfty hη).oneSidedLipschitz univ (hopfieldField c A φ u) ≤
      ((max ((VectorNorm.weightedLinfty hη).logNorm (-diagonal c + dmax • A))
        ((VectorNorm.weightedLinfty hη).logNorm (-diagonal c + mixedSlopeMatrix dmin dmax A)) : ℝ) :
          EReal) := by
  refine oneSidedLipschitz_le_of_secant _ fun x y => ?_
  obtain ⟨d, hdI, hΦ⟩ := exists_diagonal_secant ⟨dmin, left_mem_Icc.2 hd⟩
      (fun i => slopeRestricted_iff_secant.1 (hφ i)) x y
  exact ⟨hopfieldVertex c A d, hopfieldField_sub hΦ,
    logNorm_weightedLinfty_hopfieldVertex_le hη hmin hdI⟩

/-- **Dual bound, firing-rate model**: the one-sided Lipschitz constant of the firing-rate model in
the
dual weighted norm is at most the larger of the log norms of `-C + d_max A` and `-C + Â`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.4 (i). -/
@[blueprint "ctds:ex:neural-non-Euclidean-dual:bounds:firing-rate"
  (title := "Dual one-sided Lipschitz bound, firing-rate model")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:thm:neural-non-Euclidean:bounds:Hopfield}, for all
    $\eta > 0$ and $u$,
    $\operatorname{osL}_{1,[\eta]}(f_{\mathrm{FR}}) \le \max\{\mu_{1,[\eta]}(-C + d_{\max} A),
    \mu_{1,[\eta]}(-C + \widehat A)\}$, with $\widehat A$ the mixed-slope matrix
    (\cref{ctds:ex:neural-non-Euclidean-dual:hat}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.4 (i). -/)
  (proof := /-- The vertex criterion (\cref{ctds:cor:neural-vertices:firing-rate}) and the
    column-sum formulas for log norms under a diagonal
    uncertainty. -/)]
theorem oneSidedLipschitz_firingRateField_weightedL1_le {c : ι → ℝ} {A : Matrix ι ι ℝ}
    {dmin dmax : ℝ} (hmin : 0 ≤ dmin) (hd : dmin ≤ dmax)
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, SlopeRestricted dmin dmax (φ i)) {η : ι → ℝ}
    (hη : ∀ i, 0 < η i) (u : ι → ℝ) :
    (VectorNorm.weightedL1 hη).oneSidedLipschitz univ (firingRateField c A φ u) ≤
      ((max ((VectorNorm.weightedL1 hη).logNorm (-diagonal c + dmax • A))
        ((VectorNorm.weightedL1 hη).logNorm (-diagonal c + mixedSlopeMatrix dmin dmax A)) : ℝ) :
          EReal) := by
  refine oneSidedLipschitz_le_of_secant _ fun x y => ?_
  obtain ⟨d, hdI, hΦ⟩ := exists_diagonal_secant ⟨dmin, left_mem_Icc.2 hd⟩
      (fun i => slopeRestricted_iff_secant.1 (hφ i))
    (A *ᵥ x + u) (A *ᵥ y + u)
  exact ⟨firingRateVertex c A d, firingRateField_sub hΦ,
    logNorm_weightedL1_firingRateVertex_le hη hmin hdI⟩

/-- **Unweighted dual bound, Hopfield model**: for `C = I` and `(0, 1)` slope-restricted
activations, `osL_{\infty} ≤ -1 + max {μ(A), μ(A - I ∘ A)}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.4 (ii). -/
@[blueprint "ctds:ex:neural-non-Euclidean-dual:unweighted:Hopfield"
  (title := "Unweighted dual bound, Hopfield model")
  (latexEnv := "lemma")
  (statement := /-- For $C = I_n$ and $(0, 1)$ slope-restricted activations,
    $\operatorname{osL}_{\infty}(f_{\mathrm{HNN}}) \le -1 + \max\{\mu_{\infty}(A),
    \mu_{\infty}(A - I_n \circ A)\}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.4 (ii). -/)
  (proof := /-- \cref{ctds:ex:neural-non-Euclidean-dual:bounds:Hopfield} with $\eta = \mathbb{1}_n$,
    $d_{\min} = 0$, $d_{\max} = 1$ and the translation property of log norms. -/)]
theorem oneSidedLipschitz_hopfieldField_lpNorm_top_le (A : Matrix ι ι ℝ)
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, SlopeRestricted 0 1 (φ i)) (u : ι → ℝ) :
    (VectorNorm.lpNorm ℝ ⊤).oneSidedLipschitz univ (hopfieldField 1 A φ u) ≤
      ((-1 + max ((VectorNorm.lpNorm ℝ ⊤).logNorm A)
        ((VectorNorm.lpNorm ℝ ⊤).logNorm (A - diagonal fun i => A i i)) : ℝ) : EReal) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [oneSidedLipschitz_of_isEmpty]
    exact bot_le
  have h := oneSidedLipschitz_hopfieldField_weightedLinfty_le (c := 1) (A := A)
    le_rfl zero_le_one hφ
    (fun _ => one_pos : ∀ _ : ι, (0 : ℝ) < 1) u
  rw [weightedLinfty_one_eq] at h
  refine h.trans ?_
  rw [EReal.coe_le_coe_iff, Pi.one_def, neg_one_add_mixedSlopeMatrix_zero_one,
    logNorm_neg_diagonal_const_add_smul _ _ zero_le_one,
    logNorm_neg_diagonal_const_add_smul _ _ zero_le_one, one_mul, one_mul, max_add_add_left]

/-- **Unweighted dual bound, firing-rate model**: for `C = I` and `(0, 1)` slope-restricted
activations, `osL_{1} ≤ -1 + max {μ(A), μ(A - I ∘ A)}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.4 (ii). -/
@[blueprint "ctds:ex:neural-non-Euclidean-dual:unweighted:firing-rate"
  (title := "Unweighted dual bound, firing-rate model")
  (latexEnv := "lemma")
  (statement := /-- For $C = I_n$ and $(0, 1)$ slope-restricted activations,
    $\operatorname{osL}_{1}(f_{\mathrm{FR}}) \le -1 + \max\{\mu_{1}(A),
    \mu_{1}(A - I_n \circ A)\}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.4 (ii). -/)
  (proof := /-- \cref{ctds:ex:neural-non-Euclidean-dual:bounds:firing-rate} with $\eta =
    \mathbb{1}_n$,
    $d_{\min} = 0$, $d_{\max} = 1$ and the translation property of log norms. -/)]
theorem oneSidedLipschitz_firingRateField_lpNorm_one_le (A : Matrix ι ι ℝ)
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, SlopeRestricted 0 1 (φ i)) (u : ι → ℝ) :
    (VectorNorm.lpNorm ℝ 1).oneSidedLipschitz univ (firingRateField 1 A φ u) ≤
      ((-1 + max ((VectorNorm.lpNorm ℝ 1).logNorm A)
        ((VectorNorm.lpNorm ℝ 1).logNorm (A - diagonal fun i => A i i)) : ℝ) : EReal) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [oneSidedLipschitz_of_isEmpty]
    exact bot_le
  have h := oneSidedLipschitz_firingRateField_weightedL1_le (c := 1) (A := A)
    le_rfl zero_le_one hφ
    (fun _ => one_pos : ∀ _ : ι, (0 : ℝ) < 1) u
  rw [VectorNorm.weightedL1_one] at h
  refine h.trans ?_
  rw [EReal.coe_le_coe_iff, Pi.one_def, neg_one_add_mixedSlopeMatrix_zero_one,
    logNorm_neg_diagonal_const_add_smul _ _ zero_le_one,
    logNorm_neg_diagonal_const_add_smul _ _ zero_le_one, one_mul, one_mul, max_add_add_left]

/-! ### Activation functions with unbounded slope -/

/-- **Unbounded slopes, Hopfield model**: for locally Lipschitz activations with secant slopes at
least `d_min ≥ 0`, `α(M) ≤ 0` and `c = minᵢ Cᵢᵢ - d_min α(M) > 0`, the Hopfield model is strongly
infinitesimally contracting with rate `c` in the norm weighted by a positive left eigenvector of
`M`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.5. -/
@[blueprint "ctds:ex:neural-unbounded-slope:Hopfield"
  (title := "Activation functions with unbounded slope, Hopfield model")
  (latexEnv := "lemma")
  (statement := /-- Let $C \succeq 0$ be diagonal, let each $\varphi_i$ be locally Lipschitz with
    secant slopes
    at least $d_{\min} \ge 0$ (possibly unbounded), let $w > 0$ be a left eigenvector of
    $M = \lceil A \rceil_{\mathrm{Mzr}}$ for $\alpha(M) \le 0$ (a left dominant eigenvector
    of an irreducible $M$), and let $c = \min_i C_{ii} - d_{\min} \alpha(M) > 0$.  Then the Hopfield
    model is strongly infinitesimally contracting with respect to $\|\cdot\|_{1,[w]}$ with rate $c$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.5. -/)
  (proof := /-- Increments are $(-C + A[d]) \Delta x$ and $(-C + [d] A) \Delta x$ with finite secant
    slopes $d \ge d_{\min}$; the log norm of $-C + d_{\min} A$ in the eigenvector-weighted norm is
    $-c$, and an infinite-sector bound extends it to every $d \ge d_{\min}$. -/)]
theorem oneSidedLipschitz_hopfieldField_le_of_unbounded_slope {c : ι → ℝ} {A : Matrix ι ι ℝ}
    {dmin : ℝ} (hmin : 0 ≤ dmin) {φ : ι → ℝ → ℝ}
    (hφ : ∀ i x y, x < y → dmin * (y - x) ≤ φ i y - φ i x)
    {w : ι → ℝ} (hw : ∀ i, 0 < w i)
      (hwM : w ᵥ* metzlerMajorant A = (metzlerMajorant A).spectralAbscissa • w)
    (hα : (metzlerMajorant A).spectralAbscissa ≤ 0)
    (u : ι → ℝ) :
    (VectorNorm.weightedL1 hw).oneSidedLipschitz univ (hopfieldField c A φ u) ≤
      ((-((⨅ i, c i) - dmin * (metzlerMajorant A).spectralAbscissa) : ℝ) : EReal) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [oneSidedLipschitz_of_isEmpty]
    exact bot_le
  set a := (metzlerMajorant A).spectralAbscissa
  refine oneSidedLipschitz_le_of_secant _ fun x y => ?_
  obtain ⟨d, hdI, hΦ⟩ := exists_diagonal_secant ⟨dmin, mem_Ici.2 le_rfl⟩ (secant_mem_Ici hφ) x y
  have hd0 : ∀ j, 0 ≤ d j := fun j => hmin.trans (hdI j)
  refine ⟨hopfieldVertex c A d, hopfieldField_sub hΦ, ?_⟩
  rw [logNorm_l1_diagonal_le_iff]
  intro j
  have hj : ∑ i, w i * metzlerMajorant A i j = a * w j := by
    simpa [vecMul, dotProduct] using congrFun hwM j
  rw [sum_mul_metzlerMajorant_hopfieldVertex c A hd0, hj]
  have h1 : (⨅ i, c i) ≤ c j := ciInf_le (Finite.bddBelow_range c) j
  have h2 : d j * a ≤ dmin * a := mul_le_mul_of_nonpos_right (hdI j) hα
  nlinarith [hw j]

/-- **Unbounded slopes, firing-rate model**: for locally Lipschitz activations with secant slopes at
least `d_min ≥ 0`, `α(M) ≤ 0` and `c = minᵢ Cᵢᵢ - d_min α(M) > 0`, the firing-rate model is strongly
infinitesimally contracting with rate `c` in the norm weighted by a positive right eigenvector of
`M`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.5. -/
@[blueprint "ctds:ex:neural-unbounded-slope:firing-rate"
  (title := "Activation functions with unbounded slope, firing-rate model")
  (latexEnv := "lemma")
  (statement := /-- Let $C \succeq 0$ be diagonal, let each $\varphi_i$ be locally Lipschitz with
    secant slopes
    at least $d_{\min} \ge 0$ (possibly unbounded), let $v > 0$ be a right eigenvector of
    $M = \lceil A \rceil_{\mathrm{Mzr}}$ for $\alpha(M) \le 0$ (a right dominant eigenvector
    of an irreducible $M$), and let $c = \min_i C_{ii} - d_{\min} \alpha(M) > 0$.  Then the
    firing-rate
    model is strongly infinitesimally contracting with respect to $\|\cdot\|_{\infty,[v]^{-1}}$ with
    rate $c$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.5. -/)
  (proof := /-- Increments are $(-C + A[d]) \Delta x$ and $(-C + [d] A) \Delta x$ with finite secant
    slopes $d \ge d_{\min}$; the log norm of $-C + d_{\min} A$ in the eigenvector-weighted norm is
    $-c$, and an infinite-sector bound extends it to every $d \ge d_{\min}$. -/)]
theorem oneSidedLipschitz_firingRateField_le_of_unbounded_slope {c : ι → ℝ} {A : Matrix ι ι ℝ}
    {dmin : ℝ} (hmin : 0 ≤ dmin) {φ : ι → ℝ → ℝ}
    (hφ : ∀ i x y, x < y → dmin * (y - x) ≤ φ i y - φ i x)
    {w : ι → ℝ} (hw : ∀ i, 0 < w i)
      (hwM : metzlerMajorant A *ᵥ w = (metzlerMajorant A).spectralAbscissa • w)
    (hα : (metzlerMajorant A).spectralAbscissa ≤ 0)
    (u : ι → ℝ) :
    (VectorNorm.weightedLinfty hw).oneSidedLipschitz univ (firingRateField c A φ u) ≤
      ((-((⨅ i, c i) - dmin * (metzlerMajorant A).spectralAbscissa) : ℝ) : EReal) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [oneSidedLipschitz_of_isEmpty]
    exact bot_le
  set a := (metzlerMajorant A).spectralAbscissa
  refine oneSidedLipschitz_le_of_secant _ fun x y => ?_
  obtain ⟨d, hdI, hΦ⟩ := exists_diagonal_secant ⟨dmin, mem_Ici.2 le_rfl⟩ (secant_mem_Ici hφ)
    (A *ᵥ x + u) (A *ᵥ y + u)
  have hd0 : ∀ i, 0 ≤ d i := fun i => hmin.trans (hdI i)
  refine ⟨firingRateVertex c A d, firingRateField_sub hΦ, ?_⟩
  rw [logNorm_linfty_diagonal_le_iff]
  intro i
  have hi : ∑ j, metzlerMajorant A i j * w j = a * w i := by
    simpa [mulVec, dotProduct] using congrFun hwM i
  rw [sum_metzlerMajorant_firingRateVertex_mul c A hd0, hi]
  have h1 : (⨅ i, c i) ≤ c i := ciInf_le (Finite.bddBelow_range c) i
  have h2 : d i * a ≤ dmin * a := mul_le_mul_of_nonpos_right (hdI i) hα
  nlinarith [hw i]

/-! ### Three further network models -/

/-- **Persidskii-type model**: for `d_min > 0` and `α(M) < 0`, the model `ẋ = AΦ(x)` is strongly
infinitesimally contracting with rate `-d_min α(M)` in the norm weighted by a positive left
eigenvector of `M`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.6 (i). -/
@[blueprint "ctds:ex:neural-other-models:Persidskii"
  (title := "Contractivity of the Persidskii-type model")
  (latexEnv := "lemma")
  (statement := /-- Let $0 < d_{\min} \le d_{\max}$, let the activation functions be $(d_{\min},
    d_{\max})$
    slope-restricted, and let $w > 0$ be a left eigenvector of $M = \lceil A \rceil_{\mathrm{Mzr}}$
    for $\alpha(M) < 0$ (a left dominant eigenvector of an irreducible $M$).  Then $\dot x = A
    \Phi(x)$ (\cref{ctds:ex:neural-other-models:Persidskii:model}) is strongly infinitesimally
    contracting with respect to $\|\cdot\|_{1,[w]}$ with rate $-d_{\min} \alpha(M)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.6 (i). -/)
  (proof := /-- The model is the Hopfield model with $C = 0$ and $u = 0$; apply
    \cref{ctds:ex:neural-unbounded-slope:Hopfield}. -/)]
theorem oneSidedLipschitz_persidskiiField_le {A : Matrix ι ι ℝ} {dmin dmax : ℝ}
    (hmin : 0 < dmin) (hd : dmin ≤ dmax) {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, SlopeRestricted dmin dmax (φ i)) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hwM : w ᵥ* metzlerMajorant A = (metzlerMajorant A).spectralAbscissa • w)
    (hα : (metzlerMajorant A).spectralAbscissa < 0) :
    (VectorNorm.weightedL1 hw).oneSidedLipschitz univ (persidskiiField A φ) ≤
      ((-(-dmin * (metzlerMajorant A).spectralAbscissa) : ℝ) : EReal) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [oneSidedLipschitz_of_isEmpty]
    exact bot_le
  set a := (metzlerMajorant A).spectralAbscissa
  rw [persidskiiField_eq]
  refine oneSidedLipschitz_le_of_secant _ fun x y => ?_
  obtain ⟨d, hdI, hΦ⟩ := exists_diagonal_secant ⟨dmin, left_mem_Icc.2 hd⟩
      (fun i => slopeRestricted_iff_secant.1 (hφ i)) x y
  have hd0 : ∀ j, 0 ≤ d j := fun j => hmin.le.trans (hdI j).1
  refine ⟨hopfieldVertex 0 A d, hopfieldField_sub hΦ, ?_⟩
  rw [logNorm_l1_diagonal_le_iff]
  intro j
  have hj : ∑ i, w i * metzlerMajorant A i j = a * w j := by
    simpa [vecMul, dotProduct] using congrFun hwM j
  rw [sum_mul_metzlerMajorant_hopfieldVertex 0 A hd0, hj]
  have h2 : d j * a ≤ dmin * a := mul_le_mul_of_nonpos_right (hdI j).1 hα.le
  simp only [Pi.zero_apply, zero_mul, neg_zero, zero_add]
  nlinarith [hw j]

/-- **Nonlinear dissipation**: if the Metzler matrix `M - d_min C` has a positive left
eigenvector for a negative spectral abscissa, the model `ẋ = Ax - CΦ(x)` is strongly
infinitesimally contracting with rate `-α(M - d_min C)` in the norm weighted by it.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.6 (ii). -/
@[blueprint "ctds:ex:neural-other-models:dissipation:l1"
  (title := "Contractivity of the model with nonlinear dissipation, weighted $\\ell_1$")
  (latexEnv := "lemma")
  (statement := /-- Let $C \succeq 0$ be diagonal, $0 \le d_{\min} \le d_{\max}$, and let $w > 0$ be
    a
    left eigenvector of the Metzler matrix $\lceil A \rceil_{\mathrm{Mzr}} - d_{\min} C$ for its
    spectral abscissa, assumed negative (a left dominant eigenvector when the matrix is
    irreducible).  Then $\dot x = A x - C \Phi(x)$
    (\cref{ctds:ex:neural-other-models:dissipation:model}) is strongly infinitesimally contracting
    with respect to $\|\cdot\|_{1,[w]}$ with rate $-\alpha(\lceil A \rceil_{\mathrm{Mzr}} - d_{\min}
    C)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.6 (ii). -/)
  (proof := /-- Almost everywhere the Jacobian is $A - C[d]$, $d \in [d_{\min}, d_{\max}]^n$, with
    Metzler majorant at most $\lceil A \rceil_{\mathrm{Mzr}} - d_{\min} C$ entrywise; the
    eigenvector inequalities bound its log norm, and the almost-everywhere Jacobian bound
    (\cref{lem:ae-hasFDerivAt-elementwiseMap-diagonal}) concludes. -/)]
theorem oneSidedLipschitz_dissipationField_weightedL1_le
    {c : ι → ℝ} {A : Matrix ι ι ℝ} (hc : 0 ≤ c) {dmin dmax : ℝ} (hd : dmin ≤ dmax)
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, SlopeRestricted dmin dmax (φ i)) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hwM : w ᵥ* (metzlerMajorant A - dmin • diagonal c) =
      (metzlerMajorant A - dmin • diagonal c).spectralAbscissa • w) :
    (VectorNorm.weightedL1 hw).oneSidedLipschitz univ (dissipationField c A φ) ≤
      (((metzlerMajorant A - dmin • diagonal c).spectralAbscissa : ℝ) : EReal) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [oneSidedLipschitz_of_isEmpty]
    exact bot_le
  refine oneSidedLipschitz_le_of_secant _ fun x y => ?_
  obtain ⟨d, hdI, hΦ⟩ := exists_diagonal_secant ⟨dmin, left_mem_Icc.2 hd⟩
      (fun i => slopeRestricted_iff_secant.1 (hφ i)) x y
  refine ⟨_, dissipationField_sub_eq c A x y hΦ, ?_⟩
  rw [logNorm_l1_diagonal_le_iff]
  intro j
  refine le_trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (metzlerMajorant_dissipation_le hc A (fun i => (hdI i).1) i j) (hw i).le) ?_
  have hj := congrFun hwM j
  simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at hj
  rw [hj]

/-- **Nonlinear dissipation**: if the Metzler matrix `M - d_min C` has a positive right
eigenvector for a negative spectral abscissa, the model `ẋ = Ax - CΦ(x)` is strongly
infinitesimally contracting with rate `-α(M - d_min C)` in the norm weighted by it.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.6 (ii). -/
@[blueprint "ctds:ex:neural-other-models:dissipation:linfty"
  (title := "Contractivity of the model with nonlinear dissipation, weighted $\\ell_\\infty$")
  (latexEnv := "lemma")
  (statement := /-- Let $C \succeq 0$ be diagonal, $0 \le d_{\min} \le d_{\max}$, and let $v > 0$ be
    a
    right eigenvector of the Metzler matrix $\lceil A \rceil_{\mathrm{Mzr}} - d_{\min} C$ for its
    spectral abscissa, assumed negative (a right dominant eigenvector when the matrix is
    irreducible).  Then $\dot x = A x - C \Phi(x)$
    (\cref{ctds:ex:neural-other-models:dissipation:model}) is strongly infinitesimally contracting
    with respect to $\|\cdot\|_{\infty,[v]^{-1}}$ with rate $-\alpha(\lceil A \rceil_{\mathrm{Mzr}}
    - d_{\min} C)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.6 (ii). -/)
  (proof := /-- Almost everywhere the Jacobian is $A - C[d]$, $d \in [d_{\min}, d_{\max}]^n$, with
    Metzler majorant at most $\lceil A \rceil_{\mathrm{Mzr}} - d_{\min} C$ entrywise; the
    eigenvector inequalities bound its log norm, and the almost-everywhere Jacobian bound
    (\cref{lem:ae-hasFDerivAt-elementwiseMap-diagonal}) concludes. -/)]
theorem oneSidedLipschitz_dissipationField_weightedLinfty_le
    {c : ι → ℝ} {A : Matrix ι ι ℝ} (hc : 0 ≤ c) {dmin dmax : ℝ} (hd : dmin ≤ dmax)
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, SlopeRestricted dmin dmax (φ i)) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hwM : (metzlerMajorant A - dmin • diagonal c) *ᵥ w =
      (metzlerMajorant A - dmin • diagonal c).spectralAbscissa • w) :
    (VectorNorm.weightedLinfty hw).oneSidedLipschitz univ (dissipationField c A φ) ≤
      (((metzlerMajorant A - dmin • diagonal c).spectralAbscissa : ℝ) : EReal) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [oneSidedLipschitz_of_isEmpty]
    exact bot_le
  refine oneSidedLipschitz_le_of_secant _ fun x y => ?_
  obtain ⟨d, hdI, hΦ⟩ := exists_diagonal_secant ⟨dmin, left_mem_Icc.2 hd⟩
      (fun i => slopeRestricted_iff_secant.1 (hφ i)) x y
  refine ⟨_, dissipationField_sub_eq c A x y hΦ, ?_⟩
  rw [logNorm_linfty_diagonal_le_iff]
  intro i
  refine le_trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (metzlerMajorant_dissipation_le hc A (fun i => (hdI i).1) i j) (hw j).le) ?_
  have hi := congrFun hwM i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
  rw [hi]

/-- **Activation functions on the synapses**: if the Metzler majorant of the mixed-slope matrix
`Â` has a positive left eigenvector for a negative spectral abscissa, the model
`ẋᵢ = Σⱼ aᵢⱼ φᵢⱼ(xⱼ)` is strongly infinitesimally contracting with rate `-α(⌈Â⌉_Mzr)` in the norm
weighted by it.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.6 (iii). -/
@[blueprint "ctds:ex:neural-other-models:synapses:l1"
  (title := "Contractivity with activation functions on the synapses, weighted $\\ell_1$")
  (latexEnv := "lemma")
  (statement := /-- Let $0 \le d_{\min} \le d_{\max}$, every $\varphi_{ij}$ be $(d_{\min},
    d_{\max})$
    slope-restricted, and $w > 0$ be a left eigenvector of $\lceil \widehat A
    \rceil_{\mathrm{Mzr}}$ (\cref{ctds:ex:neural-non-Euclidean-dual:hat}) for its spectral abscissa,
    assumed negative.  Then the model of \cref{ctds:ex:neural-other-models:synapses:model} is
    strongly infinitesimally contracting with respect to $\|\cdot\|_{1,[w]}$ with rate
    $-\alpha(\lceil \widehat A \rceil_{\mathrm{Mzr}})$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.6 (iii). -/)
  (proof := /-- Almost everywhere the Jacobian has entries $a_{ij} \varphi_{ij}'(x_j)$; the
    eigenvector equation forces $d_{\min} > 0$ and $a_{jj} < 0$, so the Metzler majorant of the
    Jacobian is at most $\lceil \widehat A \rceil_{\mathrm{Mzr}}$ entrywise; conclude as for
    \cref{ctds:ex:neural-other-models:dissipation:l1}. -/)]
theorem oneSidedLipschitz_synapticField_weightedL1_le {A : Matrix ι ι ℝ} {dmin dmax : ℝ}
    (hmin : 0 ≤ dmin) (hd : dmin ≤ dmax) {φ : ι → ι → ℝ → ℝ}
    (hφ : ∀ i j, SlopeRestricted dmin dmax (φ i j)) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hwM : w ᵥ* metzlerMajorant (mixedSlopeMatrix dmin dmax A) =
      (metzlerMajorant (mixedSlopeMatrix dmin dmax A)).spectralAbscissa • w)
    (hα : (metzlerMajorant (mixedSlopeMatrix dmin dmax A)).spectralAbscissa < 0) :
    (VectorNorm.weightedL1 hw).oneSidedLipschitz univ (synapticField A φ) ≤
      (((metzlerMajorant (mixedSlopeMatrix dmin dmax A)).spectralAbscissa : ℝ) : EReal) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [oneSidedLipschitz_of_isEmpty]
    exact bot_le
  set a := (metzlerMajorant (mixedSlopeMatrix dmin dmax A)).spectralAbscissa
  have hcol : ∀ j, ∑ i, w i * metzlerMajorant (mixedSlopeMatrix dmin dmax A) i j = a * w j :=
    fun j => by simpa [vecMul, dotProduct] using congrFun hwM j
  have hdiag : ∀ j, A j j ≤ 0 := by
    intro j
    by_contra h
    have h0 : 0 ≤ mixedSlopeMatrix dmin dmax A j j := by
      simp only [mixedSlopeMatrix, ↓reduceIte]
      exact mul_nonneg hmin (not_le.1 h).le
    have hsum : 0 ≤ ∑ i, w i * metzlerMajorant (mixedSlopeMatrix dmin dmax A) i j :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (hw i).le (metzlerMajorant_apply_nonneg_of_diag_nonneg' h0 i)
    rw [hcol] at hsum
    nlinarith [hw j]
  refine oneSidedLipschitz_le_of_secant _ fun x y => ?_
  obtain ⟨S, hS, hSeq⟩ := exists_synapticField_sub_eq A hd hφ x y
  refine ⟨_, hSeq, ?_⟩
  rw [logNorm_l1_diagonal_le_iff]
  intro j
  rw [← hcol]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (metzlerMajorant_synaptic_le hmin (hS i j) (hdiag j)) (hw i).le

/-- **Activation functions on the synapses**: if the Metzler majorant of the mixed-slope matrix
`Â` has a positive right eigenvector for a negative spectral abscissa, the model
`ẋᵢ = Σⱼ aᵢⱼ φᵢⱼ(xⱼ)` is strongly infinitesimally contracting with rate `-α(⌈Â⌉_Mzr)` in the norm
weighted by it.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.6 (iii). -/
@[blueprint "ctds:ex:neural-other-models:synapses:linfty"
  (title := "Contractivity with activation functions on the synapses, weighted $\\ell_\\infty$")
  (latexEnv := "lemma")
  (statement := /-- Let $0 \le d_{\min} \le d_{\max}$, every $\varphi_{ij}$ be $(d_{\min},
    d_{\max})$
    slope-restricted, and $v > 0$ be a right eigenvector of $\lceil \widehat A
    \rceil_{\mathrm{Mzr}}$ (\cref{ctds:ex:neural-non-Euclidean-dual:hat}) for its spectral abscissa,
    assumed negative.  Then the model of \cref{ctds:ex:neural-other-models:synapses:model} is
    strongly infinitesimally contracting with respect to $\|\cdot\|_{\infty,[v]^{-1}}$ with rate
    $-\alpha(\lceil \widehat A \rceil_{\mathrm{Mzr}})$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.6 (iii). -/)
  (proof := /-- Almost everywhere the Jacobian has entries $a_{ij} \varphi_{ij}'(x_j)$; the
    eigenvector equation forces $d_{\min} > 0$ and $a_{jj} < 0$, so the Metzler majorant of the
    Jacobian is at most $\lceil \widehat A \rceil_{\mathrm{Mzr}}$ entrywise; conclude as for
    \cref{ctds:ex:neural-other-models:dissipation:l1}. -/)]
theorem oneSidedLipschitz_synapticField_weightedLinfty_le {A : Matrix ι ι ℝ} {dmin dmax : ℝ}
    (hmin : 0 ≤ dmin) (hd : dmin ≤ dmax) {φ : ι → ι → ℝ → ℝ}
    (hφ : ∀ i j, SlopeRestricted dmin dmax (φ i j)) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hwM : metzlerMajorant (mixedSlopeMatrix dmin dmax A) *ᵥ w =
      (metzlerMajorant (mixedSlopeMatrix dmin dmax A)).spectralAbscissa • w)
    (hα : (metzlerMajorant (mixedSlopeMatrix dmin dmax A)).spectralAbscissa < 0) :
    (VectorNorm.weightedLinfty hw).oneSidedLipschitz univ (synapticField A φ) ≤
      (((metzlerMajorant (mixedSlopeMatrix dmin dmax A)).spectralAbscissa : ℝ) : EReal) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [oneSidedLipschitz_of_isEmpty]
    exact bot_le
  set a := (metzlerMajorant (mixedSlopeMatrix dmin dmax A)).spectralAbscissa
  have hrow : ∀ i, ∑ j, metzlerMajorant (mixedSlopeMatrix dmin dmax A) i j * w j = a * w i :=
    fun i => by simpa [mulVec, dotProduct] using congrFun hwM i
  have hdiag : ∀ j, A j j ≤ 0 := by
    intro i
    by_contra h
    have h0 : 0 ≤ mixedSlopeMatrix dmin dmax A i i := by
      simp only [mixedSlopeMatrix, ↓reduceIte]
      exact mul_nonneg hmin (not_le.1 h).le
    have hsum : 0 ≤ ∑ j, metzlerMajorant (mixedSlopeMatrix dmin dmax A) i j * w j :=
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (metzlerMajorant_apply_nonneg_of_diag_nonneg h0 j) (hw j).le
    rw [hrow] at hsum
    nlinarith [hw i]
  refine oneSidedLipschitz_le_of_secant _ fun x y => ?_
  obtain ⟨S, hS, hSeq⟩ := exists_synapticField_sub_eq A hd hφ x y
  refine ⟨_, hSeq, ?_⟩
  rw [logNorm_linfty_diagonal_le_iff]
  intro i
  rw [← hrow]
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (metzlerMajorant_synaptic_le hmin (hS i j) (hdiag j)) (hw j).le

/-! ### Multi-agent decision making -/

/-- **Strong contraction, firing-rate decision network**: for `0 ≤ ν < 1` the network is strongly
infinitesimally contracting with rate `(1 - ν) minᵢ Dᵢᵢ` with respect to `‖·‖_∞`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.7 (i). -/
@[blueprint "ctds:ex:multi-agent-decision:strong-contraction:firing-rate"
  (title := "Strong contraction of the firing-rate decision network")
  (latexEnv := "lemma")
  (statement := /-- Let $A$ be the adjacency matrix of a strongly connected weighted digraph with
    $n \ge 2$ nodes, $D = [A \mathbb{1}_n]$, $\bar v > 0$ with $\bar v^\top (D - A) = 0$, and let
    the
    activation functions be smooth, $(0, 1)$ slope-restricted and zero at $0$.  For $0 \le \nu < 1$,
    $f_{\mathrm{FR},\nu}$
    (\cref{ctds:ex:multi-agent-decision:firing-rate-model}) is
    strongly infinitesimally contracting with respect to $\|\cdot\|_\infty$ with rate
    $(1 - \nu) \min_i D_{ii}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.7 (i). -/)
  (proof := /-- The network is a model with $C = D$, $u = 0$ and the $(0, \nu)$ slope-restricted
    activation $\nu \Phi$; the vectors $\mathbb{1}_n$ and $\bar v$ satisfy the eigenvector
    inequalities of \cref{ctds:thm:neural-non-Euclidean:bounds:Hopfield} with rate
    $(1 - \nu) \min_i D_{ii}$. -/)]
theorem oneSidedLipschitz_decisionFiringRateField_le {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
        {φ : ι → ℝ → ℝ} (hφ : ∀ i, SlopeRestricted 0 1 (φ i))
    {ν : ℝ} (hν₀ : 0 ≤ ν) (hν : ν < 1) :
    (VectorNorm.lpNorm ℝ ⊤).oneSidedLipschitz univ (decisionFiringRateField A φ ν) ≤
      ((-((1 - ν) * ⨅ i, (A *ᵥ 1) i) : ℝ) : EReal) := by
  exact oneSidedLipschitz_decisionFiringRateField_le_of_isNonnegative hA.nonneg hφ hν₀ hν.le

/-- **Strong contraction, Hopfield decision network**: for `0 ≤ ν < 1` the network is strongly
infinitesimally contracting with rate `(1 - ν) minᵢ Dᵢᵢ` with respect to `‖·‖_{1,[v̄]}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.7 (i). -/
@[blueprint "ctds:ex:multi-agent-decision:strong-contraction:Hopfield"
  (title := "Strong contraction of the Hopfield decision network")
  (latexEnv := "lemma")
  (statement := /-- Let $A$ be the adjacency matrix of a strongly connected weighted digraph with
    $n \ge 2$ nodes, $D = [A \mathbb{1}_n]$, $\bar v > 0$ with $\bar v^\top (D - A) = 0$, and let
    the
    activation functions be smooth, $(0, 1)$ slope-restricted and zero at $0$.  For $0 \le \nu < 1$,
    $f_{\mathrm{HNN},\nu}$
    (\cref{ctds:ex:multi-agent-decision:Hopfield-model}) is
    strongly infinitesimally contracting with respect to $\|\cdot\|_{1,[\bar v]}$ with rate
    $(1 - \nu) \min_i D_{ii}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.7 (i). -/)
  (proof := /-- The network is a model with $C = D$, $u = 0$ and the $(0, \nu)$ slope-restricted
    activation $\nu \Phi$; the vectors $\mathbb{1}_n$ and $\bar v$ satisfy the eigenvector
    inequalities of \cref{ctds:thm:neural-non-Euclidean:bounds:Hopfield} with rate
    $(1 - \nu) \min_i D_{ii}$. -/)]
theorem oneSidedLipschitz_decisionHopfieldField_le {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) (hvL : v ᵥ* (diagonal (A *ᵥ 1) - A) = 0)
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, SlopeRestricted 0 1 (φ i))
    {ν : ℝ} (hν₀ : 0 ≤ ν) (hν : ν < 1) :
    (VectorNorm.weightedL1 hv).oneSidedLipschitz univ (decisionHopfieldField A φ ν) ≤
      ((-((1 - ν) * ⨅ i, (A *ᵥ 1) i) : ℝ) : EReal) := by
  exact oneSidedLipschitz_decisionHopfieldField_le_of_isNonnegative hA.nonneg hv hvL hφ hν₀ hν.le

omit [DecidableEq ι] in
/-- For a strongly connected digraph with at least two nodes and `ν < 1`, the rate
`(1 - ν) minᵢ Dᵢᵢ` is positive.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.7 (i). -/
@[blueprint "ctds:ex:multi-agent-decision:strong-contraction:rate-pos"
  (title := "The decision rate is positive")
  (latexEnv := "lemma")
  (statement := /-- For the adjacency matrix $A$ of a strongly connected weighted digraph with $n
    \ge 2$ nodes
    and $\nu < 1$, $(1 - \nu) \min_i D_{ii} > 0$, with $D = [A \mathbb{1}_n]$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.7 (i). -/)
  (proof := /-- Strong connectivity with $n \ge 2$ gives every node an out-neighbour with positive
    weight. -/)]
theorem decision_rate_pos {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    (hn : 1 < Fintype.card ι) {ν : ℝ} (hν : ν < 1) :
    0 < (1 - ν) * ⨅ i, (A *ᵥ 1) i :=
  mul_pos (by linarith) (iInf_mulVec_one_pos hA hn)

/-- For `0 ≤ ν < 1`, the origin is globally exponentially stable for the firing-rate decision
network.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.7 (i). -/
@[blueprint "ctds:ex:multi-agent-decision:strong-contraction:GES-firing-rate"
  (title := "Exponential stability of the firing-rate decision network")
  (latexEnv := "lemma")
  (statement := /-- In the setting of
    \cref{ctds:ex:multi-agent-decision:strong-contraction:firing-rate}, the
    origin is globally exponentially stable
    (\cref{def:continuousSystem-globallyExponentiallyStable}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.7 (i). -/)
  (proof := /-- The origin is an equilibrium since $\Phi(0) = 0$; strong contractivity
    (\cref{ctds:thm:main-contractivity-result:ii:equilibrium}). -/)]
theorem globallyExponentiallyStable_decisionFiringRateField {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) (hn : 1 < Fintype.card ι)
        {φ : ι → ℝ → ℝ} (hφ : ∀ i, SlopeRestricted 0 1 (φ i))
    (hφ0 : ∀ i, φ i 0 = 0) {ν : ℝ} (hν₀ : 0 ≤ ν) (hν : ν < 1) :
    (ContinuousSystem.timeInvariant (fun z _ => decisionFiringRateField A φ ν z)
        fun _ _ => ()).GloballyExponentiallyStable 0 := by
  open ContinuousSystem in
  exact globallyExponentiallyStableOn_iff_exists_globallyExponentiallyStableWithRateOn.2
    ⟨_, decision_rate_pos hA hn hν,
      globallyExponentiallyStableWithRateOn_of_vectorNorm_oneSidedLipschitz_le
      (fun _ _ => rfl)
      (oneSidedLipschitz_decisionFiringRateField_le_of_isNonnegative hA.nonneg hφ hν₀ hν.le)
      (fun _ _ _ _ _ _ _ => mem_univ _) (mem_univ _) (decisionFiringRateField_zero hφ0 ν)⟩

/-- For `0 ≤ ν < 1`, the origin is globally exponentially stable for the Hopfield decision
network.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.7 (i). -/
@[blueprint "ctds:ex:multi-agent-decision:strong-contraction:GES-Hopfield"
  (title := "Exponential stability of the Hopfield decision network")
  (latexEnv := "lemma")
  (statement := /-- In the setting of
    \cref{ctds:ex:multi-agent-decision:strong-contraction:Hopfield}, the
    origin is globally exponentially stable
    (\cref{def:continuousSystem-globallyExponentiallyStable}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.7 (i). -/)
  (proof := /-- The origin is an equilibrium since $\Phi(0) = 0$; strong contractivity
    (\cref{ctds:thm:main-contractivity-result:ii:equilibrium}). -/)]
theorem globallyExponentiallyStable_decisionHopfieldField {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    (hn : 1 < Fintype.card ι)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) (hvL : v ᵥ* (diagonal (A *ᵥ 1) - A) = 0)
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, SlopeRestricted 0 1 (φ i))
    (hφ0 : ∀ i, φ i 0 = 0) {ν : ℝ} (hν₀ : 0 ≤ ν) (hν : ν < 1) :
    (ContinuousSystem.timeInvariant (fun z _ => decisionHopfieldField A φ ν z)
        fun _ _ => ()).GloballyExponentiallyStable 0 := by
  open ContinuousSystem in
  exact globallyExponentiallyStableOn_iff_exists_globallyExponentiallyStableWithRateOn.2
    ⟨_, decision_rate_pos hA hn hν,
      globallyExponentiallyStableWithRateOn_of_vectorNorm_oneSidedLipschitz_le
      (fun _ _ => rfl)
      (oneSidedLipschitz_decisionHopfieldField_le_of_isNonnegative hA.nonneg hv hvL hφ hν₀ hν.le)
      (fun _ _ _ _ _ _ _ => mem_univ _) (mem_univ _) (decisionHopfieldField_zero hφ0 ν)⟩

/-- **Nonexpansivity, firing-rate decision network**: for `ν = 1` the network is infinitesimally
nonexpansive.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.7 (ii). -/
@[blueprint "ctds:ex:multi-agent-decision:weak-contraction:firing-rate"
  (title := "Nonexpansivity of the firing-rate decision network")
  (latexEnv := "lemma")
  (statement := /-- Let $A$ be the adjacency matrix of a strongly connected weighted digraph with
    $n \ge 2$ nodes, $D = [A \mathbb{1}_n]$, $\bar v > 0$ with $\bar v^\top (D - A) = 0$, and let
    the
    activation functions be smooth, $(0, 1)$ slope-restricted and zero at $0$.  For $\nu = 1$,
    $f_{\mathrm{FR},\nu}$ is infinitesimally nonexpansive with respect to $\|\cdot\|_\infty$:
    its one-sided Lipschitz constant is at most $0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.7 (ii). -/)
  (proof := /-- As for \cref{ctds:ex:multi-agent-decision:strong-contraction:Hopfield} with
    $\nu = 1$. -/)]
theorem oneSidedLipschitz_decisionFiringRateField_one_le {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, SlopeRestricted 0 1 (φ i)) :
    (VectorNorm.lpNorm ℝ ⊤).oneSidedLipschitz univ (decisionFiringRateField A φ 1) ≤ 0 := by
  simpa using oneSidedLipschitz_decisionFiringRateField_le_of_isNonnegative hA.nonneg hφ
    zero_le_one le_rfl

/-- For `ν = 1`, the origin is Lyapunov stable for the firing-rate decision network.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.7 (ii). -/
@[blueprint "ctds:ex:multi-agent-decision:weak-contraction:stable-firing-rate"
  (title := "Lyapunov stability of the firing-rate decision network")
  (latexEnv := "lemma")
  (statement := /-- In the setting of
    \cref{ctds:ex:multi-agent-decision:weak-contraction:firing-rate}, the origin
    is Lyapunov stable (\cref{def:continuousSystem-stable}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.7 (ii). -/)
  (proof := /-- Nonexpansivity keeps the distance to the equilibrium $0$ nonincreasing. -/)]
theorem stable_decisionFiringRateField_one {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
        {φ : ι → ℝ → ℝ} (hφ : ∀ i, SlopeRestricted 0 1 (φ i))
    (hφ0 : ∀ i, φ i 0 = 0) :
    (ContinuousSystem.timeInvariant (fun z _ => decisionFiringRateField A φ 1 z)
        fun _ _ => ()).Stable 0 := by
  exact stable_flow_of_oneSidedLipschitz_le_zero _
    (oneSidedLipschitz_decisionFiringRateField_one_le hA hφ)
    (decisionFiringRateField_zero hφ0 1)

/-- **Nonexpansivity, Hopfield decision network**: for `ν = 1` the network is infinitesimally
nonexpansive.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.7 (ii). -/
@[blueprint "ctds:ex:multi-agent-decision:weak-contraction:Hopfield"
  (title := "Nonexpansivity of the Hopfield decision network")
  (latexEnv := "lemma")
  (statement := /-- Let $A$ be the adjacency matrix of a strongly connected weighted digraph with
    $n \ge 2$ nodes, $D = [A \mathbb{1}_n]$, $\bar v > 0$ with $\bar v^\top (D - A) = 0$, and let
    the
    activation functions be smooth, $(0, 1)$ slope-restricted and zero at $0$.  For $\nu = 1$,
    $f_{\mathrm{HNN},\nu}$ is infinitesimally nonexpansive with respect to $\|\cdot\|_{1,[\bar v]}$:
    its one-sided Lipschitz constant is at most $0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.7 (ii). -/)
  (proof := /-- As for \cref{ctds:ex:multi-agent-decision:strong-contraction:Hopfield} with
    $\nu = 1$. -/)]
theorem oneSidedLipschitz_decisionHopfieldField_one_le {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) (hvL : v ᵥ* (diagonal (A *ᵥ 1) - A) = 0)
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, SlopeRestricted 0 1 (φ i)) :
    (VectorNorm.weightedL1 hv).oneSidedLipschitz univ (decisionHopfieldField A φ 1) ≤ 0 := by
  simpa using oneSidedLipschitz_decisionHopfieldField_le_of_isNonnegative hA.nonneg hv hvL hφ
    zero_le_one le_rfl

/-- For `ν = 1`, the origin is Lyapunov stable for the Hopfield decision network.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.7 (ii). -/
@[blueprint "ctds:ex:multi-agent-decision:weak-contraction:stable-Hopfield"
  (title := "Lyapunov stability of the Hopfield decision network")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:ex:multi-agent-decision:weak-contraction:Hopfield},
    the origin
    is Lyapunov stable (\cref{def:continuousSystem-stable}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.7 (ii). -/)
  (proof := /-- Nonexpansivity keeps the distance to the equilibrium $0$ nonincreasing. -/)]
theorem stable_decisionHopfieldField_one {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) (hvL : v ᵥ* (diagonal (A *ᵥ 1) - A) = 0)
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, SlopeRestricted 0 1 (φ i))
    (hφ0 : ∀ i, φ i 0 = 0) :
    (ContinuousSystem.timeInvariant (fun z _ => decisionHopfieldField A φ 1 z)
        fun _ _ => ()).Stable 0 := by
  exact stable_flow_of_oneSidedLipschitz_le_zero _
    (oneSidedLipschitz_decisionHopfieldField_one_le hA hv hvL hφ)
    (decisionHopfieldField_zero hφ0 1)

/-- A weighted polyhedral norm is polyhedral. -/
@[blueprint "lem:neural-isPolyhedral-weighted"
  (title := "Weighted polyhedral norms are polyhedral")
  (latexEnv := "lemma")
  (statement := /-- If the unit ball of $N$ is a polyhedron and $R$ is invertible, then the unit
    ball of $x \mapsto N(R x)$ is a polyhedron. -/)
  (proof := /-- If $\{v : N(v) \le 1\} = \{v : B v \le y\}$, then
    $\{x : N(R x) \le 1\} = \{x : B R x \le y\}$. -/)]
theorem isPolyhedral_weighted {N : VectorNorm ℝ (ι → ℝ)} (hN : N.IsPolyhedral)
    {R : Matrix ι ι ℝ} (hR : IsUnit R) : (N.weighted hR).IsPolyhedral := by
  obtain ⟨m, B, y, h⟩ := hN
  refine ⟨m, B * R, y, Set.ext fun v => ?_⟩
  simpa [← mulVec_mulVec] using Set.ext_iff.1 h (R *ᵥ v)

/-- A weighted `ℓ₁` norm is polyhedral. -/
@[blueprint "lem:neural-isPolyhedral-weightedL1"
  (title := "Weighted $\\ell_1$ norms are polyhedral")
  (latexEnv := "lemma")
  (statement := /-- For $\eta > 0$, the weighted norm $\|\cdot\|_{1, [\eta]}$ is polyhedral. -/)
  (proof := /-- It is the $\ell_1$ norm weighted by the invertible matrix $[\eta]$. -/)]
theorem isPolyhedral_weightedL1 {η : ι → ℝ} (hη : ∀ i, 0 < η i) :
    (VectorNorm.weightedL1 hη).IsPolyhedral := by
  rw [VectorNorm.weightedL1_eq_weighted]
  exact isPolyhedral_weighted VectorNorm.isPolyhedral_lpNorm_one _

omit [DecidableEq ι] in
/-- The flow of a globally Lipschitz vector field is forward complete. -/
@[blueprint "lem:neural-isForwardCompleteOn-flow-of-lipschitzWith"
  (title := "Forward completeness of a Lipschitz flow")
  (latexEnv := "lemma")
  (statement := /-- If $f : \mathbb{R}^n \to \mathbb{R}^n$ is globally Lipschitz, then every
    initial condition at every time $t_0$ has a solution of $\dot x = f(x)$ on
    $[t_0, \infty)$. -/)
  (proof := /-- Global existence for globally Lipschitz vector fields. -/)]
theorem isForwardCompleteOn_flow_of_lipschitzWith {f : (ι → ℝ) → ι → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (t₀ : ℝ) :
    (ContinuousSystem.timeInvariant (fun z _ => f z)
        fun _ _ => ()).IsForwardCompleteOn (fun _ => ()) t₀ univ := by
  refine ContinuousSystem.isForwardComplete_of_lipschitz
      (s := ContinuousSystem.timeInvariant (fun z _ => f z) fun _ _ => ()) (u := fun _ => ())
    (K := K) ?_ (fun _ => hf) t₀
  exact hf.continuous.comp continuous_snd

omit [DecidableEq ι] in
/-- Analytic flows that are nonexpansive in a polyhedral norm and have an equilibrium: every
trajectory converges to an equilibrium. -/
@[blueprint "lem:neural-exists-tendsto-equilibrium-flow"
  (title := "Convergence of analytic flows nonexpansive in a polyhedral norm")
  (latexEnv := "lemma")
  (statement := /-- Let $N$ be a polyhedral norm on $\mathbb{R}^n$ and
    $f : \mathbb{R}^n \to \mathbb{R}^n$ analytic with $\operatorname{osL}_N(f) \le 0$, forward
    complete from time $0$ and with an equilibrium. Then every trajectory of $\dot x = f(x)$ on
    $[t_0, \infty)$ converges to an equilibrium. -/)
  (proof := /-- Transfer to the normed space $(\mathbb{R}^n, N)$ and apply the convergence theorem
    for nonexpansive analytic systems in polyhedral norms. -/)]
theorem exists_tendsto_equilibrium_flow {N : VectorNorm ℝ (ι → ℝ)} (hN : N.IsPolyhedral)
    {f : (ι → ℝ) → ι → ℝ} (hfa : AnalyticOnNhd ℝ f univ)
    (hosL : N.oneSidedLipschitz univ f ≤ 0)
    (hcomplete :
        (ContinuousSystem.timeInvariant (fun z _ => f z)
          fun _ _ => ()).IsForwardCompleteOn (fun _ => ()) 0 univ) (hE : ∃ xe, f xe = 0)
    {t₀ : ℝ} {x : ℝ → ι → ℝ} (hx :
        (ContinuousSystem.timeInvariant (fun z _ => f z)
          fun _ _ => ()).IsTrajectoryOn (fun _ => ()) x (Ici t₀)) :
    ∃ xe, f xe = 0 ∧ Filter.Tendsto x Filter.atTop (nhds xe) := by
  let e := WithVectorNorm.continuousLinearEquiv N
  let s' : ContinuousSystem (WithVectorNorm N) Unit Unit :=
    ContinuousSystem.timeInvariant (fun z _ => WithVectorNorm.of N (f z.vec)) fun _ _ => ()
  have hF' : ∀ t z v, (s'.F t z v).vec =
      (ContinuousSystem.timeInvariant (fun z _ => f z)
        fun _ _ => ()).F t z.vec v := fun _ _ _ => rfl
  have huniv : (univ : Set (WithVectorNorm N)) = WithVectorNorm.of N '' univ :=
    (image_univ_of_surjective fun z => ⟨z.vec, rfl⟩).symm
  have hvec : Continuous fun z : WithVectorNorm N => z.vec :=
    (e.symm : WithVectorNorm N →L[ℝ] ι → ℝ).continuous
  have hFa : AnalyticOnNhd ℝ (fun z : WithVectorNorm N => WithVectorNorm.of N (f z.vec)) univ :=
    fun z _ => ((e : (ι → ℝ) →L[ℝ] WithVectorNorm N).analyticAt (f (e.symm z))).comp
      (f := f ∘ e.symm) ((hfa (e.symm z) (mem_univ _)).comp
        ((e.symm : WithVectorNorm N →L[ℝ] ι → ℝ).analyticAt z))
  obtain ⟨xe, hxe⟩ := hE
  obtain ⟨xinf, ⟨-, hxinf⟩, hlim⟩ :=
    ContinuousSystem.IsTrajectoryOn.exists_tendsto_equilibrium_of_isPolyhedral (s := s')
      (F := fun z => WithVectorNorm.of N (f z.vec)) (C := univ) (t₀ := t₀) hN
      (fun _ _ => rfl) hFa (by rwa [← VectorNorm.oneSidedLipschitz_univ]) isClosed_univ
      (fun _ _ _ _ _ _ _ => mem_univ _) (by rw [huniv]; exact
        (ContinuousSystem.isForwardCompleteOn_withVectorNorm_iff hF').2 hcomplete)
      ⟨WithVectorNorm.of N xe, mem_univ _, by simp [hxe]⟩
      ((ContinuousSystem.isTrajectoryOn_withVectorNorm_iff
        (x := fun t => WithVectorNorm.of N (x t)) hF').2 hx) (mem_univ _)
  exact ⟨xinf.vec, by simpa using congrArg WithVectorNorm.vec hxinf,
    (hvec.tendsto xinf).comp hlim⟩

omit [DecidableEq ι] in
/-- Stability is preserved by a continuous linear change of coordinates. -/
@[blueprint "lem:neural-stable-of-stable-flow"
  (title := "Stability under a linear change of coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $e : \mathbb{R}^n \to E$ be a continuous linear isomorphism onto a
    complete normed space and let the system $s$ on $E$ have vector field
    $z \mapsto e(f(e^{-1} z))$. If $x_e$ is stable for $\dot x = f(x)$, then $e(x_e)$ is stable
    for $s$. -/)
  (proof := /-- Trajectories of $s$ map to trajectories of $\dot x = f(x)$ under $e^{-1}$;
    rescale $\delta$ and $\varepsilon$ by the operator norms of $e^{-1}$ and $e$. -/)]
theorem stable_of_stable_flow {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {s : ContinuousSystem E Unit Y} (e : (ι → ℝ) ≃L[ℝ] E)
    {f : (ι → ℝ) → ι → ℝ} (hF : ∀ t z, s.F t z () = e (f (e.symm z))) {xe : ι → ℝ}
    (h :
        (ContinuousSystem.timeInvariant (fun z _ => f z)
          fun _ _ => ()).Stable xe) : s.Stable (e xe) := by
  set a := ‖(e : (ι → ℝ) →L[ℝ] E)‖
  set b := ‖(e.symm : E →L[ℝ] ι → ℝ)‖
  intro ε hε t₀ ht₀
  obtain ⟨δ, hδ, hδε⟩ := h (ε / (a + 1)) (by positivity) t₀ ht₀
  refine ⟨δ / (b + 1), by positivity, fun t₁ y hy _ hy0 t ht => ?_⟩
  have hx :
      (ContinuousSystem.timeInvariant (fun z _ => f z)
        fun _ _ => ()).IsTrajectoryOn (fun _ => ()) (fun t => 0 + e.symm (y t)) (Icc t₀ t₁) :=
    hy.semiconj (e.symm : E →L[ℝ] ι → ℝ) 0 fun t z => by simp [ContinuousSystem.timeInvariant, hF]
  have hx0 : ‖(0 + e.symm (y t₀)) - xe‖ < δ := by
    have h1 : ‖(0 + e.symm (y t₀)) - xe‖ ≤ b * ‖y t₀ - e xe‖ := by
      have := (e.symm : E →L[ℝ] ι → ℝ).le_opNorm (y t₀ - e xe)
      simpa [map_sub] using this
    calc _ ≤ b * ‖y t₀ - e xe‖ := h1
      _ ≤ b * (δ / (b + 1)) := by gcongr
      _ < δ := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
  have hxt := hδε t₁ _ hx (mem_univ _) hx0 t ht
  have h2 : ‖y t - e xe‖ ≤ a * ‖(0 + e.symm (y t)) - xe‖ := by
    have := (e : (ι → ℝ) →L[ℝ] E).le_opNorm ((0 + e.symm (y t)) - xe)
    simpa [map_sub] using this
  calc ‖y t - e xe‖ ≤ a * ‖(0 + e.symm (y t)) - xe‖ := h2
    _ ≤ a * (ε / (a + 1)) := by gcongr
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith

/-- Instability by linearization on `ι → ℝ`: a `C¹` vector field whose Jacobian at an
equilibrium has positive spectral abscissa has an unstable equilibrium. -/
@[blueprint "lem:neural-unstable-flow-of-spectralAbscissa-pos"
  (title := "Instability by linearization on $\\mathbb{R}^n$ with the sup norm")
  (latexEnv := "lemma")
  (statement := /-- Let $f : \mathbb{R}^n \to \mathbb{R}^n$ be $C^1$ with $f(x_e) = 0$ and
    Jacobian $M$ at $x_e$. If $\alpha(M) > 0$, then $x_e$ is unstable for
    $\dot x = f(x)$. -/)
  (proof := /-- Pick an eigenvalue with real part $\alpha(M)$, move to Euclidean coordinates by
    a linear isomorphism, which preserves stability, and apply instability by
    linearization. -/)]
theorem unstable_flow_of_spectralAbscissa_pos {f : (ι → ℝ) → ι → ℝ} (hf : ContDiff ℝ 1 f)
    {xe : ι → ℝ} (hfix : f xe = 0) {M : Matrix ι ι ℝ}
    (hD : HasFDerivAt f (LinearMap.toContinuousLinearMap (toLin' M)) xe)
    (hM : 0 < M.spectralAbscissa) :
        (ContinuousSystem.timeInvariant (fun z _ => f z) fun _ _ => ()).Unstable xe := by
  have : Nonempty ι := by
    by_contra h
    have := not_nonempty_iff.1 h
    simp at hM
  obtain ⟨μ, hμ, hμre⟩ := exists_mem_spectrum_re_eq_spectralAbscissa M
  obtain ⟨w, hw, hMw⟩ := (mem_spectrum_iff_exists_eigenpair _ _).1 hμ
  set n := Fintype.card ι
  let eqv := Fintype.equivFin ι
  let L : (ι → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.funCongrLeft ℝ ℝ eqv.symm).trans (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  let e : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := L.toContinuousLinearEquiv
  have he : ∀ x, WithLp.ofLp (e x) = x ∘ eqv.symm := fun x => rfl
  have hes : ∀ z, e.symm z = WithLp.ofLp z ∘ eqv := fun z => by
    apply e.injective
    rw [e.apply_symm_apply]
    ext k
    simp [he, Function.comp_def]
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z => e (f (e.symm z))
  let s' : ContinuousSystem (EuclideanSpace ℝ (Fin n)) Unit Unit :=
    ContinuousSystem.autonomous (fun _ => g) fun _ _ => ()
  let ME : Matrix (Fin n) (Fin n) ℝ := M.submatrix eqv.symm eqv.symm
  have hg : ContDiff ℝ 1 g := e.contDiff.comp (hf.comp e.symm.contDiff)
  have hJ : fderiv ℝ g (e xe) = toEuclideanCLM (n := Fin n) (𝕜 := ℝ) ME := by
    have hD' : HasFDerivAt f (LinearMap.toContinuousLinearMap (toLin' M)) (e.symm (e xe)) := by
      rwa [e.symm_apply_apply]
    have h := e.hasFDerivAt.comp (e xe) (hD'.comp (e xe) e.symm.hasFDerivAt)
    rw [show g = ⇑e ∘ f ∘ ⇑e.symm from rfl, h.fderiv]
    ext1 z
    apply WithLp.ofLp_injective
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, he,
      ofLp_toEuclideanCLM, ME, submatrix_mulVec_equiv, hes, Equiv.symm_symm,
      LinearMap.coe_toContinuousLinearMap', toLin'_apply]
  intro hst
  refine unstable_of_exists_complex_eigenvalue_re_pos (s := s') (f := g) (fun _ _ => rfl) ME hg
    (by simp [g, hfix]) hJ ⟨μ, w ∘ eqv.symm, ?_, ?_, by rw [hμre]; exact hM⟩
    (by simpa using stable_of_stable_flow e (s := s') (fun _ _ => rfl) hst)
  · intro h0
    apply hw
    funext i
    simpa [eqv] using congrFun h0 (eqv i)
  · have hc : ME.complexify = M.complexify.submatrix eqv.symm eqv.symm := by
      ext i j; simp [ME, complexify]
    rw [hc, submatrix_mulVec_equiv]
    ext k
    simp [Function.comp_def, hMw]

/-- The firing-rate decision network with `ν = 1` is forward complete. -/
@[blueprint "lem:neural-isForwardCompleteOn-flow-decisionFiringRateField-one"
  (title := "Forward completeness of the firing-rate decision network")
  (latexEnv := "lemma")
  (statement := /-- For $(0, 1)$ slope-restricted activations, $f_{\mathrm{FR},1}$ is forward
    complete from every initial time. -/)
  (proof := /-- The vector field is globally Lipschitz. -/)]
theorem isForwardCompleteOn_flow_decisionFiringRateField_one {A : Matrix ι ι ℝ}
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, SlopeRestricted 0 1 (φ i)) (t₀ : ℝ) :
    (ContinuousSystem.timeInvariant (fun z _ => decisionFiringRateField A φ 1 z)
        fun _ _ => ()).IsForwardCompleteOn (fun _ => ()) t₀ univ := by
  set L₁ := -LinearMap.toContinuousLinearMap (toLin' (diagonal (A *ᵥ 1)))
  set L₂ := LinearMap.toContinuousLinearMap (toLin' A)
  have hψL : ∀ i, LipschitzWith 1 (fun y => 1 * φ i y) := fun i => by
    simpa using (hφ i).lipschitzWith
  have hL : LipschitzWith (‖L₁‖₊ + 1 * ‖L₂‖₊) (decisionFiringRateField A φ 1) := by
    rw [decisionFiringRateField_eq_clm]
    exact L₁.lipschitzWith.add ((lipschitzWith_elementwiseMap hψL).comp L₂.lipschitzWith)
  exact isForwardCompleteOn_flow_of_lipschitzWith hL t₀

/-- The Hopfield decision network with `ν = 1` is forward complete. -/
@[blueprint "lem:neural-isForwardCompleteOn-flow-decisionHopfieldField-one"
  (title := "Forward completeness of the Hopfield decision network")
  (latexEnv := "lemma")
  (statement := /-- For $(0, 1)$ slope-restricted activations, $f_{\mathrm{HNN},1}$ is forward
    complete from every initial time. -/)
  (proof := /-- The vector field is globally Lipschitz. -/)]
theorem isForwardCompleteOn_flow_decisionHopfieldField_one {A : Matrix ι ι ℝ}
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, SlopeRestricted 0 1 (φ i)) (t₀ : ℝ) :
    (ContinuousSystem.timeInvariant (fun z _ => decisionHopfieldField A φ 1 z)
        fun _ _ => ()).IsForwardCompleteOn (fun _ => ()) t₀ univ := by
  set L₁ := -LinearMap.toContinuousLinearMap (toLin' (diagonal (A *ᵥ 1)))
  set L₂ := LinearMap.toContinuousLinearMap (toLin' A)
  have hψL : ∀ i, LipschitzWith 1 (fun y => 1 * φ i y) := fun i => by
    simpa using (hφ i).lipschitzWith
  have hL : LipschitzWith (‖L₁‖₊ + ‖L₂‖₊ * 1) (decisionHopfieldField A φ 1) := by
    rw [decisionHopfieldField_eq_clm]
    exact L₁.lipschitzWith.add (L₂.lipschitzWith.comp (lipschitzWith_elementwiseMap hψL))
  exact isForwardCompleteOn_flow_of_lipschitzWith hL t₀

/-- **Convergence, firing-rate decision network**: for `ν = 1` and analytic activations, every
trajectory converges to an equilibrium.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.7 (iii). -/
@[blueprint "ctds:ex:multi-agent-decision:convergence:firing-rate"
  (title := "Convergence of the firing-rate decision network")
  (latexEnv := "lemma")
  (statement := /-- Let $A$ be the adjacency matrix of a strongly connected weighted digraph with
    $n \ge 2$ nodes, $D = [A \mathbb{1}_n]$, $\bar v > 0$ with $\bar v^\top (D - A) = 0$, and let
    the
    activation functions be smooth, $(0, 1)$ slope-restricted and zero at $0$.  For $\nu = 1$ and
    analytic activation functions, every trajectory of $f_{\mathrm{FR},\nu}$
    (\cref{def:continuousSystem-isTrajectoryOn}) on $[t_0, \infty)$ converges to an equilibrium.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.7 (iii). -/)
  (proof := /-- Nonexpansivity in a polyhedral norm and analyticity give convergence
    (\cref{ctds:thm:convergence:iii:vectorNorm}). -/)]
theorem tendsto_equilibrium_decisionFiringRateField_one {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, SlopeRestricted 0 1 (φ i)) (hφ0 : ∀ i, φ i 0 = 0)
    (hφa : ∀ i, AnalyticOnNhd ℝ (φ i) univ) {t₀ : ℝ} {x : ℝ → ι → ℝ}
    (hx :
        (ContinuousSystem.timeInvariant (fun z _ => decisionFiringRateField A φ 1 z)
          fun _ _ => ()).IsTrajectoryOn (fun _ => ()) x (Ici t₀)) :
    ∃ xe, decisionFiringRateField A φ 1 xe = 0 ∧ Filter.Tendsto x Filter.atTop (nhds xe) := by
  set L₁ := -LinearMap.toContinuousLinearMap (toLin' (diagonal (A *ᵥ 1)))
  set L₂ := LinearMap.toContinuousLinearMap (toLin' A)
  have hψa : ∀ i, AnalyticOnNhd ℝ (fun y => 1 * φ i y) univ := fun i y _ =>
    analyticAt_const.mul (hφa i y (mem_univ _))
  have ha : AnalyticOnNhd ℝ (decisionFiringRateField A φ 1) univ := by
    rw [decisionFiringRateField_eq_clm]
    exact fun z _ => (L₁.analyticAt z).add
      ((analyticOnNhd_elementwiseMap hψa (L₂ z) (mem_univ _)).comp (f := L₂) (L₂.analyticAt z))
  exact exists_tendsto_equilibrium_flow VectorNorm.isPolyhedral_lpNorm_top ha
    (by simpa using
      oneSidedLipschitz_decisionFiringRateField_le_of_isNonnegative hA.nonneg hφ zero_le_one le_rfl)
    (isForwardCompleteOn_flow_decisionFiringRateField_one hφ 0)
    ⟨0, decisionFiringRateField_zero hφ0 1⟩ hx

/-- **Convergence, Hopfield decision network**: for `ν = 1` and analytic activations, every
trajectory converges to an equilibrium.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.7 (iii). -/
@[blueprint "ctds:ex:multi-agent-decision:convergence:Hopfield"
  (title := "Convergence of the Hopfield decision network")
  (latexEnv := "lemma")
  (statement := /-- Let $A$ be the adjacency matrix of a strongly connected weighted digraph with
    $n \ge 2$ nodes, $D = [A \mathbb{1}_n]$, $\bar v > 0$ with $\bar v^\top (D - A) = 0$, and let
    the
    activation functions be smooth, $(0, 1)$ slope-restricted and zero at $0$.  For $\nu = 1$ and
    analytic activation functions, every trajectory of $f_{\mathrm{HNN},\nu}$
    (\cref{def:continuousSystem-isTrajectoryOn}) on $[t_0, \infty)$ converges to an equilibrium.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.7 (iii). -/)
  (proof := /-- Nonexpansivity in a polyhedral norm and analyticity give convergence
    (\cref{ctds:thm:convergence:iii:vectorNorm}). -/)]
theorem tendsto_equilibrium_decisionHopfieldField_one {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) (hvL : v ᵥ* (diagonal (A *ᵥ 1) - A) = 0)
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, SlopeRestricted 0 1 (φ i)) (hφ0 : ∀ i, φ i 0 = 0)
    (hφa : ∀ i, AnalyticOnNhd ℝ (φ i) univ) {t₀ : ℝ} {x : ℝ → ι → ℝ}
    (hx :
        (ContinuousSystem.timeInvariant (fun z _ => decisionHopfieldField A φ 1 z)
          fun _ _ => ()).IsTrajectoryOn (fun _ => ()) x (Ici t₀)) :
    ∃ xe, decisionHopfieldField A φ 1 xe = 0 ∧ Filter.Tendsto x Filter.atTop (nhds xe) := by
  set L₁ := -LinearMap.toContinuousLinearMap (toLin' (diagonal (A *ᵥ 1)))
  set L₂ := LinearMap.toContinuousLinearMap (toLin' A)
  have hψa : ∀ i, AnalyticOnNhd ℝ (fun y => 1 * φ i y) univ := fun i y _ =>
    analyticAt_const.mul (hφa i y (mem_univ _))
  have ha : AnalyticOnNhd ℝ (decisionHopfieldField A φ 1) univ := by
    rw [decisionHopfieldField_eq_clm]
    exact fun z _ => (L₁.analyticAt z).add ((L₂.analyticAt _).comp
      (analyticOnNhd_elementwiseMap hψa z (mem_univ _)))
  have hosL : (VectorNorm.weightedL1 hv).oneSidedLipschitz univ
      (decisionHopfieldField A φ 1) ≤ 0 := by
    simpa using oneSidedLipschitz_decisionHopfieldField_le_of_isNonnegative hA.nonneg hv hvL hφ
      zero_le_one le_rfl
  exact exists_tendsto_equilibrium_flow (isPolyhedral_weightedL1 hv) ha hosL
    (isForwardCompleteOn_flow_decisionHopfieldField_one hφ 0)
    ⟨0, decisionHopfieldField_zero hφ0 1⟩ hx

/-- **Unique equilibrium, firing-rate decision network**: if moreover `|φᵢ(s)| < |s|` for `s ≠ 0`,
the origin is the only equilibrium.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.7 (iv). -/
@[blueprint "ctds:ex:multi-agent-decision:uniqueness:firing-rate"
  (title := "Unique equilibrium of the firing-rate decision network")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:ex:multi-agent-decision:convergence:firing-rate},
    if moreover
    $|\varphi_i(s)| < |s|$ for every $i$ and $s \neq 0$, then $0$ is the unique equilibrium of
    $f_{\mathrm{FR},\nu}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.7 (iv). -/)
  (proof := /-- At an equilibrium the strict inequality contradicts the eigenvector identity of the
    weighting vector unless $x = 0$. -/)]
theorem decisionFiringRateField_one_eq_zero_iff {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    (hn : 1 < Fintype.card ι) {φ : ι → ℝ → ℝ} (hφ0 : ∀ i, φ i 0 = 0)
    (hlt : ∀ i s, s ≠ 0 → |φ i s| < |s|)
    (x : ι → ℝ) :
    decisionFiringRateField A φ 1 x = 0 ↔ x = 0 := by
  refine ⟨fun hx => ?_, fun hx => by rw [hx]; exact decisionFiringRateField_zero hφ0 1⟩
  by_contra hne
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|) Finset.univ_nonempty
  have hcomp : (A *ᵥ 1) i * x i = φ i ((A *ᵥ x) i) := by
    have := congrFun hx i
    simp [decisionFiringRateField, firingRateField, firingRateMap, elementwiseMap_apply,
      mulVec_diagonal] at this
    linarith
  have hm : 0 < |x i| := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
    exact (abs_pos.2 hj).trans_le (hi j (Finset.mem_univ _))
  have hD := mulVec_one_pos hA hn i
  have hAx : (A *ᵥ x) i ≠ 0 := by
    intro h0
    rw [h0, hφ0] at hcomp
    exact mul_ne_zero hD.ne' (abs_pos.1 hm) hcomp
  have h1 := hlt i _ hAx
  have h2 : |(A *ᵥ x) i| ≤ (A *ᵥ 1) i * |x i| := by
    simp only [mulVec, dotProduct, Pi.one_apply, mul_one, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (hA.nonneg i j)]
    exact mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ _)) (hA.nonneg i j)
  have h3 : |φ i ((A *ᵥ x) i)| = (A *ᵥ 1) i * |x i| := by
    rw [← hcomp, abs_mul, abs_of_pos hD]
  linarith

/-- Under the assumptions of the uniqueness statement, the origin is globally asymptotically
stable for the firing-rate decision network.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.7 (iv). -/
@[blueprint "ctds:ex:multi-agent-decision:uniqueness:GAS-firing-rate"
  (title := "Global asymptotic stability of the firing-rate decision network")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:ex:multi-agent-decision:uniqueness:firing-rate},
    the origin is
    globally asymptotically stable (\cref{def:continuousSystem-globallyAsymptoticallyStable}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.7 (iv). -/)
  (proof := /-- Lyapunov stability
    (\cref{ctds:ex:multi-agent-decision:weak-contraction:stable-Hopfield})
    and convergence to the unique equilibrium. -/)]
theorem globallyAsymptoticallyStable_decisionFiringRateField_one {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) (hn : 1 < Fintype.card ι)
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, SlopeRestricted 0 1 (φ i)) (hφ0 : ∀ i, φ i 0 = 0)
    (hφa : ∀ i, AnalyticOnNhd ℝ (φ i) univ) (hlt : ∀ i s, s ≠ 0 → |φ i s| < |s|) :
    (ContinuousSystem.timeInvariant (fun z _ => decisionFiringRateField A φ 1 z)
        fun _ _ => ()).GloballyAsymptoticallyStable 0 := by
  refine ⟨stable_flow_of_oneSidedLipschitz_le_zero _ (by simpa using
      oneSidedLipschitz_decisionFiringRateField_le_of_isNonnegative hA.nonneg hφ zero_le_one le_rfl)
      (decisionFiringRateField_zero hφ0 1),
    fun t₀ _ => ⟨isForwardCompleteOn_flow_decisionFiringRateField_one hφ t₀,
      fun x hx _ => ?_⟩⟩
  obtain ⟨xe, hxe, hlim⟩ := tendsto_equilibrium_decisionFiringRateField_one hA hφ hφ0 hφa hx
  rwa [(decisionFiringRateField_one_eq_zero_iff hA hn hφ0 hlt xe).1 hxe] at hlim

/-- **Unique equilibrium, Hopfield decision network**: if moreover `|φᵢ(s)| < |s|` for `s ≠ 0`,
the origin is the only equilibrium.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.7 (iv). -/
@[blueprint "ctds:ex:multi-agent-decision:uniqueness:Hopfield"
  (title := "Unique equilibrium of the Hopfield decision network")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:ex:multi-agent-decision:convergence:Hopfield}, if
    moreover
    $|\varphi_i(s)| < |s|$ for every $i$ and $s \neq 0$, then $0$ is the unique equilibrium of
    $f_{\mathrm{HNN},\nu}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.7 (iv). -/)
  (proof := /-- At an equilibrium the strict inequality contradicts the eigenvector identity of the
    weighting vector unless $x = 0$. -/)]
theorem decisionHopfieldField_one_eq_zero_iff {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    (hn : 1 < Fintype.card ι)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) (hvL : v ᵥ* (diagonal (A *ᵥ 1) - A) = 0)
    {φ : ι → ℝ → ℝ} (hφ0 : ∀ i, φ i 0 = 0) (hlt : ∀ i s, s ≠ 0 → |φ i s| < |s|)
    (x : ι → ℝ) :
    decisionHopfieldField A φ 1 x = 0 ↔ x = 0 := by
  refine ⟨fun hx => ?_, fun hx => by rw [hx]; exact decisionHopfieldField_zero hφ0 1⟩
  by_contra hne
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hne
  have hle : ∀ j, |φ j (x j)| ≤ |x j| := fun j => by
    rcases eq_or_ne (x j) 0 with h | h
    · simp [h, hφ0]
    · exact (hlt j _ h).le
  have hcomp : ∀ i, (A *ᵥ 1) i * x i = ∑ j, A i j * φ j (x j) := by
    intro i
    have h := congrFun hx i
    have e : (A *ᵥ elementwiseMap (fun i y => 1 * φ i y) x) i = ∑ j, A i j * φ j (x j) := by
      simp [mulVec, dotProduct, elementwiseMap_apply]
    simp only [decisionHopfieldField, hopfieldField, hopfieldMap, Pi.add_apply, Pi.neg_apply,
      mulVec_diagonal,
      Pi.zero_apply, add_zero] at h
    linarith
  have key1 : ∑ i, v i * ((A *ᵥ 1) i * |x i|) ≤ ∑ j, v j * ((A *ᵥ 1) j * |φ j (x j)|) := by
    calc ∑ i, v i * ((A *ᵥ 1) i * |x i|) = ∑ i, v i * |∑ j, A i j * φ j (x j)| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hcomp, abs_mul, abs_of_pos (mulVec_one_pos hA hn i)]
      _ ≤ ∑ i, v i * ∑ j, A i j * |φ j (x j)| := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hv i).le
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
          rw [abs_mul, abs_of_nonneg (hA.nonneg i j)]
      _ = ∑ j, (∑ i, v i * A i j) * |φ j (x j)| := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ j, v j * ((A *ᵥ 1) j * |φ j (x j)|) := by
          simp only [vecMul_sub_eq_zero_apply hvL]
          exact Finset.sum_congr rfl fun j _ => by ring
  have key2 : ∑ j, v j * ((A *ᵥ 1) j * |φ j (x j)|) < ∑ i, v i * ((A *ᵥ 1) i * |x i|) :=
    Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hle j)
      (mulVec_one_pos hA hn j).le) (hv j).le) ⟨j₀, Finset.mem_univ _,
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (hlt j₀ _ hj₀) (mulVec_one_pos hA hn j₀))
        (hv j₀)⟩
  linarith

/-- Under the assumptions of the uniqueness statement, the origin is globally asymptotically
stable for the Hopfield decision network.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.7 (iv). -/
@[blueprint "ctds:ex:multi-agent-decision:uniqueness:GAS-Hopfield"
  (title := "Global asymptotic stability of the Hopfield decision network")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:ex:multi-agent-decision:uniqueness:Hopfield}, the
    origin is
    globally asymptotically stable (\cref{def:continuousSystem-globallyAsymptoticallyStable}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.7 (iv). -/)
  (proof := /-- Lyapunov stability
    (\cref{ctds:ex:multi-agent-decision:weak-contraction:stable-Hopfield})
    and convergence to the unique equilibrium. -/)]
theorem globallyAsymptoticallyStable_decisionHopfieldField_one {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) (hn : 1 < Fintype.card ι)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) (hvL : v ᵥ* (diagonal (A *ᵥ 1) - A) = 0)
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, SlopeRestricted 0 1 (φ i)) (hφ0 : ∀ i, φ i 0 = 0)
    (hφa : ∀ i, AnalyticOnNhd ℝ (φ i) univ) (hlt : ∀ i s, s ≠ 0 → |φ i s| < |s|) :
    (ContinuousSystem.timeInvariant (fun z _ => decisionHopfieldField A φ 1 z)
        fun _ _ => ()).GloballyAsymptoticallyStable 0 := by
  have hosL : (VectorNorm.weightedL1 hv).oneSidedLipschitz univ
      (decisionHopfieldField A φ 1) ≤ 0 := by
    simpa using oneSidedLipschitz_decisionHopfieldField_le_of_isNonnegative hA.nonneg hv hvL hφ
      zero_le_one le_rfl
  refine ⟨stable_flow_of_oneSidedLipschitz_le_zero _ hosL (decisionHopfieldField_zero hφ0 1),
    fun t₀ _ => ⟨isForwardCompleteOn_flow_decisionHopfieldField_one hφ t₀,
      fun x hx _ => ?_⟩⟩
  obtain ⟨xe, hxe, hlim⟩ :=
    tendsto_equilibrium_decisionHopfieldField_one hA hv hvL hφ hφ0 hφa hx
  rwa [(decisionHopfieldField_one_eq_zero_iff hA hn hv hvL hφ0 hlt xe).1 hxe] at hlim

/-- If `φᵢ'(0) = 1`, the Jacobian of the firing-rate decision network at the origin is `-D + νA`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.7 (v). -/
@[blueprint "ctds:ex:multi-agent-decision:instability:jacobian-firing-rate"
  (title := "Jacobian at the origin of the firing-rate decision network")
  (latexEnv := "lemma")
  (statement := /-- Let $A$ be the adjacency matrix of a strongly connected weighted digraph with
    $n \ge 2$ nodes, $D = [A \mathbb{1}_n]$, $\bar v > 0$ with $\bar v^\top (D - A) = 0$, and let
    the
    activation functions be smooth, $(0, 1)$ slope-restricted and zero at $0$.  If $\varphi_i'(0) =
    1$ for every $i$, the Jacobian of $f_{\mathrm{FR},\nu}$ at $0$ is
    $-D + \nu A$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.7 (v). -/)
  (proof := /-- Differentiate: $\Phi'(0) = I_n$. -/)]
theorem hasFDerivAt_decisionFiringRateField_zero {A : Matrix ι ι ℝ}
    {φ : ι → ℝ → ℝ} (hφs : ∀ i, ContDiff ℝ ⊤ (φ i)) (hφ' : ∀ i, deriv (φ i) 0 = 1) (ν : ℝ) :
    HasFDerivAt (decisionFiringRateField A φ ν)
      (LinearMap.toContinuousLinearMap (toLin' (-diagonal (A *ᵥ 1) + ν • A))) 0 := by
  have hψ : ∀ i, HasDerivAt (fun y => ν * φ i y) ((fun _ => ν) i)
      ((A *ᵥ (0 : ι → ℝ) + 0) i) := by
    intro i
    have hpt : (A *ᵥ (0 : ι → ℝ) + 0) i = 0 := by simp
    rw [hpt]
    have hd := ((hφs i).differentiable (by simp) 0).hasDerivAt
    rw [hφ' i] at hd
    simpa using hd.const_mul ν
  have hL : HasFDerivAt (fun x : ι → ℝ => A *ᵥ x + 0)
      (LinearMap.toContinuousLinearMap (toLin' A)) 0 := by
    simpa using (LinearMap.toContinuousLinearMap (toLin' A)).hasFDerivAt (x := (0 : ι → ℝ))
  have hD : HasFDerivAt (fun x : ι → ℝ => -(diagonal (A *ᵥ 1) *ᵥ x))
      (-LinearMap.toContinuousLinearMap (toLin' (diagonal (A *ᵥ 1)))) 0 := by
    simpa using ((LinearMap.toContinuousLinearMap
      (toLin' (diagonal (A *ᵥ 1)))).hasFDerivAt (x := (0 : ι → ℝ))).neg
  have h := hD.add ((hasFDerivAt_elementwiseMap hψ).comp
    (f := fun x : ι → ℝ => A *ᵥ x + 0) (0 : ι → ℝ) hL)
  convert h using 1
  · funext x
    rfl
  · ext x i
    simp only [FunLike.coe_add, FunLike.coe_neg,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', toLin'_apply,
      Pi.add_apply, Pi.neg_apply, add_mulVec, neg_mulVec, smul_mulVec,
      mulVec_diagonal, Pi.smul_apply, smul_eq_mul]

/-- If `φᵢ'(0) = 1`, the Jacobian of the Hopfield decision network at the origin is `-D + νA`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.7 (v). -/
@[blueprint "ctds:ex:multi-agent-decision:instability:jacobian-Hopfield"
  (title := "Jacobian at the origin of the Hopfield decision network")
  (latexEnv := "lemma")
  (statement := /-- Let $A$ be the adjacency matrix of a strongly connected weighted digraph with
    $n \ge 2$ nodes, $D = [A \mathbb{1}_n]$, $\bar v > 0$ with $\bar v^\top (D - A) = 0$, and let
    the
    activation functions be smooth, $(0, 1)$ slope-restricted and zero at $0$.  If $\varphi_i'(0) =
    1$ for every $i$, the Jacobian of $f_{\mathrm{HNN},\nu}$ at $0$ is
    $-D + \nu A$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.7 (v). -/)
  (proof := /-- Differentiate: $\Phi'(0) = I_n$. -/)]
theorem hasFDerivAt_decisionHopfieldField_zero {A : Matrix ι ι ℝ}
    {φ : ι → ℝ → ℝ} (hφs : ∀ i, ContDiff ℝ ⊤ (φ i)) (hφ' : ∀ i, deriv (φ i) 0 = 1) (ν : ℝ) :
    HasFDerivAt (decisionHopfieldField A φ ν)
      (LinearMap.toContinuousLinearMap (toLin' (-diagonal (A *ᵥ 1) + ν • A))) 0 := by
  have hψ : ∀ i, HasDerivAt (fun y => ν * φ i y) ((fun _ => ν) i) ((0 : ι → ℝ) i) := by
    intro i
    have hd := ((hφs i).differentiable (by simp) 0).hasDerivAt
    rw [hφ' i] at hd
    simpa using hd.const_mul ν
  have hD : HasFDerivAt (fun x : ι → ℝ => -(diagonal (A *ᵥ 1) *ᵥ x))
      (-LinearMap.toContinuousLinearMap (toLin' (diagonal (A *ᵥ 1)))) 0 := by
    simpa using ((LinearMap.toContinuousLinearMap
      (toLin' (diagonal (A *ᵥ 1)))).hasFDerivAt (x := (0 : ι → ℝ))).neg
  have hE := (LinearMap.toContinuousLinearMap (toLin' A)).hasFDerivAt.comp (0 : ι → ℝ)
    (hasFDerivAt_elementwiseMap hψ)
  have h := (hD.add hE).add_const (0 : ι → ℝ)
  convert h using 1
  · funext x
    simp [decisionHopfieldField, hopfieldField, hopfieldMap]
  · ext x i
    simp [mulVec_diagonal]

/-- For `ν > 1`, `α(-D + νA) ≥ (ν - 1) minᵢ Dᵢᵢ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.7 (v). -/
@[blueprint "ctds:ex:multi-agent-decision:instability:abscissa"
  (title := "Spectral abscissa above the bifurcation")
  (latexEnv := "lemma")
  (statement := /-- For the adjacency matrix $A$ of a strongly connected weighted digraph with $n
    \ge 2$ nodes,
    $D = [A \mathbb{1}_n]$ and $\nu > 1$, $\alpha(-D + \nu A) \ge (\nu - 1) \min_i D_{ii}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.7 (v). -/)
  (proof := /-- $(-D + \nu A) \mathbb{1}_n = (\nu - 1) D \mathbb{1}_n \ge (\nu - 1) \min_i D_{ii}
    \mathbb{1}_n$ and the Collatz--Wielandt bound for the irreducible Metzler matrix $-D + \nu A$.
    -/)]
theorem le_spectralAbscissa_decision {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    (hn : 1 < Fintype.card ι) {ν : ℝ} (hν : 1 < ν) :
    (ν - 1) * ⨅ i, (A *ᵥ 1) i ≤ (-diagonal (A *ᵥ 1) + ν • A).spectralAbscissa := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  set M := -diagonal (A *ᵥ 1) + ν • A
  have hM : M.IsMetzler := fun i j hij => by
    simp [M, diagonal_apply_ne _ hij, mul_nonneg (by linarith : (0 : ℝ) ≤ ν) (hA.nonneg i j)]
  have : Nonempty {η : ι → ℝ // ∀ i, 0 < η i} := ⟨⟨1, fun _ => one_pos⟩⟩
  rw [← metzlerMajorant_eq_self hM, spectralAbscissa_metzlerMajorant_eq_iInf_logNorm_weightedL1]
  refine le_ciInf fun η => ?_
  obtain ⟨η, hη⟩ := η
  set μ := (VectorNorm.weightedL1 hη).logNorm M
  have h := (logNorm_l1_diagonal_le_iff hη M μ).1 le_rfl
  rw [metzlerMajorant_eq_self hM] at h
  have hM1 : ∀ i, ∑ j, M i j = (ν - 1) * (A *ᵥ 1) i := by
    intro i
    have : ∑ j, M i j = (M *ᵥ 1) i := by simp [mulVec, dotProduct]
    rw [this]
    simp [M, add_mulVec, mulVec_diagonal, smul_mulVec]
    ring
  have hsum : ∑ j, ∑ i, η i * M i j ≤ μ * ∑ j, η j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => h j
  rw [Finset.sum_comm] at hsum
  simp only [← Finset.mul_sum, hM1] at hsum
  have hlow : (ν - 1) * (⨅ i, (A *ᵥ 1) i) * ∑ i, η i ≤ ∑ i, η i * ((ν - 1) * (A *ᵥ 1) i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_left (iInf_mulVec_one_le (A := A) i) (sub_nonneg.2 hν.le)
    nlinarith [hη i]
  have hS : 0 < ∑ i, η i := Finset.sum_pos (fun i _ => hη i) Finset.univ_nonempty
  exact le_of_mul_le_mul_right (hlow.trans hsum) hS

/-- For `ν > 1` and `φᵢ'(0) = 1`, the origin is unstable for the firing-rate decision network.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.7 (v). -/
@[blueprint "ctds:ex:multi-agent-decision:instability:unstable-firing-rate"
  (title := "Instability of the firing-rate decision network above the bifurcation")
  (latexEnv := "lemma")
  (statement := /-- In the setting of
    \cref{ctds:ex:multi-agent-decision:instability:jacobian-firing-rate} with
    $\nu > 1$, the origin is unstable (\cref{def:continuousSystem-unstable}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.7 (v). -/)
  (proof := /-- The Jacobian at $0$ has positive spectral abscissa
    (\cref{ctds:ex:multi-agent-decision:instability:abscissa}); linearization. -/)]
theorem unstable_decisionFiringRateField {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    (hn : 1 < Fintype.card ι) {φ : ι → ℝ → ℝ} (hφs : ∀ i, ContDiff ℝ ⊤ (φ i))
    (hφ0 : ∀ i, φ i 0 = 0) (hφ' : ∀ i, deriv (φ i) 0 = 1) {ν : ℝ} (hν : 1 < ν) :
    (ContinuousSystem.timeInvariant (fun z _ => decisionFiringRateField A φ ν z)
        fun _ _ => ()).Unstable 0 := by
  have hf : ContDiff ℝ 1 (decisionFiringRateField A φ ν) := by
    rw [decisionFiringRateField_eq_clm]
    exact (LinearMap.toContinuousLinearMap (toLin' (diagonal (A *ᵥ 1)))).contDiff.neg.add
      ((contDiff_elementwiseMap fun i => contDiff_const.mul ((hφs i).of_le le_top)).comp
        (LinearMap.toContinuousLinearMap (toLin' A)).contDiff)
  exact unstable_flow_of_spectralAbscissa_pos hf (decisionFiringRateField_zero hφ0 ν)
    (hasFDerivAt_decisionFiringRateField_zero hφs hφ' ν)
    ((mul_pos (sub_pos.2 hν) (iInf_mulVec_one_pos hA hn)).trans_le
      (le_spectralAbscissa_decision hA hn hν))

/-- For `ν > 1` and `φᵢ'(0) = 1`, the firing-rate decision network is infinitesimally nonexpansive
with respect to no norm.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.7 (v). -/
@[blueprint "ctds:ex:multi-agent-decision:instability:not-nonexpansive-firing-rate"
  (title := "Loss of nonexpansivity of the firing-rate decision network")
  (latexEnv := "lemma")
  (statement := /-- In the setting of
    \cref{ctds:ex:multi-agent-decision:instability:unstable-firing-rate}, $f_{\mathrm{FR},\nu}$
    is not infinitesimally nonexpansive with respect to any norm on $\mathbb{R}^n$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.7 (v). -/)
  (proof := /-- The log norm of the Jacobian at $0$ is at least its spectral abscissa, which is
    positive. -/)]
theorem not_oneSidedLipschitz_decisionFiringRateField_le {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    (hn : 1 < Fintype.card ι)
        {φ : ι → ℝ → ℝ} (hφs : ∀ i, ContDiff ℝ ⊤ (φ i))
    (hφ' : ∀ i, deriv (φ i) 0 = 1)
    {ν : ℝ} (hν : 1 < ν) (N : VectorNorm ℝ (ι → ℝ)) :
    ¬ N.oneSidedLipschitz univ (decisionFiringRateField A φ ν) ≤ 0 := by
  intro h
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hμ := logNorm_le_of_oneSidedLipschitz_le_of_hasFDerivAt N (b := 0)
    (by rwa [EReal.coe_zero]) 
    (hasFDerivAt_decisionFiringRateField_zero hφs hφ' ν)
  have hα := spectralAbscissa_le_logNorm N (-diagonal (A *ᵥ 1) + ν • A)
  have hlow := le_spectralAbscissa_decision hA hn hν
  have hpos := mul_pos (sub_pos.2 hν) (iInf_mulVec_one_pos hA hn)
  linarith

/-- For `ν > 1` and `φᵢ'(0) = 1`, the origin is unstable for the Hopfield decision network.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.7 (v). -/
@[blueprint "ctds:ex:multi-agent-decision:instability:unstable-Hopfield"
  (title := "Instability of the Hopfield decision network above the bifurcation")
  (latexEnv := "lemma")
  (statement := /-- In the setting of
    \cref{ctds:ex:multi-agent-decision:instability:jacobian-Hopfield} with
    $\nu > 1$, the origin is unstable (\cref{def:continuousSystem-unstable}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.7 (v). -/)
  (proof := /-- The Jacobian at $0$ has positive spectral abscissa
    (\cref{ctds:ex:multi-agent-decision:instability:abscissa}); linearization. -/)]
theorem unstable_decisionHopfieldField {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    (hn : 1 < Fintype.card ι) {φ : ι → ℝ → ℝ} (hφs : ∀ i, ContDiff ℝ ⊤ (φ i))
    (hφ0 : ∀ i, φ i 0 = 0) (hφ' : ∀ i, deriv (φ i) 0 = 1) {ν : ℝ} (hν : 1 < ν) :
    (ContinuousSystem.timeInvariant (fun z _ => decisionHopfieldField A φ ν z)
        fun _ _ => ()).Unstable 0 := by
  have hf : ContDiff ℝ 1 (decisionHopfieldField A φ ν) := by
    rw [decisionHopfieldField_eq_clm]
    exact (LinearMap.toContinuousLinearMap (toLin' (diagonal (A *ᵥ 1)))).contDiff.neg.add
      ((LinearMap.toContinuousLinearMap (toLin' A)).contDiff.comp
        (contDiff_elementwiseMap fun i => contDiff_const.mul ((hφs i).of_le le_top)))
  exact unstable_flow_of_spectralAbscissa_pos hf (decisionHopfieldField_zero hφ0 ν)
    (hasFDerivAt_decisionHopfieldField_zero hφs hφ' ν)
    ((mul_pos (sub_pos.2 hν) (iInf_mulVec_one_pos hA hn)).trans_le
      (le_spectralAbscissa_decision hA hn hν))

/-- For `ν > 1` and `φᵢ'(0) = 1`, the Hopfield decision network is infinitesimally nonexpansive
with respect to no norm.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.7 (v). -/
@[blueprint "ctds:ex:multi-agent-decision:instability:not-nonexpansive-Hopfield"
  (title := "Loss of nonexpansivity of the Hopfield decision network")
  (latexEnv := "lemma")
  (statement := /-- In the setting of
    \cref{ctds:ex:multi-agent-decision:instability:unstable-Hopfield}, $f_{\mathrm{HNN},\nu}$
    is not infinitesimally nonexpansive with respect to any norm on $\mathbb{R}^n$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.7 (v). -/)
  (proof := /-- The log norm of the Jacobian at $0$ is at least its spectral abscissa, which is
    positive. -/)]
theorem not_oneSidedLipschitz_decisionHopfieldField_le {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    (hn : 1 < Fintype.card ι)
        {φ : ι → ℝ → ℝ} (hφs : ∀ i, ContDiff ℝ ⊤ (φ i))
    (hφ' : ∀ i, deriv (φ i) 0 = 1)
    {ν : ℝ} (hν : 1 < ν) (N : VectorNorm ℝ (ι → ℝ)) :
    ¬ N.oneSidedLipschitz univ (decisionHopfieldField A φ ν) ≤ 0 := by
  intro h
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hμ := logNorm_le_of_oneSidedLipschitz_le_of_hasFDerivAt N (b := 0)
    (by rwa [EReal.coe_zero]) 
    (hasFDerivAt_decisionHopfieldField_zero hφs hφ' ν)
  have hα := spectralAbscissa_le_logNorm N (-diagonal (A *ᵥ 1) + ν • A)
  have hlow := le_spectralAbscissa_decision hA hn hν
  have hpos := mul_pos (sub_pos.2 hν) (iInf_mulVec_one_pos hA hn)
  linarith

end Neural
