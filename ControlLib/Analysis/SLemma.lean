/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import ControlLib.MatrixAlgebra.BlockForms
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# The S-Lemma

The quadratic functions of the S-Lemma and their matrices, Dines' theorem on the convexity of
the joint range of two quadratic forms, the homogeneous S-Lemma, the classic S-Lemma
(Yakubovich) and its implication form.
-/

@[expose] public section

open Matrix

namespace Lure

variable {m n p q : ℕ}

section SLemma

variable {ι : Type*} [Fintype ι]

/-- The quadratic function `f(x) = xᵀAx + 2bᵀx + d`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (9.62). -/
@[blueprint "ctds:eq:quadratic-function:function"
  (title := "Quadratic function")
  (statement := /-- For a finite index set $\iota$, $A \in \mathbb{R}^{\iota \times \iota}$,
    $b \in \mathbb{R}^\iota$ and $d \in \mathbb{R}$, the quadratic function
    $f : \mathbb{R}^\iota \to \mathbb{R}$ is
    \[ f(x) = x^\top A x + 2 b^\top x + d. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(9.62). -/)]
def quadFun (A : Matrix ι ι ℝ) (b : ι → ℝ) (d : ℝ) (x : ι → ℝ) : ℝ :=
  x ⬝ᵥ (A *ᵥ x) + 2 * (b ⬝ᵥ x) + d

/-- The matrix `Θ = [A, b; bᵀ, d]` of the quadratic function `xᵀAx + 2bᵀx + d`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (9.62). -/
@[blueprint "ctds:eq:quadratic-function:matrix"
  (title := "Matrix of a quadratic function")
  (statement := /-- The matrix of the quadratic function $x^\top A x + 2 b^\top x + d$
    (\cref{ctds:eq:quadratic-function:function}) is
    \[ \Theta = \begin{bmatrix} A & b \\ b^\top & d \end{bmatrix}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(9.62). -/)]
def quadMatrix (A : Matrix ι ι ℝ) (b : ι → ℝ) (d : ℝ) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  fromBlocks A (of fun i _ ↦ b i) (of fun _ j ↦ b j) (of fun _ _ ↦ d)

/-- A quadratic function is the quadratic form of its matrix at `[x; 1]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (9.62). -/
@[blueprint "ctds:eq:quadratic-function"
  (title := "Quadratic function as a quadratic form")
  (statement := /-- For a finite index set $\iota$, $A \in \mathbb{R}^{\iota \times \iota}$,
    $b \in \mathbb{R}^\iota$, $d \in \mathbb{R}$ and $x \in \mathbb{R}^\iota$, the quadratic
    function $f(x) = x^\top A x + 2 b^\top x + d$ (\cref{ctds:eq:quadratic-function:function})
    is the quadratic form of its matrix $\Theta$ (\cref{ctds:eq:quadratic-function:matrix}) at
    the stacked vector $[x; 1]$:
    \[ f(x) = \begin{bmatrix} x \\ 1 \end{bmatrix}^\top \Theta
      \begin{bmatrix} x \\ 1 \end{bmatrix}. \]
    The matrix $A$ need not be symmetric.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(9.62). -/)]
theorem quadFun_eq
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (d : ℝ) (x : ι → ℝ) :
    quadFun A b d x =
      Sum.elim x (fun _ ↦ 1) ⬝ᵥ (quadMatrix A b d *ᵥ Sum.elim x (fun _ ↦ 1)) := by
  -- a dot product over the one-point index type is a product of scalars
  have hunit : ∀ v w : Unit → ℝ, v ⬝ᵥ w = v () * w () := by
    intro v w
    simp [dotProduct]
  -- the column block `b` applied to the scalar `1` is `b`
  have hcol : (of fun i (_ : Unit) ↦ b i : Matrix ι Unit ℝ) *ᵥ (fun _ ↦ (1 : ℝ)) = b := by
    funext i
    simp only [mulVec, hunit, of_apply, mul_one]
  -- the row block `bᵀ` applied to `x` is the scalar `bᵀx`
  have hrow : (of fun (_ : Unit) j ↦ b j : Matrix Unit ι ℝ) *ᵥ x = fun _ ↦ b ⬝ᵥ x := by
    funext u
    rfl
  -- the corner block `d` applied to the scalar `1` is `d`
  have hcor : (of fun (_ _ : Unit) ↦ d : Matrix Unit Unit ℝ) *ᵥ (fun _ ↦ (1 : ℝ)) =
      fun _ ↦ d := by
    funext u
    simp only [mulVec, hunit, of_apply, mul_one]
  -- expand `[x; 1]ᵀ Θ [x; 1]` block by block: `xᵀAx + xᵀb + bᵀx + d`
  rw [quadFun, quadMatrix, dotProduct_fromBlocks_mulVec, hcol, hrow, hcor, hunit, hunit,
    dotProduct_comm x b]
  ring

/-- Degenerate planar case of Dines' theorem: if `u = (u₁, u₂)` and `v = (v₁, v₂)` are
parallel, then every point `a u + b v` with `a, b ≥ 0` is a nonnegative multiple of `u` or of
`v`. -/
private theorem exists_nonneg_smul_of_parallel
    {u₁ u₂ v₁ v₂ a b : ℝ}
    (ha : 0 ≤ a)
    (hb : 0 ≤ b)
    (hd : u₁ * v₂ - u₂ * v₁ = 0) :
    ∃ s : ℝ, 0 ≤ s ∧ ((a * u₁ + b * v₁ = s * u₁ ∧ a * u₂ + b * v₂ = s * u₂) ∨
      (a * u₁ + b * v₁ = s * v₁ ∧ a * u₂ + b * v₂ = s * v₂)) := by
  rcases (add_nonneg (sq_nonneg u₁) (sq_nonneg u₂)).eq_or_lt with hN | hN
  · -- `u = 0`
    have h₁ : u₁ = 0 :=
      (pow_eq_zero_iff two_ne_zero).1 (by linarith [sq_nonneg u₁, sq_nonneg u₂])
    have h₂ : u₂ = 0 :=
      (pow_eq_zero_iff two_ne_zero).1 (by linarith [sq_nonneg u₁, sq_nonneg u₂])
    exact ⟨b, hb, Or.inr ⟨by linear_combination a * h₁, by linear_combination a * h₂⟩⟩
  · -- `u ≠ 0`, so `v = c u` with `c = (u ⬝ v) / ‖u‖²`
    have hNi : (u₁ ^ 2 + u₂ ^ 2) * (u₁ ^ 2 + u₂ ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hN.ne'
    obtain ⟨c, hv₁, hv₂⟩ : ∃ c : ℝ, v₁ = c * u₁ ∧ v₂ = c * u₂ :=
      ⟨(u₁ * v₁ + u₂ * v₂) * (u₁ ^ 2 + u₂ ^ 2)⁻¹,
        by linear_combination (-v₁) * hNi - (u₁ ^ 2 + u₂ ^ 2)⁻¹ * u₂ * hd,
        by linear_combination (-v₂) * hNi + (u₁ ^ 2 + u₂ ^ 2)⁻¹ * u₁ * hd⟩
    by_cases hs : 0 ≤ a + b * c
    · exact ⟨a + b * c, hs,
        Or.inl ⟨by linear_combination b * hv₁, by linear_combination b * hv₂⟩⟩
    · have hs' : a + b * c < 0 := not_le.1 hs
      have hc : c < 0 := by
        by_contra hc'
        linarith [mul_nonneg hb (not_lt.1 hc')]
      refine ⟨(a + b * c) / c, div_nonneg_of_nonpos hs'.le hc.le, Or.inr ⟨?_, ?_⟩⟩
      · rw [div_mul_eq_mul_div, eq_div_iff hc.ne]
        linear_combination (-a) * hv₁
      · rw [div_mul_eq_mul_div, eq_div_iff hc.ne]
        linear_combination (-a) * hv₂

/-- For `a, b ≥ 0` with `a + b = 1`, the two scalar equations `α² + αβe = a` and
`β² + αβf = b` have a real solution `(α, β)`. -/
@[blueprint "lem:lure-exists-sq-add-mul-eq"
  (title := "A pair of scalar quadratic equations")
  (latexEnv := "lemma")
  (statement := /-- Let $e, f \in \mathbb{R}$ and $a, b \ge 0$ with $a + b = 1$.  Then some
    $(\alpha, \beta) \in \mathbb{R}^2$ solves
    \[ \alpha^2 + \alpha \beta e = a, \qquad \beta^2 + \alpha \beta f = b. \] -/)
  (proof := /-- If $b = 0$, take $(\alpha, \beta) = (1, 0)$.  Otherwise let $k = b e - a f$ and
    choose a root $\rho$ of $\rho^2 = k^2 + 4 a b$ with $(\rho - k) f \ge 0$.  The direction
    $(\rho - k, 2 b)$ solves both equations up to the common factor
    $S = 4 b + 2 (\rho - k) f > 0$; scale it by $1 / \sqrt{S}$. -/)]
theorem exists_sq_add_mul_eq
    (e f : ℝ)
    {a b : ℝ}
    (ha : 0 ≤ a)
    (hb : 0 ≤ b)
    (hab : a + b = 1) :
    ∃ α β : ℝ, α ^ 2 + α * β * e = a ∧ β ^ 2 + α * β * f = b := by
  rcases hb.eq_or_lt with hb0 | hbpos
  · exact ⟨1, 0, by linarith, by linarith⟩
  · obtain ⟨k, hk⟩ : ∃ k : ℝ, k = b * e - a * f := ⟨_, rfl⟩
    -- a root `ρ` of `ρ² = k² + 4ab` whose sign makes `(ρ - k) f ≥ 0`
    obtain ⟨ρ, hρ, hρf⟩ : ∃ ρ : ℝ, ρ ^ 2 = k ^ 2 + 4 * a * b ∧ 0 ≤ (ρ - k) * f := by
      have hD : 0 ≤ k ^ 2 + 4 * a * b := by nlinarith [sq_nonneg k, mul_nonneg ha hb]
      have hr0 : 0 ≤ Real.sqrt (k ^ 2 + 4 * a * b) := Real.sqrt_nonneg _
      have hr2 : Real.sqrt (k ^ 2 + 4 * a * b) ^ 2 = k ^ 2 + 4 * a * b := Real.sq_sqrt hD
      have habs : |k| ≤ Real.sqrt (k ^ 2 + 4 * a * b) := by
        rw [← abs_of_nonneg hr0]
        exact sq_le_sq.1 (by rw [hr2]; nlinarith [mul_nonneg ha hb])
      rcases le_total 0 f with hf | hf
      · exact ⟨Real.sqrt (k ^ 2 + 4 * a * b), hr2,
          mul_nonneg (sub_nonneg.2 (abs_le.1 habs).2) hf⟩
      · exact ⟨-Real.sqrt (k ^ 2 + 4 * a * b), by rw [neg_sq, hr2],
          mul_nonneg_of_nonpos_of_nonpos (by linarith [(abs_le.1 habs).1]) hf⟩
    -- the direction `(ρ - k, 2b)` hits the right ray; normalize by `S = 4b + 2(ρ - k)f > 0`
    have hS : 0 < 4 * b + 2 * (ρ - k) * f := by linarith
    obtain ⟨i, hi⟩ : ∃ i : ℝ, i ^ 2 * (4 * b + 2 * (ρ - k) * f) = 1 :=
      ⟨(Real.sqrt (4 * b + 2 * (ρ - k) * f))⁻¹, by
        rw [inv_pow, Real.sq_sqrt hS.le, inv_mul_cancel₀ hS.ne']⟩
    refine ⟨(ρ - k) * i, 2 * b * i, ?_, ?_⟩
    · linear_combination a * hi + i ^ 2 * hρ - 2 * i ^ 2 * (ρ - k) * hk
    · linear_combination b * hi

/-- The planar statement behind Dines' theorem: with `u = q(x)`, `v = q(y)` and the mixed
terms `c`, some combination `αx + βy` has image `a u + b v`, for `a, b ≥ 0` with
`a + b = 1`. -/
private theorem exists_planar_combination
    (u₁ u₂ v₁ v₂ c₁ c₂ : ℝ)
    {a b : ℝ}
    (ha : 0 ≤ a)
    (hb : 0 ≤ b)
    (hab : a + b = 1) :
    ∃ α β : ℝ, α ^ 2 * u₁ + α * β * c₁ + β ^ 2 * v₁ = a * u₁ + b * v₁ ∧
      α ^ 2 * u₂ + α * β * c₂ + β ^ 2 * v₂ = a * u₂ + b * v₂ := by
  by_cases hd : u₁ * v₂ - u₂ * v₁ = 0
  · -- `u` and `v` parallel: rescale `x` or `y`
    obtain ⟨s, hs, h | h⟩ := exists_nonneg_smul_of_parallel ha hb hd
    · exact ⟨Real.sqrt s, 0,
        by linear_combination u₁ * Real.sq_sqrt hs - h.1,
        by linear_combination u₂ * Real.sq_sqrt hs - h.2⟩
    · exact ⟨0, Real.sqrt s,
        by linear_combination v₁ * Real.sq_sqrt hs - h.1,
        by linear_combination v₂ * Real.sq_sqrt hs - h.2⟩
  · -- `u` and `v` form a basis: write the mixed term as `c = e u + f v`
    have hdi : (u₁ * v₂ - u₂ * v₁) * (u₁ * v₂ - u₂ * v₁)⁻¹ = 1 := mul_inv_cancel₀ hd
    obtain ⟨e, f, hc₁, hc₂⟩ : ∃ e f : ℝ, c₁ = e * u₁ + f * v₁ ∧ c₂ = e * u₂ + f * v₂ :=
      ⟨(c₁ * v₂ - c₂ * v₁) * (u₁ * v₂ - u₂ * v₁)⁻¹,
        (u₁ * c₂ - u₂ * c₁) * (u₁ * v₂ - u₂ * v₁)⁻¹,
        by linear_combination (-c₁) * hdi, by linear_combination (-c₂) * hdi⟩
    obtain ⟨α, β, h₁, h₂⟩ := exists_sq_add_mul_eq e f ha hb hab
    exact ⟨α, β, by linear_combination (α * β) * hc₁ + u₁ * h₁ + v₁ * h₂,
      by linear_combination (α * β) * hc₂ + u₂ * h₁ + v₂ * h₂⟩

/-- Dines' theorem: the joint range `{(xᵀA₁x, xᵀA₂x) : x ∈ ℝⁿ}` of two quadratic forms is
convex.  This is the standard route to the S-Lemma.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 9.33, through
Pólik and Terlaky (2007), Section 2. -/
@[blueprint "ctds:lemma:S:dines"
  (title := "Dines' theorem")
  (latexEnv := "lemma")
  (statement := /-- For a finite index set $\iota$ and $A_1, A_2 \in
    \mathbb{R}^{\iota \times \iota}$, the joint range of the two quadratic forms
    \[ \bigl\{ (x^\top A_1 x, \, x^\top A_2 x) : x \in \mathbb{R}^\iota \bigr\}
      \subseteq \mathbb{R}^2 \]
    is convex.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~9.33, through P\'olik and Terlaky (2007), Section~2. -/)]
theorem convex_range_quadForms
    (A₁ A₂ : Matrix ι ι ℝ) :
    Convex ℝ (Set.range fun x : ι → ℝ ↦ (x ⬝ᵥ (A₁ *ᵥ x), x ⬝ᵥ (A₂ *ᵥ x))) := by
  -- a quadratic form on the plane spanned by `x` and `y`
  have hexp : ∀ (A : Matrix ι ι ℝ) (x y : ι → ℝ) (α β : ℝ),
      (α • x + β • y) ⬝ᵥ (A *ᵥ (α • x + β • y)) =
        α ^ 2 * (x ⬝ᵥ (A *ᵥ x)) + α * β * (x ⬝ᵥ (A *ᵥ y) + y ⬝ᵥ (A *ᵥ x)) +
          β ^ 2 * (y ⬝ᵥ (A *ᵥ y)) := by
    intro A x y α β
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    ring
  -- back to vectors
  have key : ∀ (x y : ι → ℝ) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∃ z : ι → ℝ, z ⬝ᵥ (A₁ *ᵥ z) = a * (x ⬝ᵥ (A₁ *ᵥ x)) + b * (y ⬝ᵥ (A₁ *ᵥ y)) ∧
        z ⬝ᵥ (A₂ *ᵥ z) = a * (x ⬝ᵥ (A₂ *ᵥ x)) + b * (y ⬝ᵥ (A₂ *ᵥ y)) := by
    intro x y a b ha hb hab
    obtain ⟨α, β, h₁, h₂⟩ := exists_planar_combination (x ⬝ᵥ (A₁ *ᵥ x)) (x ⬝ᵥ (A₂ *ᵥ x))
      (y ⬝ᵥ (A₁ *ᵥ y)) (y ⬝ᵥ (A₂ *ᵥ y)) (x ⬝ᵥ (A₁ *ᵥ y) + y ⬝ᵥ (A₁ *ᵥ x))
      (x ⬝ᵥ (A₂ *ᵥ y) + y ⬝ᵥ (A₂ *ᵥ x)) ha hb hab
    exact ⟨α • x + β • y, (hexp A₁ x y α β).trans h₁, (hexp A₂ x y α β).trans h₂⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ a b ha hb hab
  obtain ⟨z, h₁, h₂⟩ := key x y a b ha hb hab
  refine ⟨z, Prod.ext ?_ ?_⟩
  · simpa using h₁
  · simpa using h₂


omit [Fintype ι] in
/-- A vector of `ℝ^{ι ⊕ 1}` is the stacked vector of its two parts. -/
private theorem eq_sumElim_inl_inr (z : ι ⊕ Unit → ℝ) :
    z = Sum.elim (fun i ↦ z (Sum.inl i)) (fun _ : Unit ↦ z (Sum.inr ())) := by
  funext j
  rcases j with i | ⟨⟩
  · rfl
  · rfl

omit [Fintype ι] in
/-- Dehomogenization: `[x; t] = t [x / t; 1]` for `t ≠ 0`. -/
private theorem sumElim_eq_smul_sumElim_one
    (x : ι → ℝ)
    {t : ℝ}
    (ht : t ≠ 0) :
    Sum.elim x (fun _ : Unit ↦ t) = t • Sum.elim (t⁻¹ • x) (fun _ : Unit ↦ (1 : ℝ)) := by
  funext j
  rcases j with i | u
  · change x i = t * (t⁻¹ * x i)
    rw [← mul_assoc, mul_inv_cancel₀ ht, one_mul]
  · change t = t * 1
    rw [mul_one]

/-- Homogenization: `[x; t]ᵀ Θ [x; t] = t² f(x / t)` for `t ≠ 0`, where `Θ` is the matrix of
the quadratic function `f`. -/
private theorem dotProduct_quadMatrix_mulVec_sumElim
    (A : Matrix ι ι ℝ)
    (b : ι → ℝ)
    (d : ℝ)
    (x : ι → ℝ)
    {t : ℝ}
    (ht : t ≠ 0) :
    Sum.elim x (fun _ : Unit ↦ t) ⬝ᵥ (quadMatrix A b d *ᵥ Sum.elim x (fun _ : Unit ↦ t)) =
      t ^ 2 * quadFun A b d (t⁻¹ • x) := by
  rw [sumElim_eq_smul_sumElim_one x ht, smul_dotProduct_mulVec_smul, quadFun_eq]


/-- A real quadratic polynomial that is negative at `0` is negative on a small interval
`(0, δ]`. -/
private theorem exists_pos_forall_quadratic_neg
    {p c d : ℝ}
    (hp : p < 0) :
    ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ δ → p + ε * c + ε ^ 2 * d < 0 := by
  have hK : 0 < 2 * (|c| + |d| + 1) := by positivity
  refine ⟨min 1 (-p / (2 * (|c| + |d| + 1))),
    lt_min one_pos (div_pos (neg_pos.2 hp) hK), fun ε hε hεδ ↦ ?_⟩
  have h1 : ε ≤ 1 := hεδ.trans (min_le_left _ _)
  have h3 : ε * (2 * (|c| + |d| + 1)) ≤ -p :=
    (le_div_iff₀ hK).1 (hεδ.trans (min_le_right _ _))
  have hc : ε * c ≤ ε * |c| := mul_le_mul_of_nonneg_left (le_abs_self c) hε.le
  have hd : ε ^ 2 * d ≤ ε ^ 2 * |d| :=
    mul_le_mul_of_nonneg_left (le_abs_self d) (sq_nonneg ε)
  have hd' : 0 ≤ ε * (1 - ε) * |d| :=
    mul_nonneg (mul_nonneg hε.le (sub_nonneg.2 h1)) (abs_nonneg d)
  nlinarith [abs_nonneg c]

/-- If no `x` satisfies `f₁(x) < 0` and `f₂(x) ≤ 0`, then no `z` makes both homogenized forms
`zᵀΘ₁z` and `zᵀΘ₂z` negative.  A point with `t ≠ 0` dehomogenizes, and a point with `t = 0`
is moved to `t = ε > 0` small. -/
private theorem not_neg_and_neg_of_not_exists
    {A₁ A₂ : Matrix ι ι ℝ} {b₁ b₂ : ι → ℝ} {d₁ d₂ : ℝ}
    (hno : ¬ ∃ x, quadFun A₁ b₁ d₁ x < 0 ∧ quadFun A₂ b₂ d₂ x ≤ 0)
    (z : ι ⊕ Unit → ℝ) :
    ¬ (z ⬝ᵥ (quadMatrix A₁ b₁ d₁ *ᵥ z) < 0 ∧ z ⬝ᵥ (quadMatrix A₂ b₂ d₂ *ᵥ z) < 0) := by
  have hpos : ∀ s f : ℝ, 0 < s → s * f < 0 → f < 0 := fun s f hs h ↦
    neg_of_mul_neg_right h hs.le
  -- no point `[x; t]` with `t ≠ 0` makes both homogenized forms negative
  have hnz : ∀ (x : ι → ℝ) (t : ℝ), t ≠ 0 →
      ¬ (Sum.elim x (fun _ : Unit ↦ t) ⬝ᵥ
            (quadMatrix A₁ b₁ d₁ *ᵥ Sum.elim x (fun _ : Unit ↦ t)) < 0 ∧
          Sum.elim x (fun _ : Unit ↦ t) ⬝ᵥ
            (quadMatrix A₂ b₂ d₂ *ᵥ Sum.elim x (fun _ : Unit ↦ t)) < 0) := by
    rintro x t ht ⟨h₁, h₂⟩
    have ht2 : 0 < t ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 ht))
    rw [dotProduct_quadMatrix_mulVec_sumElim A₁ b₁ d₁ x ht] at h₁
    rw [dotProduct_quadMatrix_mulVec_sumElim A₂ b₂ d₂ x ht] at h₂
    exact hno ⟨t⁻¹ • x, hpos _ _ ht2 h₁, (hpos _ _ ht2 h₂).le⟩
  rintro ⟨h₁, h₂⟩
  rcases eq_or_ne (z (Sum.inr ())) 0 with ht | ht
  · -- last coordinate zero: perturb it to a small `ε > 0`
    obtain ⟨e, he⟩ : ∃ e : ι ⊕ Unit → ℝ,
        e = Sum.elim (0 : ι → ℝ) (fun _ : Unit ↦ (1 : ℝ)) := ⟨_, rfl⟩
    obtain ⟨δ₁, hδ₁, H₁⟩ := exists_pos_forall_quadratic_neg
      (c := z ⬝ᵥ (quadMatrix A₁ b₁ d₁ *ᵥ e) + e ⬝ᵥ (quadMatrix A₁ b₁ d₁ *ᵥ z))
      (d := e ⬝ᵥ (quadMatrix A₁ b₁ d₁ *ᵥ e)) h₁
    obtain ⟨δ₂, hδ₂, H₂⟩ := exists_pos_forall_quadratic_neg
      (c := z ⬝ᵥ (quadMatrix A₂ b₂ d₂ *ᵥ e) + e ⬝ᵥ (quadMatrix A₂ b₂ d₂ *ᵥ z))
      (d := e ⬝ᵥ (quadMatrix A₂ b₂ d₂ *ᵥ e)) h₂
    have hε : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
    have hsplit : Sum.elim (fun i ↦ z (Sum.inl i)) (fun _ : Unit ↦ min δ₁ δ₂) =
        z + min δ₁ δ₂ • e := by
      rw [he]
      funext j
      rcases j with i | ⟨⟩
      · change z (Sum.inl i) = z (Sum.inl i) + min δ₁ δ₂ * 0
        rw [mul_zero, add_zero]
      · change min δ₁ δ₂ = z (Sum.inr ()) + min δ₁ δ₂ * 1
        rw [ht, zero_add, mul_one]
    refine hnz (fun i ↦ z (Sum.inl i)) (min δ₁ δ₂) hε.ne' ⟨?_, ?_⟩
    · rw [hsplit, dotProduct_add_smul_mulVec_add_smul]
      exact H₁ _ hε (min_le_left _ _)
    · rw [hsplit, dotProduct_add_smul_mulVec_add_smul]
      exact H₂ _ hε (min_le_right _ _)
  · have h := hnz (fun i ↦ z (Sum.inl i)) (z (Sum.inr ())) ht
    rw [← eq_sumElim_inl_inr z] at h
    exact h ⟨h₁, h₂⟩

/-- If `v ≤ 0` and `v ≤ s² Φ` for all `s`, then `Φ ≥ 0`. -/
private theorem nonneg_of_forall_le_sq_mul
    {v Φ : ℝ}
    (hv : v ≤ 0)
    (h : ∀ s : ℝ, v ≤ s ^ 2 * Φ) :
    0 ≤ Φ := by
  by_contra hc
  push Not at hc
  have hne : Φ ≠ 0 := hc.ne
  obtain ⟨r, hr0, hrΦ⟩ : ∃ r : ℝ, 0 < r ∧ r * Φ = v - 1 :=
    ⟨(v - 1) * Φ⁻¹, mul_pos_of_neg_of_neg (by linarith) (inv_lt_zero.2 hc),
      by rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]⟩
  have h₁ := h (1 + r)
  have e : (1 + r) ^ 2 * Φ = Φ + 2 * (v - 1) + r * (v - 1) := by
    linear_combination (2 + r) * hrΦ
  rw [e] at h₁
  nlinarith [mul_pos hr0 (by linarith : (0 : ℝ) < 1 - v)]

/-- A linear functional `(a, b) ↦ aα + bβ` that is negative on the open negative quadrant has
nonnegative coefficients, not both zero. -/
private theorem nonneg_of_neg_on_quadrant
    {α β : ℝ}
    (hneg : ∀ a b : ℝ, a < 0 → b < 0 → a * α + b * β < 0) :
    0 ≤ α ∧ 0 ≤ β ∧ 0 < α + β := by
  have hα0 : 0 ≤ α := by
    by_contra hc
    push Not at hc
    rcases le_total β 0 with hb | hb
    · linarith [hneg (-1) (-1) (by norm_num) (by norm_num)]
    · have h := hneg (-(β + 1)) α (by linarith) hc
      have e : -(β + 1) * α + α * β = -α := by ring
      rw [e] at h
      linarith
  have hβ0 : 0 ≤ β := by
    by_contra hc
    push Not at hc
    have h := hneg β (-(α + 1)) hc (by linarith)
    have e : β * α + -(α + 1) * β = -β := by ring
    rw [e] at h
    linarith
  exact ⟨hα0, hβ0, by linarith [hneg (-1) (-1) (by norm_num) (by norm_num)]⟩

/-- Homogeneous S-Lemma: if no `z` makes both forms `zᵀΘ₁z` and `zᵀΘ₂z` negative, then a
combination with nonnegative weights `α, β`, not both zero, is nonnegative:
`α zᵀΘ₁z + β zᵀΘ₂z ≥ 0` for all `z`.  The proof separates the open negative quadrant from
the joint range of the two forms, a convex cone by Dines' theorem.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 9.33, through
Pólik and Terlaky (2007), Section 2. -/
@[blueprint "ctds:lemma:S:homogeneous"
  (title := "Homogeneous S-Lemma")
  (latexEnv := "lemma")
  (statement := /-- Let $\Theta_1, \Theta_2 \in \mathbb{R}^{\iota \times \iota}$ for a finite index
    set $\iota$. If no $z \in \mathbb{R}^\iota$ satisfies both $z^\top \Theta_1 z < 0$ and $z^\top
    \Theta_2 z < 0$, then there exist $\alpha, \beta \ge 0$ with $\alpha + \beta > 0$ such that
    \[ \alpha \, z^\top \Theta_1 z + \beta \, z^\top \Theta_2 z \ge 0
      \qquad \text{for all } z \in \mathbb{R}^\iota. \]
    The matrices need not be symmetric.  The proof separates the open negative quadrant from the
    joint range of the two forms, which is a convex cone by \cref{ctds:lemma:S:dines}.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~9.33, through P\'olik and Terlaky (2007), Section~2. -/)]
theorem exists_nonneg_combination_of_quadForms
    {Θ₁ Θ₂ : Matrix ι ι ℝ}
    (hstrict : ∀ z : ι → ℝ, ¬ (z ⬝ᵥ (Θ₁ *ᵥ z) < 0 ∧ z ⬝ᵥ (Θ₂ *ᵥ z) < 0)) :
    ∃ α ≥ (0 : ℝ), ∃ β ≥ (0 : ℝ), 0 < α + β ∧
      ∀ z : ι → ℝ, 0 ≤ z ⬝ᵥ (Θ₁ *ᵥ z) * α + z ⬝ᵥ (Θ₂ *ᵥ z) * β := by
  -- the open negative quadrant misses the joint range
  have hdisj : Disjoint (Set.Iio (0 : ℝ) ×ˢ Set.Iio (0 : ℝ))
      (Set.range fun z : ι → ℝ ↦ (z ⬝ᵥ (Θ₁ *ᵥ z), z ⬝ᵥ (Θ₂ *ᵥ z))) := by
    rw [Set.disjoint_left]
    rintro p hp ⟨z, rfl⟩
    have hp' := Set.mem_prod.1 hp
    exact hstrict z ⟨Set.mem_Iio.1 hp'.1, Set.mem_Iio.1 hp'.2⟩
  -- separate the open quadrant from the joint range by a linear functional `g`
  obtain ⟨g, v, hg₁, hg₂⟩ := geometric_hahn_banach_open
    ((convex_Iio (0 : ℝ)).prod (convex_Iio (0 : ℝ))) (isOpen_Iio.prod isOpen_Iio)
    (convex_range_quadForms Θ₁ Θ₂) hdisj
  obtain ⟨α, hαg⟩ : ∃ α : ℝ, α = g (1, 0) := ⟨_, rfl⟩
  obtain ⟨β, hβg⟩ : ∃ β : ℝ, β = g (0, 1) := ⟨_, rfl⟩
  have hgexp : ∀ a b : ℝ, g (a, b) = a * α + b * β := by
    intro a b
    have h : ((a, b) : ℝ × ℝ) = a • ((1, 0) : ℝ × ℝ) + b • ((0, 1) : ℝ × ℝ) :=
      Prod.ext (by simp) (by simp)
    rw [hαg, hβg, h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  -- the joint range is a cone
  have hcone : ∀ (z : ι → ℝ) (s : ℝ),
      v ≤ s ^ 2 * (z ⬝ᵥ (Θ₁ *ᵥ z) * α + z ⬝ᵥ (Θ₂ *ᵥ z) * β) := by
    intro z s
    have h : v ≤ g ((s • z) ⬝ᵥ (Θ₁ *ᵥ (s • z)), (s • z) ⬝ᵥ (Θ₂ *ᵥ (s • z))) :=
      hg₂ _ ⟨s • z, rfl⟩
    rw [hgexp, smul_dotProduct_mulVec_smul, smul_dotProduct_mulVec_smul] at h
    exact h.trans_eq (by ring)
  have hv : v ≤ 0 := by simpa using hcone 0 0
  -- the functional is negative on the open quadrant
  have hneg : ∀ a b : ℝ, a < 0 → b < 0 → a * α + b * β < 0 := by
    intro a b ha hb
    have h := hg₁ (a, b) (Set.mem_prod.2 ⟨Set.mem_Iio.2 ha, Set.mem_Iio.2 hb⟩)
    rw [hgexp] at h
    linarith
  -- so its coefficients are nonnegative and not both zero
  obtain ⟨hα0, hβ0, hαβ⟩ := nonneg_of_neg_on_quadrant hneg
  exact ⟨α, hα0, β, hβ0, hαβ, fun z ↦ nonneg_of_forall_le_sq_mul hv (hcone z)⟩

/-- Classic S-Lemma (Yakubovich): if the constraint `f₂(x) ≤ 0` is strictly feasible, then
no `x` satisfies both `f₁(x) < 0` and `f₂(x) ≤ 0` if and only if `f₁ + λ f₂ ≥ 0` on `ℝⁿ`
for some `λ ≥ 0`.  The matrices need not be symmetric, since a quadratic function depends
only on the symmetric part of its matrix.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 9.33. -/
@[blueprint "ctds:lemma:S"
  (title := "Classic S-Lemma")
  (latexEnv := "lemma")
  (statement := /-- Let $f_1, f_2 : \mathbb{R}^\iota \to \mathbb{R}$ be quadratic functions
    (\cref{ctds:eq:quadratic-function:function}), and assume that the constraint $f_2(x) \le 0$
    is strictly feasible: $f_2(\bar x) < 0$ for some $\bar x \in \mathbb{R}^\iota$.  Then the
    following statements are equivalent:
    \begin{enumerate}
    \item (infeasibility) no $x \in \mathbb{R}^\iota$ satisfies $f_1(x) < 0$ and $f_2(x) \le 0$,
    \item (certificate) some $\lambda \ge 0$ satisfies $f_1(x) + \lambda f_2(x) \ge 0$ for all
      $x \in \mathbb{R}^\iota$.
    \end{enumerate}
    The matrices of the quadratic parts need not be symmetric, since a quadratic function depends
    only on the symmetric part of its matrix.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~9.33. -/)]
theorem sLemma_classic
    {A₁ A₂ : Matrix ι ι ℝ} {b₁ b₂ : ι → ℝ} {d₁ d₂ : ℝ}
    (hS : ∃ x, quadFun A₂ b₂ d₂ x < 0) :
    (¬ ∃ x, quadFun A₁ b₁ d₁ x < 0 ∧ quadFun A₂ b₂ d₂ x ≤ 0) ↔
      ∃ lam ≥ (0 : ℝ), ∀ x, 0 ≤ quadFun A₁ b₁ d₁ x + lam * quadFun A₂ b₂ d₂ x := by
  constructor
  · intro hno
    -- the homogeneous S-Lemma for the matrices `Θ₁`, `Θ₂`, restricted to the slice `[x; 1]`
    obtain ⟨α, hα, β, hβ, hαβ, hΦ⟩ :=
      exists_nonneg_combination_of_quadForms (not_neg_and_neg_of_not_exists hno)
    have hΦ' : ∀ x : ι → ℝ, 0 ≤ quadFun A₁ b₁ d₁ x * α + quadFun A₂ b₂ d₂ x * β := by
      intro x
      rw [quadFun_eq A₁ b₁ d₁ x, quadFun_eq A₂ b₂ d₂ x]
      exact hΦ _
    -- strict feasibility forces `α > 0`
    have hαpos : 0 < α := by
      refine lt_of_le_of_ne hα fun h0 ↦ ?_
      obtain ⟨x₀, hx₀⟩ := hS
      have h := hΦ' x₀
      rw [← h0] at h hαβ
      have hlt : quadFun A₂ b₂ d₂ x₀ * β < 0 := mul_neg_of_neg_of_pos hx₀ (by linarith)
      linarith
    -- divide by `α`: the multiplier is `λ = β / α`
    refine ⟨β * α⁻¹, mul_nonneg hβ (inv_nonneg.2 hαpos.le), fun x ↦ ?_⟩
    calc (0 : ℝ) ≤ α⁻¹ * (quadFun A₁ b₁ d₁ x * α + quadFun A₂ b₂ d₂ x * β) :=
          mul_nonneg (inv_nonneg.2 hαpos.le) (hΦ' x)
      _ = quadFun A₁ b₁ d₁ x + β * α⁻¹ * quadFun A₂ b₂ d₂ x := by
          field_simp
  · -- a certificate excludes a point with `f₁ < 0` and `f₂ ≤ 0`
    rintro ⟨lam, hlam, h⟩ ⟨x, hx₁, hx₂⟩
    have h₁ := h x
    have h₂ : lam * quadFun A₂ b₂ d₂ x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam hx₂
    linarith

/-- A real quadratic polynomial that is nonnegative on `ℝ` has a nonnegative leading
coefficient. -/
private theorem nonneg_of_forall_quadratic_nonneg
    {a b c : ℝ}
    (hk : ∀ k : ℝ, 0 ≤ k ^ 2 * a + k * b + c) :
    0 ≤ a := by
  by_contra ha
  push Not at ha
  have hc : 0 ≤ c := by simpa using hk 0
  -- average the values at `k` and `-k`
  have hsym : ∀ k : ℝ, 0 ≤ k ^ 2 * a + c := by
    intro k
    have h₁ := hk k
    have h₂ := hk (-k)
    rw [neg_sq] at h₂
    linarith
  have hne : -a ≠ 0 := (neg_pos.2 ha).ne'
  have hr : 0 ≤ c * (-a)⁻¹ := mul_nonneg hc (inv_nonneg.2 (neg_pos.2 ha).le)
  have hra : c * (-a)⁻¹ * (-a) = c := by rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
  -- evaluate at `k = 1 + c / (-a)`
  have h := hsym (1 + c * (-a)⁻¹)
  have hid : (1 + c * (-a)⁻¹) ^ 2 * a + c = a - c - c * (-a)⁻¹ * c := by
    linear_combination (-(2 + c * (-a)⁻¹)) * hra
  rw [hid] at h
  linarith [mul_nonneg hr hc]

/-- A form that is nonnegative on the line `k ↦ k u + w` is nonnegative at `u`. -/
private theorem dotProduct_mulVec_nonneg_of_line
    (Θ : Matrix ι ι ℝ)
    (u w : ι → ℝ)
    (h : ∀ k : ℝ, 0 ≤ (w + k • u) ⬝ᵥ (Θ *ᵥ (w + k • u))) :
    0 ≤ u ⬝ᵥ (Θ *ᵥ u) := by
  refine nonneg_of_forall_quadratic_nonneg (b := w ⬝ᵥ (Θ *ᵥ u) + u ⬝ᵥ (Θ *ᵥ w))
    (c := w ⬝ᵥ (Θ *ᵥ w)) fun k ↦ ?_
  have e := dotProduct_add_smul_mulVec_add_smul Θ w u k
  linarith [h k]

/-- A form on `ℝ^{ι ⊕ 1}` that is nonnegative on the affine slice `z_{n+1} = 1` is nonnegative
everywhere: by homogeneity where `z_{n+1} ≠ 0`, and along a line to infinity where
`z_{n+1} = 0`. -/
private theorem dotProduct_mulVec_nonneg_of_slice
    {Θ : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ}
    (hΘ : ∀ x : ι → ℝ, 0 ≤ Sum.elim x (fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ
      (Θ *ᵥ Sum.elim x (fun _ : Unit ↦ (1 : ℝ))))
    (z : ι ⊕ Unit → ℝ) :
    0 ≤ z ⬝ᵥ (Θ *ᵥ z) := by
  rw [eq_sumElim_inl_inr z]
  rcases eq_or_ne (z (Sum.inr ())) 0 with ht | ht
  · -- last coordinate zero: `[kx; 1] = [0; 1] + k [x; 0]`, and let `k → ∞`
    rw [ht]
    refine dotProduct_mulVec_nonneg_of_line Θ _
      (Sum.elim (0 : ι → ℝ) (fun _ : Unit ↦ (1 : ℝ))) fun k ↦ ?_
    have hsplit : Sum.elim (0 : ι → ℝ) (fun _ : Unit ↦ (1 : ℝ)) +
        k • Sum.elim (fun i ↦ z (Sum.inl i)) (fun _ : Unit ↦ (0 : ℝ)) =
        Sum.elim (k • fun i ↦ z (Sum.inl i)) (fun _ : Unit ↦ (1 : ℝ)) := by
      funext j
      rcases j with i | u
      · change 0 + k * z (Sum.inl i) = k * z (Sum.inl i)
        rw [zero_add]
      · change (1 : ℝ) + k * 0 = 1
        rw [mul_zero, add_zero]
    rw [hsplit]
    exact hΘ _
  · -- last coordinate `t ≠ 0`: `[x; t] = t [x / t; 1]`, and homogeneity
    rw [sumElim_eq_smul_sumElim_one _ ht, smul_dotProduct_mulVec_smul]
    exact mul_nonneg (sq_nonneg _) (hΘ _)

omit [Fintype ι] in
/-- The matrix `Θ = [A, b; bᵀ, d]` of a quadratic function with symmetric `A` is symmetric. -/
@[blueprint "lem:lure-quadMatrix-isSymm"
  (title := "Symmetry of the matrix of a quadratic function")
  (latexEnv := "lemma")
  (statement := /-- For a symmetric $A \in \mathbb{R}^{\iota \times \iota}$, $b \in
    \mathbb{R}^\iota$ and $d \in \mathbb{R}$, the matrix
    $\Theta = \begin{bmatrix} A & b \\ b^\top & d \end{bmatrix}$
    (\cref{ctds:eq:quadratic-function:matrix}) is symmetric. -/)
  (proof := /-- The diagonal blocks $A$ and $d$ are symmetric, and the off-diagonal blocks are
    $b$ and $b^\top$. -/)]
theorem quadMatrix_isSymm
    {A : Matrix ι ι ℝ}
    (hA : A.IsSymm)
    (b : ι → ℝ)
    (d : ℝ) :
    (quadMatrix A b d).IsSymm := by
  unfold quadMatrix
  exact IsSymm.fromBlocks hA (Matrix.ext fun _ _ ↦ rfl) (Matrix.IsSymm.ext fun _ _ ↦ rfl)

/-- For each `λ`, the certificate `f₁ ≤ λ f₂` on `ℝⁿ` is equivalent to the matrix
inequality `Θ₁ ⪯ λ Θ₂`.  Strict feasibility is not used.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), proof of
Lemma 9.34. -/
@[blueprint "ctds:lemma:S-revised+revised:certificate-matrix"
  (title := "Certificate and matrix inequality")
  (latexEnv := "lemma")
  (statement := /-- Let $f_1, f_2 : \mathbb{R}^\iota \to \mathbb{R}$ be quadratic functions
    (\cref{ctds:eq:quadratic-function:function}) $f_i(x) = x^\top A_i x + 2 b_i^\top x + d_i$
    with $A_1$ and $A_2$ symmetric, and let $\Theta_1, \Theta_2$ be their matrices
    (\cref{ctds:eq:quadratic-function:matrix}).  For every $\lambda \in \mathbb{R}$, the
    inequality $f_1(x) \le \lambda f_2(x)$ holds for all
    $x \in \mathbb{R}^\iota$ if and only if $\Theta_1 \preceq \lambda \Theta_2$.  No strict
    feasibility is assumed.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), proof of
    Lemma~9.34. -/)]
theorem quadFun_le_iff_posSemidef
    {A₁ A₂ : Matrix ι ι ℝ} {b₁ b₂ : ι → ℝ} {d₁ d₂ lam : ℝ}
    (hA₁ : A₁.IsSymm)
    (hA₂ : A₂.IsSymm) :
    (∀ x, quadFun A₁ b₁ d₁ x ≤ lam * quadFun A₂ b₂ d₂ x) ↔
      (lam • quadMatrix A₂ b₂ d₂ - quadMatrix A₁ b₁ d₁).PosSemidef := by
  -- the identity `λ f₂(x) - f₁(x) = [x; 1]ᵀ (λΘ₂ - Θ₁) [x; 1]`
  have hslice : ∀ x : ι → ℝ,
      Sum.elim x (fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ
        ((lam • quadMatrix A₂ b₂ d₂ - quadMatrix A₁ b₁ d₁) *ᵥ
          Sum.elim x (fun _ : Unit ↦ (1 : ℝ))) =
      lam * quadFun A₂ b₂ d₂ x - quadFun A₁ b₁ d₁ x := by
    intro x
    rw [quadFun_eq A₂ b₂ d₂ x, quadFun_eq A₁ b₁ d₁ x, sub_mulVec, smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
  have hherm : (lam • quadMatrix A₂ b₂ d₂ - quadMatrix A₁ b₁ d₁).IsHermitian :=
    isHermitian_of_isSymm
      (((quadMatrix_isSymm hA₂ b₂ d₂).smul lam).sub (quadMatrix_isSymm hA₁ b₁ d₁))
  constructor
  · -- certificate ⟹ matrix inequality, through the slice `[x; 1]`
    intro hf
    refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun z ↦ ?_
    rw [star_trivial]
    refine dotProduct_mulVec_nonneg_of_slice (fun x ↦ ?_) z
    rw [hslice]
    exact sub_nonneg.2 (hf x)
  · -- matrix inequality ⟹ certificate: evaluate at `[x; 1]`
    intro hΘ x
    have h := hΘ.dotProduct_mulVec_nonneg (Sum.elim x (fun _ : Unit ↦ (1 : ℝ)))
    rw [star_trivial, hslice] at h
    exact sub_nonneg.1 h

/-- S-Lemma, implication form: if the constraint `f₂(x) ≤ 0` is strictly feasible, then
the implication `f₂(x) ≤ 0 ⟹ f₁(x) ≤ 0` on `ℝⁿ`, the certificate `f₁ ≤ λ f₂` for some
`λ ≥ 0`, and the matrix inequality `Θ₁ ⪯ λ Θ₂` for some `λ ≥ 0` are equivalent.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 9.34. -/
@[blueprint "ctds:lemma:S-revised+revised"
  (title := "S-Lemma, implication form")
  (latexEnv := "lemma")
  (statement := /-- Let $f_1, f_2 : \mathbb{R}^\iota \to \mathbb{R}$ be quadratic functions
    (\cref{ctds:eq:quadratic-function:function}) $f_i(x) = x^\top A_i x + 2 b_i^\top x + d_i$
    with $A_1$ and $A_2$ symmetric, let $\Theta_1, \Theta_2$ be their matrices
    (\cref{ctds:eq:quadratic-function:matrix}), and assume that the constraint $f_2(x) \le 0$ is
    strictly feasible: $f_2(\bar x) < 0$ for some
    $\bar x \in \mathbb{R}^\iota$.  Then the following statements are equivalent:
    \begin{enumerate}
    \item (implication) $f_1(x) \le 0$ for every $x \in \mathbb{R}^\iota$ with $f_2(x) \le 0$,
    \item (certificate) some $\lambda \ge 0$ satisfies $f_1(x) \le \lambda f_2(x)$ for all
      $x \in \mathbb{R}^\iota$,
    \item (matrix inequality) some $\lambda \ge 0$ satisfies
      $\Theta_1 \preceq \lambda \Theta_2$.
    \end{enumerate}

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~9.34. -/)]
theorem sLemma_implication
    {A₁ A₂ : Matrix ι ι ℝ} {b₁ b₂ : ι → ℝ} {d₁ d₂ : ℝ}
    (hA₁ : A₁.IsSymm)
    (hA₂ : A₂.IsSymm)
    (hS : ∃ x, quadFun A₂ b₂ d₂ x < 0) :
    List.TFAE
      [∀ x, quadFun A₂ b₂ d₂ x ≤ 0 → quadFun A₁ b₁ d₁ x ≤ 0,
        ∃ lam ≥ (0 : ℝ), ∀ x, quadFun A₁ b₁ d₁ x ≤ lam * quadFun A₂ b₂ d₂ x,
        ∃ lam ≥ (0 : ℝ), (lam • quadMatrix A₂ b₂ d₂ - quadMatrix A₁ b₁ d₁).PosSemidef] := by
  -- `-f₁` is the quadratic function with data `(-A₁, -b₁, -d₁)`
  have hneg : ∀ x, quadFun (-A₁) (-b₁) (-d₁) x = -quadFun A₁ b₁ d₁ x := by
    intro x
    simp only [quadFun, neg_mulVec, dotProduct_neg, neg_dotProduct]
    ring
  -- certificate ⟹ implication: `f₁(x) ≤ λ f₂(x) ≤ 0`
  tfae_have 2 → 1 := by
    rintro ⟨lam, hlam, h⟩ x hx
    have h₁ := h x
    have h₂ : lam * quadFun A₂ b₂ d₂ x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam hx
    linarith
  -- implication ⟹ certificate: the classic S-Lemma applied to the pair `(-f₁, f₂)`
  tfae_have 1 → 2 := by
    intro h
    have hno : ¬ ∃ x, quadFun (-A₁) (-b₁) (-d₁) x < 0 ∧ quadFun A₂ b₂ d₂ x ≤ 0 := by
      rintro ⟨x, hx₁, hx₂⟩
      rw [hneg] at hx₁
      have h₁ := h x hx₂
      linarith
    obtain ⟨lam, hlam, hcert⟩ :=
      (sLemma_classic (A₁ := -A₁) (b₁ := -b₁) (d₁ := -d₁) hS).1 hno
    refine ⟨lam, hlam, fun x ↦ ?_⟩
    have h₁ := hcert x
    rw [hneg] at h₁
    linarith
  -- certificate ⟺ matrix inequality, for the same scalar `λ`
  tfae_have 2 ↔ 3 :=
    exists_congr fun lam ↦ and_congr_right fun _ ↦ quadFun_le_iff_posSemidef hA₁ hA₂
  tfae_finish

/-- The S-Lemma for quadratic forms, as applied in this chapter: if `zᵀQz < 0` for some `z`,
then `zᵀQz ≤ 0 ⟹ zᵀNz ≤ 0` holds for all `z` if and only if `N ⪯ λQ` for some `λ ≥ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), the text after
Lemma 9.34. -/
@[blueprint "ctds:lemma:S-revised+revised:forms"
  (title := "S-Lemma for quadratic forms")
  (latexEnv := "corollary")
  (statement := /-- Let $N, Q \in \mathbb{R}^{\iota \times \iota}$ be symmetric, and assume that
    $z^\top Q z < 0$ for some $z \in \mathbb{R}^\iota$.  Then $z^\top N z \le 0$ holds for every
    $z$ with $z^\top Q z \le 0$ if and only if $N \preceq \lambda Q$ for some $\lambda \ge 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), the text after
    Lemma~9.34. -/)]
theorem sLemma_forms
    {N Q : Matrix ι ι ℝ}
    (hN : N.IsSymm)
    (hQ : Q.IsSymm)
    (hS : ∃ z, z ⬝ᵥ (Q *ᵥ z) < 0) :
    (∀ z, z ⬝ᵥ (Q *ᵥ z) ≤ 0 → z ⬝ᵥ (N *ᵥ z) ≤ 0) ↔
      ∃ lam ≥ (0 : ℝ), (lam • Q - N).PosSemidef := by
  -- a quadratic form is the quadratic function with `b = 0` and `d = 0`
  have hform : ∀ (X : Matrix ι ι ℝ) (z : ι → ℝ),
      quadFun X (0 : ι → ℝ) 0 z = z ⬝ᵥ (X *ᵥ z) := by
    intro X z
    simp [quadFun]
  -- the form of `-N` is the negative of the form of `N`
  have hneg : ∀ z : ι → ℝ, quadFun (-N) (0 : ι → ℝ) 0 z = -(z ⬝ᵥ (N *ᵥ z)) := by
    intro z
    rw [hform (-N) z, neg_mulVec, dotProduct_neg]
  constructor
  · -- necessity: the classic S-Lemma applied to the pair `(-zᵀNz, zᵀQz)`
    intro himp
    have hS' : ∃ x, quadFun Q (0 : ι → ℝ) 0 x < 0 := by
      obtain ⟨z, hz⟩ := hS
      refine ⟨z, ?_⟩
      rw [hform Q z]
      exact hz
    -- the implication says that no `x` has `-xᵀNx < 0` and `xᵀQx ≤ 0`
    have hno : ¬ ∃ x, quadFun (-N) (0 : ι → ℝ) 0 x < 0 ∧ quadFun Q (0 : ι → ℝ) 0 x ≤ 0 := by
      rintro ⟨x, hx₁, hx₂⟩
      rw [hneg x] at hx₁
      rw [hform Q x] at hx₂
      have h₁ := himp x hx₂
      linarith
    obtain ⟨lam, hlam, hcert⟩ :=
      (sLemma_classic (A₁ := -N) (b₁ := (0 : ι → ℝ)) (d₁ := 0)
        (A₂ := Q) (b₂ := (0 : ι → ℝ)) (d₂ := 0) hS').1 hno
    -- the matrix `λQ - N` is symmetric
    have hherm : (lam • Q - N).IsHermitian := by
      have h : (lam • Q - N)ᵀ = lam • Q - N := (hQ.smul lam).sub hN
      change (lam • Q - N)ᴴ = lam • Q - N
      rw [conjTranspose_eq_transpose_of_trivial, h]
    -- the certificate `-zᵀNz + λ zᵀQz ≥ 0` is the quadratic form of `λQ - N`
    refine ⟨lam, hlam, PosSemidef.of_dotProduct_mulVec_nonneg hherm fun z ↦ ?_⟩
    rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
    have h := hcert z
    rw [hneg z, hform Q z] at h
    linarith
  · -- sufficiency: `zᵀNz ≤ λ zᵀQz ≤ 0`
    rintro ⟨lam, hlam, hpsd⟩ z hz
    have h := hpsd.dotProduct_mulVec_nonneg z
    rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
      smul_eq_mul] at h
    have hle : lam * (z ⬝ᵥ (Q *ᵥ z)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam hz
    linarith

end SLemma

end Lure
