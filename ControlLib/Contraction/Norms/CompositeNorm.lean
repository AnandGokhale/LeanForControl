/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Contraction.Norms.NormDesign.Perron
public import ControlLib.Contraction.Norms.WeightedNorm
public import ControlLib.LinearSystems.Stability.Continuous.HurwitzLogNorm
public import ControlLib.LinearSystems.Stability.Discrete.Schur

/-!
# Composite norms and aggregate majorants

A product `E₁ × ⋯ × E_r` of normed spaces carries the **composite norm**
`‖x‖_comp = ‖(‖x₁‖₁, …, ‖x_r‖_r)‖_agg`, built from the *local norms* `‖·‖_i` and a monotonic
*aggregating norm* `‖·‖_agg` on `ℝʳ`.  On `ℝⁿ = ℝ^{n₁} × ⋯ × ℝ^{n_r}` the induced norm and the log
norm of a block matrix `A = (A_ij)` in the composite norm are bounded by those of two small
`r × r` matrices in the aggregating norm: the aggregate majorant `⌊A⌋`, whose entries are the
norms `‖A_ij‖_{j→i}`, and the aggregate Metzler majorant `⌈A⌉`, which has the local log norms
`μ_i(A_ii)` on its diagonal.

* `VectorNorm.composite N hagg` — the composite norm on `Π i, E i`, for local norms `N i` and a
  monotonic aggregating norm.
* `VectorNorm.stackedComposite N hagg` — the composite norm on the stacked vectors
  `(Σ i, m i) → ℝ`, so that the matrix induced norm and log norm apply to it.
* `Matrix.aggregateMajorant N A`, `Matrix.aggregateMetzlerMajorant N A` — the two majorants of a
  block matrix `A : Matrix (Σ i, m i) (Σ i, m i) ℝ`, with blocks
  `A.submatrix (Sigma.mk i) (Sigma.mk j)`.
* The bounds `max_i ‖A_ii‖_i ≤ ‖A‖_comp ≤ ‖⌊A⌋‖_agg` and `max_i μ_i(A_ii) ≤ μ_comp(A) ≤ μ_agg(⌈A⌉)`,
  each side its own statement; Schur and Hurwitz tests through the majorants; and the
  `ε`-optimal choice of a diagonally weighted aggregating norm.
* `RegularPairing.weightedEuclideanComposite p hη` — the regular pairing `∑ᵢ ηᵢ ⟦xᵢ; yᵢ⟧ᵢ` of the
  weighted ℓ₂ composite norm `(∑ᵢ ηᵢ ‖xᵢ‖ᵢ²)^{1/2}` on a product of normed spaces.
-/

@[expose] public section

open Matrix

/-! ### The composite norm -/

namespace VectorNorm

variable {ι : Type*}

/-- **The composite norm** `‖x‖_comp = ‖(‖x₁‖₁, …, ‖x_r‖_r)‖_agg` on `Π i, E i`, for local norms
`N i` on `E i` and a monotonic aggregating norm on `ℝʳ`; monotonicity makes it a norm.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 7.1(i). -/
@[blueprint "ctds:thm:composite-norm-majorants:i"
  (title := "Composite norm")
  (statement := /-- Let $E_1, \dots, E_r$ be real vector spaces with norms $\|\cdot\|_i$
    (\cref{def:vectorNorm}), the \emph{local norms}, and let $\|\cdot\|_{\mathrm{agg}}$ be a
    monotonic norm on $\mathbb{R}^r$ (\cref{ctds:fact:weighted-norm:monotonic}), the
    \emph{aggregating norm}.  The \emph{composite norm} on $E_1 \times \dots \times E_r$,
    \[ \|x\|_{\mathrm{comp}} =
      \bigl\| (\|x_1\|_1, \dots, \|x_r\|_r) \bigr\|_{\mathrm{agg}}, \]
    is a norm.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~7.1(i). -/)
  (proof := /-- Write $y(x) = (\|x_1\|_1, \dots, \|x_r\|_r) \in \mathbb{R}^r_{\ge 0}$.  Since
    $y(0) = 0$, $\|0\|_{\mathrm{comp}} = 0$; if $\|x\|_{\mathrm{comp}} = 0$ then $y(x) = 0$, so
    every $x_i = 0$.  For $a \in \mathbb{R}$, $y(a x) = |a| \, y(x)$, so
    $\|a x\|_{\mathrm{comp}} = |a| \, \|x\|_{\mathrm{comp}}$; $-x$ is the case $a = -1$.
    Triangle inequality: entrywise $0 \le y(x + z) \le y(x) + y(z)$ by the triangle inequality
    of each local norm, so monotonicity of the aggregating norm and its triangle inequality give
    $\|x + z\|_{\mathrm{comp}} \le \|y(x) + y(z)\|_{\mathrm{agg}} \le
    \|x\|_{\mathrm{comp}} + \|z\|_{\mathrm{comp}}$. -/)]
noncomputable def composite {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (N : ∀ i, VectorNorm ℝ (E i)) {Nagg : VectorNorm ℝ (ι → ℝ)} (hagg : Nagg.IsMonotone) :
    VectorNorm ℝ (Π i, E i) where
  toFun x := Nagg fun i => N i (x i)
  map_zero' := by simp only [Pi.zero_apply, map_zero]; exact map_zero Nagg
  add_le' x y := (hagg _ _ fun i => by
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (apply_nonneg _ _),
        abs_of_nonneg (add_nonneg (apply_nonneg (N i) (x i)) (apply_nonneg (N i) (y i)))]
      exact map_add_le_add (N i) _ _).trans (map_add_le_add Nagg _ _)
  neg' x := by simp only [Pi.neg_apply, map_neg_eq_map]
  smul' a x := by
    simp only [Pi.smul_apply, map_smul_eq_mul]
    rw [show (fun i => ‖a‖ * N i (x i)) = ‖a‖ • fun i => N i (x i) from rfl, map_smul_eq_mul,
      norm_norm]
  eq_zero_of_map_eq_zero' x hx := funext fun i => (map_eq_zero_iff_eq_zero (N i)).1 <|
    congr_fun ((map_eq_zero_iff_eq_zero Nagg).1 hx) i

@[simp] lemma composite_apply {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (N : ∀ i, VectorNorm ℝ (E i)) {Nagg : VectorNorm ℝ (ι → ℝ)} (hagg : Nagg.IsMonotone)
    (x : Π i, E i) :
    composite N hagg x = Nagg fun i => N i (x i) :=
  rfl

/-- **Domination of the composite norm through a matrix**: if the local norms of `u` are entrywise
at most `M` times the local norms of `x`, then `‖u‖_comp ≤ ‖M‖_agg ‖x‖_comp`. -/
@[blueprint "lem:vectorNorm-composite-le-opNorm-mul-composite"
  (title := "Domination of the composite norm through a matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $\|\cdot\|_{\mathrm{comp}}$ be the composite norm on
    $E_1 \times \dots \times E_r$ with local norms $\|\cdot\|_i$ and a monotonic aggregating norm
    $\|\cdot\|_{\mathrm{agg}}$ (\cref{ctds:thm:composite-norm-majorants:i}), and let
    $M \in \mathbb{R}^{r \times r}$.  If $u, x \in E_1 \times \dots \times E_r$ satisfy
    $\|u_i\|_i \le \bigl(M (\|x_1\|_1, \dots, \|x_r\|_r)\bigr)_i$ for every $i$, then
    $\|u\|_{\mathrm{comp}} \le \|M\|_{\mathrm{agg}} \|x\|_{\mathrm{comp}}$, with the induced
    norm $\|M\|_{\mathrm{agg}}$ (\cref{def:vectorNorm-opNorm}). -/)
  (proof := /-- Write $a = (\|u_1\|_1, \dots, \|u_r\|_r)$ and
    $b = M (\|x_1\|_1, \dots, \|x_r\|_r)$.  Entrywise $0 \le a_i \le b_i$, so
    $|a_i| = a_i \le b_i \le |b_i|$, and monotonicity of the aggregating norm
    (\cref{ctds:fact:weighted-norm:monotonic}) gives
    $\|u\|_{\mathrm{comp}} = \|a\|_{\mathrm{agg}} \le \|b\|_{\mathrm{agg}}$.  The bound of the
    induced norm gives
    $\|b\|_{\mathrm{agg}} \le \|M\|_{\mathrm{agg}} \|(\|x_1\|_1, \dots, \|x_r\|_r)\|_{\mathrm{agg}}
    = \|M\|_{\mathrm{agg}} \|x\|_{\mathrm{comp}}$.  No sign condition on $M$ is needed. -/)]
theorem composite_le_opNorm_mul_composite [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (N : ∀ i, VectorNorm ℝ (E i))
    {Nagg : VectorNorm ℝ (ι → ℝ)}
    (hagg : Nagg.IsMonotone)
    {M : Matrix ι ι ℝ}
    {u x : Π i, E i}
    (hux : ∀ i, N i (u i) ≤ (M *ᵥ fun j => N j (x j)) i) :
    composite N hagg u ≤ Nagg.opNorm M * composite N hagg x :=
  calc composite N hagg u ≤ Nagg (M *ᵥ fun j => N j (x j)) := hagg _ _ fun i => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (apply_nonneg _ _)]
        exact (hux i).trans (le_abs_self _)
    _ ≤ Nagg.opNorm M * composite N hagg x := Nagg.le_opNorm M _

variable {m : ι → Type*}

/-- **The composite norm on stacked vectors**: the composite norm of the blocks
`x_i = (x ⟨i, a⟩)_a` of `x : (Σ i, m i) → ℝ`, that is, the composite norm read on `ℝⁿ` through
`ℝⁿ ≅ ℝ^{n₁} × ⋯ × ℝ^{n_r}`.  Matrices over `Σ i, m i` act on it, so the matrix induced norm and
log norm apply. -/
@[blueprint "def:vectorNorm-stackedComposite"
  (title := "The composite norm on stacked vectors")
  (statement := /-- For local norms $\|\cdot\|_i$ on $\mathbb{R}^{n_i}$ and a monotonic
    aggregating norm on $\mathbb{R}^r$, the composite norm
    (\cref{ctds:thm:composite-norm-majorants:i}) read on $\mathbb{R}^n$,
    $n = n_1 + \dots + n_r$, through the identification of $x \in \mathbb{R}^n$ with its blocks
    $(x_1, \dots, x_r)$, $x_i \in \mathbb{R}^{n_i}$ (\cref{def:vectorNorm-comap}). -/)]
noncomputable abbrev stackedComposite (N : ∀ i, VectorNorm ℝ (m i → ℝ))
    {Nagg : VectorNorm ℝ (ι → ℝ)} (hagg : Nagg.IsMonotone) : VectorNorm ℝ ((Σ i, m i) → ℝ) :=
  (composite N hagg).comap (LinearEquiv.piCurry ℝ fun _ _ => ℝ).toLinearMap
    (LinearEquiv.piCurry ℝ fun _ _ => ℝ).injective

lemma stackedComposite_apply (N : ∀ i, VectorNorm ℝ (m i → ℝ)) {Nagg : VectorNorm ℝ (ι → ℝ)}
    (hagg : Nagg.IsMonotone) (x : (Σ i, m i) → ℝ) :
    stackedComposite N hagg x = Nagg fun i => N i fun a => x ⟨i, a⟩ :=
  rfl

end VectorNorm

/-! ### Aggregate majorants -/

namespace Matrix

open VectorNorm

variable {ι : Type*} [DecidableEq ι] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]

/-- **The aggregate majorant** `⌊A⌋` of a block matrix `A`, for local norms `N i`: the `r × r`
matrix of the norms `‖A_ij‖_{j→i}` of the blocks `A_ij = A.submatrix (Sigma.mk i) (Sigma.mk j)`,
induced by the `j`-th and the `i`-th local norm.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (7.1). -/
@[blueprint "ctds:eq:aggregate-Metzler-majorant:aggregate"
  (title := "Aggregate majorant")
  (statement := /-- Let $\|\cdot\|_i$ be norms on $\mathbb{R}^{n_i}$, $i \in \{1, \dots, r\}$, and
    $A \in \mathbb{R}^{n \times n}$, $n = n_1 + \dots + n_r$, a block matrix with blocks
    $A_{ij} \in \mathbb{R}^{n_i \times n_j}$.  The \emph{aggregate majorant}
    $\lfloor A \rfloor \in \mathbb{R}^{r \times r}$ has entries
    $\lfloor A \rfloor_{ij} = \|A_{ij}\|_{j \to i}$, the norm of $A_{ij}$ induced by the $j$-th
    and the $i$-th local norm (\cref{ctds:eq:j-to-i-induced-norm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(7.1). -/)]
noncomputable def aggregateMajorant (N : ∀ i, VectorNorm ℝ (m i → ℝ))
    (A : Matrix (Σ i, m i) (Σ i, m i) ℝ) : Matrix ι ι ℝ :=
  fun i j => opNormFromTo (N j) (N i) (A.submatrix (Sigma.mk i) (Sigma.mk j))

/-- **The aggregate Metzler majorant** `⌈A⌉` of a block matrix `A`, for local norms `N i`: the
local log norms `μ_i(A_ii)` on the diagonal and the norms `‖A_ij‖_{j→i}` off it.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (7.2). -/
@[blueprint "ctds:eq:aggregate-Metzler-majorant"
  (title := "Aggregate Metzler majorant")
  (statement := /-- With local norms $\|\cdot\|_i$ on $\mathbb{R}^{n_i}$ and a block matrix
    $A \in \mathbb{R}^{n \times n}$ as in \cref{ctds:eq:aggregate-Metzler-majorant:aggregate},
    the \emph{aggregate Metzler majorant} $\lceil A \rceil \in \mathbb{R}^{r \times r}$ has
    entries $\lceil A \rceil_{ii} = \mu_i(A_{ii})$, the log norm of $A_{ii}$ in the $i$-th local
    norm (\cref{def:vectorNorm-logNorm}), and $\lceil A \rceil_{ij} = \|A_{ij}\|_{j \to i}$ for
    $j \ne i$ (\cref{ctds:eq:j-to-i-induced-norm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(7.2). -/)]
noncomputable def aggregateMetzlerMajorant (N : ∀ i, VectorNorm ℝ (m i → ℝ))
    (A : Matrix (Σ i, m i) (Σ i, m i) ℝ) : Matrix ι ι ℝ :=
  fun i j => if i = j then (N i).logNorm (A.submatrix (Sigma.mk i) (Sigma.mk i))
    else opNormFromTo (N j) (N i) (A.submatrix (Sigma.mk i) (Sigma.mk j))

omit [DecidableEq ι] in
/-- **The aggregate majorant is nonnegative.**

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 7.2.2. -/
@[blueprint "ctds:eq:aggregate-Metzler-majorant:nonnegative"
  (title := "The aggregate majorant is nonnegative")
  (statement := /-- The aggregate majorant
    (\cref{ctds:eq:aggregate-Metzler-majorant:aggregate}) is nonnegative
    (\cref{def:isNonnegative}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~7.2.2. -/)
  (proof := /-- Each entry is an operator norm. -/)]
theorem isNonnegative_aggregateMajorant (N : ∀ i, VectorNorm ℝ (m i → ℝ))
    (A : Matrix (Σ i, m i) (Σ i, m i) ℝ) :
    (aggregateMajorant N A).IsNonnegative :=
  fun _ _ => opNormFromTo_nonneg _ _ _

/-- **The aggregate Metzler majorant is Metzler.**

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 7.2.2. -/
@[blueprint "ctds:eq:aggregate-Metzler-majorant:metzler"
  (title := "The aggregate Metzler majorant is Metzler")
  (statement := /-- The aggregate Metzler majorant (\cref{ctds:eq:aggregate-Metzler-majorant})
    is Metzler (\cref{def:isMetzler}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~7.2.2. -/)
  (proof := /-- Each off-diagonal entry is an operator norm. -/)]
theorem isMetzler_aggregateMetzlerMajorant (N : ∀ i, VectorNorm ℝ (m i → ℝ))
    (A : Matrix (Σ i, m i) (Σ i, m i) ℝ) :
    (aggregateMetzlerMajorant N A).IsMetzler := by
  intro i j hij
  simp only [aggregateMetzlerMajorant, hij, ↓reduceIte]
  exact opNormFromTo_nonneg _ _ _

omit [DecidableEq ι] in
/-- **Scalar blocks: the aggregate majorant is the entrywise absolute value.**  With blocks of
size one and the local norms `|·|`, `⌊A⌋ = |A|`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 7.2.2. -/
@[blueprint "ctds:eq:aggregate-Metzler-majorant:scalar-abs"
  (title := "Scalar blocks: the aggregate majorant is the absolute value")
  (statement := /-- If $r = n$, every $n_i = 1$ and every local norm is $|\cdot|$, then the
    aggregate majorant (\cref{ctds:eq:aggregate-Metzler-majorant:aggregate}) of
    $A \in \mathbb{R}^{n \times n}$ is the matrix $(|a_{ij}|)$ of the absolute values of its
    entries.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~7.2.2. -/)
  (proof := /-- The norm of the $1 \times 1$ matrix $(a_{ij})$ induced by $|\cdot|$ and
    $|\cdot|$ is $\sup_{|y| = 1} |a_{ij} y| = |a_{ij}|$. -/)]
theorem aggregateMajorant_eq_map_abs {N : ι → VectorNorm ℝ (Fin 1 → ℝ)}
    (hN : ∀ i y, N i y = |y 0|)
    (A : Matrix (Σ _ : ι, Fin 1) (Σ _ : ι, Fin 1) ℝ) :
    aggregateMajorant N A = (A.submatrix (fun i => ⟨i, 0⟩) fun j => ⟨j, 0⟩).map abs := by
  ext i j
  exact opNormFromTo_eq_abs (hN j) (hN i) _

/-- **Scalar blocks: the aggregate Metzler majorant is the Metzler majorant.**  With blocks of
size one and the local norms `|·|`, `⌈A⌉ = |A|_M`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 7.2.2. -/
@[blueprint "ctds:eq:aggregate-Metzler-majorant:scalar-metzler"
  (title := "Scalar blocks: the aggregate Metzler majorant is the Metzler majorant")
  (statement := /-- If $r = n$, every $n_i = 1$ and every local norm is $|\cdot|$, then the
    aggregate Metzler majorant (\cref{ctds:eq:aggregate-Metzler-majorant}) of
    $A \in \mathbb{R}^{n \times n}$ is its Metzler majorant $|A|_{\mathrm{M}}$
    (\cref{def:metzlerMajorant}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~7.2.2. -/)
  (proof := /-- Off the diagonal the entries are $|a_{ij}|$, as in
    \cref{ctds:eq:aggregate-Metzler-majorant:scalar-abs}.  On the diagonal, the log norm of the
    $1 \times 1$ matrix $(a_{ii})$ in $|\cdot|$ is
    $\lim_{h \to 0^+} (|1 + h a_{ii}| - 1) / h = a_{ii}$, since $1 + h a_{ii} > 0$ for small
    $h$. -/)]
theorem aggregateMetzlerMajorant_eq_metzlerMajorant {N : ι → VectorNorm ℝ (Fin 1 → ℝ)}
    (hN : ∀ i y, N i y = |y 0|)
    (A : Matrix (Σ _ : ι, Fin 1) (Σ _ : ι, Fin 1) ℝ) :
    aggregateMetzlerMajorant N A =
      metzlerMajorant (A.submatrix (fun i => ⟨i, 0⟩) fun j => ⟨j, 0⟩) := by
  ext i j
  simp only [aggregateMetzlerMajorant, metzlerMajorant]
  split_ifs with hij
  · subst hij
    -- the log norm of the `1 × 1` block `(a)` is the right derivative of `h ↦ |1 + h a|` at `0`,
    -- which is `1 + h a` for small `h`
    set a := A ⟨i, 0⟩ ⟨i, 0⟩
    have hopNorm : ∀ h : ℝ,
        (N i).opNorm (1 + h • A.submatrix (Sigma.mk i) (Sigma.mk i)) = |1 + h * a| := fun h => by
      rw [VectorNorm.opNorm, opNormFromTo_eq_abs (hN i) (hN i)]
      simp [a]
    have hpos : ∀ᶠ h in nhds (0 : ℝ), 0 < 1 + h * a :=
      continuousAt_const.eventually_lt (by fun_prop) (by simp)
    rw [logNorm_eq_derivWithin]
    refine HasDerivWithinAt.derivWithin ?_ (uniqueDiffWithinAt_Ioi 0)
    refine HasDerivWithinAt.congr_of_eventuallyEq (f := fun h : ℝ => 1 + h * a) ?_ ?_ (by simp)
    · simpa using (((hasDerivAt_id (0 : ℝ)).mul_const a).const_add 1).hasDerivWithinAt
    · filter_upwards [nhdsWithin_le_nhds hpos] with h hh
      rw [hopNorm, abs_of_pos hh]
  · exact opNormFromTo_eq_abs (hN j) (hN i) _

/-! ### Bounds on composite induced norms and log norms -/

variable [Fintype ι]

omit [DecidableEq ι] [∀ i, DecidableEq (m i)] in
/-- The `i`-th block of `A x` is `∑ⱼ A_ij x_j`. -/
private lemma block_mulVec (A : Matrix (Σ i, m i) (Σ i, m i) ℝ) (x : (Σ i, m i) → ℝ) (i : ι) :
    (fun a => (A *ᵥ x) ⟨i, a⟩) =
      ∑ j, A.submatrix (Sigma.mk i) (Sigma.mk j) *ᵥ fun b => x ⟨j, b⟩ := by
  funext a
  simp only [mulVec, dotProduct, Finset.sum_apply, submatrix_apply, Fintype.sum_sigma]

omit [∀ i, Fintype (m i)] [Fintype ι] in
/-- The `i`-th diagonal block of `I + h A` is `I + h A_ii`. -/
private lemma submatrix_one_add_smul (A : Matrix (Σ i, m i) (Σ i, m i) ℝ) (h : ℝ) (i : ι) :
    (1 + h • A).submatrix (Sigma.mk i) (Sigma.mk i) =
      1 + h • A.submatrix (Sigma.mk i) (Sigma.mk i) := by
  rw [show (1 + h • A).submatrix (Sigma.mk i) (Sigma.mk i) =
      (1 : Matrix _ _ ℝ).submatrix (Sigma.mk i) (Sigma.mk i) +
        h • A.submatrix (Sigma.mk i) (Sigma.mk i) from rfl,
    submatrix_one _ sigma_mk_injective]

/-- **Lower bound on the composite induced norm**: `‖A_ii‖_i ≤ ‖A‖_comp` for every block `i`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 7.1(ii),
equation (7.4a). -/
@[blueprint "ctds:eq:bound:Strom-Dahlquist:a:lower"
  (title := "Composite induced norm: lower bound")
  (latexEnv := "theorem")
  (statement := /-- Let $\|\cdot\|_i$ be local norms on $\mathbb{R}^{n_i}$,
    $\|\cdot\|_{\mathrm{agg}}$ a monotonic aggregating norm on $\mathbb{R}^r$,
    $\|\cdot\|_{\mathrm{comp}}$ the composite norm on $\mathbb{R}^n$
    (\cref{def:vectorNorm-stackedComposite}) and $A \in \mathbb{R}^{n \times n}$
    with blocks $A_{ij}$.  Then, for each $i$, the induced norms
    (\cref{def:vectorNorm-opNorm}) satisfy $\|A_{ii}\|_i \le \|A\|_{\mathrm{comp}}$; that is,
    $\max_i \|A_{ii}\|_i \le \|A\|_{\mathrm{comp}}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~7.1(ii), equation~(7.4a). -/)
  (proof := /-- Let $e_i$ be the $i$-th standard basis vector of $\mathbb{R}^r$.  Take $x$ with
    only its $i$-th block $x_i$ nonzero.  The vector of local norms of $x$ is
    $\|x_i\|_i e_i$, so $\|x\|_{\mathrm{comp}} = \|e_i\|_{\mathrm{agg}} \|x_i\|_i$.  The $i$-th
    block of $A x$ is $A_{ii} x_i$, so the vector of local norms of $A x$ dominates
    $\|A_{ii} x_i\|_i e_i$ entrywise, and by monotonicity
    $\|A x\|_{\mathrm{comp}} \ge \|e_i\|_{\mathrm{agg}} \|A_{ii} x_i\|_i$.  Hence
    $\|e_i\|_{\mathrm{agg}} \|A_{ii} x_i\|_i \le
    \|A\|_{\mathrm{comp}} \|e_i\|_{\mathrm{agg}} \|x_i\|_i$; divide by
    $\|e_i\|_{\mathrm{agg}} > 0$ and maximize over $\|x_i\|_i = 1$. -/)]
theorem opNorm_submatrix_le_opNorm_stackedComposite (N : ∀ i, VectorNorm ℝ (m i → ℝ))
    {Nagg : VectorNorm ℝ (ι → ℝ)}
    (hagg : Nagg.IsMonotone)
    (A : Matrix (Σ i, m i) (Σ i, m i) ℝ)
    (i : ι) :
    (N i).opNorm (A.submatrix (Sigma.mk i) (Sigma.mk i)) ≤ (stackedComposite N hagg).opNorm A := by
  set S := stackedComposite N hagg
  set e := Nagg (Pi.single i 1)
  have he : 0 < e := map_pos_of_ne_zero Nagg (by simp)
  -- the aggregating norm of `c eᵢ` is `|c| ‖eᵢ‖_agg`
  have hsingle : ∀ c : ℝ, Nagg (Pi.single i c) = |c| * e := fun c => by
    rw [← Real.norm_eq_abs, ← map_smul_eq_mul, ← Pi.single_smul, smul_eq_mul, mul_one]
  refine (N i).opNorm_le_bound _ (opNorm_nonneg _ _) fun y => ?_
  -- `x` has `y` as its `i`-th block and zero blocks elsewhere
  set x : (Σ k, m k) → ℝ := fun p => (Pi.single i y : ∀ k, m k → ℝ) p.1 p.2
  have hx : S x = N i y * e := by
    rw [← abs_of_nonneg (apply_nonneg (N i) y), ← hsingle]
    change Nagg (fun k => N k ((Pi.single i y : ∀ k, m k → ℝ) k)) = _
    congr 1
    funext k
    rcases eq_or_ne k i with rfl | hk
    · simp
    · simp [hk]
  have hAx : (fun a => (A *ᵥ x) ⟨i, a⟩) = A.submatrix (Sigma.mk i) (Sigma.mk i) *ᵥ y := by
    rw [block_mulVec]
    refine (Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)).trans ?_
    · change _ *ᵥ (Pi.single i y : ∀ k, m k → ℝ) j = 0
      rw [Pi.single_eq_of_ne hj, mulVec_zero]
    · change _ *ᵥ (Pi.single i y : ∀ k, m k → ℝ) i = _
      rw [Pi.single_eq_same]
  refine le_of_mul_le_mul_right ?_ he
  calc N i (A.submatrix (Sigma.mk i) (Sigma.mk i) *ᵥ y) * e
      = Nagg (Pi.single i (N i (A.submatrix (Sigma.mk i) (Sigma.mk i) *ᵥ y))) := by
        rw [hsingle, abs_of_nonneg (apply_nonneg _ _)]
    _ ≤ S (A *ᵥ x) := hagg _ _ fun k => by
        rcases eq_or_ne k i with rfl | hk
        · rw [Pi.single_eq_same, ← hAx]
          rfl
        · rw [Pi.single_eq_of_ne hk, norm_zero]
          exact norm_nonneg _
    _ ≤ S.opNorm A * S x := S.le_opNorm A x
    _ = S.opNorm A * N i y * e := by rw [hx, mul_assoc]

/-- **Upper bound on the composite induced norm by the aggregate majorant**:
`‖A‖_comp ≤ ‖⌊A⌋‖_agg`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 7.1(ii),
equation (7.4a). -/
@[blueprint "ctds:eq:bound:Strom-Dahlquist:a:upper"
  (title := "Composite induced norm: upper bound by the aggregate majorant")
  (latexEnv := "theorem")
  (statement := /-- With local norms, a monotonic aggregating norm $\|\cdot\|_{\mathrm{agg}}$ and
    the composite norm $\|\cdot\|_{\mathrm{comp}}$ on $\mathbb{R}^n$
    (\cref{def:vectorNorm-stackedComposite}), every $A \in \mathbb{R}^{n \times n}$ satisfies
    $\|A\|_{\mathrm{comp}} \le \|\lfloor A \rfloor\|_{\mathrm{agg}}$, where
    $\lfloor A \rfloor$ is the aggregate majorant
    (\cref{ctds:eq:aggregate-Metzler-majorant:aggregate}) and both sides are induced norms
    (\cref{def:vectorNorm-opNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~7.1(ii), equation~(7.4a). -/)
  (proof := /-- For $x \in \mathbb{R}^n$ let $y(x) = (\|x_1\|_1, \dots, \|x_r\|_r)$, so that
    $\|x\|_{\mathrm{comp}} = \|y(x)\|_{\mathrm{agg}}$.  The $i$-th block of $A x$ is
    $\sum_j A_{ij} x_j$, so the triangle inequality and
    $\|A_{ij} x_j\|_i \le \|A_{ij}\|_{j \to i} \|x_j\|_j$ (\cref{lem:vectorNorm-le-opNormFromTo})
    give $y(A x) \le \lfloor A \rfloor \, y(x)$ entrywise.  Hence
    $\|A x\|_{\mathrm{comp}} \le \|\lfloor A \rfloor\|_{\mathrm{agg}} \|x\|_{\mathrm{comp}}$
    (\cref{lem:vectorNorm-composite-le-opNorm-mul-composite}) for every $x$, and
    $\|\lfloor A \rfloor\|_{\mathrm{agg}} \ge 0$ is a bound for the induced norm
    $\|A\|_{\mathrm{comp}}$. -/)]
theorem opNorm_stackedComposite_le_opNorm_aggregateMajorant (N : ∀ i, VectorNorm ℝ (m i → ℝ))
    {Nagg : VectorNorm ℝ (ι → ℝ)}
    (hagg : Nagg.IsMonotone)
    (A : Matrix (Σ i, m i) (Σ i, m i) ℝ) :
    (stackedComposite N hagg).opNorm A ≤ Nagg.opNorm (aggregateMajorant N A) := by
  refine opNorm_le_bound _ A (opNorm_nonneg _ _) fun x => ?_
  -- the vector of local norms of `A x` is at most `⌊A⌋` times that of `x`
  refine composite_le_opNorm_mul_composite (u := fun k a => (A *ᵥ x) ⟨k, a⟩)
    (x := fun k a => x ⟨k, a⟩) N hagg fun i => ?_
  rw [block_mulVec]
  calc N i (∑ j, A.submatrix (Sigma.mk i) (Sigma.mk j) *ᵥ fun b => x ⟨j, b⟩)
      ≤ ∑ j, N i (A.submatrix (Sigma.mk i) (Sigma.mk j) *ᵥ fun b => x ⟨j, b⟩) :=
        Finset.map_sum_le_sum _ _ _
    _ ≤ ∑ j, aggregateMajorant N A i j * N j fun b => x ⟨j, b⟩ :=
        Finset.sum_le_sum fun j _ => le_opNormFromTo _ _ _ _

/-- **Lower bound on the composite log norm**: `μ_i(A_ii) ≤ μ_comp(A)` for every nonempty
block `i`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 7.1(ii),
equation (7.4b). -/
@[blueprint "ctds:eq:bound:Strom-Dahlquist:b:lower"
  (title := "Composite log norm: lower bound")
  (latexEnv := "theorem")
  (statement := /-- With local norms, a monotonic aggregating norm and the composite norm on
    $\mathbb{R}^n$ (\cref{def:vectorNorm-stackedComposite}), every
    $A \in \mathbb{R}^{n \times n}$ and every $i$ with $n_i \ge 1$, the log norms
    (\cref{def:vectorNorm-logNorm}) satisfy $\mu_i(A_{ii}) \le \mu_{\mathrm{comp}}(A)$.  When
    every block is nonempty ($n_i \ge 1$ for all $i$), this is
    $\max_i \mu_i(A_{ii}) \le \mu_{\mathrm{comp}}(A)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~7.1(ii), equation~(7.4b). -/)
  (proof := /-- For every $h$, the $i$-th diagonal block of $I_n + h A$ is $I_{n_i} + h A_{ii}$, so
    \cref{ctds:eq:bound:Strom-Dahlquist:a:lower} applied to $I_n + h A$ gives
    $\|I_{n_i} + h A_{ii}\|_i \le \|I_n + h A\|_{\mathrm{comp}}$.  Since $n_i \ge 1$, the
    comparison of log norms (\cref{lem:logNorm-le-logNorm-of-eventually-opNorm-le}) gives
    $\mu_i(A_{ii}) \le \mu_{\mathrm{comp}}(A)$. -/)]
theorem logNorm_submatrix_le_logNorm_stackedComposite (N : ∀ i, VectorNorm ℝ (m i → ℝ))
    {Nagg : VectorNorm ℝ (ι → ℝ)}
    (hagg : Nagg.IsMonotone)
    (A : Matrix (Σ i, m i) (Σ i, m i) ℝ)
    (i : ι) [Nonempty (m i)] :
    (N i).logNorm (A.submatrix (Sigma.mk i) (Sigma.mk i)) ≤
      (stackedComposite N hagg).logNorm A := by
  refine logNorm_le_logNorm_of_eventually_opNorm_le (Filter.Eventually.of_forall fun h => ?_)
  have := opNorm_submatrix_le_opNorm_stackedComposite N hagg (1 + h • A) i
  rwa [submatrix_one_add_smul] at this

/-- **Upper bound on the composite log norm by the aggregate Metzler majorant**:
`μ_comp(A) ≤ μ_agg(⌈A⌉)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 7.1(ii),
equation (7.4b). -/
@[blueprint "ctds:eq:bound:Strom-Dahlquist:b:upper"
  (title := "Composite log norm: upper bound by the aggregate Metzler majorant")
  (latexEnv := "theorem")
  (statement := /-- With local norms, a monotonic aggregating norm $\|\cdot\|_{\mathrm{agg}}$ and
    the composite norm on $\mathbb{R}^n$ (\cref{def:vectorNorm-stackedComposite}), every
    $A \in \mathbb{R}^{n \times n}$ satisfies
    $\mu_{\mathrm{comp}}(A) \le \mu_{\mathrm{agg}}(\lceil A \rceil)$, where $\lceil A \rceil$ is
    the aggregate Metzler majorant (\cref{ctds:eq:aggregate-Metzler-majorant}) and both sides
    are log norms (\cref{def:vectorNorm-logNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~7.1(ii), equation~(7.4b). -/)
  (proof := /-- If $n = 0$, both sides are $0$: $\mu_{\mathrm{comp}}(A) = 0$ on
    $\mathbb{R}^0$, and every block is empty, so every local log norm and every
    $\|A_{ij}\|_{j \to i}$ is $0$, that is $\lceil A \rceil = 0$, and
    $\mu_{\mathrm{agg}}(0) = 0$.  Let $n \ge 1$, so $r \ge 1$ and
    $\|I_n\|_{\mathrm{comp}} = \|I_r\|_{\mathrm{agg}} = 1$.  Write
    $\mu_i = \mu_i(A_{ii})$, $\psi_i(h) = \|I_{n_i} + h A_{ii}\|_i - \|I_{n_i}\|_i - h \mu_i$
    and $D(h) = \sum_i |\psi_i(h)|$.  Each local log norm is the right derivative of
    $h \mapsto \|I_{n_i} + h A_{ii}\|_i$ at $0$ (\cref{def:vectorNorm-logNorm}), so
    $\psi_i(h) / h \to 0$ and $D(h) / h \to 0$ as $h \to 0^+$.  Fix $h \ge 0$.  The blocks of
    $I_n + h A$ are $I_{n_i} + h A_{ii}$ on the diagonal and $h A_{ij}$ off it, and
    $\|I_{n_i}\|_i \le 1$, so the aggregate majorant of $I_n + h A$ satisfies entrywise
    $0 \le \lfloor I_n + h A \rfloor \le M_h = I_r + h \lceil A \rceil + D(h) I_r$: on the
    diagonal $\|I_{n_i} + h A_{ii}\|_i \le 1 + h \mu_i + |\psi_i(h)|$, off it
    $\|h A_{ij}\|_{j \to i} \le h \|A_{ij}\|_{j \to i}$.  By
    \cref{ctds:eq:bound:Strom-Dahlquist:a:upper} and the monotonicity of the induced norm in a
    monotonic norm (\cref{ctds:eq:monotonicity-induced:add}),
    $\|I_n + h A\|_{\mathrm{comp}} \le \|\lfloor I_n + h A \rfloor\|_{\mathrm{agg}} \le
    \|M_h\|_{\mathrm{agg}} \le \|I_r + h \lceil A \rceil\|_{\mathrm{agg}} + D(h)$
    by the triangle inequality of the induced norm.  Subtract $1$, divide by $h > 0$ and let
    $h \to 0^+$: the left side tends to $\mu_{\mathrm{comp}}(A)$, the right side to
    $\mu_{\mathrm{agg}}(\lceil A \rceil)$. -/)]
theorem logNorm_stackedComposite_le_logNorm_aggregateMetzlerMajorant
    (N : ∀ i, VectorNorm ℝ (m i → ℝ))
    {Nagg : VectorNorm ℝ (ι → ℝ)}
    (hagg : Nagg.IsMonotone)
    (A : Matrix (Σ i, m i) (Σ i, m i) ℝ) :
    (stackedComposite N hagg).logNorm A ≤ Nagg.logNorm (aggregateMetzlerMajorant N A) := by
  set S := stackedComposite N hagg
  set M := aggregateMetzlerMajorant N A
  rcases isEmpty_or_nonempty (Σ i, m i) with hn | hn
  · -- `n = 0`: every block is empty, so `⌈A⌉ = 0`
    have hM : M = 0 := by
      ext i j
      have : IsEmpty (m j) := ⟨fun b => hn.false ⟨j, b⟩⟩
      simp only [M, aggregateMetzlerMajorant]
      split_ifs with hij
      · subst hij
        exact logNorm_of_isEmpty _ _
      · exact le_antisymm (opNormFromTo_le_bound _ _ _ le_rfl fun y => by
          simp [Subsingleton.elim y 0]) (opNormFromTo_nonneg _ _ _)
    rw [logNorm_of_isEmpty, hM, VectorNorm.logNorm, map_zero, _root_.logNorm_zero]
  have : Nonempty ι := ⟨(Classical.arbitrary (Σ i, m i)).1⟩
  -- the local log norms `μᵢ = μ_i(A_ii)`, the remainders
  -- `ψᵢ(h) = ‖I + h A_ii‖_i - ‖I‖_i - h μᵢ = o(h)` and their total size `D(h) = ∑ᵢ |ψᵢ(h)|`
  set μ : ι → ℝ := fun i => (N i).logNorm (A.submatrix (Sigma.mk i) (Sigma.mk i))
  set ψ : ι → ℝ → ℝ := fun i h =>
    (N i).opNorm (1 + h • A.submatrix (Sigma.mk i) (Sigma.mk i)) - (N i).opNorm 1 - h * μ i
  set D : ℝ → ℝ := fun h => ∑ i, |ψ i h|
  -- `‖I + h A‖_comp ≤ ‖I + h ⌈A⌉‖_agg + D(h)` for `h ≥ 0`
  have hbound : ∀ h, 0 ≤ h → S.opNorm (1 + h • A) ≤ Nagg.opNorm (1 + h • M) + D h := by
    intro h hh
    have hD : 0 ≤ D h := Finset.sum_nonneg fun i _ => abs_nonneg _
    -- entrywise `0 ≤ ⌊I + h A⌋ ≤ I + h ⌈A⌉ + D(h) I`
    have hle : ∀ i j, aggregateMajorant N (1 + h • A) i j ≤ (1 + h • M + D h • 1) i j := by
      intro i j
      rcases eq_or_ne i j with rfl | hij
      · have hdiag : aggregateMajorant N (1 + h • A) i i =
            (N i).opNorm (1 + h • A.submatrix (Sigma.mk i) (Sigma.mk i)) := by
          rw [aggregateMajorant, submatrix_one_add_smul]
          rfl
        simp only [Matrix.add_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, M,
          aggregateMetzlerMajorant, ↓reduceIte, hdiag]
        -- `‖I + h A_ii‖_i = ‖I‖_i + h μᵢ + ψᵢ(h) ≤ 1 + h μᵢ + D(h)`
        calc (N i).opNorm (1 + h • A.submatrix (Sigma.mk i) (Sigma.mk i))
            = (N i).opNorm 1 + h * μ i + ψ i h := by simp only [ψ]; ring
          _ ≤ 1 + h * μ i + D h := by
              have h1 : (N i).opNorm 1 ≤ 1 := by
                rw [opNorm_def, map_one]
                exact ContinuousLinearMap.norm_id_le
              have hψ : |ψ i h| ≤ D h :=
                Finset.single_le_sum (fun k _ => abs_nonneg (ψ k h)) (Finset.mem_univ i)
              linarith [le_abs_self (ψ i h)]
      · -- `‖h A_ij‖_{j→i} ≤ h ‖A_ij‖_{j→i}`
        have hoff : (1 + h • A).submatrix (Sigma.mk i) (Sigma.mk j) =
            h • A.submatrix (Sigma.mk i) (Sigma.mk j) := by
          ext a b
          simp [hij]
        simp only [aggregateMajorant, hoff, Matrix.add_apply, Matrix.smul_apply, one_apply_ne hij,
          smul_eq_mul, mul_zero, zero_add, add_zero, M, aggregateMetzlerMajorant, hij, ↓reduceIte]
        exact opNormFromTo_le_bound _ _ _ (mul_nonneg hh (opNormFromTo_nonneg _ _ _)) fun y => by
          rw [smul_mulVec, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hh, mul_assoc]
          exact mul_le_mul_of_nonneg_left (le_opNormFromTo _ _ _ _) hh
    calc S.opNorm (1 + h • A) ≤ Nagg.opNorm (aggregateMajorant N (1 + h • A)) :=
          opNorm_stackedComposite_le_opNorm_aggregateMajorant N hagg _
      _ ≤ Nagg.opNorm (1 + h • M + D h • 1) := by
          have := opNorm_map_abs_le_opNorm_add hagg (aggregateMajorant N (1 + h • A))
            (B := 1 + h • M + D h • 1 - aggregateMajorant N (1 + h • A))
            fun i j => sub_nonneg.2 (hle i j)
          rwa [(isNonnegative_aggregateMajorant N _).map_abs_eq_self, add_sub_cancel] at this
      _ ≤ Nagg.opNorm (1 + h • M) + Nagg.opNorm (D h • 1) := opNorm_add_le _ _ _
      _ = Nagg.opNorm (1 + h • M) + D h := by
          rw [opNorm_smul, opNorm_one, Real.norm_eq_abs, abs_of_nonneg hD, mul_one]
  -- `D(h) / h → 0`, as each `μᵢ` is the right derivative of `h ↦ ‖I + h A_ii‖_i` at `0`
  have hD : Filter.Tendsto (fun h => h⁻¹ * D h) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hslope : Filter.Tendsto (fun h => ∑ i, |h⁻¹ * ((N i).opNorm
        (1 + h • A.submatrix (Sigma.mk i) (Sigma.mk i)) - (N i).opNorm 1) - μ i|)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa [μ] using tendsto_finsetSum Finset.univ fun i _ =>
        (((hasDerivWithinAt_Ioi_iff_Ici.1 (hasDerivWithinAt_opNorm_one_add_smul (N i)
          (A.submatrix (Sigma.mk i) (Sigma.mk i)))).tendsto_slope_zero_right).sub_const (μ i)).abs
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← abs_of_pos (inv_pos.2 hh), ← abs_mul, abs_of_pos (inv_pos.2 hh)]
    congr 1
    simp only [ψ]
    field_simp
  -- divide `hbound` by `h` and let `h → 0⁺`: the slopes tend to the log norms
  have hS := (hasDerivWithinAt_Ioi_iff_Ici.1
    (hasDerivWithinAt_opNorm_one_add_smul S A)).tendsto_slope_zero_right
  have hM := (hasDerivWithinAt_Ioi_iff_Ici.1
    (hasDerivWithinAt_opNorm_one_add_smul Nagg M)).tendsto_slope_zero_right
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul, opNorm_one] at hS hM
  refine le_of_tendsto_of_tendsto hS (by simpa using hM.add hD) ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith [hbound h hh.le]) (inv_pos.2 hh).le

/-- **Schur stability through the aggregate majorant**: if `‖⌊A⌋‖_agg < 1` in a monotonic
aggregating norm, then `A` is Schur.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 7.1. -/
@[blueprint "ctds:thm:composite-norm-majorants:schur"
  (title := "Schur stability through the aggregate majorant")
  (statement := /-- With local norms and a monotonic aggregating norm
    $\|\cdot\|_{\mathrm{agg}}$, if the aggregate majorant
    (\cref{ctds:eq:aggregate-Metzler-majorant:aggregate}) of $A \in \mathbb{R}^{n \times n}$
    satisfies $\|\lfloor A \rfloor\|_{\mathrm{agg}} < 1$, then $A$ is Schur.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~7.1. -/)
  (proof := /-- By \cref{ctds:eq:bound:Strom-Dahlquist:a:upper},
    $\|A\|_{\mathrm{comp}} < 1$, and $\rho(A) \le \|A\|_{\mathrm{comp}}$
    (\cref{ctds:eq:rho-norm}). -/)]
theorem isSchur_of_opNorm_aggregateMajorant_lt_one (N : ∀ i, VectorNorm ℝ (m i → ℝ))
    {Nagg : VectorNorm ℝ (ι → ℝ)}
    (hagg : Nagg.IsMonotone)
    {A : Matrix (Σ i, m i) (Σ i, m i) ℝ}
    (hA : Nagg.opNorm (aggregateMajorant N A) < 1) :
    LinearSystems.IsSchur A :=
  isSchur_of_opNorm_lt_one _
    ((opNorm_stackedComposite_le_opNorm_aggregateMajorant N hagg A).trans_lt hA)

/-- **Hurwitz stability through the aggregate Metzler majorant**: if `μ_agg(⌈A⌉) < 0` in a
monotonic aggregating norm, then `A` is Hurwitz.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 7.1. -/
@[blueprint "ctds:thm:composite-norm-majorants:hurwitz"
  (title := "Hurwitz stability through the aggregate Metzler majorant")
  (statement := /-- With local norms and a monotonic aggregating norm
    $\|\cdot\|_{\mathrm{agg}}$, if the aggregate Metzler majorant
    (\cref{ctds:eq:aggregate-Metzler-majorant}) of $A \in \mathbb{R}^{n \times n}$ satisfies
    $\mu_{\mathrm{agg}}(\lceil A \rceil) < 0$, then $A$ is Hurwitz.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~7.1. -/)
  (proof := /-- By \cref{ctds:eq:bound:Strom-Dahlquist:b:upper},
    $\mu_{\mathrm{comp}}(A) < 0$, and $\alpha(A) \le \mu_{\mathrm{comp}}(A)$
    (\cref{ctds:eq:lognorm:abscissa-bounds:upper}). -/)]
theorem isHurwitz_of_logNorm_aggregateMetzlerMajorant_neg (N : ∀ i, VectorNorm ℝ (m i → ℝ))
    {Nagg : VectorNorm ℝ (ι → ℝ)}
    (hagg : Nagg.IsMonotone)
    {A : Matrix (Σ i, m i) (Σ i, m i) ℝ}
    (hA : Nagg.logNorm (aggregateMetzlerMajorant N A) < 0) :
    LinearSystems.IsHurwitz A :=
  isHurwitz_of_logNorm_neg _
    ((logNorm_stackedComposite_le_logNorm_aggregateMetzlerMajorant N hagg A).trans_lt hA)

/-! ### Efficient aggregating norms -/

open Filter Topology

/-- **An `ε`-optimal aggregating norm for the aggregate majorant**: with the diagonally weighted
ℓᵖ norm `‖·‖_{p,[η]}` with Perron-eigenvector weights for `⌊A⌋` as aggregating norm, for all
small `δ > 0`, `‖A‖_comp ≤ ρ(⌊A⌋) + ε`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 7.2(i). -/
@[blueprint "ctds:cor:composite-norm-majorants-efficiency:i:norm"
  (title := "Composite induced norm with an $\\varepsilon$-optimal aggregating norm")
  (statement := /-- Let $\|\cdot\|_i$ be local norms on $\mathbb{R}^{n_i}$,
    $A \in \mathbb{R}^{n \times n}$ with aggregate majorant $\lfloor A \rfloor$
    (\cref{ctds:eq:aggregate-Metzler-majorant:aggregate}), $p, q \in [1, \infty]$ with
    $1/p + 1/q = 1$, and $\varepsilon > 0$.  For every sufficiently small $\delta > 0$ and all
    $v, w \in \mathbb{R}^r_{>0}$ that are right and left eigenvectors of
    $\lfloor A \rfloor + \delta \mathbb{1}_r \mathbb{1}_r^\top$ for its spectral radius, the
    composite norm $\|\cdot\|_{\mathrm{comp}}$ (\cref{def:vectorNorm-stackedComposite}) with the
    monotonic aggregating norm $\|\cdot\|_{p,[\eta]}$,
    $\eta = (w_1^{1/p} / v_1^{1/q}, \dots, w_r^{1/p} / v_r^{1/q})$, satisfies
    $\|A\|_{\mathrm{comp}} \le \rho(\lfloor A \rfloor) + \varepsilon$.  With
    \cref{ctds:eq:rho-norm}, \cref{ctds:eq:bound:Strom-Dahlquist:a:upper} and
    \cref{ctds:fact:optimal-norms-nonnegative:epsilon-optimal}:
    $\rho(A) \le \|A\|_{\mathrm{comp}} \le \|\lfloor A \rfloor\|_{p,[\eta]} \le
    \rho(\lfloor A \rfloor) + \varepsilon$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~7.2(i). -/)
  (proof := /-- $\lfloor A \rfloor$ is nonnegative
    (\cref{ctds:eq:aggregate-Metzler-majorant:nonnegative}), so
    \cref{ctds:fact:optimal-norms-nonnegative:epsilon-optimal} applies to it with the same
    $p$, $q$, $\varepsilon$, and its quantifiers over $\delta$, $v$, $w$ are the ones here.  For
    such $\delta$, $v$, $w$ the chain has two steps.  First, $\|\cdot\|_{p,[\eta]}$ is
    monotonic (\cref{ctds:sec:properties-norms:weighted-lpNorm-diagonal-monotone}), so
    \cref{ctds:eq:bound:Strom-Dahlquist:a:upper} gives
    $\|A\|_{\mathrm{comp}} \le \|\lfloor A \rfloor\|_{p,[\eta]}$.  Second,
    $\|\cdot\|_{p,[\eta]}$ is $\varepsilon$-optimal for $\lfloor A \rfloor$
    (\cref{ctds:fact:optimal-norms-nonnegative:epsilon-optimal}), so
    $\|\lfloor A \rfloor\|_{p,[\eta]} \le \rho(\lfloor A \rfloor) + \varepsilon$. -/)]
theorem eventually_opNorm_stackedComposite_le_realSpectralRadius_add
    (N : ∀ i, VectorNorm ℝ (m i → ℝ))
    (A : Matrix (Σ i, m i) (Σ i, m i) ℝ)
    (p q : ENNReal) [Fact (1 ≤ p)] [p.HolderConjugate q]
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ v w : ι → ℝ, (∀ i, 0 < v i) → (∀ i, 0 < w i) →
      (aggregateMajorant N A + δ • vecMulVec 1 1) *ᵥ v =
        (aggregateMajorant N A + δ • vecMulVec 1 1).realSpectralRadius • v →
      w ᵥ* (aggregateMajorant N A + δ • vecMulVec 1 1) =
        (aggregateMajorant N A + δ • vecMulVec 1 1).realSpectralRadius • w →
      ∀ hη : IsUnit (diagonal fun i => w i ^ (p⁻¹).toReal / v i ^ (q⁻¹).toReal),
        (stackedComposite N (isMonotone_weighted_lpNorm_diagonal p hη)).opNorm A ≤
          (aggregateMajorant N A).realSpectralRadius + ε := by
  filter_upwards [eventually_isEpsilonOptimal_weighted_lpNorm_diagonal
    (isNonnegative_aggregateMajorant N A) p q hε] with δ hδ v w hv hw hAv hwA hη
  exact (opNorm_stackedComposite_le_opNorm_aggregateMajorant N _ A).trans
    (VectorNorm.isEpsilonOptimal_iff_opNorm_mem_Icc.1 (hδ v w hv hw hAv hwA hη)).2

/-- **A logarithmically `ε`-optimal aggregating norm for the aggregate Metzler majorant**: with
the diagonally weighted ℓᵖ norm `‖·‖_{p,[η]}` with Perron-eigenvector weights for `⌈A⌉` as
aggregating norm, for all small `δ > 0`, `μ_comp(A) ≤ α(⌈A⌉) + ε`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 7.2(i). -/
@[blueprint "ctds:cor:composite-norm-majorants-efficiency:i:log"
  (title := "Composite log norm with a logarithmically $\\varepsilon$-optimal aggregating norm")
  (statement := /-- Let $\|\cdot\|_i$ be local norms on $\mathbb{R}^{n_i}$,
    $A \in \mathbb{R}^{n \times n}$ with aggregate Metzler majorant $\lceil A \rceil$
    (\cref{ctds:eq:aggregate-Metzler-majorant}), $p, q \in [1, \infty]$ with $1/p + 1/q = 1$,
    and $\varepsilon > 0$.  For every sufficiently small $\delta > 0$ and all
    $v, w \in \mathbb{R}^r_{>0}$ that are right and left eigenvectors of
    $\lceil A \rceil + \delta \mathbb{1}_r \mathbb{1}_r^\top$ for its spectral abscissa, the
    composite norm $\|\cdot\|_{\mathrm{comp}}$ (\cref{def:vectorNorm-stackedComposite}) with the
    monotonic aggregating norm $\|\cdot\|_{p,[\eta]}$,
    $\eta = (w_1^{1/p} / v_1^{1/q}, \dots, w_r^{1/p} / v_r^{1/q})$, satisfies
    $\mu_{\mathrm{comp}}(A) \le \alpha(\lceil A \rceil) + \varepsilon$.  With
    \cref{ctds:eq:lognorm:abscissa-bounds:upper}, \cref{ctds:eq:bound:Strom-Dahlquist:b:upper}
    and \cref{ctds:fact:optimal-norms-nonnegative:epsilon-optimal:metzler}:
    $\alpha(A) \le \mu_{\mathrm{comp}}(A) \le \mu_{p,[\eta]}(\lceil A \rceil) \le
    \alpha(\lceil A \rceil) + \varepsilon$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~7.2(i). -/)
  (proof := /-- $\lceil A \rceil$ is Metzler
    (\cref{ctds:eq:aggregate-Metzler-majorant:metzler}), so
    \cref{ctds:fact:optimal-norms-nonnegative:epsilon-optimal:metzler} applies to it with the
    same $p$, $q$, $\varepsilon$, and its quantifiers over $\delta$, $v$, $w$ are the ones here.
    For such $\delta$, $v$, $w$ the chain has two steps.  First, $\|\cdot\|_{p,[\eta]}$ is
    monotonic (\cref{ctds:sec:properties-norms:weighted-lpNorm-diagonal-monotone}), so
    \cref{ctds:eq:bound:Strom-Dahlquist:b:upper} gives
    $\mu_{\mathrm{comp}}(A) \le \mu_{p,[\eta]}(\lceil A \rceil)$.  Second,
    $\|\cdot\|_{p,[\eta]}$ is logarithmically $\varepsilon$-optimal for $\lceil A \rceil$
    (\cref{ctds:fact:optimal-norms-nonnegative:epsilon-optimal:metzler}), so
    $\mu_{p,[\eta]}(\lceil A \rceil) \le \alpha(\lceil A \rceil) + \varepsilon$. -/)]
theorem eventually_logNorm_stackedComposite_le_spectralAbscissa_add
    (N : ∀ i, VectorNorm ℝ (m i → ℝ))
    (A : Matrix (Σ i, m i) (Σ i, m i) ℝ)
    (p q : ENNReal) [Fact (1 ≤ p)] [p.HolderConjugate q]
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ v w : ι → ℝ, (∀ i, 0 < v i) → (∀ i, 0 < w i) →
      (aggregateMetzlerMajorant N A + δ • vecMulVec 1 1) *ᵥ v =
        (aggregateMetzlerMajorant N A + δ • vecMulVec 1 1).spectralAbscissa • v →
      w ᵥ* (aggregateMetzlerMajorant N A + δ • vecMulVec 1 1) =
        (aggregateMetzlerMajorant N A + δ • vecMulVec 1 1).spectralAbscissa • w →
      ∀ hη : IsUnit (diagonal fun i => w i ^ (p⁻¹).toReal / v i ^ (q⁻¹).toReal),
        (stackedComposite N (isMonotone_weighted_lpNorm_diagonal p hη)).logNorm A ≤
          (aggregateMetzlerMajorant N A).spectralAbscissa + ε := by
  filter_upwards [eventually_isLogEpsilonOptimal_weighted_lpNorm_diagonal
    (isMetzler_aggregateMetzlerMajorant N A) p q hε] with δ hδ v w hv hw hAv hwA hη
  exact (logNorm_stackedComposite_le_logNorm_aggregateMetzlerMajorant N _ A).trans
    (hδ v w hv hw hAv hwA hη).2

omit [DecidableEq ι] in
/-- **A Schur aggregate majorant makes the matrix Schur.**

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 7.2(ii). -/
@[blueprint "ctds:cor:composite-norm-majorants-efficiency:ii:schur"
  (title := "Schur aggregate majorant")
  (statement := /-- For local norms $\|\cdot\|_i$ on $\mathbb{R}^{n_i}$ and
    $A \in \mathbb{R}^{n \times n}$, if the aggregate majorant $\lfloor A \rfloor$
    (\cref{ctds:eq:aggregate-Metzler-majorant:aggregate}) is Schur, then $A$ is Schur.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~7.2(ii). -/)
  (proof := /-- We have $\rho(\lfloor A \rfloor) < 1$
    (\cref{ctds:sec:spectral:isSchur-iff}); take
    $\varepsilon = (1 - \rho(\lfloor A \rfloor)) / 2$, any $p$, and $\delta > 0$ small enough for
    \cref{ctds:cor:composite-norm-majorants-efficiency:i:norm}.  The matrix
    $\lfloor A \rfloor + \delta \mathbb{1}_r \mathbb{1}_r^\top$ is positive, so it has positive
    right and left eigenvectors for its spectral radius (Perron's theorem).  The resulting
    composite norm gives $\|A\|_{\mathrm{comp}} \le \rho(\lfloor A \rfloor) + \varepsilon < 1$,
    and $A$ is Schur by \cref{ctds:eq:rho-norm}. -/)]
theorem isSchur_of_isSchur_aggregateMajorant (N : ∀ i, VectorNorm ℝ (m i → ℝ))
    {A : Matrix (Σ i, m i) (Σ i, m i) ℝ}
    (hA : LinearSystems.IsSchur (aggregateMajorant N A)) :
    LinearSystems.IsSchur A := by
  classical
  have hρ := (isSchur_iff_realSpectralRadius_lt_one _).1 hA
  obtain ⟨δ, hopt, hδ : 0 < δ⟩ := ((eventually_opNorm_stackedComposite_le_realSpectralRadius_add
    N A 2 2 (half_pos (sub_pos.2 hρ))).and self_mem_nhdsWithin).exists
  -- `⌊A⌋ + δ 𝟙 𝟙ᵀ` is positive, with positive Perron eigenvectors `v`, `w`
  have hB : (aggregateMajorant N A + δ • vecMulVec 1 1).IsPositive := fun i j => by
    simp only [vecMulVec_one, Matrix.add_apply, Matrix.smul_apply, replicateCol_apply,
      Pi.one_apply, smul_eq_mul, mul_one]
    exact add_pos_of_nonneg_of_pos (isNonnegative_aggregateMajorant N A i j) hδ
  obtain ⟨v, hv, hBv⟩ := hB.exists_pos_perron_eigenvector
  obtain ⟨w, hw, hwB⟩ := hB.exists_pos_perron_left_eigenvector
  -- `‖A‖_comp ≤ ρ(⌊A⌋) + ε < 1` in the resulting composite norm
  exact isSchur_of_opNorm_lt_one _ ((hopt v w hv hw hBv hwB
    (VectorNorm.isUnit_diagonal_sqrt_div hv hw)).trans_lt (by linarith))

/-- **A Hurwitz aggregate Metzler majorant makes the matrix Hurwitz.**

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 7.2(ii). -/
@[blueprint "ctds:cor:composite-norm-majorants-efficiency:ii:hurwitz"
  (title := "Hurwitz aggregate Metzler majorant")
  (statement := /-- For local norms $\|\cdot\|_i$ on $\mathbb{R}^{n_i}$ and
    $A \in \mathbb{R}^{n \times n}$, if the aggregate Metzler majorant $\lceil A \rceil$
    (\cref{ctds:eq:aggregate-Metzler-majorant}) is Hurwitz, then $A$ is Hurwitz.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~7.2(ii). -/)
  (proof := /-- If $r = 0$ then $n = 0$ and $A$ is Hurwitz.  Otherwise
    $\alpha(\lceil A \rceil) < 0$; take $\varepsilon = -\alpha(\lceil A \rceil) / 2$, any $p$,
    and $\delta > 0$ small enough for
    \cref{ctds:cor:composite-norm-majorants-efficiency:i:log}.  As $\lceil A \rceil$ is Metzler
    (\cref{ctds:eq:aggregate-Metzler-majorant:metzler}),
    $\lceil A \rceil + \delta \mathbb{1}_r \mathbb{1}_r^\top$ has positive right and left
    eigenvectors for its spectral abscissa
    (\cref{lem:isMetzler-exists-pos-eigenvector-add-smul-vecMulVec-one},
    \cref{lem:isMetzler-exists-pos-eigenvector-add-smul-vecMulVec-one:left}).  The resulting
    composite norm gives $\mu_{\mathrm{comp}}(A) \le \alpha(\lceil A \rceil) + \varepsilon < 0$,
    and $A$ is Hurwitz by \cref{ctds:eq:lognorm:abscissa-bounds:upper}. -/)]
theorem isHurwitz_of_isHurwitz_aggregateMetzlerMajorant (N : ∀ i, VectorNorm ℝ (m i → ℝ))
    {A : Matrix (Σ i, m i) (Σ i, m i) ℝ}
    (hA : LinearSystems.IsHurwitz (aggregateMetzlerMajorant N A)) :
    LinearSystems.IsHurwitz A := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- no blocks: `A` has no eigenvector
    have : IsEmpty (Σ i, m i) := ⟨fun p => hι.false p.1⟩
    exact fun _ v hv _ => (hv (Subsingleton.elim v 0)).elim
  set M := aggregateMetzlerMajorant N A
  have hα := (isHurwitz_iff_spectralAbscissa_neg M).1 hA
  obtain ⟨δ, hopt, hδ : 0 < δ⟩ := ((eventually_logNorm_stackedComposite_le_spectralAbscissa_add
    N A 2 2 (half_pos (neg_pos.2 hα))).and self_mem_nhdsWithin).exists
  -- `⌈A⌉ + δ 𝟙 𝟙ᵀ` has positive right and left eigenvectors `v`, `w` for its spectral abscissa
  obtain ⟨v, hv, hMv⟩ :=
    (isMetzler_aggregateMetzlerMajorant N A).exists_pos_eigenvector_add_smul_vecMulVec_one hδ
  obtain ⟨w, hw, hwM⟩ :=
    (isMetzler_aggregateMetzlerMajorant N A).exists_pos_left_eigenvector_add_smul_vecMulVec_one hδ
  -- `μ_comp(A) ≤ α(⌈A⌉) + ε < 0` in the resulting composite norm
  exact isHurwitz_of_logNorm_neg _ ((hopt v w hv hw hMv hwM
    (VectorNorm.isUnit_diagonal_sqrt_div hv hw)).trans_lt (by linarith))

end Matrix

/-! ### The weighted ℓ₂ composite pairing -/

namespace RegularPairing

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)]

/-- **The weighted ℓ₂ composite pairing** `⟦x; y⟧_η = ∑ᵢ ηᵢ ⟦xᵢ; yᵢ⟧ᵢ`, for regular pairings
`⟦·; ·⟧ᵢ` of the blocks and weights `η > 0`: a regular pairing for the weighted ℓ₂ composite norm
`‖x‖_η = (∑ᵢ ηᵢ ‖xᵢ‖ᵢ²)^{1/2}`, the composite norm of the block norms with the aggregating norm
`√(eᵀ [η] e)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 7.3.2. -/
@[blueprint "ctds:eq:gain-matrix:step-iii"
  (title := "The weighted $\\ell_2$ composite pairing")
  (statement := /-- Let $E_1, \dots, E_r$ be real normed spaces, with norms $\|\cdot\|_i$ and
    regular pairings $\pair{\cdot}{\cdot}_i$ (\cref{def:regularPairing}), and let
    $\eta \in \mathbb{R}^r_{>0}$.  The \emph{weighted $\ell_2$ composite norm}
    \[ \|(x_1, \dots, x_r)\|_\eta^2 = \sum_{i=1}^r \eta_i \|x_i\|_i^2 \]
    is the composite norm (\cref{ctds:thm:composite-norm-majorants:i}) with the monotonic
    aggregating norm $\|\cdot\|_{2,[\eta]^{1/2}}$ (\cref{ctds:sec:norms:weightedEuclidean-diagonal},
    \cref{lem:isMonotone-weightedEuclidean-diagonal}), and
    \[ \pair{(x_1, \dots, x_r)}{(y_1, \dots, y_r)}_\eta = \sum_{i=1}^r \eta_i \pair{x_i}{y_i}_i \]
    is a regular pairing compatible with it.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~7.3.2. -/)
  (proof := /-- Every property but the Cauchy--Schwarz inequality holds block by block, as
    $\eta_i > 0$: subadditivity, weak homogeneity and the straight-angle property of each
    $\pair{\cdot}{\cdot}_i$ sum to those of $\pair{\cdot}{\cdot}_\eta$, and
    $\pair{x}{x}_\eta = \sum_i \eta_i \|x_i\|_i^2 = \|x\|_\eta^2$, since
    $\|x\|_\eta = \bigl(\sum_i \eta_i \|x_i\|_i^2\bigr)^{1/2}$
    (\cref{ctds:sec:norms:weightedEuclidean-diagonal}).  Cauchy--Schwarz: by the Cauchy--Schwarz
    inequality of each block and then that of $\mathbb{R}^r$ for the vectors
    $(\eta_i^{1/2} \|x_i\|_i)_i$ and $(\eta_i^{1/2} \|y_i\|_i)_i$,
    \[ \sum_i \eta_i \pair{x_i}{y_i}_i \le \sum_i \eta_i \|x_i\|_i \|y_i\|_i \le
      \Bigl(\sum_i \eta_i \|x_i\|_i^2\Bigr)^{1/2} \Bigl(\sum_i \eta_i \|y_i\|_i^2\Bigr)^{1/2}
      = \|x\|_\eta \|y\|_\eta. \] -/)]
noncomputable def weightedEuclideanComposite (p : ∀ i, RegularPairing (E i)) {η : ι → ℝ}
    (hη : (diagonal η).PosDef) :
    RegularPairing (WithVectorNorm (VectorNorm.composite
      (fun i => VectorNorm.induced (LinearEquiv.refl ℝ (E i)))
      (VectorNorm.isMonotone_weightedEuclidean_diagonal hη))) where
  toFun x y := ∑ i, η i * p i (x.vec i) (y.vec i)
  add_left_le x₁ x₂ y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left ((p i).add_left_le _ _ _) (posDef_diagonal_iff.1 hη i).le
  smul_left a ha x y := by
    simp only [WithVectorNorm.vec_smul, Pi.smul_apply, (p _).smul_left a ha, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  smul_right a ha x y := by
    simp only [WithVectorNorm.vec_smul, Pi.smul_apply, (p _).smul_right a ha, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  neg_neg x y := by simp only [WithVectorNorm.vec_neg, Pi.neg_apply, (p _).neg_neg]
  self x := by
    -- `‖x‖ = √(∑ᵢ ηᵢ ‖xᵢ‖ᵢ²)`
    rw [WithVectorNorm.norm_def, VectorNorm.composite_apply,
      VectorNorm.weightedEuclidean_diagonal_apply, Real.sq_sqrt (Finset.sum_nonneg fun i _ =>
        mul_nonneg (posDef_diagonal_iff.1 hη i).le (sq_nonneg _))]
    exact Finset.sum_congr rfl fun i _ => by rw [(p i).self]; rfl
  le_norm_mul_norm x y := by
    have hη' i := (posDef_diagonal_iff.1 hη i).le
    rw [WithVectorNorm.norm_def, WithVectorNorm.norm_def, VectorNorm.composite_apply,
      VectorNorm.composite_apply, VectorNorm.weightedEuclidean_diagonal_apply,
      VectorNorm.weightedEuclidean_diagonal_apply]
    -- Cauchy–Schwarz in each block, then in `ℝʳ` for `(√ηᵢ ‖xᵢ‖ᵢ)ᵢ` and `(√ηᵢ ‖yᵢ‖ᵢ)ᵢ`
    calc ∑ i, η i * p i (x.vec i) (y.vec i)
        ≤ ∑ i, (√(η i) * ‖x.vec i‖) * (√(η i) * ‖y.vec i‖) := Finset.sum_le_sum fun i _ => by
          rw [mul_mul_mul_comm, Real.mul_self_sqrt (hη' i)]
          exact mul_le_mul_of_nonneg_left ((p i).le_norm_mul_norm _ _) (hη' i)
      _ ≤ √(∑ i, (√(η i) * ‖x.vec i‖) ^ 2) * √(∑ i, (√(η i) * ‖y.vec i‖) ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = _ := by simp only [mul_pow, Real.sq_sqrt (hη' _)]; rfl
  neg_self x := by
    rw [WithVectorNorm.norm_def, VectorNorm.composite_apply,
      VectorNorm.weightedEuclidean_diagonal_apply, Real.sq_sqrt (Finset.sum_nonneg fun i _ =>
        mul_nonneg (posDef_diagonal_iff.1 hη i).le (sq_nonneg _)), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [WithVectorNorm.vec_neg, Pi.neg_apply, (p i).neg_self, mul_neg]; rfl

@[simp] lemma weightedEuclideanComposite_apply (p : ∀ i, RegularPairing (E i)) {η : ι → ℝ}
    (hη : (diagonal η).PosDef)
    (x y : WithVectorNorm (VectorNorm.composite
      (fun i => VectorNorm.induced (LinearEquiv.refl ℝ (E i)))
      (VectorNorm.isMonotone_weightedEuclidean_diagonal hη))) :
    weightedEuclideanComposite p hη x y = ∑ i, η i * p i (x.vec i) (y.vec i) :=
  rfl

end RegularPairing
