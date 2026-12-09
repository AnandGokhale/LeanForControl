/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Analysis.Metric.HilbertMetric
public import ControlLib.Analysis.SpecialFunctions.Tanh
public import ControlLib.MatrixAlgebra.PerronFrobenius
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.Antilipschitz
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Examples: Hilbert's projective metric

Results on Hilbert's projective metric that the rest of the library does not use (they have no
blueprint nodes; a result that becomes useful is moved to the main library).  Hilbert's
projective distance, the open simplex and Birkhoff's contraction theorem are in
`Analysis/Metric/HilbertMetric.lean`; the power iteration and Perron's theorem for positive
matrices in `MatrixAlgebra/PerronFrobenius.lean`.

* **Convergence of the power iteration.**  From every point of the simplex, the power iteration
  `T(x) = A x / ‖A x‖₁` of a matrix with positive entries converges to the positive
  eigenvector `x⋆`, in Hilbert's projective distance and entrywise.
* **The Sinkhorn iteration.**  The matrix-scaling problem (`IsMatrixScaling`) asks for positive
  `u`, `v` such that `diag(u) A diag(v)` has row sums `r` and column sums `c`.  Each Sinkhorn
  half-step `u ← r ⊘ (A v)` (`sinkhornHalfStep`) is Lipschitz for Hilbert's distance with
  constant `birkhoffCoeff A`, so the normalized sweep is a contraction of the open simplex with
  factor `birkhoffCoeff A ^ 2`.  For the Gibbs kernel `exp (-C / ε)` (`gibbsKernel`) the factor is
  `tanh² (maxCrossDiff C / (4ε))`.
-/

@[expose] public section

section Perron

open Filter Topology

namespace Matrix

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}

variable {xstar : OpenSimplex ι} {lamstar : ℝ}

/- Proof sketch: $T$ commutes with the inclusion of the open simplex, and $T(x_0)$ lies in the open
simplex by `powerIteration_pos` and `sum_powerIteration`. -/
/-- From a point of the simplex, the iterates of the power iteration after the first step are the
iterates of its restriction to the open simplex, started at `T(x₀)`. -/
theorem iterate_succ_powerIteration {x₀ : ι → ℝ}
    (hA : A.IsPositive)
    (hx₀ : ∀ i, 0 ≤ x₀ i)
    (hx₀_sum : ∑ i, x₀ i = 1)
    (k : ℕ) :
    A.powerIteration^[k + 1] x₀ = ((OpenSimplex.powerIteration A hA)^[k]
      ⟨A.powerIteration x₀, A.powerIteration_pos hA hx₀ hx₀_sum,
        A.sum_powerIteration hA hx₀ hx₀_sum⟩).val := by
  rw [Function.iterate_succ_apply]
  exact (Function.Semiconj.iterate_right (f := OpenSimplex.val)
    (ga := OpenSimplex.powerIteration A hA) (gb := A.powerIteration) (fun _ => rfl) k
    ⟨A.powerIteration x₀, _, _⟩).symm

/- Proof sketch: By `existsUnique_eigenpair_openSimplex`, $x^\star$ is the fixed point of $T$ on
$\mathring{\Delta}_n$. For $x_0 \in \mathring{\Delta}_n$ the convergence follows from the Banach
Contraction Theorem (`banach_tendstoFixedPt`) and `contractingWith_powerIteration`. For $x_0$ on the
boundary of $\Delta_n$, $x_1 = T(x_0) \in \mathring{\Delta}_n$ by `powerIteration_pos` and
`sum_powerIteration`, and $d_{H}(T^k(x_0), x^\star) = d_{H}(T^{k-1}(x_1), x^\star) \to 0$. -/
/-- **Convergence of the power iteration**, in Hilbert's projective distance: from every point
of the simplex, the iterates of the power iteration approach the positive eigenvector `x⋆`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.9(iii). -/
theorem tendsto_hilbertDist_iterate_powerIteration {x₀ : ι → ℝ}
    (hA : A.IsPositive)
    (hxstar : A *ᵥ xstar.val = lamstar • xstar.val)
    (hx₀ : ∀ i, 0 ≤ x₀ i)
    (hx₀_sum : ∑ i, x₀ i = 1) :
    Tendsto (fun k => hilbertDist (A.powerIteration^[k + 1] x₀) xstar.val) atTop (𝓝 0) := by
  simp only [iterate_succ_powerIteration hA hx₀ hx₀_sum]
  exact tendsto_iff_dist_tendsto_zero.1 <|
    (contractingWith_powerIteration hA).banach_tendstoFixedPt (isFixedPt_powerIteration hA hxstar) _

/- Proof sketch: For $k \ge 1$, $T^k(x_0)$ and $x^\star$ lie in $\mathring{\Delta}_n$, so their
entries have equal sums and $|\log T^k(x_0)_i - \log x^\star_i| \le d_{H}(T^k(x_0), x^\star)$ for
every $i$ (`abs_log_sub_log_le_hilbertDist`). The right side tends to $0$ by
`tendsto_hilbertDist_iterate_powerIteration`, so $\log T^k(x_0)_i \to \log x^\star_i$, and
$T^k(x_0)_i \to x^\star_i$ by continuity of $\exp$. -/
/-- **Convergence of the power iteration**: from every point of the simplex, the power iteration
converges to the positive eigenvector `x⋆`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.9(iii). -/
theorem tendsto_iterate_powerIteration {x₀ : ι → ℝ}
    (hA : A.IsPositive)
    (hxstar : A *ᵥ xstar.val = lamstar • xstar.val)
    (hx₀ : ∀ i, 0 ≤ x₀ i)
    (hx₀_sum : ∑ i, x₀ i = 1) :
    Tendsto (fun k => A.powerIteration^[k] x₀) atTop (𝓝 xstar.val) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_pi_nhds.2 fun i => ?_
  have h := tendsto_hilbertDist_iterate_powerIteration hA hxstar hx₀ hx₀_sum
  simp only [iterate_succ_powerIteration hA hx₀ hx₀_sum] at h ⊢
  set y := fun k => (OpenSimplex.powerIteration A hA)^[k]
      ⟨A.powerIteration x₀, A.powerIteration_pos hA hx₀ hx₀_sum,
        A.sum_powerIteration hA hx₀ hx₀_sum⟩
  -- each log-coordinate is within `d_H(x_k, x⋆)` of its limit
  have hlog : Tendsto (fun k => Real.log ((y k).val i)) atTop (𝓝 (Real.log (xstar.val i))) :=
    tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg) (fun k =>
      abs_log_sub_log_le_hilbertDist (y k).pos xstar.pos
        ((y k).sum_eq_one.trans xstar.sum_eq_one.symm) i) h
  have := (Real.continuous_exp.tendsto _).comp hlog
  simpa only [Function.comp_def, Real.exp_log ((y _).pos i), Real.exp_log (xstar.pos i)] using
    this

end Matrix

end Perron

section Sinkhorn

open Real Matrix Filter Topology Function

variable {m n : Type*}

/-! ## Matrix scaling -/

section MatrixScaling

variable [Fintype n]

/-- `diag(u) A diag(v)` **solves the matrix-scaling problem** for `A` and the marginals `r`, `c`:
`u` and `v` are positive, and `diag(u) A diag(v)` has row sums `r` and column sums `c`. -/
structure IsMatrixScaling [Fintype m] [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ)
    (r : m → ℝ) (c : n → ℝ) (u : m → ℝ) (v : n → ℝ) : Prop where
  /-- The row scaling is positive. -/
  u_pos : ∀ i, 0 < u i
  /-- The column scaling is positive. -/
  v_pos : ∀ k, 0 < v k
  /-- The row sums of `diag(u) A diag(v)` are `r`. -/
  row_sums : (diagonal u * A * diagonal v) *ᵥ 1 = r
  /-- The column sums of `diag(u) A diag(v)` are `c`. -/
  col_sums : 1 ᵥ* (diagonal u * A * diagonal v) = c

/-- A **Sinkhorn half-step** `v ↦ r ⊘ (A v)`, with entrywise division. -/
noncomputable def sinkhornHalfStep (A : Matrix m n ℝ) (r : m → ℝ) (v : n → ℝ) : m → ℝ :=
  r / (A *ᵥ v)

/-- The entries of a Sinkhorn half-step: `(r ⊘ (A v))ᵢ = rᵢ / (A v)ᵢ`. -/
@[simp]
theorem sinkhornHalfStep_apply (A : Matrix m n ℝ) (r : m → ℝ) (v : n → ℝ) (i : m) :
    sinkhornHalfStep A r v i = r i / (A *ᵥ v) i :=
  rfl

/- Proof sketch: Each $(A v)_i = \sum_k a_{ik} v_k$ is a nonempty sum of positive terms. -/
/-- A Sinkhorn half-step maps positive vectors to positive vectors. -/
theorem sinkhornHalfStep_pos [Nonempty n] {A : Matrix m n ℝ} {r : m → ℝ} {v : n → ℝ}
    (hA : A.IsPositive)
    (hr : ∀ i, 0 < r i)
    (hv : ∀ k, 0 < v k)
    (i : m) :
    0 < sinkhornHalfStep A r v i :=
  div_pos (hr i) (Matrix.IsPositive.mulVec_pos hA hv i)

/- Proof sketch: The map $z \mapsto r \oslash z$ is an isometry of $d_{H}$ (`hilbertDist_div`), so
$d_{H}(r \oslash (A v), r \oslash (A w)) = d_{H}(A v, A w)$, and Birkhoff's contraction estimate
(`birkhoff_contraction`) bounds this by $\kappa(A)\, d_{H}(v, w)$. The second half-step $u \mapsto c
\oslash (A^\top u)$ is the case $(A^\top, c)$, with $\kappa(A^\top) = \kappa(A)$
(`birkhoffCoeff_transpose`). -/
/-- A Sinkhorn half-step is Lipschitz for Hilbert's projective distance, with constant `κ(A)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.10(i). -/
theorem hilbertDist_sinkhornHalfStep_le [Finite m] [Nonempty n] {A : Matrix m n ℝ} {r : m → ℝ}
    {v w : n → ℝ}
    (hA : A.IsPositive)
    (hr : ∀ i, 0 < r i)
    (hv : ∀ k, 0 < v k)
    (hw : ∀ k, 0 < w k) :
    hilbertDist (sinkhornHalfStep A r v) (sinkhornHalfStep A r w) ≤
      A.birkhoffCoeff * hilbertDist v w := by
  have hpos : ∀ z : n → ℝ, (∀ k, 0 < z k) → ∀ i, 0 < (A *ᵥ z) i := fun _ hz =>
    Matrix.IsPositive.mulVec_pos hA hz
  -- the isometry `hilbertDist_div`, then `Matrix.birkhoff_contraction`
  rw [sinkhornHalfStep, sinkhornHalfStep, hilbertDist_div hr (hpos v hv) (hpos w hw)]
  exact birkhoff_contraction hA hv hw

variable [Fintype m]

/-- The **Sinkhorn sweep** `S(v) = c ⊘ (Aᵀ (r ⊘ (A v)))`: the half-step for `A` and `r`, then the
half-step for `Aᵀ` and `c`. -/
noncomputable def sinkhornSweep (A : Matrix m n ℝ) (r : m → ℝ) (c : n → ℝ) (v : n → ℝ) :
    n → ℝ :=
  sinkhornHalfStep Aᵀ c (sinkhornHalfStep A r v)

variable [Nonempty m] [Nonempty n]

/-- The **normalized Sinkhorn sweep** `S(v) / ‖S(v)‖₁` on the open simplex; the entries of `S(v)`
are positive, so `‖S(v)‖₁` is their sum. -/
noncomputable def normalizedSinkhornSweep (A : Matrix m n ℝ) (r : m → ℝ) (c : n → ℝ)
    (hA : A.IsPositive)
    (hr : ∀ i, 0 < r i)
    (hc : ∀ k, 0 < c k)
    (v : OpenSimplex n) :
    OpenSimplex n :=
  have hS : ∀ k, 0 < sinkhornSweep A r c v.val k :=
    sinkhornHalfStep_pos (fun k i => hA i k) hc (sinkhornHalfStep_pos hA hr v.pos)
  have hsum : 0 < ∑ k, sinkhornSweep A r c v.val k :=
    Finset.sum_pos (fun k _ => hS k) Finset.univ_nonempty
  { val := (∑ k, sinkhornSweep A r c v.val k)⁻¹ • sinkhornSweep A r c v.val
    pos := fun k => mul_pos (inv_pos.2 hsum) (hS k)
    sum_eq_one := by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hsum.ne' }

/-! ## Contraction of one sweep -/

/- Proof sketch: By scale invariance of $d_{H}$ (`hilbertDist_smul_smul`),
$d_{H}(\mathsf{S}_{\mathrm{norm}}(v), \mathsf{S}_{\mathrm{norm}}(w)) = d_{H}(\mathsf{S}(v),
\mathsf{S}(w))$. Apply `hilbertDist_sinkhornHalfStep_le` to the half-step for $(A, r)$ and then to
the half-step for $(A^\top, c)$, and use $\kappa(A^\top) = \kappa(A)$
(`birkhoffCoeff_transpose`) and $\kappa(A) \ge 0$ ($\operatorname{diam}_{H}(A) = \log \Phi(A) \ge
0$, since the cross-ratios with $i = j$ are $1$). -/
/-- **Contraction of one Sinkhorn sweep**: the normalized sweep contracts Hilbert's projective
distance by the factor `κ(A)²`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.10(i). -/
theorem dist_normalizedSinkhornSweep_le {A : Matrix m n ℝ} {r : m → ℝ} {c : n → ℝ}
    (hA : A.IsPositive)
    (hr : ∀ i, 0 < r i)
    (hc : ∀ k, 0 < c k)
    (v w : OpenSimplex n) :
    dist (normalizedSinkhornSweep A r c hA hr hc v) (normalizedSinkhornSweep A r c hA hr hc w) ≤
      A.birkhoffCoeff ^ 2 * dist v w := by
  have hsum : ∀ z : OpenSimplex n, 0 < ∑ k, sinkhornSweep A r c z.val k := fun z =>
    Finset.sum_pos (fun k _ => sinkhornHalfStep_pos (fun k i => hA i k) hc
      (sinkhornHalfStep_pos hA hr z.pos) k) Finset.univ_nonempty
  calc dist (normalizedSinkhornSweep A r c hA hr hc v) (normalizedSinkhornSweep A r c hA hr hc w)
      = hilbertDist (sinkhornSweep A r c v.val) (sinkhornSweep A r c w.val) :=
        hilbertDist_smul_smul (inv_pos.2 (hsum v)) (inv_pos.2 (hsum w)) _ _
    _ ≤ Aᵀ.birkhoffCoeff * hilbertDist (sinkhornHalfStep A r v.val) (sinkhornHalfStep A r w.val) :=
        hilbertDist_sinkhornHalfStep_le (fun k i => hA i k) hc (sinkhornHalfStep_pos hA hr v.pos)
          (sinkhornHalfStep_pos hA hr w.pos)
    _ ≤ Aᵀ.birkhoffCoeff * (A.birkhoffCoeff * hilbertDist v.val w.val) :=
        mul_le_mul_of_nonneg_left (hilbertDist_sinkhornHalfStep_le hA hr v.pos w.pos)
          (birkhoffCoeff_nonneg fun k i => hA i k)
    _ = A.birkhoffCoeff ^ 2 * dist v w := by
        rw [birkhoffCoeff_transpose hA, OpenSimplex.dist_eq]
        ring

/- Proof sketch: The Lipschitz bound is `dist_normalizedSinkhornSweep_le`, and $0 \le \kappa(A)^2 <
1$ because $|\tanh| < 1$ (`birkhoffCoeff`). -/
/-- The normalized Sinkhorn sweep is a contraction of the open simplex, with factor `κ(A)²`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.10(i). -/
theorem contractingWith_normalizedSinkhornSweep {A : Matrix m n ℝ} {r : m → ℝ} {c : n → ℝ}
    (hA : A.IsPositive)
    (hr : ∀ i, 0 < r i)
    (hc : ∀ k, 0 < c k) :
    ContractingWith (A.birkhoffCoeff ^ 2).toNNReal (normalizedSinkhornSweep A r c hA hr hc) := by
  refine ⟨Real.toNNReal_lt_one.2 (tanh_sq_lt_one _), LipschitzWith.of_dist_le_mul fun v w => ?_⟩
  rw [Real.coe_toNNReal _ (sq_nonneg _)]
  exact dist_normalizedSinkhornSweep_le hA hr hc v w

/-! ## Existence and uniqueness of the scaling -/

/- Proof sketch: $(\mathring{\Delta}_n, d_{H})$ is complete (`OpenSimplex.completeSpace`) and
nonempty, and $\mathsf{S}_{\mathrm{norm}}$ is a contraction
(`contractingWith_normalizedSinkhornSweep`); apply the Banach Contraction Theorem
(`banach_existsUniqueFixedPt`). -/
/-- The normalized Sinkhorn sweep has exactly one fixed point in the open simplex.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.10(ii). -/
theorem existsUnique_isFixedPt_normalizedSinkhornSweep {A : Matrix m n ℝ} {r : m → ℝ}
    {c : n → ℝ}
    (hA : A.IsPositive)
    (hr : ∀ i, 0 < r i)
    (hc : ∀ k, 0 < c k) :
    ∃! vstar, IsFixedPt (normalizedSinkhornSweep A r c hA hr hc) vstar := by
  -- the uniform vector lies in the open simplex
  have : Nonempty (OpenSimplex n) :=
    ⟨⟨fun _ => (Fintype.card n : ℝ)⁻¹, fun _ => by positivity, by simp⟩⟩
  exact (contractingWith_normalizedSinkhornSweep hA hr hc).banach_existsUniqueFixedPt

/- Proof sketch: The geometric estimate of the Banach Contraction Theorem
(`banach_geometricConvergence`) for the contraction `contractingWith_normalizedSinkhornSweep`. -/
/-- The iterates of the normalized Sinkhorn sweep converge geometrically to its fixed point, with
factor `κ(A)²`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.10(ii). -/
theorem dist_iterate_normalizedSinkhornSweep_le {A : Matrix m n ℝ} {r : m → ℝ} {c : n → ℝ}
    {vstar : OpenSimplex n}
    (hA : A.IsPositive)
    (hr : ∀ i, 0 < r i)
    (hc : ∀ k, 0 < c k)
    (hvstar : IsFixedPt (normalizedSinkhornSweep A r c hA hr hc) vstar)
    (v₀ : OpenSimplex n)
    (k : ℕ) :
    dist ((normalizedSinkhornSweep A r c hA hr hc)^[k] v₀) vstar ≤
      (A.birkhoffCoeff ^ 2) ^ k * dist v₀ vstar := by
  have h := (contractingWith_normalizedSinkhornSweep hA hr hc).banach_geometricConvergence
    hvstar v₀ k
  rwa [Real.coe_toNNReal _ (sq_nonneg _)] at h

variable [DecidableEq m] [DecidableEq n]

/- Proof sketch: $\mathsf{S}_{\mathrm{norm}}(v^\star) = v^\star$ gives $\mathsf{S}(v^\star) =
\lambda v^\star$ with $\lambda = \|\mathsf{S}(v^\star)\|_1 > 0$. Row $i$ of $P^\star$ sums to
$u^\star_i (A v^\star)_i = r_i$. Column $k$ sums to $v^\star_k (A^\top u^\star)_k = c_k / \lambda$,
by the fixed-ray identity $c \oslash (A^\top u^\star) = \lambda v^\star$. The total mass of
$P^\star$ computed by rows and by columns gives $\mathbb{1}^\top r = \mathbb{1}^\top c / \lambda$,
so $\lambda = 1$ and the column sums are $c$. -/
/-- The fixed point `v⋆` of the normalized Sinkhorn sweep and `u⋆ = r ⊘ (A v⋆)` solve the
matrix-scaling problem.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.10(ii). -/
theorem isMatrixScaling_sinkhorn {A : Matrix m n ℝ} {r : m → ℝ} {c : n → ℝ}
    {vstar : OpenSimplex n}
    (hA : A.IsPositive)
    (hr : ∀ i, 0 < r i)
    (hc : ∀ k, 0 < c k)
    (hrc : ∑ i, r i = ∑ k, c k)
    (hvstar : IsFixedPt (normalizedSinkhornSweep A r c hA hr hc) vstar) :
    IsMatrixScaling A r c (sinkhornHalfStep A r vstar.val) vstar.val := by
  set v := vstar.val
  set u := sinkhornHalfStep A r v
  have hu : ∀ i, 0 < u i := sinkhornHalfStep_pos hA hr vstar.pos
  have hP : ∀ i k, (diagonal u * A * diagonal v) i k = u i * A i k * v k := fun i k => by
    rw [mul_diagonal, diagonal_mul]
  -- row `i` of `P⋆` sums to `u⋆ᵢ (A v⋆)ᵢ = rᵢ`
  have hrow : ∀ i, ∑ k, u i * A i k * v k = r i := fun i => by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    exact div_mul_cancel₀ (r i)
      (Matrix.IsPositive.mulVec_pos hA vstar.pos i).ne'
  -- the fixed ray `S(v⋆) = λ v⋆`, with `λ = ‖S(v⋆)‖₁ > 0`
  set lam := ∑ k, sinkhornSweep A r c v k
  have hlam : 0 < lam :=
    Finset.sum_pos (fun k _ => sinkhornHalfStep_pos (fun k i => hA i k) hc hu k)
      Finset.univ_nonempty
  -- column `k` of `P⋆` sums to `v⋆ₖ (Aᵀ u⋆)ₖ = cₖ / λ`
  have hcol : ∀ k, ∑ i, u i * A i k * v k = c k / lam := fun k => by
    have hATu : 0 < (Aᵀ *ᵥ u) k :=
      Finset.sum_pos (fun i _ => mul_pos (hA i k) (hu i)) Finset.univ_nonempty
    have hray : lam⁻¹ * (c k / (Aᵀ *ᵥ u) k) = v k := congrFun (congrArg OpenSimplex.val hvstar) k
    have hATu' : ∑ i, u i * A i k = (Aᵀ *ᵥ u) k := by
      simp only [mulVec, dotProduct, transpose_apply, mul_comm]
    rw [← Finset.sum_mul, hATu', ← hray]
    field_simp [hATu.ne', hlam.ne']
  -- the total mass of `P⋆` by rows and by columns: `𝟙ᵀ r = 𝟙ᵀ c / λ`, so `λ = 1`
  have hlam1 : lam = 1 := by
    have h : ∑ k, c k = (∑ k, c k) / lam :=
      calc ∑ k, c k = ∑ i, r i := hrc.symm
        _ = ∑ i, ∑ k, u i * A i k * v k := Finset.sum_congr rfl fun i _ => (hrow i).symm
        _ = ∑ k, ∑ i, u i * A i k * v k := Finset.sum_comm
        _ = ∑ k, c k / lam := Finset.sum_congr rfl fun k _ => hcol k
        _ = (∑ k, c k) / lam := (Finset.sum_div ..).symm
    rw [eq_div_iff hlam.ne'] at h
    exact mul_left_cancel₀ (Finset.sum_pos (fun k _ => hc k) Finset.univ_nonempty).ne'
      (h.trans (mul_one _).symm)
  refine ⟨hu, vstar.pos, funext fun i => ?_, funext fun k => ?_⟩
  · simp only [mulVec, dotProduct, hP, Pi.one_apply, mul_one]
    exact hrow i
  · simp only [vecMul, dotProduct, hP, Pi.one_apply, one_mul]
    rw [hcol k, hlam1, div_one]

/- Proof sketch: The row and column equations give $u = r \oslash (A v)$ and $v = c \oslash (A^\top
u) = \mathsf{S}(v)$. Then $v / \|v\|_1$ is a fixed point of $\mathsf{S}_{\mathrm{norm}}$, so $v =
\alpha v^\star$ for some $\alpha > 0$ (`existsUnique_isFixedPt_normalizedSinkhornSweep`), and $u =
u^\star / \alpha$. The factors $\alpha$ and $1 / \alpha$ cancel in $\operatorname{diag}(u) A
\operatorname{diag}(v)$. -/
/-- The solution of the matrix-scaling problem is unique: every solution `diag(u) A diag(v)`
equals the one built from the fixed point of the normalized Sinkhorn sweep.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.10(ii). -/
theorem IsMatrixScaling.eq_sinkhorn {A : Matrix m n ℝ} {r : m → ℝ} {c : n → ℝ}
    {u : m → ℝ} {v : n → ℝ} {vstar : OpenSimplex n}
    (huv : IsMatrixScaling A r c u v)
    (hA : A.IsPositive)
    (hr : ∀ i, 0 < r i)
    (hc : ∀ k, 0 < c k)
    (hvstar : IsFixedPt (normalizedSinkhornSweep A r c hA hr hc) vstar) :
    diagonal u * A * diagonal v =
      diagonal (sinkhornHalfStep A r vstar.val) * A * diagonal vstar.val := by
  obtain ⟨hu, hv, hrow, hcol⟩ := huv
  have hpos : ∀ z : n → ℝ, (∀ k, 0 < z k) → ∀ i, 0 < (A *ᵥ z) i := fun _ hz =>
    Matrix.IsPositive.mulVec_pos hA hz
  have hP : ∀ (x : m → ℝ) (y : n → ℝ) i k, (diagonal x * A * diagonal y) i k = x i * A i k * y k :=
    fun x y i k => by rw [mul_diagonal, diagonal_mul]
  -- the row equations give `u = r ⊘ (A v)`
  have hu_eq : u = sinkhornHalfStep A r v := funext fun i => by
    have h := congrFun hrow i
    simp only [mulVec, dotProduct, hP, Pi.one_apply, mul_one] at h
    rw [sinkhornHalfStep_apply, ← h, eq_div_iff (hpos v hv i).ne']
    simp only [mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  -- the column equations give `v = c ⊘ (Aᵀ u)`, that is, `v = S(v)`
  have hv_eq : v = sinkhornHalfStep Aᵀ c u := funext fun k => by
    have h := congrFun hcol k
    simp only [vecMul, dotProduct, hP, Pi.one_apply, one_mul] at h
    rw [sinkhornHalfStep_apply, ← h, eq_div_iff (show (Aᵀ *ᵥ u) k ≠ 0 from
      (Finset.sum_pos (fun i _ => mul_pos (hA i k) (hu i)) Finset.univ_nonempty).ne')]
    simp only [mulVec, dotProduct, transpose_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  -- `v / ‖v‖₁` is a fixed point of the normalized sweep, since `S` is positively homogeneous
  set α := ∑ k, v k
  have hα : 0 < α := Finset.sum_pos (fun k _ => hv k) Finset.univ_nonempty
  have hS : sinkhornSweep A r c (α⁻¹ • v) = α⁻¹ • v := by
    have h : r / (A *ᵥ (α⁻¹ • v)) = α • u := by
      rw [mulVec_smul, hu_eq]
      ext i
      simp only [sinkhornHalfStep_apply, Pi.div_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hα.ne', (hpos v hv i).ne']
    simp only [sinkhornSweep, sinkhornHalfStep]
    rw [h, mulVec_smul]
    conv_rhs => rw [hv_eq]
    ext k
    simp only [sinkhornHalfStep_apply, Pi.div_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hα.ne',
      (Finset.sum_pos (fun i _ => mul_pos (hA i k) (hu i)) Finset.univ_nonempty).ne']
  have hsum : ∑ k, (α⁻¹ • v) k = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hα.ne'
  let w : OpenSimplex n := ⟨α⁻¹ • v, fun k => mul_pos (inv_pos.2 hα) (hv k), hsum⟩
  have hw : IsFixedPt (normalizedSinkhornSweep A r c hA hr hc) w := OpenSimplex.ext <| by
    change (∑ k, sinkhornSweep A r c (α⁻¹ • v) k)⁻¹ • sinkhornSweep A r c (α⁻¹ • v) = α⁻¹ • v
    rw [hS, hsum, inv_one, one_smul]
  -- so `v = α v⋆` and `u = u⋆ / α`, and the factors cancel in `diag(u) A diag(v)`
  have hv' : v = α • vstar.val := by
    have h := congrArg OpenSimplex.val
      ((existsUnique_isFixedPt_normalizedSinkhornSweep hA hr hc).unique hw hvstar)
    change α⁻¹ • v = vstar.val at h
    rw [← h, smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
  ext i k
  rw [hP, hP, hu_eq, hv']
  simp only [sinkhornHalfStep_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul]
  field_simp [hα.ne', (hpos _ vstar.pos i).ne']

end MatrixScaling

/-! ## Entropic regularization -/

section Entropic

/-- The **Gibbs kernel** `exp (-C / ε)` of a cost matrix `C`, with the exponential entrywise. -/
noncomputable def gibbsKernel (C : Matrix m n ℝ) (ε : ℝ) : Matrix m n ℝ :=
  of fun i k => exp (-C i k / ε)

/- Proof sketch: The exponential is positive. -/
/-- A Gibbs kernel has positive entries.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.10(iii). -/
theorem gibbsKernel_pos (C : Matrix m n ℝ) (ε : ℝ) (i : m) (k : n) :
    0 < gibbsKernel C ε i k :=
  exp_pos _

/-- The **largest cross-difference** `δ_C = max_{i,j,k,l} (C_{jk} + C_{il} - C_{ik} - C_{jl})` of
a cost matrix: the largest change of cost when two routes exchange their destinations, the
additive counterpart of `maxCrossRatio`. -/
noncomputable def maxCrossDiff (C : Matrix m n ℝ) : ℝ :=
  ⨆ (i : m) (j : m) (k : n) (l : n), C j k + C i l - C i k - C j l

/- Proof sketch: The terms with $i = j$ vanish, so the maximum is at least $0$. -/
/-- The largest cross-difference is nonnegative.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.10(iii). -/
theorem maxCrossDiff_nonneg (C : Matrix m n ℝ) :
    0 ≤ maxCrossDiff C :=
  Real.iSup_nonneg fun i => Real.iSup_nonneg' ⟨i, Real.iSup_nonneg fun k => Real.iSup_nonneg
    fun l => le_of_eq (by ring)⟩

variable [Finite m] [Fintype n] [Nonempty m] [Nonempty n]

/- Proof sketch: The kernel is positive (`gibbsKernel_pos`). By Birkhoff's diameter formula
(`projectiveDiam_eq_log_maxCrossRatio`), $\operatorname{diam}_{H}(A) = \log \Phi(A)$
(`maxCrossRatio`). Here $\dfrac{a_{ik} a_{jl}}{a_{jk} a_{il}} = \exp\bigl((C_{jk} + C_{il} - C_{ik}
- C_{jl}) / \varepsilon\bigr)$, and $\exp$ is increasing, so $\Phi(A) = \exp(\delta_C /
\varepsilon)$. -/
/-- **Projective diameter of a Gibbs kernel**: `diam_H (exp (-C / ε)) = δ_C / ε`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.10(iii). -/
theorem projectiveDiam_gibbsKernel (C : Matrix m n ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    (gibbsKernel C ε).projectiveDiam = maxCrossDiff C / ε := by
  set A := gibbsKernel C ε
  -- each cross-ratio of `A` is `exp` of a cross-difference of `C` over `ε`
  have hratio : ∀ i j k l, A i k * A j l / (A j k * A i l) =
      exp ((C j k + C i l - C i k - C j l) / ε) := fun i j k l => by
    simp only [A, gibbsKernel, of_apply, ← exp_add, ← exp_sub]
    congr 1
    ring
  have hD : ∀ i j k l, C j k + C i l - C i k - C j l ≤ maxCrossDiff C := fun i j k l =>
    le_ciSup_of_le (Set.finite_range _).bddAbove i <|
      le_ciSup_of_le (Set.finite_range _).bddAbove j <|
        le_ciSup_of_le (Set.finite_range _).bddAbove k <|
          le_ciSup (Set.finite_range fun l => C j k + C i l - C i k - C j l).bddAbove l
  have hΦ : ∀ i j k l, exp ((C j k + C i l - C i k - C j l) / ε) ≤ A.maxCrossRatio :=
    fun i j k l => (hratio i j k l).symm.trans_le (le_maxCrossRatio A i j k l)
  have hΦ0 : 0 < A.maxCrossRatio :=
    zero_lt_one.trans_le (one_le_maxCrossRatio (gibbsKernel_pos C ε))
  -- `diam_H(A) = log Φ(A)` and `exp` is increasing, so `Φ(A) = exp (δ_C / ε)`
  rw [projectiveDiam_eq_log_maxCrossRatio (gibbsKernel_pos C ε)]
  apply le_antisymm
  · rw [log_le_iff_le_exp hΦ0]
    refine maxCrossRatio_le (exp_pos _).le fun i j k l => ?_
    rw [hratio]
    exact exp_le_exp.2 (div_le_div_of_nonneg_right (hD i j k l) hε.le)
  · rw [div_le_iff₀ hε]
    refine ciSup_le fun i => ciSup_le fun j => ciSup_le fun k => ciSup_le fun l => ?_
    rw [← div_le_iff₀ hε]
    exact (le_log_iff_exp_le hΦ0).2 (hΦ i j k l)

/- Proof sketch: $\kappa(A) = \tanh(\operatorname{diam}_{H}(A) / 4)$ and
`projectiveDiam_gibbsKernel`. -/
/-- **Contraction factor of a Gibbs kernel**: `κ(exp (-C / ε))² = tanh² (δ_C / (4ε))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.10(iv). -/
theorem birkhoffCoeff_gibbsKernel_sq (C : Matrix m n ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    (gibbsKernel C ε).birkhoffCoeff ^ 2 = tanh (maxCrossDiff C / (4 * ε)) ^ 2 := by
  rw [birkhoffCoeff, projectiveDiam_gibbsKernel C hε, div_div, mul_comm ε 4]

/- Proof sketch: By `birkhoffCoeff_gibbsKernel_sq` the factor is $\tanh^2(\delta_C / (4
\varepsilon))$. Since $\delta_C \ge 0$ (`maxCrossDiff_nonneg`), $\delta_C / (4 \varepsilon) \ge 0$
decreases in $\varepsilon$, and $\tanh^2$ is increasing on $[0, \infty)$. -/
/-- The contraction factor of a Gibbs kernel is nonincreasing in the regularization parameter.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.10(iv). -/
theorem antitoneOn_birkhoffCoeff_gibbsKernel_sq (C : Matrix m n ℝ) :
    AntitoneOn (fun ε => (gibbsKernel C ε).birkhoffCoeff ^ 2) (Set.Ioi 0) := by
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  simp only [birkhoffCoeff_gibbsKernel_sq C ha, birkhoffCoeff_gibbsKernel_sq C hb]
  have hδ := maxCrossDiff_nonneg C
  -- `0 ≤ δ_C / (4b) ≤ δ_C / (4a)`, and `tanh` is increasing with `tanh 0 = 0`
  have hx : 0 ≤ maxCrossDiff C / (4 * b) := by positivity
  have hxy : maxCrossDiff C / (4 * b) ≤ maxCrossDiff C / (4 * a) :=
    div_le_div_of_nonneg_left hδ (by positivity) (by linarith)
  exact pow_le_pow_left₀ (tanh_zero.symm.trans_le (Real.tanh_strictMono.monotone hx))
    (Real.tanh_strictMono.monotone hxy) 2

/- Proof sketch: By `birkhoffCoeff_gibbsKernel_sq`, the factor is $\tanh^2(\delta_C / (4
\varepsilon))$, $\delta_C / (4 \varepsilon) \to 0$, and $\tanh$ is continuous with $\tanh 0 = 0$. -/
/-- The contraction factor of a Gibbs kernel tends to `0` as the regularization parameter grows.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.10(iv). -/
theorem tendsto_birkhoffCoeff_gibbsKernel_sq_atTop (C : Matrix m n ℝ) :
    Tendsto (fun ε => (gibbsKernel C ε).birkhoffCoeff ^ 2) atTop (𝓝 0) := by
  -- `tanh = sinh / cosh` is continuous
  have hcont : Continuous tanh := by
    rw [show tanh = fun x => sinh x / cosh x from funext tanh_eq_sinh_div_cosh]
    exact continuous_sinh.div continuous_cosh fun x => (cosh_pos x).ne'
  have h : Tendsto (fun ε => tanh (maxCrossDiff C / (4 * ε)) ^ 2) atTop (𝓝 (tanh 0 ^ 2)) :=
    ((hcont.tendsto 0).comp (tendsto_const_nhds.div_atTop
      (tendsto_id.const_mul_atTop four_pos))).pow 2
  rw [tanh_zero, sq, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ε hε
  exact (birkhoffCoeff_gibbsKernel_sq C hε).symm

/- Proof sketch: By `birkhoffCoeff_gibbsKernel_sq`, the factor is $\tanh^2(\delta_C / (4
\varepsilon))$, $\delta_C / (4 \varepsilon) \to +\infty$, and $\tanh t = (1 - e^{-2t}) /
(1 + e^{-2t}) \to 1$ as $t \to +\infty$. -/
/-- If the largest cross-difference is positive, the contraction factor of a Gibbs kernel tends
to `1` as the regularization parameter tends to `0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.10(iv). -/
theorem tendsto_birkhoffCoeff_gibbsKernel_sq_nhdsGT_zero {C : Matrix m n ℝ}
    (hC : 0 < maxCrossDiff C) :
    Tendsto (fun ε => (gibbsKernel C ε).birkhoffCoeff ^ 2) (𝓝[>] 0) (𝓝 1) := by
  -- `tanh t = (1 - e^{-2t}) / (1 + e^{-2t}) → 1` as `t → +∞`
  have htanh : Tendsto tanh atTop (𝓝 1) := by
    have h : Tendsto (fun t => (1 - exp (-t) ^ 2) / (1 + exp (-t) ^ 2)) atTop
        (𝓝 ((1 - 0 ^ 2) / (1 + 0 ^ 2))) :=
      (tendsto_const_nhds.sub (tendsto_exp_neg_atTop_nhds_zero.pow 2)).div
        (tendsto_const_nhds.add (tendsto_exp_neg_atTop_nhds_zero.pow 2)) (by norm_num)
    rw [show ((1 : ℝ) - 0 ^ 2) / (1 + 0 ^ 2) = 1 by norm_num] at h
    refine h.congr fun t => ?_
    have h1 : exp t * exp (-t) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    rw [tanh_eq, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-2 * exp (-t)) * h1
  -- `δ_C / (4ε) → +∞` as `ε → 0⁺`
  have hlim : Tendsto (fun ε => maxCrossDiff C / (4 * ε)) (𝓝[>] 0) atTop :=
    (tendsto_inv_nhdsGT_zero.const_mul_atTop (div_pos hC four_pos)).congr fun ε => by ring
  have h := (htanh.comp hlim).pow 2
  rw [one_pow] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (birkhoffCoeff_gibbsKernel_sq C hε).symm

/- Proof sketch: By `birkhoffCoeff_gibbsKernel_sq`, the factor is $\tanh^2 0 = 0$. -/
/-- If the largest cross-difference is zero, the contraction factor of every Gibbs kernel is zero.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.10(iv). -/
theorem birkhoffCoeff_gibbsKernel_sq_eq_zero {C : Matrix m n ℝ} {ε : ℝ}
    (hC : maxCrossDiff C = 0)
    (hε : 0 < ε) :
    (gibbsKernel C ε).birkhoffCoeff ^ 2 = 0 := by
  rw [birkhoffCoeff_gibbsKernel_sq C hε, hC, zero_div, tanh_zero, sq, mul_zero]

end Entropic

end Sinkhorn
