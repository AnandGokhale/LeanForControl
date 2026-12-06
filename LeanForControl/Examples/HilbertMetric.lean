import LeanForControl.Analysis.FixedPoint
import LeanForControl.MatrixAlgebra.Complexify
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Examples: Hilbert's projective metric

Results on Hilbert's projective metric that the rest of the library does not use (they have no
blueprint nodes; a result that becomes useful is moved to the main library):

* **Hilbert's projective distance and Birkhoff's theorem.**  Hilbert's projective distance
  `hilbertDist x y = log (max_i xᵢ/yᵢ / min_j xⱼ/yⱼ)` between positive vectors of `ℝ^ι`, `ι`
  finite.  It depends only on the rays through `x` and `y`; on the open simplex `OpenSimplex ι`,
  which meets every ray once, it is a complete metric.  For a matrix `A` with positive entries
  this file also defines

  * `Matrix.maxCrossRatio A`, the largest cross-ratio `Φ(A)` of the entries of `A`;
  * `Matrix.projectiveDiam A`, the Hilbert diameter of the image of the positive orthant;
  * `Matrix.birkhoffCoeff A = tanh (projectiveDiam A / 4)`, Birkhoff's contraction coefficient;

  and states Birkhoff's contraction theorem: `A` contracts `hilbertDist` by the factor
  `birkhoffCoeff A`, which is `< 1` by Mathlib's `Real.tanh_lt_one`.  The simplex itself is
  stated as the two hypotheses `∀ i, 0 ≤ x i` and `∑ i, x i = 1` (Mathlib's `stdSimplex` is
  deprecated).
* **Perron's theorem for positive matrices.**  The power iteration `T(x) = A x / ‖A x‖₁` maps the
  simplex into the open simplex and is a contraction there for Hilbert's projective distance,
  with Birkhoff's coefficient `birkhoffCoeff A` as factor.  Banach's theorem gives the positive
  eigenpair `(x⋆, λ⋆)`, the convergence of the power iteration, and Perron's theorem: `λ⋆` is
  positive, algebraically simple and strictly dominant, and its right and left eigenspaces are
  spanned by positive vectors.  Complex eigenvalues are eigenpairs of `A.complexify`; algebraic
  multiplicity is the root multiplicity in the characteristic polynomial.
* **The Sinkhorn iteration.**  The matrix-scaling problem (`IsMatrixScaling`) asks for positive
  `u`, `v` such that `diag(u) A diag(v)` has row sums `r` and column sums `c`.  Each Sinkhorn
  half-step `u ← r ⊘ (A v)` (`sinkhornHalfStep`) is Lipschitz for Hilbert's distance with
  constant `birkhoffCoeff A`, so the normalized sweep is a contraction of the open simplex with
  factor `birkhoffCoeff A ^ 2`.  For the Gibbs kernel `exp (-C / ε)` (`gibbsKernel`) the factor is
  `tanh² (maxCrossDiff C / (4ε))`.
-/

section HilbertMetric

open Real Matrix

/-! ## Hilbert's projective distance -/

section HilbertDist

variable {ι : Type*}

/-- **Hilbert's projective distance** between positive vectors `x, y`,
`log (max_i xᵢ/yᵢ / min_j xⱼ/yⱼ)`. -/
noncomputable def hilbertDist (x y : ι → ℝ) : ℝ :=
  log ((⨆ i, x i / y i) / ⨅ j, x j / y j)

/- Proof sketch: The logarithm is increasing, so it maps the largest and the smallest ratio $x_i /
y_i$ to the largest and the smallest log-ratio, and it turns their quotient into a difference. -/
/-- Hilbert's distance between positive vectors is the oscillation `max - min` of the log-ratios
`log (xᵢ / yᵢ)`. -/
theorem hilbertDist_eq_iSup_sub_iInf [Finite ι] {x y : ι → ℝ}
    (hx : ∀ i, 0 < x i)
    (hy : ∀ i, 0 < y i) :
    hilbertDist x y = (⨆ i, log (x i / y i)) - ⨅ i, log (x i / y i) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [hilbertDist]
  have hr : ∀ i, 0 < x i / y i := fun i => div_pos (hx i) (hy i)
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := fun i => x i / y i)
  obtain ⟨j₀, hj₀⟩ := exists_eq_ciInf_of_finite (f := fun i => x i / y i)
  have hsup : ⨆ i, log (x i / y i) = log (x i₀ / y i₀) :=
    le_antisymm (ciSup_le fun i => log_le_log (hr i)
        ((le_ciSup (Set.finite_range fun i => x i / y i).bddAbove i).trans hi₀.ge))
      (le_ciSup (Set.finite_range fun i => log (x i / y i)).bddAbove i₀)
  have hinf : ⨅ i, log (x i / y i) = log (x j₀ / y j₀) :=
    le_antisymm (ciInf_le (Set.finite_range fun i => log (x i / y i)).bddBelow j₀)
      (le_ciInf fun i => log_le_log (hr j₀)
        (hj₀.le.trans (ciInf_le (Set.finite_range fun i => x i / y i).bddBelow i)))
  rw [hilbertDist, ← hi₀, ← hj₀, hsup, hinf, log_div (hr i₀).ne' (hr j₀).ne']

/- Proof sketch: $\log(y_i / x_i) = -\log(x_i / y_i)$, so the largest log-ratio of $(y, x)$ is minus
the smallest one of $(x, y)$, and conversely; conclude with `hilbertDist_eq_iSup_sub_iInf`. -/
/-- Hilbert's distance is symmetric on positive vectors. -/
theorem hilbertDist_comm [Finite ι] {x y : ι → ℝ}
    (hx : ∀ i, 0 < x i)
    (hy : ∀ i, 0 < y i) :
    hilbertDist x y = hilbertDist y x := by
  have h : ∀ i, log (y i / x i) = -log (x i / y i) := fun i => by rw [← log_inv, inv_div]
  have hsup : ⨆ i, -log (x i / y i) = -⨅ i, log (x i / y i) := by
    rw [iInf, ← Real.sSup_neg, iSup]
    congr 1
    ext t
    simp [neg_eq_iff_eq_neg]
  have hinf : ⨅ i, -log (x i / y i) = -⨆ i, log (x i / y i) := by
    rw [iSup, ← Real.sInf_neg, iInf]
    congr 1
    ext t
    simp [neg_eq_iff_eq_neg]
  rw [hilbertDist_eq_iSup_sub_iInf hx hy, hilbertDist_eq_iSup_sub_iInf hy hx]
  simp only [h, hsup, hinf]
  ring

/- Proof sketch: If every ratio $x_j / y_j$ were below $1$, then $\sum_j x_j < \sum_j y_j$; so the
largest log-ratio is nonnegative, and likewise the smallest one is nonpositive. Hence every
log-ratio lies between $-d_{H}(x, y)$ and $d_{H}(x, y)$ by `hilbertDist_eq_iSup_sub_iInf`. -/
/-- For positive vectors with equal sums, each log-ratio `log xᵢ - log yᵢ` is bounded in absolute
value by Hilbert's distance. -/
theorem abs_log_sub_log_le_hilbertDist [Fintype ι] {x y : ι → ℝ}
    (hx : ∀ i, 0 < x i)
    (hy : ∀ i, 0 < y i)
    (hsum : ∑ i, x i = ∑ i, y i)
    (i : ι) :
    |log (x i) - log (y i)| ≤ hilbertDist x y := by
  have hbdd : BddAbove (Set.range fun j => log (x j / y j)) := (Set.finite_range _).bddAbove
  have hbdd' : BddBelow (Set.range fun j => log (x j / y j)) := (Set.finite_range _).bddBelow
  have hsup : 0 ≤ ⨆ j, log (x j / y j) := by
    by_contra h
    have : ∑ j, x j < ∑ j, y j := Finset.sum_lt_sum_of_nonempty ⟨i, Finset.mem_univ i⟩ fun j _ => by
      have := (le_ciSup hbdd j).trans_lt (not_le.1 h)
      rwa [log_neg_iff (div_pos (hx j) (hy j)), div_lt_one (hy j)] at this
    linarith
  have hinf : ⨅ j, log (x j / y j) ≤ 0 := by
    by_contra h
    have : ∑ j, y j < ∑ j, x j := Finset.sum_lt_sum_of_nonempty ⟨i, Finset.mem_univ i⟩ fun j _ => by
      have := (not_le.1 h).trans_le (ciInf_le hbdd' j)
      rwa [log_pos_iff (div_pos (hx j) (hy j)).le, one_lt_div (hy j)] at this
    linarith
  rw [hilbertDist_eq_iSup_sub_iInf hx hy, ← log_div (hx i).ne' (hy i).ne', abs_le]
  constructor <;> linarith [le_ciSup hbdd i, ciInf_le hbdd' i]

end HilbertDist

/-! ## The open simplex -/

/-- The **open simplex**: the positive vectors of `ℝ^ι` whose entries sum to `1`, the relative
interior of the simplex.  Its distance is Hilbert's (`OpenSimplex.dist_eq`). -/
structure OpenSimplex (ι : Type*) [Fintype ι] where
  /-- The underlying vector. -/
  val : ι → ℝ
  /-- Its entries are positive. -/
  pos : ∀ i, 0 < val i
  /-- Its entries sum to `1`. -/
  sum_eq_one : ∑ i, val i = 1

section Metric

variable {ι : Type*}

noncomputable instance [Fintype ι] : MetricSpace (OpenSimplex ι) where
  dist x y := hilbertDist x.val y.val
  -- every ratio `xᵢ / xᵢ` is `1`
  dist_self x := by
    simp [hilbertDist_eq_iSup_sub_iInf x.pos x.pos, div_self (x.pos _).ne']
  -- `log (yᵢ / xᵢ) = -log (xᵢ / yᵢ)` exchanges the largest and the smallest log-ratio
  dist_comm x y := hilbertDist_comm x.pos y.pos
  -- `d_H(x, y)` is the oscillation `max - min` of `log x - log y`, which is subadditive
  dist_triangle x y z := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · simpa using x.sum_eq_one
    have h : ∀ i, log (x.val i / z.val i) = log (x.val i / y.val i) + log (y.val i / z.val i) :=
      fun i => by
        rw [← log_mul (div_pos (x.pos i) (y.pos i)).ne' (div_pos (y.pos i) (z.pos i)).ne',
          div_mul_div_cancel₀ (y.pos i).ne']
    have hsup := ciSup_le fun i => add_le_add
      (le_ciSup (Set.finite_range fun i => log (x.val i / y.val i)).bddAbove i)
      (le_ciSup (Set.finite_range fun i => log (y.val i / z.val i)).bddAbove i)
    have hinf := le_ciInf fun i => add_le_add
      (ciInf_le (Set.finite_range fun i => log (x.val i / y.val i)).bddBelow i)
      (ciInf_le (Set.finite_range fun i => log (y.val i / z.val i)).bddBelow i)
    change hilbertDist x.val z.val ≤ hilbertDist x.val y.val + hilbertDist y.val z.val
    rw [hilbertDist_eq_iSup_sub_iInf x.pos z.pos, hilbertDist_eq_iSup_sub_iInf x.pos y.pos,
      hilbertDist_eq_iSup_sub_iInf y.pos z.pos]
    simp only [h]
    linarith
  -- `d_H(x, y) = 0` forces `log xᵢ = log yᵢ`, since both sum to `1`
  eq_of_dist_eq_zero {x y} h := by
    obtain ⟨x, hx, hx1⟩ := x
    obtain ⟨y, hy, hy1⟩ := y
    obtain rfl : x = y := funext fun i => log_injOn_pos (hx i) (hy i) <| sub_eq_zero.1 <|
      abs_nonpos_iff.1 <| (abs_log_sub_log_le_hilbertDist hx hy (hx1.trans hy1.symm) i).trans h.le
    rfl

/- Proof sketch: The other two fields are propositions. -/
/-- Two points of the open simplex with the same underlying vector are equal. -/
theorem OpenSimplex.ext [Fintype ι] {x y : OpenSimplex ι}
    (h : x.val = y.val) :
    x = y := by
  obtain ⟨x, _, _⟩ := x
  obtain ⟨y, _, _⟩ := y
  cases h
  rfl

/- Proof sketch: By definition. -/
/-- The distance of the open simplex is Hilbert's projective distance. -/
theorem OpenSimplex.dist_eq [Fintype ι] (x y : OpenSimplex ι) :
    dist x y = hilbertDist x.val y.val :=
  rfl

/- Proof sketch: $d_{H}$ is a metric on $\mathring{\Delta}_n$: by `hilbertDist_eq_iSup_sub_iInf`,
$d_{H}(x, y)$ is the oscillation $\max - \min$ of $\log x - \log y$, so $d_{H}(x, x) = 0$, it is
symmetric (`hilbertDist_comm`), and the triangle inequality holds because the maximum is subadditive
and the minimum is superadditive. Since points of the simplex have equal sums, $|\log x_k - \log
y_k| \le d_{H}(x, y)$ for every $k$ (`abs_log_sub_log_le_hilbertDist`); hence $d_{H}(x, y) = 0$
forces $x = y$. For completeness, the log coordinates $\Lambda(x) = (\log x_1, \dots, \log x_n)$
satisfy $\|\Lambda(x) - \Lambda(y)\|_\infty \le d_{H}(x, y) \le 2 \|\Lambda(x) -
\Lambda(y)\|_\infty$, so $\Lambda$ is a uniform embedding of $\mathring{\Delta}_n$ into
$(\mathbb{R}^n, \|\cdot\|_\infty)$. Its image $\{\xi : \sum_k e^{\xi_k} = 1\}$ is closed, hence
complete. -/
/-- **Birkhoff's contraction theorem**, completeness: the open simplex with Hilbert's projective
distance is a complete metric space.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 1.17(i). -/
instance OpenSimplex.completeSpace [Fintype ι] : CompleteSpace (OpenSimplex ι) := by
  -- the log coordinates embed the open simplex into `ℝ^ι` with the sup-norm, bi-Lipschitz
  let F : OpenSimplex ι → (ι → ℝ) := fun x i => log (x.val i)
  have hF : IsUniformInducing F := by
    refine (AntilipschitzWith.of_le_mul_dist (K := 2) fun x y => ?_).isUniformInducing
      (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).uniformContinuous
    · rcases isEmpty_or_nonempty ι with hι | hι
      · simpa using x.sum_eq_one
      have h : ∀ i, |log (x.val i / y.val i)| ≤ dist (F x) (F y) := fun i => by
        rw [log_div (x.pos i).ne' (y.pos i).ne', ← Real.dist_eq]
        exact dist_le_pi_dist (F x) (F y) i
      have hsup := ciSup_le fun i => (le_abs_self _).trans (h i)
      have hinf := le_ciInf fun i => neg_le_of_abs_le (h i)
      rw [OpenSimplex.dist_eq, hilbertDist_eq_iSup_sub_iInf x.pos y.pos]
      push_cast
      linarith
    · rw [NNReal.coe_one, one_mul]
      exact (dist_pi_le_iff dist_nonneg).2 fun i => abs_log_sub_log_le_hilbertDist x.pos y.pos
        (x.sum_eq_one.trans y.sum_eq_one.symm) i
  -- its image is the closed set `{ξ | ∑ exp ξᵢ = 1}`
  have hrange : Set.range F = {ξ | ∑ i, exp (ξ i) = 1} := by
    ext ξ
    constructor
    · rintro ⟨x, rfl⟩
      simp [F, exp_log (x.pos _), x.sum_eq_one]
    · intro h
      exact ⟨⟨fun i => exp (ξ i), fun i => exp_pos _, h⟩, funext fun i => log_exp _⟩
  rw [completeSpace_iff_isComplete_range hF, hrange]
  exact (isClosed_eq (by fun_prop) continuous_const).isComplete

end Metric

/-! ## Invariance properties -/

section Invariance

variable {ι : Type*}

/- Proof sketch: Every ratio is multiplied by $\alpha / \beta$, so are the maximum and the minimum,
and the factor cancels in their quotient. -/
/-- **Scale invariance**: Hilbert's distance depends only on the rays through `x` and `y`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.3, (1.16). -/
theorem hilbertDist_smul_smul {α β : ℝ}
    (hα : 0 < α)
    (hβ : 0 < β)
    (x y : ι → ℝ) :
    hilbertDist (α • x) (β • y) = hilbertDist x y := by
  have hαβ : 0 < α / β := div_pos hα hβ
  have h : ∀ i, (α • x) i / (β • y) i = α / β * (x i / y i) := fun i => by
    simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_comm]
  simp only [hilbertDist, h, ← Real.mul_iSup_of_nonneg hαβ.le, ← Real.mul_iInf_of_nonneg hαβ.le,
    mul_div_mul_left _ _ hαβ.ne']

/- Proof sketch: $(\gamma_i x_i) / (\gamma_i y_i) = x_i / y_i$ for every $i$. -/
/-- **Diagonal isometry**: a positive diagonal matrix preserves Hilbert's distance.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.3, (1.17). -/
theorem hilbertDist_diagonal_mulVec [Fintype ι] [DecidableEq ι] {γ : ι → ℝ}
    (hγ : ∀ i, 0 < γ i)
    (x y : ι → ℝ) :
    hilbertDist (diagonal γ *ᵥ x) (diagonal γ *ᵥ y) = hilbertDist x y := by
  simp only [hilbertDist, mulVec_diagonal, mul_div_mul_left _ _ (hγ _).ne']

/- Proof sketch: $(1/x_i) / (1/y_i) = y_i / x_i$, so the left side is $d_{H}(y, x)$, which equals
$d_{H}(x, y)$ by symmetry of $d_{H}$ on positive vectors (`hilbertDist_comm`). -/
/-- **Reciprocal isometry**: entrywise inversion preserves Hilbert's distance between positive
vectors.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.3, (1.18). -/
theorem hilbertDist_one_div [Finite ι] {x y : ι → ℝ}
    (hx : ∀ i, 0 < x i)
    (hy : ∀ i, 0 < y i) :
    hilbertDist (1 / x) (1 / y) = hilbertDist x y := by
  rw [hilbertDist_comm hx hy]
  simp only [hilbertDist, Pi.div_apply, Pi.one_apply, one_div, inv_div_inv]

/- Proof sketch: $\gamma \oslash x = \operatorname{diag}(\gamma)(\mathbb{1}_q \oslash x)$: compose
the reciprocal isometry `hilbertDist_one_div` with the diagonal isometry
`hilbertDist_diagonal_mulVec`. -/
/-- Entrywise division of a positive vector `γ` by positive vectors preserves Hilbert's distance.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.3. -/
theorem hilbertDist_div [Finite ι] {γ x y : ι → ℝ}
    (hγ : ∀ i, 0 < γ i)
    (hx : ∀ i, 0 < x i)
    (hy : ∀ i, 0 < y i) :
    hilbertDist (γ / x) (γ / y) = hilbertDist x y := by
  cases nonempty_fintype ι
  classical
  have h : ∀ z : ι → ℝ, γ / z = diagonal γ *ᵥ (1 / z) := fun z => funext fun i => by
    simp [mulVec_diagonal, div_eq_mul_inv]
  rw [h, h, hilbertDist_diagonal_mulVec hγ, hilbertDist_one_div hx hy]

end Invariance

/-! ## Weight-change and log-mean bounds -/

section LogMean

variable {ι : Type*}

/- Proof sketch: With $\tanh t = (e^{t} - e^{-t}) / (e^{t} + e^{-t})$, cross-multiplying turns
$\tanh x \le \tanh y$ into $e^{x - y} \le e^{y - x}$, true for $x \le y$. -/
/-- The hyperbolic tangent is monotone. -/
theorem Real.tanh_monotone : Monotone tanh := by
  intro x y hxy
  rw [tanh_eq, tanh_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul (exp_le_exp.2 hxy) (exp_le_exp.2 (neg_le_neg hxy)) (exp_pos _).le
    (exp_pos _).le]

/- Proof sketch: Let $r_k = u_k / v_k$, with extreme values $r_{\min} \le r_{\max}$, so that
$d_{H}(u, v) = \log(r_{\max} / r_{\min})$ by `hilbertDist_eq_iSup_sub_iInf`. Since $\sum_k v_k =
\sum_k v_k r_k = 1$, $r_{\min} \le 1 \le r_{\max}$. If $r_{\min} = r_{\max}$, then $u = v$.
Otherwise the chord of the convex function $r \mapsto |r - 1|$ on $[r_{\min}, r_{\max}]$, weighted
by $v_k$ and summed, gives $\frac12 \|u - v\|_1 \le (r_{\max} - 1)(1 - r_{\min}) / (r_{\max} -
r_{\min})$. With $a = \sqrt{r_{\max}}$, $b = \sqrt{r_{\min}}$, this is at most $(a - b)/(a + b) =
\tanh\bigl(d_{H}(u, v) / 4\bigr)$, the gap being $(ab - 1)^2 / (a^2 - b^2) \ge 0$. -/
/-- **Weight-change bound**: for probability vectors `u, v` with positive entries, half their
`ℓ¹` distance is at most `tanh (hilbertDist u v / 4)`. -/
theorem half_sum_abs_sub_le_tanh_hilbertDist [Fintype ι] {u v : ι → ℝ}
    (hu : ∀ k, 0 < u k)
    (hv : ∀ k, 0 < v k)
    (hu1 : ∑ k, u k = 1)
    (hv1 : ∑ k, v k = 1) :
    (∑ k, |u k - v k|) / 2 ≤ tanh (hilbertDist u v / 4) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨k₀⟩⟩
  · simp at hu1
  have hbdd : BddAbove (Set.range fun k => log (u k / v k)) := (Set.finite_range _).bddAbove
  have hbdd' : BddBelow (Set.range fun k => log (u k / v k)) := (Set.finite_range _).bddBelow
  -- the ratios `uₖ / vₖ` lie in `[Q⁴, P⁴]`, where `P⁴` and `Q⁴` are the largest and the smallest
  -- ratio
  set P := exp ((⨆ k, log (u k / v k)) / 4) with hP
  set Q := exp ((⨅ k, log (u k / v k)) / 4) with hQ
  have hP0 : 0 < P := exp_pos _
  have hQ0 : 0 < Q := exp_pos _
  have hQP : Q ≤ P := exp_le_exp.2 <|
    div_le_div_of_nonneg_right ((ciInf_le hbdd' k₀).trans (le_ciSup hbdd k₀)) zero_le_four
  have hr : ∀ k, Q ^ 4 * v k ≤ u k ∧ u k ≤ P ^ 4 * v k := fun k => by
    rw [← le_div_iff₀ (hv k), ← div_le_iff₀ (hv k), hP, hQ, ← exp_nat_mul, ← exp_nat_mul,
      ← exp_log (div_pos (hu k) (hv k))]
    push_cast
    rw [mul_div_cancel₀ _ four_ne_zero, mul_div_cancel₀ _ four_ne_zero]
    exact ⟨exp_le_exp.2 (ciInf_le hbdd' k), exp_le_exp.2 (le_ciSup hbdd k)⟩
  -- `Q⁴ ≤ 1 ≤ P⁴`, since `∑ₖ vₖ = ∑ₖ uₖ = 1`
  have hQ1 : Q ^ 4 ≤ 1 := by
    have h := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => (hr k).1
    rwa [← Finset.mul_sum, hv1, hu1, mul_one] at h
  have hP1 : 1 ≤ P ^ 4 := by
    have h := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => (hr k).2
    rwa [← Finset.mul_sum, hv1, hu1, mul_one] at h
  -- `exp (d_H(u, v) / 4) = P / Q`
  have htanh : tanh (hilbertDist u v / 4) = (P ^ 2 - Q ^ 2) / (P ^ 2 + Q ^ 2) := by
    rw [hilbertDist_eq_iSup_sub_iInf hu hv, sub_div (⨆ k, log (u k / v k)), tanh_eq, neg_sub,
      exp_sub, exp_sub, ← hP, ← hQ]
    field_simp
  rw [htanh]
  rcases hQP.eq_or_lt with hQP | hQP
  · -- `P = Q` forces `Q⁴ = P⁴ = 1`, hence `u = v`
    have h : ∀ k, u k = v k := fun k => by
      obtain ⟨h₁, h₂⟩ := hr k
      rw [hQP, le_antisymm (hQP ▸ hQ1) hP1, one_mul] at h₁
      rw [le_antisymm (hQP ▸ hQ1) hP1, one_mul] at h₂
      exact le_antisymm h₂ h₁
    simp [h, hQP]
  · -- chord of `r ↦ |r - 1|` on `[Q⁴, P⁴]`, weighted by `vₖ` and summed
    have hchord : (P ^ 4 - Q ^ 4) * ∑ k, |u k - v k| ≤ 2 * (1 - Q ^ 4) * (P ^ 4 - 1) := by
      calc (P ^ 4 - Q ^ 4) * ∑ k, |u k - v k|
          = ∑ k, (P ^ 4 - Q ^ 4) * |u k - v k| := Finset.mul_sum _ _ _
        _ ≤ ∑ k, ((1 - Q ^ 4) * (P ^ 4 - Q ^ 4) * v k +
            (P ^ 4 + Q ^ 4 - 2) * (u k - Q ^ 4 * v k)) :=
          Finset.sum_le_sum fun k _ => by
            obtain ⟨h₁, h₂⟩ := hr k
            rcases le_total (u k) (v k) with h | h
            · rw [abs_of_nonpos (sub_nonpos.2 h)]
              nlinarith [mul_nonneg (sub_nonneg.2 h₁) (sub_nonneg.2 hP1)]
            · rw [abs_of_nonneg (sub_nonneg.2 h)]
              nlinarith [mul_nonneg (sub_nonneg.2 h₂) (sub_nonneg.2 hQ1)]
        _ = 2 * (1 - Q ^ 4) * (P ^ 4 - 1) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hu1, hv1]
          ring
    -- `(1 - Q⁴)(P⁴ - 1) / (P⁴ - Q⁴) ≤ (P² - Q²) / (P² + Q²)`, the gap being
    -- `(P²Q² - 1)² / (P⁴ - Q⁴) ≥ 0`
    rw [div_le_div_iff₀ two_pos (by positivity)]
    refine le_of_mul_le_mul_left ?_ (sub_pos.2 (pow_lt_pow_left₀ hQP hQ0.le two_ne_zero))
    nlinarith [sq_nonneg (P ^ 2 * Q ^ 2 - 1)]

/- Proof sketch: Let $f(s) = L_b(sz) - L_c(sz)$, so $f(0) = 0$ and $f(1) = L_b(z) - L_c(z)$.
Differentiating the logarithms, $f'(s) = \sum_k (u_k - v_k) z_k$ with $u_k = b_k e^{s z_k} / \sum_l
b_l e^{s z_l}$ and $v_k = c_k e^{s z_k} / \sum_l c_l e^{s z_l}$, two probability vectors with
$d_{H}(u, v) = d_{H}(b, c)$ by `hilbertDist_smul_smul` and `hilbertDist_diagonal_mulVec`. Since
$\sum_k (u_k - v_k) = 0$, with $m$ the midpoint of $\min z$ and $\max z$, $f'(s) = \sum_k (u_k -
v_k)(z_k - m) \le \frac12 \|u - v\|_1 (\max z - \min z)$, and `half_sum_abs_sub_le_tanh_hilbertDist`
bounds $\frac12 \|u - v\|_1$ by $\tanh\bigl(d_{H}(b, c) / 4\bigr)$. Conclude with the mean value
theorem on $[0, 1]$. -/
/-- **Log-mean bound**: changing the positive weights `b` to `c` moves the logarithmic mean
`log (∑ₖ bₖ exp zₖ / ∑ₖ bₖ)` by at most `tanh (hilbertDist b c / 4)` times the oscillation
`max z - min z`. -/
theorem log_sum_mul_exp_div_sub_le [Fintype ι] [Nonempty ι] {b c : ι → ℝ}
    (hb : ∀ k, 0 < b k)
    (hc : ∀ k, 0 < c k)
    (z : ι → ℝ) :
    log ((∑ k, b k * exp (z k)) / ∑ k, b k) - log ((∑ k, c k * exp (z k)) / ∑ k, c k) ≤
      tanh (hilbertDist b c / 4) * ((⨆ k, z k) - ⨅ k, z k) := by
  classical
  have hS : ∀ w : ι → ℝ, (∀ k, 0 < w k) → ∀ s, 0 < ∑ k, w k * exp (s * z k) := fun w hw s =>
    Finset.sum_pos (fun k _ => mul_pos (hw k) (exp_pos _)) Finset.univ_nonempty
  -- `s ↦ log ∑ₖ wₖ exp (s zₖ)` has derivative `∑ₖ uₖ zₖ`, `u` the normalized weights
  have hg : ∀ w : ι → ℝ, (∀ k, 0 < w k) → ∀ s, HasDerivAt
      (fun s => log (∑ k, w k * exp (s * z k)))
      (∑ k, w k * exp (s * z k) / (∑ l, w l * exp (s * z l)) * z k) s := by
    intro w hw s
    have h := (HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      (((hasDerivAt_id s).mul_const (z k)).exp).const_mul (w k)).log (hS w hw s).ne'
    convert h using 1
    · ext s
      simp
    · rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [id]
      ring
  -- mean value theorem on `[0, 1]` for `f(s) = log ∑ₖ bₖ exp (s zₖ) - log ∑ₖ cₖ exp (s zₖ)`, which
  -- differs from `L_b(sz) - L_c(sz)` by the constant `log ∑ₖ cₖ - log ∑ₖ bₖ`
  obtain ⟨s, -, hs⟩ := exists_hasDerivAt_eq_slope
    (fun s => log (∑ k, b k * exp (s * z k)) - log (∑ k, c k * exp (s * z k))) _ zero_lt_one
    (fun s _ => ((hg b hb s).sub (hg c hc s)).continuousAt.continuousWithinAt)
    (fun s _ => (hg b hb s).sub (hg c hc s))
  -- `L_b(z) - L_c(z) = (f(1) - f(0)) / (1 - 0)`
  have hf : log ((∑ k, b k * exp (z k)) / ∑ k, b k) -
      log ((∑ k, c k * exp (z k)) / ∑ k, c k) =
      ((log (∑ k, b k * exp (1 * z k)) - log (∑ k, c k * exp (1 * z k))) -
        (log (∑ k, b k * exp (0 * z k)) - log (∑ k, c k * exp (0 * z k)))) / (1 - 0) := by
    have h0 := hS b hb 0
    have h0' := hS c hc 0
    simp only [one_mul, zero_mul, exp_zero, mul_one, sub_zero, div_one] at h0 h0' ⊢
    rw [log_div (by simpa using (hS b hb 1).ne') h0.ne',
      log_div (by simpa using (hS c hc 1).ne') h0'.ne']
    ring
  rw [hf, ← hs]
  -- the derivative is `∑ₖ (uₖ - vₖ) zₖ` for two probability vectors `u, v`
  let u : ι → ℝ := fun k => b k * exp (s * z k) / ∑ l, b l * exp (s * z l)
  let v : ι → ℝ := fun k => c k * exp (s * z k) / ∑ l, c l * exp (s * z l)
  have hu1 : ∑ k, u k = 1 := by rw [← Finset.sum_div, div_self (hS b hb s).ne']
  have hv1 : ∑ k, v k = 1 := by rw [← Finset.sum_div, div_self (hS c hc s).ne']
  -- the exponential and normalizing factors cancel from the ratios
  have hd : hilbertDist u v = hilbertDist b c := by
    have h : ∀ w : ι → ℝ, (fun k => w k * exp (s * z k) / ∑ l, w l * exp (s * z l)) =
        (∑ l, w l * exp (s * z l))⁻¹ • (diagonal (fun k => exp (s * z k)) *ᵥ w) :=
      fun w => funext fun k => by
        simp only [Pi.smul_apply, mulVec_diagonal, smul_eq_mul]
        ring
    rw [show u = _ from h b, show v = _ from h c,
      hilbertDist_smul_smul (inv_pos.2 (hS b hb s)) (inv_pos.2 (hS c hc s)),
      hilbertDist_diagonal_mulVec fun k => exp_pos _]
  -- weight-change bound: `½ ‖u - v‖₁ ≤ tanh (d_H(b, c) / 4)`
  have hhalf := half_sum_abs_sub_le_tanh_hilbertDist
    (fun k => div_pos (mul_pos (hb k) (exp_pos _)) (hS b hb s))
    (fun k => div_pos (mul_pos (hc k) (exp_pos _)) (hS c hc s)) hu1 hv1
  rw [hd] at hhalf
  -- every `zₖ` is within half the oscillation of the midpoint `m` of `min z` and `max z`
  have hz : ∀ k, |z k - ((⨆ k, z k) + ⨅ k, z k) / 2| ≤ ((⨆ k, z k) - ⨅ k, z k) / 2 := fun k =>
    abs_le.2 ⟨by linarith [ciInf_le (Set.finite_range z).bddBelow k],
      by linarith [le_ciSup (Set.finite_range z).bddAbove k]⟩
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  -- `∑ₖ (uₖ - vₖ) = 0`, so `m` may be subtracted from `z`
  calc (∑ k, u k * z k) - ∑ k, v k * z k
      = ∑ k, (u k - v k) * (z k - ((⨆ k, z k) + ⨅ k, z k) / 2) := by
        simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hu1, hv1]
        ring
    _ ≤ ∑ k, |u k - v k| * (((⨆ k, z k) - ⨅ k, z k) / 2) := Finset.sum_le_sum fun k _ =>
        (le_abs_self _).trans (by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hz k) (abs_nonneg _))
    _ = (∑ k, |u k - v k|) / 2 * ((⨆ k, z k) - ⨅ k, z k) := by
        rw [← Finset.sum_mul]
        ring
    _ ≤ tanh (hilbertDist b c / 4) * ((⨆ k, z k) - ⨅ k, z k) :=
        mul_le_mul_of_nonneg_right hhalf
          (by linarith [abs_nonneg (z k₀ - ((⨆ k, z k) + ⨅ k, z k) / 2), hz k₀])

end LogMean

/-! ## Birkhoff's contraction coefficient -/

namespace Matrix

variable {m n : Type*} [Fintype n]

/-- The **largest cross-ratio** `Φ(A) = max_{i,j,k,l} a_ik a_jl / (a_jk a_il)` of the entries of a
matrix with positive entries. -/
noncomputable def maxCrossRatio (A : Matrix m n ℝ) : ℝ :=
  ⨆ i, ⨆ j, ⨆ k, ⨆ l, A i k * A j l / (A j k * A i l)

/-- The **projective diameter** of the image of a matrix with positive entries: the supremum of
the Hilbert distances `hilbertDist (A x) (A y)` over positive vectors `x, y`. -/
noncomputable def projectiveDiam (A : Matrix m n ℝ) : ℝ :=
  ⨆ (x : n → ℝ) (_ : ∀ k, 0 < x k) (y : n → ℝ) (_ : ∀ k, 0 < y k),
    hilbertDist (A *ᵥ x) (A *ᵥ y)

/-- **Birkhoff's contraction coefficient** `κ(A) = tanh (diam_H(A) / 4)` of a matrix with positive
entries.  It is `< 1` by Mathlib's `Real.tanh_lt_one`. -/
noncomputable def birkhoffCoeff (A : Matrix m n ℝ) : ℝ :=
  tanh (projectiveDiam A / 4)

/- Proof sketch: A term of a finite supremum is at most the supremum. -/
/-- Every cross-ratio of the entries of `A` is at most the largest one, `Φ(A)`. -/
theorem le_maxCrossRatio [Finite m] (A : Matrix m n ℝ) (i j : m) (k l : n) :
    A i k * A j l / (A j k * A i l) ≤ maxCrossRatio A :=
  le_ciSup_of_le (Set.finite_range _).bddAbove i <|
    le_ciSup_of_le (Set.finite_range _).bddAbove j <|
      le_ciSup_of_le (Set.finite_range _).bddAbove k <|
        le_ciSup (Set.finite_range fun l => A i k * A j l / (A j k * A i l)).bddAbove l

/- Proof sketch: The cross-ratios with $i = j$ and $k = l$ are $1$ (`le_maxCrossRatio`). -/
/-- For a matrix with positive entries, `Φ(A) ≥ 1`. -/
theorem one_le_maxCrossRatio [Finite m] [Nonempty m] [Nonempty n] {A : Matrix m n ℝ}
    (hA : ∀ i k, 0 < A i k) :
    1 ≤ maxCrossRatio A := by
  obtain ⟨i⟩ := ‹Nonempty m›
  obtain ⟨k⟩ := ‹Nonempty n›
  simpa [div_self (mul_pos (hA i k) (hA i k)).ne'] using le_maxCrossRatio A i i k k

/- Proof sketch: For rows $i, j$ and positive $x, y$, $Q_{ij}(x, y) = \dfrac{(Ax)_i (Ay)_j}{(Ay)_i
(Ax)_j} = \dfrac{\sum_{k,l} a_{ik} a_{jl} x_k y_l}{\sum_{k,l} a_{jk} a_{il} x_k y_l}$. A quotient of
positive sums is at most the largest quotient of corresponding summands, so $Q_{ij}(x, y) \le
\Phi(A)$ and $d_{H}(Ax, Ay) = \max_{i,j} \log Q_{ij}(x, y) \le \log \Phi(A)$. Conversely, for $i, j,
k, l$ attaining $\Phi(A)$, $x^\varepsilon = e_k + \varepsilon \mathbb{1}_n$ and $y^\varepsilon = e_l
+ \varepsilon \mathbb{1}_n$ give $Q_{ij}(x^\varepsilon, y^\varepsilon) \to \Phi(A)$ as $\varepsilon
\to 0^+$. -/
/-- **Birkhoff's contraction theorem**, the diameter: the projective diameter of the image of a
positive matrix is `log Φ(A)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 1.17(ii). -/
theorem projectiveDiam_eq_log_maxCrossRatio [Finite m] {A : Matrix m n ℝ}
    (hA : ∀ i k, 0 < A i k) :
    projectiveDiam A = log (maxCrossRatio A) := by
  classical
  rcases isEmpty_or_nonempty m with hm | hm
  · simp [projectiveDiam, maxCrossRatio, hilbertDist]
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [projectiveDiam, maxCrossRatio, hilbertDist, mulVec, dotProduct]
  have hΦ := one_le_maxCrossRatio hA
  have hpos : ∀ x : n → ℝ, (∀ k, 0 < x k) → ∀ i, 0 < (A *ᵥ x) i := fun x hx i =>
    Finset.sum_pos (fun k _ => mul_pos (hA i k) (hx k)) Finset.univ_nonempty
  -- `d_H(Ax, Ay) = max_{i,j} log Q_{ij}(x, y) ≤ log Φ(A)`: a quotient of positive double sums is
  -- at most the largest quotient of corresponding summands
  have hub : ∀ x : n → ℝ, (∀ k, 0 < x k) → ∀ y : n → ℝ, (∀ k, 0 < y k) →
      hilbertDist (A *ᵥ x) (A *ᵥ y) ≤ log (maxCrossRatio A) := by
    intro x hx y hy
    rw [hilbertDist_eq_iSup_sub_iInf (hpos x hx) (hpos y hy)]
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => log ((A *ᵥ x) i / (A *ᵥ y) i))
    obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := fun i => log ((A *ᵥ x) i / (A *ᵥ y) i))
    rw [← hi, ← hj, ← log_div (div_pos (hpos x hx i) (hpos y hy i)).ne'
      (div_pos (hpos x hx j) (hpos y hy j)).ne', div_div_div_eq,
      log_le_log_iff (div_pos (mul_pos (hpos x hx i) (hpos y hy j))
        (mul_pos (hpos y hy i) (hpos x hx j))) (by linarith),
      div_le_iff₀ (mul_pos (hpos y hy i) (hpos x hx j)), mul_comm ((A *ᵥ y) i)]
    simp only [mulVec, dotProduct]
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
    have := (div_le_iff₀ (mul_pos (hA j k) (hA i l))).1 (le_maxCrossRatio A i j k l)
    nlinarith [mul_pos (hx k) (hy l)]
  have h0 : 0 ≤ log (maxCrossRatio A) := log_nonneg hΦ
  -- so `diam_H(A) ≤ log Φ(A)`, and every `d_H(Ax, Ay)` is at most `diam_H(A)`
  have hdiam_le : projectiveDiam A ≤ log (maxCrossRatio A) :=
    Real.iSup_le (fun x => Real.iSup_le (fun hx => Real.iSup_le
      (fun y => Real.iSup_le (fun hy => hub x hx y hy) h0) h0) h0) h0
  have hle_diam : ∀ x : n → ℝ, (∀ k, 0 < x k) → ∀ y : n → ℝ, (∀ k, 0 < y k) →
      hilbertDist (A *ᵥ x) (A *ᵥ y) ≤ projectiveDiam A := fun x hx y hy =>
    le_ciSup_of_le ⟨_, Set.forall_mem_range.2 fun x' => Real.iSup_le (fun hx' => Real.iSup_le
        (fun y' => Real.iSup_le (fun hy' => hub x' hx' y' hy') h0) h0) h0⟩ x <|
      le_ciSup_of_le (Set.finite_range _).bddAbove hx <|
        le_ciSup_of_le ⟨_, Set.forall_mem_range.2 fun y' =>
            Real.iSup_le (fun hy' => hub x hx y' hy') h0⟩ y <|
          le_ciSup (Set.finite_range fun _ : ∀ k, 0 < y k =>
            hilbertDist (A *ᵥ x) (A *ᵥ y)).bddAbove hy
  refine le_antisymm hdiam_le ?_
  -- conversely, `Q_{ij}(e_k + ε 1, e_l + ε 1) → a_ik a_jl / (a_jk a_il)` as `ε → 0⁺`
  rw [log_le_iff_le_exp (by linarith)]
  refine ciSup_le fun i => ciSup_le fun j => ciSup_le fun k => ciSup_le fun l => ?_
  let x : ℝ → n → ℝ := fun ε => Pi.single k 1 + fun _ => ε
  let y : ℝ → n → ℝ := fun ε => Pi.single l 1 + fun _ => ε
  let Q : ℝ → ℝ := fun ε =>
    (A *ᵥ x ε) i * (A *ᵥ y ε) j / ((A *ᵥ y ε) i * (A *ᵥ x ε) j)
  have hcol : ∀ t, A *ᵥ Pi.single t 1 = fun i => A i t := fun t => by
    rw [mulVec_single_one]
    rfl
  have hx0 : x 0 = Pi.single k 1 := add_zero _
  have hy0 : y 0 = Pi.single l 1 := add_zero _
  have hQ0 : Q 0 = A i k * A j l / (A j k * A i l) := by
    simp only [Q, hx0, hy0, hcol, mul_comm (A i l)]
  have hc : ∀ v : ℝ → n → ℝ, Continuous v → ∀ i, Continuous fun ε => (A *ᵥ v ε) i :=
    fun v hv i => (continuous_apply i).comp (continuous_const.matrix_mulVec hv)
  have hxc : Continuous x := continuous_const.add (continuous_pi fun _ => continuous_id)
  have hyc : Continuous y := continuous_const.add (continuous_pi fun _ => continuous_id)
  have hcont : ContinuousAt Q 0 :=
    (((hc x hxc i).mul (hc y hyc j)).continuousAt).div
      (((hc y hyc i).mul (hc x hxc j)).continuousAt) <| by
        simp only [hx0, hy0, hcol]
        exact (mul_pos (hA i l) (hA j k)).ne'
  rw [← hQ0]
  refine le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hxε : ∀ t, 0 < x ε t := fun t => by
    simp only [x, Pi.add_apply]
    exact add_pos_of_nonneg_of_pos (by by_cases h : t = k <;> simp [h]) hε
  have hyε : ∀ t, 0 < y ε t := fun t => by
    simp only [y, Pi.add_apply]
    exact add_pos_of_nonneg_of_pos (by by_cases h : t = l <;> simp [h]) hε
  -- `log Q_{ij} ≤ d_H(A x^ε, A y^ε) ≤ diam_H(A)`
  have hd : log (Q ε) ≤ hilbertDist (A *ᵥ x ε) (A *ᵥ y ε) := by
    rw [hilbertDist_eq_iSup_sub_iInf (hpos _ hxε) (hpos _ hyε)]
    have hQ : Q ε = (A *ᵥ x ε) i / (A *ᵥ y ε) i / ((A *ᵥ x ε) j / (A *ᵥ y ε) j) := by
      simp only [Q, div_div_div_eq]
    rw [hQ, log_div (div_pos (hpos _ hxε i) (hpos _ hyε i)).ne'
      (div_pos (hpos _ hxε j) (hpos _ hyε j)).ne']
    exact sub_le_sub
      (le_ciSup (Set.finite_range fun i => log ((A *ᵥ x ε) i / (A *ᵥ y ε) i)).bddAbove i)
      (ciInf_le (Set.finite_range fun i => log ((A *ᵥ x ε) i / (A *ᵥ y ε) i)).bddBelow j)
  calc Q ε ≤ exp (hilbertDist (A *ᵥ x ε) (A *ᵥ y ε)) := by
        rw [← log_le_iff_le_exp (div_pos (mul_pos (hpos _ hxε i) (hpos _ hyε j))
          (mul_pos (hpos _ hyε i) (hpos _ hxε j)))]
        exact hd
    _ ≤ exp (projectiveDiam A) := exp_le_exp.2 (hle_diam _ hxε _ hyε)

/- Proof sketch: $A e_k$ is the $k$-th column, so by definition of $d_{H}$, $\max_{k,l} d_{H}(A e_k,
A e_l) = \max_{k,l} \max_{i,j} \log \dfrac{a_{ik} a_{jl}}{a_{jk} a_{il}} = \log \Phi(A)$; conclude
with `projectiveDiam_eq_log_maxCrossRatio`. -/
/-- **Birkhoff's contraction theorem**, the diameter is attained on columns: the projective
diameter of the image of a positive matrix is the largest Hilbert distance between two columns.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 1.17(ii). -/
theorem projectiveDiam_eq_iSup_hilbertDist_columns [Finite m] [DecidableEq n] {A : Matrix m n ℝ}
    (hA : ∀ i k, 0 < A i k) :
    projectiveDiam A = ⨆ k, ⨆ l, hilbertDist (A *ᵥ Pi.single k 1) (A *ᵥ Pi.single l 1) := by
  rw [projectiveDiam_eq_log_maxCrossRatio hA]
  rcases isEmpty_or_nonempty m with hm | hm
  · simp [maxCrossRatio, hilbertDist]
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [maxCrossRatio]
  -- `A e_k` is the `k`-th column
  have hcol : ∀ k, A *ᵥ Pi.single k 1 = fun i => A i k := fun k => by
    rw [mulVec_single_one]
    rfl
  simp only [hcol]
  have hΦ : 0 < maxCrossRatio A := zero_lt_one.trans_le (one_le_maxCrossRatio hA)
  apply le_antisymm
  · -- every cross-ratio is `(a_ik / a_il) / (a_jk / a_jl) ≤ exp d_H(A e_k, A e_l)`
    rw [log_le_iff_le_exp hΦ]
    refine ciSup_le fun i => ciSup_le fun j => ciSup_le fun k => ciSup_le fun l => ?_
    have h : A i k * A j l / (A j k * A i l) = A i k / A i l / (A j k / A j l) := by
      rw [div_div_div_eq, mul_comm (A i l)]
    rw [h, ← exp_log (div_pos (div_pos (hA i k) (hA i l)) (div_pos (hA j k) (hA j l))),
      log_div (div_pos (hA i k) (hA i l)).ne' (div_pos (hA j k) (hA j l)).ne']
    refine exp_le_exp.2 <| le_trans ?_ <|
      le_ciSup_of_le (Set.finite_range _).bddAbove k <|
        le_ciSup
          (Set.finite_range fun l => hilbertDist (fun i => A i k) (fun i => A i l)).bddAbove l
    rw [hilbertDist_eq_iSup_sub_iInf (fun i => hA i k) (fun i => hA i l)]
    exact sub_le_sub (le_ciSup (Set.finite_range fun i => log (A i k / A i l)).bddAbove i)
      (ciInf_le (Set.finite_range fun i => log (A i k / A i l)).bddBelow j)
  · -- `d_H(A e_k, A e_l)` is attained at a pair of rows, so it is the log of a cross-ratio
    refine ciSup_le fun k => ciSup_le fun l => ?_
    rw [hilbertDist_eq_iSup_sub_iInf (fun i => hA i k) (fun i => hA i l)]
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => log (A i k / A i l))
    obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := fun i => log (A i k / A i l))
    rw [← hi, ← hj, ← log_div (div_pos (hA i k) (hA i l)).ne' (div_pos (hA j k) (hA j l)).ne',
      div_div_div_eq, mul_comm (A i l)]
    exact log_le_log (div_pos (mul_pos (hA i k) (hA j l)) (mul_pos (hA j k) (hA i l)))
      (le_maxCrossRatio A i j k l)

/- Proof sketch: Transposition exchanges the row and the column indices in the cross-ratios, so
$\Phi(A^\top) = \Phi(A)$; conclude with `projectiveDiam_eq_log_maxCrossRatio` for $A$ and
$A^\top$. -/
/-- **Birkhoff's contraction theorem**, transposition: `κ(Aᵀ) = κ(A)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 1.17(ii). -/
theorem birkhoffCoeff_transpose [Fintype m] {A : Matrix m n ℝ}
    (hA : ∀ i k, 0 < A i k) :
    birkhoffCoeff Aᵀ = birkhoffCoeff A := by
  have h0 : ∀ i j k l, 0 ≤ A i k * A j l / (A j k * A i l) := fun i j k l =>
    (div_pos (mul_pos (hA i k) (hA j l)) (mul_pos (hA j k) (hA i l))).le
  have hA0 : 0 ≤ maxCrossRatio A := Real.iSup_nonneg fun i => Real.iSup_nonneg fun j =>
    Real.iSup_nonneg fun k => Real.iSup_nonneg fun l => h0 i j k l
  have hAT0 : 0 ≤ maxCrossRatio Aᵀ := Real.iSup_nonneg fun i => Real.iSup_nonneg fun j =>
    Real.iSup_nonneg fun k => Real.iSup_nonneg fun l => by
      simpa only [transpose_apply, mul_comm (A l i)] using h0 k l i j
  rw [birkhoffCoeff, birkhoffCoeff, projectiveDiam_eq_log_maxCrossRatio (A := Aᵀ) fun k i => hA i k,
    projectiveDiam_eq_log_maxCrossRatio hA]
  -- transposition exchanges the row and the column indices of the cross-ratios
  congr 3
  apply le_antisymm
  · refine Real.iSup_le (fun i => Real.iSup_le (fun j => Real.iSup_le (fun k => Real.iSup_le
      (fun l => ?_) hA0) hA0) hA0) hA0
    simpa only [transpose_apply, mul_comm (A k j)] using le_maxCrossRatio A k l i j
  · refine Real.iSup_le (fun i => Real.iSup_le (fun j => Real.iSup_le (fun k => Real.iSup_le
      (fun l => ?_) hAT0) hAT0) hAT0) hAT0
    simpa only [transpose_apply, mul_comm (A j k)] using le_maxCrossRatio Aᵀ k l i j

/- Proof sketch: By `projectiveDiam_eq_log_maxCrossRatio`, $\kappa(A) = \tanh(\log \Phi(A) / 4) =
\eta(\Phi(A))$ with $\eta(t) = (\sqrt t - 1)/(\sqrt t + 1)$, increasing on $[1, \infty)$. The entry
bounds give $1 \le \Phi(A) \le (a_{\max}/a_{\min})^2$ (the lower bound from $i = j$), so $\kappa(A)
\le \eta((a_{\max}/a_{\min})^2) = (a_{\max} - a_{\min})/(a_{\max} + a_{\min})$. -/
/-- **Birkhoff's contraction theorem**, the coefficient bound: if the entries of `A` lie in
`[aₘᵢₙ, aₘₐₓ]` with `aₘᵢₙ > 0`, then `κ(A) ≤ (aₘₐₓ - aₘᵢₙ) / (aₘₐₓ + aₘᵢₙ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 1.17(ii). -/
theorem birkhoffCoeff_le [Finite m] [Nonempty m] [Nonempty n] {A : Matrix m n ℝ} {aₘᵢₙ aₘₐₓ : ℝ}
    (haₘᵢₙ : 0 < aₘᵢₙ)
    (hlower : ∀ i k, aₘᵢₙ ≤ A i k)
    (hupper : ∀ i k, A i k ≤ aₘₐₓ) :
    birkhoffCoeff A ≤ (aₘₐₓ - aₘᵢₙ) / (aₘₐₓ + aₘᵢₙ) := by
  have hA : ∀ i k, 0 < A i k := fun i k => haₘᵢₙ.trans_le (hlower i k)
  obtain ⟨i₁⟩ := ‹Nonempty m›
  obtain ⟨k₁⟩ := ‹Nonempty n›
  have haₘₐₓ : 0 < aₘₐₓ := (hA i₁ k₁).trans_le (hupper i₁ k₁)
  have hR : 0 < aₘₐₓ / aₘᵢₙ := div_pos haₘₐₓ haₘᵢₙ
  -- `1 ≤ Φ(A) ≤ (aₘₐₓ / aₘᵢₙ)²`, the lower bound from `i = j`
  have hΦ := one_le_maxCrossRatio hA
  have hΦR : maxCrossRatio A ≤ (aₘₐₓ / aₘᵢₙ) ^ 2 := by
    refine ciSup_le fun i => ciSup_le fun j => ciSup_le fun k => ciSup_le fun l => ?_
    have h₁ : A i k * A j l ≤ aₘₐₓ ^ 2 := by
      rw [sq]
      exact mul_le_mul (hupper i k) (hupper j l) (hA j l).le haₘₐₓ.le
    have h₂ : aₘᵢₙ ^ 2 ≤ A j k * A i l := by
      rw [sq]
      exact mul_le_mul (hlower j k) (hlower i l) haₘᵢₙ.le (hA j k).le
    rw [div_pow, div_le_div_iff₀ (mul_pos (hA j k) (hA i l)) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg aₘᵢₙ),
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg aₘₐₓ)]
  -- with `p = exp (log Φ(A) / 4)`, `κ(A) = (p - p⁻¹) / (p + p⁻¹)` and `p⁴ = Φ(A)`
  rw [birkhoffCoeff, projectiveDiam_eq_log_maxCrossRatio (fun i k => hA i k), tanh_eq, exp_neg]
  set p := exp (log (maxCrossRatio A) / 4) with hp
  have hp0 : 0 < p := exp_pos _
  have hp4 : p ^ 4 = maxCrossRatio A := by
    rw [hp, ← exp_nat_mul]
    push_cast
    rw [mul_div_cancel₀ _ four_ne_zero, exp_log (by linarith)]
  -- `p⁴ = Φ(A) ≤ (aₘₐₓ / aₘᵢₙ)²`, so `p² ≤ aₘₐₓ / aₘᵢₙ`
  have hp2 : p ^ 2 ≤ aₘₐₓ / aₘᵢₙ := by nlinarith
  -- `η(t) = (√t - 1) / (√t + 1)` is increasing: `η(p⁴) ≤ η((aₘₐₓ / aₘᵢₙ)²)`
  rw [show (aₘₐₓ - aₘᵢₙ) / (aₘₐₓ + aₘᵢₙ) = (aₘₐₓ / aₘᵢₙ - 1) / (aₘₐₓ / aₘᵢₙ + 1) by
      field_simp,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hpq : p * p⁻¹ = 1 := mul_inv_cancel₀ hp0.ne'
  nlinarith [mul_le_mul_of_nonneg_right hp2 (inv_pos.2 hp0).le]

/- Proof sketch: Let $z_k = \log(x_k / y_k)$ and, for each row $i$, the weights $w^{(i)}_k = a_{ik}
y_k$. Then $L_{w^{(i)}}(z) = \log((Ax)_i / (Ay)_i)$, and $d_{H}(w^{(i)}, w^{(j)}) = \log \max_{k,l}
\frac{a_{ik} a_{jl}}{a_{jk} a_{il}} \le \log \Phi(A)$ by the diagonal isometry
`hilbertDist_diagonal_mulVec`. Also $\max_k z_k - \min_l z_l = d_{H}(x, y)$. For weights $b, c > 0$
the logarithmic mean $L_b(z) = \log(\sum_k b_k e^{z_k} / \sum_k b_k)$ satisfies $|L_b(z) - L_c(z)|
\le \tanh(d_{H}(b, c)/4)(\max_k z_k - \min_l z_l)$ (`log_sum_mul_exp_div_sub_le`): along $s \mapsto
L_b(sz) - L_c(sz)$ the derivative is $\sum_k (u_k - v_k) z_k$ for two points $u, v$ of the open
simplex with $d_{H}(u, v) = d_{H}(b, c)$, and $\frac12 \|u - v\|_1 \le \tanh(d_{H}(u, v)/4)$ by a
chord bound on the ratios $u_k/v_k$ (`half_sum_abs_sub_le_tanh_hilbertDist`). Hence, by monotonicity
of $\tanh$ and `projectiveDiam_eq_log_maxCrossRatio`, $d_{H}(Ax, Ay) = \max_{i,j} (L_{w^{(i)}}(z) -
L_{w^{(j)}}(z)) \le \tanh(\log \Phi(A) / 4) \, d_{H}(x, y) = \kappa(A) \, d_{H}(x, y)$. -/
/-- **Birkhoff's contraction theorem**: a matrix with positive entries contracts Hilbert's
projective distance by the factor `κ(A)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 1.17(iii). -/
theorem birkhoff_contraction [Finite m] {A : Matrix m n ℝ} {x y : n → ℝ}
    (hA : ∀ i k, 0 < A i k)
    (hx : ∀ k, 0 < x k)
    (hy : ∀ k, 0 < y k) :
    hilbertDist (A *ᵥ x) (A *ᵥ y) ≤ birkhoffCoeff A * hilbertDist x y := by
  classical
  rcases isEmpty_or_nonempty m with hm | hm
  · simp [hilbertDist, birkhoffCoeff, projectiveDiam_eq_log_maxCrossRatio hA, maxCrossRatio]
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [hilbertDist, mulVec, dotProduct]
  have hpos : ∀ v : n → ℝ, (∀ k, 0 < v k) → ∀ i, 0 < (A *ᵥ v) i := fun v hv i =>
    Finset.sum_pos (fun k _ => mul_pos (hA i k) (hv k)) Finset.univ_nonempty
  -- `d_H(Ax, Ay) = L_{w⁽ⁱ⁾}(z) - L_{w⁽ʲ⁾}(z)` for the extreme rows `i, j`, with
  -- `zₖ = log (xₖ / yₖ)` and the row weights `w⁽ⁱ⁾ₖ = a_ik yₖ`
  rw [hilbertDist_eq_iSup_sub_iInf (hpos x hx) (hpos y hy)]
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => log ((A *ᵥ x) i / (A *ᵥ y) i))
  obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := fun i => log ((A *ᵥ x) i / (A *ᵥ y) i))
  have hL : ∀ i, (A *ᵥ x) i / (A *ᵥ y) i =
      (∑ k, A i k * y k * exp (log (x k / y k))) / ∑ k, A i k * y k := fun i => by
    simp only [exp_log (div_pos (hx _) (hy _)), mulVec, dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp [(hy k).ne']
  rw [← hi, ← hj, hL i, hL j]
  refine (log_sum_mul_exp_div_sub_le (fun k => mul_pos (hA i k) (hy k))
    (fun k => mul_pos (hA j k) (hy k)) _).trans ?_
  rw [hilbertDist_eq_iSup_sub_iInf hx hy]
  obtain ⟨k₀⟩ := id hn
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 <|
    (ciInf_le (Set.finite_range fun k => log (x k / y k)).bddBelow k₀).trans
      (le_ciSup (Set.finite_range fun k => log (x k / y k)).bddAbove k₀))
  · -- `d_H(w⁽ⁱ⁾, w⁽ʲ⁾) = d_H(aᵢ, aⱼ) ≤ log Φ(A) = diam_H(A)`, and `tanh` is increasing
    have hw : hilbertDist (fun k => A i k * y k) (fun k => A j k * y k) ≤ projectiveDiam A := by
      have h : ∀ i, (fun k => A i k * y k) = diagonal y *ᵥ (fun k => A i k) := fun i =>
        funext fun k => by rw [mulVec_diagonal, mul_comm]
      rw [h i, h j, hilbertDist_diagonal_mulVec hy, projectiveDiam_eq_log_maxCrossRatio hA,
        hilbertDist_eq_iSup_sub_iInf (hA i) (hA j)]
      obtain ⟨k, hk⟩ := exists_eq_ciSup_of_finite (f := fun k => log (A i k / A j k))
      obtain ⟨l, hl⟩ := exists_eq_ciInf_of_finite (f := fun k => log (A i k / A j k))
      rw [← hk, ← hl, ← log_div (div_pos (hA i k) (hA j k)).ne' (div_pos (hA i l) (hA j l)).ne',
        div_div_div_eq]
      exact log_le_log (div_pos (mul_pos (hA i k) (hA j l)) (mul_pos (hA j k) (hA i l)))
        (le_maxCrossRatio A i j k l)
    exact Real.tanh_monotone (div_le_div_of_nonneg_right hw four_pos.le)

end Matrix

end HilbertMetric

section Perron

open Filter Topology

namespace Matrix

variable {ι : Type*} [Fintype ι]

/-! ## The power iteration -/

/-- The **power iteration** of a square matrix `A`: `T(x) = A x / ‖A x‖₁`. -/
noncomputable def powerIteration (A : Matrix ι ι ℝ) (x : ι → ℝ) : ι → ℝ :=
  (∑ i, |(A *ᵥ x) i|)⁻¹ • (A *ᵥ x)

variable {A : Matrix ι ι ℝ}

/- Proof sketch: Some $x_j$ is positive since $\sum_j x_j = 1$, and $x \ge 0$; so $(A x)_i = \sum_j
a_{ij} x_j \ge a_{ij} x_j > 0$. -/
/-- A matrix with positive entries maps the simplex to positive vectors. -/
theorem mulVec_pos {x : ι → ℝ}
    (hA : ∀ i j, 0 < A i j)
    (hx : ∀ i, 0 ≤ x i)
    (hx_sum : ∑ i, x i = 1)
    (i : ι) :
    0 < (A *ᵥ x) i := by
  obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
    (g := x) (by simp [hx_sum])
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hA i j).le (hx j))
    ⟨j, Finset.mem_univ _, mul_pos (hA i j) hj⟩

/- Proof sketch: Each $x \in \Delta_n$ satisfies $x \ge 0$ and $x \ne 0$, so $A x > 0$ because $A$
has positive entries. Hence $\|A x\|_{1} > 0$ and $T(x) = A x / \|A x\|_{1} > 0$. -/
/-- **Projective contraction**, first half: for a matrix with positive entries, the power
iteration maps the simplex to positive vectors.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.9(i). -/
theorem powerIteration_pos {x : ι → ℝ}
    (hA : ∀ i j, 0 < A i j)
    (hx : ∀ i, 0 ≤ x i)
    (hx_sum : ∑ i, x i = 1)
    (i : ι) :
    0 < A.powerIteration x i :=
  mul_pos (inv_pos.2 (Finset.sum_pos (fun j _ => abs_pos.2 (mulVec_pos hA hx hx_sum j).ne')
    ⟨i, Finset.mem_univ _⟩)) (mulVec_pos hA hx hx_sum i)

/- Proof sketch: $A x > 0$ as in `powerIteration_pos`, so $\|A x\|_{1}$ is the sum of the entries of
$A x$, and the entries of $T(x)$ sum to $\|A x\|_{1} / \|A x\|_{1} = 1$. -/
/-- **Projective contraction**, first half: the power iteration of a matrix with positive entries
maps the simplex to vectors whose entries sum to `1`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.9(i). -/
theorem sum_powerIteration {x : ι → ℝ}
    (hA : ∀ i j, 0 < A i j)
    (hx : ∀ i, 0 ≤ x i)
    (hx_sum : ∑ i, x i = 1) :
    ∑ i, A.powerIteration x i = 1 := by
  have h := mulVec_pos hA hx hx_sum
  simp only [powerIteration, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, abs_of_pos (h _)]
  exact inv_mul_cancel₀ (Finset.sum_pos (fun j _ => h j) (Finset.nonempty_of_sum_ne_zero
    (by rw [hx_sum]; exact one_ne_zero))).ne'

end Matrix

namespace OpenSimplex

variable {ι : Type*} [Fintype ι]

/- Proof sketch: The entries of $x$ sum to $1$, so there is at least one. -/
/-- An index type that carries a point of the open simplex is nonempty. -/
theorem nonempty_index (x : OpenSimplex ι) : Nonempty ι :=
  Finset.univ_nonempty_iff.1 <| Finset.nonempty_of_sum_ne_zero <| by
    rw [x.sum_eq_one]
    exact one_ne_zero

/-- The power iteration of a matrix with positive entries, as a map of the open simplex. -/
noncomputable def powerIteration (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 < A i j)
    (x : OpenSimplex ι) : OpenSimplex ι :=
  ⟨A.powerIteration x.val, A.powerIteration_pos hA (fun i => (x.pos i).le) x.sum_eq_one,
    A.sum_powerIteration hA (fun i => (x.pos i).le) x.sum_eq_one⟩

end OpenSimplex

namespace Matrix

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}

/- Proof sketch: By the scale invariance of $d_{H}$ and Birkhoff's Contraction Theorem, for $x, y
\in \mathring{\Delta}_n$, $d_{H}(T(x), T(y)) = d_{H}(A x / \|A x\|_{1}, A y / \|A y\|_{1}) = d_{H}(A
x, A y) \le \kappa(A) d_{H}(x, y)$, and $\kappa(A) < 1$ by the same theorem. -/
/-- **Projective contraction**: for a matrix with positive entries, the power iteration is a
contraction of the open simplex, with Hilbert's projective distance, with factor Birkhoff's
coefficient.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.9(i). -/
theorem contractingWith_powerIteration
    (hA : ∀ i j, 0 < A i j) :
    ContractingWith (birkhoffCoeff A).toNNReal (OpenSimplex.powerIteration A hA) := by
  refine ⟨Real.toNNReal_lt_one.2 (Real.tanh_lt_one _), LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have : Nonempty ι := x.nonempty_index
  -- `T(x)` is a positive multiple of `A x`
  have hc : ∀ z : OpenSimplex ι, 0 < (∑ i, |(A *ᵥ z.val) i|)⁻¹ := fun z =>
    inv_pos.2 (Finset.sum_pos (fun i _ => abs_pos.2
      (mulVec_pos hA (fun i => (z.pos i).le) z.sum_eq_one i).ne') Finset.univ_nonempty)
  change hilbertDist ((∑ i, |(A *ᵥ x.val) i|)⁻¹ • (A *ᵥ x.val))
    ((∑ i, |(A *ᵥ y.val) i|)⁻¹ • (A *ᵥ y.val)) ≤ _
  rw [hilbertDist_smul_smul (hc x) (hc y)]
  exact (birkhoff_contraction hA x.pos y.pos).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (dist_nonneg (x := x) (y := y)))

/-! ## The positive eigenpair and the convergence of the power iteration -/

/- Proof sketch: $A x^\star > 0$ forces $\lambda^\star > 0$, so $\|A x^\star\|_{1} =
\lambda^\star \|x^\star\|_{1} = \lambda^\star$ and $T(x^\star) = \lambda^\star x^\star /
\lambda^\star = x^\star$. -/
/-- A positive eigenvector in the open simplex of a matrix with positive entries is a fixed point
of the power iteration. -/
theorem isFixedPt_powerIteration {xstar : OpenSimplex ι} {lamstar : ℝ}
    (hA : ∀ i j, 0 < A i j)
    (hxstar : A *ᵥ xstar.val = lamstar • xstar.val) :
    Function.IsFixedPt (OpenSimplex.powerIteration A hA) xstar := by
  obtain ⟨i⟩ := xstar.nonempty_index
  have hlam : 0 < lamstar := by
    have h := mulVec_pos hA (fun i => (xstar.pos i).le) xstar.sum_eq_one i
    rw [hxstar, Pi.smul_apply, smul_eq_mul] at h
    exact pos_of_mul_pos_left h (xstar.pos i).le
  refine OpenSimplex.ext ?_
  simp only [OpenSimplex.powerIteration, powerIteration, hxstar, Pi.smul_apply, smul_eq_mul,
    abs_mul, abs_of_pos hlam, abs_of_pos (xstar.pos _), ← Finset.mul_sum, xstar.sum_eq_one,
    mul_one, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]

/- Proof sketch: By completeness of $(\mathring{\Delta}_n, d_{H})$ (`OpenSimplex.completeSpace`),
`contractingWith_powerIteration` and the Banach Contraction Theorem (`banach_existsUniqueFixedPt`),
$T$ has a unique fixed point $x^\star \in \mathring{\Delta}_n$. With $\lambda^\star = \|A
x^\star\|_{1} > 0$, the equality $T(x^\star) = x^\star$ reads $A x^\star = \lambda^\star x^\star$.
Conversely, if $A x = \lambda x$ for some $x \in \mathring{\Delta}_n$, then $A x > 0$ forces
$\lambda > 0$, so $T(x) = \lambda x / (\lambda \|x\|_{1}) = x$; uniqueness of the fixed point gives
$x = x^\star$ and then $\lambda = \|A x\|_{1} = \lambda^\star$. -/
/-- **The positive eigenpair**: for a matrix with positive entries, the conditional eigenvalue
problem `A x = λ x`, `x` in the open simplex, has a unique solution with `λ > 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.9(ii). -/
theorem existsUnique_eigenpair_openSimplex [Nonempty ι]
    (hA : ∀ i j, 0 < A i j) :
    ∃! p : OpenSimplex ι × ℝ, 0 < p.2 ∧ A *ᵥ p.1.val = p.2 • p.1.val := by
  have : Nonempty (OpenSimplex ι) :=
    ⟨⟨fun _ => (Fintype.card ι : ℝ)⁻¹, fun _ => by positivity, by simp⟩⟩
  obtain ⟨x, hx, hxu⟩ := (contractingWith_powerIteration hA).banach_existsUniqueFixedPt
  set lam := ∑ i, |(A *ᵥ x.val) i|
  have hlam : 0 < lam := Finset.sum_pos (fun i _ => abs_pos.2
    (mulVec_pos hA (fun i => (x.pos i).le) x.sum_eq_one i).ne') Finset.univ_nonempty
  have hAx : A *ᵥ x.val = lam • x.val := by
    have h : lam⁻¹ • (A *ᵥ x.val) = x.val := congrArg OpenSimplex.val hx
    conv_rhs => rw [← h]
    rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
  refine ⟨(x, lam), ⟨hlam, hAx⟩, fun ⟨y, μ⟩ ⟨_, hy⟩ => ?_⟩
  obtain rfl := hxu y (isFixedPt_powerIteration hA hy)
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h := congrFun (hy.symm.trans hAx) i
  simp only [Pi.smul_apply, smul_eq_mul] at h
  rw [Prod.mk.injEq]
  exact ⟨rfl, mul_right_cancel₀ (y.pos i).ne' h⟩

variable {xstar : OpenSimplex ι} {lamstar : ℝ}

/- Proof sketch: $T$ commutes with the inclusion of the open simplex, and $T(x_0)$ lies in the open
simplex by `powerIteration_pos` and `sum_powerIteration`. -/
/-- From a point of the simplex, the iterates of the power iteration after the first step are the
iterates of its restriction to the open simplex, started at `T(x₀)`. -/
theorem iterate_succ_powerIteration {x₀ : ι → ℝ}
    (hA : ∀ i j, 0 < A i j)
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
    (hA : ∀ i j, 0 < A i j)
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
    (hA : ∀ i j, 0 < A i j)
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

/-! ## Spectral dominance and simplicity -/

/- Proof sketch: $A^\top$ has positive entries, so `existsUnique_eigenpair_openSimplex` gives
$w^\star \in \mathring{\Delta}_n$ and $\widetilde{\lambda} > 0$ with $A^\top w^\star =
\widetilde{\lambda} w^\star$. Then $\lambda^\star (w^\star)^\top x^\star = (w^\star)^\top A x^\star
= \widetilde{\lambda} (w^\star)^\top x^\star$ and $(w^\star)^\top x^\star > 0$, so
$\widetilde{\lambda} = \lambda^\star$. -/
/-- **The positive left eigenvector**: for a matrix with positive entries and positive
eigenvector `x⋆` with eigenvalue `λ⋆`, there is a positive left eigenvector `w⋆` in the open
simplex with the same eigenvalue.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.9(iv). -/
theorem exists_left_eigenvector_openSimplex
    (hA : ∀ i j, 0 < A i j)
    (hxstar : A *ᵥ xstar.val = lamstar • xstar.val) :
    ∃ wstar : OpenSimplex ι, wstar.val ᵥ* A = lamstar • wstar.val := by
  have : Nonempty ι := xstar.nonempty_index
  obtain ⟨⟨wstar, μ⟩, ⟨-, hw⟩, -⟩ := existsUnique_eigenpair_openSimplex (A := Aᵀ) fun i j => hA j i
  rw [mulVec_transpose] at hw
  refine ⟨wstar, ?_⟩
  -- `λ⋆ w⋆ᵀ x⋆ = w⋆ᵀ A x⋆ = μ w⋆ᵀ x⋆`, and `w⋆ᵀ x⋆ > 0`
  have h := dotProduct_mulVec wstar.val A xstar.val
  rw [hxstar, hw, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h
  rw [hw, mul_right_cancel₀ (Finset.sum_pos (fun i _ => mul_pos (wstar.pos i) (xstar.pos i))
    Finset.univ_nonempty).ne' h]

/- Proof sketch: Let $A v = \nu v$ with $v \in \mathbb{C}^n \setminus \{0\}$. The triangle
inequality gives $|\nu| |v_i| = |\sum_j a_{ij} v_j| \le \sum_j a_{ij} |v_j| = (A |v|)_i$, that is,
$|\nu| |v| \le A |v|$. Multiplying on the left by the positive left eigenvector $w^\star$ of
`exists_left_eigenvector_openSimplex` gives $|\nu| (w^\star)^\top |v| \le \lambda^\star
(w^\star)^\top |v|$, and $(w^\star)^\top |v| > 0$, so $|\nu| \le \lambda^\star$. If $|\nu| =
\lambda^\star$, the nonnegative vector $A |v| - \lambda^\star |v|$ is orthogonal to $w^\star > 0$,
hence zero, so the triangle inequality is an equality in every row. Take a row $i_0$ with $v_{i_0}
\ne 0$ and let $s = \nu v_{i_0} = \sum_j a_{i_0 j} v_j$, so $|s| = \sum_j a_{i_0 j} |v_j|$. Then
$\sum_j a_{i_0 j} (|s| |v_j| - \operatorname{Re}(\bar s v_j)) = |s|^2 - |s|^2 = 0$, a sum of
nonnegative terms with $a_{i_0 j} > 0$, so $\operatorname{Re}(\bar s v_{i_0}) = |s| |v_{i_0}|$.
Since $\bar s v_{i_0} = \bar \nu |v_{i_0}|^2$, this reads $\operatorname{Re} \nu = |\nu|$, so $\nu
= |\nu| = \lambda^\star$. -/
/-- **Spectral dominance**: for a matrix with positive entries, every complex eigenvalue other
than the eigenvalue `λ⋆` of a positive eigenvector is strictly smaller than `λ⋆` in modulus.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.9(iv). -/
theorem perron_norm_lt {ν : ℂ} {v : ι → ℂ}
    (hA : ∀ i j, 0 < A i j)
    (hxstar : A *ᵥ xstar.val = lamstar • xstar.val)
    (hv : v ≠ 0)
    (hAv : A.complexify *ᵥ v = ν • v)
    (hν : ν ≠ lamstar) :
    ‖ν‖ < lamstar := by
  obtain ⟨wstar, hw⟩ := exists_left_eigenvector_openSimplex hA hxstar
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hv
  set a : ι → ℝ := fun j => ‖v j‖
  have hrowv : ∀ i, ν * v i = ∑ j, (A i j : ℂ) * v j := fun i => by
    simpa [mulVec, dotProduct] using (congrFun hAv i).symm
  -- the triangle inequality, row by row: `|ν| |v| ≤ A |v|`
  have hrow : ∀ i, ‖ν‖ * a i ≤ (A *ᵥ a) i := fun i => by
    calc ‖ν‖ * a i = ‖∑ j, (A i j : ℂ) * v j‖ := by rw [← hrowv, norm_mul]
      _ ≤ ∑ j, ‖(A i j : ℂ) * v j‖ := norm_sum_le _ _
      _ = (A *ᵥ a) i := by simp [mulVec, dotProduct, a, abs_of_pos (hA i _)]
  -- multiplied by `w⋆ > 0`: `|ν| w⋆ᵀ |v| ≤ w⋆ᵀ A |v| = λ⋆ w⋆ᵀ |v|`
  have hwA : wstar.val ⬝ᵥ (A *ᵥ a) = lamstar * (wstar.val ⬝ᵥ a) := by
    rw [dotProduct_mulVec, hw, smul_dotProduct, smul_eq_mul]
  have hwa : 0 < wstar.val ⬝ᵥ a := Finset.sum_pos' (fun j _ => mul_nonneg (wstar.pos j).le
    (norm_nonneg _)) ⟨i₀, Finset.mem_univ _, mul_pos (wstar.pos i₀) (norm_pos_iff.2 hi₀)⟩
  have hle : ‖ν‖ ≤ lamstar := by
    refine le_of_mul_le_mul_right ?_ hwa
    rw [← hwA, ← smul_eq_mul, ← dotProduct_smul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hrow j) (wstar.pos j).le
  refine hle.lt_of_ne fun heq => hν ?_
  -- if `|ν| = λ⋆`, then `A |v| - λ⋆ |v| ≥ 0` is orthogonal to `w⋆ > 0`, hence zero
  have hAa : (A *ᵥ a) i₀ = lamstar * a i₀ := by
    have h0 : ∑ j, wstar.val j * ((A *ᵥ a) j - lamstar * a j) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ lamstar, ← Finset.mul_sum]
      exact sub_eq_zero.2 hwA
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (wstar.pos j).le
      (sub_nonneg.2 (heq ▸ hrow j))).1 h0 i₀ (Finset.mem_univ _)
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (wstar.pos i₀).ne')
  -- so the triangle inequality is an equality in row `i₀`: with `s = ν v_{i₀}`, every
  -- `Re (s̄ vⱼ) ≤ |s| |vⱼ|` is an equality
  obtain ⟨s, hs⟩ : ∃ s, s = ν * v i₀ := ⟨_, rfl⟩
  have hgap : ∑ j, A i₀ j * (‖s‖ * a j - (starRingEnd ℂ s * v j).re) = 0 := by
    have hre : ∑ j, A i₀ j * (starRingEnd ℂ s * v j).re = ‖s‖ ^ 2 := by
      calc ∑ j, A i₀ j * (starRingEnd ℂ s * v j).re
          = (starRingEnd ℂ s * ∑ j, (A i₀ j : ℂ) * v j).re := by
            rw [Finset.mul_sum, Complex.re_sum]
            exact Finset.sum_congr rfl fun j _ => by rw [mul_left_comm, Complex.re_ofReal_mul]
        _ = ‖s‖ ^ 2 := by
            rw [← hrowv, ← hs, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hns : ‖s‖ = ∑ j, A i₀ j * a j := by
      rw [hs, norm_mul, heq]
      exact hAa.symm
    simp only [mul_sub, Finset.sum_sub_distrib, hre, mul_left_comm _ ‖s‖, ← Finset.mul_sum, ← hns]
    ring
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hA i₀ j).le (sub_nonneg.2
    ((Complex.re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj])))).1 hgap i₀
    (Finset.mem_univ _)
  have hre : (starRingEnd ℂ s * v i₀).re = ‖s‖ * a i₀ :=
    (sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (hA i₀ i₀).ne')).symm
  -- `s̄ v_{i₀} = ν̄ |v_{i₀}|²`, so `Re ν = |ν|`, that is, `ν = |ν| = λ⋆`
  have hsv : starRingEnd ℂ s * v i₀ = starRingEnd ℂ ν * ((a i₀ ^ 2 : ℝ) : ℂ) := by
    simp only [hs, map_mul, mul_assoc, Complex.conj_mul', a, Complex.ofReal_pow]
  rw [hsv, Complex.re_mul_ofReal, Complex.conj_re, hs, norm_mul] at hre
  have hνre : ν.re = ‖ν‖ := by
    have : 0 < a i₀ ^ 2 := pow_pos (norm_pos_iff.2 hi₀) 2
    nlinarith
  rw [Complex.eq_coe_norm_of_nonneg (Complex.re_eq_norm.1 hνre), heq]

/- Proof sketch: Let $A u = \lambda^\star u$ with $u$ real, and let $t = \min_j u_j / x^\star_j$,
attained at $j = k$. Then $z = u - t x^\star \ge 0$, $z_k = 0$ and $A z = \lambda^\star z$, so
$\sum_j a_{kj} z_j = \lambda^\star z_k = 0$ is a vanishing sum of nonnegative terms with $a_{kj} >
0$; hence $z = 0$ and $u = t x^\star$. Conversely $x^\star$ is an eigenvector. -/
/-- **Perron Theorem**, right eigenspace: for a matrix with positive entries, the eigenspace of
the positive eigenvalue `λ⋆` is the line through the positive eigenvector `x⋆`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 1.20(ii). -/
theorem perron_eigenspace [DecidableEq ι]
    (hA : ∀ i j, 0 < A i j)
    (hxstar : A *ᵥ xstar.val = lamstar • xstar.val) :
    Module.End.eigenspace (toLin' A) lamstar = Submodule.span ℝ {xstar.val} := by
  have : Nonempty ι := xstar.nonempty_index
  refine le_antisymm (fun u hu => ?_) (Submodule.span_le.2 (Set.singleton_subset_iff.2 ?_))
  · rw [Module.End.mem_eigenspace_iff, toLin'_apply] at hu
    -- `z = u - t x⋆ ≥ 0` with `t = min_j u_j / x⋆_j` vanishes at a minimizing index `k`
    obtain ⟨k, hk⟩ := Finite.exists_min fun j => u j / xstar.val j
    set t := u k / xstar.val k
    have hz : ∀ j, 0 ≤ u j - t * xstar.val j := fun j =>
      sub_nonneg.2 ((le_div_iff₀ (xstar.pos j)).1 (hk j))
    -- and `A z = λ⋆ z`, so row `k` of `A z` is a vanishing sum of nonnegative terms
    have hAz : ∑ j, A k j * (u j - t * xstar.val j) = 0 := by
      have hu' := congrFun hu k
      have hx' := congrFun hxstar k
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hu' hx'
      simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ t, ← Finset.mul_sum, hu', hx', t]
      rw [div_mul_comm, mul_div_assoc, div_self (xstar.pos k).ne', mul_one, sub_self]
    refine Submodule.mem_span_singleton.2 ⟨t, funext fun j => ?_⟩
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hA k j).le (hz j)).1 hAz j
      (Finset.mem_univ _)
    have := (mul_eq_zero.1 h).resolve_left (hA k j).ne'
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  · rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, toLin'_apply]
    exact hxstar

/- Proof sketch: `exists_left_eigenvector_openSimplex` gives $w^\star > 0$ with $A^\top w^\star =
\lambda^\star w^\star$, and `perron_eigenspace` applied to the positive matrix $A^\top$ shows that
it spans the eigenspace of $A^\top$. -/
/-- **Perron Theorem**, left eigenspace: for a matrix with positive entries, the left eigenspace
of the positive eigenvalue `λ⋆` is spanned by a positive vector `w⋆`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 1.20(ii). -/
theorem perron_eigenspace_transpose [DecidableEq ι]
    (hA : ∀ i j, 0 < A i j)
    (hxstar : A *ᵥ xstar.val = lamstar • xstar.val) :
    ∃ wstar : OpenSimplex ι,
      Module.End.eigenspace (toLin' Aᵀ) lamstar = Submodule.span ℝ {wstar.val} := by
  obtain ⟨wstar, hw⟩ := exists_left_eigenvector_openSimplex hA hxstar
  exact ⟨wstar, perron_eigenspace (fun i j => hA j i) (by rw [mulVec_transpose]; exact hw)⟩

/- Proof sketch: The algebraic multiplicity of $\lambda^\star$ is the dimension of its maximal
generalized eigenspace (Mathlib's `LinearMap.finrank_maxGenEigenspace_eq`). Every generalized
eigenvector is an eigenvector: by induction on $k$, if $(A - \lambda^\star I_n)^{k+1} u = 0$, then
$(A - \lambda^\star I_n) u$ is an eigenvector, so it is $c x^\star$ by `perron_eigenspace`;
multiplying on the left by the positive left eigenvector $w^\star$ of
`exists_left_eigenvector_openSimplex` annihilates the left-hand side, since $(w^\star)^\top (A -
\lambda^\star I_n) = 0$, while the right-hand side is $c (w^\star)^\top x^\star$ with
$(w^\star)^\top x^\star > 0$; so $c = 0$. Hence the maximal generalized eigenspace is the line
through $x^\star$ (`perron_eigenspace`), of dimension $1$. -/
/-- **Algebraic simplicity**: for a matrix with positive entries, the eigenvalue `λ⋆` of a
positive eigenvector is a simple root of the characteristic polynomial.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.9(iv). -/
theorem perron_rootMultiplicity_eq_one [DecidableEq ι]
    (hA : ∀ i j, 0 < A i j)
    (hxstar : A *ᵥ xstar.val = lamstar • xstar.val) :
    A.charpoly.rootMultiplicity lamstar = 1 := by
  obtain ⟨wstar, hw⟩ := exists_left_eigenvector_openSimplex hA hxstar
  obtain ⟨i⟩ := xstar.nonempty_index
  -- every generalized eigenvector `u` is an eigenvector: if `(A - λ⋆ I) u = c x⋆`, then
  -- `0 = w⋆ᵀ (A - λ⋆ I) u = c w⋆ᵀ x⋆`, so `c = 0`
  have hgen : ∀ (k : ℕ) (u : ι → ℝ), ((toLin' A - lamstar • 1) ^ k) u = 0 →
      u ∈ Module.End.eigenspace (toLin' A) lamstar := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro u hu
      rw [pow_succ, mul_apply_eq_comp] at hu
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (perron_eigenspace hA hxstar ▸ ih _ hu)
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
        toLin'_apply] at hc
      have h := congrArg (wstar.val ⬝ᵥ ·) hc
      simp only [dotProduct_sub, dotProduct_smul, dotProduct_mulVec, hw, smul_dotProduct,
        smul_eq_mul, sub_self] at h
      have hc0 : c = 0 := (mul_eq_zero.1 h).resolve_right (Finset.sum_pos
        (fun i _ => mul_pos (wstar.pos i) (xstar.pos i)) ⟨i, Finset.mem_univ _⟩).ne'
      rw [Module.End.mem_eigenspace_iff, toLin'_apply, ← sub_eq_zero, ← hc, hc0, zero_smul]
  have hmax : Module.End.maxGenEigenspace (toLin' A) lamstar = Submodule.span ℝ {xstar.val} := by
    rw [← perron_eigenspace hA hxstar]
    refine le_antisymm (fun u hu => ?_) Module.End.eigenspace_le_maxGenEigenspace
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hu
    exact hgen k u hk
  rw [← charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_eq, hmax,
    finrank_span_singleton fun h => (xstar.pos i).ne' (by simp [h])]

/- Proof sketch: Take the positive eigenpair $(x^\star, \lambda^\star)$ of
`existsUnique_eigenpair_openSimplex`; $\lambda^\star$ is algebraically simple by
`perron_rootMultiplicity_eq_one` and dominant by `perron_norm_lt`. -/
/-- **Perron Theorem**, dominant eigenvalue: a square matrix with positive entries has an
algebraically simple positive eigenvalue `λ` with `λ > |ν|` for every other eigenvalue `ν`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 1.20(i). -/
theorem perron [Nonempty ι] [DecidableEq ι]
    (hA : ∀ i j, 0 < A i j) :
    ∃ lam > 0, A.charpoly.rootMultiplicity lam = 1 ∧
      ∀ (ν : ℂ) (v : ι → ℂ), v ≠ 0 → A.complexify *ᵥ v = ν • v → ν ≠ lam → ‖ν‖ < lam := by
  obtain ⟨⟨xstar, lamstar⟩, ⟨hlam, hxstar⟩, -⟩ := existsUnique_eigenpair_openSimplex hA
  exact ⟨lamstar, hlam, perron_rootMultiplicity_eq_one hA hxstar,
    fun ν v hv hAv hν => perron_norm_lt hA hxstar hv hAv hν⟩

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

/- Proof sketch: Each $(A v)_i = \sum_k a_{ik} v_k$ is a nonempty sum of positive terms. -/
/-- A Sinkhorn half-step maps positive vectors to positive vectors. -/
theorem sinkhornHalfStep_pos [Nonempty n] {A : Matrix m n ℝ} {r : m → ℝ} {v : n → ℝ}
    (hA : ∀ i k, 0 < A i k)
    (hr : ∀ i, 0 < r i)
    (hv : ∀ k, 0 < v k)
    (i : m) :
    0 < sinkhornHalfStep A r v i :=
  div_pos (hr i) (Finset.sum_pos (fun k _ => mul_pos (hA i k) (hv k)) Finset.univ_nonempty)

/- Proof sketch: The map $z \mapsto r \oslash z$ is an isometry of $d_{H}$ (`hilbertDist_div`), so
$d_{H}(r \oslash (A v), r \oslash (A w)) = d_{H}(A v, A w)$, and Birkhoff's contraction estimate
(`birkhoff_contraction`) bounds this by $\kappa(A)\, d_{H}(v, w)$. The second half-step $u \mapsto c
\oslash (A^\top u)$ is the case $(A^\top, c)$, with $\kappa(A^\top) = \kappa(A)$
(`birkhoffCoeff_transpose`). -/
/-- A Sinkhorn half-step is Lipschitz for Hilbert's projective distance, with constant `κ(A)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.10(i). -/
theorem hilbertDist_sinkhornHalfStep_le [Finite m] [Nonempty n] {A : Matrix m n ℝ} {r : m → ℝ}
    {v w : n → ℝ}
    (hA : ∀ i k, 0 < A i k)
    (hr : ∀ i, 0 < r i)
    (hv : ∀ k, 0 < v k)
    (hw : ∀ k, 0 < w k) :
    hilbertDist (sinkhornHalfStep A r v) (sinkhornHalfStep A r w) ≤
      A.birkhoffCoeff * hilbertDist v w := by
  have hpos : ∀ z : n → ℝ, (∀ k, 0 < z k) → ∀ i, 0 < (A *ᵥ z) i := fun z hz i =>
    Finset.sum_pos (fun k _ => mul_pos (hA i k) (hz k)) Finset.univ_nonempty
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
    (hA : ∀ i k, 0 < A i k)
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
    (hA : ∀ i k, 0 < A i k)
    (hr : ∀ i, 0 < r i)
    (hc : ∀ k, 0 < c k)
    (v w : OpenSimplex n) :
    dist (normalizedSinkhornSweep A r c hA hr hc v) (normalizedSinkhornSweep A r c hA hr hc w) ≤
      A.birkhoffCoeff ^ 2 * dist v w := by
  have hsum : ∀ z : OpenSimplex n, 0 < ∑ k, sinkhornSweep A r c z.val k := fun z =>
    Finset.sum_pos (fun k _ => sinkhornHalfStep_pos (fun k i => hA i k) hc
      (sinkhornHalfStep_pos hA hr z.pos) k) Finset.univ_nonempty
  -- `κ(A) ≥ tanh 0 = 0`: `diam_H(A) = log Φ(A) ≥ 0`, since `Φ(A) ≥ 1`
  have hκ : 0 ≤ A.birkhoffCoeff := by
    rw [birkhoffCoeff, projectiveDiam_eq_log_maxCrossRatio hA]
    exact tanh_zero.symm.trans_le <|
      Real.tanh_monotone (div_nonneg (log_nonneg (one_le_maxCrossRatio hA)) four_pos.le)
  calc dist (normalizedSinkhornSweep A r c hA hr hc v) (normalizedSinkhornSweep A r c hA hr hc w)
      = hilbertDist (sinkhornSweep A r c v.val) (sinkhornSweep A r c w.val) :=
        hilbertDist_smul_smul (inv_pos.2 (hsum v)) (inv_pos.2 (hsum w)) _ _
    _ ≤ Aᵀ.birkhoffCoeff * hilbertDist (sinkhornHalfStep A r v.val) (sinkhornHalfStep A r w.val) :=
        hilbertDist_sinkhornHalfStep_le (fun k i => hA i k) hc (sinkhornHalfStep_pos hA hr v.pos)
          (sinkhornHalfStep_pos hA hr w.pos)
    _ ≤ Aᵀ.birkhoffCoeff * (A.birkhoffCoeff * hilbertDist v.val w.val) :=
        mul_le_mul_of_nonneg_left (hilbertDist_sinkhornHalfStep_le hA hr v.pos w.pos)
          ((birkhoffCoeff_transpose hA).symm ▸ hκ)
    _ = A.birkhoffCoeff ^ 2 * dist v w := by
        rw [birkhoffCoeff_transpose hA, OpenSimplex.dist_eq]
        ring

/- Proof sketch: The Lipschitz bound is `dist_normalizedSinkhornSweep_le`, and $0 \le \kappa(A)^2 <
1$ because $|\tanh| < 1$ (`birkhoffCoeff`). -/
/-- The normalized Sinkhorn sweep is a contraction of the open simplex, with factor `κ(A)²`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.10(i). -/
theorem contractingWith_normalizedSinkhornSweep {A : Matrix m n ℝ} {r : m → ℝ} {c : n → ℝ}
    (hA : ∀ i k, 0 < A i k)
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
    (hA : ∀ i k, 0 < A i k)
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
    (hA : ∀ i k, 0 < A i k)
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
    (hA : ∀ i k, 0 < A i k)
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
      (Finset.sum_pos (fun k _ => mul_pos (hA i k) (vstar.pos k)) Finset.univ_nonempty).ne'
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
    (hA : ∀ i k, 0 < A i k)
    (hr : ∀ i, 0 < r i)
    (hc : ∀ k, 0 < c k)
    (hvstar : IsFixedPt (normalizedSinkhornSweep A r c hA hr hc) vstar) :
    diagonal u * A * diagonal v =
      diagonal (sinkhornHalfStep A r vstar.val) * A * diagonal vstar.val := by
  obtain ⟨hu, hv, hrow, hcol⟩ := huv
  have hpos : ∀ z : n → ℝ, (∀ k, 0 < z k) → ∀ i, 0 < (A *ᵥ z) i := fun z hz i =>
    Finset.sum_pos (fun k _ => mul_pos (hA i k) (hz k)) Finset.univ_nonempty
  have hP : ∀ (x : m → ℝ) (y : n → ℝ) i k, (diagonal x * A * diagonal y) i k = x i * A i k * y k :=
    fun x y i k => by rw [mul_diagonal, diagonal_mul]
  -- the row equations give `u = r ⊘ (A v)`
  have hu_eq : u = sinkhornHalfStep A r v := funext fun i => by
    have h := congrFun hrow i
    simp only [mulVec, dotProduct, hP, Pi.one_apply, mul_one] at h
    rw [sinkhornHalfStep, Pi.div_apply, ← h, eq_div_iff (hpos v hv i).ne']
    simp only [mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  -- the column equations give `v = c ⊘ (Aᵀ u)`, that is, `v = S(v)`
  have hv_eq : v = sinkhornHalfStep Aᵀ c u := funext fun k => by
    have h := congrFun hcol k
    simp only [vecMul, dotProduct, hP, Pi.one_apply, one_mul] at h
    rw [sinkhornHalfStep, Pi.div_apply, ← h, eq_div_iff (show (Aᵀ *ᵥ u) k ≠ 0 from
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
      simp only [sinkhornHalfStep, Pi.div_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hα.ne', (hpos v hv i).ne']
    simp only [sinkhornSweep, sinkhornHalfStep]
    rw [h, mulVec_smul]
    conv_rhs => rw [hv_eq]
    ext k
    simp only [sinkhornHalfStep, Pi.div_apply, Pi.smul_apply, smul_eq_mul]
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
  simp only [sinkhornHalfStep, mulVec_smul, Pi.div_apply, Pi.smul_apply, smul_eq_mul]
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
    refine ciSup_le fun i => ciSup_le fun j => ciSup_le fun k => ciSup_le fun l => ?_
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
  exact pow_le_pow_left₀ (tanh_zero.symm.trans_le (Real.tanh_monotone hx))
    (Real.tanh_monotone hxy) 2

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
