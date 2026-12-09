/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import LeanForControl.MatrixAlgebra.Metzler
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.Antilipschitz
public import Architect

/-!
# Hilbert's projective metric and Birkhoff's contraction theorem

* **Hilbert's projective distance** `hilbertDist x y = log (max_i xᵢ/yᵢ / min_j xⱼ/yⱼ)` between
  positive vectors of `ℝ^ι`, `ι` finite.  It depends only on the rays through `x` and `y`, and
  positive diagonal scaling and entrywise inversion preserve it.  On the open simplex
  `OpenSimplex ι`, which meets every ray once, it is a complete metric.
* **Birkhoff's contraction theorem.**  For a matrix `A` with positive entries:
  `Matrix.maxCrossRatio A`, the largest cross-ratio `Φ(A)` of the entries of `A`;
  `Matrix.projectiveDiam A`, the Hilbert diameter of the image of the positive orthant, equal to
  `log Φ(A)`; and `Matrix.birkhoffCoeff A = tanh (projectiveDiam A / 4)`, Birkhoff's contraction
  coefficient.  `A` contracts `hilbertDist` by the factor `birkhoffCoeff A`, which is `< 1` by
  Mathlib's `Real.tanh_lt_one`.  The simplex itself is stated as the two hypotheses
  `∀ i, 0 ≤ x i` and `∑ i, x i = 1` (Mathlib's `stdSimplex` is deprecated).
-/

@[expose] public section

section HilbertMetric

open Real Matrix

/-! ## Hilbert's projective distance -/

section HilbertDist

variable {ι : Type*}

/-- **Hilbert's projective distance** between positive vectors `x, y`,
`log (max_i xᵢ/yᵢ / min_j xⱼ/yⱼ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.3, (1.15). -/
@[blueprint "ctds:eq:Hilbert-metric-definition"
  (title := "Hilbert's projective metric")
  (statement := /-- For $x, y \in \mathbb{R}^q_{>0}$, \emph{Hilbert's projective metric} is
    $d_{H}(x, y) = \log \dfrac{\max_i x_i / y_i}{\min_j x_j / y_j}$. The formula is evaluated at all
    vectors; it is meaningful on positive ones.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E1.3, (1.15). -/)]
noncomputable def hilbertDist (x y : ι → ℝ) : ℝ :=
  log ((⨆ i, x i / y i) / ⨅ j, x j / y j)

/-- Hilbert's distance over an empty index type is `0`. -/
@[simp]
theorem hilbertDist_of_isEmpty [IsEmpty ι] (x y : ι → ℝ) : hilbertDist x y = 0 := by
  simp [hilbertDist]

/-- Hilbert's distance from a vector to itself is `0`, for every vector. -/
@[simp]
theorem hilbertDist_self (x : ι → ℝ) : hilbertDist x x = 0 := by
  by_cases h : ∀ i, x i ≠ 0
  · rcases isEmpty_or_nonempty ι with hι | hι
    · simp
    · simp [hilbertDist, h]
  -- a zero entry makes the smallest ratio `0`, and `log (a / 0) = 0`
  push Not at h
  obtain ⟨i, hi⟩ := h
  have hr : ∀ j, 0 ≤ x j / x j := fun j => by rcases eq_or_ne (x j) 0 with h | h <;> simp [h]
  have h0 : ⨅ j, x j / x j = 0 := le_antisymm
    ((ciInf_le ⟨0, Set.forall_mem_range.2 hr⟩ i).trans_eq (by simp [hi]))
    (have : Nonempty ι := ⟨i⟩; le_ciInf hr)
  simp [hilbertDist, h0]

/-- Hilbert's distance between positive vectors is the oscillation `max - min` of the log-ratios
`log (xᵢ / yᵢ)`. -/
@[blueprint "lem:hilbertDist-eq-iSup-sub-iInf"
  (title := "Hilbert's distance as an oscillation")
  (latexEnv := "lemma")
  (statement := /-- For $x, y \in \mathbb{R}^q_{>0}$, $d_{H}(x, y) = \max_i \log(x_i / y_i) - \min_i
    \log(x_i / y_i)$. -/)
  (proof := /-- The logarithm is increasing, so it maps the largest and the smallest ratio $x_i /
    y_i$ to the largest and the smallest log-ratio, and it turns their quotient into a difference.
    -/)]
theorem hilbertDist_eq_iSup_sub_iInf [Finite ι] {x y : ι → ℝ}
    (hx : ∀ i, 0 < x i)
    (hy : ∀ i, 0 < y i) :
    hilbertDist x y = (⨆ i, log (x i / y i)) - ⨅ i, log (x i / y i) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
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

/-- Hilbert's distance is symmetric on positive vectors. -/
@[blueprint "lem:hilbertDist-comm"
  (title := "Symmetry of Hilbert's distance")
  (latexEnv := "lemma")
  (statement := /-- For $x, y \in \mathbb{R}^q_{>0}$, $d_{H}(x, y) = d_{H}(y, x)$. -/)
  (proof := /-- $\log(y_i / x_i) = -\log(x_i / y_i)$, so the largest log-ratio of $(y, x)$ is minus
    the smallest one of $(x, y)$, and conversely; conclude with
    \cref{lem:hilbertDist-eq-iSup-sub-iInf}. -/)]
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

/-- For positive vectors with equal sums, each log-ratio `log xᵢ - log yᵢ` is bounded in absolute
value by Hilbert's distance. -/
@[blueprint "lem:abs-log-sub-log-le-hilbertDist"
  (title := "Log-ratio bound for equal sums")
  (latexEnv := "lemma")
  (statement := /-- For $x, y \in \mathbb{R}^q_{>0}$ with $\sum_i x_i = \sum_i y_i$, $|\log x_i -
    \log y_i| \le d_{H}(x, y)$ for every $i$. -/)
  (proof := /-- If every ratio $x_j / y_j$ were below $1$, then $\sum_j x_j < \sum_j y_j$; so the
    largest log-ratio is nonnegative, and likewise the smallest one is nonpositive. Hence every
    log-ratio lies between $-d_{H}(x, y)$ and $d_{H}(x, y)$ by
    \cref{lem:hilbertDist-eq-iSup-sub-iInf}. -/)]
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
interior of the simplex.  Its distance is Hilbert's (`OpenSimplex.dist_eq`).

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.3. -/
@[ext, blueprint "ctds:ex:Hilbert-Birkhoff:open-simplex"
  (title := "Open simplex")
  (statement := /-- The \emph{open simplex} $\mathring{\Delta}_n$ is the set of $x \in \mathbb{R}^n$
    with $x_i > 0$ for all $i$ and $\sum_i x_i = 1$, the relative interior of the simplex
    $\Delta_n$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E1.3. -/)]
structure OpenSimplex (ι : Type*) [Fintype ι] where
  /-- The underlying vector. -/
  val : ι → ℝ
  /-- Its entries are positive. -/
  pos : ∀ i, 0 < val i
  /-- Its entries sum to `1`. -/
  sum_eq_one : ∑ i, val i = 1

section Metric

variable {ι : Type*}

/-- **Birkhoff's contraction theorem**, the metric: Hilbert's projective distance is a metric on
the open simplex.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 1.17(i). -/
@[blueprint "ctds:thm:Birkhoff:i:metric"
  (title := "Birkhoff's Contraction Theorem: Hilbert's metric on the open simplex")
  (statement := /-- Hilbert's projective distance $d_{H}$ is a metric on $\mathring{\Delta}_n$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~1.17(i). -/)]
noncomputable instance [Fintype ι] : MetricSpace (OpenSimplex ι) where
  dist x y := hilbertDist x.val y.val
  dist_self x := hilbertDist_self x.val
  -- `log (yᵢ / xᵢ) = -log (xᵢ / yᵢ)` exchanges the largest and the smallest log-ratio
  dist_comm x y := hilbertDist_comm x.pos y.pos
  -- `d_H(x, y)` is the oscillation `max - min` of `log x - log y`, which is subadditive
  dist_triangle x y z := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp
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

/-- The distance of the open simplex is Hilbert's projective distance. -/
@[blueprint "lem:openSimplex-dist-eq"
  (title := "Distance on the open simplex")
  (latexEnv := "lemma")
  (statement := /-- The distance of $x, y \in \mathring{\Delta}_n$ is $d_{H}(x, y)$. -/)
  (proof := /-- By definition. -/)]
theorem OpenSimplex.dist_eq [Fintype ι] (x y : OpenSimplex ι) :
    dist x y = hilbertDist x.val y.val :=
  rfl

/-- **Birkhoff's contraction theorem**, completeness: the open simplex with Hilbert's projective
distance is a complete metric space.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 1.17(i). -/
@[blueprint "ctds:thm:Birkhoff:i"
  (title := "Birkhoff's Contraction Theorem: completeness")
  (statement := /-- $(\mathring{\Delta}_n, d_{H})$ is a complete metric space.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~1.17(i). -/)
  (proof := /-- $d_{H}$ is a metric on $\mathring{\Delta}_n$: by
    \cref{lem:hilbertDist-eq-iSup-sub-iInf}, $d_{H}(x, y)$ is the oscillation $\max - \min$ of $\log
    x - \log y$, so $d_{H}(x, x) = 0$, it is symmetric (\cref{lem:hilbertDist-comm}), and the
    triangle inequality holds because the maximum is subadditive and the minimum is superadditive.
    Since points of the simplex have equal sums, $|\log x_k - \log y_k| \le d_{H}(x, y)$ for every
    $k$ (\cref{lem:abs-log-sub-log-le-hilbertDist}); hence $d_{H}(x, y) = 0$ forces $x = y$. For
    completeness, the log coordinates $\Lambda(x) = (\log x_1, \dots, \log x_n)$ satisfy
    $\|\Lambda(x) - \Lambda(y)\|_\infty \le d_{H}(x, y) \le 2 \|\Lambda(x) - \Lambda(y)\|_\infty$,
    so $\Lambda$ is a uniform embedding of $\mathring{\Delta}_n$ into $(\mathbb{R}^n,
    \|\cdot\|_\infty)$. Its image $\{\xi : \sum_k e^{\xi_k} = 1\}$ is closed, hence complete. -/)]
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

/-- **Scale invariance**: Hilbert's distance depends only on the rays through `x` and `y`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.3, (1.16). -/
@[blueprint "ctds:eq:Hilbert-metric-scale-invariance"
  (title := "Scale invariance of Hilbert's metric")
  (latexEnv := "lemma")
  (statement := /-- For $\alpha, \beta > 0$ and all $x, y$, $d_{H}(\alpha x, \beta y) = d_{H}(x,
    y)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E1.3, (1.16). -/)
  (proof := /-- Every ratio is multiplied by $\alpha / \beta$, so are the maximum and the minimum,
    and the factor cancels in their quotient. -/)]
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

/-- **Diagonal isometry**: a positive diagonal matrix preserves Hilbert's distance.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.3, (1.17). -/
@[blueprint "ctds:eq:Hilbert-metric-diagonal-isometry"
  (title := "Diagonal isometry of Hilbert's metric")
  (latexEnv := "lemma")
  (statement := /-- For $\gamma \in \mathbb{R}^q_{>0}$ and all $x, y$,
    $d_{H}(\operatorname{diag}(\gamma) x, \operatorname{diag}(\gamma) y) = d_{H}(x, y)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E1.3, (1.17). -/)
  (proof := /-- $(\gamma_i x_i) / (\gamma_i y_i) = x_i / y_i$ for every $i$. -/)]
theorem hilbertDist_diagonal_mulVec [Fintype ι] [DecidableEq ι] {γ : ι → ℝ}
    (hγ : ∀ i, 0 < γ i)
    (x y : ι → ℝ) :
    hilbertDist (diagonal γ *ᵥ x) (diagonal γ *ᵥ y) = hilbertDist x y := by
  simp only [hilbertDist, mulVec_diagonal, mul_div_mul_left _ _ (hγ _).ne']

/-- **Reciprocal isometry**: entrywise inversion preserves Hilbert's distance between positive
vectors.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.3, (1.18). -/
@[blueprint "ctds:eq:Hilbert-metric-reciprocal-isometry"
  (title := "Reciprocal isometry of Hilbert's metric")
  (latexEnv := "lemma")
  (statement := /-- For $x, y \in \mathbb{R}^q_{>0}$, $d_{H}(\mathbb{1}_q \oslash x, \mathbb{1}_q
    \oslash y) = d_{H}(x, y)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E1.3, (1.18). -/)
  (proof := /-- $(1/x_i) / (1/y_i) = y_i / x_i$, so the left side is $d_{H}(y, x)$, which equals
    $d_{H}(x, y)$ by symmetry of $d_{H}$ on positive vectors (\cref{lem:hilbertDist-comm}). -/)]
theorem hilbertDist_one_div [Finite ι] {x y : ι → ℝ}
    (hx : ∀ i, 0 < x i)
    (hy : ∀ i, 0 < y i) :
    hilbertDist (1 / x) (1 / y) = hilbertDist x y := by
  rw [hilbertDist_comm hx hy]
  simp only [hilbertDist, Pi.div_apply, Pi.one_apply, one_div, inv_div_inv]

/-- Entrywise division of a positive vector `γ` by positive vectors preserves Hilbert's distance.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.3. -/
@[blueprint "ctds:ex:Hilbert-Birkhoff:division-isometry"
  (title := "Division isometry of Hilbert's metric")
  (latexEnv := "lemma")
  (statement := /-- For $\gamma, x, y \in \mathbb{R}^q_{>0}$, $d_{H}(\gamma \oslash x, \gamma
    \oslash y) = d_{H}(x, y)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E1.3. -/)
  (proof := /-- $\gamma \oslash x = \operatorname{diag}(\gamma)(\mathbb{1}_q \oslash x)$: compose
    the reciprocal isometry \cref{ctds:eq:Hilbert-metric-reciprocal-isometry} with the diagonal
    isometry \cref{ctds:eq:Hilbert-metric-diagonal-isometry}. -/)]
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

/-- The hyperbolic tangent is strictly increasing. -/
@[blueprint "lem:real-tanh-strictMono"
  (title := "The hyperbolic tangent is strictly increasing")
  (latexEnv := "lemma")
  (statement := /-- $\tanh : \mathbb{R} \to \mathbb{R}$ is strictly increasing. -/)
  (proof := /-- For $x < y$, with $\tanh = \sinh / \cosh$ and $\cosh > 0$, cross-multiplying
    turns $\tanh x < \tanh y$ into $\sinh x \cosh y < \sinh y \cosh x$, that is,
    $\sinh(y - x) > 0$. -/)]
theorem Real.tanh_strictMono : StrictMono tanh := by
  intro x y hxy
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, div_lt_div_iff₀ (cosh_pos x) (cosh_pos y)]
  have h := sinh_sub y x
  have : 0 < sinh (y - x) := sinh_pos_iff.2 (by linarith)
  linarith

/-- **The derivative of the hyperbolic tangent**: `tanh' = 1 - tanh²`. -/
@[blueprint "lem:real-hasDerivAt-tanh"
  (title := "Derivative of the hyperbolic tangent")
  (latexEnv := "lemma")
  (statement := /-- At every $x \in \mathbb{R}$, $\tanh$ has derivative $1 - \tanh^2 x$. -/)
  (proof := /-- With $\tanh = \sinh / \cosh$, the quotient rule gives
    $(\cosh^2 x - \sinh^2 x) / \cosh^2 x = 1 - \tanh^2 x$. -/)]
theorem Real.hasDerivAt_tanh (x : ℝ) : HasDerivAt tanh (1 - tanh x ^ 2) x := by
  have h := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne'
  rw [show sinh / cosh = tanh from funext fun y => (tanh_eq_sinh_div_cosh y).symm] at h
  convert h using 1
  rw [tanh_eq_sinh_div_cosh]
  field_simp [(cosh_pos x).ne']

/-- **Weight-change bound**: for probability vectors `u, v` with positive entries, half their
`ℓ¹` distance is at most `tanh (hilbertDist u v / 4)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.3, (1.19). -/
@[blueprint "ctds:eq:Birkhoff-weight-change"
  (title := "Weight-change bound")
  (latexEnv := "lemma")
  (statement := /-- For $u, v \in \mathring{\Delta}_n$, $\tfrac12 \|u - v\|_{1} \le
    \tanh\bigl(d_{H}(u, v) / 4\bigr)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E1.3, (1.19). -/)
  (proof := /-- Let $r_k = u_k / v_k$, with extreme values $r_{\min} \le r_{\max}$, so that
    $d_{H}(u, v) = \log(r_{\max} / r_{\min})$ by \cref{lem:hilbertDist-eq-iSup-sub-iInf}. Since
    $\sum_k v_k = \sum_k v_k r_k = 1$, $r_{\min} \le 1 \le r_{\max}$. If $r_{\min} = r_{\max}$, then
    $u = v$. Otherwise the chord of the convex function $r \mapsto |r - 1|$ on $[r_{\min},
    r_{\max}]$, weighted by $v_k$ and summed, gives $\frac12 \|u - v\|_1 \le (r_{\max} - 1)(1 -
    r_{\min}) / (r_{\max} - r_{\min})$. With $a = \sqrt{r_{\max}}$, $b = \sqrt{r_{\min}}$, this is
    at most $(a - b)/(a + b) = \tanh\bigl(d_{H}(u, v) / 4\bigr)$, the gap being $(ab - 1)^2 / (a^2 -
    b^2) \ge 0$. -/)]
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

/-- **Log-mean bound**: changing the positive weights `b` to `c` moves the logarithmic mean
`log (∑ₖ bₖ exp zₖ / ∑ₖ bₖ)` by at most `tanh (hilbertDist b c / 4)` times the oscillation
`max z - min z`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.3, (1.20). -/
@[blueprint "ctds:eq:Birkhoff-log-means"
  (title := "Log-mean bound")
  (latexEnv := "lemma")
  (statement := /-- For $n \ge 1$, $b, c \in \mathbb{R}^n_{>0}$ and $z \in \mathbb{R}^n$, the
    logarithmic means $L_b(z) = \log\bigl(\sum_k b_k e^{z_k} / \sum_k b_k\bigr)$ satisfy
    $|L_b(z) - L_c(z)| \le \tanh\bigl(d_{H}(b, c) / 4\bigr) (\max_k z_k - \min_k z_k)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E1.3, (1.20). -/)
  (proof := /-- Let $f(s) = L_b(sz) - L_c(sz)$, so $f(0) = 0$ and $f(1) = L_b(z) - L_c(z)$.
    Differentiating the logarithms, $f'(s) = \sum_k (u_k - v_k) z_k$ with $u_k = b_k e^{s z_k} /
    \sum_l b_l e^{s z_l}$ and $v_k = c_k e^{s z_k} / \sum_l c_l e^{s z_l}$, two probability vectors
    with $d_{H}(u, v) = d_{H}(b, c)$ by \cref{ctds:eq:Hilbert-metric-scale-invariance} and
    \cref{ctds:eq:Hilbert-metric-diagonal-isometry}. Since $\sum_k (u_k - v_k) = 0$, with $m$ the
    midpoint of $\min z$ and $\max z$, $f'(s) = \sum_k (u_k - v_k)(z_k - m) \le \frac12 \|u - v\|_1
    (\max z - \min z)$, and \cref{ctds:eq:Birkhoff-weight-change} bounds $\frac12 \|u - v\|_1$ by
    $\tanh\bigl(d_{H}(b, c) / 4\bigr)$. The mean value theorem on $[0, 1]$ gives the upper bound
    on $L_b(z) - L_c(z)$; exchanging $b$ and $c$, with $d_{H}(c, b) = d_{H}(b, c)$
    (\cref{lem:hilbertDist-comm}), gives the lower one. -/)]
theorem abs_log_sum_mul_exp_div_sub_le [Fintype ι] [Nonempty ι] {b c : ι → ℝ}
    (hb : ∀ k, 0 < b k)
    (hc : ∀ k, 0 < c k)
    (z : ι → ℝ) :
    |log ((∑ k, b k * exp (z k)) / ∑ k, b k) - log ((∑ k, c k * exp (z k)) / ∑ k, c k)| ≤
      tanh (hilbertDist b c / 4) * ((⨆ k, z k) - ⨅ k, z k) := by
  -- the upper bound for every pair of positive weights; swapping `b` and `c` gives the lower one
  have key : ∀ b c : ι → ℝ, (∀ k, 0 < b k) → (∀ k, 0 < c k) →
      log ((∑ k, b k * exp (z k)) / ∑ k, b k) - log ((∑ k, c k * exp (z k)) / ∑ k, c k) ≤
        tanh (hilbertDist b c / 4) * ((⨆ k, z k) - ⨅ k, z k) := by
    intro b c hb hc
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
    -- mean value theorem on `[0, 1]` for
    -- `f(s) = log ∑ₖ bₖ exp (s zₖ) - log ∑ₖ cₖ exp (s zₖ)`, which differs from
    -- `L_b(sz) - L_c(sz)` by the constant `log ∑ₖ cₖ - log ∑ₖ bₖ`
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
  rw [abs_le]
  refine ⟨?_, key b c hb hc⟩
  have h := key c b hc hb
  rw [hilbertDist_comm hc hb] at h
  linarith

end LogMean

/-! ## Birkhoff's contraction coefficient -/

namespace Matrix

variable {m n : Type*} [Fintype n]

/-- The **largest cross-ratio** `Φ(A) = max_{i,j,k,l} a_ik a_jl / (a_jk a_il)` of the entries of a
matrix with positive entries.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.3. -/
@[blueprint "ctds:ex:Hilbert-Birkhoff:cross-ratio"
  (title := "Largest cross-ratio")
  (statement := /-- For $A \in \mathbb{R}^{p \times n}$ with positive entries, $\Phi(A) = \max_{i,
    j, k, l} \dfrac{a_{ik} a_{jl}}{a_{jk} a_{il}}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E1.3. -/)]
noncomputable def maxCrossRatio (A : Matrix m n ℝ) : ℝ :=
  ⨆ i, ⨆ j, ⨆ k, ⨆ l, A i k * A j l / (A j k * A i l)

omit [Fintype n] in
/-- A nonnegative bound on every cross-ratio of the entries of `A` bounds `Φ(A)`. -/
theorem maxCrossRatio_le {A : Matrix m n ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j k l, A i k * A j l / (A j k * A i l) ≤ c) : maxCrossRatio A ≤ c :=
  Real.iSup_le (fun i => Real.iSup_le (fun j => Real.iSup_le (fun k => Real.iSup_le (h i j k) hc)
    hc) hc) hc

omit [Fintype n] in
/-- For a matrix with positive entries, `Φ(A) ≥ 0`. -/
theorem maxCrossRatio_nonneg {A : Matrix m n ℝ} (hA : A.IsPositive) : 0 ≤ maxCrossRatio A :=
  Real.iSup_nonneg fun i => Real.iSup_nonneg fun j => Real.iSup_nonneg fun k =>
    Real.iSup_nonneg fun l => (div_pos (mul_pos (hA i k) (hA j l)) (mul_pos (hA j k) (hA i l))).le

/-- The **projective diameter** of the image of a matrix with positive entries: the supremum of
the Hilbert distances `hilbertDist (A x) (A y)` over positive vectors `x, y`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.3. -/
@[blueprint "ctds:ex:Hilbert-Birkhoff:projective-diameter"
  (title := "Projective diameter")
  (statement := /-- For $A \in \mathbb{R}^{p \times n}$ with positive entries, the \emph{projective
    diameter of the image of} $A$ is $\operatorname{diam}_{H}(A) = \sup_{x, y \in \mathbb{R}^n_{>0}}
    d_{H}(A x, A y)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E1.3. -/)]
noncomputable def projectiveDiam (A : Matrix m n ℝ) : ℝ :=
  ⨆ (x : n → ℝ) (_ : ∀ k, 0 < x k) (y : n → ℝ) (_ : ∀ k, 0 < y k),
    hilbertDist (A *ᵥ x) (A *ᵥ y)

/-- **Birkhoff's contraction coefficient** `κ(A) = tanh (diam_H(A) / 4)` of a matrix with positive
entries.  It is `< 1` by Mathlib's `Real.tanh_lt_one`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.3. -/
@[blueprint "ctds:ex:Hilbert-Birkhoff:contraction-coefficient"
  (title := "Birkhoff contraction coefficient")
  (statement := /-- For $A \in \mathbb{R}^{p \times n}$ with positive entries, the \emph{Birkhoff
    contraction coefficient} is $\kappa(A) = \tanh\bigl(\operatorname{diam}_{H}(A) / 4\bigr)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E1.3. -/)]
noncomputable def birkhoffCoeff (A : Matrix m n ℝ) : ℝ :=
  tanh (projectiveDiam A / 4)

omit [Fintype n] in
/-- Every cross-ratio of the entries of `A` is at most the largest one, `Φ(A)`. -/
@[blueprint "lem:le-maxCrossRatio"
  (title := "Cross-ratios are at most the largest one")
  (latexEnv := "lemma")
  (statement := /-- $\dfrac{a_{ik} a_{jl}}{a_{jk} a_{il}} \le \Phi(A)$ for all $i, j, k, l$. -/)
  (proof := /-- A term of a finite supremum is at most the supremum. -/)]
theorem le_maxCrossRatio [Finite m] [Finite n] (A : Matrix m n ℝ) (i j : m) (k l : n) :
    A i k * A j l / (A j k * A i l) ≤ maxCrossRatio A :=
  le_ciSup_of_le (Set.finite_range _).bddAbove i <|
    le_ciSup_of_le (Set.finite_range _).bddAbove j <|
      le_ciSup_of_le (Set.finite_range _).bddAbove k <|
        le_ciSup (Set.finite_range fun l => A i k * A j l / (A j k * A i l)).bddAbove l

omit [Fintype n] in
/-- For a matrix with positive entries, `Φ(A) ≥ 1`. -/
@[blueprint "lem:one-le-maxCrossRatio"
  (title := "The largest cross-ratio is at least one")
  (latexEnv := "lemma")
  (statement := /-- For $A \in \mathbb{R}^{p \times n}$, $p, n \ge 1$, with positive entries,
    $\Phi(A) \ge 1$. -/)
  (proof := /-- The cross-ratios with $i = j$ and $k = l$ are $1$ (\cref{lem:le-maxCrossRatio}).
    -/)]
theorem one_le_maxCrossRatio [Finite m] [Finite n] [Nonempty m] [Nonempty n] {A : Matrix m n ℝ}
    (hA : A.IsPositive) :
    1 ≤ maxCrossRatio A := by
  obtain ⟨i⟩ := ‹Nonempty m›
  obtain ⟨k⟩ := ‹Nonempty n›
  simpa [div_self (mul_pos (hA i k) (hA i k)).ne'] using le_maxCrossRatio A i i k k

omit [Fintype n] in
/-- For a matrix with positive entries, `Φ(Aᵀ) = Φ(A)`: transposition exchanges the row and the
column indices of the cross-ratios. -/
theorem maxCrossRatio_transpose [Finite m] [Finite n] {A : Matrix m n ℝ} (hA : A.IsPositive) :
    maxCrossRatio Aᵀ = maxCrossRatio A := by
  cases nonempty_fintype m
  cases nonempty_fintype n
  apply le_antisymm
  · refine maxCrossRatio_le (maxCrossRatio_nonneg hA) fun i j k l => ?_
    simpa only [transpose_apply, mul_comm (A k j)] using le_maxCrossRatio A k l i j
  · refine maxCrossRatio_le (maxCrossRatio_nonneg fun k i => hA i k) fun i j k l => ?_
    simpa only [transpose_apply, mul_comm (A j k)] using le_maxCrossRatio Aᵀ k l i j

/-- **Birkhoff's contraction theorem**, the diameter: the projective diameter of the image of a
positive matrix is `log Φ(A)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 1.17(ii). -/
@[blueprint "ctds:thm:Birkhoff:ii"
  (title := "Birkhoff's Contraction Theorem: the diameter")
  (statement := /-- For $A \in \mathbb{R}^{p \times n}$ with positive entries,
    $\operatorname{diam}_{H}(A) = \log \Phi(A)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~1.17(ii). -/)
  (proof := /-- For rows $i, j$ and positive $x, y$, $Q_{ij}(x, y) = \dfrac{(Ax)_i (Ay)_j}{(Ay)_i
    (Ax)_j} = \dfrac{\sum_{k,l} a_{ik} a_{jl} x_k y_l}{\sum_{k,l} a_{jk} a_{il} x_k y_l}$. A
    quotient of positive sums is at most the largest quotient of corresponding summands, so
    $Q_{ij}(x, y) \le \Phi(A)$ and $d_{H}(Ax, Ay) = \max_{i,j} \log Q_{ij}(x, y) \le \log \Phi(A)$.
    Conversely, for $i, j, k, l$ attaining $\Phi(A)$, $x^\varepsilon = e_k + \varepsilon
    \mathbb{1}_n$ and $y^\varepsilon = e_l + \varepsilon \mathbb{1}_n$ give $Q_{ij}(x^\varepsilon,
    y^\varepsilon) \to \Phi(A)$ as $\varepsilon \to 0^+$. -/)]
theorem projectiveDiam_eq_log_maxCrossRatio [Finite m] {A : Matrix m n ℝ}
    (hA : A.IsPositive) :
    projectiveDiam A = log (maxCrossRatio A) := by
  classical
  rcases isEmpty_or_nonempty m with hm | hm
  · simp [projectiveDiam, maxCrossRatio]
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [projectiveDiam, maxCrossRatio, hilbertDist, mulVec, dotProduct]
  have hΦ := one_le_maxCrossRatio hA
  have hpos : ∀ x : n → ℝ, (∀ k, 0 < x k) → ∀ i, 0 < (A *ᵥ x) i := fun _ hx => hA.mulVec_pos hx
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
  refine maxCrossRatio_le (exp_pos _).le fun i j k l => ?_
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

/-- For a matrix with positive entries, `κ(A) = tanh (log Φ(A) / 4)`. -/
theorem birkhoffCoeff_eq_tanh_log_maxCrossRatio [Finite m] {A : Matrix m n ℝ}
    (hA : A.IsPositive) :
    birkhoffCoeff A = tanh (log (maxCrossRatio A) / 4) := by
  rw [birkhoffCoeff, projectiveDiam_eq_log_maxCrossRatio hA]

/-- For a matrix with positive entries, `κ(A) ≥ 0`. -/
theorem birkhoffCoeff_nonneg [Finite m] {A : Matrix m n ℝ} (hA : A.IsPositive) :
    0 ≤ birkhoffCoeff A := by
  rw [birkhoffCoeff_eq_tanh_log_maxCrossRatio hA, ← tanh_zero]
  rcases isEmpty_or_nonempty m with hm | hm
  · simp [maxCrossRatio]
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [maxCrossRatio]
  exact Real.tanh_strictMono.monotone
    (div_nonneg (log_nonneg (one_le_maxCrossRatio hA)) four_pos.le)

/-- **Birkhoff's contraction theorem**, the diameter is attained on columns: the projective
diameter of the image of a positive matrix is the largest Hilbert distance between two columns.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 1.17(ii). -/
@[blueprint "ctds:thm:Birkhoff:ii:columns"
  (title := "Birkhoff's Contraction Theorem: the diameter on columns")
  (statement := /-- For $A \in \mathbb{R}^{p \times n}$ with positive entries,
    $\operatorname{diam}_{H}(A) = \max_{k, l} d_{H}(A e_k, A e_l)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~1.17(ii). -/)
  (proof := /-- $A e_k$ is the $k$-th column, so by definition of $d_{H}$, $\max_{k,l} d_{H}(A e_k,
    A e_l) = \max_{k,l} \max_{i,j} \log \dfrac{a_{ik} a_{jl}}{a_{jk} a_{il}} = \log \Phi(A)$;
    conclude with \cref{ctds:thm:Birkhoff:ii}. -/)]
theorem projectiveDiam_eq_iSup_hilbertDist_columns [Finite m] [DecidableEq n] {A : Matrix m n ℝ}
    (hA : A.IsPositive) :
    projectiveDiam A = ⨆ k, ⨆ l, hilbertDist (A *ᵥ Pi.single k 1) (A *ᵥ Pi.single l 1) := by
  rw [projectiveDiam_eq_log_maxCrossRatio hA]
  rcases isEmpty_or_nonempty m with hm | hm
  · simp [maxCrossRatio]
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
    refine maxCrossRatio_le (exp_pos _).le fun i j k l => ?_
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

/-- **Birkhoff's contraction theorem**, transposition: `κ(Aᵀ) = κ(A)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 1.17(ii). -/
@[blueprint "ctds:thm:Birkhoff:ii:transpose"
  (title := "Birkhoff's Contraction Theorem: transposition")
  (statement := /-- For $A \in \mathbb{R}^{p \times n}$ with positive entries, $\kappa(A^\top) =
    \kappa(A)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~1.17(ii). -/)
  (proof := /-- Transposition exchanges the row and the column indices in the cross-ratios, so
    $\Phi(A^\top) = \Phi(A)$; conclude with \cref{ctds:thm:Birkhoff:ii} for $A$ and $A^\top$. -/)]
theorem birkhoffCoeff_transpose [Fintype m] {A : Matrix m n ℝ}
    (hA : A.IsPositive) :
    birkhoffCoeff Aᵀ = birkhoffCoeff A := by
  rw [birkhoffCoeff_eq_tanh_log_maxCrossRatio (A := Aᵀ) fun k i => hA i k,
    birkhoffCoeff_eq_tanh_log_maxCrossRatio hA, maxCrossRatio_transpose hA]

/-- **Birkhoff's contraction theorem**, the coefficient bound: if the entries of `A` lie in
`[aₘᵢₙ, aₘₐₓ]` with `aₘᵢₙ > 0`, then `κ(A) ≤ (aₘₐₓ - aₘᵢₙ) / (aₘₐₓ + aₘᵢₙ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 1.17(ii). -/
@[blueprint "ctds:thm:Birkhoff:ii:bound"
  (title := "Birkhoff's Contraction Theorem: the coefficient bound")
  (statement := /-- Let $A \in \mathbb{R}^{p \times n}$, $p, n \ge 1$, and $0 < a_{\min} \le a_{ik}
    \le a_{\max}$ for all $i, k$. Then $\kappa(A) \le \dfrac{a_{\max} - a_{\min}}{a_{\max} +
    a_{\min}}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~1.17(ii). -/)
  (proof := /-- By \cref{ctds:thm:Birkhoff:ii}, $\kappa(A) = \tanh(\log \Phi(A) / 4) =
    \eta(\Phi(A))$ with $\eta(t) = (\sqrt t - 1)/(\sqrt t + 1)$, increasing on $[1, \infty)$. The
    entry bounds give $1 \le \Phi(A) \le (a_{\max}/a_{\min})^2$ (the lower bound from $i = j$), so
    $\kappa(A) \le \eta((a_{\max}/a_{\min})^2) = (a_{\max} - a_{\min})/(a_{\max} + a_{\min})$. -/)]
theorem birkhoffCoeff_le [Finite m] [Nonempty m] [Nonempty n] {A : Matrix m n ℝ} {aₘᵢₙ aₘₐₓ : ℝ}
    (haₘᵢₙ : 0 < aₘᵢₙ)
    (hlower : ∀ i k, aₘᵢₙ ≤ A i k)
    (hupper : ∀ i k, A i k ≤ aₘₐₓ) :
    birkhoffCoeff A ≤ (aₘₐₓ - aₘᵢₙ) / (aₘₐₓ + aₘᵢₙ) := by
  have hA : A.IsPositive := fun i k => haₘᵢₙ.trans_le (hlower i k)
  obtain ⟨i₁⟩ := ‹Nonempty m›
  obtain ⟨k₁⟩ := ‹Nonempty n›
  have haₘₐₓ : 0 < aₘₐₓ := (hA i₁ k₁).trans_le (hupper i₁ k₁)
  have hR : 0 < aₘₐₓ / aₘᵢₙ := div_pos haₘₐₓ haₘᵢₙ
  -- `1 ≤ Φ(A) ≤ (aₘₐₓ / aₘᵢₙ)²`, the lower bound from `i = j`
  have hΦ := one_le_maxCrossRatio hA
  have hΦR : maxCrossRatio A ≤ (aₘₐₓ / aₘᵢₙ) ^ 2 := by
    refine maxCrossRatio_le (by positivity) fun i j k l => ?_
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
  rw [birkhoffCoeff_eq_tanh_log_maxCrossRatio hA, tanh_eq, exp_neg]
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

/-- **Birkhoff's contraction theorem**: a matrix with positive entries contracts Hilbert's
projective distance by the factor `κ(A)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 1.17(iii). -/
@[blueprint "ctds:thm:Birkhoff:iii"
  (title := "Birkhoff's Contraction Theorem: contraction estimate")
  (statement := /-- For $A \in \mathbb{R}^{p \times n}$ with positive entries and $x, y \in
    \mathbb{R}^n_{>0}$, $d_{H}(A x, A y) \le \kappa(A) \, d_{H}(x, y)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~1.17(iii). -/)
  (proof := /-- Let $z_k = \log(x_k / y_k)$ and, for each row $i$, the weights $w^{(i)}_k = a_{ik}
    y_k$. Then $L_{w^{(i)}}(z) = \log((Ax)_i / (Ay)_i)$, and $d_{H}(w^{(i)}, w^{(j)}) = \log
    \max_{k,l} \frac{a_{ik} a_{jl}}{a_{jk} a_{il}} \le \log \Phi(A)$ by the diagonal isometry
    \cref{ctds:eq:Hilbert-metric-diagonal-isometry}. Also $\max_k z_k - \min_l z_l = d_{H}(x, y)$.
    For weights $b, c > 0$ the logarithmic mean $L_b(z) = \log(\sum_k b_k e^{z_k} / \sum_k b_k)$
    satisfies $|L_b(z) - L_c(z)| \le \tanh(d_{H}(b, c)/4)(\max_k z_k - \min_l z_l)$
    (\cref{ctds:eq:Birkhoff-log-means}): along $s \mapsto L_b(sz) - L_c(sz)$ the derivative is
    $\sum_k (u_k - v_k) z_k$ for two points $u, v$ of the open simplex with $d_{H}(u, v) = d_{H}(b,
    c)$, and $\frac12 \|u - v\|_1 \le \tanh(d_{H}(u, v)/4)$ by a chord bound on the ratios $u_k/v_k$
    (\cref{ctds:eq:Birkhoff-weight-change}). Hence, by monotonicity of $\tanh$ and
    \cref{ctds:thm:Birkhoff:ii}, $d_{H}(Ax, Ay) = \max_{i,j} (L_{w^{(i)}}(z) - L_{w^{(j)}}(z)) \le
    \tanh(\log \Phi(A) / 4) \, d_{H}(x, y) = \kappa(A) \, d_{H}(x, y)$. -/)]
theorem birkhoff_contraction [Finite m] {A : Matrix m n ℝ} {x y : n → ℝ}
    (hA : A.IsPositive)
    (hx : ∀ k, 0 < x k)
    (hy : ∀ k, 0 < y k) :
    hilbertDist (A *ᵥ x) (A *ᵥ y) ≤ birkhoffCoeff A * hilbertDist x y := by
  classical
  rcases isEmpty_or_nonempty m with hm | hm
  · simp [birkhoffCoeff_eq_tanh_log_maxCrossRatio hA, maxCrossRatio]
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [Subsingleton.elim x y]
  -- `d_H(Ax, Ay) = L_{w⁽ⁱ⁾}(z) - L_{w⁽ʲ⁾}(z)` for the extreme rows `i, j`, with
  -- `zₖ = log (xₖ / yₖ)` and the row weights `w⁽ⁱ⁾ₖ = a_ik yₖ`
  rw [hilbertDist_eq_iSup_sub_iInf (hA.mulVec_pos hx) (hA.mulVec_pos hy)]
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => log ((A *ᵥ x) i / (A *ᵥ y) i))
  obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := fun i => log ((A *ᵥ x) i / (A *ᵥ y) i))
  have hL : ∀ i, (A *ᵥ x) i / (A *ᵥ y) i =
      (∑ k, A i k * y k * exp (log (x k / y k))) / ∑ k, A i k * y k := fun i => by
    simp only [exp_log (div_pos (hx _) (hy _)), mulVec, dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp [(hy k).ne']
  rw [← hi, ← hj, hL i, hL j]
  refine ((le_abs_self _).trans (abs_log_sum_mul_exp_div_sub_le (fun k => mul_pos (hA i k) (hy k))
    (fun k => mul_pos (hA j k) (hy k)) _)).trans ?_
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
    exact Real.tanh_strictMono.monotone (div_le_div_of_nonneg_right hw four_pos.le)

end Matrix

end HilbertMetric
