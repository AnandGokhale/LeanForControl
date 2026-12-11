/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Analysis.FixedPoint
public import ControlLib.Analysis.Metric.HilbertMetric
public import ControlLib.LinearSystems.Stability.Continuous.LyapunovEquation
public import ControlLib.LinearSystems.Stability.DefsStability
public import ControlLib.LinearSystems.Stability.Discrete.Schur
public import ControlLib.MatrixAlgebra.Complexify
public import ControlLib.MatrixAlgebra.Metzler
public import ControlLib.MatrixAlgebra.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Architect
import ControlLib.Contraction.Norms.Lp
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Perron–Frobenius theory

* **Positive matrices.**  The power iteration `T(x) = A x / ‖A x‖₁` (`Matrix.powerIteration`) of a
  matrix with positive entries maps the simplex into the open simplex and is a contraction there
  for Hilbert's projective distance, with Birkhoff's coefficient `birkhoffCoeff A` as factor.
  Banach's theorem gives the positive eigenpair `(x⋆, λ⋆)` and Perron's theorem: `λ⋆` is
  positive, algebraically simple and strictly dominant, and its right and left eigenspaces are
  spanned by positive vectors.
* **Nonnegative matrices.**  The spectral radius `ρ(A)` (`Matrix.realSpectralRadius`) of a matrix
  with nonnegative entries is an eigenvalue, with right and left eigenvectors with nonnegative
  entries.  If the matrix is irreducible (Mathlib's `Matrix.IsIrreducible`: nonnegative, and its
  graph of positive entries is strongly connected by paths of positive length), `ρ(A)` is
  positive and algebraically simple, and its right and left eigenspaces are lines spanned by
  positive vectors.  If it is primitive (Mathlib's `Matrix.IsPrimitive`: some power is positive),
  `|ν| < ρ(A)` for every other eigenvalue `ν`.  A row-stochastic matrix has `ρ(A) = 1`, so if it
  is primitive its other real eigenvalues lie in `(-1, 1)`.  If `A` is irreducible with positive
  diagonal, `Aᵀ A` is irreducible (`Matrix.isIrreducible_transpose_mul`).
* **Metzler matrices** (`Matrix.IsMetzler`).  The same with the spectral abscissa `α(M)`
  (`Matrix.spectralAbscissa`) and the real part in place of `ρ` and the modulus: `α(M)` is an
  eigenvalue with nonnegative eigenvectors and, if the off-diagonal part `M - diagonal (diag M)`
  is irreducible, it is simple, `Re ν < α(M)` for every other eigenvalue `ν`, and positive
  eigenvectors span its eigenspaces.
* **Hurwitz Metzler matrices.**  A Metzler matrix is Hurwitz if and only if it maps some positive
  vector to a negative one, if and only if some positive vector is mapped to a negative one by
  its transpose, if and only if it has a diagonal Lyapunov matrix.  For a Schur `N`, `N - I` is
  Hurwitz (`Matrix.isHurwitz_sub_one_of_isSchur`).
* **Diagonal scaling and Schur nonnegative matrices.**  Multiplying a Hurwitz Metzler matrix on
  either side by a positive diagonal matrix keeps it Hurwitz and Metzler; for `d > 0` and `N ≥ 0`,
  `-diagonal d + N` is Hurwitz if and only if `D⁻¹ N` is Schur, if and only if `N D⁻¹` is Schur
  (`Matrix.isHurwitz_neg_diagonal_add_iff_isSchur_diagonal_inv_mul`,
  `Matrix.isHurwitz_neg_diagonal_add_iff_isSchur_mul_diagonal_inv`).

Complex eigenvalues are eigenpairs of `A.complexify`; a real eigenvalue is an eigenvalue of
`toLin' A`; algebraic multiplicity is the root multiplicity in the characteristic polynomial;
eigenspaces are those of `toLin' A`, the left ones those of `toLin' Aᵀ`.  The results for
nonnegative matrices come from the positive case by a limit and by positive powers; the Metzler
results from the nonnegative ones by a shift `M + γ • 1`.
-/

@[expose] public section

section Perron

open Filter Topology

namespace Matrix

variable {ι : Type*} [Fintype ι]

/-! ## The power iteration -/

/-- The **power iteration** of a square matrix `A`: `T(x) = A x / ‖A x‖₁`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.9. -/
@[blueprint "ctds:ex:Perron-from-Birkhoff:power-map"
  (title := "Power iteration")
  (statement := /-- The \emph{power iteration} of $A \in \mathbb{R}^{n \times n}$ is $T(x) = A x /
    \|A x\|_{1}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E1.9. -/)]
noncomputable def powerIteration (A : Matrix ι ι ℝ) (x : ι → ℝ) : ι → ℝ :=
  (∑ i, |(A *ᵥ x) i|)⁻¹ • (A *ᵥ x)

/-- The entries of the power iteration: `T(x)ᵢ = (A x)ᵢ / ‖A x‖₁`. -/
theorem powerIteration_apply (A : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    A.powerIteration x i = (∑ j, |(A *ᵥ x) j|)⁻¹ * (A *ᵥ x) i :=
  rfl

variable {A : Matrix ι ι ℝ}

/-- A matrix with positive entries maps the simplex to positive vectors. -/
@[blueprint "lem:mulVec-pos"
  (title := "Positive matrices map the simplex to positive vectors")
  (latexEnv := "lemma")
  (statement := /-- If $A \in \mathbb{R}^{n \times n}$ has positive entries, $x \ge 0$ and $\sum_i
    x_i = 1$, then $A x > 0$. -/)
  (proof := /-- Some $x_j$ is positive since $\sum_j x_j = 1$, and $x \ge 0$; so $(A x)_i = \sum_j
    a_{ij} x_j \ge a_{ij} x_j > 0$. -/)]
theorem mulVec_pos {x : ι → ℝ}
    (hA : A.IsPositive)
    (hx : ∀ i, 0 ≤ x i)
    (hx_sum : ∑ i, x i = 1)
    (i : ι) :
    0 < (A *ᵥ x) i := by
  obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
    (g := x) (by simp [hx_sum])
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hA i j).le (hx j))
    ⟨j, Finset.mem_univ _, mul_pos (hA i j) hj⟩

/-- **Projective contraction**, first half: for a matrix with positive entries, the power
iteration maps the simplex to positive vectors.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.9(i). -/
@[blueprint "ctds:ex:Perron-from-Birkhoff:i:pos"
  (title := "Projective contraction: positive values")
  (latexEnv := "lemma")
  (statement := /-- If $A \in \mathbb{R}^{n \times n}$ has positive entries and $x \in \Delta_n$,
    then $T(x) > 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E1.9(i). -/)
  (proof := /-- Each $x \in \Delta_n$ satisfies $x \ge 0$ and $x \ne 0$, so $A x > 0$ because $A$
    has positive entries. Hence $\|A x\|_{1} > 0$ and $T(x) = A x / \|A x\|_{1} > 0$. -/)]
theorem powerIteration_pos {x : ι → ℝ}
    (hA : A.IsPositive)
    (hx : ∀ i, 0 ≤ x i)
    (hx_sum : ∑ i, x i = 1)
    (i : ι) :
    0 < A.powerIteration x i :=
  mul_pos (inv_pos.2 (Finset.sum_pos (fun j _ => abs_pos.2 (mulVec_pos hA hx hx_sum j).ne')
    ⟨i, Finset.mem_univ _⟩)) (mulVec_pos hA hx hx_sum i)

/-- **Projective contraction**, first half: the power iteration of a matrix with positive entries
maps the simplex to vectors whose entries sum to `1`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.9(i). -/
@[blueprint "ctds:ex:Perron-from-Birkhoff:i:sum"
  (title := "Projective contraction: values in the simplex")
  (latexEnv := "lemma")
  (statement := /-- If $A \in \mathbb{R}^{n \times n}$ has positive entries and $x \in \Delta_n$,
    then the entries of $T(x)$ sum to $1$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E1.9(i). -/)
  (proof := /-- $A x > 0$ as in \cref{ctds:ex:Perron-from-Birkhoff:i:pos}, so $\|A x\|_{1}$ is the
    sum of the entries of $A x$, and the entries of $T(x)$ sum to $\|A x\|_{1} / \|A x\|_{1} = 1$.
    -/)]
theorem sum_powerIteration {x : ι → ℝ}
    (hA : A.IsPositive)
    (hx : ∀ i, 0 ≤ x i)
    (hx_sum : ∑ i, x i = 1) :
    ∑ i, A.powerIteration x i = 1 := by
  have h := mulVec_pos hA hx hx_sum
  simp only [powerIteration_apply, ← Finset.mul_sum, abs_of_pos (h _)]
  exact inv_mul_cancel₀ (Finset.sum_pos (fun j _ => h j) (Finset.nonempty_of_sum_ne_zero
    (by rw [hx_sum]; exact one_ne_zero))).ne'

end Matrix

namespace OpenSimplex

variable {ι : Type*} [Fintype ι]

/-- An index type that carries a point of the open simplex is nonempty. -/
@[blueprint "lem:openSimplex-nonempty-index"
  (title := "The open simplex needs an index")
  (latexEnv := "lemma")
  (statement := /-- If $\mathring{\Delta}_n$ has a point, then $n \ge 1$. -/)
  (proof := /-- The entries of $x$ sum to $1$, so there is at least one. -/)]
theorem nonempty_index (x : OpenSimplex ι) : Nonempty ι :=
  Finset.univ_nonempty_iff.1 <| Finset.nonempty_of_sum_ne_zero <| by
    rw [x.sum_eq_one]
    exact one_ne_zero

/-- The power iteration of a matrix with positive entries, as a map of the open simplex. -/
@[blueprint "def:openSimplex-powerIteration"
  (title := "Power iteration on the open simplex")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$ with positive entries, the power iteration
    (\cref{ctds:ex:Perron-from-Birkhoff:power-map}) as a map $T : \mathring{\Delta}_n \to
    \mathring{\Delta}_n$. -/)]
noncomputable def powerIteration (A : Matrix ι ι ℝ) (hA : A.IsPositive)
    (x : OpenSimplex ι) : OpenSimplex ι :=
  ⟨A.powerIteration x.val, A.powerIteration_pos hA (fun i => (x.pos i).le) x.sum_eq_one,
    A.sum_powerIteration hA (fun i => (x.pos i).le) x.sum_eq_one⟩

attribute [simps -fullyApplied] powerIteration

end OpenSimplex

namespace Matrix

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}

/-- **Projective contraction**: for a matrix with positive entries, the power iteration is a
contraction of the open simplex, with Hilbert's projective distance, with factor Birkhoff's
coefficient.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.9(i). -/
@[blueprint "ctds:ex:Perron-from-Birkhoff:i"
  (title := "Projective contraction")
  (statement := /-- If $A \in \mathbb{R}^{n \times n}$ has positive entries, the power iteration is
    a contraction of $(\mathring{\Delta}_n, d_{H})$ with factor $\kappa(A) < 1$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E1.9(i). -/)
  (proof := /-- By the scale invariance of $d_{H}$ and Birkhoff's Contraction Theorem, for $x, y \in
    \mathring{\Delta}_n$, $d_{H}(T(x), T(y)) = d_{H}(A x / \|A x\|_{1}, A y / \|A y\|_{1}) = d_{H}(A
    x, A y) \le \kappa(A) d_{H}(x, y)$, and $\kappa(A) < 1$ by the same theorem. -/)]
theorem contractingWith_powerIteration
    (hA : A.IsPositive) :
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

/-- A positive eigenvector in the open simplex of a matrix with positive entries is a fixed point
of the power iteration. -/
@[blueprint "lem:isFixedPt-powerIteration"
  (title := "Positive eigenvectors are fixed points of the power iteration")
  (latexEnv := "lemma")
  (statement := /-- If $A \in \mathbb{R}^{n \times n}$ has positive entries, $x^\star \in
    \mathring{\Delta}_n$ and $A x^\star = \lambda^\star x^\star$, then $T(x^\star) = x^\star$. -/)
  (proof := /-- $A x^\star > 0$ forces $\lambda^\star > 0$, so $\|A x^\star\|_{1} = \lambda^\star
    \|x^\star\|_{1} = \lambda^\star$ and $T(x^\star) = \lambda^\star x^\star / \lambda^\star =
    x^\star$. -/)]
theorem isFixedPt_powerIteration {xstar : OpenSimplex ι} {lamstar : ℝ}
    (hA : A.IsPositive)
    (hxstar : A *ᵥ xstar.val = lamstar • xstar.val) :
    Function.IsFixedPt (OpenSimplex.powerIteration A hA) xstar := by
  obtain ⟨i⟩ := xstar.nonempty_index
  have hlam : 0 < lamstar := by
    have h := mulVec_pos hA (fun i => (xstar.pos i).le) xstar.sum_eq_one i
    rw [hxstar, Pi.smul_apply, smul_eq_mul] at h
    exact pos_of_mul_pos_left h (xstar.pos i).le
  refine OpenSimplex.ext ?_
  simp only [OpenSimplex.powerIteration_val, powerIteration, hxstar, Pi.smul_apply, smul_eq_mul,
    abs_mul, abs_of_pos hlam, abs_of_pos (xstar.pos _), ← Finset.mul_sum, xstar.sum_eq_one,
    mul_one, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]

/-- **The positive eigenpair**: for a matrix with positive entries, the conditional eigenvalue
problem `A x = λ x`, `x` in the open simplex, has a unique solution with `λ > 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.9(ii). -/
@[blueprint "ctds:ex:Perron-from-Birkhoff:ii"
  (title := "The positive eigenpair")
  (statement := /-- If $A \in \mathbb{R}^{n \times n}$, $n \ge 1$, has positive entries, the problem
    $A x = \lambda x$, $x \in \mathring{\Delta}_n$, $\lambda > 0$, has a unique solution $(x^\star,
    \lambda^\star)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E1.9(ii). -/)
  (proof := /-- By completeness of $(\mathring{\Delta}_n, d_{H})$ (\cref{ctds:thm:Birkhoff:i}),
    \cref{ctds:ex:Perron-from-Birkhoff:i} and the Banach Contraction Theorem
    (\cref{ctds:thm:BCT:i}), $T$ has a unique fixed point $x^\star \in \mathring{\Delta}_n$. With
    $\lambda^\star = \|A x^\star\|_{1} > 0$, the equality $T(x^\star) = x^\star$ reads $A x^\star =
    \lambda^\star x^\star$. Conversely, if $A x = \lambda x$ for some $x \in \mathring{\Delta}_n$,
    then $A x > 0$ forces $\lambda > 0$, so $T(x) = \lambda x / (\lambda \|x\|_{1}) = x$; uniqueness
    of the fixed point gives $x = x^\star$ and then $\lambda = \|A x\|_{1} = \lambda^\star$. -/)]
theorem existsUnique_eigenpair_openSimplex [Nonempty ι]
    (hA : A.IsPositive) :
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


/-! ## Spectral dominance and simplicity -/

/-- **The positive left eigenvector**: for a matrix with positive entries and positive
eigenvector `x⋆` with eigenvalue `λ⋆`, there is a positive left eigenvector `w⋆` in the open
simplex with the same eigenvalue.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.9(iv). -/
@[blueprint "ctds:ex:Perron-from-Birkhoff:iv:left-eigenvector"
  (title := "The positive left eigenvector")
  (statement := /-- If $A \in \mathbb{R}^{n \times n}$ has positive entries, $x^\star \in
    \mathring{\Delta}_n$ and $A x^\star = \lambda^\star x^\star$, then $(w^\star)^\top A =
    \lambda^\star (w^\star)^\top$ for some $w^\star \in \mathring{\Delta}_n$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E1.9(iv). -/)
  (proof := /-- $A^\top$ has positive entries, so \cref{ctds:ex:Perron-from-Birkhoff:ii} gives
    $w^\star \in \mathring{\Delta}_n$ and $\widetilde{\lambda} > 0$ with $A^\top w^\star =
    \widetilde{\lambda} w^\star$. Then $\lambda^\star (w^\star)^\top x^\star = (w^\star)^\top A
    x^\star = \widetilde{\lambda} (w^\star)^\top x^\star$ and $(w^\star)^\top x^\star > 0$, so
    $\widetilde{\lambda} = \lambda^\star$. -/)]
theorem exists_left_eigenvector_openSimplex
    (hA : A.IsPositive)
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

/-- **Spectral dominance**: for a matrix with positive entries, every complex eigenvalue other
than the eigenvalue `λ⋆` of a positive eigenvector is strictly smaller than `λ⋆` in modulus.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.9(iv). -/
@[blueprint "ctds:ex:Perron-from-Birkhoff:iv:dominance"
  (title := "Spectral dominance")
  (statement := /-- If $A \in \mathbb{R}^{n \times n}$ has positive entries, $x^\star \in
    \mathring{\Delta}_n$ and $A x^\star = \lambda^\star x^\star$, then $|\nu| < \lambda^\star$ for
    every eigenvalue $\nu \in \mathbb{C}$ of $A$ with $\nu \ne \lambda^\star$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E1.9(iv). -/)
  (proof := /-- Let $A v = \nu v$ with $v \in \mathbb{C}^n \setminus \{0\}$. The triangle inequality
    gives $|\nu| |v_i| = |\sum_j a_{ij} v_j| \le \sum_j a_{ij} |v_j| = (A |v|)_i$, that is, $|\nu|
    |v| \le A |v|$. Multiplying on the left by the positive left eigenvector $w^\star$ of
    \cref{ctds:ex:Perron-from-Birkhoff:iv:left-eigenvector} gives $|\nu| (w^\star)^\top |v| \le
    \lambda^\star (w^\star)^\top |v|$, and $(w^\star)^\top |v| > 0$, so $|\nu| \le \lambda^\star$.
    If $|\nu| = \lambda^\star$, the nonnegative vector $A |v| - \lambda^\star |v|$ is orthogonal to
    $w^\star > 0$, hence zero, so the triangle inequality is an equality in every row. Take a row
    $i_0$ with $v_{i_0} \ne 0$ and let $s = \nu v_{i_0} = \sum_j a_{i_0 j} v_j$, so $|s| = \sum_j
    a_{i_0 j} |v_j|$. Then $\sum_j a_{i_0 j} (|s| |v_j| - \operatorname{Re}(\bar s v_j)) = |s|^2 -
    |s|^2 = 0$, a sum of nonnegative terms with $a_{i_0 j} > 0$, so $\operatorname{Re}(\bar s
    v_{i_0}) = |s| |v_{i_0}|$. Since $\bar s v_{i_0} = \bar \nu |v_{i_0}|^2$, this reads
    $\operatorname{Re} \nu = |\nu|$, so $\nu = |\nu| = \lambda^\star$. -/)]
theorem perron_norm_lt {ν : ℂ} {v : ι → ℂ}
    (hA : A.IsPositive)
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

/-- **Perron Theorem**, right eigenspace: for a matrix with positive entries, the eigenspace of
the positive eigenvalue `λ⋆` is the line through the positive eigenvector `x⋆`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 1.20(ii). -/
@[blueprint "ctds:thm:Perron:ii"
  (title := "Perron Theorem: right eigenspace")
  (statement := /-- If $A \in \mathbb{R}^{n \times n}$ has positive entries, $x^\star \in
    \mathring{\Delta}_n$ and $A x^\star = \lambda^\star x^\star$, then the eigenspace of $A$ for
    $\lambda^\star$ is the line through $x^\star$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~1.20(ii). -/)
  (proof := /-- Let $A u = \lambda^\star u$ with $u$ real, and let $t = \min_j u_j / x^\star_j$,
    attained at $j = k$. Then $z = u - t x^\star \ge 0$, $z_k = 0$ and $A z = \lambda^\star z$, so
    $\sum_j a_{kj} z_j = \lambda^\star z_k = 0$ is a vanishing sum of nonnegative terms with $a_{kj}
    > 0$; hence $z = 0$ and $u = t x^\star$. Conversely $x^\star$ is an eigenvector. -/)]
theorem perron_eigenspace [DecidableEq ι]
    (hA : A.IsPositive)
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

/-- **Perron Theorem**, left eigenspace: for a matrix with positive entries, the left eigenspace
of the positive eigenvalue `λ⋆` is spanned by a positive vector `w⋆`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 1.20(ii). -/
@[blueprint "ctds:thm:Perron:ii:left"
  (title := "Perron Theorem: left eigenspace")
  (statement := /-- If $A \in \mathbb{R}^{n \times n}$ has positive entries, $x^\star \in
    \mathring{\Delta}_n$ and $A x^\star = \lambda^\star x^\star$, then the eigenspace of $A^\top$
    for $\lambda^\star$ is the line through some $w^\star \in \mathring{\Delta}_n$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~1.20(ii). -/)
  (proof := /-- \cref{ctds:ex:Perron-from-Birkhoff:iv:left-eigenvector} gives $w^\star > 0$ with
    $A^\top w^\star = \lambda^\star w^\star$, and \cref{ctds:thm:Perron:ii} applied to the positive
    matrix $A^\top$ shows that it spans the eigenspace of $A^\top$. -/)]
theorem perron_eigenspace_transpose [DecidableEq ι]
    (hA : A.IsPositive)
    (hxstar : A *ᵥ xstar.val = lamstar • xstar.val) :
    ∃ wstar : OpenSimplex ι,
      Module.End.eigenspace (toLin' Aᵀ) lamstar = Submodule.span ℝ {wstar.val} := by
  obtain ⟨wstar, hw⟩ := exists_left_eigenvector_openSimplex hA hxstar
  exact ⟨wstar, perron_eigenspace (fun i j => hA j i) (by rw [mulVec_transpose]; exact hw)⟩

/-- **Algebraic simplicity**: for a matrix with positive entries, the eigenvalue `λ⋆` of a
positive eigenvector is a simple root of the characteristic polynomial.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.9(iv). -/
@[blueprint "ctds:ex:Perron-from-Birkhoff:iv:simple"
  (title := "Algebraic simplicity")
  (statement := /-- If $A \in \mathbb{R}^{n \times n}$ has positive entries, $x^\star \in
    \mathring{\Delta}_n$ and $A x^\star = \lambda^\star x^\star$, then $\lambda^\star$ is a simple
    root of the characteristic polynomial of $A$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E1.9(iv). -/)
  (proof := /-- The algebraic multiplicity of $\lambda^\star$ is the dimension of its maximal
    generalized eigenspace. Every generalized eigenvector is an eigenvector: by induction on $k$, if
    $(A - \lambda^\star I_n)^{k+1} u = 0$, then $(A - \lambda^\star I_n) u$ is an eigenvector, so it
    is $c x^\star$ by \cref{ctds:thm:Perron:ii}; multiplying on the left by the positive left
    eigenvector $w^\star$ of \cref{ctds:ex:Perron-from-Birkhoff:iv:left-eigenvector} annihilates the
    left-hand side, since $(w^\star)^\top (A - \lambda^\star I_n) = 0$, while the right-hand side is
    $c (w^\star)^\top x^\star$ with $(w^\star)^\top x^\star > 0$; so $c = 0$. Hence the maximal
    generalized eigenspace is the line through $x^\star$ (\cref{ctds:thm:Perron:ii}), of dimension
    $1$. -/)]
theorem perron_rootMultiplicity_eq_one [DecidableEq ι]
    (hA : A.IsPositive)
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

/-- **Perron Theorem**, dominant eigenvalue: a square matrix with positive entries has an
algebraically simple positive eigenvalue `λ` with `λ > |ν|` for every other eigenvalue `ν`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 1.20(i). -/
@[blueprint "ctds:thm:Perron:i"
  (title := "Perron Theorem: dominant eigenvalue")
  (statement := /-- A matrix $A \in \mathbb{R}^{n \times n}$, $n \ge 1$, with positive entries has
    an algebraically simple eigenvalue $\lambda > 0$ with $\lambda > |\nu|$ for every other
    eigenvalue $\nu \in \mathbb{C}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~1.20(i). -/)
  (proof := /-- Take the positive eigenpair $(x^\star, \lambda^\star)$ of
    \cref{ctds:ex:Perron-from-Birkhoff:ii}; $\lambda^\star$ is algebraically simple by
    \cref{ctds:ex:Perron-from-Birkhoff:iv:simple} and dominant by
    \cref{ctds:ex:Perron-from-Birkhoff:iv:dominance}. -/)]
theorem perron [Nonempty ι] [DecidableEq ι]
    (hA : A.IsPositive) :
    ∃ lam > 0, A.charpoly.rootMultiplicity lam = 1 ∧
      ∀ (ν : ℂ) (v : ι → ℂ), v ≠ 0 → A.complexify *ᵥ v = ν • v → ν ≠ lam → ‖ν‖ < lam := by
  obtain ⟨⟨xstar, lamstar⟩, ⟨hlam, hxstar⟩, -⟩ := existsUnique_eigenpair_openSimplex hA
  exact ⟨lamstar, hlam, perron_rootMultiplicity_eq_one hA hxstar,
    fun ν v hv hAv hν => perron_norm_lt hA hxstar hv hAv hν⟩

end Matrix

end Perron

namespace Matrix

open LinearSystems

/-! ## Nonnegative matrices -/

section Nonnegative

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

omit [DecidableEq ι] in
/-- If `A ≥ 0` and `wᵀ A ≤ μ wᵀ` entrywise for some `w > 0`, every complex eigenvalue of `A` has
modulus at most `μ`. -/
private theorem norm_le_of_vecMul_le (hA : A.IsNonnegative) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    {μ : ℝ} (hwA : ∀ j, (w ᵥ* A) j ≤ μ * w j) {ν : ℂ} {v : ι → ℂ} (hv : v ≠ 0)
    (hAv : A.complexify *ᵥ v = ν • v) : ‖ν‖ ≤ μ := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hv
  set a : ι → ℝ := fun j => ‖v j‖
  -- the triangle inequality, row by row: `|ν| |v| ≤ A |v|`
  have hrow : ∀ i, ‖ν‖ * a i ≤ (A *ᵥ a) i := fun i => by
    have hrowv : ν * v i = ∑ j, (A i j : ℂ) * v j := by
      simpa [mulVec, dotProduct] using (congrFun hAv i).symm
    calc ‖ν‖ * a i = ‖∑ j, (A i j : ℂ) * v j‖ := by rw [← hrowv, norm_mul]
      _ ≤ ∑ j, ‖(A i j : ℂ) * v j‖ := norm_sum_le _ _
      _ = (A *ᵥ a) i := by simp [mulVec, dotProduct, a, abs_of_nonneg (hA i _)]
  -- multiplied by `w > 0`: `|ν| wᵀ |v| ≤ wᵀ A |v| ≤ μ wᵀ |v|`, and `wᵀ |v| > 0`
  have hwa : 0 < w ⬝ᵥ a := Finset.sum_pos' (fun j _ => mul_nonneg (hw j).le (norm_nonneg _))
    ⟨i₀, Finset.mem_univ _, mul_pos (hw i₀) (norm_pos_iff.2 hi₀)⟩
  refine le_of_mul_le_mul_right ?_ hwa
  calc ‖ν‖ * (w ⬝ᵥ a) = w ⬝ᵥ (‖ν‖ • a) := by rw [dotProduct_smul, smul_eq_mul]
    _ ≤ w ⬝ᵥ (A *ᵥ a) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hrow j) (hw j).le
    _ = (w ᵥ* A) ⬝ᵥ a := dotProduct_mulVec _ _ _
    _ ≤ (μ • w) ⬝ᵥ a := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (by simpa using hwA j) (norm_nonneg _)
    _ = μ * (w ⬝ᵥ a) := by rw [smul_dotProduct, smul_eq_mul]

/-- **Perron–Frobenius Theorem**, nonnegative right eigenvector: a nonempty square matrix with
nonnegative entries has an eigenvector with nonnegative entries for its spectral radius `ρ(A)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.2(ii). -/
@[blueprint "ctds:thm:pf:ii"
  (title := "Perron--Frobenius Theorem: nonnegative right eigenvector")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$, $n \ge 1$, be nonnegative.  Then
    $A v = \rho(A) v$ for some nonnegative $v \in \mathbb{R}^n$, $v \ne 0$, where $\rho(A)$ is
    the spectral radius (\cref{ctds:sec:spectral:spectral-radius}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~A.2(ii). -/)
  (proof := /-- For $\delta > 0$ the matrix $A_\delta = A + \delta \mathbb{1}_n \mathbb{1}_n^\top$
    has positive entries, so it has a positive eigenpair $(x_\delta, \lambda_\delta)$ with
    $x_\delta$ in the open simplex and a positive left eigenvector $w_\delta$ with the same
    eigenvalue (\cref{ctds:ex:Perron-from-Birkhoff:ii},
    \cref{ctds:ex:Perron-from-Birkhoff:iv:left-eigenvector}).  The eigenvalues
    $\lambda_\delta = \|A_\delta x_\delta\|_{1}$ are bounded for $\delta \in (0, 1]$ and the
    simplex is compact, so along a sequence $\delta_k \to 0$ we get $x_{\delta_k} \to x$ and
    $\lambda_{\delta_k} \to \lambda$ with $x \ge 0$, $\mathbb{1}_n^\top x = 1$ and
    $A x = \lambda x$; so $\lambda \ge 0$ is an eigenvalue and $\lambda \le \rho(A)$
    (\cref{lem:norm-le-realSpectralRadius}).  If
    $A v = \nu v$ with $v \in \mathbb{C}^n \setminus \{0\}$, the triangle inequality gives
    $|\nu| |v| \le A |v| \le A_\delta |v|$ entrywise; multiplying on the left by
    $w_\delta > 0$ gives $|\nu| w_\delta^\top |v| \le \lambda_\delta w_\delta^\top |v|$ with
    $w_\delta^\top |v| > 0$, so $|\nu| \le \lambda_\delta$, and $|\nu| \le \lambda$ in the
    limit.  Hence $\rho(A) \le \lambda$, so $\lambda = \rho(A)$, and $x$ is the required
    eigenvector. -/)]
theorem perron_frobenius_exists_nonneg_eigenvector [Nonempty ι]
    (hA : A.IsNonnegative) :
    ∃ v ≠ 0, (∀ i, 0 ≤ v i) ∧ A *ᵥ v = A.realSpectralRadius • v := by
  -- `A_k = A + δ_k 𝟙𝟙ᵀ` with `δ_k = 1 / (k + 1)` has positive entries
  set δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hδ : ∀ k, 0 < δ k := fun k => by positivity
  have hδ1 : ∀ k, δ k ≤ 1 := fun k => div_le_one_of_le₀ (by simp) (by positivity)
  set B : ℕ → Matrix ι ι ℝ := fun k => A + of fun _ _ => δ k
  have hB : ∀ k i j, 0 < B k i j := fun k i j => add_pos_of_nonneg_of_pos (hA i j) (hδ k)
  -- its positive eigenpair `(x_k, λ_k)`
  choose p hp _ using fun k => existsUnique_eigenpair_openSimplex (hB k)
  have hBx : ∀ k, A *ᵥ (p k).1.val + δ k • (fun _ => 1) = (p k).2 • (p k).1.val := fun k => by
    rw [← (hp k).2, add_mulVec]
    ext i
    simp [mulVec, dotProduct, ← Finset.mul_sum, (p k).1.sum_eq_one]
  have hx1 : ∀ k j, (p k).1.val j ≤ 1 := fun k j => (p k).1.sum_eq_one ▸
    Finset.single_le_sum (fun i _ => ((p k).1.pos i).le) (Finset.mem_univ j)
  -- `λ_k = 𝟙ᵀ A_k x_k ≤ M`
  set M := ∑ i, ∑ j, (A i j + 1)
  have hlamM : ∀ k, (p k).2 ≤ M := fun k => by
    have h := congrArg (fun y => ∑ i, y i) (hp k).2
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, (p k).1.sum_eq_one, mul_one] at h
    rw [← h]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    calc B k i j * (p k).1.val j ≤ (A i j + 1) * 1 :=
          mul_le_mul (by change A i j + δ k ≤ A i j + 1; linarith [hδ1 k]) (hx1 k j)
            ((p k).1.pos j).le (by linarith [hA i j])
      _ = A i j + 1 := mul_one _
  -- a limit point `(x, λ)` along `δ_{φ k} → 0`, by compactness
  obtain ⟨⟨x, lam⟩, ⟨hx, hlam⟩, φ, hφ, hlim⟩ :=
    ((isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).prod isCompact_Icc).tendsto_subseq
      (x := fun k => ((p k).1.val, (p k).2)) fun k =>
        ⟨⟨fun i => ((p k).1.pos i).le, hx1 k⟩,
          (hp k).1.le, hlamM k⟩
  have hxlim : Filter.Tendsto (fun k => (p (φ k)).1.val) Filter.atTop (nhds x) :=
    (continuous_fst.tendsto _).comp hlim
  have hlamlim : Filter.Tendsto (fun k => (p (φ k)).2) Filter.atTop (nhds lam) :=
    (continuous_snd.tendsto _).comp hlim
  have hδlim : Filter.Tendsto (fun k => δ (φ k)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hsum : ∑ i, x i = 1 := tendsto_nhds_unique (f := fun k => ∑ i, (p (φ k)).1.val i)
    (((continuous_finsetSum _ fun i _ => continuous_apply i).tendsto x).comp hxlim)
    (tendsto_const_nhds.congr fun k => ((p (φ k)).1.sum_eq_one).symm)
  -- `A x = λ x`, the limit of `A x_k + δ_k 𝟙 = λ_k x_k`
  have hAx : A *ᵥ x = lam • x := by
    have h := tendsto_nhds_unique
      (f := fun k => A *ᵥ (p (φ k)).1.val + δ (φ k) • (fun _ : ι => (1 : ℝ)))
      ((((continuous_const.matrix_mulVec continuous_id).tendsto x).comp hxlim).add
        (hδlim.smul_const _))
      (by simp only [hBx]; exact hlamlim.smul hxlim)
    simpa using h
  -- `λ ≤ ρ(A)`: `λ` is an eigenvalue, with eigenvector `x`
  have hlamρ : lam ≤ A.realSpectralRadius := by
    have hmem : (lam : ℂ) ∈ spectrum ℂ A.complexify := by
      refine (mem_spectrum_iff_exists_eigenpair _ _).2 ⟨fun i => (x i : ℂ), fun h => ?_, ?_⟩
      · have := congrArg (fun y => ∑ i, (y i).re) h
        simp [hsum] at this
      · ext i
        have := congrFun hAx i
        simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
        simp only [mulVec, dotProduct, complexify_apply, Pi.smul_apply, smul_eq_mul]
        exact_mod_cast this
    simpa [abs_of_nonneg hlam.1] using norm_le_realSpectralRadius A hmem
  -- `ρ(A) ≤ λ`: every eigenvalue `ν` has `|ν| ≤ λ_k`, by the left eigenvector of `A_k`
  have hρlam : A.realSpectralRadius ≤ lam := by
    refine Real.sSup_le ?_ hlam.1
    rintro _ ⟨ν, hν, rfl⟩
    obtain ⟨v, hv, hAv⟩ := (mem_spectrum_iff_exists_eigenpair _ _).1 hν
    refine ge_of_tendsto' hlamlim fun k => ?_
    obtain ⟨w, hw⟩ := exists_left_eigenvector_openSimplex (hB (φ k)) (hp (φ k)).2
    refine norm_le_of_vecMul_le hA w.pos (fun j => ?_) hv hAv
    have h := congrFun hw j
    simp only [Pi.smul_apply, smul_eq_mul, B, vecMul_add, Pi.add_apply] at h
    rw [← h]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => ?_)
    exact mul_nonneg (w.pos i).le (hδ _).le
  exact ⟨x, fun h => by simp [h] at hsum, fun i => hx.1 i,
    by rw [le_antisymm hρlam hlamρ]; exact hAx⟩

/-- **Perron–Frobenius Theorem**, dominant eigenvalue: the spectral radius `ρ(A)` of a nonempty
square matrix with nonnegative entries is an eigenvalue.  So `ρ(A)` is a real eigenvalue with
`ρ(A) ≥ |ν|` for every complex eigenvalue `ν`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.2(i). -/
@[blueprint "ctds:thm:pf:i"
  (title := "Perron--Frobenius Theorem: dominant eigenvalue")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$, $n \ge 1$, be nonnegative.  Then its
    spectral radius $\rho(A)$ (\cref{ctds:sec:spectral:spectral-radius}) is an eigenvalue of
    $A$: a real eigenvalue $\lambda = \rho(A)$ with $\lambda \ge |\nu|$ for every eigenvalue
    $\nu \in \mathbb{C}$ of $A$ (\cref{lem:norm-le-realSpectralRadius}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~A.2(i). -/)
  (proof := /-- The nonnegative eigenvector of \cref{ctds:thm:pf:ii} is an eigenvector for
    $\rho(A)$. -/)]
theorem perron_frobenius [Nonempty ι]
    (hA : A.IsNonnegative) :
    Module.End.HasEigenvalue (toLin' A) A.realSpectralRadius := by
  obtain ⟨v, hv, -, hAv⟩ := perron_frobenius_exists_nonneg_eigenvector hA
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨by rw [Module.End.mem_eigenspace_iff, toLin'_apply]; exact hAv, hv⟩

/-- **Perron–Frobenius Theorem**, nonnegative left eigenvector: a nonempty square matrix with
nonnegative entries has a left eigenvector with nonnegative entries for its spectral radius.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.2(ii). -/
@[blueprint "ctds:thm:pf:ii:left"
  (title := "Perron--Frobenius Theorem: nonnegative left eigenvector")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$, $n \ge 1$, be nonnegative.  Then
    $w^\top A = \rho(A) w^\top$ for some nonnegative $w \in \mathbb{R}^n$, $w \ne 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~A.2(ii). -/)
  (proof := /-- $A^\top$ is nonnegative and has the same characteristic polynomial, hence the
    same eigenvalues and spectral radius, as $A$; \cref{ctds:thm:pf:ii} applied to $A^\top$
    gives $w \ge 0$, $w \ne 0$, with $A^\top w = \rho(A) w$. -/)]
theorem perron_frobenius_exists_nonneg_left_eigenvector [Nonempty ι]
    (hA : A.IsNonnegative) :
    ∃ w ≠ 0, (∀ i, 0 ≤ w i) ∧ w ᵥ* A = A.realSpectralRadius • w := by
  obtain ⟨w, hw, hw0, hAw⟩ := perron_frobenius_exists_nonneg_eigenvector (A := Aᵀ) fun i j => hA j i
  -- `Aᵀ` has the same spectrum, hence the same spectral radius, as `A`
  exact ⟨w, hw, hw0, by rw [← mulVec_transpose, hAw, realSpectralRadius_transpose]⟩

/-- An eigenvector of a square matrix `B` for `c` is an eigenvector of `B ^ k` for `c ^ k`. -/
private theorem pow_mulVec_eq_smul {R : Type*} [CommRing R] {B : Matrix ι ι R} {u : ι → R}
    {c : R} (h : B *ᵥ u = c • u) (k : ℕ) :
    (B ^ k) *ᵥ u = c ^ k • u := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']

omit [DecidableEq ι] in
/-- A common nonnegative eigenvector `x ≠ 0` of `A` and of a matrix `B` with positive entries,
rescaled to the simplex, is a common eigenvector in the open simplex. -/
private theorem exists_openSimplex_eigenvector {B : Matrix ι ι ℝ} {x : ι → ℝ} {c μ : ℝ}
    (hB : ∀ i j, 0 < B i j) (hx0 : x ≠ 0) (hx : ∀ i, 0 ≤ x i)
    (hAx : A *ᵥ x = c • x) (hBx : B *ᵥ x = μ • x) :
    ∃ y : OpenSimplex ι, A *ᵥ y.val = c • y.val ∧ B *ᵥ y.val = μ • y.val := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hx0
  have hsum : 0 < ∑ i, x i := Finset.sum_pos' (fun i _ => hx i)
    ⟨i₀, Finset.mem_univ _, (hx i₀).lt_of_ne' hi₀⟩
  set y := (∑ i, x i)⁻¹ • x
  have hy : ∀ i, 0 ≤ y i := fun i => mul_nonneg (inv_nonneg.2 hsum.le) (hx i)
  have hys : ∑ i, y i = 1 := by
    simp only [y, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hsum.ne']
  have hBy : B *ᵥ y = μ • y := by rw [mulVec_smul, hBx, smul_comm]
  -- `B y > 0` and `B y = μ y`, so `y > 0`
  refine ⟨⟨y, fun i => (hy i).lt_of_ne fun h0 => ?_, hys⟩, by rw [mulVec_smul, hAx, smul_comm],
    hBy⟩
  have h := mulVec_pos hB hy hys i
  rw [hBy, Pi.smul_apply, ← h0, smul_zero] at h
  exact lt_irrefl _ h

/-- An irreducible matrix `A` has a power `(1 + A) ^ N` with positive entries. -/
private theorem IsIrreducible.exists_pow_one_add_pos
    (hA : A.IsIrreducible) :
    ∃ N : ℕ, ∀ i j, 0 < ((1 + A) ^ N) i j := by
  choose k hk0 hk using (isIrreducible_iff_exists_pow_pos hA.nonneg).1 hA
  refine ⟨Finset.univ.sup fun p : ι × ι => k p.1 p.2, fun i j => ?_⟩
  have hkN : k i j ≤ Finset.univ.sup fun p : ι × ι => k p.1 p.2 :=
    Finset.le_sup (f := fun p : ι × ι => k p.1 p.2) (Finset.mem_univ (i, j))
  -- `(1 + A)^N = ∑ₘ C(N, m) Aᵐ`, a sum of nonnegative terms, with `m = k i j` positive
  rw [add_comm, (Commute.one_right A).add_pow, Matrix.sum_apply]
  simp only [one_pow, mul_one, ← nsmul_eq_mul', Matrix.smul_apply]
  exact Finset.sum_pos' (fun m _ => nsmul_nonneg (pow_apply_nonneg hA.nonneg _ _ _) _)
    ⟨k i j, Finset.mem_range.2 (Nat.lt_succ_of_le hkN),
      nsmul_pos (hk i j) (Nat.choose_pos hkN).ne'⟩

/-- **Perron–Frobenius Theorem**, right eigenspace: for an irreducible nonnegative matrix, the
eigenspace of the spectral radius `ρ(A)` is the line through a positive vector.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.2(iv). -/
@[blueprint "ctds:thm:pf:iv"
  (title := "Perron--Frobenius Theorem: positive right eigenvector")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$ be nonnegative and irreducible: for all
    $i, j$ there is $k \ge 1$ with $(A^k)_{ij} > 0$, that is, its digraph of positive entries is
    strongly connected by paths of positive length.  Then the eigenspace of $A$ for $\rho(A)$ is
    spanned by a positive vector $v$: the right eigenvectors of $\rho(A)$ are unique and positive
    up to rescaling.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~A.2(iv). -/)
  (proof := /-- For $n = 0$ both sides are zero.  Otherwise \cref{ctds:thm:pf:ii} gives
    $v \ge 0$, $v \ne 0$ with $A v = \rho(A) v$.  Irreducibility gives, for all $i, j$, some
    $k_{ij} \ge 1$ with $(A^{k_{ij}})_{ij} > 0$; with $N = \max_{i,j} k_{ij}$, the matrix
    $B = (I_n + A)^N = \sum_{k=0}^{N} \binom{N}{k} A^k$ is positive.  Since
    $B v = (1 + \rho(A))^N v$ and $B v > 0$, $v > 0$, and $v / \|v\|_{1}$ is a positive
    eigenvector of $B$ in the open simplex.  Every eigenvector of $A$ for $\rho(A)$ is an
    eigenvector of $B$ for $(1 + \rho(A))^N$, and that eigenspace of the positive matrix $B$ is
    the line through $v$ (\cref{ctds:thm:Perron:ii}).  So the eigenspace of $A$ for $\rho(A)$
    lies in the line through $v$, and contains $v$. -/)]
theorem perron_frobenius_eigenspace
    (hA : A.IsIrreducible) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧
      Module.End.eigenspace (toLin' A) A.realSpectralRadius = Submodule.span ℝ {v} := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, isEmptyElim, Subsingleton.elim _ _⟩
  obtain ⟨v, hv0, hv, hAv⟩ := perron_frobenius_exists_nonneg_eigenvector hA.nonneg
  obtain ⟨N, hN⟩ := hA.exists_pow_one_add_pos
  -- an eigenvector of `A` for `ρ(A)` is one of `B = (1 + A)^N` for `(1 + ρ(A))^N`
  have hB : ∀ u, A *ᵥ u = A.realSpectralRadius • u →
      (1 + A) ^ N *ᵥ u = (1 + A.realSpectralRadius) ^ N • u := fun u hu =>
    pow_mulVec_eq_smul (by rw [add_mulVec, one_mulVec, hu, add_smul, one_smul]) N
  -- `B v > 0` makes `v > 0`; rescaled, it lies in the open simplex
  obtain ⟨x, hAx, hBx⟩ := exists_openSimplex_eigenvector hN hv0 hv hAv (hB v hAv)
  refine ⟨x.val, x.pos, le_antisymm (fun u hu => ?_)
    (Submodule.span_le.2 (Set.singleton_subset_iff.2 ?_))⟩
  · -- and that eigenspace of the positive matrix `B` is the line through `x`
    rw [← perron_eigenspace hN hBx, Module.End.mem_eigenspace_iff, toLin'_apply]
    rw [Module.End.mem_eigenspace_iff, toLin'_apply] at hu
    exact hB u hu
  · rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, toLin'_apply]
    exact hAx

/-- **Perron–Frobenius Theorem**, left eigenspace: for an irreducible nonnegative matrix, the left
eigenspace of the spectral radius `ρ(A)` is the line through a positive vector.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.2(iv). -/
@[blueprint "ctds:thm:pf:iv:left"
  (title := "Perron--Frobenius Theorem: positive left eigenvector")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$ be nonnegative and irreducible (as in
    \cref{ctds:thm:pf:iv}).  Then the eigenspace of $A^\top$ for $\rho(A)$ is spanned by a
    positive vector $w$: the left eigenvectors of $\rho(A)$ are unique and positive up to
    rescaling.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~A.2(iv). -/)
  (proof := /-- $A^\top$ is nonnegative and irreducible (Mathlib), with the same characteristic
    polynomial, hence the same spectral radius, as $A$; apply \cref{ctds:thm:pf:iv} to
    $A^\top$. -/)]
theorem perron_frobenius_eigenspace_transpose
    (hA : A.IsIrreducible) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧
      Module.End.eigenspace (toLin' Aᵀ) A.realSpectralRadius = Submodule.span ℝ {w} := by
  obtain ⟨w, hw, h⟩ := perron_frobenius_eigenspace hA.transpose
  refine ⟨w, hw, ?_⟩
  rwa [realSpectralRadius_transpose] at h

/-- **A positive matrix has a positive Perron eigenvector**: a positive right eigenvector for its
spectral radius, as it is irreducible. -/
@[blueprint "lem:isPositive-exists-pos-perron-eigenvector"
  (title := "Positive Perron eigenvector of a positive matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $B \in \mathbb{R}^{n \times n}$ be positive.  Then there is
    $v \in \mathbb{R}^n_{>0}$ with $B v = \rho(B) v$. -/)
  (proof := /-- $B$ is nonnegative and $(B^1)_{ij} > 0$ for all $i, j$, so $B$ is irreducible.
    The eigenspace of $B$ for $\rho(B)$ is spanned by a positive vector $v$
    (\cref{ctds:thm:pf:iv}), an eigenvector. -/)]
theorem IsPositive.exists_pos_perron_eigenvector {B : Matrix ι ι ℝ} (hB : B.IsPositive) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ B *ᵥ v = B.realSpectralRadius • v := by
  obtain ⟨v, hv, hvB⟩ := perron_frobenius_eigenspace
    ((isIrreducible_iff_exists_pow_pos fun i j => (hB i j).le).2
      fun i j => ⟨1, one_pos, by simpa using hB i j⟩)
  have hBv := hvB.ge (Submodule.mem_span_singleton_self v)
  rw [Module.End.mem_eigenspace_iff, toLin'_apply] at hBv
  exact ⟨v, hv, hBv⟩

/-- **A positive matrix has a positive left Perron eigenvector**: a positive left eigenvector for
its spectral radius. -/
@[blueprint "lem:isPositive-exists-pos-perron-eigenvector:left"
  (title := "Positive left Perron eigenvector of a positive matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $B \in \mathbb{R}^{n \times n}$ be positive.  Then there is
    $w \in \mathbb{R}^n_{>0}$ with $w^\top B = \rho(B) w^\top$. -/)
  (proof := /-- $B^\top$ is positive with $\rho(B^\top) = \rho(B)$; apply
    \cref{lem:isPositive-exists-pos-perron-eigenvector} to $B^\top$. -/)]
theorem IsPositive.exists_pos_perron_left_eigenvector {B : Matrix ι ι ℝ} (hB : B.IsPositive) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ w ᵥ* B = B.realSpectralRadius • w := by
  obtain ⟨w, hw, hBw⟩ := IsPositive.exists_pos_perron_eigenvector (B := Bᵀ) fun i j => hB j i
  rw [realSpectralRadius_transpose, mulVec_transpose] at hBw
  exact ⟨w, hw, hBw⟩

/-- **Perron–Frobenius Theorem**, positivity: the spectral radius of a nonempty irreducible
nonnegative matrix is positive.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.2(iii). -/
@[blueprint "ctds:thm:pf:iii:pos"
  (title := "Perron--Frobenius Theorem: positive dominant eigenvalue")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$, $n \ge 1$, be nonnegative and
    irreducible: for all $i, j$ there is $k \ge 1$ with $(A^k)_{ij} > 0$, that is, its digraph of
    positive entries is strongly connected by paths of positive length (so $A = [0]$ does not
    qualify).  Then $\rho(A) > 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~A.2(iii). -/)
  (proof := /-- $\rho(A) \ge 0$ by definition.  By \cref{ctds:thm:pf:iv}, $A v = \rho(A) v$ for
    some $v > 0$.  If $\rho(A) = 0$, then $A v = 0$ with $A \ge 0$ and $v > 0$ forces $A = 0$,
    whose digraph has no edge, so it is not irreducible.  Hence $\rho(A) > 0$. -/)]
theorem perron_frobenius_pos [Nonempty ι]
    (hA : A.IsIrreducible) :
    0 < A.realSpectralRadius := by
  obtain ⟨v, hv, h⟩ := perron_frobenius_eigenspace hA
  refine A.realSpectralRadius_nonneg.lt_of_ne fun h0 => ?_
  -- if `ρ(A) = 0`, then `A v = 0` with `v > 0` forces `A = 0`
  have hAv : A *ᵥ v = 0 := by
    have hmem : v ∈ Module.End.eigenspace (toLin' A) A.realSpectralRadius :=
      h ▸ Submodule.mem_span_singleton_self v
    rwa [Module.End.mem_eigenspace_iff, toLin'_apply, ← h0, zero_smul] at hmem
  have hA0 : A = 0 := by
    ext i j
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => mul_nonneg (hA.nonneg i l)
      (hv l).le).1 (congrFun hAv i) j (Finset.mem_univ _)
    exact (mul_eq_zero.1 h).resolve_right (hv j).ne'
  -- and the zero matrix is not irreducible
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨k, hk, hAk⟩ := (isIrreducible_iff_exists_pow_pos hA.nonneg).1 hA i i
  rw [hA0, zero_pow hk.ne'] at hAk
  exact lt_irrefl _ hAk

/-- **Perron–Frobenius Theorem**, simplicity: the spectral radius of a nonempty irreducible
nonnegative matrix is a simple root of its characteristic polynomial.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.2(iii). -/
@[blueprint "ctds:thm:pf:iii:simple"
  (title := "Perron--Frobenius Theorem: simple dominant eigenvalue")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$, $n \ge 1$, be nonnegative and
    irreducible (as in \cref{ctds:thm:pf:iii:pos}).  Then $\rho(A)$ is an algebraically simple
    eigenvalue of $A$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~A.2(iii). -/)
  (proof := /-- By \cref{ctds:thm:pf:iv}, $\rho(A)$ has an eigenvector $v > 0$.  With $N$ as in
    the proof of \cref{ctds:thm:pf:iv}, $B = (I_n + A)^N$ is positive and $v$ is a positive
    eigenvector of $B$ for $(1 + \rho(A))^N$.  Every generalized eigenvector of $A$ for
    $\rho(A)$ is a generalized eigenvector of $B$ for $(1 + \rho(A))^N$, since
    $B - (1 + \rho(A))^N I_n$ is a polynomial multiple of $A - \rho(A) I_n$.  By algebraic
    simplicity for the positive matrix $B$ (\cref{ctds:ex:Perron-from-Birkhoff:iv:simple}) the
    maximal generalized eigenspace of $B$ for $(1 + \rho(A))^N$ is one-dimensional, hence so is
    that of $A$ for $\rho(A)$, which contains $v$; the algebraic multiplicity of $\rho(A)$ is its
    dimension, $1$. -/)]
theorem perron_frobenius_rootMultiplicity_eq_one [Nonempty ι]
    (hA : A.IsIrreducible) :
    A.charpoly.rootMultiplicity A.realSpectralRadius = 1 := by
  obtain ⟨v, hv0, hv, hAv⟩ := perron_frobenius_exists_nonneg_eigenvector hA.nonneg
  obtain ⟨N, hN⟩ := hA.exists_pow_one_add_pos
  set ρ := A.realSpectralRadius
  -- `x > 0` is an eigenvector of `A` for `ρ` and of `B = (1 + A)^N` for `(1 + ρ)^N`
  obtain ⟨x, hAx, hBx⟩ := exists_openSimplex_eigenvector hN hv0 hv hAv
    (pow_mulVec_eq_smul (c := 1 + ρ) (by rw [add_mulVec, one_mulVec, hAv, add_smul, one_smul]) N)
  -- generalized eigenvectors of `A` for `ρ` are generalized eigenvectors of `B`: with
  -- `P = (X + 1)^N - (1 + ρ)^N`, `P(ρ) = 0`, so `B - (1 + ρ)^N I = P(A) = Q(A) (A - ρ I)`
  have hle : Module.End.maxGenEigenspace (toLin' A) ρ ≤
      Module.End.maxGenEigenspace (toLin' ((1 + A) ^ N)) ((1 + ρ) ^ N) := by
    set P : Polynomial ℝ := (Polynomial.X + 1) ^ N - Polynomial.C ((1 + ρ) ^ N)
    have hP : (Polynomial.X - Polynomial.C ρ) * (P /ₘ (Polynomial.X - Polynomial.C ρ)) = P :=
      Polynomial.mul_divByMonic_eq_iff_isRoot.2 (by simp [P, add_comm])
    have hPA : toLin' ((1 + A) ^ N) - (1 + ρ) ^ N • 1 = Polynomial.aeval (toLin' A) P := by
      rw [map_sub, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
        map_pow (Polynomial.aeval (toLin' A)), map_add (Polynomial.aeval (toLin' A)),
        Polynomial.aeval_X, map_one, toLin'_pow, map_add, toLin'_one, ← Module.End.one_eq_id,
        add_comm (1 : Module.End ℝ (ι → ℝ))]
    intro u hu
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hu
    refine (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨k, ?_⟩
    rw [hPA, ← map_pow, ← hP, mul_pow, mul_comm, map_mul, mul_apply_eq_comp, map_pow,
      map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      hk, map_zero]
  -- the algebraic multiplicities are the dimensions of the maximal generalized eigenspaces;
  -- that of `B` is `1` (Perron), and that of `A` contains `x ≠ 0`
  have hsimple := perron_rootMultiplicity_eq_one hN hBx
  rw [← charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_eq] at hsimple ⊢
  refine le_antisymm (hsimple ▸ Submodule.finrank_mono hle) (Submodule.one_le_finrank_iff.2
    ((Submodule.ne_bot_iff _).2 ⟨x.val, Module.End.eigenspace_le_maxGenEigenspace ?_, fun h => ?_⟩))
  · rw [Module.End.mem_eigenspace_iff, toLin'_apply]
    exact hAx
  · obtain ⟨i⟩ := ‹Nonempty ι›
    exact (x.pos i).ne' (by simp [h])

/-- **Perron–Frobenius Theorem**, strict dominance: for a primitive nonnegative matrix, every
complex eigenvalue `ν ≠ ρ(A)` satisfies `|ν| < ρ(A)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.2(v). -/
@[blueprint "ctds:thm:pf:v"
  (title := "Perron--Frobenius Theorem: strictly dominant eigenvalue")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$ be nonnegative and primitive ($A^k$ is
    positive for some $k \ge 1$).  Then $|\nu| < \rho(A)$ for every eigenvalue
    $\nu \in \mathbb{C}$ of $A$ with $\nu \ne \rho(A)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~A.2(v). -/)
  (proof := /-- Let $A v = \nu v$, $v \ne 0$, $\nu \ne \rho(A)$; then $|\nu| \le \rho(A)$
    (\cref{lem:norm-le-realSpectralRadius}), and suppose $|\nu| = \rho(A)$.  Let $A^k$ be
    positive; then so is $A^{k+1}$, since no row of $A$ vanishes.  Let $x \ge 0$, $x \ne 0$, with
    $A x = \rho(A) x$ (\cref{ctds:thm:pf:ii}).  For $m \in \{k, k + 1\}$, $A^m x = \rho(A)^m x$
    and $A^m x > 0$ since $A^m > 0$, so $\rho(A) > 0$ and $x > 0$; thus $(x / \|x\|_{1},
    \rho(A)^m)$ is the positive eigenpair of $A^m$ in the open simplex
    (\cref{ctds:ex:Perron-from-Birkhoff:ii}).  Also $A^m v = \nu^m v$ with $|\nu^m| = \rho(A)^m$,
    so spectral dominance for the positive matrix $A^m$
    (\cref{ctds:ex:Perron-from-Birkhoff:iv:dominance}) gives $\nu^m = \rho(A)^m$.  Then $\nu =
    \nu^{k+1} / \nu^k = \rho(A)$, a contradiction. -/)]
theorem perron_frobenius_norm_lt
    (hA : A.IsPrimitive)
    {ν : ℂ} {v : ι → ℂ}
    (hv : v ≠ 0)
    (hAv : A.complexify *ᵥ v = ν • v)
    (hν : ν ≠ A.realSpectralRadius) :
    ‖ν‖ < A.realSpectralRadius := by
  obtain ⟨i₀, -⟩ := Function.ne_iff.1 hv
  have : Nonempty ι := ⟨i₀⟩
  set ρ := A.realSpectralRadius
  refine (norm_le_realSpectralRadius A ((mem_spectrum_iff_exists_eigenpair _ _).2
    ⟨v, hv, hAv⟩)).lt_of_ne fun (heq : ‖ν‖ = ρ) => hν ?_
  obtain ⟨k, hk, hAk⟩ := hA.exists_pos_pow
  obtain ⟨x, hx0, hx, hAx⟩ := perron_frobenius_exists_nonneg_eigenvector hA.nonneg
  -- for a positive power `Aᵐ`: `x` rescaled is its positive eigenvector for `ρᵐ`, and
  -- `Aᵐ v = νᵐ v` with `|νᵐ| = ρᵐ`, so spectral dominance for `Aᵐ` forces `νᵐ = ρᵐ`
  have hpow : ∀ m, (∀ i j, 0 < (A ^ m) i j) → ν ^ m = (ρ : ℂ) ^ m := fun m hm => by
    obtain ⟨y, -, hy⟩ := exists_openSimplex_eigenvector hm hx0 hx hAx (pow_mulVec_eq_smul hAx m)
    by_contra hne
    have h := perron_norm_lt hm hy hv (by rw [complexify_pow]; exact pow_mulVec_eq_smul hAv m)
      (by push_cast; exact hne)
    rw [norm_pow, heq] at h
    exact lt_irrefl _ h
  -- `A^(k+1)` is positive too, since no row of `A` vanishes
  have hk1 : ∀ i j, 0 < (A ^ (k + 1)) i j := fun i j => by
    obtain ⟨l, hl⟩ : ∃ l, 0 < A i l := by
      have h := hAk i i
      rw [← Nat.sub_add_cancel hk, pow_succ', Matrix.mul_apply] at h
      obtain ⟨l, -, hl⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
        (by simpa using h)
      exact ⟨l, (hA.nonneg i l).lt_of_ne fun h0 => by simp [← h0] at hl⟩
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_pos' (fun l _ => mul_nonneg (hA.nonneg _ _)
      (pow_apply_nonneg hA.nonneg _ _ _)) ⟨l, Finset.mem_univ _, mul_pos hl (hAk l j)⟩
  -- so `ν = ν^(k+1) / ν^k = ρ`, unless `ρ = 0`, when `|ν| = 0`
  rcases eq_or_ne ρ 0 with h0 | h0
  · rw [h0, norm_eq_zero] at heq
    rw [heq, h0, Complex.ofReal_zero]
  · have h := hpow (k + 1) hk1
    rw [pow_succ, hpow k hAk, pow_succ] at h
    exact mul_left_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.2 h0)) h

/-- A row-stochastic matrix on a nonempty index type has spectral radius `1`. -/
@[blueprint "lem:realSpectralRadius-eq-one-of-mem-rowStochastic"
  (title := "The spectral radius of a row-stochastic matrix")
  (latexEnv := "lemma")
  (statement := /-- Every row-stochastic $A \in \mathbb{R}^{n \times n}$, $n \ge 1$, has
    spectral radius $\rho(A) = 1$. -/)
  (proof := /-- The spectral radius is at most the induced $\ell_\infty$ norm, the largest row
    sum, which is $1$. Since $A \mathbb{1}_n = \mathbb{1}_n$, $1$ is an eigenvalue, and
    \cref{lem:norm-le-realSpectralRadius} gives $1 \le \rho(A)$. -/)]
theorem realSpectralRadius_eq_one_of_mem_rowStochastic [Nonempty ι]
    (hA : A ∈ rowStochastic ℝ ι) :
    A.realSpectralRadius = 1 := by
  obtain ⟨hnn, h1⟩ := mem_rowStochastic.1 hA
  refine le_antisymm ((realSpectralRadius_le_opNorm (VectorNorm.lpNorm ℝ ⊤) A).trans ?_) ?_
  · rw [opNorm_linfty]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have h := congrFun h1 i
    simp only [mulVec, dotProduct, Pi.one_apply, mul_one] at h
    simp only [abs_of_nonneg (hnn i _), h, le_refl]
  · have h := norm_le_realSpectralRadius A ((ofReal_mem_spectrum_complexify_iff A 1).2
      ((mem_spectrum_iff_exists_eigenpair A 1).2 ⟨1, one_ne_zero, by rw [h1, one_smul]⟩))
    simpa using h

/-- For a primitive row-stochastic matrix, every real eigenvalue `μ ≠ 1` has `|μ| < 1`. -/
@[blueprint "lem:abs-lt-one-of-mem-rowStochastic-of-isPrimitive"
  (title := "Eigenvalues of a primitive row-stochastic matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$, $n \ge 1$, be row stochastic and
    primitive. Every real eigenvalue $\mu \neq 1$ of $A$ satisfies $|\mu| < 1$. -/)
  (proof := /-- By \cref{lem:realSpectralRadius-eq-one-of-mem-rowStochastic},
    $\rho(A) = 1$. The Perron-Frobenius theorem for primitive matrices (\cref{ctds:thm:pf:v})
    gives $|\mu| < \rho(A)$ for every eigenvalue $\mu \neq \rho(A)$. -/)]
theorem abs_lt_one_of_mem_rowStochastic_of_isPrimitive [Nonempty ι]
    (hA : A ∈ rowStochastic ℝ ι) (hprim : A.IsPrimitive) {μ : ℝ} (hμ : μ ∈ spectrum ℝ A)
    (hμ1 : μ ≠ 1) :
    |μ| < 1 := by
  obtain ⟨v, hv0, hv⟩ := (mem_spectrum_iff_exists_eigenpair _ _).1
    ((ofReal_mem_spectrum_complexify_iff A μ).2 hμ)
  have h := perron_frobenius_norm_lt hprim hv0 hv
    (by rw [realSpectralRadius_eq_one_of_mem_rowStochastic hA]; exact_mod_cast hμ1)
  rwa [realSpectralRadius_eq_one_of_mem_rowStochastic hA, Complex.norm_real,
    Real.norm_eq_abs] at h

end Nonnegative

/-! ## Metzler matrices -/

section Metzler

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}

/-- A real eigenpair of a real matrix is a complex eigenvalue of its complexification. -/
private lemma ofReal_mem_spectrum_complexify {A : Matrix ι ι ℝ} {μ : ℝ} {v : ι → ℝ}
    (hv : v ≠ 0) (hAv : A *ᵥ v = μ • v) :
    (μ : ℂ) ∈ spectrum ℂ A.complexify := by
  refine (mem_spectrum_iff_exists_eigenpair _ _).2 ⟨fun i => (v i : ℂ), ?_, ?_⟩
  · intro h
    exact hv (funext fun i => by simpa using congrFun h i)
  · ext i
    simpa [mulVec, dotProduct, Complex.ofReal_sum] using congrArg (fun w => ((w i : ℝ) : ℂ)) hAv

/-- **The shift identity**: if the shift `M + γ • 1` of a nonempty square matrix is nonnegative,
its spectral radius is `α(M) + γ`. -/
@[blueprint "lem:realSpectralRadius-add-smul-one"
  (title := "The shift identity")
  (latexEnv := "lemma")
  (statement := /-- Let $M \in \mathbb{R}^{n \times n}$, $n \ge 1$, and $\gamma \in \mathbb{R}$
    be such that $M + \gamma I_n$ is nonnegative.  Then
    $\rho(M + \gamma I_n) = \alpha(M) + \gamma$
    (\cref{ctds:sec:spectral:spectral-radius}, \cref{ctds:sec:spectral:spectral-abscissa}). -/)
  (proof := /-- The eigenpairs of $M + \gamma I_n$ are those of $M$ with the eigenvalue shifted
    by $\gamma$.  By \cref{ctds:thm:pf:i}, $\rho(M + \gamma I_n)$ is a real eigenvalue of
    $M + \gamma I_n$, so $\rho(M + \gamma I_n) - \gamma$ is a real eigenvalue of $M$ and
    $\rho(M + \gamma I_n) - \gamma \le \alpha(M)$ (\cref{lem:re-le-spectralAbscissa}).
    Conversely, the spectrum of $M$ is finite and nonempty (it contains
    $\rho(M + \gamma I_n) - \gamma$), so $\alpha(M) = \operatorname{Re}(\nu)$ for an
    eigenvalue $\nu$ of $M$; then $\nu + \gamma$ is an eigenvalue of $M + \gamma I_n$ and
    $\alpha(M) + \gamma = \operatorname{Re}(\nu + \gamma) \le |\nu + \gamma|
    \le \rho(M + \gamma I_n)$ (\cref{lem:norm-le-realSpectralRadius}). -/)]
theorem realSpectralRadius_add_smul_one [Nonempty ι] {γ : ℝ}
    (hM : ∀ i j, 0 ≤ (M + γ • (1 : Matrix ι ι ℝ)) i j) :
    (M + γ • (1 : Matrix ι ι ℝ)).realSpectralRadius = M.spectralAbscissa + γ := by
  have hσ := spectrum_complexify_add_smul_one M γ
  -- `ρ(M + γ I)` is a real eigenvalue of `M + γ I` (Perron--Frobenius), so `ρ(M + γ I) - γ` is
  -- an eigenvalue `ν₀` of `M`
  obtain ⟨v, hv, hSv⟩ := (mem_spectrum_iff_exists_eigenpair _ _).1
    (spectrum_toLin' (M + γ • 1) ▸ (perron_frobenius hM).mem_spectrum)
  obtain ⟨ν₀, hν₀, hν₀ρ⟩ := hσ ▸ ofReal_mem_spectrum_complexify hv hSv
  apply le_antisymm
  · have := re_le_spectralAbscissa M hν₀
    have := congrArg Complex.re hν₀ρ
    simp only [Complex.add_re, Complex.ofReal_re] at this
    linarith
  · -- `α(M)` is the real part of an eigenvalue `ν` of `M`, and `ν + γ` is one of `M + γ I`
    obtain ⟨ν, hν, hα⟩ := M.exists_mem_spectrum_re_eq_spectralAbscissa
    have hle := norm_le_realSpectralRadius _ (hσ ▸ Set.mem_image_of_mem (· + (γ : ℂ)) hν)
    have := Complex.re_le_norm (ν + γ)
    simp only [Complex.add_re, Complex.ofReal_re] at this
    linarith

/-- **Perron–Frobenius Theorem for Metzler matrices**, dominant eigenvalue: the spectral
abscissa `α(M)` of a nonempty Metzler matrix is an eigenvalue.  So `α(M)` is a real eigenvalue
with `α(M) ≥ Re ν` for every complex eigenvalue `ν`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.19(i). -/
@[blueprint "ctds:thm:pf:Metzler:i"
  (title := "Perron--Frobenius Theorem for Metzler matrices: dominant eigenvalue")
  (statement := /-- Let $M \in \mathbb{R}^{n \times n}$, $n \ge 1$, be Metzler
    (\cref{def:isMetzler}).  Then its spectral abscissa $\alpha(M)$
    (\cref{ctds:sec:spectral:spectral-abscissa}) is an eigenvalue of $M$: a real eigenvalue
    $\lambda = \alpha(M)$ with $\lambda \ge \operatorname{Re}(\nu)$ for every eigenvalue
    $\nu \in \mathbb{C}$ of $M$ (\cref{lem:re-le-spectralAbscissa}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~A.19(i). -/)
  (proof := /-- Pick $\gamma \ge \max_i |m_{ii}|$, so that $M + \gamma I_n$ is nonnegative; its
    eigenpairs are those of $M$ with the eigenvalue shifted by $\gamma$, and
    $\rho(M + \gamma I_n) = \alpha(M) + \gamma$ (\cref{lem:realSpectralRadius-add-smul-one}).
    By \cref{ctds:thm:pf:i}, $\alpha(M) + \gamma$ is an eigenvalue of $M + \gamma I_n$, so
    $\alpha(M)$ is an eigenvalue of $M$. -/)]
theorem perron_frobenius_metzler [Nonempty ι]
    (hM : M.IsMetzler) :
    Module.End.HasEigenvalue (toLin' M) M.spectralAbscissa := by
  obtain ⟨γ, hγ, -⟩ := exists_add_smul_one_nonneg hM
  have hρ := perron_frobenius hγ
  rw [realSpectralRadius_add_smul_one hγ] at hρ
  obtain ⟨v, hv, hSv⟩ := hρ.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff, toLin'_apply, mulVec_add_smul_one_eq_smul_iff] at hv
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.2 (by rwa [toLin'_apply]), hSv⟩

/-- **Perron–Frobenius Theorem for Metzler matrices**, nonnegative right eigenvector: a nonempty
Metzler matrix has an eigenvector with nonnegative entries for its spectral abscissa `α(M)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.19(ii). -/
@[blueprint "ctds:thm:pf:Metzler:ii"
  (title := "Perron--Frobenius Theorem for Metzler matrices: nonnegative right eigenvector")
  (statement := /-- Let $M \in \mathbb{R}^{n \times n}$, $n \ge 1$, be Metzler.  Then
    $M v = \alpha(M) v$ for some nonnegative $v \in \mathbb{R}^n$, $v \ne 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~A.19(ii). -/)
  (proof := /-- With $\gamma \ge \max_i |m_{ii}|$, $M + \gamma I_n$ is nonnegative with
    $\rho(M + \gamma I_n) = \alpha(M) + \gamma$ (\cref{lem:realSpectralRadius-add-smul-one}).
    \cref{ctds:thm:pf:ii} gives $v \ge 0$, $v \ne 0$, with
    $(M + \gamma I_n) v = (\alpha(M) + \gamma) v$, that is, $M v = \alpha(M) v$. -/)]
theorem perron_frobenius_metzler_exists_nonneg_eigenvector [Nonempty ι]
    (hM : M.IsMetzler) :
    ∃ v ≠ 0, (∀ i, 0 ≤ v i) ∧ M *ᵥ v = M.spectralAbscissa • v := by
  obtain ⟨γ, hγ, -⟩ := exists_add_smul_one_nonneg hM
  obtain ⟨v, hv, hv0, hMv⟩ := perron_frobenius_exists_nonneg_eigenvector hγ
  rw [realSpectralRadius_add_smul_one hγ, mulVec_add_smul_one_eq_smul_iff] at hMv
  exact ⟨v, hv, hv0, hMv⟩

/-- **Perron–Frobenius Theorem for Metzler matrices**, nonnegative left eigenvector: a nonempty
Metzler matrix has a left eigenvector with nonnegative entries for its spectral abscissa.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.19(ii). -/
@[blueprint "ctds:thm:pf:Metzler:ii:left"
  (title := "Perron--Frobenius Theorem for Metzler matrices: nonnegative left eigenvector")
  (statement := /-- Let $M \in \mathbb{R}^{n \times n}$, $n \ge 1$, be Metzler.  Then
    $w^\top M = \alpha(M) w^\top$ for some nonnegative $w \in \mathbb{R}^n$, $w \ne 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~A.19(ii). -/)
  (proof := /-- $M^\top$ is Metzler with the same characteristic polynomial, hence the same
    spectral abscissa, as $M$; apply \cref{ctds:thm:pf:Metzler:ii} to $M^\top$. -/)]
theorem perron_frobenius_metzler_exists_nonneg_left_eigenvector [Nonempty ι]
    (hM : M.IsMetzler) :
    ∃ w ≠ 0, (∀ i, 0 ≤ w i) ∧ w ᵥ* M = M.spectralAbscissa • w := by
  obtain ⟨w, hw, hw0, hMw⟩ := perron_frobenius_metzler_exists_nonneg_eigenvector
    (M := Mᵀ) fun i j hij => hM j i hij.symm
  rw [spectralAbscissa_transpose, mulVec_transpose] at hMw
  exact ⟨w, hw, hw0, hMw⟩

omit [Fintype ι] in
/-- A matrix with irreducible off-diagonal part has an irreducible shift `M + γ • 1` with positive
diagonal. -/
private lemma exists_add_smul_one_isIrreducible [Finite ι]
    (hM : (M - diagonal M.diag).IsIrreducible) :
    ∃ γ : ℝ, (M + γ • (1 : Matrix ι ι ℝ)).IsIrreducible ∧
      ∀ i, 0 < (M + γ • (1 : Matrix ι ι ℝ)) i i := by
  cases nonempty_fintype ι
  have hMetz : M.IsMetzler := fun i j hij => by simpa [hij] using hM.nonneg i j
  obtain ⟨γ, hS, hdiag⟩ := exists_add_smul_one_nonneg hMetz
  set B := M - diagonal M.diag
  set S := M + γ • (1 : Matrix ι ι ℝ)
  -- `0 ≤ B ≤ S` entrywise, hence `B ^ k ≤ S ^ k` entrywise
  have hBS : ∀ i j, B i j ≤ S i j := fun i j => by
    by_cases hij : i = j
    · subst hij; simpa [B] using (hdiag i).le
    · simp [B, S, hij]
  have hpow : ∀ k i j, (B ^ k) i j ≤ (S ^ k) i j := by
    intro k
    induction k with
    | zero => intro i j; simp
    | succ k ih =>
      intro i j
      simp only [pow_succ, Matrix.mul_apply]
      exact Finset.sum_le_sum fun l _ => mul_le_mul (ih i l) (hBS l j) (hM.nonneg l j)
        (pow_apply_nonneg hS k i l)
  refine ⟨γ, (isIrreducible_iff_exists_pow_pos hS).2 fun i j => ?_, hdiag⟩
  obtain ⟨k, hk, hBk⟩ := (isIrreducible_iff_exists_pow_pos hM.nonneg).1 hM i j
  exact ⟨k, hk, hBk.trans_le (hpow k i j)⟩

/-- An irreducible nonnegative matrix with positive diagonal is primitive: paths are padded with
self-loops. -/
private lemma isPrimitive_of_isIrreducible_of_diag_pos {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    (hdiag : ∀ i, 0 < A i i) : A.IsPrimitive := by
  -- a positive entry of `A ^ k` stays positive in `A ^ (k + 1) = A ^ k * A`, by the term `l = j`
  have hstep : ∀ k i j, 0 < (A ^ k) i j → 0 < (A ^ (k + 1)) i j := fun k i j h => by
    rw [pow_succ, Matrix.mul_apply]
    exact (mul_pos h (hdiag j)).trans_le (Finset.single_le_sum
      (fun l _ => mul_nonneg (pow_apply_nonneg hA.nonneg k i l) (hA.nonneg l j))
      (Finset.mem_univ j))
  choose k hk hAk using (isIrreducible_iff_exists_pow_pos hA.nonneg).1 hA
  refine ⟨hA.nonneg, ∑ i, ∑ j, k i j + 1, Nat.succ_pos _, fun i j => ?_⟩
  have hle : k i j ≤ ∑ i, ∑ j, k i j + 1 := by
    have h1 := Finset.single_le_sum (f := fun j => k i j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f := fun i => ∑ j, k i j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle
  rw [hm]
  clear hm
  induction m with
  | zero => simpa using hAk i j
  | succ m ih => exact hstep _ i j ih

omit [DecidableEq ι] in
/-- `Aᵀ A` is irreducible when `A` is irreducible with positive diagonal. -/
@[blueprint "lem:isIrreducible-transpose-mul"
  (title := "Irreducibility of the Gram matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$, $n \ge 1$, be nonnegative and
    irreducible with $a_{ii} > 0$ for all $i$. Then $A^\top A$ is irreducible. -/)
  (proof := /-- With $\delta = \min_i a_{ii} > 0$, the term $k = i$ of
    $(A^\top A)_{ij} = \sum_k a_{ki} a_{kj}$ gives $A^\top A \ge \delta A$ entrywise. Hence
    $(A^\top A)^k \ge \delta^k A^k$ for all $k$, and every positive entry of a power of $A$
    gives a positive entry of the same power of $A^\top A$. -/)]
theorem isIrreducible_transpose_mul [Nonempty ι] {A : Matrix ι ι ℝ}
    (hirr : A.IsIrreducible) (hdiag : ∀ i, 0 < A i i) :
    (Aᵀ * A).IsIrreducible := by
  classical
  set δ := Finset.univ.inf' Finset.univ_nonempty fun i ↦ A i i
  have hδ : 0 < δ := (Finset.lt_inf'_iff _).2 fun i _ ↦ hdiag i
  have hMnn : ∀ i j, 0 ≤ (Aᵀ * A) i j := fun i j ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hirr.nonneg k i) (hirr.nonneg k j)
  have hδA : ∀ i j, 0 ≤ (δ • A) i j := fun i j ↦ mul_nonneg hδ.le (hirr.nonneg i j)
  -- `δ A ≤ Aᵀ A` entrywise, by the term `k = i`
  have hle : ∀ i j, (δ • A) i j ≤ (Aᵀ * A) i j := fun i j ↦ by
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    calc δ * A i j ≤ A i i * A i j :=
          mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (hirr.nonneg i j)
      _ ≤ ∑ k, Aᵀ i k * A k j :=
          Finset.single_le_sum (f := fun k ↦ Aᵀ i k * A k j)
            (fun k _ ↦ mul_nonneg (hirr.nonneg k i) (hirr.nonneg k j)) (Finset.mem_univ i)
  have hpow : ∀ k i j, ((δ • A) ^ k) i j ≤ ((Aᵀ * A) ^ k) i j := by
    intro k
    induction k with
    | zero => intro i j; simp
    | succ k ih =>
      intro i j
      simp only [pow_succ, Matrix.mul_apply]
      exact Finset.sum_le_sum fun l _ ↦ mul_le_mul (ih i l) (hle l j) (hδA l j)
        (pow_apply_nonneg hMnn k i l)
  refine (isIrreducible_iff_exists_pow_pos hMnn).2 fun i j ↦ ?_
  obtain ⟨k, hk, hAk⟩ := (isIrreducible_iff_exists_pow_pos hirr.nonneg).1 hirr i j
  refine ⟨k, hk, lt_of_lt_of_le ?_ (hpow k i j)⟩
  rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
  exact mul_pos (pow_pos hδ k) hAk

/-- **Perron–Frobenius Theorem for Metzler matrices**, right eigenspace: for a Metzler matrix
whose off-diagonal part is irreducible, the eigenspace of the spectral abscissa `α(M)` is the
line through a positive vector.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.19(iv). -/
@[blueprint "ctds:thm:pf:Metzler:iv"
  (title := "Perron--Frobenius Theorem for Metzler matrices: positive right eigenvector")
  (statement := /-- Let $M \in \mathbb{R}^{n \times n}$ be Metzler and irreducible: its
    associated digraph, with an edge $(i, j)$, $i \ne j$, if and only if $m_{ij} > 0$, is
    strongly connected by paths of positive length (no $1 \times 1$ matrix qualifies, so
    $n \ne 1$).  Then the eigenspace of $M$ for $\alpha(M)$ is spanned by a positive vector:
    the right eigenvectors of $\alpha(M)$ are unique and positive up to rescaling.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~A.19(iv). -/)
  (proof := /-- For $n = 0$ both sides are zero.  Otherwise pick $\gamma > \max_i |m_{ii}|$.
    Then $M + \gamma I_n$ is nonnegative with positive diagonal, and its digraph of positive
    entries is the associated digraph of $M$ with a self-loop at each node, so it is
    irreducible.  It has the eigenspaces of $M$, with eigenvalues shifted by $\gamma$, and
    $\rho(M + \gamma I_n) = \alpha(M) + \gamma$ (\cref{lem:realSpectralRadius-add-smul-one});
    apply \cref{ctds:thm:pf:iv}. -/)]
theorem perron_frobenius_metzler_eigenspace
    (hM : (M - diagonal M.diag).IsIrreducible) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧
      Module.End.eigenspace (toLin' M) M.spectralAbscissa = Submodule.span ℝ {v} := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨0, isEmptyElim, Subsingleton.elim _ _⟩
  obtain ⟨γ, hS, -⟩ := exists_add_smul_one_isIrreducible hM
  obtain ⟨v, hv, hspan⟩ := perron_frobenius_eigenspace hS
  rw [realSpectralRadius_add_smul_one hS.nonneg] at hspan
  refine ⟨v, hv, ?_⟩
  rw [← hspan]
  ext x
  simp only [Module.End.mem_eigenspace_iff, toLin'_apply, mulVec_add_smul_one_eq_smul_iff]

/-- **Perron–Frobenius Theorem for Metzler matrices**, left eigenspace: for a Metzler matrix
whose off-diagonal part is irreducible, the left eigenspace of the spectral abscissa `α(M)` is
the line through a positive vector.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.19(iv). -/
@[blueprint "ctds:thm:pf:Metzler:iv:left"
  (title := "Perron--Frobenius Theorem for Metzler matrices: positive left eigenvector")
  (statement := /-- Let $M \in \mathbb{R}^{n \times n}$ be Metzler and irreducible (as in
    \cref{ctds:thm:pf:Metzler:iv}).  Then the eigenspace of $M^\top$ for $\alpha(M)$ is spanned
    by a positive vector: the left eigenvectors of $\alpha(M)$ are unique and positive up to
    rescaling.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~A.19(iv). -/)
  (proof := /-- $M^\top$ is Metzler with irreducible off-diagonal part (the transpose of that of
    $M$) and the same characteristic polynomial, hence the same spectral abscissa; apply
    \cref{ctds:thm:pf:Metzler:iv} to $M^\top$. -/)]
theorem perron_frobenius_metzler_eigenspace_transpose
    (hM : (M - diagonal M.diag).IsIrreducible) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧
      Module.End.eigenspace (toLin' Mᵀ) M.spectralAbscissa = Submodule.span ℝ {w} := by
  have hMT : (Mᵀ - diagonal Mᵀ.diag).IsIrreducible := by
    rw [diag_transpose, ← diagonal_transpose, ← transpose_sub]
    exact hM.transpose
  rw [← spectralAbscissa_transpose]
  exact perron_frobenius_metzler_eigenspace hMT

/-- **Positive dominant right eigenvector of an irreducible Metzler matrix**: if the off-diagonal
part of `M` is irreducible, then `M v = α(M) v` for some `v > 0`. -/
@[blueprint "lem:exists-pos-mulVec-eq-spectralAbscissa-smul"
  (title := "Positive dominant right eigenvector of an irreducible Metzler matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $M \in \mathbb{R}^{n \times n}$ be Metzler and irreducible (as in
    \cref{ctds:thm:pf:Metzler:iv}).  Then $M v = \alpha(M) v$ for some
    $v \in \mathbb{R}^n_{>0}$ (\cref{ctds:sec:spectral:spectral-abscissa}). -/)
  (proof := /-- The positive vector spanning the eigenspace of $\alpha(M)$
    (\cref{ctds:thm:pf:Metzler:iv}) lies in it. -/)]
theorem exists_pos_mulVec_eq_spectralAbscissa_smul
    (hM : (M - diagonal M.diag).IsIrreducible) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ M *ᵥ v = M.spectralAbscissa • v := by
  obtain ⟨v, hv, hspan⟩ := perron_frobenius_metzler_eigenspace hM
  have hmem : v ∈ Module.End.eigenspace (toLin' M) M.spectralAbscissa := by
    rw [hspan]
    exact Submodule.mem_span_singleton_self v
  rw [Module.End.mem_eigenspace_iff, toLin'_apply] at hmem
  exact ⟨v, hv, hmem⟩

/-- **Positive dominant left eigenvector of an irreducible Metzler matrix**: if the off-diagonal
part of `M` is irreducible, then `wᵀ M = α(M) wᵀ` for some `w > 0`. -/
@[blueprint "lem:exists-pos-vecMul-eq-spectralAbscissa-smul"
  (title := "Positive dominant left eigenvector of an irreducible Metzler matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $M \in \mathbb{R}^{n \times n}$ be Metzler and irreducible (as in
    \cref{ctds:thm:pf:Metzler:iv}).  Then $w^\top M = \alpha(M) w^\top$ for some
    $w \in \mathbb{R}^n_{>0}$ (\cref{ctds:sec:spectral:spectral-abscissa}). -/)
  (proof := /-- The positive vector spanning the eigenspace of $M^\top$ for $\alpha(M)$
    (\cref{ctds:thm:pf:Metzler:iv:left}) lies in it. -/)]
theorem exists_pos_vecMul_eq_spectralAbscissa_smul
    (hM : (M - diagonal M.diag).IsIrreducible) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ w ᵥ* M = M.spectralAbscissa • w := by
  obtain ⟨w, hw, hspan⟩ := perron_frobenius_metzler_eigenspace_transpose hM
  have hmem : w ∈ Module.End.eigenspace (toLin' Mᵀ) M.spectralAbscissa := by
    rw [hspan]
    exact Submodule.mem_span_singleton_self w
  rw [Module.End.mem_eigenspace_iff, toLin'_apply, mulVec_transpose] at hmem
  exact ⟨w, hw, hmem⟩

omit [Fintype ι] [DecidableEq ι] in
/-- A positive multiple of an irreducible matrix is irreducible. -/
@[blueprint "lem:isIrreducible-smul-of-pos"
  (title := "Positive multiples of irreducible matrices")
  (latexEnv := "lemma")
  (statement := /-- If $B \in \mathbb{R}^{n \times n}$ is nonnegative and irreducible and
    $d > 0$, then $d B$ is nonnegative and irreducible. -/)
  (proof := /-- $(d B)^k = d^k B^k$ has the positive entries of $B^k$. -/)]
theorem IsIrreducible.smul_of_pos [Finite ι] {B : Matrix ι ι ℝ} (hB : B.IsIrreducible) {d : ℝ}
    (hd : 0 < d) : (d • B).IsIrreducible := by
  cases nonempty_fintype ι
  classical
  have hnn : ∀ i j, 0 ≤ (d • B) i j := fun i j => mul_nonneg hd.le (hB.nonneg i j)
  refine (isIrreducible_iff_exists_pow_pos hnn).2 fun i j => ?_
  obtain ⟨k, hk, hBk⟩ := (isIrreducible_iff_exists_pow_pos hB.nonneg).1 hB i j
  have e : ((d • B) ^ k) i j = d ^ k * (B ^ k) i j := by
    rw [smul_pow]
    rfl
  exact ⟨k, hk, e ▸ mul_pos (pow_pos hd k) hBk⟩

omit [Fintype ι] in
/-- Adding a diagonal matrix and multiplying by a positive scalar preserve the irreducibility of
the off-diagonal part. -/
@[blueprint "lem:isIrreducible-diagonal-add-smul-sub-diagonal-diag"
  (title := "Irreducibility of the off-diagonal part of a diagonal shift")
  (latexEnv := "lemma")
  (statement := /-- Let $M \in \mathbb{R}^{n \times n}$ have irreducible off-diagonal part
    $M - [\operatorname{diag}(M)]$, let $D \in \mathbb{R}^n$ and $d > 0$.  Then
    $[D] + d M$ has irreducible off-diagonal part. -/)
  (proof := /-- The off-diagonal part of $[D] + d M$ is $d$ times that of $M$
    (\cref{lem:isIrreducible-smul-of-pos}). -/)]
theorem isIrreducible_diagonal_add_smul_sub_diagonal_diag [Finite ι]
    (hM : (M - diagonal M.diag).IsIrreducible) (D : ι → ℝ) {d : ℝ} (hd : 0 < d) :
    (diagonal D + d • M - diagonal (diagonal D + d • M).diag).IsIrreducible := by
  have h : diagonal D + d • M - diagonal (diagonal D + d • M).diag =
      d • (M - diagonal M.diag) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [h]
  exact hM.smul_of_pos hd

/-- **Positive dominant eigenvector of a Metzler matrix plus `δ 𝟙 𝟙ᵀ`**: for a Metzler `M` and
`δ > 0`, `M + δ 𝟙 𝟙ᵀ` has a positive right eigenvector for its spectral abscissa. -/
@[blueprint "lem:isMetzler-exists-pos-eigenvector-add-smul-vecMulVec-one"
  (title := "Positive dominant eigenvector of a Metzler matrix plus
    $\\delta \\mathbb{1} \\mathbb{1}^\\top$")
  (latexEnv := "lemma")
  (statement := /-- Let $M \in \mathbb{R}^{n \times n}$ be Metzler (\cref{def:isMetzler}),
    $\delta > 0$, and $M_\delta = M + \delta \mathbb{1}_n \mathbb{1}_n^\top$.  There is
    $v \in \mathbb{R}^n_{>0}$ with $M_\delta v = \alpha(M_\delta) v$
    (\cref{ctds:sec:spectral:spectral-abscissa}). -/)
  (proof := /-- For $n = 0$ any $v$ will do.  Otherwise the off-diagonal entries of $M_\delta$ are
    $m_{ij} + \delta > 0$, so $M_\delta$ is Metzler, and some shift $M_\delta + \gamma I_n$ has
    positive diagonal entries (\cref{lem:exists-add-smul-one-nonneg}); its off-diagonal entries
    are those of $M_\delta$, so it is positive.  It has a positive eigenvector $v$ for its
    spectral radius (\cref{lem:isPositive-exists-pos-perron-eigenvector}), which is
    $\alpha(M_\delta) + \gamma$ (\cref{lem:realSpectralRadius-add-smul-one}); subtracting
    $\gamma v$ gives $M_\delta v = \alpha(M_\delta) v$. -/)]
theorem IsMetzler.exists_pos_eigenvector_add_smul_vecMulVec_one (hM : M.IsMetzler) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧
      (M + δ • vecMulVec 1 1) *ᵥ v = (M + δ • vecMulVec 1 1).spectralAbscissa • v := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨0, isEmptyElim, Subsingleton.elim _ _⟩
  set Mδ := M + δ • vecMulVec 1 1
  -- the off-diagonal entries `mᵢⱼ + δ` of `Mδ` are positive
  have hoff : ∀ i j, i ≠ j → 0 < Mδ i j := fun i j hij => by
    simpa [Mδ, vecMulVec_apply] using add_pos_of_nonneg_of_pos (hM i j hij) hδ
  -- so a shift `Mδ + γ I` with positive diagonal is positive
  obtain ⟨γ, -, hdiag⟩ := exists_add_smul_one_nonneg fun i j hij => (hoff i j hij).le
  have hpos : (Mδ + γ • 1).IsPositive := fun i j => by
    by_cases hij : i = j
    · subst hij
      exact hdiag i
    · simpa [hij] using hoff i j hij
  -- its positive Perron eigenvector, for `ρ(Mδ + γ I) = α(Mδ) + γ`
  obtain ⟨v, hv, hBv⟩ := hpos.exists_pos_perron_eigenvector
  rw [realSpectralRadius_add_smul_one fun i j => (hpos i j).le] at hBv
  exact ⟨v, hv, (mulVec_add_smul_one_eq_smul_iff _ _ _ _).1 hBv⟩

/-- **Positive dominant left eigenvector of a Metzler matrix plus `δ 𝟙 𝟙ᵀ`**: for a Metzler `M`
and `δ > 0`, `M + δ 𝟙 𝟙ᵀ` has a positive left eigenvector for its spectral abscissa. -/
@[blueprint "lem:isMetzler-exists-pos-eigenvector-add-smul-vecMulVec-one:left"
  (title := "Positive dominant left eigenvector of a Metzler matrix plus
    $\\delta \\mathbb{1} \\mathbb{1}^\\top$")
  (latexEnv := "lemma")
  (statement := /-- Let $M \in \mathbb{R}^{n \times n}$ be Metzler (\cref{def:isMetzler}),
    $\delta > 0$, and $M_\delta = M + \delta \mathbb{1}_n \mathbb{1}_n^\top$.  There is
    $w \in \mathbb{R}^n_{>0}$ with $w^\top M_\delta = \alpha(M_\delta) w^\top$
    (\cref{ctds:sec:spectral:spectral-abscissa}). -/)
  (proof := /-- $M^\top$ is Metzler and $M^\top + \delta \mathbb{1}_n \mathbb{1}_n^\top =
    M_\delta^\top$, which has the spectral abscissa of $M_\delta$; apply
    \cref{lem:isMetzler-exists-pos-eigenvector-add-smul-vecMulVec-one} to $M^\top$. -/)]
theorem IsMetzler.exists_pos_left_eigenvector_add_smul_vecMulVec_one (hM : M.IsMetzler)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧
      w ᵥ* (M + δ • vecMulVec 1 1) = (M + δ • vecMulVec 1 1).spectralAbscissa • w := by
  obtain ⟨w, hw, hMw⟩ := IsMetzler.exists_pos_eigenvector_add_smul_vecMulVec_one
    (M := Mᵀ) (fun i j hij => hM j i (Ne.symm hij)) hδ
  rw [show Mᵀ + δ • vecMulVec 1 1 = (M + δ • vecMulVec 1 1)ᵀ by
    rw [transpose_add, transpose_smul, transpose_vecMulVec], spectralAbscissa_transpose,
    mulVec_transpose] at hMw
  exact ⟨w, hw, hMw⟩

/-- **Perron–Frobenius Theorem for Metzler matrices**, strict dominance: for a Metzler matrix
whose off-diagonal part is irreducible, every complex eigenvalue `ν ≠ α(M)` satisfies
`Re ν < α(M)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.19(iii). -/
@[blueprint "ctds:thm:pf:Metzler:iii:dominant"
  (title := "Perron--Frobenius Theorem for Metzler matrices: strictly dominant eigenvalue")
  (statement := /-- Let $M \in \mathbb{R}^{n \times n}$ be Metzler and irreducible (as in
    \cref{ctds:thm:pf:Metzler:iv}).  Then
    $\operatorname{Re}(\nu) < \alpha(M)$ for every eigenvalue $\nu \in \mathbb{C}$ of $M$ with
    $\nu \ne \alpha(M)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~A.19(iii). -/)
  (proof := /-- Pick $\gamma > \max_i |m_{ii}|$.  As in the proof of
    \cref{ctds:thm:pf:Metzler:iv}, $M + \gamma I_n$ is nonnegative and irreducible with positive
    diagonal; padding paths with self-loops, all entries of $(M + \gamma I_n)^N$ are positive
    for $N$ large, so it is primitive.  Its spectral radius is $\alpha(M) + \gamma$
    (\cref{lem:realSpectralRadius-add-smul-one}) and $\nu + \gamma \ne \alpha(M) + \gamma$
    is an eigenvalue, so \cref{ctds:thm:pf:v} gives
    $\operatorname{Re}(\nu) + \gamma \le |\nu + \gamma| < \alpha(M) + \gamma$. -/)]
theorem perron_frobenius_metzler_re_lt
    (hM : (M - diagonal M.diag).IsIrreducible)
    {ν : ℂ} {v : ι → ℂ}
    (hv : v ≠ 0)
    (hMv : M.complexify *ᵥ v = ν • v)
    (hν : ν ≠ M.spectralAbscissa) :
    ν.re < M.spectralAbscissa := by
  obtain ⟨γ, hS, hdiag⟩ := exists_add_smul_one_isIrreducible hM
  have : Nonempty ι := by
    by_contra h
    exact hv (funext fun i => (not_nonempty_iff.1 h).elim i)
  -- `ν + γ ≠ α(M) + γ = ρ(M + γ I)` is an eigenvalue of the primitive matrix `M + γ I`
  have hSv : (M + γ • (1 : Matrix ι ι ℝ)).complexify *ᵥ v = (ν + γ) • v := by
    rw [complexify_add, complexify_smul, complexify_one, mulVec_add_smul_one_eq_smul_iff]
    exact hMv
  have hne : ν + γ ≠ ((M + γ • (1 : Matrix ι ι ℝ)).realSpectralRadius : ℂ) := by
    rw [realSpectralRadius_add_smul_one hS.nonneg, Complex.ofReal_add]
    exact fun h => hν (add_right_cancel h)
  have hlt :=
    perron_frobenius_norm_lt (isPrimitive_of_isIrreducible_of_diag_pos hS hdiag) hv hSv hne
  rw [realSpectralRadius_add_smul_one hS.nonneg] at hlt
  have := Complex.re_le_norm (ν + γ)
  simp only [Complex.add_re, Complex.ofReal_re] at this
  linarith

/-- **Perron–Frobenius Theorem for Metzler matrices**, simplicity: for a nonempty Metzler matrix
whose off-diagonal part is irreducible, the spectral abscissa `α(M)` is a simple root of the
characteristic polynomial.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.19(iii). -/
@[blueprint "ctds:thm:pf:Metzler:iii:simple"
  (title := "Perron--Frobenius Theorem for Metzler matrices: simple dominant eigenvalue")
  (statement := /-- Let $M \in \mathbb{R}^{n \times n}$, $n \ge 1$, be Metzler and irreducible
    (as in \cref{ctds:thm:pf:Metzler:iv}; so $n \ge 2$).  Then $\alpha(M)$ is an algebraically
    simple eigenvalue of $M$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~A.19(iii). -/)
  (proof := /-- With $\gamma > \max_i |m_{ii}|$, $M + \gamma I_n$ is nonnegative and irreducible
    (proof of \cref{ctds:thm:pf:Metzler:iv}), with spectral radius $\alpha(M) + \gamma$
    (\cref{lem:realSpectralRadius-add-smul-one}).  Its characteristic polynomial is
    that of $M$ composed with $X - \gamma$, so the multiplicity of $\alpha(M)$ for $M$ is that
    of $\alpha(M) + \gamma$ for $M + \gamma I_n$, which is $1$ by
    \cref{ctds:thm:pf:iii:simple}. -/)]
theorem perron_frobenius_metzler_rootMultiplicity_eq_one [Nonempty ι]
    (hM : (M - diagonal M.diag).IsIrreducible) :
    M.charpoly.rootMultiplicity M.spectralAbscissa = 1 := by
  obtain ⟨γ, hS, -⟩ := exists_add_smul_one_isIrreducible hM
  have hρ := perron_frobenius_rootMultiplicity_eq_one hS
  rw [realSpectralRadius_add_smul_one hS.nonneg] at hρ
  -- `charpoly M` is `charpoly (M + γ I)` composed with `X + γ`
  have hchar : M.charpoly =
      (M + γ • (1 : Matrix ι ι ℝ)).charpoly.comp (Polynomial.X + Polynomial.C γ) := by
    rw [← charpoly_sub_scalar, scalar_apply, smul_one_eq_diagonal, add_sub_cancel_right]
  rw [hchar, ← one_mul Polynomial.X, ← Polynomial.C_1,
    Polynomial.rootMultiplicity_comp_C_mul_X_add_C _ _ _ _ isUnit_one, one_mul, hρ]

/-! ## Hurwitz Metzler matrices -/

omit [DecidableEq ι] in
/-- **Hurwitz Metzler matrices**, positive vector: a Metzler matrix `M` is Hurwitz if and only if
`M ξ < 0` for some positive vector `ξ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.20(i), (iv). -/
@[blueprint "ctds:thm:Hurwitz-Metzler:iv"
  (title := "Hurwitz Metzler matrices: a positive vector mapped to a negative one")
  (statement := /-- A Metzler matrix $M \in \mathbb{R}^{n \times n}$ (\cref{def:isMetzler}) is
    Hurwitz (\cref{def:stability-isHurwitz}) if and only if there exists $\xi \in \mathbb{R}^n$
    with $\xi > 0$ and $M \xi < 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~A.20(i), (iv). -/)
  (proof := /-- ($\Rightarrow$) For $n = 0$ take $\xi = 0$.  Otherwise let
    $\gamma = 1 + \sum_i |m_{ii}| > 0$, so that $C = \gamma^{-1} M + I_n$ is nonnegative.  By
    \cref{ctds:thm:pf:ii}, $\rho(C)$ is a real eigenvalue of $C$, so $\gamma (\rho(C) - 1)$ is a
    real eigenvalue of $M = \gamma (C - I_n)$, negative since $M$ is Hurwitz.  So every
    eigenvalue of $C$ has modulus $\le \rho(C) < 1$ (\cref{lem:norm-le-realSpectralRadius}):
    $C$ is Schur, and $C^k \mathbb{1}_n \to 0$ (\cref{thm:isSchur-exists-norm-pow-mulVec-le}).
    Pick $K \ge 1$ with $C^K \mathbb{1}_n < \mathbb{1}_n$ and truncate the Neumann series of
    $(I_n - C)^{-1} \mathbb{1}_n$: $\xi = \sum_{k=0}^{K-1} C^k \mathbb{1}_n \ge \mathbb{1}_n > 0$,
    and $M \xi = \gamma (C \xi - \xi) = \gamma (C^K \mathbb{1}_n - \mathbb{1}_n) < 0$.
    ($\Leftarrow$) Let $M v = \nu v$, $v \in \mathbb{C}^n \setminus \{0\}$, and pick $i$
    maximizing $|v_j| / \xi_j$, with value $t > 0$.  Then
    $\operatorname{Re}(\nu) |v_i|^2 = \operatorname{Re}(\bar v_i \sum_j m_{ij} v_j)
    \le m_{ii} |v_i|^2 + \sum_{j \ne i} m_{ij} |v_i| |v_j|
    \le t |v_i| (M \xi)_i < 0$, using $m_{ij} \ge 0$ for $j \ne i$ and $|v_j| \le t \xi_j$; so
    $\operatorname{Re}(\nu) < 0$. -/)]
theorem IsMetzler.isHurwitz_iff_exists_pos_mulVec_neg
    (hM : M.IsMetzler) :
    IsHurwitz M ↔ ∃ ξ : ι → ℝ, (∀ i, 0 < ξ i) ∧ ∀ i, (M *ᵥ ξ) i < 0 := by
  classical
  constructor
  · intro hH
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨0, isEmptyElim, isEmptyElim⟩
    -- `C = γ⁻¹ M + I` has nonnegative entries for `γ = Σₖ |mₖₖ| + 1`
    set γ : ℝ := ∑ k, |M k k| + 1
    have hγ0 : 0 < γ := by positivity
    set C : Matrix ι ι ℝ := γ⁻¹ • M + 1 with hC
    have hC0 : ∀ i j, 0 ≤ C i j := by
      intro i j
      by_cases hij : i = j
      · subst hij
        have := Finset.single_le_sum (f := fun k => |M k k|) (fun k _ => abs_nonneg _)
          (Finset.mem_univ i)
        have h1 : -γ ≤ M i i := by linarith [neg_abs_le (M i i)]
        have h2 : -1 ≤ γ⁻¹ * M i i := by
          rw [inv_mul_eq_div, le_div_iff₀ hγ0]; linarith
        simp [hC]; linarith
      · simpa [hC, hij] using mul_nonneg (inv_nonneg.2 hγ0.le) (hM i j hij)
    have hMC : M = γ • (C - 1) := by simp [hC, smul_smul, hγ0.ne']
    -- `ρ(C)` is a real eigenvalue of `C` (Perron--Frobenius), so `γ (ρ(C) - 1)` is one of `M`,
    -- negative since `M` is Hurwitz
    have hρ : C.realSpectralRadius < 1 := by
      obtain ⟨v, hv, -, hCv⟩ := perron_frobenius_exists_nonneg_eigenvector hC0
      have hMv : M *ᵥ v = (γ * (C.realSpectralRadius - 1)) • v := by
        rw [hMC, smul_mulVec, sub_mulVec, hCv, one_mulVec, mul_smul, sub_smul, one_smul]
      obtain ⟨w, hw, hMw⟩ := (mem_spectrum_iff_exists_eigenpair _ _).1
        (ofReal_mem_spectrum_complexify hv hMv)
      have := hH _ w hw hMw
      rw [Complex.ofReal_re] at this
      nlinarith
    -- so `C` is Schur, and some power `Cᴷ` maps `𝟙` into the open unit cube
    have hCSchur : IsSchur C := fun ν w hw hCw =>
      (norm_le_realSpectralRadius C ((mem_spectrum_iff_exists_eigenpair _ _).2
        ⟨w, hw, hCw⟩)).trans_lt hρ
    obtain ⟨c, hc, r, -, hr1, hpow⟩ := hCSchur.exists_norm_pow_mulVec_le
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hc) hr1
    have hCK : ∀ i, (C ^ K *ᵥ 1) i < 1 := fun i =>
      calc (C ^ K *ᵥ 1) i ≤ ‖C ^ K *ᵥ 1‖ :=
            (le_abs_self _).trans (norm_le_pi_norm (C ^ K *ᵥ 1) i)
        _ ≤ c * r ^ K * ‖(1 : ι → ℝ)‖ := hpow K 1
        _ < 1 := by
          rw [norm_one, mul_one, ← mul_inv_cancel₀ hc.ne']
          exact mul_lt_mul_of_pos_left hK hc
    have hnn : ∀ k i, 0 ≤ (C ^ k *ᵥ 1) i := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro i
        rw [pow_succ', ← mulVec_mulVec]
        exact Finset.sum_nonneg fun j _ => mul_nonneg (hC0 i j) (ih j)
    -- `ξ = Σ_{k<K} Cᵏ 𝟙` is positive, and `M ξ = γ (C ξ - ξ) = γ (Cᴷ 𝟙 - 𝟙) < 0`
    obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 :=
      Nat.exists_eq_succ_of_ne_zero fun h => by simpa [h] using hCK (Classical.arbitrary ι)
    refine ⟨∑ k ∈ Finset.range (K + 1), C ^ k *ᵥ 1, fun i => ?_, fun i => ?_⟩
    · rw [Finset.sum_range_succ', Pi.add_apply, Finset.sum_apply]
      have := Finset.sum_nonneg fun k (_ : k ∈ Finset.range K) => hnn (k + 1) i
      simp only [pow_zero, one_mulVec, Pi.one_apply]
      linarith
    · have hξ : M *ᵥ ∑ k ∈ Finset.range (K + 1), C ^ k *ᵥ 1 = γ • (C ^ (K + 1) *ᵥ 1 - 1) := by
        rw [hMC, smul_mulVec, sub_mulVec, one_mulVec, mulVec_sum, ← Finset.sum_sub_distrib]
        simp_rw [mulVec_mulVec, ← pow_succ']
        rw [Finset.sum_range_sub (fun k => C ^ k *ᵥ 1), pow_zero, one_mulVec]
      rw [hξ, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul]
      exact mul_neg_of_pos_of_neg hγ0 (by linarith [hCK i])
  · rintro ⟨ξ, hξ, hMξ⟩ μ v hv hMv
    -- the index `i` maximizing `|vⱼ| / ξⱼ`, with value `t > 0`
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hv
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖ / ξ j)
      ⟨j₀, Finset.mem_univ _⟩
    set t := ‖v i‖ / ξ i with ht
    have ht0 : 0 < t := (div_pos (norm_pos_iff.2 hj₀) (hξ j₀)).trans_le (hi j₀ (Finset.mem_univ _))
    have hvi : 0 < ‖v i‖ := (div_pos_iff_of_pos_right (hξ i)).1 ht0
    -- `Re(μ) |vᵢ|² = Σⱼ mᵢⱼ Re(v̄ᵢ vⱼ)`
    have hre : μ.re * ‖v i‖ ^ 2 = ∑ j, M i j * (star (v i) * v j).re := by
      have h := congrArg (fun z => (star (v i) * z).re) (congrFun hMv i)
      simp only [mulVec, dotProduct, complexify_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, Complex.re_sum] at h
      rw [mul_left_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.re_mul_ofReal] at h
      rw [← h]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_left_comm, Complex.re_ofReal_mul]; rfl
    -- termwise, `mᵢⱼ Re(v̄ᵢ vⱼ) ≤ mᵢⱼ |vᵢ| t ξⱼ`: equality for `j = i`, and `mᵢⱼ ≥ 0`,
    -- `|vⱼ| ≤ t ξⱼ` otherwise
    have hterm : ∀ j, M i j * (star (v i) * v j).re ≤ M i j * (‖v i‖ * t * ξ j) := by
      intro j
      by_cases hij : i = j
      · subst hij
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, ht,
          mul_assoc, div_mul_cancel₀ _ (hξ i).ne', sq]
      · refine mul_le_mul_of_nonneg_left ?_ (hM i j hij)
        calc (star (v i) * v j).re ≤ ‖star (v i) * v j‖ := Complex.re_le_norm _
          _ = ‖v i‖ * ‖v j‖ := by rw [norm_mul, norm_star]
          _ ≤ ‖v i‖ * (t * ξ j) := mul_le_mul_of_nonneg_left
              ((div_le_iff₀ (hξ j)).1 (hi j (Finset.mem_univ _))) (norm_nonneg _)
          _ = ‖v i‖ * t * ξ j := by ring
    have hsum : μ.re * ‖v i‖ ^ 2 ≤ ‖v i‖ * t * (M *ᵥ ξ) i := by
      rw [hre, mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => (hterm j).trans_eq (by ring)
    nlinarith [mul_neg_of_pos_of_neg (mul_pos hvi ht0) (hMξ i), sq_pos_of_pos hvi]

omit [DecidableEq ι] in
/-- **Hurwitz Metzler matrices**, positive left vector: a Metzler matrix `M` is Hurwitz if and
only if `ηᵀ M < 0` for some positive vector `η`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.20(i), (v). -/
@[blueprint "ctds:thm:Hurwitz-Metzler:v"
  (title := "Hurwitz Metzler matrices: a positive left vector mapped to a negative one")
  (statement := /-- A Metzler matrix $M \in \mathbb{R}^{n \times n}$ is Hurwitz if and only if
    there exists $\eta \in \mathbb{R}^n$ with $\eta > 0$ and $\eta^\top M < 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~A.20(i), (v). -/)
  (proof := /-- $M^\top$ is Metzler, and it is Hurwitz if and only if $M$ is, since both have
    the same characteristic polynomial.  Apply \cref{ctds:thm:Hurwitz-Metzler:iv} to $M^\top$,
    with $M^\top \eta = (\eta^\top M)^\top$. -/)]
theorem IsMetzler.isHurwitz_iff_exists_pos_vecMul_neg
    (hM : M.IsMetzler) :
    IsHurwitz M ↔ ∃ η : ι → ℝ, (∀ i, 0 < η i) ∧ ∀ j, (η ᵥ* M) j < 0 := by
  classical
  -- Hurwitz is a condition on the spectrum, which `Mᵀ` shares with `M`
  have hspec (A : Matrix ι ι ℝ) : IsHurwitz A ↔ ∀ μ ∈ spectrum ℂ A.complexify, μ.re < 0 :=
    ⟨fun h μ hμ => by
      obtain ⟨v, hv, hAv⟩ := (mem_spectrum_iff_exists_eigenpair _ _).1 hμ
      exact h μ v hv hAv,
    fun h μ v hv hAv => h μ ((mem_spectrum_iff_exists_eigenpair _ _).2 ⟨v, hv, hAv⟩)⟩
  have hMT : Mᵀ.IsMetzler := fun i j hij => hM j i hij.symm
  rw [hspec, ← spectrum_transpose, ← complexify_transpose, ← hspec,
    hMT.isHurwitz_iff_exists_pos_mulVec_neg]
  simp only [mulVec_transpose]

/-- **Hurwitz Metzler matrices**, diagonal stability: a Metzler matrix `M` is Hurwitz if and only
if `Mᵀ P + P M ≺ 0` for some diagonal `P = diagonal p` with positive diagonal entries.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.20(i), (vi). -/
@[blueprint "ctds:thm:Hurwitz-Metzler:vi"
  (title := "Hurwitz Metzler matrices: diagonal stability")
  (statement := /-- A Metzler matrix $M \in \mathbb{R}^{n \times n}$ is Hurwitz if and only if
    there exists a diagonal matrix $P = \operatorname{diag}(p)$, $p > 0$, with
    $M^\top P + P M \prec 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~A.20(i), (vi). -/)
  (proof := /-- ($\Leftarrow$) $P \succ 0$ solves the strict Lyapunov inequality, so $M$ is
    Hurwitz (\cref{thm:isHurwitz-iff-exists-posDef-lyapunovResidual}).
    ($\Rightarrow$) Take $\xi > 0$ with $M \xi < 0$ (\cref{ctds:thm:Hurwitz-Metzler:iv}) and
    $\eta > 0$ with $\eta^\top M < 0$ (\cref{ctds:thm:Hurwitz-Metzler:v}), and
    $P = \operatorname{diag}(\eta_1 / \xi_1, \dots, \eta_n / \xi_n)$.  The symmetric matrix
    $S = M^\top P + P M$ is Metzler and $S \xi = M^\top \eta + P M \xi < 0$, so $S$ is Hurwitz
    by \cref{ctds:thm:Hurwitz-Metzler:iv}; a symmetric Hurwitz matrix is negative
    definite. -/)]
theorem IsMetzler.isHurwitz_iff_exists_pos_diagonal_lyapunov
    (hM : M.IsMetzler) :
    IsHurwitz M ↔ ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧
      (-(Mᵀ * diagonal p + diagonal p * M)).PosDef := by
  constructor
  · intro hH
    obtain ⟨ξ, hξ, hMξ⟩ := hM.isHurwitz_iff_exists_pos_mulVec_neg.1 hH
    obtain ⟨η, hη, hηM⟩ := hM.isHurwitz_iff_exists_pos_vecMul_neg.1 hH
    refine ⟨fun i => η i / ξ i, fun i => div_pos (hη i) (hξ i), ?_⟩
    set S := Mᵀ * diagonal (fun i => η i / ξ i) + diagonal (fun i => η i / ξ i) * M with hS
    -- `S` is Metzler with `S ξ = Mᵀ η + P M ξ < 0`, so it is Hurwitz
    have hSMetz : S.IsMetzler := fun i j hij => by
      rw [hS, Matrix.add_apply, mul_diagonal, diagonal_mul, transpose_apply]
      exact add_nonneg (mul_nonneg (hM j i (Ne.symm hij)) (div_pos (hη j) (hξ j)).le)
        (mul_nonneg (div_pos (hη i) (hξ i)).le (hM i j hij))
    have hSξ : ∀ i, (S *ᵥ ξ) i < 0 := fun i => by
      have hPξ : diagonal (fun i => η i / ξ i) *ᵥ ξ = η := by
        ext j; rw [mulVec_diagonal, div_mul_cancel₀ _ (hξ j).ne']
      rw [hS, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hPξ, mulVec_transpose, Pi.add_apply,
        mulVec_diagonal]
      exact add_neg_of_neg_of_nonpos (hηM i)
        (mul_nonpos_of_nonneg_of_nonpos (div_pos (hη i) (hξ i)).le (hMξ i).le)
    have hSH := hSMetz.isHurwitz_iff_exists_pos_mulVec_neg.2 ⟨ξ, hξ, hSξ⟩
    -- a symmetric Hurwitz matrix is negative definite: each eigenvalue of `-S` is minus a real
    -- eigenvalue of `S`
    have hherm : (-S).IsHermitian := by
      simp [IsHermitian, hS, transpose_add, transpose_mul, add_comm]
    rw [hherm.posDef_iff_eigenvalues_pos]
    intro i
    obtain ⟨v, hv, hSv⟩ := (mem_spectrum_iff_exists_eigenpair _ _).1
      (hherm.eigenvalues_mem_spectrum_real i)
    have hSv' : S *ᵥ v = (-hherm.eigenvalues i) • v := by
      rw [neg_smul, ← hSv, neg_mulVec, neg_neg]
    obtain ⟨w, hw, hSw⟩ := (mem_spectrum_iff_exists_eigenpair _ _).1
      (ofReal_mem_spectrum_complexify hv hSv')
    have := hSH _ w hw hSw
    rw [Complex.ofReal_re] at this
    linarith
  · rintro ⟨p, hp, hneg⟩
    exact (isHurwitz_iff_exists_posDef_lyapunovResidual M).2
      ⟨diagonal p, posDef_diagonal_iff.2 hp, by rwa [add_comm]⟩

/-- **A Schur matrix minus the identity is Hurwitz**: for a Schur `N`, `N - I` is Hurwitz, since
an eigenvalue `ν` of `N - I` has `Re ν ≤ |ν + 1| - 1 < 0`. -/
@[blueprint "lem:isHurwitz-sub-one-of-isSchur"
  (title := "A Schur matrix minus the identity is Hurwitz")
  (latexEnv := "lemma")
  (statement := /-- If $N \in \mathbb{R}^{n \times n}$ is Schur (\cref{def:stability-isSchur}),
    then $N - I_n$ is Hurwitz (\cref{def:stability-isHurwitz}). -/)
  (proof := /-- Let $(N - I_n) v = \nu v$ with $v \in \mathbb{C}^n \setminus \{0\}$.  Then
    $N v = (\nu + 1) v$, so $|\nu + 1| < 1$, and
    $\operatorname{Re} \nu = \operatorname{Re}(\nu + 1) - 1 \le |\nu + 1| - 1 < 0$. -/)]
theorem isHurwitz_sub_one_of_isSchur {N : Matrix ι ι ℝ} (hS : IsSchur N) :
    IsHurwitz (N - 1) := by
  intro ν v hv hAv
  -- `v` is an eigenvector of `N` for `ν + 1`
  have hNv : N.complexify *ᵥ v = (ν + 1) • v := by
    rw [complexify_sub, complexify_one, sub_mulVec, one_mulVec] at hAv
    rw [add_smul, one_smul, ← hAv]
    abel
  have h := hS (ν + 1) v hv hNv
  have := Complex.re_le_norm (ν + 1)
  simp only [Complex.add_re, Complex.one_re] at this
  linarith

/-! ## Hurwitz Metzler matrices, diagonal scaling, and Schur nonnegative matrices -/

omit [Fintype ι] in
/-- **A negative diagonal plus a nonnegative matrix is Metzler**: for `N ≥ 0`, `-D + N` is
Metzler, with `D = diagonal d`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.21. -/
@[blueprint "ctds:thm:Metzler-Schur:metzler"
  (title := "A negative diagonal plus a nonnegative matrix is Metzler")
  (latexEnv := "lemma")
  (statement := /-- Let $D = \operatorname{diag}(d_1, \dots, d_n)$ and let
    $N \in \mathbb{R}^{n \times n}$ be nonnegative (\cref{def:isNonnegative}).  Then $M = -D + N$
    is Metzler (\cref{def:isMetzler}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~A.21. -/)
  (proof := /-- The off-diagonal entries of $M$ coincide with those of $N$, which are
    nonnegative. -/)]
theorem isMetzler_neg_diagonal_add {d : ι → ℝ} {N : Matrix ι ι ℝ} (hN : N.IsNonnegative) :
    (-diagonal d + N).IsMetzler := by
  intro i j hij
  simpa [diagonal_apply_ne _ hij] using hN i j

/-- **Diagonal scaling of a Metzler matrix, on the left**: if `M` is Metzler and `e ≥ 0`, then
`E M` is Metzler, with `E = diagonal e`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.21. -/
@[blueprint "ctds:thm:Metzler-Schur:scaling:left:metzler"
  (title := "Metzler matrices: diagonal scaling on the left")
  (latexEnv := "lemma")
  (statement := /-- Let $M \in \mathbb{R}^{n \times n}$ be Metzler (\cref{def:isMetzler}) and let
    $E = \operatorname{diag}(e_1, \dots, e_n)$ with $e_i \ge 0$.  Then $E M$ is Metzler.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~A.21. -/)
  (proof := /-- $(E M)_{ij} = e_i M_{ij} \ge 0$ for $i \ne j$. -/)]
theorem IsMetzler.diagonal_mul {M : Matrix ι ι ℝ} {e : ι → ℝ} (hM : M.IsMetzler)
    (he : ∀ i, 0 ≤ e i) :
    (diagonal e * M).IsMetzler := fun i j hij => by
  rw [Matrix.diagonal_mul]
  exact mul_nonneg (he i) (hM i j hij)

/-- **Diagonal scaling of a Hurwitz Metzler matrix, on the left**: if `M` is Metzler and Hurwitz
and `e > 0`, then `E M` is Hurwitz, with `E = diagonal e`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.21. -/
@[blueprint "ctds:thm:Metzler-Schur:scaling:left"
  (title := "Hurwitz Metzler matrices: diagonal scaling on the left")
  (statement := /-- Let $M \in \mathbb{R}^{n \times n}$ be Metzler (\cref{def:isMetzler}) and
    Hurwitz (\cref{def:stability-isHurwitz}), and let $E = \operatorname{diag}(e_1, \dots, e_n)$
    with $e_i > 0$.  Then $E M$ is Hurwitz.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~A.21. -/)
  (proof := /-- $E M$ is Metzler (\cref{ctds:thm:Metzler-Schur:scaling:left:metzler}).  Since $M$
    is Hurwitz and Metzler, there is $\xi > 0$ with $M \xi < 0$
    (\cref{ctds:thm:Hurwitz-Metzler:iv}).  Then $(E M \xi)_i = e_i (M \xi)_i < 0$, so the Metzler
    matrix $E M$ is Hurwitz by \cref{ctds:thm:Hurwitz-Metzler:iv} again. -/)]
theorem IsMetzler.isHurwitz_diagonal_mul {M : Matrix ι ι ℝ} {e : ι → ℝ} (hM : M.IsMetzler)
    (hH : IsHurwitz M)
    (he : ∀ i, 0 < e i) :
    IsHurwitz (diagonal e * M) := by
  obtain ⟨ξ, hξ, hMξ⟩ := hM.isHurwitz_iff_exists_pos_mulVec_neg.1 hH
  refine (hM.diagonal_mul fun i => (he i).le).isHurwitz_iff_exists_pos_mulVec_neg.2
    ⟨ξ, hξ, fun i => ?_⟩
  rw [← mulVec_mulVec, mulVec_diagonal]
  exact mul_neg_of_pos_of_neg (he i) (hMξ i)

/-- **Diagonal scaling of a Metzler matrix, on the right**: if `M` is Metzler and `e ≥ 0`, then
`M E` is Metzler, with `E = diagonal e`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.21. -/
@[blueprint "ctds:thm:Metzler-Schur:scaling:right:metzler"
  (title := "Metzler matrices: diagonal scaling on the right")
  (latexEnv := "lemma")
  (statement := /-- Let $M \in \mathbb{R}^{n \times n}$ be Metzler (\cref{def:isMetzler}) and let
    $E = \operatorname{diag}(e_1, \dots, e_n)$ with $e_i \ge 0$.  Then $M E$ is Metzler.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~A.21. -/)
  (proof := /-- $(M E)_{ij} = M_{ij} e_j \ge 0$ for $i \ne j$. -/)]
theorem IsMetzler.mul_diagonal {M : Matrix ι ι ℝ} {e : ι → ℝ} (hM : M.IsMetzler)
    (he : ∀ i, 0 ≤ e i) :
    (M * diagonal e).IsMetzler := fun i j hij => by
  rw [Matrix.mul_diagonal]
  exact mul_nonneg (hM i j hij) (he j)

/-- **Diagonal scaling of a Hurwitz Metzler matrix, on the right**: if `M` is Metzler and Hurwitz
and `e > 0`, then `M E` is Hurwitz, with `E = diagonal e`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.21. -/
@[blueprint "ctds:thm:Metzler-Schur:scaling:right"
  (title := "Hurwitz Metzler matrices: diagonal scaling on the right")
  (statement := /-- Let $M \in \mathbb{R}^{n \times n}$ be Metzler (\cref{def:isMetzler}) and
    Hurwitz (\cref{def:stability-isHurwitz}), and let $E = \operatorname{diag}(e_1, \dots, e_n)$
    with $e_i > 0$.  Then $M E$ is Hurwitz.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~A.21. -/)
  (proof := /-- $M E$ is Metzler (\cref{ctds:thm:Metzler-Schur:scaling:right:metzler}).  Take
    $\xi > 0$ with $M \xi < 0$ (\cref{ctds:thm:Hurwitz-Metzler:iv}); the vector $E^{-1} \xi$ is
    positive and $M E (E^{-1} \xi) = M \xi < 0$, so the Metzler matrix $M E$ is Hurwitz by
    \cref{ctds:thm:Hurwitz-Metzler:iv} again. -/)]
theorem IsMetzler.isHurwitz_mul_diagonal {M : Matrix ι ι ℝ} {e : ι → ℝ} (hM : M.IsMetzler)
    (hH : IsHurwitz M)
    (he : ∀ i, 0 < e i) :
    IsHurwitz (M * diagonal e) := by
  obtain ⟨ξ, hξ, hMξ⟩ := hM.isHurwitz_iff_exists_pos_mulVec_neg.1 hH
  -- `E⁻¹ ξ > 0` and `M E (E⁻¹ ξ) = M ξ < 0`
  have hEξ : diagonal e *ᵥ (fun i => ξ i / e i) = ξ := by
    ext i
    rw [mulVec_diagonal, mul_div_cancel₀ _ (he i).ne']
  refine (hM.mul_diagonal fun i => (he i).le).isHurwitz_iff_exists_pos_mulVec_neg.2
    ⟨fun i => ξ i / e i, fun i => div_pos (hξ i) (he i), fun i => ?_⟩
  rw [← mulVec_mulVec, hEξ]
  exact hMξ i

/-- **Hurwitz Metzler matrices and Schur nonnegative matrices, left scaling**: for `d > 0` and
`N ≥ 0`, `-D + N` is Hurwitz if and only if `D⁻¹ N` is Schur, with `D = diagonal d`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.21 (i), (ii). -/
@[blueprint "ctds:thm:Metzler-Schur:ii"
  (title := "Hurwitz Metzler matrices and Schur nonnegative matrices: left scaling")
  (statement := /-- Let $D = \operatorname{diag}(d_1, \dots, d_n)$ with $d_i > 0$, and let
    $N \in \mathbb{R}^{n \times n}$ be nonnegative (\cref{def:isNonnegative}).  Then $M = -D + N$
    is Hurwitz (\cref{def:stability-isHurwitz}) if and only if the nonnegative matrix $D^{-1} N$
    is Schur (\cref{def:stability-isSchur}), that is, $\rho(D^{-1} N) < 1$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~A.21 (i), (ii). -/)
  (proof := /-- $M$ is Metzler (\cref{ctds:thm:Metzler-Schur:metzler}).  By diagonal scaling
    with $E = D^{-1}$ and with $E = D$ (\cref{ctds:thm:Metzler-Schur:scaling:left}), $M$ is
    Hurwitz if and only if $D^{-1} M = -I_n + D^{-1} N$ is Hurwitz.  The matrix $D^{-1} N$ is
    nonnegative, so $\rho(D^{-1} N)$ is a real eigenvalue of it (\cref{ctds:thm:pf:ii}) and every
    eigenvalue $\nu$ of $D^{-1} N$ has $|\nu| \le \rho(D^{-1} N)$.  If $\rho(D^{-1} N) < 1$, then
    $D^{-1} N$ is Schur (\cref{ctds:sec:spectral:isSchur-iff}) and
    $-I_n + D^{-1} N$ is Hurwitz (\cref{lem:isHurwitz-sub-one-of-isSchur}).  Conversely, if
    $-I_n + D^{-1} N$ is Hurwitz, its real eigenvalue $\rho(D^{-1} N) - 1$ is negative, so
    $D^{-1} N$ is Schur. -/)]
theorem isHurwitz_neg_diagonal_add_iff_isSchur_diagonal_inv_mul {d : ι → ℝ} {N : Matrix ι ι ℝ}
    (hd : ∀ i, 0 < d i)
    (hN : N.IsNonnegative) :
    IsHurwitz (-diagonal d + N) ↔ IsSchur (diagonal d⁻¹ * N) := by
  have hM := isMetzler_neg_diagonal_add (d := d) hN
  have hd' (i : ι) : 0 < d⁻¹ i := inv_pos.2 (hd i)
  have hDD : diagonal d * diagonal d⁻¹ = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (hd i).ne')
  have hD'D : diagonal d⁻¹ * diagonal d = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => inv_mul_cancel₀ (hd i).ne')
  -- `D⁻¹ M = -I + D⁻¹ N` and `M = D (-I + D⁻¹ N)`
  have hscale : diagonal d⁻¹ * (-diagonal d + N) = diagonal d⁻¹ * N - 1 := by
    rw [mul_add, mul_neg, hD'D, neg_add_eq_sub]
  have hD'N : (diagonal d⁻¹ * N).IsNonnegative := fun i j => by
    rw [diagonal_mul]
    exact mul_nonneg (hd' i).le (hN i j)
  constructor
  · intro hH
    have hH' := hM.isHurwitz_diagonal_mul hH hd'
    rw [hscale] at hH'
    rw [isSchur_iff_realSpectralRadius_lt_one]
    cases isEmpty_or_nonempty ι
    · simp
    -- `ρ(D⁻¹ N) - 1` is a real eigenvalue of `D⁻¹ N - I`, so it is negative
    obtain ⟨v, hv, -, hAv⟩ := perron_frobenius_exists_nonneg_eigenvector hD'N
    have hAv' : (diagonal d⁻¹ * N - 1) *ᵥ v = ((diagonal d⁻¹ * N).realSpectralRadius - 1) • v := by
      rw [sub_mulVec, hAv, one_mulVec, sub_smul, one_smul]
    obtain ⟨w, hw, hAw⟩ := (mem_spectrum_iff_exists_eigenpair _ _).1
      (ofReal_mem_spectrum_complexify hv hAv')
    have := hH' _ w hw hAw
    rw [Complex.ofReal_re] at this
    linarith
  · intro hS
    have hH := isHurwitz_sub_one_of_isSchur hS
    have hM' : (diagonal d⁻¹ * N - 1).IsMetzler := by
      rw [← hscale]
      exact hM.diagonal_mul fun i => (hd' i).le
    have := hM'.isHurwitz_diagonal_mul hH hd
    rwa [← hscale, ← mul_assoc, hDD, one_mul] at this

/-- **Hurwitz Metzler matrices and Schur nonnegative matrices, right scaling**: for `d > 0` and
`N ≥ 0`, `-D + N` is Hurwitz if and only if `N D⁻¹` is Schur, with `D = diagonal d`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem A.21 (i), (iii). -/
@[blueprint "ctds:thm:Metzler-Schur:iii"
  (title := "Hurwitz Metzler matrices and Schur nonnegative matrices: right scaling")
  (statement := /-- Let $D = \operatorname{diag}(d_1, \dots, d_n)$ with $d_i > 0$, and let
    $N \in \mathbb{R}^{n \times n}$ be nonnegative (\cref{def:isNonnegative}).  Then $M = -D + N$
    is Hurwitz (\cref{def:stability-isHurwitz}) if and only if the nonnegative matrix $N D^{-1}$
    is Schur (\cref{def:stability-isSchur}), that is, $\rho(N D^{-1}) < 1$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~A.21 (i), (iii). -/)
  (proof := /-- $N D^{-1}$ is Schur if and only if $D^{-1} N$ is (\cref{lem:isSchur-mul-comm}),
    and \cref{ctds:thm:Metzler-Schur:ii} gives the claim. -/)]
theorem isHurwitz_neg_diagonal_add_iff_isSchur_mul_diagonal_inv {d : ι → ℝ} {N : Matrix ι ι ℝ}
    (hd : ∀ i, 0 < d i)
    (hN : N.IsNonnegative) :
    IsHurwitz (-diagonal d + N) ↔ IsSchur (N * diagonal d⁻¹) := by
  rw [isHurwitz_neg_diagonal_add_iff_isSchur_diagonal_inv_mul hd hN, isSchur_mul_comm]

/-- **The spectral abscissa of `A` is at most that of its Metzler majorant**, `α(A) ≤ α(⌈A⌉)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 3.11,
equation (3.40a). -/
@[blueprint "ctds:eq:monotonicity-alpha:majorant"
  (title := "Monotonicity of the spectral abscissa: the Metzler majorant")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$ with Metzler majorant $|A|_{\mathrm{M}}$
    (\cref{def:metzlerMajorant}), the spectral abscissa
    (\cref{ctds:sec:spectral:spectral-abscissa}) satisfies $\alpha(A) \le \alpha(|A|_{\mathrm{M}})$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~3.11, equation~(3.40a). -/)
  (proof := /-- If $n = 0$ both sides are $0$.  Otherwise pick $\gamma > \max_i |a_{ii}|$ and
    let $\bar A = A + \gamma I_n$, so that
    $|\bar A| = |A|_{\mathrm{M}} + \gamma I_n$ is nonnegative.  Every eigenvalue $\nu$ of $A$ has
    $\operatorname{Re} \nu + \gamma \le |\nu + \gamma| \le \rho(\bar A)$
    (\cref{lem:norm-le-realSpectralRadius}), and $\rho(\bar A) \le \rho(|\bar A|)$
    (\cref{ctds:eq:monotonicity-rho:abs}), which is $\alpha(|A|_{\mathrm{M}}) + \gamma$ by the
    shift identity (\cref{lem:realSpectralRadius-add-smul-one}).  So
    $\alpha(A) \le \alpha(|A|_{\mathrm{M}})$. -/)]
theorem spectralAbscissa_le_spectralAbscissa_metzlerMajorant (A : Matrix ι ι ℝ) :
    A.spectralAbscissa ≤ (metzlerMajorant A).spectralAbscissa := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  obtain ⟨γ, hγ, hdiag⟩ := exists_add_smul_one_nonneg (isMetzler_metzlerMajorant A)
  -- `|A + γ I| = |A|_M + γ I`, the diagonal of `A + γ I` being positive
  have habs : (A + γ • 1).map (fun a => |a|) = metzlerMajorant A + γ • 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simpa using (hdiag i).le
    · simp [hij]
  -- every eigenvalue `ν` of `A` has `Re ν + γ ≤ |ν + γ| ≤ ρ(A + γ I) ≤ ρ(|A + γ I|)`
  refine (spectralAbscissa_le_iff A).2 fun ν hν => ?_
  calc ν.re = (ν + γ).re - γ := by simp
    _ ≤ ‖ν + γ‖ - γ := by gcongr; exact Complex.re_le_norm _
    _ ≤ (A + γ • 1).realSpectralRadius - γ := by
        gcongr
        exact norm_le_realSpectralRadius _ (spectrum_complexify_add_smul_one A γ ▸
          Set.mem_image_of_mem (· + (γ : ℂ)) hν)
    _ ≤ ((A + γ • 1).map fun a => |a|).realSpectralRadius - γ := by
        gcongr
        exact realSpectralRadius_le_realSpectralRadius_map_abs _
    _ = (metzlerMajorant A).spectralAbscissa := by
        rw [habs, realSpectralRadius_add_smul_one hγ, add_sub_cancel_right]

/-- **Adding a nonnegative matrix to the Metzler majorant does not decrease the spectral
abscissa**, `α(⌈A⌉) ≤ α(⌈A⌉ + B)` for `B ≥ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 3.11,
equation (3.40a). -/
@[blueprint "ctds:eq:monotonicity-alpha:add"
  (title := "Monotonicity of the spectral abscissa: a nonnegative perturbation")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$ with Metzler majorant $|A|_{\mathrm{M}}$
    (\cref{def:metzlerMajorant}) and a nonnegative $B \in \mathbb{R}^{n \times n}_{\ge 0}$
    (\cref{def:isNonnegative}), the spectral abscissa
    (\cref{ctds:sec:spectral:spectral-abscissa}) satisfies
    $\alpha(|A|_{\mathrm{M}}) \le \alpha(|A|_{\mathrm{M}} + B)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~3.11, equation~(3.40a). -/)
  (proof := /-- If $n = 0$ both sides are $0$.  Otherwise, for $\gamma$ large,
    $|A|_{\mathrm{M}} + \gamma I_n$ is nonnegative and entrywise at
    most $|A|_{\mathrm{M}} + B + \gamma I_n$, so its spectral radius is at most that of the latter
    (\cref{ctds:eq:monotonicity-rho:add}).  By the shift identity
    (\cref{lem:realSpectralRadius-add-smul-one}) both sides are the spectral abscissas plus
    $\gamma$. -/)]
theorem spectralAbscissa_metzlerMajorant_le_spectralAbscissa_add (A : Matrix ι ι ℝ)
    {B : Matrix ι ι ℝ} (hB : B.IsNonnegative) :
    (metzlerMajorant A).spectralAbscissa ≤ (metzlerMajorant A + B).spectralAbscissa := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  obtain ⟨γ, hγ, -⟩ := exists_add_smul_one_nonneg (isMetzler_metzlerMajorant A)
  -- `|A|_M + γ I` is nonnegative, so it is its own absolute value
  have habs : (metzlerMajorant A + γ • 1).map (fun a => |a|) = metzlerMajorant A + γ • 1 :=
    hγ.map_abs_eq_self
  have hρ := realSpectralRadius_map_abs_le_realSpectralRadius_add (metzlerMajorant A + γ • 1) hB
  rw [habs, add_right_comm, realSpectralRadius_add_smul_one hγ,
    realSpectralRadius_add_smul_one fun i j => by
      simpa [add_right_comm] using add_nonneg (hγ i j) (hB i j)] at hρ
  linarith

end Metzler

end Matrix
