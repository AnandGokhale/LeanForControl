/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Contraction.Norms.Lp
public import ControlLib.LinearSystems.Stability.Continuous.LyapunovEquation
public import Architect

/-!
# Hurwitz matrices and weighted Euclidean log norms

The Lyapunov characterization of Hurwitz matrices, read through the LMI form of the log norm in the
weighted Euclidean norm `weightedEuclidean hP` (`√(xᵀ P x)`, `P ≻ 0`):

* `Matrix.isHurwitz_iff_exists_logNorm_weightedEuclidean_neg` — `A` is Hurwitz iff its log norm in
  `√(xᵀ P x)` is negative for some `P ≻ 0`.
* `Matrix.isHurwitzWithRate_iff_exists_logNorm_weightedEuclidean_lt` — more generally, every
  eigenvalue of `A` has real part `< b` iff its log norm in `√(xᵀ P x)` is `< b` for some `P ≻ 0`.
* `Matrix.isHurwitz_iff_spectralAbscissa_neg` — `A` is Hurwitz iff its spectral abscissa is
  negative; `Matrix.isHurwitzWithRate_iff_spectralAbscissa_lt` — `A` is Hurwitz with rate `c` iff
  `α(A) < -c`.
* `Matrix.isHurwitz_of_logNorm_neg` — a negative log norm in any norm makes `A` Hurwitz.
* `Matrix.logNorm_euclidean_neg_of_mem_convexHull` — on a polytope of Hurwitz matrices closed under
  transposition, the Euclidean log norm is negative.
* `Matrix.isHurwitz_of_mem_convexHull_of_logNorm_neg` — if every vertex of a polytope has negative
  log norm in one norm, every matrix of the polytope is Hurwitz.

Reference: standard Lyapunov theory.
-/

@[expose] public section

open scoped LogNorm

namespace Matrix

open VectorNorm (weightedEuclidean)

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- **Hurwitz matrices are exactly those contracting in some weighted Euclidean norm**: `A` is
Hurwitz iff its log norm in `√(xᵀ P x)` is negative for some `P ≻ 0`. -/
@[blueprint "thm:isHurwitz-iff-exists-logNorm-weightedEuclidean-neg"
  (title := "Hurwitz matrices and weighted Euclidean log norms")
  (statement := /-- $A$ is Hurwitz if and only if, for some $P \succ 0$, the log norm
    (\cref{def:vectorNorm-logNorm}) of $A$ in the weighted Euclidean norm
    (\cref{def:vectorNorm-weightedEuclidean}) is negative: $\mu_{2,P^{1/2}}(A) < 0$. -/)
  (proof := /-- \cref{thm:isHurwitz-iff-exists-posDef-lyapunovRate}, read through
    \cref{thm:logNorm-weightedEuclidean-le-iff-lmi}: $A^\top P + P A \preceq -2 c P$ says
    $\mu_{2,P^{1/2}}(A) \le -c$. -/)]
theorem isHurwitz_iff_exists_logNorm_weightedEuclidean_neg (A : Matrix n n ℝ) :
    LinearSystems.IsHurwitz A ↔
      ∃ P : Matrix n n ℝ, ∃ hP : P.PosDef, (weightedEuclidean hP).logNorm A < 0 := by
  rw [LinearSystems.isHurwitz_iff_exists_posDef_lyapunovRate]
  -- `-(P A + Aᵀ P) - 2c P ⪰ 0` is the LMI `Aᵀ P + P A ⪯ 2 (-c) P`
  have hlmi (P : Matrix n n ℝ) (hP : P.PosDef) (c : ℝ) :
      (weightedEuclidean hP).logNorm A ≤ -c ↔ (-(P * A + Aᵀ * P) - (2 * c) • P).PosSemidef := by
    rw [logNorm_weightedEuclidean_le_iff_lmi hP, Matrix.le_iff]
    congr! 1
    rw [mul_neg, neg_smul]
    abel
  constructor
  · rintro ⟨P, c, hc, hP, h⟩
    exact ⟨P, hP, ((hlmi P hP c).2 h).trans_lt (neg_lt_zero.2 hc)⟩
  · rintro ⟨P, hP, h⟩
    exact ⟨P, -(weightedEuclidean hP).logNorm A, neg_pos.2 h, hP, (hlmi P hP _).1 (by rw [neg_neg])⟩

/-- **The spectral abscissa is the infimum of the weighted Euclidean log norms**: every eigenvalue
of `A` has real part `< b` iff its log norm in `√(xᵀ P x)` is `< b` for some `P ≻ 0`.  The case
`b = 0` is `isHurwitz_iff_exists_logNorm_weightedEuclidean_neg`. -/
@[blueprint "thm:isHurwitzWithRate-iff-exists-logNorm-weightedEuclidean-lt"
  (title := "Spectral abscissa and weighted Euclidean log norms")
  (statement := /-- For every $b \in \mathbb{R}$, every eigenvalue of $A$ has real part less
    than $b$ if and only if, for some $P \succ 0$, the log norm (\cref{def:vectorNorm-logNorm}) of
    $A$ in the weighted Euclidean norm (\cref{def:vectorNorm-weightedEuclidean}) satisfies
    $\mu_{2,P^{1/2}}(A) < b$. -/)
  (proof := /-- Apply \cref{thm:isHurwitz-iff-exists-logNorm-weightedEuclidean-neg} to $A - b I$
    (\cref{thm:isHurwitzWithRate-iff-spectral-shift}) and use
    $\mu_{2,P^{1/2}}(A - b I) = \mu_{2,P^{1/2}}(A) - b$
    (\cref{lem:vectorNorm-logNorm-add-smul-one}). -/)]
theorem isHurwitzWithRate_iff_exists_logNorm_weightedEuclidean_lt (A : Matrix n n ℝ) (b : ℝ) :
    LinearSystems.IsHurwitzWithRate (-b) A ↔
      ∃ P : Matrix n n ℝ, ∃ hP : P.PosDef, (weightedEuclidean hP).logNorm A < b := by
  rw [LinearSystems.isHurwitzWithRate_iff_add_smul_one,
    isHurwitz_iff_exists_logNorm_weightedEuclidean_neg]
  refine exists_congr fun P => exists_congr fun hP => ?_
  -- the matrix `A - b I` acts as the operator `A - b I`
  rw [(weightedEuclidean hP).logNorm_add_smul_one, add_neg_lt_iff_lt_add, zero_add]

end Matrix

namespace Matrix

open VectorNorm (lpNorm)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **A Hurwitz matrix is one with negative spectral abscissa**: for `n ≥ 1`, `A` is Hurwitz if
and only if `α(A) < 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.3.4. -/
@[blueprint "ctds:sec:spectral:isHurwitz-iff"
  (title := "Hurwitz matrices through the spectral abscissa")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$ with $n \ge 1$, $A$ is Hurwitz
    (\cref{def:stability-isHurwitz}) if and only if its spectral abscissa
    (\cref{ctds:sec:spectral:spectral-abscissa}) is negative: $\alpha(A) < 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.3.4. -/)
  (proof := /-- The eigenvalues of $A$ are the elements of its complex spectrum
    (\cref{lem:mem-spectrum-iff-exists-eigenpair}).  If every eigenvalue has negative real part,
    then, the spectrum being finite and, for $n \ge 1$, nonempty, $\alpha(A)$ is the real part of
    one of them, hence negative.  Conversely every eigenvalue has real part at most $\alpha(A)$
    (\cref{lem:re-le-spectralAbscissa}). -/)]
theorem isHurwitz_iff_spectralAbscissa_neg [Nonempty n] (A : Matrix n n ℝ) :
    LinearSystems.IsHurwitz A ↔ A.spectralAbscissa < 0 := by
  refine ⟨fun hA => ?_, fun hα ν v hv hAv => ?_⟩
  · -- the spectrum is nonempty, so `α(A)` is the real part of an eigenvalue `ν`
    obtain ⟨ν, hν, hα⟩ := A.exists_mem_spectrum_re_eq_spectralAbscissa
    obtain ⟨v, hv, hAv⟩ := (mem_spectrum_iff_exists_eigenpair _ _).1 hν
    rw [← hα]
    exact hA ν v hv hAv
  · -- every eigenvalue has real part at most `α(A)`
    exact (re_le_spectralAbscissa A
      ((mem_spectrum_iff_exists_eigenpair _ _).2 ⟨v, hv, hAv⟩)).trans_lt hα

/-- **A decay rate is a bound on the spectral abscissa**: for `n ≥ 1`, `A` is Hurwitz with rate `c`
if and only if `α(A) < -c`.  The case `c = 0` is `isHurwitz_iff_spectralAbscissa_neg`. -/
@[blueprint "thm:isHurwitzWithRate-iff-spectralAbscissa-lt"
  (title := "Hurwitz with a decay rate through the spectral abscissa")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$ with $n \ge 1$ and $c \in \mathbb{R}$, $A$
    is Hurwitz with decay rate $c$ (\cref{def:stability-isHurwitzWithRate}) if and only if its
    spectral abscissa (\cref{ctds:sec:spectral:spectral-abscissa}) satisfies $\alpha(A) < -c$. -/)
  (proof := /-- $A$ is Hurwitz with decay rate $c$ if and only if $A + c I$ is Hurwitz
    (\cref{thm:isHurwitzWithRate-iff-spectral-shift}), that is, if and only if
    $\alpha(A + c I) < 0$ (\cref{ctds:sec:spectral:isHurwitz-iff}).  Since
    $\alpha(A + c I) = \alpha(A) + c$ (\cref{lem:spectralAbscissa-add-smul-one}), this says
    $\alpha(A) < -c$. -/)]
theorem isHurwitzWithRate_iff_spectralAbscissa_lt [Nonempty n] (c : ℝ) (A : Matrix n n ℝ) :
    LinearSystems.IsHurwitzWithRate c A ↔ A.spectralAbscissa < -c := by
  rw [LinearSystems.isHurwitzWithRate_iff_add_smul_one, isHurwitz_iff_spectralAbscissa_neg,
    spectralAbscissa_add_smul_one, lt_neg_iff_add_neg]

/-- **A matrix with negative log norm is Hurwitz**, in any norm on `ℝⁿ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.3.4. -/
@[blueprint "ctds:thm:spectrum-norm+monotonicity:hurwitz"
  (title := "Negative log norm implies Hurwitz")
  (statement := /-- For every norm $N$ on $\mathbb{R}^n$ (\cref{def:vectorNorm}) and
    $A \in \mathbb{R}^{n \times n}$, if the log norm (\cref{def:vectorNorm-logNorm}) is negative,
    $\mu(A) < 0$, then $A$ is Hurwitz (\cref{def:stability-isHurwitz}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.3.4. -/)
  (proof := /-- Every eigenvalue $\lambda$ of $A$ (\cref{lem:mem-spectrum-iff-exists-eigenpair})
    satisfies
    $\operatorname{Re}(\lambda) \le \alpha(A) \le \mu(A) < 0$
    (\cref{lem:re-le-spectralAbscissa}, \cref{ctds:eq:lognorm:abscissa-bounds:upper}). -/)]
theorem isHurwitz_of_logNorm_neg (N : VectorNorm ℝ (n → ℝ)) {A : Matrix n n ℝ}
    (hA : N.logNorm A < 0) :
    LinearSystems.IsHurwitz A :=
  fun _ v hv hAv =>
  ((re_le_spectralAbscissa A ((mem_spectrum_iff_exists_eigenpair _ _).2 ⟨v, hv, hAv⟩)).trans
    (spectralAbscissa_le_logNorm N A)).trans_lt hA

/-- **A Hurwitz polytope closed under transposition has negative Euclidean log norms**: if the
convex hull of finitely many matrices is closed under transposition and every matrix in it is
Hurwitz, then every matrix in it has `μ₂(A) < 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.34(ii). -/
@[blueprint "ctds:fact:polytope-norm-bounds:Hurwitz"
  (title := "Hurwitz polytopes closed under transposition")
  (statement := /-- Let $\mathcal{P}$ be the convex hull of $A_1, \dots, A_m \in
    \mathbb{R}^{n \times n}$.  If $\mathcal{P}$ is closed under transposition and each matrix in
    $\mathcal{P}$ is Hurwitz (\cref{def:stability-isHurwitz}), then $\mu_2(A) < 0$ for every
    $A \in \mathcal{P}$, with the $\ell_2$ log norm (\cref{def:vectorNorm-logNorm},
    \cref{def:vectorNorm-lpNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~3.34(ii). -/)
  (proof := /-- For $A \in \mathcal{P}$, also $A^\top \in \mathcal{P}$, and so is the midpoint
    $(A + A^\top)/2$, by convexity; it is Hurwitz.  Its spectrum is real, with largest element
    $\mu_2(A)$ (\cref{thm:logNorm-euclidean-isGreatest}), so $\mu_2(A)$ is a real eigenvalue of a
    Hurwitz matrix: $\mu_2(A) < 0$. -/)]
theorem logNorm_euclidean_neg_of_mem_convexHull [Nonempty n] {t : Finset (Matrix n n ℝ)}
    (htranspose : ∀ B ∈ convexHull ℝ (t : Set (Matrix n n ℝ)),
      Bᵀ ∈ convexHull ℝ (t : Set (Matrix n n ℝ)))
    (hHurwitz : ∀ B ∈ convexHull ℝ (t : Set (Matrix n n ℝ)), LinearSystems.IsHurwitz B)
    {A : Matrix n n ℝ} (hA : A ∈ convexHull ℝ (t : Set (Matrix n n ℝ))) :
    (lpNorm ℝ 2).logNorm A < 0 := by
  -- `μ₂(A)` is a real eigenvalue of `(A + Aᵀ)/2`
  obtain ⟨v, hv, hSv⟩ :=
    (mem_spectrum_iff_exists_eigenpair _ _).1 (logNorm_euclidean_isGreatest A).1
  -- the midpoint `(A + Aᵀ)/2` of `A` and `Aᵀ` lies in the polytope, so it is Hurwitz
  have hS : (2⁻¹ : ℝ) • (A + Aᵀ) ∈ convexHull ℝ (t : Set (Matrix n n ℝ)) := by
    rw [smul_add]
    exact convex_convexHull ℝ _ hA (htranspose A hA) (by norm_num) (by norm_num) (by norm_num)
  simpa using hHurwitz _ hS ((lpNorm ℝ 2).logNorm A) (fun i => (v i : ℂ))
    (fun h => hv (funext fun i => by simpa using congrFun h i))
    (by ext i; simpa [mulVec, dotProduct, Complex.ofReal_sum, mul_add, add_mul] using
      congrArg (fun w => ((w i : ℝ) : ℂ)) hSv)

/-- **A polytope of matrices with negative log norms at its vertices is Hurwitz**: if, in some norm
on `ℝⁿ`, `μ(Aⱼ) < 0` for each of finitely many matrices `Aⱼ`, then every matrix in their convex
hull is Hurwitz.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.7. -/
@[blueprint "ctds:lemma:polytope-norm-bounds:isHurwitz"
  (title := "Hurwitz polytopes from log norms at the vertices")
  (statement := /-- Let $\mathcal{P}$ be the convex hull of $A_1, \dots, A_m \in
    \mathbb{R}^{n \times n}$ and $N$ a norm on $\mathbb{R}^n$ (\cref{def:vectorNorm}).  If
    $\mu(A_j) < 0$ (\cref{def:vectorNorm-logNorm}) for all $j \in \{1, \dots, m\}$, then each
    matrix in $\mathcal{P}$ is Hurwitz (\cref{def:stability-isHurwitz}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.7. -/)
  (proof := /-- The log norm is convex, so for $A \in \mathcal{P}$,
    $\mu(A) \le \max_j \mu(A_j) < 0$ (\cref{thm:logNorm-le-sup-of-mem-convexHull}, read through
    the linear map $A \mapsto (x \mapsto A x)$, which maps the convex hull of the $A_j$ into the
    convex hull of their images); a matrix with negative log norm is Hurwitz
    (\cref{ctds:thm:spectrum-norm+monotonicity:hurwitz}). -/)]
theorem isHurwitz_of_mem_convexHull_of_logNorm_neg (N : VectorNorm ℝ (n → ℝ))
    {t : Finset (Matrix n n ℝ)} (ht : ∀ B ∈ t, N.logNorm B < 0) {A : Matrix n n ℝ}
    (hA : A ∈ convexHull ℝ (t : Set (Matrix n n ℝ))) :
    LinearSystems.IsHurwitz A := by
  -- the empty matrix has no eigenvector (and the convexity below needs `n ≥ 1`)
  rcases isEmpty_or_nonempty n with _ | _
  · exact fun _ v hv _ => absurd (Subsingleton.elim v 0) hv
  -- the log norm is convex, also as a function of the matrix
  have hconv : ConvexOn ℝ Set.univ N.logNorm :=
    (convexOn_logNorm (E := WithVectorNorm N)).comp_linearMap N.toContinuousLinearMap.toLinearMap
  -- so `μ(A) ≤ maxⱼ μ(Aⱼ) < 0`
  exact isHurwitz_of_logNorm_neg N
    ((hconv.le_sup_of_mem_convexHull (Set.subset_univ _) hA).trans_lt
      ((Finset.sup'_lt_iff _).2 ht))

end Matrix
