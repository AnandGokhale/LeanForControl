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

For an operator `J` on a finite-dimensional real inner product space, read as a matrix through a
basis:

* `LinearMap.isHurwitz_toMatrix_iff` — being Hurwitz does not depend on the basis;
* `ContinuousLinearMap.exists_isStrictlyPositive_lyapunovRate_of_isHurwitz` — a Hurwitz `J` has
  `P ≻ 0` and `c > 0` with `J† P + P J ≤ -2c P`;
* `ContinuousLinearMap.isHurwitz_toMatrix_of_lyapunov_nonpos` — `J† P₀ + P₀ J ≤ 0` for some
  `P₀ ≻ 0`, with no nonzero `v` in the kernel of every `(J† P₀ + P₀ J) Jᵏ`, makes `J` Hurwitz.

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

/-! ### Hurwitz operators on a finite-dimensional inner product space

An operator `J` is read as a matrix through a basis.  Being Hurwitz does not depend on the basis,
and through an orthonormal basis the adjoint is the transpose and the Loewner order is that of
matrices, so the matrix results transfer to operators. -/

namespace LinearMap

open LinearSystems

variable {Z ι ι' : Type*} [AddCommGroup Z] [Module ℝ Z] [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι']

/-- Complexification is multiplicative, also for rectangular matrices:
`M_ℂ (M'_ℂ w) = (M M')_ℂ w`. -/
private lemma complexify_mulVec_mulVec {κ₁ κ₂ κ₃ : Type*} [Fintype κ₂] [Fintype κ₃]
    (M : Matrix κ₁ κ₂ ℝ) (M' : Matrix κ₂ κ₃ ℝ) (w : κ₃ → ℂ) :
    M.complexify.mulVec (M'.complexify.mulVec w) = (M * M').complexify.mulVec w := by
  rw [Matrix.mulVec_mulVec, Matrix.complexify_eq_map, Matrix.complexify_eq_map,
    Matrix.complexify_eq_map, Matrix.map_mul]

/-- One direction of `LinearMap.isHurwitz_toMatrix_iff`: an eigenvector `v` of the matrix in `b'`
gives the eigenvector `Q v` of the matrix in `b`, `Q` the change of basis. -/
private lemma isHurwitz_toMatrix_of_isHurwitz (b : Module.Basis ι ℝ Z)
    (b' : Module.Basis ι' ℝ Z) (f : Z →ₗ[ℝ] Z) (h : IsHurwitz (toMatrix b b f)) :
    IsHurwitz (toMatrix b' b' f) := by
  intro ω v hv hωv
  -- `A Q = Q A'`, with `A`, `A'` the matrices of `f` in `b`, `b'` and `Q` the change of basis
  set Q := b.toMatrix b'
  have hPQ : b'.toMatrix b * Q = 1 := b'.toMatrix_mul_toMatrix_flip b
  have hAQ : toMatrix b b f * Q = Q * toMatrix b' b' f := by
    rw [← basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b b' b b', Matrix.mul_assoc,
      hPQ, Matrix.mul_one]
  refine h ω (Q.complexify.mulVec v) (fun h0 => hv ?_) ?_
  · -- `v = P Q v = 0`
    rw [← Matrix.one_mulVec v, ← Matrix.complexify_one, ← hPQ, ← complexify_mulVec_mulVec, h0,
      Matrix.mulVec_zero]
  · rw [complexify_mulVec_mulVec, hAQ, ← complexify_mulVec_mulVec, hωv, Matrix.mulVec_smul]

/-- **Being Hurwitz does not depend on the basis**: the matrices of a linear map `f` in two bases
are similar, so one is Hurwitz exactly when the other is. -/
@[blueprint "lem:linearMap-isHurwitz-toMatrix-iff"
  (title := "Being Hurwitz does not depend on the basis")
  (latexEnv := "lemma")
  (statement := /-- Let $f$ be a linear map on a finite-dimensional real vector space and $b$,
    $b'$ two bases.  The matrix of $f$ in $b$ is Hurwitz (\cref{def:stability-isHurwitz}) if and
    only if the matrix of $f$ in $b'$ is. -/)
  (proof := /-- With $Q$ the change-of-basis matrix from $b'$ to $b$, the two matrices are
    $A$ and $A' = Q^{-1} A Q$.  Complexification is multiplicative
    (\cref{def:matrix-complexify}), so a complex eigenpair $(\mu, v)$ of $A'$, $v \ne 0$, gives
    the eigenpair $(\mu, Q v)$ of $A$, with $Q v \ne 0$ since $Q$ is invertible; and conversely
    with $Q^{-1}$.  The two matrices have the same complex eigenvalues. -/)]
theorem isHurwitz_toMatrix_iff (b : Module.Basis ι ℝ Z) (b' : Module.Basis ι' ℝ Z)
    (f : Z →ₗ[ℝ] Z) :
    IsHurwitz (toMatrix b b f) ↔ IsHurwitz (toMatrix b' b' f) :=
  ⟨isHurwitz_toMatrix_of_isHurwitz b b' f, isHurwitz_toMatrix_of_isHurwitz b' b f⟩

end LinearMap

namespace ContinuousLinearMap

open LinearSystems
open scoped InnerProductSpace

variable {Z ι : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [Fintype ι] [DecidableEq ι]

/-- **A Hurwitz operator has a Lyapunov rate certificate**: if the matrix of an operator `J` on a
finite-dimensional real inner product space, in some basis, is Hurwitz, there are a strictly
positive operator `P` and a rate `c > 0` with `J† P + P J ≤ 2(-c) P` in the Loewner order. -/
@[blueprint "thm:continuousLinearMap-exists-isStrictlyPositive-lyapunovRate-of-isHurwitz"
  (title := "A Hurwitz operator has a Lyapunov rate certificate")
  (statement := /-- Let $Z$ be a finite-dimensional real inner product space and $J$ an
    operator on $Z$ whose matrix in some basis is Hurwitz (\cref{def:stability-isHurwitz}).
    Then there are an operator $P \succ 0$ (positive and invertible) and a rate $c > 0$ with
    \[ J^{\dagger} P + P J \preceq -2c\, P \]
    in the Loewner order. -/)
  (proof := /-- Let $e$ be an orthonormal basis of $Z$.  The matrix $A$ of $J$ in $e$ is
    Hurwitz (\cref{lem:linearMap-isHurwitz-toMatrix-iff}), so there are $S \succ 0$ and $c > 0$
    with $-(SA + A^{\mathsf T}S) - 2cS \succeq 0$
    (\cref{thm:exists-posDef-lyapunovRate-of-isHurwitz}).  Let $P$ be the operator with matrix
    $S$ in $e$.  An operator is positive exactly when its matrix in an orthonormal basis is
    positive semidefinite, so $P \succeq 0$; $P$ is invertible since $S$ is.  In an orthonormal
    basis the matrix of an adjoint is the transpose, so the matrix of
    $-2cP - (J^{\dagger} P + P J)$ is $-(SA + A^{\mathsf T}S) - 2cS \succeq 0$, and this operator
    is positive. -/)]
theorem exists_isStrictlyPositive_lyapunovRate_of_isHurwitz (b : Module.Basis ι ℝ Z)
    {J : Z →L[ℝ] Z} (hJ : IsHurwitz (LinearMap.toMatrix b b J)) :
    ∃ P : Z →L[ℝ] Z, IsStrictlyPositive P ∧
      ∃ c > (0 : ℝ), adjoint J ∘L P + P ∘L J ≤ (2 * (-c)) • P := by
  -- the matrix `A` of `J` in an orthonormal basis `e` is Hurwitz: a certificate `S ≻ 0`, `c > 0`
  set e := stdOrthonormalBasis ℝ Z
  obtain ⟨S, c, hc, hS, hineq⟩ := exists_posDef_lyapunovRate_of_isHurwitz
    ((LinearMap.isHurwitz_toMatrix_iff b e.toBasis J).1 hJ)
  -- `P` is the operator with matrix `S` in `e`; an operator is `⪰ 0` iff its matrix is
  set P : Z →L[ℝ] Z := LinearMap.toContinuousLinearMap (Matrix.toLin e.toBasis e.toBasis S)
  have hPS : LinearMap.toMatrix e.toBasis e.toBasis P = S :=
    LinearMap.toMatrix_toLin e.toBasis e.toBasis S
  have hpos (T : Z →L[ℝ] Z) : 0 ≤ T ↔ (LinearMap.toMatrix e.toBasis e.toBasis T).PosSemidef := by
    rw [nonneg_iff_isPositive, ← isPositive_toLinearMap_iff, LinearMap.posSemidef_toMatrix_iff]
  refine ⟨P, ⟨(hpos P).2 (hPS ▸ hS.posSemidef), isUnit_iff_bijective.2 ?_⟩, c, hc, ?_⟩
  · exact (Module.End.isUnit_iff _).1 (hS.isUnit.map (Matrix.toLinAlgEquiv e.toBasis))
  · -- the matrix of `(2(-c)) P - (J† P + P J)` is `-(S A + Aᵀ S) - 2c S`
    rw [le_def, ← isPositive_toLinearMap_iff, ← LinearMap.posSemidef_toMatrix_iff e]
    convert hineq using 1
    rw [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_add,
      ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp, map_sub, map_add,
      map_smul,
      LinearMap.toMatrix_comp e.toBasis e.toBasis e.toBasis,
      LinearMap.toMatrix_comp e.toBasis e.toBasis e.toBasis, hPS]
    -- in an orthonormal basis the matrix of the adjoint is the transpose
    have hadj : LinearMap.toMatrix e.toBasis e.toBasis ↑(adjoint J) =
        (LinearMap.toMatrix e.toBasis e.toBasis J).transpose := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← LinearMap.toMatrix_adjoint e e,
        LinearMap.adjoint_eq_toCLM_adjoint]
      rfl
    rw [hadj, mul_neg, neg_smul]
    abel

/-- **A nonincreasing Lyapunov form with no invariant direction in its kernel makes an operator
Hurwitz**: for an operator `J` and `P₀ ≻ 0` with `Q = J† P₀ + P₀ J ≤ 0`, if the only vector `v`
with `Q Jᵏ v = 0` for every `k` is `0` (the kernels of `Q Jᵏ` intersect trivially), then the matrix
of `J` in every basis is Hurwitz. -/
@[blueprint "thm:continuousLinearMap-isHurwitz-toMatrix-of-lyapunov-nonpos"
  (title := "A nonincreasing Lyapunov form without invariant kernel directions is Hurwitz")
  (statement := /-- Let $Z$ be a finite-dimensional real inner product space, $J$ an operator on
    $Z$ and $P_0 \succ 0$ (positive and invertible) with
    \[ Q := J^{\dagger} P_0 + P_0 J \preceq 0. \]
    Assume the kernels of $Q J^k$, $k \ge 0$, intersect only in $0$: if $Q J^k v = 0$ for every
    $k \ge 0$, then $v = 0$.  Then the matrix of $J$ in every basis is Hurwitz
    (\cref{def:stability-isHurwitz}). -/)
  (proof := /-- A complex eigenpair $(\omega, v)$ of the matrix, $v \ne 0$, gives
    $a, b \in Z$, not both $0$ (the vectors whose coordinates are the real and imaginary parts
    of $v$), with
    $J a = \operatorname{Re}(\omega) a - \operatorname{Im}(\omega) b$ and
    $J b = \operatorname{Im}(\omega) a + \operatorname{Re}(\omega) b$.  Since $P_0$ is
    symmetric, $\langle P_0 J a, a \rangle + \langle P_0 J b, b \rangle =
    \operatorname{Re}(\omega) (\langle P_0 a, a \rangle + \langle P_0 b, b \rangle)$, the
    $\operatorname{Im}(\omega)$ terms cancelling, and $\langle Q z, z \rangle
    = 2 \langle P_0 J z, z \rangle$, so
    \[ 2 \operatorname{Re}(\omega) \bigl(\langle P_0 a, a \rangle + \langle P_0 b, b \rangle\bigr)
      = \langle Q a, a \rangle + \langle Q b, b \rangle \le 0. \]
    The bracket is positive, so $\operatorname{Re}(\omega) \le 0$.  If
    $\operatorname{Re}(\omega) = 0$, then $\langle Q a, a \rangle = \langle Q b, b \rangle = 0$,
    and $-Q \succeq 0$ gives $Q a = Q b = 0$
    (\cref{lem:continuousLinearMap-isPositive-apply-eq-zero-of-inner-eq-zero}).  The span of
    $a$ and $b$ is invariant under $J$, so it contains $J^k a$ and $J^k b$ and lies in the
    kernel of $Q$: $Q J^k a = Q J^k b = 0$ for every $k$.  The kernel hypothesis gives
    $a = b = 0$, a contradiction.  So $\operatorname{Re}(\omega) < 0$. -/)]
theorem isHurwitz_toMatrix_of_lyapunov_nonpos (b : Module.Basis ι ℝ Z) {J P₀ : Z →L[ℝ] Z}
    (hP₀ : IsStrictlyPositive P₀) (hQ : adjoint J ∘L P₀ + P₀ ∘L J ≤ 0)
    (hker : ∀ v : Z, (∀ k : ℕ, (adjoint J ∘L P₀ + P₀ ∘L J) ((J ^ k) v) = 0) → v = 0) :
    IsHurwitz (LinearMap.toMatrix b b J) := by
  set Q := adjoint J ∘L P₀ + P₀ ∘L J
  have hP : P₀.IsPositive := nonneg_iff_isPositive.1 hP₀.nonneg
  have hnegQ : (-Q).IsPositive := by simpa [le_def] using hQ
  -- `⟪P₀ z, z⟫ > 0` for `z ≠ 0`: `P₀` is positive and injective
  have hpd {z : Z} (hz : z ≠ 0) : 0 < ⟪P₀ z, z⟫_ℝ :=
    (hP.inner_nonneg_left z).lt_of_ne fun h => hz ((isUnit_iff_bijective.1 hP₀.isUnit).1
      (by rw [hP.apply_eq_zero_of_inner_eq_zero h.symm, map_zero]))
  -- `⟪Q z, z⟫ = 2 ⟪P₀ J z, z⟫`, `P₀` being symmetric
  have hQz (z : Z) : ⟪Q z, z⟫_ℝ = 2 * ⟪P₀ (J z), z⟫_ℝ := by
    rw [add_apply, comp_apply, comp_apply, inner_add_left, adjoint_inner_left,
      hP.inner_left_eq_inner_right, real_inner_comm]
    ring
  -- a complex eigenpair `(ω, v)` gives `a, c`, the vectors with coordinates `Re v`, `Im v`
  intro ω v hv hωv
  obtain ⟨hre, him⟩ := Matrix.eigenpair_real_imag _ ω v hωv
  set a := b.equivFun.symm fun i => (v i).re
  set c := b.equivFun.symm fun i => (v i).im
  have hcoord (x : Z) : b.equivFun (J x) = (LinearMap.toMatrix b b J).mulVec (b.equivFun x) :=
    (LinearMap.toMatrix_mulVec_repr b b J x).symm
  have hJa : J a = ω.re • a - ω.im • c := b.equivFun.injective (by
    rw [hcoord, map_sub, map_smul, map_smul]
    simp only [a, c, LinearEquiv.apply_symm_apply]
    exact hre)
  have hJc : J c = ω.im • a + ω.re • c := b.equivFun.injective (by
    rw [hcoord, map_add, map_smul, map_smul]
    simp only [a, c, LinearEquiv.apply_symm_apply]
    exact him)
  have hac : a ≠ 0 ∨ c ≠ 0 := by
    by_contra h
    push Not at h
    refine hv (funext fun i => Complex.ext ?_ ?_)
    · simpa only [a, LinearEquiv.apply_symm_apply, map_zero, Pi.zero_apply, Complex.zero_re]
        using congrFun (congrArg b.equivFun h.1) i
    · simpa only [c, LinearEquiv.apply_symm_apply, map_zero, Pi.zero_apply, Complex.zero_im]
        using congrFun (congrArg b.equivFun h.2) i
  -- `⟪Q a, a⟫ + ⟪Q c, c⟫ = 2 Re(ω) (⟪P₀ a, a⟫ + ⟪P₀ c, c⟫)`
  have hsum : ⟪Q a, a⟫_ℝ + ⟪Q c, c⟫_ℝ = 2 * ω.re * (⟪P₀ a, a⟫_ℝ + ⟪P₀ c, c⟫_ℝ) := by
    rw [hQz, hQz, hJa, hJc, map_sub, map_add, map_smul, map_smul, map_smul, map_smul,
      inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
      inner_smul_left, hP.inner_left_eq_inner_right c a, real_inner_comm (P₀ a) c]
    simp only [conj_trivial]
    ring
  have hQ' (z : Z) : ⟪Q z, z⟫_ℝ ≤ 0 := by
    have := hnegQ.inner_nonneg_left z
    rwa [neg_apply, inner_neg_left, neg_nonneg] at this
  have hpos : 0 < ⟪P₀ a, a⟫_ℝ + ⟪P₀ c, c⟫_ℝ := by
    rcases hac with h | h
    · linarith [hpd h, hP.inner_nonneg_left c]
    · linarith [hpd h, hP.inner_nonneg_left a]
  by_contra hre₀
  push Not at hre₀
  -- `Re ω = 0`, so `⟪Q a, a⟫ = ⟪Q c, c⟫ = 0`, hence `Q a = Q c = 0`
  have hr : ω.re = 0 := by nlinarith [hQ' a, hQ' c]
  have hker₀ {z : Z} (hz : ⟪Q z, z⟫_ℝ = 0) : Q z = 0 := by
    have := hnegQ.apply_eq_zero_of_inner_eq_zero (by rw [neg_apply, inner_neg_left, hz, neg_zero])
    rwa [neg_apply, neg_eq_zero] at this
  have hQa := hker₀ (show ⟪Q a, a⟫_ℝ = 0 by nlinarith [hQ' a, hQ' c])
  have hQc := hker₀ (show ⟪Q c, c⟫_ℝ = 0 by nlinarith [hQ' a, hQ' c])
  -- the span of `a` and `c` is invariant under `J` and lies in the kernel of `Q`
  set W := Submodule.span ℝ {a, c}
  have ha : a ∈ W := Submodule.subset_span (by simp)
  have hc : c ∈ W := Submodule.subset_span (by simp)
  have hWJ : W ≤ W.comap (J : Z →ₗ[ℝ] Z) := Submodule.span_le.2 (by
    rintro _ (rfl | rfl)
    · exact (hJa ▸ W.sub_mem (W.smul_mem _ ha) (W.smul_mem _ hc) :)
    · exact (hJc ▸ W.add_mem (W.smul_mem _ ha) (W.smul_mem _ hc) :))
  have hWQ : W ≤ LinearMap.ker (Q : Z →ₗ[ℝ] Z) := Submodule.span_le.2 (by
    rintro _ (rfl | rfl)
    · exact hQa
    · exact hQc)
  have hk (k : ℕ) : (J ^ k) a ∈ W ∧ (J ^ k) c ∈ W := by
    induction k with
    | zero => exact ⟨ha, hc⟩
    | succ k ih => rw [pow_succ']; exact ⟨hWJ ih.1, hWJ ih.2⟩
  rcases hac with h | h
  · exact h (hker a fun k => hWQ (hk k).1)
  · exact h (hker c fun k => hWQ (hk k).2)

end ContinuousLinearMap
