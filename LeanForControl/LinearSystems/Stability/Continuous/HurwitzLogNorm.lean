import LeanForControl.Contraction.Norms.Lp
import LeanForControl.LinearSystems.Stability.Continuous.LyapunovEquation
import Architect

/-!
# Hurwitz matrices and weighted Euclidean log norms

The Lyapunov characterization of Hurwitz matrices, read through the LMI form of the log norm in the
weighted Euclidean norm `weightedEuclidean hP` (`√(xᵀ P x)`, `P ≻ 0`):

* `Matrix.isHurwitz_iff_exists_logNorm_weightedEuclidean_neg` — `A` is Hurwitz iff its log norm in
  `√(xᵀ P x)` is negative for some `P ≻ 0`.
* `Matrix.isHurwitzWithRate_iff_exists_logNorm_weightedEuclidean_lt` — more generally, every
  eigenvalue of `A` has real part `< b` iff its log norm in `√(xᵀ P x)` is `< b` for some `P ≻ 0`.

References: F. Bullo, *Contraction Theory for Dynamical Systems* (ed. 1.0, 2022), Chapter 2.
-/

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
    $\mu_{2,P^{1/2}}(A) < b$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~1.0),
    Chapter 2. -/)
  (proof := /-- Apply \cref{thm:isHurwitz-iff-exists-logNorm-weightedEuclidean-neg} to $A - b I$
    (\cref{thm:isHurwitzWithRate-iff-spectral-shift}) and use
    $\mu_{2,P^{1/2}}(A - b I) = \mu_{2,P^{1/2}}(A) - b$ (\cref{lem:logNorm-add-smul-one}),
    the matrix acting as an operator through an algebra homomorphism
    (\cref{def:vectorNorm-toContinuousLinearMap}). -/)]
theorem isHurwitzWithRate_iff_exists_logNorm_weightedEuclidean_lt (A : Matrix n n ℝ) (b : ℝ) :
    LinearSystems.IsHurwitzWithRate (-b) A ↔
      ∃ P : Matrix n n ℝ, ∃ hP : P.PosDef, (weightedEuclidean hP).logNorm A < b := by
  rw [LinearSystems.isHurwitzWithRate_iff_add_smul_one,
    isHurwitz_iff_exists_logNorm_weightedEuclidean_neg]
  refine exists_congr fun P => exists_congr fun hP => ?_
  -- the matrix `A - b I` acts as the operator `A - b I`
  have h : (weightedEuclidean hP).logNorm (A + (-b) • 1) =
      (weightedEuclidean hP).logNorm A + -b := by
    rw [VectorNorm.logNorm, VectorNorm.logNorm, map_add, map_smul, map_one, logNorm_add_smul_one]
  rw [h, add_neg_lt_iff_lt_add, zero_add]

end Matrix
