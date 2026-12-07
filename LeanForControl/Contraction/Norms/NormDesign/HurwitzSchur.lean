import LeanForControl.Contraction.Norms.NormDesign.Perron
import LeanForControl.LinearSystems.Stability.Discrete.LyapunovEquation

/-!
# Induced-norm characterizations of Hurwitz and Schur matrices

Diagonally stable, totally and majorant Hurwitz and Schur matrices; the inclusions between these
classes; the spectral abscissa as an infimum of weighted log norms; and the characterizations of
each class by a negative weighted log norm, including for Metzler matrices.
-/

open Matrix

/-! ### Classes of Hurwitz and Schur matrices -/

namespace Matrix

open LinearSystems
open VectorNorm (lpNorm weightedEuclidean weightedL1 weightedLinfty)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **A Hurwitz diagonally stable matrix**: `Aᵀ P + P A ≺ 0` for some diagonal `P ≻ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.5.4. -/
@[blueprint "ctds:sec:stability-notions:hurwitz-diagonally-stable"
  (title := "Hurwitz diagonally stable matrix")
  (statement := /-- A matrix $A \in \mathbb{R}^{n \times n}$ is \emph{Hurwitz diagonally stable}
    if a diagonal $P = [p]$ with $p \in \mathbb{R}^n_{>0}$ satisfies the Lyapunov stability LMI
    $A^\top P + P A \prec 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.5.4. -/)]
def IsHurwitzDiagonallyStable (A : Matrix n n ℝ) : Prop :=
  ∃ p : n → ℝ, (∀ i, 0 < p i) ∧ (-(Aᵀ * diagonal p + diagonal p * A)).PosDef

/-- **A totally Hurwitz matrix**: every principal submatrix is Hurwitz.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.5.4. -/
@[blueprint "ctds:sec:stability-notions:totally-hurwitz"
  (title := "Totally Hurwitz matrix")
  (statement := /-- A matrix $A \in \mathbb{R}^{n \times n}$ is \emph{totally Hurwitz} if every
    principal submatrix $A_{s,s} = (a_{ij})_{i, j \in s}$, $s \subseteq \{1, \dots, n\}$, is
    Hurwitz (\cref{def:stability-isHurwitz}).  ($s = \{1, \dots, n\}$ gives $A$ itself; the empty
    submatrix is Hurwitz.)

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.5.4. -/)]
def IsTotallyHurwitz (A : Matrix n n ℝ) : Prop :=
  ∀ s : Finset n, IsHurwitz (A.submatrix ((↑) : s → n) (↑))

/-- **A majorant Hurwitz matrix**: its Metzler majorant `⌈A⌉` is Hurwitz.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.5.4. -/
@[blueprint "ctds:sec:stability-notions:majorant-hurwitz"
  (title := "Majorant Hurwitz matrix")
  (statement := /-- A matrix $A \in \mathbb{R}^{n \times n}$ is \emph{majorant Hurwitz} if its
    Metzler majorant $\lceil A \rceil$ (\cref{def:metzlerMajorant}) is Hurwitz
    (\cref{def:stability-isHurwitz}), that is, $\alpha(\lceil A \rceil) < 0$
    (\cref{ctds:sec:spectral:isHurwitz-iff}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.5.4. -/)]
def IsMajorantHurwitz (A : Matrix n n ℝ) : Prop :=
  IsHurwitz (metzlerMajorant A)

/-- **A Schur diagonally stable matrix**: `Aᵀ P A - P ≺ 0` for some diagonal `P ≻ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.5.4. -/
@[blueprint "ctds:sec:stability-notions:schur-diagonally-stable"
  (title := "Schur diagonally stable matrix")
  (statement := /-- A matrix $A \in \mathbb{R}^{n \times n}$ is \emph{Schur diagonally stable}
    if a diagonal $P = [p]$ with $p \in \mathbb{R}^n_{>0}$ satisfies the discrete-time Lyapunov
    stability LMI $A^\top P A - P \prec 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.5.4. -/)]
def IsSchurDiagonallyStable (A : Matrix n n ℝ) : Prop :=
  ∃ p : n → ℝ, (∀ i, 0 < p i) ∧ (-(Aᵀ * diagonal p * A - diagonal p)).PosDef

/-- **A totally Schur matrix**: every principal submatrix is Schur.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.5.4. -/
@[blueprint "ctds:sec:stability-notions:totally-schur"
  (title := "Totally Schur matrix")
  (statement := /-- A matrix $A \in \mathbb{R}^{n \times n}$ is \emph{totally Schur} if every
    principal submatrix $A_{s,s}$, $s \subseteq \{1, \dots, n\}$, is Schur
    (\cref{def:stability-isSchur}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.5.4. -/)]
def IsTotallySchur (A : Matrix n n ℝ) : Prop :=
  ∀ s : Finset n, IsSchur (A.submatrix ((↑) : s → n) (↑))

/-- **A majorant Schur matrix**: its absolute value `|A|` is Schur.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.5.4. -/
@[blueprint "ctds:sec:stability-notions:majorant-schur"
  (title := "Majorant Schur matrix")
  (statement := /-- A matrix $A \in \mathbb{R}^{n \times n}$ is \emph{majorant Schur} if its
    absolute value majorant $|A| = (|a_{ij}|)$ is Schur (\cref{def:stability-isSchur}), that is,
    $\rho(|A|) < 1$ (\cref{ctds:sec:spectral:isSchur-iff}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.5.4. -/)]
def IsMajorantSchur (A : Matrix n n ℝ) : Prop :=
  IsSchur (A.map fun a => |a|)

/-- For `P ≻ 0` and `n ≥ 1`, `μ_{2,P^½}(A) < 0` iff `-(Aᵀ P + P A) ≻ 0`: the quadratic form of
`Aᵀ P + P A` is `2 xᵀ P A x`, at most `2 μ xᵀ P x`, with equality at a maximizer. -/
private lemma logNorm_weightedEuclidean_neg_iff_posDef [Nonempty n] {P : Matrix n n ℝ}
    (hP : P.PosDef) (A : Matrix n n ℝ) :
    (weightedEuclidean hP).logNorm A < 0 ↔ (-(Aᵀ * P + P * A)).PosDef := by
  have hPt : Pᵀ = P := by simpa using hP.isHermitian.eq
  -- `xᵀ (Aᵀ P + P A) x = 2 xᵀ P A x`
  have hq (x : n → ℝ) : x ⬝ᵥ (-(Aᵀ * P + P * A) *ᵥ x) = -(2 * (x ⬝ᵥ ((P * A) *ᵥ x))) := by
    rw [neg_mulVec, dotProduct_neg, add_mulVec, dotProduct_add, two_mul]
    congr 2
    rw [dotProduct_mulVec, ← transpose_transpose (Aᵀ * P), vecMul_transpose, dotProduct_comm,
      transpose_mul, transpose_transpose, hPt]
  have hherm : (-(Aᵀ * P + P * A)).IsHermitian := by
    simp only [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_neg, transpose_add,
      transpose_mul, transpose_transpose, hPt, add_comm (P * A)]
  rw [posDef_iff_dotProduct_mulVec]
  simp only [hherm, true_and, star_trivial, hq, neg_pos]
  constructor
  · -- `xᵀ P A x ≤ μ xᵀ P x < 0` for `x ≠ 0`
    intro h x hx
    have hPx := (posDef_iff_dotProduct_mulVec.1 hP).2 hx
    rw [star_trivial] at hPx
    have := (logNorm_weightedEuclidean_le_iff hP A _).1 le_rfl x
    nlinarith
  · -- `μ = xᵀ P A x` at a maximizer `x` with `xᵀ P x = 1`
    intro h
    obtain ⟨⟨x, hx : x ⬝ᵥ (P *ᵥ x) = 1, hμ⟩, -⟩ :=
      logNorm_weightedEuclidean_isGreatest_quadratic hP A
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    have := h hx0
    rw [← hμ]
    linarith

/-- A diagonally weighted Euclidean norm is monotonic. -/
private lemma isMonotone_weightedEuclidean_diagonal {η : n → ℝ} (hη : (diagonal η).PosDef) :
    (weightedEuclidean hη).IsMonotone := fun v w hvw => by
  simp only [VectorNorm.weightedEuclidean_diagonal_apply]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (sq_le_sq.2 (hvw i)) (posDef_diagonal_iff.1 hη i).le)

/-- **Majorant Hurwitz implies Hurwitz diagonally stable.**

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.25(i). -/
@[blueprint "ctds:fact:matrix-classes:majorant-to-diagonal"
  (title := "Majorant Hurwitz implies Hurwitz diagonally stable")
  (statement := /-- If $A \in \mathbb{R}^{n \times n}$ is majorant Hurwitz
    (\cref{ctds:sec:stability-notions:majorant-hurwitz}), then $A$ is Hurwitz diagonally stable
    (\cref{ctds:sec:stability-notions:hurwitz-diagonally-stable}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~3.25(i). -/)
  (proof := /-- For $n = 0$ every matrix is Hurwitz diagonally stable.  Otherwise
    $\lceil A \rceil$ is Metzler and Hurwitz, so it has a diagonal Lyapunov matrix $[p]$,
    $p > 0$ (\cref{ctds:thm:Hurwitz-Metzler:vi}).  For $P \succ 0$, $-(B^\top P + P B) \succ 0$
    if and only if $\mu_{2,P^{1/2}}(B) < 0$: the quadratic form of $B^\top P + P B$ is
    $2 x^\top P B x$, which is at most $2 \mu_{2,P^{1/2}}(B) \, x^\top P x$
    (\cref{thm:logNorm-weightedEuclidean-le-iff}) and equals $2 \mu_{2,P^{1/2}}(B)$ at a
    maximizer with $x^\top P x = 1$ (\cref{ctds:eq:mu2:quadratic}).  So
    $\mu_{2,[p]^{1/2}}(\lceil A \rceil) < 0$.  The norm
    $\|x\|_{2,[p]^{1/2}} = \bigl(\sum_i p_i x_i^2\bigr)^{1/2}$
    (\cref{ctds:sec:norms:weightedEuclidean-diagonal}) is monotonic, so
    $\mu_{2,[p]^{1/2}}(A) \le \mu_{2,[p]^{1/2}}(\lceil A \rceil) < 0$
    (\cref{ctds:eq:monotonicity-mu:majorant}), and the same equivalence gives
    $A^\top [p] + [p] A \prec 0$. -/)]
theorem IsMajorantHurwitz.isHurwitzDiagonallyStable {A : Matrix n n ℝ}
    (hA : A.IsMajorantHurwitz) :
    A.IsHurwitzDiagonallyStable := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨1, isEmptyElim, by convert PosDef.one (n := n) (R := ℝ); exact Subsingleton.elim _ _⟩
  have hM : (metzlerMajorant A).IsMetzler := fun i j hij => by
    simp [metzlerMajorant, hij]
  obtain ⟨p, hp, hneg⟩ := (IsMetzler.isHurwitz_iff_exists_pos_diagonal_lyapunov hM).1 hA
  have hP : (diagonal p).PosDef := PosDef.diagonal hp
  -- `μ(A) ≤ μ(⌈A⌉) < 0` in the monotonic norm `√(xᵀ [p] x)`
  refine ⟨p, hp, (logNorm_weightedEuclidean_neg_iff_posDef hP A).1 ?_⟩
  exact (logNorm_le_logNorm_metzlerMajorant (isMonotone_weightedEuclidean_diagonal hP) A).trans_lt
    ((logNorm_weightedEuclidean_neg_iff_posDef hP _).2 hneg)

/-- **Hurwitz diagonally stable implies totally Hurwitz.**

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.25(ii). -/
@[blueprint "ctds:fact:matrix-classes:diagonal-to-totally"
  (title := "Hurwitz diagonally stable implies totally Hurwitz")
  (statement := /-- If $A \in \mathbb{R}^{n \times n}$ is Hurwitz diagonally stable
    (\cref{ctds:sec:stability-notions:hurwitz-diagonally-stable}), then $A$ is totally Hurwitz
    (\cref{ctds:sec:stability-notions:totally-hurwitz}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~3.25(ii). -/)
  (proof := /-- Let $P = [p]$, $p > 0$, with $A^\top P + P A \prec 0$, and let
    $s \subseteq \{1, \dots, n\}$.  Since $P$ is diagonal, $(P A)_{s,s} = P_{s,s} A_{s,s}$ and
    $(A^\top P)_{s,s} = A_{s,s}^\top P_{s,s}$, so
    $A_{s,s}^\top P_{s,s} + P_{s,s} A_{s,s} = (A^\top P + P A)_{s,s}$, a principal submatrix of a
    negative definite matrix, hence negative definite (on vectors supported in $s$ the quadratic
    forms agree).  As $P_{s,s} \succ 0$, $A_{s,s}$ is Hurwitz
    (\cref{thm:isHurwitz-iff-exists-posDef-lyapunovResidual}). -/)]
theorem IsHurwitzDiagonallyStable.isTotallyHurwitz {A : Matrix n n ℝ}
    (hA : A.IsHurwitzDiagonallyStable) :
    A.IsTotallyHurwitz := by
  obtain ⟨p, hp, hneg⟩ := hA
  intro s
  refine (isHurwitz_iff_exists_posDef_lyapunovResidual _).2
    ⟨diagonal fun i : s => p i, PosDef.diagonal fun i => hp i, ?_⟩
  -- `P_{s,s} A_{s,s} + A_{s,s}ᵀ P_{s,s} = (Aᵀ P + P A)_{s,s}`, as `P` is diagonal
  convert hneg.submatrix Subtype.val_injective using 1
  ext i j
  simp [diagonal_mul, mul_diagonal, add_comm]

omit [DecidableEq n] in
/-- An eigenpair `(μ, v)` of `A` gives the eigenpair `(μ, v)`, with the entries of `v` relabelled,
of the principal submatrix `A_{s,s}` for `s = {1, …, n}`. -/
private lemma eigenpair_submatrix_univ {A : Matrix n n ℝ} {μ : ℂ} {v : n → ℂ} (hv : v ≠ 0)
    (hAv : A.complexify *ᵥ v = μ • v) :
    (fun i : ↥(Finset.univ : Finset n) => v i) ≠ 0 ∧
      (A.submatrix (↑) (↑)).complexify *ᵥ (fun i : ↥(Finset.univ : Finset n) => v i) =
        μ • fun i : ↥(Finset.univ : Finset n) => v i := by
  refine ⟨?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    exact Function.ne_iff.2 ⟨⟨i, Finset.mem_univ i⟩, hi⟩
  · -- `A_{s,s}` is `A` with its indices relabelled
    ext i
    have := congrFun hAv i
    simp only [mulVec, dotProduct, complexify_apply, submatrix_apply, Pi.smul_apply] at this ⊢
    rw [← this, Finset.sum_coe_sort Finset.univ (fun j => (A i j : ℂ) * v j)]

omit [DecidableEq n] in
/-- **Totally Hurwitz implies Hurwitz.**

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.25(iii). -/
@[blueprint "ctds:fact:matrix-classes:totally-to-Hurwitz"
  (title := "Totally Hurwitz implies Hurwitz")
  (statement := /-- If $A \in \mathbb{R}^{n \times n}$ is totally Hurwitz
    (\cref{ctds:sec:stability-notions:totally-hurwitz}), then $A$ is Hurwitz
    (\cref{def:stability-isHurwitz}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~3.25(iii). -/)
  (proof := /-- Take $s = \{1, \dots, n\}$: $A_{s,s}$ is $A$ with its indices relabelled, which
    has the same eigenpairs up to relabelling the entries of the eigenvectors. -/)]
theorem IsTotallyHurwitz.isHurwitz {A : Matrix n n ℝ}
    (hA : A.IsTotallyHurwitz) :
    IsHurwitz A := fun μ _ hv hAv =>
  (eigenpair_submatrix_univ hv hAv).elim (hA Finset.univ μ _)

/-- **A positive matrix has positive Perron eigenvectors**: positive right and left eigenvectors
for its spectral radius, as it is irreducible. -/
private lemma IsPositive.exists_pos_perron_eigenvectors {B : Matrix n n ℝ} (hB : B.IsPositive) :
    ∃ v w : n → ℝ, (∀ i, 0 < v i) ∧ (∀ i, 0 < w i) ∧
      B *ᵥ v = B.realSpectralRadius • v ∧ w ᵥ* B = B.realSpectralRadius • w := by
  have hirr : B.IsIrreducible := (isIrreducible_iff_exists_pow_pos fun i j => (hB i j).le).2
    fun i j => ⟨1, one_pos, by simpa using hB i j⟩
  obtain ⟨v, hv, hvB⟩ := perron_frobenius_eigenspace hirr
  obtain ⟨w, hw, hwB⟩ := perron_frobenius_eigenspace_transpose hirr
  have hBv := hvB.ge (Submodule.mem_span_singleton_self v)
  have hBw := hwB.ge (Submodule.mem_span_singleton_self w)
  rw [Module.End.mem_eigenspace_iff, toLin'_apply] at hBv hBw
  exact ⟨v, w, hv, hw, hBv, by rwa [← mulVec_transpose]⟩

/-- **Majorant Schur implies Schur diagonally stable.**

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.5.4. -/
@[blueprint "ctds:fact:matrix-classes:majorant-to-diagonal:schur"
  (title := "Majorant Schur implies Schur diagonally stable")
  (statement := /-- If $A \in \mathbb{R}^{n \times n}$ is majorant Schur
    (\cref{ctds:sec:stability-notions:majorant-schur}), then $A$ is Schur diagonally stable
    (\cref{ctds:sec:stability-notions:schur-diagonally-stable}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.5.4. -/)
  (proof := /-- We have $\rho(|A|) < 1$
    (\cref{ctds:sec:spectral:isSchur-iff}); pick $\varepsilon > 0$ with
    $\rho(|A|) + \varepsilon < 1$.  By \cref{ctds:fact:optimal-norms-nonnegative:epsilon-optimal}
    with $p = q = 2$ applied to the nonnegative $|A|$, for small $\delta > 0$ the positive
    Perron eigenvectors $v$, $w$ of $|A| + \delta \mathbb{1}_n \mathbb{1}_n^\top$
    (\cref{ctds:thm:pf:iv}, \cref{ctds:thm:pf:iv:left}; the matrix is positive, hence
    irreducible) give $\eta = (w \oslash v)^{1/2}$ with
    $\||A|\|_{2,[\eta]} \le \rho(|A|) + \varepsilon < 1$.  The norm $\|\cdot\|_{2,[\eta]}$ is
    monotonic
    (\cref{ctds:sec:properties-norms:weighted-lpNorm-diagonal-monotone}), so
    $\|A\|_{2,[\eta]} \le \||A|\|_{2,[\eta]} < 1$ (\cref{ctds:eq:monotonicity-induced:abs}).  With
    $P = [\eta]^2 = [w \oslash v]$, $\|\cdot\|_{2,[\eta]} = \|\cdot\|_{2,P^{1/2}}$
    (\cref{thm:vectorNorm-weighted-lpNorm-two-eq-weightedEuclidean}), and the Stein LMI
    (\cref{ctds:eq:equivalence:Stein-contractivity-LMI}) with $b = \|A\|_{2,P^{1/2}} < 1$ gives
    $A^\top P A \preceq b^2 P \prec P$. -/)]
theorem IsMajorantSchur.isSchurDiagonallyStable {A : Matrix n n ℝ}
    (hA : A.IsMajorantSchur) :
    A.IsSchurDiagonallyStable := by
  have hAbs : (A.map fun a => |a|).IsNonnegative := fun i j => abs_nonneg _
  have hρ := (isSchur_iff_realSpectralRadius_lt_one _).1 hA
  have hev := (eventually_isEpsilonOptimal_weighted_lpNorm_diagonal hAbs 2 2
    (half_pos (sub_pos.2 hρ))).and eventually_mem_nhdsWithin
  obtain ⟨δ, hopt, hδ : 0 < δ⟩ := hev.exists
  -- `|A| + δ 𝟙 𝟙ᵀ` is positive, with positive Perron eigenvectors `v`, `w`
  have hB : (A.map (fun a => |a|) + δ • vecMulVec 1 1).IsPositive := fun i j => by
    simp; positivity
  obtain ⟨v, w, hv, hw, hBv, hwB⟩ := hB.exists_pos_perron_eigenvectors
  set η : n → ℝ := fun i => w i ^ ((2 : ENNReal)⁻¹).toReal / v i ^ ((2 : ENNReal)⁻¹).toReal
  have hη : ∀ i, 0 < η i := fun i =>
    div_pos (Real.rpow_pos_of_pos (hw i) _) (Real.rpow_pos_of_pos (hv i) _)
  have hηu : IsUnit (diagonal η) := isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => (hη i).ne'.isUnit)
  -- `‖A‖_{2,[η]} ≤ ‖|A|‖_{2,[η]} ≤ ρ(|A|) + ε < 1`, as the norm is monotonic
  have hmono := VectorNorm.isMonotone_weighted_lpNorm_diagonal 2 hηu
  have hlt : ((lpNorm ℝ 2).weighted hηu).opNorm A < 1 := by
    have h := (hopt v w hv hw hBv hwB hηu).2
    simp only [Algebra.algebraMap_self, RingHom.coe_id, map_id] at h
    exact (opNorm_le_opNorm_map_abs hmono A).trans_lt (by linarith)
  rw [VectorNorm.weighted_lpNorm_two_eq_weightedEuclidean] at hlt
  -- the Stein LMI with `b = ‖A‖_{2,P^½} < 1`, `P = [η]ᵀ [η]`: `Aᵀ P A ⪯ b² P ≺ P`
  set P := (diagonal η)ᴴ * diagonal η
  set b := (weightedEuclidean (P := P) _).opNorm A
  have hb : 0 ≤ b := norm_nonneg _
  have hP : P.PosDef := PosDef.conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.2 hηu)
  have hlmi := (opNorm_weightedEuclidean_le_iff_lmi hP A b).1 (le_abs_self b)
  refine ⟨fun i => η i * η i, fun i => mul_pos (hη i) (hη i), ?_⟩
  rw [show diagonal (fun i => η i * η i) = P by simp [P, diagonal_mul_diagonal]]
  rw [show -(Aᵀ * P * A - P) = (1 - b ^ 2) • P + (b ^ 2 • P - Aᵀ * P * A) by
    rw [sub_smul, one_smul]; abel]
  open scoped MatrixOrder in
  exact (hP.smul (by nlinarith)).add_posSemidef (Matrix.le_iff.1 hlmi)

/-- **Schur diagonally stable implies totally Schur.**

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.5.4. -/
@[blueprint "ctds:fact:matrix-classes:diagonal-to-totally:schur"
  (title := "Schur diagonally stable implies totally Schur")
  (statement := /-- If $A \in \mathbb{R}^{n \times n}$ is Schur diagonally stable
    (\cref{ctds:sec:stability-notions:schur-diagonally-stable}), then $A$ is totally Schur
    (\cref{ctds:sec:stability-notions:totally-schur}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.5.4. -/)
  (proof := /-- Let $P = [p]$, $p > 0$, with $A^\top P A - P \prec 0$, and let
    $s \subseteq \{1, \dots, n\}$.  Let $q_i = p_i$ for $i \in s$ and $q_i = 0$ otherwise.  Then
    $A^\top [q] A - P = (A^\top P A - P) - A^\top [p - q] A \prec 0$, as $p - q \ge 0$, and its
    principal submatrix on $s$ is $A_{s,s}^\top P_{s,s} A_{s,s} - P_{s,s}$, since
    $(A^\top [q] A)_{ij} = \sum_{k \in s} a_{ki} p_k a_{kj}$.  So
    $A_{s,s}^\top P_{s,s} A_{s,s} - P_{s,s} \prec 0$ with $P_{s,s} \succ 0$, and $A_{s,s}$ is
    Schur (\cref{thm:isSchur-of-posDef-neg-discreteLyapunovResidual}). -/)]
theorem IsSchurDiagonallyStable.isTotallySchur {A : Matrix n n ℝ}
    (hA : A.IsSchurDiagonallyStable) :
    A.IsTotallySchur := by
  obtain ⟨p, hp, hneg⟩ := hA
  intro s
  -- `p` with the weights outside `s` set to zero: `Aᵀ [q] A - P ≺ 0`
  set q : n → ℝ := fun k => if k ∈ s then p k else 0
  have hD : (-(Aᵀ * diagonal q * A - diagonal p)).PosDef := by
    have : -(Aᵀ * diagonal q * A - diagonal p) =
        -(Aᵀ * diagonal p * A - diagonal p) + Aᵀ * diagonal (fun k => p k - q k) * A := by
      rw [← diagonal_sub, Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [this]
    refine hneg.add_posSemidef ?_
    have hpq : 0 ≤ fun k => p k - q k := fun k => by
      by_cases hk : k ∈ s <;> simp [q, hk, (hp k).le]
    have h := (PosSemidef.diagonal hpq).conjTranspose_mul_mul_same A
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  -- its principal submatrix on `s` is `A_{s,s}ᵀ P_{s,s} A_{s,s} - P_{s,s}`, with `P_{s,s} ≻ 0`
  refine isSchur_of_posDef_neg_discreteLyapunovResidual (PosDef.diagonal fun i : s => hp i) ?_
  convert hD.submatrix Subtype.val_injective using 1
  rw [neg_sub, neg_sub]
  ext i j
  rw [Matrix.sub_apply, submatrix_apply, Matrix.sub_apply]
  simp only [diagonal_apply, Subtype.ext_iff]
  congr 1
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply, submatrix_apply, q, mul_ite, mul_zero, ite_mul,
    zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_coe_sort s]

omit [DecidableEq n] in
/-- **Totally Schur implies Schur.**

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.5.4. -/
@[blueprint "ctds:fact:matrix-classes:totally-to-Hurwitz:schur"
  (title := "Totally Schur implies Schur")
  (statement := /-- If $A \in \mathbb{R}^{n \times n}$ is totally Schur
    (\cref{ctds:sec:stability-notions:totally-schur}), then $A$ is Schur
    (\cref{def:stability-isSchur}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.5.4. -/)
  (proof := /-- Take $s = \{1, \dots, n\}$, as in
    \cref{ctds:fact:matrix-classes:totally-to-Hurwitz}. -/)]
theorem IsTotallySchur.isSchur {A : Matrix n n ℝ}
    (hA : A.IsTotallySchur) :
    IsSchur A := fun μ _ hv hAv =>
  (eigenpair_submatrix_univ hv hAv).elim (hA Finset.univ μ _)

/-! ### Hurwitz matrices and log norms -/

/-- Every log norm of `A` is at least `α(A)`, so a family of them is bounded below. -/
private lemma bddBelow_range_logNorm {ι : Sort*} (N : ι → VectorNorm ℝ (n → ℝ))
    (A : Matrix n n ℝ) :
    BddBelow (Set.range fun i => (N i).logNorm A) :=
  ⟨A.spectralAbscissa, by rintro _ ⟨i, rfl⟩; exact spectralAbscissa_le_logNorm _ A⟩

/-- On `ℝ⁰`, `μ(A) = 0 = α(A)`. -/
private lemma logNorm_eq_spectralAbscissa_of_isEmpty [IsEmpty n] (N : VectorNorm ℝ (n → ℝ))
    (A : Matrix n n ℝ) :
    N.logNorm A = A.spectralAbscissa := by
  have : Subsingleton (WithVectorNorm N) := (WithVectorNorm.equivE N).subsingleton
  have h0 : (fun h : ℝ => ‖1 + h • N.toContinuousLinearMap A‖) = fun _ => 0 :=
    funext fun h => by rw [Subsingleton.elim (1 + h • N.toContinuousLinearMap A) 0, norm_zero]
  rw [spectralAbscissa, spectrum.of_subsingleton, Set.image_empty, Real.sSup_empty,
    VectorNorm.logNorm, _root_.logNorm, h0]
  exact congrFun (derivWithin_const (𝕜 := ℝ) _ (0 : ℝ)) 0

/-- Shifting `A` by `-c I` with `c > α(A)` gives a Hurwitz matrix. -/
private lemma isHurwitz_add_smul_one_of_spectralAbscissa_lt (A : Matrix n n ℝ) {c : ℝ}
    (hc : A.spectralAbscissa < c) :
    IsHurwitz (A + (-c) • 1) :=
  (isHurwitzWithRate_iff_add_smul_one _ A).1 fun _ v hv hAv => by
    have := re_le_spectralAbscissa A ((mem_spectrum_iff_exists_eigenpair _ _).2 ⟨v, hv, hAv⟩)
    linarith

omit [Fintype n] in
/-- A shift of the Metzler majorant is Metzler. -/
private lemma isMetzler_metzlerMajorant_add_smul_one (A : Matrix n n ℝ) (c : ℝ) :
    (metzlerMajorant A + c • 1).IsMetzler :=
  fun i j hij => by simp [metzlerMajorant, hij]

/-- Relabelling the indices by `e` preserves the log norm, read in the relabelled norm. -/
private lemma logNorm_comap_funCongrLeft {m : Type*} [Fintype m] [DecidableEq m] (e : n ≃ m)
    (N : VectorNorm ℝ (m → ℝ)) (A : Matrix n n ℝ) :
    (N.comap (LinearEquiv.funCongrLeft ℝ ℝ e.symm).toLinearMap
      (LinearEquiv.funCongrLeft ℝ ℝ e.symm).injective).logNorm A = N.logNorm (reindex e e A) := by
  let L := (WithVectorNorm.comapLinearIsometryEquiv N
    (LinearEquiv.funCongrLeft ℝ ℝ e.symm)).toContinuousLinearEquiv
  have h : N.toContinuousLinearMap (reindex e e A) = L ∘L
      (N.comap _ (LinearEquiv.funCongrLeft ℝ ℝ e.symm).injective).toContinuousLinearMap A ∘L
        L.symm := by
    ext x : 2
    change reindex e e A *ᵥ x.vec = (A *ᵥ (x.vec ∘ e)) ∘ e.symm
    rw [reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm]
  rw [VectorNorm.logNorm, VectorNorm.logNorm, h, _root_.logNorm_conj L fun _ => rfl]

/-- **The spectral abscissa is the infimum of the complex-weighted ℓᵖ log norms**: for
`p ∈ [1, ∞]`, `α(A)` is the infimum over invertible complex `T` of the log norm of `A` in the
restriction to `ℝⁿ` of `x ↦ ‖T x‖_p`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 3.26(i). -/
@[blueprint "ctds:fact:Hurwitz-matrices:chain:complex"
  (title := "The spectral abscissa as an infimum over complex weights")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$ and $p \in [1, \infty]$,
    \[ \alpha(A) = \inf_{T \in \mathbb{C}^{n \times n} \textup{ invertible}} \mu_{p,T}(A), \]
    where $\mu_{p,T}(A)$ is the log norm (\cref{def:vectorNorm-logNorm}) of $A$ in the
    restriction to $\mathbb{R}^n$ (\cref{ctds:rem:complex-norms:restriction}) of the weighted norm
    $x \mapsto \|T x\|_p$ on $\mathbb{C}^n$ (\cref{def:vectorNorm-lpNorm},
    \cref{def:vectorNorm-weighted}) and $\alpha(A)$ is the spectral abscissa
    (\cref{ctds:sec:spectral:spectral-abscissa}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~3.26(i). -/)
  (proof := /-- Every $\mu_{p,T}(A)$ is at least $\alpha(A)$
    (\cref{ctds:eq:lognorm:abscissa-bounds:upper}).  Conversely, let $\varepsilon > 0$.  A Schur
    triangularization $S A S^{-1} = \Lambda + U$ with $S$ invertible, $\Lambda$ diagonal and $U$
    strictly upper triangular exists (\cref{thm:schur-triangularization}); the $\ell_p$ norm on
    $\mathbb{C}^n$ is monotonic
    (\cref{ctds:sec:properties-norms:weighted-lpNorm-diagonal-monotone} with $\eta = \mathbb{1}_n$);
    with $\delta \in (0, 1]$ such that $\delta \||U|\|_p \le \varepsilon$ and
    $T = \operatorname{sdg}(\delta^{-1}) S$,
    \cref{ctds:lemma:optimal-norms-Jordan:restriction-epsilon-optimal} gives
    $\mu_{p,T}(A) \le \alpha(A) + \varepsilon$ (after relabelling the indices by
    $\{1, \dots, n\}$). -/)]
theorem spectralAbscissa_eq_iInf_logNorm_restrictToReal_weighted_lpNorm
    (p : ENNReal) [Fact (1 ≤ p)] (A : Matrix n n ℝ) :
    A.spectralAbscissa =
      ⨅ T : GL n ℂ, ((lpNorm ℂ p).weighted T.isUnit).restrictToReal.logNorm A := by
  refine le_antisymm (le_ciInf fun T => spectralAbscissa_le_logNorm _ A) <|
    le_of_forall_pos_le_add fun ε hε => ?_
  -- relabel the indices by `{0, …, m - 1}`: `A'` is `A` with relabelled indices
  set m := Fintype.card n
  set e := Fintype.equivFin n
  set A' := reindex e e A
  have hα : A'.spectralAbscissa = A.spectralAbscissa := by
    have : A'.complexify = reindexAlgEquiv ℂ ℂ e A.complexify := rfl
    rw [spectralAbscissa, spectralAbscissa, this, AlgEquiv.spectrum_eq]
  -- a Schur triangularization `S A' S⁻¹ = Λ + U`, `S = U₀ᴴ` unitary, `Λ` diagonal and `U` strictly
  -- upper triangular
  obtain ⟨U₀, hU₀, htri⟩ := schur_triangularization A'.complexify
  set B := star U₀ * A'.complexify * U₀
  have hS : IsUnit (star U₀) :=
    (isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse (mem_unitaryGroup_iff'.1 hU₀))
  have hSA : star U₀ * A'.complexify * (star U₀)⁻¹ = diagonal B.diag + (B - diagonal B.diag) := by
    rw [inv_eq_left_inv (mem_unitaryGroup_iff.1 hU₀), add_sub_cancel]
  have hU : ∀ i j, j ≤ i → (B - diagonal B.diag) i j = 0 := fun i j hji => by
    rcases hji.lt_or_eq with h | rfl
    · rw [Matrix.sub_apply, diagonal_apply_ne _ h.ne', htri h, sub_zero]
    · simp
  -- the scaling `δ ∈ (0, 1]` with `δ ‖|U|‖_p ≤ ε`
  have hN : (lpNorm ℂ p : VectorNorm ℂ (Fin m → ℂ)).IsMonotone := by
    have := VectorNorm.isMonotone_weighted_lpNorm_diagonal (𝕜 := ℂ) p
      (η := fun _ : Fin m => 1) (by simp)
    convert this using 1
    ext x
    simp
  set c := (lpNorm ℂ p).opNorm ((B - diagonal B.diag).map fun a => (‖a‖ : ℂ))
  have hc : 0 ≤ c := norm_nonneg _
  set δ := min 1 (ε / (c + 1))
  have hδ : δ ∈ Set.Ioc 0 1 := ⟨lt_min one_pos (div_pos hε (by linarith)), min_le_left _ _⟩
  have hδc : δ * c ≤ ε :=
    calc δ * c ≤ ε / (c + 1) * c := mul_le_mul_of_nonneg_right (min_le_right _ _) hc
      _ ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
  -- the weight `W = sdg(δ⁻¹) S` gives `μ_{p,W}(A') ≤ α(A') + ε`
  set W := scaledDiagonal (δ : ℂ)⁻¹ * star U₀
  have hW : IsUnit W := (isUnit_scaledDiagonal (inv_ne_zero (by exact_mod_cast hδ.1.ne'))).mul hS
  obtain ⟨-, -, hopt⟩ := VectorNorm.isEpsilonOptimal_restrictToReal_weighted_scaledDiagonal_mul hN
    hSA (isDiag_diagonal _) hU hδ hW hδc
  -- back to the indices of `n`: the weight `T = W` with relabelled indices
  have hT : IsUnit (reindex e.symm e.symm W) := hW.map (reindexAlgEquiv ℂ ℂ e.symm)
  have hnorm : ((lpNorm ℂ p).weighted hT).restrictToReal =
      ((lpNorm ℂ p).weighted hW).restrictToReal.comap
        (LinearEquiv.funCongrLeft ℝ ℝ e.symm).toLinearMap
        (LinearEquiv.funCongrLeft ℝ ℝ e.symm).injective := by
    ext x
    simp only [VectorNorm.restrictToReal_apply, VectorNorm.weighted_apply,
      VectorNorm.comap_apply, VectorNorm.lpNorm_apply]
    rw [reindex_apply, Equiv.symm_symm, submatrix_mulVec_equiv,
      ← (LinearIsometryEquiv.piLpCongrLeft p ℂ ℂ e).norm_map]
    congr 1
    refine WithLp.ofLp_injective p (funext fun i => ?_)
    simp [LinearIsometryEquiv.piLpCongrLeft_apply, Function.comp_def]
  refine (ciInf_le (bddBelow_range_logNorm _ A) hT.unit).trans ?_
  change ((lpNorm ℂ p).weighted hT).restrictToReal.logNorm A ≤ _
  rw [hnorm, logNorm_comap_funCongrLeft, ← hα]
  exact hopt

/-- **The spectral abscissa is the infimum of the real-weighted ℓ² log norms**: `α(A)` is the
infimum over invertible real `T` of `μ_{2,T}(A)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 3.26(i). -/
@[blueprint "ctds:fact:Hurwitz-matrices:chain:real"
  (title := "The spectral abscissa as an infimum over real Euclidean weights")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$,
    \[ \alpha(A) = \inf_{T \in \mathbb{R}^{n \times n} \textup{ invertible}} \mu_{2,T}(A), \]
    with $\mu_{2,T}$ the log norm (\cref{def:vectorNorm-logNorm}) in the weighted norm
    $\|x\|_{2,T} = \|T x\|_2$ (\cref{def:vectorNorm-weighted}) and $\alpha(A)$ the spectral
    abscissa (\cref{ctds:sec:spectral:spectral-abscissa}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~3.26(i). -/)
  (proof := /-- Every $\mu_{2,T}(A)$ is at least $\alpha(A)$
    (\cref{ctds:eq:lognorm:abscissa-bounds:upper}).  For $\varepsilon > 0$,
    \cref{ctds:lemma:optimal-norms-exist:epsilon-optimal-weightedEuclidean} gives $P \succ 0$ with
    $\mu_{2,P^{1/2}}(A) \le \alpha(A) + \varepsilon$, and
    $\|\cdot\|_{2,P^{1/2}} = \|\cdot\|_{2,T}$ for the invertible $T = P^{1/2}$
    (\cref{thm:vectorNorm-weightedEuclidean-eq-weighted-sqrt}). -/)]
theorem spectralAbscissa_eq_iInf_logNorm_weighted_lpNorm_two (A : Matrix n n ℝ) :
    A.spectralAbscissa = ⨅ T : GL n ℝ, ((lpNorm ℝ 2).weighted T.isUnit).logNorm A := by
  refine le_antisymm (le_ciInf fun T => spectralAbscissa_le_logNorm _ A) <|
    le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨P, hP, -, hPε⟩ := VectorNorm.exists_isLogEpsilonOptimal_weightedEuclidean A hε
  -- `‖·‖_{2,P^½}` is the ℓ² norm weighted by the invertible `P^½`
  rw [VectorNorm.weightedEuclidean_eq_weighted_sqrt] at hPε
  open scoped MatrixOrder in
  exact (ciInf_le (bddBelow_range_logNorm _ A)
    ((CFC.isUnit_sqrt_iff P hP.posSemidef.nonneg).2 hP.isUnit).unit).trans hPε

/-- **Real weights do at least as well as diagonal weights**: the infimum over invertible real `T`
of `μ_{2,T}(A)` is at most the infimum over `η > 0` of `μ_{2,[η]^½}(A)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 3.26(i). -/
@[blueprint "ctds:fact:Hurwitz-matrices:chain:diagonal"
  (title := "Real Euclidean weights versus diagonal Euclidean weights")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$,
    \[ \inf_{T \in \mathbb{R}^{n \times n} \textup{ invertible}} \mu_{2,T}(A)
      \le \inf_{\eta \in \mathbb{R}^n_{>0}} \mu_{2,[\eta]^{1/2}}(A), \]
    with $\mu_{2,[\eta]^{1/2}}$ the log norm (\cref{def:vectorNorm-logNorm}) in the diagonally
    weighted Euclidean norm (\cref{ctds:sec:norms:weightedEuclidean-diagonal}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~3.26(i). -/)
  (proof := /-- For $\eta > 0$, $\|\cdot\|_{2,[\eta]^{1/2}} = \|\cdot\|_{2,T}$ with the invertible
    $T = [\eta]^{1/2}$ (\cref{thm:vectorNorm-weightedEuclidean-eq-weighted-sqrt}), so each term on
    the right is a term on the left; the left side is bounded below by $\alpha(A)$
    (\cref{ctds:eq:lognorm:abscissa-bounds:upper}). -/)]
theorem iInf_logNorm_weighted_lpNorm_two_le_iInf_logNorm_weightedEuclidean_diagonal
    (A : Matrix n n ℝ) :
    ⨅ T : GL n ℝ, ((lpNorm ℝ 2).weighted T.isUnit).logNorm A ≤
      ⨅ η : {η : n → ℝ // (diagonal η).PosDef}, (weightedEuclidean η.2).logNorm A := by
  have : Nonempty {η : n → ℝ // (diagonal η).PosDef} := ⟨⟨1, by simpa using PosDef.one⟩⟩
  refine le_ciInf fun η => ?_
  -- `‖·‖_{2,[η]^½}` is the ℓ² norm weighted by the invertible `[η]^½`
  rw [VectorNorm.weightedEuclidean_eq_weighted_sqrt]
  open scoped MatrixOrder in
  exact ciInf_le (bddBelow_range_logNorm _ A)
    ((CFC.isUnit_sqrt_iff _ η.2.posSemidef.nonneg).2 η.2.isUnit).unit

/-- **Diagonal Euclidean weights do at least as well as the Metzler majorant**: the infimum over
`η > 0` of `μ_{2,[η]^½}(A)` is at most `α(⌈A⌉)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 3.26(i). -/
@[blueprint "ctds:fact:Hurwitz-matrices:chain:majorant"
  (title := "Diagonal Euclidean weights versus the Metzler majorant")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$ with Metzler majorant $\lceil A \rceil$
    (\cref{def:metzlerMajorant}),
    \[ \inf_{\eta \in \mathbb{R}^n_{>0}} \mu_{2,[\eta]^{1/2}}(A) \le \alpha(\lceil A \rceil), \]
    with $\mu_{2,[\eta]^{1/2}}$ the log norm (\cref{def:vectorNorm-logNorm}) in the diagonally
    weighted Euclidean norm (\cref{ctds:sec:norms:weightedEuclidean-diagonal}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~3.26(i). -/)
  (proof := /-- For $n = 0$ both sides are $0$.  Otherwise let $\varepsilon > 0$.  The matrix
    $\lceil A \rceil - (\alpha(\lceil A \rceil) + \varepsilon) I_n$ is Metzler with spectral
    abscissa $-\varepsilon < 0$, so it is Hurwitz (\cref{ctds:sec:spectral:isHurwitz-iff}) and has
    a diagonal Lyapunov matrix $[\eta]$, $\eta > 0$ (\cref{ctds:thm:Hurwitz-Metzler:vi}); that is,
    $\mu_{2,[\eta]^{1/2}}(\lceil A \rceil) < \alpha(\lceil A \rceil) + \varepsilon$
    (\cref{thm:logNorm-weightedEuclidean-le-iff-lmi}, \cref{lem:logNorm-add-smul-one}).  The norm
    $\|\cdot\|_{2,[\eta]^{1/2}}$ is monotonic, so
    $\mu_{2,[\eta]^{1/2}}(A) \le \mu_{2,[\eta]^{1/2}}(\lceil A \rceil)$
    (\cref{ctds:eq:monotonicity-mu:majorant}). -/)]
theorem iInf_logNorm_weightedEuclidean_diagonal_le_spectralAbscissa_metzlerMajorant
    (A : Matrix n n ℝ) :
    ⨅ η : {η : n → ℝ // (diagonal η).PosDef}, (weightedEuclidean η.2).logNorm A ≤
      (metzlerMajorant A).spectralAbscissa := by
  rcases isEmpty_or_nonempty n with hn | hn
  · -- `n = 0`: every log norm and spectral abscissa is `0`
    have : Nonempty {η : n → ℝ // (diagonal η).PosDef} := ⟨⟨1, by simpa using PosDef.one⟩⟩
    simp only [logNorm_eq_spectralAbscissa_of_isEmpty, ciInf_const]
    exact (congrArg spectralAbscissa (Subsingleton.elim _ _)).le
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set c := (metzlerMajorant A).spectralAbscissa + ε
  -- `⌈A⌉ - c I` is Metzler and Hurwitz, so it has a diagonal Lyapunov matrix `[η]`
  obtain ⟨η, hη, hlyap⟩ :=
    (isMetzler_metzlerMajorant_add_smul_one A (-c)).isHurwitz_iff_exists_pos_diagonal_lyapunov.1
      (isHurwitz_add_smul_one_of_spectralAbscissa_lt _ (lt_add_of_pos_right _ hε))
  have hηP : (diagonal η).PosDef := posDef_diagonal_iff.2 hη
  refine (ciInf_le (bddBelow_range_logNorm
    (fun η : {η : n → ℝ // (diagonal η).PosDef} => weightedEuclidean η.2) A) ⟨η, hηP⟩).trans <|
    (logNorm_le_logNorm_metzlerMajorant (isMonotone_weightedEuclidean_diagonal hηP) A).trans ?_
  -- `⌈A⌉ᵀ [η] + [η] ⌈A⌉ - 2 c [η]` is the negative definite `(⌈A⌉ - c I)ᵀ [η] + [η] (⌈A⌉ - c I)`
  rw [logNorm_weightedEuclidean_le_iff_lmi, Matrix.le_iff]
  convert hlyap.posSemidef using 1
  simp only [transpose_add, transpose_smul, transpose_one, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  module

/-- **The spectral abscissa of the Metzler majorant is the infimum of the diagonally weighted ℓ¹
log norms**: `α(⌈A⌉) = inf_{η > 0} μ_{1,[η]}(A)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 3.26(i). -/
@[blueprint "ctds:fact:Hurwitz-matrices:chain:ell1"
  (title := "The Metzler majorant and diagonally weighted $\\ell_1$ log norms")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$ with Metzler majorant $\lceil A \rceil$
    (\cref{def:metzlerMajorant}),
    \[ \alpha(\lceil A \rceil) = \inf_{\eta \in \mathbb{R}^n_{>0}} \mu_{1,[\eta]}(A), \]
    with $\mu_{1,[\eta]}$ the log norm (\cref{def:vectorNorm-logNorm}) in the diagonally weighted
    $\ell_1$ norm (\cref{def:vectorNorm-weightedL1}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~3.26(i). -/)
  (proof := /-- For $n = 0$ both sides are $0$.  Every
    $\mu_{1,[\eta]}(A) = \mu_{1,[\eta]}(\lceil A \rceil)$
    (\cref{ctds:eq:Metzler-majorant:a:majorant}) is at least $\alpha(\lceil A \rceil)$
    (\cref{ctds:eq:lognorm:abscissa-bounds:upper}).  For $\varepsilon > 0$, the Metzler matrix
    $\lceil A \rceil - (\alpha(\lceil A \rceil) + \varepsilon) I_n$ is Hurwitz
    (\cref{ctds:sec:spectral:isHurwitz-iff}), so $\eta^\top \lceil A \rceil <
    (\alpha(\lceil A \rceil) + \varepsilon) \eta^\top$ for some $\eta > 0$
    (\cref{ctds:thm:Hurwitz-Metzler:v}), which is
    $\mu_{1,[\eta]}(A) \le \alpha(\lceil A \rceil) + \varepsilon$
    (\cref{thm:logNorm-l1-diagonal-le-iff}). -/)]
theorem spectralAbscissa_metzlerMajorant_eq_iInf_logNorm_weightedL1 (A : Matrix n n ℝ) :
    (metzlerMajorant A).spectralAbscissa =
      ⨅ η : {η : n → ℝ // ∀ i, 0 < η i}, (weightedL1 η.2).logNorm A := by
  have : Nonempty {η : n → ℝ // ∀ i, 0 < η i} := ⟨⟨1, fun _ => one_pos⟩⟩
  rcases isEmpty_or_nonempty n with hn | hn
  · -- `n = 0`: every log norm and spectral abscissa is `0`
    simp only [logNorm_eq_spectralAbscissa_of_isEmpty, ciInf_const]
    exact congrArg spectralAbscissa (Subsingleton.elim _ _)
  refine le_antisymm (le_ciInf fun η => ?_) (le_of_forall_pos_le_add fun ε hε => ?_)
  · rw [logNorm_l1_diagonal_eq_logNorm_metzlerMajorant]
    exact spectralAbscissa_le_logNorm _ _
  set c := (metzlerMajorant A).spectralAbscissa + ε
  -- `⌈A⌉ - c I` is Metzler and Hurwitz, so `ηᵀ (⌈A⌉ - c I) < 0` for some `η > 0`
  obtain ⟨η, hη, hηA⟩ :=
    (isMetzler_metzlerMajorant_add_smul_one A (-c)).isHurwitz_iff_exists_pos_vecMul_neg.1
      (isHurwitz_add_smul_one_of_spectralAbscissa_lt _ (lt_add_of_pos_right _ hε))
  refine (ciInf_le (bddBelow_range_logNorm
    (fun η : {η : n → ℝ // ∀ i, 0 < η i} => weightedL1 η.2) A) ⟨η, hη⟩).trans <|
    (logNorm_l1_diagonal_le_iff hη A c).2 fun j => ?_
  have := hηA j
  rw [vecMul_add, vecMul_smul, vecMul_one] at this
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecMul, dotProduct] at this
  linarith

/-- **The spectral abscissa of the Metzler majorant is the infimum of the diagonally weighted ℓ∞
log norms**: `α(⌈A⌉) = inf_{η > 0} μ_{∞,[η]⁻¹}(A)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 3.26(i). -/
@[blueprint "ctds:fact:Hurwitz-matrices:chain:ellinfty"
  (title := "The Metzler majorant and diagonally weighted $\\ell_\\infty$ log norms")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$ with Metzler majorant $\lceil A \rceil$
    (\cref{def:metzlerMajorant}),
    \[ \alpha(\lceil A \rceil) = \inf_{\eta \in \mathbb{R}^n_{>0}} \mu_{\infty,[\eta]^{-1}}(A), \]
    with $\mu_{\infty,[\eta]^{-1}}$ the log norm (\cref{def:vectorNorm-logNorm}) in the diagonally
    weighted $\ell_\infty$ norm (\cref{def:vectorNorm-weightedLinfty}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~3.26(i). -/)
  (proof := /-- As \cref{ctds:fact:Hurwitz-matrices:chain:ell1}, with
    \cref{ctds:eq:Metzler-majorant:b:majorant}, a positive vector $\eta$ with
    $\lceil A \rceil \eta < (\alpha(\lceil A \rceil) + \varepsilon) \eta$
    (\cref{ctds:thm:Hurwitz-Metzler:iv}) and
    \cref{thm:logNorm-linfty-diagonal-le-iff}. -/)]
theorem spectralAbscissa_metzlerMajorant_eq_iInf_logNorm_weightedLinfty (A : Matrix n n ℝ) :
    (metzlerMajorant A).spectralAbscissa =
      ⨅ η : {η : n → ℝ // ∀ i, 0 < η i}, (weightedLinfty η.2).logNorm A := by
  have : Nonempty {η : n → ℝ // ∀ i, 0 < η i} := ⟨⟨1, fun _ => one_pos⟩⟩
  rcases isEmpty_or_nonempty n with hn | hn
  · -- `n = 0`: every log norm and spectral abscissa is `0`
    simp only [logNorm_eq_spectralAbscissa_of_isEmpty, ciInf_const]
    exact congrArg spectralAbscissa (Subsingleton.elim _ _)
  refine le_antisymm (le_ciInf fun η => ?_) (le_of_forall_pos_le_add fun ε hε => ?_)
  · rw [logNorm_linfty_diagonal_eq_logNorm_metzlerMajorant]
    exact spectralAbscissa_le_logNorm _ _
  set c := (metzlerMajorant A).spectralAbscissa + ε
  -- `⌈A⌉ - c I` is Metzler and Hurwitz, so `(⌈A⌉ - c I) η < 0` for some `η > 0`
  obtain ⟨η, hη, hAη⟩ :=
    (isMetzler_metzlerMajorant_add_smul_one A (-c)).isHurwitz_iff_exists_pos_mulVec_neg.1
      (isHurwitz_add_smul_one_of_spectralAbscissa_lt _ (lt_add_of_pos_right _ hε))
  refine (ciInf_le (bddBelow_range_logNorm
    (fun η : {η : n → ℝ // ∀ i, 0 < η i} => weightedLinfty η.2) A) ⟨η, hη⟩).trans <|
    (logNorm_linfty_diagonal_le_iff hη A c).2 fun i => ?_
  have := hAη i
  rw [add_mulVec, smul_mulVec, one_mulVec] at this
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct] at this
  linarith

/-- **Hurwitz matrices through complex-weighted ℓᵖ log norms**: for `n ≥ 1` and `p ∈ [1, ∞]`,
`A` is Hurwitz if and only if, for some invertible complex `T`, the log norm of `A` in the
restriction to `ℝⁿ` of `x ↦ ‖T x‖_p` is negative.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 3.26(ii). -/
@[blueprint "ctds:fact:Hurwitz-matrices:classes:hurwitz"
  (title := "Hurwitz matrices and complex-weighted log norms")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$, $n \ge 1$, and $p \in [1, \infty]$,
    $A$ is Hurwitz (\cref{def:stability-isHurwitz}) if and only if $\mu_{p,T}(A) < 0$ for some
    invertible $T \in \mathbb{C}^{n \times n}$, with $\mu_{p,T}$ as in
    \cref{ctds:fact:Hurwitz-matrices:chain:complex}.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~3.26(ii). -/)
  (proof := /-- $A$ is Hurwitz if and only if $\alpha(A) < 0$
    (\cref{ctds:sec:spectral:isHurwitz-iff}), if and only if some term of the infimum in
    \cref{ctds:fact:Hurwitz-matrices:chain:complex} is negative. -/)]
theorem isHurwitz_iff_exists_logNorm_restrictToReal_weighted_lpNorm_neg [Nonempty n]
    (p : ENNReal) [Fact (1 ≤ p)] (A : Matrix n n ℝ) :
    IsHurwitz A ↔ ∃ T : Matrix n n ℂ, ∃ hT : IsUnit T,
      ((lpNorm ℂ p).weighted hT).restrictToReal.logNorm A < 0 := by
  refine ⟨fun hA => ?_, fun ⟨T, hT, h⟩ => isHurwitz_of_logNorm_neg _ h⟩
  -- `α(A) < 0` is the infimum of the log norms, so one of them is negative
  rw [isHurwitz_iff_spectralAbscissa_neg,
    spectralAbscissa_eq_iInf_logNorm_restrictToReal_weighted_lpNorm p] at hA
  obtain ⟨T, hT⟩ := exists_lt_of_ciInf_lt hA
  exact ⟨T, T.isUnit, hT⟩

/-- **Hurwitz diagonally stable matrices through diagonally weighted Euclidean log norms**: for
`n ≥ 1`, `A` is Hurwitz diagonally stable if and only if `μ_{2,[η]^½}(A) < 0` for some `η > 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 3.26(ii). -/
@[blueprint "ctds:fact:Hurwitz-matrices:classes:diagonally-stable"
  (title := "Hurwitz diagonally stable matrices and diagonally weighted Euclidean log norms")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$, $n \ge 1$, $A$ is Hurwitz diagonally
    stable (\cref{ctds:sec:stability-notions:hurwitz-diagonally-stable}) if and only if
    $\mu_{2,[\eta]^{1/2}}(A) < 0$ for some $\eta \in \mathbb{R}^n_{>0}$, with
    $\mu_{2,[\eta]^{1/2}}$ the log norm (\cref{def:vectorNorm-logNorm}) in the diagonally weighted
    Euclidean norm (\cref{ctds:sec:norms:weightedEuclidean-diagonal}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~3.26(ii). -/)
  (proof := /-- Let $P = [\eta] \succ 0$.  ($\Leftarrow$) By
    \cref{thm:logNorm-weightedEuclidean-le-iff-lmi},
    $A^\top P + P A \preceq 2 \mu_{2,[\eta]^{1/2}}(A) P \prec 0$.  ($\Rightarrow$) If
    $A^\top P + P A \prec 0$, then $\mu_{2,[\eta]^{1/2}}(A) = x^\top P A x$ for some $x$ with
    $x^\top P x = 1$ (\cref{ctds:eq:mu2:quadratic}), and
    $2 x^\top P A x = x^\top (A^\top P + P A) x < 0$. -/)]
theorem isHurwitzDiagonallyStable_iff_exists_logNorm_weightedEuclidean_neg [Nonempty n]
    (A : Matrix n n ℝ) :
    A.IsHurwitzDiagonallyStable ↔ ∃ η : n → ℝ, ∃ hη : (diagonal η).PosDef,
      (weightedEuclidean hη).logNorm A < 0 := by
  constructor
  · rintro ⟨p, hp, hneg⟩
    have hP : (diagonal p).PosDef := posDef_diagonal_iff.2 hp
    exact ⟨p, hP, (logNorm_weightedEuclidean_neg_iff_posDef hP A).2 hneg⟩
  · rintro ⟨η, hη, hμ⟩
    exact ⟨η, posDef_diagonal_iff.1 hη, (logNorm_weightedEuclidean_neg_iff_posDef hη A).1 hμ⟩

/-- **Majorant Hurwitz matrices through diagonally weighted ℓᵖ log norms of the majorant**: for
`n ≥ 1` and `p ∈ [1, ∞]`, `A` is majorant Hurwitz if and only if `μ_{p,[η]}(⌈A⌉) < 0` for some
positive `η`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 3.26(ii). -/
@[blueprint "ctds:fact:Hurwitz-matrices:classes:majorant"
  (title := "Majorant Hurwitz matrices and diagonally weighted log norms")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$, $n \ge 1$, and $p \in [1, \infty]$,
    $A$ is majorant Hurwitz (\cref{ctds:sec:stability-notions:majorant-hurwitz}) if and only if
    $\mu_{p,[\eta]}(\lceil A \rceil) < 0$ for some $\eta \in \mathbb{R}^n_{>0}$, with
    $\mu_{p,[\eta]}$ the log norm
    (\cref{def:vectorNorm-logNorm}) in the diagonally weighted norm $\|[\eta] x\|_p$
    (\cref{def:vectorNorm-lpNorm}, \cref{def:vectorNorm-weighted}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~3.26(ii). -/)
  (proof := /-- ($\Leftarrow$) $\lceil A \rceil$ is Hurwitz by
    \cref{ctds:thm:spectrum-norm+monotonicity:hurwitz}.  ($\Rightarrow$) The Metzler matrix
    $\lceil A \rceil$ is Hurwitz, so $\lceil A \rceil \xi < 0$ for some $\xi > 0$
    (\cref{ctds:thm:Hurwitz-Metzler:iv}).  For some $\delta > 0$ the Metzler matrix
    $M_\delta = \lceil A \rceil + \delta \mathbb{1}_n \mathbb{1}_n^\top$ still has
    $M_\delta \xi < 0$, so it is Hurwitz and $\alpha(M_\delta) < 0$
    (\cref{ctds:sec:spectral:isHurwitz-iff}).  For $\gamma$ large, $M_\delta + \gamma I_n$ is
    positive, so its Perron eigenvectors (\cref{ctds:thm:pf:iv}, \cref{ctds:thm:pf:iv:left})
    for $\rho(M_\delta + \gamma I_n) = \alpha(M_\delta) + \gamma$
    (\cref{lem:realSpectralRadius-add-smul-one}) are positive $v$, $w$ with
    $M_\delta v = \alpha(M_\delta) v$ and $w^\top M_\delta = \alpha(M_\delta) w^\top$.  With $q$
    the conjugate exponent of $p$ and $\eta = (w_i^{1/p} / v_i^{1/q})_i$, the norm
    $\|\cdot\|_{p,[\eta]}$ is monotonic
    (\cref{ctds:sec:properties-norms:weighted-lpNorm-diagonal-monotone}), so
    $\mu_{p,[\eta]}(\lceil A \rceil) \le \mu_{p,[\eta]}(M_\delta) = \alpha(M_\delta) < 0$
    (\cref{ctds:eq:monotonicity-mu:add},
    \cref{ctds:fact:optimal-norms-nonnegative:irreducible:metzler}). -/)]
theorem isMajorantHurwitz_iff_exists_logNorm_weighted_lpNorm_neg [Nonempty n]
    (p : ENNReal) [Fact (1 ≤ p)] (A : Matrix n n ℝ) :
    A.IsMajorantHurwitz ↔ ∃ η : n → ℝ, (∀ i, 0 < η i) ∧ ∃ hη : IsUnit (diagonal η),
      ((lpNorm ℝ p).weighted hη).logNorm (metzlerMajorant A) < 0 := by
  refine ⟨fun hA => ?_, fun ⟨_, _, _, h⟩ => isHurwitz_of_logNorm_neg _ h⟩
  set M := metzlerMajorant A
  have hM : M.IsMetzler := fun i j hij => by simp [M, metzlerMajorant, hij]
  -- `⌈A⌉ ξ < 0` for some `ξ > 0`, and then `(⌈A⌉ + δ 𝟙 𝟙ᵀ) ξ < 0` for some `δ > 0`
  obtain ⟨ξ, hξ, hMξ⟩ := hM.isHurwitz_iff_exists_pos_mulVec_neg.1 hA
  have hev : ∀ᶠ δ in nhds (0 : ℝ), ∀ i, ((M + δ • vecMulVec 1 1) *ᵥ ξ) i < 0 := by
    refine Filter.eventually_all.2 fun i => ?_
    have hc : Continuous fun δ : ℝ => ((M + δ • vecMulVec 1 1) *ᵥ ξ) i := by
      simp only [add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using hMξ i)
  obtain ⟨δ, hδξ, hδ : 0 < δ⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  set Mδ := M + δ • vecMulVec 1 1
  have hJ : (δ • vecMulVec 1 1 : Matrix n n ℝ).IsPositive := fun i j => by
    simpa [vecMulVec] using hδ
  -- so the Metzler matrix `Mδ` is Hurwitz
  have hMδ : Mδ.IsMetzler := fun i j hij => add_nonneg (hM i j hij) (hJ i j).le
  have hαδ : Mδ.spectralAbscissa < 0 := (isHurwitz_iff_spectralAbscissa_neg Mδ).1
    (hMδ.isHurwitz_iff_exists_pos_mulVec_neg.2 ⟨ξ, hξ, hδξ⟩)
  -- `Mδ` has positive right and left eigenvectors `v`, `w` for `α(Mδ)`: for
  -- `γ = 1 + ∑ᵢ |(Mδ)ᵢᵢ|`, `Mδ + γ I` is positive, and its Perron eigenvectors for
  -- `ρ(Mδ + γ I) = α(Mδ) + γ` are positive
  obtain ⟨v, w, hv, hw, hMv, hwM⟩ : ∃ v w : n → ℝ, (∀ i, 0 < v i) ∧ (∀ i, 0 < w i) ∧
      Mδ *ᵥ v = Mδ.spectralAbscissa • v ∧ w ᵥ* Mδ = Mδ.spectralAbscissa • w := by
    set γ := 1 + ∑ i, |Mδ i i|
    have hpos : (Mδ + γ • 1).IsPositive := fun i j => by
      rw [Matrix.add_apply, Matrix.smul_apply]
      by_cases hij : i = j
      · subst hij
        have := Finset.single_le_sum (fun k _ => abs_nonneg (Mδ k k)) (Finset.mem_univ i)
        rw [one_apply_eq, smul_eq_mul, mul_one]
        linarith [neg_abs_le (Mδ i i)]
      · rw [one_apply_ne hij, smul_zero, add_zero]
        exact add_pos_of_nonneg_of_pos (hM i j hij) (hJ i j)
    obtain ⟨v, w, hv, hw, hBv, hwB⟩ := hpos.exists_pos_perron_eigenvectors
    rw [realSpectralRadius_add_smul_one fun i j => (hpos i j).le] at hBv hwB
    rw [vecMul_add, vecMul_smul, vecMul_one] at hwB
    exact ⟨v, w, hv, hw, (mulVec_add_smul_one_eq_smul_iff _ _ _ _).1 hBv,
      add_right_cancel (hwB.trans (add_smul _ _ _))⟩
  -- the weight `ηᵢ = wᵢ^{1/p} / vᵢ^{1/q}`, `q` the conjugate exponent of `p`
  have hη : ∀ i, 0 < w i ^ (p⁻¹).toReal / v i ^ ((ENNReal.conjExponent p)⁻¹).toReal :=
    fun i => div_pos (Real.rpow_pos_of_pos (hw i) _) (Real.rpow_pos_of_pos (hv i) _)
  have hηunit := isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => (hη i).ne'.isUnit)
  refine ⟨_, hη, hηunit, ?_⟩
  -- `μ_{p,[η]}(⌈A⌉) ≤ μ_{p,[η]}(Mδ) = α(Mδ) < 0`
  calc ((lpNorm ℝ p).weighted hηunit).logNorm M
      ≤ ((lpNorm ℝ p).weighted hηunit).logNorm Mδ :=
        logNorm_metzlerMajorant_le_logNorm_add
          (VectorNorm.isMonotone_weighted_lpNorm_diagonal p hηunit) A fun i j => (hJ i j).le
    _ = Mδ.spectralAbscissa := isLogOptimal_weighted_lpNorm_diagonal hMδ hv hw hMv hwM p _ hηunit
    _ < 0 := hαδ

/-- **A Metzler matrix is Hurwitz iff it has a negative diagonally weighted ℓ¹ log norm.**

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.5.4. -/
@[blueprint "ctds:cor:Hurwitz-matrices:metzler:ell1"
  (title := "Hurwitz Metzler matrices and diagonally weighted $\\ell_1$ log norms")
  (statement := /-- A Metzler matrix $M \in \mathbb{R}^{n \times n}$, $n \ge 1$
    (\cref{def:isMetzler}), is Hurwitz (\cref{def:stability-isHurwitz}) if and only if
    $\mu_{1,[\eta]}(M) < 0$ for some $\eta \in \mathbb{R}^n_{>0}$, with $\mu_{1,[\eta]}$ the log
    norm (\cref{def:vectorNorm-logNorm}) in the diagonally weighted $\ell_1$ norm
    (\cref{def:vectorNorm-weightedL1}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.5.4. -/)
  (proof := /-- ($\Leftarrow$) \cref{ctds:thm:spectrum-norm+monotonicity:hurwitz}.
    ($\Rightarrow$) $M$ is its own Metzler majorant, so $\alpha(M) < 0$
    (\cref{ctds:sec:spectral:isHurwitz-iff}) is the infimum of $\mu_{1,[\eta]}(M)$ over
    $\eta > 0$ (\cref{ctds:fact:Hurwitz-matrices:chain:ell1}), and one of these is
    negative. -/)]
theorem IsMetzler.isHurwitz_iff_exists_logNorm_weightedL1_neg [Nonempty n] {M : Matrix n n ℝ}
    (hM : M.IsMetzler) :
    IsHurwitz M ↔ ∃ η : n → ℝ, ∃ hη : ∀ i, 0 < η i, (weightedL1 hη).logNorm M < 0 := by
  refine ⟨fun hH => ?_, fun ⟨η, hη, h⟩ => isHurwitz_of_logNorm_neg _ h⟩
  -- `M = ⌈M⌉`, and `α(⌈M⌉) < 0` is the infimum of the log norms, so one of them is negative
  rw [isHurwitz_iff_spectralAbscissa_neg, ← metzlerMajorant_eq_self hM,
    spectralAbscissa_metzlerMajorant_eq_iInf_logNorm_weightedL1] at hH
  have : Nonempty {η : n → ℝ // ∀ i, 0 < η i} := ⟨⟨1, fun _ => one_pos⟩⟩
  obtain ⟨⟨η, hη⟩, h⟩ := exists_lt_of_ciInf_lt hH
  exact ⟨η, hη, h⟩

/-- **A Metzler matrix is Hurwitz iff it has a negative diagonally weighted ℓ∞ log norm.**

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.5.4. -/
@[blueprint "ctds:cor:Hurwitz-matrices:metzler:ellinfty"
  (title := "Hurwitz Metzler matrices and diagonally weighted $\\ell_\\infty$ log norms")
  (statement := /-- A Metzler matrix $M \in \mathbb{R}^{n \times n}$, $n \ge 1$
    (\cref{def:isMetzler}), is Hurwitz (\cref{def:stability-isHurwitz}) if and only if
    $\mu_{\infty,[\xi]^{-1}}(M) < 0$ for some $\xi \in \mathbb{R}^n_{>0}$, with
    $\mu_{\infty,[\xi]^{-1}}$ the log norm (\cref{def:vectorNorm-logNorm}) in the diagonally
    weighted $\ell_\infty$ norm (\cref{def:vectorNorm-weightedLinfty}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.5.4. -/)
  (proof := /-- ($\Leftarrow$) \cref{ctds:thm:spectrum-norm+monotonicity:hurwitz}.
    ($\Rightarrow$) $M$ is its own Metzler majorant, so $\alpha(M) < 0$
    (\cref{ctds:sec:spectral:isHurwitz-iff}) is the infimum of $\mu_{\infty,[\xi]^{-1}}(M)$ over
    $\xi > 0$ (\cref{ctds:fact:Hurwitz-matrices:chain:ellinfty}), and one of these is
    negative. -/)]
theorem IsMetzler.isHurwitz_iff_exists_logNorm_weightedLinfty_neg [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsMetzler) :
    IsHurwitz M ↔ ∃ ξ : n → ℝ, ∃ hξ : ∀ i, 0 < ξ i, (weightedLinfty hξ).logNorm M < 0 := by
  refine ⟨fun hH => ?_, fun ⟨ξ, hξ, h⟩ => isHurwitz_of_logNorm_neg _ h⟩
  -- `M = ⌈M⌉`, and `α(⌈M⌉) < 0` is the infimum of the log norms, so one of them is negative
  rw [isHurwitz_iff_spectralAbscissa_neg, ← metzlerMajorant_eq_self hM,
    spectralAbscissa_metzlerMajorant_eq_iInf_logNorm_weightedLinfty] at hH
  have : Nonempty {η : n → ℝ // ∀ i, 0 < η i} := ⟨⟨1, fun _ => one_pos⟩⟩
  obtain ⟨⟨ξ, hξ⟩, h⟩ := exists_lt_of_ciInf_lt hH
  exact ⟨ξ, hξ, h⟩

/-- **A Metzler matrix is Hurwitz iff it has a negative diagonally weighted Euclidean log
norm.**

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.5.4. -/
@[blueprint "ctds:cor:Hurwitz-matrices:metzler:ell2"
  (title := "Hurwitz Metzler matrices and diagonally weighted Euclidean log norms")
  (statement := /-- A Metzler matrix $M \in \mathbb{R}^{n \times n}$, $n \ge 1$
    (\cref{def:isMetzler}), is Hurwitz (\cref{def:stability-isHurwitz}) if and only if
    $\mu_{2,[\eta]^{1/2}}(M) < 0$ for some $\eta \in \mathbb{R}^n_{>0}$, with
    $\mu_{2,[\eta]^{1/2}}$ the log norm (\cref{def:vectorNorm-logNorm}) in the diagonally weighted
    Euclidean norm (\cref{ctds:sec:norms:weightedEuclidean-diagonal}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.5.4. -/)
  (proof := /-- By \cref{ctds:thm:Hurwitz-Metzler:vi}, $M$ is Hurwitz if and only if it is
    Hurwitz diagonally stable (\cref{ctds:sec:stability-notions:hurwitz-diagonally-stable}); apply
    \cref{ctds:fact:Hurwitz-matrices:classes:diagonally-stable}. -/)]
theorem IsMetzler.isHurwitz_iff_exists_logNorm_weightedEuclidean_neg [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsMetzler) :
    IsHurwitz M ↔ ∃ η : n → ℝ, ∃ hη : (diagonal η).PosDef,
      (weightedEuclidean hη).logNorm M < 0 :=
  hM.isHurwitz_iff_exists_pos_diagonal_lyapunov.trans
    (isHurwitzDiagonallyStable_iff_exists_logNorm_weightedEuclidean_neg M)

end Matrix
