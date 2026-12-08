/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import LeanForControl.Contraction.Norms.NormDesign.NormalForms

/-!
# Optimal norms via quasiconvex optimization

The sublevel sets of the weighted log norms, as functions of the weight, are cut out by an LMI
(weighted Euclidean norms) or by linear inequalities (diagonally weighted ℓ₁ and ℓ∞ norms), and the
Lyapunov inequality `Aᵀ P + P A ⪯ 2 b P` characterizes the weighted Euclidean norms with log norm at
most `b`, above and at the spectral abscissa.
-/

@[expose] public section

open Matrix

namespace Matrix

open VectorNorm (weightedEuclidean weightedL1 weightedLinfty)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Design of norms via quasiconvex optimization -/

section Quasiconvex

variable [Nonempty n]

open scoped MatrixOrder in
/-- **The sublevel sets of the weighted Euclidean log norm in `P`**: the `P ≻ 0` with
`μ_{2,P^½}(A) ≤ b` are those with `Aᵀ P + P A ⪯ 2 b P`.  With
`convex_setOf_logNorm_weightedEuclidean_le`, this is the quasiconvexity of `P ↦ μ_{2,P^½}(A)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.21(i). -/
@[blueprint "ctds:fact:quasiconvex-weights:ell2"
  (title := "Sublevel sets of the weighted Euclidean log norm in the weight")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$, $n \ge 1$, and $b \in \mathbb{R}$, the
    sublevel set of $P \succ 0 \mapsto \mu_{2,P^{1/2}}(A)$
    (\cref{def:vectorNorm-weightedEuclidean}, \cref{def:vectorNorm-logNorm}) is
    \[
      \{P \succ 0 : \mu_{2,P^{1/2}}(A) \le b\} = \{P \succ 0 : A^\top P + P A \preceq 2 b P\}.
    \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~3.21(i). -/)
  (proof := /-- Pointwise, this is \cref{thm:logNorm-weightedEuclidean-le-iff-lmi}. -/)]
theorem setOf_logNorm_weightedEuclidean_le_eq (A : Matrix n n ℝ) (b : ℝ) :
    {P : Matrix n n ℝ | ∃ hP : P.PosDef, (weightedEuclidean hP).logNorm A ≤ b} =
      {P | P.PosDef ∧ Aᵀ * P + P * A ≤ (2 * b) • P} := by
  ext P
  exact ⟨fun ⟨hP, h⟩ => ⟨hP, (logNorm_weightedEuclidean_le_iff_lmi hP A b).1 h⟩,
    fun ⟨hP, h⟩ => ⟨hP, (logNorm_weightedEuclidean_le_iff_lmi hP A b).2 h⟩⟩

/-- **The sublevel sets of the diagonally weighted ℓ¹ log norm in `η`**: the `η > 0` with
`μ_{1,[η]}(A) ≤ b` are those with `ηᵀ ⌈A⌉ ≤ b ηᵀ`, `⌈A⌉` the Metzler majorant.  With
`convex_setOf_logNorm_weightedL1_le`, this is the quasiconvexity of `η ↦ μ_{1,[η]}(A)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.21(ii). -/
@[blueprint "ctds:fact:quasiconvex-weights:ell1-ellinfty:ell1"
  (title := "Sublevel sets of the diagonally weighted $\\ell_1$ log norm in the weight")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$, $n \ge 1$, and $b \in \mathbb{R}$, the
    sublevel set of $\eta \in \mathbb{R}^n_{>0} \mapsto \mu_{1,[\eta]}(A)$
    (\cref{def:vectorNorm-weightedL1}, \cref{def:vectorNorm-logNorm}) is
    \[
      \{\eta > 0 : \mu_{1,[\eta]}(A) \le b\} = \{\eta > 0 : \eta^\top \lceil A \rceil \le
      b \eta^\top\},
    \]
    with $\lceil A \rceil$ the Metzler majorant (\cref{def:metzlerMajorant}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~3.21(ii). -/)
  (proof := /-- Pointwise, this is \cref{thm:logNorm-l1-diagonal-le-iff}: the $j$-th entry of
    $\eta^\top \lceil A \rceil$ is $\sum_i \eta_i \lceil A \rceil_{ij}$. -/)]
theorem setOf_logNorm_weightedL1_le_eq (A : Matrix n n ℝ) (b : ℝ) :
    {η : n → ℝ | ∃ hη : ∀ i, 0 < η i, (weightedL1 hη).logNorm A ≤ b} =
      {η | (∀ i, 0 < η i) ∧ η ᵥ* metzlerMajorant A ≤ b • η} := by
  ext η
  refine ⟨fun ⟨hη, h⟩ => ⟨hη, fun j => ?_⟩, fun ⟨hη, h⟩ => ⟨hη, ?_⟩⟩
  · simpa [vecMul, dotProduct] using (logNorm_l1_diagonal_le_iff hη A b).1 h j
  · exact (logNorm_l1_diagonal_le_iff hη A b).2 fun j => by simpa [vecMul, dotProduct] using h j

/-- **The sublevel sets of the diagonally weighted ℓ∞ log norm in `η`**: the `η > 0` with
`μ_{∞,[η]⁻¹}(A) ≤ b` are those with `⌈A⌉ η ≤ b η`, `⌈A⌉` the Metzler majorant.  With
`convex_setOf_logNorm_weightedLinfty_le`, this is the quasiconvexity of `η ↦ μ_{∞,[η]⁻¹}(A)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.21(ii). -/
@[blueprint "ctds:fact:quasiconvex-weights:ell1-ellinfty:ellinfty"
  (title := "Sublevel sets of the diagonally weighted $\\ell_\\infty$ log norm in the weight")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$, $n \ge 1$, and $b \in \mathbb{R}$, the
    sublevel set of $\eta \in \mathbb{R}^n_{>0} \mapsto \mu_{\infty,[\eta]^{-1}}(A)$
    (\cref{def:vectorNorm-weightedLinfty}, \cref{def:vectorNorm-logNorm}) is
    \[
      \{\eta > 0 : \mu_{\infty,[\eta]^{-1}}(A) \le b\} = \{\eta > 0 : \lceil A \rceil \eta \le
      b \eta\},
    \]
    with $\lceil A \rceil$ the Metzler majorant (\cref{def:metzlerMajorant}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~3.21(ii). -/)
  (proof := /-- Pointwise, this is \cref{thm:logNorm-linfty-diagonal-le-iff}: the $i$-th entry of
    $\lceil A \rceil \eta$ is $\sum_j \lceil A \rceil_{ij} \eta_j$. -/)]
theorem setOf_logNorm_weightedLinfty_le_eq (A : Matrix n n ℝ) (b : ℝ) :
    {η : n → ℝ | ∃ hη : ∀ i, 0 < η i, (weightedLinfty hη).logNorm A ≤ b} =
      {η | (∀ i, 0 < η i) ∧ metzlerMajorant A *ᵥ η ≤ b • η} := by
  ext η
  refine ⟨fun ⟨hη, h⟩ => ⟨hη, fun i => ?_⟩, fun ⟨hη, h⟩ => ⟨hη, ?_⟩⟩
  · simpa [mulVec, dotProduct] using (logNorm_linfty_diagonal_le_iff hη A b).1 h i
  · exact (logNorm_linfty_diagonal_le_iff hη A b).2 fun i => by
      simpa [mulVec, dotProduct] using h i

end Quasiconvex

/-! ### Weighted Euclidean log norms and Lyapunov inequalities -/

open scoped MatrixOrder in
/-- **The Lyapunov inequality is feasible above the spectral abscissa**: for every `b > α(A)`
some `P ≻ 0` satisfies `Aᵀ P + P A ⪯ 2 b P`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.23(i). -/
@[blueprint "ctds:fact:2norm-Lyapunov:logarithmic-efficiency"
  (title := "Feasibility of the Lyapunov inequality above the spectral abscissa")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$ and every $b > \alpha(A)$
    (\cref{ctds:sec:spectral:spectral-abscissa}), the Lyapunov inequality
    $A^\top P + P A \preceq 2 b P$ is feasible: it holds for some $P \succ 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~3.23(i). -/)
  (proof := /-- \cref{ctds:lemma:optimal-norms-exist:epsilon-optimal-weightedEuclidean} with
    $\varepsilon = b - \alpha(A)$ gives $P \succ 0$ with $\mu_{2,P^{1/2}}(A) \le b$, which is the
    inequality by \cref{thm:logNorm-weightedEuclidean-le-iff-lmi}.
    For $n = 0$ the log norm and $\alpha(A)$ are $0$ and the inequality holds trivially. -/)]
theorem exists_posDef_lyapunovInequality_of_spectralAbscissa_lt (A : Matrix n n ℝ) {b : ℝ}
    (hb : A.spectralAbscissa < b) :
    ∃ P : Matrix n n ℝ, P.PosDef ∧ Aᵀ * P + P * A ≤ (2 * b) • P := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨1, PosDef.one, (Subsingleton.elim _ _).le⟩
  obtain ⟨P, hP, -, hPA⟩ :=
    VectorNorm.exists_isLogEpsilonOptimal_weightedEuclidean A (sub_pos.2 hb)
  rw [add_sub_cancel] at hPA
  exact ⟨P, hP, (logNorm_weightedEuclidean_le_iff_lmi hP A b).1 hPA⟩

open scoped MatrixOrder in
/-- **A solution of the Lyapunov inequality at `b ≥ α(A)` bounds the log norm**: if `P ≻ 0` and
`Aᵀ P + P A ⪯ 2 b P`, then `μ_{2,P^½}(A) ≤ b`.  For `n ≥ 1` this is the LMI test; for `n = 0` the
log norm and `α(A)` are `0`. -/
private lemma logNorm_weightedEuclidean_le_of_lyapunovInequality {A P : Matrix n n ℝ}
    (hP : P.PosDef) {b : ℝ} (hb : A.spectralAbscissa ≤ b)
    (hPA : Aᵀ * P + P * A ≤ (2 * b) • P) :
    (weightedEuclidean hP).logNorm A ≤ b := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simpa using hb
  exact (logNorm_weightedEuclidean_le_iff_lmi hP A b).2 hPA

open scoped MatrixOrder in
/-- **A solution of the Lyapunov inequality at `α(A) + ε` gives a logarithmically `ε`-optimal
norm**: if `P ≻ 0` and `Aᵀ P + P A ⪯ 2 (α(A) + ε) P`, then `√(xᵀ P x)` is logarithmically
`ε`-optimal for `A`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.23(i). -/
@[blueprint "ctds:fact:2norm-Lyapunov:logarithmic-efficiency:epsilon-optimal"
  (title := "Lyapunov solutions and logarithmically $\\varepsilon$-optimal norms")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$, $\varepsilon > 0$ and $P \succ 0$ with
    $A^\top P + P A \preceq 2 (\alpha(A) + \varepsilon) P$
    (\cref{ctds:sec:spectral:spectral-abscissa}).  Then the weighted Euclidean norm
    $\|\cdot\|_{2,P^{1/2}}$ (\cref{def:vectorNorm-weightedEuclidean}) is logarithmically
    $\varepsilon$-optimal for $A$ (\cref{ctds:sec:efficient-norms:log-epsilon-optimal}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~3.23(i). -/)
  (proof := /-- The upper bound $\mu_{2,P^{1/2}}(A) \le \alpha(A) + \varepsilon$ is
    \cref{thm:logNorm-weightedEuclidean-le-iff-lmi}; the lower bound $\alpha(A) \le
    \mu_{2,P^{1/2}}(A)$ holds for every norm (\cref{ctds:eq:lognorm:abscissa-bounds:upper}).
    For $n = 0$ the log norm and $\alpha(A)$ are $0$ and the inequality holds trivially. -/)]
theorem isLogEpsilonOptimal_weightedEuclidean_of_lyapunovInequality {A P : Matrix n n ℝ}
    (hP : P.PosDef) {ε : ℝ} (hε : 0 < ε)
    (hPA : Aᵀ * P + P * A ≤ (2 * (A.spectralAbscissa + ε)) • P) :
    (weightedEuclidean hP).IsLogEpsilonOptimal A ε := by
  exact ⟨spectralAbscissa_le_logNorm _ A,
    logNorm_weightedEuclidean_le_of_lyapunovInequality hP (le_add_of_nonneg_right hε.le) hPA⟩

open scoped MatrixOrder in
/-- **The Lyapunov inequality at the spectral abscissa**: some `P ≻ 0` satisfies
`Aᵀ P + P A ⪯ 2 α(A) P` if and only if every eigenvalue of `A` of real part `α(A)` is semisimple.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.23(ii). -/
@[blueprint "ctds:fact:2norm-Lyapunov:logarithmic-optimality"
  (title := "Feasibility of the Lyapunov inequality at the spectral abscissa")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$, the Lyapunov inequality
    $A^\top P + P A \preceq 2 \alpha(A) P$ (\cref{ctds:sec:spectral:spectral-abscissa}) holds for
    some $P \succ 0$ if and only if every eigenvalue $\lambda$ of $A$ with
    $\operatorname{Re}(\lambda) = \alpha(A)$ is semisimple (\cref{def:isSemisimpleEigenvalue}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~3.23(ii). -/)
  (proof := /-- By \cref{thm:logNorm-weightedEuclidean-le-iff-lmi}, a $P \succ 0$ satisfies the
    inequality if and only if $\mu_{2,P^{1/2}}(A) \le \alpha(A)$, that is, by the lower bound
    \cref{ctds:eq:lognorm:abscissa-bounds:upper}, if and only if $\|\cdot\|_{2,P^{1/2}}$ is
    logarithmically optimal for $A$.  If such a $P$ exists, the eigenvalues are semisimple by
    \cref{ctds:fact:optimal-norms-exist:logarithmically-optimal}; conversely
    \cref{ctds:fact:optimal-norms-exist:logarithmically-optimal:weightedEuclidean} provides
    one. For $n = 0$ the log norm and $\alpha(A)$ are $0$ and the inequality holds trivially. -/)]
theorem exists_posDef_lyapunovInequality_spectralAbscissa_iff (A : Matrix n n ℝ) :
    (∃ P : Matrix n n ℝ, P.PosDef ∧ Aᵀ * P + P * A ≤ (2 * A.spectralAbscissa) • P) ↔
      ∀ μ ∈ spectrum ℂ A.complexify, μ.re = A.spectralAbscissa →
        IsSemisimpleEigenvalue A.complexify μ := by
  refine ⟨fun ⟨P, hP, hPA⟩ => (VectorNorm.exists_isLogOptimal_iff A).1 ⟨_, le_antisymm
    (logNorm_weightedEuclidean_le_of_lyapunovInequality hP le_rfl hPA)
    (spectralAbscissa_le_logNorm _ A)⟩, fun hA => ?_⟩
  rcases isEmpty_or_nonempty n with hn | hn
  · -- `n = 0`: the inequality is `0 ≤ 0`
    exact ⟨1, PosDef.one, (Subsingleton.elim _ _).le⟩
  obtain ⟨P, hP, hPA⟩ := VectorNorm.exists_isLogOptimal_weightedEuclidean hA
  exact ⟨P, hP, (logNorm_weightedEuclidean_le_iff_lmi hP A _).1 hPA.le⟩

open scoped MatrixOrder in
/-- **A solution of the Lyapunov inequality at `α(A)` gives a logarithmically optimal norm**: if
`P ≻ 0` and `Aᵀ P + P A ⪯ 2 α(A) P`, then `√(xᵀ P x)` is logarithmically optimal for `A`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 3.23(ii). -/
@[blueprint "ctds:fact:2norm-Lyapunov:logarithmic-optimality:log-optimal"
  (title := "Lyapunov solutions and logarithmically optimal norms")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$ and $P \succ 0$ with
    $A^\top P + P A \preceq 2 \alpha(A) P$ (\cref{ctds:sec:spectral:spectral-abscissa}).  Then
    the weighted Euclidean norm $\|\cdot\|_{2,P^{1/2}}$ (\cref{def:vectorNorm-weightedEuclidean})
    is logarithmically optimal for $A$ (\cref{ctds:sec:efficient-norms:log-optimal}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~3.23(ii). -/)
  (proof := /-- $\mu_{2,P^{1/2}}(A) \le \alpha(A)$ by
    \cref{thm:logNorm-weightedEuclidean-le-iff-lmi}, and $\alpha(A) \le \mu_{2,P^{1/2}}(A)$ by
    \cref{ctds:eq:lognorm:abscissa-bounds:upper}.
    For $n = 0$ the log norm and $\alpha(A)$ are $0$ and the inequality holds trivially. -/)]
theorem isLogOptimal_weightedEuclidean_of_lyapunovInequality {A P : Matrix n n ℝ}
    (hP : P.PosDef) (hPA : Aᵀ * P + P * A ≤ (2 * A.spectralAbscissa) • P) :
    (weightedEuclidean hP).IsLogOptimal A := by
  exact le_antisymm (logNorm_weightedEuclidean_le_of_lyapunovInequality hP le_rfl hPA)
    (spectralAbscissa_le_logNorm _ A)

end Matrix
