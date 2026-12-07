import LeanForControl.Contraction.Systems.ContractionBound
import LeanForControl.LinearSystems.Stability.Continuous.HurwitzLogNorm
import Architect

/-!
# Contracting systems in a norm of `ℝⁿ`

Contraction of a system on `n → ℝ` in a norm `N : VectorNorm ℝ (n → ℝ)` (for instance a weighted
ℓᵖ norm), certified by the Jacobian matrix.  The norm enters as the distance of
`ContinuousSystem.IsContractingOn`, so the system keeps its state space; the proofs change
coordinates with `ContinuousSystem.IsContractingOn.of_oneSidedLipschitz_conj`:

* `ContinuousSystem.IsContractingOn.of_logNorm` — if the log norm in `N` of the Jacobian matrix
  `J(t, x)` is at most `-c` on an open convex `C`, for almost every `t`, the system is contracting
  with rate `c` in `N (x - y)`;
* `ContinuousSystem.exists_isContractingOn_of_isHurwitz` — an affine system `ẋ = A x + b(t)` with
  `A` Hurwitz is contracting, with a positive rate, in `weightedEuclidean hP` for some `P ≻ 0`.

Reference: F. Bullo, *Contraction Theory for Dynamical Systems* (ed. 1.0, 2022), Chapter 3.
-/

open Set Real Matrix
open scoped LogNorm
open VectorNorm (weightedEuclidean)

namespace ContinuousSystem

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {U Y : Type*}
  {s : ContinuousSystem (n → ℝ) U Y} {u : ℝ → U} {C : Set (n → ℝ)} {c : ℝ}
  {J : ℝ → (n → ℝ) → Matrix n n ℝ}

/-- **Contraction in a norm of `ℝⁿ` from the Jacobian**: on an open convex `C`, if for almost
every `t` the vector field has Jacobian matrix `J t x` whose log norm in `N` is at most `-c` at
every `x ∈ C`, the system is contracting with rate `c` in the distance `N (x - y)`. -/
@[blueprint "thm:continuousSystem-isContractingOn-of-logNorm"
  (title := "Contraction in a norm of $\\mathbb{R}^n$")
  (statement := /-- Let $N$ be a norm on $\mathbb{R}^n$ (\cref{def:vectorNorm}) and
    $C \subseteq \mathbb{R}^n$ open and convex.  If, for almost every $t$,
    $x \mapsto F(t, x, u(t))$ has Jacobian matrix $J(t, x)$ (\cref{def:hasJacobianAt}) whose log
    norm in $N$ (\cref{def:vectorNorm-logNorm}) satisfies $\mu(J(t, x)) \le -c$ at every
    $x \in C$, the system is contracting with rate $c$ on $C$
    (\cref{def:continuousSystem-isContractingOn}) in the distance $N(x - y)$. -/)
  (proof := /-- The Jacobian test (\cref{thm:vectorNorm-oneSidedLipschitz-eq-iSup-logNorm}) gives
    a one-sided Lipschitz constant at most $-c$ in $N$, which is the one-sided Lipschitz constant
    on $\mathbb{R}^n$ carrying $N$ (\cref{def:withVectorNorm-continuousLinearEquiv}); apply
    \cref{thm:continuousSystem-isContractingOn-of-oneSidedLipschitz-conj}. -/)]
theorem IsContractingOn.of_logNorm (N : VectorNorm ℝ (n → ℝ)) (hCo : IsOpen C)
    (hCc : Convex ℝ C)
    (hF : ∀ᵐ t, ∀ x ∈ C, HasJacobianAt (s.vectorField u t) (J t x) x)
    (hμ : ∀ᵐ t, ∀ x ∈ C, N.logNorm (J t x) ≤ -c) :
    s.IsContractingOn u C (fun x y => N (x - y)) c := by
  -- the Jacobian test gives `osL ≤ -c` in `N`, which is `osL ≤ -c` in the coordinates
  -- `continuousLinearEquiv N`, whose norm is `N`
  refine IsContractingOn.of_oneSidedLipschitz_conj (s := s) (u := u) (C := C) (c := c)
    (WithVectorNorm.continuousLinearEquiv N) ?_
  filter_upwards [hF, hμ] with t hFt hμt
  exact (N.oneSidedLipschitz_eq_iSup_logNorm hCo hCc hFt).trans_le
    (iSup₂_le fun x hx => EReal.coe_le_coe_iff.2 (hμt x hx))

omit [DecidableEq n] in
/-- **Hurwitz affine systems are contracting**: if `F(t, x, u(t)) = A x + b(t)` with `A` Hurwitz,
the system is contracting with some rate `c > 0` in `√((x - y)ᵀ P (x - y))` for some `P ≻ 0`. -/
@[blueprint "thm:continuousSystem-exists-isContractingOn-of-isHurwitz"
  (title := "Hurwitz affine systems are contracting")
  (statement := /-- If the vector field is affine, $F(t, x, u(t)) = A x + b(t)$, with $A$ Hurwitz,
    there are $P \succ 0$ and $c > 0$ such that the system is contracting with rate $c$ on
    $\mathbb{R}^n$ (\cref{def:continuousSystem-isContractingOn}) in the distance
    $\sqrt{(x - y)^\top P (x - y)}$ of the weighted Euclidean norm
    (\cref{def:vectorNorm-weightedEuclidean}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~1.0),
    Chapter 3. -/)
  (proof := /-- A Hurwitz $A$ has a negative log norm $\mu_{2,P^{1/2}}(A) < 0$ in the weighted
    Euclidean norm of some $P \succ 0$
    (\cref{thm:isHurwitz-iff-exists-logNorm-weightedEuclidean-neg}); apply
    \cref{thm:continuousSystem-isContractingOn-of-logNorm} with that norm, the constant
    Jacobian $A$ and $c = -\mu_{2,P^{1/2}}(A)$. -/)]
theorem exists_isContractingOn_of_isHurwitz (A : Matrix n n ℝ) (b : ℝ → n → ℝ)
    (hF : ∀ t x, s.vectorField u t x = A *ᵥ x + b t) (hA : LinearSystems.IsHurwitz A) :
    ∃ P : Matrix n n ℝ, ∃ hP : P.PosDef, ∃ c, 0 < c ∧
      s.IsContractingOn u univ (fun x y => weightedEuclidean hP (x - y)) c := by
  classical
  -- a weight `P` with a negative log norm, and the rate `c = -μ(A)`
  obtain ⟨P, hP, hμ⟩ := (isHurwitz_iff_exists_logNorm_weightedEuclidean_neg A).1 hA
  refine ⟨P, hP, -(weightedEuclidean hP).logNorm A, neg_pos.2 hμ, ?_⟩
  -- the Jacobian matrix of `x ↦ A x + b(t)` is `A`
  refine IsContractingOn.of_logNorm (weightedEuclidean hP) isOpen_univ convex_univ
    (J := fun _ _ => A) (.of_forall fun t x _ => ?_) (.of_forall fun _ _ _ => by rw [neg_neg])
  rw [show s.vectorField u t = fun x => A *ᵥ x + b t from funext (hF t)]
  exact A.toCLM.hasFDerivAt.add_const (b t)

end ContinuousSystem
