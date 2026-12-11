/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Contraction.Systems.Defs
public import ControlLib.Systems.Discrete
public import ControlLib.Contraction.Norms.OneSidedLipschitz
public import ControlLib.LinearSystems.Stability.Continuous.HurwitzLogNorm
public import Architect
import ControlLib.ODEs.ComparisonLemma

/-!
# The contraction bound for one-sided Lipschitz systems

A system infinitesimally contracting with rate `c` on a set `C`, i.e. whose vector field is
one-sided Lipschitz with `-c` on `C` in some norm, is contracting with rate `c` on `C` in that norm:

* `ContinuousSystem.IsContractingOn.of_oneSidedLipschitz_conj` — in coordinates `z = e x`:
  `osL ≤ -c` for the field in those coordinates gives contraction in `‖e (x - y)‖`;
* `ContinuousSystem.IsInfinitesimallyContractingOn.isContractingOn` — the contraction bound:
  `IsInfinitesimallyContractingOn s u C c` gives `IsContractingOn s u C (fun x y => ‖x - y‖) c`;
* `ContinuousSystem.IsInfinitesimallyContractingOn.of_logNorm` — the Jacobian form:
  `μ(DF(t, x)) ≤ -c` on an open convex `C`, for almost every `t`;
* `ContinuousSystem.IsInfinitesimallyContractingOn.of_affine` — `F(t, x, u(t)) = A x + b(t)` with
  `μ(A) ≤ -c`;
* `ContinuousSystem.IsInfinitesimallyContractingOn.eqOn` — forward uniqueness: in an
  infinitesimally contracting system, trajectories in `C` from the same point agree;
  `ContinuousSystem.IsInfinitesimallyContractingOn.hasUniqueSolutions` — on the whole space, the
  system has unique solutions.

The distance bound for a time-varying rate `b(t)` is a statement about curves,
`norm_sub_le_exp_integral_of_oneSidedLipschitz` (`Contraction/Norms/OneSidedLipschitz.lean`).

## Well-posedness and the Main Equivalence Theorem

For a field continuous in `(t, x)` whose one-sided Lipschitz constant in `x` is bounded by a
continuous `b(t)`:

* `ContinuousSystem.exists_isTrajectoryOn_Icc` — local existence (Peano);
* `ContinuousSystem.IsTrajectoryOn.norm_sub_le_exp_integral` — two trajectories satisfy
  `‖x(t) - y(t)‖ ≤ exp (∫_{t₀}^t b) ‖x(t₀) - y(t₀)‖`;
  `ContinuousSystem.IsTrajectoryOn.eqOn_of_oneSidedLipschitz_le` — so they are forward unique;
* `ContinuousSystem.IsTrajectoryOn.norm_sub_le_integral_exp_integral` — the displacement bound
  `‖x(t) - x₀‖ ≤ ∫_{t₀}^t exp (∫_τ^t b) ‖F(τ, x₀, u(τ))‖ dτ`;
* `ContinuousSystem.exists_isTrajectoryOn_Ici_of_oneSidedLipschitz_le`,
  `ContinuousSystem.IsTrajectoryOn.eqOn_Ici_of_oneSidedLipschitz_le` — a unique solution on
  `[t₀, ∞)` from every initial state.

The Main Equivalence Theorem:

* `DiscreteSystem.isContractingOn_iff_dist_succ_le` — contracting with factor `b` on a
  forward invariant `C` if and only if the one-step bound `d(x(k + 1), y(k + 1)) ≤ b d(x(k), y(k))`
  holds along trajectories from `C`;
* `ContinuousSystem.IsTrajectoryOn.diniDerivRight_norm_sub_le` — `osL ≤ b` on `C` gives
  `D⁺‖x(t) - y(t)‖ ≤ b ‖x(t) - y(t)‖` along trajectories in `C`, for any `C`;
  `ContinuousSystem.oneSidedLipschitz_le_iff_diniDerivRight_norm_sub_le` — on an open `C` the two
  are equivalent;
* `RegularPairing.oneSidedLipschitz_eq_ofNorm_oneSidedLipschitz` — for a field continuous on an
  open set of a finite-dimensional space, `osL` is the same for every regular pairing.

## Contraction in a norm of `ℝⁿ`

Contraction of a system on `n → ℝ` in a norm `N : VectorNorm ℝ (n → ℝ)` (for instance a weighted
ℓᵖ norm), certified by the Jacobian matrix.  The norm enters as the distance of
`ContinuousSystem.IsContractingOn`, so the system keeps its state space; the proofs change
coordinates with `ContinuousSystem.IsContractingOn.of_oneSidedLipschitz_conj`:

* `ContinuousSystem.IsContractingOn.of_logNorm` — if the log norm in `N` of the Jacobian matrix
  `J(t, x)` is at most `-c` on an open convex `C`, for almost every `t`, the system is contracting
  with rate `c` in `N (x - y)`;
* `ContinuousSystem.exists_isContractingOn_of_isHurwitz` — an affine system `ẋ = A x + b(t)` with
  `A` Hurwitz is contracting, with a positive rate, in `weightedEuclidean hP` for some `P ≻ 0`;
* `ContinuousSystem.isForwardCompleteOn_univ_of_vectorNorm_oneSidedLipschitz_le`,
  `ContinuousSystem.IsTrajectoryOn.eqOn_Ici_of_vectorNorm_oneSidedLipschitz_le` — forward
  completeness and uniqueness on `[t₀, ∞)` under `osL ≤ b(t)` in `N`.
-/

@[expose] public section

open Set Real
open scoped LogNorm

namespace ContinuousSystem

variable {E U Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : ContinuousSystem E U Y} {u : ℝ → U} {C : Set E} {c : ℝ}

/-- **The contraction bound in a change of coordinates**: for `e : E ≃L[ℝ] F`, if the vector field
in the coordinates `z = e x`, `z ↦ e (F(t, e⁻¹ z, u(t)))`, has `osL ≤ -c` on `e '' C` for almost
every `t`, the system is contracting with rate `c` on `C` in the distance `‖e (x - y)‖`. -/
@[blueprint "thm:continuousSystem-isContractingOn-of-oneSidedLipschitz-conj"
  (title := "Contraction bound in a change of coordinates")
  (statement := /-- Let $e : E \to F$ be an invertible bounded linear map.  If
    $\operatorname{osL}\bigl(z \mapsto e\, F(t, e^{-1} z, u(t))\bigr) \le -c$ on $e(C)$
    (\cref{def:oneSidedLipschitz}) for almost every $t$, the system is contracting with rate $c$
    on $C$ (\cref{def:continuousSystem-isContractingOn}) in the distance $\|e(x - y)\|$. -/)
  (proof := /-- A trajectory $x$ on $[t_0, t_1]$ (\cref{def:continuousSystem-isTrajectoryOn}) is
    absolutely continuous
    (\cref{lem:continuousSystem-isTrajectoryOn-absolutelyContinuousOnInterval}) with derivative
    $F(t, x(t), u(t))$ at almost every $t$
    (\cref{lem:continuousSystem-isTrajectoryOn-ae-hasDerivAt}), so $e \circ x$ is absolutely
    continuous with derivative $e\, F(t, e^{-1}(e\, x(t)), u(t))$ at almost every $t$; apply
    \cref{thm:norm-sub-le-exp-integral-of-oneSidedLipschitz} with $b = -c$ to $e \circ x$ and
    $e \circ y$. -/)]
theorem IsContractingOn.of_oneSidedLipschitz_conj [CompleteSpace E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F)
    (hF : ∀ᵐ t, osL (fun z => e (s.vectorField u t (e.symm z))) on (e '' C) ≤ ((-c : ℝ) : EReal)) :
    s.IsContractingOn u C (fun x y => ‖e (x - y)‖) c := by
  intro t₀ t₁ h01 x y hx hy hxC hyC t ht
  -- in the coordinates `e`, a trajectory is absolutely continuous and follows the conjugate field
  -- almost everywhere
  have hconj {z : ℝ → E} (hz : s.IsTrajectoryOn u z (Icc t₀ t₁)) :
      AbsolutelyContinuousOnInterval (e ∘ z) t₀ t₁ ∧
        ∀ᵐ r, r ∈ Ioo t₀ t₁ → HasDerivAt (e ∘ z) (e (s.vectorField u r (e.symm (e (z r))))) r := by
    refine ⟨(e : E →L[ℝ] F).lipschitzWith.comp_absolutelyContinuousOnInterval
      (hz.absolutelyContinuousOnInterval (uIcc_of_le h01.le).subset), ?_⟩
    filter_upwards [hz.ae_hasDerivAt] with r hr hr'
    rw [e.symm_apply_apply]
    exact e.hasFDerivAt.comp_hasDerivAt r (hr (by rwa [interior_Icc]))
  -- the distance between `e ∘ x` and `e ∘ y` with the constant rate `b = -c`
  have hb := norm_sub_le_exp_integral_of_oneSidedLipschitz
    (v := fun r z => e (s.vectorField u r (e.symm z))) (b := fun _ => -c) intervalIntegrable_const
    (hF.mono fun _ hr _ => hr) (hconj hx).1 (hconj hx).2 (hconj hy).1 (hconj hy).2
    (.of_forall fun r hr => mem_image_of_mem e (hxC r (Ioo_subset_Icc_self hr)))
    (.of_forall fun r hr => mem_image_of_mem e (hyC r (Ioo_subset_Icc_self hr))) t ht
  simp only [Function.comp_apply, ← map_sub, intervalIntegral.integral_const, smul_eq_mul] at hb
  rw [mul_comm (t - t₀)] at hb
  exact hb

/-- **The contraction bound**: a system infinitesimally contracting with rate `c` on `C` is
contracting with rate `c` on `C` in the norm, `‖x(t) - y(t)‖ ≤ e^{-c(t - t₀)} ‖x(t₀) - y(t₀)‖`. -/
@[blueprint "thm:continuousSystem-isInfinitesimallyContractingOn-isContractingOn"
  (title := "Contraction bound")
  (statement := /-- If the system is infinitesimally contracting with rate $c$ on $C$
    (\cref{def:continuousSystem-isInfinitesimallyContractingOn}), it is contracting with rate $c$
    on $C$ (\cref{def:continuousSystem-isContractingOn}) in the distance $d(x, y) = \|x - y\|$
    of the norm of the state space.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~1.0),
    Chapter 3. -/)
  (proof := /-- \cref{thm:continuousSystem-isContractingOn-of-oneSidedLipschitz-conj} with $e$ the
    identity. -/)]
theorem IsInfinitesimallyContractingOn.isContractingOn [CompleteSpace E]
    (h : s.IsInfinitesimallyContractingOn u C c) :
    s.IsContractingOn u C (fun x y => ‖x - y‖) c := by
  simpa using IsContractingOn.of_oneSidedLipschitz_conj (ContinuousLinearEquiv.refl ℝ E)
    (by
      simp only [ContinuousLinearEquiv.refl_apply, ContinuousLinearEquiv.coe_refl', image_id_eq,
        id_eq, ContinuousLinearEquiv.refl_symm]
      exact h)

/-- **The Jacobian form of the contraction bound**: on an open convex `C`, if for almost every `t`
the vector field has derivative `DF t x` with `μ(DF t x) ≤ -c` at every `x ∈ C`, the system is
infinitesimally contracting with rate `c` on `C`. -/
@[blueprint "thm:continuousSystem-isInfinitesimallyContractingOn-of-logNorm"
  (title := "Contraction from the log norm of the Jacobian")
  (statement := /-- Let $C$ be open and convex.  If, for almost every $t$, $x \mapsto F(t, x, u(t))$
    has derivative $DF(t, x)$ with $\mu(DF(t, x)) \le -c$ (\cref{def:logNorm}) at every $x \in C$,
    the system is infinitesimally contracting with rate $c$ on $C$
    (\cref{def:continuousSystem-isInfinitesimallyContractingOn}). -/)
  (proof := /-- The Jacobian test (\cref{thm:oneSidedLipschitz-eq-iSup-logNorm}) gives
    $\operatorname{osL}(F(t, \cdot, u(t))) \le -c$ on $C$ for almost every $t$. -/)]
theorem IsInfinitesimallyContractingOn.of_logNorm [Nontrivial E] {DF : ℝ → E → E →L[ℝ] E}
    (hCo : IsOpen C) (hCc : Convex ℝ C)
    (hF : ∀ᵐ t, ∀ x ∈ C, HasFDerivAt (s.vectorField u t) (DF t x) x)
    (hμ : ∀ᵐ t, ∀ x ∈ C, μ (DF t x) ≤ -c) :
    s.IsInfinitesimallyContractingOn u C c := by
  -- the Jacobian test turns the log-norm bound into the one-sided Lipschitz bound
  filter_upwards [hF, hμ] with t hFt hμt
  exact (oneSidedLipschitz_le_iff_logNorm_le hCo hCc hFt _).2 hμt

/-- **Affine systems**: if `F(t, x, u(t)) = A x + b(t)` with `μ(A) ≤ -c`, the system is
infinitesimally contracting with rate `c` on the whole space. -/
@[blueprint "thm:continuousSystem-isInfinitesimallyContractingOn-of-affine"
  (title := "Contracting affine systems")
  (statement := /-- If the vector field is affine, $F(t, x, u(t)) = A x + b(t)$ for a bounded
    operator $A$, and $\mu(A) \le -c$ (\cref{def:logNorm}), the system is infinitesimally
    contracting with rate $c$ on the whole space
    (\cref{def:continuousSystem-isInfinitesimallyContractingOn}). -/)
  (proof := /-- $\operatorname{osL}(x \mapsto A x + b(t)) = \mu(A)$
    (\cref{thm:oneSidedLipschitz-affine}). -/)]
theorem IsInfinitesimallyContractingOn.of_affine [Nontrivial E] (A : E →L[ℝ] E) (b : ℝ → E)
    (hF : ∀ t x, s.vectorField u t x = A x + b t) (hA : μ A ≤ -c) :
    s.IsInfinitesimallyContractingOn u univ c :=
  -- `osL(x ↦ A x + b(t)) = μ(A)`
  Filter.Eventually.of_forall fun t => by
    rw [show s.vectorField u t = fun x => A x + b t from funext (hF t), oneSidedLipschitz_affine]
    exact EReal.coe_le_coe_iff.2 hA

/-- **Forward uniqueness**: in a system infinitesimally contracting on `C`, two trajectories
in `C` that start at the same point agree. -/
@[blueprint "thm:continuousSystem-isInfinitesimallyContractingOn-eqOn"
  (title := "Forward uniqueness for contracting systems")
  (statement := /-- If the system is infinitesimally contracting on $C$
    (\cref{def:continuousSystem-isInfinitesimallyContractingOn}), with any rate, and $x, y$ are
    trajectories (\cref{def:continuousSystem-isTrajectoryOn}) on $[t_0, t_1]$ with values in $C$
    and $x(t_0) = y(t_0)$, then $x = y$ on $[t_0, t_1]$. -/)
  (proof := /-- The contraction bound
    (\cref{thm:continuousSystem-isInfinitesimallyContractingOn-isContractingOn}) bounds
    $\|x(t) - y(t)\|$ by a multiple of $\|x(t_0) - y(t_0)\| = 0$. -/)]
theorem IsInfinitesimallyContractingOn.eqOn [CompleteSpace E]
    (h : s.IsInfinitesimallyContractingOn u C c)
    {x y : ℝ → E} {t₀ t₁ : ℝ}
    (hx : s.IsTrajectoryOn u x (Icc t₀ t₁)) (hy : s.IsTrajectoryOn u y (Icc t₀ t₁))
    (hxC : ∀ t ∈ Icc t₀ t₁, x t ∈ C) (hyC : ∀ t ∈ Icc t₀ t₁, y t ∈ C) (h₀ : x t₀ = y t₀) :
    EqOn x y (Icc t₀ t₁) := by
  intro t ht
  rcases lt_or_ge t₀ t₁ with h01 | h10
  · -- the contraction bound, from `‖x t₀ - y t₀‖ = 0`
    have hb := h.isContractingOn t₀ t₁ h01 x y hx hy hxC hyC t ht
    beta_reduce at hb
    rw [h₀, sub_self, norm_zero, mul_zero] at hb
    exact sub_eq_zero.1 (norm_le_zero_iff.1 hb)
  · -- a window with `t₁ ≤ t₀` contains only `t₀`
    rw [le_antisymm (ht.2.trans h10) ht.1]
    exact h₀

/-- **Contracting systems have unique solutions in the contracting set**: a system
infinitesimally contracting on `C`, with any rate, has unique solutions in `C`. -/
@[blueprint "thm:continuousSystem-isInfinitesimallyContractingOn-hasUniqueSolutionsOn"
  (title := "Contracting systems have unique solutions in the contracting set")
  (statement := /-- If the system is infinitesimally contracting on $C$
    (\cref{def:continuousSystem-isInfinitesimallyContractingOn}), with any rate, it has unique
    solutions in $C$ (\cref{def:continuousSystem-hasUniqueSolutionsOn}). -/)
  (proof := /-- Two trajectories in $C$ that agree at the initial time agree on the segment
    (\cref{thm:continuousSystem-isInfinitesimallyContractingOn-eqOn}). -/)]
theorem IsInfinitesimallyContractingOn.hasUniqueSolutionsOn [CompleteSpace E]
    (h : s.IsInfinitesimallyContractingOn u C c) : s.HasUniqueSolutionsOn u C := by
  exact fun _ _ _ _ hx hy hxC hyC h₀ => h.eqOn hx hy hxC hyC h₀

/-- **Contracting systems have unique solutions**: a system infinitesimally contracting on the whole
space, with any rate, has unique solutions. -/
@[blueprint "thm:continuousSystem-isInfinitesimallyContractingOn-hasUniqueSolutions"
  (title := "Contracting systems have unique solutions")
  (statement := /-- If the system is infinitesimally contracting on the whole state space
    (\cref{def:continuousSystem-isInfinitesimallyContractingOn}), with any rate, it has unique
    solutions (\cref{def:continuousSystem-hasUniqueSolutions}). -/)
  (proof := /-- Apply
    \cref{thm:continuousSystem-isInfinitesimallyContractingOn-hasUniqueSolutionsOn} with $C$ the
    whole space. -/)]
theorem IsInfinitesimallyContractingOn.hasUniqueSolutions [CompleteSpace E]
    (h : s.IsInfinitesimallyContractingOn u univ c) : s.HasUniqueSolutions u :=
  h.hasUniqueSolutionsOn

end ContinuousSystem

/-! ### Contraction in a norm of `ℝⁿ` -/

namespace ContinuousSystem

open Matrix
open VectorNorm (weightedEuclidean)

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
  refine IsContractingOn.of_oneSidedLipschitz_conj (WithVectorNorm.continuousLinearEquiv N) ?_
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
    (\cref{def:vectorNorm-weightedEuclidean}). -/)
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
    (J := fun _ _ => A) (.of_forall fun t x _ => ?_) (.of_forall fun _ _ _ => (neg_neg _).ge)
  rw [show s.vectorField u t = fun x => A *ᵥ x + b t from funext (hF t)]
  exact A.toCLM.hasFDerivAt.add_const (b t)

end ContinuousSystem

/-! ### Existence, forward uniqueness and completeness under a one-sided Lipschitz bound

The field `(t, x) ↦ F(t, x, u(t))` is continuous on `[0, ∞) × E` where existence is concerned, and
its one-sided Lipschitz constant in the state, `osL (s.vectorField u t)`, is bounded by a
continuous function of time `b(t)`. -/

namespace ContinuousSystem

variable {E U Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {s : ContinuousSystem E U Y} {u : ℝ → U}

/-- Where the field is continuous on `[0, ∞) × C`, a trajectory on `[t₀, t₁]`, `t₀ ≥ 0`, with values
in `C` is a classical solution: the field is continuous along it. -/
private lemma IsTrajectoryOn.isIntegralCurveOn_of_mapsTo {C : Set E} {z : ℝ → E} {t₀ t₁ : ℝ}
    (hF : ContinuousOn (Function.uncurry (s.vectorField u)) (Ici 0 ×ˢ C))
    (ht₀ : 0 ≤ t₀)
    (hz : s.IsTrajectoryOn u z (Icc t₀ t₁))
    (hzC : MapsTo z (Icc t₀ t₁) C) :
    IsIntegralCurveOn z (s.vectorField u) (Icc t₀ t₁) :=
  hz.isIntegralCurveOn ordConnected_Icc (hF.comp (continuousOn_id.prodMk
    (hz.continuousOn ordConnected_Icc)) fun _ hr => ⟨ht₀.trans hr.1, hzC hr⟩)

/-- Local existence inside an open set: on a finite-dimensional `E`, where the field is continuous
on `[0, ∞) × C`, `C` open, from every `z₀ ∈ C` at `t₀ ≥ 0` there is a trajectory on some
`[t₀, t₀ + δ]`, `δ > 0`, with values in `C`. -/
private lemma exists_isTrajectoryOn_Icc_mapsTo [FiniteDimensional ℝ E] {C : Set E}
    (hC : IsOpen C)
    (hF : ContinuousOn (Function.uncurry (s.vectorField u)) (Ici 0 ×ˢ C))
    {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀)
    {z₀ : E}
    (hz₀ : z₀ ∈ C) :
    ∃ δ > 0, ∃ z : ℝ → E,
      s.IsTrajectoryOn u z (Icc t₀ (t₀ + δ)) ∧ z t₀ = z₀ ∧ MapsTo z (Icc t₀ (t₀ + δ)) C := by
  -- the field is continuous, hence bounded by some `M`, on a cylinder
  -- `[t₀, t₀ + r] × B̄(z₀, r) ⊆ [0, ∞) × C`
  obtain ⟨r, hr, hrC⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hC.mem_nhds hz₀)
  have hcyl : Icc t₀ (t₀ + r) ×ˢ Metric.closedBall z₀ r ⊆ Ici 0 ×ˢ C :=
    prod_mono (fun t ht => ht₀.trans ht.1) hrC
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_closedBall z₀ r)).exists_bound_of_continuousOn
    (hF.mono hcyl)
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans
    (hM (t₀, z₀) ⟨left_mem_Icc.2 (by linarith), Metric.mem_closedBall_self hr.le⟩)
  -- Peano's theorem on the cylinder: a classical solution on `[t₀, t₀ + T]`
  obtain ⟨z, hz₀', hz⟩ := exists_isIntegralCurveOn_Icc_of_norm_le (f := s.vectorField u) hr
    (hF.mono hcyl) fun t ht w hw => hM (t, w) ⟨ht, hw⟩
  set T := min r (r / (M + 1))
  have hT : 0 < T := lt_min hr (div_pos hr (by linarith))
  -- by continuity it stays in `C` on some `[t₀, t₂]`, `t₀ < t₂ ≤ t₀ + T`
  have hzC : z ⁻¹' C ∩ Icc t₀ (t₀ + T) ∈ nhdsWithin t₀ (Ici t₀) := by
    rw [← nhdsWithin_Icc_eq_nhdsGE (by linarith : t₀ < t₀ + T)]
    exact Filter.inter_mem
      ((hz.continuousOn t₀ (left_mem_Icc.2 (by linarith))).preimage_mem_nhdsWithin
        (hz₀' ▸ hC.mem_nhds hz₀)) self_mem_nhdsWithin
  obtain ⟨t₂, ht₂, ht₂C⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hzC
  refine ⟨t₂ - t₀, sub_pos.2 ht₂, z, ?_⟩
  rw [add_sub_cancel]
  -- the field is continuous along it there, so it is a trajectory
  have hsub : Icc t₀ t₂ ⊆ Icc t₀ (t₀ + T) := fun t ht => (ht₂C ht).2
  have hmaps : MapsTo z (Icc t₀ t₂) C := fun t ht => (ht₂C ht).1
  exact ⟨(isTrajectoryOn_iff_isIntegralCurveOn ordConnected_Icc (hF.comp
    (continuousOn_id.prodMk (hz.continuousOn.mono hsub)) fun t ht => ⟨ht₀.trans ht.1, hmaps ht⟩)).2
    (hz.mono hsub), hz₀', hmaps⟩

/-- **Local existence of solutions**: on a finite-dimensional `E`, if `(t, x) ↦ F(t, x, u(t))` is
continuous on `[0, ∞) × E`, through every `(t₀, x₀)` with `t₀ ≥ 0` there is a trajectory on some
`[t₀, t₀ + T]`, `T > 0`, with `x(t₀) = x₀`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 4.10(i). -/
@[blueprint "ctds:thm:osL-well-posedness:i"
  (title := "Local existence of solutions")
  (statement := /-- Let $E$ be finite-dimensional and $(t, x) \mapsto F(t, x, u(t))$ continuous
    on $[0, \infty) \times E$.  For every $t_0 \ge 0$ and $x_0 \in E$ there are $T > 0$ and a
    trajectory $x$ on $[t_0, t_0 + T]$ (\cref{def:continuousSystem-isTrajectoryOn}) with
    $x(t_0) = x_0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~4.10(i). -/)
  (proof := /-- This is Peano's existence theorem.  The field is continuous on a compact
    cylinder $[t_0, t_0 + r] \times \bar B(x_0, r)$, $r > 0$, hence bounded there by some $M$, and
    \cref{thm:exists-isIntegralCurveOn-Icc-of-norm-le} gives a classical solution on
    $[t_0, t_0 + T]$ with $T = \min(r, r/(M+1)) > 0$ and $x(t_0) = x_0$.  The field is
    continuous along it, so it is a trajectory
    (\cref{thm:continuousSystem-isTrajectoryOn-iff-isIntegralCurveOn}). -/)]
theorem exists_isTrajectoryOn_Icc [FiniteDimensional ℝ E]
    (hF : ContinuousOn (Function.uncurry (s.vectorField u)) (Ici 0 ×ˢ univ))
    {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀)
    (x₀ : E) :
    ∃ T > 0, ∃ x : ℝ → E, s.IsTrajectoryOn u x (Icc t₀ (t₀ + T)) ∧ x t₀ = x₀ := by
  -- Peano's theorem on a cylinder around `(t₀, x₀)`, with `C` the whole space
  obtain ⟨T, hT, x, hx, hx₀, -⟩ := exists_isTrajectoryOn_Icc_mapsTo isOpen_univ hF ht₀ (mem_univ x₀)
  exact ⟨T, hT, x, hx, hx₀⟩

/-- **The distance between two trajectories under a one-sided Lipschitz bound**: if, for a
regular pairing, `osL (F(r, ·, u(r))) ≤ b(r)` at every `r ∈ [t₀, t]`, with `b` continuous on
`[t₀, t]`, two trajectories on `[t₀, t]` satisfy `‖x(t) - y(t)‖ ≤ exp (∫_{t₀}^t b) ‖x(t₀) - y(t₀)‖`.
No continuity of the field is used.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 4.10(ii). -/
@[blueprint "ctds:thm:osL-well-posedness:ii"
  (title := "Distance between trajectories under a one-sided Lipschitz bound")
  (statement := /-- Let $\pair{\cdot}{\cdot}$ be a regular pairing (\cref{def:regularPairing}),
    $t_0 \le t$, and $b : [t_0, t] \to \mathbb{R}$ continuous with
    $\operatorname{osL}(F(r, \cdot, u(r))) \le b(r)$ (\cref{ctds:eq:osLip}) for every
    $r \in [t_0, t]$.  If $x, y$ are trajectories on $[t_0, t]$
    (\cref{def:continuousSystem-isTrajectoryOn}), then
    \[ \|x(t) - y(t)\| \le \exp\Bigl( \int_{t_0}^{t} b(r) \, dr \Bigr) \|x(t_0) - y(t_0)\|. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~4.10(ii). -/)
  (proof := /-- The difference $\delta = x - y$ is absolutely continuous
    (\cref{lem:continuousSystem-isTrajectoryOn-absolutelyContinuousOnInterval}) with derivative
    $F(r, x(r), u(r)) - F(r, y(r), u(r))$ at almost every $r$
    (\cref{lem:continuousSystem-isTrajectoryOn-ae-hasDerivAt}), whose pairing with $\delta(r)$ is
    at most $b(r) \|\delta(r)\|^2$ by the one-sided Lipschitz bound
    (\cref{thm:regularPairing-oneSidedLipschitz-le-iff}).
    \cref{thm:norm-le-exp-integral-of-pairing-le} gives the bound; $b$ is integrable on
    $[t_0, t]$ since it is continuous there. -/)]
theorem IsTrajectoryOn.norm_sub_le_exp_integral {p : RegularPairing E} {b : ℝ → ℝ} {t₀ t : ℝ}
    (hb : ContinuousOn b (Icc t₀ t))
    (hosL : ∀ r ∈ Icc t₀ t, p.oneSidedLipschitz univ (s.vectorField u r) ≤ b r)
    {x y : ℝ → E}
    (ht : t₀ ≤ t)
    (hx : s.IsTrajectoryOn u x (Icc t₀ t))
    (hy : s.IsTrajectoryOn u y (Icc t₀ t)) :
    ‖x t - y t‖ ≤ Real.exp (∫ r in t₀..t, b r) * ‖x t₀ - y t₀‖ := by
  have hI : uIcc t₀ t ⊆ Icc t₀ t := (uIcc_of_le ht).subset
  -- `x - y` is absolutely continuous, with derivative `F(r, x(r)) - F(r, y(r))` almost everywhere,
  -- whose pairing with `x(r) - y(r)` the one-sided Lipschitz bound controls
  refine p.norm_le_exp_integral_of_pairing_le (x := fun r => x r - y r)
    (w := fun r => s.vectorField u r (x r) - s.vectorField u r (y r))
    (hb.intervalIntegrable_of_Icc ht)
    ((hx.absolutelyContinuousOnInterval hI).sub (hy.absolutelyContinuousOnInterval hI)) ?_
    (.of_forall fun r hr => (p.oneSidedLipschitz_le_iff (b r)).1
      (hosL r (Ioo_subset_Icc_self hr)) _ (mem_univ _) _ (mem_univ _))
    t (right_mem_Icc.2 ht)
  filter_upwards [hx.ae_hasDerivAt, hy.ae_hasDerivAt] with r hxr hyr hr
  rw [interior_Icc] at hxr hyr
  exact (hxr hr).sub (hyr hr)

/-- **Forward uniqueness under a one-sided Lipschitz bound**: if, for a regular pairing,
`osL (F(r, ·, u(r))) ≤ b(r)` at every `r ∈ [t₀, t₁]`, with `b` continuous on `[t₀, t₁]`, two
trajectories on `[t₀, t₁]` that agree at `t₀` agree on `[t₀, t₁]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 4.10(ii). -/
@[blueprint "ctds:thm:osL-well-posedness:ii:unique"
  (title := "Forward uniqueness under a one-sided Lipschitz bound")
  (statement := /-- Let $\pair{\cdot}{\cdot}$ be a regular pairing (\cref{def:regularPairing})
    and $b : [t_0, t_1] \to \mathbb{R}$ continuous with
    $\operatorname{osL}(F(r, \cdot, u(r))) \le b(r)$ (\cref{ctds:eq:osLip}) for every
    $r \in [t_0, t_1]$.  If $x, y$ are trajectories on $[t_0, t_1]$
    (\cref{def:continuousSystem-isTrajectoryOn}) and $x(t_0) = y(t_0)$, then $x = y$ on
    $[t_0, t_1]$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~4.10(ii). -/)
  (proof := /-- At $t \in [t_0, t_1]$, \cref{ctds:thm:osL-well-posedness:ii} on $[t_0, t]$
    bounds $\|x(t) - y(t)\|$ by a multiple of $\|x(t_0) - y(t_0)\| = 0$. -/)]
theorem IsTrajectoryOn.eqOn_of_oneSidedLipschitz_le {p : RegularPairing E} {b : ℝ → ℝ}
    {t₀ t₁ : ℝ}
    (hb : ContinuousOn b (Icc t₀ t₁))
    (hosL : ∀ r ∈ Icc t₀ t₁, p.oneSidedLipschitz univ (s.vectorField u r) ≤ b r)
    {x y : ℝ → E}
    (hx : s.IsTrajectoryOn u x (Icc t₀ t₁))
    (hy : s.IsTrajectoryOn u y (Icc t₀ t₁))
    (h₀ : x t₀ = y t₀) :
    EqOn x y (Icc t₀ t₁) := by
  intro t ht
  have hsub : Icc t₀ t ⊆ Icc t₀ t₁ := Icc_subset_Icc_right ht.2
  -- the distance at `t` is at most a multiple of `‖x t₀ - y t₀‖ = 0`
  have h := IsTrajectoryOn.norm_sub_le_exp_integral (hb.mono hsub) (fun r hr => hosL r (hsub hr))
    ht.1 (hx.mono hsub) (hy.mono hsub)
  rw [h₀, sub_self, norm_zero, mul_zero] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

/-- **The displacement bound**: if `osL (F(t, ·, u(t))) ≤ b(t)` for `t ≥ 0`, with `b` continuous,
and the field is continuous on `[0, ∞) × E`, a trajectory on `[t₀, t]` from `x₀`, `t₀ ≥ 0`,
satisfies `‖x(t) - x₀‖ ≤ ∫_{t₀}^t exp (∫_τ^t b) ‖F(τ, x₀, u(τ))‖ dτ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 4.10(iii). -/
@[blueprint "ctds:thm:osL-well-posedness:iii:displacement"
  (title := "Displacement bound under a one-sided Lipschitz bound")
  (statement := /-- Let $(t, x) \mapsto F(t, x, u(t))$ be continuous on $[0, \infty) \times E$
    and $b : [0, \infty) \to \mathbb{R}$ continuous with
    $\operatorname{osL}(F(t, \cdot, u(t))) \le b(t)$ (\cref{def:oneSidedLipschitz}) for every
    $t \ge 0$.  If $0 \le t_0 \le t$ and $x$ is a trajectory on $[t_0, t]$
    (\cref{def:continuousSystem-isTrajectoryOn}) with $x(t_0) = x_0$, then
    \[ \|x(t) - x_0\| \le \int_{t_0}^{t} \exp\Bigl( \int_{\tau}^{t} b(r) \, dr \Bigr)
      \|F(\tau, x_0, u(\tau))\| \, d\tau. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~4.10(iii). -/)
  (proof := /-- Replace $b$ and $r \mapsto \|F(r, x_0, u(r))\|$ by their continuous extensions
    from $[t_0, t]$ to $\mathbb{R}$, which change no integral over $[t_0, t]$.  The field is
    continuous along $x$, so $x$ is a classical solution
    (\cref{thm:continuousSystem-isTrajectoryOn-iff-isIntegralCurveOn}) and locally Lipschitz
    (\cref{lem:continuousSystem-isTrajectoryOn-locallyLipschitzOn}) on $[t_0, t]$, and so is
    $m(r) = \|x(r) - x_0\|$.  At every $r \in [t_0, t)$, by
    the upper pairing along a curve (\cref{ctds:eq:upper-pairing-curve}), writing
    $F(r, x(r)) = (F(r, x(r)) - F(r, x_0)) + F(r, x_0)$, subadditivity of the pairing of the
    norm, the one-sided Lipschitz bound (\cref{thm:oneSidedLipschitz-le-iff}) and
    Cauchy--Schwarz,
    \[ m(r)\, D^{+} m(r) = \pair{F(r, x(r))}{x(r) - x_0}
      \le b(r)\, m(r)^2 + \|F(r, x_0)\|\, m(r). \]
    The Promotion Lemma (\cref{ctds:lemma:promotion:ii}) gives
    $D^{+} m(r) \le b(r)\, m(r) + \|F(r, x_0)\|$ on $[t_0, t)$, and the Gr\"onwall--Bellman
    Comparison Lemma (\cref{ctds:ex:comparison-lemma:i}) with $m(t_0) = 0$ gives the bound on
    $[t_0, t)$.  Both sides are continuous on $[t_0, t]$, so the bound holds at $t$. -/)]
theorem IsTrajectoryOn.norm_sub_le_integral_exp_integral
    (hF : ContinuousOn (Function.uncurry (s.vectorField u)) (Ici 0 ×ˢ univ))
    {b : ℝ → ℝ}
    (hb : ContinuousOn b (Ici 0))
    (hosL : ∀ t ≥ 0, osL (s.vectorField u t) ≤ b t)
    {t₀ t : ℝ} {x : ℝ → E} {x₀ : E}
    (ht₀ : 0 ≤ t₀)
    (ht : t₀ ≤ t)
    (hx : s.IsTrajectoryOn u x (Icc t₀ t))
    (hx₀ : x t₀ = x₀) :
    ‖x t - x₀‖ ≤ ∫ τ in t₀..t, Real.exp (∫ r in τ..t, b r) * ‖s.vectorField u τ x₀‖ := by
  rcases ht.eq_or_lt with rfl | htt
  · simp [hx₀]
  have hsub : Icc t₀ t ⊆ Ici 0 := fun r hr => ht₀.trans hr.1
  -- continuous extensions of `b` and of `‖F(·, x₀, u(·))‖` from `[t₀, t]` to `ℝ`
  set a := IccExtend ht ((Icc t₀ t).domRestrict b)
  set c := IccExtend ht ((Icc t₀ t).domRestrict fun r => ‖s.vectorField u r x₀‖)
  have ha {r : ℝ} (hr : r ∈ Icc t₀ t) : a r = b r := IccExtend_of_mem ht _ hr
  have hc {r : ℝ} (hr : r ∈ Icc t₀ t) : c r = ‖s.vectorField u r x₀‖ := IccExtend_of_mem ht _ hr
  have ha_cont : Continuous a := (hb.mono hsub).domRestrict.Icc_extend'
  have hc_cont : Continuous c := (hF.comp (continuousOn_id.prodMk continuousOn_const)
    fun r hr => ⟨hsub hr, mem_univ _⟩).norm.domRestrict.Icc_extend'
  -- the field is continuous along `x`, so `x` is a classical solution on `[t₀, t]`
  have hxc := hx.isIntegralCurveOn_of_mapsTo hF ht₀ (mapsTo_univ _ _)
  -- `x` is locally Lipschitz on `[t₀, t]`, the field being continuous along it; so is `‖x - x₀‖`
  have hlip : LocallyLipschitzOn (Ico t₀ t) fun r => ‖x r - x₀‖ :=
    (((hx.locallyLipschitzOn ordConnected_Icc
      (hF.comp (continuousOn_id.prodMk (hx.continuousOn ordConnected_Icc))
        fun r hr => ⟨hsub hr, mem_univ _⟩)).sub
      (LocallyLipschitz.const x₀).locallyLipschitzOn).mono Ico_subset_Icc_self).norm
  -- at every `r ∈ [t₀, t)`, `‖x - x₀‖ D⁺‖x - x₀‖ = ⟦F(r, x(r)); x(r) - x₀⟧`, and
  -- `F(r, x(r)) = (F(r, x(r)) - F(r, x₀)) + F(r, x₀)`: subadditivity of the pairing, the
  -- one-sided Lipschitz bound and Cauchy–Schwarz bound it by `b ‖x - x₀‖² + ‖F(r, x₀)‖ ‖x - x₀‖`;
  -- the Promotion Lemma gives `D⁺‖x - x₀‖ ≤ b ‖x - x₀‖ + ‖F(r, x₀)‖`
  have hD := hlip.diniDerivRight_le_of_ae_mul_diniDerivRight_le (a := a) (b := c)
    (fun _ _ => norm_nonneg _) ha_cont.continuousOn hc_cont.continuousOn
    (fun r hr => (hc (Ico_subset_Icc_self hr)).symm ▸ norm_nonneg _) (.of_forall fun r hr => by
      refine (RegularPairing.norm_mul_diniDerivRight_norm_eq
        (((hasDerivWithinAt_Ici_of_isIntegralCurveOn hxc r hr).sub_const x₀).mono
          Ioi_subset_Ici_self)).trans_le (EReal.coe_le_coe_iff.2 ?_)
      rw [ha (Ico_subset_Icc_self hr), hc (Ico_subset_Icc_self hr)]
      have hadd := (RegularPairing.ofNorm E).add_left_le
        (s.vectorField u r (x r) - s.vectorField u r x₀) (s.vectorField u r x₀) (x r - x₀)
      rw [sub_add_cancel] at hadd
      exact hadd.trans (add_le_add ((oneSidedLipschitz_le_iff (b r)).1
        (hosL r (hsub (Ico_subset_Icc_self hr))) _ (mem_univ _) _ (mem_univ _))
        ((RegularPairing.ofNorm E).le_norm_mul_norm _ _)))
  -- the Grönwall–Bellman Comparison Lemma, with `‖x(t₀) - x₀‖ = 0`, bounds `‖x - x₀‖` on `[t₀, t)`
  have hcmp := gronwall_bellman_comparison ha_cont.continuousOn hc_cont.continuousOn
    hlip.continuousOn hD
  simp only [hx₀, sub_self, norm_zero, mul_zero, zero_add] at hcmp
  -- at `t`, by continuity: `∫_τ^r a = ∫_{t₀}^r a - ∫_{t₀}^τ a` is continuous in `(r, τ)`
  have hint : ∀ p q, IntervalIntegrable a MeasureTheory.volume p q := fun p q =>
    ha_cont.intervalIntegrable p q
  have hA := intervalIntegral.continuous_primitive hint t₀
  have hG : Continuous fun r => ∫ τ in t₀..r, Real.exp (∫ σ in τ..r, a σ) * c τ := by
    refine ((intervalIntegral.continuous_parametric_primitive_of_continuous
      (f := fun r τ => Real.exp ((∫ σ in t₀..r, a σ) - ∫ σ in t₀..τ, a σ) * c τ)
      ((Real.continuous_exp.comp ((hA.comp continuous_fst).sub (hA.comp continuous_snd))).mul
        (hc_cont.comp continuous_snd))).comp (continuous_id.prodMk continuous_id)).congr
      fun r => intervalIntegral.integral_congr fun τ _ => ?_
    simp only [id_eq, intervalIntegral.integral_interval_sub_left (hint t₀ r) (hint t₀ τ)]
  have hend := ContinuousWithinAt.closure_le (s := Ico t₀ t)
    (by rw [closure_Ico htt.ne]; exact right_mem_Icc.2 ht)
    ((((hx.continuousOn ordConnected_Icc).sub continuousOn_const).norm t
      (right_mem_Icc.2 ht)).mono Ico_subset_Icc_self) hG.continuousWithinAt hcmp
  -- the extensions change no integral over `[t₀, t]`
  refine hend.trans_eq (intervalIntegral.integral_congr fun τ hτ => ?_)
  rw [uIcc_of_le ht] at hτ
  have hab : ∫ σ in τ..t, a σ = ∫ σ in τ..t, b σ := intervalIntegral.integral_congr
    fun σ hσ => ha (Icc_subset_Icc_left hτ.1 (uIcc_of_le hτ.2 ▸ hσ))
  simp only [hab, hc hτ]

/-- **Existence of solutions for all forward time**: on a finite-dimensional `E`, if the field is
continuous on `[0, ∞) × E` and `osL (F(t, ·, u(t))) ≤ b(t)` for `t ≥ 0`, with `b` continuous,
from every `(t₀, x₀)` with `t₀ ≥ 0` there is a trajectory on `[t₀, ∞)` with `x(t₀) = x₀`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 4.10(iii). -/
@[blueprint "ctds:thm:osL-well-posedness:iii:exists"
  (title := "Forward completeness under a one-sided Lipschitz bound")
  (statement := /-- Let $E$ be finite-dimensional, $(t, x) \mapsto F(t, x, u(t))$ continuous on
    $[0, \infty) \times E$ and $b : [0, \infty) \to \mathbb{R}$ continuous with
    $\operatorname{osL}(F(t, \cdot, u(t))) \le b(t)$ (\cref{def:oneSidedLipschitz}) for every
    $t \ge 0$.  For every $t_0 \ge 0$ and $x_0 \in E$ there is a trajectory $x$ on
    $[t_0, \infty)$ (\cref{def:continuousSystem-isTrajectoryOn}) with $x(t_0) = x_0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~4.10(iii). -/)
  (proof := /-- The constant $x_0$ is a trajectory on $[t_0, t_0]$; it extends to $[t_0, \infty)$
    by \cref{thm:continuousSystem-isForwardCompleteOn-of-forall-mapsTo-isCompact}, whose a priori
    bound is the displacement bound \cref{ctds:thm:osL-well-posedness:iii:displacement}: up to a
    horizon $T'$, with $T = \max(T', t_0)$ and $M_b$, $M_F$ bounds of $|b|$ and of
    $\|F(\cdot, x_0, u(\cdot))\|$ on the compact $[t_0, T]$, the integrand of the displacement
    bound is at most $e^{M_b (T - t_0)} M_F$, so every trajectory from $x_0$ at $t_0$ stays in
    the closed ball around $x_0$ of radius $(T - t_0) \, e^{M_b (T - t_0)} M_F$, which is compact
    since $E$ is finite-dimensional. -/)]
theorem exists_isTrajectoryOn_Ici_of_oneSidedLipschitz_le [FiniteDimensional ℝ E]
    (hF : ContinuousOn (Function.uncurry (s.vectorField u)) (Ici 0 ×ˢ univ))
    {b : ℝ → ℝ}
    (hb : ContinuousOn b (Ici 0))
    (hosL : ∀ t ≥ 0, osL (s.vectorField u t) ≤ b t)
    {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀)
    (x₀ : E) :
    ∃ x : ℝ → E, s.IsTrajectoryOn u x (Ici t₀) ∧ x t₀ = x₀ := by
  -- the a priori bound: up to a horizon `T`, every trajectory from `x₀` at `t₀` stays in a closed
  -- ball around `x₀`, by the displacement bound with `|b| ≤ M_b` and `‖F(·, x₀)‖ ≤ M_F`
  have hbound : ∀ z₀ ∈ ({x₀} : Set E), ∀ T, ∃ K, IsCompact K ∧ ∀ t₁ ≤ T, ∀ x : ℝ → E,
      s.IsTrajectoryOn u x (Icc t₀ t₁) → x t₀ = z₀ → MapsTo x (Icc t₀ t₁) K := by
    rintro z₀ hz₀ T
    rw [mem_singleton_iff] at hz₀
    subst z₀
    set T' := max T t₀
    have hsub : Icc t₀ T' ⊆ Ici 0 := fun r hr => ht₀.trans hr.1
    have ht₀T' : t₀ ∈ Icc t₀ T' := left_mem_Icc.2 (le_max_right _ _)
    obtain ⟨Mb, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn (hb.mono hsub)
    obtain ⟨MF, hMF⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hF.comp (continuousOn_id.prodMk continuousOn_const) fun r hr => ⟨hsub hr, mem_univ _⟩ :
        ContinuousOn (fun r => s.vectorField u r x₀) (Icc t₀ T'))
    have hMb₀ : 0 ≤ Mb := (norm_nonneg _).trans (hMb t₀ ht₀T')
    have hMF₀ : 0 ≤ MF := (norm_nonneg _).trans (hMF t₀ ht₀T')
    -- for `t₀ ≤ τ ≤ t ≤ T'`, the exponent of the displacement bound is at most `Mb (T' - t₀)`
    have hexp {τ t : ℝ} (hτ : t₀ ≤ τ) (hτt : τ ≤ t) (htT' : t ≤ T') :
        ∫ σ in τ..t, b σ ≤ Mb * (T' - t₀) :=
      calc ∫ σ in τ..t, b σ
          ≤ Mb * |t - τ| := (Real.le_norm_self _).trans
            (intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ => by
              rw [uIoc_of_le hτt] at hσ
              exact hMb σ ⟨hτ.trans hσ.1.le, hσ.2.trans htT'⟩)
        _ ≤ Mb * (T' - t₀) := by
            rw [abs_of_nonneg (sub_nonneg.2 hτt)]
            exact mul_le_mul_of_nonneg_left (by linarith) hMb₀
    refine ⟨Metric.closedBall x₀ ((T' - t₀) * (Real.exp (Mb * (T' - t₀)) * MF)),
      isCompact_closedBall _ _, fun t₁ ht₁ x hx hx₀ t ht => ?_⟩
    have htT' : t ≤ T' := ht.2.trans (ht₁.trans (le_max_left _ _))
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖x t - x₀‖
        ≤ ∫ τ in t₀..t, Real.exp (∫ r in τ..t, b r) * ‖s.vectorField u τ x₀‖ :=
          IsTrajectoryOn.norm_sub_le_integral_exp_integral hF hb hosL ht₀ ht.1
            (hx.mono (Icc_subset_Icc_right ht.2)) hx₀
      -- the integrand is at most `exp (Mb (T' - t₀)) MF`
      _ ≤ Real.exp (Mb * (T' - t₀)) * MF * |t - t₀| := (Real.le_norm_self _).trans
          (intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ => by
            rw [uIoc_of_le ht.1] at hτ
            rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_norm]
            exact mul_le_mul (Real.exp_le_exp.2 (hexp hτ.1.le hτ.2 htT'))
              (hMF τ ⟨hτ.1.le, hτ.2.trans htT'⟩) (norm_nonneg _) (Real.exp_pos _).le)
      _ ≤ (T' - t₀) * (Real.exp (Mb * (T' - t₀)) * MF) := by
          rw [abs_of_nonneg (sub_nonneg.2 ht.1), mul_comm]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  -- the system is forward complete from `x₀` at `t₀`, so a trajectory from `x₀` exists on `[t₀, ∞)`
  exact (isForwardCompleteOn_of_forall_mapsTo_isCompact
    (hF.mono (prod_mono (Ici_subset_Ici.2 ht₀) subset_rfl)) hbound).exists_isTrajectoryOn rfl

/-- **Uniqueness of solutions for all forward time**: if `osL (F(t, ·, u(t))) ≤ b(t)` for `t ≥ 0`,
with `b` continuous, two trajectories on `[t₀, ∞)`, `t₀ ≥ 0`, that agree at `t₀` agree on
`[t₀, ∞)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 4.10(iii). -/
@[blueprint "ctds:thm:osL-well-posedness:iii:unique"
  (title := "Forward uniqueness for all time under a one-sided Lipschitz bound")
  (statement := /-- Let $b : [0, \infty) \to \mathbb{R}$ be continuous with
    $\operatorname{osL}(F(t, \cdot, u(t))) \le b(t)$ (\cref{def:oneSidedLipschitz}) for every
    $t \ge 0$.  If $t_0 \ge 0$ and $x, y$ are trajectories on $[t_0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}) with $x(t_0) = y(t_0)$, then $x = y$ on
    $[t_0, \infty)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~4.10(iii). -/)
  (proof := /-- At $t \ge t_0$, apply \cref{ctds:thm:osL-well-posedness:ii:unique} on
    $[t_0, t]$, with the pairing of the norm (\cref{def:regularPairing-ofNorm}). -/)]
theorem IsTrajectoryOn.eqOn_Ici_of_oneSidedLipschitz_le {b : ℝ → ℝ}
    (hb : ContinuousOn b (Ici 0))
    (hosL : ∀ t ≥ 0, osL (s.vectorField u t) ≤ b t)
    {t₀ : ℝ} {x y : ℝ → E}
    (ht₀ : 0 ≤ t₀)
    (hx : s.IsTrajectoryOn u x (Ici t₀))
    (hy : s.IsTrajectoryOn u y (Ici t₀))
    (h₀ : x t₀ = y t₀) :
    EqOn x y (Ici t₀) := by
  intro t ht
  -- forward uniqueness on `[t₀, t]`, for the pairing of the norm
  exact IsTrajectoryOn.eqOn_of_oneSidedLipschitz_le (p := RegularPairing.ofNorm E)
    (hb.mono fun r hr => ht₀.trans hr.1) (fun r hr => hosL r (ht₀.trans hr.1))
    (hx.mono Icc_subset_Ici_self) (hy.mono Icc_subset_Ici_self) h₀ ⟨ht, le_rfl⟩

/-- Uniqueness on `ℝⁿ` for all forward time under a one-sided Lipschitz bound in a norm: if the
one-sided Lipschitz constant of the field of a system on `ℝⁿ` in the norm `N` satisfies
`osL (F(t, ·, u(t))) ≤ b(t)` for `t ≥ 0`, with `b` continuous, two trajectories on `[t₀, ∞)`,
`t₀ ≥ 0`, that agree at `t₀` agree on `[t₀, ∞)`. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-eqOn-Ici-of-vectorNorm-oneSidedLipschitz-le"
  (title := "Uniqueness for all forward time under a one-sided Lipschitz bound in a norm")
  (latexEnv := "lemma")
  (statement := /-- Let $N$ be a norm on $\mathbb{R}^n$ (\cref{def:vectorNorm}) and
    $b : [0, \infty) \to \mathbb{R}$ continuous with
    $\operatorname{osL}(F(t, \cdot, u(t))) \le b(t)$ in $N$
    (\cref{def:vectorNorm-oneSidedLipschitz}) for every $t \ge 0$.  If $t_0 \ge 0$ and $x, y$
    are trajectories on $[t_0, \infty)$ (\cref{def:continuousSystem-isTrajectoryOn}) with
    $x(t_0) = y(t_0)$, then $x = y$ on $[t_0, \infty)$. -/)
  (proof := /-- Read the system on $\mathbb{R}^n$ carrying $N$ (\cref{def:withVectorNorm}).
    The two trajectories are trajectories there
    (\cref{thm:continuousSystem-isTrajectoryOn-iff-vectorNorm}), and the bound is the one-sided
    Lipschitz bound of the norm (\cref{lem:vectorNorm-oneSidedLipschitz-univ}).  Forward
    uniqueness there (\cref{ctds:thm:osL-well-posedness:iii:unique}) gives $x = y$. -/)]
theorem IsTrajectoryOn.eqOn_Ici_of_vectorNorm_oneSidedLipschitz_le
    {U Y n : Type*} [Fintype n] {N : VectorNorm ℝ (n → ℝ)} {s : ContinuousSystem (n → ℝ) U Y}
    {u : ℝ → U} {b : ℝ → ℝ}
    (hb : ContinuousOn b (Ici 0))
    (hosL : ∀ t ≥ 0, N.oneSidedLipschitz univ (s.vectorField u t) ≤ b t)
    {t₀ : ℝ} {x y : ℝ → n → ℝ}
    (ht₀ : 0 ≤ t₀)
    (hx : s.IsTrajectoryOn u x (Ici t₀))
    (hy : s.IsTrajectoryOn u y (Ici t₀))
    (h₀ : x t₀ = y t₀) :
    EqOn x y (Ici t₀) := by
  -- the system read on `ℝⁿ` carrying `N`, whose trajectories are those of `s`
  let sN : ContinuousSystem (WithVectorNorm N) U Y :=
    ⟨fun t x v ↦ WithVectorNorm.of N (s.F t x.vec v), fun t x v ↦ s.h t x.vec v⟩
  have hsN : ∀ t x v, (sN.F t x v).vec = s.F t x.vec v := fun _ _ _ => rfl
  have hxN : sN.IsTrajectoryOn u (fun t ↦ WithVectorNorm.of N (x t)) (Ici t₀) :=
    (ContinuousSystem.isTrajectoryOn_iff_vectorNorm hsN).2 hx
  have hyN : sN.IsTrajectoryOn u (fun t ↦ WithVectorNorm.of N (y t)) (Ici t₀) :=
    (ContinuousSystem.isTrajectoryOn_iff_vectorNorm hsN).2 hy
  -- `osL` on `ℝⁿ` carrying `N` is, by definition, `osL` in `N`
  have hosLN : ∀ t ≥ 0, oneSidedLipschitz univ (sN.vectorField u t) ≤ b t := fun t ht => by
    have h := hosL t ht
    rw [VectorNorm.oneSidedLipschitz_univ] at h
    exact h
  intro t ht
  exact congrArg WithVectorNorm.vec
    (ContinuousSystem.IsTrajectoryOn.eqOn_Ici_of_oneSidedLipschitz_le hb hosLN ht₀ hxN hyN
      (congrArg (WithVectorNorm.of N) h₀) ht)

/-- **Forward completeness under a one-sided Lipschitz bound**: on a finite-dimensional `E`, if the
field is continuous on `[0, ∞) × E` and `osL (F(t, ·, u(t))) ≤ b(t)` for `t ≥ 0`, with `b`
continuous, the system is forward complete from every state at every initial time `t₀ ≥ 0`. -/
@[blueprint "lem:continuousSystem-isForwardCompleteOn-univ-of-oneSidedLipschitz-le"
  (title := "Forward completeness from every state under a one-sided Lipschitz bound")
  (latexEnv := "lemma")
  (statement := /-- Let $E$ be finite-dimensional, $(t, x) \mapsto F(t, x, u(t))$ continuous on
    $[0, \infty) \times E$ and $b : [0, \infty) \to \mathbb{R}$ continuous with
    $\operatorname{osL}(F(t, \cdot, u(t))) \le b(t)$ (\cref{def:oneSidedLipschitz}) for every
    $t \ge 0$.  For every $t_0 \ge 0$ the system is forward complete from $E$ at time $t_0$
    under $u$ (\cref{def:continuousSystem-isForwardCompleteOn}). -/)
  (proof := /-- Let $x$ be a trajectory on $[t_0, t_1]$.  There is a trajectory $y$ on
    $[t_0, \infty)$ with $y(t_0) = x(t_0)$ (\cref{ctds:thm:osL-well-posedness:iii:exists}), and
    it agrees with $x$ on $[t_0, t_1]$ (\cref{ctds:thm:osL-well-posedness:ii:unique}). -/)]
theorem isForwardCompleteOn_univ_of_oneSidedLipschitz_le [FiniteDimensional ℝ E]
    (hF : ContinuousOn (Function.uncurry (s.vectorField u)) (Ici 0 ×ˢ univ))
    {b : ℝ → ℝ}
    (hb : ContinuousOn b (Ici 0))
    (hosL : ∀ t ≥ 0, osL (s.vectorField u t) ≤ b t)
    {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) :
    s.IsForwardCompleteOn u t₀ univ := by
  intro t₁ x _ hx _
  -- the solution on `[t₀, ∞)` from `x(t₀)`, which agrees with `x` on `[t₀, t₁]`
  obtain ⟨y, hy, hy₀⟩ := exists_isTrajectoryOn_Ici_of_oneSidedLipschitz_le hF hb hosL ht₀ (x t₀)
  exact ⟨y, hy, IsTrajectoryOn.eqOn_of_oneSidedLipschitz_le (p := RegularPairing.ofNorm E)
    (hb.mono fun r hr => ht₀.trans hr.1) (fun r hr => hosL r (ht₀.trans hr.1))
    (hy.mono Icc_subset_Ici_self) hx hy₀⟩

/-- Forward completeness on `ℝⁿ` under a one-sided Lipschitz bound in a norm: if the field of a
system on `ℝⁿ` is continuous on `[0, ∞) × ℝⁿ` and its one-sided Lipschitz constant in the norm
`N` satisfies `osL (F(t, ·, u(t))) ≤ b(t)` for `t ≥ 0`, with `b` continuous, the system is forward
complete from every state at every initial time `t₀ ≥ 0`. -/
@[blueprint "lem:continuousSystem-isForwardCompleteOn-univ-of-vectorNorm-oneSidedLipschitz-le"
  (title := "Forward completeness under a one-sided Lipschitz bound in a norm")
  (latexEnv := "lemma")
  (statement := /-- Let $N$ be a norm on $\mathbb{R}^n$ (\cref{def:vectorNorm}),
    $(t, x) \mapsto F(t, x, u(t))$ continuous on $[0, \infty) \times \mathbb{R}^n$ and
    $b : [0, \infty) \to \mathbb{R}$ continuous with
    $\operatorname{osL}(F(t, \cdot, u(t))) \le b(t)$ in $N$
    (\cref{def:vectorNorm-oneSidedLipschitz}) for every $t \ge 0$.  For every $t_0 \ge 0$ the
    system is forward complete from $\mathbb{R}^n$ at time $t_0$ under $u$
    (\cref{def:continuousSystem-isForwardCompleteOn}). -/)
  (proof := /-- Read the system on $\mathbb{R}^n$ carrying $N$ (\cref{def:withVectorNorm}).
    There the field is continuous and the bound is the one-sided Lipschitz bound of the norm
    (\cref{lem:vectorNorm-oneSidedLipschitz-univ}), so the system there is forward complete
    (\cref{lem:continuousSystem-isForwardCompleteOn-univ-of-oneSidedLipschitz-le}).  Forward
    completeness transfers to coordinates
    (\cref{thm:continuousSystem-isForwardCompleteOn-iff-vectorNorm}). -/)]
theorem isForwardCompleteOn_univ_of_vectorNorm_oneSidedLipschitz_le
    {U Y n : Type*} [Fintype n] {N : VectorNorm ℝ (n → ℝ)} {s : ContinuousSystem (n → ℝ) U Y}
    {u : ℝ → U}
    (hF : ContinuousOn (Function.uncurry (s.vectorField u)) (Ici 0 ×ˢ univ))
    {b : ℝ → ℝ}
    (hb : ContinuousOn b (Ici 0))
    (hosL : ∀ t ≥ 0, N.oneSidedLipschitz univ (s.vectorField u t) ≤ b t)
    {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) :
    s.IsForwardCompleteOn u t₀ univ := by
  -- the system read on `ℝⁿ` carrying `N`
  let e := WithVectorNorm.continuousLinearEquiv N
  let sN : ContinuousSystem (WithVectorNorm N) U Y :=
    ⟨fun t x v ↦ WithVectorNorm.of N (s.F t x.vec v), fun t x v ↦ s.h t x.vec v⟩
  have hsN : ∀ t x v, (sN.F t x v).vec = s.F t x.vec v := fun _ _ _ => rfl
  have himage : WithVectorNorm.of N '' (univ : Set (n → ℝ)) = univ :=
    image_univ_of_surjective fun x => ⟨x.vec, rfl⟩
  rw [← ContinuousSystem.isForwardCompleteOn_iff_vectorNorm hsN, himage]
  refine ContinuousSystem.isForwardCompleteOn_univ_of_oneSidedLipschitz_le ?_ hb
    (fun t ht => ?_) ht₀
  · -- in coordinates the field is `e ∘ F ∘ (id × e⁻¹)`
    have hc : Continuous fun p : ℝ × WithVectorNorm N ↦ (p.1, (e.symm p.2 : n → ℝ)) :=
      continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)
    exact e.continuous.comp_continuousOn
      (hF.comp hc.continuousOn fun p hp => ⟨hp.1, mem_univ _⟩)
  · -- `osL` on `ℝⁿ` carrying `N` is, by definition, `osL` in `N`
    have h := hosL t ht
    rw [VectorNorm.oneSidedLipschitz_univ] at h
    exact h

end ContinuousSystem

/-! ### The Main Equivalence Theorem

A Lipschitz bound on the maps `F(k, ·, u(k))` of a discrete-time system is a one-step bound on the
distance between its trajectories; a one-sided Lipschitz bound on the vector field of a
continuous-time system is a bound on the upper right Dini derivative of the distance between its
trajectories.  `IsInfinitesimallyContractingOn.isContractingOn` is the integrated form of the
continuous-time bound. -/

namespace DiscreteSystem

open scoped NNReal Lipschitz

variable {E U Y : Type*} [MetricSpace E] {s : DiscreteSystem E U Y} {u : ℕ → U}

/-- **The Main Equivalence Theorem, discrete time**: if every map `F(k, ·, u(k))` maps `C` into
itself, the system is contracting with factor `b` on `C`, every `F(k, ·, u(k))` `b`-Lipschitz on
`C`, if and only if any two trajectories from `C` satisfy
`d(x(k + 1), y(k + 1)) ≤ b d(x(k), y(k))` at every later time.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 4.13. -/
@[blueprint "ctds:thm:main-equivalence:i-ii"
  (title := "Main Equivalence Theorem, discrete time")
  (statement := /-- Let $C$ be a set of states with $F(k, C, u(k)) \subseteq C$ for every
    $k \in \mathbb{N}$, and $b \ge 0$.  The following are equivalent:
    \begin{enumerate}
    \item[(i)] the system is contracting with factor $b$ on $C$
      (\cref{ctds:def:discrete-contractivity}): $\operatorname{Lip}(F(k, \cdot, u(k))) \le b$ on
      $C$ for every $k$;
    \item[(ii)] for every $k_0$ and all trajectories $x, y$ on $[k_0, \infty)$
      (\cref{def:discreteSystem-isTrajectoryOn}) with $x(k_0), y(k_0) \in C$,
      \[ d\bigl(x(k + 1), y(k + 1)\bigr) \le b \, d\bigl(x(k), y(k)\bigr)
        \qquad \text{for all } k \ge k_0. \]
    \end{enumerate}

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~4.13. -/)
  (proof := /-- (i) $\Rightarrow$ (ii): the trajectories stay in $C$, since each map sends $C$
    into $C$ (induction on $k$), and $x(k + 1) = F(k, x(k), u(k))$, $y(k + 1) = F(k, y(k), u(k))$;
    apply the Lipschitz bound (\cref{lem:lipschitzConstant-le-iff}) at $x(k), y(k) \in C$.
    (ii) $\Rightarrow$ (i): for $x_0, y_0 \in C$ and $k$, the trajectories from $x_0$ and $y_0$ at
    time $k$ (\cref{lem:discreteSystem-exists-isTrajectoryOn}) give, at $k_0 = k$,
    $d(F(k, x_0, u(k)), F(k, y_0, u(k))) \le b \, d(x_0, y_0)$, which is the Lipschitz bound. -/)]
theorem isContractingOn_iff_dist_succ_le {C : Set E} {b : ℝ≥0}
    (hC : ∀ k, MapsTo (s.vectorField u k) C C) :
    s.IsContractingOn u C b ↔
      ∀ (k₀ : ℕ) (x y : ℕ → E), s.IsTrajectoryOn u x (Ici k₀) → s.IsTrajectoryOn u y (Ici k₀) →
        x k₀ ∈ C → y k₀ ∈ C → ∀ k ≥ k₀, dist (x (k + 1)) (y (k + 1)) ≤ b * dist (x k) (y k) := by
  refine ⟨fun h k₀ x y hx hy hx₀ hy₀ k hk => ?_, fun h k => ?_⟩
  · -- the trajectories stay in `C`, since each map sends `C` into `C`
    have hstay {z : ℕ → E} (hz : s.IsTrajectoryOn u z (Ici k₀)) (hz₀ : z k₀ ∈ C) :
        ∀ j ≥ k₀, z j ∈ C := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact hz₀
      | succ j hj ih => rw [hz j hj]; exact hC j ih
    rw [hx k hk, hy k hk]
    exact (lipschitzConstant_le_iff.1 (h k)).dist_le_mul _ (hstay hx hx₀ k hk) _
      (hstay hy hy₀ k hk)
  · -- the trajectories from `x₀` and `y₀` at time `k`, one step later
    refine lipschitzConstant_le_iff.2 (LipschitzOnWith.of_dist_le_mul fun x₀ hx₀ y₀ hy₀ => ?_)
    obtain ⟨x, hx, hxk⟩ := s.exists_isTrajectoryOn u k x₀
    obtain ⟨y, hy, hyk⟩ := s.exists_isTrajectoryOn u k y₀
    have hstep := h k x y hx hy (hxk ▸ hx₀) (hyk ▸ hy₀) k le_rfl
    rwa [hx k self_mem_Ici, hy k self_mem_Ici, hxk, hyk] at hstep

end DiscreteSystem

namespace ContinuousSystem

variable {E U Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {s : ContinuousSystem E U Y} {u : ℝ → U}

/-- **The Main Equivalence Theorem, continuous time, (iii) ⇒ (iv)**: if the field is continuous on
`[0, ∞) × C` and `osL (F(t, ·, u(t))) ≤ b` on `C` for every `t ≥ 0`, two trajectories on
`[t₀, t₁]`, `t₀ ≥ 0`, with values in `C` satisfy `D⁺‖x(t) - y(t)‖ ≤ b ‖x(t) - y(t)‖` at every
`t ∈ [t₀, t₁)`.  `C` is any set.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 4.13. -/
@[blueprint "ctds:thm:main-equivalence:iii-iv"
  (title := "Main Equivalence Theorem, continuous time: from the vector field to trajectories")
  (statement := /-- Let $C$ be a set of states, $(t, x) \mapsto F(t, x, u(t))$ continuous on
    $[0, \infty) \times C$, and $b \in \mathbb{R}$ with
    $\operatorname{osL}(F(t, \cdot, u(t))) \le b$ on $C$ (\cref{def:oneSidedLipschitz}) for every
    $t \ge 0$.  If $0 \le t_0$ and $x, y$ are trajectories on $[t_0, t_1]$
    (\cref{def:continuousSystem-isTrajectoryOn}) with values in $C$, then
    \[ D^{+} \|x(t) - y(t)\| \le b \, \|x(t) - y(t)\| \qquad \text{for all } t \in [t_0, t_1)
    \]
    (\cref{def:diniDerivRight}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~4.13. -/)
  (proof := /-- The field is continuous along $x$ and $y$, so both are classical solutions
    (\cref{thm:continuousSystem-isTrajectoryOn-iff-isIntegralCurveOn}) and locally Lipschitz
    (\cref{lem:continuousSystem-isTrajectoryOn-locallyLipschitzOn}) on $[t_0, t_1]$; so is
    $m = \|\delta\|$, where $\delta = x - y$ has right derivative
    $F(t, x(t), u(t)) - F(t, y(t), u(t))$ at every $t \in [t_0, t_1)$.  By the upper pairing
    along a curve (\cref{ctds:eq:upper-pairing-curve}) and the one-sided Lipschitz bound
    (\cref{thm:oneSidedLipschitz-le-iff}),
    $m(t) \, D^{+} m(t) = \pair{F(t, x(t)) - F(t, y(t))}{\delta(t)} \le b \, m(t)^2$ at every
    $t \in [t_0, t_1)$.  The Promotion Lemma (\cref{ctds:lemma:promotion:ii}), with the constant
    rate $b$ and no forcing, gives $D^{+} m(t) \le b \, m(t)$ there. -/)]
theorem IsTrajectoryOn.diniDerivRight_norm_sub_le {C : Set E} {b : ℝ}
    (hF : ContinuousOn (Function.uncurry (s.vectorField u)) (Ici 0 ×ˢ C))
    (hosL : ∀ t ≥ 0, osL (s.vectorField u t) on C ≤ b)
    {t₀ t₁ : ℝ} {x y : ℝ → E}
    (ht₀ : 0 ≤ t₀)
    (hx : s.IsTrajectoryOn u x (Icc t₀ t₁))
    (hy : s.IsTrajectoryOn u y (Icc t₀ t₁))
    (hxC : MapsTo x (Icc t₀ t₁) C)
    (hyC : MapsTo y (Icc t₀ t₁) C) :
    ∀ t ∈ Ico t₀ t₁, D⁺ (fun r => ‖x r - y r‖) t ≤ ((b * ‖x t - y t‖ : ℝ) : EReal) := by
  -- the field is continuous along `x` and `y`, so both are classical solutions on `[t₀, t₁]`
  have hxc := hx.isIntegralCurveOn_of_mapsTo hF ht₀ hxC
  have hyc := hy.isIntegralCurveOn_of_mapsTo hF ht₀ hyC
  -- `x` and `y` are locally Lipschitz on `[t₀, t₁]`, the field being continuous along them; so is
  -- `‖x - y‖`
  have hlip : LocallyLipschitzOn (Ico t₀ t₁) fun r => ‖x r - y r‖ := by
    have hloc {z : ℝ → E} (hz : s.IsTrajectoryOn u z (Icc t₀ t₁)) (hzC : MapsTo z (Icc t₀ t₁) C) :
        LocallyLipschitzOn (Icc t₀ t₁) z :=
      hz.locallyLipschitzOn ordConnected_Icc (hF.comp (continuousOn_id.prodMk
        (hz.continuousOn ordConnected_Icc)) fun _ hr => ⟨ht₀.trans hr.1, hzC hr⟩)
    exact (((hloc hx hxC).sub (hloc hy hyC)).mono Ico_subset_Icc_self).norm
  -- at every `r ∈ [t₀, t₁)`, `‖x - y‖ D⁺‖x - y‖ = ⟦F(r, x) - F(r, y); x - y⟧ ≤ b ‖x - y‖²`, and
  -- the Promotion Lemma gives the bound
  intro t ht
  refine (hlip.diniDerivRight_le_of_ae_mul_diniDerivRight_le (a := fun _ => b) (b := fun _ => 0)
    (fun _ _ => norm_nonneg _) continuousOn_const continuousOn_const (fun _ _ => le_rfl)
    (.of_forall fun r hr => ?_) t ht).trans_eq (by simp)
  refine (RegularPairing.norm_mul_diniDerivRight_norm_eq
    (((hasDerivWithinAt_Ici_of_isIntegralCurveOn hxc r hr).sub
      (hasDerivWithinAt_Ici_of_isIntegralCurveOn hyc r hr)).mono Ioi_subset_Ici_self)).trans_le
    (EReal.coe_le_coe_iff.2 ?_)
  simpa using (oneSidedLipschitz_le_iff b).1 (hosL r (ht₀.trans hr.1)) _
    (hxC (Ico_subset_Icc_self hr)) _ (hyC (Ico_subset_Icc_self hr))

/-- **The Main Equivalence Theorem, continuous time**: on a finite-dimensional `E` and an open `C`,
if the field is continuous on `[0, ∞) × C`, `osL (F(t, ·, u(t))) ≤ b` on `C` for every `t ≥ 0`
if and only if any two trajectories on `[t₀, t₁]`, `t₀ ≥ 0`, with values in `C` satisfy
`D⁺‖x(t) - y(t)‖ ≤ b ‖x(t) - y(t)‖` at every `t ∈ [t₀, t₁)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 4.13. -/
@[blueprint "ctds:thm:main-equivalence:iii-iff-iv"
  (title := "Main Equivalence Theorem, continuous time")
  (statement := /-- Let $E$ be finite-dimensional, $C \subseteq E$ open,
    $(t, x) \mapsto F(t, x, u(t))$ continuous on $[0, \infty) \times C$, and $b \in \mathbb{R}$.
    The following are equivalent:
    \begin{enumerate}
    \item[(iii)] $\operatorname{osL}(F(t, \cdot, u(t))) \le b$ on $C$
      (\cref{def:oneSidedLipschitz}) for every $t \ge 0$;
    \item[(iv)] for all $t_0 \ge 0$, $t_1 \in \mathbb{R}$ and all trajectories $x, y$ on
      $[t_0, t_1]$ (\cref{def:continuousSystem-isTrajectoryOn}) with values in $C$,
      \[ D^{+} \|x(t) - y(t)\| \le b \, \|x(t) - y(t)\| \qquad \text{for all } t \in [t_0, t_1)
      \]
      (\cref{def:diniDerivRight}).
    \end{enumerate}

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~4.13. -/)
  (proof := /-- (iii) $\Rightarrow$ (iv) is \cref{ctds:thm:main-equivalence:iii-iv}.
    (iv) $\Rightarrow$ (iii): let $t_0 \ge 0$ and $x_0, y_0 \in C$.  Since $C$ is open, the field
    is continuous on a cylinder $[t_0, t_0 + r] \times \bar B(x_0, r) \subseteq [0, \infty)
    \times C$, and \cref{thm:exists-isIntegralCurveOn-Icc-of-norm-le} gives a classical solution
    $x$ from $x_0$ at $t_0$; by continuity it stays in $C$ on some $[t_0, t_0 + h]$, and it is a
    trajectory there (\cref{thm:continuousSystem-isTrajectoryOn-iff-isIntegralCurveOn}).  The same
    from $y_0$ gives $y$.  Both have right derivatives at $t_0$, so by the upper pairing along a
    curve (\cref{ctds:eq:upper-pairing-curve}) at $t_0$,
    $\|x_0 - y_0\| \, D^{+}\|x - y\|(t_0) = \pair{F(t_0, x_0) - F(t_0, y_0)}{x_0 - y_0}$, which
    (iv) bounds by $b \|x_0 - y_0\|^2$.  So
    $\pair{F(t_0, x_0) - F(t_0, y_0)}{x_0 - y_0} \le b \|x_0 - y_0\|^2$ for all $x_0, y_0 \in C$,
    which is the one-sided Lipschitz bound (\cref{thm:oneSidedLipschitz-le-iff}). -/)]
theorem oneSidedLipschitz_le_iff_diniDerivRight_norm_sub_le [FiniteDimensional ℝ E] {C : Set E}
    {b : ℝ}
    (hC : IsOpen C)
    (hF : ContinuousOn (Function.uncurry (s.vectorField u)) (Ici 0 ×ˢ C)) :
    (∀ t ≥ 0, osL (s.vectorField u t) on C ≤ b) ↔
      ∀ t₀ ≥ 0, ∀ (t₁ : ℝ) (x y : ℝ → E), s.IsTrajectoryOn u x (Icc t₀ t₁) →
        s.IsTrajectoryOn u y (Icc t₀ t₁) → MapsTo x (Icc t₀ t₁) C → MapsTo y (Icc t₀ t₁) C →
          ∀ t ∈ Ico t₀ t₁, D⁺ (fun r => ‖x r - y r‖) t ≤ ((b * ‖x t - y t‖ : ℝ) : EReal) := by
  refine ⟨fun h t₀ ht₀ t₁ x y hx hy hxC hyC =>
    IsTrajectoryOn.diniDerivRight_norm_sub_le hF h ht₀ hx hy hxC hyC, fun h t₀ ht₀ => ?_⟩
  refine (oneSidedLipschitz_le_iff b).2 fun x₀ hx₀ y₀ hy₀ => ?_
  -- trajectories from `x₀` and from `y₀` at `t₀`, with values in `C`, on a common `[t₀, t₁]`
  obtain ⟨δx, hδx, x, hx, hx₀', hxC⟩ := exists_isTrajectoryOn_Icc_mapsTo hC hF ht₀ hx₀
  obtain ⟨δy, hδy, y, hy, hy₀', hyC⟩ := exists_isTrajectoryOn_Icc_mapsTo hC hF ht₀ hy₀
  set t₁ := t₀ + min δx δy
  have hsx : Icc t₀ t₁ ⊆ Icc t₀ (t₀ + δx) := Icc_subset_Icc_right (by simp [t₁])
  have hsy : Icc t₀ t₁ ⊆ Icc t₀ (t₀ + δy) := Icc_subset_Icc_right (by simp [t₁])
  have ht₀t₁ : t₀ ∈ Ico t₀ t₁ := left_mem_Ico.2 (by simp [t₁, hδx, hδy])
  -- the upper pairing along `x - y` at `t₀`, whose right derivative there is
  -- `F(t₀, x₀) - F(t₀, y₀)`, bounded by (iv)
  have heq := RegularPairing.norm_mul_diniDerivRight_norm_eq
    ((hasDerivWithinAt_Ici_of_isIntegralCurveOn (hx.isIntegralCurveOn_of_mapsTo hF ht₀ hxC) t₀
      (left_mem_Ico.2 (by linarith))).sub (hasDerivWithinAt_Ici_of_isIntegralCurveOn
      (hy.isIntegralCurveOn_of_mapsTo hF ht₀ hyC) t₀ (left_mem_Ico.2 (by linarith)))
      |>.mono Ioi_subset_Ici_self)
  have hD := h t₀ ht₀ t₁ x y (hx.mono hsx) (hy.mono hsy) (hxC.mono_left hsx) (hyC.mono_left hsy)
    t₀ ht₀t₁
  simp only [Pi.sub_apply] at heq
  rw [hx₀', hy₀'] at heq hD
  have hle := heq.symm.trans_le (mul_le_mul_of_nonneg_left hD (EReal.coe_nonneg.2 (norm_nonneg _)))
  rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at hle
  exact hle.trans_eq (by ring)

omit [CompleteSpace E] in
/-- **The one-sided Lipschitz constant of a continuous field does not depend on the pairing**: on
a finite-dimensional `E`, for `F` continuous on an open `C`, every regular pairing compatible with
the norm gives the one-sided Lipschitz constant of the norm's own pairing, `osL F on C`.  So a
bound `p.oneSidedLipschitz C F ≤ b` proved with any regular pairing `p` is a bound on
`osL F on C`. -/
@[blueprint "thm:regularPairing-oneSidedLipschitz-eq-ofNorm-oneSidedLipschitz"
  (title := "The one-sided Lipschitz constant of a continuous field does not depend on the pairing")
  (statement := /-- Let $E$ be finite-dimensional, $C \subseteq E$ open, $F : E \to E$ continuous
    on $C$, and $\pair{\cdot}{\cdot}_p$ a regular pairing (\cref{def:regularPairing}).  The
    one-sided Lipschitz constant of $F$ on $C$ for this pairing (\cref{ctds:eq:osLip}) equals the
    one-sided Lipschitz constant of $F$ on $C$ (\cref{def:oneSidedLipschitz}), taken for the
    pairing of the norm.  In particular, $\operatorname{osL}_p(F) \le b$ on $C$ implies
    $\operatorname{osL}(F) \le b$ on $C$. -/)
  (proof := /-- Every regular pairing lies below the pairing of the norm
    (\cref{thm:regularPairing-le-ofNorm}), so $\operatorname{osL}_p(F) \le \operatorname{osL}(F)$
    (\cref{thm:regularPairing-pairing-le-of-oneSidedLipschitz-le}).  For the reverse inequality
    it suffices to show $\operatorname{osL}(F) \le b$ for every real $b$ with
    $\operatorname{osL}_p(F) \le b$; the two sides then have the same real upper bounds.
    Consider $\dot x = F(x)$, whose field is continuous on $[0, \infty) \times C$.  Let $x, y$ be
    trajectories on $[t_0, t_1]$ with values in $C$, $t \in [t_0, t_1)$, and $\delta = x - y$.
    On $[t, t_1]$, $\delta$ is absolutely continuous
    (\cref{lem:continuousSystem-isTrajectoryOn-absolutelyContinuousOnInterval}) with derivative
    $F(x(r)) - F(y(r))$ at almost every $r$
    (\cref{lem:continuousSystem-isTrajectoryOn-ae-hasDerivAt}), and
    $\pair{F(x(r)) - F(y(r))}{\delta(r)}_p \le b \|\delta(r)\|^2$ because $x(r), y(r) \in C$
    (\cref{thm:regularPairing-oneSidedLipschitz-le-iff}).
    \cref{thm:norm-le-exp-integral-of-pairing-le}, for the pairing $p$, gives
    $\|\delta(r)\| \le e^{b (r - t)} \|\delta(t)\|$ on $[t, t_1]$.  The two sides agree at
    $r = t$, so $D^{+}\|\delta\|(t) \le b \|\delta(t)\|$ (\cref{lem:diniDerivRight-mono}).  This
    is (iv) of \cref{ctds:thm:main-equivalence:iii-iff-iv}, which gives
    $\operatorname{osL}(F) \le b$ on $C$. -/)]
theorem _root_.RegularPairing.oneSidedLipschitz_eq_ofNorm_oneSidedLipschitz
    [FiniteDimensional ℝ E] (p : RegularPairing E) {C : Set E} {F : E → E}
    (hC : IsOpen C)
    (hF : ContinuousOn F C) :
    p.oneSidedLipschitz C F = osL F on C := by
  have := FiniteDimensional.completeSpace ℝ E
  -- two values in `EReal` with the same real upper bounds are equal
  have hreal (X Y : EReal) (h : ∀ b : ℝ, Y ≤ b → X ≤ b) : X ≤ Y :=
    le_of_forall_gt_imp_ge_of_dense fun c hc => by
      obtain ⟨b, hYb, hbc⟩ := EReal.lt_iff_exists_real_btwn.1 hc
      exact (h b hYb.le).trans hbc.le
  -- `p` lies below the pairing of the norm
  refine le_antisymm (hreal _ _ fun b hb => (p.oneSidedLipschitz_le_iff b).2 fun x hx y hy =>
    p.pairing_le_of_oneSidedLipschitz_le hb hx hy) (hreal _ _ fun b hb => ?_)
  -- the trajectories of `ẋ = F(x)` with values in `C` satisfy `D⁺‖x - y‖ ≤ b ‖x - y‖`
  set s : ContinuousSystem E Unit Unit := timeInvariant (fun z _ => F z) fun _ _ => ()
  have hs : ContinuousOn (Function.uncurry (s.vectorField fun _ => ())) (Ici 0 ×ˢ C) :=
    hF.comp continuousOn_snd fun _ hz => hz.2
  refine (oneSidedLipschitz_le_iff_diniDerivRight_norm_sub_le hC hs).2 ?_ 0 le_rfl
  intro t₀ _ t₁ x y hx hy hxC hyC t ht
  have hsub : Icc t t₁ ⊆ Icc t₀ t₁ := Icc_subset_Icc_left ht.1
  -- on `[t, t₁]`, the pairing bound for `p` gives `‖x(r) - y(r)‖ ≤ e^{b (r - t)} ‖x(t) - y(t)‖`
  have hbound := p.norm_le_exp_integral_of_pairing_le (x := fun r => x r - y r)
    (w := fun r => F (x r) - F (y r)) (b := fun _ => b) intervalIntegrable_const
    ((hx.absolutelyContinuousOnInterval ((uIcc_of_le ht.2.le).trans_subset hsub)).sub
      (hy.absolutelyContinuousOnInterval ((uIcc_of_le ht.2.le).trans_subset hsub)))
    (by
      filter_upwards [hx.ae_hasDerivAt, hy.ae_hasDerivAt] with r hxr hyr hr
      have hr' : r ∈ interior (Icc t₀ t₁) := by
        rw [interior_Icc]
        exact ⟨ht.1.trans_lt hr.1, hr.2⟩
      exact (hxr hr').sub (hyr hr'))
    (.of_forall fun r hr => (p.oneSidedLipschitz_le_iff b).1 hb _
      (hxC (hsub (Ioo_subset_Icc_self hr))) _ (hyC (hsub (Ioo_subset_Icc_self hr))))
  -- so `D⁺‖x - y‖(t)` is at most the derivative `b ‖x(t) - y(t)‖` of the bound at `t`
  have hderiv : HasDerivAt (fun r => Real.exp (b * (r - t)) * ‖x t - y t‖)
      (b * ‖x t - y t‖) t := by
    simpa using ((((hasDerivAt_id t).sub_const t).const_mul b).exp.mul_const ‖x t - y t‖)
  calc D⁺ (fun r => ‖x r - y r‖) t
      ≤ D⁺ (fun r => Real.exp (b * (r - t)) * ‖x t - y t‖) t := by
        refine diniDerivRight_mono (by simp) ?_
        filter_upwards [Ioo_mem_nhdsGT ht.2] with r hr
        simpa [mul_comm] using hbound r (Ioo_subset_Icc_self hr)
    _ = ((b * ‖x t - y t‖ : ℝ) : EReal) :=
        diniDerivRight_of_hasDerivWithinAt hderiv.hasDerivWithinAt

end ContinuousSystem
