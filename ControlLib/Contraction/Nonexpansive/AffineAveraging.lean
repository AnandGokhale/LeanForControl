/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Contraction.Norms.Lp
public import ControlLib.MatrixAlgebra.Pseudoinverse
public import ControlLib.MatrixAlgebra.PowerLimit
public import ControlLib.Systems.Continuous
public import ControlLib.Systems.Discrete
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Architect

import ControlLib.Contraction.Norms.OneSidedLipschitz
import ControlLib.Contraction.Nonexpansive.Convergence

/-!
# Affine averaging and affine flow systems

Let `W ∈ ℝ^{n×n}` be row stochastic with `Wᵏ → 1 vᵀ`, `vᵀ 1 = 1`, and `L = I - W`.  The affine
averaging systems `ẋ = -L x + d` and `x(k+1) = W x(k) + d` are nonexpansive in `ℓ∞`; the affine
flow systems `ż = -Lᵀ z + b` and `z(k+1) = Wᵀ z(k) + b` are nonexpansive in `ℓ₁`.  The input
selects the branch of the dichotomy: if `vᵀ d ≠ 0` (resp. `1ᵀ b ≠ 0`) every trajectory is
unbounded; otherwise the equilibria form the line `L† d + span {1}` (resp. `(Lᵀ)† b + span {v}`),
with `L†` the Moore–Penrose pseudoinverse, and every trajectory converges to the point of that
line fixed by the conserved quantity `vᵀ x` (resp. the total mass `1ᵀ z`).

## Main results

* `Matrix.oneSidedLipschitz_affineAveraging_nonpos`,
  `Matrix.lipschitzConstant_affineAveraging_le_one` — the affine averaging systems are
  nonexpansive in `ℓ∞`;
* `Matrix.setOf_affineAveraging_eq_zero_eq_empty`, `Matrix.fixedPoints_affineAveraging_eq_empty`,
  `ContinuousSystem.IsTrajectoryOn.not_isBounded_affineAveraging`,
  `DiscreteSystem.IsTrajectory.not_isBounded_affineAveraging` — if `vᵀ d ≠ 0`, no equilibrium, no
  fixed point, unbounded trajectories;
* `Matrix.setOf_affineAveraging_eq_zero`, `Matrix.fixedPoints_affineAveraging`,
  `ContinuousSystem.IsTrajectoryOn.tendsto_affineAveraging`,
  `DiscreteSystem.IsTrajectory.tendsto_affineAveraging` — if `vᵀ d = 0`, the equilibria and fixed
  points are `L† d + span {1}`, and trajectories converge;
* the same for the affine flow systems in `ℓ₁` (`…_affineFlow…`).
-/

@[expose] public section

open Set Filter Topology VectorNorm
open scoped Pointwise ENNReal

/-! ## Affine averaging systems -/

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {W : Matrix n n ℝ} {v d : n → ℝ}

/-- For a row-stochastic `W`, every row of `-(I - W)` has diagonal entry plus the absolute values
of its off-diagonal entries equal to `0`. -/
private lemma diag_add_sum_abs_neg_one_sub (hW : W ∈ rowStochastic ℝ n) (i : n) :
    (-(1 - W)) i i + ∑ j ∈ Finset.univ.erase i, |(-(1 - W)) i j| = 0 := by
  obtain ⟨hpos, hsum⟩ := mem_rowStochastic_iff_sum.1 hW
  have hoff : ∀ j ∈ Finset.univ.erase i, |(-(1 - W)) i j| = W i j := fun j hj => by
    rw [neg_sub, Matrix.sub_apply, one_apply_ne (Finset.ne_of_mem_erase hj).symm, sub_zero,
      abs_of_nonneg (hpos i j)]
  rw [Finset.sum_congr rfl hoff, neg_sub, Matrix.sub_apply, one_apply_eq, sub_add_eq_add_sub,
    Finset.add_sum_erase _ _ (Finset.mem_univ i), hsum i, sub_self]

/-- The one-sided Lipschitz constant of an affine map `x ↦ A x + d` of `ℝⁿ`, in a norm `N`, is
at most the log norm of `A` in `N`. -/
private lemma oneSidedLipschitz_mulVec_add_le (N : VectorNorm ℝ (n → ℝ)) (A : Matrix n n ℝ)
    (d : n → ℝ) :
    N.oneSidedLipschitz univ (fun x => A *ᵥ x + d) ≤ N.logNorm A := by
  rcases isEmpty_or_nonempty n with hn | hn
  · -- on `ℝ⁰` there are no two distinct points
    exact oneSidedLipschitz_le_of_forall fun x _ y _ hxy =>
      absurd (WithVectorNorm.ext (Subsingleton.elim _ _)) hxy
  -- `osL(x ↦ A x + d) = μ(A)` on `ℝⁿ` carrying `N`
  refine le_of_eq ?_
  rw [VectorNorm.oneSidedLipschitz, image_univ_of_surjective (WithVectorNorm.equiv N).surjective,
    VectorNorm.logNorm, ← oneSidedLipschitz_affine]
  rfl

/-- The minimal Lipschitz constant of an affine map `x ↦ A x + d` of `ℝⁿ`, in a norm `N`, is the
induced norm of `A` in `N`. -/
private lemma lipschitzConstant_mulVec_add (N : VectorNorm ℝ (n → ℝ)) (A : Matrix n n ℝ)
    (d : n → ℝ) :
    N.lipschitzConstant univ (fun x => A *ᵥ x + d) = ENNReal.ofReal (N.opNorm A) := by
  rw [VectorNorm.lipschitzConstant, image_univ_of_surjective (WithVectorNorm.equiv N).surjective,
    VectorNorm.opNorm, ← lipschitzConstant_affine]
  rfl

/-- **The continuous-time affine averaging system is infinitesimally nonexpansive in `ℓ∞`**: for
a row-stochastic `W` and `L = I - W`, the field `x ↦ -L x + d` has `osL∞ ≤ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 6.29 (i). -/
@[blueprint "ctds:lemma:affine-averaging:i:continuous"
  (title := "The continuous-time affine averaging system is nonexpansive")
  (statement := /-- Let $W \in \mathbb{R}^{n \times n}$ be row stochastic, $L = I_n - W$ and
    $d \in \mathbb{R}^n$.  The vector field $\mathsf{F}_{-L,d}(x) = -Lx + d$ is infinitesimally
    nonexpansive with respect to $\|\cdot\|_\infty$:
    $\operatorname{osL}_\infty(\mathsf{F}_{-L,d}) \le 0$ on $\mathbb{R}^n$
    (\cref{def:vectorNorm-oneSidedLipschitz}, \cref{def:vectorNorm-lpNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~6.29~(i). -/)
  (proof := /-- The one-sided Lipschitz constant of an affine map is the log norm of its linear
    part (\cref{thm:oneSidedLipschitz-affine}), here $\mu_\infty(-L) = \mu_\infty(W - I_n)$.  By
    \cref{thm:logNorm-linfty}, $\mu_\infty(W - I_n) = \max_i \bigl(w_{ii} - 1 + \sum_{j \ne i}
    |w_{ij}|\bigr) = \max_i \bigl(\sum_j w_{ij} - 1\bigr) = 0$, since $W$ is nonnegative with
    unit row sums: $-L$ is Metzler with zero row sums. -/)]
theorem oneSidedLipschitz_affineAveraging_nonpos
    (hW : W ∈ rowStochastic ℝ n)
    (d : n → ℝ) :
    (lpNorm ℝ ∞).oneSidedLipschitz univ (fun x => -((1 - W) *ᵥ x) + d) ≤ 0 := by
  -- `osL∞(x ↦ -L x + d) ≤ μ∞(-L)`, the log norm of the linear part
  simp_rw [← neg_mulVec]
  refine (oneSidedLipschitz_mulVec_add_le _ _ d).trans (EReal.coe_nonpos.2 ?_)
  -- `μ∞(-L) = maxᵢ (∑ⱼ wᵢⱼ - 1) = 0`, since `-L = W - I` is Metzler with zero row sums
  rcases isEmpty_or_nonempty n with hn | hn
  · simp
  rw [logNorm_linfty]
  exact Finset.sup'_le _ _ fun i _ => (diag_add_sum_abs_neg_one_sub hW i).le

/-- **The discrete-time affine averaging system is nonexpansive in `ℓ∞`**: for a row-stochastic
`W`, the map `x ↦ W x + d` is `1`-Lipschitz in `ℓ∞`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 6.29 (i). -/
@[blueprint "ctds:lemma:affine-averaging:i:discrete"
  (title := "The discrete-time affine averaging system is nonexpansive")
  (statement := /-- Let $W \in \mathbb{R}^{n \times n}$ be row stochastic and
    $d \in \mathbb{R}^n$.  The map $\mathsf{T}_{W,d}(x) = Wx + d$ is nonexpansive with respect to
    $\|\cdot\|_\infty$: $\operatorname{Lip}_\infty(\mathsf{T}_{W,d}) \le 1$ on $\mathbb{R}^n$
    (\cref{def:vectorNorm-lipschitzConstant}, \cref{def:vectorNorm-lpNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~6.29~(i). -/)
  (proof := /-- The minimal Lipschitz constant of an affine map is the induced norm of its
    linear part (\cref{ctds:exa:Lipschitz-osLip:ii:Lip}), here $\|W\|_\infty$, the largest
    absolute row sum (\cref{ctds:table:lognorms:opNorm-linfty}).  Since $W$ is nonnegative with
    unit row sums, every absolute row sum is $1$, so $\|W\|_\infty \le 1$. -/)]
theorem lipschitzConstant_affineAveraging_le_one
    (hW : W ∈ rowStochastic ℝ n)
    (d : n → ℝ) :
    (lpNorm ℝ ∞).lipschitzConstant univ (fun x => W *ᵥ x + d) ≤ 1 := by
  -- `Lip∞(x ↦ W x + d) = ‖W‖∞`, the induced norm of the linear part
  rw [lipschitzConstant_mulVec_add, ENNReal.ofReal_le_one]
  -- `‖W‖∞ = maxᵢ ∑ⱼ wᵢⱼ = 1`, since `W` is nonnegative with unit row sums
  rcases isEmpty_or_nonempty n with hn | hn
  · simp
  obtain ⟨hpos, hsum⟩ := mem_rowStochastic_iff_sum.1 hW
  rw [opNorm_linfty]
  exact Finset.sup'_le _ _ fun i _ => by simp [abs_of_nonneg (hpos i _), hsum i]

omit [DecidableEq n] in
/-- A set of `ℝⁿ` on which `y ↦ vᵀ y` takes the values `a + k c`, `k ∈ ℕ`, `c ≠ 0`, is
unbounded. -/
private lemma not_isBounded_of_dotProduct_eq {S : Set (n → ℝ)} {a c : ℝ} (hc : c ≠ 0)
    (h : ∀ k : ℕ, ∃ y ∈ S, v ⬝ᵥ y = a + k * c) : ¬ Bornology.IsBounded S := by
  intro hS
  -- `y ↦ vᵀ y` is continuous, so bounded on the bounded set `S`: `|vᵀ y| ≤ C`
  have hv : Continuous (v ⬝ᵥ ·) := continuous_const.dotProduct continuous_id
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
    ((hS.isCompact_closure.image hv).isBounded.subset (image_mono subset_closure))
  obtain ⟨k, hk⟩ := exists_nat_gt ((C + |a|) / |c|)
  obtain ⟨y, hy, hyv⟩ := h k
  have hCk := hC _ (mem_image_of_mem _ hy)
  rw [hyv, Real.norm_eq_abs] at hCk
  -- `k |c| = |k c| ≤ |a + k c| + |a| ≤ C + |a| < k |c|`
  have hkc : |(k : ℝ) * c| ≤ |a + k * c| + |a| := by simpa using abs_sub (a + k * c) a
  rw [div_lt_iff₀ (abs_pos.2 hc)] at hk
  rw [abs_mul, Nat.abs_cast] at hkc
  linarith

/-- **No equilibrium when `vᵀ d ≠ 0`**: if `vᵀ W = vᵀ` and `vᵀ d ≠ 0`, the field `x ↦ -L x + d`,
`L = I - W`, has no zero.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 6.29 (ii). -/
@[blueprint "ctds:lemma:affine-averaging:ii:no-equilibrium"
  (title := "No equilibrium of the affine averaging flow when $v^{\\mathsf T} d \\ne 0$")
  (statement := /-- Let $W \in \mathbb{R}^{n \times n}$, $L = I_n - W$, and
    $v, d \in \mathbb{R}^n$ with $v^{\mathsf T} W = v^{\mathsf T}$ and $v^{\mathsf T} d \ne 0$.
    Then the vector field $\mathsf{F}_{-L,d}(x) = -Lx + d$ has no equilibrium:
    $\{x \in \mathbb{R}^n : -Lx + d = \mathbb{0}_n\} = \emptyset$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~6.29~(ii). -/)
  (proof := /-- From $v^{\mathsf T} W = v^{\mathsf T}$,
    $v^{\mathsf T} L = \mathbb{0}_n^{\mathsf T}$.  If $Lx = d$, then
    $v^{\mathsf T} d = v^{\mathsf T} L x = 0$, a contradiction. -/)]
theorem setOf_affineAveraging_eq_zero_eq_empty
    (hv : v ᵥ* W = v)
    (hvd : v ⬝ᵥ d ≠ 0) :
    {x : n → ℝ | -((1 - W) *ᵥ x) + d = 0} = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => hvd ?_
  rw [mem_ofPred_eq, neg_add_eq_zero] at hx
  rw [← hx, dotProduct_mulVec, vecMul_sub, vecMul_one, hv, sub_self, zero_dotProduct]

omit [DecidableEq n] in
/-- **No fixed point when `vᵀ d ≠ 0`**: if `vᵀ W = vᵀ` and `vᵀ d ≠ 0`, the map `x ↦ W x + d` has
no fixed point.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 6.29 (ii). -/
@[blueprint "ctds:lemma:affine-averaging:ii:no-fixed-point"
  (title := "The affine averaging map has no fixed point when $v^{\\mathsf T} d \\ne 0$")
  (statement := /-- Let $W \in \mathbb{R}^{n \times n}$ and $v, d \in \mathbb{R}^n$ with
    $v^{\mathsf T} W = v^{\mathsf T}$ and $v^{\mathsf T} d \ne 0$.  Then the map
    $\mathsf{T}_{W,d}(x) = Wx + d$ has no fixed point.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~6.29~(ii). -/)
  (proof := /-- A fixed point satisfies $(I_n - W)x = d$, and
    $v^{\mathsf T}(I_n - W) = \mathbb{0}_n^{\mathsf T}$ gives $v^{\mathsf T} d = 0$, a
    contradiction (as in \cref{ctds:lemma:affine-averaging:ii:no-equilibrium}). -/)]
theorem fixedPoints_affineAveraging_eq_empty
    (hv : v ᵥ* W = v)
    (hvd : v ⬝ᵥ d ≠ 0) :
    Function.fixedPoints (fun x => W *ᵥ x + d) = ∅ := by
  refine eq_empty_of_forall_notMem fun x (hx : W *ᵥ x + d = x) => hvd ?_
  have h := congrArg (v ⬝ᵥ ·) hx
  simp only [dotProduct_add, dotProduct_mulVec, hv] at h
  linarith

/-- **The equilibria when `vᵀ d = 0`**: if `Wᵏ → 1 vᵀ`, `vᵀ 1 = 1` and `vᵀ d = 0`, the zeros of
`x ↦ -L x + d`, `L = I - W`, are the line `L† d + span {1}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 6.29 (iii). -/
@[blueprint "ctds:lemma:affine-averaging:iii:equilibria"
  (title := "The equilibria of the affine averaging flow when $v^{\\mathsf T} d = 0$")
  (statement := /-- Let $W \in \mathbb{R}^{n \times n}$ and $v \in \mathbb{R}^n$ with
    \[ \lim_{k \to \infty} W^k = \mathbb{1}_n v^{\mathsf T}, \qquad
      v^{\mathsf T} \mathbb{1}_n = 1, \]
    let $L = I_n - W$, and let $d \in \mathbb{R}^n$ with $v^{\mathsf T} d = 0$.  Then the
    equilibrium set of $\mathsf{F}_{-L,d}(x) = -Lx + d$ is
    \[ \{x \in \mathbb{R}^n : -Lx + d = \mathbb{0}_n\} = L^{\dagger} d +
      \operatorname{span}\{\mathbb{1}_n\}, \]
    with $L^{\dagger}$ the Moore--Penrose pseudoinverse (\cref{def:pseudoinverse}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~6.29~(iii). -/)
  (proof := /-- By \cref{lem:mem-range-one-sub-iff-of-tendsto-pow}, $v^{\mathsf T} d = 0$ means
    $d \in \operatorname{im}(L)$, so the solutions of $Lx = d$ are $L^{\dagger} d + \ker(L)$
    (\cref{lem:setOf-mulVec-eq}), and $\ker(L) = \operatorname{span}\{\mathbb{1}_n\}$
    (\cref{lem:ker-one-sub-of-tendsto-pow}). -/)]
theorem setOf_affineAveraging_eq_zero
    (hW : Tendsto (fun k : ℕ => W ^ k) atTop (𝓝 (vecMulVec 1 v)))
    (hv : v ⬝ᵥ 1 = 1)
    (hvd : v ⬝ᵥ d = 0) :
    {x : n → ℝ | -((1 - W) *ᵥ x) + d = 0} =
      (1 - W).pseudoinverse *ᵥ d +ᵥ ((ℝ ∙ (1 : n → ℝ) : Submodule ℝ (n → ℝ)) : Set (n → ℝ)) := by
  simp_rw [neg_add_eq_zero]
  rw [setOf_mulVec_eq _ ((mem_range_one_sub_iff_of_tendsto_pow hW hv).2 hvd),
    ker_one_sub_of_tendsto_pow hW hv]

/-- **The fixed points when `vᵀ d = 0`**: if `Wᵏ → 1 vᵀ`, `vᵀ 1 = 1` and `vᵀ d = 0`, the fixed
points of `x ↦ W x + d` are the line `L† d + span {1}`, `L = I - W`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 6.29 (iii). -/
@[blueprint "ctds:lemma:affine-averaging:iii:fixed-points"
  (title := "The fixed points of the affine averaging map when $v^{\\mathsf T} d = 0$")
  (statement := /-- Let $W$, $v$, $L$ and $d$ be as in
    \cref{ctds:lemma:affine-averaging:iii:equilibria}.  Then the fixed-point set of
    $\mathsf{T}_{W,d}(x) = Wx + d$ is $L^{\dagger} d + \operatorname{span}\{\mathbb{1}_n\}$, the
    equilibrium set of $\mathsf{F}_{-L,d}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~6.29~(iii). -/)
  (proof := /-- $Wx + d = x$ if and only if $-Lx + d = \mathbb{0}_n$; apply
    \cref{ctds:lemma:affine-averaging:iii:equilibria}. -/)]
theorem fixedPoints_affineAveraging
    (hW : Tendsto (fun k : ℕ => W ^ k) atTop (𝓝 (vecMulVec 1 v)))
    (hv : v ⬝ᵥ 1 = 1)
    (hvd : v ⬝ᵥ d = 0) :
    Function.fixedPoints (fun x => W *ᵥ x + d) =
      (1 - W).pseudoinverse *ᵥ d +ᵥ ((ℝ ∙ (1 : n → ℝ) : Submodule ℝ (n → ℝ)) : Set (n → ℝ)) := by
  rw [← setOf_affineAveraging_eq_zero hW hv hvd]
  ext x
  simp only [Function.mem_fixedPoints, Function.IsFixedPt, mem_ofPred_eq, sub_mulVec, one_mulVec]
  constructor <;> intro h <;> linear_combination h

end Matrix

namespace ContinuousSystem

variable {n Y : Type*} [Fintype n] [DecidableEq n] {W : Matrix n n ℝ} {v d : n → ℝ}
  {s : ContinuousSystem (n → ℝ) Unit Y} {x : ℝ → n → ℝ}

open Matrix

omit [DecidableEq n] in
/-- A linear function growing at a constant rate: if `uᵀ F(t, y) = c` for all `t` and `y`, then
`uᵀ x(t) = uᵀ x(0) + t c` along every trajectory on `[0, ∞)`. -/
private lemma IsTrajectoryOn.dotProduct_eq {u : n → ℝ} {c : ℝ}
    (hu : ∀ t y, u ⬝ᵥ s.F t y () = c)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0))
    {t : ℝ}
    (ht : 0 ≤ t) :
    u ⬝ᵥ x t = u ⬝ᵥ x 0 + t * c := by
  -- integrating, `uᵀ x(t) - uᵀ x(0) = ∫₀ᵗ uᵀ F = t c`
  obtain ⟨hint, heq⟩ := hx 0 t ht Icc_subset_Ici_self
  have h := ((dotProductBilin ℝ ℝ u).toContinuousLinearMap.intervalIntegral_comp_comm hint).symm
  rw [← heq] at h
  simp only [LinearMap.coe_toContinuousLinearMap', dotProductBilin_apply_apply, vectorField_apply,
    hu, intervalIntegral.integral_const, sub_zero, smul_eq_mul, dotProduct_sub] at h
  linarith

/-- **Unbounded trajectories when `vᵀ d ≠ 0`, continuous time**: if `vᵀ W = vᵀ` and `vᵀ d ≠ 0`,
every trajectory of `ẋ = -L x + d`, `L = I - W`, on `[0, ∞)` is unbounded.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 6.29 (ii). -/
@[blueprint "ctds:lemma:affine-averaging:ii:unbounded-continuous"
  (title := "Unbounded trajectories of the affine averaging flow")
  (statement := /-- Let $W \in \mathbb{R}^{n \times n}$, $L = I_n - W$, and
    $v, d \in \mathbb{R}^n$ with $v^{\mathsf T} W = v^{\mathsf T}$ and $v^{\mathsf T} d \ne 0$.
    Every trajectory $x$ on $[0, \infty)$ (\cref{def:continuousSystem-isTrajectoryOn}) of
    $\dot x = -Lx + d$ is unbounded.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~6.29~(ii). -/)
  (proof := /-- Since $v^{\mathsf T} L = \mathbb{0}_n^{\mathsf T}$, integrating
    $\frac{d}{dt} v^{\mathsf T} x(t) = v^{\mathsf T}(-Lx(t) + d) = v^{\mathsf T} d$ gives
    $v^{\mathsf T} x(t) = v^{\mathsf T} x(0) + t\, v^{\mathsf T} d$.  The linear functional
    $v^{\mathsf T}$ is bounded on bounded sets, and $|v^{\mathsf T} x(t)| \to \infty$. -/)]
theorem IsTrajectoryOn.not_isBounded_affineAveraging
    (hv : v ᵥ* W = v)
    (hvd : v ⬝ᵥ d ≠ 0)
    (hF : ∀ t x, s.F t x () = -((1 - W) *ᵥ x) + d)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0)) :
    ¬ Bornology.IsBounded (x '' Ici 0) := by
  -- `vᵀ L = 0`, so `vᵀ (-L y + d) = vᵀ d` and `vᵀ x(t) = vᵀ x(0) + t vᵀ d`
  have hvF (t : ℝ) (y : n → ℝ) : v ⬝ᵥ s.F t y () = v ⬝ᵥ d := by
    rw [hF, dotProduct_add, dotProduct_neg, dotProduct_mulVec, vecMul_sub, vecMul_one, hv,
      sub_self, zero_dotProduct, neg_zero, zero_add]
  exact not_isBounded_of_dotProduct_eq hvd fun k =>
    ⟨x k, mem_image_of_mem x (mem_Ici.2 k.cast_nonneg), hx.dotProduct_eq hvF k.cast_nonneg⟩

omit [DecidableEq n] in
/-- The common core of the two convergence results: for `ẋ = -L x + d`, nonexpansive in a
polyhedral norm `N`, with equilibria the line `p + span {w}` and a conserved quantity `uᵀ x`
(`uᵀ L = 0`, `uᵀ d = 0`, `uᵀ w = 1`), every trajectory on `[0, ∞)` converges to
`p + (uᵀ x(0) - uᵀ p) w`. -/
private lemma IsTrajectoryOn.tendsto_of_conserved_dotProduct {N : VectorNorm ℝ (n → ℝ)}
    {L : Matrix n n ℝ} {p w u : n → ℝ}
    (hN : N.IsPolyhedral)
    (hosL : N.oneSidedLipschitz univ (fun x => -(L *ᵥ x) + d) ≤ 0)
    (hE : {x : n → ℝ | -(L *ᵥ x) + d = 0} =
      p +ᵥ ((ℝ ∙ w : Submodule ℝ (n → ℝ)) : Set (n → ℝ)))
    (hu : u ᵥ* L = 0)
    (hud : u ⬝ᵥ d = 0)
    (huw : u ⬝ᵥ w = 1)
    (hF : ∀ t x, s.F t x () = -(L *ᵥ x) + d)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0)) :
    Tendsto x atTop (𝓝 (p + (u ⬝ᵥ x 0 - u ⬝ᵥ p) • w)) := by
  classical
  -- the system on `ℝⁿ` carrying `N`, and its field `F' y = -L y + d`
  let s' : ContinuousSystem (WithVectorNorm N) Unit Y :=
    ⟨fun t y v => WithVectorNorm.of N (s.F t y.vec v), fun t y v => s.h t y.vec v⟩
  have hcoord (t : ℝ) (y : WithVectorNorm N) (v : Unit) : (s'.F t y v).vec = s.F t y.vec v := rfl
  let F' : WithVectorNorm N → WithVectorNorm N :=
    fun y => -(N.toContinuousLinearMap L y) + WithVectorNorm.of N d
  have hF' (t : ℝ) (y : WithVectorNorm N) : s'.F t y () = F' y :=
    WithVectorNorm.ext (by simp [s', F', hF])
  -- forward completeness: the field is globally Lipschitz
  have hcomplete : s'.IsForwardCompleteOn (fun _ => ()) 0 univ := by
    rw [← image_univ_of_surjective (f := WithVectorNorm.of N) fun z => ⟨z.vec, rfl⟩,
      isForwardCompleteOn_iff_vectorNorm hcoord]
    let T : (n → ℝ) →L[ℝ] n → ℝ := LinearMap.toContinuousLinearMap L.mulVecLin
    have hv : s.vectorField (fun _ => ()) = fun _ x => -(T x) + d := by
      ext t x : 2
      simp [T, hF]
    refine isForwardComplete_of_lipschitz (K := ‖-T‖₊ + 0) ?_ (fun t => ?_) 0
    · rw [hv]
      fun_prop
    · rw [hv]
      exact (-T).lipschitzWith.add (LipschitzWith.const d)
  -- the equilibrium `p`
  have hp : p ∈ {x : n → ℝ | -(L *ᵥ x) + d = 0} := by
    rw [hE]
    simpa using vadd_mem_vadd_set (a := p) (Submodule.zero_mem (ℝ ∙ w))
  obtain ⟨xinf, ⟨-, hxinf⟩, htend⟩ := IsTrajectoryOn.exists_tendsto_equilibrium_of_isPolyhedral
    (x := fun t => WithVectorNorm.of N (x t)) hN hF'
    (fun y _ => ((N.toContinuousLinearMap L).analyticAt y).neg.add analyticAt_const)
    (by
      rwa [VectorNorm.oneSidedLipschitz,
        image_univ_of_surjective (WithVectorNorm.equiv N).surjective] at hosL)
    isClosed_univ (fun _ _ _ _ _ _ _ => mem_univ _) hcomplete
    ⟨WithVectorNorm.of N p, mem_univ _, WithVectorNorm.ext (by simpa [F'] using hp)⟩
    ((isTrajectoryOn_iff_vectorNorm hcoord).2 hx) (mem_univ _)
  -- back in coordinates, `x(t) → x^∞ = p + β w`
  have hlim : Tendsto x atTop (𝓝 xinf.vec) :=
    ((WithVectorNorm.continuousLinearEquiv N).symm.continuous.tendsto xinf).comp htend
  have hmem : xinf.vec ∈ {x : n → ℝ | -(L *ᵥ x) + d = 0} := by
    simpa [F'] using congrArg WithVectorNorm.vec hxinf
  rw [hE, mem_vadd_set] at hmem
  obtain ⟨_, hy, hxy⟩ := hmem
  obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.1 hy
  -- `uᵀ x` is conserved: `d/dt uᵀ x = uᵀ (-L x + d) = 0`
  have huF (t : ℝ) (y : n → ℝ) : u ⬝ᵥ s.F t y () = 0 := by
    rw [hF, dotProduct_add, dotProduct_neg, dotProduct_mulVec, hu, zero_dotProduct, neg_zero, hud,
      add_zero]
  have hcons (t : ℝ) (ht : 0 ≤ t) : u ⬝ᵥ x t = u ⬝ᵥ x 0 := by
    simpa using hx.dotProduct_eq huF ht
  -- passing to the limit, `uᵀ p + β = uᵀ x(0)`
  have hβ : u ⬝ᵥ xinf.vec = u ⬝ᵥ x 0 :=
    tendsto_nhds_unique (((continuous_const.dotProduct continuous_id).tendsto _).comp hlim)
      (tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun t ht => (hcons t ht).symm))
  rw [← hxy, vadd_eq_add, dotProduct_add, dotProduct_smul, huw, smul_eq_mul, mul_one] at hβ
  rwa [← hβ, add_sub_cancel_left, ← vadd_eq_add, hxy]

/-- **Convergence when `vᵀ d = 0`, continuous time**: for a row-stochastic `W` with `Wᵏ → 1 vᵀ`,
`vᵀ 1 = 1`, and `vᵀ d = 0`, every trajectory of `ẋ = -L x + d`, `L = I - W`, on `[0, ∞)`
converges to `L† d + (vᵀ x(0) - vᵀ L† d) 1`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 6.29 (iii). -/
@[blueprint "ctds:lemma:affine-averaging:iii:limit-continuous"
  (title := "Convergence of the affine averaging flow")
  (statement := /-- Let $W \in \mathbb{R}^{n \times n}$ be row stochastic with
    $\lim_{k \to \infty} W^k = \mathbb{1}_n v^{\mathsf T}$ and $v^{\mathsf T} \mathbb{1}_n = 1$,
    let $L = I_n - W$, and let $d \in \mathbb{R}^n$ with $v^{\mathsf T} d = 0$.  Every trajectory
    $x$ on $[0, \infty)$ (\cref{def:continuousSystem-isTrajectoryOn}) of $\dot x = -Lx + d$
    converges to
    \[ x^\star = L^{\dagger} d + \bigl(v^{\mathsf T} x(0) - v^{\mathsf T} L^{\dagger} d\bigr)
      \mathbb{1}_n, \]
    with $L^{\dagger}$ the Moore--Penrose pseudoinverse (\cref{def:pseudoinverse}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~6.29~(iii). -/)
  (proof := /-- Regard the system on $\mathbb{R}^n$ with the norm $\|\cdot\|_\infty$; $x$ is
    still a trajectory (\cref{thm:continuousSystem-isTrajectoryOn-iff-vectorNorm}).  The norm
    $\|\cdot\|_\infty$ is polyhedral (\cref{ctds:ex:polyhedral-norms:unit-disk} with
    $W = I_n$).  The field $-Lx + d$ is affine, hence real analytic, and infinitesimally
    nonexpansive in $\|\cdot\|_\infty$ (\cref{ctds:lemma:affine-averaging:i:continuous}).  Take
    $C = \mathbb{R}^n$: it is closed and forward invariant, and the system is forward complete
    since the field is globally Lipschitz
    (\cref{thm:continuousSystem-isForwardComplete-of-lipschitz},
    \cref{thm:continuousSystem-isForwardCompleteOn-iff-vectorNorm}).  It has an equilibrium
    (\cref{ctds:lemma:affine-averaging:iii:equilibria}).  By the analytic--polyhedral
    convergence theorem (\cref{ctds:thm:convergence:i}), $x(t)$ converges to an equilibrium
    $x^\star = L^{\dagger} d + \beta \mathbb{1}_n$.  Since $v^{\mathsf T} L =
    \mathbb{0}_n^{\mathsf T}$ (\cref{lem:vecMul-eq-self-of-tendsto-pow}) and $v^{\mathsf T} d = 0$,
    $\frac{d}{dt} v^{\mathsf T} x(t) = 0$: $v^{\mathsf T} x$ is conserved.  Passing to the limit,
    $v^{\mathsf T} L^{\dagger} d + \beta = v^{\mathsf T} x(0)$, using
    $v^{\mathsf T} \mathbb{1}_n = 1$. -/)]
theorem IsTrajectoryOn.tendsto_affineAveraging
    (hWs : W ∈ rowStochastic ℝ n)
    (hW : Tendsto (fun k : ℕ => W ^ k) atTop (𝓝 (vecMulVec 1 v)))
    (hv : v ⬝ᵥ 1 = 1)
    (hvd : v ⬝ᵥ d = 0)
    (hF : ∀ t x, s.F t x () = -((1 - W) *ᵥ x) + d)
    (hx : s.IsTrajectoryOn (fun _ => ()) x (Ici 0)) :
    Tendsto x atTop
      (𝓝 ((1 - W).pseudoinverse *ᵥ d + (v ⬝ᵥ x 0 - v ⬝ᵥ ((1 - W).pseudoinverse *ᵥ d)) • 1)) := by
  -- `ℓ∞` is the polyhedral max norm with `W = I`; `vᵀ L = vᵀ - vᵀ W = 0`
  have hN : (lpNorm ℝ ∞ : VectorNorm ℝ (n → ℝ)).IsPolyhedral := by
    have h := isPolyhedral_comap_lpNorm_top (W := (1 : Matrix n n ℝ))
      (by simpa using Function.injective_id)
    simp only [mulVecLin_one] at h
    rwa [VectorNorm.comap_id] at h
  refine IsTrajectoryOn.tendsto_of_conserved_dotProduct hN
    (oneSidedLipschitz_affineAveraging_nonpos hWs d) (setOf_affineAveraging_eq_zero hW hv hvd)
    ?_ hvd hv hF hx
  rw [vecMul_sub, vecMul_one, vecMul_eq_self_of_tendsto_pow hW hv, sub_self]

end ContinuousSystem

namespace DiscreteSystem

variable {n Y : Type*} [Fintype n] [DecidableEq n] {W : Matrix n n ℝ} {v d : n → ℝ}
  {s : DiscreteSystem (n → ℝ) Unit Y} {x : ℕ → n → ℝ}

open Matrix

omit [DecidableEq n] in
/-- **Unbounded trajectories when `vᵀ d ≠ 0`, discrete time**: if `vᵀ W = vᵀ` and `vᵀ d ≠ 0`,
every trajectory of `x(k+1) = W x(k) + d` is unbounded.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 6.29 (ii). -/
@[blueprint "ctds:lemma:affine-averaging:ii:unbounded-discrete"
  (title := "Unbounded trajectories of the affine averaging iteration")
  (statement := /-- Let $W \in \mathbb{R}^{n \times n}$ and $v, d \in \mathbb{R}^n$ with
    $v^{\mathsf T} W = v^{\mathsf T}$ and $v^{\mathsf T} d \ne 0$.  Every trajectory
    (\cref{def:discreteSystem-isTrajectory}) of $x(k+1) = Wx(k) + d$ is unbounded.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~6.29~(ii). -/)
  (proof := /-- By induction, $v^{\mathsf T} x(k) = v^{\mathsf T} x(0) + k\, v^{\mathsf T} d$,
    since $v^{\mathsf T} x(k+1) = v^{\mathsf T} W x(k) + v^{\mathsf T} d = v^{\mathsf T} x(k) +
    v^{\mathsf T} d$.  The linear functional $v^{\mathsf T}$ is bounded on bounded sets, and
    $|v^{\mathsf T} x(k)| \to \infty$. -/)]
theorem IsTrajectory.not_isBounded_affineAveraging
    (hv : v ᵥ* W = v)
    (hvd : v ⬝ᵥ d ≠ 0)
    (hF : ∀ k x, s.F k x () = W *ᵥ x + d)
    (hx : s.IsTrajectory (fun _ => ()) x) :
    ¬ Bornology.IsBounded (range x) := by
  -- `vᵀ W = vᵀ`, so `vᵀ x(k) = vᵀ x(0) + k vᵀ d`
  have hvx (k : ℕ) : v ⬝ᵥ x k = v ⬝ᵥ x 0 + k * (v ⬝ᵥ d) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hx k, vectorField, hF, dotProduct_add, dotProduct_mulVec, hv, ih]
      push_cast
      ring
  exact not_isBounded_of_dotProduct_eq hvd fun k => ⟨x k, mem_range_self k, hvx k⟩

/-- The iteration `x(k+1) = W x(k) + d`, with `Wᵏ → u vᵀ`, `vᵀ u = 1` and `vᵀ d = 0`, converges to
`p + (vᵀ x(0) - vᵀ p) u`, `p = L† d`, `L = I - W`. -/
private lemma tendsto_of_tendsto_pow {u : n → ℝ}
    (hW : Tendsto (fun k : ℕ => W ^ k) atTop (𝓝 (vecMulVec u v)))
    (hvu : v ⬝ᵥ u = 1)
    (hvd : v ⬝ᵥ d = 0)
    (hx : ∀ k, x (k + 1) = W *ᵥ x k + d) :
    Tendsto x atTop
      (𝓝 ((1 - W).pseudoinverse *ᵥ d + (v ⬝ᵥ x 0 - v ⬝ᵥ ((1 - W).pseudoinverse *ᵥ d)) • u)) := by
  set p := (1 - W).pseudoinverse *ᵥ d
  -- `p` solves `L p = d`: `d = L z` lies in `im L`, and `L L† L = L`
  have hp : (1 - W) *ᵥ p = d := by
    obtain ⟨z, rfl⟩ := (mem_range_one_sub_iff_of_tendsto_pow hW hvu).2 hvd
    simp only [p, mulVecLin_apply, mulVec_mulVec, ← Matrix.mul_assoc, mul_pseudoinverse_mul_self]
  -- `x(k) - p = Wᵏ (x(0) - p)`
  have hpow (k : ℕ) : x k - p = W ^ k *ᵥ (x 0 - p) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hx k, pow_succ', ← mulVec_mulVec, ← ih, mulVec_sub, ← hp, sub_mulVec, one_mulVec]
      abel
  -- in the limit, `x(k) → p + u vᵀ (x(0) - p)`
  have hlim : Tendsto (fun k : ℕ => p + W ^ k *ᵥ (x 0 - p)) atTop
      (𝓝 (p + vecMulVec u v *ᵥ (x 0 - p))) :=
    tendsto_const_nhds.add (((continuous_id.matrix_mulVec continuous_const).tendsto _).comp hW)
  rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_sub] at hlim
  exact hlim.congr fun k => by rw [← hpow k, add_sub_cancel]

/-- **Convergence when `vᵀ d = 0`, discrete time**: if `Wᵏ → 1 vᵀ`, `vᵀ 1 = 1` and `vᵀ d = 0`,
every trajectory of `x(k+1) = W x(k) + d` converges to `L† d + (vᵀ x(0) - vᵀ L† d) 1`,
`L = I - W`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 6.29 (iii). -/
@[blueprint "ctds:lemma:affine-averaging:iii:limit-discrete"
  (title := "Convergence of the affine averaging iteration")
  (statement := /-- Let $W \in \mathbb{R}^{n \times n}$ and $v \in \mathbb{R}^n$ with
    $\lim_{k \to \infty} W^k = \mathbb{1}_n v^{\mathsf T}$ and $v^{\mathsf T} \mathbb{1}_n = 1$,
    let $L = I_n - W$, and let $d \in \mathbb{R}^n$ with $v^{\mathsf T} d = 0$.  Every trajectory
    (\cref{def:discreteSystem-isTrajectory}) of $x(k+1) = Wx(k) + d$ converges to
    \[ x^\star = L^{\dagger} d + \bigl(v^{\mathsf T} x(0) - v^{\mathsf T} L^{\dagger} d\bigr)
      \mathbb{1}_n, \]
    with $L^{\dagger}$ the Moore--Penrose pseudoinverse (\cref{def:pseudoinverse}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~6.29~(iii). -/)
  (proof := /-- Set $p = L^{\dagger} d$.  Since $v^{\mathsf T} d = 0$, $d = Lz$ for some $z$
    (\cref{lem:mem-range-one-sub-iff-of-tendsto-pow}), so $Lp = L L^{\dagger} L z = Lz = d$
    (\cref{lem:mul-pseudoinverse-mul-self}): $p$ is a fixed point.  Then
    $x(k+1) - p = W(x(k) - p)$, so $x(k) - p = W^k (x(0) - p)$ by induction.  Taking the limit,
    $x(k) \to p + \mathbb{1}_n v^{\mathsf T}(x(0) - p)$, which is $x^\star$. -/)]
theorem IsTrajectory.tendsto_affineAveraging
    (hW : Tendsto (fun k : ℕ => W ^ k) atTop (𝓝 (vecMulVec 1 v)))
    (hv : v ⬝ᵥ 1 = 1)
    (hvd : v ⬝ᵥ d = 0)
    (hF : ∀ k x, s.F k x () = W *ᵥ x + d)
    (hx : s.IsTrajectory (fun _ => ()) x) :
    Tendsto x atTop
      (𝓝 ((1 - W).pseudoinverse *ᵥ d + (v ⬝ᵥ x 0 - v ⬝ᵥ ((1 - W).pseudoinverse *ᵥ d)) • 1)) :=
  tendsto_of_tendsto_pow hW hv hvd fun k => (hx k).trans (hF k (x k))

end DiscreteSystem

/-! ## Affine flow systems -/

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {W : Matrix n n ℝ} {v b : n → ℝ}

/-- **The continuous-time affine flow system is infinitesimally nonexpansive in `ℓ₁`**: for a
row-stochastic `W` and `L = I - W`, the field `z ↦ -Lᵀ z + b` has `osL₁ ≤ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 6.30 (i). -/
@[blueprint "ctds:lemma:affine-flow-systems:i:continuous"
  (title := "The continuous-time affine flow system is nonexpansive")
  (statement := /-- Let $W \in \mathbb{R}^{n \times n}$ be row stochastic, $L = I_n - W$ and
    $b \in \mathbb{R}^n$.  The vector field $z \mapsto -L^{\mathsf T} z + b$ is infinitesimally
    nonexpansive with respect to $\|\cdot\|_1$: its one-sided Lipschitz constant in
    $\|\cdot\|_1$ is at most $0$ on $\mathbb{R}^n$ (\cref{def:vectorNorm-oneSidedLipschitz},
    \cref{def:vectorNorm-lpNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~6.30~(i). -/)
  (proof := /-- The one-sided Lipschitz constant of an affine map is the log norm of its linear
    part (\cref{thm:oneSidedLipschitz-affine}), here $\mu_1(-L^{\mathsf T}) =
    \mu_1(W^{\mathsf T} - I_n)$.  By \cref{thm:logNorm-l1}, $\mu_1(W^{\mathsf T} - I_n) = \max_j
    \bigl(w_{jj} - 1 + \sum_{i \ne j} |w_{ji}|\bigr) = \max_j \bigl(\sum_i w_{ji} - 1\bigr) = 0$,
    since $W$ is nonnegative with unit row sums: $-L^{\mathsf T}$ is Metzler with zero column
    sums. -/)]
theorem oneSidedLipschitz_affineFlow_nonpos
    (hW : W ∈ rowStochastic ℝ n)
    (b : n → ℝ) :
    (lpNorm ℝ 1).oneSidedLipschitz univ (fun z => -((1 - W)ᵀ *ᵥ z) + b) ≤ 0 := by
  -- `osL₁(z ↦ -Lᵀ z + b) ≤ μ₁(-Lᵀ)`, the log norm of the linear part
  simp_rw [← neg_mulVec]
  refine (oneSidedLipschitz_mulVec_add_le _ _ b).trans (EReal.coe_nonpos.2 ?_)
  -- `μ₁(-Lᵀ) = maxⱼ (∑ᵢ wⱼᵢ - 1) = 0`, since `-Lᵀ = Wᵀ - I` is Metzler with zero column sums
  rcases isEmpty_or_nonempty n with hn | hn
  · simp
  rw [← transpose_neg, logNorm_l1]
  simp only [transpose_apply]
  exact Finset.sup'_le _ _ fun j _ => (diag_add_sum_abs_neg_one_sub hW j).le

/-- **The discrete-time affine flow system is nonexpansive in `ℓ₁`**: for a row-stochastic `W`,
the map `z ↦ Wᵀ z + b` is `1`-Lipschitz in `ℓ₁`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 6.30 (i). -/
@[blueprint "ctds:lemma:affine-flow-systems:i:discrete"
  (title := "The discrete-time affine flow system is nonexpansive")
  (statement := /-- Let $W \in \mathbb{R}^{n \times n}$ be row stochastic and
    $b \in \mathbb{R}^n$.  The map $z \mapsto W^{\mathsf T} z + b$ is nonexpansive with respect
    to $\|\cdot\|_1$: its minimal Lipschitz constant in $\|\cdot\|_1$ is at most $1$ on
    $\mathbb{R}^n$ (\cref{def:vectorNorm-lipschitzConstant}, \cref{def:vectorNorm-lpNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~6.30~(i). -/)
  (proof := /-- The minimal Lipschitz constant of an affine map is the induced norm of its
    linear part (\cref{ctds:exa:Lipschitz-osLip:ii:Lip}), here $\|W^{\mathsf T}\|_1$, the
    largest absolute column sum of $W^{\mathsf T}$ (\cref{ctds:table:lognorms:opNorm-l1}), that
    is, the largest row sum of the nonnegative $W$, which is $1$. -/)]
theorem lipschitzConstant_affineFlow_le_one
    (hW : W ∈ rowStochastic ℝ n)
    (b : n → ℝ) :
    (lpNorm ℝ 1).lipschitzConstant univ (fun z => Wᵀ *ᵥ z + b) ≤ 1 := by
  -- `Lip₁(z ↦ Wᵀ z + b) = ‖Wᵀ‖₁`, the induced norm of the linear part
  rw [lipschitzConstant_mulVec_add, ENNReal.ofReal_le_one]
  -- `‖Wᵀ‖₁ = maxⱼ ∑ᵢ wⱼᵢ = 1`, since `W` is nonnegative with unit row sums
  rcases isEmpty_or_nonempty n with hn | hn
  · simp
  obtain ⟨hpos, hsum⟩ := mem_rowStochastic_iff_sum.1 hW
  rw [opNorm_l1]
  exact Finset.sup'_le _ _ fun j _ => by simp [abs_of_nonneg (hpos j _), hsum j]

/-- **No equilibrium when `1ᵀ b ≠ 0`**: if `W 1 = 1` and `1ᵀ b ≠ 0`, the field `z ↦ -Lᵀ z + b`,
`L = I - W`, has no zero.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 6.30 (ii). -/
@[blueprint "ctds:lemma:affine-flow-systems:ii:no-equilibrium"
  (title := "No equilibrium of the affine flow when $\\mathbb{1}_n^{\\mathsf T} b \\ne 0$")
  (statement := /-- Let $W \in \mathbb{R}^{n \times n}$ have unit row sums,
    $W \mathbb{1}_n = \mathbb{1}_n$, let $L = I_n - W$, and let $b \in \mathbb{R}^n$ with
    $\mathbb{1}_n^{\mathsf T} b \ne 0$.  Then the vector field $z \mapsto -L^{\mathsf T} z + b$
    has no equilibrium: $\{z \in \mathbb{R}^n : -L^{\mathsf T} z + b = \mathbb{0}_n\} =
    \emptyset$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~6.30~(ii). -/)
  (proof := /-- From $W \mathbb{1}_n = \mathbb{1}_n$, $L \mathbb{1}_n = \mathbb{0}_n$, so
    $\mathbb{1}_n^{\mathsf T} L^{\mathsf T} = \mathbb{0}_n^{\mathsf T}$.  If
    $L^{\mathsf T} z = b$, then $\mathbb{1}_n^{\mathsf T} b = \mathbb{1}_n^{\mathsf T}
    L^{\mathsf T} z = 0$, a contradiction. -/)]
theorem setOf_affineFlow_eq_zero_eq_empty
    (hW : W *ᵥ 1 = 1)
    (hb : 1 ⬝ᵥ b ≠ 0) :
    {z : n → ℝ | -((1 - W)ᵀ *ᵥ z) + b = 0} = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz => hb ?_
  rw [mem_ofPred_eq, neg_add_eq_zero] at hz
  rw [← hz, dotProduct_mulVec, vecMul_transpose, sub_mulVec, one_mulVec, hW, sub_self,
    zero_dotProduct]

omit [DecidableEq n] in
/-- **No fixed point when `1ᵀ b ≠ 0`**: if `W 1 = 1` and `1ᵀ b ≠ 0`, the map `z ↦ Wᵀ z + b` has
no fixed point.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 6.30 (ii). -/
@[blueprint "ctds:lemma:affine-flow-systems:ii:no-fixed-point"
  (title := "No fixed point of the affine flow map when $\\mathbb{1}_n^{\\mathsf T} b \\ne 0$")
  (statement := /-- Let $W \in \mathbb{R}^{n \times n}$ with $W \mathbb{1}_n = \mathbb{1}_n$ and
    $b \in \mathbb{R}^n$ with $\mathbb{1}_n^{\mathsf T} b \ne 0$.  Then the map
    $z \mapsto W^{\mathsf T} z + b$ has no fixed point.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~6.30~(ii). -/)
  (proof := /-- A fixed point satisfies $(I_n - W)^{\mathsf T} z = b$, and
    $\mathbb{1}_n^{\mathsf T} (I_n - W)^{\mathsf T} = \mathbb{0}_n^{\mathsf T}$ gives
    $\mathbb{1}_n^{\mathsf T} b = 0$, a contradiction (as in
    \cref{ctds:lemma:affine-flow-systems:ii:no-equilibrium}). -/)]
theorem fixedPoints_affineFlow_eq_empty
    (hW : W *ᵥ 1 = 1)
    (hb : 1 ⬝ᵥ b ≠ 0) :
    Function.fixedPoints (fun z => Wᵀ *ᵥ z + b) = ∅ := by
  refine eq_empty_of_forall_notMem fun z (hz : Wᵀ *ᵥ z + b = z) => hb ?_
  have h := congrArg (1 ⬝ᵥ ·) hz
  simp only [dotProduct_add, dotProduct_mulVec, vecMul_transpose, hW] at h
  linarith

/-- If `Wᵏ → 1 vᵀ`, then `(Wᵀ)ᵏ → v 1ᵀ`. -/
private lemma tendsto_transpose_pow (hW : Tendsto (fun k : ℕ => W ^ k) atTop (𝓝 (vecMulVec 1 v))) :
    Tendsto (fun k : ℕ => Wᵀ ^ k) atTop (𝓝 (vecMulVec v 1)) := by
  simpa [Function.comp_def, transpose_pow, transpose_vecMulVec] using
    (continuous_id.matrix_transpose.tendsto _).comp hW

/-- **The equilibria when `1ᵀ b = 0`**: if `Wᵏ → 1 vᵀ`, `vᵀ 1 = 1` and `1ᵀ b = 0`, the zeros of
`z ↦ -Lᵀ z + b`, `L = I - W`, are the line `(Lᵀ)† b + span {v}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 6.30 (iii). -/
@[blueprint "ctds:lemma:affine-flow-systems:iii:equilibria"
  (title := "The equilibria of the affine flow when $\\mathbb{1}_n^{\\mathsf T} b = 0$")
  (statement := /-- Let $W \in \mathbb{R}^{n \times n}$ and $v \in \mathbb{R}^n$ with
    $\lim_{k \to \infty} W^k = \mathbb{1}_n v^{\mathsf T}$ and $v^{\mathsf T} \mathbb{1}_n = 1$,
    let $L = I_n - W$, and let $b \in \mathbb{R}^n$ with $\mathbb{1}_n^{\mathsf T} b = 0$.  Then
    the equilibrium set of $z \mapsto -L^{\mathsf T} z + b$ is
    \[ \{z \in \mathbb{R}^n : -L^{\mathsf T} z + b = \mathbb{0}_n\} = (L^{\mathsf T})^{\dagger} b
      + \operatorname{span}\{v\}, \]
    with $(L^{\mathsf T})^{\dagger}$ the Moore--Penrose pseudoinverse (\cref{def:pseudoinverse}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~6.30~(iii). -/)
  (proof := /-- Since $(W^{\mathsf T})^k = (W^k)^{\mathsf T} \to v \mathbb{1}_n^{\mathsf T}$
    and $\mathbb{1}_n^{\mathsf T} v = 1$, the results for $W$ apply to $W^{\mathsf T}$ with the
    roles of $\mathbb{1}_n$ and $v$ exchanged, and $L^{\mathsf T} = I_n - W^{\mathsf T}$:
    $\ker(L^{\mathsf T}) = \operatorname{span}\{v\}$ (\cref{lem:ker-one-sub-of-tendsto-pow}) and
    $\operatorname{im}(L^{\mathsf T}) = \ker(\mathbb{1}_n^{\mathsf T})$
    (\cref{lem:mem-range-one-sub-iff-of-tendsto-pow}).  So $\mathbb{1}_n^{\mathsf T} b = 0$
    means $b \in \operatorname{im}(L^{\mathsf T})$, and the solutions of $L^{\mathsf T} z = b$
    are $(L^{\mathsf T})^{\dagger} b + \operatorname{span}\{v\}$ (\cref{lem:setOf-mulVec-eq}). -/)]
theorem setOf_affineFlow_eq_zero
    (hW : Tendsto (fun k : ℕ => W ^ k) atTop (𝓝 (vecMulVec 1 v)))
    (hv : v ⬝ᵥ 1 = 1)
    (hb : 1 ⬝ᵥ b = 0) :
    {z : n → ℝ | -((1 - W)ᵀ *ᵥ z) + b = 0} =
      ((1 - W)ᵀ).pseudoinverse *ᵥ b +ᵥ ((ℝ ∙ v : Submodule ℝ (n → ℝ)) : Set (n → ℝ)) := by
  have hvu : 1 ⬝ᵥ v = 1 := by rwa [dotProduct_comm]
  rw [transpose_sub, transpose_one]
  simp_rw [neg_add_eq_zero]
  have hWt := tendsto_transpose_pow hW
  rw [setOf_mulVec_eq _ ((mem_range_one_sub_iff_of_tendsto_pow hWt hvu).2 hb),
    ker_one_sub_of_tendsto_pow hWt hvu]

/-- **The fixed points when `1ᵀ b = 0`**: if `Wᵏ → 1 vᵀ`, `vᵀ 1 = 1` and `1ᵀ b = 0`, the fixed
points of `z ↦ Wᵀ z + b` are the line `(Lᵀ)† b + span {v}`, `L = I - W`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 6.30 (iii). -/
@[blueprint "ctds:lemma:affine-flow-systems:iii:fixed-points"
  (title := "The fixed points of the affine flow map when $\\mathbb{1}_n^{\\mathsf T} b = 0$")
  (statement := /-- Let $W$, $v$, $L$ and $b$ be as in
    \cref{ctds:lemma:affine-flow-systems:iii:equilibria}.  Then the fixed-point set of
    $z \mapsto W^{\mathsf T} z + b$ is $(L^{\mathsf T})^{\dagger} b + \operatorname{span}\{v\}$,
    the equilibrium set of $z \mapsto -L^{\mathsf T} z + b$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~6.30~(iii). -/)
  (proof := /-- $W^{\mathsf T} z + b = z$ if and only if $-L^{\mathsf T} z + b = \mathbb{0}_n$;
    apply \cref{ctds:lemma:affine-flow-systems:iii:equilibria}. -/)]
theorem fixedPoints_affineFlow
    (hW : Tendsto (fun k : ℕ => W ^ k) atTop (𝓝 (vecMulVec 1 v)))
    (hv : v ⬝ᵥ 1 = 1)
    (hb : 1 ⬝ᵥ b = 0) :
    Function.fixedPoints (fun z => Wᵀ *ᵥ z + b) =
      ((1 - W)ᵀ).pseudoinverse *ᵥ b +ᵥ ((ℝ ∙ v : Submodule ℝ (n → ℝ)) : Set (n → ℝ)) := by
  rw [← setOf_affineFlow_eq_zero hW hv hb]
  ext z
  simp only [Function.mem_fixedPoints, Function.IsFixedPt, mem_ofPred_eq, transpose_sub,
    transpose_one, sub_mulVec, one_mulVec]
  constructor <;> intro h <;> linear_combination h

end Matrix

namespace ContinuousSystem

variable {n Y : Type*} [Fintype n] [DecidableEq n] {W : Matrix n n ℝ} {v b : n → ℝ}
  {s : ContinuousSystem (n → ℝ) Unit Y} {z : ℝ → n → ℝ}

open Matrix

/-- **Unbounded trajectories when `1ᵀ b ≠ 0`, continuous time**: if `W 1 = 1` and `1ᵀ b ≠ 0`,
every trajectory of `ż = -Lᵀ z + b`, `L = I - W`, on `[0, ∞)` is unbounded.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 6.30 (ii). -/
@[blueprint "ctds:lemma:affine-flow-systems:ii:unbounded-continuous"
  (title := "Unbounded trajectories of the affine flow")
  (statement := /-- Let $W \in \mathbb{R}^{n \times n}$ with $W \mathbb{1}_n = \mathbb{1}_n$,
    $L = I_n - W$, and $b \in \mathbb{R}^n$ with $\mathbb{1}_n^{\mathsf T} b \ne 0$.  Every
    trajectory $z$ on $[0, \infty)$ (\cref{def:continuousSystem-isTrajectoryOn}) of
    $\dot z = -L^{\mathsf T} z + b$ is unbounded.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~6.30~(ii). -/)
  (proof := /-- Since $\mathbb{1}_n^{\mathsf T} W^{\mathsf T} = (W \mathbb{1}_n)^{\mathsf T} =
    \mathbb{1}_n^{\mathsf T}$ and $L^{\mathsf T} = I_n - W^{\mathsf T}$, this is
    \cref{ctds:lemma:affine-averaging:ii:unbounded-continuous} for $W^{\mathsf T}$ and
    $v = \mathbb{1}_n$: the mass balance $\mathbb{1}_n^{\mathsf T} z(t) =
    \mathbb{1}_n^{\mathsf T} z(0) + t\, \mathbb{1}_n^{\mathsf T} b$ makes $z$ unbounded. -/)]
theorem IsTrajectoryOn.not_isBounded_affineFlow
    (hW : W *ᵥ 1 = 1)
    (hb : 1 ⬝ᵥ b ≠ 0)
    (hF : ∀ t z, s.F t z () = -((1 - W)ᵀ *ᵥ z) + b)
    (hz : s.IsTrajectoryOn (fun _ => ()) z (Ici 0)) :
    ¬ Bornology.IsBounded (z '' Ici 0) :=
  -- the averaging system of `Wᵀ` with `v = 1`: `1ᵀ Wᵀ = (W 1)ᵀ = 1ᵀ` and `Lᵀ = I - Wᵀ`
  IsTrajectoryOn.not_isBounded_affineAveraging (W := Wᵀ) (v := 1) (by rwa [vecMul_transpose]) hb
    (fun t z => by rw [hF, transpose_sub, transpose_one]) hz

/-- **Convergence when `1ᵀ b = 0`, continuous time**: for a row-stochastic `W` with `Wᵏ → 1 vᵀ`,
`vᵀ 1 = 1`, and `1ᵀ b = 0`, every trajectory of `ż = -Lᵀ z + b`, `L = I - W`, on `[0, ∞)`
converges to `(Lᵀ)† b + (1ᵀ z(0) - 1ᵀ (Lᵀ)† b) v`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 6.30 (iii). -/
@[blueprint "ctds:lemma:affine-flow-systems:iii:limit-continuous"
  (title := "Convergence of the affine flow")
  (statement := /-- Let $W \in \mathbb{R}^{n \times n}$ be row stochastic with
    $\lim_{k \to \infty} W^k = \mathbb{1}_n v^{\mathsf T}$ and $v^{\mathsf T} \mathbb{1}_n = 1$,
    let $L = I_n - W$, and let $b \in \mathbb{R}^n$ with $\mathbb{1}_n^{\mathsf T} b = 0$.  Every
    trajectory $z$ on $[0, \infty)$ (\cref{def:continuousSystem-isTrajectoryOn}) of
    $\dot z = -L^{\mathsf T} z + b$ converges to
    \[ z^\star = (L^{\mathsf T})^{\dagger} b + \bigl(\mathbb{1}_n^{\mathsf T} z(0) -
      \mathbb{1}_n^{\mathsf T} (L^{\mathsf T})^{\dagger} b\bigr) v, \]
    with $(L^{\mathsf T})^{\dagger}$ the Moore--Penrose pseudoinverse (\cref{def:pseudoinverse}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~6.30~(iii). -/)
  (proof := /-- As for \cref{ctds:lemma:affine-averaging:iii:limit-continuous}, transposed and
    in $\|\cdot\|_1$.  Regard the system on $\mathbb{R}^n$ with the norm $\|\cdot\|_1$; $z$ is
    still a trajectory (\cref{thm:continuousSystem-isTrajectoryOn-iff-vectorNorm}).  The norm
    $\|\cdot\|_1$ is polyhedral (\cref{ctds:ex:polyhedral-norms:l1}).  The field is affine,
    hence real analytic, and infinitesimally nonexpansive in $\|\cdot\|_1$
    (\cref{ctds:lemma:affine-flow-systems:i:continuous}).  Take $C = \mathbb{R}^n$: it is closed
    and forward invariant, and the system is forward complete since the field is globally
    Lipschitz (\cref{thm:continuousSystem-isForwardComplete-of-lipschitz},
    \cref{thm:continuousSystem-isForwardCompleteOn-iff-vectorNorm}).  It has an equilibrium
    (\cref{ctds:lemma:affine-flow-systems:iii:equilibria}).  By the analytic--polyhedral
    convergence theorem (\cref{ctds:thm:convergence:i}), $z(t)$ converges to an equilibrium
    $z^\star = (L^{\mathsf T})^{\dagger} b + \beta v$.  Since
    $\mathbb{1}_n^{\mathsf T} L^{\mathsf T} = \mathbb{0}_n^{\mathsf T}$ and
    $\mathbb{1}_n^{\mathsf T} b = 0$, the total mass $\mathbb{1}_n^{\mathsf T} z$ is conserved.
    Passing to the limit, $\mathbb{1}_n^{\mathsf T} (L^{\mathsf T})^{\dagger} b + \beta =
    \mathbb{1}_n^{\mathsf T} z(0)$, using $\mathbb{1}_n^{\mathsf T} v = 1$. -/)]
theorem IsTrajectoryOn.tendsto_affineFlow
    (hWs : W ∈ rowStochastic ℝ n)
    (hW : Tendsto (fun k : ℕ => W ^ k) atTop (𝓝 (vecMulVec 1 v)))
    (hv : v ⬝ᵥ 1 = 1)
    (hb : 1 ⬝ᵥ b = 0)
    (hF : ∀ t z, s.F t z () = -((1 - W)ᵀ *ᵥ z) + b)
    (hz : s.IsTrajectoryOn (fun _ => ()) z (Ici 0)) :
    Tendsto z atTop
      (𝓝 (((1 - W)ᵀ).pseudoinverse *ᵥ b +
        (1 ⬝ᵥ z 0 - 1 ⬝ᵥ (((1 - W)ᵀ).pseudoinverse *ᵥ b)) • v)) := by
  -- the total mass is conserved: `1ᵀ Lᵀ = (L 1)ᵀ = (1 - W 1)ᵀ = 0`
  refine IsTrajectoryOn.tendsto_of_conserved_dotProduct isPolyhedral_lpNorm_one
    (oneSidedLipschitz_affineFlow_nonpos hWs b) (setOf_affineFlow_eq_zero hW hv hb) ?_ hb
    (by rwa [dotProduct_comm]) hF hz
  rw [vecMul_transpose, sub_mulVec, one_mulVec, (mem_rowStochastic.1 hWs).2, sub_self]

end ContinuousSystem

namespace DiscreteSystem

variable {n Y : Type*} [Fintype n] [DecidableEq n] {W : Matrix n n ℝ} {v b : n → ℝ}
  {s : DiscreteSystem (n → ℝ) Unit Y} {z : ℕ → n → ℝ}

open Matrix

omit [DecidableEq n] in
/-- **Unbounded trajectories when `1ᵀ b ≠ 0`, discrete time**: if `W 1 = 1` and `1ᵀ b ≠ 0`,
every trajectory of `z(k+1) = Wᵀ z(k) + b` is unbounded.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 6.30 (ii). -/
@[blueprint "ctds:lemma:affine-flow-systems:ii:unbounded-discrete"
  (title := "Unbounded trajectories of the affine flow iteration")
  (statement := /-- Let $W \in \mathbb{R}^{n \times n}$ with $W \mathbb{1}_n = \mathbb{1}_n$
    and $b \in \mathbb{R}^n$ with $\mathbb{1}_n^{\mathsf T} b \ne 0$.  Every trajectory
    (\cref{def:discreteSystem-isTrajectory}) of $z(k+1) = W^{\mathsf T} z(k) + b$ is unbounded.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~6.30~(ii). -/)
  (proof := /-- Since $\mathbb{1}_n^{\mathsf T} W^{\mathsf T} = (W \mathbb{1}_n)^{\mathsf T} =
    \mathbb{1}_n^{\mathsf T}$, this is \cref{ctds:lemma:affine-averaging:ii:unbounded-discrete}
    for $W^{\mathsf T}$ and $v = \mathbb{1}_n$: the mass balance $\mathbb{1}_n^{\mathsf T} z(k)
    = \mathbb{1}_n^{\mathsf T} z(0) + k\, \mathbb{1}_n^{\mathsf T} b$ makes $z$ unbounded. -/)]
theorem IsTrajectory.not_isBounded_affineFlow
    (hW : W *ᵥ 1 = 1)
    (hb : 1 ⬝ᵥ b ≠ 0)
    (hF : ∀ k z, s.F k z () = Wᵀ *ᵥ z + b)
    (hz : s.IsTrajectory (fun _ => ()) z) :
    ¬ Bornology.IsBounded (range z) :=
  -- the averaging system of `Wᵀ` with `v = 1`: `1ᵀ Wᵀ = (W 1)ᵀ = 1ᵀ`
  IsTrajectory.not_isBounded_affineAveraging (W := Wᵀ) (v := 1) (by rwa [vecMul_transpose]) hb
    hF hz

/-- **Convergence when `1ᵀ b = 0`, discrete time**: if `Wᵏ → 1 vᵀ`, `vᵀ 1 = 1` and `1ᵀ b = 0`,
every trajectory of `z(k+1) = Wᵀ z(k) + b` converges to `(Lᵀ)† b + (1ᵀ z(0) - 1ᵀ (Lᵀ)† b) v`,
`L = I - W`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 6.30 (iii). -/
@[blueprint "ctds:lemma:affine-flow-systems:iii:limit-discrete"
  (title := "Convergence of the affine flow iteration")
  (statement := /-- Let $W \in \mathbb{R}^{n \times n}$ and $v \in \mathbb{R}^n$ with
    $\lim_{k \to \infty} W^k = \mathbb{1}_n v^{\mathsf T}$ and $v^{\mathsf T} \mathbb{1}_n = 1$,
    let $L = I_n - W$, and let $b \in \mathbb{R}^n$ with $\mathbb{1}_n^{\mathsf T} b = 0$.  Every
    trajectory (\cref{def:discreteSystem-isTrajectory}) of $z(k+1) = W^{\mathsf T} z(k) + b$
    converges to
    \[ z^\star = (L^{\mathsf T})^{\dagger} b + \bigl(\mathbb{1}_n^{\mathsf T} z(0) -
      \mathbb{1}_n^{\mathsf T} (L^{\mathsf T})^{\dagger} b\bigr) v, \]
    with $(L^{\mathsf T})^{\dagger}$ the Moore--Penrose pseudoinverse (\cref{def:pseudoinverse}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~6.30~(iii). -/)
  (proof := /-- Set $p = (L^{\mathsf T})^{\dagger} b$.  Since $\mathbb{1}_n^{\mathsf T} b = 0$,
    $b = L^{\mathsf T} y$ for some $y$ (\cref{lem:mem-range-one-sub-iff-of-tendsto-pow}, for
    $W^{\mathsf T}$), so $L^{\mathsf T} p = b$ (\cref{lem:mul-pseudoinverse-mul-self}): $p$ is a
    fixed point.  Then $z(k) - p =
    (W^{\mathsf T})^k (z(0) - p)$ by induction, and $(W^{\mathsf T})^k = (W^k)^{\mathsf T} \to
    v \mathbb{1}_n^{\mathsf T}$.  Taking the limit, $z(k) \to p + v\, \mathbb{1}_n^{\mathsf T}
    (z(0) - p)$, which is $z^\star$. -/)]
theorem IsTrajectory.tendsto_affineFlow
    (hW : Tendsto (fun k : ℕ => W ^ k) atTop (𝓝 (vecMulVec 1 v)))
    (hv : v ⬝ᵥ 1 = 1)
    (hb : 1 ⬝ᵥ b = 0)
    (hF : ∀ k z, s.F k z () = Wᵀ *ᵥ z + b)
    (hz : s.IsTrajectory (fun _ => ()) z) :
    Tendsto z atTop
      (𝓝 (((1 - W)ᵀ).pseudoinverse *ᵥ b +
        (1 ⬝ᵥ z 0 - 1 ⬝ᵥ (((1 - W)ᵀ).pseudoinverse *ᵥ b)) • v)) := by
  -- `(Wᵀ)ᵏ → v 1ᵀ` with `1ᵀ v = 1`, and `Lᵀ = I - Wᵀ`
  rw [transpose_sub, transpose_one]
  exact tendsto_of_tendsto_pow (tendsto_transpose_pow hW) (by rwa [dotProduct_comm]) hb
    fun k => (hz k).trans (hF k (z k))

end DiscreteSystem
