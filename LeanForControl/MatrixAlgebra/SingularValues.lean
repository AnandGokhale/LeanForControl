/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Architect

/-!
# The smallest nonzero singular value

The singular values of a linear map `T` between finite-dimensional inner product spaces are
Mathlib's `LinearMap.singularValues`: the square roots of the eigenvalues of `T* T` in decreasing
order, the first `rank T` of them positive.  For a matrix `M`, they are those of
`Matrix.toEuclideanLin M`.

* `LinearMap.smallestNonzeroSingularValue` — the smallest positive singular value `σ` of `T`
  (`0` for `T = 0`); `LinearMap.smallestNonzeroSingularValue_pos` — it is positive for `T ≠ 0`.
* `LinearMap.smallestNonzeroSingularValue_mul_infDist_ker_le` — the error bound
  `σ dist(x, ker T) ≤ ‖T x‖`;
  `LinearMap.exists_norm_eq_smallestNonzeroSingularValue_mul_infDist_ker` — it holds with
  equality at a point outside `ker T`.
-/

@[expose] public section

open Module

namespace LinearMap

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **The smallest nonzero singular value** of `T`: its singular value of index `rank T - 1`,
the last positive one.  Junk value `0` for `T = 0`. -/
@[blueprint "def:smallestNonzeroSingularValue"
  (title := "Smallest nonzero singular value")
  (statement := /-- For a linear map $T$ between finite-dimensional inner product spaces, with
    singular values $\sigma_1 \ge \sigma_2 \ge \dots$ (the square roots of the eigenvalues of
    $T^{*}T$, in decreasing order) and rank $r$, the \emph{smallest nonzero singular value} of
    $T$ is $\sigma_r$; it is $0$ when $T = 0$. -/)]
noncomputable def smallestNonzeroSingularValue (T : E →ₗ[𝕜] F) : ℝ :=
  T.singularValues (finrank 𝕜 (range T) - 1)

variable (T : E →ₗ[𝕜] F)

/-- The smallest nonzero singular value of a nonzero linear map is positive. -/
@[blueprint "lem:smallestNonzeroSingularValue-pos"
  (title := "The smallest nonzero singular value is positive")
  (latexEnv := "lemma")
  (statement := /-- If $T \ne 0$, its smallest nonzero singular value
    (\cref{def:smallestNonzeroSingularValue}) is positive. -/)
  (proof := /-- The first $r = \operatorname{rank}(T)$ singular values are positive, and
    $r \ge 1$ since $T \ne 0$. -/)]
theorem smallestNonzeroSingularValue_pos (hT : T ≠ 0) : 0 < T.smallestNonzeroSingularValue := by
  have : finrank 𝕜 (range T) ≠ 0 := by simpa [Submodule.finrank_eq_zero, range_eq_bot] using hT
  exact T.singularValues_pos_iff_lt_finrank_range.mpr (by omega)

/-- `‖T v‖²` in the orthonormal eigenvector basis of `T* T`: the squared coordinates of `v`,
weighted by the squared singular values. -/
@[blueprint "lem:sq-norm-apply-eq-sum-singularValues"
  (title := "The norm of the image in the eigenvector basis")
  (latexEnv := "lemma")
  (statement := /-- Let $e_1, \dots, e_n$ be an orthonormal basis of eigenvectors of $T^{*}T$,
    with $T^{*}T e_i = \sigma_i^2 e_i$ and $\sigma_1 \ge \dots \ge \sigma_n$ the singular
    values of $T$.  For every $v$, $\|Tv\|^2 = \sum_{i} \sigma_i^2 |\langle e_i, v\rangle|^2$. -/)
  (proof := /-- $\|Tv\|^2 = \langle v, T^{*}Tv\rangle$; expand both arguments in the basis, where
    $T^{*}T$ multiplies the $i$-th coordinate by $\sigma_i^2$. -/)]
theorem sq_norm_apply_eq_sum_singularValues (v : E) :
    ‖T v‖ ^ 2 = ∑ i : Fin (finrank 𝕜 E), T.singularValues i ^ 2 *
      ‖(T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl).repr v i‖ ^ 2 := by
  set b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  rw [@norm_sq_eq_re_inner 𝕜, ← adjoint_inner_right, ← b.repr.inner_map_map, PiLp.inner_apply,
    map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← comp_apply, T.isSymmetric_adjoint_comp_self.eigenvectorBasis_apply_self_apply,
    T.sq_singularValues_fin rfl, RCLike.inner_apply, mul_assoc, RCLike.mul_conj]
  norm_cast

/-- **The error bound of the smallest nonzero singular value**: `T` moves `x` by at least
`σ dist(x, ker T)`. -/
@[blueprint "lem:smallestNonzeroSingularValue-mul-infDist-ker-le"
  (title := "The smallest nonzero singular value bounds the distance to the kernel")
  (latexEnv := "lemma")
  (statement := /-- Let $\sigma$ be the smallest nonzero singular value of $T$
    (\cref{def:smallestNonzeroSingularValue}).  For every $x$,
    \[ \sigma \operatorname{dist}(x, \ker T) \le \|Tx\|. \] -/)
  (proof := /-- Let $\Pi x$ be the orthogonal projection of $x$ onto $(\ker T)^{\perp}$, so that
    $Tx = T\Pi x$ and $\operatorname{dist}(x, \ker T) = \|\Pi x\|$.  The space $(\ker T)^{\perp}$
    is spanned by the orthonormal eigenvectors of $T^{*}T$ for its positive eigenvalues
    $\sigma_1^2 \ge \dots \ge \sigma_r^2$.  Expanding $\Pi x$ in them,
    $\|T\Pi x\|^2 = \langle T^{*}T\Pi x, \Pi x\rangle \ge \sigma_r^2 \|\Pi x\|^2$. -/)]
theorem smallestNonzeroSingularValue_mul_infDist_ker_le (x : E) :
    T.smallestNonzeroSingularValue * Metric.infDist x (ker T) ≤ ‖T x‖ := by
  set b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  set σ := T.smallestNonzeroSingularValue
  have hσ : 0 ≤ σ := T.singularValues_nonneg _
  -- `k` keeps the coordinates of `x` along the eigenvectors of zero singular value
  set k := b.repr.symm (WithLp.toLp 2 fun i ↦ if T.singularValues i = 0 then b.repr x i else 0)
  have hk : k ∈ ker T := by
    rw [mem_ker, ← norm_eq_zero, ← pow_eq_zero_iff two_ne_zero,
      sq_norm_apply_eq_sum_singularValues]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : T.singularValues i = 0 <;> simp [b, k, hi]
  have hdist : 0 ≤ σ * Metric.infDist x (ker T) := mul_nonneg hσ Metric.infDist_nonneg
  refine (pow_le_pow_iff_left₀ hdist (norm_nonneg _) two_ne_zero).mp ?_
  calc (σ * Metric.infDist x (ker T)) ^ 2
      ≤ (σ * ‖x - k‖) ^ 2 := by
        gcongr
        exact (Metric.infDist_le_dist_of_mem hk).trans_eq (dist_eq_norm _ _)
    _ = ∑ i, σ ^ 2 * ‖b.repr (x - k) i‖ ^ 2 := by
        rw [mul_pow, ← b.repr.norm_map, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    _ ≤ ∑ i : Fin (finrank 𝕜 E), T.singularValues i ^ 2 * ‖b.repr x i‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hi : T.singularValues i = 0
        · simp [k, hi]
        · have hlt := T.singularValues_pos_iff_lt_finrank_range.mp
            ((T.singularValues_pos_iff_ne_zero _).mpr hi)
          have : σ ≤ T.singularValues i := T.singularValues_antitone (by omega)
          simp only [k, map_sub, LinearIsometryEquiv.apply_symm_apply]
          gcongr
          simp [hi]
    _ = ‖T x‖ ^ 2 := (T.sq_norm_apply_eq_sum_singularValues x).symm

/-- **The error bound of the smallest nonzero singular value is sharp**: for `T ≠ 0` it holds with
equality at some point outside `ker T`. -/
@[blueprint "lem:exists-norm-eq-smallestNonzeroSingularValue-mul-infDist-ker"
  (title := "The singular-value error bound is sharp")
  (latexEnv := "lemma")
  (statement := /-- If $T \ne 0$, with smallest nonzero singular value $\sigma$
    (\cref{def:smallestNonzeroSingularValue}), there is $x \notin \ker T$ with
    $\|Tx\| = \sigma \operatorname{dist}(x, \ker T)$: the bound of
    \cref{lem:smallestNonzeroSingularValue-mul-infDist-ker-le} is attained. -/)
  (proof := /-- Take $x$ a unit eigenvector of $T^{*}T$ for the eigenvalue $\sigma^2 > 0$
    (\cref{lem:smallestNonzeroSingularValue-pos}).  It is orthogonal to $\ker T$, the eigenspace
    for $0$, so $\operatorname{dist}(x, \ker T) = \|x\| = 1$ and $x \notin \ker T$, and
    $\|Tx\|^2 = \langle T^{*}Tx, x\rangle = \sigma^2$. -/)]
theorem exists_norm_eq_smallestNonzeroSingularValue_mul_infDist_ker (hT : T ≠ 0) :
    ∃ x ∉ ker T, ‖T x‖ = T.smallestNonzeroSingularValue * Metric.infDist x (ker T) := by
  have hT' := T.isSymmetric_adjoint_comp_self
  set b := hT'.eigenvectorBasis rfl
  set σ := T.smallestNonzeroSingularValue
  have hσ : 0 < σ := T.smallestNonzeroSingularValue_pos hT
  -- the index `rank T - 1` of `σ`, as a coordinate of the eigenvector basis
  set j : Fin (finrank 𝕜 E) :=
    ⟨finrank 𝕜 (range T) - 1, lt_of_not_ge fun h ↦ hσ.ne' (T.singularValues_of_finrank_le h)⟩
  have heig : hT'.eigenvalues rfl j = σ ^ 2 := (T.sq_singularValues_fin rfl j).symm
  have hTx : ‖T (b j)‖ = σ := by
    refine (pow_left_inj₀ (norm_nonneg _) hσ.le two_ne_zero).mp ?_
    rw [sq_norm_apply_eq_sum_singularValues, b.repr_self]
    simp [apply_ite, j, σ, smallestNonzeroSingularValue]
  have hdist : Metric.infDist (b j) (ker T) = 1 := by
    refine le_antisymm ?_ ((Metric.le_infDist ⟨0, zero_mem _⟩).mpr fun k hk ↦ ?_)
    · simpa using Metric.infDist_le_dist_of_mem (x := b j) (zero_mem (ker T))
    -- `b j` is orthogonal to `ker T`, the eigenspace of `T* T` for `0`
    have hjk : inner 𝕜 (b j) k = 0 := by
      have := hT'.eigenvectorBasis_apply_self_apply rfl k j
      rw [comp_apply, mem_ker.mp hk, map_zero, map_zero, heig] at this
      rw [← b.repr_apply_apply]
      simpa [hσ.ne'] using this.symm
    refine (pow_le_pow_iff_left₀ zero_le_one dist_nonneg two_ne_zero).mp ?_
    rw [dist_eq_norm, @norm_sub_sq 𝕜, hjk, b.orthonormal.1 j]
    simp
  exact ⟨b j, fun h ↦ hσ.ne' (hTx ▸ by simp [mem_ker.mp h]), by rw [hTx, hdist, mul_one]⟩

end LinearMap
