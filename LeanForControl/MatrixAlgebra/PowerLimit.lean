/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Real.Lemmas
public import Architect

/-!
# Matrices whose powers converge to a rank-one projector

Let `W ∈ ℝ^{n×n}` have powers converging to `u vᵀ`, with `vᵀ u = 1` (for a row-stochastic `W`,
`u = 1`).  The transposed matrix `Wᵀ` then satisfies the same with `u` and `v` exchanged, since
`(Wᵀ)ᵏ = (Wᵏ)ᵀ → v uᵀ`.  With `L = I - W`:

* `Matrix.vecMul_eq_self_of_tendsto_pow` — `vᵀ W = vᵀ`;
* `Matrix.ker_one_sub_of_tendsto_pow` — `ker L = span {u}`;
* `Matrix.mem_range_one_sub_iff_of_tendsto_pow` — `im L = ker vᵀ`: `d ∈ im L ↔ vᵀ d = 0`.
-/

@[expose] public section

open Filter Topology

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {W : Matrix n n ℝ} {u v : n → ℝ}

/-- If `Wᵏ → u vᵀ` with `vᵀ u = 1`, then `v` is a left eigenvector of `W` for the eigenvalue `1`:
`vᵀ W = vᵀ`. -/
@[blueprint "lem:vecMul-eq-self-of-tendsto-pow"
  (title := "The limit of the powers gives a left eigenvector")
  (latexEnv := "lemma")
  (statement := /-- Let $W \in \mathbb{R}^{n \times n}$ and $u, v \in \mathbb{R}^n$ with
    $\lim_{k \to \infty} W^k = u v^{\mathsf T}$ and $v^{\mathsf T} u = 1$.  Then
    $v^{\mathsf T} W = v^{\mathsf T}$. -/)
  (proof := /-- Passing to the limit in $W^{k+1} = W^k W$ gives
    $u v^{\mathsf T} W = u v^{\mathsf T}$.  Multiplying on the left by $v^{\mathsf T}$ and using
    $v^{\mathsf T} u = 1$ gives $v^{\mathsf T} W = v^{\mathsf T}$. -/)]
theorem vecMul_eq_self_of_tendsto_pow
    (hW : Tendsto (fun k : ℕ => W ^ k) atTop (𝓝 (vecMulVec u v)))
    (hvu : v ⬝ᵥ u = 1) :
    v ᵥ* W = v := by
  have h : vecMulVec u v = vecMulVec u v * W :=
    tendsto_nhds_unique (((tendsto_add_atTop_iff_nat 1).2 hW).congr fun k => pow_succ W k)
      (hW.mul_const W)
  rw [vecMulVec_mul] at h
  simpa [vecMul_vecMulVec, hvu] using (congrArg (v ᵥ* ·) h).symm

/-- If `Wᵏ → u vᵀ` with `vᵀ u = 1`, then `ker (I - W) = span {u}`. -/
@[blueprint "lem:ker-one-sub-of-tendsto-pow"
  (title := "The kernel of $I - W$ when the powers of $W$ converge")
  (latexEnv := "lemma")
  (statement := /-- Let $W \in \mathbb{R}^{n \times n}$ and $u, v \in \mathbb{R}^n$ with
    $\lim_{k \to \infty} W^k = u v^{\mathsf T}$ and $v^{\mathsf T} u = 1$, and set $L = I_n - W$.
    Then $\ker(L) = \operatorname{span}\{u\}$. -/)
  (proof := /-- Passing to the limit in $W^{k+1} = W W^k$ gives
    $W u v^{\mathsf T} = u v^{\mathsf T}$; multiplying on the right by $u$ and using
    $v^{\mathsf T} u = 1$ gives $W u = u$, so $u \in \ker(L)$.  Conversely, if $W x = x$, then
    $W^k x = x$ for every $k$, and in the limit
    $x = u (v^{\mathsf T} x) \in \operatorname{span}\{u\}$. -/)]
theorem ker_one_sub_of_tendsto_pow
    (hW : Tendsto (fun k : ℕ => W ^ k) atTop (𝓝 (vecMulVec u v)))
    (hvu : v ⬝ᵥ u = 1) :
    LinearMap.ker (1 - W).mulVecLin = ℝ ∙ u := by
  have h : vecMulVec u v = W * vecMulVec u v :=
    tendsto_nhds_unique (((tendsto_add_atTop_iff_nat 1).2 hW).congr fun k => pow_succ' W k)
      (hW.const_mul W)
  have hWu : W *ᵥ u = u := by
    rw [mul_vecMulVec] at h
    simpa [vecMulVec_mulVec, hvu] using (congrArg (· *ᵥ u) h).symm
  ext x
  simp only [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero,
    Submodule.mem_span_singleton]
  constructor
  · intro hx
    have hpow : ∀ k : ℕ, W ^ k *ᵥ x = x := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← mulVec_mulVec, ← hx, ih, hx]
    have hlim : Tendsto (fun k : ℕ => W ^ k *ᵥ x) atTop (𝓝 (vecMulVec u v *ᵥ x)) :=
      ((continuous_id.matrix_mulVec continuous_const).tendsto _).comp hW
    simp only [hpow, vecMulVec_mulVec, op_smul_eq_smul] at hlim
    exact ⟨v ⬝ᵥ x, (tendsto_nhds_unique tendsto_const_nhds hlim).symm⟩
  · rintro ⟨a, rfl⟩
    rw [mulVec_smul, hWu]

/-- If `Wᵏ → u vᵀ` with `vᵀ u = 1`, then `im (I - W) = ker vᵀ`. -/
@[blueprint "lem:mem-range-one-sub-iff-of-tendsto-pow"
  (title := "The image of $I - W$ when the powers of $W$ converge")
  (latexEnv := "lemma")
  (statement := /-- Let $W \in \mathbb{R}^{n \times n}$ and $u, v \in \mathbb{R}^n$ with
    $\lim_{k \to \infty} W^k = u v^{\mathsf T}$ and $v^{\mathsf T} u = 1$, and set $L = I_n - W$.
    Then $\operatorname{im}(L) = \ker(v^{\mathsf T})$: $d \in \operatorname{im}(L)$ if and only if
    $v^{\mathsf T} d = 0$. -/)
  (proof := /-- By \cref{lem:vecMul-eq-self-of-tendsto-pow}, $v^{\mathsf T} L = 0$, so
    $\operatorname{im}(L) \subseteq \ker(v^{\mathsf T})$.  By
    \cref{lem:ker-one-sub-of-tendsto-pow} and rank--nullity, $\operatorname{im}(L)$ has dimension
    $n - 1$, as does $\ker(v^{\mathsf T})$ since $v \ne 0$; so the two are equal. -/)]
theorem mem_range_one_sub_iff_of_tendsto_pow
    (hW : Tendsto (fun k : ℕ => W ^ k) atTop (𝓝 (vecMulVec u v)))
    (hvu : v ⬝ᵥ u = 1) {d : n → ℝ} :
    d ∈ LinearMap.range (1 - W).mulVecLin ↔ v ⬝ᵥ d = 0 := by
  -- the linear functional `d ↦ vᵀ d`
  let φ : (n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := (v ⬝ᵥ ·)
      map_add' := dotProduct_add v
      map_smul' := fun c x => dotProduct_smul c v x }
  have hle : LinearMap.range (1 - W).mulVecLin ≤ LinearMap.ker φ := by
    rintro _ ⟨x, rfl⟩
    simp [φ, dotProduct_sub, dotProduct_mulVec, vecMul_eq_self_of_tendsto_pow hW hvu]
  suffices LinearMap.range (1 - W).mulVecLin = LinearMap.ker φ by rw [this]; rfl
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hu : u ≠ 0 := by
    rintro rfl
    simp at hvu
  have hφ : LinearMap.range φ = ⊤ :=
    LinearMap.range_eq_top.2 fun t => ⟨t • u, by simp [φ, hvu]⟩
  have hL := LinearMap.finrank_range_add_finrank_ker (1 - W).mulVecLin
  have hv := LinearMap.finrank_range_add_finrank_ker φ
  rw [ker_one_sub_of_tendsto_pow hW hvu, finrank_span_singleton hu] at hL
  rw [hφ, finrank_top, Module.finrank_self] at hv
  omega

end Matrix
