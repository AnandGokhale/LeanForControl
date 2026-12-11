/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import ControlLib.Contraction.Semicontraction.Defs

/-!
# Seminorms

Invariant subspaces in orthonormal coordinates, orthogonal splits from an orthogonal matrix and
kernels in perpendicular coordinates, and the consensus projection; the basic properties of
seminorms (convexity, continuity, the reverse triangle inequality, kernel invariance); the
weighted, disagreement and max-min seminorms; norms by restriction and seminorms by projection;
and perpendicular projections: existence, uniqueness, symmetry, idempotence, self-adjointness,
the vectors they annihilate, the involution `(Kᗮ)ᗮ = K`, and the lower bound of a seminorm on the
perpendicular complement of its kernel.
-/

@[expose] public section

open Matrix Set Filter Topology VectorNorm
open scoped MatrixOrder

namespace Semicontraction

variable {ι κ κ₁ κ₂ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]

/-- With `K = image Vp`, the subspace `K` is `A`-invariant if and only if
`A_{⊥∥} = Vqᵀ A Vp = 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems*
(ed. 2), Section 11.2, item 4 after equation (11.2). -/
@[blueprint "ctds:sec:vector-subspaces:invariance"
  (title := "Invariant subspaces in orthonormal coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $[V_p\ V_q]$ be an orthogonal split (\cref{def:semicontraction-isOrthSplit})
    and $\mathcal{K} = \operatorname{image} V_p$.  For $A \in \mathbb{R}^{n \times n}$, the subspace
    $\mathcal{K}$ is $A$-invariant if and only if $A_{\perp\parallel} = V_q^\top A V_p = 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Section~11.2, item~4 after equation~(11.2). -/)
  (proof := /-- If $\mathcal{K}$ is invariant, $A V_p w \in \mathcal{K}$ is orthogonal to the
    columns of $V_q$.  Conversely, decompose $A V_p w$ with $V_p V_p^\top + V_q V_q^\top = I_n$.
    The $V_q$ component vanishes. -/)]
theorem invariant_iff_offBlock_eq_zero
    {Vp : Matrix ι κ₁ ℝ} {Vq : Matrix ι κ₂ ℝ}
    (hV : IsOrthSplit Vp Vq)
    (A : Matrix ι ι ℝ) :
    (∀ w, ∃ w', A *ᵥ (Vp *ᵥ w) = Vp *ᵥ w') ↔ Vqᵀ * A * Vp = 0 := by
  obtain ⟨-, -, hpq, hsum⟩ := hV
  have hqp : Vqᵀ * Vp = 0 := by
    rw [← transpose_transpose (Vqᵀ * Vp), transpose_mul, transpose_transpose, hpq, transpose_zero]
  constructor
  · intro h
    refine ext_iff_mulVec.2 fun w ↦ ?_
    obtain ⟨w', hw'⟩ := h w
    rw [zero_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hw', mulVec_mulVec, hqp, zero_mulVec]
  · intro h w
    have h2 : Vqᵀ *ᵥ (A *ᵥ (Vp *ᵥ w)) = 0 := by
      rw [mulVec_mulVec, mulVec_mulVec, h, zero_mulVec]
    refine ⟨Vpᵀ *ᵥ (A *ᵥ (Vp *ᵥ w)), ?_⟩
    calc A *ᵥ (Vp *ᵥ w) = (Vp * Vpᵀ + Vq * Vqᵀ) *ᵥ (A *ᵥ (Vp *ᵥ w)) := by rw [hsum, one_mulVec]
      _ = Vp *ᵥ (Vpᵀ *ᵥ (A *ᵥ (Vp *ᵥ w))) := by
        rw [add_mulVec, ← mulVec_mulVec _ Vq, h2, mulVec_zero, add_zero, ← mulVec_mulVec _ Vp]

/-- Splitting the columns of an orthogonal matrix `U` by a predicate gives an orthogonal split. -/
@[blueprint "lem:semicontraction-isOrthSplit-submatrix"
  (title := "Orthogonal splits from an orthogonal matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $U \in \mathbb{R}^{n \times n}$ satisfy $U^\top U = U U^\top = I_n$,
    and let $p$ be a predicate on the column indices. The columns of $U$ whose index satisfies
    $p$ and the remaining columns form an orthogonal split
    (\cref{def:semicontraction-isOrthSplit}). -/)
  (proof := /-- The blocks of $U^\top U = I_n$ give orthonormality of each group and
    orthogonality between the groups. Splitting the sum $U U^\top = \sum_k u_k u_k^\top$ over
    the two groups gives the completeness relation. -/)]
theorem isOrthSplit_submatrix {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1)
    (p : ι → Prop) [DecidablePred p] :
    IsOrthSplit (U.submatrix id (Subtype.val : {k // p k} → ι))
      (U.submatrix id (Subtype.val : {k // ¬ p k} → ι)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [transpose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, hU,
      submatrix_one _ Subtype.val_injective]
  · rw [transpose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, hU,
      submatrix_one _ Subtype.val_injective]
  · rw [transpose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, hU]
    refine Matrix.ext fun a b ↦ ?_
    rw [submatrix_apply, Matrix.zero_apply, one_apply_ne fun h : (a : ι) = b ↦ b.2 (h ▸ a.2)]
  · refine Matrix.ext fun i j ↦ ?_
    rw [← hU', Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [transpose_apply, submatrix_apply, id_eq]
    exact Fintype.sum_subtype_add_sum_subtype p fun k ↦ U i k * U j k

/-- For an orthonormal split `[Vp Vq]`, `Vqᵀ w = 0` if and only if `w ∈ image Vp`. -/
@[blueprint "lem:semicontraction-orthSplit-transpose-mulVec-eq-zero-iff"
  (title := "Kernel of the perpendicular coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $V_p \in \mathbb{R}^{n \times k_1}$ and
    $V_q \in \mathbb{R}^{n \times k_2}$ be such that $[V_p\ V_q]$ is orthonormal
    (\cref{def:semicontraction-isOrthSplit}). For $w \in \mathbb{R}^n$,
    $V_q^\top w = \mathbb{0}_{k_2}$ if and only if $w$ lies in the image of $V_p$. -/)
  (proof := /-- If $V_q^\top w = \mathbb{0}_{k_2}$, then
    $w = V_p V_p^\top w + V_q V_q^\top w = V_p V_p^\top w$. Conversely, $V_q^\top V_p = 0$. -/)]
theorem orthSplit_transpose_mulVec_eq_zero_iff
    {Vp : Matrix ι κ₁ ℝ} {Vq : Matrix ι κ₂ ℝ}
    (hV : IsOrthSplit Vp Vq)
    (w : ι → ℝ) :
    Vqᵀ *ᵥ w = 0 ↔ w ∈ LinearMap.range Vp.mulVecLin := by
  obtain ⟨-, -, hpq, hsum⟩ := hV
  have hqp : Vqᵀ * Vp = 0 := by
    rw [← transpose_transpose (Vqᵀ * Vp), transpose_mul, transpose_transpose, hpq, transpose_zero]
  constructor
  · intro h
    refine ⟨Vpᵀ *ᵥ w, ?_⟩
    rw [mulVecLin_apply]
    calc Vp *ᵥ (Vpᵀ *ᵥ w) = Vp *ᵥ (Vpᵀ *ᵥ w) + Vq *ᵥ (Vqᵀ *ᵥ w) := by
          rw [h, mulVec_zero, add_zero]
      _ = w := by rw [mulVec_mulVec, mulVec_mulVec, ← add_mulVec, hsum, one_mulVec]
  · rintro ⟨z, rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, hqp, zero_mulVec]

/-- For an orthonormal split `[Vp Vq]` and `S ≻ 0`, the kernel of `Vq S Vqᵀ` is `image Vp`. -/
@[blueprint "lem:semicontraction-orthSplit-mulVec-eq-zero-iff"
  (title := "Kernel of a weight in perpendicular coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $V_p \in \mathbb{R}^{n \times k_1}$ and
    $V_q \in \mathbb{R}^{n \times k_2}$ be such that $[V_p\ V_q]$ is orthonormal
    (\cref{def:semicontraction-isOrthSplit}), and let $S = S^\top \succ 0$ in
    $\mathbb{R}^{k_2 \times k_2}$. For $v \in \mathbb{R}^n$, $V_q S V_q^\top v = \mathbb{0}_n$ if
    and only if $v$ lies in the image of $V_p$. -/)
  (proof := /-- If $V_q S V_q^\top v = \mathbb{0}_n$, then $S V_q^\top v = \mathbb{0}_{k_2}$ since
    $V_q^\top V_q = I_{k_2}$, so $V_q^\top v = \mathbb{0}_{k_2}$ and
    $v = V_p V_p^\top v + V_q V_q^\top v = V_p V_p^\top v$. Conversely, $V_q^\top V_p = 0$. -/)]
theorem orthSplit_mulVec_eq_zero_iff
    {Vp : Matrix ι κ₁ ℝ} {Vq : Matrix ι κ₂ ℝ}
    (hV : IsOrthSplit Vp Vq)
    {S : Matrix κ₂ κ₂ ℝ}
    (hS : S.PosDef)
    (v : ι → ℝ) :
    (Vq * S * Vqᵀ) *ᵥ v = 0 ↔ v ∈ LinearMap.range Vp.mulVecLin := by
  obtain ⟨-, hqq, hpq, hsum⟩ := hV
  have hqp : Vqᵀ * Vp = 0 := by
    rw [← transpose_transpose (Vqᵀ * Vp), transpose_mul, transpose_transpose, hpq, transpose_zero]
  constructor
  · intro h
    have hS0 : Vqᵀ *ᵥ ((Vq * S * Vqᵀ) *ᵥ v) = 0 := by rw [h, mulVec_zero]
    rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hqq, Matrix.one_mul,
      ← mulVec_mulVec] at hS0
    have hz : Vqᵀ *ᵥ v = 0 := by
      by_contra hne
      have := hS.dotProduct_mulVec_pos hne
      rw [star_trivial, hS0, dotProduct_zero] at this
      exact lt_irrefl _ this
    refine ⟨Vpᵀ *ᵥ v, ?_⟩
    rw [mulVecLin_apply]
    calc Vp *ᵥ (Vpᵀ *ᵥ v) = Vp *ᵥ (Vpᵀ *ᵥ v) + Vq *ᵥ (Vqᵀ *ᵥ v) := by
          rw [hz, mulVec_zero, add_zero]
      _ = v := by rw [mulVec_mulVec, mulVec_mulVec, ← add_mulVec, hsum, one_mulVec]
  · rintro ⟨z, rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc, hqp, Matrix.mul_zero, zero_mulVec]

/-- With `kernel p = image Vp`, every vector `Vq w` is perpendicular to the kernel. -/
@[blueprint "lem:semicontraction-orthSplit-mulVec-mem-perp"
  (title := "The complementary block is perpendicular to the kernel")
  (latexEnv := "lemma")
  (statement := /-- Let $V_p \in \mathbb{R}^{n \times k_1}$ and
    $V_q \in \mathbb{R}^{n \times k_2}$ be such that $[V_p\ V_q]$ is orthonormal
    (\cref{def:semicontraction-isOrthSplit}), and let $p$ be a seminorm on $\mathbb{R}^n$ whose
    kernel (\cref{ctds:sec:seminorms:kernel}) is the image of $V_p$. Then
    $V_q w \in (\ker p)^\perp$ (\cref{def:semicontraction-perp}) for every
    $w \in \mathbb{R}^{k_2}$. -/)
  (proof := /-- For $z \in \mathbb{R}^{k_1}$, $(V_q w)^\top V_p z = w^\top V_q^\top V_p z = 0$,
    since $V_p^\top V_q = 0$. -/)]
theorem orthSplit_mulVec_mem_perp
    {p : Seminorm ℝ (ι → ℝ)} {Vp : Matrix ι κ₁ ℝ} {Vq : Matrix ι κ₂ ℝ}
    (hV : IsOrthSplit Vp Vq)
    (hker : kernel p = LinearMap.range Vp.mulVecLin)
    (w : κ₂ → ℝ) :
    Vq *ᵥ w ∈ perp (kernel p) := by
  intro v hv
  rw [hker] at hv
  obtain ⟨z, rfl⟩ := hv
  change (Vq *ᵥ w) ⬝ᵥ (Vp *ᵥ z) = 0
  rw [dotProduct_comm, ← dotProduct_transpose_mulVec, mulVec_mulVec,
    show Vqᵀ * Vp = 0 by rw [← transpose_transpose (Vqᵀ * Vp), transpose_mul,
      transpose_transpose, hV.2.2.1, transpose_zero], zero_mulVec, dotProduct_zero]

/-- The matrix `Πₙ = Iₙ - (1/n) 𝟙 𝟙ᵀ` is the orthogonal projection onto `span {𝟙}ᗮ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems*
(ed. 2), Section 11.2, the consensus example. -/
@[blueprint "ctds:sec:vector-subspaces:consensus:perp-proj"
  (title := "The consensus projection")
  (latexEnv := "lemma")
  (statement := /-- For $n \ge 1$, the matrix $\Pi_n = I_n - \frac{1}{n} \mathbb{1}_n
    \mathbb{1}_n^\top$ (\cref{def:laplacian-consensusProj}) is the orthogonal projection onto the
    perpendicular complement of the consensus space (\cref{def:semicontraction-isPerpProj},
    \cref{def:laplacian-consensusSpace}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Section~11.2. -/)
  (proof := /-- $\Pi_n x$ has zero sum (\cref{lem:laplacian-sum-consensusProj-mulVec}) and
    $x - \Pi_n x$ is a multiple of $\mathbb{1}_n$. -/)]
theorem consensusProj_isPerpProj
    [Nonempty ι] :
    IsPerpProj (consensusSpace ι) (consensusProj ι) := by
  refine fun v ↦ ⟨fun k hk ↦ ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hk
    rw [dotProduct_smul, dotProduct_one, sum_consensusProj_mulVec, smul_zero]
  · rw [consensusProj_mulVec, sub_sub_cancel]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

omit [DecidableEq ι] in
/-- A seminorm on `ℝⁿ` is bounded by a multiple of the sup norm. -/
@[blueprint "lem:semicontraction-seminorm-le-mul-norm"
  (title := "Seminorms are bounded by the sup norm")
  (latexEnv := "lemma")
  (statement := /-- For every seminorm $\|\cdot\|$ on $\mathbb{R}^n$ there is $C \ge 0$ with
    $\|x\| \le C \|x\|_\infty$ for all $x$. -/)
  (proof := /-- Expand $x = \sum_i x_i e_i$ and take $C = \sum_i \|e_i\|$. -/)]
theorem seminorm_le_mul_norm (p : Seminorm ℝ (ι → ℝ)) :
    ∃ C, 0 ≤ C ∧ ∀ x, p x ≤ C * ‖x‖ := by
  classical
  refine ⟨∑ i, p (Pi.single i 1), Finset.sum_nonneg fun i _ ↦ apply_nonneg _ _, fun x ↦ ?_⟩
  have hx : x = ∑ i, x i • (Pi.single i 1 : ι → ℝ) := by
    ext j
    simp [Pi.single_apply]
  calc p x = p (∑ i, x i • (Pi.single i 1 : ι → ℝ)) := by rw [← hx]
    _ ≤ ∑ i, p (x i • (Pi.single i 1 : ι → ℝ)) :=
        Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _
    _ = ∑ i, |x i| * p (Pi.single i 1) := by simp [map_smul_eq_mul]
    _ ≤ ∑ i, ‖x‖ * p (Pi.single i 1) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
          (by simpa using norm_le_pi_norm x i) (apply_nonneg _ _)
    _ = (∑ i, p (Pi.single i 1)) * ‖x‖ := by rw [← Finset.mul_sum, mul_comm]

omit [Fintype ι] [DecidableEq ι] in
/-- A seminorm on `ℝⁿ` is convex.

Reference: Bullo, *Contraction Theory for Dynamical Systems*
(ed. 2), Section 11.3, property 2 after Definition 11.1. -/
@[blueprint "ctds:sec:seminorms:convex"
  (title := "Seminorms are convex")
  (latexEnv := "lemma")
  (statement := /-- Every seminorm on $\mathbb{R}^n$ is convex.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Section~11.3. -/)
  (proof := /-- Convexity follows from subadditivity and homogeneity. -/)]
theorem seminorm_convexOn
    (p : Seminorm ℝ (ι → ℝ)) :
    ConvexOn ℝ univ p :=
  p.convexOn

omit [Fintype ι] [DecidableEq ι] in
/-- A seminorm on `ℝⁿ` is continuous.

Reference: Bullo, *Contraction Theory for Dynamical Systems*
(ed. 2), Section 11.3, property 2 after Definition 11.1. -/
@[blueprint "ctds:sec:seminorms:continuous"
  (title := "Seminorms are continuous")
  (latexEnv := "lemma")
  (statement := /-- Every seminorm on $\mathbb{R}^n$ is continuous.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Section~11.3. -/)
  (proof := /-- By \cref{lem:semicontraction-seminorm-le-mul-norm} a seminorm is Lipschitz with
    respect to $\|\cdot\|_\infty$. -/)]
theorem seminorm_continuous [Finite ι]
    (p : Seminorm ℝ (ι → ℝ)) :
    Continuous p := by
  have := Fintype.ofFinite ι
  obtain ⟨C, hC0, hC⟩ := seminorm_le_mul_norm p
  refine (LipschitzWith.of_dist_le_mul (K := ⟨C, hC0⟩) fun x y ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  exact (abs_sub_map_le_sub p x y).trans (hC _)

omit [Fintype ι] [DecidableEq ι] in
/-- Reverse triangle inequality for the sum: `p (v + w) ≥ |p v - p w|`.

Reference: Bullo, *Contraction Theory for Dynamical Systems*
(ed. 2), Section 11.3, property 4 after Definition 11.1. -/
@[blueprint "ctds:fact:seminorm:add"
  (title := "Reverse triangle inequality for the sum")
  (latexEnv := "lemma")
  (statement := /-- For every seminorm $\|\cdot\|$ on $\mathbb{R}^n$ and $v, w \in \mathbb{R}^n$,
    $\|v + w\| \ge \bigl|\|v\| - \|w\|\bigr|$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Section~11.3. -/)
  (proof := /-- Apply \cref{ctds:fact:seminorm:sub} to $v$ and $-w$, and use
    $\|{-w}\| = \|w\|$. -/)]
theorem seminorm_abs_sub_le_add
    (p : Seminorm ℝ (ι → ℝ))
    (v w : ι → ℝ) :
    |p v - p w| ≤ p (v + w) := by
  simpa using abs_sub_map_le_sub p v (-w)

omit [Fintype ι] [DecidableEq ι] in
/-- Reverse triangle inequality for the difference: `p (v - w) ≥ |p v - p w|`.

Reference: Bullo, *Contraction Theory for Dynamical Systems*
(ed. 2), Section 11.3, property 4 after Definition 11.1. -/
@[blueprint "ctds:fact:seminorm:sub"
  (title := "Reverse triangle inequality for the difference")
  (latexEnv := "lemma")
  (statement := /-- For every seminorm $\|\cdot\|$ on $\mathbb{R}^n$ and $v, w \in \mathbb{R}^n$,
    $\|v - w\| \ge \bigl|\|v\| - \|w\|\bigr|$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Section~11.3. -/)
  (proof := /-- The triangle inequality applied to $v = (v - w) + w$ and to
    $w = (w - v) + v$. -/)]
theorem seminorm_abs_sub_le_sub
    (p : Seminorm ℝ (ι → ℝ))
    (v w : ι → ℝ) :
    |p v - p w| ≤ p (v - w) :=
  abs_sub_map_le_sub p v w

omit [Fintype ι] [DecidableEq ι] in
/-- Kernel invariance: `p (v + w) = p v` for `w` in the kernel.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (11.3). -/
@[blueprint "ctds:eq:seminorm:kernel-invariance:add"
  (title := "Kernel invariance")
  (latexEnv := "lemma")
  (statement := /-- For a seminorm $\|\cdot\|$ on $\mathbb{R}^n$, $\|v + w\| = \|v\|$ for every
    $v \in \mathbb{R}^n$ and every $w \in \ker \|\cdot\|$ (\cref{ctds:sec:seminorms:kernel}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), equation~(11.3). -/)
  (proof := /-- The triangle inequality gives $\|v + w\| \le \|v\| + \|w\| = \|v\|$ and
    $\|v\| \le \|v + w\| + \|{-w}\| = \|v + w\|$. -/)]
theorem apply_add_of_mem_kernel
    (p : Seminorm ℝ (ι → ℝ))
    (v : ι → ℝ)
    {w : ι → ℝ}
    (hw : w ∈ kernel p) :
    p (v + w) = p v := by
  have hw' : p w = 0 := hw
  refine le_antisymm ((map_add_le_add p v w).trans (by rw [hw', add_zero])) ?_
  calc p v = p ((v + w) + -w) := by rw [add_neg_cancel_right]
    _ ≤ p (v + w) + p (-w) := map_add_le_add p _ _
    _ = p (v + w) := by rw [map_neg_eq_map, hw', add_zero]

omit [DecidableEq ι] in
/-- Kernel invariance in projected form: `p (Π⊥ v) = p v`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (11.3). -/
@[blueprint "ctds:eq:seminorm:kernel-invariance:proj"
  (title := "Kernel invariance, projected form")
  (latexEnv := "lemma")
  (statement := /-- Let $\|\cdot\|$ be a seminorm on $\mathbb{R}^n$ and let $\Pi$ be the orthogonal
    projection onto $(\ker \|\cdot\|)^\perp$ (\cref{ctds:sec:seminorms:kernel},
    \cref{def:semicontraction-isPerpProj}).  Then $\|\Pi v\| = \|v\|$ for every
    $v \in \mathbb{R}^n$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), equation~(11.3). -/)
  (proof := /-- Apply \cref{ctds:eq:seminorm:kernel-invariance:add} to $\Pi v$ and
    $w = v - \Pi v \in \ker \|\cdot\|$. -/)]
theorem apply_mulVec_of_isPerpProj
    {p : Seminorm ℝ (ι → ℝ)} {Pr : Matrix ι ι ℝ}
    (hPr : IsPerpProj (kernel p) Pr)
    (v : ι → ℝ) :
    p (Pr *ᵥ v) = p v := by
  simpa using (apply_add_of_mem_kernel p (Pr *ᵥ v) (hPr v).2).symm

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- The map `v ↦ q (R v)` is a seminorm for every seminorm `q` on `ℝᵐ` and `R ∈ ℝ^{m×n}`
(Mathlib's `Seminorm.comp`).  For a norm `N`, it is a norm exactly when `rank R = n`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 11.2(i). -/
@[blueprint "ctds:exa:seminorms:i"
  (title := "Weighted seminorms")
  (latexEnv := "example")
  (statement := /-- Let $\|\cdot\|$ be a norm on $\mathbb{R}^m$ and $R \in \mathbb{R}^{m \times n}$.
    The seminorm $v \mapsto \|R v\|$ has kernel $\{0\}$ (\cref{ctds:sec:seminorms:kernel}), that
    is, it is a norm, if and only if $\operatorname{rank} R = n$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Example~11.2 (i). -/)
  (proof := /-- The kernel of $v \mapsto \|R v\|$ is $\ker R$, and $\dim \ker R = n -
    \operatorname{rank} R$ by rank-nullity. -/)]
theorem weightedSeminorm_kernel
    (N : VectorNorm ℝ (κ → ℝ))
    (R : Matrix κ ι ℝ) :
    kernel (N.toSeminorm.comp R.mulVecLin) = ⊥ ↔ R.rank = Fintype.card ι := by
  have hker : kernel (N.toSeminorm.comp R.mulVecLin) = LinearMap.ker R.mulVecLin := by
    ext v
    change N (R *ᵥ v) = 0 ↔ R *ᵥ v = 0
    exact map_eq_zero_iff_eq_zero N
  rw [hker, Matrix.rank, ← Submodule.finrank_eq_zero]
  have := LinearMap.finrank_range_add_finrank_ker R.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at this
  constructor <;> intro h <;> omega

/-- The disagreement seminorm `‖x‖_{2,Πₙ} = ‖Πₙ x‖₂` equals
`((1/(2n)) Σᵢⱼ (xᵢ - xⱼ)²)^{1/2}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 11.2(ii). -/
@[blueprint "ctds:exa:seminorms:ii:formula"
  (title := "The disagreement seminorm as a sum of squared differences")
  (latexEnv := "example")
  (statement := /-- For $n \ge 1$ and $x \in \mathbb{R}^n$, the disagreement seminorm
    (\cref{ctds:exa:seminorms:ii:disagreement}) satisfies
    \[ \|x\|_{2,\Pi_n} = \Bigl(\frac{1}{2n} \sum_{i,j} (x_i - x_j)^2\Bigr)^{1/2}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Example~11.2 (ii). -/)
  (proof := /-- Expand $\|\Pi_n x\|_2^2$ with \cref{lem:laplacian-consensusProj-mulVec} and
    $\sum_{i,j} (x_i - x_j)^2 = 2n \sum_i x_i^2 - 2 (\sum_i x_i)^2$. -/)]
theorem disagreement_eq_sqrt
    [Nonempty ι]
    (x : ι → ℝ) :
    disagreement ι x = Real.sqrt ((2 * Fintype.card ι : ℝ)⁻¹ * ∑ i, ∑ j, (x i - x j) ^ 2) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [disagreement_apply, lpNorm_two_apply, consensusProj_mulVec]
  congr 1
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Real.norm_eq_abs,
    sq_abs]
  have expand : ∑ i, ∑ j, (x i - x j) ^ 2 =
      2 * (Fintype.card ι : ℝ) * ∑ i, x i ^ 2 - 2 * (∑ i, x i) ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [expand]
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  field_simp
  ring

/-- The kernel of the disagreement seminorm is `span {𝟙}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 11.2. -/
@[blueprint "ctds:exa:seminorms:ii:kernel"
  (title := "Kernel of the disagreement seminorm")
  (latexEnv := "example")
  (statement := /-- For $n \ge 1$, the kernel (\cref{ctds:sec:seminorms:kernel}) of the
    disagreement seminorm (\cref{ctds:exa:seminorms:ii:disagreement}) is the consensus space
    (\cref{def:laplacian-consensusSpace}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Example~11.2. -/)
  (proof := /-- The kernel consists of the $x$ with $\Pi_n x = 0$
    (\cref{lem:laplacian-consensusProj-mulVec}), that is, $x$ a multiple of
    $\mathbb{1}_n$. -/)]
theorem kernel_disagreement
    [Nonempty ι] :
    kernel (disagreement ι) = consensusSpace ι := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  ext x
  rw [mem_kernel_iff, disagreement_apply, map_eq_zero_iff_eq_zero, consensusProj_mulVec,
    sub_eq_zero, consensusSpace, Submodule.mem_span_singleton]
  constructor
  · intro h
    exact ⟨_, h.symm⟩
  · rintro ⟨a, rfl⟩
    ext i
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp

omit [DecidableEq ι] in
/-- The max-min function is the largest difference of two entries: it bounds every difference
`x i - x j`, and it equals one of them. -/
@[blueprint "lem:semicontraction-maxmin-spec"
  (title := "The max-min function is the largest difference of entries")
  (latexEnv := "lemma")
  (statement := /-- For $n \ge 1$ and $x \in \mathbb{R}^n$, the max-min function
    (\cref{ctds:eq:maxmin-seminorm}) satisfies $x_i - x_j \le \max_k x_k - \min_k x_k$ for all
    $i, j$, with equality for some $i, j$. -/)
  (proof := /-- Every entry lies between the minimum and the maximum, and both are attained. -/)]
theorem maxmin_spec [Nonempty ι] (x : ι → ℝ) :
    (∀ i j, x i - x j ≤ maxmin x) ∧ ∃ i j, maxmin x = x i - x j := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
  refine ⟨fun k l ↦ sub_le_sub (Finset.le_sup' x (Finset.mem_univ k))
    (Finset.inf'_le x (Finset.mem_univ l)), i, j, ?_⟩
  rw [maxmin, hi, hj]

omit [DecidableEq ι] in
/-- The max-min function is at most `c` exactly when every difference of entries is. -/
@[blueprint "lem:semicontraction-maxmin-le-iff"
  (title := "Upper bounds on the max-min function")
  (latexEnv := "lemma")
  (statement := /-- For $n \ge 1$, $x \in \mathbb{R}^n$ and $c \in \mathbb{R}$,
    $\max_k x_k - \min_k x_k \le c$ if and only if $x_i - x_j \le c$ for all $i, j$
    (\cref{ctds:eq:maxmin-seminorm}). -/)
  (proof := /-- The max-min function is the largest difference of two entries
    (\cref{lem:semicontraction-maxmin-spec}). -/)]
theorem maxmin_le_iff [Nonempty ι] (x : ι → ℝ) (c : ℝ) :
    maxmin x ≤ c ↔ ∀ i j, x i - x j ≤ c := by
  obtain ⟨h1, i, j, h2⟩ := maxmin_spec x
  exact ⟨fun h k l ↦ (h1 k l).trans h, fun h ↦ h2 ▸ h i j⟩

omit [DecidableEq ι] in
/-- The max-min function is a seminorm with kernel `span {𝟙}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 11.2(iii). -/
@[blueprint "ctds:exa:seminorms:iii"
  (title := "The max-min seminorm")
  (latexEnv := "example")
  (statement := /-- For $n \ge 1$, the max-min function (\cref{ctds:eq:maxmin-seminorm}) is a
    seminorm on $\mathbb{R}^n$, and its kernel (\cref{ctds:sec:seminorms:kernel}) is the consensus
    space (\cref{def:laplacian-consensusSpace}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Example~11.2 (iii). -/)
  (proof := /-- The max-min function is the largest difference $x_i - x_j$ of two entries
    (\cref{lem:semicontraction-maxmin-spec}), which is subadditive and absolutely homogeneous
    (\cref{lem:semicontraction-maxmin-le-iff}).  It vanishes exactly when all entries are
    equal. -/)]
theorem maxminSeminorm
    [Nonempty ι] :
    ∃ s : Seminorm ℝ (ι → ℝ), ⇑s = maxmin ∧ kernel s = consensusSpace ι := by
  refine ⟨Seminorm.of maxmin (fun x y ↦ ?_) (fun a x ↦ ?_), rfl, ?_⟩
  · obtain ⟨-, i, j, h⟩ := maxmin_spec (x + y)
    rw [h]
    have := (maxmin_spec x).1 i j
    have := (maxmin_spec y).1 i j
    simp only [Pi.add_apply]
    linarith
  · obtain ⟨hx, i, j, h⟩ := maxmin_spec x
    rw [Real.norm_eq_abs]
    refine le_antisymm ((maxmin_le_iff _ _).2 fun k l ↦ ?_) ?_
    · have h1 := hx k l
      have h2 := hx l k
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub]
      calc a * (x k - x l) ≤ |a| * |x k - x l| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ |a| * maxmin x := mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, h1⟩) (abs_nonneg a)
    · have hs := (maxmin_spec (a • x)).1
      rcases le_total 0 a with ha | ha
      · have := hs i j
        simp only [Pi.smul_apply, smul_eq_mul] at this
        rw [abs_of_nonneg ha, h]
        linarith [mul_sub a (x i) (x j)]
      · have := hs j i
        simp only [Pi.smul_apply, smul_eq_mul] at this
        rw [abs_of_nonpos ha, h]
        linarith [mul_sub a (x j) (x i)]
  · ext x
    change maxmin x = 0 ↔ x ∈ consensusSpace ι
    rw [consensusSpace, Submodule.mem_span_singleton]
    obtain ⟨hx, i, j, h⟩ := maxmin_spec x
    constructor
    · intro h0
      refine ⟨x i, funext fun k ↦ ?_⟩
      have := hx k i
      have := hx i k
      simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      linarith
    · rintro ⟨a, rfl⟩
      simp [h]

omit [DecidableEq ι] in
/-- Norm by restriction: a seminorm is positive definite on the perpendicular complement of its
kernel.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.3(i). -/
@[blueprint "ctds:lemma:seminorm-norm:restriction"
  (title := "Norm by restriction")
  (latexEnv := "lemma")
  (statement := /-- A seminorm $\|\cdot\|$ on $\mathbb{R}^n$ is a norm on $(\ker \|\cdot\|)^\perp$:
    if $w \in (\ker \|\cdot\|)^\perp$ and $\|w\| = 0$, then $w = 0$
    (\cref{ctds:sec:seminorms:kernel}, \cref{def:semicontraction-perp}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.3 (i). -/)
  (proof := /-- Such a $w$ lies in $\ker \|\cdot\|$ and in its perpendicular complement, so
    $w^\top w = 0$. -/)]
theorem eq_zero_of_mem_perp_kernel
    (p : Seminorm ℝ (ι → ℝ))
    {w : ι → ℝ}
    (hw : w ∈ perp (kernel p))
    (h0 : p w = 0) :
    w = 0 := by
  exact eq_zero_of_mem_of_mem_perp h0 hw

omit [DecidableEq ι] in
/-- Seminorm by projection: a norm `N` on `Kᗮ` defines the seminorm `v ↦ N (Π⊥ v)` with
kernel `K`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.3(ii). -/
@[blueprint "ctds:lemma:seminorm-norm:projection"
  (title := "Seminorm by projection")
  (latexEnv := "lemma")
  (statement := /-- Let $\mathcal{K} \subseteq \mathbb{R}^n$ be a subspace, $\Pi$ the orthogonal
    projection onto $\mathcal{K}^\perp$ (\cref{def:semicontraction-isPerpProj}), and $N$ a norm on
    $\mathcal{K}^\perp$, that is, a function that is absolutely homogeneous, subadditive and
    positive definite on $\mathcal{K}^\perp$.  Then $v \mapsto N(\Pi v)$ is a seminorm on
    $\mathbb{R}^n$ with kernel $\mathcal{K}$ (\cref{ctds:sec:seminorms:kernel}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.3 (ii). -/)
  (proof := /-- Homogeneity and subadditivity pass through the linear map $\Pi$.  $N(\Pi v) = 0$ if
    and only if $\Pi v = 0$, that is, $v \in \mathcal{K}$. -/)]
theorem seminorm_of_perpNorm
    {K : Submodule ℝ (ι → ℝ)} {Pr : Matrix ι ι ℝ} {N : (ι → ℝ) → ℝ}
    (hPr : IsPerpProj K Pr)
    (hhom : ∀ (a : ℝ), ∀ w ∈ perp K, N (a • w) = |a| * N w)
    (hadd : ∀ v ∈ perp K, ∀ w ∈ perp K, N (v + w) ≤ N v + N w)
    (hdef : ∀ w ∈ perp K, N w = 0 → w = 0) :
    ∃ s : Seminorm ℝ (ι → ℝ), (∀ v, s v = N (Pr *ᵥ v)) ∧ kernel s = K := by
  have hN0 : N 0 = 0 := by simpa using hhom 0 0 (perp K).zero_mem
  refine ⟨Seminorm.of (fun v ↦ N (Pr *ᵥ v)) (fun v w ↦ ?_) (fun a v ↦ ?_), fun v ↦ rfl, ?_⟩
  · simp only [mulVec_add]
    exact hadd _ (hPr v).1 _ (hPr w).1
  · simp only [mulVec_smul, Real.norm_eq_abs]
    exact hhom a _ (hPr v).1
  · ext v
    change N (Pr *ᵥ v) = 0 ↔ v ∈ K
    constructor
    · intro h
      have : Pr *ᵥ v = 0 := hdef _ (hPr v).1 h
      simpa [this] using (hPr v).2
    · intro hv
      have hK : Pr *ᵥ v ∈ K := by simpa using K.sub_mem hv (hPr v).2
      rw [eq_zero_of_mem_of_mem_perp hK (hPr v).1, hN0]

omit [DecidableEq ι] in
/-- Every subspace has an orthogonal projection onto its perpendicular complement. -/
@[blueprint "lem:semicontraction-exists-isPerpProj"
  (title := "Existence of perpendicular projections")
  (latexEnv := "lemma")
  (statement := /-- Every subspace $\mathcal{K} \subseteq \mathbb{R}^n$ has an orthogonal projection
    onto $\mathcal{K}^\perp$ (\cref{def:semicontraction-isPerpProj}). -/)
  (proof := /-- Take $\Pi = I_n - P$ with $P$ the orthogonal projection onto $\mathcal{K}$ in the
    Euclidean space $\mathbb{R}^n$. -/)]
theorem exists_isPerpProj
    (K : Submodule ℝ (ι → ℝ)) :
    ∃ Pr : Matrix ι ι ℝ, IsPerpProj K Pr := by
  classical
  let e := WithLp.linearEquiv 2 ℝ (ι → ℝ)
  let K' : Submodule ℝ (EuclideanSpace ℝ ι) := K.map e.symm.toLinearMap
  let g : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    e.toLinearMap ∘ₗ K'.starProjection.toLinearMap ∘ₗ e.symm.toLinearMap
  have hg : ∀ v, g v ∈ K := fun v ↦ by
    obtain ⟨k, hk, hk'⟩ := Submodule.mem_map.1 (K'.starProjection_apply_mem (e.symm v))
    have : g v = k := by
      simpa [g] using (congrArg e hk').symm
    rw [this]
    exact hk
  have hperp : ∀ v, ∀ k ∈ K, (v - g v) ⬝ᵥ k = 0 := fun v k hk ↦ by
    have h := (Submodule.mem_orthogonal _ _).1 (K'.sub_starProjection_mem_orthogonal (e.symm v))
      (e.symm k) (Submodule.mem_map_of_mem hk)
    have h2 : e.symm v - K'.starProjection (e.symm v) = e.symm (v - g v) := by
      simp [g, map_sub]
    rw [h2] at h
    simpa [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using h
  refine ⟨1 - LinearMap.toMatrix' g, fun v ↦ ⟨?_, ?_⟩⟩
  · rw [sub_mulVec, one_mulVec, LinearMap.toMatrix'_mulVec]
    exact fun k hk ↦ hperp v k hk
  · rw [sub_mulVec, one_mulVec, LinearMap.toMatrix'_mulVec, sub_sub_cancel]
    exact hg v

omit [DecidableEq ι] in
/-- The orthogonal projection onto `Kᗮ` fixes `Kᗮ` and annihilates `K`. -/
@[blueprint "lem:semicontraction-isPerpProj-mulVec-eq"
  (title := "Perpendicular projections fix the complement")
  (latexEnv := "lemma")
  (statement := /-- If $\Pi$ is the orthogonal projection onto $\mathcal{K}^\perp$
    (\cref{def:semicontraction-isPerpProj}), then $\Pi v = v$ for $v \in \mathcal{K}^\perp$ and
    $\Pi v = 0$ for $v \in \mathcal{K}$. -/)
  (proof := /-- In both cases the vector $v - \Pi v$, respectively $\Pi v$, lies in $\mathcal{K}$
    and in $\mathcal{K}^\perp$, hence vanishes. -/)]
theorem IsPerpProj.mulVec_eq
    {K : Submodule ℝ (ι → ℝ)} {Pr : Matrix ι ι ℝ}
    (hPr : IsPerpProj K Pr) :
    (∀ v ∈ perp K, Pr *ᵥ v = v) ∧ ∀ v ∈ K, Pr *ᵥ v = 0 := by
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · have h1 : v - Pr *ᵥ v ∈ perp K := (perp K).sub_mem hv (hPr v).1
    exact (sub_eq_zero.1 (eq_zero_of_mem_of_mem_perp (hPr v).2 h1)).symm
  · have h1 : Pr *ᵥ v ∈ K := by simpa using K.sub_mem hv (hPr v).2
    exact eq_zero_of_mem_of_mem_perp h1 (hPr v).1

omit [DecidableEq ι] in
/-- The orthogonal projection onto `Kᗮ` is unique. -/
@[blueprint "lem:semicontraction-isPerpProj-unique"
  (title := "Perpendicular projections are unique")
  (latexEnv := "lemma")
  (statement := /-- If $\Pi$ and $Q$ are orthogonal projections onto $\mathcal{K}^\perp$
    (\cref{def:semicontraction-isPerpProj}), then $Q = \Pi$. -/)
  (proof := /-- For every $v$, the vector $Q v - \Pi v$ lies in
    $\mathcal{K} \cap \mathcal{K}^\perp = \{0\}$. -/)]
theorem IsPerpProj.unique
    {K : Submodule ℝ (ι → ℝ)} {Pr Q : Matrix ι ι ℝ}
    (hPr : IsPerpProj K Pr) (hQ : IsPerpProj K Q) :
    Q = Pr := by
  refine ext_iff_mulVec.2 fun v ↦ ?_
  have h1 : Q *ᵥ v - Pr *ᵥ v ∈ perp K := (perp K).sub_mem (hQ v).1 (hPr v).1
  have h2 : Q *ᵥ v - Pr *ᵥ v ∈ K := by simpa using K.sub_mem (hPr v).2 (hQ v).2
  exact sub_eq_zero.1 (eq_zero_of_mem_of_mem_perp h2 h1)

omit [DecidableEq ι] in
/-- The orthogonal projection onto `Kᗮ` is symmetric. -/
@[blueprint "lem:semicontraction-isPerpProj-symm"
  (title := "Perpendicular projections are symmetric")
  (latexEnv := "lemma")
  (statement := /-- The orthogonal projection $\Pi$ onto $\mathcal{K}^\perp$
    (\cref{def:semicontraction-isPerpProj}) satisfies $\Pi^\top = \Pi$. -/)
  (proof := /-- For all $u, v$,
    $u^\top \Pi v = (\Pi u)^\top \Pi v = (\Pi u)^\top v$, since $u - \Pi u \in \mathcal{K}$ and
    $v - \Pi v \in \mathcal{K}$ are orthogonal to $\mathcal{K}^\perp$. -/)]
theorem IsPerpProj.transpose_eq
    {K : Submodule ℝ (ι → ℝ)} {Pr : Matrix ι ι ℝ}
    (hPr : IsPerpProj K Pr) :
    Prᵀ = Pr := by
  classical
  have hsym : ∀ u v, u ⬝ᵥ (Pr *ᵥ v) = (Pr *ᵥ u) ⬝ᵥ v := by
    intro u v
    have e1 : (u - Pr *ᵥ u) ⬝ᵥ (Pr *ᵥ v) = 0 := by
      rw [dotProduct_comm]
      exact (hPr v).1 _ (hPr u).2
    have e2 : (Pr *ᵥ u) ⬝ᵥ (v - Pr *ᵥ v) = 0 := (hPr u).1 _ (hPr v).2
    rw [sub_dotProduct, sub_eq_zero] at e1
    rw [dotProduct_sub, sub_eq_zero] at e2
    rw [e1, e2]
  ext i j
  have := hsym (Pi.single j 1) (Pi.single i 1)
  simpa [mulVec_single_one, single_dotProduct, dotProduct_single] using this

omit [DecidableEq ι] in
/-- The orthogonal projection onto `Kᗮ` is idempotent. -/
@[blueprint "lem:semicontraction-isPerpProj-idem"
  (title := "Perpendicular projections are idempotent")
  (latexEnv := "lemma")
  (statement := /-- The orthogonal projection $\Pi$ onto $\mathcal{K}^\perp$
    (\cref{def:semicontraction-isPerpProj}) satisfies $\Pi^2 = \Pi$. -/)
  (proof := /-- For every $v$, $\Pi v \in \mathcal{K}^\perp$ is fixed by $\Pi$
    (\cref{lem:semicontraction-isPerpProj-mulVec-eq}). -/)]
theorem IsPerpProj.mul_self
    {K : Submodule ℝ (ι → ℝ)} {Pr : Matrix ι ι ℝ}
    (hPr : IsPerpProj K Pr) :
    Pr * Pr = Pr :=
  ext_iff_mulVec.2 fun v ↦ by rw [← mulVec_mulVec, hPr.mulVec_eq.1 _ (hPr v).1]

omit [DecidableEq ι] in
/-- A vector annihilated by the orthogonal projection onto `Kᗮ` lies in `K`. -/
@[blueprint "lem:semicontraction-mem-of-perpProj-mulVec-eq-zero"
  (title := "Vectors annihilated by the perpendicular projection")
  (latexEnv := "lemma")
  (statement := /-- Let $\Pi_\perp$ be the orthogonal projection onto $\mathcal{K}^\perp$
    (\cref{def:semicontraction-isPerpProj}). If $z \in \mathbb{R}^n$ satisfies
    $\Pi_\perp z = \mathbb{0}_n$, then $z \in \mathcal{K}$. -/)
  (proof := /-- By definition $z - \Pi_\perp z \in \mathcal{K}$, and $\Pi_\perp z = \mathbb{0}_n$.
    -/)]
theorem mem_of_perpProj_mulVec_eq_zero
    {K : Submodule ℝ (ι → ℝ)} {Pr : Matrix ι ι ℝ}
    (hPr : IsPerpProj K Pr)
    {z : ι → ℝ}
    (hz : Pr *ᵥ z = 0) :
    z ∈ K := by
  simpa [hz] using (hPr z).2

omit [DecidableEq ι] in
/-- For the orthogonal projection `Π` onto `Kᗮ`, `xᵀ (Π z) = (Π x)ᵀ z`. -/
@[blueprint "lem:semicontraction-dotProduct-perpProj"
  (title := "Perpendicular projections are self-adjoint")
  (latexEnv := "lemma")
  (statement := /-- If $\Pi$ is the orthogonal projection onto $K^\perp$
    (\cref{def:semicontraction-isPerpProj}), then $x^\top (\Pi z) = (\Pi x)^\top z$ for all
    $x, z \in \mathbb{R}^n$. -/)
  (proof := /-- The vectors $x - \Pi x$ and $z - \Pi z$ lie in $K$, so
    $(x - \Pi x)^\top \Pi z = 0$ and $(\Pi x)^\top (z - \Pi z) = 0$. Both sides equal
    $(\Pi x)^\top \Pi z$. -/)]
theorem dotProduct_perpProj
    {K : Submodule ℝ (ι → ℝ)} {Pr : Matrix ι ι ℝ}
    (hPr : IsPerpProj K Pr)
    (x z : ι → ℝ) :
    x ⬝ᵥ (Pr *ᵥ z) = (Pr *ᵥ x) ⬝ᵥ z := by
  have h1 : (x - Pr *ᵥ x) ⬝ᵥ (Pr *ᵥ z) = 0 := by
    rw [dotProduct_comm]
    exact (hPr z).1 _ (hPr x).2
  have h2 : (Pr *ᵥ x) ⬝ᵥ (z - Pr *ᵥ z) = 0 := (hPr x).1 _ (hPr z).2
  rw [sub_dotProduct] at h1
  rw [dotProduct_sub] at h2
  linarith

omit [DecidableEq ι] in
/-- For the orthogonal projection `Π` onto `Kᗮ` and `y ∈ Kᗮ`, `xᵀ y = (Π x)ᵀ y`. -/
@[blueprint "lem:semicontraction-dotProduct-eq-perpProj-dotProduct"
  (title := "Pairing with the perpendicular complement")
  (latexEnv := "lemma")
  (statement := /-- If $\Pi$ is the orthogonal projection onto $K^\perp$
    (\cref{def:semicontraction-isPerpProj}) and $y \in K^\perp$, then
    $x^\top y = (\Pi x)^\top y$ for every $x \in \mathbb{R}^n$. -/)
  (proof := /-- $\Pi y = y$ (\cref{lem:semicontraction-isPerpProj-mulVec-eq}), and $\Pi$ is
    self-adjoint (\cref{lem:semicontraction-dotProduct-perpProj}). -/)]
theorem dotProduct_eq_perpProj_dotProduct
    {K : Submodule ℝ (ι → ℝ)} {Pr : Matrix ι ι ℝ}
    (hPr : IsPerpProj K Pr)
    (x : ι → ℝ)
    {y : ι → ℝ}
    (hy : y ∈ perp K) :
    x ⬝ᵥ y = (Pr *ᵥ x) ⬝ᵥ y := by
  rw [← dotProduct_perpProj hPr, hPr.mulVec_eq.1 y hy]

omit [DecidableEq ι] in
/-- The perpendicular complement is an involution on subspaces of `ℝⁿ`. -/
@[blueprint "lem:semicontraction-perp-perp"
  (title := "The perpendicular complement is an involution")
  (latexEnv := "lemma")
  (statement := /-- For every subspace $\mathcal{K} \subseteq \mathbb{R}^n$,
    $(\mathcal{K}^\perp)^\perp = \mathcal{K}$ (\cref{def:semicontraction-perp}). -/)
  (proof := /-- If $v \in (\mathcal{K}^\perp)^\perp$, then $v^\top \Pi v = 0$ and
    $(\Pi v)^\top (v - \Pi v) = 0$ give $\Pi v = 0$, so $v \in \mathcal{K}$
    (\cref{lem:semicontraction-exists-isPerpProj}). -/)]
theorem perp_perp
    (K : Submodule ℝ (ι → ℝ)) :
    perp (perp K) = K := by
  obtain ⟨Pr, hPr⟩ := exists_isPerpProj K
  ext v
  refine ⟨fun hv ↦ ?_, fun hv w hw ↦ ?_⟩
  · have h1 : v ⬝ᵥ (Pr *ᵥ v) = 0 := hv _ (hPr v).1
    have h2 : (Pr *ᵥ v) ⬝ᵥ (v - Pr *ᵥ v) = 0 := (hPr v).1 _ (hPr v).2
    rw [dotProduct_sub, dotProduct_comm, h1, zero_sub, neg_eq_zero] at h2
    have h3 : Pr *ᵥ v = 0 := dotProduct_self_eq_zero.1 h2
    simpa [h3] using (hPr v).2
  · rw [dotProduct_comm]
    exact hw v hv

omit [DecidableEq ι] in
/-- A seminorm is positive definite, hence bounded below by a multiple of the sup norm, on the
perpendicular complement of its kernel. -/
@[blueprint "lem:semicontraction-exists-mul-norm-le-of-mem-perp"
  (title := "Seminorms are bounded below on the complement of the kernel")
  (latexEnv := "lemma")
  (statement := /-- For every seminorm $\|\cdot\|$ on $\mathbb{R}^n$ there is $m > 0$ with
    $m \|w\|_\infty \le \|w\|$ for every $w \in (\ker \|\cdot\|)^\perp$
    (\cref{ctds:sec:seminorms:kernel}, \cref{def:semicontraction-perp}). -/)
  (proof := /-- The seminorm is continuous (\cref{ctds:sec:seminorms:continuous}) and positive on
    the compact set of unit vectors of $(\ker \|\cdot\|)^\perp$
    (\cref{ctds:lemma:seminorm-norm:restriction}), so it attains a positive minimum there. -/)]
theorem exists_mul_norm_le_of_mem_perp
    (p : Seminorm ℝ (ι → ℝ)) :
    ∃ m > (0 : ℝ), ∀ w ∈ perp (kernel p), m * ‖w‖ ≤ p w := by
  set S := Metric.sphere (0 : ι → ℝ) 1 ∩ (perp (kernel p) : Set (ι → ℝ)) with hS_def
  have hScpt : IsCompact S :=
    (isCompact_sphere 0 1).inter_right (perp (kernel p)).isClosed_of_finiteDimensional
  have hcont : Continuous p := seminorm_continuous p
  have hmemS : ∀ w ∈ perp (kernel p), w ≠ 0 → ‖w‖⁻¹ • w ∈ S := fun w hw hw0 ↦
    ⟨by simp [norm_smul, hw0], (perp (kernel p)).smul_mem _ hw⟩
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine ⟨1, one_pos, fun w hw ↦ ?_⟩
    rcases eq_or_ne w 0 with rfl | hw0
    · simp
    · have := hmemS w hw hw0
      rw [hS] at this
      simp at this
  · obtain ⟨w₀, hw₀S, hmin⟩ := hScpt.exists_isMinOn hS hcont.continuousOn
    refine ⟨p w₀, ?_, fun w hw ↦ ?_⟩
    · refine lt_of_le_of_ne (apply_nonneg p w₀) fun h ↦ ?_
      have h0 : w₀ = 0 := eq_zero_of_mem_perp_kernel p hw₀S.2 h.symm
      have := hw₀S.1
      simp [h0] at this
    · rcases eq_or_ne w 0 with rfl | hw0
      · simp
      · have := (isMinOn_iff.1 hmin) _ (hmemS w hw hw0)
        rw [map_smul_eq_mul, norm_inv, norm_norm] at this
        have hpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
        calc p w₀ * ‖w‖ ≤ ‖w‖⁻¹ * p w * ‖w‖ := mul_le_mul_of_nonneg_right this hpos.le
          _ = p w := by field_simp

end Semicontraction

