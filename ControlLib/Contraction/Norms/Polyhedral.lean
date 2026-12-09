/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Contraction.Norms.Defs
public import Architect

/-!
# Polyhedral norms

A norm on `ℝⁿ` is polyhedral when its unit disk is a polyhedron.  For a matrix `W ∈ ℝ^{m×n}` with
full column rank (`Function.Injective W.mulVecLin`), the polyhedral max norm `‖x‖_W = ‖W x‖∞` is
`(lpNorm ℝ ⊤).comap W.mulVecLin hW` (`Defs.lean`).

* `VectorNorm.IsPolyhedral` — the unit disk `{v | N v ≤ 1}` is a polyhedron `{v | A v ≤ y}`.
* `VectorNorm.isPolyhedral_comap_lpNorm_top` — every polyhedral max norm `‖W x‖∞` is polyhedral;
  with `W = I` (`VectorNorm.comap_id`), so is `ℓ∞`.
* `VectorNorm.IsPolyhedral.exists_eq_comap_lpNorm_top` — conversely, every polyhedral norm is a
  polyhedral max norm `‖W x‖∞` with `W` of full column rank.
* `VectorNorm.isGreatest_dotProduct_comap_lpNorm_top` — `‖x‖_W` is the largest of the finitely
  many linear functions `x ↦ wᵀ x`, `w ∈ {±w₁, …, ±wₘ}`, the rows of `W` and their negatives.
-/

@[expose] public section

open Matrix Set

namespace VectorNorm

variable {n : Type*} [Fintype n]

/-- **A polyhedral norm** on `ℝⁿ`: its unit disk `{v | N v ≤ 1}` is a polyhedron, the set
`{v | A v ≤ y}` of solutions of finitely many linear inequalities.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.2.2. -/
@[blueprint "ctds:sec:properties-norms:polyhedral"
  (title := "Polyhedral norm")
  (statement := /-- A norm $\|\cdot\|$ on $\mathbb{R}^n$ (\cref{def:vectorNorm}) is
    \emph{polyhedral} if its unit disk $\{v \in \mathbb{R}^n \mid \|v\| \le 1\}$ is a polyhedron:
    there are $A \in \mathbb{R}^{m \times n}$ and $y \in \mathbb{R}^m$ with
    \[ \{v \in \mathbb{R}^n \mid \|v\| \le 1\} = \{v \in \mathbb{R}^n \mid A v \le y\}, \]
    the inequality between vectors holding entrywise.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.2.2. -/)]
def IsPolyhedral (N : VectorNorm ℝ (n → ℝ)) : Prop :=
  ∃ (m : ℕ) (A : Matrix (Fin m) n ℝ) (y : Fin m → ℝ), {v | N v ≤ 1} = {v | A *ᵥ v ≤ y}

/-- **Polyhedral max norms are polyhedral**: for `W ∈ ℝ^{m×n}` with full column rank, the norm
`‖x‖_W = ‖W x‖∞` is polyhedral.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E3.52. -/
@[blueprint "ctds:ex:polyhedral-norms:unit-disk"
  (title := "Polyhedral max norms are polyhedral")
  (statement := /-- Let $W \in \mathbb{R}^{m \times n}$ have full column rank.  The polyhedral
    max norm $\|x\|_W = \|W x\|_\infty$ (\cref{def:vectorNorm-comap}) is polyhedral
    (\cref{ctds:sec:properties-norms:polyhedral}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E3.52. -/)
  (proof := /-- Let $w_1^\top, \dots, w_m^\top$ be the rows of $W$.  Then $\|W x\|_\infty \le 1$
    if and only if $|w_i^\top x| \le 1$ for every $i$, so the unit disk is the polyhedron
    $\{x \in \mathbb{R}^n \mid |w_i^\top x| \le 1,\ i \in \{1, \dots, m\}\}$: the
    inequalities $w_i^\top x \le 1$ and $-w_i^\top x \le 1$, that is, the $2m$ inequalities
    $A x \le \mathbf{1}_{2m}$, where $A$ stacks $W$ on top of $-W$.  With $W = I_n$, this shows
    that $\|\cdot\|_\infty$ is polyhedral. -/)]
theorem isPolyhedral_comap_lpNorm_top {m : Type*} [Fintype m] {W : Matrix m n ℝ}
    (hW : Function.Injective W.mulVecLin) :
    ((lpNorm ℝ ⊤).comap W.mulVecLin hW).IsPolyhedral := by
  -- `‖W x‖∞ ≤ 1` iff `wᵢᵀ x ≤ 1` and `-wᵢᵀ x ≤ 1` for every `i`: the `2m` inequalities
  -- `A x ≤ 1`, with `A` stacking `W` on top of `-W`
  let e := Fintype.equivFin (m ⊕ m)
  refine ⟨Fintype.card (m ⊕ m),
    Matrix.of fun k j => Sum.elim (W · j) (-W · j) (e.symm k), 1, ?_⟩
  ext v
  simp only [mem_ofPred_eq, comap_apply, lpNorm_apply, PiLp.norm_toLp, mulVecLin_apply,
    pi_norm_le_iff_of_nonneg zero_le_one, Real.norm_eq_abs, abs_le, Pi.le_def, Pi.one_apply]
  rw [← e.forall_congr_right, Sum.forall, and_comm]
  simp [mulVec, dotProduct, neg_le, forall_and]

/-- **The `ℓ∞` norm is polyhedral.** -/
@[blueprint "lem:isPolyhedral-lpNorm-top"
  (title := "The $\\ell_\\infty$ norm is polyhedral")
  (latexEnv := "lemma")
  (statement := /-- The norm $\|\cdot\|_\infty$ on $\mathbb{R}^n$ is polyhedral
    (\cref{ctds:sec:properties-norms:polyhedral}). -/)
  (proof := /-- $\|\cdot\|_\infty$ is the polyhedral max norm $\|\cdot\|_{I_n}$, which is
    polyhedral by \cref{ctds:ex:polyhedral-norms:unit-disk}. -/)]
theorem isPolyhedral_lpNorm_top : (lpNorm ℝ ⊤ : VectorNorm ℝ (n → ℝ)).IsPolyhedral := by
  classical
  -- `‖·‖∞` is the polyhedral max norm `‖I x‖∞`
  have hinj : Function.Injective (1 : Matrix n n ℝ).mulVecLin := by
    simpa using Function.injective_id
  rw [show lpNorm ℝ ⊤ = (lpNorm ℝ ⊤).comap (1 : Matrix n n ℝ).mulVecLin hinj from
    ext fun x => by simp [comap_apply]]
  exact isPolyhedral_comap_lpNorm_top hinj

/-- **The `ℓ₁` norm is polyhedral.**

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E3.52. -/
@[blueprint "ctds:ex:polyhedral-norms:l1"
  (title := "The $\\ell_1$ norm is polyhedral")
  (statement := /-- The norm $\|\cdot\|_1$ on $\mathbb{R}^n$ is polyhedral
    (\cref{ctds:sec:properties-norms:polyhedral}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E3.52. -/)
  (proof := /-- Let $S \in \mathbb{R}^{2^n \times n}$ have as rows the $2^n$ vectors of
    $\{-1, +1\}^n$.  For every $x$, $\max_{s \in \{-1,+1\}^n} |s^\top x| = \sum_{i=1}^n |x_i|$:
    each $|s^\top x| \le \sum_i |x_i|$ by the triangle inequality, with equality for
    $s_i = \operatorname{sign}(x_i)$ (and $s_i = 1$ where $x_i = 0$).  So
    $\|x\|_1 = \|S x\|_\infty$; in particular $S$ has full column rank, and $\|\cdot\|_1$ is the
    polyhedral max norm $\|\cdot\|_S$, which is polyhedral by
    \cref{ctds:ex:polyhedral-norms:unit-disk}. -/)]
theorem isPolyhedral_lpNorm_one : (lpNorm ℝ 1 : VectorNorm ℝ (n → ℝ)).IsPolyhedral := by
  classical
  -- the sign matrix: its rows are the vectors of `{-1, +1}ⁿ`, indexed by `n → Bool`
  let S : Matrix (n → Bool) n ℝ := Matrix.of fun s i => if s i then 1 else -1
  -- `‖S x‖∞ = max_s |sᵀ x| = ‖x‖₁`
  have hS (x : n → ℝ) : lpNorm ℝ ⊤ (S *ᵥ x) = lpNorm ℝ 1 x := by
    rw [lpNorm_top_apply, lpNorm_one_apply]
    refine le_antisymm (ciSup_le fun s => ?_) ?_
    · -- each `|sᵀ x| ≤ ∑ᵢ |xᵢ|`, by the triangle inequality
      calc ‖(S *ᵥ x) s‖ ≤ ∑ i, ‖S s i * x i‖ := norm_sum_le _ _
        _ = ∑ i, ‖x i‖ := by congr! 1 with i; by_cases h : s i <;> simp [S, h]
    · -- with equality for `sᵢ = sign xᵢ`
      refine le_ciSup_of_le (Finite.bddAbove_range _) (fun i => decide (0 ≤ x i)) ?_
      calc ∑ i, ‖x i‖ = ∑ i, S (fun i => decide (0 ≤ x i)) i * x i := by
            congr! 1 with i
            by_cases h : 0 ≤ x i
            · simp [S, h, abs_of_nonneg h]
            · simp [S, h, abs_of_neg (not_le.1 h)]
        _ ≤ ‖(S *ᵥ x) fun i => decide (0 ≤ x i)‖ := Real.le_norm_self _
  -- so `S` has full column rank, and `‖·‖₁` is the polyhedral max norm `‖·‖_S`
  have hinj : Function.Injective S.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [mulVecLin_apply] at hx
    simpa [hx] using (hS x).symm
  rw [show lpNorm ℝ 1 = (lpNorm ℝ ⊤).comap S.mulVecLin hinj from ext fun x => (hS x).symm]
  exact isPolyhedral_comap_lpNorm_top hinj

/-- **Every polyhedral norm is a polyhedral max norm**: a norm on `ℝⁿ` whose unit disk is a
polyhedron is `x ↦ ‖W x‖∞` for a matrix `W` with full column rank.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E3.52 (ii). -/
@[blueprint "ctds:ex:polyhedral-norms:ii"
  (title := "Every polyhedral norm is a polyhedral max norm")
  (statement := /-- Every polyhedral norm $\|\cdot\|$ on $\mathbb{R}^n$
    (\cref{ctds:sec:properties-norms:polyhedral}) is a polyhedral max norm: there is a matrix
    $W \in \mathbb{R}^{m \times n}$ with full column rank such that $\|x\| = \|W x\|_\infty$ for
    every $x \in \mathbb{R}^n$ (\cref{def:vectorNorm-comap}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E3.52~(ii). -/)
  (proof := /-- Let $\mathcal{B} = \{x \mid \|x\| \le 1\} = \{x \mid A x \le y\}$, with rows
    $a_i^\top$ of $A$.  Since $\mathbf{0}_n \in \mathcal{B}$, every $y_i \ge 0$.  Each
    inequality is homogeneous: $a_i^\top x \le y_i \|x\|$ for every $x$, because for
    $x \ne \mathbf{0}_n$ the point $x / \|x\|$ lies in $\mathcal{B}$.  Let $W$ have rows
    $w_i^\top = a_i^\top / y_i$ if $y_i > 0$ and $w_i = \mathbf{0}_n$ if $y_i = 0$.  Then
    $\mathcal{B} = \{x \mid w_i^\top x \le 1,\ i = 1, \dots, m\}$: for $y_i > 0$ the $i$th
    inequalities are equivalent, and for $y_i = 0$ both hold for every $x$, since
    $a_i^\top x \le 0$ by homogeneity.  Since $\mathcal{B} = -\mathcal{B}$, also
    $\mathcal{B} = \{x \mid -w_i^\top x \le 1\}$, and intersecting,
    $\mathcal{B} = \{x \mid |w_i^\top x| \le 1\}$, the unit disk of $\|\cdot\|_W$.  If
    $W x = \mathbf{0}$, then $t x \in \mathcal{B}$ for every $t > 0$, so $t \|x\| \le 1$ for
    every $t$ and $x = \mathbf{0}_n$: $W$ has full column rank.  Finally, a norm is determined
    by its unit disk: for $x \ne \mathbf{0}_n$, $x / \|x\|$ lies in the unit disk of
    $\|\cdot\|$, hence in that of $\|\cdot\|_W$, so $\|x\|_W \le \|x\|$; symmetrically
    $\|x\| \le \|x\|_W$.  So $\|\cdot\| = \|\cdot\|_W$. -/)]
theorem IsPolyhedral.exists_eq_comap_lpNorm_top {N : VectorNorm ℝ (n → ℝ)} (hN : N.IsPolyhedral) :
    ∃ (m : ℕ) (W : Matrix (Fin m) n ℝ) (hW : Function.Injective W.mulVecLin),
      N = (lpNorm ℝ ⊤).comap W.mulVecLin hW := by
  classical
  obtain ⟨m, A, y, hB⟩ := hN
  have hunit (N₁ : VectorNorm ℝ (n → ℝ)) {x : n → ℝ} (hx : x ≠ 0) : N₁ ((N₁ x)⁻¹ • x) = 1 := by
    rw [map_smul_eq_mul, norm_inv, Real.norm_of_nonneg (apply_nonneg N₁ x),
      inv_mul_cancel₀ (map_pos_of_ne_zero N₁ hx).ne']
  have hAy (v : n → ℝ) : N v ≤ 1 ↔ ∀ i, (A *ᵥ v) i ≤ y i := by
    simpa [Pi.le_def] using Set.ext_iff.1 hB v
  -- `0` lies in the unit disk, so every `yᵢ ≥ 0`
  have hy (i : Fin m) : 0 ≤ y i := by simpa using (hAy 0).1 (by simp) i
  -- each inequality is homogeneous: `aᵢᵀ v ≤ yᵢ ‖v‖`
  have hhom (i : Fin m) (v : n → ℝ) : (A *ᵥ v) i ≤ y i * N v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hNv := map_pos_of_ne_zero N hv
    have := (hAy _).1 (hunit N hv).le i
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, inv_mul_le_iff₀ hNv] at this
    linarith
  -- the rows `wᵢ = aᵢ / yᵢ` (`wᵢ = 0` if `yᵢ = 0`) describe the unit disk by `wᵢᵀ x ≤ 1`
  set W : Matrix (Fin m) n ℝ := diagonal (fun i => (y i)⁻¹) * A
  have hrow (v : n → ℝ) : N v ≤ 1 ↔ ∀ i, (W *ᵥ v) i ≤ 1 := by
    rw [hAy]
    refine forall_congr' fun i => ?_
    rw [← mulVec_mulVec, mulVec_diagonal]
    rcases (hy i).eq_or_lt with h | h
    · rw [← h, _root_.inv_zero, zero_mul]
      exact iff_of_true (by simpa [← h] using hhom i v) zero_le_one
    · rw [inv_mul_le_iff₀ h, mul_one]
  -- the unit disk is symmetric, so it is also `{x | -wᵢᵀ x ≤ 1}`: it is that of `‖W x‖∞`
  have hball (v : n → ℝ) : N v ≤ 1 ↔ lpNorm ℝ ⊤ (W *ᵥ v) ≤ 1 := by
    rw [lpNorm_apply, PiLp.norm_toLp, pi_norm_le_iff_of_nonneg zero_le_one]
    simp_rw [Real.norm_eq_abs, abs_le, forall_and]
    refine ⟨fun h => ⟨fun i => ?_, (hrow v).1 h⟩, fun h => (hrow v).2 h.2⟩
    have := (hrow (-v)).1 (by rwa [map_neg_eq_map]) i
    rwa [mulVec_neg, Pi.neg_apply, neg_le] at this
  -- `W` has full column rank: if `W v = 0`, every multiple of `v` lies in the unit disk
  have hW : Function.Injective W.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [mulVecLin_apply] at hv
    by_contra h
    have hNv := map_pos_of_ne_zero N h
    have := (hball ((2 / N v) • v)).2 (by simp [mulVec_smul, hv])
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (by positivity),
      div_mul_cancel₀ _ hNv.ne'] at this
    norm_num at this
  refine ⟨m, W, hW, ?_⟩
  -- a norm is determined by its unit disk
  have hle (N₁ N₂ : VectorNorm ℝ (n → ℝ)) (h : ∀ v, N₁ v ≤ 1 → N₂ v ≤ 1) (x : n → ℝ) :
      N₂ x ≤ N₁ x := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hN₁ := map_pos_of_ne_zero N₁ hx
    have := h _ (hunit N₁ hx).le
    rwa [map_smul_eq_mul, norm_inv, Real.norm_of_nonneg (apply_nonneg N₁ x),
      inv_mul_le_iff₀ hN₁, mul_one] at this
  ext x
  exact le_antisymm (hle _ _ (fun v => (hball v).2) x) (hle _ _ (fun v => (hball v).1) x)

/-- **The polyhedral max norm is a maximum of finitely many linear functions**: for `W ∈ ℝ^{m×n}`
with full column rank and rows `w₁ᵀ, …, wₘᵀ`, `‖x‖_W = max_{w ∈ 𝒲} wᵀ x` with
`𝒲 = {±w₁, …, ±wₘ}`, the rows of `W` and of `-W`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E6.2 (i). -/
@[blueprint "ctds:ex:analytic-velocity-polyhedral:i"
  (title := "The polyhedral max norm as a maximum of linear functions")
  (statement := /-- Let $W \in \mathbb{R}^{m \times n}$, $m \ge 1$, have full column rank, with
    rows $w_1^\top, \dots, w_m^\top$.  The polyhedral max norm $\|x\|_W = \|W x\|_\infty$
    (\cref{def:vectorNorm-comap}) is the pointwise maximum of finitely many linear functions:
    \[ \|x\|_W = \max_{w \in \mathcal{W}} w^\top x, \qquad x \in \mathbb{R}^n, \qquad
      \mathcal{W} = \{\pm w_1, \dots, \pm w_m\}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E6.2~(i). -/)
  (proof := /-- $|a| = \max\{a, -a\}$, so $\|x\|_W = \max_i |w_i^\top x| = \max_i \max\{w_i^\top x,
    -w_i^\top x\} = \max_{w \in \mathcal{W}} w^\top x$. -/)]
theorem isGreatest_dotProduct_comap_lpNorm_top {m : Type*} [Fintype m] [Nonempty m]
    {W : Matrix m n ℝ}
    (hW : Function.Injective W.mulVecLin)
    (x : n → ℝ) :
    IsGreatest ((· ⬝ᵥ x) '' (range W ∪ range (-W))) ((lpNorm ℝ ⊤).comap W.mulVecLin hW x) := by
  -- `‖x‖_W = maxᵢ |wᵢᵀ x|` and `|a| = max {a, -a}`
  rw [comap_apply, mulVecLin_apply, lpNorm_top_apply]
  have hle (i : m) : |(W *ᵥ x) i| ≤ ⨆ i, ‖(W *ᵥ x) i‖ :=
    le_ciSup (f := fun i => ‖(W *ᵥ x) i‖) (Finite.bddAbove_range _) i
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => ‖(W *ᵥ x) i‖)
  have hneg (j : m) : (-W) j ⬝ᵥ x = -(W *ᵥ x) j := by
    rw [← Pi.neg_apply, ← neg_mulVec]
    rfl
  refine ⟨?_, ?_⟩
  · -- the maximum is attained at `±wᵢ`, for a row `i` maximizing `|wᵢᵀ x|`
    rw [← hi, Real.norm_eq_abs]
    rcases le_total 0 ((W *ᵥ x) i) with h | h
    · exact ⟨W i, .inl ⟨i, rfl⟩, (abs_of_nonneg h).symm⟩
    · exact ⟨_, .inr ⟨i, rfl⟩, (hneg i).trans (abs_of_nonpos h).symm⟩
  · -- every `±wⱼᵀ x ≤ |wⱼᵀ x| ≤ ‖x‖_W`
    rintro _ ⟨w, ⟨j, rfl⟩ | ⟨j, rfl⟩, rfl⟩
    · exact (le_abs_self _).trans (hle j)
    · exact (hneg j).trans_le ((neg_le_abs _).trans (hle j))

end VectorNorm
