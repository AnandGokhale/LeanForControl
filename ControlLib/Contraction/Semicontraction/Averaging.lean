/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import ControlLib.Contraction.Semicontraction.Duality
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Positivity
import ControlLib.Contraction.Norms.WeightedNorm

/-!
# Averaging systems and Markov chains

The Markov-Dobrushin ergodic coefficient of a row-stochastic matrix and its formulas, the
contraction of averaging systems in the distance seminorm and of Markov chains in total variation,
and the convergence of scrambling matrices to a unique stationary distribution.
-/

@[expose] public section

open Matrix Set Filter Topology VectorNorm
open scoped MatrixOrder

namespace Semicontraction

variable {ι κ κ₁ κ₂ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]

omit [Fintype ι] [DecidableEq ι] in
/-- Each value is at most the double supremum, over finite index types. -/
@[blueprint "lem:semicontraction-le-iSup2-of-finite"
  (title := "Double supremum over a finite set")
  (latexEnv := "lemma")
  (statement := /-- For a finite index set $I$, a function $f : I \times I \to \mathbb{R}$ and
    $i, j \in I$, $f(i, j) \le \max_{i', j' \in I} f(i', j')$. -/)
  (proof := /-- The range of a function on a finite set is bounded above. -/)]
theorem le_iSup₂_of_finite
    [Finite ι]
    (f : ι → ι → ℝ)
    (i j : ι) :
    f i j ≤ ⨆ i, ⨆ j, f i j :=
  le_ciSup_of_le (Finite.bddAbove_range _) i (le_ciSup (Finite.bddAbove_range _) j)

omit [Fintype ι] [DecidableEq ι] in
/-- The double infimum is at most each value, over finite index types. -/
@[blueprint "lem:semicontraction-iInf2-le-of-finite"
  (title := "Double infimum over a finite set")
  (latexEnv := "lemma")
  (statement := /-- For a finite index set $I$, a function $f : I \times I \to \mathbb{R}$ and
    $i, j \in I$, $\min_{i', j' \in I} f(i', j') \le f(i, j)$. -/)
  (proof := /-- The range of a function on a finite set is bounded below. -/)]
theorem iInf₂_le_of_finite
    [Finite ι]
    (f : ι → ι → ℝ)
    (i j : ι) :
    ⨅ i, ⨅ j, f i j ≤ f i j :=
  ciInf_le_of_le (Finite.bddBelow_range _) i (ciInf_le (Finite.bddBelow_range _) j)

omit [Fintype ι] [DecidableEq ι] in
/-- Over a finite nonempty index type the double infimum is attained. -/
@[blueprint "lem:semicontraction-exists-iInf2-eq-of-finite"
  (title := "Double infimum over a finite set is attained")
  (latexEnv := "lemma")
  (statement := /-- For a finite nonempty index set $I$ and a function
    $f : I \times I \to \mathbb{R}$, there exist $i, j \in I$ with
    $\min_{i', j' \in I} f(i', j') = f(i, j)$. -/)
  (proof := /-- A function on the finite nonempty set $I \times I$ attains its minimum, which is
    the double infimum by \cref{lem:semicontraction-iInf2-le-of-finite}. -/)]
theorem exists_iInf₂_eq_of_finite
    [Finite ι] [Nonempty ι]
    (f : ι → ι → ℝ) :
    ∃ i j, ⨅ i, ⨅ j, f i j = f i j := by
  obtain ⟨⟨i, j⟩, h⟩ := Finite.exists_min fun q : ι × ι ↦ f q.1 q.2
  exact ⟨i, j, le_antisymm (iInf₂_le_of_finite f i j)
    (le_ciInf fun i' ↦ le_ciInf fun j' ↦ h (i', j'))⟩

/-- For a row-stochastic `A`, the matrix `Aᵀ` maps `span {𝟙}ᗮ` into itself. -/
@[blueprint "lem:semicontraction-transpose-mulVec-mem-perp-consensusSpace"
  (title := "Transposed row-stochastic matrices preserve zero-sum vectors")
  (latexEnv := "lemma")
  (statement := /-- If $A \in \mathbb{R}^{n \times n}$ is row-stochastic and $z$ lies in the
    perpendicular complement (\cref{def:semicontraction-perp}) of the consensus space
    $\mathrm{span}\{\mathbb{1}_n\}$ (\cref{def:laplacian-consensusSpace}), then so does
    $A^\top z$. -/)
  (proof := /-- The complement consists of the vectors with zero entry sum
    (\cref{lem:semicontraction-mem-perp-consensusSpace-iff}), and $A^\top$ is column-stochastic,
    so it preserves the entry sum. -/)]
theorem transpose_mulVec_mem_perp_consensusSpace
    {A : Matrix ι ι ℝ}
    (hA : A ∈ rowStochastic ℝ ι)
    {z : ι → ℝ}
    (hz : z ∈ perp (consensusSpace ι)) :
    Aᵀ *ᵥ z ∈ perp (consensusSpace ι) := by
  rw [mem_perp_consensusSpace_iff] at hz ⊢
  rwa [sum_mulVec_of_mem_colStochastic (transpose_mem_colStochastic_iff_mem_rowStochastic.2 hA)]

/-- For a row-stochastic `A`,
`‖A x‖_{dist,∞} ≤ ½ max_{i,j} Σₖ |a_ik - a_jk| ‖x‖_{dist,∞}` for every `x`. -/
@[blueprint "lem:semicontraction-distTop-mulVec-le"
  (title := "Row-stochastic matrices in the $\\ell_\\infty$ distance seminorm")
  (latexEnv := "lemma")
  (statement := /-- For $n \ge 1$, a row-stochastic $A \in \mathbb{R}^{n \times n}$ and
    $x \in \mathbb{R}^n$,
    \[ \|A x\|_{\mathrm{dist},\infty} \le \frac{1}{2} \max_{i,j} \sum_{k=1}^n |a_{ik} - a_{jk}|
      \, \|x\|_{\mathrm{dist},\infty}, \]
    with the distance seminorm (\cref{ctds:def:proj-dist-seminorms:dist}) of
    $K = \mathrm{span}\{\mathbb{1}_n\}$ (\cref{def:laplacian-consensusSpace}). -/)
  (proof := /-- By the max-min normalization (\cref{ctds:eq:maxmin-TV-normalizations:maxmin}),
    $2 \|A x\|_{\mathrm{dist},\infty} = (A x)_i - (A x)_j$ for some $i, j$. With
    $c \mathbb{1}_n$ attaining $\|x\|_{\mathrm{dist},\infty}$ and unit row sums,
    $(A x)_i - (A x)_j = \sum_k (a_{ik} - a_{jk})(x_k - c)$, which is at most
    $\sum_k |a_{ik} - a_{jk}| \, \|x - c \mathbb{1}_n\|_\infty$. -/)]
theorem distTop_mulVec_le
    [Nonempty ι]
    {A : Matrix ι ι ℝ}
    (hA : A ∈ rowStochastic ℝ ι)
    (x : ι → ℝ) :
    distSeminorm (consensusSpace ι) ⊤ (A *ᵥ x) ≤
      (⨆ i, ⨆ j, ∑ k, |A i k - A j k|) / 2 * distSeminorm (consensusSpace ι) ⊤ x := by
  have hmm := maxmin_eq_two_mul_distSeminorm (A *ᵥ x)
  obtain ⟨⟨u, hu, hxu⟩, -⟩ := distSeminorm_isLeast (consensusSpace ι) ⊤ x
  obtain ⟨c, rfl⟩ := (mem_consensusSpace_iff u).1 hu
  simp only at hxu
  have hrow := (mem_rowStochastic_iff_sum.1 hA).2
  have hd : distSeminorm (consensusSpace ι) ⊤ (A *ᵥ x) = maxmin (A *ᵥ x) / 2 := by
    rw [hmm]
    ring
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (A *ᵥ x)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (A *ᵥ x)
  have hmax : maxmin (A *ᵥ x) = (A *ᵥ x) i - (A *ᵥ x) j := by
    unfold maxmin
    rw [hi, hj]
  have key : (A *ᵥ x) i - (A *ᵥ x) j = ∑ k, (A i k - A j k) * (x k - c) := by
    have e1 : ∑ k, (A i k - A j k) * (x k - c) =
        (∑ k, A i k * x k - ∑ k, A j k * x k) - (∑ k, A i k - ∑ k, A j k) * c := by
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [e1, hrow i, hrow j]
    simp [mulVec, dotProduct]
  have hbound : ∑ k, (A i k - A j k) * (x k - c) ≤
      (∑ k, |A i k - A j k|) * lpNorm ℝ ⊤ (x - c • 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have : |(x - c • 1) k| ≤ lpNorm ℝ ⊤ (x - c • 1) :=
      PiLp.norm_apply_le (WithLp.toLp ⊤ (x - c • 1)) k
    simpa only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] using this
  have hD : ∑ k, |A i k - A j k| ≤ ⨆ i, ⨆ j, ∑ k, |A i k - A j k| :=
    le_iSup₂_of_finite (fun i j ↦ ∑ k, |A i k - A j k|) i j
  have h0 : 0 ≤ lpNorm ℝ ⊤ (x - c • 1) := apply_nonneg _ _
  have hDN := mul_le_mul_of_nonneg_right hD h0
  rw [hd, hmax, key, ← hxu]
  linarith

/-- The ergodic coefficient of a row-stochastic `A` with `n ≥ 2` is an induced seminorm:
`τ₁(A) = ‖Aᵀ‖_{proj,1}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 11.19(i). -/
@[blueprint "ctds:prop:averaging-Markov:formulas:proj"
  (title := "The ergodic coefficient is an induced seminorm")
  (statement := /-- Let $n \ge 2$ and $A \in \mathbb{R}^{n \times n}$ be row-stochastic. The
    Markov--Dobrushin ergodic coefficient (\cref{ctds:eq:tau1-def}) is the induced seminorm
    (\cref{ctds:def:induced-norm:seminorm}) of $A^\top$ for the projection seminorm with
    $\Pi = \Pi_n$ (\cref{ctds:def:proj-dist-seminorms:proj}, \cref{def:laplacian-consensusProj}):
    \[ \tau_1(A) = \|A^\top\|_{\mathrm{proj},1}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Proposition~11.19(i). -/)
  (proof := /-- On $\mathbb{1}_n^\perp$ the projection seminorm is the $\ell_1$ norm, and $A^\top$
    maps $\mathbb{1}_n^\perp$ into itself. -/)]
theorem ergodicCoeff_eq_inducedSeminorm_projSeminorm
    {A : Matrix ι ι ℝ}
    (hn : 1 < Fintype.card ι)
    (hA : A ∈ rowStochastic ℝ ι) :
    ergodicCoeff A = inducedSeminorm (projSeminorm (consensusProj ι) 1) Aᵀ := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hPn := consensusProj_isPerpProj (ι := ι)
  have hkerP := kernel_projSeminorm (p := 1) hPn
  -- the projection seminorm is the `ℓ₁` norm on `span {𝟙}ᗮ`
  have hproj : ∀ z ∈ perp (consensusSpace ι), projSeminorm (consensusProj ι) 1 z = lpNorm ℝ 1 z :=
    fun z hz ↦ by rw [projSeminorm_apply, hPn.mulVec_eq.1 z hz]
  have hS : {v | v ∈ perp (kernel (projSeminorm (consensusProj ι) 1)) ∧
      projSeminorm (consensusProj ι) 1 v = 1} = {z | ∑ i, z i = 0 ∧ lpNorm ℝ 1 z = 1} := by
    ext v
    simp only [Set.mem_ofPred_eq, hkerP]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨(mem_perp_consensusSpace_iff v).1 h0, hproj v h0 ▸ h1⟩
    · rintro ⟨h0, h1⟩
      have h0' := (mem_perp_consensusSpace_iff v).2 h0
      exact ⟨h0', (hproj v h0').trans h1⟩
  unfold ergodicCoeff inducedSeminorm
  rw [hS]
  refine congrArg sSup (Set.image_congr fun z hz ↦ ?_)
  exact (hproj _ (transpose_mulVec_mem_perp_consensusSpace hA
    ((mem_perp_consensusSpace_iff z).2 hz.1))).symm

/-- The ergodic coefficient of a row-stochastic `A` with `n ≥ 2` is the induced `ℓ_∞` distance
seminorm: `τ₁(A) = ‖A‖_{dist,∞}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 11.19(i). -/
@[blueprint "ctds:prop:averaging-Markov:formulas:dist"
  (title := "The ergodic coefficient is the induced distance seminorm")
  (statement := /-- Let $n \ge 2$ and $A \in \mathbb{R}^{n \times n}$ be row-stochastic. The
    Markov--Dobrushin ergodic coefficient (\cref{ctds:eq:tau1-def}) is the induced seminorm
    (\cref{ctds:def:induced-norm:seminorm}) of $A$ for the distance seminorm with
    $K = \mathrm{span}\{\mathbb{1}_n\}$ (\cref{ctds:def:proj-dist-seminorms:dist},
    \cref{def:laplacian-consensusSpace}):
    \[ \tau_1(A) = \|A\|_{\mathrm{dist},\infty}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Proposition~11.19(i). -/)
  (proof := /-- Combine \cref{ctds:prop:averaging-Markov:formulas:proj} with the duality of
    induced seminorms (\cref{ctds:thm:seminorm-duality:induced}) for $p = \infty$ and
    $q = 1$. -/)]
theorem ergodicCoeff_eq_inducedSeminorm_distSeminorm
    {A : Matrix ι ι ℝ}
    (hn : 1 < Fintype.card ι)
    (hA : A ∈ rowStochastic ℝ ι) :
    ergodicCoeff A = inducedSeminorm (distSeminorm (consensusSpace ι) ⊤) A := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hPn := consensusProj_isPerpProj (ι := ι)
  rw [ergodicCoeff_eq_inducedSeminorm_projSeminorm hn hA,
    inducedSeminorm_distSeminorm_eq (p := ⊤) (q := 1) inferInstance hPn A]

/-- The ergodic coefficient of a row-stochastic `A` with `n ≥ 2` is half the largest `ℓ₁`
distance between two rows: `τ₁(A) = ½ max_{i,j} Σₖ |a_ik - a_jk|`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 11.19(i). -/
@[blueprint "ctds:prop:averaging-Markov:formulas:rows"
  (title := "The ergodic coefficient from the row differences")
  (statement := /-- Let $n \ge 2$ and $A \in \mathbb{R}^{n \times n}$ be row-stochastic. The
    Markov--Dobrushin ergodic coefficient (\cref{ctds:eq:tau1-def}) satisfies
    \[ \tau_1(A) = \frac{1}{2} \max_{i,j} \sum_{k=1}^n |a_{ik} - a_{jk}|. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Proposition~11.19(i). -/)
  (proof := /-- By \cref{ctds:prop:averaging-Markov:formulas:dist}, $\tau_1(A)$ is the induced
    distance seminorm, which the max-min normalization
    (\cref{ctds:eq:maxmin-TV-normalizations:maxmin}) bounds by the right-hand side. By
    \cref{ctds:prop:averaging-Markov:formulas:proj}, the vectors $\frac{1}{2}(e_i - e_j)$ give
    the reverse inequality. -/)]
theorem ergodicCoeff_eq_iSup_sum_abs_sub
    {A : Matrix ι ι ℝ}
    (hn : 1 < Fintype.card ι)
    (hA : A ∈ rowStochastic ℝ ι) :
    ergodicCoeff A = (⨆ i, ⨆ j, ∑ k, |A i k - A j k|) / 2 := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hPn := consensusProj_isPerpProj (ι := ι)
  have hkerP := kernel_projSeminorm (p := 1) hPn
  -- the projection seminorm is the `ℓ₁` norm on `span {𝟙}ᗮ`
  have hproj : ∀ z ∈ perp (consensusSpace ι), projSeminorm (consensusProj ι) 1 z = lpNorm ℝ 1 z :=
    fun z hz ↦ by rw [projSeminorm_apply, hPn.mulVec_eq.1 z hz]
  have h1 := ergodicCoeff_eq_inducedSeminorm_projSeminorm hn hA
  set D := ⨆ i, ⨆ j, ∑ k, |A i k - A j k| with hDdef
  have hD0 : 0 ≤ D := by
    have := le_iSup₂_of_finite (fun i j ↦ ∑ k, |A i k - A j k|) hne.some hne.some
    simpa using this
  apply le_antisymm
  · rw [ergodicCoeff_eq_inducedSeminorm_distSeminorm hn hA]
    exact inducedSeminorm_le _ _ (by positivity) fun x _ ↦ distTop_mulVec_le hA x
  · have hτ0 : 0 ≤ ergodicCoeff A := h1 ▸ inducedSeminorm_nonneg _ _
    suffices D ≤ 2 * ergodicCoeff A by linarith
    refine ciSup_le fun i ↦ ciSup_le fun j ↦ ?_
    set z : ι → ℝ := (1 / 2 : ℝ) • (Pi.single i 1 - Pi.single j 1) with hz
    have hzK : z ∈ perp (consensusSpace ι) := by
      rw [mem_perp_consensusSpace_iff, hz]
      simp [← Finset.mul_sum, Finset.sum_sub_distrib]
    have hAz : Aᵀ *ᵥ z = (1 / 2 : ℝ) • (A i - A j) := by
      rw [hz, mulVec_smul, mulVec_sub, mulVec_single_one, mulVec_single_one]
      ext k
      simp
    have hz1 : lpNorm ℝ 1 z ≤ 1 := by
      have hs : ∀ l : ι, lpNorm ℝ 1 (Pi.single l (1 : ℝ)) = 1 := fun l ↦ by
        rw [lpNorm_one_apply, Finset.sum_eq_single l (fun j _ hj ↦ by simp [hj]) (by simp)]
        simp
      calc lpNorm ℝ 1 z = 1 / 2 * lpNorm ℝ 1 (Pi.single i 1 - Pi.single j 1) := by
            rw [hz, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        _ ≤ 1 / 2 * (lpNorm ℝ 1 (Pi.single i 1) + lpNorm ℝ 1 (Pi.single j 1)) := by
            gcongr
            exact map_sub_le_add _ _ _
        _ = 1 := by rw [hs, hs]; norm_num
    have hle := le_inducedSeminorm (projSeminorm (consensusProj ι) 1) Aᵀ (hkerP ▸ hzK)
    rw [← h1, hproj _ (transpose_mulVec_mem_perp_consensusSpace hA hzK), hproj _ hzK, hAz,
      map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (by norm_num), lpNorm_one_apply] at hle
    simp only [Pi.sub_apply, Real.norm_eq_abs] at hle
    have := mul_le_mul_of_nonneg_left hz1 hτ0
    linarith

/-- The ergodic coefficient of a row-stochastic `A` with `n ≥ 2` is one minus the smallest overlap
of two rows: `τ₁(A) = 1 - min_{i,j} Σₖ min {a_ik, a_jk}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 11.19(i). -/
@[blueprint "ctds:prop:averaging-Markov:formulas:overlap"
  (title := "The ergodic coefficient from the row overlaps")
  (statement := /-- Let $n \ge 2$ and $A \in \mathbb{R}^{n \times n}$ be row-stochastic. The
    Markov--Dobrushin ergodic coefficient (\cref{ctds:eq:tau1-def}) satisfies
    \[ \tau_1(A) = 1 - \min_{i,j} \sum_{k=1}^n \min\{a_{ik}, a_{jk}\}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Proposition~11.19(i). -/)
  (proof := /-- By \cref{ctds:prop:averaging-Markov:formulas:rows}, together with
    $|a - b| = a + b - 2 \min\{a, b\}$ and $\sum_k a_{ik} = 1$. -/)]
theorem ergodicCoeff_eq_one_sub_iInf_sum_min
    {A : Matrix ι ι ℝ}
    (hn : 1 < Fintype.card ι)
    (hA : A ∈ rowStochastic ℝ ι) :
    ergodicCoeff A = 1 - ⨅ i, ⨅ j, ∑ k, min (A i k) (A j k) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hrow := mem_rowStochastic_iff_sum.1 hA
  set m := fun i j ↦ ∑ k, min (A i k) (A j k) with hmdef
  change ergodicCoeff A = 1 - ⨅ i, ⨅ j, m i j
  have hpt : ∀ i j, ∑ k, |A i k - A j k| = 2 - 2 * m i j := by
    intro i j
    have : ∀ k, |A i k - A j k| = A i k + A j k - 2 * min (A i k) (A j k) := fun k ↦ by
      rcases le_total (A i k) (A j k) with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]
        ring
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]
        ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, hrow.2, hmdef,
      ← Finset.mul_sum]
    ring
  obtain ⟨i₁, j₁, hmin⟩ := exists_iInf₂_eq_of_finite m
  rw [ergodicCoeff_eq_iSup_sum_abs_sub hn hA]
  set D := ⨆ i, ⨆ j, ∑ k, |A i k - A j k| with hDdef
  have hDeq : D = 2 - 2 * ⨅ i, ⨅ j, m i j := by
    apply le_antisymm
    · refine ciSup_le fun i ↦ ciSup_le fun j ↦ ?_
      rw [hpt]
      linarith [iInf₂_le_of_finite m i j]
    · have : ∑ k, |A i₁ k - A j₁ k| ≤ D :=
        le_iSup₂_of_finite (fun i j ↦ ∑ k, |A i k - A j k|) i₁ j₁
      rw [hpt] at this
      rw [hmin]
      exact this
  rw [hDeq]
  ring

/-- The ergodic coefficient of a row-stochastic `A` with `n ≥ 2` is nonnegative.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 11.19(i). -/
@[blueprint "ctds:prop:averaging-Markov:formulas:nonneg"
  (title := "The ergodic coefficient is nonnegative")
  (statement := /-- Let $n \ge 2$ and $A \in \mathbb{R}^{n \times n}$ be row-stochastic. The
    Markov--Dobrushin ergodic coefficient (\cref{ctds:eq:tau1-def}) satisfies
    $0 \le \tau_1(A)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Proposition~11.19(i). -/)
  (proof := /-- It is an induced seminorm (\cref{ctds:prop:averaging-Markov:formulas:proj}),
    and induced seminorms are nonnegative. -/)]
theorem ergodicCoeff_nonneg
    {A : Matrix ι ι ℝ}
    (hn : 1 < Fintype.card ι)
    (hA : A ∈ rowStochastic ℝ ι) :
    0 ≤ ergodicCoeff A := by
  rw [ergodicCoeff_eq_inducedSeminorm_projSeminorm hn hA]
  exact inducedSeminorm_nonneg _ _

/-- The ergodic coefficient of a row-stochastic `A` with `n ≥ 2` is at most one.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 11.19(i). -/
@[blueprint "ctds:prop:averaging-Markov:formulas:le-one"
  (title := "The ergodic coefficient is at most one")
  (statement := /-- Let $n \ge 2$ and $A \in \mathbb{R}^{n \times n}$ be row-stochastic. The
    Markov--Dobrushin ergodic coefficient (\cref{ctds:eq:tau1-def}) satisfies
    $\tau_1(A) \le 1$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Proposition~11.19(i). -/)
  (proof := /-- The entries of $A$ are nonnegative, so the minimum in
    \cref{ctds:prop:averaging-Markov:formulas:overlap} is nonnegative. -/)]
theorem ergodicCoeff_le_one
    {A : Matrix ι ι ℝ}
    (hn : 1 < Fintype.card ι)
    (hA : A ∈ rowStochastic ℝ ι) :
    ergodicCoeff A ≤ 1 := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hrow := mem_rowStochastic_iff_sum.1 hA
  set m := fun i j ↦ ∑ k, min (A i k) (A j k) with hmdef
  have hm0 : ∀ i j, 0 ≤ m i j := fun i j ↦
    Finset.sum_nonneg fun k _ ↦ le_min (hrow.1 i k) (hrow.1 j k)
  obtain ⟨i₁, j₁, hmin⟩ := exists_iInf₂_eq_of_finite m
  have h4 : ergodicCoeff A = 1 - ⨅ i, ⨅ j, m i j := ergodicCoeff_eq_one_sub_iInf_sum_min hn hA
  rw [h4, hmin]
  linarith [hm0 i₁ j₁]

/-- Contraction of averaging systems: for a row-stochastic `A` with `n ≥ 2`,
`‖A x - A y‖_{dist,∞} ≤ τ₁(A) ‖x - y‖_{dist,∞}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 11.19(ii). -/
@[blueprint "ctds:prop:averaging-Markov:averaging"
  (title := "Contraction of averaging systems")
  (statement := /-- Let $n \ge 2$ and $A \in \mathbb{R}^{n \times n}$ be row-stochastic. For all
    $x, y \in \mathbb{R}^n$,
    \[ \|A x - A y\|_{\mathrm{dist},\infty} \le \tau_1(A) \, \|x - y\|_{\mathrm{dist},\infty}, \]
    with the distance seminorm of $K = \mathrm{span}\{\mathbb{1}_n\}$
    (\cref{ctds:def:proj-dist-seminorms:dist}) and the ergodic coefficient
    (\cref{ctds:eq:tau1-def}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Proposition~11.19(ii). -/)
  (proof := /-- By \cref{ctds:prop:averaging-Markov:formulas:rows},
    $\tau_1(A) = \frac{1}{2} \max_{i,j} \sum_k |a_{ik} - a_{jk}|$, and this constant bounds
    $\|A (x - y)\|_{\mathrm{dist},\infty} / \|x - y\|_{\mathrm{dist},\infty}$ by the max-min
    normalization (\cref{ctds:eq:maxmin-TV-normalizations:maxmin}). -/)]
theorem averaging_contraction
    {A : Matrix ι ι ℝ}
    (hn : 1 < Fintype.card ι)
    (hA : A ∈ rowStochastic ℝ ι)
    (x y : ι → ℝ) :
    distSeminorm (consensusSpace ι) ⊤ (A *ᵥ x - A *ᵥ y) ≤
      ergodicCoeff A * distSeminorm (consensusSpace ι) ⊤ (x - y) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  rw [← mulVec_sub, ergodicCoeff_eq_iSup_sum_abs_sub hn hA]
  exact distTop_mulVec_le hA (x - y)

/-- Contraction of Markov chains: for a row-stochastic `A` with `n ≥ 2`,
`d_TV(Aᵀ π, Aᵀ σ) ≤ τ₁(A) d_TV(π, σ)` for probability vectors `π, σ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 11.19(iii). -/
@[blueprint "ctds:prop:averaging-Markov:Markov"
  (title := "Contraction of Markov chains")
  (statement := /-- Let $n \ge 2$ and $A \in \mathbb{R}^{n \times n}$ be row-stochastic. For all
    probability vectors $\pi, \sigma$ (\cref{def:semicontraction-simplex}),
    \[ d_{\mathrm{TV}}(A^\top \pi, A^\top \sigma) \le \tau_1(A) \, d_{\mathrm{TV}}(\pi, \sigma), \]
    with the total variation distance (\cref{def:semicontraction-dTV}) and the ergodic
    coefficient (\cref{ctds:eq:tau1-def}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Proposition~11.19(iii). -/)
  (proof := /-- The difference $\pi - \sigma$ lies in $\mathbb{1}_n^\perp$, where the projection
    seminorm with $\Pi = \Pi_n$ is the $\ell_1$ norm, and $\tau_1(A) = \|A^\top\|_{\mathrm{proj},1}$
    by \cref{ctds:prop:averaging-Markov:formulas:proj}. -/)]
theorem markov_contraction
    {A : Matrix ι ι ℝ}
    (hn : 1 < Fintype.card ι)
    (hA : A ∈ rowStochastic ℝ ι)
    {π σ : ι → ℝ}
    (hπ : π ∈ simplex ι)
    (hσ : σ ∈ simplex ι) :
    dTV (Aᵀ *ᵥ π) (Aᵀ *ᵥ σ) ≤ ergodicCoeff A * dTV π σ := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hPn := consensusProj_isPerpProj (ι := ι)
  have hkerP := kernel_projSeminorm (p := 1) hPn
  have hz : π - σ ∈ perp (consensusSpace ι) := by
    rw [mem_perp_consensusSpace_iff]
    simp [Finset.sum_sub_distrib, hπ.2, hσ.2]
  have hAz := transpose_mulVec_mem_perp_consensusSpace hA hz
  have hle := le_inducedSeminorm (projSeminorm (consensusProj ι) 1) Aᵀ (hkerP ▸ hz)
  rw [← ergodicCoeff_eq_inducedSeminorm_projSeminorm hn hA, projSeminorm_apply,
    projSeminorm_apply, hPn.mulVec_eq.1 _ hAz, hPn.mulVec_eq.1 _ hz] at hle
  unfold dTV
  rw [← mulVec_sub]
  linarith

/-- Scrambling matrices: for a row-stochastic `A` with `n ≥ 2`, `τ₁(A) < 1` if and only if `A`
is scrambling, that is, every two rows have a common positive entry.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 11.19(iv). -/
@[blueprint "ctds:prop:averaging-Markov:scrambling-iff"
  (title := "Scrambling matrices")
  (statement := /-- Let $n \ge 2$ and $A \in \mathbb{R}^{n \times n}$ be row-stochastic. Then
    $\tau_1(A) < 1$ (\cref{ctds:eq:tau1-def}) if and only if $A$ is scrambling:
    for all $i, j$ there exists $k$ with $a_{ik} > 0$ and $a_{jk} > 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Proposition~11.19(iv). -/)
  (proof := /-- By \cref{ctds:prop:averaging-Markov:formulas:overlap},
    $\tau_1(A) < 1$ exactly when $\min_{i,j} \sum_k \min\{a_{ik}, a_{jk}\} > 0$, and a sum of
    nonnegative terms is positive exactly when one term is. -/)]
theorem ergodicCoeff_lt_one_iff_scrambling
    {A : Matrix ι ι ℝ}
    (hn : 1 < Fintype.card ι)
    (hA : A ∈ rowStochastic ℝ ι) :
    ergodicCoeff A < 1 ↔ ∀ i j, ∃ k, 0 < A i k ∧ 0 < A j k := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hrow := mem_rowStochastic_iff_sum.1 hA
  set m := fun i j ↦ ∑ k, min (A i k) (A j k) with hmdef
  have hpos : ∀ i j, 0 < m i j ↔ ∃ k, 0 < A i k ∧ 0 < A j k := by
    intro i j
    rw [hmdef, Finset.sum_pos_iff_of_nonneg fun k _ ↦ le_min (hrow.1 i k) (hrow.1 j k)]
    simp [lt_min_iff]
  rw [ergodicCoeff_eq_one_sub_iInf_sum_min hn hA, sub_lt_self_iff]
  obtain ⟨i₁, j₁, hmin⟩ := exists_iInf₂_eq_of_finite m
  constructor
  · intro h i j
    exact (hpos i j).1 (h.trans_le (iInf₂_le_of_finite m i j))
  · intro h
    change 0 < ⨅ i, ⨅ j, m i j
    rw [hmin]
    exact (hpos i₁ j₁).2 (h i₁ j₁)

/-- For a row-stochastic `A`, the matrix `Aᵀ` maps the simplex into itself. -/
@[blueprint "lem:semicontraction-transpose-mulVec-mem-simplex"
  (title := "Transposed row-stochastic matrices preserve probability vectors")
  (latexEnv := "lemma")
  (statement := /-- If $A \in \mathbb{R}^{n \times n}$ is row-stochastic and $\pi$ is a
    probability vector (\cref{def:semicontraction-simplex}), then so is $A^\top \pi$. -/)
  (proof := /-- $A^\top$ is column-stochastic, so it maps nonnegative vectors to nonnegative
    vectors and preserves the entry sum. -/)]
theorem transpose_mulVec_mem_simplex
    {A : Matrix ι ι ℝ}
    (hA : A ∈ rowStochastic ℝ ι)
    {π : ι → ℝ}
    (hπ : π ∈ simplex ι) :
    Aᵀ *ᵥ π ∈ simplex ι := by
  have hAT := transpose_mem_colStochastic_iff_mem_rowStochastic.2 hA
  exact ⟨nonneg_mulVec_of_mem_colStochastic hAT hπ.1,
    (sum_mulVec_of_mem_colStochastic hAT).trans hπ.2⟩

omit [DecidableEq ι] in
/-- The total variation distance vanishes only on equal vectors. -/
@[blueprint "lem:semicontraction-eq-of-dTV-nonpos"
  (title := "Vanishing total variation distance")
  (latexEnv := "lemma")
  (statement := /-- For $\pi, \sigma \in \mathbb{R}^n$, if
    $d_{\mathrm{TV}}(\pi, \sigma) \le 0$ (\cref{def:semicontraction-dTV}), then
    $\pi = \sigma$. -/)
  (proof := /-- Then $\|\pi - \sigma\|_1 = \sum_i |\pi_i - \sigma_i| = 0$, so every entry of
    $\pi - \sigma$ vanishes. -/)]
theorem eq_of_dTV_nonpos
    {π σ : ι → ℝ}
    (h : dTV π σ ≤ 0) :
    π = σ := by
  have h0 : lpNorm ℝ 1 (π - σ) = 0 := by
    unfold dTV at h
    exact le_antisymm (by linarith) (apply_nonneg _ _)
  rw [lpNorm_one_apply, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ norm_nonneg _)] at h0
  funext i
  have := h0 i (Finset.mem_univ _)
  rwa [norm_eq_zero, Pi.sub_apply, sub_eq_zero] at this

omit [DecidableEq ι] in
/-- For `v` in the simplex, `|wᵢ - vᵀ w| ≤ 2 ‖w‖_{dist,∞}` for every entry. -/
@[blueprint "lem:semicontraction-abs-sub-dotProduct-le-two-distTop"
  (title := "Deviation from a weighted average")
  (latexEnv := "lemma")
  (statement := /-- For a probability vector $v$ (\cref{def:semicontraction-simplex}),
    $w \in \mathbb{R}^n$ and every index $i$,
    $|w_i - v^\top w| \le 2 \|w\|_{\mathrm{dist},\infty}$, with the distance seminorm
    (\cref{ctds:def:proj-dist-seminorms:dist}) of $K = \mathrm{span}\{\mathbb{1}_n\}$
    (\cref{def:laplacian-consensusSpace}). -/)
  (proof := /-- Let $c \mathbb{1}_n$ attain $D = \|w\|_{\mathrm{dist},\infty}$, so
    $|w_j - c| \le D$ for every $j$. Then $|c - v^\top w| = |\sum_j v_j (c - w_j)| \le D$, and
    the triangle inequality gives $|w_i - v^\top w| \le 2 D$. -/)]
theorem abs_sub_dotProduct_le_two_distTop
    {v : ι → ℝ}
    (hv : v ∈ simplex ι)
    (w : ι → ℝ)
    (i : ι) :
    |w i - v ⬝ᵥ w| ≤ 2 * distSeminorm (consensusSpace ι) ⊤ w := by
  obtain ⟨⟨u, hu, hwu⟩, -⟩ := distSeminorm_isLeast (consensusSpace ι) ⊤ w
  obtain ⟨c, rfl⟩ := (mem_consensusSpace_iff u).1 hu
  simp only at hwu
  set D := distSeminorm (consensusSpace ι) ⊤ w
  have hj : ∀ j, |w j - c| ≤ D := fun j ↦ by
    have : |(w - c • 1) j| ≤ lpNorm ℝ ⊤ (w - c • 1) :=
      PiLp.norm_apply_le (WithLp.toLp ⊤ (w - c • 1)) j
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at this
    rwa [hwu] at this
  have e : c - v ⬝ᵥ w = ∑ j, v j * (c - w j) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hv.2, one_mul, dotProduct]
  have hc : |c - v ⬝ᵥ w| ≤ D := by
    rw [e]
    calc |∑ j, v j * (c - w j)| ≤ ∑ j, |v j * (c - w j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, v j * |w j - c| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hv.1 j), abs_sub_comm]
      _ ≤ ∑ j, v j * D := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hj j) (hv.1 j)
      _ = D := by rw [← Finset.sum_mul, hv.2, one_mul]
  calc |w i - v ⬝ᵥ w| = |(w i - c) + (c - v ⬝ᵥ w)| := by ring_nf
    _ ≤ |w i - c| + |c - v ⬝ᵥ w| := abs_add_le _ _
    _ ≤ 2 * D := by linarith [hj i]

/-- For a row-stochastic `A`, every power of `Aᵀ` maps the simplex into itself. -/
@[blueprint "lem:semicontraction-transpose-pow-mulVec-mem-simplex"
  (title := "Powers of transposed row-stochastic matrices preserve probability vectors")
  (latexEnv := "lemma")
  (statement := /-- If $A \in \mathbb{R}^{n \times n}$ is row-stochastic, $k \in \mathbb{N}$ and
    $\pi$ is a probability vector (\cref{def:semicontraction-simplex}), then so is
    $(A^\top)^k \pi$. -/)
  (proof := /-- Induction on $k$ with
    \cref{lem:semicontraction-transpose-mulVec-mem-simplex}. -/)]
theorem transpose_pow_mulVec_mem_simplex
    {A : Matrix ι ι ℝ}
    (hA : A ∈ rowStochastic ℝ ι)
    (k : ℕ)
    {π : ι → ℝ}
    (hπ : π ∈ simplex ι) :
    (Aᵀ) ^ k *ᵥ π ∈ simplex ι := by
  induction k with
  | zero => simpa using hπ
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec]
    exact transpose_mulVec_mem_simplex hA ih

/-- For a row-stochastic `A` with `n ≥ 2` and probability vectors `π, σ`,
`d_TV((Aᵀ)ᵏ π, (Aᵀ)ᵏ σ) ≤ τ₁(A)ᵏ d_TV(π, σ)`. -/
@[blueprint "lem:semicontraction-dTV-transpose-pow-mulVec-le"
  (title := "Iterated contraction of Markov chains")
  (latexEnv := "lemma")
  (statement := /-- Let $n \ge 2$ and $A \in \mathbb{R}^{n \times n}$ be row-stochastic. For every
    $k \in \mathbb{N}$ and all probability vectors $\pi, \sigma$
    (\cref{def:semicontraction-simplex}),
    \[ d_{\mathrm{TV}}\bigl((A^\top)^k \pi, (A^\top)^k \sigma\bigr) \le
      \tau_1(A)^k \, d_{\mathrm{TV}}(\pi, \sigma), \]
    with the total variation distance (\cref{def:semicontraction-dTV}) and the ergodic
    coefficient (\cref{ctds:eq:tau1-def}). -/)
  (proof := /-- Induction on $k$ with \cref{ctds:prop:averaging-Markov:Markov},
    \cref{lem:semicontraction-transpose-pow-mulVec-mem-simplex} and
    $\tau_1(A) \ge 0$ (\cref{ctds:prop:averaging-Markov:formulas:nonneg}). -/)]
theorem dTV_transpose_pow_mulVec_le
    {A : Matrix ι ι ℝ}
    (hn : 1 < Fintype.card ι)
    (hA : A ∈ rowStochastic ℝ ι)
    (k : ℕ)
    {π σ : ι → ℝ}
    (hπ : π ∈ simplex ι)
    (hσ : σ ∈ simplex ι) :
    dTV ((Aᵀ) ^ k *ᵥ π) ((Aᵀ) ^ k *ᵥ σ) ≤ ergodicCoeff A ^ k * dTV π σ := by
  have hτ0 := ergodicCoeff_nonneg hn hA
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, ← mulVec_mulVec]
    calc dTV (Aᵀ *ᵥ ((Aᵀ) ^ k *ᵥ π)) (Aᵀ *ᵥ ((Aᵀ) ^ k *ᵥ σ))
        ≤ ergodicCoeff A * dTV ((Aᵀ) ^ k *ᵥ π) ((Aᵀ) ^ k *ᵥ σ) :=
          markov_contraction hn hA (transpose_pow_mulVec_mem_simplex hA k hπ)
            (transpose_pow_mulVec_mem_simplex hA k hσ)
      _ ≤ ergodicCoeff A * (ergodicCoeff A ^ k * dTV π σ) :=
          mul_le_mul_of_nonneg_left ih hτ0
      _ = ergodicCoeff A ^ (k + 1) * dTV π σ := by ring

/-- A row-stochastic `A` with `n ≥ 2` and `τ₁(A) < 1` has a unique stationary distribution: a
unique probability vector `v` with `Aᵀ v = v`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 11.19(iv). -/
@[blueprint "ctds:prop:averaging-Markov:scrambling-convergence:stationary"
  (title := "Unique stationary distribution of a scrambling matrix")
  (statement := /-- Let $n \ge 2$ and $A \in \mathbb{R}^{n \times n}$ be row-stochastic with
    $\tau_1(A) < 1$ (\cref{ctds:eq:tau1-def}). Then $A$ has a unique stationary
    distribution: a unique probability vector $v$ (\cref{def:semicontraction-simplex}) with
    $A^\top v = v$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Proposition~11.19(iv). -/)
  (proof := /-- By \cref{lem:semicontraction-dTV-transpose-pow-mulVec-le}, the sequence
    $\bigl((A^\top)^k e_1\bigr)_k$ is a Cauchy sequence in the closed simplex. Its limit $v$ is
    stationary, and uniqueness follows from the contraction
    \cref{ctds:prop:averaging-Markov:Markov}. -/)]
theorem existsUnique_stationary_of_ergodicCoeff_lt_one
    {A : Matrix ι ι ℝ}
    (hn : 1 < Fintype.card ι)
    (hA : A ∈ rowStochastic ℝ ι)
    (hτ : ergodicCoeff A < 1) :
    ∃! v, v ∈ simplex ι ∧ Aᵀ *ᵥ v = v := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  set τ := ergodicCoeff A with hτdef
  -- existence of a stationary distribution, as the limit of `(Aᵀ)ᵏ π₀`
  obtain ⟨i₀⟩ := hne
  set π₀ : ι → ℝ := Pi.single i₀ 1 with hπ₀
  have hπ₀S : π₀ ∈ simplex ι := by
    refine ⟨fun i ↦ ?_, by simp [hπ₀]⟩
    by_cases h : i = i₀ <;> simp [hπ₀, h]
  set s : ℕ → ι → ℝ := fun k ↦ (Aᵀ) ^ k *ᵥ π₀ with hs
  have hs1 : ∀ k, s (k + 1) = (Aᵀ) ^ k *ᵥ (Aᵀ *ᵥ π₀) := fun k ↦ by
    simp only [hs, pow_succ, mulVec_mulVec]
  have hs1' : ∀ k, s (k + 1) = Aᵀ *ᵥ s k := fun k ↦ by
    simp only [hs, pow_succ', mulVec_mulVec]
  have hcauchy : CauchySeq s := by
    refine cauchySeq_of_le_geometric τ (2 * dTV π₀ (Aᵀ *ᵥ π₀)) hτ fun k ↦ ?_
    -- the sup norm is the `ℓ_∞` norm, which is at most the `ℓ₁` norm
    have hn1 : ‖s k - s (k + 1)‖ ≤ lpNorm ℝ 1 (s k - s (k + 1)) := by
      rw [← PiLp.norm_toLp, ← lpNorm_apply]
      exact (lpNorm_top_le_lpNorm_two _).trans (lpNorm_two_le_lpNorm_one _)
    rw [dist_eq_norm]
    refine hn1.trans ?_
    have h : dTV (s k) (s (k + 1)) ≤ τ ^ k * dTV π₀ (Aᵀ *ᵥ π₀) := by
      rw [hs1]
      exact dTV_transpose_pow_mulVec_le hn hA k hπ₀S (transpose_mulVec_mem_simplex hA hπ₀S)
    unfold dTV at h ⊢
    linarith
  obtain ⟨v, hlim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hcl : IsClosed (simplex ι) := by
    have : simplex ι = (⋂ i, {π : ι → ℝ | 0 ≤ π i}) ∩ {π | ∑ i, π i = 1} := by
      ext π
      simp [simplex]
    rw [this]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const)
  have hv : v ∈ simplex ι := hcl.mem_of_tendsto hlim
    (Eventually.of_forall fun k ↦ transpose_pow_mulVec_mem_simplex hA k hπ₀S)
  have hfix : Aᵀ *ᵥ v = v := by
    have h1 : Tendsto (fun k ↦ Aᵀ *ᵥ s k) atTop (𝓝 (Aᵀ *ᵥ v)) :=
      ((continuous_const.matrix_mulVec continuous_id).tendsto v).comp hlim
    have h2 : Tendsto (fun k ↦ s (k + 1)) atTop (𝓝 v) := hlim.comp (tendsto_add_atTop_nat 1)
    simp only [hs1'] at h2
    exact tendsto_nhds_unique h1 h2
  refine ⟨v, ⟨hv, hfix⟩, ?_⟩
  rintro w ⟨hw, hwfix⟩
  have h := markov_contraction hn hA hw hv
  rw [hwfix, hfix] at h
  have hd0 : 0 ≤ dTV w v := by
    unfold dTV
    exact div_nonneg (apply_nonneg _ _) zero_le_two
  exact eq_of_dTV_nonpos (by nlinarith)

/-- For a row-stochastic `A` with `n ≥ 2` and a stationary distribution `v`, the Markov chain
converges to `v` in total variation: `d_TV((Aᵀ)ᵏ π, v) ≤ τ₁(A)ᵏ d_TV(π, v)` for every
probability vector `π`.

Reference: Bullo, *Contraction Theory for Dynamical Systems*
(ed. 2), Proposition 11.19(iv) and equation (11.36). -/
@[blueprint "ctds:prop:averaging-Markov:scrambling-convergence:TV"
  (title := "Convergence of Markov chains to the stationary distribution")
  (statement := /-- Let $n \ge 2$, let $A \in \mathbb{R}^{n \times n}$ be row-stochastic and let
    $v$ be a probability vector (\cref{def:semicontraction-simplex}) with $A^\top v = v$. For
    every $k \in \mathbb{N}$ and every probability vector $\pi$,
    \[ d_{\mathrm{TV}}\bigl((A^\top)^k \pi, v\bigr) \le \tau_1(A)^k \, d_{\mathrm{TV}}(\pi, v), \]
    with the total variation distance (\cref{def:semicontraction-dTV}) and the ergodic
    coefficient (\cref{ctds:eq:tau1-def}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Proposition~11.19(iv) and equation~(11.36). -/)
  (proof := /-- $(A^\top)^k v = v$, and \cref{lem:semicontraction-dTV-transpose-pow-mulVec-le}
    with $\sigma = v$ gives the bound. -/)]
theorem dTV_transpose_pow_mulVec_le_of_stationary
    {A : Matrix ι ι ℝ}
    (hn : 1 < Fintype.card ι)
    (hA : A ∈ rowStochastic ℝ ι)
    {v : ι → ℝ}
    (hv : v ∈ simplex ι)
    (hfix : Aᵀ *ᵥ v = v)
    (k : ℕ)
    {π : ι → ℝ}
    (hπ : π ∈ simplex ι) :
    dTV ((Aᵀ) ^ k *ᵥ π) v ≤ ergodicCoeff A ^ k * dTV π v := by
  have hvk : (Aᵀ) ^ k *ᵥ v = v := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mulVec_mulVec, hfix, ih]
  calc dTV ((Aᵀ) ^ k *ᵥ π) v = dTV ((Aᵀ) ^ k *ᵥ π) ((Aᵀ) ^ k *ᵥ v) := by rw [hvk]
    _ ≤ ergodicCoeff A ^ k * dTV π v := dTV_transpose_pow_mulVec_le hn hA k hπ hv

/-- For a row-stochastic `A` with `n ≥ 2`, the averaging system contracts the `ℓ_∞` distance
seminorm geometrically: `‖Aᵏ x‖_{dist,∞} ≤ τ₁(A)ᵏ ‖x‖_{dist,∞}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems*
(ed. 2), Proposition 11.19(iv) and equation (11.36). -/
@[blueprint "ctds:prop:averaging-Markov:scrambling-convergence:dist"
  (title := "Geometric contraction of averaging systems")
  (statement := /-- Let $n \ge 2$ and $A \in \mathbb{R}^{n \times n}$ be row-stochastic. For every
    $k \in \mathbb{N}$ and every $x \in \mathbb{R}^n$,
    \[ \|A^k x\|_{\mathrm{dist},\infty} \le \tau_1(A)^k \, \|x\|_{\mathrm{dist},\infty}, \]
    with the distance seminorm of $K = \mathrm{span}\{\mathbb{1}_n\}$
    (\cref{ctds:def:proj-dist-seminorms:dist}) and the ergodic coefficient
    (\cref{ctds:eq:tau1-def}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Proposition~11.19(iv) and equation~(11.36). -/)
  (proof := /-- Induction on $k$ with \cref{ctds:prop:averaging-Markov:averaging} for $y = 0$
    and $\tau_1(A) \ge 0$ (\cref{ctds:prop:averaging-Markov:formulas:nonneg}). -/)]
theorem distSeminorm_pow_mulVec_le
    {A : Matrix ι ι ℝ}
    (hn : 1 < Fintype.card ι)
    (hA : A ∈ rowStochastic ℝ ι)
    (k : ℕ)
    (x : ι → ℝ) :
    distSeminorm (consensusSpace ι) ⊤ (A ^ k *ᵥ x) ≤
      ergodicCoeff A ^ k * distSeminorm (consensusSpace ι) ⊤ x := by
  have hτ0 := ergodicCoeff_nonneg hn hA
  set τ := ergodicCoeff A with hτdef
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have h1 := averaging_contraction hn hA (A ^ k *ᵥ x) 0
    simp only [mulVec_zero, sub_zero] at h1
    rw [pow_succ', ← mulVec_mulVec]
    calc distSeminorm (consensusSpace ι) ⊤ (A *ᵥ (A ^ k *ᵥ x))
        ≤ τ * distSeminorm (consensusSpace ι) ⊤ (A ^ k *ᵥ x) := h1
      _ ≤ τ * (τ ^ k * distSeminorm (consensusSpace ι) ⊤ x) :=
          mul_le_mul_of_nonneg_left (ih x) hτ0
      _ = τ ^ (k + 1) * distSeminorm (consensusSpace ι) ⊤ x := by ring

/-- For a row-stochastic `A` with `n ≥ 2`, `τ₁(A) < 1` and a stationary distribution `v`, the
averaging system converges to consensus at the `v`-weighted average: `Aᵏ x → (vᵀ x) 𝟙`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 11.19(iv). -/
@[blueprint "ctds:prop:averaging-Markov:scrambling-convergence:limit"
  (title := "Convergence of scrambling averaging systems")
  (statement := /-- Let $n \ge 2$ and $A \in \mathbb{R}^{n \times n}$ be row-stochastic with
    $\tau_1(A) < 1$ (\cref{ctds:eq:tau1-def}), and let $v$ be a probability vector
    (\cref{def:semicontraction-simplex}) with $A^\top v = v$. For every $x \in \mathbb{R}^n$,
    $A^k x \to (v^\top x) \mathbb{1}_n$ as $k \to \infty$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Proposition~11.19(iv). -/)
  (proof := /-- $v^\top A^k x = v^\top x$, so
    $|(A^k x)_i - v^\top x| \le 2 \|A^k x\|_{\mathrm{dist},\infty}$
    (\cref{lem:semicontraction-abs-sub-dotProduct-le-two-distTop}), and this bound is at most
    $2 \tau_1(A)^k \|x\|_{\mathrm{dist},\infty}$
    (\cref{ctds:prop:averaging-Markov:scrambling-convergence:dist}), which tends to
    $0$. -/)]
theorem tendsto_pow_mulVec_of_ergodicCoeff_lt_one
    {A : Matrix ι ι ℝ}
    (hn : 1 < Fintype.card ι)
    (hA : A ∈ rowStochastic ℝ ι)
    (hτ : ergodicCoeff A < 1)
    {v : ι → ℝ}
    (hv : v ∈ simplex ι)
    (hfix : Aᵀ *ᵥ v = v)
    (x : ι → ℝ) :
    Tendsto (fun k : ℕ ↦ A ^ k *ᵥ x) atTop (𝓝 ((v ⬝ᵥ x) • (1 : ι → ℝ))) := by
  have hτ0 := ergodicCoeff_nonneg hn hA
  set τ := ergodicCoeff A with hτdef
  have hvk : ∀ k : ℕ, (Aᵀ) ^ k *ᵥ v = v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mulVec_mulVec, hfix, ih]
  have hvx : ∀ k : ℕ, v ⬝ᵥ (A ^ k *ᵥ x) = v ⬝ᵥ x := fun k ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_pow, hvk]
  have hbound : ∀ k : ℕ, ‖A ^ k *ᵥ x - (v ⬝ᵥ x) • (1 : ι → ℝ)‖ ≤
      2 * (τ ^ k * distSeminorm (consensusSpace ι) ⊤ x) := fun k ↦ by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    have h := abs_sub_dotProduct_le_two_distTop hv (A ^ k *ᵥ x) i
    rw [hvx] at h
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      Real.norm_eq_abs]
    linarith [distSeminorm_pow_mulVec_le hn hA k x]
  have hlim0 : Tendsto (fun k : ℕ ↦ 2 * (τ ^ k * distSeminorm (consensusSpace ι) ⊤ x))
      atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hτ0 hτ).mul_const
      (distSeminorm (consensusSpace ι) ⊤ x)).const_mul 2
    simpa using this
  exact tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun k ↦ norm_nonneg _) hbound hlim0)

end Semicontraction
