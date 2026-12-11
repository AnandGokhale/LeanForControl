/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import ControlLib.MatrixAlgebra.Laplacian
public import ControlLib.MatrixAlgebra.Pseudoinverse
public import ControlLib.Systems.Continuous
public import ControlLib.Contraction.Semicontraction.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
import ControlLib.Analysis.Jacobian
import ControlLib.Contraction.Semicontraction.Seminorms
import ControlLib.Contraction.Semicontraction.InducedSeminorm
import ControlLib.Contraction.Semicontraction.Duality
import ControlLib.Contraction.Semicontraction.LinearBounds
import ControlLib.Contraction.Semicontraction.PartialContraction
import ControlLib.Contraction.Semicontraction.PsdSeminorm
import ControlLib.Contraction.Semicontraction.Averaging
import ControlLib.Contraction.Norms.Lp
import ControlLib.MatrixAlgebra.HermitianEigen
import ControlLib.MatrixAlgebra.PerronFrobenius
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Laplacian flows

Positivity of the overlap rate, the contraction rate of Laplacian flows in the distance and
total-variation seminorms, the disagreement seminorms of symmetric and doubly stochastic
matrices, the rate of a compact set of Laplacians, the time-varying Laplacian flow and the
affine Laplacian flow.

Supporting facts: the spectra of real symmetric matrices, the disagreement seminorm on `𝟙ᗮ`, and
linear matrix inequalities in the consensus projection `Πₙ`.
-/

@[expose] public section

open Matrix Set Filter Topology VectorNorm
open scoped MatrixOrder

namespace Semicontraction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- A seminorm whose kernel is a proper subspace is nonzero. -/
@[blueprint "lem:semicontraction-seminorm-ne-zero-of-kernel-ne-top"
  (title := "A seminorm with a proper kernel is nonzero")
  (latexEnv := "lemma")
  (statement := /-- Let $p$ be a seminorm on $\mathbb{R}^n$ whose kernel
    (\cref{ctds:sec:seminorms:kernel}) is not all of $\mathbb{R}^n$. Then $p \neq 0$. -/)
  (proof := /-- The kernel of the zero seminorm is $\mathbb{R}^n$. -/)]
theorem seminorm_ne_zero_of_kernel_ne_top
    {p : Seminorm ℝ (ι → ℝ)}
    (hp : kernel p ≠ ⊤) :
    p ≠ 0 := by
  rintro rfl
  exact hp (Submodule.eq_top_iff'.2 fun v ↦ mem_kernel_iff.2 rfl)

/-- For a Laplacian `L` with `n ≥ 2`, the overlap rate `c(L)` is positive if and only if every
two distinct nodes are adjacent, in one direction or the other, or have a common out-neighbor.

Reference: Bullo, *Contraction Theory for
Dynamical Systems* (ed. 2), the sentence after equation (11.37). -/
@[blueprint "ctds:eq:overlap-rate:pos-iff"
  (title := "Positivity of the overlap rate")
  (latexEnv := "lemma")
  (statement := /-- Let $L \in \mathbb{R}^{n \times n}$ be a Laplacian matrix with $n \ge 2$.
    The overlap rate $c(L)$ (\cref{ctds:eq:overlap-rate}) is positive if and only if, for all
    $i \neq j$, $\ell_{ij} < 0$, or $\ell_{ji} < 0$, or there exists $k \notin \{i, j\}$ with
    $\ell_{ik} < 0$ and $\ell_{jk} < 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), the sentence after equation~(11.37). -/)
  (proof := /-- For $i \neq j$, the term $-\ell_{ij} - \ell_{ji} + \sum_{k \neq i, j}
    \min\{-\ell_{ik}, -\ell_{jk}\}$ is a sum of nonnegative numbers, so it is positive if and
    only if one summand is positive. The minimum over the finitely many pairs is attained. -/)]
theorem overlapRate_pos_iff
    {L : Matrix ι ι ℝ}
    (hn : 1 < Fintype.card ι)
    (hL : IsLaplacian L) :
    0 < overlapRate L ↔ ∀ i j, i ≠ j →
      L i j < 0 ∨ L j i < 0 ∨ ∃ k ∉ ({i, j} : Set ι), L i k < 0 ∧ L j k < 0 := by
  set f : ι × ι → ℝ := fun q ↦ -L q.1 q.2 - L q.2 q.1 +
    ∑ k ∈ (Finset.univ.erase q.1).erase q.2, min (-L q.1 k) (-L q.2 k) with hf
  have hoff : ∀ a b, a ≠ b → 0 ≤ -L a b := fun a b hab ↦ by
    simpa using hL.1 a b hab
  have hpair : ∀ i j, i ≠ j → (0 < f (i, j) ↔
      L i j < 0 ∨ L j i < 0 ∨ ∃ k ∉ ({i, j} : Set ι), L i k < 0 ∧ L j k < 0) := by
    intro i j hij
    have hsum : ∀ k ∈ (Finset.univ.erase i).erase j, 0 ≤ min (-L i k) (-L j k) := by
      intro k hk
      simp only [Finset.mem_erase] at hk
      exact le_min (hoff _ _ (Ne.symm hk.2.1)) (hoff _ _ (Ne.symm hk.1))
    have h1 := hoff i j hij
    have h2 := hoff j i hij.symm
    have h3 := Finset.sum_nonneg hsum
    simp only [hf]
    constructor
    · intro hpos
      by_contra hcon
      simp only [not_or, not_exists, not_and, not_lt] at hcon
      obtain ⟨c1, c2, c3⟩ := hcon
      have hs : ∑ k ∈ (Finset.univ.erase i).erase j, min (-L i k) (-L j k) ≤ 0 := by
        refine Finset.sum_nonpos fun k hk ↦ ?_
        simp only [Finset.mem_erase] at hk
        by_cases hik : L i k < 0
        · exact (min_le_right _ _).trans
            (by linarith [c3 k (by simp [hk.1, hk.2.1]) hik])
        · exact (min_le_left _ _).trans (by linarith [not_lt.1 hik])
      linarith
    · rintro (h | h | ⟨k, hkij, hik, hjk⟩)
      · linarith
      · linarith
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hkij
        have hk : k ∈ (Finset.univ.erase i).erase j := by simp [hkij.1, hkij.2]
        have := Finset.single_le_sum hsum hk
        have hmin : 0 < min (-L i k) (-L j k) := lt_min (by linarith) (by linarith)
        linarith
  have hfin : (f '' {q : ι × ι | q.1 ≠ q.2}).Finite := Set.toFinite _
  obtain ⟨i₀, j₀, hij₀⟩ := Fintype.exists_pair_of_one_lt_card hn
  have hne : (f '' {q : ι × ι | q.1 ≠ q.2}).Nonempty := ⟨_, ⟨(i₀, j₀), hij₀, rfl⟩⟩
  change 0 < sInf (f '' {q : ι × ι | q.1 ≠ q.2}) ↔ _
  constructor
  · intro h i j hij
    exact (hpair i j hij).1 (h.trans_le (csInf_le hfin.bddBelow ⟨(i, j), hij, rfl⟩))
  · intro h
    obtain ⟨⟨a, b⟩, hab, heq⟩ := hne.csInf_mem hfin
    rw [← heq]
    exact (hpair a b hab).2 (h a b hab)

/-- For a Laplacian `L` with `n ≥ 2`, `μ_{dist,∞}(-L) = -c(L)` for the `ℓ_∞` distance seminorm
with kernel `span {𝟙ₙ}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 11.20(i). -/
@[blueprint "ctds:prop:Laplacian-averaging-Markov:rate:dist"
  (title := "Log distance seminorm of a Laplacian flow")
  (latexEnv := "proposition")
  (statement := /-- Let $L \in \mathbb{R}^{n \times n}$ be a Laplacian matrix with $n \ge 2$,
    and let $c(L)$ be its overlap rate (\cref{ctds:eq:overlap-rate}). For the $\ell_\infty$
    distance seminorm with kernel $\operatorname{span}\{\mathbb{1}_n\}$
    (\cref{ctds:def:proj-dist-seminorms:dist}),
    \[ \mu_{\mathrm{dist},\infty}(-L) = -c(L). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Proposition~11.20 (i). -/)
  (proof := /-- For small $h > 0$, $I_n - hL$ is row stochastic and the formulas for the
    ergodic coefficient (\cref{ctds:prop:averaging-Markov:formulas:dist} and
    \cref{ctds:prop:averaging-Markov:formulas:overlap}) give
    $\|I_n - hL\|_{\mathrm{dist},\infty} = 1 - h\, c(L)$. The log seminorm is the right
    derivative of this map at $h = 0$. -/)]
theorem logSeminorm_dist_neg_laplacian
    {L : Matrix ι ι ℝ}
    (hn : 1 < Fintype.card ι)
    (hL : IsLaplacian L) :
    logSeminorm (distSeminorm (consensusSpace ι) ⊤) (-L) = -overlapRate L := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hkerD := kernel_distSeminorm (consensusSpace ι) ⊤
  have hKne := consensusSpace_ne_top hn
  set p := distSeminorm (consensusSpace ι) ⊤ with hpdef
  have hp : p ≠ 0 := seminorm_ne_zero_of_kernel_ne_top (by rw [hkerD]; exact hKne)
  set f : ι × ι → ℝ := fun q ↦ -L q.1 q.2 - L q.2 q.1 +
    ∑ k ∈ (Finset.univ.erase q.1).erase q.2, min (-L q.1 k) (-L q.2 k) with hf
  set c := overlapRate L with hcdef
  have hc : c = sInf (f '' {q : ι × ι | q.1 ≠ q.2}) := rfl
  have hfin : (f '' {q : ι × ι | q.1 ≠ q.2}).Finite := Set.toFinite _
  obtain ⟨i₀, j₀, hij₀⟩ := Fintype.exists_pair_of_one_lt_card hn
  have hfne : (f '' {q : ι × ι | q.1 ≠ q.2}).Nonempty := ⟨_, ⟨(i₀, j₀), hij₀, rfl⟩⟩
  obtain ⟨⟨i₁, j₁⟩, hij₁, hc₁⟩ := hfne.csInf_mem hfin
  rw [← hc] at hc₁
  have hcle : ∀ i j, i ≠ j → c ≤ f (i, j) := fun i j hij ↦ by
    rw [hc]
    exact csInf_le hfin.bddBelow ⟨(i, j), hij, rfl⟩
  have hrow0 : ∀ i, ∑ j, L i j = 0 := fun i ↦ by
    have := congrFun hL.2 i
    simpa [mulVec, dotProduct] using this
  have hoff : ∀ i j, i ≠ j → 0 ≤ -L i j := fun i j hij ↦ by
    simpa using hL.1 i j hij
  set B := ∑ i, ∑ j, |L i j| with hBdef
  have hB : ∀ i j, |L i j| ≤ B := fun i j ↦
    (Finset.single_le_sum (f := fun j ↦ |L i j|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i ↦ ∑ j, |L i j|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB i₀ i₀)
  set h₀ := 1 / (2 * B + |c| + 1) with hh₀
  have hden : 0 < 2 * B + |c| + 1 := by positivity
  have hh₀pos : 0 < h₀ := by positivity
  -- for small `h > 0`, `‖I - h L‖_{dist,∞} = 1 - h c(L)`
  have hmain : ∀ h ∈ Ioo 0 h₀, inducedSeminorm p (1 + h • -L) = 1 - h * c := by
    intro h hh
    have hk : h * (2 * B + |c| + 1) < 1 := by
      have := hh.2
      rw [hh₀, lt_div_iff₀ hden] at this
      exact this
    have e1 : 0 ≤ h * B := mul_nonneg hh.1.le hB0
    have e2 : 0 ≤ h * |c| := mul_nonneg hh.1.le (abs_nonneg _)
    have hk' : 2 * (h * B) + h * |c| + h < 1 := by nlinarith
    have hLB : ∀ i j, h * L i j ≤ h * B := fun i j ↦
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB i j)) hh.1.le
    have hLB' : ∀ i j, -(h * L i j) ≤ h * B := fun i j ↦ by
      have := mul_le_mul_of_nonneg_left ((neg_le_abs (L i j)).trans (hB i j)) hh.1.le
      linarith
    have hhpos : 0 < h := hh.1
    have hhc : h * c ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (le_abs_self c) hh.1.le
      linarith
    set A : Matrix ι ι ℝ := 1 + h • -L with hAdef
    have hAe : ∀ i j, A i j = (if i = j then 1 else 0) - h * L i j := fun i j ↦ by
      simp only [hAdef, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.neg_apply,
        smul_eq_mul]
      ring
    have hAii : ∀ i, A i i = 1 - h * L i i := fun i ↦ by simp [hAe]
    have hAij : ∀ i j, i ≠ j → A i j = -(h * L i j) := fun i j hij ↦ by simp [hAe, hij]
    have hAs : A ∈ rowStochastic ℝ ι := by
      refine mem_rowStochastic_iff_sum.2 ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
      · by_cases hij : i = j
        · subst hij
          rw [hAii]
          linarith [hLB i i]
        · rw [hAij i j hij]
          have := mul_nonneg hh.1.le (hoff i j hij)
          linarith
      · simp [hAe, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow0]
    have hdiag : ∀ i j, -(h * L j i) ≤ 1 - h * L i i := fun i j ↦ by
      linarith [hLB i i, hLB' j i]
    have hm_off : ∀ i j, i ≠ j → ∑ k, min (A i k) (A j k) = h * f (i, j) := by
      intro i j hij
      have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hj]
      have m1 : min (A i i) (A j i) = -(h * L j i) := by
        rw [hAii, hAij j i (Ne.symm hij), min_eq_right (hdiag i j)]
      have m2 : min (A i j) (A j j) = -(h * L i j) := by
        rw [hAii, hAij i j hij, min_eq_left (hdiag j i)]
      have m3 : ∀ k ∈ (Finset.univ.erase i).erase j,
          min (A i k) (A j k) = h * min (-L i k) (-L j k) := by
        intro k hk
        simp only [Finset.mem_erase] at hk
        rw [hAij i k (Ne.symm hk.2.1), hAij j k (Ne.symm hk.1), mul_min_of_nonneg _ _ hh.1.le]
        congr 1 <;> ring
      rw [m1, m2, Finset.sum_congr rfl m3, ← Finset.mul_sum, hf]
      ring
    have hm_diag : ∀ i, ∑ k, min (A i k) (A i k) = 1 := fun i ↦ by
      simp only [min_self]
      exact (mem_rowStochastic_iff_sum.1 hAs).2 i
    have hinf : ⨅ i, ⨅ j, ∑ k, min (A i k) (A j k) = h * c := by
      apply le_antisymm
      · refine (iInf₂_le_of_finite (fun i j ↦ ∑ k, min (A i k) (A j k)) i₁ j₁).trans ?_
        rw [hm_off i₁ j₁ hij₁, hc₁]
      · refine le_ciInf fun i ↦ le_ciInf fun j ↦ ?_
        by_cases hij : i = j
        · subst hij
          rw [hm_diag]
          exact hhc
        · rw [hm_off i j hij]
          exact mul_le_mul_of_nonneg_left (hcle i j hij) hh.1.le
    rw [← ergodicCoeff_eq_inducedSeminorm_distSeminorm hn hAs,
      ergodicCoeff_eq_one_sub_iInf_sum_min hn hAs, hinf]
  have hg : ∀ᶠ h in 𝓝[>] (0 : ℝ), inducedSeminorm p (1 + h • -L) = 1 - h * c := by
    filter_upwards [Ioo_mem_nhdsGT hh₀pos] with h hh
    exact hmain h hh
  have hlin : HasDerivWithinAt (fun h : ℝ ↦ 1 - h * c) (-c) (Ioi 0) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const c).const_sub 1
    simpa using this.hasDerivWithinAt
  have h0val : inducedSeminorm p (1 + (0 : ℝ) • -L) = 1 - 0 * c := by
    simp [inducedSeminorm_one hp]
  have hd := hlin.congr_of_eventuallyEq hg h0val
  exact (uniqueDiffWithinAt_Ioi 0).eq_deriv _ (hasDerivWithinAt_logSeminorm p (-L)) hd

/-- For a Laplacian `L` with `n ≥ 2`, `μ_{proj,1}(-Lᵀ) = -c(L)` for the `ℓ₁` projection seminorm
with kernel `span {𝟙ₙ}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 11.20(i). -/
@[blueprint "ctds:prop:Laplacian-averaging-Markov:rate:proj"
  (title := "Log projection seminorm of a Markov chain")
  (latexEnv := "proposition")
  (statement := /-- Let $L \in \mathbb{R}^{n \times n}$ be a Laplacian matrix with $n \ge 2$,
    and let $c(L)$ be its overlap rate (\cref{ctds:eq:overlap-rate}). For the $\ell_1$
    projection seminorm with kernel $\operatorname{span}\{\mathbb{1}_n\}$
    (\cref{ctds:def:proj-dist-seminorms:proj}),
    \[ \mu_{\mathrm{proj},1}(-L^\top) = -c(L). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Proposition~11.20 (i). -/)
  (proof := /-- Seminorm duality (\cref{ctds:thm:seminorm-duality:log}) gives
    $\mu_{\mathrm{proj},1}(-L^\top) = \mu_{\mathrm{dist},\infty}(-L)$, which equals $-c(L)$ by
    \cref{ctds:prop:Laplacian-averaging-Markov:rate:dist}. -/)]
theorem logSeminorm_proj_neg_transpose_laplacian
    {L : Matrix ι ι ℝ}
    (hn : 1 < Fintype.card ι)
    (hL : IsLaplacian L) :
    logSeminorm (projSeminorm (consensusProj ι) 1) (-Lᵀ) = -overlapRate L := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have h := logSeminorm_distSeminorm_eq (p := ⊤) (q := 1) inferInstance
    (consensusProj_isPerpProj (ι := ι)) (-L)
  rw [transpose_neg] at h
  rw [← h, logSeminorm_dist_neg_laplacian hn hL]

omit [DecidableEq ι] in
/-- The difference of two trajectories of `ẋ = -L x` is a trajectory of the linear system
`ẋ = (-L) x + w` with zero input. -/
@[blueprint "lem:semicontraction-isTrajectoryOn-sub-of-ode-neg-mulVec"
  (title := "Differences of trajectories of a linear flow")
  (latexEnv := "lemma")
  (statement := /-- Let $L \in \mathbb{R}^{n \times n}$ and let $x, y$ be trajectories of
    $\dot x = -Lx$ on $I \subseteq \mathbb{R}$. Then $x - y$ is a trajectory on $I$ of the
    linear system $\dot z = -Lz + w$ with input $w = 0$. -/)
  (proof := /-- Subtract the integral equations of $x$ and $y$. The vector field is linear,
    so the integrands subtract. -/)]
theorem isTrajectoryOn_sub_of_ode_neg_mulVec
    {L : Matrix ι ι ℝ} {x y : ℝ → ι → ℝ} {I : Set ℝ}
    (hx : (ode fun _ z ↦ -(L *ᵥ z)).IsTrajectoryOn (fun _ ↦ ()) x I)
    (hy : (ode fun _ z ↦ -(L *ᵥ z)).IsTrajectoryOn (fun _ ↦ ()) y I) :
    (ContinuousSystem.timeInvariant (fun z w ↦ (-L) *ᵥ z + w) (fun _ _ ↦ ())).IsTrajectoryOn
      (fun _ ↦ 0) (x - y) I := by
  intro a b hab hI
  obtain ⟨hix, hex⟩ := hx a b hab hI
  obtain ⟨hiy, hey⟩ := hy a b hab hI
  have hfun : ∀ τ, (ContinuousSystem.timeInvariant (fun z w ↦ (-L) *ᵥ z + w)
      (fun _ _ ↦ ())).vectorField (fun _ ↦ 0) τ ((x - y) τ) =
      (ode fun _ z ↦ -(L *ᵥ z)).vectorField (fun _ ↦ ()) τ (x τ) -
        (ode fun _ z ↦ -(L *ᵥ z)).vectorField (fun _ ↦ ()) τ (y τ) := fun τ ↦ by
    simp only [ContinuousSystem.vectorField_apply, ContinuousSystem.timeInvariant_F,
      ContinuousSystem.autonomous_F, Pi.sub_apply, neg_mulVec, mulVec_sub, add_zero]
    abel
  simp only [hfun]
  refine ⟨hix.sub hiy, ?_⟩
  rw [intervalIntegral.integral_sub hix hiy, ← hex, ← hey]
  simp only [Pi.sub_apply]
  abel

/-- For a Laplacian `L` with `n ≥ 2`, any two trajectories of `ẋ = -L x` on `[0, T]` satisfy
`‖x(t) - y(t)‖_{dist,∞} ≤ e^{-c(L) t} ‖x(0) - y(0)‖_{dist,∞}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 11.20(ii). -/
@[blueprint "ctds:prop:Laplacian-averaging-Markov:estimates:dist"
  (title := "Contraction of Laplacian flows")
  (latexEnv := "proposition")
  (statement := /-- Let $L \in \mathbb{R}^{n \times n}$ be a Laplacian matrix with $n \ge 2$,
    let $c(L)$ be its overlap rate (\cref{ctds:eq:overlap-rate}) and let $T \in \mathbb{R}$.
    Any two trajectories $x, y$ of $\dot x = -Lx$ on $[0, T]$ satisfy, for $t \in [0, T]$,
    \[ \|x(t) - y(t)\|_{\mathrm{dist},\infty} \le e^{-c(L) t}
      \|x(0) - y(0)\|_{\mathrm{dist},\infty}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Proposition~11.20 (ii). -/)
  (proof := /-- The matrix $-L$ leaves $\operatorname{span}\{\mathbb{1}_n\}$ invariant. Apply the
    bound for linear systems (\cref{ctds:eq:linear-bounds:ct-solution}) to $x - y$, with the
    log seminorm of \cref{ctds:prop:Laplacian-averaging-Markov:rate:dist}. -/)]
theorem laplacian_dist_estimate
    {L : Matrix ι ι ℝ}
    (hn : 1 < Fintype.card ι)
    (hL : IsLaplacian L)
    {T : ℝ} {x y : ℝ → ι → ℝ}
    (hx : (ode fun _ z ↦ -(L *ᵥ z)).IsTrajectoryOn (fun _ ↦ ()) x (Icc 0 T))
    (hy : (ode fun _ z ↦ -(L *ᵥ z)).IsTrajectoryOn (fun _ ↦ ()) y (Icc 0 T))
    {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    distSeminorm (consensusSpace ι) ⊤ (x t - y t) ≤
      Real.exp (-overlapRate L * t) * distSeminorm (consensusSpace ι) ⊤ (x 0 - y 0) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hkerD := kernel_distSeminorm (consensusSpace ι) ⊤
  have hA : ∀ v ∈ kernel (distSeminorm (consensusSpace ι) ⊤),
      (-L) *ᵥ v ∈ kernel (distSeminorm (consensusSpace ι) ⊤) := by
    intro v hv
    rw [hkerD] at hv ⊢
    obtain ⟨c, rfl⟩ := (mem_consensusSpace_iff v).1 hv
    rw [mulVec_smul, neg_mulVec, hL.2, neg_zero, smul_zero]
    exact zero_mem _
  have h := linear_ct_bound
    (seminorm_ne_zero_of_kernel_ne_top (by rw [hkerD]; exact consensusSpace_ne_top hn)) hA
    continuous_const (isTrajectoryOn_sub_of_ode_neg_mulVec hx hy) t ht
  simp only [map_zero, mul_zero, intervalIntegral.integral_zero, add_zero,
    logSeminorm_dist_neg_laplacian hn hL] at h
  exact h

/-- For a Laplacian `L` with `n ≥ 2`, any two trajectories of `π̇ = -Lᵀ π` on `[0, T]` with
`π(0), σ(0) ∈ Δₙ` satisfy `d_TV(π(t), σ(t)) ≤ e^{-c(L) t} d_TV(π(0), σ(0))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 11.20(ii). -/
@[blueprint "ctds:prop:Laplacian-averaging-Markov:estimates:tv"
  (title := "Contraction of continuous-time Markov chains")
  (latexEnv := "proposition")
  (statement := /-- Let $L \in \mathbb{R}^{n \times n}$ be a Laplacian matrix with $n \ge 2$,
    let $c(L)$ be its overlap rate (\cref{ctds:eq:overlap-rate}) and let $T \in \mathbb{R}$.
    Any two trajectories $\pi, \sigma$ of $\dot \pi = -L^\top \pi$ on $[0, T]$ with
    $\pi(0), \sigma(0) \in \Delta_n$ satisfy, for $t \in [0, T]$,
    \[ d_{\mathrm{TV}}(\pi(t), \sigma(t)) \le e^{-c(L) t}
      d_{\mathrm{TV}}(\pi(0), \sigma(0)). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Proposition~11.20 (ii). -/)
  (proof := /-- The sum $\mathbb{1}_n^\top \pi$ is constant, so $\pi - \sigma$ stays in
    $\mathbb{1}_n^\perp$, where the $\ell_1$ projection seminorm equals $2 d_{\mathrm{TV}}$. The
    bound with a conserved quantity (\cref{ctds:rem:conserved-linear:ct}) applies with the log
    seminorm of \cref{ctds:prop:Laplacian-averaging-Markov:rate:proj}. -/)]
theorem laplacian_dTV_estimate
    {L : Matrix ι ι ℝ}
    (hn : 1 < Fintype.card ι)
    (hL : IsLaplacian L)
    {T : ℝ} {π σ : ℝ → ι → ℝ}
    (hπ : (ode fun _ z ↦ -(Lᵀ *ᵥ z)).IsTrajectoryOn (fun _ ↦ ()) π (Icc 0 T))
    (hσ : (ode fun _ z ↦ -(Lᵀ *ᵥ z)).IsTrajectoryOn (fun _ ↦ ()) σ (Icc 0 T))
    (hπ0 : π 0 ∈ simplex ι)
    (hσ0 : σ 0 ∈ simplex ι)
    {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    dTV (π t) (σ t) ≤ Real.exp (-overlapRate L * t) * dTV (π 0) (σ 0) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hPn := consensusProj_isPerpProj (ι := ι)
  have hkerP := kernel_projSeminorm (p := 1) hPn
  have hA : ∀ v ∈ perp (kernel (projSeminorm (consensusProj ι) 1)),
      (-Lᵀ) *ᵥ v ∈ perp (kernel (projSeminorm (consensusProj ι) 1)) := by
    intro v hv
    rw [hkerP, mem_perp_consensusSpace_iff] at hv ⊢
    have : ∑ i, ((-Lᵀ) *ᵥ v) i = -((1 : ι → ℝ) ⬝ᵥ (Lᵀ *ᵥ v)) := by
      simp [neg_mulVec, one_dotProduct]
    rw [this, dotProduct_mulVec, vecMul_transpose, hL.2, zero_dotProduct, neg_zero]
  -- the entries of a trajectory of `π̇ = -Lᵀ π` have constant sum
  have h1 : ∀ (_ : ℝ) (z : ι → ℝ), (1 : ι → ℝ) ⬝ᵥ -(Lᵀ *ᵥ z) = 0 := fun _ z ↦ by
    rw [dotProduct_neg, dotProduct_mulVec, vecMul_transpose, hL.2, zero_dotProduct, neg_zero]
  have hsum : ∀ ρ : ℝ → ι → ℝ,
      (ode fun _ z ↦ -(Lᵀ *ᵥ z)).IsTrajectoryOn (fun _ ↦ ()) ρ (Icc 0 T) →
      ∀ s ∈ Icc 0 T, ∑ i, ρ s i = ∑ i, ρ 0 i := fun ρ hρ s hs ↦ by
    have h := hρ.map_eq_of_map_vectorField_eq_zero
      (ℓ := LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ (1 : ι → ℝ))) h1 hs.1
      (Icc_subset_Icc le_rfl hs.2)
    simpa only [LinearMap.coe_toContinuousLinearMap', dotProductBilin_apply_apply,
      one_dotProduct] using h
  have hz : ∀ s ∈ Icc 0 T, (π - σ) s ∈ perp (kernel (projSeminorm (consensusProj ι) 1)) := by
    intro s hs
    rw [hkerP, mem_perp_consensusSpace_iff]
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hsum π hπ s hs, hsum σ hσ s hs, hπ0.2,
      hσ0.2, sub_self]
  have hp0 := seminorm_ne_zero_of_kernel_ne_top (by rw [hkerP]; exact consensusSpace_ne_top hn)
  have h := linear_ct_bound_of_perp_invariant hp0 hA
    (π - σ) (fun _ ↦ 0) T continuous_const
    (isTrajectoryOn_sub_of_ode_neg_mulVec (L := Lᵀ) hπ hσ) (hz 0 ⟨le_rfl, ht.1.trans ht.2⟩)
    (fun _ ↦ zero_mem _) t ht
  simp only [map_zero, mul_zero, intervalIntegral.integral_zero, add_zero,
    logSeminorm_proj_neg_transpose_laplacian hn hL] at h
  have hz0 := hz 0 ⟨le_rfl, ht.1.trans ht.2⟩
  have hzt := hz t ht
  rw [hkerP] at hz0 hzt
  rw [projSeminorm_apply, projSeminorm_apply, hPn.mulVec_eq.1 _ hz0,
    hPn.mulVec_eq.1 _ hzt] at h
  unfold dTV
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right h zero_le_two

/-! ### Spectra of real symmetric matrices -/

section Spectral

variable {S : Matrix ι ι ℝ}

/-- Rayleigh bound on `𝟙ᗮ`: if `f ≤ M` on the spectrum of `S` minus its simple eigenvalue `c`,
then `Σᵢ f(λᵢ) (bᵢ ⬝ᵥ v)² ≤ M (v ⬝ᵥ v)` for `v ⊥ 𝟙`. -/
@[blueprint "lem:semicontraction-sum-mul-sq-le"
  (title := "A Rayleigh bound on the complement of the all-ones vector")
  (latexEnv := "lemma")
  (statement := /-- Let $S \in \mathbb{R}^{n \times n}$ be symmetric with orthonormal eigenbasis
    $b_1, \dots, b_n$ and eigenvalues $\lambda_1, \dots, \lambda_n$. Let
    $S \mathbb{1}_n = c \mathbb{1}_n$, with $c$ a simple root of the characteristic polynomial
    of $S$, and let $f : \mathbb{R} \to \mathbb{R}$ and $M \in \mathbb{R}$ satisfy
    $f(\mu) \le M$ for every eigenvalue $\mu \neq c$ of $S$. Then every $v$ with
    $v^\top \mathbb{1}_n = 0$ satisfies
    \[ \sum_i f(\lambda_i) (b_i^\top v)^2 \le M\, v^\top v. \] -/)
  (proof := /-- Parseval's identity (\cref{lem:isHermitian-dotProduct-eq-sum-eigenvectorBasis})
    gives $M\, v^\top v = \sum_i M (b_i^\top v)^2$. Compare the sums term by term. A nonzero
    coordinate $b_i^\top v$ belongs to an eigenvalue $\lambda_i \neq c$
    (\cref{lem:isHermitian-eigenvalues-ne-of-dotProduct-ne-zero}). -/)]
theorem sum_mul_sq_le (hS : S.IsHermitian) {c : ℝ} (hc : S *ᵥ 1 = c • 1)
    (hmult : S.charpoly.rootMultiplicity c = 1) {v : ι → ℝ} (hv : v ⬝ᵥ 1 = 0) {f : ℝ → ℝ}
    {M : ℝ} (hf : ∀ μ ∈ spectrum ℝ S, μ ≠ c → f μ ≤ M) :
    ∑ i, f (hS.eigenvalues i) * (⇑(hS.eigenvectorBasis i) ⬝ᵥ v) ^ 2 ≤ M * (v ⬝ᵥ v) := by
  rw [hS.dotProduct_eq_sum_eigenvectorBasis v v, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : ⇑(hS.eigenvectorBasis i) ⬝ᵥ v = 0
  · simp [hi]
  · rw [← sq]
    exact mul_le_mul_of_nonneg_right (hf _ (hS.eigenvalues_mem_spectrum_real i)
      (hS.eigenvalues_ne_of_dotProduct_ne_zero hc hmult hv hi)) (sq_nonneg _)

/-- A real symmetric `S` with `1 < n` and a simple eigenvalue `c` has an eigenvalue `≠ c`. -/
@[blueprint "lem:semicontraction-exists-mem-spectrum-ne"
  (title := "A second eigenvalue")
  (latexEnv := "lemma")
  (statement := /-- Let $S \in \mathbb{R}^{n \times n}$, $n \ge 2$, be symmetric and let $c$ be
    a simple root of its characteristic polynomial. Then $S$ has an eigenvalue
    $\mu \neq c$. -/)
  (proof := /-- Two distinct indices $i \neq j$ give eigenvalues $\lambda_i$ and $\lambda_j$,
    and at most one of them equals $c$ (\cref{lem:isHermitian-eq-of-eigenvalues-eq}). -/)]
theorem exists_mem_spectrum_ne (hS : S.IsHermitian) {c : ℝ}
    (hmult : S.charpoly.rootMultiplicity c = 1) (hn : 1 < Fintype.card ι) :
    ∃ μ ∈ spectrum ℝ S, μ ≠ c := by
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card hn
  by_contra! h
  exact hij (hS.eq_of_eigenvalues_eq hmult (h _ (hS.eigenvalues_mem_spectrum_real i))
    (h _ (hS.eigenvalues_mem_spectrum_real j)))

omit [DecidableEq ι] in
/-- For a real symmetric `S` with `S 𝟙 = c 𝟙`, every eigenvector of an eigenvalue `μ ≠ c` is
orthogonal to `𝟙`. -/
@[blueprint "lem:semicontraction-eigenvector-perp"
  (title := "Eigenvectors orthogonal to the all-ones vector")
  (latexEnv := "lemma")
  (statement := /-- Let $S \in \mathbb{R}^{n \times n}$ be symmetric with
    $S \mathbb{1}_n = c \mathbb{1}_n$, and let $\mu \neq c$. Then every $w \in \mathbb{R}^n$ with
    $S w = \mu w$ satisfies $w^\top \mathbb{1}_n = 0$. -/)
  (proof := /-- By symmetry,
    $\mu\, w^\top \mathbb{1}_n = (S w)^\top \mathbb{1}_n = w^\top S \mathbb{1}_n
    = c\, w^\top \mathbb{1}_n$, and $\mu \neq c$. -/)]
theorem dotProduct_one_eq_zero_of_mulVec_eq_smul (hS : S.IsHermitian) {c μ : ℝ}
    (hc : S *ᵥ 1 = c • 1) (hμc : μ ≠ c) {w : ι → ℝ} (hw : S *ᵥ w = μ • w) :
    w ⬝ᵥ 1 = 0 := by
  have h : (S *ᵥ w) ⬝ᵥ 1 = w ⬝ᵥ (S *ᵥ 1) := by
    rw [dotProduct_comm, hS.isSymm.dotProduct_mulVec_comm]
  rw [hw, hc, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
  exact (mul_eq_zero.1 (by linarith : (μ - c) * (w ⬝ᵥ 1) = 0)).resolve_left
    (sub_ne_zero.2 hμc)

/-- The essential spectral radius of a real symmetric matrix, through its real spectrum. -/
@[blueprint "lem:semicontraction-essSpecRadius-of-isHermitian"
  (title := "The essential spectral radius of a symmetric matrix")
  (latexEnv := "lemma")
  (statement := /-- For a symmetric $S \in \mathbb{R}^{n \times n}$, the essential spectral
    radius (\cref{ctds:lemma:disagreement-seminorms:symmetric:ess-spec-radius}) is
    $\rho_{\mathrm{ess}}(S) = \sup\{|\mu| : \mu \in \mathbb{R} \text{ an eigenvalue of } S,
    \ \mu \neq 1\}$. -/)
  (proof := /-- Rewrite the complex spectrum with
    \cref{lem:spectrum-complexify-of-isHermitian}. -/)]
theorem essSpecRadius_of_isHermitian (hS : S.IsHermitian) :
    essSpecRadius S = sSup ((fun μ : ℝ ↦ |μ|) '' (spectrum ℝ S \ {1})) := by
  rw [essSpecRadius, spectrum_complexify_of_isHermitian hS, ← Complex.ofReal_one,
    ← Set.image_singleton, ← Set.image_sdiff Complex.ofReal_injective, Set.image_image]
  simp only [Complex.norm_real, Real.norm_eq_abs]

/-- The essential spectral abscissa of a real symmetric matrix, through its real spectrum. -/
@[blueprint "lem:semicontraction-essSpecAbscissa-of-isHermitian"
  (title := "The essential spectral abscissa of a symmetric matrix")
  (latexEnv := "lemma")
  (statement := /-- For a symmetric $S \in \mathbb{R}^{n \times n}$, the essential spectral
    abscissa (\cref{ctds:lemma:disagreement-seminorms:symmetric:ess-spec-abscissa}) is
    $\alpha_{\mathrm{ess}}(S) = \sup\{\mu \in \mathbb{R} : \mu \text{ an eigenvalue of } S,
    \ \mu \neq 0\}$. -/)
  (proof := /-- Rewrite the complex spectrum with
    \cref{lem:spectrum-complexify-of-isHermitian}. -/)]
theorem essSpecAbscissa_of_isHermitian (hS : S.IsHermitian) :
    essSpecAbscissa S = sSup (spectrum ℝ S \ {0}) := by
  rw [essSpecAbscissa, spectrum_complexify_of_isHermitian hS, ← Complex.ofReal_zero,
    ← Set.image_singleton, ← Set.image_sdiff Complex.ofReal_injective, Set.image_image]
  simp only [Complex.ofReal_re, Set.image_id']

end Spectral

/-! ### The disagreement seminorm -/

section Disagreement

/-- Membership in `(ker ‖·‖_dis)ᗮ`: orthogonality to `𝟙`. -/
@[blueprint "lem:semicontraction-mem-perp-kernel-disagreement-iff"
  (title := "The complement of the kernel of the disagreement seminorm")
  (latexEnv := "lemma")
  (statement := /-- For $n \ge 1$ and $v \in \mathbb{R}^n$, $v$ lies in the perpendicular
    complement of the kernel of the disagreement seminorm
    (\cref{ctds:exa:seminorms:ii:disagreement}) if and only if $v^\top \mathbb{1}_n = 0$. -/)
  (proof := /-- The kernel of the disagreement seminorm is
    $\operatorname{span}\{\mathbb{1}_n\}$. -/)]
theorem mem_perp_kernel_disagreement_iff [Nonempty ι] {v : ι → ℝ} :
    v ∈ perp (kernel (disagreement ι)) ↔ v ⬝ᵥ 1 = 0 := by
  rw [kernel_disagreement, mem_perp_consensusSpace_iff, dotProduct_one]

/-- `Πₙ` is its own square root. -/
@[blueprint "lem:semicontraction-sqrt-consensusProj"
  (title := "The square root of the consensus projection")
  (latexEnv := "lemma")
  (statement := /-- For $n \ge 1$, the positive semidefinite square root of $\Pi_n$
    (\cref{def:laplacian-consensusProj}) is $\Pi_n^{1/2} = \Pi_n$. -/)
  (proof := /-- $\Pi_n$ is positive semidefinite and $\Pi_n \Pi_n = \Pi_n$, so $\Pi_n$ is the
    unique positive semidefinite square root of itself. -/)]
theorem sqrt_consensusProj [Nonempty ι] :
    CFC.sqrt (consensusProj ι) = consensusProj ι :=
  CFC.sqrt_unique consensusProj_isPerpProj.mul_self
    (nonneg_iff_posSemidef.2 posSemidef_consensusProj)

/-- The disagreement seminorm is the positive semidefinite seminorm of `Πₙ`. -/
@[blueprint "lem:semicontraction-disagreement-eq-psdSeminorm"
  (title := "The disagreement seminorm as a weighted seminorm")
  (latexEnv := "lemma")
  (statement := /-- For $n \ge 1$, the disagreement seminorm
    (\cref{ctds:exa:seminorms:ii:disagreement}) is the seminorm
    $v \mapsto \|P^{1/2} v\|_2$ of $P = \Pi_n$ (\cref{def:semicontraction-psdSeminorm}). -/)
  (proof := /-- $\Pi_n^{1/2} = \Pi_n$ by \cref{lem:semicontraction-sqrt-consensusProj}. -/)]
theorem disagreement_eq_psdSeminorm [Nonempty ι] :
    disagreement ι = psdSeminorm (consensusProj ι) := by
  rw [psdSeminorm, sqrt_consensusProj]
  rfl

/-- On `𝟙ᗮ`, `‖v‖_dis² = v ⬝ᵥ v`. -/
@[blueprint "lem:semicontraction-disagreement-sq"
  (title := "The disagreement seminorm on the complement of the all-ones vector")
  (latexEnv := "lemma")
  (statement := /-- For $n \ge 1$ and $v \in \mathbb{R}^n$ with $v^\top \mathbb{1}_n = 0$,
    $\|v\|_{2,\Pi_n}^2 = v^\top v$. -/)
  (proof := /-- $\|v\|_{2,\Pi_n}^2 = v^\top \Pi_n v$ by
    \cref{lem:semicontraction-disagreement-eq-psdSeminorm}, and $\Pi_n v = v$. -/)]
theorem disagreement_sq [Nonempty ι] {v : ι → ℝ} (hv : v ⬝ᵥ 1 = 0) :
    disagreement ι v ^ 2 = v ⬝ᵥ v := by
  rw [disagreement_eq_psdSeminorm, psdSeminorm_sq posSemidef_consensusProj,
    consensusProj_isPerpProj.mulVec_eq.1 v
      ((mem_perp_consensusSpace_iff v).2 (by rwa [← dotProduct_one]))]

/-- The induced disagreement seminorm of `A` with `𝟙ᵀ A = 𝟙ᵀ` is `R` when
`‖A v‖² ≤ R² ‖v‖²` on `𝟙ᗮ`, with equality at some nonzero `w ⊥ 𝟙`. -/
@[blueprint "lem:semicontraction-inducedSeminorm-disagreement-eq"
  (title := "Computing the induced disagreement seminorm")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$, $n \ge 1$, with
    $\mathbb{1}_n^\top A = \mathbb{1}_n^\top$, and let $R \ge 0$ satisfy
    $\|A v\|_2^2 \le R^2 \|v\|_2^2$ for every $v$ with $v^\top \mathbb{1}_n = 0$, with equality
    at some $w \neq 0$ with $w^\top \mathbb{1}_n = 0$. Then $\|A\|_{2,\Pi_n} = R$. -/)
  (proof := /-- $A$ maps $\mathbb{1}_n^\perp$ to itself, and there the disagreement seminorm is
    the Euclidean norm (\cref{lem:semicontraction-disagreement-sq}). The bound gives
    $\|A\|_{2,\Pi_n} \le R$ (\cref{lem:semicontraction-inducedSeminorm-le}), and $w$ gives
    $\|A\|_{2,\Pi_n} \ge R$ (\cref{lem:semicontraction-le-inducedSeminorm}). -/)]
theorem inducedSeminorm_disagreement_eq [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : 1 ᵥ* A = 1) {R : ℝ} (hR : 0 ≤ R)
    (hle : ∀ v : ι → ℝ, v ⬝ᵥ 1 = 0 → (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ R ^ 2 * (v ⬝ᵥ v))
    {w : ι → ℝ} (hw0 : w ≠ 0) (hw1 : w ⬝ᵥ 1 = 0)
    (hw : (A *ᵥ w) ⬝ᵥ (A *ᵥ w) = R ^ 2 * (w ⬝ᵥ w)) :
    inducedSeminorm (disagreement ι) A = R := by
  have hA1 : ∀ v : ι → ℝ, v ⬝ᵥ 1 = 0 → (A *ᵥ v) ⬝ᵥ 1 = 0 := fun v hv ↦ by
    rw [dotProduct_comm, dotProduct_mulVec, hA, dotProduct_comm, hv]
  have hd := apply_nonneg (disagreement ι)
  refine le_antisymm (inducedSeminorm_le _ A hR fun v hv ↦ ?_) ?_
  · rw [mem_perp_kernel_disagreement_iff] at hv
    have h := hle v hv
    rw [← disagreement_sq (hA1 v hv), ← disagreement_sq hv, ← mul_pow] at h
    exact (pow_le_pow_iff_left₀ (hd _) (mul_nonneg hR (hd _)) two_ne_zero).1 h
  · have h := le_inducedSeminorm (disagreement ι) A (mem_perp_kernel_disagreement_iff.2 hw1)
    have hww : 0 < w ⬝ᵥ w := by simpa using dotProduct_self_star_pos_iff.2 hw0
    have hpos : 0 < disagreement ι w := by
      refine (hd w).lt_of_ne fun h0 ↦ hww.ne ?_
      rw [← disagreement_sq hw1, ← h0, zero_pow two_ne_zero]
    have heq : disagreement ι (A *ᵥ w) = R * disagreement ι w := by
      rw [← disagreement_sq (hA1 w hw1), ← disagreement_sq hw1, ← mul_pow] at hw
      exact (pow_left_inj₀ (hd _) (mul_nonneg hR (hd _)) two_ne_zero).1 hw
    rw [heq] at h
    exact le_of_mul_le_mul_right h hpos

end Disagreement

/-! ### Linear matrix inequalities in `Πₙ` -/

section LMI

/-- `Πₙ M = M` when the columns of `M` sum to `0`. -/
@[blueprint "lem:semicontraction-consensusProj-mul-of-vecMul"
  (title := "The consensus projection fixes matrices with zero column sums")
  (latexEnv := "lemma")
  (statement := /-- For $M \in \mathbb{R}^{n \times n}$ with $\mathbb{1}_n^\top M = 0$,
    $\Pi_n M = M$. -/)
  (proof := /-- $\Pi_n = I_n - \frac{1}{n} \mathbb{1}_n \mathbb{1}_n^\top$ and
    $\mathbb{1}_n \mathbb{1}_n^\top M = 0$. -/)]
theorem consensusProj_mul_of_vecMul {M : Matrix ι ι ℝ} (h : 1 ᵥ* M = 0) :
    consensusProj ι * M = M := by
  have hJ : (of fun _ _ ↦ (1 : ℝ)) * M = 0 := by
    ext i j
    simpa [Matrix.mul_apply, vecMul, dotProduct] using congrFun h j
  rw [consensusProj, sub_mul, one_mul, Matrix.smul_mul, hJ, smul_zero, sub_zero]

/-- `Πₙ A = A - (1/n) 𝟙 𝟙ᵀ` when the columns of `A` sum to `1`. -/
@[blueprint "lem:semicontraction-consensusProj-mul-of-vecMul-one"
  (title := "The consensus projection times a column-stochastic matrix")
  (latexEnv := "lemma")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$ with
    $\mathbb{1}_n^\top A = \mathbb{1}_n^\top$,
    $\Pi_n A = A - \frac{1}{n} \mathbb{1}_n \mathbb{1}_n^\top$. -/)
  (proof := /-- $\Pi_n = I_n - \frac{1}{n} \mathbb{1}_n \mathbb{1}_n^\top$ and
    $\mathbb{1}_n \mathbb{1}_n^\top A = \mathbb{1}_n \mathbb{1}_n^\top$. -/)]
theorem consensusProj_mul_of_vecMul_one {A : Matrix ι ι ℝ} (h : 1 ᵥ* A = 1) :
    consensusProj ι * A = A - (Fintype.card ι : ℝ)⁻¹ • of fun _ _ ↦ (1 : ℝ) := by
  have hJ : (of fun _ _ ↦ (1 : ℝ)) * A = of fun _ _ ↦ (1 : ℝ) := by
    ext i j
    simpa [Matrix.mul_apply, vecMul, dotProduct] using congrFun h j
  rw [consensusProj, sub_mul, one_mul, Matrix.smul_mul, hJ]

/-- `A Πₙ = A - (1/n) 𝟙 𝟙ᵀ` when the rows of `A` sum to `1`. -/
@[blueprint "lem:semicontraction-mul-consensusProj-of-mulVec-one"
  (title := "A row-stochastic matrix times the consensus projection")
  (latexEnv := "lemma")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$ with $A \mathbb{1}_n = \mathbb{1}_n$,
    $A \Pi_n = A - \frac{1}{n} \mathbb{1}_n \mathbb{1}_n^\top$. -/)
  (proof := /-- $\Pi_n = I_n - \frac{1}{n} \mathbb{1}_n \mathbb{1}_n^\top$ and
    $A \mathbb{1}_n \mathbb{1}_n^\top = \mathbb{1}_n \mathbb{1}_n^\top$. -/)]
theorem mul_consensusProj_of_mulVec_one {A : Matrix ι ι ℝ} (h : A *ᵥ 1 = 1) :
    A * consensusProj ι = A - (Fintype.card ι : ℝ)⁻¹ • of fun _ _ ↦ (1 : ℝ) := by
  have hJ : A * (of fun _ _ ↦ (1 : ℝ)) = of fun _ _ ↦ (1 : ℝ) := by
    ext i j
    simpa [Matrix.mul_apply, mulVec, dotProduct] using congrFun h i
  rw [consensusProj, mul_sub, mul_one, Matrix.mul_smul, hJ]

/-- `Mᵀ Πₙ = Mᵀ` when the columns of `M` sum to `0`. -/
@[blueprint "lem:semicontraction-transpose-mul-consensusProj-of-vecMul"
  (title := "The transpose of a matrix with zero column sums")
  (latexEnv := "lemma")
  (statement := /-- For $M \in \mathbb{R}^{n \times n}$ with $\mathbb{1}_n^\top M = 0$,
    $M^\top \Pi_n = M^\top$. -/)
  (proof := /-- Transpose \cref{lem:semicontraction-consensusProj-mul-of-vecMul}, using
    $\Pi_n^\top = \Pi_n$. -/)]
theorem transpose_mul_consensusProj_of_vecMul {M : Matrix ι ι ℝ} (h : 1 ᵥ* M = 0) :
    Mᵀ * consensusProj ι = Mᵀ := by
  calc Mᵀ * consensusProj ι = Mᵀ * (consensusProj ι)ᵀ := by rw [consensusProj_transpose]
    _ = (consensusProj ι * M)ᵀ := (transpose_mul _ _).symm
    _ = Mᵀ := by rw [consensusProj_mul_of_vecMul h]

/-- The LMI `-Q ⪯ b Πₙ`, for symmetric `Q` with `Q 𝟙 = 0`, holds iff `-b ‖v‖² ≤ vᵀ Q v` for
every `v ⊥ 𝟙`. -/
@[blueprint "lem:semicontraction-neg-le-smul-consensusProj-iff"
  (title := "A linear matrix inequality in the consensus projection")
  (latexEnv := "lemma")
  (statement := /-- Let $Q \in \mathbb{R}^{n \times n}$, $n \ge 1$, be symmetric with
    $Q \mathbb{1}_n = 0$, and let $b \in \mathbb{R}$. Then $-Q \preceq b\, \Pi_n$ if and only if
    $-b\, v^\top v \le v^\top Q v$ for every $v$ with $v^\top \mathbb{1}_n = 0$. -/)
  (proof := /-- Every $x$ satisfies $x^\top \Pi_n x = \|\Pi_n x\|_2^2$ and
    $x^\top Q x = (\Pi_n x)^\top Q (\Pi_n x)$, with $\Pi_n x \perp \mathbb{1}_n$. On
    $\mathbb{1}_n^\perp$, $\Pi_n v = v$. -/)]
theorem neg_le_smul_consensusProj_iff [Nonempty ι] {Q : Matrix ι ι ℝ} (hQ : Qᵀ = Q)
    (hQ1 : Q *ᵥ 1 = 0) (b : ℝ) :
    -Q ≤ b • consensusProj ι ↔
      ∀ v : ι → ℝ, v ⬝ᵥ 1 = 0 → -b * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Q *ᵥ v) := by
  have hPr := consensusProj_isPerpProj (ι := ι)
  have hPt := hPr.transpose_eq
  have hPP := hPr.mul_self
  have hfix : ∀ v : ι → ℝ, v ⬝ᵥ 1 = 0 → consensusProj ι *ᵥ v = v := fun v hv ↦
    hPr.mulVec_eq.1 v ((mem_perp_consensusSpace_iff v).2 (by rwa [← dotProduct_one]))
  have hherm : (b • consensusProj ι + Q).IsHermitian := by
    simp only [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_add,
      transpose_smul, hPt, hQ]
  -- `xᵀ Πₙ x = ‖Πₙ x‖²` and `xᵀ Q x = (Πₙ x)ᵀ Q (Πₙ x)`
  have hP2 : ∀ x : ι → ℝ, x ⬝ᵥ (consensusProj ι *ᵥ x) =
      (consensusProj ι *ᵥ x) ⬝ᵥ (consensusProj ι *ᵥ x) := fun x ↦ by
    calc x ⬝ᵥ (consensusProj ι *ᵥ x)
        = x ⬝ᵥ (consensusProj ι *ᵥ (consensusProj ι *ᵥ x)) := by rw [mulVec_mulVec, hPP]
      _ = _ := by rw [dotProduct_mulVec, ← mulVec_transpose, hPt]
  have h1Q : ∀ x : ι → ℝ, (1 : ι → ℝ) ⬝ᵥ (Q *ᵥ x) = 0 := fun x ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, hQ, hQ1, zero_dotProduct]
  have hQ2 : ∀ x : ι → ℝ, x ⬝ᵥ (Q *ᵥ x) =
      (consensusProj ι *ᵥ x) ⬝ᵥ (Q *ᵥ (consensusProj ι *ᵥ x)) := fun x ↦ by
    rw [consensusProj_mulVec, mulVec_sub, mulVec_smul, hQ1, smul_zero, sub_zero,
      sub_dotProduct, smul_dotProduct, h1Q, smul_zero, sub_zero]
  have hP1 : ∀ x : ι → ℝ, (consensusProj ι *ᵥ x) ⬝ᵥ 1 = 0 := fun x ↦ by
    rw [dotProduct_one]
    exact sum_consensusProj_mulVec x
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  simp only [sub_neg_eq_add, hherm, true_and, star_trivial, add_mulVec, smul_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  refine ⟨fun h v hv ↦ ?_, fun h x ↦ ?_⟩
  · have := h v
    rw [hfix v hv] at this
    linarith
  · have := h _ (hP1 x)
    rw [hP2 x, hQ2 x]
    linarith

/-- `-λ₂(Q)` is the least `b` with `-Q ⪯ b Πₙ`, for symmetric `Q` with `Q 𝟙 = 0`. -/
@[blueprint "lem:semicontraction-isLeast-neg-le-smul-consensusProj"
  (title := "The algebraic connectivity as the optimal value of a linear matrix inequality")
  (latexEnv := "lemma")
  (statement := /-- Let $Q \in \mathbb{R}^{n \times n}$, $n \ge 2$, be symmetric with
    $Q \mathbb{1}_n = 0$. Then $-\lambda_2(Q)$ (\cref{def:laplacian-algebraicConnectivity}) is
    the least $b \in \mathbb{R}$ with $-Q \preceq b\, \Pi_n$. -/)
  (proof := /-- By \cref{lem:semicontraction-neg-le-smul-consensusProj-iff}, $b$ is feasible if
    and only if $-b \le v^\top Q v$ for all unit vectors $v \perp \mathbb{1}_n$. The least value
    of this quadratic form is $\lambda_2(Q)$, and it is attained
    (\cref{ctds:lemma:alg-conn:i-min}). -/)]
theorem isLeast_neg_le_smul_consensusProj (hn : 1 < Fintype.card ι)
    {Q : Matrix ι ι ℝ} (hQ : Qᵀ = Q) (hQ1 : Q *ᵥ 1 = 0) :
    IsLeast {b | -Q ≤ b • consensusProj ι} (-algebraicConnectivity Q) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  refine ⟨(neg_le_smul_consensusProj_iff hQ hQ1 _).2 fun v hv ↦ ?_, fun b hb ↦ ?_⟩
  · rw [neg_neg]
    exact algebraicConnectivity_mul_le Q (by rwa [← dotProduct_one])
  · obtain ⟨v, ⟨hv1, hvv⟩, hv⟩ := (isLeast_algebraicConnectivity hn Q).1
    have h := (neg_le_smul_consensusProj_iff hQ hQ1 b).1 hb v hv1
    rw [hvv, mul_one] at h
    simp only at hv
    linarith

/-- The LMI for the induced disagreement seminorm of a matrix with `A 𝟙 = c 𝟙`. -/
@[blueprint "lem:semicontraction-isLeast-inducedSeminorm-disagreement"
  (title := "The induced disagreement seminorm as the optimal value of an LMI")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$, $n \ge 2$, with
    $A \mathbb{1}_n = c \mathbb{1}_n$. Then
    \[ \|A\|_{2,\Pi_n} = \min\{b \ge 0 : A^\top \Pi_n A \preceq b^2 \Pi_n\}. \] -/)
  (proof := /-- The disagreement seminorm is the weighted seminorm of $P = \Pi_n$
    (\cref{lem:semicontraction-disagreement-eq-psdSeminorm}), whose kernel
    $\operatorname{span}\{\mathbb{1}_n\}$ is invariant under $A$. Apply
    \cref{ctds:lemma:wellp-seminorms-ell2:invariant:seminorm}. -/)]
theorem isLeast_inducedSeminorm_disagreement (hn : 1 < Fintype.card ι) {A : Matrix ι ι ℝ}
    {c : ℝ} (hA : A *ᵥ 1 = c • 1) :
    IsLeast {b | 0 ≤ b ∧ Aᵀ * consensusProj ι * A ≤ b ^ 2 • consensusProj ι}
      (inducedSeminorm (disagreement ι) A) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hPr := consensusProj_isPerpProj (ι := ι)
  have hPsd := posSemidef_consensusProj (ι := ι)
  have hPK : ∀ v, consensusProj ι *ᵥ v = 0 ↔ v ∈ consensusSpace ι := fun v ↦
    ⟨fun h ↦ by simpa [h] using (hPr v).2, fun h ↦ hPr.mulVec_eq.2 v h⟩
  have hAK : ∀ v ∈ consensusSpace ι, A *ᵥ v ∈ consensusSpace ι := fun v hv ↦ by
    obtain ⟨a, rfl⟩ := (mem_consensusSpace_iff v).1 hv
    rw [mulVec_smul, hA, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self 1)
  rw [disagreement_eq_psdSeminorm]
  exact isLeast_inducedSeminorm_psdSeminorm_of_invariant hPsd hPK hAK

/-- The LMI for the log disagreement seminorm of a matrix with `A 𝟙 = c 𝟙`. -/
@[blueprint "lem:semicontraction-isLeast-logSeminorm-disagreement"
  (title := "The log disagreement seminorm as the optimal value of an LMI")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$, $n \ge 2$, with
    $A \mathbb{1}_n = c \mathbb{1}_n$. Then
    \[ \mu_{2,\Pi_n}(A) = \min\{b \in \mathbb{R} : \Pi_n A + A^\top \Pi_n \preceq 2b\, \Pi_n\}.
    \] -/)
  (proof := /-- The disagreement seminorm is the weighted seminorm of $P = \Pi_n$
    (\cref{lem:semicontraction-disagreement-eq-psdSeminorm}), whose kernel
    $\operatorname{span}\{\mathbb{1}_n\}$ is invariant under $A$. Apply
    \cref{ctds:lemma:wellp-seminorms-ell2:invariant:log-seminorm}. -/)]
theorem isLeast_logSeminorm_disagreement (hn : 1 < Fintype.card ι) {A : Matrix ι ι ℝ}
    {c : ℝ} (hA : A *ᵥ 1 = c • 1) :
    IsLeast {b | consensusProj ι * A + Aᵀ * consensusProj ι ≤ (2 * b) • consensusProj ι}
      (logSeminorm (disagreement ι) A) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hPr := consensusProj_isPerpProj (ι := ι)
  have hPsd := posSemidef_consensusProj (ι := ι)
  have hPK : ∀ v, consensusProj ι *ᵥ v = 0 ↔ v ∈ consensusSpace ι := fun v ↦
    ⟨fun h ↦ by simpa [h] using (hPr v).2, fun h ↦ hPr.mulVec_eq.2 v h⟩
  have hAK : ∀ v ∈ consensusSpace ι, A *ᵥ v ∈ consensusSpace ι := fun v hv ↦ by
    obtain ⟨a, rfl⟩ := (mem_consensusSpace_iff v).1 hv
    rw [mulVec_smul, hA, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self 1)
  rw [disagreement_eq_psdSeminorm]
  exact isLeast_logSeminorm_psdSeminorm_of_invariant hPsd hPK (consensusSpace_ne_top hn) hAK

end LMI

/-- For `A` symmetric and row stochastic, `‖A‖_{2,Πₙ} = ‖A - (1/n) 𝟙ₙ 𝟙ₙᵀ‖₂`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.21(i). -/
@[blueprint "ctds:lemma:disagreement-seminorms:symmetric:eq-norm"
  (title := "The disagreement seminorm of a symmetric stochastic matrix as a 2-norm")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$, $n \ge 1$, be symmetric and row
    stochastic. Then
    \[ \|A\|_{2,\Pi_n} = \bigl\|A - \tfrac{1}{n} \mathbb{1}_n \mathbb{1}_n^\top\bigr\|_2. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.21 (i). -/)
  (proof := /-- The columns and the rows of $A$ sum to $1$, so
    $\Pi_n A \Pi_n = A - \frac{1}{n} \mathbb{1}_n \mathbb{1}_n^\top$, and
    \cref{ctds:lemma:wellp-seminorms:projection} gives the $2$-norm. -/)]
theorem inducedSeminorm_disagreement_eq_opNorm_of_isSymm
    [Nonempty ι]
    {A : Matrix ι ι ℝ}
    (hA : A ∈ rowStochastic ℝ ι)
    (hsym : A.IsSymm) :
    inducedSeminorm (disagreement ι) A =
      (lpNorm ℝ 2).opNorm (A - (Fintype.card ι : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ))) := by
  obtain ⟨-, hA1⟩ := mem_rowStochastic.1 hA
  have hcol : 1 ᵥ* A = 1 := by rw [← mulVec_transpose, hsym.eq, hA1]
  have hPAP : consensusProj ι * A * consensusProj ι =
      A - (Fintype.card ι : ℝ)⁻¹ • of fun _ _ ↦ (1 : ℝ) := by
    rw [consensusProj_mul_of_vecMul_one hcol, ← mul_consensusProj_of_mulVec_one hA1,
      Matrix.mul_assoc, consensusProj_isPerpProj.mul_self]
  exact (inducedSeminorm_projection consensusProj_isPerpProj A).trans (by rw [hPAP])

/-- For `A` row stochastic with `n ≥ 2`, `‖A‖_{2,Πₙ} = min {b ≥ 0 : Aᵀ Πₙ A ⪯ b² Πₙ}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.21(i). -/
@[blueprint "ctds:lemma:disagreement-seminorms:symmetric:lmi"
  (title := "The disagreement seminorm of a stochastic matrix as the value of an LMI")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$, $n \ge 2$, be row stochastic. Then
    \[ \|A\|_{2,\Pi_n} = \min\{b \ge 0 : A^\top \Pi_n A \preceq b^2 \Pi_n\}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.21 (i). -/)
  (proof := /-- $A \mathbb{1}_n = \mathbb{1}_n$. Apply
    \cref{lem:semicontraction-isLeast-inducedSeminorm-disagreement}. -/)]
theorem isLeast_inducedSeminorm_disagreement_of_rowStochastic
    {A : Matrix ι ι ℝ}
    (hn : 1 < Fintype.card ι)
    (hA : A ∈ rowStochastic ℝ ι) :
    IsLeast {b | 0 ≤ b ∧ Aᵀ * consensusProj ι * A ≤ b ^ 2 • consensusProj ι}
      (inducedSeminorm (disagreement ι) A) :=
  isLeast_inducedSeminorm_disagreement hn (c := 1)
    (by rw [(mem_rowStochastic.1 hA).2, one_smul])

/-- For `A` symmetric, row stochastic and primitive with `n ≥ 2`, `‖A‖_{2,Πₙ} = ρ_ess(A)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.21(i). -/
@[blueprint "ctds:lemma:disagreement-seminorms:symmetric:eq-ess-radius"
  (title := "The disagreement seminorm of a symmetric stochastic matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$, $n \ge 2$, be symmetric, row
    stochastic and primitive. Then $\|A\|_{2,\Pi_n} = \rho_{\mathrm{ess}}(A)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.21 (i). -/)
  (proof := /-- By the Perron-Frobenius theorem, $1$ is a simple eigenvalue of $A$
    (\cref{ctds:thm:pf:iii:simple}).  Let $R$ be the largest modulus of the eigenvalues other
    than $1$.  For $v \perp \mathbb{1}_n$ the eigen-coordinate of the eigenvalue $1$ vanishes
    (\cref{lem:isHermitian-eigenvectorBasis-dotProduct-eq-zero}), so
    $\|A v\|_2^2 \le R^2 \|v\|_2^2$ (\cref{lem:isHermitian-mulVec-dotProduct-mulVec-eq-sum}),
    with equality at an eigenvector of an eigenvalue of modulus $R$.  Since
    $\|v\|_{2,\Pi_n} = \|v\|_2$ on $\mathbb{1}_n^\perp$, this gives
    $\|A\|_{2,\Pi_n} = R = \rho_{\mathrm{ess}}(A)$. -/)]
theorem inducedSeminorm_disagreement_eq_essSpecRadius_of_isSymm
    {A : Matrix ι ι ℝ}
    (hn : 1 < Fintype.card ι)
    (hA : A ∈ rowStochastic ℝ ι)
    (hsym : A.IsSymm)
    (hprim : A.IsPrimitive) :
    inducedSeminorm (disagreement ι) A = essSpecRadius A := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨-, hA1⟩ := mem_rowStochastic.1 hA
  have hH : A.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hsym.eq]
  have hcol : 1 ᵥ* A = 1 := by rw [← mulVec_transpose, hsym.eq, hA1]
  have hc : A *ᵥ 1 = (1 : ℝ) • 1 := by rw [hA1, one_smul]
  have hmult : A.charpoly.rootMultiplicity 1 = 1 := by
    have h := perron_frobenius_rootMultiplicity_eq_one hprim.isIrreducible
    rwa [realSpectralRadius_eq_one_of_mem_rowStochastic hA] at h
  have hEfin : (spectrum ℝ A \ {1}).Finite := A.finite_real_spectrum.sdiff
  obtain ⟨μ₀, hμ₀, hμ₀1⟩ := exists_mem_spectrum_ne hH hmult hn
  have hEne : (spectrum ℝ A \ {1}).Nonempty := ⟨μ₀, hμ₀, hμ₀1⟩
  rw [essSpecRadius_of_isHermitian hH]
  -- the largest modulus `R` of the eigenvalues other than `1`
  set R := sSup ((fun μ : ℝ ↦ |μ|) '' (spectrum ℝ A \ {1})) with hR
  have hRmem : R ∈ (fun μ : ℝ ↦ |μ|) '' (spectrum ℝ A \ {1}) :=
    (hEne.image _).csSup_mem (hEfin.image _)
  have hRle : ∀ μ ∈ spectrum ℝ A \ {1}, |μ| ≤ R := fun μ hμ ↦
    le_csSup (hEfin.image _).bddAbove ⟨μ, hμ, rfl⟩
  obtain ⟨μR, hμR, hμRR⟩ := hRmem
  have hR0 : 0 ≤ R := hμRR ▸ abs_nonneg μR
  obtain ⟨w, hw0, hw⟩ := (mem_spectrum_iff_exists_eigenpair A μR).1 hμR.1
  have hw1 := dotProduct_one_eq_zero_of_mulVec_eq_smul hH hc hμR.2 hw
  refine inducedSeminorm_disagreement_eq hcol hR0 (fun v hv ↦ ?_) hw0 hw1 ?_
  · rw [hH.mulVec_dotProduct_mulVec_eq_sum]
    refine sum_mul_sq_le hH hc hmult hv (f := fun μ ↦ μ ^ 2) fun μ hμ hμ1 ↦ ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg μ) (hRle μ ⟨hμ, hμ1⟩) 2
  · rw [hw, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hμRR, sq_abs]
    ring

/-- For `A` symmetric, row stochastic and primitive with `n ≥ 2`, `ρ_ess(A) < 1`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.21(i). -/
@[blueprint "ctds:lemma:disagreement-seminorms:symmetric:ess-radius-lt-one"
  (title := "The essential spectral radius of a symmetric stochastic matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$, $n \ge 2$, be symmetric, row
    stochastic and primitive. Then $\rho_{\mathrm{ess}}(A) < 1$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.21 (i). -/)
  (proof := /-- The eigenvalues of $A$ are real. By the Perron-Frobenius theorem, $1$ is a
    simple eigenvalue (\cref{ctds:thm:pf:iii:simple}), so $A$ has an eigenvalue other than
    $1$, and every such eigenvalue $\mu$ has $|\mu| < 1$
    (\cref{lem:abs-lt-one-of-mem-rowStochastic-of-isPrimitive}). The maximum of
    the finitely many moduli is attained. -/)]
theorem essSpecRadius_lt_one_of_isSymm
    {A : Matrix ι ι ℝ}
    (hn : 1 < Fintype.card ι)
    (hA : A ∈ rowStochastic ℝ ι)
    (hsym : A.IsSymm)
    (hprim : A.IsPrimitive) :
    essSpecRadius A < 1 := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hH : A.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hsym.eq]
  have hmult : A.charpoly.rootMultiplicity 1 = 1 := by
    have h := perron_frobenius_rootMultiplicity_eq_one hprim.isIrreducible
    rwa [realSpectralRadius_eq_one_of_mem_rowStochastic hA] at h
  have hEfin : (spectrum ℝ A \ {1}).Finite := A.finite_real_spectrum.sdiff
  obtain ⟨μ₀, hμ₀, hμ₀1⟩ := exists_mem_spectrum_ne hH hmult hn
  have hEne : (spectrum ℝ A \ {1}).Nonempty := ⟨μ₀, hμ₀, hμ₀1⟩
  rw [essSpecRadius_of_isHermitian hH]
  obtain ⟨μR, hμR, hμRR⟩ := (hEne.image (fun μ : ℝ ↦ |μ|)).csSup_mem (hEfin.image _)
  rw [← hμRR]
  exact abs_lt_one_of_mem_rowStochastic_of_isPrimitive hA hprim hμR.1 hμR.2

/-- For `A` symmetric and row stochastic with `n ≥ 2`, and `L = Iₙ - A`,
`μ_{2,Πₙ}(-L) = min {b : -L ⪯ b Πₙ}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.21(i). -/
@[blueprint "ctds:lemma:disagreement-seminorms:symmetric:log-lmi"
  (title := "The log disagreement seminorm of a symmetric Laplacian as the value of an LMI")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$, $n \ge 2$, be symmetric and row
    stochastic, and let $L = I_n - A$. Then
    \[ \mu_{2,\Pi_n}(-L) = \min\{b \in \mathbb{R} : -L \preceq b\, \Pi_n\}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.21 (i). -/)
  (proof := /-- $L$ is symmetric and $L \mathbb{1}_n = 0$, so
    $\Pi_n (-L) + (-L)^\top \Pi_n = -2L$. Apply
    \cref{lem:semicontraction-isLeast-logSeminorm-disagreement}. -/)]
theorem isLeast_logSeminorm_disagreement_of_isSymm
    {A : Matrix ι ι ℝ}
    (hn : 1 < Fintype.card ι)
    (hA : A ∈ rowStochastic ℝ ι)
    (hsym : A.IsSymm) :
    IsLeast {b | -(1 - A) ≤ b • consensusProj ι} (logSeminorm (disagreement ι) (-(1 - A))) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨-, hA1⟩ := mem_rowStochastic.1 hA
  have hcol : 1 ᵥ* A = 1 := by rw [← mulVec_transpose, hsym.eq, hA1]
  set L := 1 - A with hL
  have hLT : Lᵀ = L := by rw [hL, transpose_sub, transpose_one, hsym.eq]
  have hL1 : L *ᵥ 1 = 0 := by rw [hL, sub_mulVec, one_mulVec, hA1, sub_self]
  have hLc : 1 ᵥ* L = 0 := by rw [hL, vecMul_sub, vecMul_one, hcol, sub_self]
  have hnL1 : -L *ᵥ 1 = (0 : ℝ) • 1 := by rw [neg_mulVec, hL1, neg_zero, zero_smul]
  have hset : {b : ℝ | consensusProj ι * -L + (-L)ᵀ * consensusProj ι ≤ (2 * b) •
      consensusProj ι} = {b | -L ≤ b • consensusProj ι} := by
    have hQT : (L + L)ᵀ = L + L := by rw [transpose_add, hLT]
    have hQ1 : (L + L) *ᵥ 1 = 0 := by rw [add_mulVec, hL1, add_zero]
    ext b
    simp only [Set.mem_ofPred_eq]
    rw [Matrix.mul_neg, transpose_neg, Matrix.neg_mul, consensusProj_mul_of_vecMul hLc,
      transpose_mul_consensusProj_of_vecMul hLc, hLT, ← neg_add,
      neg_le_smul_consensusProj_iff hQT hQ1, neg_le_smul_consensusProj_iff hLT hL1]
    refine forall_congr' fun v ↦ imp_congr_right fun _ ↦ ?_
    rw [add_mulVec, dotProduct_add]
    constructor <;> intro h <;> linarith
  exact hset ▸ isLeast_logSeminorm_disagreement hn hnL1

/-- For `A` symmetric and row stochastic with `n ≥ 2`, and `L = Iₙ - A`,
`μ_{2,Πₙ}(-L) = -λ₂(L)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.21(i). -/
@[blueprint "ctds:lemma:disagreement-seminorms:symmetric:log-eq-alg-conn"
  (title := "The log disagreement seminorm of a symmetric Laplacian")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$, $n \ge 2$, be symmetric and row
    stochastic, and let $L = I_n - A$. Then $\mu_{2,\Pi_n}(-L) = -\lambda_2(L)$
    (\cref{def:laplacian-algebraicConnectivity}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.21 (i). -/)
  (proof := /-- Both numbers are the least $b$ with $-L \preceq b\, \Pi_n$, by
    \cref{ctds:lemma:disagreement-seminorms:symmetric:log-lmi} and
    \cref{lem:semicontraction-isLeast-neg-le-smul-consensusProj}. -/)]
theorem logSeminorm_disagreement_eq_neg_algebraicConnectivity_of_isSymm
    {A : Matrix ι ι ℝ}
    (hn : 1 < Fintype.card ι)
    (hA : A ∈ rowStochastic ℝ ι)
    (hsym : A.IsSymm) :
    logSeminorm (disagreement ι) (-(1 - A)) = -algebraicConnectivity (1 - A) := by
  obtain ⟨-, hA1⟩ := mem_rowStochastic.1 hA
  have hLT : (1 - A)ᵀ = 1 - A := by rw [transpose_sub, transpose_one, hsym.eq]
  have hL1 : (1 - A) *ᵥ 1 = 0 := by rw [sub_mulVec, one_mulVec, hA1, sub_self]
  exact (isLeast_logSeminorm_disagreement_of_isSymm hn hA hsym).unique
    (isLeast_neg_le_smul_consensusProj hn hLT hL1)

/-- For `A` symmetric, row stochastic and primitive with `n ≥ 2`, and `L = Iₙ - A`,
`μ_{2,Πₙ}(-L) = α_ess(-L)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.21(i). -/
@[blueprint "ctds:lemma:disagreement-seminorms:symmetric:log-eq-ess-abscissa"
  (title := "The log disagreement seminorm of a symmetric Laplacian is spectral")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$, $n \ge 2$, be symmetric, row
    stochastic and primitive, and let $L = I_n - A$. Then
    $\mu_{2,\Pi_n}(-L) = \alpha_{\mathrm{ess}}(-L)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.21 (i). -/)
  (proof := /-- Let $m$ be the largest eigenvalue of $A$ other than $1$, which is simple
    (\cref{ctds:thm:pf:iii:simple}).  For $v \perp \mathbb{1}_n$ the eigen-coordinate of the
    eigenvalue $1$ vanishes, so $v^\top A v \le m\, v^\top v$, with equality at an eigenvector
    of $m$.  Hence $\lambda_2(L) = 1 - m$, and $m - 1$ is the largest nonzero eigenvalue of
    $-L$.  Conclude with
    \cref{ctds:lemma:disagreement-seminorms:symmetric:log-eq-alg-conn}. -/)]
theorem logSeminorm_disagreement_eq_essSpecAbscissa_of_isSymm
    {A : Matrix ι ι ℝ}
    (hn : 1 < Fintype.card ι)
    (hA : A ∈ rowStochastic ℝ ι)
    (hsym : A.IsSymm)
    (hprim : A.IsPrimitive) :
    logSeminorm (disagreement ι) (-(1 - A)) = essSpecAbscissa (-(1 - A)) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨-, hA1⟩ := mem_rowStochastic.1 hA
  have hH : A.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hsym.eq]
  have hc : A *ᵥ 1 = (1 : ℝ) • 1 := by rw [hA1, one_smul]
  have hmult : A.charpoly.rootMultiplicity 1 = 1 := by
    have h := perron_frobenius_rootMultiplicity_eq_one hprim.isIrreducible
    rwa [realSpectralRadius_eq_one_of_mem_rowStochastic hA] at h
  have hEfin : (spectrum ℝ A \ {1}).Finite := A.finite_real_spectrum.sdiff
  obtain ⟨μ₀, hμ₀, hμ₀1⟩ := exists_mem_spectrum_ne hH hmult hn
  have hEne : (spectrum ℝ A \ {1}).Nonempty := ⟨μ₀, hμ₀, hμ₀1⟩
  -- the largest eigenvalue `m` of `A` other than `1`
  set m := sSup (spectrum ℝ A \ {1}) with hm_def
  have hm : m ∈ spectrum ℝ A \ {1} := hEne.csSup_mem hEfin
  have hmle : ∀ μ ∈ spectrum ℝ A \ {1}, μ ≤ m := fun μ hμ ↦ le_csSup hEfin.bddAbove hμ
  rw [logSeminorm_disagreement_eq_neg_algebraicConnectivity_of_isSymm hn hA hsym]
  set L := 1 - A with hL
  have hLT : Lᵀ = L := by rw [hL, transpose_sub, transpose_one, hsym.eq]
  have hnL : -L = A - 1 := by rw [hL, neg_sub]
  have hHnL : (-L).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_neg, hLT]
  have hLv : ∀ v : ι → ℝ, v ⬝ᵥ (L *ᵥ v) = v ⬝ᵥ v - v ⬝ᵥ (A *ᵥ v) := fun v ↦ by
    rw [hL, sub_mulVec, one_mulVec, dotProduct_sub]
  -- `λ₂(L) = 1 - m`
  have hconn : algebraicConnectivity L = 1 - m := by
    refine le_antisymm ?_ ?_
    · obtain ⟨w, hw0, hw⟩ := (mem_spectrum_iff_exists_eigenpair A m).1 hm.1
      have hw1 := dotProduct_one_eq_zero_of_mulVec_eq_smul hH hc hm.2 hw
      have h := algebraicConnectivity_mul_le L (v := w) (by rwa [← dotProduct_one])
      rw [hLv, hw, dotProduct_smul, smul_eq_mul] at h
      exact le_of_mul_le_mul_right (by linarith)
        (by simpa using dotProduct_self_star_pos_iff.2 hw0)
    · obtain ⟨v, ⟨hv1, hvv⟩, hv⟩ := (isLeast_algebraicConnectivity hn L).1
      simp only at hv
      have h := sum_mul_sq_le hH hc hmult hv1 (f := fun μ ↦ μ) (M := m) fun μ hμ hμ1 ↦
        hmle μ ⟨hμ, hμ1⟩
      rw [← hH.dotProduct_mulVec_eq_sum, hvv, mul_one] at h
      rw [← hv, hLv, hvv]
      linarith
  -- `m - 1` is the largest eigenvalue of `-L` other than `0`
  have hG : IsGreatest (spectrum ℝ (-L) \ {0}) (m - 1) := by
    refine ⟨⟨?_, sub_ne_zero.2 hm.2⟩, fun μ hμ ↦ ?_⟩
    · obtain ⟨w, hw0, hw⟩ := (mem_spectrum_iff_exists_eigenpair A m).1 hm.1
      refine (mem_spectrum_iff_exists_eigenpair _ _).2 ⟨w, hw0, ?_⟩
      rw [hnL, sub_mulVec, one_mulVec, hw, sub_smul, one_smul]
    · obtain ⟨w, hw0, hw⟩ := (mem_spectrum_iff_exists_eigenpair _ μ).1 hμ.1
      have hAw : A *ᵥ w = (μ + 1) • w := by
        rw [hnL, sub_mulVec, one_mulVec, sub_eq_iff_eq_add] at hw
        rw [hw, add_smul, one_smul]
      have h := hmle (μ + 1) ⟨(mem_spectrum_iff_exists_eigenpair A _).2 ⟨w, hw0, hAw⟩,
        fun h ↦ hμ.2 (by simpa using h)⟩
      linarith
  rw [essSpecAbscissa_of_isHermitian hHnL, hG.csSup_eq, hconn]
  ring

/-- For `A` symmetric, row stochastic and primitive with `n ≥ 2`, and `L = Iₙ - A`,
`α_ess(-L) < 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.21(i). -/
@[blueprint "ctds:lemma:disagreement-seminorms:symmetric:ess-abscissa-neg"
  (title := "The essential spectral abscissa of a symmetric Laplacian")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$, $n \ge 2$, be symmetric, row
    stochastic and primitive, and let $L = I_n - A$. Then $\alpha_{\mathrm{ess}}(-L) < 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.21 (i). -/)
  (proof := /-- Let $m$ be the largest eigenvalue of $A$ other than $1$. The largest nonzero
    eigenvalue of $-L$ is $m - 1$, and $|m| < 1$
    (\cref{lem:abs-lt-one-of-mem-rowStochastic-of-isPrimitive}). -/)]
theorem essSpecAbscissa_neg_lt_zero_of_isSymm
    {A : Matrix ι ι ℝ}
    (hn : 1 < Fintype.card ι)
    (hA : A ∈ rowStochastic ℝ ι)
    (hsym : A.IsSymm)
    (hprim : A.IsPrimitive) :
    essSpecAbscissa (-(1 - A)) < 0 := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hH : A.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hsym.eq]
  have hmult : A.charpoly.rootMultiplicity 1 = 1 := by
    have h := perron_frobenius_rootMultiplicity_eq_one hprim.isIrreducible
    rwa [realSpectralRadius_eq_one_of_mem_rowStochastic hA] at h
  have hEfin : (spectrum ℝ A \ {1}).Finite := A.finite_real_spectrum.sdiff
  obtain ⟨μ₀, hμ₀, hμ₀1⟩ := exists_mem_spectrum_ne hH hmult hn
  have hEne : (spectrum ℝ A \ {1}).Nonempty := ⟨μ₀, hμ₀, hμ₀1⟩
  -- the largest eigenvalue `m` of `A` other than `1`
  set m := sSup (spectrum ℝ A \ {1}) with hm_def
  have hm : m ∈ spectrum ℝ A \ {1} := hEne.csSup_mem hEfin
  have hmle : ∀ μ ∈ spectrum ℝ A \ {1}, μ ≤ m := fun μ hμ ↦ le_csSup hEfin.bddAbove hμ
  set L := 1 - A with hL
  have hLT : Lᵀ = L := by rw [hL, transpose_sub, transpose_one, hsym.eq]
  have hnL : -L = A - 1 := by rw [hL, neg_sub]
  have hHnL : (-L).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_neg, hLT]
  -- `m - 1` is the largest eigenvalue of `-L` other than `0`
  have hG : IsGreatest (spectrum ℝ (-L) \ {0}) (m - 1) := by
    refine ⟨⟨?_, sub_ne_zero.2 hm.2⟩, fun μ hμ ↦ ?_⟩
    · obtain ⟨w, hw0, hw⟩ := (mem_spectrum_iff_exists_eigenpair A m).1 hm.1
      refine (mem_spectrum_iff_exists_eigenpair _ _).2 ⟨w, hw0, ?_⟩
      rw [hnL, sub_mulVec, one_mulVec, hw, sub_smul, one_smul]
    · obtain ⟨w, hw0, hw⟩ := (mem_spectrum_iff_exists_eigenpair _ μ).1 hμ.1
      have hAw : A *ᵥ w = (μ + 1) • w := by
        rw [hnL, sub_mulVec, one_mulVec, sub_eq_iff_eq_add] at hw
        rw [hw, add_smul, one_smul]
      have h := hmle (μ + 1) ⟨(mem_spectrum_iff_exists_eigenpair A _).2 ⟨w, hw0, hAw⟩,
        fun h ↦ hμ.2 (by simpa using h)⟩
      linarith
  rw [essSpecAbscissa_of_isHermitian hHnL, hG.csSup_eq]
  linarith [le_abs_self m, abs_lt_one_of_mem_rowStochastic_of_isPrimitive hA hprim hm.1 hm.2]

/-- For `A` doubly stochastic, irreducible and with positive diagonal, with `n ≥ 2`, the largest
eigenvalue `T` of `Aᵀ A` other than `1` satisfies `ρ_ess(Aᵀ A) = T` and `0 ≤ T < 1`, bounds
`‖A v‖₂² ≤ T ‖v‖₂²` for `v ⊥ 𝟙`, and the bound is attained at some `w ≠ 0` with `w ⊥ 𝟙`. -/
private theorem exists_essSpecRadius_transpose_mul_eq
    {A : Matrix ι ι ℝ}
    (hn : 1 < Fintype.card ι)
    (hA : A ∈ doublyStochastic ℝ ι)
    (hirr : A.IsIrreducible)
    (hdiag : ∀ i, 0 < A i i) :
    ∃ T, essSpecRadius (Aᵀ * A) = T ∧ 0 ≤ T ∧ T < 1 ∧
      (∀ v : ι → ℝ, v ⬝ᵥ 1 = 0 → (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ T * (v ⬝ᵥ v)) ∧
      ∃ w : ι → ℝ, w ≠ 0 ∧ w ⬝ᵥ 1 = 0 ∧ (A *ᵥ w) ⬝ᵥ (A *ᵥ w) = T * (w ⬝ᵥ w) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨hnn, hA1, hcol⟩ := mem_doublyStochastic.1 hA
  -- `M = Aᵀ A` is symmetric, row-stochastic, with the simple eigenvalue `1`
  set M := Aᵀ * A with hM
  have hMH : M.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hM, transpose_mul,
      transpose_transpose]
  have hM1 : M *ᵥ 1 = 1 := by rw [hM, ← mulVec_mulVec, hA1, mulVec_transpose, hcol]
  have hMc : M *ᵥ 1 = (1 : ℝ) • 1 := by rw [hM1, one_smul]
  have hMs : M ∈ rowStochastic ℝ ι := mem_rowStochastic.2
    ⟨fun i j ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hnn k i) (hnn k j), hM1⟩
  have hmult : M.charpoly.rootMultiplicity 1 = 1 := by
    have h : M.charpoly.rootMultiplicity M.realSpectralRadius = 1 :=
      perron_frobenius_rootMultiplicity_eq_one (isIrreducible_transpose_mul hirr hdiag)
    rwa [realSpectralRadius_eq_one_of_mem_rowStochastic hMs] at h
  -- `‖A v‖² = vᵀ M v`, so the eigenvalues of `M` are nonnegative
  have hAM : ∀ v : ι → ℝ, (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (M *ᵥ v) := fun v ↦ by
    rw [hM, ← mulVec_mulVec, dotProduct_mulVec v Aᵀ, vecMul_transpose]
  have hM0 : ∀ μ ∈ spectrum ℝ M, 0 ≤ μ := fun μ hμ ↦ by
    obtain ⟨w, hw0, hw⟩ := (mem_spectrum_iff_exists_eigenpair M μ).1 hμ
    have h := hAM w
    rw [hw, dotProduct_smul, smul_eq_mul] at h
    have h2 : 0 ≤ (A *ᵥ w) ⬝ᵥ (A *ᵥ w) := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    exact le_of_mul_le_mul_right (by linarith)
      (by simpa using dotProduct_self_star_pos_iff.2 hw0)
  -- the largest eigenvalue `T` of `M` other than `1`
  have hEfin : (spectrum ℝ M \ {1}).Finite := M.finite_real_spectrum.sdiff
  obtain ⟨μ₀, hμ₀, hμ₀1⟩ := exists_mem_spectrum_ne hMH hmult hn
  have hEne : (spectrum ℝ M \ {1}).Nonempty := ⟨μ₀, hμ₀, hμ₀1⟩
  set T := sSup ((fun μ : ℝ ↦ |μ|) '' (spectrum ℝ M \ {1})) with hT
  have hTmem : T ∈ (fun μ : ℝ ↦ |μ|) '' (spectrum ℝ M \ {1}) :=
    (hEne.image _).csSup_mem (hEfin.image _)
  have hTle : ∀ μ ∈ spectrum ℝ M \ {1}, |μ| ≤ T := fun μ hμ ↦
    le_csSup (hEfin.image _).bddAbove ⟨μ, hμ, rfl⟩
  obtain ⟨μT, hμT, hμTT⟩ := hTmem
  simp only at hμTT
  rw [abs_of_nonneg (hM0 μT hμT.1)] at hμTT
  have hT0 : 0 ≤ T := hμTT ▸ hM0 μT hμT.1
  have hT1 : T < 1 := by
    have h := norm_le_realSpectralRadius M ((ofReal_mem_spectrum_complexify_iff M μT).2 hμT.1)
    rw [realSpectralRadius_eq_one_of_mem_rowStochastic hMs, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hM0 μT hμT.1)] at h
    exact hμTT ▸ lt_of_le_of_ne h hμT.2
  have hle : ∀ v : ι → ℝ, v ⬝ᵥ 1 = 0 → (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ T * (v ⬝ᵥ v) := fun v hv ↦ by
    rw [hAM, hMH.dotProduct_mulVec_eq_sum]
    exact sum_mul_sq_le hMH hMc hmult hv (f := fun μ ↦ μ) fun μ hμ hμ1 ↦
      (le_abs_self μ).trans (hTle μ ⟨hμ, hμ1⟩)
  obtain ⟨w, hw0, hw⟩ := (mem_spectrum_iff_exists_eigenpair M μT).1 hμT.1
  have hw1 := dotProduct_one_eq_zero_of_mulVec_eq_smul hMH hMc hμT.2 hw
  refine ⟨T, essSpecRadius_of_isHermitian hMH, hT0, hT1, hle, w, hw0, hw1, ?_⟩
  rw [hAM, hw, dotProduct_smul, smul_eq_mul, hμTT]

/-- For `A` doubly stochastic with `n ≥ 2`, `‖A‖_{2,Πₙ} = min {b ≥ 0 : Aᵀ Πₙ A ⪯ b² Πₙ}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.21(ii). -/
@[blueprint "ctds:lemma:disagreement-seminorms:doubly-stochastic:lmi"
  (title := "The disagreement seminorm of a doubly stochastic matrix as the value of an LMI")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$, $n \ge 2$, be doubly stochastic. Then
    \[ \|A\|_{2,\Pi_n} = \min\{b \ge 0 : A^\top \Pi_n A \preceq b^2 \Pi_n\}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.21 (ii). -/)
  (proof := /-- $A$ is row stochastic. Apply
    \cref{ctds:lemma:disagreement-seminorms:symmetric:lmi}. -/)]
theorem isLeast_inducedSeminorm_disagreement_of_doublyStochastic
    {A : Matrix ι ι ℝ}
    (hn : 1 < Fintype.card ι)
    (hA : A ∈ doublyStochastic ℝ ι) :
    IsLeast {b | 0 ≤ b ∧ Aᵀ * consensusProj ι * A ≤ b ^ 2 • consensusProj ι}
      (inducedSeminorm (disagreement ι) A) :=
  isLeast_inducedSeminorm_disagreement_of_rowStochastic hn
    (mem_rowStochastic.2 ⟨(mem_doublyStochastic.1 hA).1, (mem_doublyStochastic.1 hA).2.1⟩)

/-- For `A` doubly stochastic, irreducible and with positive diagonal, with `n ≥ 2`,
`‖A‖_{2,Πₙ} = ρ_ess(Aᵀ A)^{1/2}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.21(ii). -/
@[blueprint "ctds:lemma:disagreement-seminorms:doubly-stochastic:eq-ess-radius"
  (title := "The disagreement seminorm of a doubly stochastic matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$, $n \ge 2$, be doubly stochastic and
    irreducible with $a_{ii} > 0$ for all $i$. Then
    $\|A\|_{2,\Pi_n} = \sqrt{\rho_{\mathrm{ess}}(A^\top A)}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.21 (ii). -/)
  (proof := /-- The matrix $M = A^\top A$ is symmetric and row stochastic, and it is
    irreducible because $A$ is irreducible with a positive diagonal
    (\cref{lem:isIrreducible-transpose-mul}).  So $1$ is a simple eigenvalue of
    $M$ (\cref{ctds:thm:pf:iii:simple}), and the eigenvalues of $M$ are nonnegative because
    $v^\top M v = \|A v\|_2^2$.  Let $T$ be the largest eigenvalue of $M$ other than $1$.  For
    $v \perp \mathbb{1}_n$, $\|A v\|_2^2 = v^\top M v \le T \|v\|_2^2$
    (\cref{lem:isHermitian-dotProduct-mulVec-eq-sum}), with equality at an eigenvector of
    $T$, so $\|A\|_{2,\Pi_n} = \sqrt{T} = \sqrt{\rho_{\mathrm{ess}}(A^\top A)}$. -/)]
theorem inducedSeminorm_disagreement_eq_sqrt_essSpecRadius
    {A : Matrix ι ι ℝ}
    (hn : 1 < Fintype.card ι)
    (hA : A ∈ doublyStochastic ℝ ι)
    (hirr : A.IsIrreducible)
    (hdiag : ∀ i, 0 < A i i) :
    inducedSeminorm (disagreement ι) A = Real.sqrt (essSpecRadius (Aᵀ * A)) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨-, -, hcol⟩ := mem_doublyStochastic.1 hA
  obtain ⟨T, hρ, hT0, -, hle, w, hw0, hw1, hw⟩ :=
    exists_essSpecRadius_transpose_mul_eq hn hA hirr hdiag
  rw [hρ]
  refine inducedSeminorm_disagreement_eq hcol (Real.sqrt_nonneg T) (fun v hv ↦ ?_) hw0 hw1 ?_
  · rw [Real.sq_sqrt hT0]
    exact hle v hv
  · rw [Real.sq_sqrt hT0, hw]

/-- For `A` doubly stochastic, irreducible and with positive diagonal, with `n ≥ 2`,
`ρ_ess(Aᵀ A)^{1/2} < 1`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.21(ii). -/
@[blueprint "ctds:lemma:disagreement-seminorms:doubly-stochastic:ess-radius-lt-one"
  (title := "The essential spectral radius of a doubly stochastic Gram matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$, $n \ge 2$, be doubly stochastic and
    irreducible with $a_{ii} > 0$ for all $i$. Then
    $\sqrt{\rho_{\mathrm{ess}}(A^\top A)} < 1$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.21 (ii). -/)
  (proof := /-- The matrix $M = A^\top A$ is symmetric, row stochastic and irreducible
    (\cref{lem:isIrreducible-transpose-mul}), so $\rho(M) = 1$ is a simple
    eigenvalue (\cref{ctds:thm:pf:iii:simple}) and every other eigenvalue of $M$, which is
    nonnegative, is less than $1$. -/)]
theorem sqrt_essSpecRadius_transpose_mul_lt_one
    {A : Matrix ι ι ℝ}
    (hn : 1 < Fintype.card ι)
    (hA : A ∈ doublyStochastic ℝ ι)
    (hirr : A.IsIrreducible)
    (hdiag : ∀ i, 0 < A i i) :
    Real.sqrt (essSpecRadius (Aᵀ * A)) < 1 := by
  obtain ⟨T, hρ, -, hT1, -⟩ := exists_essSpecRadius_transpose_mul_eq hn hA hirr hdiag
  rw [hρ]
  exact (Real.sqrt_lt' one_pos).2 (by rw [one_pow]; exact hT1)

/-- For `A` doubly stochastic with `n ≥ 2`, and `L = Iₙ - A`,
`μ_{2,Πₙ}(-L) = min {b : -Πₙ L - Lᵀ Πₙ ⪯ 2 b Πₙ}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.21(ii). -/
@[blueprint "ctds:lemma:disagreement-seminorms:doubly-stochastic:log-lmi"
  (title := "The log disagreement seminorm of a balanced Laplacian as the value of an LMI")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$, $n \ge 2$, be doubly stochastic, and
    let $L = I_n - A$. Then
    \[ \mu_{2,\Pi_n}(-L) = \min\{b \in \mathbb{R} : -\Pi_n L - L^\top \Pi_n \preceq
      2b\, \Pi_n\}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.21 (ii). -/)
  (proof := /-- $-L \mathbb{1}_n = 0$. Apply
    \cref{lem:semicontraction-isLeast-logSeminorm-disagreement}. -/)]
theorem isLeast_logSeminorm_disagreement_of_doublyStochastic
    {A : Matrix ι ι ℝ}
    (hn : 1 < Fintype.card ι)
    (hA : A ∈ doublyStochastic ℝ ι) :
    IsLeast {b | -(consensusProj ι * (1 - A)) - (1 - A)ᵀ * consensusProj ι ≤
      (2 * b) • consensusProj ι} (logSeminorm (disagreement ι) (-(1 - A))) := by
  obtain ⟨-, hA1, -⟩ := mem_doublyStochastic.1 hA
  have hnL1 : -(1 - A) *ᵥ 1 = (0 : ℝ) • 1 := by
    rw [neg_mulVec, sub_mulVec, one_mulVec, hA1, sub_self, neg_zero, zero_smul]
  have hlog := isLeast_logSeminorm_disagreement hn hnL1
  rwa [Matrix.mul_neg, transpose_neg, Matrix.neg_mul, ← sub_eq_add_neg] at hlog

/-- For `A` doubly stochastic with `n ≥ 2`, and `L = Iₙ - A`, `μ_{2,Πₙ}(-L) = -½ λ₂(L + Lᵀ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.21(ii). -/
@[blueprint "ctds:lemma:disagreement-seminorms:doubly-stochastic:log-eq-alg-conn"
  (title := "The log disagreement seminorm of a balanced Laplacian")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$, $n \ge 2$, be doubly stochastic, and
    let $L = I_n - A$. Then $\mu_{2,\Pi_n}(-L) = -\tfrac{1}{2} \lambda_2(L + L^\top)$
    (\cref{def:laplacian-algebraicConnectivity}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.21 (ii). -/)
  (proof := /-- Since the columns of $L$ sum to zero, $-\Pi_n L - L^\top \Pi_n = -(L + L^\top)$,
    and the least $b$ with $-(L + L^\top) \preceq 2b\, \Pi_n$ is $-\lambda_2(L + L^\top)/2$
    (\cref{lem:semicontraction-isLeast-neg-le-smul-consensusProj}). Conclude with
    \cref{ctds:lemma:disagreement-seminorms:doubly-stochastic:log-lmi}. -/)]
theorem logSeminorm_disagreement_eq_neg_algebraicConnectivity_div_two
    {A : Matrix ι ι ℝ}
    (hn : 1 < Fintype.card ι)
    (hA : A ∈ doublyStochastic ℝ ι) :
    logSeminorm (disagreement ι) (-(1 - A)) = -algebraicConnectivity (1 - A + (1 - A)ᵀ) / 2 := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨-, hA1, hcol⟩ := mem_doublyStochastic.1 hA
  have hlog := isLeast_logSeminorm_disagreement_of_doublyStochastic hn hA
  set L := 1 - A with hL
  have hL1 : L *ᵥ 1 = 0 := by rw [hL, sub_mulVec, one_mulVec, hA1, sub_self]
  have hLc : 1 ᵥ* L = 0 := by rw [hL, vecMul_sub, vecMul_one, hcol, sub_self]
  have hQT : (L + Lᵀ)ᵀ = L + Lᵀ := by rw [transpose_add, transpose_transpose, add_comm]
  have hQ1 : (L + Lᵀ) *ᵥ 1 = 0 := by
    rw [add_mulVec, hL1, mulVec_transpose, hLc, add_zero]
  have hset : {b : ℝ | -(consensusProj ι * L) - Lᵀ * consensusProj ι ≤ (2 * b) •
      consensusProj ι} = {b | -(L + Lᵀ) ≤ (2 * b) • consensusProj ι} := by
    rw [consensusProj_mul_of_vecMul hLc, transpose_mul_consensusProj_of_vecMul hLc, neg_add']
  have hQl := isLeast_neg_le_smul_consensusProj hn hQT hQ1
  have hQl2 : IsLeast {b : ℝ | -(L + Lᵀ) ≤ (2 * b) • consensusProj ι}
      (-algebraicConnectivity (L + Lᵀ) / 2) := by
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rw [Set.mem_ofPred_eq, show (2 : ℝ) * (-algebraicConnectivity (L + Lᵀ) / 2) =
        -algebraicConnectivity (L + Lᵀ) by ring]
      exact hQl.1
    · have h := hQl.2 (show 2 * b ∈ {c : ℝ | -(L + Lᵀ) ≤ c • consensusProj ι} from hb)
      linarith
  rw [hset] at hlog
  exact hlog.unique hQl2

/-- For `A` doubly stochastic, irreducible and with positive diagonal, with `n ≥ 2`, and
`L = Iₙ - A`, `λ₂(L + Lᵀ) > 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.21(ii). -/
@[blueprint "ctds:lemma:disagreement-seminorms:doubly-stochastic:alg-conn-pos"
  (title := "Algebraic connectivity of a balanced Laplacian")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$, $n \ge 2$, be doubly stochastic and
    irreducible with $a_{ii} > 0$ for all $i$, and let $L = I_n - A$. Then
    $\lambda_2(L + L^\top) > 0$ (\cref{def:laplacian-algebraicConnectivity}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.21 (ii). -/)
  (proof := /-- Let $T < 1$ be the largest eigenvalue of $A^\top A$ other than $1$, so that
    $\|A v\|_2^2 \le T \|v\|_2^2$ for $v \perp \mathbb{1}_n$. On $\mathbb{1}_n^\perp$,
    $v^\top (L + L^\top) v = 2 (\|v\|_2^2 - v^\top A v) \ge \|v\|_2^2 - \|A v\|_2^2
      \ge (1 - T) \|v\|_2^2$,
    so $\lambda_2(L + L^\top) \ge 1 - T > 0$. -/)]
theorem algebraicConnectivity_add_transpose_pos
    {A : Matrix ι ι ℝ}
    (hn : 1 < Fintype.card ι)
    (hA : A ∈ doublyStochastic ℝ ι)
    (hirr : A.IsIrreducible)
    (hdiag : ∀ i, 0 < A i i) :
    0 < algebraicConnectivity (1 - A + (1 - A)ᵀ) := by
  obtain ⟨T, -, -, hT1, hle, -⟩ := exists_essSpecRadius_transpose_mul_eq hn hA hirr hdiag
  set L := 1 - A with hL
  -- `λ₂(L + Lᵀ) ≥ 1 - T > 0`
  obtain ⟨v, ⟨hv1, hvv⟩, hv⟩ := (isLeast_algebraicConnectivity hn (L + Lᵀ)).1
  simp only at hv
  have hQv : v ⬝ᵥ ((L + Lᵀ) *ᵥ v) = 2 * (v ⬝ᵥ v - v ⬝ᵥ (A *ᵥ v)) := by
    rw [add_mulVec, dotProduct_add, dotProduct_mulVec v Lᵀ, vecMul_transpose,
      dotProduct_comm (L *ᵥ v), hL, sub_mulVec, one_mulVec, dotProduct_sub]
    ring
  have h0 : 0 ≤ (v - A *ᵥ v) ⬝ᵥ (v - A *ᵥ v) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (A *ᵥ v) v] at h0
  have h := hle v hv1
  rw [hvv, mul_one] at h
  rw [← hv, hQv, hvv]
  linarith

/-- On a nonempty compact set `𝓛` of Laplacians, each weight-balanced and with an irreducible
adjacency matrix, with `n ≥ 2`, some `l > 0` satisfies `μ_{2,Πₙ}(-L) ≤ -l` for every
`L ∈ 𝓛`. -/
private theorem exists_pos_forall_logSeminorm_le
    {S : Set (Matrix ι ι ℝ)}
    (hn : 1 < Fintype.card ι)
    (hS : IsCompact S)
    (hSne : S.Nonempty)
    (hlap : ∀ L ∈ S, IsLaplacian L)
    (hbal : ∀ L ∈ S, 1 ᵥ* L = 0)
    (hirr : ∀ L ∈ S, (adjOf L).IsIrreducible) :
    ∃ l > (0 : ℝ), ∀ L ∈ S, logSeminorm (disagreement ι) (-L) ≤ -l := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hPn := consensusProj_isPerpProj (ι := ι)
  have hkerP := kernel_projSeminorm (p := 2) hPn
  have hdis : disagreement ι = projSeminorm (consensusProj ι) 2 := rfl
  have hkerdis : kernel (disagreement ι) = consensusSpace ι := by rw [hdis, hkerP]
  have hP : ∀ w : ι → ℝ, ∑ i, w i = 0 → disagreement ι w = lpNorm ℝ 2 w := fun w hw ↦ by
    rw [hdis, projSeminorm_apply, hPn.mulVec_eq.1 w ((mem_perp_consensusSpace_iff w).2 hw)]
  have hp0 : disagreement ι ≠ 0 :=
    seminorm_ne_zero_of_kernel_ne_top (by rw [hkerdis]; exact consensusSpace_ne_top hn)
  have hsq : ∀ w : ι → ℝ, lpNorm ℝ 2 w ^ 2 = ∑ i, w i ^ 2 := fun w ↦ by
    rw [lpNorm_two_sq]
    simp only [Real.norm_eq_abs, sq_abs]
  -- a uniform bound on the entries
  obtain ⟨K, hK⟩ : ∃ K, ∀ L ∈ S, ∑ i, ∑ j, L i j ^ 2 ≤ K := by
    have hc : Continuous fun L : Matrix ι ι ℝ ↦ ∑ i, ∑ j, L i j ^ 2 := by fun_prop
    obtain ⟨K, hK⟩ := (hS.image hc).bddAbove
    exact ⟨K, fun L hL ↦ hK ⟨L, hL, rfl⟩⟩
  obtain ⟨L₁, hL₁⟩ := id hSne
  have hK0 : 0 ≤ K := (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _).trans
    (hK L₁ hL₁)
  -- a uniform lower bound on `vᵀ L v` over `S × {v ⊥ 𝟙, ‖v‖₂² = 2}`
  obtain ⟨i₀, j₀, hij₀⟩ := Fintype.exists_pair_of_one_lt_card hn
  set Sph : Set (ι → ℝ) := {v | ∑ i, v i = 0 ∧ ∑ i, v i ^ 2 = 2} with hSph
  have hSphc : IsCompact Sph := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have : Sph = {v : ι → ℝ | ∑ i, v i = 0} ∩ {v | ∑ i, v i ^ 2 = 2} := rfl
      rw [this]
      exact (isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const)
    · refine isBounded_iff_forall_norm_le.2 ⟨2, fun v hv ↦ ?_⟩
      refine (pi_norm_le_iff_of_nonneg zero_le_two).2 fun i ↦ ?_
      have hi : v i ^ 2 ≤ 2 := hv.2 ▸ Finset.single_le_sum (f := fun i ↦ v i ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      rw [Real.norm_eq_abs]
      nlinarith [sq_abs (v i), abs_nonneg (v i)]
  have hSphne : Sph.Nonempty := by
    refine ⟨(Pi.single i₀ (1 : ℝ) - Pi.single j₀ 1 : ι → ℝ), ?_, ?_⟩
    · simp [Finset.sum_sub_distrib]
    · have : ∀ i, ((Pi.single i₀ (1 : ℝ) - Pi.single j₀ (1 : ℝ) : ι → ℝ) i) ^ 2 =
          (Pi.single i₀ (1 : ℝ) : ι → ℝ) i + (Pi.single j₀ (1 : ℝ) : ι → ℝ) i := fun i ↦ by
        by_cases h1 : i = i₀
        · subst h1
          simp [hij₀]
        · by_cases h2 : i = j₀
          · subst h2
            simp [h1]
          · simp [h1, h2]
      simp only [this, Finset.sum_add_distrib]
      simp
      norm_num
  have hq : Continuous fun z : Matrix ι ι ℝ × (ι → ℝ) ↦ z.2 ⬝ᵥ (z.1 *ᵥ z.2) :=
    continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)
  obtain ⟨⟨L₀, v₀⟩, ⟨hL₀, hv₀⟩, hmin⟩ :=
    (hS.prod hSphc).exists_isMinOn (hSne.prod hSphne) hq.continuousOn
  set lam := v₀ ⬝ᵥ (L₀ *ᵥ v₀) with hlam
  have hlam0 : 0 < lam := by
    have hv0 : v₀ ≠ 0 := by
      rintro rfl
      have := hv₀.2
      simp at this
    exact dotProduct_laplacian_pos (hlap L₀ hL₀) (hbal L₀ hL₀) (hirr L₀ hL₀) hv₀.1 hv0
  have hlower : ∀ L ∈ S, ∀ v : ι → ℝ, ∑ i, v i = 0 →
      lam / 2 * ∑ i, v i ^ 2 ≤ v ⬝ᵥ (L *ᵥ v) := by
    intro L hL v hv
    by_cases hv0 : v = 0
    · subst hv0
      simp
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
    set s := ∑ i, v i ^ 2 with hs
    have hspos : 0 < s := Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨i, Finset.mem_univ _, by simpa using pow_pos (abs_pos.2 hi) 2⟩
    set c := Real.sqrt (2 / s) with hc
    have hc2 : c ^ 2 = 2 / s := Real.sq_sqrt (by positivity)
    have hu : c • v ∈ Sph := by
      refine ⟨?_, ?_⟩
      · simp [← Finset.mul_sum, hv]
      · simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hc2]
        rw [← hs]
        field_simp
    have h := isMinOn_iff.1 hmin (L, c • v) (Set.mk_mem_prod hL hu)
    simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h
    rw [← hlam] at h
    have h' : lam ≤ 2 / s * (v ⬝ᵥ (L *ᵥ v)) := by
      rw [← hc2]
      nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hspos] at h'
    linarith
  -- for a suitable `h > 0`, `‖I - h L‖_{2,Π} ≤ 1 - h λ / 4` on `S`
  set l := lam / 2 with hl
  have hl0 : 0 < l := by positivity
  set h := l / (K + l ^ 2 + 1) with hh
  have hden : 0 < K + l ^ 2 + 1 := by positivity
  have hhpos : 0 < h := by positivity
  have hhK : h * K ≤ l := by
    rw [hh, div_mul_eq_mul_div, div_le_iff₀ hden]
    nlinarith [sq_nonneg l]
  have hhl : h * l < 1 := by
    rw [hh, div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith [sq_nonneg l]
  have hb : 0 ≤ 1 - h * l / 2 := by linarith
  have hbound : ∀ L ∈ S, logSeminorm (disagreement ι) (-L) ≤ -(l / 2) := by
    intro L hL
    have hind : inducedSeminorm (disagreement ι) (1 + h • -L) ≤ 1 - h * l / 2 := by
      refine inducedSeminorm_le _ _ hb fun v hv ↦ ?_
      rw [hkerdis, mem_perp_consensusSpace_iff] at hv
      have hw : (1 + h • -L) *ᵥ v = v - h • (L *ᵥ v) := by
        rw [add_mulVec, one_mulVec, smul_mulVec, neg_mulVec, smul_neg, sub_eq_add_neg]
      have hwsum : ∑ i, ((1 + h • -L) *ᵥ v) i = 0 := by
        have hLv : ∑ i, (L *ᵥ v) i = 0 := by
          have := congrArg (· ⬝ᵥ v) (hbal L hL)
          simp only [zero_dotProduct, ← dotProduct_mulVec, one_dotProduct] at this
          exact this
        rw [hw]
        simp [Finset.sum_sub_distrib, ← Finset.mul_sum, hv, hLv]
      rw [hP _ hwsum, hP v hv]
      refine (sq_le_sq₀ (apply_nonneg _ _) (mul_nonneg hb (apply_nonneg _ _))).1 ?_
      rw [mul_pow, hsq, hsq, hw]
      set S2 := ∑ i, v i ^ 2 with hS2
      set Q := v ⬝ᵥ (L *ᵥ v) with hQ
      set R := ∑ i, (L *ᵥ v) i ^ 2 with hR
      have hexp : ∑ i, (v - h • (L *ᵥ v)) i ^ 2 = S2 - 2 * h * Q + h ^ 2 * R := by
        have e : ∀ i, (v - h • (L *ᵥ v)) i ^ 2 =
            v i ^ 2 - 2 * h * (v i * (L *ᵥ v) i) + h ^ 2 * (L *ᵥ v) i ^ 2 := fun i ↦ by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
        simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hS2,
          hQ, hR, dotProduct]
      have hQl : l * S2 ≤ Q := hlower L hL v hv
      have hS20 : 0 ≤ S2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      -- Cauchy–Schwarz, row by row: `‖L v‖₂² ≤ (Σᵢⱼ L_ij²) ‖v‖₂²`
      have hRK : R ≤ K * S2 := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (hK L hL) hS20)
        rw [hR, hS2, Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (L i) v
      have h1 : h * (l * S2) ≤ h * Q := mul_le_mul_of_nonneg_left hQl hhpos.le
      have h2 : h ^ 2 * R ≤ h ^ 2 * (K * S2) := mul_le_mul_of_nonneg_left hRK (by positivity)
      have h3 : h * (h * K) * S2 ≤ h * l * S2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhK hhpos.le) hS20
      rw [hexp]
      nlinarith [mul_nonneg hS20 (sq_nonneg (h * l))]
    have hdiv := logSeminorm_le_div hp0 (-L) hhpos
    calc logSeminorm (disagreement ι) (-L)
        ≤ (inducedSeminorm (disagreement ι) (1 + h • -L) - 1) / h := hdiv
      _ ≤ (1 - h * l / 2 - 1) / h := by gcongr
      _ = -(l / 2) := by field_simp; ring
  exact ⟨l / 2, by positivity, hbound⟩

/-- On a nonempty compact set `𝓛` of Laplacians, each weight-balanced and with an irreducible
adjacency matrix, with `n ≥ 2`, the rate `c` of `𝓛` is positive.

Reference: Bullo, *Contraction Theory for
Dynamical Systems* (ed. 2), equations (11.43) and (11.44). -/
@[blueprint "ctds:eq:Laplacian-flow-rate:pos"
  (title := "Positivity of the rate of a compact set of Laplacians")
  (latexEnv := "lemma")
  (statement := /-- Let $\mathcal{L} \subset \mathbb{R}^{n \times n}$, $n \ge 2$, be a nonempty
    compact set of Laplacian matrices $L$ with $\mathbb{1}_n^\top L = 0$ and irreducible
    adjacency matrix. Then the rate $c$ of $\mathcal{L}$ (\cref{ctds:eq:Laplacian-flow-rate})
    is positive.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), equations~(11.43) and~(11.44). -/)
  (proof := /-- The quadratic form $v^\top L v$ is positive on
    $\mathbb{1}_n^\perp \setminus \{0\}$ for each $L \in \mathcal{L}$, so by compactness its
    minimum $\lambda$ over $\mathcal{L}$ and the unit sphere of $\mathbb{1}_n^\perp$ is
    positive. A uniform bound on the entries of $L \in \mathcal{L}$ gives one $h > 0$ with
    $\|I_n - hL\|_{2,\Pi_n} \le 1 - h\lambda/2$ for all $L \in \mathcal{L}$, hence
    $\mu_{2,\Pi_n}(-L) \le -\lambda/2$ for all $L \in \mathcal{L}$ and $c \ge \lambda/2$. -/)]
theorem laplacianSetRate_pos
    {S : Set (Matrix ι ι ℝ)}
    (hn : 1 < Fintype.card ι)
    (hS : IsCompact S)
    (hSne : S.Nonempty)
    (hlap : ∀ L ∈ S, IsLaplacian L)
    (hbal : ∀ L ∈ S, 1 ᵥ* L = 0)
    (hirr : ∀ L ∈ S, (adjOf L).IsIrreducible) :
    0 < laplacianSetRate S := by
  obtain ⟨l, hl, hbound⟩ := exists_pos_forall_logSeminorm_le hn hS hSne hlap hbal hirr
  have hsup : sSup ((fun L ↦ logSeminorm (disagreement ι) (-L)) '' S) ≤ -l :=
    csSup_le (hSne.image _) (by rintro _ ⟨L, hL, rfl⟩; exact hbound L hL)
  unfold laplacianSetRate
  linarith

/-- On a nonempty compact set `𝓛` of Laplacians, each weight-balanced and with an irreducible
adjacency matrix, with `n ≥ 2`, every `L ∈ 𝓛` satisfies `μ_{2,Πₙ}(-L) ≤ -c`, with `c` the rate
of `𝓛`.

Reference: Bullo, *Contraction Theory for
Dynamical Systems* (ed. 2), equations (11.43) and (11.44). -/
@[blueprint "ctds:eq:Laplacian-flow-rate:bound"
  (title := "The rate of a compact set of Laplacians bounds the log seminorms")
  (latexEnv := "lemma")
  (statement := /-- Let $\mathcal{L} \subset \mathbb{R}^{n \times n}$, $n \ge 2$, be a nonempty
    compact set of Laplacian matrices $L$ with $\mathbb{1}_n^\top L = 0$ and irreducible
    adjacency matrix, with rate $c$ (\cref{ctds:eq:Laplacian-flow-rate}). Then
    $\mu_{2,\Pi_n}(-L) \le -c$ for all $L \in \mathcal{L}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), equations~(11.43) and~(11.44). -/)
  (proof := /-- The rate is $c = -\sup_{L \in \mathcal{L}} \mu_{2,\Pi_n}(-L)$, and the
    supremum is finite: the proof of \cref{ctds:eq:Laplacian-flow-rate:pos} bounds
    $\mu_{2,\Pi_n}(-L)$ above uniformly on $\mathcal{L}$. -/)]
theorem logSeminorm_neg_le_neg_laplacianSetRate
    {S : Set (Matrix ι ι ℝ)}
    (hn : 1 < Fintype.card ι)
    (hS : IsCompact S)
    (hSne : S.Nonempty)
    (hlap : ∀ L ∈ S, IsLaplacian L)
    (hbal : ∀ L ∈ S, 1 ᵥ* L = 0)
    (hirr : ∀ L ∈ S, (adjOf L).IsIrreducible)
    {L : Matrix ι ι ℝ}
    (hL : L ∈ S) :
    logSeminorm (disagreement ι) (-L) ≤ -laplacianSetRate S := by
  obtain ⟨l, -, hbound⟩ := exists_pos_forall_logSeminorm_le hn hS hSne hlap hbal hirr
  have hbdd : BddAbove ((fun L ↦ logSeminorm (disagreement ι) (-L)) '' S) :=
    ⟨-l, by rintro _ ⟨L, hL, rfl⟩; exact hbound L hL⟩
  unfold laplacianSetRate
  rw [neg_neg]
  exact le_csSup hbdd ⟨L, hL, rfl⟩

/-- Trajectory bound for a flow with Jacobian `-L(t)`, where `L(·)` takes values in a nonempty
compact set `𝓛` of weight-balanced Laplacians with irreducible adjacency matrices. -/
private theorem disagreement_sub_le_of_hasJacobianAt
    {S : Set (Matrix ι ι ℝ)}
    (hn : 1 < Fintype.card ι)
    (hS : IsCompact S)
    (hSne : S.Nonempty)
    (hlap : ∀ L ∈ S, IsLaplacian L)
    (hbal : ∀ L ∈ S, 1 ᵥ* L = 0)
    (hirr : ∀ L ∈ S, (adjOf L).IsIrreducible)
    {Lt : ℝ → Matrix ι ι ℝ} {T : ℝ}
    (hLS : ∀ t, Lt t ∈ S)
    {f : ℝ → (ι → ℝ) → ι → ℝ}
    (hf : ∀ t x, HasJacobianAt ((ode f).vectorField (fun _ ↦ ()) t) (-Lt t) x)
    {x y : ℝ → ι → ℝ}
    (hx : (ode f).IsTrajectoryOn (fun _ ↦ ()) x (Icc 0 T))
    (hy : (ode f).IsTrajectoryOn (fun _ ↦ ()) y (Icc 0 T))
    {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    disagreement ι (x t - y t) ≤
      Real.exp (-laplacianSetRate S * t) * disagreement ι (x 0 - y 0) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hPn := consensusProj_isPerpProj (ι := ι)
  have hkerP := kernel_projSeminorm (p := 2) hPn
  have hkerdis : kernel (disagreement ι) = consensusSpace ι := hkerP
  have hp0 : disagreement ι ≠ 0 :=
    seminorm_ne_zero_of_kernel_ne_top (by rw [hkerdis]; exact consensusSpace_ne_top hn)
  have hsc : IsSemicontracting (disagreement ι) (fun t _ ↦ -Lt t) (laplacianSetRate S) :=
    fun t _ ↦ logSeminorm_neg_le_neg_laplacianSetRate hn hS hSne hlap hbal hirr (hLS t)
  have hinv : ∀ (t : ℝ) (x : ι → ℝ), ∀ w ∈ kernel (disagreement ι),
      (fun t (_ : ι → ℝ) ↦ -Lt t) t x *ᵥ w ∈ kernel (disagreement ι) := by
    intro t x w hw
    rw [hkerdis] at hw ⊢
    obtain ⟨c, rfl⟩ := (mem_consensusSpace_iff w).1 hw
    rw [mulVec_smul, neg_mulVec, (hlap _ (hLS t)).2, neg_zero, smul_zero]
    exact zero_mem _
  have h := perpContraction_trajectories (J := fun t _ ↦ -Lt t) hp0 hf hsc hinv hx hy t ht
  simpa only [sub_zero] using h

/-- Let `𝓛` be a nonempty compact set of Laplacians, each weight-balanced and with an
irreducible adjacency matrix, with `n ≥ 2`, and let `L(·)` take values in `𝓛`. Any two
trajectories of the affine time-varying Laplacian flow `ẋ = -L(t) x + u(t)` on `[0, T]` satisfy
`‖x(t) - y(t)‖_{2,Πₙ} ≤ e^{-ct} ‖x(0) - y(0)‖_{2,Πₙ}`, with `c` the rate of `𝓛`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 11.22(i). -/
@[blueprint "ctds:cor:timevarying-Laplacian-flow:i"
  (title := "Time-varying Laplacian flows: incremental contraction")
  (latexEnv := "corollary")
  (statement := /-- Let $\mathcal{L} \subset \mathbb{R}^{n \times n}$, $n \ge 2$, be a
    nonempty compact set of Laplacian matrices $L$ with $\mathbb{1}_n^\top L = 0$ and
    irreducible adjacency matrix, with rate $c$ (\cref{ctds:eq:Laplacian-flow-rate}). Let
    $L : \mathbb{R} \to \mathcal{L}$, $u : \mathbb{R} \to \mathbb{R}^n$ and
    $T \in \mathbb{R}$. Then any two trajectories $x, y$ of $\dot x = -L(t) x + u(t)$ on
    $[0, T]$ satisfy, for $t \in [0, T]$,
    \[ \|x(t) - y(t)\|_{2,\Pi_n} \le e^{-ct} \|x(0) - y(0)\|_{2,\Pi_n}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Corollary~11.22 (i). -/)
  (proof := /-- The Jacobian $-L(t)$ leaves $\operatorname{span}\{\mathbb{1}_n\}$ invariant
    and $\mu_{2,\Pi_n}(-L(t)) \le -c$ by \cref{ctds:eq:Laplacian-flow-rate:bound}, so the
    trajectory bound for semicontracting systems (\cref{ctds:thm:perpcontraction:trajectories})
    applies. -/)]
theorem timeVaryingLaplacianFlow_incremental
    {S : Set (Matrix ι ι ℝ)}
    (hn : 1 < Fintype.card ι)
    (hS : IsCompact S)
    (hSne : S.Nonempty)
    (hlap : ∀ L ∈ S, IsLaplacian L)
    (hbal : ∀ L ∈ S, 1 ᵥ* L = 0)
    (hirr : ∀ L ∈ S, (adjOf L).IsIrreducible)
    {Lt : ℝ → Matrix ι ι ℝ} {u : ℝ → ι → ℝ} {T : ℝ}
    (hLS : ∀ t, Lt t ∈ S)
    {x y : ℝ → ι → ℝ}
    (hx : (ode fun t z ↦ -(Lt t *ᵥ z) + u t).IsTrajectoryOn (fun _ ↦ ()) x (Icc 0 T))
    (hy : (ode fun t z ↦ -(Lt t *ᵥ z) + u t).IsTrajectoryOn (fun _ ↦ ()) y (Icc 0 T))
    {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    disagreement ι (x t - y t) ≤
      Real.exp (-laplacianSetRate S * t) * disagreement ι (x 0 - y 0) :=
  disagreement_sub_le_of_hasJacobianAt hn hS hSne hlap hbal hirr hLS
    (fun t x ↦ by
      have h := hasJacobianAt_mulVec_add (-Lt t) (u t) x
      simp only [neg_mulVec] at h
      exact h)
    hx hy ht

/-- Let `𝓛` be a nonempty compact set of Laplacians, each weight-balanced and with an
irreducible adjacency matrix, with `n ≥ 2`, and let `L(·)` take values in `𝓛`. Every
trajectory of the time-varying Laplacian flow `ẋ = -L(t) x` on `[0, T]` satisfies
`‖x(t)‖_{2,Πₙ} ≤ e^{-ct} ‖x(0)‖_{2,Πₙ}`, with `c` the rate of `𝓛`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 11.22(ii). -/
@[blueprint "ctds:cor:timevarying-Laplacian-flow:ii:bound"
  (title := "Time-varying Laplacian flows: consensus")
  (latexEnv := "corollary")
  (statement := /-- Let $\mathcal{L} \subset \mathbb{R}^{n \times n}$, $n \ge 2$, be a
    nonempty compact set of Laplacian matrices $L$ with $\mathbb{1}_n^\top L = 0$ and
    irreducible adjacency matrix, with rate $c$ (\cref{ctds:eq:Laplacian-flow-rate}). Let
    $L : \mathbb{R} \to \mathcal{L}$ and $T \in \mathbb{R}$. Then every trajectory $x$ of
    $\dot x = -L(t) x$ on $[0, T]$ satisfies, for $t \in [0, T]$,
    \[ \|x(t)\|_{2,\Pi_n} \le e^{-ct} \|x(0)\|_{2,\Pi_n}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Corollary~11.22 (ii). -/)
  (proof := /-- The zero function is a trajectory. Apply the bound of
    \cref{ctds:cor:timevarying-Laplacian-flow:i} with $u = 0$ and $y = 0$. -/)]
theorem timeVaryingLaplacianFlow_consensus
    {S : Set (Matrix ι ι ℝ)}
    (hn : 1 < Fintype.card ι)
    (hS : IsCompact S)
    (hSne : S.Nonempty)
    (hlap : ∀ L ∈ S, IsLaplacian L)
    (hbal : ∀ L ∈ S, 1 ᵥ* L = 0)
    (hirr : ∀ L ∈ S, (adjOf L).IsIrreducible)
    {Lt : ℝ → Matrix ι ι ℝ} {T : ℝ}
    (hLS : ∀ t, Lt t ∈ S)
    {x : ℝ → ι → ℝ}
    (hx : (ode fun t z ↦ -(Lt t *ᵥ z)).IsTrajectoryOn (fun _ ↦ ()) x (Icc 0 T))
    {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    disagreement ι (x t) ≤ Real.exp (-laplacianSetRate S * t) * disagreement ι (x 0) := by
  have hf : ∀ t x, HasJacobianAt
      ((ode fun t z ↦ -(Lt t *ᵥ z)).vectorField (fun _ ↦ ()) t) (-Lt t) x := fun t x ↦ by
    simpa [neg_mulVec] using hasJacobianAt_mulVec_add (-Lt t) 0 x
  have hy0 : (ode fun t z ↦ -(Lt t *ᵥ z)).IsTrajectoryOn (fun _ ↦ ()) (fun _ ↦ 0)
      (Icc 0 T) := by
    intro a b _ _
    simp only [ContinuousSystem.vectorField_apply, ContinuousSystem.autonomous_F, mulVec_zero,
      neg_zero, sub_self, intervalIntegral.integral_zero]
    refine ⟨intervalIntegrable_const, ?_⟩
    simp
  simpa only [sub_zero] using
    disagreement_sub_le_of_hasJacobianAt hn hS hSne hlap hbal hirr hLS hf hx hy0 ht

omit [DecidableEq ι] in
/-- If `𝟙ₙᵀ L(t) = 0` for all `t`, every trajectory of the time-varying Laplacian flow
`ẋ = -L(t) x` on `[0, T]` keeps the sum of its entries.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 11.22(ii). -/
@[blueprint "ctds:cor:timevarying-Laplacian-flow:ii:average"
  (title := "Time-varying Laplacian flows: the average is constant")
  (latexEnv := "corollary")
  (statement := /-- Let $L : \mathbb{R} \to \mathbb{R}^{n \times n}$ satisfy
    $\mathbb{1}_n^\top L(t) = 0$ for all $t$, and let $T \in \mathbb{R}$. Then every trajectory
    $x$ of $\dot x = -L(t) x$ on $[0, T]$ satisfies
    $\mathbb{1}_n^\top x(t) = \mathbb{1}_n^\top x(0)$ for $t \in [0, T]$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Corollary~11.22 (ii). -/)
  (proof := /-- $\mathbb{1}_n^\top (-L(t) z) = 0$ for all $t$ and $z$. Apply
    \cref{lem:continuousSystem-isTrajectoryOn-map-eq-of-map-vectorField-eq-zero}
    with the functional $z \mapsto \mathbb{1}_n^\top z$. -/)]
theorem timeVaryingLaplacianFlow_sum_eq
    {Lt : ℝ → Matrix ι ι ℝ} {T : ℝ}
    (hbal : ∀ t, 1 ᵥ* Lt t = 0)
    {x : ℝ → ι → ℝ}
    (hx : (ode fun t z ↦ -(Lt t *ᵥ z)).IsTrajectoryOn (fun _ ↦ ()) x (Icc 0 T))
    {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    ∑ i, x t i = ∑ i, x 0 i := by
  have h0 : ∀ (τ : ℝ) (z : ι → ℝ), (1 : ι → ℝ) ⬝ᵥ -(Lt τ *ᵥ z) = 0 := fun τ z ↦ by
    rw [dotProduct_neg, dotProduct_mulVec, hbal τ, zero_dotProduct, neg_zero]
  have h := hx.map_eq_of_map_vectorField_eq_zero
    (ℓ := LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ (1 : ι → ℝ))) h0 ht.1
    (Icc_subset_Icc le_rfl ht.2)
  simpa only [LinearMap.coe_toContinuousLinearMap', dotProductBilin_apply_apply,
    one_dotProduct] using h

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

open Polynomial in
/-- For the Laplacian `L` of a digraph with a globally reachable node, with `n ≥ 2`: an
orthogonal split `(Vp, Vq)` of `ℝⁿ` into `span {𝟙ₙ}` and `𝟙ₙᗮ`, with `𝟙ₙᗮ` nonzero, such that
every eigenvalue of the compression `Vqᵀ (-L) Vq` is a nonzero eigenvalue of `-L`. -/
private theorem exists_isOrthSplit_compression_neg_laplacian
    {L : Matrix ι ι ℝ}
    (hn : 1 < Fintype.card ι)
    (hL : IsLaplacian L)
    (hgr : HasGloballyReachableNode L) :
    ∃ (p : ι → Prop) (_ : DecidablePred p) (Vp : Matrix ι {k // p k} ℝ)
      (Vq : Matrix ι {k // ¬ p k} ℝ), Nonempty {k // ¬ p k} ∧ IsOrthSplit Vp Vq ∧
      (∀ v, v ∈ LinearMap.range Vp.mulVecLin ↔ v ∈ consensusSpace ι) ∧
      ∀ μ ∈ spectrum ℂ (Vqᵀ * -L * Vq).complexify, μ ∈ spectrum ℂ (-L).complexify \ {0} := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  -- an orthonormal eigenbasis of `𝟙 𝟙ᵀ`, split into `span {𝟙}` (`Vp`) and `𝟙ᗮ` (`Vq`)
  have hJ : (vecMulVec (1 : ι → ℝ) 1).IsHermitian := by
    refine Matrix.ext fun i j ↦ ?_
    simp [vecMulVec]
  set U : Matrix ι ι ℝ := (hJ.eigenvectorUnitary : Matrix ι ι ℝ)
  have hU : Uᵀ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_star_mul_self hJ.eigenvectorUnitary
  have hU' : U * Uᵀ = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_mul_star_self hJ.eigenvectorUnitary
  set p : ι → Prop := fun k ↦ hJ.eigenvalues k ≠ 0
  set Vp := U.submatrix id (Subtype.val : {k // p k} → ι) with hVp
  set Vq := U.submatrix id (Subtype.val : {k // ¬ p k} → ι) with hVq
  have hV : IsOrthSplit Vp Vq := isOrthSplit_submatrix hU hU' p
  have hcol : ∀ k, (∑ i, U i k) • (1 : ι → ℝ) = hJ.eigenvalues k • fun i ↦ U i k := fun k ↦ by
    refine Eq.trans ?_ (hJ.mulVec_eigenvectorBasis k)
    ext i
    simp [vecMulVec, mulVec, dotProduct, U]
  -- the columns of `Vp` are constant, those of `Vq` sum to zero
  have hconst : ∀ a : {k // p k}, ∃ c : ℝ, ∀ i, U i a = c := fun a ↦
    ⟨(hJ.eigenvalues a)⁻¹ * ∑ l, U l a, fun i ↦ by
      have h := congrFun (hcol a) i
      simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at h
      rw [h, inv_mul_cancel_left₀ a.2]⟩
  choose c hc using hconst
  have hperp : ∀ b : {k // ¬ p k}, ∑ i, U i b = 0 := fun b ↦ by
    obtain ⟨i⟩ := hne
    have h := congrFun (hcol b) i
    have hb : hJ.eigenvalues b = 0 := not_not.1 b.2
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at h
    rw [h, hb, zero_mul]
  have hrange : ∀ v, v ∈ LinearMap.range Vp.mulVecLin ↔ v ∈ consensusSpace ι := by
    intro v
    rw [LinearMap.mem_range, mem_consensusSpace_iff]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨∑ a, c a * y a, funext fun i ↦ ?_⟩
      simp only [mulVecLin_apply, mulVec, dotProduct, hVp, submatrix_apply, id_eq, hc,
        Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    · rintro ⟨s, rfl⟩
      refine ⟨s • (Vpᵀ *ᵥ 1), ?_⟩
      have hq : Vqᵀ *ᵥ (1 : ι → ℝ) = 0 := funext fun b ↦ by
        simpa [mulVec, dotProduct, hVq] using hperp b
      have h1 := congrArg (· *ᵥ (1 : ι → ℝ)) hV.2.2.2
      simp only [add_mulVec, ← mulVec_mulVec, hq, mulVec_zero, add_zero, one_mulVec] at h1
      rw [mulVecLin_apply, mulVec_smul, h1]
  have hLVp : -L * Vp = 0 := by
    have hrow : ∀ i, ∑ j, L i j = 0 := fun i ↦ by
      simpa [mulVec, dotProduct] using congrFun hL.2 i
    refine Matrix.ext fun i a ↦ ?_
    rw [Matrix.mul_apply, Matrix.zero_apply]
    simp only [hVp, submatrix_apply, id_eq, hc, ← Finset.sum_mul, Matrix.neg_apply,
      Finset.sum_neg_distrib, hrow, neg_zero, zero_mul]
  have hA : Vqᵀ * -L * Vp = 0 := by rw [Matrix.mul_assoc, hLVp, Matrix.mul_zero]
  have hAp : Vpᵀ * -L * Vp = 0 := by rw [Matrix.mul_assoc, hLVp, Matrix.mul_zero]
  have hk1 : 0 < Fintype.card {k // p k} := by
    refine Fintype.card_pos_iff.2 (not_isEmpty_iff.1 fun he ↦ ?_)
    obtain ⟨y, hy⟩ := (hrange 1).2 (Submodule.mem_span_singleton_self _)
    obtain ⟨i⟩ := hne
    have h := congrFun hy i
    simp [mulVec, dotProduct] at h
  have hq : Nonempty {k // ¬ p k} := by
    refine not_isEmpty_iff.1 fun he ↦ consensusSpace_ne_top hn (eq_top_iff.2 fun v _ ↦ ?_)
    have h0 : Vq * Vqᵀ = 0 := Matrix.ext fun i j ↦ by simp [Matrix.mul_apply]
    have h1 := hV.2.2.2
    rw [h0, add_zero] at h1
    exact (hrange v).1 ⟨Vpᵀ *ᵥ v, by rw [mulVecLin_apply, mulVec_mulVec, h1, one_mulVec]⟩
  -- `charpoly (-L) = X^{k} charpoly B` with `k ≥ 1`, and `0` is a simple root
  set B := Vqᵀ * -L * Vq
  have hchar : (-L).charpoly = X ^ Fintype.card {k // p k} * B.charpoly := by
    rw [charpoly_eq_of_invariant hV hA, hAp, charpoly_zero]
  have hspec : ∀ μ ∈ spectrum ℂ B.complexify, μ ∈ spectrum ℂ (-L).complexify \ {0} := by
    intro μ hμ
    rw [mem_spectrum_iff_isRoot_charpoly, complexify_eq_map, charpoly_map] at hμ
    refine ⟨?_, fun h0 ↦ ?_⟩
    · rw [mem_spectrum_iff_isRoot_charpoly, complexify_eq_map, charpoly_map, hchar,
        Polynomial.map_mul, IsRoot, eval_mul, hμ.eq_zero, mul_zero]
    · rw [Set.mem_singleton_iff] at h0
      rw [h0, ← (algebraMap ℝ ℂ).map_zero, isRoot_map_iff (algebraMap ℝ ℂ).injective] at hμ
      have hX : (X : ℝ[X]) ∣ B.charpoly := by
        simpa only [C_0, sub_zero] using dvd_iff_isRoot.2 hμ
      have hdvd : (X - C 0) ^ (Fintype.card {k // p k} + 1) ∣ (-L).charpoly := by
        rw [hchar, C_0, sub_zero, pow_succ]
        exact mul_dvd_mul_left _ hX
      have hle := (le_rootMultiplicity_iff (charpoly_monic (-L)).ne_zero).2 hdvd
      rw [hL.charpoly_neg_rootMultiplicity_zero hgr] at hle
      omega
  exact ⟨p, inferInstance, Vp, Vq, hq, hV, hrange, hspec⟩

/-- For the Laplacian `L` of a digraph with a globally reachable node, with `n ≥ 2`,
`α_ess(-L) < 0`.

Reference: Bullo, *Contraction Theory for
Dynamical Systems* (ed. 2), the paragraph before Corollary 11.23. -/
@[blueprint "ctds:cor:affine-Laplacian-flow:ess-abscissa-neg"
  (title := "The essential spectral abscissa of a Laplacian")
  (latexEnv := "corollary")
  (statement := /-- Let $L \in \mathbb{R}^{n \times n}$, $n \ge 2$, be the Laplacian matrix of
    a digraph with a globally reachable node. Then $\alpha_{\mathrm{ess}}(-L) < 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), the paragraph before Corollary~11.23. -/)
  (proof := /-- Split $\mathbb{R}^n$ orthogonally into $\operatorname{span}\{\mathbb{1}_n\}$
    and $\mathbb{1}_n^\perp$.  The first summand lies in the kernel of $-L$, so the
    characteristic polynomial of $-L$ is a power of $\lambda$ times that of the compression $B$
    of $-L$ to $\mathbb{1}_n^\perp$.  Since $0$ is a simple eigenvalue of $-L$
    (\cref{ctds:thm:Laplacian+globally-reachable:i-simple}), the eigenvalues of $B$ are nonzero
    eigenvalues of $-L$, and $n \ge 2$ gives at least one of them.  The nonzero eigenvalues of
    $-L$ have negative real part (\cref{ctds:thm:Laplacian+globally-reachable:i}). -/)]
theorem essSpecAbscissa_neg_laplacian_lt_zero
    {L : Matrix ι ι ℝ}
    (hn : 1 < Fintype.card ι)
    (hL : IsLaplacian L)
    (hgr : HasGloballyReachableNode L) :
    essSpecAbscissa (-L) < 0 := by
  obtain ⟨p, _, Vp, Vq, hq, -, -, hspec⟩ := exists_isOrthSplit_compression_neg_laplacian hn hL hgr
  obtain ⟨μ, hμ, -⟩ := exists_mem_spectrum_re_eq_spectralAbscissa (Vqᵀ * -L * Vq)
  set S := Complex.re '' (spectrum ℂ (-L).complexify \ {0})
  have hSfin : S.Finite := ((Matrix.finite_spectrum _).sdiff).image _
  have hSne : S.Nonempty := ⟨μ.re, μ, hspec μ hμ, rfl⟩
  obtain ⟨ν, hν, hνre⟩ := hSne.csSup_mem hSfin
  rw [essSpecAbscissa, ← hνre]
  exact hL.re_neg_of_mem_spectrum_neg hν.1 hν.2

/-- For the Laplacian `L` of a digraph with a globally reachable node, with `n ≥ 2`, and every
`ε > 0`, some `P_ε ⪰ 0` with kernel `span {𝟙ₙ}` gives `μ_{2,P_ε^{1/2}}(-L) ≤ α_ess(-L) + ε`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 11.23 and the
paragraph before it. -/
@[blueprint "ctds:cor:affine-Laplacian-flow:semicontracting"
  (title := "Semicontraction of the Laplacian flow")
  (latexEnv := "corollary")
  (statement := /-- Let $L \in \mathbb{R}^{n \times n}$, $n \ge 2$, be the Laplacian matrix of
    a digraph with a globally reachable node, and let $\varepsilon > 0$. Then there exists
    $P_\varepsilon$ positive semidefinite with kernel $\operatorname{span}\{\mathbb{1}_n\}$
    (\cref{def:semicontraction-isPsdWithKernel}) such that
    \[ \mu_{2,P_\varepsilon^{1/2}}(-L) \le \alpha_{\mathrm{ess}}(-L) + \varepsilon. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Corollary~11.23
    and the paragraph before it. -/)
  (proof := /-- As in the proof of \cref{ctds:cor:affine-Laplacian-flow:ess-abscissa-neg}, the
    eigenvalues of the compression $B$ of $-L$ to $\mathbb{1}_n^\perp$ are nonzero eigenvalues
    of $-L$, so $\alpha(B) \le \alpha_{\mathrm{ess}}(-L)$.  A nearly optimal positive
    semidefinite seminorm with kernel $\operatorname{span}\{\mathbb{1}_n\}$
    (\cref{ctds:lemma:wellp-seminorms-ell2:invariant-optimal:log-seminorm}) gives
    $P_\varepsilon$. -/)]
theorem affineLaplacianFlow_semicontracting
    {L : Matrix ι ι ℝ}
    (hn : 1 < Fintype.card ι)
    (hL : IsLaplacian L)
    (hgr : HasGloballyReachableNode L)
    {ε : ℝ}
    (hε : 0 < ε) :
    ∃ P : Matrix ι ι ℝ, IsPsdWithKernel (consensusSpace ι) P ∧
      logSeminorm (psdSeminorm P) (-L) ≤ essSpecAbscissa (-L) + ε := by
  obtain ⟨p, _, Vp, Vq, hq, hV, hrange, hspec⟩ :=
    exists_isOrthSplit_compression_neg_laplacian hn hL hgr
  obtain ⟨μ, hμ, hμre⟩ := exists_mem_spectrum_re_eq_spectralAbscissa (Vqᵀ * -L * Vq)
  have hSfin : (Complex.re '' (spectrum ℂ (-L).complexify \ {0})).Finite :=
    ((Matrix.finite_spectrum _).sdiff).image _
  have hBle : (Vqᵀ * -L * Vq).spectralAbscissa ≤ essSpecAbscissa (-L) := by
    rw [← hμre]
    exact le_csSup hSfin.bddAbove ⟨μ, hspec μ hμ, rfl⟩
  obtain ⟨P, ⟨hPpsd, hPker⟩, hPle⟩ := psdSeminorm_nearlyOptimal_logSeminorm hV (-L) hε
  exact ⟨P, ⟨hPpsd, fun v ↦ (hPker v).trans (hrange v)⟩, hPle.trans (by linarith)⟩

omit [DecidableEq ι] in
/-- For any matrix `L` and any `v` with `vᵀ L = 0` and `vᵀ u ≠ 0`, every trajectory of
`ẋ = -L x + u` on `[0, ∞)` is unbounded.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 11.23(i). -/
@[blueprint "ctds:cor:affine-Laplacian-flow:unbounded"
  (title := "Unbounded trajectories of the affine Laplacian flow")
  (latexEnv := "corollary")
  (statement := /-- Let $L \in \mathbb{R}^{n \times n}$ and $v, u \in \mathbb{R}^n$ with
    $v^\top L = 0$ and $v^\top u \neq 0$. Then every trajectory of $\dot x = -Lx + u$ on
    $\mathbb{R}_{\ge 0}$ is unbounded.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Corollary~11.23 (i). -/)
  (proof := /-- Along a trajectory, $v^\top x(t) = v^\top x(0) + t\, v^\top u$, which is
    unbounded in $t \ge 0$. -/)]
theorem affineLaplacianFlow_unbounded
    {L : Matrix ι ι ℝ} {v u : ι → ℝ}
    (hv : v ᵥ* L = 0)
    (hvu : v ⬝ᵥ u ≠ 0)
    {x : ℝ → ι → ℝ}
    (hx : (ode fun _ z ↦ -(L *ᵥ z) + u).IsTrajectoryOn (fun _ ↦ ()) x (Ici 0)) :
    ¬ Bornology.IsBounded (x '' Ici 0) := by
  intro hb
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
  set M := ∑ i, |v i| with hM
  have hdot : ∀ y : ι → ℝ, |v ⬝ᵥ y| ≤ M * ‖y‖ := fun y ↦ by
    have h := abs_dotProduct_le_lpNorm_mul (p := 1) (q := ⊤) inferInstance v y
    rw [lpNorm_one_apply, lpNorm_apply, PiLp.norm_toLp] at h
    simpa only [Real.norm_eq_abs] using h
  have hxt : ∀ t, 0 ≤ t → v ⬝ᵥ (x t - x 0) = t * (v ⬝ᵥ u) := fun t ht ↦ by
    have h : v ⬝ᵥ (x t - x 0) = ∫ τ in 0..t, v ⬝ᵥ (-(L *ᵥ x τ) + u) :=
      hx.map_sub_eq_integral (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ v)) ht
        Icc_subset_Ici_self
    rw [h]
    have h1 : ∀ τ, v ⬝ᵥ (-(L *ᵥ x τ) + u) = v ⬝ᵥ u := fun τ ↦ by
      rw [dotProduct_add, dotProduct_neg, dotProduct_mulVec, hv, zero_dotProduct, neg_zero,
        zero_add]
    simp only [h1, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hx0 := hC _ ⟨0, le_refl (0 : ℝ), rfl⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hx0
  have hpos : 0 < |v ⬝ᵥ u| := abs_pos.2 hvu
  set t := (2 * (M * C) + 1) / |v ⬝ᵥ u| with htdef
  have ht : 0 ≤ t := by positivity
  have hxt' := hC _ ⟨t, ht, rfl⟩
  have e : |t * (v ⬝ᵥ u)| = 2 * (M * C) + 1 := by
    rw [abs_mul, abs_of_nonneg ht, htdef, div_mul_cancel₀ _ hpos.ne']
  have hle : |t * (v ⬝ᵥ u)| ≤ M * ‖x t‖ + M * ‖x 0‖ := by
    rw [← hxt t ht, dotProduct_sub]
    exact (abs_sub _ _).trans (add_le_add (hdot _) (hdot _))
  nlinarith [mul_le_mul_of_nonneg_left hxt' hM0, mul_le_mul_of_nonneg_left hx0 hM0]

omit [DecidableEq ι] in
/-- A seminorm with kernel `span {𝟙ₙ}` bounds the `ℓ₂` norm on `vᗮ` when `𝟙ₙᵀ v = 1`. -/
@[blueprint "lem:semicontraction-exists-lpNorm-two-le-of-dotProduct-eq-zero"
  (title := "A seminorm with kernel the consensus space is a norm on a transversal hyperplane")
  (latexEnv := "lemma")
  (statement := /-- Let $p$ be a seminorm on $\mathbb{R}^n$, $n \ge 1$, with kernel
    $\operatorname{span}\{\mathbb{1}_n\}$, and let $v \in \mathbb{R}^n$ with
    $\mathbb{1}_n^\top v = 1$. Then there exists $C \ge 0$ with $\|w\|_2 \le C\, p(w)$ for every
    $w$ with $v^\top w = 0$. -/)
  (proof := /-- Write $w = y + a \mathbb{1}_n$ with $y = \Pi_n w$. Then $p(w) = p(y)$, and
    $p(y) \ge m \|y\|_\infty$ for some $m > 0$
    (\cref{lem:semicontraction-exists-mul-norm-le-of-mem-perp}). The condition $v^\top w = 0$
    gives $a = -v^\top y$, so $\|w\|_\infty \le (1 + \sum_i |v_i|) \|y\|_\infty$ by
    Hölder's inequality with $p = 1$, $q = \infty$
    (\cref{lem:vectorNorm-abs-dotProduct-le-lpNorm-mul}). Conclude with
    $\|w\|_2 \le \sqrt n\, \|w\|_2 \le n \|w\|_\infty$
    (\cref{ctds:eq:equivalent-ellp-norms:iv}). -/)]
theorem exists_lpNorm_two_le_of_dotProduct_eq_zero
    [Nonempty ι]
    {p : Seminorm ℝ (ι → ℝ)}
    (hkerp : kernel p = consensusSpace ι)
    {v : ι → ℝ}
    (hv1 : ∑ i, v i = 1) :
    ∃ C, 0 ≤ C ∧ ∀ w, v ⬝ᵥ w = 0 → lpNorm ℝ 2 w ≤ C * p w := by
  classical
  obtain ⟨m, hm, hmw⟩ := exists_mul_norm_le_of_mem_perp p
  have hPn := consensusProj_isPerpProj (ι := ι)
  set V := ∑ i, |v i| with hV
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  refine ⟨n * (1 + V) / m, by positivity, fun w hw ↦ ?_⟩
  set a := (Fintype.card ι : ℝ)⁻¹ * ∑ i, w i with ha
  set y := consensusProj ι *ᵥ w with hy
  have hwy : w = y + a • (1 : ι → ℝ) := by
    rw [hy, consensusProj_mulVec]
    abel
  have hyK : y ∈ perp (kernel p) := by
    rw [hkerp]
    exact (hPn w).1
  have hk : a • (1 : ι → ℝ) ∈ kernel p := by
    rw [hkerp]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hk0 : p (a • (1 : ι → ℝ)) = 0 := hk
  have hpy : p w = p y := by
    apply le_antisymm
    · rw [hwy]
      exact (map_add_le_add p _ _).trans (by rw [hk0, add_zero])
    · calc p y = p (w - a • (1 : ι → ℝ)) := by rw [hwy, add_sub_cancel_right]
        _ ≤ p w + p (a • (1 : ι → ℝ)) := map_sub_le_add p _ _
        _ = p w := by rw [hk0, add_zero]
  have ha' : a = -(v ⬝ᵥ y) := by
    have h := hw
    rw [hwy, dotProduct_add, dotProduct_smul, dotProduct_one, hv1, smul_eq_mul, mul_one] at h
    linarith
  have hay : |a| ≤ V * ‖y‖ := by
    rw [ha', abs_neg]
    have h := abs_dotProduct_le_lpNorm_mul (p := 1) (q := ⊤) inferInstance v y
    rw [lpNorm_one_apply, lpNorm_apply, PiLp.norm_toLp] at h
    simpa only [Real.norm_eq_abs] using h
  have hw' : ‖w‖ ≤ (1 + V) * ‖y‖ := by
    calc ‖w‖ = ‖y + a • (1 : ι → ℝ)‖ := by rw [← hwy]
      _ ≤ ‖y‖ + ‖a • (1 : ι → ℝ)‖ := norm_add_le _ _
      _ ≤ ‖y‖ + |a| * 1 := by
          rw [norm_smul, Real.norm_eq_abs]
          gcongr
          exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by simp
      _ ≤ (1 + V) * ‖y‖ := by linarith
  have h2 : lpNorm ℝ 2 w ≤ n * ‖w‖ := by
    have h := sqrt_card_mul_lpNorm_two_le_card_mul_lpNorm_top (𝕜 := ℝ) w
    rw [lpNorm_apply ⊤, PiLp.norm_toLp] at h
    have h1 : 1 ≤ √n := Real.one_le_sqrt.2 (Nat.one_le_cast.2 Fintype.card_pos)
    nlinarith [apply_nonneg (lpNorm ℝ 2 : VectorNorm ℝ (ι → ℝ)) w]
  calc lpNorm ℝ 2 w ≤ n * ‖w‖ := h2
    _ ≤ n * ((1 + V) * ‖y‖) := mul_le_mul_of_nonneg_left hw' (by positivity)
    _ = n * (1 + V) / m * (m * ‖y‖) := by field_simp
    _ ≤ n * (1 + V) / m * p y := mul_le_mul_of_nonneg_left (hmw y hyK) (by positivity)
    _ = n * (1 + V) / m * p w := by rw [hpy]

/-- For the Laplacian `L` of a digraph with a globally reachable node, and `v` with `vᵀ L = 0`,
`𝟙ₙᵀ v = 1` and `vᵀ u = 0`, the point `x_e = L† u + (vᵀ x₀ - vᵀ L† u) 𝟙ₙ` satisfies `L x_e = u`
for every `x₀`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 11.23(ii). -/
@[blueprint "ctds:cor:affine-Laplacian-flow:convergence:equilibrium"
  (title := "The equilibrium of the affine Laplacian flow")
  (latexEnv := "corollary")
  (statement := /-- Let $L \in \mathbb{R}^{n \times n}$ be the Laplacian matrix of a digraph
    with a globally reachable node, and let $v, u \in \mathbb{R}^n$ with $v^\top L = 0$,
    $\mathbb{1}_n^\top v = 1$ and $v^\top u = 0$. For every $x_0 \in \mathbb{R}^n$, the point
    $x_e = L^\dagger u + \bigl(v^\top x_0 - v^\top L^\dagger u\bigr) \mathbb{1}_n$ satisfies
    $L x_e = u$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Corollary~11.23 (ii). -/)
  (proof := /-- Since $v^\top u = 0$, $u$ lies in the image of $L$, so $L L^\dagger u = u$, and
    $L \mathbb{1}_n = 0$. -/)]
theorem affineLaplacianFlow_equilibrium
    {L : Matrix ι ι ℝ} {v u : ι → ℝ}
    (hL : IsLaplacian L)
    (hgr : HasGloballyReachableNode L)
    (hv : v ᵥ* L = 0)
    (hv1 : ∑ i, v i = 1)
    (hvu : v ⬝ᵥ u = 0)
    (x₀ : ι → ℝ) :
    L *ᵥ (L.pseudoinverse *ᵥ u + (v ⬝ᵥ x₀ - v ⬝ᵥ (L.pseudoinverse *ᵥ u)) • (1 : ι → ℝ)) = u := by
  obtain ⟨z, hz⟩ := exists_mulVec_eq_of_dotProduct_eq_zero hL hgr hv hv1 hvu
  have h1 : L *ᵥ (L.pseudoinverse *ᵥ u) = u := by
    rw [← hz, mulVec_mulVec, mulVec_mulVec, mul_pseudoinverse_mul_self]
  simp only [mulVec_add, mulVec_smul, hL.2, smul_zero, add_zero, h1]

/-- For the Laplacian `L` of a digraph with a globally reachable node, with `n ≥ 2`, and `v`
with `vᵀ L = 0`, `𝟙ₙᵀ v = 1` and `vᵀ u = 0`, every trajectory `x` of `ẋ = -L x + u` on
`[0, ∞)` converges to `x_e = L† u + (vᵀ x(0) - vᵀ L† u) 𝟙ₙ` with every exponential rate
`c < -α_ess(-L)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 11.23(ii). -/
@[blueprint "ctds:cor:affine-Laplacian-flow:convergence"
  (title := "Convergence of the affine Laplacian flow")
  (latexEnv := "corollary")
  (statement := /-- Let $L \in \mathbb{R}^{n \times n}$, $n \ge 2$, be the Laplacian matrix of
    a digraph with a globally reachable node, and let $v, u \in \mathbb{R}^n$ with
    $v^\top L = 0$, $\mathbb{1}_n^\top v = 1$ and $v^\top u = 0$. Let $x$ be a trajectory of
    $\dot x = -Lx + u$ on $\mathbb{R}_{\ge 0}$ and
    $x_e = L^\dagger u + \bigl(v^\top x(0) - v^\top L^\dagger u\bigr) \mathbb{1}_n$. Then, for
    every $c < -\alpha_{\mathrm{ess}}(-L)$, there exists $M$ such that
    $\|x(t) - x_e\|_2 \le M e^{-ct}$ for all $t \ge 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Corollary~11.23 (ii). -/)
  (proof := /-- The point $x_e$ satisfies $L x_e = u$
    (\cref{ctds:cor:affine-Laplacian-flow:convergence:equilibrium}). The error $x - x_e$ solves
    $\dot e = -Le$, keeps $v^\top e = 0$, and contracts with rate $c$ in the seminorm of
    \cref{ctds:cor:affine-Laplacian-flow:semicontracting} with
    $\varepsilon = -\alpha_{\mathrm{ess}}(-L) - c$ (\cref{ctds:eq:linear-bounds:ct-solution}).
    This seminorm bounds $\|\cdot\|_2$ on $v^\perp$. -/)]
theorem affineLaplacianFlow_convergence
    {L : Matrix ι ι ℝ} {v u : ι → ℝ}
    (hn : 1 < Fintype.card ι)
    (hL : IsLaplacian L)
    (hgr : HasGloballyReachableNode L)
    (hv : v ᵥ* L = 0)
    (hv1 : ∑ i, v i = 1)
    (hvu : v ⬝ᵥ u = 0)
    {x : ℝ → ι → ℝ}
    (hx : (ode fun _ z ↦ -(L *ᵥ z) + u).IsTrajectoryOn (fun _ ↦ ()) x (Ici 0)) :
    let xe := L.pseudoinverse *ᵥ u + (v ⬝ᵥ x 0 - v ⬝ᵥ (L.pseudoinverse *ᵥ u)) • (1 : ι → ℝ)
    ∀ c < -essSpecAbscissa (-L), ∃ M, ∀ t ≥ 0,
      lpNorm ℝ 2 (x t - xe) ≤ M * Real.exp (-c * t) := by
  intro xe c hc
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hLxe : L *ᵥ xe = u := affineLaplacianFlow_equilibrium hL hgr hv hv1 hvu (x 0)
  obtain ⟨P, ⟨hPpsd, hPker⟩, hμ⟩ :=
    affineLaplacianFlow_semicontracting hn hL hgr (ε := -essSpecAbscissa (-L) - c) (by linarith)
  set p := psdSeminorm P with hpdef
  have hkerp : kernel p = consensusSpace ι := by
    ext w
    rw [mem_kernel_iff, psdSeminorm_eq_zero_iff hPpsd, hPker]
  have hp0 : p ≠ 0 :=
    seminorm_ne_zero_of_kernel_ne_top (by rw [hkerp]; exact consensusSpace_ne_top hn)
  have hA : ∀ w ∈ kernel p, (-L) *ᵥ w ∈ kernel p := by
    intro w hw
    rw [hkerp] at hw ⊢
    obtain ⟨a, rfl⟩ := (mem_consensusSpace_iff w).1 hw
    rw [mulVec_smul, neg_mulVec, hL.2, neg_zero, smul_zero]
    exact zero_mem _
  set e : ℝ → ι → ℝ := fun t ↦ x t - xe with hedef
  have htraj : ∀ T : ℝ, (ContinuousSystem.timeInvariant (fun y w ↦ (-L) *ᵥ y + w)
      (fun _ _ ↦ ())).IsTrajectoryOn (fun _ ↦ 0) e (Icc 0 T) := by
    intro T a b hab hI
    obtain ⟨hint, heq⟩ := hx a b hab (hI.trans Icc_subset_Ici_self)
    have hfun : ∀ τ, (ContinuousSystem.timeInvariant (fun y w ↦ (-L) *ᵥ y + w)
        (fun _ _ ↦ ())).vectorField (fun _ ↦ 0) τ (e τ) =
        (ode fun _ z ↦ -(L *ᵥ z) + u).vectorField (fun _ ↦ ()) τ (x τ) := fun τ ↦ by
      simp only [ContinuousSystem.vectorField_apply, ContinuousSystem.timeInvariant_F,
        ContinuousSystem.autonomous_F, hedef, neg_mulVec, mulVec_sub, hLxe, add_zero]
      abel
    simp only [hfun]
    refine ⟨hint, ?_⟩
    rw [← heq, hedef]
    simp only [sub_sub_sub_cancel_right]
  have hve : ∀ t, 0 ≤ t → v ⬝ᵥ e t = 0 := by
    intro t ht
    have h0 : ∀ (_ : ℝ) (z : ι → ℝ), v ⬝ᵥ (-(L *ᵥ z) + u) = 0 := fun _ z ↦ by
      rw [dotProduct_add, dotProduct_neg, dotProduct_mulVec, hv, zero_dotProduct, neg_zero,
        zero_add, hvu]
    have h : v ⬝ᵥ x t = v ⬝ᵥ x 0 := hx.map_eq_of_map_vectorField_eq_zero
      (ℓ := LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ v)) h0 ht Icc_subset_Ici_self
    have hxe : v ⬝ᵥ xe = v ⬝ᵥ x 0 := by
      simp only [xe, dotProduct_add, dotProduct_smul, dotProduct_one, hv1, smul_eq_mul, mul_one]
      ring
    simp only [hedef, dotProduct_sub, h, hxe, sub_self]
  obtain ⟨C, hC0, hC⟩ := exists_lpNorm_two_le_of_dotProduct_eq_zero hkerp hv1
  refine ⟨C * p (e 0), fun t ht ↦ ?_⟩
  have hb := linear_ct_bound hp0 hA continuous_const (htraj t) t ⟨ht, le_rfl⟩
  simp only [map_zero, mul_zero, intervalIntegral.integral_zero, add_zero] at hb
  have hexp : Real.exp (logSeminorm p (-L) * t) ≤ Real.exp (-c * t) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) ht)
  calc lpNorm ℝ 2 (x t - xe) = lpNorm ℝ 2 (e t) := rfl
    _ ≤ C * p (e t) := hC _ (hve t ht)
    _ ≤ C * (Real.exp (-c * t) * p (e 0)) :=
        mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right hexp (apply_nonneg _ _)))
          hC0
    _ = C * p (e 0) * Real.exp (-c * t) := by ring

end Semicontraction
