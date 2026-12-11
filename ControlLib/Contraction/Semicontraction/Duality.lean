/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import ControlLib.Contraction.Semicontraction.Seminorms
public import ControlLib.Contraction.Semicontraction.InducedSeminorm
public import ControlLib.Contraction.Norms.Dual
import ControlLib.Contraction.Norms.WeightedNorm
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Tactic.Positivity

/-!
# Duality of projection and distance seminorms

The projection and distance seminorms of a subspace `K` of `ℝⁿ` and their normalizations, the
explicit projection and distance consensus seminorms for `p = 1, 2, ∞` (with medians for the
`ℓ₁` distance), the dual seminorm (for a norm, its dual norm), the duality of the two seminorms
for conjugate exponents, the Markov contraction inequality, and the duality of their induced
seminorms and log seminorms.
-/

@[expose] public section

open Matrix Set Filter Topology VectorNorm
open scoped MatrixOrder

namespace Semicontraction

variable {ι κ κ₁ κ₂ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]

omit [Fintype ι] [DecidableEq ι] in
/-- Membership in the copy of `K` inside `ℓ_p`. -/
@[blueprint "lem:semicontraction-mem-lpSubspace-iff"
  (title := "Membership in the copy of a subspace inside $\\ell_p$")
  (latexEnv := "lemma")
  (statement := /-- For a subspace $K \subseteq \mathbb{R}^n$ and $p \in [1, \infty]$, a vector
    $y$ of $\ell_p$ lies in the copy of $K$ inside $\ell_p$
    (\cref{def:semicontraction-lpSubspace}) if and only if its underlying vector of
    $\mathbb{R}^n$ lies in $K$. -/)
  (proof := /-- The copy is the image of $K$ under the identity map of $\mathbb{R}^n$ onto
    $\ell_p$. -/)]
theorem mem_lpSubspace_iff
    {K : Submodule ℝ (ι → ℝ)} {p : ENNReal}
    (y : WithLp p (ι → ℝ)) :
    y ∈ lpSubspace p K ↔ WithLp.ofLp y ∈ K := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    simpa using hu
  · intro hy
    exact ⟨WithLp.ofLp y, hy, by simp⟩

omit [DecidableEq ι] in
/-- The distance seminorm is the `ℓ_p` distance to `K`. -/
@[blueprint "lem:semicontraction-distSeminorm-eq-infDist"
  (title := "The distance seminorm is a distance to a subspace")
  (latexEnv := "lemma")
  (statement := /-- For a subspace $K \subseteq \mathbb{R}^n$, $p \in [1, \infty]$ and
    $x \in \mathbb{R}^n$, the distance seminorm (\cref{ctds:def:proj-dist-seminorms:dist}) is
    $\|x\|_{\mathrm{dist},p} = \inf_{u \in K} \|x - u\|_p$, the $\ell_p$ distance from $x$ to
    $K$ (\cref{def:semicontraction-lpSubspace}). -/)
  (proof := /-- The norm of a class in the quotient $\ell_p / K$ is the distance from a
    representative to $K$. -/)]
theorem distSeminorm_eq_infDist
    (K : Submodule ℝ (ι → ℝ)) (p : ENNReal) [Fact (1 ≤ p)]
    (x : ι → ℝ) :
    distSeminorm K p x =
      Metric.infDist (WithLp.toLp p x) (lpSubspace p K : Set (WithLp p (ι → ℝ))) := by
  simp only [distSeminorm, Seminorm.comp_apply, coe_normSeminorm, LinearMap.comp_apply,
    Submodule.mkQ_apply]
  exact QuotientAddGroup.norm_mk (S := (lpSubspace p K).toAddSubgroup) _

omit [DecidableEq ι] in
/-- The distance seminorm is attained: it is the least `ℓ_p` distance from `x` to a point of `K`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Definition 11.16. -/
@[blueprint "ctds:def:proj-dist-seminorms:dist-attained"
  (title := "The distance seminorm is attained")
  (latexEnv := "lemma")
  (statement := /-- For a subspace $K \subseteq \mathbb{R}^n$, $p \in [1, \infty]$ and
    $x \in \mathbb{R}^n$, the distance seminorm (\cref{ctds:def:proj-dist-seminorms:dist}) is the
    least element of $\{\|x - u\|_p : u \in K\}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Definition~11.16. -/)
  (proof := /-- By \cref{lem:semicontraction-distSeminorm-eq-infDist} it is the distance from
    $x$ to $K$ in $\ell_p$, and the distance to a closed (finite-dimensional) subspace is
    attained. -/)]
theorem distSeminorm_isLeast
    (K : Submodule ℝ (ι → ℝ)) (p : ENNReal) [Fact (1 ≤ p)]
    (x : ι → ℝ) :
    IsLeast ((fun u ↦ lpNorm ℝ p (x - u)) '' K) (distSeminorm K p x) := by
  have hcl : IsClosed (lpSubspace p K : Set (WithLp p (ι → ℝ))) :=
    Submodule.isClosed_of_finiteDimensional _
  obtain ⟨y, hyS, hy⟩ := hcl.exists_infDist_eq_dist ⟨0, Submodule.zero_mem _⟩ (WithLp.toLp p x)
  rw [distSeminorm_eq_infDist]
  refine ⟨⟨WithLp.ofLp y, (mem_lpSubspace_iff y).1 hyS, ?_⟩, ?_⟩
  · dsimp only
    rw [hy, dist_eq_norm, lpNorm_apply, WithLp.toLp_sub, WithLp.toLp_ofLp]
  · rintro _ ⟨u, hu, rfl⟩
    have hmem : WithLp.toLp p u ∈ lpSubspace p K := (mem_lpSubspace_iff _).2 hu
    simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := WithLp.toLp p x) hmem

omit [DecidableEq ι] in
/-- The projection seminorm is the `ℓ_p` norm of the projection. -/
@[blueprint "lem:semicontraction-projSeminorm-apply"
  (title := "The projection seminorm at a vector")
  (latexEnv := "lemma")
  (statement := /-- For a matrix $\Pi \in \mathbb{R}^{n \times n}$, $p \in [1, \infty]$ and
    $x \in \mathbb{R}^n$, the projection seminorm (\cref{ctds:def:proj-dist-seminorms:proj}) is
    $\|x\|_{\mathrm{proj},p} = \|\Pi x\|_p$. -/)
  (proof := /-- This is the definition. -/)]
theorem projSeminorm_apply
    (Pr : Matrix ι ι ℝ) (p : ENNReal) [Fact (1 ≤ p)]
    (x : ι → ℝ) :
    projSeminorm Pr p x = lpNorm ℝ p (Pr *ᵥ x) :=
  rfl

omit [DecidableEq ι] in
/-- The projection seminorm `‖x‖_{proj,p} = ‖Π x‖_p`, for the orthogonal projection `Π` onto
`Kᗮ`, has kernel `K`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Definition 11.16. -/
@[blueprint "ctds:def:proj-dist-seminorms:kernel-proj"
  (title := "Kernel of the projection seminorm")
  (latexEnv := "lemma")
  (statement := /-- Let $K \subseteq \mathbb{R}^n$ be a subspace, $\Pi$ the orthogonal
    projection onto $K^\perp$ (\cref{def:semicontraction-isPerpProj}) and $p \in [1, \infty]$.
    The projection seminorm $\|x\|_{\mathrm{proj},p} = \|\Pi x\|_p$
    (\cref{ctds:def:proj-dist-seminorms:proj}) has kernel $K$
    (\cref{ctds:sec:seminorms:kernel}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Definition~11.16. -/)
  (proof := /-- $\Pi x = 0$ exactly when $x \in K$. -/)]
theorem kernel_projSeminorm
    {K : Submodule ℝ (ι → ℝ)} {Pr : Matrix ι ι ℝ} {p : ENNReal}
    [Fact (1 ≤ p)]
    (hPr : IsPerpProj K Pr) :
    kernel (projSeminorm Pr p) = K := by
  ext v
  change projSeminorm Pr p v = 0 ↔ v ∈ K
  rw [projSeminorm_apply, lpNorm_apply, norm_eq_zero, WithLp.toLp_eq_zero]
  refine ⟨fun h ↦ by simpa [h] using (hPr v).2, fun hv ↦ hPr.mulVec_eq.2 v hv⟩

omit [DecidableEq ι] in
/-- The distance seminorm `‖x‖_{dist,p}` of a subspace `K` has kernel `K`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Definition 11.16. -/
@[blueprint "ctds:def:proj-dist-seminorms:kernel-dist"
  (title := "Kernel of the distance seminorm")
  (latexEnv := "lemma")
  (statement := /-- For a subspace $K \subseteq \mathbb{R}^n$ and $p \in [1, \infty]$, the
    distance seminorm $\|x\|_{\mathrm{dist},p}$ (\cref{ctds:def:proj-dist-seminorms:dist}) has
    kernel $K$ (\cref{ctds:sec:seminorms:kernel}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Definition~11.16. -/)
  (proof := /-- The distance seminorm is the $\ell_p$ distance to $K$
    (\cref{lem:semicontraction-distSeminorm-eq-infDist}), and the distance to the closed
    subspace $K$ vanishes exactly on $K$. -/)]
theorem kernel_distSeminorm
    (K : Submodule ℝ (ι → ℝ)) (p : ENNReal) [Fact (1 ≤ p)] :
    kernel (distSeminorm K p) = K := by
  ext v
  change distSeminorm K p v = 0 ↔ v ∈ K
  have hcl : IsClosed (lpSubspace p K : Set (WithLp p (ι → ℝ))) :=
    Submodule.isClosed_of_finiteDimensional _
  rw [distSeminorm_eq_infDist, ← hcl.mem_iff_infDist_zero ⟨0, Submodule.zero_mem _⟩,
    SetLike.mem_coe, mem_lpSubspace_iff, WithLp.ofLp_toLp]

omit [DecidableEq ι] in
/-- The distance seminorm is at most the projection seminorm: `‖x‖_{dist,p} ≤ ‖x‖_{proj,p}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (11.27). -/
@[blueprint "ctds:def:proj-dist-seminorms:dist-le-proj"
  (title := "The distance seminorm is at most the projection seminorm")
  (latexEnv := "lemma")
  (statement := /-- Let $K \subseteq \mathbb{R}^n$ be a subspace, $\Pi$ the orthogonal
    projection onto $K^\perp$ (\cref{def:semicontraction-isPerpProj}) and $p \in [1, \infty]$.
    Every $x \in \mathbb{R}^n$ satisfies
    $\|x\|_{\mathrm{dist},p} \le \|x\|_{\mathrm{proj},p}$
    (\cref{ctds:def:proj-dist-seminorms:dist}, \cref{ctds:def:proj-dist-seminorms:proj}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), equation~(11.27). -/)
  (proof := /-- The point $u = x - \Pi x$ lies in $K$ and $\|x - u\|_p = \|\Pi x\|_p$, so the
    minimum of \cref{ctds:def:proj-dist-seminorms:dist-attained} is at most
    $\|\Pi x\|_p$. -/)]
theorem distSeminorm_le_projSeminorm
    {K : Submodule ℝ (ι → ℝ)} {Pr : Matrix ι ι ℝ} {p : ENNReal}
    [Fact (1 ≤ p)]
    (hPr : IsPerpProj K Pr)
    (x : ι → ℝ) :
    distSeminorm K p x ≤ projSeminorm Pr p x := by
  refine (distSeminorm_isLeast K p x).2 ⟨x - Pr *ᵥ x, (hPr x).2, ?_⟩
  simp [projSeminorm_apply]

omit [DecidableEq ι] in
/-- For `p = 2` the distance and projection seminorms coincide: `‖x‖_{dist,2} = ‖x‖_{proj,2}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (11.27). -/
@[blueprint "ctds:def:proj-dist-seminorms:dist-eq-proj-two"
  (title := "The $\\ell_2$ distance and projection seminorms coincide")
  (latexEnv := "lemma")
  (statement := /-- Let $K \subseteq \mathbb{R}^n$ be a subspace and $\Pi$ the orthogonal
    projection onto $K^\perp$ (\cref{def:semicontraction-isPerpProj}). Every
    $x \in \mathbb{R}^n$ satisfies $\|x\|_{\mathrm{dist},2} = \|x\|_{\mathrm{proj},2}$
    (\cref{ctds:def:proj-dist-seminorms:dist}, \cref{ctds:def:proj-dist-seminorms:proj}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), equation~(11.27). -/)
  (proof := /-- One inequality is \cref{ctds:def:proj-dist-seminorms:dist-le-proj}. For the
    other, let $u \in K$ attain $\|x\|_{\mathrm{dist},2}$. Then $x - u = \Pi x + w$ with
    $w \in K$ orthogonal to $\Pi x$, so $\|x - u\|_2 \ge \|\Pi x\|_2$ by Pythagoras. -/)]
theorem distSeminorm_two_eq_projSeminorm
    {K : Submodule ℝ (ι → ℝ)} {Pr : Matrix ι ι ℝ}
    (hPr : IsPerpProj K Pr)
    (x : ι → ℝ) :
    distSeminorm K 2 x = projSeminorm Pr 2 x := by
  refine le_antisymm (distSeminorm_le_projSeminorm hPr x) ?_
  obtain ⟨⟨u, hu, hxu⟩, -⟩ := distSeminorm_isLeast K 2 x
  simp only at hxu
  rw [← hxu, projSeminorm_apply]
  have hdecomp : x - u = Pr *ᵥ x + ((x - Pr *ᵥ x) - u) := by abel
  have h0 : (Pr *ᵥ x) ⬝ᵥ ((x - Pr *ᵥ x) - u) = 0 := (hPr x).1 _ (K.sub_mem (hPr x).2 hu)
  -- Pythagoras in `ℓ₂`
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_real
    (x := (WithLp.toLp 2 (Pr *ᵥ x) : EuclideanSpace ℝ ι))
    (y := WithLp.toLp 2 ((x - Pr *ᵥ x) - u))
    (by rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm, h0])
  rw [hdecomp, lpNorm_apply, lpNorm_apply, WithLp.toLp_add]
  refine (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).2 ?_
  rw [hpy]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

omit [DecidableEq ι] in
/-- A vector is perpendicular to the consensus space exactly when its entries sum to zero. -/
@[blueprint "lem:semicontraction-mem-perp-consensusSpace-iff"
  (title := "The complement of the consensus space")
  (latexEnv := "lemma")
  (statement := /-- A vector $z \in \mathbb{R}^n$ lies in the perpendicular complement
    (\cref{def:semicontraction-perp}) of the consensus space $\mathrm{span}\{\mathbb{1}_n\}$
    (\cref{def:laplacian-consensusSpace}) if and only if $\sum_i z_i = 0$. -/)
  (proof := /-- The consensus space is spanned by $\mathbb{1}_n$, and
    $z^\top \mathbb{1}_n = \sum_i z_i$. -/)]
theorem mem_perp_consensusSpace_iff
    (z : ι → ℝ) :
    z ∈ perp (consensusSpace ι) ↔ ∑ i, z i = 0 := by
  constructor
  · intro h
    simpa [dotProduct_one] using h 1 ((mem_consensusSpace_iff _).2 ⟨1, one_smul _ _⟩)
  · intro h v hv
    obtain ⟨a, rfl⟩ := (mem_consensusSpace_iff v).1 hv
    rw [dotProduct_smul, dotProduct_one, h, smul_zero]

omit [DecidableEq ι] in
/-- The max-min normalization: `maxmin x = 2 ‖x‖_{dist,∞}` for the consensus space `span {𝟙}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (11.28). -/
@[blueprint "ctds:eq:maxmin-TV-normalizations:maxmin"
  (title := "Max-min normalization")
  (latexEnv := "lemma")
  (statement := /-- For $n \ge 1$, every $x \in \mathbb{R}^n$ satisfies
    $\max_i x_i - \min_i x_i = 2 \|x\|_{\mathrm{dist},\infty}$
    (\cref{ctds:eq:maxmin-seminorm}, \cref{ctds:def:proj-dist-seminorms:dist}) with
    $K = \mathrm{span}\{\mathbb{1}_n\}$ (\cref{def:laplacian-consensusSpace}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), equation~(11.28). -/)
  (proof := /-- With $M = \max_i x_i$ and $m = \min_i x_i$, the constant vector
    $\tfrac{M + m}{2} \mathbb{1}_n$ is at $\ell_\infty$ distance $\tfrac{M - m}{2}$ from $x$, and
    every $c \mathbb{1}_n$ is at distance at least
    $\max\{M - c, c - m\} \ge \tfrac{M - m}{2}$. -/)]
theorem maxmin_eq_two_mul_distSeminorm
    [Nonempty ι]
    (x : ι → ℝ) :
    maxmin x = 2 * distSeminorm (consensusSpace ι) ⊤ x := by
  set M := Finset.univ.sup' Finset.univ_nonempty x
  set m := Finset.univ.inf' Finset.univ_nonempty x
  have hM : ∀ i, x i ≤ M := fun i ↦ Finset.le_sup' x (Finset.mem_univ i)
  have hm : ∀ i, m ≤ x i := fun i ↦ Finset.inf'_le x (Finset.mem_univ i)
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  obtain ⟨i₂, -, hi₂⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
  -- every entry is bounded by the `ℓ_∞` norm
  have habs : ∀ (v : ι → ℝ) (i : ι), |v i| ≤ lpNorm ℝ ⊤ v := fun v i ↦
    PiLp.norm_apply_le (WithLp.toLp ⊤ v) i
  have key : IsLeast ((fun u ↦ lpNorm ℝ ⊤ (x - u)) '' consensusSpace ι) ((M - m) / 2) := by
    refine ⟨⟨((M + m) / 2) • 1, (mem_consensusSpace_iff _).2 ⟨_, rfl⟩, ?_⟩, ?_⟩
    · apply le_antisymm
      · refine lpNorm_top_le fun i ↦ abs_le.2 ⟨?_, ?_⟩ <;>
          simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] <;>
          linarith [hM i, hm i]
      · refine le_trans ?_ (habs _ i₁)
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, ← hi₁]
        exact le_trans (by linarith) (le_abs_self _)
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨c, rfl⟩ := (mem_consensusSpace_iff _).1 hu
      have h1 := habs (x - c • 1) i₁
      have h2 := habs (x - c • 1) i₂
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, ← hi₁,
        ← hi₂] at h1 h2
      dsimp only
      linarith [le_abs_self (M - c), neg_abs_le (m - c)]
  rw [(distSeminorm_isLeast (consensusSpace ι) ⊤ x).unique key]
  change M - m = 2 * ((M - m) / 2)
  ring

/-- The total variation normalization: `‖π - σ‖₁ = ‖π - σ‖_{proj,1}` with `Π = Πₙ` for
probability vectors `π, σ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (11.28). -/
@[blueprint "ctds:eq:maxmin-TV-normalizations:TV"
  (title := "Total variation normalization")
  (latexEnv := "lemma")
  (statement := /-- All probability vectors $\pi, \sigma \in \mathbb{R}^n$
    (\cref{def:semicontraction-simplex}) satisfy
    $\|\pi - \sigma\|_1 = \|\pi - \sigma\|_{\mathrm{proj},1}$
    (\cref{ctds:def:proj-dist-seminorms:proj}) with $\Pi = \Pi_n$
    (\cref{def:laplacian-consensusProj}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), equation~(11.28). -/)
  (proof := /-- The entries of $\pi - \sigma$ sum to zero, so
    $\Pi_n (\pi - \sigma) = \pi - \sigma$. -/)]
theorem lpNorm_one_sub_eq_projSeminorm
    [Nonempty ι]
    {π σ : ι → ℝ}
    (hπ : π ∈ simplex ι)
    (hσ : σ ∈ simplex ι) :
    lpNorm ℝ 1 (π - σ) = projSeminorm (consensusProj ι) 1 (π - σ) := by
  have hz : π - σ ∈ perp (consensusSpace ι) := by
    rw [mem_perp_consensusSpace_iff]
    simp [Finset.sum_sub_distrib, hπ.2, hσ.2]
  rw [projSeminorm_apply, (consensusProj_isPerpProj (ι := ι)).mulVec_eq.1 _ hz]

/-! ### Projection and distance consensus seminorms -/

omit [DecidableEq ι] in
/-- One side of the median inequality: if at most half of the entries of `x` are `> m` and
`m ≤ c`, then `∑ i, |x i - m| ≤ ∑ i, |x i - c|`. -/
@[blueprint "lem:semicontraction-sum-abs-sub-le-of-two-mul-card-le"
  (title := "One side of the median inequality")
  (latexEnv := "lemma")
  (statement := /-- Let $x \in \mathbb{R}^n$ and $m \le c$. If at most $n/2$ entries of $x$
    exceed $m$, then $\sum_i |x_i - m| \le \sum_i |x_i - c|$. -/)
  (proof := /-- By the triangle inequality, $|x_i - c| - |x_i - m|$ is at least $c - m$ if
    $x_i \le m$ and at least $-(c - m)$ if $x_i > m$. Summing over $i$ gives
    $\sum_i |x_i - c| - \sum_i |x_i - m| \ge (c - m)(n - 2 \, |\{i : x_i > m\}|) \ge 0$. -/)]
theorem sum_abs_sub_le_of_two_mul_card_le
    {x : ι → ℝ} {m c : ℝ}
    (hgt : 2 * (Finset.univ.filter fun i ↦ m < x i).card ≤ Fintype.card ι)
    (hmc : m ≤ c) :
    ∑ i, |x i - m| ≤ ∑ i, |x i - c| := by
  have hb : ∀ i, (if m < x i then -(c - m) else c - m) ≤ |x i - c| - |x i - m| := by
    intro i
    split_ifs with h
    · have := abs_sub_le (x i) c m
      rw [abs_of_nonneg (sub_nonneg.2 hmc)] at this
      linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hb i
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.sum_sub_distrib,
    nsmul_eq_mul, nsmul_eq_mul] at hsum
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i ↦ m < x i)
  rw [Finset.card_univ] at hcard
  have hcard' : ((Finset.univ.filter fun i ↦ m < x i).card : ℝ) +
      (Finset.univ.filter fun i ↦ ¬ m < x i).card = Fintype.card ι := by
    exact_mod_cast hcard
  have hgt' : 2 * ((Finset.univ.filter fun i ↦ m < x i).card : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast hgt
  nlinarith [mul_nonneg (sub_nonneg.2 hmc) (sub_nonneg.2 hgt')]

omit [DecidableEq ι] in
/-- A median `m` of the entries of `x` minimizes `c ↦ ∑ i, |x i - c|`. -/
@[blueprint "lem:semicontraction-isMedian-sum-abs-sub-le"
  (title := "A median minimizes the sum of absolute deviations")
  (latexEnv := "lemma")
  (statement := /-- If $m$ is a median of the entries of $x \in \mathbb{R}^n$
    (\cref{def:semicontraction-isMedian}), then $\sum_i |x_i - m| \le \sum_i |x_i - c|$ for every
    $c \in \mathbb{R}$. -/)
  (proof := /-- For $c \ge m$, at most half of the entries of $x$ exceed $m$, and
    \cref{lem:semicontraction-sum-abs-sub-le-of-two-mul-card-le} applies. The case $c \le m$
    follows by applying the first case to $-x$, $-m$ and $-c$. -/)]
theorem IsMedian.sum_abs_sub_le
    {x : ι → ℝ} {m : ℝ}
    (hm : IsMedian x m)
    (c : ℝ) :
    ∑ i, |x i - m| ≤ ∑ i, |x i - c| := by
  rcases le_total m c with hmc | hcm
  · exact sum_abs_sub_le_of_two_mul_card_le hm.2 hmc
  · have hneg : ∀ a b : ℝ, |-a - -b| = |a - b| := fun a b ↦ by rw [neg_sub_neg, abs_sub_comm]
    have h := sum_abs_sub_le_of_two_mul_card_le (x := -x) (m := -m) (c := -c)
      (by simpa only [Pi.neg_apply, neg_lt_neg_iff] using hm.1) (neg_le_neg hcm)
    simpa only [Pi.neg_apply, hneg] using h

omit [DecidableEq ι] in
/-- Every vector has a median of its entries. -/
@[blueprint "lem:semicontraction-exists-isMedian"
  (title := "Existence of a median")
  (latexEnv := "lemma")
  (statement := /-- Every $x \in \mathbb{R}^n$ has a median of its entries
    (\cref{def:semicontraction-isMedian}). -/)
  (proof := /-- For $n = 0$ every number is a median. Otherwise call an index $j$ admissible if
    $2 \, |\{i : x_i \le x_j\}| \ge n$. An index of a largest entry is admissible. Let $j_0$ be an
    admissible index with $x_{j_0}$ smallest and $m = x_{j_0}$. Then
    $|\{i : x_i > m\}| = n - |\{i : x_i \le m\}| \le n/2$. If $2 \, |\{i : x_i < m\}| > n$, let
    $x_{j_1}$ be a largest entry smaller than $m$. Then
    $\{i : x_i < m\} \subseteq \{i : x_i \le x_{j_1}\}$, so $j_1$ is admissible with
    $x_{j_1} < x_{j_0}$, a contradiction. -/)]
theorem exists_isMedian
    (x : ι → ℝ) :
    ∃ m, IsMedian x m := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, by simp [IsMedian]⟩
  set T := Finset.univ.filter fun j ↦
    Fintype.card ι ≤ 2 * (Finset.univ.filter fun i ↦ x i ≤ x j).card
  have hT : T.Nonempty := by
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
    refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    rw [Finset.filter_true_of_mem fun i _ ↦ hj i (Finset.mem_univ i), Finset.card_univ]
    omega
  obtain ⟨j₀, hj₀T, hj₀⟩ := Finset.exists_min_image T x hT
  have hj₀' := (Finset.mem_filter.1 hj₀T).2
  refine ⟨x j₀, ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have hne : (Finset.univ.filter fun i ↦ x i < x j₀).Nonempty := by
      rw [← Finset.card_pos]
      omega
    obtain ⟨j₁, hj₁, hmax⟩ := Finset.exists_max_image _ x hne
    have hsub : (Finset.univ.filter fun i ↦ x i < x j₀) ⊆
        Finset.univ.filter fun i ↦ x i ≤ x j₁ :=
      fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, hmax i hi⟩
    have hj₁T : j₁ ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      have := Finset.card_le_card hsub
      omega⟩
    have h1 := hj₀ j₁ hj₁T
    have h2 := (Finset.mem_filter.1 hj₁).2
    linarith
  · have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i ↦ x i ≤ x j₀)
    simp only [not_le, Finset.card_univ] at hsplit
    omega

/-- The `ℓ₁` projection consensus seminorm: `‖x‖_{proj,1} = ∑ i, |x i - x̄|` with `Π = Πₙ`, where
`x̄ = (1/n) ∑ j, x j` is the mean of the entries.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 11.1. -/
@[blueprint "ctds:table:consensus-seminorms:proj-one"
  (title := "The $\\ell_1$ projection consensus seminorm")
  (latexEnv := "lemma")
  (statement := /-- Every $x \in \mathbb{R}^n$ satisfies
    $\|x\|_{\mathrm{proj},1} = \sum_i |x_i - \bar x|$
    (\cref{ctds:def:proj-dist-seminorms:proj}) with $\Pi = \Pi_n$
    (\cref{def:laplacian-consensusProj}) and $\bar x = \frac{1}{n} \sum_j x_j$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Table~11.1. -/)
  (proof := /-- $\Pi_n x = x - \bar x \mathbb{1}_n$
    (\cref{lem:laplacian-consensusProj-mulVec}), and $\|v\|_1 = \sum_i |v_i|$. -/)]
theorem projSeminorm_consensusProj_one
    (x : ι → ℝ) :
    projSeminorm (consensusProj ι) 1 x =
      ∑ i, |x i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, x j| := by
  rw [projSeminorm_apply, lpNorm_one_apply, consensusProj_mulVec]
  simp [Real.norm_eq_abs]

/-- The `ℓ₂` projection consensus seminorm: `‖x‖_{proj,2} = √(∑ i, (x i - x̄) ^ 2)` with `Π = Πₙ`,
where `x̄ = (1/n) ∑ j, x j` is the mean of the entries.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 11.1. -/
@[blueprint "ctds:table:consensus-seminorms:proj-two"
  (title := "The $\\ell_2$ projection consensus seminorm")
  (latexEnv := "lemma")
  (statement := /-- Every $x \in \mathbb{R}^n$ satisfies
    $\|x\|_{\mathrm{proj},2} = \bigl(\sum_i (x_i - \bar x)^2\bigr)^{1/2}$
    (\cref{ctds:def:proj-dist-seminorms:proj}) with $\Pi = \Pi_n$
    (\cref{def:laplacian-consensusProj}) and $\bar x = \frac{1}{n} \sum_j x_j$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Table~11.1. -/)
  (proof := /-- $\Pi_n x = x - \bar x \mathbb{1}_n$
    (\cref{lem:laplacian-consensusProj-mulVec}), and
    $\|v\|_2 = \bigl(\sum_i v_i^2\bigr)^{1/2}$. -/)]
theorem projSeminorm_consensusProj_two
    (x : ι → ℝ) :
    projSeminorm (consensusProj ι) 2 x =
      √(∑ i, (x i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, x j) ^ 2) := by
  rw [projSeminorm_apply, lpNorm_two_apply, consensusProj_mulVec]
  simp [Real.norm_eq_abs]

/-- The `ℓ_∞` projection consensus seminorm: `‖x‖_{proj,∞} = ⨆ i, |x i - x̄|` with `Π = Πₙ`,
where `x̄ = (1/n) ∑ j, x j` is the mean of the entries.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 11.1. -/
@[blueprint "ctds:table:consensus-seminorms:proj-top"
  (title := "The $\\ell_\\infty$ projection consensus seminorm")
  (latexEnv := "lemma")
  (statement := /-- Every $x \in \mathbb{R}^n$ satisfies
    $\|x\|_{\mathrm{proj},\infty} = \sup_i |x_i - \bar x|$
    (\cref{ctds:def:proj-dist-seminorms:proj}) with $\Pi = \Pi_n$
    (\cref{def:laplacian-consensusProj}) and $\bar x = \frac{1}{n} \sum_j x_j$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Table~11.1. -/)
  (proof := /-- $\Pi_n x = x - \bar x \mathbb{1}_n$
    (\cref{lem:laplacian-consensusProj-mulVec}), and $\|v\|_\infty = \sup_i |v_i|$. -/)]
theorem projSeminorm_consensusProj_top
    (x : ι → ℝ) :
    projSeminorm (consensusProj ι) ⊤ x =
      ⨆ i, |x i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, x j| := by
  rw [projSeminorm_apply, lpNorm_top_apply, consensusProj_mulVec]
  simp [Real.norm_eq_abs]

omit [DecidableEq ι] in
/-- The `ℓ₁` distance consensus seminorm: `‖x‖_{dist,1} = ∑ i, |x i - m|` for every median `m`
of the entries of `x`, with `K = span {𝟙}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 11.1. -/
@[blueprint "ctds:table:consensus-seminorms:dist-one"
  (title := "The $\\ell_1$ distance consensus seminorm")
  (latexEnv := "lemma")
  (statement := /-- If $m$ is a median of the entries of $x \in \mathbb{R}^n$
    (\cref{def:semicontraction-isMedian}), then $\|x\|_{\mathrm{dist},1} = \sum_i |x_i - m|$
    (\cref{ctds:def:proj-dist-seminorms:dist}) with $K = \mathrm{span}\{\mathbb{1}_n\}$
    (\cref{def:laplacian-consensusSpace}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Table~11.1. -/)
  (proof := /-- By \cref{ctds:def:proj-dist-seminorms:dist-attained}, $\|x\|_{\mathrm{dist},1}$
    is the least value of $\|x - c \mathbb{1}_n\|_1 = \sum_i |x_i - c|$ over $c \in \mathbb{R}$,
    and $c = m$ attains it by \cref{lem:semicontraction-isMedian-sum-abs-sub-le}. -/)]
theorem distSeminorm_consensusSpace_one
    {x : ι → ℝ} {m : ℝ}
    (hm : IsMedian x m) :
    distSeminorm (consensusSpace ι) 1 x = ∑ i, |x i - m| := by
  have hnorm : ∀ c : ℝ, lpNorm ℝ 1 (x - c • (1 : ι → ℝ)) = ∑ i, |x i - c| := fun c ↦ by
    rw [lpNorm_one_apply]
    simp [Real.norm_eq_abs]
  refine (distSeminorm_isLeast (consensusSpace ι) 1 x).unique
    ⟨⟨m • 1, (mem_consensusSpace_iff _).2 ⟨m, rfl⟩, hnorm m⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨c, rfl⟩ := (mem_consensusSpace_iff _).1 hu
  exact (hm.sum_abs_sub_le c).trans_eq (hnorm c).symm

omit [DecidableEq ι] in
/-- The `ℓ₂` distance consensus seminorm: `‖x‖_{dist,2} = √(∑ i, (x i - x̄) ^ 2)` with
`K = span {𝟙}`, where `x̄ = (1/n) ∑ j, x j` is the mean of the entries.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 11.1. -/
@[blueprint "ctds:table:consensus-seminorms:dist-two"
  (title := "The $\\ell_2$ distance consensus seminorm")
  (latexEnv := "lemma")
  (statement := /-- Every $x \in \mathbb{R}^n$ satisfies
    $\|x\|_{\mathrm{dist},2} = \bigl(\sum_i (x_i - \bar x)^2\bigr)^{1/2}$
    (\cref{ctds:def:proj-dist-seminorms:dist}) with $K = \mathrm{span}\{\mathbb{1}_n\}$
    (\cref{def:laplacian-consensusSpace}) and $\bar x = \frac{1}{n} \sum_j x_j$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Table~11.1. -/)
  (proof := /-- For $n = 0$ both sides vanish. For $n \ge 1$, $\Pi_n$ is the orthogonal
    projection onto the complement of the consensus space
    (\cref{ctds:sec:vector-subspaces:consensus:perp-proj}), so
    $\|x\|_{\mathrm{dist},2} = \|x\|_{\mathrm{proj},2}$
    (\cref{ctds:def:proj-dist-seminorms:dist-eq-proj-two}), and
    \cref{ctds:table:consensus-seminorms:proj-two} gives the formula. -/)]
theorem distSeminorm_consensusSpace_two
    (x : ι → ℝ) :
    distSeminorm (consensusSpace ι) 2 x =
      √(∑ i, (x i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, x j) ^ 2) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Subsingleton.elim x 0]
  rw [distSeminorm_two_eq_projSeminorm consensusProj_isPerpProj, projSeminorm_consensusProj_two]

omit [DecidableEq ι] in
/-- The `ℓ_∞` distance consensus seminorm: `‖x‖_{dist,∞} = (max_i xᵢ - min_i xᵢ) / 2` with
`K = span {𝟙}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Table 11.1. -/
@[blueprint "ctds:table:consensus-seminorms:dist-top"
  (title := "The $\\ell_\\infty$ distance consensus seminorm")
  (latexEnv := "lemma")
  (statement := /-- For $n \ge 1$, every $x \in \mathbb{R}^n$ satisfies
    $\|x\|_{\mathrm{dist},\infty} = \tfrac{1}{2} \bigl(\max_i x_i - \min_i x_i\bigr)$
    (\cref{ctds:def:proj-dist-seminorms:dist}) with $K = \mathrm{span}\{\mathbb{1}_n\}$
    (\cref{def:laplacian-consensusSpace}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Table~11.1. -/)
  (proof := /-- Divide the max-min normalization
    \cref{ctds:eq:maxmin-TV-normalizations:maxmin} by $2$. -/)]
theorem distSeminorm_consensusSpace_top
    [Nonempty ι]
    (x : ι → ℝ) :
    distSeminorm (consensusSpace ι) ⊤ x =
      (Finset.univ.sup' Finset.univ_nonempty x - Finset.univ.inf' Finset.univ_nonempty x) / 2 := by
  have h := maxmin_eq_two_mul_distSeminorm x
  rw [maxmin] at h
  linarith

/-! ### The dual seminorm and duality -/

omit [DecidableEq ι] in
/-- The dual seminorm at `x` is the maximum of `xᵀ y` over `y ∈ Kᗮ` with `p y ≤ 1`, where `K` is
the kernel of `p`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (11.29). -/
@[blueprint "ctds:eq:dual-seminorm:max"
  (title := "The dual seminorm is a maximum")
  (latexEnv := "lemma")
  (statement := /-- For a seminorm $\|\cdot\|$ on $\mathbb{R}^n$ with kernel $K$
    (\cref{ctds:sec:seminorms:kernel}), the dual seminorm
    (\cref{ctds:eq:dual-seminorm:def}) satisfies, for every $x \in \mathbb{R}^n$,
    \[ \|x\|_* = \max \{ x^\top y : y \in K^\perp, \ \|y\| \le 1 \}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), equation~(11.29). -/)
  (proof := /-- On $K^\perp$ the seminorm is bounded below by a multiple of the Euclidean norm,
    so the set $\{y \in K^\perp : \|y\| \le 1\}$ is compact and symmetric, and the supremum of
    $|x^\top y|$ over it is the maximum of $x^\top y$. -/)]
theorem dualSeminorm_isGreatest
    (p : Seminorm ℝ (ι → ℝ))
    (x : ι → ℝ) :
    IsGreatest ((fun y ↦ x ⬝ᵥ y) '' {y | y ∈ perp (kernel p) ∧ p y ≤ 1})
      (dualSeminorm p x) := by
  classical
  set S : Set (ι → ℝ) := {y | y ∈ perp (kernel p) ∧ p y ≤ 1} with hS
  obtain ⟨m, hm, hmle⟩ := exists_mul_norm_le_of_mem_perp p
  have hbound : ∀ y ∈ S, ‖y‖ ≤ 1 / m := fun y hy ↦ by
    rw [le_div_iff₀ hm]
    linarith [hmle y hy.1, hy.2]
  have hneg : ∀ y ∈ S, -y ∈ S := fun y hy ↦
    ⟨(perp (kernel p)).neg_mem hy.1, by rw [map_neg_eq_map]; exact hy.2⟩
  have h0 : (0 : ι → ℝ) ∈ S := ⟨(perp (kernel p)).zero_mem, by simp⟩
  have hcomp : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (Submodule.isClosed_of_finiteDimensional _).inter
        (isClosed_le (seminorm_continuous p) continuous_const)
    · exact (Metric.isBounded_iff_subset_closedBall 0).2
        ⟨1 / m, fun y hy ↦ by simpa using hbound y hy⟩
  have hdot : ∀ x, ∀ y ∈ S, |y ⬝ᵥ x| ≤ (∑ i, |x i|) * (1 / m) := by
    intro x y hy
    calc |y ⬝ᵥ x| ≤ ∑ i, |y i * x i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (1 / m) * |x i| := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right
            ((Real.norm_eq_abs (y i) ▸ norm_le_pi_norm y i).trans (hbound y hy)) (abs_nonneg _)
      _ = (∑ i, |x i|) * (1 / m) := by rw [← Finset.mul_sum, mul_comm]
  have hbdd : BddAbove (Set.range fun y : {y // y ∈ perp (kernel p) ∧ p y ≤ 1} ↦
      (normSeminorm ℝ ℝ).comp (dotProductBilin ℝ ℝ (y : ι → ℝ))) := by
    rw [Seminorm.bddAbove_range_iff]
    intro x
    refine ⟨(∑ i, |x i|) * (1 / m), ?_⟩
    rintro _ ⟨y, rfl⟩
    simpa using hdot x y y.2
  have happly : ∀ x, dualSeminorm p x =
      ⨆ y : {y // y ∈ perp (kernel p) ∧ p y ≤ 1}, |(y : ι → ℝ) ⬝ᵥ x| := by
    intro x
    rw [dualSeminorm, Seminorm.iSup_apply hbdd]
    simp
  have h1 : ∀ x, IsGreatest ((fun y ↦ x ⬝ᵥ y) '' S) (dualSeminorm p x) := by
    intro x
    obtain ⟨y₀, hy₀, hmax⟩ := hcomp.exists_isMaxOn ⟨0, h0⟩
      (Continuous.dotProduct continuous_const continuous_id).continuousOn
    have hmax' : ∀ y ∈ S, x ⬝ᵥ y ≤ x ⬝ᵥ y₀ := fun y hy ↦ isMaxOn_iff.1 hmax y hy
    have hval : dualSeminorm p x = x ⬝ᵥ y₀ := by
      rw [happly]
      have hne : Nonempty {y // y ∈ perp (kernel p) ∧ p y ≤ 1} := ⟨⟨0, h0⟩⟩
      apply le_antisymm
      · refine ciSup_le fun y ↦ abs_le.2 ⟨?_, ?_⟩
        · have := hmax' _ (hneg y y.2)
          rw [dotProduct_neg] at this
          rw [dotProduct_comm (y : ι → ℝ) x]
          linarith
        · rw [dotProduct_comm]
          exact hmax' y y.2
      · refine le_trans ?_ (le_ciSup ⟨(∑ i, |x i|) * (1 / m), ?_⟩ ⟨y₀, hy₀⟩)
        · rw [dotProduct_comm]
          exact le_abs_self _
        · rintro _ ⟨y, rfl⟩
          exact hdot x y y.2
    refine ⟨⟨y₀, hy₀, hval.symm⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [hval]
    exact hmax' y hy
  exact h1 x

omit [DecidableEq ι] in
/-- The dual seminorm of `p` has the same kernel as `p`.

Reference: Bullo, *Contraction Theory for Dynamical Systems*
(ed. 2), the paragraph after equation (11.29). -/
@[blueprint "ctds:eq:dual-seminorm:kernel"
  (title := "Kernel of the dual seminorm")
  (latexEnv := "lemma")
  (statement := /-- For a seminorm $\|\cdot\|$ on $\mathbb{R}^n$ with kernel $K$
    (\cref{ctds:sec:seminorms:kernel}), the dual seminorm $\|\cdot\|_*$
    (\cref{ctds:eq:dual-seminorm:def}) has kernel $K$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), the paragraph after equation~(11.29). -/)
  (proof := /-- If $\|x\|_* = 0$, then the maximum of \cref{ctds:eq:dual-seminorm:max} gives
    $x^\top y = 0$ for every $y \in K^\perp$, so $x \in (K^\perp)^\perp = K$. Conversely, every
    $x \in K$ is orthogonal to $K^\perp$, so the maximum is $0$. -/)]
theorem kernel_dualSeminorm
    (p : Seminorm ℝ (ι → ℝ)) :
    kernel (dualSeminorm p) = kernel p := by
  ext x
  constructor
  · intro hx
    have hx' : dualSeminorm p x = 0 := hx
    rw [← perp_perp (kernel p)]
    intro y hy
    by_cases hy0 : p y = 0
    · rw [eq_zero_of_mem_perp_kernel p hy hy0, dotProduct_zero]
    · have hpos : 0 < p y := lt_of_le_of_ne (apply_nonneg p y) (Ne.symm hy0)
      have hyS : (p y)⁻¹ • y ∈ {y | y ∈ perp (kernel p) ∧ p y ≤ 1} := by
        refine ⟨(perp (kernel p)).smul_mem _ hy, ?_⟩
        rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hy0]
      have hyS' : -((p y)⁻¹ • y) ∈ {y | y ∈ perp (kernel p) ∧ p y ≤ 1} :=
        ⟨(perp (kernel p)).neg_mem hyS.1, by rw [map_neg_eq_map]; exact hyS.2⟩
      have hup := (dualSeminorm_isGreatest p x).2 ⟨_, hyS, rfl⟩
      have hlo := (dualSeminorm_isGreatest p x).2 ⟨_, hyS', rfl⟩
      simp only [hx', dotProduct_neg, dotProduct_smul, smul_eq_mul] at hup hlo
      have : (p y)⁻¹ * (x ⬝ᵥ y) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (inv_ne_zero hy0)
      · exact h
  · intro hx
    obtain ⟨y, hy, hxy⟩ := (dualSeminorm_isGreatest p x).1
    change dualSeminorm p x = 0
    rw [← hxy]
    dsimp only
    rw [dotProduct_comm]
    exact hy.1 x hx

omit [DecidableEq ι] in
/-- The dual seminorm of a norm `N` is the dual norm `N*`. -/
@[blueprint "lem:semicontraction-dualSeminorm-eq-dual"
  (title := "The dual seminorm of a norm is its dual norm")
  (latexEnv := "lemma")
  (statement := /-- For a norm $N$ on $\mathbb{R}^n$ (\cref{def:vectorNorm}), the dual seminorm
    of $N$ (\cref{ctds:eq:dual-seminorm:def}) is the dual norm $N^*$
    (\cref{def:vectorNorm-dual}). -/)
  (proof := /-- The kernel of $N$ is $\{0\}$, so its perpendicular complement is
    $\mathbb{R}^n$ and the dual seminorm of $N$ at $x$ is the maximum of $x^\top y$ over
    $N(y) \le 1$ (\cref{ctds:eq:dual-seminorm:max}). Each such $y$ satisfies
    $x^\top y \le N(y)\, N^*(x) \le N^*(x)$ (\cref{lem:vectorNorm-abs-dotProduct-le-mul-dual}).
    Conversely, scaling $z \ne 0$ to $N(z) = 1$ bounds $z^\top x$ by $N(z)$ times the dual
    seminorm of $N$ at $x$, and \cref{lem:vectorNorm-dual-le-of-dotProduct-le} bounds
    $N^*(x)$. -/)]
theorem dualSeminorm_eq_dual (N : VectorNorm ℝ (ι → ℝ)) :
    dualSeminorm N.toSeminorm = N.dual.toSeminorm := by
  ext x
  change dualSeminorm N.toSeminorm x = N.dual x
  -- the kernel of a norm is `{0}`, so its perpendicular complement is everything
  have hperp : ∀ y, y ∈ perp (kernel N.toSeminorm) := fun y v hv ↦ by
    rw [eq_zero_of_map_eq_zero N (mem_kernel_iff.1 hv), dotProduct_zero]
  obtain ⟨⟨y₀, ⟨-, hy₀⟩, hy₀x⟩, hmax⟩ := dualSeminorm_isGreatest N.toSeminorm x
  apply le_antisymm
  · rw [← hy₀x]
    calc x ⬝ᵥ y₀ ≤ |y₀ ⬝ᵥ x| := by
          rw [dotProduct_comm]
          exact le_abs_self _
      _ ≤ N y₀ * N.dual x := abs_dotProduct_le_mul_dual N y₀ x
      _ ≤ N.dual x := mul_le_of_le_one_left (apply_nonneg _ _) hy₀
  · refine dual_le_of_dotProduct_le N (apply_nonneg _ _) fun z ↦ ?_
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    have hNz : 0 < N z := (apply_nonneg N z).lt_of_ne (fun h ↦ hz (eq_zero_of_map_eq_zero N h.symm))
    have hu : N.toSeminorm ((N z)⁻¹ • z) ≤ 1 := by
      change N ((N z)⁻¹ • z) ≤ 1
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hNz, inv_mul_cancel₀ hNz.ne']
    have h := hmax ⟨_, ⟨hperp _, hu⟩, rfl⟩
    simp only [dotProduct_smul, smul_eq_mul] at h
    rw [dotProduct_comm, ← le_div_iff₀' (inv_pos.2 hNz), div_inv_eq_mul] at h
    exact h

omit [DecidableEq ι] in
/-- The dual of the distance seminorm of a subspace `K` is a projection seminorm:
`(‖·‖_{dist,p})_* = ‖·‖_{proj,q}` for conjugate exponents `1/p + 1/q = 1`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.17(i). -/
@[blueprint "ctds:lemma:proj-dist-duality:dual:dist"
  (title := "The dual of the distance seminorm")
  (latexEnv := "lemma")
  (statement := /-- Let $K \subseteq \mathbb{R}^n$ be a subspace, $\Pi$ the orthogonal
    projection onto $K^\perp$ (\cref{def:semicontraction-isPerpProj}) and $p, q \in [1, \infty]$
    with $1/p + 1/q = 1$. The dual seminorm (\cref{ctds:eq:dual-seminorm:def}) of the distance
    seminorm (\cref{ctds:def:proj-dist-seminorms:dist}) is the projection seminorm
    (\cref{ctds:def:proj-dist-seminorms:proj}):
    \[ (\|\cdot\|_{\mathrm{dist},p})_* = \|\cdot\|_{\mathrm{proj},q}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.17(i). -/)
  (proof := /-- The distance seminorm has kernel $K$
    (\cref{ctds:def:proj-dist-seminorms:kernel-dist}), so by \cref{ctds:eq:dual-seminorm:max}
    its dual is a maximum of $x^\top y$ over $y \in K^\perp$. Hölder's inequality bounds
    $x^\top y = (\Pi x)^\top (y - u)$ by $\|\Pi x\|_q \|y - u\|_p$, and a vector attaining
    Hölder's inequality, projected by $\Pi$, attains the bound. -/)]
theorem dualSeminorm_distSeminorm
    {K : Submodule ℝ (ι → ℝ)} {Pr : Matrix ι ι ℝ} {p q : ENNReal}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q)
    (hPr : IsPerpProj K Pr) :
    dualSeminorm (distSeminorm K p) = projSeminorm Pr q := by
  have := hpq
  have hqp : q.HolderConjugate p := inferInstance
  have hkerD := kernel_distSeminorm K p
  ext x
  refine (dualSeminorm_isGreatest (distSeminorm K p) x).unique ⟨?_, ?_⟩
  · obtain ⟨z, hz, hzv⟩ := exists_dotProduct_eq_lpNorm hpq (Pr *ᵥ x)
    refine ⟨Pr *ᵥ z, ⟨by rw [hkerD]; exact (hPr z).1, ?_⟩, ?_⟩
    · refine (distSeminorm_isLeast K p _).2 ⟨Pr *ᵥ z - z, ?_, ?_⟩ |>.trans hz
      · simpa using K.neg_mem (hPr z).2
      · simp
    · dsimp only
      rw [projSeminorm_apply, dotProduct_perpProj hPr, dotProduct_comm, hzv]
  · rintro _ ⟨y, ⟨hy, hyd⟩, rfl⟩
    rw [hkerD] at hy
    obtain ⟨⟨u, hu, hud⟩, -⟩ := distSeminorm_isLeast K p y
    simp only at hud ⊢
    have hxu : (Pr *ᵥ x) ⬝ᵥ u = 0 := (hPr x).1 u hu
    calc x ⬝ᵥ y = (Pr *ᵥ x) ⬝ᵥ (y - u) := by
          rw [dotProduct_eq_perpProj_dotProduct hPr x hy, dotProduct_sub, hxu, sub_zero]
      _ ≤ |(Pr *ᵥ x) ⬝ᵥ (y - u)| := le_abs_self _
      _ ≤ lpNorm ℝ q (Pr *ᵥ x) * lpNorm ℝ p (y - u) := abs_dotProduct_le_lpNorm_mul hqp _ _
      _ ≤ lpNorm ℝ q (Pr *ᵥ x) * 1 := by
          rw [hud]
          exact mul_le_mul_of_nonneg_left hyd (by positivity)
      _ = projSeminorm Pr q x := by rw [mul_one, projSeminorm_apply]

omit [DecidableEq ι] in
/-- The dual of the projection seminorm of a subspace `K` is a distance seminorm:
`(‖·‖_{proj,p})_* = ‖·‖_{dist,q}` for conjugate exponents `1/p + 1/q = 1`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.17(i). -/
@[blueprint "ctds:lemma:proj-dist-duality:dual:proj"
  (title := "The dual of the projection seminorm")
  (latexEnv := "lemma")
  (statement := /-- Let $K \subseteq \mathbb{R}^n$ be a subspace, $\Pi$ the orthogonal
    projection onto $K^\perp$ (\cref{def:semicontraction-isPerpProj}) and $p, q \in [1, \infty]$
    with $1/p + 1/q = 1$. The dual seminorm (\cref{ctds:eq:dual-seminorm:def}) of the
    projection seminorm (\cref{ctds:def:proj-dist-seminorms:proj}) is the distance seminorm
    (\cref{ctds:def:proj-dist-seminorms:dist}):
    \[ (\|\cdot\|_{\mathrm{proj},p})_* = \|\cdot\|_{\mathrm{dist},q}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.17(i). -/)
  (proof := /-- The projection seminorm has kernel $K$
    (\cref{ctds:def:proj-dist-seminorms:kernel-proj}), so by \cref{ctds:eq:dual-seminorm:max}
    its dual is a maximum of $x^\top y$ over $y \in K^\perp$. Hölder's inequality bounds
    $x^\top y = (x - u)^\top y$, and the Hahn--Banach theorem in the quotient $\ell_q / K$
    gives a vector $y \in K^\perp$ with $\|y\|_p \le 1$ and
    $x^\top y = \|x\|_{\mathrm{dist},q}$. -/)]
theorem dualSeminorm_projSeminorm
    {K : Submodule ℝ (ι → ℝ)} {Pr : Matrix ι ι ℝ} {p q : ENNReal}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q)
    (hPr : IsPerpProj K Pr) :
    dualSeminorm (projSeminorm Pr p) = distSeminorm K q := by
  classical
  have := hpq
  have hqp : q.HolderConjugate p := inferInstance
  have hkerP := kernel_projSeminorm (p := p) hPr
  ext x
  refine (dualSeminorm_isGreatest (projSeminorm Pr p) x).unique ⟨?_, ?_⟩
  · -- Hahn-Banach in the quotient `ℓ_q / K`
    set S := lpSubspace q K
    obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' ℝ
      (Submodule.Quotient.mk (WithLp.toLp q x) : WithLp q (ι → ℝ) ⧸ S)
    set L : (ι → ℝ) →ₗ[ℝ] ℝ := g.toLinearMap ∘ₗ S.mkQ ∘ₗ
      (WithLp.linearEquiv q ℝ (ι → ℝ)).symm.toLinearMap with hL
    set y : ι → ℝ := fun i ↦ L (Pi.single i 1) with hy
    have hLy : ∀ w, L w = y ⬝ᵥ w := fun w ↦ by
      rw [L.pi_apply_eq_sum_univ w, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hy, smul_eq_mul, mul_comm]
      congr 2
      ext j
      simp [Pi.single_apply, eq_comm]
    have hLbd : ∀ w, |y ⬝ᵥ w| ≤ lpNorm ℝ q w := fun w ↦ by
      rw [← hLy, ← Real.norm_eq_abs]
      calc ‖L w‖ ≤ ‖g‖ * ‖(Submodule.Quotient.mk (WithLp.toLp q w) : WithLp q (ι → ℝ) ⧸ S)‖ :=
            g.le_opNorm _
        _ ≤ 1 * ‖WithLp.toLp q w‖ := by
            gcongr
            exact Submodule.Quotient.norm_mk_le S _
        _ = lpNorm ℝ q w := by rw [one_mul, lpNorm_apply]
    have hyK : y ∈ perp K := fun u hu ↦ by
      rw [← hLy, hL]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.mkQ_apply]
      rw [(Submodule.Quotient.mk_eq_zero S).2 ((mem_lpSubspace_iff _).2 (by simpa using hu))]
      exact map_zero g
    have hyp : lpNorm ℝ p y ≤ 1 := by
      obtain ⟨w, hw, hwv⟩ := exists_dotProduct_eq_lpNorm hqp y
      rw [← hwv, dotProduct_comm]
      exact (le_abs_self _).trans ((hLbd w).trans hw)
    refine ⟨y, ⟨hkerP ▸ hyK, ?_⟩, ?_⟩
    · rw [projSeminorm_apply, hPr.mulVec_eq.1 y hyK]
      exact hyp
    · dsimp only
      rw [dotProduct_comm, ← hLy, distSeminorm_eq_infDist, hL]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.mkQ_apply]
      rw [show (WithLp.linearEquiv q ℝ (ι → ℝ)).symm x = WithLp.toLp q x from rfl]
      exact hgx.trans (QuotientAddGroup.norm_mk (S := S.toAddSubgroup) _)
  · rintro _ ⟨y, ⟨hy, hyp⟩, rfl⟩
    rw [hkerP] at hy
    obtain ⟨⟨u, hu, hud⟩, -⟩ := distSeminorm_isLeast K q x
    simp only at hud ⊢
    rw [projSeminorm_apply, hPr.mulVec_eq.1 y hy] at hyp
    calc x ⬝ᵥ y = (x - u) ⬝ᵥ y := by
          rw [sub_dotProduct, dotProduct_comm u y, hy u hu, sub_zero]
      _ ≤ |(x - u) ⬝ᵥ y| := le_abs_self _
      _ ≤ lpNorm ℝ q (x - u) * lpNorm ℝ p y := abs_dotProduct_le_lpNorm_mul hqp _ _
      _ ≤ lpNorm ℝ q (x - u) * 1 := mul_le_mul_of_nonneg_left hyp (by positivity)
      _ = distSeminorm K q x := by rw [mul_one, hud]

omit [DecidableEq ι] in
/-- Markov contraction inequality: `|xᵀ Π y| ≤ ‖x‖_{proj,p} ‖y‖_{dist,q}` for conjugate exponents
`1/p + 1/q = 1`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.17(ii). -/
@[blueprint "ctds:lemma:proj-dist-duality:Holder:ineq"
  (title := "Markov contraction inequality")
  (latexEnv := "lemma")
  (statement := /-- Let $K \subseteq \mathbb{R}^n$ be a subspace, $\Pi$ the orthogonal
    projection onto $K^\perp$ (\cref{def:semicontraction-isPerpProj}) and $p, q \in [1, \infty]$
    with $1/p + 1/q = 1$. For all $x, y \in \mathbb{R}^n$,
    \[ |x^\top \Pi y| \le \|x\|_{\mathrm{proj},p} \, \|y\|_{\mathrm{dist},q} \]
    (\cref{ctds:def:proj-dist-seminorms:proj}, \cref{ctds:def:proj-dist-seminorms:dist}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.17(ii). -/)
  (proof := /-- For $u \in K$ attaining $\|y\|_{\mathrm{dist},q}$, $x^\top \Pi y =
    (\Pi x)^\top (y - u)$, and Hölder's inequality gives the bound. -/)]
theorem abs_dotProduct_perpProj_le
    {K : Submodule ℝ (ι → ℝ)} {Pr : Matrix ι ι ℝ} {p q : ENNReal}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q)
    (hPr : IsPerpProj K Pr)
    (x y : ι → ℝ) :
    |x ⬝ᵥ (Pr *ᵥ y)| ≤ projSeminorm Pr p x * distSeminorm K q y := by
  obtain ⟨⟨u, hu, hud⟩, -⟩ := distSeminorm_isLeast K q y
  simp only at hud
  rw [dotProduct_perpProj hPr, projSeminorm_apply, ← hud]
  have hxu : (Pr *ᵥ x) ⬝ᵥ u = 0 := (hPr x).1 u hu
  have : (Pr *ᵥ x) ⬝ᵥ y = (Pr *ᵥ x) ⬝ᵥ (y - u) := by rw [dotProduct_sub, hxu, sub_zero]
  rw [this]
  exact abs_dotProduct_le_lpNorm_mul hpq _ _

omit [DecidableEq ι] in
/-- The Markov contraction inequality is attained: the maximum of `zᵀ Π y` over
`‖z‖_{proj,p} ≤ 1` is `‖y‖_{dist,q}`, for conjugate exponents `1/p + 1/q = 1`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.17(ii). -/
@[blueprint "ctds:lemma:proj-dist-duality:Holder:max"
  (title := "The Markov contraction inequality is attained")
  (latexEnv := "lemma")
  (statement := /-- Let $K \subseteq \mathbb{R}^n$ be a subspace, $\Pi$ the orthogonal
    projection onto $K^\perp$ (\cref{def:semicontraction-isPerpProj}) and $p, q \in [1, \infty]$
    with $1/p + 1/q = 1$. For every $y \in \mathbb{R}^n$,
    \[ \|y\|_{\mathrm{dist},q} = \max \{ z^\top \Pi y : \|z\|_{\mathrm{proj},p} \le 1 \} \]
    (\cref{ctds:def:proj-dist-seminorms:proj}, \cref{ctds:def:proj-dist-seminorms:dist}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.17(ii). -/)
  (proof := /-- The Markov contraction inequality
    (\cref{ctds:lemma:proj-dist-duality:Holder:ineq}) bounds $z^\top \Pi y$ by
    $\|y\|_{\mathrm{dist},q}$. A vector attaining the dual seminorm of
    $\|\cdot\|_{\mathrm{proj},p}$ (\cref{ctds:eq:dual-seminorm:max}), which is
    $\|\cdot\|_{\mathrm{dist},q}$ by \cref{ctds:lemma:proj-dist-duality:dual:proj}, attains the
    maximum. -/)]
theorem isGreatest_dotProduct_perpProj
    {K : Submodule ℝ (ι → ℝ)} {Pr : Matrix ι ι ℝ} {p q : ENNReal}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q)
    (hPr : IsPerpProj K Pr)
    (y : ι → ℝ) :
    IsGreatest ((fun z ↦ z ⬝ᵥ (Pr *ᵥ y)) '' {z | projSeminorm Pr p z ≤ 1})
      (distSeminorm K q y) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨⟨z, ⟨hz, hzp⟩, hzv⟩, -⟩ := dualSeminorm_isGreatest (projSeminorm Pr p) y
    rw [dualSeminorm_projSeminorm hpq hPr] at hzv
    rw [kernel_projSeminorm (p := p) hPr] at hz
    refine ⟨z, hzp, ?_⟩
    simp only at hzv ⊢
    rw [dotProduct_perpProj hPr, hPr.mulVec_eq.1 z hz, dotProduct_comm, hzv]
  · rintro _ ⟨z, hz, rfl⟩
    have hd : 0 ≤ distSeminorm K q y := apply_nonneg _ _
    calc z ⬝ᵥ (Pr *ᵥ y) ≤ |z ⬝ᵥ (Pr *ᵥ y)| := le_abs_self _
      _ ≤ projSeminorm Pr p z * distSeminorm K q y := abs_dotProduct_perpProj_le hpq hPr z y
      _ ≤ 1 * distSeminorm K q y := mul_le_mul_of_nonneg_right hz hd
      _ = distSeminorm K q y := one_mul _

omit [DecidableEq ι] in
/-- Duality of induced seminorms: `‖A‖_{dist,p} = ‖Aᵀ‖_{proj,q}` for conjugate exponents
`1/p + 1/q = 1`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 11.18. -/
@[blueprint "ctds:thm:seminorm-duality:induced"
  (title := "Duality of induced seminorms")
  (statement := /-- Let $K \subseteq \mathbb{R}^n$ be a subspace, $\Pi$ the orthogonal
    projection onto $K^\perp$ (\cref{def:semicontraction-isPerpProj}) and $p, q \in [1, \infty]$
    with $1/p + 1/q = 1$. For every $A \in \mathbb{R}^{n \times n}$, the induced seminorms
    (\cref{ctds:def:induced-norm:seminorm}) of the distance and projection seminorms
    (\cref{ctds:def:proj-dist-seminorms:dist}, \cref{ctds:def:proj-dist-seminorms:proj}) satisfy
    \[ \|A\|_{\mathrm{dist},p} = \|A^\top\|_{\mathrm{proj},q}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Theorem~11.18. -/)
  (proof := /-- For $y \perp K$, a vector $x$ attaining the dual of $\|\cdot\|_{\mathrm{proj},q}$
    at $A y$ (\cref{ctds:eq:dual-seminorm:max}, \cref{ctds:lemma:proj-dist-duality:dual:proj})
    and the Markov contraction inequality (\cref{ctds:lemma:proj-dist-duality:Holder:ineq}) give
    $\|A y\|_{\mathrm{dist},p} = (A^\top x)^\top y \le \|A^\top\|_{\mathrm{proj},q}
    \|y\|_{\mathrm{dist},p}$. The reverse inequality follows in the same way from
    \cref{ctds:lemma:proj-dist-duality:dual:dist}. -/)]
theorem inducedSeminorm_distSeminorm_eq
    {K : Submodule ℝ (ι → ℝ)} {Pr : Matrix ι ι ℝ} {p q : ENNReal}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q)
    (hPr : IsPerpProj K Pr)
    (A : Matrix ι ι ℝ) :
    inducedSeminorm (distSeminorm K p) A = inducedSeminorm (projSeminorm Pr q) Aᵀ := by
  have := hpq
  have hqp : q.HolderConjugate p := inferInstance
  have hkerD := kernel_distSeminorm K p
  have hkerP := kernel_projSeminorm (p := q) hPr
  apply le_antisymm
  · refine inducedSeminorm_le _ _ (inducedSeminorm_nonneg _ _) fun y hy ↦ ?_
    rw [hkerD] at hy
    obtain ⟨⟨x, ⟨hx, hxq⟩, hxv⟩, -⟩ := dualSeminorm_isGreatest (projSeminorm Pr q) (A *ᵥ y)
    rw [dualSeminorm_projSeminorm hqp hPr] at hxv
    simp only at hxv
    rw [hkerP] at hx
    rw [← hxv, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose]
    have hm := abs_dotProduct_perpProj_le hqp hPr (Aᵀ *ᵥ x) y
    rw [hPr.mulVec_eq.1 y hy] at hm
    have hle := le_inducedSeminorm (projSeminorm Pr q) Aᵀ (hkerP ▸ hx)
    have hd : 0 ≤ distSeminorm K p y := apply_nonneg _ _
    have hn : 0 ≤ inducedSeminorm (projSeminorm Pr q) Aᵀ := inducedSeminorm_nonneg _ _
    calc (Aᵀ *ᵥ x) ⬝ᵥ y ≤ |(Aᵀ *ᵥ x) ⬝ᵥ y| := le_abs_self _
      _ ≤ projSeminorm Pr q (Aᵀ *ᵥ x) * distSeminorm K p y := hm
      _ ≤ (inducedSeminorm (projSeminorm Pr q) Aᵀ * projSeminorm Pr q x) *
          distSeminorm K p y := mul_le_mul_of_nonneg_right hle hd
      _ ≤ (inducedSeminorm (projSeminorm Pr q) Aᵀ * 1) * distSeminorm K p y := by
          gcongr
      _ = inducedSeminorm (projSeminorm Pr q) Aᵀ * distSeminorm K p y := by rw [mul_one]
  · refine inducedSeminorm_le _ _ (inducedSeminorm_nonneg _ _) fun x hx ↦ ?_
    rw [hkerP] at hx
    obtain ⟨⟨y, ⟨hy, hyd⟩, hyv⟩, -⟩ := dualSeminorm_isGreatest (distSeminorm K p) (Aᵀ *ᵥ x)
    rw [dualSeminorm_distSeminorm hpq hPr] at hyv
    simp only at hyv
    rw [← hyv, mulVec_transpose, ← dotProduct_mulVec]
    have hxy : x ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ (Pr *ᵥ (A *ᵥ y)) := by
      rw [dotProduct_perpProj hPr, hPr.mulVec_eq.1 x hx]
    rw [hxy]
    have hm := abs_dotProduct_perpProj_le hqp hPr x (A *ᵥ y)
    have hle := le_inducedSeminorm (distSeminorm K p) A hy
    rw [hkerD] at hy
    have hp0 : 0 ≤ projSeminorm Pr q x := apply_nonneg _ _
    have hn : 0 ≤ inducedSeminorm (distSeminorm K p) A := inducedSeminorm_nonneg _ _
    calc x ⬝ᵥ (Pr *ᵥ (A *ᵥ y)) ≤ |x ⬝ᵥ (Pr *ᵥ (A *ᵥ y))| := le_abs_self _
      _ ≤ projSeminorm Pr q x * distSeminorm K p (A *ᵥ y) := hm
      _ ≤ projSeminorm Pr q x * (inducedSeminorm (distSeminorm K p) A * distSeminorm K p y) :=
          mul_le_mul_of_nonneg_left hle hp0
      _ ≤ projSeminorm Pr q x * (inducedSeminorm (distSeminorm K p) A * 1) := by gcongr
      _ = inducedSeminorm (distSeminorm K p) A * projSeminorm Pr q x := by ring

/-- Duality of log seminorms: `μ_{dist,p}(A) = μ_{proj,q}(Aᵀ)` for conjugate exponents
`1/p + 1/q = 1`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 11.18. -/
@[blueprint "ctds:thm:seminorm-duality:log"
  (title := "Duality of log seminorms")
  (statement := /-- Let $K \subseteq \mathbb{R}^n$ be a subspace, $\Pi$ the orthogonal
    projection onto $K^\perp$ (\cref{def:semicontraction-isPerpProj}) and $p, q \in [1, \infty]$
    with $1/p + 1/q = 1$. For every $A \in \mathbb{R}^{n \times n}$, the log seminorms
    (\cref{ctds:def:induced-norm:log-seminorm}) of the distance and projection seminorms
    (\cref{ctds:def:proj-dist-seminorms:dist}, \cref{ctds:def:proj-dist-seminorms:proj}) satisfy
    \[ \mu_{\mathrm{dist},p}(A) = \mu_{\mathrm{proj},q}(A^\top). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Theorem~11.18. -/)
  (proof := /-- The log seminorms are limits of the induced seminorms of $I_n + h A$, whose
    transposes are $I_n + h A^\top$, and \cref{ctds:thm:seminorm-duality:induced} equates these
    induced seminorms. -/)]
theorem logSeminorm_distSeminorm_eq
    {K : Submodule ℝ (ι → ℝ)} {Pr : Matrix ι ι ℝ} {p q : ENNReal}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q)
    (hPr : IsPerpProj K Pr)
    (A : Matrix ι ι ℝ) :
    logSeminorm (distSeminorm K p) A = logSeminorm (projSeminorm Pr q) Aᵀ := by
  simp only [logSeminorm, inducedSeminorm_distSeminorm_eq hpq hPr, transpose_add, transpose_one,
    transpose_smul]

end Semicontraction
