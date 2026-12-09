/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Architect
public import LeanForControl.Analysis.ConvexAnalysis.Prox
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Brouwer's fixed-point theorem

`brouwer`: a continuous self-map of a nonempty compact convex subset of a finite-dimensional real
normed space has a fixed point.  The proof is analytic, in three steps.

* `exists_ne_of_mapsTo_closedBall_sphere` (**no retraction**): a map that is continuously
  differentiable on the closed unit ball of a finite-dimensional real inner product space and maps
  the ball into the unit sphere moves some point of the sphere.  The proof is Kannai's: for small
  `t`, `x ↦ x + t (r x - x)` maps the ball injectively onto itself, so by the change of variables
  formula `∫_B det (1 + t A) = vol B` with `A = Dr - 1`; the left side is a polynomial in `t` of
  degree at most `dim`, so the identity persists to `t = 1`, where `det Dr = 0` because `r` takes
  values in the sphere.
* The ball case (private): a fixed-point-free self-map of the ball is approximated by a `C¹` one,
  and following rays from its values to the sphere gives a retraction, which is impossible.
* `brouwer`: transfer to Euclidean space, scale so a ball contains `S`, and compose with the
  nearest-point projection onto `S`.
-/

@[expose] public section

open Set Metric MeasureTheory Function Polynomial Filter
open scoped NNReal Topology

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **No retraction.**  A map `r` that is `C¹` at every point of the closed unit ball and maps the
ball into the unit sphere does not fix the sphere pointwise. -/
@[blueprint "thm:no-retraction"
  (title := "No retraction of the ball onto the sphere")
  (statement := /-- Let $B$ and $S$ be the closed unit ball and the unit sphere of a
    finite-dimensional real inner product space, and let $r$ be continuously differentiable at
    each point of $B$ with $r(B) \subseteq S$.  Then $r(x) \ne x$ for some $x \in S$. -/)
  (proof := /-- Suppose $r = \mathrm{id}$ on $S$; the space is then nontrivial.  Let
    $g = r - \mathrm{id}$, $A = Dg = Dr - I$ and $K = \max_B \|A\|$, so $g$ is $K$-Lipschitz
    on $B$ by the mean value theorem; since $g = 0$ on $S$ and every segment from $B$ to its
    complement crosses $S$, $g$ extended by $0$ off $B$ is $K$-Lipschitz on the whole space.
    For $0 \le t \le 1$ with $tK < 1$, the map $\rho_t(x) = x + t g(x)$ is injective on $B$,
    maps $B$ into $B$ by convexity, and onto $B$: for $y \in B$ the contraction
    $x \mapsto y - t \hat g(x)$ has a fixed point, which lies in $B$ because $\hat g = 0$ off
    $B$.  Its derivative $I + tA(x)$ has positive determinant ($\|tA(x)\| < 1$, so
    $s \mapsto \det(I + stA(x))$ does not vanish on $[0, 1]$), and the change of variables
    formula gives $\int_B \det(I + tA) = \operatorname{vol}(B)$.  For each $x$,
    $t \mapsto \det(I + tA(x))$ is a polynomial of degree at most $n = \dim$, so Lagrange
    interpolation at $n + 1$ such nodes $t_j$ writes $\det(I + A(x))$ as
    $\sum_j \ell_j(1) \det(I + t_j A(x))$; integrating, $\int_B \det Dr =
    \operatorname{vol}(B) \sum_j \ell_j(1) = \operatorname{vol}(B) > 0$.  But on the open
    ball $\|r\|^2 = 1$, so $\langle r(x), Dr(x) v\rangle = 0$ for all $v$; as $r(x) \ne 0$,
    $Dr(x)$ is not onto and $\det Dr(x) = 0$.  The sphere is a null set, so
    $\int_B \det Dr = 0$, a contradiction. -/)]
theorem exists_ne_of_mapsTo_closedBall_sphere {r : F → F}
    (hr : ∀ x ∈ closedBall (0 : F) 1, ContDiffAt ℝ 1 r x)
    (hmaps : MapsTo r (closedBall 0 1) (sphere 0 1)) :
    ∃ x ∈ sphere (0 : F) 1, r x ≠ x := by
  classical
  borelize F
  by_contra! hfix
  have : Nontrivial F := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    simpa [Subsingleton.elim (r 0) 0] using hmaps (mem_closedBall_self zero_le_one)
  set B := closedBall (0 : F) 1 with hB
  set n := Module.finrank ℝ F
  -- `A x = Dr(x) - 1`, the derivative of `g = r - id`
  set A : F → F →L[ℝ] F := fun x => fderiv ℝ r x - 1 with hA
  have hrd : ∀ x ∈ B, HasFDerivAt r (fderiv ℝ r x) x := fun x hx =>
    ((hr x hx).differentiableAt one_ne_zero).hasFDerivAt
  have hAc : ContinuousOn A B := fun x hx =>
    (((hr x hx).fderiv_right (m := 0) le_rfl).continuousAt.sub
      continuousAt_const).continuousWithinAt
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, ∀ x ∈ B, ‖A x‖₊ ≤ K := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : F) 1).exists_bound_of_continuousOn hAc
    exact ⟨C.toNNReal, fun x hx => (hC x hx).trans (Real.le_coe_toNNReal C)⟩
  -- `g = r - id` is `K`-Lipschitz on the ball, and so is its extension by zero
  have hg : LipschitzOnWith K (fun x => r x - x) B :=
    (convex_closedBall 0 1).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun x hx => ((hrd x hx).sub (hasFDerivAt_id x)).hasFDerivWithinAt) hK
  have hĝ : LipschitzWith K (B.indicator fun x => r x - x) := by
    -- a segment from a point of `B` to a point off `B` crosses the sphere, where `g = 0`
    have hcross : ∀ x ∈ B, ∀ y ∉ B,
        ‖B.indicator (fun x => r x - x) x - B.indicator (fun x => r x - x) y‖ ≤ K * ‖x - y‖ := by
      intro x hx y hy
      have hc : ContinuousOn (fun s : ℝ => ‖x + s • (y - x)‖) (Icc 0 1) := by fun_prop
      obtain ⟨s, hs, hzs⟩ := intermediate_value_Icc zero_le_one hc
        ⟨by simpa using mem_closedBall_zero_iff.1 hx,
          by simpa using (not_le.1 (mt mem_closedBall_zero_iff.2 hy)).le⟩
      set z := x + s • (y - x)
      have hz : z ∈ sphere (0 : F) 1 := by simpa using hzs
      have hzB : z ∈ B := sphere_subset_closedBall hz
      rw [indicator_of_mem hx, indicator_of_notMem hy, sub_zero]
      calc ‖r x - x‖ = ‖(r x - x) - (r z - z)‖ := by rw [hfix z hz, sub_self, sub_zero]
        _ ≤ K * ‖x - z‖ := by
            simpa [dist_eq_norm] using hg.dist_le_mul x hx z hzB
        _ ≤ K * ‖x - y‖ := by
            gcongr
            rw [show x - z = s • (x - y) by simp only [z]; module, norm_smul,
              Real.norm_of_nonneg hs.1]
            exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm]
    by_cases hx : x ∈ B <;> by_cases hy : y ∈ B
    · simpa [indicator_of_mem hx, indicator_of_mem hy, dist_eq_norm] using hg.dist_le_mul x hx y hy
    · exact hcross x hx y hy
    · rw [norm_sub_rev, norm_sub_rev x]; exact hcross y hy x hx
    · simp only [indicator_of_notMem hx, indicator_of_notMem hy, sub_zero, norm_zero]
      positivity
  -- for small `t`, `x ↦ x + t (r x - x)` maps the ball injectively onto itself
  have hkey : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t * K < 1 →
      ∫ x in B, (1 + t • A x).det = volume.real B := by
    intro t ht ht1 htK
    set ρ : F → F := fun x => x + t • (r x - x)
    have hρd : ∀ x ∈ B, HasFDerivAt ρ (1 + t • A x) x := fun x hx =>
      (hasFDerivAt_id x).add (((hrd x hx).sub (hasFDerivAt_id x)).const_smul t)
    have hinj : InjOn ρ B := by
      intro x hx y hy hxy
      have h : x - y = t • ((r y - y) - (r x - x)) := by
        linear_combination (norm := module) hxy
      have hle : ‖x - y‖ ≤ t * K * ‖x - y‖ :=
        calc ‖x - y‖ = t * ‖(r x - x) - (r y - y)‖ := by
              rw [h, norm_smul, Real.norm_of_nonneg ht, norm_sub_rev]
          _ ≤ t * (K * ‖x - y‖) := by
              gcongr
              simpa [dist_eq_norm] using hg.dist_le_mul x hx y hy
          _ = t * K * ‖x - y‖ := by ring
      have : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
      exact sub_eq_zero.1 (norm_eq_zero.1 this)
    have himage : ρ '' B = B := by
      refine Subset.antisymm ?_ fun y hy => ?_
      · rintro _ ⟨x, hx, rfl⟩
        have : ρ x = (1 - t) • x + t • r x := by simp only [ρ]; module
        rw [this]
        exact convex_closedBall 0 1 hx (sphere_subset_closedBall (hmaps hx)) (by linarith) ht
          (by ring)
      · -- solve `x + t (r x - x) = y` by a contraction on `F`
        set Φ : F → F := fun x => y - t • B.indicator (fun x => r x - x) x
        have hΦ : ContractingWith (t.toNNReal * K) Φ := by
          refine ⟨?_, LipschitzWith.of_dist_le_mul fun x x' => ?_⟩
          · rw [← NNReal.coe_lt_coe]; simpa [Real.coe_toNNReal _ ht] using htK
          · rw [dist_eq_norm, dist_eq_norm]
            simp only [Φ]
            rw [sub_sub_sub_cancel_left, ← smul_sub, norm_smul, Real.norm_of_nonneg ht,
              NNReal.coe_mul, Real.coe_toNNReal _ ht, mul_assoc, norm_sub_rev]
            gcongr
            simpa [dist_eq_norm] using hĝ.dist_le_mul x x'
        set x := ContractingWith.fixedPoint Φ hΦ
        have hx : x = y - t • B.indicator (fun x => r x - x) x := hΦ.fixedPoint_isFixedPt.symm
        by_cases hxB : x ∈ B
        · rw [indicator_of_mem hxB] at hx
          exact ⟨x, hxB, by simp only [ρ]; linear_combination (norm := module) hx⟩
        · rw [indicator_of_notMem hxB, smul_zero, sub_zero] at hx
          exact absurd (hx ▸ hy) hxB
    -- `‖t A x‖ < 1`, so `det (1 + t A x) > 0`
    have hdet : ∀ x ∈ B, 0 < (1 + t • A x).det := by
      intro x hx
      have hne : ∀ s ∈ Icc (0 : ℝ) 1, (1 + (s * t) • A x).det ≠ 0 := fun s hs => by
        have hsmall : ‖-((s * t) • A x)‖ < 1 := by
          rw [norm_neg, norm_smul, Real.norm_of_nonneg (mul_nonneg hs.1 ht)]
          calc s * t * ‖A x‖ ≤ 1 * t * K := by
                gcongr
                · exact hs.2
                · exact hK x hx
            _ < 1 := by simpa using htK
        have hu : IsUnit (1 + (s * t) • A x) := by
          simpa [sub_eq_add_neg] using (Units.oneSub _ hsmall).isUnit
        exact (LinearMap.isUnit_det _ (hu.map ContinuousLinearMap.toLinearMapRingHom)).ne_zero
      by_contra! hle
      have hc : ContinuousOn (fun s : ℝ => (1 + (s * t) • A x).det) (Icc 0 1) :=
        (ContinuousLinearMap.continuous_det.comp
          (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)))
          |>.continuousOn
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' zero_le_one hc
        ⟨by simpa using hle, by simp [ContinuousLinearMap.det]⟩
      exact hne s hs hs0
    have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_closedBall
      (fun x hx => (hρd x hx).hasFDerivWithinAt) hinj (fun _ => (1 : ℝ))
    rw [himage, setIntegral_const, smul_eq_mul, mul_one] at hcov
    rw [hcov]
    refine setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
    simp only [smul_eq_mul, mul_one]
    exact (abs_of_pos (hdet x hx)).symm
  -- `t ↦ det (1 + t A)` is a polynomial of degree at most `n`
  have hpoly : ∀ x, ∃ P : ℝ[X], P.natDegree ≤ n ∧ ∀ t : ℝ, P.eval t = (1 + t • A x).det := by
    intro x
    set b := Module.finBasis ℝ F
    set M := LinearMap.toMatrix b b (A x : F →ₗ[ℝ] F)
    refine ⟨((X : ℝ[X]) • M.map C + (1 : Matrix _ _ ℝ).map C).det, ?_, fun t => ?_⟩
    · simpa using Polynomial.natDegree_det_X_add_C_le M 1
    · rw [← Polynomial.coe_evalRingHom, RingHom.map_det, ContinuousLinearMap.det,
        ← LinearMap.det_toMatrix b]
      congr 1
      ext i j
      simp [M, Matrix.one_apply, LinearMap.toMatrix_one]
      split_ifs <;> simp <;> ring
  -- Lagrange interpolation at `n + 1` small nodes: `∫ det (1 + A) = vol B`
  have hone : ∫ x in B, (1 + A x).det = volume.real B := by
    -- nodes `v j = j c` for `j ≤ n`, all in `[0, 1)` with `v j * K < 1`
    set c : ℝ := 1 / ((n + 1) * (K + 1))
    have hc : 0 < c := by positivity
    have hcK : c * ((n + 1) * (K + 1)) = 1 := by
      simp only [c]; field_simp
    clear_value c
    set s := Finset.range (n + 1)
    set v : ℕ → ℝ := fun j => j * c
    have hv : InjOn v s := fun i _ j _ hij => by simpa [v, hc.ne'] using hij
    have hvs : ∀ j ∈ s, 0 ≤ v j ∧ v j ≤ 1 ∧ v j * K < 1 := by
      intro j hj
      -- `(j + 1) c (K + 1) ≤ (n + 1) c (K + 1) = 1`
      have hj : ((j : ℝ) + 1) * c * (K + 1) ≤ 1 := by
        calc ((j : ℝ) + 1) * c * (K + 1) ≤ (n + 1) * c * (K + 1) := by
              gcongr
              exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          _ = 1 := by linear_combination hcK
      have hjc : 0 ≤ (j : ℝ) * c := by positivity
      have hcK0 : 0 ≤ c * K := by positivity
      refine ⟨hjc, ?_, ?_⟩ <;> nlinarith
    have hinterp : ∀ x, (1 + A x).det =
        ∑ j ∈ s, (1 + v j • A x).det * (Lagrange.basis s v j).eval 1 := by
      intro x
      obtain ⟨P, hPn, hP⟩ := hpoly x
      have hdeg : P.degree < s.card := by
        rw [Finset.card_range]
        exact (degree_le_of_natDegree_le hPn).trans_lt (by exact_mod_cast Nat.lt_succ_self n)
      have := congr_arg (Polynomial.eval 1) (Lagrange.eq_interpolate hv hdeg)
      rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at this
      simpa [hP] using this
    have hint : ∀ j ∈ s, IntegrableOn (fun x => (1 + v j • A x).det) B := by
      intro j _
      have hcont : ContinuousOn (fun x => 1 + v j • A x) B :=
        continuousOn_const.add (hAc.const_smul (v j))
      exact (ContinuousLinearMap.continuous_det.comp_continuousOn hcont).integrableOn_compact
        (isCompact_closedBall 0 1)
    calc ∫ x in B, (1 + A x).det
        = ∑ j ∈ s, (∫ x in B, (1 + v j • A x).det) * (Lagrange.basis s v j).eval 1 := by
          simp_rw [hinterp]
          rw [integral_finsetSum _ fun j hj => (hint j hj).mul_const _]
          simp_rw [integral_mul_const]
      _ = ∑ j ∈ s, volume.real B * (Lagrange.basis s v j).eval 1 :=
          Finset.sum_congr rfl fun j hj => by
            rw [hkey (v j) (hvs j hj).1 (hvs j hj).2.1 (hvs j hj).2.2]
      _ = volume.real B := by
          rw [← Finset.mul_sum, ← Polynomial.eval_finsetSum, Lagrange.sum_basis hv ⟨0, by simp [s]⟩,
            eval_one, mul_one]
  -- but `r` maps the open ball into the sphere, so `det Dr = 0` there
  have hzero : ∫ x in B, (1 + A x).det = 0 := by
    have hball : ∀ x ∈ ball (0 : F) 1, (1 + A x).det = 0 := by
      intro x hx
      have hxB : x ∈ B := ball_subset_closedBall hx
      rw [show 1 + A x = fderiv ℝ r x by simp [A]]
      by_contra hdet
      -- `‖r‖² = 1` near `x`, so `⟪r x, Dr(x) v⟫ = 0` for every `v`
      have hconst : (fun y => ‖r y‖ ^ 2) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [isOpen_ball.mem_nhds hx] with y hy
        rw [mem_sphere_zero_iff_norm.1 (hmaps (ball_subset_closedBall hy)), one_pow]
      have hD := (hrd x hxB).norm_sq.unique
        ((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq hconst)
      -- `Dr(x)` is onto, so some `v` has `Dr(x) v = r x`, and `‖r x‖² = 0`
      have hbij := Module.End.isUnit_iff _ |>.1
        ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet))
      obtain ⟨v, hv⟩ := hbij.2 (r x)
      have h0 := congr_arg (fun L => L v) hD
      have hrx := mem_sphere_zero_iff_norm.1 (hmaps hxB)
      simp only [FunLike.coe_smul, ContinuousLinearMap.coe_comp, Pi.smul_apply,
        comp_apply, zero_apply] at h0
      rw [show (fderiv ℝ r x) v = r x from hv, innerSL_apply_apply, real_inner_self_eq_norm_sq,
        hrx] at h0
      norm_num at h0
    have hnull : ∀ᵐ x ∂volume, x ∉ sphere (0 : F) 1 :=
      measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume 0 1)
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hnull] with x hx hxB
    exact hball x (by rw [← closedBall_sdiff_sphere]; exact ⟨hxB, hx⟩)
  have hpos : 0 < volume.real B :=
    ENNReal.toReal_pos (measure_closedBall_pos volume 0 one_pos).ne'
      measure_closedBall_lt_top.ne
  linarith

section Brouwer

open scoped Manifold ContDiff InnerProductSpace ConvexAnalysis

/-- **Brouwer's fixed-point theorem for the ball.**  A continuous self-map of the closed unit
ball of a finite-dimensional real inner product space has a fixed point. -/
private theorem exists_isFixedPt_of_mapsTo_closedBall {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {T : F → F}
    (hT : ContinuousOn T (closedBall 0 1))
    (hTB : MapsTo T (closedBall 0 1) (closedBall 0 1)) :
    ∃ x ∈ closedBall (0 : F) 1, IsFixedPt T x := by
  by_contra! hno
  set B := closedBall (0 : F) 1 with hB
  -- `δ = min_B ‖T x - x‖ > 0`
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_closedBall (0 : F) 1).exists_isMinOn
    (nonempty_closedBall.2 zero_le_one) (hT.sub continuousOn_id).norm
  set δ := ‖T x₀ - x₀‖
  have hδ : 0 < δ := norm_pos_iff.2 (sub_ne_zero.2 (hno x₀ hx₀))
  -- extend `T` continuously to `F` through the radial retraction onto `B`
  set ρ : F → F := fun x => (max 1 ‖x‖)⁻¹ • x
  have hρB : ∀ x, ρ x ∈ B := fun x => by
    rw [hB, mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg
      (zero_le_one.trans (le_max_left _ _)), inv_mul_le_iff₀ (one_pos.trans_le (le_max_left _ _)),
      mul_one]
    exact le_max_right _ _
  have hρ : ∀ x ∈ B, ρ x = x := fun x hx => by
    simp [ρ, max_eq_left (mem_closedBall_zero_iff.1 hx)]
  have hρc : Continuous ρ :=
    ((continuous_const.max continuous_norm).inv₀ fun x =>
      (one_pos.trans_le (le_max_left _ _)).ne').smul continuous_id
  have hTρ : Continuous (T ∘ ρ) := hT.comp_continuous hρc hρB
  -- a `C¹` map `g` within `δ / 2` of `T` on `B`
  obtain ⟨g, hg⟩ : ∃ g : C^1⟮𝓘(ℝ, F), F; 𝓘(ℝ, F), F⟯, ∀ x, g x ∈ ball (T (ρ x)) (δ / 2) :=
    exists_contMDiffMap_forall_mem_convex_of_local_const 𝓘(ℝ, F) (fun _ => convex_ball _ _)
      fun x => ⟨T (ρ x), (hTρ.continuousAt.eventually_mem (ball_mem_nhds _ (half_pos hδ))).mono
        fun y hy => mem_ball_comm.1 hy⟩
  -- `q = g / (1 + δ / 2)` maps `B` into `B` without fixed points
  set q : F → F := fun x => (1 + δ / 2)⁻¹ • g x
  have hq : ContDiff ℝ 1 q := (contMDiff_iff_contDiff.1 g.contMDiff).const_smul _
  have hqB : ∀ x ∈ B, ‖q x‖ ≤ 1 ∧ q x ≠ x := by
    intro x hx
    have hgx : ‖T x - g x‖ < δ / 2 := by
      simpa [hρ x hx, dist_eq_norm, norm_sub_rev] using hg x
    have hg1 : ‖g x‖ ≤ 1 + δ / 2 := by
      have := norm_le_norm_add_norm_sub' (g x) (T x)
      rw [norm_sub_rev] at this
      linarith [mem_closedBall_zero_iff.1 (hTB hx)]
    have hc : 0 ≤ 1 - (1 + δ / 2)⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ (by linarith))
    refine ⟨?_, fun hqx => ?_⟩
    · simp only [q]
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity),
        mul_one]
      exact hg1
    · -- `δ ≤ ‖T x - x‖ = ‖T x - q x‖ ≤ ‖T x - g x‖ + ‖g x - q x‖ < δ / 2 + δ / 2`
      have hgq : ‖g x - q x‖ ≤ δ / 2 := by
        rw [show g x - q x = (1 - (1 + δ / 2)⁻¹) • g x by simp only [q]; module, norm_smul,
          Real.norm_of_nonneg hc]
        calc (1 - (1 + δ / 2)⁻¹) * ‖g x‖ ≤ (1 - (1 + δ / 2)⁻¹) * (1 + δ / 2) := by gcongr
          _ = δ / 2 := by field_simp; ring
      have hδx : δ ≤ ‖T x - q x‖ := by rw [hqx]; exact hmin hx
      linarith [norm_sub_le_norm_sub_add_norm_sub (T x) (g x) (q x)]
  -- the retraction `r x = x + s(x) (x - q x)`, the point where the ray from `q x` through `x`
  -- leaves the ball
  set u : F → F := fun x => x - q x
  set a : F → ℝ := fun x => ⟪x, u x⟫_ℝ
  set b : F → ℝ := fun x => ‖u x‖ ^ 2
  set D : F → ℝ := fun x => a x ^ 2 + b x * (1 - ‖x‖ ^ 2)
  set r : F → F := fun x => x + ((√(D x) - a x) / b x) • u x
  have hb : ∀ x ∈ B, 0 < b x := fun x hx =>
    pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (hqB x hx).2.symm)) 2
  have ha : ∀ x ∈ sphere (0 : F) 1, 0 < a x := by
    intro x hx
    have hx1 := mem_sphere_zero_iff_norm.1 hx
    obtain ⟨hq1, hqx⟩ := hqB x (sphere_subset_closedBall hx)
    simp only [a, u, inner_sub_right, real_inner_self_eq_norm_sq, hx1, one_pow, sub_pos]
    by_contra! hge
    have hle : ⟪x, q x⟫_ℝ ≤ ‖q x‖ := by simpa [hx1] using real_inner_le_norm x (q x)
    have hqn : ‖q x‖ = 1 := le_antisymm hq1 (hge.trans hle)
    exact hqx ((inner_eq_one_iff_of_norm_eq_one hx1 hqn).1 (le_antisymm (hle.trans hq1) hge)).symm
  have hD : ∀ x ∈ B, 0 < D x := by
    intro x hx
    rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with hlt | heq
    · have h1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      have := mul_pos (hb x hx) h1
      simp only [D]
      nlinarith [sq_nonneg (a x)]
    · have := ha x (mem_sphere_zero_iff_norm.2 heq)
      simp only [D, heq, one_pow, sub_self, mul_zero, add_zero]
      positivity
  have hr : ∀ x ∈ B, ContDiffAt ℝ 1 r x := by
    intro x hx
    have hu : ContDiff ℝ 1 u := contDiff_id.sub hq
    have ha' : ContDiff ℝ 1 a := contDiff_id.inner ℝ hu
    have hb' : ContDiff ℝ 1 b := hu.norm_sq ℝ
    have hD' : ContDiff ℝ 1 D :=
      (ha'.pow 2).add (hb'.mul (contDiff_const.sub (contDiff_id.norm_sq ℝ)))
    exact contDiffAt_id.add ((((hD'.contDiffAt.sqrt (hD x hx).ne').sub ha'.contDiffAt).div
      hb'.contDiffAt (hb x hx).ne').smul hu.contDiffAt)
  have hmaps : MapsTo r B (sphere 0 1) := by
    intro x hx
    rw [mem_sphere_zero_iff_norm]
    have hS : √(D x) ^ 2 = D x := Real.sq_sqrt (hD x hx).le
    have hsb : (√(D x) - a x) / b x * b x = √(D x) - a x := div_mul_cancel₀ _ (hb x hx).ne'
    have hn : ‖r x‖ ^ 2 = ‖x‖ ^ 2 + 2 * ((√(D x) - a x) / b x * a x)
        + ((√(D x) - a x) / b x) ^ 2 * b x := by
      simp only [r, a, b]
      rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have key : (‖r x‖ ^ 2 - 1) * b x = 0 := by
      rw [hn]
      simp only [D] at hS
      linear_combination (a x + (√(D x) - a x) / b x * b x + √(D x)) * hsb + hS
    have h1 : ‖r x‖ ^ 2 = 1 := by
      have := (mul_eq_zero.1 key).resolve_right (hb x hx).ne'
      linarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  obtain ⟨x, hx, hrx⟩ := exists_ne_of_mapsTo_closedBall_sphere hr hmaps
  refine hrx ?_
  have hDx : D x = a x ^ 2 := by simp [D, mem_sphere_zero_iff_norm.1 hx]
  simp [r, hDx, Real.sqrt_sq (ha x hx).le]

/-- **Brouwer's fixed-point theorem.**  A continuous self-map of a nonempty compact convex subset
of a finite-dimensional real normed space has a fixed point.

The proof transfers to Euclidean space, retracts a ball containing `S` onto `S` by the nearest
point projection, and applies the ball case `exists_isFixedPt_of_mapsTo_closedBall`. -/
@[blueprint "thm:brouwer"
  (title := "Brouwer fixed-point theorem")
  (statement := /-- Let $S$ be a nonempty, compact, convex subset of a finite-dimensional real
    normed space and $T$ a map, continuous on $S$, with $T(S) \subseteq S$.  Then $T$ has a fixed
    point in $S$. -/)
  (proof := /-- A linear homeomorphism onto a Euclidean space preserves convexity, compactness,
    continuity and fixed points, so let the space be Euclidean.  Choose $R > 0$ with
    $S \subseteq \bar B(0, R)$ and let $P$ be the nearest-point projection onto $S$, which is
    $1$-Lipschitz, maps into $S$ and fixes $S$.  The map $y \mapsto R^{-1} T(P(R y))$ is
    continuous and maps the closed unit ball into itself, so it has a fixed point $y$ by the ball
    case below.  Then $x = R y = T(P(x)) \in S$, so $P(x) = x$ and $T(x) = x$.

    The ball case.  Suppose $T$ maps the closed unit ball $B$ into itself with no fixed point, and
    let $\delta = \min_B \|T(x) - x\| > 0$.  A smooth partition of unity gives a $C^1$ map $q$
    with $q(B) \subseteq B$ and $q(x) \ne x$ on $B$ ($q = g / (1 + \delta/2)$ with
    $\|g - T\| < \delta/2$ on $B$).  Following the ray from $q(x)$ through $x$ to the sphere,
    $r(x) = x + s(x)(x - q(x))$ with $s(x) \ge 0$ the root of $\|r(x)\| = 1$ (an explicit square
    root, positive on $B$ by the equality case of Cauchy--Schwarz), is $C^1$ near $B$, maps $B$
    into the sphere and fixes the sphere, which \cref{thm:no-retraction} rules out. -/)]
theorem brouwer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} {T : E → E}
    (hne : S.Nonempty)
    (hconv : Convex ℝ S)
    (hcpt : IsCompact S)
    (hT : ContinuousOn T S)
    (hTS : MapsTo T S S) :
    ∃ x ∈ S, IsFixedPt T x := by
  -- transfer to `G = ℝⁿ` through the linear homeomorphism `e`
  let G := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E ≃L[ℝ] G := toEuclidean
  set S' := e '' S
  set T' : G → G := e ∘ T ∘ e.symm
  have hne' : S'.Nonempty := hne.image e
  have hconv' : Convex ℝ S' := hconv.linear_image (e : E →ₗ[ℝ] G)
  have hcpt' : IsCompact S' := hcpt.image e.continuous
  have hS'S : MapsTo e.symm S' S := by rintro _ ⟨x, hx, rfl⟩; simpa using hx
  have hT' : ContinuousOn T' S' :=
    e.continuous.comp_continuousOn (hT.comp e.symm.continuous.continuousOn hS'S)
  have hTS' : MapsTo T' S' S' := fun y hy => mem_image_of_mem e (hTS (hS'S hy))
  -- `S' ⊆ closedBall 0 R` and the projection `P` onto `S'`
  obtain ⟨R₀, hR₀⟩ := hcpt'.isBounded.subset_closedBall 0
  set R := max R₀ 1
  have hR : 0 < R := one_pos.trans_le (le_max_right _ _)
  have hSR : S' ⊆ closedBall 0 R := hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  set P := proj[S']
  have hP : LipschitzWith 1 P :=
    lipschitzWith_prox (isClosedConvexProper_convexIndicator hne' hconv' hcpt'.isClosed) one_pos
  have hPS : ∀ y, P y ∈ S' := fun y =>
    ((eq_prox_convexIndicator_iff_isMinOn hne' hconv' hcpt'.isClosed one_pos).1 rfl).1
  have hPid : ∀ y ∈ S', P y = y := fun y hy =>
    ((eq_prox_convexIndicator_iff_isMinOn hne' hconv' hcpt'.isClosed one_pos).2
      ⟨hy, fun z _ => by simp⟩).symm
  -- `y ↦ R⁻¹ T'(P(R y))` maps the unit ball into itself
  obtain ⟨y, -, hy⟩ := exists_isFixedPt_of_mapsTo_closedBall
    (T := fun y => R⁻¹ • T' (P (R • y)))
    ((hT'.comp_continuous (hP.continuous.comp (continuous_const_smul R)) fun y => hPS _)
      |>.const_smul R⁻¹ |>.continuousOn)
    (fun y _ => by
      simpa [norm_smul, abs_of_pos hR, inv_mul_le_iff₀ hR] using hSR (hTS' (hPS (R • y))))
  -- `x = R y` is a fixed point of `T'` in `S'`, hence `e⁻¹ x` one of `T` in `S`
  have hx : T' (P (R • y)) = R • y := (inv_smul_eq_iff₀ hR.ne').1 hy
  have hxS : R • y ∈ S' := hx ▸ hTS' (hPS _)
  rw [hPid _ hxS] at hx
  refine ⟨e.symm (R • y), hS'S hxS, ?_⟩
  apply e.injective
  simpa [T'] using hx

end Brouwer
