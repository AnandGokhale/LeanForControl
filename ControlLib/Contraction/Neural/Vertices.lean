/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import ControlLib.Contraction.Neural.Defs
public import ControlLib.Contraction.Lure.Multipliers
public import ControlLib.Contraction.Gradient.ProximalGradient
public import ControlLib.MatrixAlgebra.Spectrum
import Mathlib.Data.EReal.BigOperators
import ControlLib.MatrixAlgebra.PerronFrobenius
import ControlLib.LinearSystems.Stability.Continuous.HurwitzLogNorm
import ControlLib.Contraction.Norms.Lp

/-!
# Recurrent neural networks: exact vertex criteria

The worst one-sided Lipschitz constant of the Hopfield and firing-rate models over the class of
`(d_min, d_max)` slope-restricted activation functions is the largest log norm of the vertex
matrices; in discrete time the worst Lipschitz constant is the largest induced norm.  In
monotonic norms the discrete-time worst case is `max {|d_min|, |d_max|} ‖A‖`.  Firing-rate
networks with symmetric synaptic matrices are proximal gradient dynamics.
-/

@[expose] public section

open Matrix Set
open scoped NNReal ENNReal

namespace Neural

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Vertex matrices and increments -/

omit [Fintype ι] [DecidableEq ι] in
/-- **A convex function on a box is largest at a vertex**: a convex `g` on `ℝⁿ` has a vertex `d₀`
of `{d_min, d_max}ⁿ` at which it dominates its values on the box `[d_min, d_max]ⁿ`. -/
@[blueprint "lem:neural-exists-vertex-forall-le-of-convexOn"
  (title := "A convex function on a box is largest at a vertex")
  (latexEnv := "lemma")
  (statement := /-- Let $g : \mathbb{R}^n \to \mathbb{R}$ be convex and
    $d_{\min}, d_{\max} \in \mathbb{R}$.
    Then there is $d_0 \in \{d_{\min}, d_{\max}\}^n$ with $g(d) \le g(d_0)$ for every
    $d \in [d_{\min}, d_{\max}]^n$. -/)
  (proof := /-- The vertex set is finite and nonempty, so $g$ attains its maximum over it at some
    $d_0$.  The box is the convex hull of the vertex set, and a convex function on the convex
    hull of a set is at most its value at some point of the set. -/)]
theorem exists_vertex_forall_le_of_convexOn [Finite ι] {dmin dmax : ℝ} {g : (ι → ℝ) → ℝ}
    (hg : ConvexOn ℝ univ g) :
    ∃ d₀ : ι → ℝ, (∀ i, d₀ i = dmin ∨ d₀ i = dmax) ∧
      ∀ d : ι → ℝ, (∀ i, d i ∈ Icc dmin dmax) → g d ≤ g d₀ := by
  set V : Set (ι → ℝ) := univ.pi fun _ => {dmin, dmax}
  have hVfin : V.Finite := Set.Finite.pi fun _ => Set.toFinite _
  obtain ⟨d₀, hd₀V, hd₀⟩ := V.exists_max_image g hVfin ⟨fun _ => dmin, fun _ _ => Or.inl rfl⟩
  refine ⟨d₀, fun i => hd₀V i (mem_univ i), fun d hd => ?_⟩
  have hmem : d ∈ convexHull ℝ V := by
    rw [convexHull_pi]
    intro i _
    rw [convexHull_pair, segment_eq_Icc ((hd i).1.trans (hd i).2)]
    exact hd i
  obtain ⟨d', hd'V, hle⟩ := hg.exists_ge_of_mem_convexHull (subset_univ V) hmem
  exact hle.trans (hd₀ d' hd'V)

/-- The log norm of the Hopfield vertex matrix `-C + A[d]` is convex in `d`. -/
@[blueprint "lem:neural-convexOn-logNorm-hopfieldVertex"
  (title := "Convexity of the log norm of the Hopfield vertex matrix")
  (latexEnv := "lemma")
  (statement := /-- For every norm on $\mathbb{R}^n$, the map
    $d \mapsto \mu\bigl(J_{\mathrm{HNN}}(d)\bigr)$
    (\cref{ctds:eq:neural-vertex-matrices:Hopfield}) is convex on $\mathbb{R}^n$. -/)
  (proof := /-- $J_{\mathrm{HNN}}$ is affine in $d$, and the log norm is subadditive and positively
    homogeneous, hence convex. -/)]
theorem convexOn_logNorm_hopfieldVertex (N : VectorNorm ℝ (ι → ℝ)) (c : ι → ℝ)
    (A : Matrix ι ι ℝ) :
    ConvexOn ℝ univ fun d => N.logNorm (hopfieldVertex c A d) := by
  refine ⟨convex_univ, fun d₁ _ d₂ _ a b ha hb hab => ?_⟩
  have hd : diagonal (a • d₁ + b • d₂) = a • diagonal d₁ + b • diagonal d₂ := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal, h]
  have e : hopfieldVertex c A (a • d₁ + b • d₂) =
      a • hopfieldVertex c A d₁ + b • hopfieldVertex c A d₂ := by
    obtain rfl : b = 1 - a := by linarith
    rw [hopfieldVertex, hopfieldVertex, hopfieldVertex, hd, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_smul]
    module
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  simp only [smul_eq_mul, VectorNorm.logNorm, e, map_add, map_smul]
  exact _root_.convexOn_logNorm.2 (mem_univ _) (mem_univ _) ha hb hab

/-- The log norm of the firing-rate vertex matrix `-C + [d]A` is convex in `d`. -/
@[blueprint "lem:neural-convexOn-logNorm-firingRateVertex"
  (title := "Convexity of the log norm of the firing-rate vertex matrix")
  (latexEnv := "lemma")
  (statement := /-- For every norm on $\mathbb{R}^n$, the map
    $d \mapsto \mu\bigl(J_{\mathrm{FR}}(d)\bigr)$
    (\cref{ctds:eq:neural-vertex-matrices:firing-rate}) is convex on $\mathbb{R}^n$. -/)
  (proof := /-- $J_{\mathrm{FR}}$ is affine in $d$, and the log norm is subadditive and positively
    homogeneous, hence convex. -/)]
theorem convexOn_logNorm_firingRateVertex (N : VectorNorm ℝ (ι → ℝ)) (c : ι → ℝ)
    (A : Matrix ι ι ℝ) :
    ConvexOn ℝ univ fun d => N.logNorm (firingRateVertex c A d) := by
  refine ⟨convex_univ, fun d₁ _ d₂ _ a b ha hb hab => ?_⟩
  have hd : diagonal (a • d₁ + b • d₂) = a • diagonal d₁ + b • diagonal d₂ := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal, h]
  have e : firingRateVertex c A (a • d₁ + b • d₂) =
      a • firingRateVertex c A d₁ + b • firingRateVertex c A d₂ := by
    obtain rfl : b = 1 - a := by linarith
    rw [firingRateVertex, firingRateVertex, firingRateVertex, hd, Matrix.add_mul,
      Matrix.smul_mul, Matrix.smul_mul]
    module
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  simp only [smul_eq_mul, VectorNorm.logNorm, e, map_add, map_smul]
  exact _root_.convexOn_logNorm.2 (mem_univ _) (mem_univ _) ha hb hab

/-- The induced norm `‖A[d]‖` is convex in `d`. -/
@[blueprint "lem:neural-convexOn-opNorm-mul-diagonal"
  (title := "Convexity of the induced norm of a matrix times a diagonal matrix")
  (latexEnv := "lemma")
  (statement := /-- For every norm on $\mathbb{R}^n$ and $A \in \mathbb{R}^{n \times n}$, the map
    $d \mapsto \|A [d]\|$ is convex on $\mathbb{R}^n$. -/)
  (proof := /-- $d \mapsto A [d]$ is linear and the induced norm is a norm. -/)]
theorem convexOn_opNorm_mul_diagonal (N : VectorNorm ℝ (ι → ℝ)) (A : Matrix ι ι ℝ) :
    ConvexOn ℝ univ fun d => N.opNorm (A * Matrix.diagonal d) := by
  refine ⟨convex_univ, fun d₁ _ d₂ _ a b ha hb _ => ?_⟩
  have hd : diagonal (a • d₁ + b • d₂) = a • diagonal d₁ + b • diagonal d₂ := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal, h]
  simp only [smul_eq_mul, hd, Matrix.mul_add, Matrix.mul_smul]
  refine (N.opNorm_add_le _ _).trans_eq ?_
  rw [N.opNorm_smul, N.opNorm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-- The induced norm `‖[d]A‖` is convex in `d`. -/
@[blueprint "lem:neural-convexOn-opNorm-diagonal-mul"
  (title := "Convexity of the induced norm of a diagonal matrix times a matrix")
  (latexEnv := "lemma")
  (statement := /-- For every norm on $\mathbb{R}^n$ and $A \in \mathbb{R}^{n \times n}$, the map
    $d \mapsto \|[d] A\|$ is convex on $\mathbb{R}^n$. -/)
  (proof := /-- $d \mapsto [d] A$ is linear and the induced norm is a norm. -/)]
theorem convexOn_opNorm_diagonal_mul (N : VectorNorm ℝ (ι → ℝ)) (A : Matrix ι ι ℝ) :
    ConvexOn ℝ univ fun d => N.opNorm (Matrix.diagonal d * A) := by
  refine ⟨convex_univ, fun d₁ _ d₂ _ a b ha hb _ => ?_⟩
  have hd : diagonal (a • d₁ + b • d₂) = a • diagonal d₁ + b • diagonal d₂ := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal, h]
  simp only [smul_eq_mul, hd, Matrix.add_mul, Matrix.smul_mul]
  refine (N.opNorm_add_le _ _).trans_eq ?_
  rw [N.opNorm_smul, N.opNorm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-- **Increments of the Hopfield field**: if `φᵢ(xᵢ) - φᵢ(yᵢ) = dᵢ (xᵢ - yᵢ)` for every `i`,
then `f_HNN(x) - f_HNN(y) = J_HNN(d) (x - y)`. -/
@[blueprint "lem:neural-hopfieldField-sub"
  (title := "Increments of the Hopfield field")
  (latexEnv := "lemma")
  (statement := /-- If $\varphi_i(x_i) - \varphi_i(y_i) = d_i (x_i - y_i)$ for every $i$, then
    the Hopfield
    field (\cref{ctds:eq:Hopfield}) satisfies
    $f_{\mathrm{HNN}}(x) - f_{\mathrm{HNN}}(y) = J_{\mathrm{HNN}}(d) (x - y)$
    (\cref{ctds:eq:neural-vertex-matrices:Hopfield}). -/)
  (proof := /-- $\Phi(x) - \Phi(y) = [d](x - y)$; expand. -/)]
theorem hopfieldField_sub {c : ι → ℝ} {A : Matrix ι ι ℝ} {φ : ι → ℝ → ℝ} {u x y d : ι → ℝ}
    (hd : ∀ i, φ i (x i) - φ i (y i) = d i * (x i - y i)) :
    hopfieldField c A φ u x - hopfieldField c A φ u y = hopfieldVertex c A d *ᵥ (x - y) := by
  have hΦ : elementwiseMap φ x - elementwiseMap φ y = Matrix.diagonal d *ᵥ (x - y) := by
    ext i
    simp [elementwiseMap, mulVec_diagonal, hd i]
  rw [hopfieldVertex, add_mulVec, neg_mulVec, ← mulVec_mulVec, ← hΦ, mulVec_sub, mulVec_sub]
  simp only [hopfieldField, hopfieldMap]
  abel

/-- **Increments of the firing-rate field**: if the activation increments at `Ax + u` and
`Ay + u` are `dᵢ` times the input increments, then `f_FR(x) - f_FR(y) = J_FR(d) (x - y)`. -/
@[blueprint "lem:neural-firingRateField-sub"
  (title := "Increments of the firing-rate field")
  (latexEnv := "lemma")
  (statement := /-- If
    $\varphi_i((Ax + u)_i) - \varphi_i((Ay + u)_i) = d_i ((Ax + u)_i - (Ay + u)_i)$ for
    every $i$, then the firing-rate field (\cref{ctds:eq:firing-rate}) satisfies
    $f_{\mathrm{FR}}(x) - f_{\mathrm{FR}}(y) = J_{\mathrm{FR}}(d) (x - y)$
    (\cref{ctds:eq:neural-vertex-matrices:firing-rate}). -/)
  (proof := /-- $\Phi(Ax + u) - \Phi(Ay + u) = [d] A (x - y)$; expand. -/)]
theorem firingRateField_sub {c : ι → ℝ} {A : Matrix ι ι ℝ} {φ : ι → ℝ → ℝ} {u x y d : ι → ℝ}
    (hd : ∀ i, φ i ((A *ᵥ x + u) i) - φ i ((A *ᵥ y + u) i) =
      d i * ((A *ᵥ x + u) i - (A *ᵥ y + u) i)) :
    firingRateField c A φ u x - firingRateField c A φ u y =
      firingRateVertex c A d *ᵥ (x - y) := by
  have hΦ : elementwiseMap φ (A *ᵥ x + u) - elementwiseMap φ (A *ᵥ y + u) =
      Matrix.diagonal d *ᵥ (A *ᵥ (x - y)) := by
    ext i
    have h := hd i
    simp only [Pi.add_apply] at h
    simp only [Pi.sub_apply, elementwiseMap, mulVec_diagonal, mulVec_sub, Pi.add_apply, h]
    ring
  rw [firingRateVertex, add_mulVec, neg_mulVec, ← mulVec_mulVec, ← hΦ, mulVec_sub]
  simp only [firingRateField, firingRateMap]
  abel

/-- **Increments of the discrete-time Hopfield update**: if `φᵢ(xᵢ) - φᵢ(yᵢ) = dᵢ (xᵢ - yᵢ)`,
then the update increment is `A[d] (x - y)`. -/
@[blueprint "lem:neural-hopfieldMap-sub"
  (title := "Increments of the discrete-time Hopfield update")
  (latexEnv := "lemma")
  (statement := /-- If $\varphi_i(x_i) - \varphi_i(y_i) = d_i (x_i - y_i)$ for every $i$, then
    the update
    $x \mapsto A \Phi(x) + u$ (\cref{ctds:eq:Hopfield-dt}) has increment $A [d] (x - y)$. -/)
  (proof := /-- $\Phi(x) - \Phi(y) = [d](x - y)$. -/)]
theorem hopfieldMap_sub {A : Matrix ι ι ℝ} {φ : ι → ℝ → ℝ} {u x y d : ι → ℝ}
    (hd : ∀ i, φ i (x i) - φ i (y i) = d i * (x i - y i)) :
    hopfieldMap A φ u x - hopfieldMap A φ u y = (A * Matrix.diagonal d) *ᵥ (x - y) := by
  have hΦ : elementwiseMap φ x - elementwiseMap φ y = Matrix.diagonal d *ᵥ (x - y) := by
    ext i
    simp [elementwiseMap, mulVec_diagonal, hd i]
  rw [← mulVec_mulVec, ← hΦ, mulVec_sub]
  simp only [hopfieldMap]
  abel

/-- **Increments of the discrete-time firing-rate update**: if the activation increments at
`Ax + u` and `Ay + u` are `dᵢ` times the input increments, the update increment is
`[d]A (x - y)`. -/
@[blueprint "lem:neural-firingRateMap-sub"
  (title := "Increments of the discrete-time firing-rate update")
  (latexEnv := "lemma")
  (statement := /-- If
    $\varphi_i((Ax + u)_i) - \varphi_i((Ay + u)_i) = d_i ((Ax + u)_i - (Ay + u)_i)$ for
    every $i$, then the update $x \mapsto \Phi(A x + u)$ (\cref{ctds:eq:firing-rate-dt}) has
    increment $[d] A (x - y)$. -/)
  (proof := /-- $(Ax + u) - (Ay + u) = A (x - y)$. -/)]
theorem firingRateMap_sub {A : Matrix ι ι ℝ} {φ : ι → ℝ → ℝ} {u x y d : ι → ℝ}
    (hd : ∀ i, φ i ((A *ᵥ x + u) i) - φ i ((A *ᵥ y + u) i) =
      d i * ((A *ᵥ x + u) i - (A *ᵥ y + u) i)) :
    firingRateMap A φ u x - firingRateMap A φ u y = (Matrix.diagonal d * A) *ᵥ (x - y) := by
  ext i
  have h := hd i
  simp only [Pi.add_apply] at h
  simp only [firingRateMap, Pi.sub_apply, elementwiseMap, ← mulVec_mulVec, mulVec_diagonal,
    mulVec_sub, Pi.add_apply, h]
  ring

/-! ### Exact vertex criteria -/

/-- **Exact vertex criterion, Hopfield model**: over the class of `(d_min, d_max)` slope-restricted
activation functions, the worst one-sided Lipschitz constant of the Hopfield field is the largest
log norm of the vertex matrices `-C + A[d]`, `d ∈ {d_min, d_max}ⁿ`, in any norm.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 10.4,
equation (10.6). -/
@[blueprint "ctds:cor:neural-vertices:Hopfield"
  (title := "Exact vertex criterion for the Hopfield model")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$, $C \succeq 0$ diagonal,
    $u \in \mathbb{R}^n$, $d_{\min} \le d_{\max}$, and $N$ any norm on $\mathbb{R}^n$.  Then
    \[ \sup_{\Phi} \operatorname{osL}_N\bigl(f_{\mathrm{HNN}}(\cdot, u)\bigr)
      = \max_{d \in \{d_{\min}, d_{\max}\}^n} \mu_N\bigl(J_{\mathrm{HNN}}(d)\bigr), \]
    where the supremum ranges over the elementwise maps with $(d_{\min}, d_{\max})$
    slope-restricted activation functions (\cref{ctds:eq:Hopfield},
    \cref{ctds:eq:neural-vertex-matrices:Hopfield}, \cref{def:vectorNorm-oneSidedLipschitz},
    \cref{def:vectorNorm-logNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~10.4, equation~(10.6). -/)
  (proof := /-- A common input cancels in increments.  The Hopfield field is the Lur'e field with
    matrices $(-C, A, I_n)$; apply \cref{ctds:thm:Lure-vertices:i} for every bound $b$. -/)]
theorem iSup_oneSidedLipschitz_hopfieldField [Nonempty ι]
    {c : ι → ℝ} {A : Matrix ι ι ℝ} {dmin dmax : ℝ} (hd : dmin ≤ dmax)
    (N : VectorNorm ℝ (ι → ℝ))
    (u : ι → ℝ) :
    ⨆ (φ : ι → ℝ → ℝ) (_ : ∀ i, SlopeRestricted dmin dmax (φ i)),
        N.oneSidedLipschitz univ (hopfieldField c A φ u) =
      ⨆ (d : ι → ℝ) (_ : ∀ i, d i = dmin ∨ d i = dmax),
        ((N.logNorm (hopfieldVertex c A d) : ℝ) : EReal) := by
  obtain ⟨d₀, hd₀, hmax⟩ := exists_vertex_forall_le_of_convexOn (dmin := dmin) (dmax := dmax)
    (convexOn_logNorm_hopfieldVertex N c A)
  refine le_antisymm (iSup₂_le fun φ hφ => ?_) (iSup₂_le fun d hdv => ?_)
  · refine le_trans ?_ (le_iSup₂_of_le d₀ hd₀ le_rfl)
    rw [VectorNorm.oneSidedLipschitz_univ, oneSidedLipschitz_le_iff]
    intro x _ y _
    choose d hdI hdd using fun i => (hφ i).exists_increment_eq_mul (x.vec i) (y.vec i)
    have hinc : WithVectorNorm.of N (hopfieldField c A φ u x.vec) -
        WithVectorNorm.of N (hopfieldField c A φ u y.vec) =
        N.toContinuousLinearMap (hopfieldVertex c A d) (x - y) := by
      rw [← WithVectorNorm.of_sub, VectorNorm.toContinuousLinearMap_apply, hopfieldField_sub hdd]
      rfl
    rw [hinc]
    exact ((RegularPairing.ofNorm _).pairing_le_logNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hmax d hdI) (sq_nonneg _))
  · have hφ : ∀ i, SlopeRestricted dmin dmax fun t => d i * t := fun i =>
      slopeRestricted_const_mul (by rcases hdv i with h | h <;> rw [h] <;> simp [hd])
    refine le_iSup₂_of_le (fun i t => d i * t) hφ (le_of_eq ?_)
    rw [VectorNorm.oneSidedLipschitz_univ]
    have hF : (fun z : WithVectorNorm N =>
        WithVectorNorm.of N (hopfieldField c A (fun i t => d i * t) u z.vec)) =
        fun z => N.toContinuousLinearMap (hopfieldVertex c A d) z + WithVectorNorm.of N u := by
      funext z
      have hΦ : elementwiseMap (fun i t => d i * t) z.vec = Matrix.diagonal d *ᵥ z.vec := by
        ext i
        simp [elementwiseMap, mulVec_diagonal]
      rw [VectorNorm.toContinuousLinearMap_apply, hopfieldField, hopfieldMap, hΦ, hopfieldVertex,
        add_mulVec, neg_mulVec, mulVec_mulVec, ← add_assoc]
      rfl
    rw [hF, oneSidedLipschitz_affine]
    rfl

/-- **Exact vertex criterion, firing-rate model**: the worst one-sided Lipschitz constant of the
firing-rate field over the class is the largest log norm of the vertex matrices `-C + [d]A`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 10.4,
equation (10.7). -/
@[blueprint "ctds:cor:neural-vertices:firing-rate"
  (title := "Exact vertex criterion for the firing-rate model")
  (latexEnv := "corollary")
  (statement := /-- In the setting of \cref{ctds:cor:neural-vertices:Hopfield},
    \[ \sup_{\Phi} \operatorname{osL}_N\bigl(f_{\mathrm{FR}}(\cdot, u)\bigr)
      = \max_{d \in \{d_{\min}, d_{\max}\}^n} \mu_N\bigl(J_{\mathrm{FR}}(d)\bigr) \]
    (\cref{ctds:eq:firing-rate}, \cref{ctds:eq:neural-vertex-matrices:firing-rate}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~10.4, equation~(10.7). -/)
  (proof := /-- The translation $y \mapsto \Phi(y + u)$ preserves the class
    (\cref{lem:slopeRestricted-comp-add-const}); the firing-rate field is the Lur'e field with
    matrices $(-C, I_n, A)$; apply \cref{ctds:thm:Lure-vertices:i}. -/)]
theorem iSup_oneSidedLipschitz_firingRateField [Nonempty ι]
    {c : ι → ℝ} {A : Matrix ι ι ℝ} {dmin dmax : ℝ} (hd : dmin ≤ dmax)
    (N : VectorNorm ℝ (ι → ℝ))
    (u : ι → ℝ) :
    ⨆ (φ : ι → ℝ → ℝ) (_ : ∀ i, SlopeRestricted dmin dmax (φ i)),
        N.oneSidedLipschitz univ (firingRateField c A φ u) =
      ⨆ (d : ι → ℝ) (_ : ∀ i, d i = dmin ∨ d i = dmax),
        ((N.logNorm (firingRateVertex c A d) : ℝ) : EReal) := by
  obtain ⟨d₀, hd₀, hmax⟩ := exists_vertex_forall_le_of_convexOn (dmin := dmin) (dmax := dmax)
    (convexOn_logNorm_firingRateVertex N c A)
  refine le_antisymm (iSup₂_le fun φ hφ => ?_) (iSup₂_le fun d hdv => ?_)
  · refine le_trans ?_ (le_iSup₂_of_le d₀ hd₀ le_rfl)
    rw [VectorNorm.oneSidedLipschitz_univ, oneSidedLipschitz_le_iff]
    intro x _ y _
    choose d hdI hdd using fun i =>
      (hφ i).exists_increment_eq_mul ((A *ᵥ x.vec + u) i) ((A *ᵥ y.vec + u) i)
    have hinc : WithVectorNorm.of N (firingRateField c A φ u x.vec) -
        WithVectorNorm.of N (firingRateField c A φ u y.vec) =
        N.toContinuousLinearMap (firingRateVertex c A d) (x - y) := by
      rw [← WithVectorNorm.of_sub, VectorNorm.toContinuousLinearMap_apply,
        firingRateField_sub hdd]
      rfl
    rw [hinc]
    exact ((RegularPairing.ofNorm _).pairing_le_logNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hmax d hdI) (sq_nonneg _))
  · have hφ : ∀ i, SlopeRestricted dmin dmax fun t => d i * t := fun i =>
      slopeRestricted_const_mul (by rcases hdv i with h | h <;> rw [h] <;> simp [hd])
    refine le_iSup₂_of_le (fun i t => d i * t) hφ (le_of_eq ?_)
    rw [VectorNorm.oneSidedLipschitz_univ]
    have hF : (fun z : WithVectorNorm N =>
        WithVectorNorm.of N (firingRateField c A (fun i t => d i * t) u z.vec)) =
        fun z => N.toContinuousLinearMap (firingRateVertex c A d) z +
          WithVectorNorm.of N (Matrix.diagonal d *ᵥ u) := by
      funext z
      have hΦ : elementwiseMap (fun i t => d i * t) (A *ᵥ z.vec + u) =
          Matrix.diagonal d *ᵥ (A *ᵥ z.vec + u) := by
        ext i
        simp [elementwiseMap, mulVec_diagonal]
      rw [VectorNorm.toContinuousLinearMap_apply, firingRateField, firingRateMap, hΦ,
        firingRateVertex,
        add_mulVec, neg_mulVec, ← mulVec_mulVec, mulVec_add, ← add_assoc]
      rfl
    rw [hF, oneSidedLipschitz_affine]
    rfl

/-- **Exact vertex criterion, discrete-time Hopfield model**: the worst Lipschitz constant of the
update `x ↦ AΦ(x) + u` over the class is the largest induced norm `‖A[d]‖` over the vertices.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 10.4. -/
@[blueprint "ctds:cor:neural-vertices:Hopfield-dt"
  (title := "Exact vertex criterion for the discrete-time Hopfield model")
  (latexEnv := "corollary")
  (statement := /-- In the setting of \cref{ctds:cor:neural-vertices:Hopfield}, the worst-case
    Lipschitz constant in $N$ (\cref{def:vectorNorm-lipschitzConstant}) of the discrete-time
    Hopfield update (\cref{ctds:eq:Hopfield-dt}) over the class is
    $\max_{d \in \{d_{\min}, d_{\max}\}^n} \|A [d]\|_N$ (\cref{def:vectorNorm-opNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~10.4. -/)
  (proof := /-- The update is the Lur'e map with matrices $(0, A, I_n)$; apply
    \cref{ctds:rem:Lure-vertices:discrete}. -/)]
theorem iSup_lipschitzConstant_hopfieldMap {A : Matrix ι ι ℝ} {dmin dmax : ℝ}
    (hd : dmin ≤ dmax) (N : VectorNorm ℝ (ι → ℝ)) (u : ι → ℝ) :
    ⨆ (φ : ι → ℝ → ℝ) (_ : ∀ i, SlopeRestricted dmin dmax (φ i)),
        N.lipschitzConstant univ (hopfieldMap A φ u) =
      ⨆ (d : ι → ℝ) (_ : ∀ i, d i = dmin ∨ d i = dmax),
        ENNReal.ofReal (N.opNorm (A * diagonal d)) := by
  obtain ⟨d₀, hd₀, hmax⟩ := exists_vertex_forall_le_of_convexOn (dmin := dmin) (dmax := dmax)
    (convexOn_opNorm_mul_diagonal N A)
  refine le_antisymm (iSup₂_le fun φ hφ => ?_) (iSup₂_le fun d hdv => ?_)
  · refine le_trans ?_ (le_iSup₂_of_le d₀ hd₀ le_rfl)
    rw [ENNReal.ofReal_eq_coe_nnreal (N.opNorm_nonneg _), N.lipschitzConstant_le_iff]
    intro x _ y _
    choose d hdI hdd using fun i => (hφ i).exists_increment_eq_mul (x i) (y i)
    rw [hopfieldMap_sub hdd, NNReal.coe_mk]
    exact (N.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hmax d hdI) (apply_nonneg N _))
  · have hφ : ∀ i, SlopeRestricted dmin dmax fun t => d i * t := fun i =>
      slopeRestricted_const_mul (by rcases hdv i with h | h <;> rw [h] <;> simp [hd])
    refine le_iSup₂_of_le (fun i t => d i * t) hφ (le_of_eq ?_)
    rw [VectorNorm.lipschitzConstant, image_univ_of_surjective (WithVectorNorm.equiv N).surjective]
    have hF : (fun z : WithVectorNorm N =>
        WithVectorNorm.equiv N (hopfieldMap A (fun i t => d i * t) u z.vec)) =
        fun z => N.toContinuousLinearMap (A * Matrix.diagonal d) z + WithVectorNorm.of N u := by
      funext z
      have hΦ : elementwiseMap (fun i t => d i * t) z.vec = Matrix.diagonal d *ᵥ z.vec := by
        ext i
        simp [elementwiseMap, mulVec_diagonal]
      rw [VectorNorm.toContinuousLinearMap_apply, hopfieldMap, hΦ, mulVec_mulVec]
      rfl
    rw [hF, lipschitzConstant_affine]
    rfl

/-- **Exact vertex criterion, discrete-time firing-rate model**: the worst Lipschitz constant of
the update `x ↦ Φ(Ax + u)` over the class is the largest induced norm `‖[d]A‖` over the vertices.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 10.4. -/
@[blueprint "ctds:cor:neural-vertices:firing-rate-dt"
  (title := "Exact vertex criterion for the discrete-time firing-rate model")
  (latexEnv := "corollary")
  (statement := /-- In the setting of \cref{ctds:cor:neural-vertices:Hopfield}, the worst-case
    Lipschitz constant in $N$ of the discrete-time firing-rate update
    (\cref{ctds:eq:firing-rate-dt}) over the class is
    $\max_{d \in \{d_{\min}, d_{\max}\}^n} \|[d] A\|_N$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~10.4. -/)
  (proof := /-- The update is the Lur'e map with matrices $(0, I_n, A)$ after the translation of
    the activation by $u$; apply \cref{ctds:rem:Lure-vertices:discrete}. -/)]
theorem iSup_lipschitzConstant_firingRateMap {A : Matrix ι ι ℝ} {dmin dmax : ℝ}
    (hd : dmin ≤ dmax) (N : VectorNorm ℝ (ι → ℝ)) (u : ι → ℝ) :
    ⨆ (φ : ι → ℝ → ℝ) (_ : ∀ i, SlopeRestricted dmin dmax (φ i)),
        N.lipschitzConstant univ (firingRateMap A φ u) =
      ⨆ (d : ι → ℝ) (_ : ∀ i, d i = dmin ∨ d i = dmax),
        ENNReal.ofReal (N.opNorm (diagonal d * A)) := by
  obtain ⟨d₀, hd₀, hmax⟩ := exists_vertex_forall_le_of_convexOn (dmin := dmin) (dmax := dmax)
    (convexOn_opNorm_diagonal_mul N A)
  refine le_antisymm (iSup₂_le fun φ hφ => ?_) (iSup₂_le fun d hdv => ?_)
  · refine le_trans ?_ (le_iSup₂_of_le d₀ hd₀ le_rfl)
    rw [ENNReal.ofReal_eq_coe_nnreal (N.opNorm_nonneg _), N.lipschitzConstant_le_iff]
    intro x _ y _
    choose d hdI hdd using fun i =>
      (hφ i).exists_increment_eq_mul ((A *ᵥ x + u) i) ((A *ᵥ y + u) i)
    rw [firingRateMap_sub hdd, NNReal.coe_mk]
    exact (N.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hmax d hdI) (apply_nonneg N _))
  · have hφ : ∀ i, SlopeRestricted dmin dmax fun t => d i * t := fun i =>
      slopeRestricted_const_mul (by rcases hdv i with h | h <;> rw [h] <;> simp [hd])
    refine le_iSup₂_of_le (fun i t => d i * t) hφ (le_of_eq ?_)
    rw [VectorNorm.lipschitzConstant, image_univ_of_surjective (WithVectorNorm.equiv N).surjective]
    have hF : (fun z : WithVectorNorm N =>
        WithVectorNorm.equiv N (firingRateMap A (fun i t => d i * t) u z.vec)) =
        fun z => N.toContinuousLinearMap (Matrix.diagonal d * A) z +
          WithVectorNorm.of N (Matrix.diagonal d *ᵥ u) := by
      funext z
      have hΦ : elementwiseMap (fun i t => d i * t) (A *ᵥ z.vec + u) =
          Matrix.diagonal d *ᵥ (A *ᵥ z.vec + u) := by
        ext i
        simp [elementwiseMap, mulVec_diagonal]
      rw [VectorNorm.toContinuousLinearMap_apply, firingRateMap, hΦ, mulVec_add, mulVec_mulVec]
      rfl
    rw [hF, lipschitzConstant_affine]
    rfl

/-- **No class-wide rate beyond the dissipation**: if `d_min ≤ 0 ≤ d_max` and the Hopfield field
has one-sided Lipschitz constant at most `-c` for every activation of the class, then
`c ≤ minᵢ γᵢ`, with `C = [γ]`. -/
@[blueprint "lem:neural-hopfield-rate-le-dissipation"
  (title := "Class-wide rates are bounded by the dissipation")
  (latexEnv := "lemma")
  (statement := /-- Let $C = [\gamma] \succeq 0$ and $d_{\min} \le 0 \le d_{\max}$.  If, in some
    norm, the Hopfield field (\cref{ctds:eq:Hopfield}) has one-sided Lipschitz constant at most
    $-c$ for every elementwise map with $(d_{\min}, d_{\max})$ slope-restricted activation
    functions, then $c \le \gamma_i$ for every $i$. -/)
  (proof := /-- The constant activation functions belong to the class; for them the field is
    $x \mapsto -C x + b$, whose one-sided Lipschitz constant is
    $\mu(-C) \ge \alpha(-C) = -\min_i C_{ii}$. -/)]
theorem rate_le_dissipation_of_hopfield {γ : ι → ℝ} {A : Matrix ι ι ℝ}
    {dmin dmax c : ℝ} (hmin : dmin ≤ 0) (hmax : 0 ≤ dmax) (N : VectorNorm ℝ (ι → ℝ)) (u : ι → ℝ)
    (h : ∀ φ : ι → ℝ → ℝ, (∀ i, SlopeRestricted dmin dmax (φ i)) →
      N.oneSidedLipschitz univ (hopfieldField γ A φ u) ≤ ((-c : ℝ) : EReal))
    (i : ι) : c ≤ γ i := by
  -- the bound holds for every `γ`: the sign condition `hγ` is not needed
  have h0 : ∀ _ : ι, SlopeRestricted dmin dmax fun t => (0 : ℝ) * t := fun _ =>
    slopeRestricted_const_mul ⟨hmin, hmax⟩
  have hb := h _ h0
  rw [VectorNorm.oneSidedLipschitz_univ, oneSidedLipschitz_le_iff] at hb
  set z := WithVectorNorm.of N (Pi.single i (1 : ℝ))
  have hz := hb z (mem_univ z) 0 (mem_univ 0)
  have hinc : WithVectorNorm.of N (hopfieldField γ A (fun _ t => (0 : ℝ) * t) u z.vec) -
      WithVectorNorm.of N
        (hopfieldField γ A (fun _ t => (0 : ℝ) * t) u (0 : WithVectorNorm N).vec) =
      (-γ i) • (z - 0) := by
    have hΦ : ∀ v, elementwiseMap (fun (_ : ι) (t : ℝ) => (0 : ℝ) * t) v = 0 := fun v => by
      ext
      simp [elementwiseMap]
    rw [← WithVectorNorm.of_sub, hopfieldField, hopfieldMap, hopfieldField, hopfieldMap, hΦ, hΦ]
    ext j
    by_cases hj : j = i
    · subst hj
      simp [z]
    · simp [z, hj]
  rw [hinc, RegularPairing.smul_self] at hz
  have hpos : 0 < ‖z - 0‖ := by
    rw [sub_zero, norm_pos_iff]
    intro h0
    have := congrArg (fun w : WithVectorNorm N => w.vec i) h0
    simp [z] at this
  nlinarith [pow_pos hpos 2]

/-- **Discrete-time Hopfield networks in monotonic norms**: the worst Lipschitz constant of the
update over the class is `max {|d_min|, |d_max|} ‖A‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 10.5,
equation (10.8). -/
@[blueprint "ctds:rem:neural-discrete-monotonic:Hopfield"
  (title := "Discrete-time Hopfield networks in monotonic norms")
  (latexEnv := "lemma")
  (statement := /-- Let $N$ be a monotonic norm (\cref{ctds:fact:weighted-norm:monotonic}),
    $d_{\min} \le d_{\max}$ and $r = \max\{|d_{\min}|, |d_{\max}|\}$.  Then
    $\sup_\Phi \operatorname{Lip}_N(\mathcal{T}_{\mathrm{H}}) = r \|A\|_N$ over the
    $(d_{\min}, d_{\max})$ slope-restricted activation functions (\cref{ctds:eq:Hopfield-dt}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~10.5, equation~(10.8). -/)
  (proof := /-- In a monotonic norm $\|[d]\| \le r$, so every vertex value
    $\|A [d]\| \le r \|A\|$ (\cref{ctds:cor:neural-vertices:Hopfield-dt}); the linear activation
    $\Phi(y) = \delta y$ with an endpoint $\delta$ of magnitude $r$ attains the bound. -/)]
theorem iSup_lipschitzConstant_hopfieldMap_of_isMonotone {A : Matrix ι ι ℝ} {dmin dmax : ℝ}
    (hd : dmin ≤ dmax) {N : VectorNorm ℝ (ι → ℝ)} (hN : N.IsMonotone) (u : ι → ℝ) :
    ⨆ (φ : ι → ℝ → ℝ) (_ : ∀ i, SlopeRestricted dmin dmax (φ i)),
        N.lipschitzConstant univ (hopfieldMap A φ u) =
      ENNReal.ofReal (max |dmin| |dmax| * N.opNorm A) := by
  rw [iSup_lipschitzConstant_hopfieldMap hd N u]
  have hr0 : 0 ≤ max |dmin| |dmax| := (abs_nonneg _).trans (le_max_left _ _)
  refine le_antisymm (iSup₂_le fun d hdv => ENNReal.ofReal_le_ofReal ?_) ?_
  · have hdr : ∀ i, |d i| ≤ max |dmin| |dmax| := fun i => by
      rcases hdv i with h | h <;> rw [h]
      exacts [le_max_left _ _, le_max_right _ _]
    refine N.opNorm_le_bound _ (mul_nonneg hr0 (N.opNorm_nonneg A)) fun x => ?_
    have hD : N (Matrix.diagonal d *ᵥ x) ≤ max |dmin| |dmax| * N x := by
      calc N (Matrix.diagonal d *ᵥ x) ≤ N (max |dmin| |dmax| • x) := hN _ _ fun i => by
            simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg hr0]
            exact mul_le_mul_of_nonneg_right (hdr i) (abs_nonneg _)
        _ = max |dmin| |dmax| * N x := by rw [map_smul_eq_mul, Real.norm_of_nonneg hr0]
    rw [← mulVec_mulVec]
    calc N (A *ᵥ (Matrix.diagonal d *ᵥ x)) ≤ N.opNorm A * N (Matrix.diagonal d *ᵥ x) :=
          N.le_opNorm _ _
      _ ≤ N.opNorm A * (max |dmin| |dmax| * N x) :=
          mul_le_mul_of_nonneg_left hD (N.opNorm_nonneg A)
      _ = max |dmin| |dmax| * N.opNorm A * N x := by ring
  · -- the constant vertex `δ` with `|δ| = max {|d_min|, |d_max|}` attains the bound
    obtain ⟨δ, hδv, hδ⟩ : ∃ δ, (δ = dmin ∨ δ = dmax) ∧ |δ| = max |dmin| |dmax| := by
      rcases le_total |dmin| |dmax| with h | h
      · exact ⟨dmax, Or.inr rfl, (max_eq_right h).symm⟩
      · exact ⟨dmin, Or.inl rfl, (max_eq_left h).symm⟩
    refine le_iSup₂_of_le (fun _ => δ) (fun _ => hδv) (le_of_eq ?_)
    rw [← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, N.opNorm_smul, Real.norm_eq_abs,
      hδ]

/-- **Discrete-time firing-rate networks in monotonic norms**: the worst Lipschitz constant of the
update over the class is `max {|d_min|, |d_max|} ‖A‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 10.5,
equation (10.8). -/
@[blueprint "ctds:rem:neural-discrete-monotonic:firing-rate"
  (title := "Discrete-time firing-rate networks in monotonic norms")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:rem:neural-discrete-monotonic:Hopfield},
    $\sup_\Phi \operatorname{Lip}_N(\mathcal{T}_{\mathrm{FR}}) = r \|A\|_N$
    (\cref{ctds:eq:firing-rate-dt}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~10.5, equation~(10.8). -/)
  (proof := /-- As for \cref{ctds:rem:neural-discrete-monotonic:Hopfield}, with
    \cref{ctds:cor:neural-vertices:firing-rate-dt}. -/)]
theorem iSup_lipschitzConstant_firingRateMap_of_isMonotone {A : Matrix ι ι ℝ} {dmin dmax : ℝ}
    (hd : dmin ≤ dmax) {N : VectorNorm ℝ (ι → ℝ)} (hN : N.IsMonotone) (u : ι → ℝ) :
    ⨆ (φ : ι → ℝ → ℝ) (_ : ∀ i, SlopeRestricted dmin dmax (φ i)),
        N.lipschitzConstant univ (firingRateMap A φ u) =
      ENNReal.ofReal (max |dmin| |dmax| * N.opNorm A) := by
  rw [iSup_lipschitzConstant_firingRateMap hd N u]
  have hr0 : 0 ≤ max |dmin| |dmax| := (abs_nonneg _).trans (le_max_left _ _)
  refine le_antisymm (iSup₂_le fun d hdv => ENNReal.ofReal_le_ofReal ?_) ?_
  · have hdr : ∀ i, |d i| ≤ max |dmin| |dmax| := fun i => by
      rcases hdv i with h | h <;> rw [h]
      exacts [le_max_left _ _, le_max_right _ _]
    refine N.opNorm_le_bound _ (mul_nonneg hr0 (N.opNorm_nonneg A)) fun x => ?_
    have hD : N (Matrix.diagonal d *ᵥ (A *ᵥ x)) ≤ max |dmin| |dmax| * N (A *ᵥ x) := by
      calc N (Matrix.diagonal d *ᵥ (A *ᵥ x)) ≤ N (max |dmin| |dmax| • (A *ᵥ x)) :=
            hN _ _ fun i => by
              simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
                abs_of_nonneg hr0]
              exact mul_le_mul_of_nonneg_right (hdr i) (abs_nonneg _)
        _ = max |dmin| |dmax| * N (A *ᵥ x) := by rw [map_smul_eq_mul, Real.norm_of_nonneg hr0]
    rw [← mulVec_mulVec]
    calc N (Matrix.diagonal d *ᵥ (A *ᵥ x)) ≤ max |dmin| |dmax| * N (A *ᵥ x) := hD
      _ ≤ max |dmin| |dmax| * (N.opNorm A * N x) :=
          mul_le_mul_of_nonneg_left (N.le_opNorm _ _) hr0
      _ = max |dmin| |dmax| * N.opNorm A * N x := by ring
  · obtain ⟨δ, hδv, hδ⟩ : ∃ δ, (δ = dmin ∨ δ = dmax) ∧ |δ| = max |dmin| |dmax| := by
      rcases le_total |dmin| |dmax| with h | h
      · exact ⟨dmax, Or.inr rfl, (max_eq_right h).symm⟩
      · exact ⟨dmin, Or.inl rfl, (max_eq_left h).symm⟩
    refine le_iSup₂_of_le (fun _ => δ) (fun _ => hδv) (le_of_eq ?_)
    rw [← smul_one_eq_diagonal, Matrix.smul_mul, Matrix.one_mul, N.opNorm_smul, Real.norm_eq_abs,
      hδ]

/-- **Near-optimal weighted `ℓ∞` norms**: for every `ε > 0` some weights `η > 0` give
`‖A‖_{∞,[η]⁻¹} ≤ ρ(|A|) + ε`. -/
@[blueprint "lem:neural-exists-opNorm-weightedLinfty-le"
  (title := "Near-optimal weighted $\\ell_\\infty$ norms")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$ and $\varepsilon > 0$.  Then
    $\|A\|_{\infty,[\eta]^{-1}} \le \rho(|A|) + \varepsilon$ for some $\eta \in \mathbb{R}^n_{>0}$
    (\cref{ctds:sec:spectral:spectral-radius}). -/)
  (proof := /-- Let $c = \rho(|A|) + \varepsilon$.  The Metzler matrix $|A| - c I_n$ has spectral
    abscissa $\rho(|A|) - c = -\varepsilon < 0$ (Perron--Frobenius), so it is Hurwitz and
    $(|A| - c I_n) \eta < 0$ for some $\eta > 0$.  Hence every row of
    $[\eta]^{-1} |A| \eta$ is below $c$, and this vector's largest entry is
    $\|A\|_{\infty,[\eta]^{-1}}$. -/)]
theorem exists_opNorm_weightedLinfty_le (A : Matrix ι ι ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ι → ℝ) (hη : ∀ i, 0 < η i),
      (VectorNorm.weightedLinfty hη).opNorm A ≤ (A.map fun a => |a|).realSpectralRadius + ε := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨fun _ => 1, fun _ => one_pos, by simp [realSpectralRadius_of_isEmpty, hε.le]⟩
  set B := A.map fun a => |a|
  set c := B.realSpectralRadius + ε
  have hM : (B - c • (1 : Matrix ι ι ℝ)).IsMetzler := fun i j hij => by
    simp [B, hij]
  have hα : (B - c • (1 : Matrix ι ι ℝ)).spectralAbscissa = -ε := by
    have h := realSpectralRadius_add_smul_one (M := B - c • (1 : Matrix ι ι ℝ)) (γ := c)
      (by simp [B])
    simp only [sub_add_cancel] at h
    simp only [c] at h ⊢
    linarith
  obtain ⟨η, hη, hBη⟩ := hM.isHurwitz_iff_exists_pos_mulVec_neg.1
    ((isHurwitz_iff_spectralAbscissa_neg _).2 (by rw [hα]; linarith))
  refine ⟨η, hη, ?_⟩
  rw [opNorm_linfty_diagonal hη]
  refine Finset.sup'_le _ _ fun i _ => ?_
  have h := hBη i
  rw [sub_mulVec, smul_mulVec, one_mulVec] at h
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, B, map_apply] at h
  have e : ∑ j, η j / η i * |A i j| = (∑ j, |A i j| * η j) / η i := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, div_le_iff₀ (hη i)]
  linarith

/-- **Near-optimal weighted `ℓ₁` norms**: for every `ε > 0` some weights `η > 0` give
`‖A‖_{1,[η]} ≤ ρ(|A|) + ε`. -/
@[blueprint "lem:neural-exists-opNorm-weightedL1-le"
  (title := "Near-optimal weighted $\\ell_1$ norms")
  (latexEnv := "lemma")
  (statement := /-- Let $n \ge 1$, $A \in \mathbb{R}^{n \times n}$ and $\varepsilon > 0$.  Then
    $\|A\|_{1,[\eta]} \le \rho(|A|) + \varepsilon$ for some $\eta \in \mathbb{R}^n_{>0}$
    (\cref{ctds:sec:spectral:spectral-radius}). -/)
  (proof := /-- Let $c = \rho(|A|) + \varepsilon$.  The Metzler matrix $|A| - c I_n$ has spectral
    abscissa $-\varepsilon < 0$ (Perron--Frobenius), so it is Hurwitz and
    $\eta^\top (|A| - c I_n) < 0$ for some $\eta > 0$.  Hence every entry of
    $\eta^\top |A| [\eta]^{-1}$ is below $c$, and this vector's largest entry is
    $\|A\|_{1,[\eta]}$. -/)]
theorem exists_opNorm_weightedL1_le [Nonempty ι] (A : Matrix ι ι ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ι → ℝ) (hη : ∀ i, 0 < η i),
      (VectorNorm.weightedL1 hη).opNorm A ≤ (A.map fun a => |a|).realSpectralRadius + ε := by
  set B := A.map fun a => |a|
  set c := B.realSpectralRadius + ε
  have hM : (B - c • (1 : Matrix ι ι ℝ)).IsMetzler := fun i j hij => by
    simp [B, hij]
  have hα : (B - c • (1 : Matrix ι ι ℝ)).spectralAbscissa = -ε := by
    have h := realSpectralRadius_add_smul_one (M := B - c • (1 : Matrix ι ι ℝ)) (γ := c)
      (by simp [B])
    simp only [sub_add_cancel] at h
    simp only [c] at h ⊢
    linarith
  obtain ⟨η, hη, hBη⟩ := hM.isHurwitz_iff_exists_pos_vecMul_neg.1
    ((isHurwitz_iff_spectralAbscissa_neg _).2 (by rw [hα]; linarith))
  refine ⟨η, hη, ?_⟩
  rw [opNorm_l1_diagonal hη]
  refine Finset.sup'_le _ _ fun j _ => ?_
  have h := hBη j
  rw [vecMul_sub, vecMul_smul, vecMul_one] at h
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vecMul, dotProduct, B, map_apply] at h
  have e : ∑ i, η i / η j * |A i j| = (∑ i, η i * |A i j|) / η j := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, div_le_iff₀ (hη j)]
  linarith

/-- **Optimal weighted `ℓ∞` norms**: the infimum over diagonal weights `η > 0` of `‖A‖_{∞,[η]⁻¹}`
is the spectral radius `ρ(|A|)` of the entrywise absolute value.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 10.5. -/
@[blueprint "ctds:rem:neural-discrete-monotonic:weights-linfty"
  (title := "Optimal weights for the discrete-time worst case, weighted $\\ell_\\infty$")
  (latexEnv := "lemma")
  (statement := /-- $\inf_{\eta > 0} r \|A\|_{\infty,[\eta]^{-1}} = r \rho(|A|)$, so the worst-case
    factor of \cref{ctds:rem:neural-discrete-monotonic:Hopfield} optimized over diagonally
    weighted $\ell_\infty$ norms is $r \rho(|A|)$ (\cref{ctds:sec:spectral:spectral-radius}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~10.5. -/)
  (proof := /-- $\|A\|_{\infty,[\eta]^{-1}} = \||A|\|_{\infty,[\eta]^{-1}}$ and the optimal
    weighted norms of the nonnegative matrix $|A|$ (\cref{ctds:fact:optimal-norms-exist:optimal}
    and the Perron weights). -/)]
theorem iInf_opNorm_weightedLinfty [Nonempty ι] (A : Matrix ι ι ℝ) (r : ℝ) (hr : 0 ≤ r) :
    ⨅ (η : ι → ℝ) (hη : ∀ i, 0 < η i), ((r * (VectorNorm.weightedLinfty hη).opNorm A : ℝ) : EReal) =
      ((r * (A.map fun a => |a|).realSpectralRadius : ℝ) : EReal) := by
  refine le_antisymm ?_ (le_iInf₂ fun η hη => EReal.coe_le_coe_iff.2
    (mul_le_mul_of_nonneg_left ?_ hr))
  · refine EReal.le_of_forall_lt_iff_le.1 fun z hz => ?_
    have hz' := EReal.coe_lt_coe_iff.1 hz
    have hε : 0 < (z - r * (A.map fun a => |a|).realSpectralRadius) / (r + 1) :=
      div_pos (by linarith) (by linarith)
    obtain ⟨η, hη, hle⟩ := exists_opNorm_weightedLinfty_le A hε
    refine (iInf₂_le η hη).trans (EReal.coe_le_coe_iff.2 ?_)
    have hrε : r * ((z - r * (A.map fun a => |a|).realSpectralRadius) / (r + 1)) ≤
        z - r * (A.map fun a => |a|).realSpectralRadius := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hle hr]
  · rw [opNorm_linfty_diagonal_eq_opNorm_map_abs hη]
    exact realSpectralRadius_le_opNorm _ _

/-- **Optimal weighted `ℓ₁` norms**: the infimum over diagonal weights `η > 0` of `‖A‖_{1,[η]}` is
the spectral radius `ρ(|A|)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 10.5. -/
@[blueprint "ctds:rem:neural-discrete-monotonic:weights-l1"
  (title := "Optimal weights for the discrete-time worst case, weighted $\\ell_1$")
  (latexEnv := "lemma")
  (statement := /-- $\inf_{\eta > 0} r \|A\|_{1,[\eta]} = r \rho(|A|)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~10.5. -/)
  (proof := /-- As for \cref{ctds:rem:neural-discrete-monotonic:weights-linfty}, with the left
    Perron weights. -/)]
theorem iInf_opNorm_weightedL1 [Nonempty ι] (A : Matrix ι ι ℝ) (r : ℝ) (hr : 0 ≤ r) :
    ⨅ (η : ι → ℝ) (hη : ∀ i, 0 < η i), ((r * (VectorNorm.weightedL1 hη).opNorm A : ℝ) : EReal) =
      ((r * (A.map fun a => |a|).realSpectralRadius : ℝ) : EReal) := by
  refine le_antisymm ?_ (le_iInf₂ fun η hη => EReal.coe_le_coe_iff.2
    (mul_le_mul_of_nonneg_left ?_ hr))
  · refine EReal.le_of_forall_lt_iff_le.1 fun z hz => ?_
    have hz' := EReal.coe_lt_coe_iff.1 hz
    have hε : 0 < (z - r * (A.map fun a => |a|).realSpectralRadius) / (r + 1) :=
      div_pos (by linarith) (by linarith)
    obtain ⟨η, hη, hle⟩ := exists_opNorm_weightedL1_le A hε
    refine (iInf₂_le η hη).trans (EReal.coe_le_coe_iff.2 ?_)
    have hrε : r * ((z - r * (A.map fun a => |a|).realSpectralRadius) / (r + 1)) ≤
        z - r * (A.map fun a => |a|).realSpectralRadius := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hle hr]
  · rw [opNorm_l1_diagonal_eq_opNorm_map_abs hη]
    exact realSpectralRadius_le_opNorm _ _

/-! ### Activation functions as proximal operators -/

/-- **Multiplier of an elementwise proximal operator**: if `φᵢ = prox_{Rᵢ}` with each `Rᵢ` closed
convex proper, then `[0, D; D, -2D]` is an incremental multiplier matrix for the elementwise map,
for every diagonal `D ⪰ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.1 (iii). -/
@[blueprint "ctds:ex:proximal-activations:elementwise:multiplier"
  (title := "Multiplier of an elementwise proximal operator")
  (latexEnv := "lemma")
  (statement := /-- If $\varphi_i = \operatorname{prox}_{R_i}$ (\cref{ctds:eq:prox-definition},
    $\gamma = 1$) for proper, lower semicontinuous, convex $R_i$, then for every
    $d \in \mathbb{R}^n_{\ge 0}$ the matrix
    $\begin{bmatrix} 0 & [d] \\ [d] & -2[d] \end{bmatrix}$ is an incremental multiplier matrix
    (\cref{ctds:def:imm-vector}) for the elementwise map $\Phi$ (\cref{def:elementwiseMap}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.1 (iii). -/)
  (proof := /-- Each $\varphi_i$ is $(0, 1)$ slope-restricted
    (\cref{ctds:ex:proximal-activations:scalar}), hence weakly increasing and $1$-Lipschitz
    (\cref{ctds:fact:activation-classes:slope}); apply \cref{ctds:lemma:imm-elementwise:iii}. -/)]
theorem isIncrMultiplier_elementwiseMap_prox {n : ℕ} {R : Fin n → ℝ → EReal}
    (hR : ∀ i, IsClosedConvexProper (R i)) {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    Lure.IsIncrMultiplier (fromBlocks 0 (diagonal d) (diagonal d) ((-2 : ℝ) • diagonal d))
      (elementwiseMap fun i => prox 1 (R i)) := by
  have h : ∀ i, SlopeRestricted 0 1 (prox 1 (R i)) := fun i =>
    slopeRestricted_zero_one_iff_exists_prox.2 ⟨R i, hR i, rfl⟩
  exact Lure.isIncrMultiplier_elementwise_lipschitz_monotone
    (fun i => (slopeRestricted_zero_one_iff.1 (h i)).2)
    (fun i => (slopeRestricted_zero_one_iff.1 (h i)).1) hd

/-! ### Firing-rate networks as proximal gradient dynamics -/

/-- **Gradient of the firing-rate cost**: for symmetric `A`, on Euclidean space the gradient of
`E(x) = ½ xᵀ (I - A) x - uᵀ x` is `(I - A) x - u`. -/
@[blueprint "lem:hasGradientAt-firingRateCost"
  (title := "Gradient of the firing-rate cost")
  (latexEnv := "lemma")
  (statement := /-- Let $A = A^\top$ and $u \in \mathbb{R}^n$.  On $\mathbb{R}^n$ with the
    Euclidean inner product, the cost $\mathcal{E}$ of
    \cref{ctds:ex:firing-rate-proximal-gradient:cost} has gradient
    $\nabla \mathcal{E}(x) = (I_n - A) x - u$. -/)
  (proof := /-- Differentiate $\frac12 \langle x, (I_n - A) x \rangle - \langle u, x \rangle$
    by the product rule and use the symmetry of $I_n - A$. -/)]
theorem hasGradientAt_firingRateCost {A : Matrix ι ι ℝ} (hA : Aᵀ = A) (u : ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    HasGradientAt (fun z : EuclideanSpace ℝ ι => firingRateCost A u z.ofLp)
      (WithLp.toLp 2 ((1 - A) *ᵥ x.ofLp - u)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  set T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (1 - A)
  have h1 := (hasFDerivAt_id x).inner ℝ (T.hasFDerivAt (x := x))
  have h2 := (innerSL ℝ (WithLp.toLp 2 u : EuclideanSpace ℝ ι)).hasFDerivAt (x := x)
  have h := (h1.mul_const (1 / 2 : ℝ)).sub h2
  have hT : ∀ a b : EuclideanSpace ℝ ι, inner ℝ a (T b) = a.ofLp ⬝ᵥ ((1 - A) *ᵥ b.ofLp) :=
    fun a b => by
      simp [T, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, sub_mulVec,
        dotProduct_sub]
  have hu : ∀ a : EuclideanSpace ℝ ι, innerSL ℝ (WithLp.toLp 2 u : EuclideanSpace ℝ ι) a =
      u ⬝ᵥ a.ofLp :=
    fun a => by simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hf : (fun z : EuclideanSpace ℝ ι => firingRateCost A u z.ofLp) =
      fun z => inner ℝ (id z) (T z) * (1 / 2) -
        innerSL ℝ (WithLp.toLp 2 u : EuclideanSpace ℝ ι) z := by
    funext z
    rw [id_eq, hT, hu, firingRateCost]
    ring
  rw [hf]
  refine h.congr_fderiv ?_
  ext v
  have hs : ∀ a b : ι → ℝ, a ⬝ᵥ ((1 - A) *ᵥ b) = b ⬝ᵥ ((1 - A) *ᵥ a) := fun a b => by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_sub, transpose_one, hA,
      dotProduct_comm]
  have hd : inner ℝ v (WithLp.toLp 2 ((1 - A) *ᵥ x.ofLp - u) : EuclideanSpace ℝ ι) =
      v.ofLp ⬝ᵥ ((1 - A) *ᵥ x.ofLp) - u ⬝ᵥ v.ofLp := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_sub, dotProduct_comm]
  simp only [one_div, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    fderivInnerCLM_apply, smul_eq_mul, id_eq, InnerProductSpace.toDual_apply_apply]
  rw [hT, hT, hu, real_inner_comm, hd, hs x.ofLp]
  ring

/-- **The firing-rate cost is convex** when `A = Aᵀ ⪯ I`. -/
@[blueprint "lem:convexOn-firingRateCost"
  (title := "Convexity of the firing-rate cost")
  (latexEnv := "lemma")
  (statement := /-- If $A = A^\top$ and $I_n - A \succeq 0$, the cost $\mathcal{E}$ of
    \cref{ctds:ex:firing-rate-proximal-gradient:cost} is convex on $\mathbb{R}^n$. -/)
  (proof := /-- For $a + b = 1$, $a, b \ge 0$, the convexity gap
    $a \mathcal{E}(x) + b \mathcal{E}(y) - \mathcal{E}(a x + b y)$ equals
    $\frac{ab}{2} (x - y)^\top (I_n - A) (x - y) \ge 0$. -/)]
theorem convexOn_firingRateCost {A : Matrix ι ι ℝ} (hA : Aᵀ = A) (hAI : (1 - A).PosSemidef)
    (u : ι → ℝ) : ConvexOn ℝ univ (firingRateCost A u) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  set P := 1 - A
  have hP : Pᵀ = P := by simp [P, hA]
  have hs : ∀ v w : ι → ℝ, v ⬝ᵥ (P *ᵥ w) = w ⬝ᵥ (P *ᵥ v) := fun v w => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hP, dotProduct_comm]
  have hpsd : 0 ≤ (x - y) ⬝ᵥ (P *ᵥ (x - y)) := by
    simpa using hAI.dotProduct_mulVec_nonneg (x - y)
  simp only [firingRateCost, smul_eq_mul]
  have e : (a • x + b • y) ⬝ᵥ (P *ᵥ (a • x + b • y)) =
      a * a * (x ⬝ᵥ (P *ᵥ x)) + 2 * a * b * (x ⬝ᵥ (P *ᵥ y)) + b * b * (y ⬝ᵥ (P *ᵥ y)) := by
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, hs y x]
    ring
  have e2 : (x - y) ⬝ᵥ (P *ᵥ (x - y)) =
      x ⬝ᵥ (P *ᵥ x) - 2 * (x ⬝ᵥ (P *ᵥ y)) + y ⬝ᵥ (P *ᵥ y) := by
    simp only [mulVec_sub, dotProduct_sub, sub_dotProduct, hs y x]
    ring
  have e3 : u ⬝ᵥ (a • x + b • y) = a * (u ⬝ᵥ x) + b * (u ⬝ᵥ y) := by
    simp [dotProduct_add, dotProduct_smul]
  rw [e, e3]
  obtain rfl : b = 1 - a := by linarith
  nlinarith [mul_nonneg ha hb]

/-- **The firing-rate cost is strictly convex** when `A = Aᵀ ≺ I`. -/
@[blueprint "lem:strictConvexOn-firingRateCost"
  (title := "Strict convexity of the firing-rate cost")
  (latexEnv := "lemma")
  (statement := /-- If $A = A^\top$ and $I_n - A \succ 0$, the cost $\mathcal{E}$ of
    \cref{ctds:ex:firing-rate-proximal-gradient:cost} is strictly convex on $\mathbb{R}^n$. -/)
  (proof := /-- The convexity gap at $a x + b y$, $a, b > 0$, $a + b = 1$, equals
    $\frac{ab}{2} (x - y)^\top (I_n - A) (x - y)$, which is positive for $x \ne y$. -/)]
theorem strictConvexOn_firingRateCost {A : Matrix ι ι ℝ} (hA : Aᵀ = A) (hAI : (1 - A).PosDef)
    (u : ι → ℝ) : StrictConvexOn ℝ univ (firingRateCost A u) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  set P := 1 - A
  have hP : Pᵀ = P := by simp [P, hA]
  have hs : ∀ v w : ι → ℝ, v ⬝ᵥ (P *ᵥ w) = w ⬝ᵥ (P *ᵥ v) := fun v w => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hP, dotProduct_comm]
  have hpd : 0 < (x - y) ⬝ᵥ (P *ᵥ (x - y)) := by
    simpa using hAI.dotProduct_mulVec_pos (sub_ne_zero.2 hxy)
  simp only [firingRateCost, smul_eq_mul]
  have e : (a • x + b • y) ⬝ᵥ (P *ᵥ (a • x + b • y)) =
      a * a * (x ⬝ᵥ (P *ᵥ x)) + 2 * a * b * (x ⬝ᵥ (P *ᵥ y)) + b * b * (y ⬝ᵥ (P *ᵥ y)) := by
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, hs y x]
    ring
  have e2 : (x - y) ⬝ᵥ (P *ᵥ (x - y)) =
      x ⬝ᵥ (P *ᵥ x) - 2 * (x ⬝ᵥ (P *ᵥ y)) + y ⬝ᵥ (P *ᵥ y) := by
    simp only [mulVec_sub, dotProduct_sub, sub_dotProduct, hs y x]
    ring
  have e3 : u ⬝ᵥ (a • x + b • y) = a * (u ⬝ᵥ x) + b * (u ⬝ᵥ y) := by
    simp [dotProduct_add, dotProduct_smul]
  rw [e, e3]
  obtain rfl : b = 1 - a := by linarith
  nlinarith [mul_pos ha hb]

open scoped RealInnerProductSpace in
/-- **The firing-rate cost plus a closed convex proper function has a minimizer** when
`I - A ≻ 0`. -/
@[blueprint "lem:exists-isMinOn-firingRateCost-add"
  (title := "Existence of a minimizer of the firing-rate cost plus a convex function")
  (latexEnv := "lemma")
  (statement := /-- If $I_n - A \succ 0$ and $R : \mathbb{R}^n \to \mathbb{R} \cup \{+\infty\}$
    is proper, lower semicontinuous and convex, then $\mathcal{E} + R$, with $\mathcal{E}$ of
    \cref{ctds:ex:firing-rate-proximal-gradient:cost}, attains its minimum on $\mathbb{R}^n$. -/)
  (proof := /-- Let $\nu > 0$ bound $x^\top (I_n - A) x \ge \nu \|x\|_2^2$ and let
    $p = \operatorname{prox}_R(0)$, so that $-p \in \partial R(p)$ and
    $R(y) \ge R(p) - \langle p, y - p \rangle$.  Hence
    $\mathcal{E}(y) + R(y) \ge \frac{\nu}{2} \|y\|_2^2 - (\|u\|_2 + \|p\|_2) \|y\|_2 + c$, so the
    sublevel set $\{\mathcal{E} + R \le \mathcal{E}(p) + R(p)\}$ is bounded; it is closed since
    $\mathcal{E} + R$ is lower semicontinuous, hence compact and nonempty.  A lower semicontinuous
    function attains its minimum on it, and this minimum is global. -/)]
theorem exists_isMinOn_firingRateCost_add {A : Matrix ι ι ℝ} (hAI : (1 - A).PosDef)
    {R : EuclideanSpace ℝ ι → EReal} (hR : IsClosedConvexProper R) (u : ι → ℝ) :
    ∃ x, IsMinOn (fun z : EuclideanSpace ℝ ι => (firingRateCost A u z.ofLp : EReal) + R z)
      univ x := by
  set E : EuclideanSpace ℝ ι → ℝ := fun z => firingRateCost A u z.ofLp
  set F : EuclideanSpace ℝ ι → EReal := fun z => (E z : EReal) + R z
  -- a uniform lower bound `ν ‖y‖² ≤ yᵀ (I - A) y`
  obtain ⟨ν, hν, hνP⟩ : ∃ ν > 0, ∀ y : ι → ℝ, ν * (y ⬝ᵥ y) ≤ y ⬝ᵥ ((1 - A) *ᵥ y) := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, one_pos, fun y => by simp [dotProduct]⟩
    · refine ⟨lambdaMin (1 - A), lambdaMin_pos hAI, fun y => ?_⟩
      have h₁ := (Matrix.le_iff.1 (lambdaMin_smul_one_le hAI.isHermitian)).dotProduct_mulVec_nonneg
        y
      simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul] at h₁
      rw [sub_mulVec, one_mulVec, dotProduct_sub]
      linarith
  -- an affine minorant of `R` at the proximal point `p` of `0`
  set p := prox 1 R 0
  have hsub := (eq_prox_iff hR one_pos (v := 0) (z := p)).1 rfl
  have hpdom := prox_mem hR one_pos (0 : EuclideanSpace ℝ ι)
  set r := (R p).toReal
  have hRp : R p = r := (EReal.coe_toReal hpdom.ne (hR.isProper.bot_lt p).ne').symm
  have hmin : ∀ y, ((r - ⟪p, y⟫ + ‖p‖ ^ 2 : ℝ) : EReal) ≤ R y := fun y => by
    have h := hsub y
    rw [hRp, ← EReal.coe_add] at h
    refine le_trans (le_of_eq ?_) h
    congr 1
    rw [inv_one, one_smul, zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq]
    ring
  -- the quadratic growth of `E`
  set uE : EuclideanSpace ℝ ι := WithLp.toLp 2 u
  have hE : ∀ y : EuclideanSpace ℝ ι, ν / 2 * ‖y‖ ^ 2 - ‖uE‖ * ‖y‖ ≤ E y := fun y => by
    have h1 := hνP y.ofLp
    have h2 : y.ofLp ⬝ᵥ y.ofLp = ‖y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp
    have h3 : u ⬝ᵥ y.ofLp ≤ ‖uE‖ * ‖y‖ := by
      have := real_inner_le_norm uE y
      rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at this
    simp only [E, firingRateCost]
    rw [h2] at h1
    nlinarith
  -- `F` is lower semicontinuous
  have hEc : Continuous E := by
    simp only [E, firingRateCost]
    fun_prop
  have hFl : LowerSemicontinuous F :=
    LowerSemicontinuous.add' (continuous_coe_real_ereal.comp hEc).lowerSemicontinuous
      hR.lowerSemicontinuous fun z => EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _))
        (Or.inl (EReal.coe_ne_bot _))
  -- the sublevel set `K = {F ≤ F p}` is compact
  set M := E p + r
  have hFp : F p = M := by simp only [F, M, hRp, EReal.coe_add]
  set b := ‖uE‖ + ‖p‖
  set ρ := max 1 (2 * (b + |M - r - ‖p‖ ^ 2|) / ν)
  set K := F ⁻¹' Iic (F p)
  have hpK : p ∈ K := by simp [K]
  have hKb : K ⊆ Metric.closedBall 0 ρ := fun y hy => by
    have hy' : F y ≤ M := hFp ▸ hy
    have hlow : ((E y + (r - ⟪p, y⟫ + ‖p‖ ^ 2) : ℝ) : EReal) ≤ F y := by
      rw [EReal.coe_add]
      exact add_le_add_right (hmin y) _
    have hreal : E y + (r - ⟪p, y⟫ + ‖p‖ ^ 2) ≤ M := EReal.coe_le_coe_iff.1 (hlow.trans hy')
    have hpy : ⟪p, y⟫ ≤ ‖p‖ * ‖y‖ := real_inner_le_norm p y
    have hq : ν / 2 * ‖y‖ ^ 2 - b * ‖y‖ ≤ |M - r - ‖p‖ ^ 2| := by
      have := hE y
      have := le_abs_self (M - r - ‖p‖ ^ 2)
      nlinarith
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases ht : ‖y‖ ≤ 1
    · exact ht.trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      rw [le_div_iff₀ hν]
      push Not at ht
      nlinarith [abs_nonneg (M - r - ‖p‖ ^ 2), norm_nonneg y]
  have hK : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded (hFl.isClosed_preimage (F p))
      (Metric.isBounded_closedBall.subset hKb)
  obtain ⟨x, hxK, hx⟩ :=
    (hFl.lowerSemicontinuousOn K).exists_isMinOn ⟨p, hpK⟩ hK
  refine ⟨x, fun z _ => ?_⟩
  by_cases hz : z ∈ K
  · exact hx hz
  · exact (hx hpK).trans (not_le.1 fun h => hz (by simpa [K] using h)).le

/-- **Firing-rate networks are proximal gradient dynamics**: with `C = I`, a symmetric `A` and
`φᵢ = prox_{Rᵢ}`, the firing-rate field is the proximal gradient field of `E + R`,
`R(x) = Σᵢ Rᵢ(xᵢ)`, with step `γ = 1`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.2 (i). -/
@[blueprint "ctds:ex:firing-rate-proximal-gradient:flow"
  (title := "Firing-rate networks as proximal gradient dynamics")
  (latexEnv := "lemma")
  (statement := /-- Let $A = A^\top$, $u \in \mathbb{R}^n$ and $\varphi_i =
    \operatorname{prox}_{R_i}$ for proper, lower semicontinuous, convex $R_i$.  On
    $\mathbb{R}^n$ with the Euclidean norm, the firing-rate field
    $-x + \Phi(A x + u)$ (\cref{ctds:eq:firing-rate}, $C = I_n$) is the proximal gradient field
    (\cref{ctds:eq:proximal-gradient-dynamics}) with $\gamma = 1$ of $\mathcal{E} + R$, with
    $\mathcal{E}$ of \cref{ctds:ex:firing-rate-proximal-gradient:cost} and
    $R(x) = \sum_i R_i(x_i)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.2 (i). -/)
  (proof := /-- $\nabla \mathcal{E}(x) = (I_n - A) x - u$, so $x - \nabla \mathcal{E}(x) = A x + u$,
    and $\operatorname{prox}_R = \Phi$ (\cref{ctds:ex:proximal-activations:elementwise}). -/)]
theorem firingRateField_eq_proximalGradientField {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : Aᵀ = A) {R : Fin n → ℝ → EReal} (hR : ∀ i, IsClosedConvexProper (R i))
    (u : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    WithLp.toLp 2 (firingRateField 1 A (fun i => prox 1 (R i)) u (WithLp.ofLp x)) =
      proximalGradientField 1 (fun z : EuclideanSpace ℝ (Fin n) => firingRateCost A u z.ofLp)
        (fun z : EuclideanSpace ℝ (Fin n) => ∑ i, R i (z i)) x := by
  rw [proximalGradientField, (hasGradientAt_firingRateCost hA u x).gradient]
  ext i
  rw [PiLp.add_apply, prox_separable_apply (E := fun _ : Fin n => ℝ) hR one_pos]
  simp [firingRateField, firingRateMap, sub_mulVec]
  ring_nf

/-- **Equilibria of firing-rate networks are minimizers**: with `C = I`, `A = Aᵀ ⪯ I` and
`φᵢ = prox_{Rᵢ}`, the equilibria are the minimizers of `E + R`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.2 (ii). -/
@[blueprint "ctds:ex:firing-rate-proximal-gradient:equilibria"
  (title := "Equilibria of firing-rate networks are minimizers")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:ex:firing-rate-proximal-gradient:flow}, with
    moreover $A \preceq I_n$, a point $x$ is an equilibrium of the firing-rate model if and only
    if it minimizes $\mathcal{E} + R$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.2 (ii). -/)
  (proof := /-- $\mathcal{E}$ is convex since $I_n - A \succeq 0$; the equilibria of proximal
    gradient dynamics are the minimizers
    (\cref{ctds:prop:proximal-gradient-basics:iii:fixed-points}). -/)]
theorem firingRateField_eq_zero_iff_isMinOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : Aᵀ = A) (hAI : (1 - A).PosSemidef) {R : ι → ℝ → EReal}
    (hR : ∀ i, IsClosedConvexProper (R i)) (u x : ι → ℝ) :
    firingRateField 1 A (fun i => prox 1 (R i)) u x = 0 ↔
      IsMinOn (fun z => (firingRateCost A u z : EReal) + ∑ i, R i (z i)) univ x := by
  have hRs := isClosedConvexProper_separable (E := fun _ : ι => ℝ) hR
  have hE : ConvexOn ℝ univ fun z : EuclideanSpace ℝ ι => firingRateCost A u z.ofLp :=
    (convexOn_firingRateCost hA hAI u).comp_linearMap
      (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap
  have key := proximalGradientField_eq_zero_iff_isMinOn hRs one_pos
    (hE.subset (subset_univ _) hRs.isConvex.convex_effectiveDomain)
    (hasGradientAt_firingRateCost hA u (WithLp.toLp 2 x)).differentiableAt
  -- the proximal gradient field is the firing-rate field, read in Euclidean coordinates
  have hF : proximalGradientField 1 (fun z : EuclideanSpace ℝ ι => firingRateCost A u z.ofLp)
      (fun z : EuclideanSpace ℝ ι => ∑ i, R i (z i)) (WithLp.toLp 2 x) =
      WithLp.toLp 2 (firingRateField 1 A (fun i => prox 1 (R i)) u x) := by
    rw [proximalGradientField, (hasGradientAt_firingRateCost hA u _).gradient]
    ext i
    rw [PiLp.add_apply, prox_separable_apply (E := fun _ : ι => ℝ) hR one_pos]
    simp [firingRateField, firingRateMap, sub_mulVec]
    ring_nf
  rw [hF] at key
  rw [← (WithLp.toLp_injective 2).eq_iff, WithLp.toLp_zero, key]
  exact ⟨fun h z _ => h (mem_univ (WithLp.toLp 2 z)), fun h z _ => h (mem_univ z.ofLp)⟩

/-- **Unique equilibrium**: with `C = I`, `A = Aᵀ ≺ I` and `φᵢ = prox_{Rᵢ}`, the firing-rate model
has exactly one equilibrium.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.2 (ii). -/
@[blueprint "ctds:ex:firing-rate-proximal-gradient:equilibria:unique"
  (title := "Unique equilibrium of a firing-rate network")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:ex:firing-rate-proximal-gradient:flow}, if
    $A \prec I_n$, the firing-rate model has a unique equilibrium.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.2 (ii). -/)
  (proof := /-- $\mathcal{E} + R$ is strongly convex, so it has exactly one minimizer;
    apply \cref{ctds:ex:firing-rate-proximal-gradient:equilibria}. -/)]
theorem existsUnique_firingRateField_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : Aᵀ = A) (hAI : (1 - A).PosDef) {R : ι → ℝ → EReal}
    (hR : ∀ i, IsClosedConvexProper (R i)) (u : ι → ℝ) :
    ∃! x, firingRateField 1 A (fun i => prox 1 (R i)) u x = 0 := by
  have hRs := isClosedConvexProper_separable (E := fun _ : ι => ℝ) hR
  obtain ⟨x, hx⟩ := exists_isMinOn_firingRateCost_add hAI hRs u
  have hE : ConvexOn ℝ univ fun z : EuclideanSpace ℝ ι => firingRateCost A u z.ofLp :=
    (convexOn_firingRateCost hA hAI.posSemidef u).comp_linearMap
      (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap
  have hS : StrictConvexOn ℝ univ fun z : EuclideanSpace ℝ ι => firingRateCost A u z.ofLp :=
    ⟨convex_univ, fun a _ b _ hab s t hs ht hst => by
      simpa using (strictConvexOn_firingRateCost hA hAI u).2 (mem_univ a.ofLp) (mem_univ b.ofLp)
        (fun h => hab (WithLp.ofLp_injective 2 h)) hs ht hst⟩
  have hsing := ProximalGradient.setOf_isMinOn_eq_singleton_of_strictConvexOn hRs.isConvex
    hRs.isProper hE (Or.inl hS) hx
  have hiff := firingRateField_eq_zero_iff_isMinOn hA hAI.posSemidef hR u
  refine ⟨x.ofLp, (hiff _).2 fun z _ => hx (mem_univ (WithLp.toLp 2 z)), fun y hy => ?_⟩
  have hy' : WithLp.toLp 2 y ∈
      {x | IsMinOn (fun z : EuclideanSpace ℝ ι => (firingRateCost A u z.ofLp : EReal) +
        ∑ i, R i (z i)) univ x} := fun z _ => (hiff y).1 hy (mem_univ z.ofLp)
  rw [hsing, mem_singleton_iff] at hy'
  rw [← hy']

/-- **ReLU networks solve nonnegative quadratic programs**: with `C = I`, `A = Aᵀ ⪯ I` and the
ReLU, the equilibria are the minimizers of `E` over `x ≥ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.2 (iii). -/
@[blueprint "ctds:ex:firing-rate-proximal-gradient:examples:relu"
  (title := "ReLU firing-rate networks and nonnegative quadratic programs")
  (latexEnv := "lemma")
  (statement := /-- Let $A = A^\top \preceq I_n$.  The equilibria of $\dot x = -x +
    \operatorname{relu}(A x + u)$ (\cref{def:relu}) are the minimizers of $\mathcal{E}$
    (\cref{ctds:eq:firing-rate}, \cref{ctds:ex:firing-rate-proximal-gradient:cost}) over
    $\mathbb{R}^n_{\ge 0}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.2 (iii). -/)
  (proof := /-- $\operatorname{relu} = \operatorname{prox}_{\iota_{\mathbb{R}_{\ge 0}}}$
    (\cref{ctds:ex:proximal-activations:catalog:relu}); apply
    \cref{ctds:ex:firing-rate-proximal-gradient:equilibria}. -/)]
theorem firingRateField_relu_eq_zero_iff {A : Matrix ι ι ℝ} (hA : Aᵀ = A)
    (hAI : (1 - A).PosSemidef) (u x : ι → ℝ) :
    firingRateField 1 A (fun _ => relu) u x = 0 ↔
      x ∈ {z | ∀ i, 0 ≤ z i} ∧ IsMinOn (firingRateCost A u) {z | ∀ i, 0 ≤ z i} x := by
  have hR : ∀ _ : ι, IsClosedConvexProper (Ici (0 : ℝ)).convexIndicator := fun _ =>
    isClosedConvexProper_convexIndicator ⟨0, mem_Ici.2 le_rfl⟩ (convex_Ici 0) isClosed_Ici
  have e : (fun _ : ι => relu) = fun _ => prox 1 (Ici (0 : ℝ)).convexIndicator := by
    rw [prox_convexIndicator_Ici_eq_relu]
  rw [e, firingRateField_eq_zero_iff_isMinOn hA hAI hR]
  -- the sum of the indicators is the indicator of the orthant
  have hin : ∀ z : ι → ℝ, (∀ i, 0 ≤ z i) → ∑ i, (Ici (0 : ℝ)).convexIndicator (z i) = 0 :=
    fun z hz => Finset.sum_eq_zero fun i _ => Set.convexIndicator_of_mem (mem_Ici.2 (hz i))
  have hout : ∀ z : ι → ℝ, ¬ (∀ i, 0 ≤ z i) → ∑ i, (Ici (0 : ℝ)).convexIndicator (z i) = ⊤ := by
    intro z hz
    push Not at hz
    obtain ⟨i, hi⟩ := hz
    refine top_le_iff.1 ?_
    rw [← Set.convexIndicator_of_notMem (show z i ∉ Ici (0 : ℝ) from fun h => (not_le.2 hi) h)]
    refine Finset.single_le_sum (f := fun j => (Ici (0 : ℝ)).convexIndicator (z j))
      (fun j _ => ?_) (Finset.mem_univ i)
    by_cases hj : z j ∈ Ici (0 : ℝ)
    · rw [Set.convexIndicator_of_mem hj]
    · rw [Set.convexIndicator_of_notMem hj]
      exact le_top
  constructor
  · intro h
    have hx : ∀ i, 0 ≤ x i := by
      by_contra hx
      have h0 := h (mem_univ 0)
      simp only [mem_ofPred_eq, hout x hx, EReal.coe_add_top, hin 0 fun _ => le_rfl,
        add_zero, top_le_iff, EReal.coe_ne_top] at h0
    refine ⟨hx, fun z hz => ?_⟩
    have hzx := h (mem_univ z)
    simp only [mem_ofPred_eq, hin x hx, hin z hz, add_zero, EReal.coe_le_coe_iff] at hzx
    exact hzx
  · rintro ⟨hx, hmin⟩ z _
    change (firingRateCost A u x : EReal) + _ ≤ (firingRateCost A u z : EReal) + _
    by_cases hz : ∀ i, 0 ≤ z i
    · rw [hin x hx, hin z hz, add_zero, add_zero, EReal.coe_le_coe_iff]
      exact hmin hz
    · rw [hout z hz, EReal.coe_add_top]
      exact le_top

/-- **Soft-thresholding networks solve the LASSO**: with `C = I`, `A = Aᵀ ⪯ I` and `soft_λ`,
`λ > 0`, the equilibria are the minimizers of `E(x) + λ ‖x‖₁`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.2 (iii). -/
@[blueprint "ctds:ex:firing-rate-proximal-gradient:examples:soft"
  (title := "Soft-thresholding firing-rate networks and the LASSO")
  (latexEnv := "lemma")
  (statement := /-- Let $A = A^\top \preceq I_n$ and $\lambda > 0$.  The equilibria of
    $\dot x = -x + \operatorname{soft}_\lambda(A x + u)$ (\cref{ctds:eq:soft-thresholding}) are
    the minimizers of $\mathcal{E}(x) + \lambda \|x\|_1$
    (\cref{ctds:ex:firing-rate-proximal-gradient:cost}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.2 (iii). -/)
  (proof := /-- $\operatorname{soft}_\lambda = \operatorname{prox}_{\lambda |\cdot|}$
    (\cref{ctds:table:prox-catalog:l1}); apply
    \cref{ctds:ex:firing-rate-proximal-gradient:equilibria}. -/)]
theorem firingRateField_softThreshold_eq_zero_iff {A : Matrix ι ι ℝ} (hA : Aᵀ = A)
    (hAI : (1 - A).PosSemidef) {lam : ℝ} (hlam : 0 < lam) (u x : ι → ℝ) :
    firingRateField 1 A (fun _ => softThreshold lam) u x = 0 ↔
      IsMinOn (fun z => firingRateCost A u z + lam * ∑ i, |z i|) univ x := by
  have hR : ∀ _ : ι, IsClosedConvexProper fun t : ℝ => ((lam * ‖t‖ : ℝ) : EReal) := fun _ =>
    isClosedConvexProper_mul_norm (E := ℝ) hlam.le
  have e : (fun _ : ι => softThreshold lam) =
      fun _ => prox 1 fun t : ℝ => ((lam * ‖t‖ : ℝ) : EReal) := by
    funext _ s
    rw [prox_mul_norm hlam.le one_pos, softThreshold, smul_eq_mul, Real.norm_eq_abs, one_mul]
    rcases lt_trichotomy s 0 with h | h | h
    · rw [Real.sign_of_neg h, abs_of_neg h,
        show max (1 - lam / -s) 0 * s = -(max (1 - lam / -s) 0 * -s) by ring,
        max_mul_of_nonneg _ _ (neg_nonneg.2 h.le), zero_mul, sub_mul, one_mul,
        div_mul_cancel₀ _ (neg_ne_zero.2 h.ne), neg_one_mul]
    · simp [h]
    · rw [Real.sign_of_pos h, abs_of_pos h, max_mul_of_nonneg _ _ h.le, zero_mul, sub_mul,
        one_mul, div_mul_cancel₀ _ h.ne', one_mul]
  rw [e, firingRateField_eq_zero_iff_isMinOn hA hAI hR]
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, mem_univ, forall_const,
    Real.norm_eq_abs, ← EReal.coe_finsetSum, ← EReal.coe_add, EReal.coe_le_coe_iff,
    Finset.mul_sum]

/-- **Least squares**: with `A = I - HᵀH` and `u = Hᵀb`, the cost is
`E(x) = ½ ‖Hx - b‖₂² - ½ ‖b‖₂²`, so the problems of the examples are nonnegative least squares
and the LASSO.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.2 (iii). -/
@[blueprint "ctds:ex:firing-rate-proximal-gradient:examples:least-squares"
  (title := "Least squares costs")
  (latexEnv := "lemma")
  (statement := /-- For $H \in \mathbb{R}^{m \times n}$ and $b \in \mathbb{R}^m$, with
    $A = I_n - H^\top H$ and $u = H^\top b$, the cost of
    \cref{ctds:ex:firing-rate-proximal-gradient:cost} is
    $\mathcal{E}(x) = \frac12 \|Hx - b\|_2^2 - \frac12 \|b\|_2^2$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.2 (iii). -/)
  (proof := /-- Expand $\|Hx - b\|_2^2 = x^\top H^\top H x - 2 b^\top H x + \|b\|_2^2$. -/)]
theorem firingRateCost_leastSquares {m : Type*} [Fintype m] (H : Matrix m ι ℝ) (b : m → ℝ)
    (x : ι → ℝ) :
    firingRateCost (1 - Hᵀ * H) (Hᵀ *ᵥ b) x =
      (H *ᵥ x - b) ⬝ᵥ (H *ᵥ x - b) / 2 - b ⬝ᵥ b / 2 := by
  have h1 : x ⬝ᵥ ((Hᵀ * H) *ᵥ x) = (H *ᵥ x) ⬝ᵥ (H *ᵥ x) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have h2 : (Hᵀ *ᵥ b) ⬝ᵥ x = b ⬝ᵥ (H *ᵥ x) := by
    rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose,
      dotProduct_comm]
  simp only [firingRateCost, sub_sub_cancel, h1, h2, sub_dotProduct, dotProduct_sub,
    dotProduct_comm (H *ᵥ x) b]
  ring

end Neural
