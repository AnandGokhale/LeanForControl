/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import ControlLib.MatrixAlgebra.Metzler
public import Architect
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Jacobian matrices

A map `F : ℝⁿ → ℝⁿ`, on `n → ℝ`, has Jacobian matrix `A` at `x` when its derivative there is
`v ↦ A v`.

* `Matrix.toCLM` — a matrix as a continuous linear map on `n → ℝ`.
* `HasJacobianAt F A x` — `F` is differentiable at `x` with Jacobian matrix `A`.
* `hasJacobianAt_mulVec_add`, `HasJacobianAt.sum`, `HasJacobianAt.const_smul` — the Jacobian of
  an affine map, of a finite sum of maps and of a scaled map.
* `integral_kamke_muller_of_isMetzler` — on a convex set, a map with Metzler Jacobians satisfies
  the Kamke–Müller condition: `y ≤ x` and `yᵢ = xᵢ` give `F(y)ᵢ ≤ F(x)ᵢ`.
-/

@[expose] public section

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix `A` as a continuous linear map on `n → ℝ`, `x ↦ A x`. -/
noncomputable def Matrix.toCLM (A : Matrix n n ℝ) : (n → ℝ) →L[ℝ] (n → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' A)

@[simp] lemma Matrix.toCLM_apply (A : Matrix n n ℝ) (x : n → ℝ) : A.toCLM x = A *ᵥ x := rfl

/-- The matrix of `A.toCLM`, as a linear map, is `A`. -/
@[simp]
theorem LinearMap.toMatrix'_toCLM (A : Matrix n n ℝ) :
    LinearMap.toMatrix' (A.toCLM : (n → ℝ) →ₗ[ℝ] n → ℝ) = A := by
  rw [Matrix.toCLM, LinearMap.coe_toContinuousLinearMap, LinearMap.toMatrix'_toLin']

/-- **Jacobian matrix**: `F` is differentiable at `x` with Jacobian matrix `A`, that is,
with derivative `v ↦ A v`. -/
@[blueprint "def:hasJacobianAt"
  (title := "Jacobian matrix")
  (statement := /-- A map $F : \mathbb{R}^n \to \mathbb{R}^n$ has Jacobian matrix
    $A \in \mathbb{R}^{n \times n}$ at $x$ if it is differentiable at $x$ with derivative
    $DF(x) v = A v$. -/)]
abbrev HasJacobianAt (F : (n → ℝ) → n → ℝ) (A : Matrix n n ℝ) (x : n → ℝ) : Prop :=
  HasFDerivAt F A.toCLM x

/-- The affine map `z ↦ A z + c` has Jacobian `A`. -/
@[blueprint "lem:hasJacobianAt-mulVec-add"
  (title := "The Jacobian of an affine map")
  (latexEnv := "lemma")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$ and $c \in \mathbb{R}^n$, the map
    $z \mapsto Az + c$ has Jacobian $A$ (\cref{def:hasJacobianAt}) at every
    $x \in \mathbb{R}^n$. -/)
  (proof := /-- A linear map is its own derivative, and adding a constant does not change the
    derivative. -/)]
theorem hasJacobianAt_mulVec_add
    (A : Matrix n n ℝ)
    (c x : n → ℝ) :
    HasJacobianAt (fun z ↦ A *ᵥ z + c) A x :=
  A.toCLM.hasFDerivAt.add_const c

/-- A finite sum of maps with Jacobians `Jᵢ` at `x` has the Jacobian `Σᵢ Jᵢ` at `x`. -/
@[blueprint "lem:hasJacobianAt-sum"
  (title := "Jacobian of a finite sum of maps")
  (latexEnv := "lemma")
  (statement := /-- Let $s$ be a finite index set. If each $F_i : \mathbb{R}^d \to \mathbb{R}^d$,
    $i \in s$, has the Jacobian $J_i$ at $x$ (\cref{def:hasJacobianAt}), then
    $u \mapsto \sum_{i \in s} F_i(u)$ has the Jacobian $\sum_{i \in s} J_i$ at $x$. -/)
  (proof := /-- The derivative of a sum is the sum of the derivatives, and
    $\bigl(\sum_i J_i\bigr) v = \sum_i J_i v$. -/)]
theorem HasJacobianAt.sum {α : Type*} {s : Finset α} {F : α → (n → ℝ) → n → ℝ}
    {J : α → Matrix n n ℝ} {x : n → ℝ} (hF : ∀ i ∈ s, HasJacobianAt (F i) (J i) x) :
    HasJacobianAt (fun u ↦ ∑ i ∈ s, F i u) (∑ i ∈ s, J i) x := by
  refine (HasFDerivAt.fun_sum hF).congr_fderiv ?_
  ext v j
  simp only [FunLike.coe_sum, Finset.sum_apply, toCLM_apply, sum_mulVec]

/-- A map with the Jacobian `A` at `x`, scaled by `r`, has the Jacobian `r A` at `x`. -/
@[blueprint "lem:hasJacobianAt-const-smul"
  (title := "Jacobian of a scaled map")
  (latexEnv := "lemma")
  (statement := /-- If $F : \mathbb{R}^d \to \mathbb{R}^d$ has the Jacobian $A$ at $x$
    (\cref{def:hasJacobianAt}) and $r \in \mathbb{R}$, then $u \mapsto r F(u)$ has the
    Jacobian $r A$ at $x$. -/)
  (proof := /-- The derivative is linear, and $(r A) v = r (A v)$. -/)]
theorem HasJacobianAt.const_smul {F : (n → ℝ) → n → ℝ} {A : Matrix n n ℝ}
    {x : n → ℝ} (hF : HasJacobianAt F A x) (r : ℝ) :
    HasJacobianAt (fun u ↦ r • F u) (r • A) x := by
  refine (HasFDerivAt.const_smul hF r).congr_fderiv ?_
  ext v j
  simp only [FunLike.coe_smul, Pi.smul_apply, toCLM_apply, smul_mulVec]

open Set in
/-- **The integral Kamke–Müller condition from a Metzler Jacobian**: on a convex set `C`, for `F`
with a Metzler Jacobian `J` at every point of `C`, `F y i ≤ F x i` whenever `y ≤ x` in `C` and
`y i = x i`. -/
@[blueprint "lem:integral-kamke-muller-of-isMetzler"
  (title := "Integral Kamke--M\\\"uller condition from a Metzler Jacobian")
  (latexEnv := "lemma")
  (statement := /-- Let $C \subseteq \mathbb{R}^n$ be convex and
    $F : \mathbb{R}^n \to \mathbb{R}^n$ differentiable at every point of $C$ with Jacobian $J(x)$
    (\cref{def:hasJacobianAt}) Metzler (\cref{def:isMetzler}) for every $x \in C$.  Then
    $F_i(y) \le F_i(x)$ for all $x, y \in C$ and $i$ with $y \le x$ and $y_i = x_i$. -/)
  (proof := /-- Along the segment from $y$ to $x$, which lies in $C$, the function
    $g(r) = F_i(y + r(x - y))$ has derivative $\sum_{j} J_{ij}(y + r(x - y))\,(x_j - y_j)$, where
    the term $j = i$ vanishes and the others are nonnegative.  So $g$ is nondecreasing on
    $[0, 1]$ and $F_i(y) = g(0) \le g(1) = F_i(x)$. -/)]
theorem integral_kamke_muller_of_isMetzler {F : (n → ℝ) → n → ℝ} {J : (n → ℝ) → Matrix n n ℝ}
    {C : Set (n → ℝ)}
    (hCc : Convex ℝ C)
    (hJ : ∀ x ∈ C, HasJacobianAt F (J x) x)
    (hM : ∀ x ∈ C, (J x).IsMetzler) :
    ∀ x ∈ C, ∀ y ∈ C, y ≤ x → ∀ i, y i = x i → F y i ≤ F x i := by
  intro x hx y hy hyx i hi
  have hseg : ∀ r ∈ Icc (0 : ℝ) 1, y + r • (x - y) ∈ C :=
    fun r hr => hCc.add_smul_sub_mem hy hx hr
  -- `g(r) = F_i(y + r (x - y))` has derivative `(J(y + r (x - y)) (x - y))_i`
  have hg : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r : ℝ => F (y + r • (x - y)) i)
      ((J (y + r • (x - y)) *ᵥ (x - y)) i) r := fun r hr =>
    hasDerivAt_pi.1 ((hJ _ (hseg r hr)).comp_hasDerivAt_of_eq r
      (by simpa using ((hasDerivAt_id r).smul_const (x - y)).const_add y) rfl) i
  -- which is nonnegative: the term `j = i` vanishes, the others are products of nonnegatives
  have hg_nonneg : ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ (J (y + r • (x - y)) *ᵥ (x - y)) i := by
    intro r hr
    refine Finset.sum_nonneg fun j _ => ?_
    by_cases hji : j = i
    · subst hji; simp [hi]
    · exact mul_nonneg (hM _ (hseg r hr) i j (Ne.symm hji)) (sub_nonneg.2 (hyx j))
  -- so `g` is nondecreasing on `[0, 1]`, and `F_i(y) = g(0) ≤ g(1) = F_i(x)`
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1)
    (fun r hr => (hg r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hg r (interior_subset hr)).hasDerivWithinAt)
    (fun r hr => hg_nonneg r (interior_subset hr))
  simpa using hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
