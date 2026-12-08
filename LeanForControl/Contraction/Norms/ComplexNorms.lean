/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import LeanForControl.Contraction.Norms.Defs
public import Architect

/-!
# Norms on `ℂⁿ` and their restriction to `ℝⁿ`

A norm on `𝕜ⁿ`, real or complex, restricts to a norm on `ℝⁿ`; the restriction lowers the induced
norm of a real matrix.
-/

@[expose] public section

open Matrix

namespace VectorNorm

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*}

/-- **The restriction of a norm on `𝕜ⁿ` to `ℝⁿ`**: `x ↦ N x` for real `x`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 3.18. -/
@[blueprint "ctds:rem:complex-norms:restriction"
  (title := "Restriction of a norm on $\\mathbb{C}^n$ to $\\mathbb{R}^n$")
  (statement := /-- For a norm $N$ on $\mathbb{K}^n$ (\cref{def:vectorNorm}), the map
    $x \mapsto N(x)$ for $x \in \mathbb{R}^n \subseteq \mathbb{K}^n$ is a norm on
    $\mathbb{R}^n$, the \emph{restriction} of $N$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~3.18. -/)]
noncomputable def restrictToReal (N : VectorNorm 𝕜 (n → 𝕜)) : VectorNorm ℝ (n → ℝ) where
  toFun x := N fun i => (x i : 𝕜)
  map_zero' := by
    change N (fun _ => ((0 : ℝ) : 𝕜)) = 0
    simp only [RCLike.ofReal_zero]
    exact map_zero N
  add_le' x y := by
    have h : (fun i => ((x + y) i : 𝕜)) = (fun i => (x i : 𝕜)) + fun i => (y i : 𝕜) := by
      ext i
      simp
    change N (fun i => ((x + y) i : 𝕜)) ≤ _
    rw [h]
    exact map_add_le_add N _ _
  neg' x := by
    have h : (fun i => ((-x) i : 𝕜)) = -fun i => (x i : 𝕜) := by
      ext i
      simp
    change N (fun i => ((-x) i : 𝕜)) = _
    rw [h, map_neg_eq_map]
  smul' a x := by
    have h : (fun i => ((a • x) i : 𝕜)) = (a : 𝕜) • fun i => (x i : 𝕜) := by
      ext i
      simp [RCLike.ofReal_mul]
    simp only [h, map_smul_eq_mul, RCLike.norm_ofReal, Real.norm_eq_abs]
  eq_zero_of_map_eq_zero' x h := by
    have h0 := N.eq_zero_of_map_eq_zero' _ h
    ext i
    simpa using congrFun h0 i

@[simp] lemma restrictToReal_apply (N : VectorNorm 𝕜 (n → 𝕜)) (x : n → ℝ) :
    N.restrictToReal x = N fun i => (x i : 𝕜) := rfl

variable [Fintype n] [DecidableEq n]

/-- **Restriction lowers the induced norm** of a real matrix.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 3.18. -/
@[blueprint "ctds:rem:complex-norms:restriction-opNorm"
  (title := "Restriction lowers the induced norm")
  (statement := /-- For a norm $N$ on $\mathbb{K}^n$ (\cref{def:vectorNorm}) and
    $A \in \mathbb{R}^{n \times n}$, the induced norm (\cref{def:vectorNorm-opNorm}) of $A$ in
    the restriction of $N$ to $\mathbb{R}^n$ (\cref{ctds:rem:complex-norms:restriction}) is at
    most the induced norm of $A$, as a matrix over $\mathbb{K}$, in $N$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~3.18. -/)
  (proof := /-- The supremum of $N(A x) / N(x)$ over real $x \neq 0$ is at most the supremum
    over all $x \in \mathbb{K}^n \setminus \{0\}$. -/)]
theorem opNorm_restrictToReal_le (N : VectorNorm 𝕜 (n → 𝕜)) (A : Matrix n n ℝ) :
    N.restrictToReal.opNorm A ≤ N.opNorm (A.map (algebraMap ℝ 𝕜)) := by
  refine N.restrictToReal.opNorm_le_bound A (N.opNorm_nonneg _) fun x => ?_
  -- `A x`, read in `𝕜ⁿ`, is `A` acting on `x` read in `𝕜ⁿ`
  calc N.restrictToReal (A *ᵥ x)
        = N (A.map (algebraMap ℝ 𝕜) *ᵥ fun i => (x i : 𝕜)) := by
          rw [restrictToReal_apply]
          congr 1
          ext i
          simpa [RCLike.algebraMap_eq_ofReal, Function.comp_def] using
            (algebraMap ℝ 𝕜).map_mulVec A x i
    _ ≤ N.opNorm (A.map (algebraMap ℝ 𝕜)) * N.restrictToReal x := N.le_opNorm _ _

end VectorNorm
