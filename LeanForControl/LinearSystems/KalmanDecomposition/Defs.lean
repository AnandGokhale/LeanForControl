/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import LeanForControl.LinearSystems.Controllability.Defs
public import LeanForControl.LinearSystems.Observability.Defs
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Order.ModularLattice
public import Architect

/-!
# Definitions for the Kalman decomposition

Every `def`, `noncomputable def`, `abbrev`, and `structure` for the `KalmanDecomposition`
directory lives here, apart from the theorems proved about them (`Decomposition.lean`), per
the project convention: definitions live apart from theorems.

* `KalmanDecomposition` — the four coordinate sectors and their lattice relationships.
* `prodEquivOfDisjointSupEq` — the relative-direct-sum equivalence used to build
  `linearEquiv`; private construction machinery for that one definition, not a standalone
  result, so it lives alongside what it builds rather than in the theorem file.
* `Coordinates`, `linearEquiv` — the four-component coordinate space and its adapted
  equivalence with the original state space.
* `stateMap`, `inputMap`, `outputMap` — the system maps transported to adapted coordinates.
* `coordinateBasis`, `adaptedBasis` — bases on the coordinate space and the transported
  basis on the original state space.
* `stateMatrix`, `inputMatrix`, `outputMatrix` — the system matrices in those bases.
-/

@[expose] public section

namespace LinearSystems

variable {n m p : ℕ}

/-- A noncanonical choice of four coordinate sectors adapted to the reachable
and unobservable subspaces.

The fields record the exact lattice relationships used later; in particular,
`cuo ⊔ co` is reachable, `cuo ⊔ uuo` is unobservable, and the four spaces
together form the whole state space. No chosen complement is asserted to be
individually invariant under the state matrix.

References: Hespanha, *Linear Systems Theory*; Kailath, *Linear Systems*.

Original: this structure packages the data for the LeanForControl API. -/
@[blueprint "def:kalman-decomposition"
  (title := "Kalman decomposition")
  (statement := /-- A Kalman decomposition of $(A,B,C)$ records four
    coordinate sectors adapted to the reachable and unobservable subspaces.
    Their direct sums recover those subspaces and the full state space. The
    chosen complements are noncanonical and are not individually asserted to
    be invariant under $A$.

    References: Hespanha, \emph{Linear Systems Theory}; Kailath, \emph{Linear Systems}.
  -/)]
structure KalmanDecomposition
    (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin n) (Fin m) ℂ)
    (C : Matrix (Fin p) (Fin n) ℂ) where
  /-- The controllable-unobservable sector. -/
  cuo : Submodule ℂ (Fin n → ℂ)
  /-- A complement of `cuo` inside the reachable subspace. -/
  co : Submodule ℂ (Fin n → ℂ)
  /-- A complement of `cuo` inside the unobservable subspace. -/
  uuo : Submodule ℂ (Fin n → ℂ)
  /-- A complement of the sum of the reachable and unobservable subspaces. -/
  uo : Submodule ℂ (Fin n → ℂ)
  /-- The `cuo` sector is the intersection of the reachable and unobservable
  subspaces. -/
  cuo_eq : cuo = reachableSubspace A B ⊓ unobservableSubspace A C
  /-- The `cuo` and `co` sectors are disjoint. -/
  disjoint_cuo_co : Disjoint cuo co
  /-- The `cuo` and `co` sectors span the reachable subspace. -/
  cuo_sup_co : cuo ⊔ co = reachableSubspace A B
  /-- The reachable subspace and the `uuo` sector are disjoint. -/
  disjoint_reachable_uuo : Disjoint (reachableSubspace A B) uuo
  /-- Adding `uuo` to the reachable subspace gives the sum of the reachable
  and unobservable subspaces. -/
  reachable_sup_uuo : reachableSubspace A B ⊔ uuo =
    reachableSubspace A B ⊔ unobservableSubspace A C
  /-- The `uuo` sector lies in the unobservable subspace. -/
  uuo_le_unobservable : uuo ≤ unobservableSubspace A C
  /-- The `cuo` and `uuo` sectors span the unobservable subspace. -/
  cuo_sup_uuo : cuo ⊔ uuo = unobservableSubspace A C
  /-- The `uo` sector complements the sum of the reachable and unobservable
  subspaces. -/
  isCompl_uo : IsCompl
    (reachableSubspace A B ⊔ unobservableSubspace A C) uo

section RelativeDirectSum

variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- Addition identifies two disjoint subspaces whose supremum is `r` with
the subtype of `r`.  This is the relative version of
`Submodule.prodEquivOfIsCompl`.

Construction machinery for `linearEquiv`, not a standalone result. -/
noncomputable def prodEquivOfDisjointSupEq
    {q₁ q₂ r : Submodule 𝕜 V} (hdisj : Disjoint q₁ q₂) (hsup : q₁ ⊔ q₂ = r) :
    (q₁ × q₂) ≃ₗ[𝕜] r := by
  let f₀ : q₁ × q₂ →ₗ[𝕜] V := q₁.subtype.coprod q₂.subtype
  let f : q₁ × q₂ →ₗ[𝕜] r := f₀.codRestrict r fun x => by
    rw [← hsup]
    exact Submodule.add_mem_sup x.1.2 x.2.2
  apply LinearEquiv.ofBijective f
  constructor
  · have hf₀ : Function.Injective f₀ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_coprod_of_disjoint_range,
        q₁.ker_subtype, q₂.ker_subtype, Submodule.prod_bot]
      rw [Submodule.range_subtype, Submodule.range_subtype]
      exact hdisj
    intro x y hxy
    apply hf₀
    exact Subtype.ext_iff.mp hxy
  · intro z
    have hz : (z : V) ∈ q₁ ⊔ q₂ := by
      rw [hsup]
      exact z.2
    obtain ⟨x, y, hxy⟩ := Submodule.mem_sup'.mp hz
    refine ⟨(x, y), Subtype.ext ?_⟩
    exact hxy

@[simp]
lemma prodEquivOfDisjointSupEq_apply
    {q₁ q₂ r : Submodule 𝕜 V} (hdisj : Disjoint q₁ q₂) (hsup : q₁ ⊔ q₂ = r)
    (x : q₁ × q₂) :
    (prodEquivOfDisjointSupEq hdisj hsup x : V) = x.1 + x.2 :=
  rfl

end RelativeDirectSum

namespace KalmanDecomposition

variable {A : Matrix (Fin n) (Fin n) ℂ} {B : Matrix (Fin n) (Fin m) ℂ}
  {C : Matrix (Fin p) (Fin n) ℂ}

/-- The nested product of the four component spaces, in the documented order
`cuo, co, uuo, uo`.

Original: formalization infrastructure for LeanForControl. -/
abbrev Coordinates (d : KalmanDecomposition A B C) :=
  (((d.cuo × d.co) × d.uuo) × d.uo)

/-- The adapted linear equivalence from four-component coordinates to the
original state space.

Original: formalization infrastructure for LeanForControl. -/
@[blueprint "def:kalman-adapted-equivalence"
  (title := "Adapted coordinate equivalence")
  (statement := /-- Addition of the four Kalman coordinate sectors defines a linear
    equivalence
    $X_{c\bar o}\times X_{co}\times X_{\bar c\bar o}\times X_{\bar c o}
      \simeq \mathbb{C}^{n}$.
    Choosing sector bases therefore gives an adapted basis of the original
    state space. -/)]
noncomputable def linearEquiv (d : KalmanDecomposition A B C) :
    d.Coordinates ≃ₗ[ℂ] (Fin n → ℂ) := by
  let eR : (d.cuo × d.co) ≃ₗ[ℂ] reachableSubspace A B :=
    prodEquivOfDisjointSupEq d.disjoint_cuo_co d.cuo_sup_co
  let eRN : (reachableSubspace A B × d.uuo) ≃ₗ[ℂ]
      ↥(reachableSubspace A B ⊔ unobservableSubspace A C) :=
    prodEquivOfDisjointSupEq d.disjoint_reachable_uuo d.reachable_sup_uuo
  exact
    (((eR.prodCongr (LinearEquiv.refl ℂ d.uuo)).trans eRN).prodCongr
      (LinearEquiv.refl ℂ d.uo)).trans
      (Submodule.prodEquivOfIsCompl _ _ d.isCompl_uo)

/-- The state endomorphism transported to the four adapted components.

Original: formalization infrastructure for LeanForControl. -/
noncomputable def stateMap (d : KalmanDecomposition A B C) :
    Module.End ℂ d.Coordinates :=
  d.linearEquiv.symm.toLinearMap.comp
    (A.mulVecLin.comp d.linearEquiv.toLinearMap)

/-- The input map transported to the four adapted components.

Original: formalization infrastructure for LeanForControl. -/
noncomputable def inputMap (d : KalmanDecomposition A B C) :
    (Fin m → ℂ) →ₗ[ℂ] d.Coordinates :=
  d.linearEquiv.symm.toLinearMap.comp B.mulVecLin

/-- The output map expressed on the four adapted components.

Original: formalization infrastructure for LeanForControl. -/
noncomputable def outputMap (d : KalmanDecomposition A B C) :
    d.Coordinates →ₗ[ℂ] (Fin p → ℂ) :=
  C.mulVecLin.comp d.linearEquiv.toLinearMap

section Matrices

open Module

variable {ιcuo ιco ιuuo ιuo : Type*}

/-- The product basis on the four component-coordinate space.

Original: formalization infrastructure for LeanForControl. -/
noncomputable def coordinateBasis (d : KalmanDecomposition A B C)
    (bcuo : Basis ιcuo ℂ d.cuo) (bco : Basis ιco ℂ d.co)
    (buuo : Basis ιuuo ℂ d.uuo) (buo : Basis ιuo ℂ d.uo) :
    Basis (((ιcuo ⊕ ιco) ⊕ ιuuo) ⊕ ιuo) ℂ d.Coordinates :=
  ((bcuo.prod bco).prod buuo).prod buo

/-- The product basis at an index of the controllable, unobservable block. -/
@[simp]
theorem coordinateBasis_apply_cuo (d : KalmanDecomposition A B C)
    (bcuo : Basis ιcuo ℂ d.cuo) (bco : Basis ιco ℂ d.co)
    (buuo : Basis ιuuo ℂ d.uuo) (buo : Basis ιuo ℂ d.uo) (i : ιcuo) :
    d.coordinateBasis bcuo bco buuo buo (Sum.inl (Sum.inl (Sum.inl i))) =
      (((bcuo i, 0), 0), 0) := by
  simp [coordinateBasis]

/-- The product basis at an index of the controllable, observable block. -/
@[simp]
theorem coordinateBasis_apply_co (d : KalmanDecomposition A B C)
    (bcuo : Basis ιcuo ℂ d.cuo) (bco : Basis ιco ℂ d.co)
    (buuo : Basis ιuuo ℂ d.uuo) (buo : Basis ιuo ℂ d.uo) (i : ιco) :
    d.coordinateBasis bcuo bco buuo buo (Sum.inl (Sum.inl (Sum.inr i))) =
      (((0, bco i), 0), 0) := by
  simp [coordinateBasis]

/-- The product basis at an index of the uncontrollable, unobservable block. -/
@[simp]
theorem coordinateBasis_apply_uuo (d : KalmanDecomposition A B C)
    (bcuo : Basis ιcuo ℂ d.cuo) (bco : Basis ιco ℂ d.co)
    (buuo : Basis ιuuo ℂ d.uuo) (buo : Basis ιuo ℂ d.uo) (i : ιuuo) :
    d.coordinateBasis bcuo bco buuo buo (Sum.inl (Sum.inr i)) =
      (((0, 0), buuo i), 0) := by
  ext <;> simp [coordinateBasis]

/-- The product basis at an index of the uncontrollable, observable block. -/
@[simp]
theorem coordinateBasis_apply_uo (d : KalmanDecomposition A B C)
    (bcuo : Basis ιcuo ℂ d.cuo) (bco : Basis ιco ℂ d.co)
    (buuo : Basis ιuuo ℂ d.uuo) (buo : Basis ιuo ℂ d.uo) (i : ιuo) :
    d.coordinateBasis bcuo bco buuo buo (Sum.inr i) =
      (((0, 0), 0), buo i) := by
  ext <;> simp [coordinateBasis]

/-- Coordinates in the product basis, on the controllable, unobservable block. -/
@[simp]
theorem coordinateBasis_repr_cuo (d : KalmanDecomposition A B C)
    (bcuo : Basis ιcuo ℂ d.cuo) (bco : Basis ιco ℂ d.co)
    (buuo : Basis ιuuo ℂ d.uuo) (buo : Basis ιuo ℂ d.uo)
    (x : d.Coordinates) (i : ιcuo) :
    (d.coordinateBasis bcuo bco buuo buo).repr x
        (Sum.inl (Sum.inl (Sum.inl i))) = bcuo.repr x.1.1.1 i := by
  simp [coordinateBasis]

/-- Coordinates in the product basis, on the controllable, observable block. -/
@[simp]
theorem coordinateBasis_repr_co (d : KalmanDecomposition A B C)
    (bcuo : Basis ιcuo ℂ d.cuo) (bco : Basis ιco ℂ d.co)
    (buuo : Basis ιuuo ℂ d.uuo) (buo : Basis ιuo ℂ d.uo)
    (x : d.Coordinates) (i : ιco) :
    (d.coordinateBasis bcuo bco buuo buo).repr x
        (Sum.inl (Sum.inl (Sum.inr i))) = bco.repr x.1.1.2 i := by
  simp [coordinateBasis]

/-- Coordinates in the product basis, on the uncontrollable, unobservable block. -/
@[simp]
theorem coordinateBasis_repr_uuo (d : KalmanDecomposition A B C)
    (bcuo : Basis ιcuo ℂ d.cuo) (bco : Basis ιco ℂ d.co)
    (buuo : Basis ιuuo ℂ d.uuo) (buo : Basis ιuo ℂ d.uo)
    (x : d.Coordinates) (i : ιuuo) :
    (d.coordinateBasis bcuo bco buuo buo).repr x
        (Sum.inl (Sum.inr i)) = buuo.repr x.1.2 i := by
  simp [coordinateBasis]

/-- Coordinates in the product basis, on the uncontrollable, observable block. -/
@[simp]
theorem coordinateBasis_repr_uo (d : KalmanDecomposition A B C)
    (bcuo : Basis ιcuo ℂ d.cuo) (bco : Basis ιco ℂ d.co)
    (buuo : Basis ιuuo ℂ d.uuo) (buo : Basis ιuo ℂ d.uo)
    (x : d.Coordinates) (i : ιuo) :
    (d.coordinateBasis bcuo bco buuo buo).repr x (Sum.inr i) =
      buo.repr x.2 i := by
  simp [coordinateBasis]

/-- The basis of the original state space obtained from bases of the four
Kalman components.

Original: formalization infrastructure for LeanForControl. -/
noncomputable def adaptedBasis (d : KalmanDecomposition A B C)
    (bcuo : Basis ιcuo ℂ d.cuo) (bco : Basis ιco ℂ d.co)
    (buuo : Basis ιuuo ℂ d.uuo) (buo : Basis ιuo ℂ d.uo) :
    Basis (((ιcuo ⊕ ιco) ⊕ ιuuo) ⊕ ιuo) ℂ (Fin n → ℂ) :=
  (d.coordinateBasis bcuo bco buuo buo).map d.linearEquiv

variable [Fintype ιcuo] [DecidableEq ιcuo]
  [Fintype ιco] [DecidableEq ιco]
  [Fintype ιuuo] [DecidableEq ιuuo]
  [Fintype ιuo] [DecidableEq ιuo]

/-- The state matrix in the four-component product basis.

Original: formalization infrastructure for LeanForControl. -/
noncomputable def stateMatrix (d : KalmanDecomposition A B C)
    (bcuo : Basis ιcuo ℂ d.cuo) (bco : Basis ιco ℂ d.co)
    (buuo : Basis ιuuo ℂ d.uuo) (buo : Basis ιuo ℂ d.uo) :
    Matrix (((ιcuo ⊕ ιco) ⊕ ιuuo) ⊕ ιuo)
      (((ιcuo ⊕ ιco) ⊕ ιuuo) ⊕ ιuo) ℂ :=
  LinearMap.toMatrix (d.coordinateBasis bcuo bco buuo buo)
    (d.coordinateBasis bcuo bco buuo buo) d.stateMap

/-- Entry `(i, j)` of the state matrix: coordinate `i` of the image under `stateMap` of the
`j`-th basis vector. -/
lemma stateMatrix_apply (d : KalmanDecomposition A B C)
    (bcuo : Basis ιcuo ℂ d.cuo) (bco : Basis ιco ℂ d.co)
    (buuo : Basis ιuuo ℂ d.uuo) (buo : Basis ιuo ℂ d.uo)
    (i j : ((ιcuo ⊕ ιco) ⊕ ιuuo) ⊕ ιuo) :
    d.stateMatrix bcuo bco buuo buo i j =
      (d.coordinateBasis bcuo bco buuo buo).repr
        (d.stateMap (d.coordinateBasis bcuo bco buuo buo j)) i :=
  LinearMap.toMatrix_apply _ _ _ _ _

/-- The input matrix in the adapted state basis and the standard input
basis.

Original: formalization infrastructure for LeanForControl. -/
noncomputable def inputMatrix (d : KalmanDecomposition A B C)
    (bcuo : Basis ιcuo ℂ d.cuo) (bco : Basis ιco ℂ d.co)
    (buuo : Basis ιuuo ℂ d.uuo) (buo : Basis ιuo ℂ d.uo) :
    Matrix (((ιcuo ⊕ ιco) ⊕ ιuuo) ⊕ ιuo) (Fin m) ℂ :=
  LinearMap.toMatrix (Pi.basisFun ℂ (Fin m))
    (d.coordinateBasis bcuo bco buuo buo) d.inputMap

omit [DecidableEq ιcuo] [DecidableEq ιco] [DecidableEq ιuuo] [DecidableEq ιuo] in
/-- Entry `(i, j)` of the input matrix: coordinate `i` of the image under `inputMap` of the
`j`-th standard basis vector. -/
lemma inputMatrix_apply (d : KalmanDecomposition A B C)
    (bcuo : Basis ιcuo ℂ d.cuo) (bco : Basis ιco ℂ d.co)
    (buuo : Basis ιuuo ℂ d.uuo) (buo : Basis ιuo ℂ d.uo)
    (i : ((ιcuo ⊕ ιco) ⊕ ιuuo) ⊕ ιuo) (j : Fin m) :
    d.inputMatrix bcuo bco buuo buo i j =
      (d.coordinateBasis bcuo bco buuo buo).repr (d.inputMap (Pi.basisFun ℂ (Fin m) j)) i :=
  LinearMap.toMatrix_apply _ _ _ _ _

/-- The output matrix in the standard output basis and the adapted state
basis.

Original: formalization infrastructure for LeanForControl. -/
noncomputable def outputMatrix (d : KalmanDecomposition A B C)
    (bcuo : Basis ιcuo ℂ d.cuo) (bco : Basis ιco ℂ d.co)
    (buuo : Basis ιuuo ℂ d.uuo) (buo : Basis ιuo ℂ d.uo) :
    Matrix (Fin p) (((ιcuo ⊕ ιco) ⊕ ιuuo) ⊕ ιuo) ℂ :=
  LinearMap.toMatrix (d.coordinateBasis bcuo bco buuo buo)
    (Pi.basisFun ℂ (Fin p)) d.outputMap

/-- Entry `(i, j)` of the output matrix: output `i` of the `j`-th basis vector. -/
lemma outputMatrix_apply (d : KalmanDecomposition A B C)
    (bcuo : Basis ιcuo ℂ d.cuo) (bco : Basis ιco ℂ d.co)
    (buuo : Basis ιuuo ℂ d.uuo) (buo : Basis ιuo ℂ d.uo)
    (i : Fin p) (j : ((ιcuo ⊕ ιco) ⊕ ιuuo) ⊕ ιuo) :
    d.outputMatrix bcuo bco buuo buo i j =
      d.outputMap (d.coordinateBasis bcuo bco buuo buo j) i := by
  rw [outputMatrix, LinearMap.toMatrix_apply, Pi.basisFun_repr]

end Matrices

end KalmanDecomposition

end LinearSystems
