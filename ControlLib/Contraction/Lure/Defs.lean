/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import ControlLib.MatrixAlgebra.BlockForms
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Lur'e systems: definitions

Slope-restricted scalar maps and their multipliers, incremental multiplier matrices of a
nonlinearity `Ψ : ℝᵐ → ℝ^q`, incrementally sector-bounded maps, the Lur'e vector field and
its vertex maps, the implicit Lur'e system `ImplicitSystem` with its feedbacks, well-posedness,
vector field and output-input matrix `T`, the continuous- and discrete-time contraction
matrices and multiplier certificates, the realizable increments, the weighted gradient
certificate, and the design matrices and certificates.  Each matrix definition comes with the
formula for its quadratic form.

The main theorems state contraction of the vector field `L.vectorField u` in the library's
norms: in continuous time as `(weightedEuclidean hP).oneSidedLipschitz Set.univ f ≤ -c`, in
discrete time as `(weightedEuclidean hP).lipschitzConstant Set.univ f ≤ ρ`.  The proofs go
through the incremental inequalities `(f x₁ - f x₂)ᵀ P (x₁ - x₂) ≤ -c (x₁ - x₂)ᵀ P (x₁ - x₂)` and
`(f x₁ - f x₂)ᵀ P (f x₁ - f x₂) ≤ ρ² (x₁ - x₂)ᵀ P (x₁ - x₂)`.
-/

@[expose] public section

open Matrix
open VectorNorm (lpNorm)

namespace Lure

variable {m n p q : ℕ}

/-- `φ` is `(σ₁, σ₂)` slope-restricted: the incremental sector bound
`σ₁ (y₁ - y₂)² ≤ (φ y₁ - φ y₂)(y₁ - y₂) ≤ σ₂ (y₁ - y₂)²` holds for all `y₁, y₂`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 9.2. -/
@[blueprint "ctds:eq:Corless-slope-restricted:increment"
  (title := "Slope-restricted scalar map")
  (statement := /-- For $\sigma_1, \sigma_2 \in \mathbb{R}$, a map $\varphi : \mathbb{R} \to
    \mathbb{R}$ is \emph{$(\sigma_1, \sigma_2)$ slope-restricted} if
    \[ \sigma_1 (y_1 - y_2)^2 \le \bigl(\varphi(y_1) - \varphi(y_2)\bigr)(y_1 - y_2)
      \le \sigma_2 (y_1 - y_2)^2 \qquad \text{for all } y_1, y_2 \in \mathbb{R}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Section~9.2. -/)]
def SlopeRestricted (σ₁ σ₂ : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ y₁ y₂ : ℝ,
    σ₁ * (y₁ - y₂) ^ 2 ≤ (φ y₁ - φ y₂) * (y₁ - y₂) ∧
      (φ y₁ - φ y₂) * (y₁ - y₂) ≤ σ₂ * (y₁ - y₂) ^ 2

/-- A `(σ₁, σ₂)` slope restriction forces `σ₁ ≤ σ₂`: compare its two bounds at `y₁ = 1`,
`y₂ = 0`. -/
@[blueprint "lem:lure-slopeRestricted-le"
  (title := "Slope bounds are ordered")
  (latexEnv := "lemma")
  (statement := /-- If $\varphi : \mathbb{R} \to \mathbb{R}$ is $(\sigma_1, \sigma_2)$
    slope-restricted (\cref{ctds:eq:Corless-slope-restricted:increment}), then
    $\sigma_1 \le \sigma_2$. -/)]
theorem SlopeRestricted.le {σ₁ σ₂ : ℝ} {φ : ℝ → ℝ} (hφ : SlopeRestricted σ₁ σ₂ φ) :
    σ₁ ≤ σ₂ := by
  obtain ⟨h₁, h₂⟩ := hφ 1 0
  norm_num at h₁ h₂
  linarith

/-- The linear function `t ↦ a t` is `(σ₁, σ₂)` slope-restricted when `σ₁ ≤ a ≤ σ₂`. -/
@[blueprint "lem:lure-slopeRestricted-const-mul"
  (title := "Slope restriction of a linear function")
  (latexEnv := "lemma")
  (statement := /-- If $a \in [\sigma_1, \sigma_2]$, then the linear function $t \mapsto a t$ is
    $(\sigma_1, \sigma_2)$ slope-restricted
    (\cref{ctds:eq:Corless-slope-restricted:increment}). -/)
  (proof := /-- For all $y_1, y_2$, $(a y_1 - a y_2)(y_1 - y_2) = a (y_1 - y_2)^2$, which lies
    between $\sigma_1 (y_1 - y_2)^2$ and $\sigma_2 (y_1 - y_2)^2$. -/)]
theorem slopeRestricted_const_mul
    {σ₁ σ₂ a : ℝ}
    (h : a ∈ Set.Icc σ₁ σ₂) :
    SlopeRestricted σ₁ σ₂ (fun t ↦ a * t) := by
  intro y₁ y₂
  dsimp only
  have e : (a * y₁ - a * y₂) * (y₁ - y₂) = a * (y₁ - y₂) ^ 2 := by ring
  rw [e]
  exact ⟨mul_le_mul_of_nonneg_right h.1 (sq_nonneg _),
    mul_le_mul_of_nonneg_right h.2 (sq_nonneg _)⟩

/-- The multiplier matrix `M_{σ₁,σ₂}` of a `(σ₁, σ₂)` slope restriction, for `σ₁ ≤ σ₂`.  The
formula is defined for all `σ₁, σ₂`; the theorems about it assume `σ₁ ≤ σ₂` or a slope
restriction, which implies it (`SlopeRestricted.le`).

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (9.5). -/
@[blueprint "ctds:eq:M-for-sigma1sigma2"
  (title := "Multiplier matrix of a slope restriction")
  (statement := /-- For $\sigma_1 \le \sigma_2$,
    \[ M_{\sigma_1,\sigma_2} = \begin{bmatrix} -\sigma_1 \sigma_2 & (\sigma_1 + \sigma_2)/2 \\
      (\sigma_1 + \sigma_2)/2 & -1 \end{bmatrix}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(9.5). -/)]
noncomputable def slopeMultiplier (σ₁ σ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(σ₁ * σ₂), (σ₁ + σ₂) / 2; (σ₁ + σ₂) / 2, -1]

/-- The symmetric matrix `M` is an incremental multiplier matrix for `φ : ℝ → ℝ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Definition 9.1. -/
@[blueprint "ctds:def:imm"
  (title := "Incremental multiplier matrix of a scalar map")
  (statement := /-- A matrix $M \in \mathbb{R}^{2 \times 2}$ is an
    \emph{incremental multiplier matrix} for a map $\varphi : \mathbb{R} \to \mathbb{R}$ if $M$ is
    symmetric and
    \[ \begin{bmatrix} y_1 - y_2 \\ \varphi(y_1) - \varphi(y_2) \end{bmatrix}^\top M
      \begin{bmatrix} y_1 - y_2 \\ \varphi(y_1) - \varphi(y_2) \end{bmatrix} \ge 0
      \qquad \text{for all } y_1, y_2 \in \mathbb{R}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Definition~9.1. -/)]
def IsScalarIncrMultiplier (M : Matrix (Fin 2) (Fin 2) ℝ) (φ : ℝ → ℝ) : Prop :=
  M.IsSymm ∧
    ∀ y₁ y₂ : ℝ, 0 ≤ ![y₁ - y₂, φ y₁ - φ y₂] ⬝ᵥ (M *ᵥ ![y₁ - y₂, φ y₁ - φ y₂])

/-- The map `Ψ : ℝᵐ → ℝ^q` is described by the symmetric incremental multiplier matrix
`M ∈ ℝ^{(m+q)×(m+q)}`: for all `y₁, y₂`, `[y₁ - y₂; Ψ y₁ - Ψ y₂]ᵀ M [y₁ - y₂; Ψ y₁ - Ψ y₂] ≥ 0`.
A map is described by `M₁, …, Mₚ` when it is described by each `Mⱼ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Definition 9.4. -/
@[blueprint "ctds:def:imm-vector"
  (title := "Incremental multiplier matrix of a map")
  (statement := /-- A matrix $M \in \mathbb{R}^{(m+q) \times (m+q)}$ is an
    \emph{incremental multiplier matrix} for a map $\Psi : \mathbb{R}^m \to \mathbb{R}^q$, and $M$
    \emph{describes} $\Psi$, if $M$ is symmetric and
    \[ \begin{bmatrix} y_1 - y_2 \\ \Psi(y_1) - \Psi(y_2) \end{bmatrix}^\top M
      \begin{bmatrix} y_1 - y_2 \\ \Psi(y_1) - \Psi(y_2) \end{bmatrix} \ge 0
      \qquad \text{for all } y_1, y_2 \in \mathbb{R}^m. \]
    The matrices $M_1, \dots, M_p$ describe $\Psi$ if each of them does.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Definition~9.4. -/)]
def IsIncrMultiplier (M : Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ)
    (Ψ : (Fin m → ℝ) → Fin q → ℝ) : Prop :=
  M.IsSymm ∧
    ∀ y₁ y₂ : Fin m → ℝ,
      0 ≤ Sum.elim (y₁ - y₂) (Ψ y₁ - Ψ y₂) ⬝ᵥ (M *ᵥ Sum.elim (y₁ - y₂) (Ψ y₁ - Ψ y₂))

/-- `Ψ` is incrementally sector bounded within the sector `[S₁, S₂]` with weight `Γ`:
`(ΔΨ - S₁ Δy)ᵀ Γ (ΔΨ - S₂ Δy) ≤ 0` for all `y₁, y₂`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (9.12). -/
@[blueprint "ctds:eq:sector-bounded"
  (title := "Incrementally sector-bounded map")
  (statement := /-- For $S_1, S_2 \in \mathbb{R}^{q \times m}$ and $\Gamma \in
    \mathbb{R}^{q \times q}$, a map $\Psi : \mathbb{R}^m \to \mathbb{R}^q$ is
    \emph{incrementally sector bounded} within the sector $[S_1, S_2]$ with weight $\Gamma$ if
    \[ \bigl(\Delta\Psi - S_1 \Delta y\bigr)^\top \Gamma \bigl(\Delta\Psi - S_2 \Delta y\bigr)
      \le 0 \qquad \text{for all } y_1, y_2 \in \mathbb{R}^m, \]
    where $\Delta y = y_1 - y_2$ and $\Delta\Psi = \Psi(y_1) - \Psi(y_2)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(9.12). -/)]
def IncrSectorBounded (S₁ S₂ : Matrix (Fin q) (Fin m) ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (Ψ : (Fin m → ℝ) → Fin q → ℝ) : Prop :=
  ∀ y₁ y₂ : Fin m → ℝ,
    (Ψ y₁ - Ψ y₂ - S₁ *ᵥ (y₁ - y₂)) ⬝ᵥ (Γ *ᵥ (Ψ y₁ - Ψ y₂ - S₂ *ᵥ (y₁ - y₂))) ≤ 0

/-- The sector multiplier `M_{S₁,S₂,Γ}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (9.13). -/
@[blueprint "ctds:eq:M-sector"
  (title := "Multiplier matrix of a sector")
  (statement := /-- For $S_1, S_2 \in \mathbb{R}^{q \times m}$ and $\Gamma \in
    \mathbb{R}^{q \times q}$,
    \[ M_{S_1,S_2,\Gamma} = \begin{bmatrix}
      -S_1^\top \Gamma S_2 - S_2^\top \Gamma S_1 & (S_1 + S_2)^\top \Gamma \\
      \Gamma (S_1 + S_2) & -2\Gamma \end{bmatrix}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(9.13). -/)]
def sectorMultiplier (S₁ S₂ : Matrix (Fin q) (Fin m) ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ) :
    Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ :=
  fromBlocks (-(S₁ᵀ * Γ * S₂) - S₂ᵀ * Γ * S₁) ((S₁ + S₂)ᵀ * Γ) (Γ * (S₁ + S₂)) ((-2 : ℝ) • Γ)

section Vertex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Lur'e vector field `x ↦ Ax + Bψ(Cx)` of the elementwise map `ψ = (ψ₁, …, ψₘ)`.
Here `A, B, C` are linear maps on a real normed space `E`, so that the vertex criterion holds
in any norm.  On `ℝⁿ` the linear maps
are `A.mulVecLin`, `B.mulVecLin`, `C.mulVecLin` (`lureField_mulVecLin`).

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 9.1. -/
@[blueprint "ctds:eq:vector-field:Lure"
  (title := "Lur'e vector field")
  (statement := /-- On a real normed space $E$, for linear maps $A : E \to E$,
    $B : \mathbb{R}^m \to E$, $C : E \to \mathbb{R}^m$ and maps
    $\psi_1, \dots, \psi_m : \mathbb{R} \to \mathbb{R}$, the \emph{Lur'e vector field} is
    \[ f(x) = A x + B \psi(C x), \qquad
      \psi(y) = \bigl(\psi_1(y_1), \dots, \psi_m(y_m)\bigr). \]
    For $E = \mathbb{R}^n$ and matrices $A$, $B$, $C$, the linear maps are the products
    $x \mapsto A x$, $u \mapsto B u$, $x \mapsto C x$ (\cref{lem:lure-lureField-mulVecLin}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Section~9.1. -/)]
def lureField (A : E →ₗ[ℝ] E) (B : (Fin m → ℝ) →ₗ[ℝ] E) (C : E →ₗ[ℝ] (Fin m → ℝ))
    (ψ : Fin m → ℝ → ℝ) (x : E) : E :=
  A x + B (fun i ↦ ψ i (C x i))

/-- The vertex map `A + B[d]C`. -/
@[blueprint "def:lure-vertexMap"
  (title := "Vertex map")
  (statement := /-- For linear maps $A : E \to E$, $B : \mathbb{R}^m \to E$, $C : E \to
    \mathbb{R}^m$ and $d \in \mathbb{R}^m$, the \emph{vertex map} is the linear map $A + B [d] C : E
    \to E$, where $[d]$ is the diagonal matrix with diagonal $d$. It is the Lur'e vector field
    (\cref{ctds:eq:vector-field:Lure}) of the linear maps $\psi_i(t) = d_i t$. -/)]
def vertexMap (A : E →ₗ[ℝ] E) (B : (Fin m → ℝ) →ₗ[ℝ] E) (C : E →ₗ[ℝ] (Fin m → ℝ))
    (d : Fin m → ℝ) : E →ₗ[ℝ] E :=
  A + B ∘ₗ (diagonal d).mulVecLin ∘ₗ C

/-- The vertex map at a vector: `(A + B[d]C) v = Av + B (dᵢ (Cv)ᵢ)ᵢ`. -/
@[blueprint "lem:lure-vertexMap-apply"
  (title := "Vertex map at a vector")
  (latexEnv := "lemma")
  (statement := /-- For $d \in \mathbb{R}^m$ and $v \in E$, the vertex map
    (\cref{def:lure-vertexMap}) satisfies
    \[ (A + B [d] C) v = A v + B \bigl(d_i (C v)_i\bigr)_{i=1}^m. \] -/)]
theorem vertexMap_apply
    (A : E →ₗ[ℝ] E) (B : (Fin m → ℝ) →ₗ[ℝ] E) (C : E →ₗ[ℝ] (Fin m → ℝ))
    (d : Fin m → ℝ)
    (v : E) :
    vertexMap A B C d v = A v + B (fun i ↦ d i * C v i) := by
  have h : diagonal d *ᵥ C v = fun i ↦ d i * C v i :=
    funext fun i ↦ mulVec_diagonal d (C v) i
  rw [vertexMap, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    Matrix.mulVecLin_apply, h]

/-- The linear member `ψᵢ(t) = dᵢ t` of the class gives the vertex map `A + B[d]C`. -/
@[blueprint "lem:lure-lureField-const-mul"
  (title := "Linear members of the Lur'e class")
  (latexEnv := "lemma")
  (statement := /-- For $d \in \mathbb{R}^m$, the Lur'e vector field
    (\cref{ctds:eq:vector-field:Lure}) of the maps $\psi_i(t) = d_i t$ is the vertex map
    $A + B [d] C$ (\cref{def:lure-vertexMap}). -/)]
theorem lureField_const_mul
    (A : E →ₗ[ℝ] E) (B : (Fin m → ℝ) →ₗ[ℝ] E) (C : E →ₗ[ℝ] (Fin m → ℝ))
    (d : Fin m → ℝ) :
    lureField A B C (fun i t ↦ d i * t) = ⇑(vertexMap A B C d) := by
  funext x
  rw [vertexMap_apply]
  rfl

end Vertex

/-- On `ℝⁿ`, the Lur'e vector field of the matrices `A, B, C` is `x ↦ Ax + Bψ(Cx)`. -/
@[simp, blueprint "lem:lure-lureField-mulVecLin"
  (title := "Lur'e vector field with matrices")
  (latexEnv := "lemma")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$, $B \in \mathbb{R}^{n \times m}$,
    $C \in \mathbb{R}^{m \times n}$ and maps $\psi_1, \dots, \psi_m : \mathbb{R} \to \mathbb{R}$,
    the Lur'e vector field (\cref{ctds:eq:vector-field:Lure}) of the linear maps
    $x \mapsto A x$, $u \mapsto B u$, $x \mapsto C x$ is
    $f(x) = A x + B \psi(C x)$ for all $x \in \mathbb{R}^n$. -/)]
theorem lureField_mulVecLin
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (ψ : Fin m → ℝ → ℝ) (x : Fin n → ℝ) :
    lureField A.mulVecLin B.mulVecLin C.mulVecLin ψ x =
      A *ᵥ x + B *ᵥ (fun i ↦ ψ i ((C *ᵥ x) i)) :=
  rfl

/-- The linear part of an implicit Lur'e system `ẋ = Ax + Bu`, `y = Cx + Du`, `u = Ψ(y)`: the
matrices `A ∈ ℝ^{n×n}`, `B ∈ ℝ^{n×q}`, `C ∈ ℝ^{m×n}` and `D ∈ ℝ^{m×q}`.  The nonlinearity
`Ψ : ℝᵐ → ℝ^q` is not part of the data.  The same data describe the discrete-time system
`x(k+1) = Ax(k) + Bu(k)`, `u(k) = Ψ(Cx(k) + Du(k))`. -/
@[blueprint "def:lure-implicitSystem"
  (title := "Implicit Lur'e system")
  (statement := /-- An \emph{implicit Lur'e system} with $n$ states, $m$ outputs and $q$ inputs is
    the data of matrices $A \in \mathbb{R}^{n \times n}$, $B \in \mathbb{R}^{n \times q}$,
    $C \in \mathbb{R}^{m \times n}$ and $D \in \mathbb{R}^{m \times q}$, to be read with a
    nonlinearity $\Psi : \mathbb{R}^m \to \mathbb{R}^q$ as
    \[ \dot x = A x + B u, \qquad y = C x + D u, \qquad u = \Psi(y), \]
    or, in discrete time, as $x(k+1) = A x(k) + B u(k)$ with the same output and loop. -/)]
structure ImplicitSystem (n m q : ℕ) where
  /-- The state matrix `A`. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- The input matrix `B`. -/
  B : Matrix (Fin n) (Fin q) ℝ
  /-- The output matrix `C`. -/
  C : Matrix (Fin m) (Fin n) ℝ
  /-- The feedthrough matrix `D`. -/
  D : Matrix (Fin m) (Fin q) ℝ

namespace ImplicitSystem

variable (L : ImplicitSystem n m q)

/-- `u` is a feedback of the system `L` for the nonlinearity `Ψ`: at every state `x`, `u(x)`
solves the implicit loop `u = Ψ(Cx + Du)`. -/
@[blueprint "def:lure-implicitSystem-isFeedback"
  (title := "Feedback of an implicit Lur'e system")
  (statement := /-- For an implicit Lur'e system $(A, B, C, D)$ (\cref{def:lure-implicitSystem})
    and $\Psi : \mathbb{R}^m \to \mathbb{R}^q$, a map $u : \mathbb{R}^n \to \mathbb{R}^q$ is a
    \emph{feedback} for $\Psi$ if it solves the implicit loop:
    $u(x) = \Psi\bigl(C x + D u(x)\bigr)$ for every $x \in \mathbb{R}^n$. -/)]
def IsFeedback (Ψ : (Fin m → ℝ) → Fin q → ℝ) (u : (Fin n → ℝ) → Fin q → ℝ) : Prop :=
  ∀ x, u x = Ψ (L.C *ᵥ x + L.D *ᵥ u x)

/-- The system `L` is well posed for `Ψ`: for each `x` the implicit equation `u = Ψ(Cx + Du)` has
a unique solution `u(x)`, and `x ↦ u(x)` is continuous.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Definition 9.13. -/
@[blueprint "ctds:def:Lure:well-posed"
  (title := "Well-posed implicit Lur'e system")
  (statement := /-- An implicit Lur'e system $(A, B, C, D)$ (\cref{def:lure-implicitSystem}) is
    \emph{well posed} for $\Psi : \mathbb{R}^m \to \mathbb{R}^q$, and $\Psi$ is \emph{$(C, D)$ well
    posed}, if for each $x \in \mathbb{R}^n$ the equation $u = \Psi(C x + D u)$ has a unique
    solution $u(x)$ and the map $x \mapsto u(x)$ is continuous.  The map $u$ is then a feedback
    for $\Psi$ (\cref{def:lure-implicitSystem-isFeedback}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Definition~9.13. -/)]
def IsWellPosed (Ψ : (Fin m → ℝ) → Fin q → ℝ) : Prop :=
  ∃ u : (Fin n → ℝ) → Fin q → ℝ,
    Continuous u ∧ L.IsFeedback Ψ u ∧ ∀ x v, v = Ψ (L.C *ᵥ x + L.D *ᵥ v) → v = u x

/-- The vector field `x ↦ Ax + Bu(x)` of the implicit Lur'e system `L` closed by the feedback
`u` (`L.IsFeedback Ψ u`).  The same map is the next-state map of the discrete-time system
`x(k+1) = Ax(k) + Bu(k)`.  With `D = 0` and an elementwise `Ψ` it is the Lur'e vector field
`lureField` (`vectorField_eq_lureField`).

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (9.21). -/
@[blueprint "ctds:eq:vector-field:Lure-implicit"
  (title := "Implicit Lur'e vector field")
  (statement := /-- For an implicit Lur'e system $(A, B, C, D)$ (\cref{def:lure-implicitSystem})
    and a feedback $u : \mathbb{R}^n \to \mathbb{R}^q$ for $\Psi$
    (\cref{def:lure-implicitSystem-isFeedback}), the \emph{implicit Lur'e vector field} is
    \[ \mathsf{F}_{\text{im-Lur'e}}(x) = A x + B u(x). \]
    It is also the next-state map of the discrete-time implicit Lur'e system
    $x(k+1) = A x(k) + B u(k)$, $u(k) = \Psi\bigl(C x(k) + D u(k)\bigr)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(9.21). -/)]
def vectorField (u : (Fin n → ℝ) → Fin q → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  L.A *ᵥ x + L.B *ᵥ u x

/-- With `D = 0` and an elementwise nonlinearity, the feedback is `u(x) = ψ(Cx)`, and the
implicit Lur'e vector field is the Lur'e vector field `x ↦ Ax + Bψ(Cx)`. -/
@[blueprint "lem:lure-implicitSystem-vectorField-eq-lureField"
  (title := "Explicit Lur'e systems are implicit Lur'e systems")
  (latexEnv := "lemma")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$, $B \in \mathbb{R}^{n \times m}$,
    $C \in \mathbb{R}^{m \times n}$ and $\psi_1, \dots, \psi_m : \mathbb{R} \to \mathbb{R}$, the
    implicit Lur'e vector field (\cref{ctds:eq:vector-field:Lure-implicit}) of the system
    $(A, B, C, 0)$ with the feedback $u(x) = \psi(C x)$ is the Lur'e vector field
    (\cref{ctds:eq:vector-field:Lure}). -/)]
theorem vectorField_eq_lureField (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin m) (Fin n) ℝ) (ψ : Fin m → ℝ → ℝ) :
    (⟨A, B, C, 0⟩ : ImplicitSystem n m m).vectorField (fun x i ↦ ψ i ((C *ᵥ x) i)) =
      lureField A.mulVecLin B.mulVecLin C.mulVecLin ψ :=
  rfl

/-- The increment of the implicit Lur'e vector field is `AΔx + BΔu`. -/
@[blueprint "lem:lure-implicitSystem-vectorField-sub"
  (title := "Increments of the implicit Lur'e vector field")
  (latexEnv := "lemma")
  (statement := /-- The implicit Lur'e vector field (\cref{ctds:eq:vector-field:Lure-implicit})
    satisfies $\mathsf{F}_{\text{im-Lur'e}}(x_1) - \mathsf{F}_{\text{im-Lur'e}}(x_2) =
    A (x_1 - x_2) + B \bigl(u(x_1) - u(x_2)\bigr)$. -/)]
theorem vectorField_sub (u : (Fin n → ℝ) → Fin q → ℝ) (x₁ x₂ : Fin n → ℝ) :
    L.vectorField u x₁ - L.vectorField u x₂ = L.A *ᵥ (x₁ - x₂) + L.B *ᵥ (u x₁ - u x₂) :=
  mulVec_add_mulVec_sub L.A L.B x₁ x₂ (u x₁) (u x₂)

/-- The output-input matrix `T = [C, D; 0, I_q]`, which maps `[x; u]` to `[Cx + Du; u]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (9.22). -/
@[blueprint "ctds:eq:Lure-T"
  (title := "Output-input matrix")
  (statement := /-- For an implicit Lur'e system $(A, B, C, D)$ (\cref{def:lure-implicitSystem}),
    the \emph{output-input matrix} is
    \[ T = \begin{bmatrix} C & D \\ 0 & I_q \end{bmatrix} \in \mathbb{R}^{(m+q) \times (n+q)},
      \qquad T \begin{bmatrix} x \\ v \end{bmatrix}
      = \begin{bmatrix} C x + D v \\ v \end{bmatrix}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(9.22). -/)]
def outputInputMatrix : Matrix (Fin m ⊕ Fin q) (Fin n ⊕ Fin q) ℝ :=
  fromBlocks L.C L.D 0 1

/-- `T [x; v] = [Cx + Dv; v]`. -/
@[blueprint "lem:lure-implicitSystem-outputInputMatrix-mulVec"
  (title := "Action of the output-input matrix")
  (latexEnv := "lemma")
  (statement := /-- For $x \in \mathbb{R}^n$ and $v \in \mathbb{R}^q$, the output-input matrix $T$
    (\cref{ctds:eq:Lure-T}) satisfies
    \[ T \begin{bmatrix} x \\ v \end{bmatrix} = \begin{bmatrix} C x + D v \\ v \end{bmatrix}. \]
    -/)]
theorem outputInputMatrix_mulVec (x : Fin n → ℝ) (v : Fin q → ℝ) :
    L.outputInputMatrix *ᵥ Sum.elim x v = Sum.elim (L.C *ᵥ x + L.D *ᵥ v) v := by
  rw [outputInputMatrix, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec,
    one_mulVec, zero_add]

end ImplicitSystem

/-- The continuous-time contraction matrix `[PA + AᵀP + 2cP, PB; BᵀP, 0]`. -/
@[blueprint "def:lure-ctContractionMatrix"
  (title := "Continuous-time contraction matrix")
  (statement := /-- For $A, P \in \mathbb{R}^{n \times n}$, $B \in \mathbb{R}^{n \times q}$ and $c
    \in \mathbb{R}$,
    \[ \begin{bmatrix} P A + A^\top P + 2 c P & P B \\ B^\top P & 0 \end{bmatrix}
      \in \mathbb{R}^{(n+q) \times (n+q)}. \] -/)]
def ctContractionMatrix (A P : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin q) ℝ)
    (c : ℝ) : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ :=
  fromBlocks (P * A + Aᵀ * P + (2 * c) • P) (P * B) (Bᵀ * P) 0

/-- The discrete-time contraction matrix `[AᵀPA - ρ²P, AᵀPB; BᵀPA, BᵀPB]`. -/
@[blueprint "def:lure-dtContractionMatrix"
  (title := "Discrete-time contraction matrix")
  (statement := /-- For $A, P \in \mathbb{R}^{n \times n}$, $B \in \mathbb{R}^{n \times q}$ and
    $\rho \in \mathbb{R}$,
    \[ \begin{bmatrix} A^\top P A - \rho^2 P & A^\top P B \\ B^\top P A & B^\top P B \end{bmatrix}
      \in \mathbb{R}^{(n+q) \times (n+q)}. \] -/)]
def dtContractionMatrix (A P : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin q) ℝ)
    (ρ : ℝ) : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ :=
  fromBlocks (Aᵀ * P * A - (ρ ^ 2) • P) (Aᵀ * P * B) (Bᵀ * P * A) (Bᵀ * P * B)

/-- The continuous-time contraction form at `[Δx; Δu]` is
`2 (AΔx + BΔu)ᵀ P Δx + 2c ΔxᵀPΔx`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (9.28). -/
@[blueprint "ctds:thm:absolute-contractivity:form-ct"
  (title := "Quadratic form of the continuous-time contraction matrix")
  (latexEnv := "lemma")
  (statement := /-- For $A, P \in \mathbb{R}^{n \times n}$ with $P$ symmetric,
    $B \in \mathbb{R}^{n \times q}$ and $c \in \mathbb{R}$, the continuous-time contraction matrix
    (\cref{def:lure-ctContractionMatrix}) satisfies, for all $\Delta x \in \mathbb{R}^n$ and $\Delta
    u \in \mathbb{R}^q$,
    \[ \begin{bmatrix} \Delta x \\ \Delta u \end{bmatrix}^\top
      \begin{bmatrix} P A + A^\top P + 2 c P & P B \\ B^\top P & 0 \end{bmatrix}
      \begin{bmatrix} \Delta x \\ \Delta u \end{bmatrix}
      = 2 (A \Delta x + B \Delta u)^\top P \Delta x + 2 c\, \Delta x^\top P \Delta x. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(9.28). -/)]
theorem ctContractionMatrix_form
    {A P : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin q) ℝ} {c : ℝ}
    (hP : P.IsSymm)
    (Δx : Fin n → ℝ) (Δu : Fin q → ℝ) :
    Sum.elim Δx Δu ⬝ᵥ (ctContractionMatrix A P B c *ᵥ Sum.elim Δx Δu) =
      2 * ((A *ᵥ Δx + B *ᵥ Δu) ⬝ᵥ (P *ᵥ Δx)) + 2 * c * (Δx ⬝ᵥ (P *ᵥ Δx)) := by
  -- symmetry of `P`: `aᵀ P b = bᵀ P a`
  have hsym : ∀ a b : Fin n → ℝ, a ⬝ᵥ (P *ᵥ b) = b ⬝ᵥ (P *ᵥ a) := by
    intro a b
    rw [dotProduct_mulVec, ← mulVec_transpose, hP.eq, dotProduct_comm]
  -- moving a transpose across the dot product: `aᵀ (Eᵀ b) = (E a)ᵀ b`
  have hT : ∀ (k : ℕ) (E : Matrix (Fin n) (Fin k) ℝ) (a : Fin k → ℝ) (b : Fin n → ℝ),
      a ⬝ᵥ (Eᵀ *ᵥ b) = (E *ᵥ a) ⬝ᵥ b := by
    intro k E a b
    rw [dotProduct_mulVec, vecMul_transpose]
  -- expand the block form:
  -- `Δxᵀ(PA + AᵀP + 2cP)Δx + Δxᵀ P B Δu + Δuᵀ Bᵀ P Δx + 0`
  rw [ctContractionMatrix, dotProduct_fromBlocks_mulVec]
  simp only [add_mulVec, smul_mulVec, zero_mulVec, ← mulVec_mulVec, dotProduct_add,
    add_dotProduct, dotProduct_smul, dotProduct_zero, smul_eq_mul]
  -- bring every term to the shape `(AΔx)ᵀ P Δx` or `(BΔu)ᵀ P Δx`
  rw [hsym Δx (A *ᵥ Δx), hsym Δx (B *ᵥ Δu), hT n A, hT q B]
  ring

/-- The discrete-time contraction form at `[Δx; Δu]` is
`(AΔx + BΔu)ᵀ P (AΔx + BΔu) - ρ² ΔxᵀPΔx`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (9.29). -/
@[blueprint "ctds:thm:absolute-contractivity:form-dt"
  (title := "Quadratic form of the discrete-time contraction matrix")
  (latexEnv := "lemma")
  (statement := /-- For $A, P \in \mathbb{R}^{n \times n}$, $B \in \mathbb{R}^{n \times q}$ and
    $\rho \in \mathbb{R}$, the discrete-time contraction matrix
    (\cref{def:lure-dtContractionMatrix}) satisfies, for all $\Delta x \in \mathbb{R}^n$ and
    $\Delta u \in \mathbb{R}^q$,
    \[ \begin{bmatrix} \Delta x \\ \Delta u \end{bmatrix}^\top
      \begin{bmatrix} A^\top P A - \rho^2 P & A^\top P B \\ B^\top P A & B^\top P B \end{bmatrix}
      \begin{bmatrix} \Delta x \\ \Delta u \end{bmatrix}
      = (A \Delta x + B \Delta u)^\top P (A \Delta x + B \Delta u)
      - \rho^2\, \Delta x^\top P \Delta x. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(9.29). -/)]
theorem dtContractionMatrix_form
    {A P : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin q) ℝ} {ρ : ℝ}
    (Δx : Fin n → ℝ) (Δu : Fin q → ℝ) :
    Sum.elim Δx Δu ⬝ᵥ (dtContractionMatrix A P B ρ *ᵥ Sum.elim Δx Δu) =
      (A *ᵥ Δx + B *ᵥ Δu) ⬝ᵥ (P *ᵥ (A *ᵥ Δx + B *ᵥ Δu)) -
        ρ ^ 2 * (Δx ⬝ᵥ (P *ᵥ Δx)) := by
  -- `aᵀ (Xᵀ P Y) b = (X a)ᵀ P (Y b)`
  have key : ∀ {k l : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (Y : Matrix (Fin n) (Fin l) ℝ)
      (a : Fin k → ℝ) (b : Fin l → ℝ),
      a ⬝ᵥ ((Xᵀ * P * Y) *ᵥ b) = (X *ᵥ a) ⬝ᵥ (P *ᵥ (Y *ᵥ b)) := by
    intro k l X Y a b
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  -- expand the block form, move the transposes across, and expand the right-hand side
  rw [dtContractionMatrix, dotProduct_fromBlocks_mulVec, sub_mulVec, dotProduct_sub,
    smul_mulVec, dotProduct_smul, smul_eq_mul, key, key, key, key, mulVec_add,
    add_dotProduct, dotProduct_add, dotProduct_add]
  ring

/-- The continuous-time contraction matrix is symmetric when `P` is. -/
@[blueprint "lem:lure-ctContractionMatrix-isSymm"
  (title := "Symmetry of the continuous-time contraction matrix")
  (latexEnv := "lemma")
  (statement := /-- If $P \in \mathbb{R}^{n \times n}$ is symmetric, then the continuous-time
    contraction matrix (\cref{def:lure-ctContractionMatrix}) is symmetric for all $A$, $B$ and $c$.
    -/)]
theorem ctContractionMatrix_isSymm
    {A P : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin q) ℝ} {c : ℝ}
    (hP : P.IsSymm) :
    (ctContractionMatrix A P B c).IsSymm := by
  rw [ctContractionMatrix]
  refine IsSymm.fromBlocks ?_ ?_ (by simp [IsSymm])
  · change (P * A + Aᵀ * P + (2 * c) • P)ᵀ = P * A + Aᵀ * P + (2 * c) • P
    simp only [transpose_add, transpose_mul, transpose_smul, transpose_transpose, hP.eq]
    abel
  · rw [transpose_mul, hP.eq]

/-- The discrete-time contraction matrix is symmetric when `P` is. -/
@[blueprint "lem:lure-dtContractionMatrix-isSymm"
  (title := "Symmetry of the discrete-time contraction matrix")
  (latexEnv := "lemma")
  (statement := /-- If $P \in \mathbb{R}^{n \times n}$ is symmetric, then the discrete-time
    contraction matrix (\cref{def:lure-dtContractionMatrix}) is symmetric for all $A$, $B$ and
    $\rho$. -/)]
theorem dtContractionMatrix_isSymm
    {A P : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin q) ℝ} {ρ : ℝ}
    (hP : P.IsSymm) :
    (dtContractionMatrix A P B ρ).IsSymm := by
  rw [dtContractionMatrix]
  refine IsSymm.fromBlocks ?_ ?_ ?_
  · change (Aᵀ * P * A - (ρ ^ 2) • P)ᵀ = Aᵀ * P * A - (ρ ^ 2) • P
    simp only [transpose_sub, transpose_smul, transpose_mul, transpose_transpose, hP.eq,
      Matrix.mul_assoc]
  · rw [transpose_mul, transpose_mul, transpose_transpose, hP.eq, Matrix.mul_assoc]
  · exact isSymm_transpose_mul_mul B hP

/-- `‖K_{S,Sᶜ}‖₂ ≤ r`: the submatrix of `K` with rows in `S` and columns in `Sᶜ` has
spectral norm at most `r`, written through its bilinear form.  An empty submatrix has
norm zero, so the condition includes `0 ≤ r`. -/
@[blueprint "def:lure-offBlockNormLe"
  (title := "Norm bound on an off-diagonal block")
  (statement := /-- For $K \in \mathbb{R}^{n \times n}$, $S \subseteq \{1, \dots, n\}$ and $r \in
    \mathbb{R}$, the bound $\|K_{S,S^c}\|_2 \le r$ on the submatrix of $K$ with rows in $S$ and
    columns in the complement $S^c$ means: $r \ge 0$ and $v^\top K w \le r \|v\|_2 \|w\|_2$
    (\cref{def:vectorNorm-lpNorm}) for all $v$ vanishing outside $S$ and all $w$ vanishing on
    $S$. -/)]
def OffBlockNormLe (K : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) (r : ℝ) : Prop :=
  0 ≤ r ∧
    ∀ v w : Fin n → ℝ, (∀ i, i ∉ S → v i = 0) → (∀ j, j ∈ S → w j = 0) →
      v ⬝ᵥ (K *ᵥ w) ≤ r * (lpNorm ℝ 2 v * lpNorm ℝ 2 w)

namespace ImplicitSystem

variable (L : ImplicitSystem n m q)

/-- The multiplier term `∑ⱼ lamⱼ Tᵀ Mⱼ T` of the absolute contractivity LMI of the system `L`, with
`T` the output-input matrix. -/
@[blueprint "def:lure-implicitSystem-multiplierMatrix"
  (title := "Multiplier term of the absolute contractivity LMI")
  (statement := /-- For an implicit Lur'e system $(A, B, C, D)$ (\cref{def:lure-implicitSystem}),
    multiplier matrices $M_1, \dots, M_p \in \mathbb{R}^{(m+q) \times (m+q)}$ and weights
    $\lambda_1, \dots, \lambda_p \in \mathbb{R}$, the \emph{multiplier term} is
    \[ \sum_{j=1}^p \lambda_j T^\top M_j T \in \mathbb{R}^{(n+q) \times (n+q)}, \]
    with the output-input matrix $T$ (\cref{ctds:eq:Lure-T}). -/)]
def multiplierMatrix {p : ℕ} (M : Fin p → Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ)
    (lam : Fin p → ℝ) : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ :=
  ∑ j, lam j • (L.outputInputMatrixᵀ * M j * L.outputInputMatrix)

/-- With a single multiplier `M` and weight `lam`, the multiplier term is `lam TᵀMT`. -/
@[simp, blueprint "lem:lure-implicitSystem-multiplierMatrix-single"
  (title := "Multiplier term of a single multiplier")
  (latexEnv := "lemma")
  (statement := /-- For one multiplier matrix $M$ and one weight $\lambda$, the multiplier term
    (\cref{def:lure-implicitSystem-multiplierMatrix}) is $\lambda T^\top M T$. -/)]
theorem multiplierMatrix_single (M : Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ) (lam : ℝ) :
    L.multiplierMatrix ![M] ![lam] = lam • (L.outputInputMatrixᵀ * M * L.outputInputMatrix) := by
  simp [multiplierMatrix]

/-- The multiplier term is symmetric when every multiplier matrix is. -/
@[blueprint "lem:lure-implicitSystem-multiplierMatrix-isSymm"
  (title := "Symmetry of the multiplier term")
  (latexEnv := "lemma")
  (statement := /-- If $M_1, \dots, M_p$ are symmetric, then the multiplier term
    (\cref{def:lure-implicitSystem-multiplierMatrix}) is symmetric. -/)]
theorem multiplierMatrix_isSymm {p : ℕ} {M : Fin p → Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ}
    (lam : Fin p → ℝ) (hM : ∀ j, (M j).IsSymm) : (L.multiplierMatrix M lam).IsSymm := by
  rw [multiplierMatrix, IsSymm, transpose_sum]
  exact Finset.sum_congr rfl fun j _ ↦ ((isSymm_transpose_mul_mul _ (hM j)).smul (lam j)).eq

/-- `L.IsCTCertificate P c M lam`: the matrix `P`, the rate `c` and the multiplier weights
`lam j` satisfy the continuous-time absolute contractivity LMI of the system `L` with the
multiplier matrices `M j`:
`[PA + AᵀP + 2cP, PB; BᵀP, 0] + ∑ⱼ lamⱼ Tᵀ Mⱼ T ⪯ 0`, with `T` the output-input matrix.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (9.24). -/
@[blueprint "ctds:eq:Lure-LMI-implicit"
  (title := "Continuous-time multiplier certificate")
  (statement := /-- For an implicit Lur'e system $(A, B, C, D)$ (\cref{def:lure-implicitSystem}),
    $P \in \mathbb{R}^{n \times n}$, $c \in \mathbb{R}$, multiplier matrices $M_1, \dots, M_p \in
    \mathbb{R}^{(m+q) \times (m+q)}$ and weights $\lambda_1, \dots, \lambda_p \in \mathbb{R}$, the
    data $(P, c, M, \lambda)$ form a \emph{continuous-time multiplier certificate} if
    \[ \begin{bmatrix} P A + A^\top P + 2 c P & P B \\ B^\top P & 0 \end{bmatrix}
      + \sum_{j=1}^p \lambda_j T^\top M_j T \preceq 0, \]
    with the contraction matrix of \cref{def:lure-ctContractionMatrix} and the multiplier term of
    \cref{def:lure-implicitSystem-multiplierMatrix}.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(9.24). -/)]
def IsCTCertificate {p : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (M : Fin p → Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ) (lam : Fin p → ℝ) : Prop :=
  (-(ctContractionMatrix L.A P L.B c + L.multiplierMatrix M lam)).PosSemidef

/-- `L.IsDTCertificate P ρ M lam`: the matrix `P`, the factor `ρ` and the multiplier weights
`lam j` satisfy the discrete-time absolute contractivity LMI of the system `L` with the
multiplier matrices `M j`:
`[AᵀPA - ρ²P, AᵀPB; BᵀPA, BᵀPB] + ∑ⱼ lamⱼ Tᵀ Mⱼ T ⪯ 0`, with `T` the output-input matrix.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (9.25). -/
@[blueprint "ctds:eq:Lure-LMI-dt-implicit"
  (title := "Discrete-time multiplier certificate")
  (statement := /-- For an implicit Lur'e system $(A, B, C, D)$ (\cref{def:lure-implicitSystem}),
    $P \in \mathbb{R}^{n \times n}$, $\rho \in \mathbb{R}$, multiplier matrices $M_1, \dots, M_p
    \in \mathbb{R}^{(m+q) \times (m+q)}$ and weights $\lambda_1, \dots, \lambda_p \in \mathbb{R}$,
    the data $(P, \rho, M, \lambda)$ form a \emph{discrete-time multiplier certificate} if
    \[ \begin{bmatrix} A^\top P A - \rho^2 P & A^\top P B \\ B^\top P A & B^\top P B \end{bmatrix}
      + \sum_{j=1}^p \lambda_j T^\top M_j T \preceq 0, \]
    with the contraction matrix of \cref{def:lure-dtContractionMatrix} and the multiplier term of
    \cref{def:lure-implicitSystem-multiplierMatrix}.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(9.25). -/)]
def IsDTCertificate {p : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ)
    (M : Fin p → Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ) (lam : Fin p → ℝ) : Prop :=
  (-(dtContractionMatrix L.A P L.B ρ + L.multiplierMatrix M lam)).PosSemidef

/-- The realizable increments `(x₁ - x₂, u(x₁) - u(x₂))` of the system `L` over all nonlinearities
`Ψ` described by `M` for which `L` is well posed, all feedbacks `u` for `Ψ`, and all points
`x₁, x₂`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (9.30). -/
@[blueprint "ctds:eq:Lure-set-R"
  (title := "Realizable increments")
  (statement := /-- For an implicit Lur'e system $(A, B, C, D)$ (\cref{def:lure-implicitSystem})
    and $M \in \mathbb{R}^{(m+q) \times (m+q)}$, the set of \emph{realizable increments} consists of
    the pairs $\bigl(x_1 - x_2, u(x_1) - u(x_2)\bigr) \in \mathbb{R}^n \times \mathbb{R}^q$ over
    all maps $\Psi$ described by $M$ (\cref{ctds:def:imm-vector}) for which the system is well
    posed (\cref{ctds:def:Lure:well-posed}), all feedbacks $u$ for $\Psi$
    (\cref{def:lure-implicitSystem-isFeedback}), and all $x_1, x_2 \in \mathbb{R}^n$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(9.30). -/)]
def realizableIncrements (M : Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ) :
    Set ((Fin n → ℝ) × (Fin q → ℝ)) :=
  {z | ∃ (Ψ : (Fin m → ℝ) → Fin q → ℝ) (u : (Fin n → ℝ) → Fin q → ℝ) (x₁ x₂ : Fin n → ℝ),
    IsIncrMultiplier M Ψ ∧ L.IsWellPosed Ψ ∧ L.IsFeedback Ψ u ∧
      z = (x₁ - x₂, u x₁ - u x₂)}

/-- The multiplier term of the LMI for `D = 0`, block by block:
`[C, 0; 0, I_q]ᵀ [M₁₁, M₁₂; M₂₁, M₂₂] [C, 0; 0, I_q] = [CᵀM₁₁C, CᵀM₁₂; M₂₁C, M₂₂]`. -/
@[blueprint "lem:lure-implicitSystem-outputInputMatrix-congr-fromBlocks"
  (title := "Multiplier term of the LMI by blocks")
  (latexEnv := "lemma")
  (statement := /-- Let $(A, B, C, D)$ be an implicit Lur'e system (\cref{def:lure-implicitSystem})
    with $D = 0$.  For $M_{11} \in \mathbb{R}^{m \times m}$, $M_{12} \in \mathbb{R}^{m \times q}$,
    $M_{21} \in \mathbb{R}^{q \times m}$ and $M_{22} \in \mathbb{R}^{q \times q}$, the output-input
    matrix $T$ (\cref{ctds:eq:Lure-T}) satisfies
    \[ T^\top \begin{bmatrix} M_{11} & M_{12} \\ M_{21} & M_{22} \end{bmatrix} T
      = \begin{bmatrix} C^\top M_{11} C & C^\top M_{12} \\ M_{21} C & M_{22} \end{bmatrix}. \] -/)]
theorem outputInputMatrix_congr_fromBlocks {L : ImplicitSystem n m q} (hD : L.D = 0)
    (M₁₁ : Matrix (Fin m) (Fin m) ℝ) (M₁₂ : Matrix (Fin m) (Fin q) ℝ)
    (M₂₁ : Matrix (Fin q) (Fin m) ℝ) (M₂₂ : Matrix (Fin q) (Fin q) ℝ) :
    L.outputInputMatrixᵀ * fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ * L.outputInputMatrix =
      fromBlocks (L.Cᵀ * M₁₁ * L.C) (L.Cᵀ * M₁₂) (M₂₁ * L.C) M₂₂ := by
  simp [outputInputMatrix, hD, fromBlocks_transpose, fromBlocks_multiply]

end ImplicitSystem

/-- `P` certifies the absolute rate `c` for the weight `F` and the cost class `(ν, ℓ)`:
`PFQ + QFᵀP ⪯ -2cP` for every symmetric `Q` with `νIₙ ⪯ Q ⪯ ℓIₙ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (9.40). -/
@[blueprint "ctds:eq:wg-absolute-rate"
  (title := "Certificate of an absolute rate")
  (statement := /-- For $P, F \in \mathbb{R}^{n \times n}$ and $\nu, \ell, c \in \mathbb{R}$, the
    matrix $P$ \emph{certifies the absolute rate} $c$ for the weight $F$ and the cost class $(\nu,
    \ell)$ if
    \[ P F Q + Q F^\top P \preceq -2 c P \]
    for every symmetric $Q \in \mathbb{R}^{n \times n}$ with $\nu I_n \preceq Q \preceq \ell I_n$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(9.40). -/)]
def CertifiesAbsoluteRate (P F : Matrix (Fin n) (Fin n) ℝ) (ν ℓ c : ℝ) : Prop :=
  ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.IsSymm → (Q - ν • 1).PosSemidef → (ℓ • 1 - Q).PosSemidef →
    (-(P * F * Q + Q * Fᵀ * P + (2 * c) • P)).PosSemidef

/-- The design matrix
`Φ(Q, Y, K_Ψ) = [AQ + QAᵀ + BY + YᵀBᵀ + 2cQ, B_Ψ + BK_Ψ + QCᵀM₁₂; ⋆, M₂₂]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (9.53). -/
@[blueprint "ctds:eq:design-LMI-base:matrix"
  (title := "Design matrix")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$, $B \in \mathbb{R}^{n \times k}$,
    $B_\Psi \in \mathbb{R}^{n \times q}$, $C \in \mathbb{R}^{m \times n}$,
    $M_{12} \in \mathbb{R}^{m \times q}$, $M_{22} \in \mathbb{R}^{q \times q}$, $c \in \mathbb{R}$,
    $Q \in \mathbb{R}^{n \times n}$, $Y \in \mathbb{R}^{k \times n}$ and
    $K_\Psi \in \mathbb{R}^{k \times q}$, the \emph{design matrix} is
    \[ \Phi(Q, Y, K_\Psi) = \begin{bmatrix}
      A Q + Q A^\top + B Y + Y^\top B^\top + 2 c Q & B_\Psi + B K_\Psi + Q C^\top M_{12} \\
      B_\Psi^\top + K_\Psi^\top B^\top + M_{12}^\top C Q & M_{22} \end{bmatrix}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(9.53). -/)]
def designMatrix {k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ)
    (BΨ : Matrix (Fin n) (Fin q) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (M₁₂ : Matrix (Fin m) (Fin q) ℝ) (M₂₂ : Matrix (Fin q) (Fin q) ℝ)
    (c : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (Y : Matrix (Fin k) (Fin n) ℝ) (KΨ : Matrix (Fin k) (Fin q) ℝ) :
    Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ :=
  fromBlocks (A * Q + Q * Aᵀ + B * Y + Yᵀ * Bᵀ + (2 * c) • Q) (BΨ + B * KΨ + Q * Cᵀ * M₁₂)
    (BΨᵀ + KΨᵀ * Bᵀ + M₁₂ᵀ * C * Q) M₂₂

/-- The bordered design matrix `[Φ, [QCᵀGᵀ; 0]; [GCQ, 0], -I_r]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (9.54). -/
@[blueprint "ctds:eq:design-LMI-bordered:matrix"
  (title := "Bordered design matrix")
  (statement := /-- With the data of the design matrix $\Phi(Q, Y, K_\Psi)$
    (\cref{ctds:eq:design-LMI-base:matrix}) and $G \in \mathbb{R}^{r \times m}$, the
    \emph{bordered design matrix} is
    \[ \begin{bmatrix} \Phi(Q, Y, K_\Psi) & \begin{bmatrix} Q C^\top G^\top \\ 0 \end{bmatrix} \\
      \begin{bmatrix} G C Q & 0 \end{bmatrix} & -I_r \end{bmatrix}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(9.54). -/)]
def borderedDesignMatrix {k r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin k) ℝ) (BΨ : Matrix (Fin n) (Fin q) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (M₁₂ : Matrix (Fin m) (Fin q) ℝ) (M₂₂ : Matrix (Fin q) (Fin q) ℝ)
    (G : Matrix (Fin r) (Fin m) ℝ) (c : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (Y : Matrix (Fin k) (Fin n) ℝ) (KΨ : Matrix (Fin k) (Fin q) ℝ) :
    Matrix ((Fin n ⊕ Fin q) ⊕ Fin r) ((Fin n ⊕ Fin q) ⊕ Fin r) ℝ :=
  fromBlocks (designMatrix A B BΨ C M₁₂ M₂₂ c Q Y KΨ) (fromRows (Q * Cᵀ * Gᵀ) 0)
    (fromCols (G * C * Q) 0) (-1)

/-- The form of the design matrix at `[ξ; Δu]`, with `Q` symmetric and `Δx = Qξ`: twice the
closed-loop increment paired with `ξ`, plus `2c Δxᵀξ` and the multiplier terms without `M₁₁`. -/
@[blueprint "lem:lure-designMatrix-form"
  (title := "Quadratic form of the design matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $Q \in \mathbb{R}^{n \times n}$ be symmetric, and let $\xi, \Delta x \in
    \mathbb{R}^n$ satisfy $Q \xi = \Delta x$. For every $\Delta u \in \mathbb{R}^q$, the design
    matrix $\Phi(Q, Y, K_\Psi)$ (\cref{ctds:eq:design-LMI-base:matrix}) satisfies
    \[ \begin{bmatrix} \xi \\ \Delta u \end{bmatrix}^\top \Phi(Q, Y, K_\Psi)
      \begin{bmatrix} \xi \\ \Delta u \end{bmatrix}
      = 2 \bigl(A \Delta x + B Y \xi + (B_\Psi + B K_\Psi) \Delta u\bigr)^\top \xi
      + 2 c \Delta x^\top \xi + (C \Delta x)^\top M_{12} \Delta u
      + \Delta u^\top M_{12}^\top C \Delta x + \Delta u^\top M_{22} \Delta u. \] -/)]
theorem designMatrix_form
    {k : ℕ} {A Q : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin k) ℝ}
    {BΨ : Matrix (Fin n) (Fin q) ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    {M₁₂ : Matrix (Fin m) (Fin q) ℝ} {M₂₂ : Matrix (Fin q) (Fin q) ℝ} {Y : Matrix (Fin k) (Fin n) ℝ}
    {KΨ : Matrix (Fin k) (Fin q) ℝ} {c : ℝ} {Δx ξ : Fin n → ℝ}
    (hQs : Q.IsSymm)
    (hξ : Q *ᵥ ξ = Δx)
    (Δu : Fin q → ℝ) :
    Sum.elim ξ Δu ⬝ᵥ (designMatrix A B BΨ C M₁₂ M₂₂ c Q Y KΨ *ᵥ Sum.elim ξ Δu) =
      2 * ((A *ᵥ Δx + B *ᵥ (Y *ᵥ ξ) + (BΨ + B * KΨ) *ᵥ Δu) ⬝ᵥ ξ) + 2 * c * (Δx ⬝ᵥ ξ) +
        ((C *ᵥ Δx) ⬝ᵥ (M₁₂ *ᵥ Δu) + Δu ⬝ᵥ (M₁₂ᵀ *ᵥ (C *ᵥ Δx)) + Δu ⬝ᵥ (M₂₂ *ᵥ Δu)) := by
  have hQsym : ∀ a b : Fin n → ℝ, a ⬝ᵥ (Q *ᵥ b) = (Q *ᵥ a) ⬝ᵥ b := fun a b ↦ by
    simpa [hQs.eq] using dotProduct_transpose_mulVec_left Q a b
  -- upper-left block
  have e1 : ξ ⬝ᵥ ((A * Q + Q * Aᵀ + B * Y + Yᵀ * Bᵀ + (2 * c) • Q) *ᵥ ξ) =
      2 * ((A *ᵥ Δx) ⬝ᵥ ξ + (B *ᵥ (Y *ᵥ ξ)) ⬝ᵥ ξ) + 2 * c * (Δx ⬝ᵥ ξ) := by
    simp only [add_mulVec, smul_mulVec, ← mulVec_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    rw [hξ, hQsym ξ (Aᵀ *ᵥ ξ), hξ, dotProduct_transpose_mulVec_left A Δx ξ,
      dotProduct_transpose_mulVec_left Y ξ (Bᵀ *ᵥ ξ),
      dotProduct_transpose_mulVec_left B (Y *ᵥ ξ) ξ, dotProduct_comm ξ (A *ᵥ Δx),
      dotProduct_comm ξ (B *ᵥ (Y *ᵥ ξ)), dotProduct_comm ξ Δx]
    ring
  -- upper-right block
  have e2 : ξ ⬝ᵥ ((BΨ + B * KΨ + Q * Cᵀ * M₁₂) *ᵥ Δu) =
      ((BΨ + B * KΨ) *ᵥ Δu) ⬝ᵥ ξ + (C *ᵥ Δx) ⬝ᵥ (M₁₂ *ᵥ Δu) := by
    rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
      hQsym ξ (Cᵀ *ᵥ (M₁₂ *ᵥ Δu)), hξ, dotProduct_transpose_mulVec_left C Δx (M₁₂ *ᵥ Δu),
      dotProduct_comm ξ ((BΨ + B * KΨ) *ᵥ Δu)]
  -- lower-left block
  have e3 : Δu ⬝ᵥ ((BΨᵀ + KΨᵀ * Bᵀ + M₁₂ᵀ * C * Q) *ᵥ ξ) =
      ((BΨ + B * KΨ) *ᵥ Δu) ⬝ᵥ ξ + Δu ⬝ᵥ (M₁₂ᵀ *ᵥ (C *ᵥ Δx)) := by
    rw [← transpose_mul, ← transpose_add, add_mulVec, dotProduct_add,
      dotProduct_transpose_mulVec_left, ← mulVec_mulVec, ← mulVec_mulVec, hξ]
  rw [designMatrix, dotProduct_fromBlocks_mulVec, e1, e2, e3, add_dotProduct, add_dotProduct]
  ring

/-- The form of the bordered design matrix at `[ξ; Δu; w]`, with `Q` symmetric and `Δx = Qξ`:
the form of the design matrix plus `2 wᵀGCΔx - wᵀw`. -/
@[blueprint "lem:lure-borderedDesignMatrix-form"
  (title := "Quadratic form of the bordered design matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $Q \in \mathbb{R}^{n \times n}$ be symmetric, and let $\xi, \Delta x \in
    \mathbb{R}^n$ satisfy $Q \xi = \Delta x$. For every $\Delta u \in \mathbb{R}^q$ and $w \in
    \mathbb{R}^r$, the form of the bordered design matrix
    (\cref{ctds:eq:design-LMI-bordered:matrix}) at $[\xi; \Delta u; w]$ equals the form of the
    design matrix $\Phi(Q, Y, K_\Psi)$ (\cref{ctds:eq:design-LMI-base:matrix}) at
    $[\xi; \Delta u]$ plus $2 w^\top G C \Delta x - w^\top w$. -/)]
theorem borderedDesignMatrix_form
    {k r : ℕ} {A Q : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin k) ℝ}
    {BΨ : Matrix (Fin n) (Fin q) ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    {M₁₂ : Matrix (Fin m) (Fin q) ℝ} {M₂₂ : Matrix (Fin q) (Fin q) ℝ} {G : Matrix (Fin r) (Fin m) ℝ}
    {Y : Matrix (Fin k) (Fin n) ℝ} {KΨ : Matrix (Fin k) (Fin q) ℝ} {c : ℝ} {Δx ξ : Fin n → ℝ}
    (hQs : Q.IsSymm)
    (hξ : Q *ᵥ ξ = Δx)
    (Δu : Fin q → ℝ)
    (w : Fin r → ℝ) :
    Sum.elim (Sum.elim ξ Δu) w ⬝ᵥ
        (borderedDesignMatrix A B BΨ C M₁₂ M₂₂ G c Q Y KΨ *ᵥ Sum.elim (Sum.elim ξ Δu) w) =
      Sum.elim ξ Δu ⬝ᵥ (designMatrix A B BΨ C M₁₂ M₂₂ c Q Y KΨ *ᵥ Sum.elim ξ Δu) +
        2 * (w ⬝ᵥ (G *ᵥ (C *ᵥ Δx))) - w ⬝ᵥ w := by
  -- the border blocks `[X; 0]` and `[X, 0]`
  have hrows : fromRows (Q * Cᵀ * Gᵀ) (0 : Matrix (Fin q) (Fin r) ℝ) *ᵥ w =
      Sum.elim ((Q * Cᵀ * Gᵀ) *ᵥ w) 0 := by
    funext i
    rcases i with i | i <;> simp [mulVec, dotProduct]
  have hcols : fromCols (G * C * Q) (0 : Matrix (Fin r) (Fin q) ℝ) *ᵥ Sum.elim ξ Δu =
      (G * C * Q) *ᵥ ξ := by
    funext i
    simp [mulVec, dotProduct, Fintype.sum_sum_type]
  have e1 : ξ ⬝ᵥ ((Q * Cᵀ * Gᵀ) *ᵥ w) = w ⬝ᵥ (G *ᵥ (C *ᵥ Δx)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hQs.eq, dotProduct_transpose_mulVec_left, hξ,
      dotProduct_transpose_mulVec_left, dotProduct_transpose_mulVec_left, dotProduct_comm]
  rw [borderedDesignMatrix, dotProduct_fromBlocks_mulVec, hrows, hcols,
    sumElim_dotProduct_sumElim, dotProduct_zero, e1, ← mulVec_mulVec, ← mulVec_mulVec, hξ,
    neg_mulVec, one_mulVec, dotProduct_neg]
  ring

namespace ImplicitSystem

variable (L : ImplicitSystem n m q)

/-- The closed loop of the plant `ẋ = Ax + Bv + B_Ψ u`, `y = Cx + Du`, `u = Ψ(y)`, whose Lur'e part
`(A, B_Ψ, C, D)` is `L`, under the static feedback `v = Kx + K_Ψ u`: the implicit Lur'e system
`(A + BK, B_Ψ + BK_Ψ, C, D)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (9.50). -/
@[blueprint "ctds:eq:Lure-closed-loop"
  (title := "Closed loop of a feedback design")
  (statement := /-- Let $(A, B_\Psi, C, D)$ be an implicit Lur'e system
    (\cref{def:lure-implicitSystem}), the Lur'e part of the plant
    $\dot x = A x + B v + B_\Psi u$, $u = \Psi(C x + D u)$, with control input
    $v \in \mathbb{R}^k$ and $B \in \mathbb{R}^{n \times k}$.  For gains
    $K \in \mathbb{R}^{k \times n}$ and $K_\Psi \in \mathbb{R}^{k \times q}$, the \emph{closed loop}
    under the feedback $v = K x + K_\Psi u$ is the implicit Lur'e system
    $(A + B K, B_\Psi + B K_\Psi, C, D)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(9.50). -/)]
def closedLoop {k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) (K : Matrix (Fin k) (Fin n) ℝ)
    (KΨ : Matrix (Fin k) (Fin q) ℝ) : ImplicitSystem n m q :=
  ⟨L.A + B * K, L.B + B * KΨ, L.C, L.D⟩

/-- `L.IsDesignCertificate B M₁₂ M₂₂ c Q Y KΨ`: the design LMI `Φ(Q, Y, K_Ψ) ⪯ 0` of the plant
with Lur'e part `L = (A, B_Ψ, C, D)` and control input matrix `B`, for the multiplier blocks
`M₁₂`, `M₂₂` and the rate `c`.  The design matrix uses `A`, `B_Ψ` and `C`, and the design
theorems assume `D = 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (9.53). -/
@[blueprint "ctds:eq:design-LMI-base:lmi"
  (title := "Design certificate")
  (statement := /-- In the setting of \cref{ctds:eq:Lure-closed-loop}, for
    $M_{12} \in \mathbb{R}^{m \times q}$, $M_{22} \in \mathbb{R}^{q \times q}$, $c \in \mathbb{R}$,
    $Q \in \mathbb{R}^{n \times n}$, $Y \in \mathbb{R}^{k \times n}$ and
    $K_\Psi \in \mathbb{R}^{k \times q}$, the data form a \emph{design certificate} if the design
    matrix of \cref{ctds:eq:design-LMI-base:matrix} satisfies $\Phi(Q, Y, K_\Psi) \preceq 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(9.53). -/)]
def IsDesignCertificate {k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) (M₁₂ : Matrix (Fin m) (Fin q) ℝ)
    (M₂₂ : Matrix (Fin q) (Fin q) ℝ) (c : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (Y : Matrix (Fin k) (Fin n) ℝ) (KΨ : Matrix (Fin k) (Fin q) ℝ) : Prop :=
  (-(designMatrix L.A B L.B L.C M₁₂ M₂₂ c Q Y KΨ)).PosSemidef

/-- `L.IsBorderedDesignCertificate B M₁₂ M₂₂ G c Q Y KΨ`: the bordered design LMI of the plant with
Lur'e part `L = (A, B_Ψ, C, D)` and control input matrix `B`, for a factor `G` of the multiplier
block `M₁₁ = GᵀG`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (9.54). -/
@[blueprint "ctds:eq:design-LMI-bordered:lmi"
  (title := "Bordered design certificate")
  (statement := /-- In the setting of \cref{ctds:eq:design-LMI-base:lmi}, for
    $G \in \mathbb{R}^{r \times m}$, the data form a \emph{bordered design certificate} if the
    bordered design matrix (\cref{ctds:eq:design-LMI-bordered:matrix}) is negative semidefinite.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(9.54). -/)]
def IsBorderedDesignCertificate {k r : ℕ} (B : Matrix (Fin n) (Fin k) ℝ)
    (M₁₂ : Matrix (Fin m) (Fin q) ℝ) (M₂₂ : Matrix (Fin q) (Fin q) ℝ)
    (G : Matrix (Fin r) (Fin m) ℝ) (c : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (Y : Matrix (Fin k) (Fin n) ℝ) (KΨ : Matrix (Fin k) (Fin q) ℝ) : Prop :=
  (-(borderedDesignMatrix L.A B L.B L.C M₁₂ M₂₂ G c Q Y KΨ)).PosSemidef

end ImplicitSystem

end Lure
