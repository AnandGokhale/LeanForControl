/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import ControlLib.Contraction.Norms.Defs
public import ControlLib.MatrixAlgebra.Complexify
public import ControlLib.MatrixAlgebra.Laplacian
public import ControlLib.Systems.Continuous
public import Mathlib.Analysis.Matrix.Order
import ControlLib.Contraction.Norms.WeightedNorm

/-!
# Semicontracting systems: definitions

The definitions for semicontracting systems: the probability simplex and the essential spectral
radius and abscissa; orthogonal splits, perpendicular complements and perpendicular projections;
the kernel of a seminorm; the induced matrix seminorm and the log seminorm; the disagreement,
max-min, positive semidefinite, projection, distance, dual and weighted disagreement seminorms;
positive semidefinite matrices with a given kernel; semicontracting vector fields; the ergodic
coefficient, the total variation distance and the overlap rate; the rate of a set of Laplacians;
the network vector field of diffusively-coupled systems, its Jacobian and its heterogeneity; the
average Jacobian; and the modal disagreement seminorm `(Σ_k ‖Q z_k‖_p²)^{1/2}` of the disagreement
modes `z_k = (v_kᵀ ⊗ I_d) x`, with its formula as a sum of squares.
-/

@[expose] public section

open Matrix Set Filter Topology VectorNorm
open scoped MatrixOrder

namespace Semicontraction

variable {ι κ κ₁ κ₂ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]

/-- The probability simplex `Δₙ`. -/
@[blueprint "def:semicontraction-simplex"
  (title := "Probability simplex")
  (statement := /-- The \emph{probability simplex} is $\Delta_n = \{\pi \in \mathbb{R}^n : \pi_i \ge
    0 \text{ for all } i,\ \sum_i \pi_i = 1\}$. -/)]
def simplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {π | (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1}

omit [DecidableEq ι] in
/-- Membership in the probability simplex. -/
theorem mem_simplex_iff {π : ι → ℝ} :
    π ∈ simplex ι ↔ (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1 :=
  Iff.rfl

/-- The essential spectral radius `ρ_ess(A) = max {|λ| : λ ∈ spec(A) \ {1}}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.21(i). -/
@[blueprint "ctds:lemma:disagreement-seminorms:symmetric:ess-spec-radius"
  (title := "Essential spectral radius")
  (statement := /-- The \emph{essential spectral radius} of $A \in \mathbb{R}^{n \times n}$ is
    $\rho_{\mathrm{ess}}(A) = \max\{|\lambda| : \lambda \in \operatorname{spec}(A) \setminus
    \{1\}\}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~11.21 (i). -/)]
noncomputable def essSpecRadius (A : Matrix κ κ ℝ) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖z‖) '' (spectrum ℂ A.complexify \ {1}))

/-- The essential spectral abscissa `α_ess(M) = max {Re λ : λ ∈ spec(M) \ {0}}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.21(i). -/
@[blueprint "ctds:lemma:disagreement-seminorms:symmetric:ess-spec-abscissa"
  (title := "Essential spectral abscissa")
  (statement := /-- The \emph{essential spectral abscissa} of $M \in \mathbb{R}^{n \times n}$ is
    $\alpha_{\mathrm{ess}}(M) = \max\{\operatorname{Re} \lambda : \lambda \in
    \operatorname{spec}(M) \setminus \{0\}\}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~11.21 (i). -/)]
noncomputable def essSpecAbscissa (M : Matrix κ κ ℝ) : ℝ :=
  sSup (Complex.re '' (spectrum ℂ M.complexify \ {0}))

/-- The input-free system `ẋ = f(t, x)`, with no output. -/
@[blueprint "def:semicontraction-ode"
  (title := "Input-free system")
  (statement := /-- The input-free system $\dot x = f(t, x)$, a continuous-time system with no input
    and no output. -/)]
abbrev ode {E : Type*} (f : ℝ → E → E) : ContinuousSystem E Unit Unit :=
  ContinuousSystem.autonomous f fun _ _ ↦ ()

/-- The columns of `Vp` and `Vq` together form an orthonormal basis:
`[Vp Vq]` is an orthonormal matrix. -/
@[blueprint "def:semicontraction-isOrthSplit"
  (title := "Orthogonal split")
  (statement := /-- Matrices $V_p \in \mathbb{R}^{n \times k}$ and $V_q \in \mathbb{R}^{n \times
    (n-k)}$ form an \emph{orthogonal split} if $[V_p\ V_q]$ is an orthonormal matrix:
    $V_p^\top V_p = I$, $V_q^\top V_q = I$, $V_p^\top V_q = 0$ and
    $V_p V_p^\top + V_q V_q^\top = I_n$. -/)]
def IsOrthSplit (Vp : Matrix ι κ₁ ℝ) (Vq : Matrix ι κ₂ ℝ) : Prop :=
  Vpᵀ * Vp = 1 ∧ Vqᵀ * Vq = 1 ∧ Vpᵀ * Vq = 0 ∧ Vp * Vpᵀ + Vq * Vqᵀ = 1

/-- The perpendicular complement `Kᗮ = {w : wᵀ v = 0 for all v ∈ K}` of a subspace `K`. -/
@[blueprint "def:semicontraction-perp"
  (title := "Perpendicular complement")
  (statement := /-- The \emph{perpendicular complement} of a subspace $\mathcal{K} \subseteq
    \mathbb{R}^n$ is $\mathcal{K}^\perp = \{w \in \mathbb{R}^n : w^\top v = 0 \text{ for all } v \in
    \mathcal{K}\}$. -/)]
def perp (K : Submodule ℝ (ι → ℝ)) : Submodule ℝ (ι → ℝ) where
  carrier := {w | ∀ v ∈ K, w ⬝ᵥ v = 0}
  zero_mem' v _ := zero_dotProduct v
  add_mem' {w w'} hw hw' v hv := by rw [add_dotProduct, hw v hv, hw' v hv, add_zero]
  smul_mem' a w hw v hv := by rw [smul_dotProduct, hw v hv, smul_zero]

/-- `Π` is the orthogonal projection onto `Kᗮ`: `Π v ∈ Kᗮ` and `v - Π v ∈ K` for every `v`. -/
@[blueprint "def:semicontraction-isPerpProj"
  (title := "Perpendicular projection")
  (statement := /-- A matrix $\Pi \in \mathbb{R}^{n \times n}$ is the \emph{orthogonal projection
    onto $\mathcal{K}^\perp$} (\cref{def:semicontraction-perp}) if $\Pi v \in \mathcal{K}^\perp$ and
    $v - \Pi v \in \mathcal{K}$ for every $v \in \mathbb{R}^n$. -/)]
def IsPerpProj (K : Submodule ℝ (ι → ℝ)) (Pr : Matrix ι ι ℝ) : Prop :=
  ∀ v, Pr *ᵥ v ∈ perp K ∧ v - Pr *ᵥ v ∈ K

omit [DecidableEq ι] in
/-- Membership in the perpendicular complement. -/
theorem mem_perp_iff {K : Submodule ℝ (ι → ℝ)} {w : ι → ℝ} :
    w ∈ perp K ↔ ∀ v ∈ K, w ⬝ᵥ v = 0 :=
  Iff.rfl

omit [DecidableEq ι] in
/-- A vector in a subspace and in its perpendicular complement is zero. -/
@[blueprint "lem:semicontraction-eq-zero-of-mem-of-mem-perp"
  (title := "A subspace meets its perpendicular complement in zero")
  (latexEnv := "lemma")
  (statement := /-- If $w \in \mathcal{K}$ and $w \in \mathcal{K}^\perp$
    (\cref{def:semicontraction-perp}), then $w = 0$. -/)
  (proof := /-- $w^\top w = 0$. -/)]
theorem eq_zero_of_mem_of_mem_perp {K : Submodule ℝ (ι → ℝ)} {w : ι → ℝ}
    (hK : w ∈ K) (hperp : w ∈ perp K) :
    w = 0 :=
  dotProduct_self_eq_zero.1 (hperp w hK)

/-- The kernel `{v : p v = 0}` of a seminorm, a subspace.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Definition 11.1. -/
@[blueprint "ctds:sec:seminorms:kernel"
  (title := "Kernel of a seminorm")
  (statement := /-- The \emph{kernel} of a seminorm $\|\cdot\|$ on $\mathbb{R}^n$ is the subspace
    $\ker \|\cdot\| = \{v \in \mathbb{R}^n : \|v\| = 0\}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Definition~11.1. -/)]
def kernel (p : Seminorm ℝ (ι → ℝ)) : Submodule ℝ (ι → ℝ) where
  carrier := {v | p v = 0}
  zero_mem' := map_zero p
  add_mem' {v w} hv hw :=
    le_antisymm ((map_add_le_add p v w).trans (by simp_all)) (apply_nonneg p _)
  smul_mem' a v hv := by simp_all [map_smul_eq_mul]

omit [Fintype ι] [DecidableEq ι] in
/-- Membership in the kernel of a seminorm. -/
theorem mem_kernel_iff {p : Seminorm ℝ (ι → ℝ)} {v : ι → ℝ} :
    v ∈ kernel p ↔ p v = 0 :=
  Iff.rfl

/-- The disagreement seminorm `‖x‖_{2,Πₙ} = ‖Πₙ x‖₂`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 11.2(ii). -/
@[blueprint "ctds:exa:seminorms:ii:disagreement"
  (title := "Disagreement seminorm")
  (statement := /-- The \emph{disagreement seminorm} on $\mathbb{R}^n$ is $\|x\|_{2,\Pi_n} = \|\Pi_n
    x\|_2$ (\cref{def:laplacian-consensusProj}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Example~11.2 (ii). -/)]
noncomputable def disagreement (ι : Type*) [Fintype ι] [DecidableEq ι] : Seminorm ℝ (ι → ℝ) :=
  (lpNorm ℝ 2).toSeminorm.comp (consensusProj ι).mulVecLin

/-- The disagreement seminorm is `x ↦ ‖Πₙ x‖₂`. -/
theorem disagreement_apply (x : ι → ℝ) :
    disagreement ι x = lpNorm ℝ 2 (consensusProj ι *ᵥ x) :=
  rfl

/-- The max-min function `max_i xᵢ - min_i xᵢ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (11.5). -/
@[blueprint "ctds:eq:maxmin-seminorm"
  (title := "Max-min function")
  (statement := /-- For $n \ge 1$, the \emph{max-min function} is
    $x \mapsto \max_i x_i - \min_i x_i$ on $\mathbb{R}^n$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), equation~(11.5). -/)]
noncomputable def maxmin [Nonempty ι] (x : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty x - Finset.univ.inf' Finset.univ_nonempty x

omit [DecidableEq ι] in
/-- `m` is a median of the entries of `x`: at most half of the entries are `< m` and at most
half of the entries are `> m`. -/
@[blueprint "def:semicontraction-isMedian"
  (title := "Median")
  (statement := /-- A number $m \in \mathbb{R}$ is a \emph{median} of the entries of
    $x \in \mathbb{R}^n$ if at most half of the entries are smaller than $m$ and at most half of
    the entries are larger than $m$: $2 \, |\{i : x_i < m\}| \le n$ and
    $2 \, |\{i : x_i > m\}| \le n$. -/)]
def IsMedian (x : ι → ℝ) (m : ℝ) : Prop :=
  2 * (Finset.univ.filter fun i ↦ x i < m).card ≤ Fintype.card ι ∧
    2 * (Finset.univ.filter fun i ↦ m < x i).card ≤ Fintype.card ι

/-- The induced matrix seminorm: the supremum of `p (A v)` over `v ⊥ kernel p` with `p v = 1`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Definition 11.4(i). -/
@[blueprint "ctds:def:induced-norm:seminorm"
  (title := "Induced matrix seminorm")
  (statement := /-- The \emph{induced matrix seminorm} of $A \in \mathbb{R}^{n \times n}$ with
    respect to a seminorm $\|\cdot\|$ is
    \[ \|A\| = \sup\{\|A v\| : v \in (\ker \|\cdot\|)^\perp,\ \|v\| = 1\} \]
    (\cref{ctds:sec:seminorms:kernel}, \cref{def:semicontraction-perp}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Definition~11.4 (i). -/)]
noncomputable def inducedSeminorm (p : Seminorm ℝ (ι → ℝ)) (A : Matrix ι ι ℝ) : ℝ :=
  sSup ((fun v ↦ p (A *ᵥ v)) '' {v | v ∈ perp (kernel p) ∧ p v = 1})

/-- The induced matrix log seminorm `lim_{h → 0⁺} (‖Iₙ + h A‖ - 1) / h`, written as the right
derivative at `0` of `h ↦ ‖Iₙ + h A‖`, as ControlLib's `logNorm`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Definition 11.4(ii). -/
@[blueprint "ctds:def:induced-norm:log-seminorm"
  (title := "Induced matrix log seminorm")
  (statement := /-- The \emph{induced matrix log seminorm} of $A \in \mathbb{R}^{n \times n}$ is the
    right derivative at $h = 0$ of $h \mapsto \|I_n + h A\|$, where $\|\cdot\|$ is the induced
    matrix seminorm (\cref{ctds:def:induced-norm:seminorm}), that is,
    $\mu(A) = \lim_{h \to 0^+} (\|I_n + h A\| - 1)/h$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Definition~11.4 (ii). -/)]
noncomputable def logSeminorm (p : Seminorm ℝ (ι → ℝ)) (A : Matrix ι ι ℝ) : ℝ :=
  derivWithin (fun h : ℝ ↦ inducedSeminorm p (1 + h • A)) (Ioi 0) 0

/-- The weighted seminorm `‖v‖_{2,P^{1/2}} = ‖P^{1/2} v‖₂ = √(vᵀ P v)` of a positive
semidefinite `P`, with Mathlib's matrix square root `CFC.sqrt`. -/
@[blueprint "def:semicontraction-psdSeminorm"
  (title := "Positive semidefinite weighted seminorm")
  (statement := /-- For a positive semidefinite $P \in \mathbb{R}^{n \times n}$, the seminorm
    $\|v\|_{2,P^{1/2}} = \|P^{1/2} v\|_2$, with $P^{1/2}$ the positive semidefinite square
    root of $P$. -/)]
noncomputable def psdSeminorm (P : Matrix ι ι ℝ) : Seminorm ℝ (ι → ℝ) :=
  (lpNorm ℝ 2).toSeminorm.comp (CFC.sqrt P).mulVecLin

/-- The seminorm `psdSeminorm P` is `v ↦ ‖P^{1/2} v‖₂`. -/
theorem psdSeminorm_apply (P : Matrix ι ι ℝ) (v : ι → ℝ) :
    psdSeminorm P v = lpNorm ℝ 2 (CFC.sqrt P *ᵥ v) :=
  rfl

/-- `P ⪰ 0` has kernel `K`: `P` is positive semidefinite and `P v = 0` exactly for `v ∈ K`. -/
@[blueprint "def:semicontraction-isPsdWithKernel"
  (title := "Positive semidefinite matrix with a given kernel")
  (statement := /-- A matrix $P \in \mathbb{R}^{n \times n}$ is \emph{positive semidefinite with
    kernel $\mathcal{K}$} if $P = P^\top \succeq 0$ and, for every $v \in \mathbb{R}^n$,
    $P v = \mathbb{0}_n$ if and only if $v \in \mathcal{K}$. -/)]
structure IsPsdWithKernel (K : Submodule ℝ (ι → ℝ)) (P : Matrix ι ι ℝ) : Prop where
  /-- The matrix is positive semidefinite. -/
  posSemidef : P.PosSemidef
  /-- The kernel of the matrix is `K`. -/
  mulVec_eq_zero_iff (v : ι → ℝ) : P *ᵥ v = 0 ↔ v ∈ K

/-- The vector field with Jacobian `J` is strongly infinitesimally semicontracting with rate `c`:
`μ(J t x) ≤ -c` for all `t` and `x`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Definition 11.10. -/
@[blueprint "ctds:def:semicontracting"
  (title := "Strongly infinitesimally semicontracting")
  (statement := /-- A vector field with Jacobian $J(t, x)$ is \emph{strongly infinitesimally
    semicontracting} with rate $c$ with respect to a seminorm $\|\cdot\|$ if $\mu(J(t, x)) \le -c$
    for all $t$ and $x$, where $\mu$ is the log seminorm
    (\cref{ctds:def:induced-norm:log-seminorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Definition~11.10. -/)]
def IsSemicontracting (p : Seminorm ℝ (ι → ℝ)) (J : ℝ → (ι → ℝ) → Matrix ι ι ℝ) (c : ℝ) :
    Prop :=
  ∀ t x, logSeminorm p (J t x) ≤ -c

/-- The seminorm `|x₁ - x₂|` on `ℝ²`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 11.13. -/
@[blueprint "ctds:exa:perpendicular+parallel:seminorm"
  (title := "Difference seminorm on the plane")
  (statement := /-- The seminorm $x \mapsto |x_1 - x_2|$ on $\mathbb{R}^2$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Example~11.13. -/)]
noncomputable def diffSeminorm : Seminorm ℝ (Fin 2 → ℝ) :=
  (normSeminorm ℝ ℝ).comp
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)

/-- The `ℓ_p` projection seminorm `‖Π⊥ x‖_p`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Definition 11.16. -/
@[blueprint "ctds:def:proj-dist-seminorms:proj"
  (title := "Projection seminorm")
  (statement := /-- For $\Pi \in \mathbb{R}^{n \times n}$ and $p \in [1, \infty]$, the
    \emph{$\ell_p$ projection seminorm} is $x \mapsto \|\Pi x\|_p$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Definition~11.16. -/)]
noncomputable def projSeminorm (Pr : Matrix ι ι ℝ) (p : ENNReal) [Fact (1 ≤ p)] :
    Seminorm ℝ (ι → ℝ) :=
  (lpNorm ℝ p).toSeminorm.comp Pr.mulVecLin

/-- The subspace `K` of `ℝⁿ` inside `ℓ_p`. -/
@[blueprint "def:semicontraction-lpSubspace"
  (title := "Subspace of $\\ell_p$")
  (statement := /-- A subspace $\mathcal{K} \subseteq \mathbb{R}^n$ viewed as a subspace of
    $\mathbb{R}^n$ with the norm $\|\cdot\|_p$. -/)]
noncomputable def lpSubspace (p : ENNReal) (K : Submodule ℝ (ι → ℝ)) :
    Submodule ℝ (WithLp p (ι → ℝ)) :=
  K.map (WithLp.linearEquiv p ℝ (ι → ℝ)).symm.toLinearMap

/-- The `ℓ_p` distance seminorm `min_{u ∈ K} ‖x - u‖_p`, the quotient norm of `ℓ_p / K`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Definition 11.16. -/
@[blueprint "ctds:def:proj-dist-seminorms:dist"
  (title := "Distance seminorm")
  (statement := /-- For a subspace $\mathcal{K} \subseteq \mathbb{R}^n$ and $p \in [1, \infty]$, the
    \emph{$\ell_p$ distance seminorm} is $x \mapsto \min_{u \in \mathcal{K}} \|x - u\|_p$, the
    quotient norm of $\mathbb{R}^n / \mathcal{K}$ (\cref{def:semicontraction-lpSubspace}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Definition~11.16. -/)]
noncomputable def distSeminorm (K : Submodule ℝ (ι → ℝ)) (p : ENNReal) [Fact (1 ≤ p)] :
    Seminorm ℝ (ι → ℝ) :=
  (normSeminorm ℝ (WithLp p (ι → ℝ) ⧸ lpSubspace p K)).comp
    ((lpSubspace p K).mkQ ∘ₗ (WithLp.linearEquiv p ℝ (ι → ℝ)).symm.toLinearMap)

/-- The dual seminorm `max {xᵀ y : y ∈ Kᗮ, p y ≤ 1}`, the supremum of the seminorms
`x ↦ |yᵀ x|`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (11.29). -/
@[blueprint "ctds:eq:dual-seminorm:def"
  (title := "Dual seminorm")
  (statement := /-- The \emph{dual seminorm} of a seminorm $\|\cdot\|$ on $\mathbb{R}^n$ is
    \[ \|x\|_* = \sup\{|y^\top x| : y \in (\ker \|\cdot\|)^\perp,\ \|y\| \le 1\} \]
    (\cref{ctds:sec:seminorms:kernel}, \cref{def:semicontraction-perp}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), equation~(11.29). -/)]
noncomputable def dualSeminorm (p : Seminorm ℝ (ι → ℝ)) : Seminorm ℝ (ι → ℝ) :=
  ⨆ y : {y // y ∈ perp (kernel p) ∧ p y ≤ 1},
    (normSeminorm ℝ ℝ).comp (dotProductBilin ℝ ℝ (y : ι → ℝ))

/-- The Markov-Dobrushin ergodic coefficient `τ₁(A) = max {‖Aᵀ z‖₁ : 𝟙ᵀ z = 0, ‖z‖₁ = 1}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (11.34). -/
@[blueprint "ctds:eq:tau1-def"
  (title := "Ergodic coefficient")
  (statement := /-- The \emph{Markov-Dobrushin ergodic coefficient} of $A \in \mathbb{R}^{n \times
    n}$ is $\tau_1(A) = \sup\{\|A^\top z\|_1 : \mathbb{1}_n^\top z = 0,\ \|z\|_1 = 1\}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), equation~(11.34). -/)]
noncomputable def ergodicCoeff (A : Matrix ι ι ℝ) : ℝ :=
  sSup ((fun z ↦ lpNorm ℝ 1 (Aᵀ *ᵥ z)) '' {z | ∑ i, z i = 0 ∧ lpNorm ℝ 1 z = 1})

/-- The total variation distance `d_TV(π, σ) = ½ ‖π - σ‖₁`. -/
@[blueprint "def:semicontraction-dTV"
  (title := "Total variation distance")
  (statement := /-- The \emph{total variation distance} of $\pi, \sigma \in \mathbb{R}^n$ is
    $d_{\mathrm{TV}}(\pi, \sigma) = \frac{1}{2} \|\pi - \sigma\|_1$. -/)]
noncomputable def dTV (π σ : ι → ℝ) : ℝ :=
  lpNorm ℝ 1 (π - σ) / 2

/-- The overlap rate of a Laplacian with weights `a_ij = -L_ij`:
`c(L) = min_{i ≠ j} (a_ij + a_ji + Σ_{k ≠ i,j} min {a_ik, a_jk})`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (11.37). -/
@[blueprint "ctds:eq:overlap-rate"
  (title := "Overlap rate")
  (statement := /-- The \emph{overlap rate} of $L \in \mathbb{R}^{n \times n}$, with weights
    $a_{ij} = -\ell_{ij}$, is
    \[ c(L) = \min_{i \neq j} \Bigl( a_{ij} + a_{ji} + \sum_{k \neq i, j}
      \min\{a_{ik}, a_{jk}\} \Bigr). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), equation~(11.37). -/)]
noncomputable def overlapRate (L : Matrix ι ι ℝ) : ℝ :=
  sInf ((fun q : ι × ι ↦ -L q.1 q.2 - L q.2 q.1 +
    ∑ k ∈ (Finset.univ.erase q.1).erase q.2, min (-L q.1 k) (-L q.2 k)) '' {q | q.1 ≠ q.2})

/-- The rate of a set `𝓛` of Laplacians: `c = -max_{L ∈ 𝓛} μ_{2,Πₙ}(-L)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (11.44). -/
@[blueprint "ctds:eq:Laplacian-flow-rate"
  (title := "Rate of a set of Laplacians")
  (statement := /-- The rate of a set $\mathcal{L}$ of matrices is
    $c = -\sup_{L \in \mathcal{L}} \mu_{2,\Pi_n}(-L)$, where $\mu_{2,\Pi_n}$ is the log seminorm
    (\cref{ctds:def:induced-norm:log-seminorm}) of the disagreement seminorm
    (\cref{ctds:exa:seminorms:ii:disagreement}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), equation~(11.44). -/)]
noncomputable def laplacianSetRate (S : Set (Matrix ι ι ℝ)) : ℝ :=
  -sSup ((fun L ↦ logSeminorm (disagreement ι) (-L)) '' S)

/-- The block of node `i` of a network state. -/
@[blueprint "def:semicontraction-node"
  (title := "Block of a node")
  (statement := /-- For a network state $x \in \mathbb{R}^{n d}$, written as $(x_1, \dots, x_n)$
    with $x_i \in \mathbb{R}^d$, the block $x_i$ of node $i$. -/)]
def node (X : ι × κ → ℝ) (i : ι) : κ → ℝ :=
  fun a ↦ X (i, a)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- The entries of the block of node `i`. -/
theorem node_apply (X : ι × κ → ℝ) (i : ι) (a : κ) :
    node X i a = X (i, a) :=
  rfl

/-- The weighted disagreement seminorm `‖(Πₙ ⊗ Q) x‖₂ = (Σᵢ ‖Q (xᵢ - x̄)‖₂²)^{1/2}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (11.51). -/
@[blueprint "ctds:eq:weighted-disagreement"
  (title := "Weighted disagreement seminorm")
  (statement := /-- For $Q \in \mathbb{R}^{d \times d}$, the \emph{weighted disagreement seminorm}
    on $\mathbb{R}^{n d}$ is
    $\|(\Pi_n \otimes Q) x\|_2 = \bigl(\sum_i \|Q (x_i - \bar x)\|_2^2\bigr)^{1/2}$, with
    $\bar x = \frac{1}{n} \sum_i x_i$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), equation~(11.51). -/)]
noncomputable def wDisagreement (Q : Matrix κ κ ℝ) : Seminorm ℝ (ι × κ → ℝ) :=
  (lpNorm ℝ 2).toSeminorm.comp (kroneckerMap (· * ·) (consensusProj ι) Q).mulVecLin

/-- The heterogeneity `h(t, u) = (Σᵢ ‖Q (Fᵢ(t, u) - F_avg(t, u))‖₂²)^{1/2}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (11.52). -/
@[blueprint "ctds:eq:heterogeneity"
  (title := "Heterogeneity")
  (statement := /-- For $Q \in \mathbb{R}^{d \times d}$ and vector fields $F_1, \dots, F_n$ on
    $\mathbb{R}^d$, the \emph{heterogeneity} is
    $h(t, u) = \bigl(\sum_i \|Q (F_i(t, u) - F_{\mathrm{avg}}(t, u))\|_2^2\bigr)^{1/2}$, with
    $F_{\mathrm{avg}} = \frac{1}{n} \sum_j F_j$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), equation~(11.52). -/)]
noncomputable def heterogeneity (Q : Matrix κ κ ℝ) (F : ι → ℝ → (κ → ℝ) → κ → ℝ) (t : ℝ)
    (u : κ → ℝ) : ℝ :=
  Real.sqrt (∑ i, lpNorm ℝ 2 (Q *ᵥ (F i t u - (Fintype.card ι : ℝ)⁻¹ • ∑ j, F j t u)) ^ 2)

/-- The network vector field `ẋᵢ = Fᵢ(t, xᵢ) - Σⱼ aᵢⱼ (xᵢ - xⱼ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (11.50). -/
@[blueprint "ctds:eq:diffusive"
  (title := "Diffusively-coupled network")
  (statement := /-- For weights $a_{ij}$ and vector fields $F_1, \dots, F_n$ on $\mathbb{R}^d$, the
    \emph{diffusively-coupled network} is the vector field
    $\dot x_i = F_i(t, x_i) - \sum_j a_{ij} (x_i - x_j)$ on $\mathbb{R}^{n d}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), equation~(11.50). -/)]
def diffusiveField (a : Matrix ι ι ℝ) (F : ι → ℝ → (κ → ℝ) → κ → ℝ) (t : ℝ)
    (X : ι × κ → ℝ) : ι × κ → ℝ :=
  fun q ↦ F q.1 t (node X q.1) q.2 - ∑ j, a q.1 j * (X q - X (j, q.2))

/-- The Jacobian of the network vector field: `blkdiag(J₁, …, Jₙ) - L ⊗ I_d`. -/
@[blueprint "def:semicontraction-diffusiveJac"
  (title := "Jacobian of a diffusively-coupled network")
  (statement := /-- For weights $A = (a_{ij})$ and Jacobians $J_1, \dots, J_n$, the matrix
    $\operatorname{blkdiag}(J_1(t, x_1), \dots, J_n(t, x_n)) - L(A) \otimes I_d$, the Jacobian
    of the diffusively-coupled network (\cref{ctds:eq:diffusive},
    \cref{ctds:sec:Laplacian-matrices:digraph-laplacian}). -/)]
noncomputable def diffusiveJac (a : Matrix ι ι ℝ) (J : ι → ℝ → (κ → ℝ) → Matrix κ κ ℝ) (t : ℝ)
    (X : ι × κ → ℝ) : Matrix (ι × κ) (ι × κ) ℝ :=
  Matrix.of (fun q r ↦ if q.1 = r.1 then J q.1 t (node X q.1) q.2 r.2 else 0) -
    kroneckerMap (· * ·) (laplacianOf a) (1 : Matrix κ κ ℝ)

/-- The average Jacobian `∫₀¹ J(x* + s (x - x*)) ds`, entrywise. -/
@[blueprint "def:semicontraction-avgJacobian"
  (title := "Average Jacobian")
  (statement := /-- The \emph{average Jacobian} of $J$ between $x^*$ and $x$ is
    $\int_0^1 J(x^* + s (x - x^*))\, ds$, computed entrywise. -/)]
noncomputable def avgJacobian (J : (ι → ℝ) → Matrix ι ι ℝ) (xs x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..1, J (xs + s • (x - xs)) i j

omit [Fintype ι] [DecidableEq ι] in
/-- The entries of the average Jacobian. -/
theorem avgJacobian_apply (J : (ι → ℝ) → Matrix ι ι ℝ) (xs x : ι → ℝ) (i j : ι) :
    avgJacobian J xs x i j = ∫ s in (0 : ℝ)..1, J (xs + s • (x - xs)) i j :=
  rfl

/-- The modal disagreement seminorm `‖x‖_{L,p,Q} = (Σ_k ‖Q z_k‖_p²)^{1/2}`, with modes
`z_k = (v_kᵀ ⊗ I_d) x` along the columns `v_k` of `V`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (11.48). -/
@[blueprint "ctds:eq:modal-disagreement"
  (title := "Modal disagreement seminorm")
  (statement := /-- For $V \in \mathbb{R}^{n \times m}$ with columns $v_k$,
    $p \in [1, \infty]$ and $Q \in \mathbb{R}^{d \times d}$, the \emph{modal disagreement
    seminorm} on $\mathbb{R}^{n d}$ is
    \[ \|x\|_{L,p,Q} = \Bigl( \sum_{k} \|Q z_k\|_p^2 \Bigr)^{1/2}, \qquad
      z_k = (v_k^\top \otimes I_d) x, \]
    the Euclidean norm of the vector of the mode norms $\|z_k\|_{p,Q} = \|Q z_k\|_p$
    (\cref{def:vectorNorm-lpNorm}). The modes are the disagreement modes when the columns of
    $V$ are orthonormal eigenvectors $v_2, \dots, v_n$ of a symmetric Laplacian $L$, all
    perpendicular to $\mathbb{1}_n$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), equation~(11.48). -/)]
noncomputable def modalDisagreement (V : Matrix ι κ₂ ℝ) (p : ENNReal) [Fact (1 ≤ p)]
    (Q : Matrix κ κ ℝ) : Seminorm ℝ (ι × κ → ℝ) :=
  Seminorm.of (fun x ↦ lpNorm ℝ 2 fun k ↦ lpNorm ℝ p (Q *ᵥ fun a ↦ ∑ i, V i k * x (i, a)))
    (fun x y ↦ by
      -- the Euclidean norm is monotonic
      have hN : (lpNorm ℝ 2 : VectorNorm ℝ (κ₂ → ℝ)).IsMonotone := by
        simpa [IsMonotone] using
          isMonotone_weighted_lpNorm_diagonal 2 (𝕜 := ℝ) (η := (1 : κ₂ → ℝ)) (by simp)
      refine (hN _ (fun k ↦
        lpNorm ℝ p (Q *ᵥ fun a ↦ ∑ i, V i k * x (i, a)) +
          lpNorm ℝ p (Q *ᵥ fun a ↦ ∑ i, V i k * y (i, a))) fun k ↦ ?_).trans
        (map_add_le_add _ _ _)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (apply_nonneg _ _),
        abs_of_nonneg (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))]
      refine le_of_eq_of_le ?_ (map_add_le_add _ _ _)
      congr 1
      rw [← mulVec_add]
      congr 1
      funext a
      simp [mul_add, Finset.sum_add_distrib])
    (fun c x ↦ by
      have h : (fun k ↦ lpNorm ℝ p (Q *ᵥ fun a ↦ ∑ i, V i k * (c • x) (i, a))) =
          |c| • fun k ↦ lpNorm ℝ p (Q *ᵥ fun a ↦ ∑ i, V i k * x (i, a)) := by
        funext k
        have hz : (fun a ↦ ∑ i, V i k * (c • x) (i, a)) =
            c • fun a ↦ ∑ i, V i k * x (i, a) := by
          funext a
          simp [Finset.mul_sum, mul_left_comm]
        rw [hz, mulVec_smul, map_smul_eq_mul, Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul]
      change lpNorm ℝ 2 _ = _
      rw [h, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs])

omit [DecidableEq ι] [DecidableEq κ] in
/-- The modal disagreement seminorm is `(Σ_k ‖Q z_k‖_p²)^{1/2}`. -/
@[blueprint "lem:semicontraction-modalDisagreement-apply"
  (title := "Modal disagreement seminorm as a sum of squares")
  (latexEnv := "lemma")
  (statement := /-- For $V \in \mathbb{R}^{n \times m}$ with columns $v_k$,
    $p \in [1, \infty]$, $Q \in \mathbb{R}^{d \times d}$ and $x \in \mathbb{R}^{n d}$, the modal
    disagreement seminorm (\cref{ctds:eq:modal-disagreement}) is
    $\bigl(\sum_k \|Q z_k\|_p^2\bigr)^{1/2}$, where entry $a$ of $z_k$ is
    $\sum_i (v_k)_i\, x_{(i, a)}$. -/)
  (proof := /-- The Euclidean norm is the square root of the sum of the squared entries. -/)]
theorem modalDisagreement_apply (V : Matrix ι κ₂ ℝ) (p : ENNReal) [Fact (1 ≤ p)]
    (Q : Matrix κ κ ℝ) (x : ι × κ → ℝ) :
    modalDisagreement V p Q x =
      √(∑ k, lpNorm ℝ p (Q *ᵥ fun a ↦ ∑ i, V i k * x (i, a)) ^ 2) := by
  change lpNorm ℝ 2 _ = _
  simp only [lpNorm_two_apply, Real.norm_eq_abs, sq_abs]

end Semicontraction

