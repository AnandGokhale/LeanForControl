/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import ControlLib.Analysis.SpecialFunctions.Activation
public import Mathlib.Analysis.SpecialFunctions.Exp
public import ControlLib.Systems.Continuous
public import ControlLib.Systems.Discrete

/-!
# Recurrent neural networks: models

The Hopfield and firing-rate models in continuous and discrete time, three further network
models, the multi-agent decision networks, the quadratic cost of a symmetric firing-rate network,
the sparse reconstruction networks, and the echo state network
with reservoir solutions, echoes, the echo state property, fading memory, deep reservoirs and the
echo map operator.  No notion of contraction enters these definitions.

States are vectors `x : ι → ℝ` over a finite index type `ι` (`ι = Fin n` gives `ℝⁿ`), matrices are
`Matrix ι ι ℝ`, and the activation functions are a family `φ : ι → ℝ → ℝ` acting through the
elementwise map `elementwiseMap φ`.  The dissipation matrix is the diagonal matrix `C = [c]` of a
vector `c : ι → ℝ`.
-/

@[expose] public section

open Matrix Set

namespace Neural

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Network models -/

/-- **The discrete-time Hopfield update** `x ↦ A Φ(x) + u`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (10.3). -/
@[blueprint "ctds:eq:Hopfield-dt"
  (title := "Discrete-time Hopfield model")
  (statement := /-- For a synaptic matrix $A$, an input $u$ and activation functions $\varphi_i$
    with elementwise map $\Phi$ (\cref{def:elementwiseMap}), the \emph{discrete-time Hopfield
    model} is $x(k+1) = A \Phi(x(k)) + u$, with update map $\mathcal{T}_{\mathrm{H}}(x) =
    A \Phi(x) + u$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(10.3). -/)]
def hopfieldMap (A : Matrix ι ι ℝ) (φ : ι → ℝ → ℝ) (u x : ι → ℝ) : ι → ℝ :=
  A *ᵥ elementwiseMap φ x + u

/-- **The discrete-time firing-rate update** `x ↦ Φ(A x + u)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (10.4). -/
@[blueprint "ctds:eq:firing-rate-dt"
  (title := "Discrete-time firing-rate model")
  (statement := /-- In the notation of \cref{ctds:eq:Hopfield-dt}, the \emph{discrete-time
    firing-rate model} is $x(k+1) = \Phi(A x(k) + u)$, with update map
    $\mathcal{T}_{\mathrm{FR}}(x) = \Phi(A x + u)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(10.4). -/)]
def firingRateMap (A : Matrix ι ι ℝ) (φ : ι → ℝ → ℝ) (u x : ι → ℝ) : ι → ℝ :=
  elementwiseMap φ (A *ᵥ x + u)

/-- **The Hopfield vector field** `f_HNN(x, u) = -C x + A Φ(x) + u`, with `C = [c]`, written as
`-C x + 𝒯_H(x)` through the discrete-time Hopfield update `𝒯_H`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (10.1). -/
@[blueprint "ctds:eq:Hopfield"
  (title := "Hopfield model")
  (statement := /-- For a diagonal dissipation matrix $C = [c]$, $c \in \mathbb{R}^n$, a synaptic
    matrix $A$, an input $u$ and activation functions $\varphi_i$ with elementwise map $\Phi$
    (\cref{def:elementwiseMap}), the \emph{Hopfield model} is
    $\dot x = f_{\mathrm{HNN}}(x, u) = -C x + A \Phi(x) + u$, that is,
    $f_{\mathrm{HNN}}(x, u) = -C x + \mathcal{T}_{\mathrm{H}}(x)$ with the discrete-time
    Hopfield update $\mathcal{T}_{\mathrm{H}}$ (\cref{ctds:eq:Hopfield-dt}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(10.1). -/)]
def hopfieldField (c : ι → ℝ) (A : Matrix ι ι ℝ) (φ : ι → ℝ → ℝ) (u x : ι → ℝ) : ι → ℝ :=
  -(diagonal c *ᵥ x) + hopfieldMap A φ u x

/-- **The firing-rate vector field** `f_FR(x, u) = -C x + Φ(A x + u)`, with `C = [c]`, written as
`-C x + 𝒯_FR(x)` through the discrete-time firing-rate update `𝒯_FR`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (10.2). -/
@[blueprint "ctds:eq:firing-rate"
  (title := "Firing-rate model")
  (statement := /-- In the notation of \cref{ctds:eq:Hopfield}, the \emph{firing-rate model} is
    $\dot x = f_{\mathrm{FR}}(x, u) = -C x + \Phi(A x + u)$, that is,
    $f_{\mathrm{FR}}(x, u) = -C x + \mathcal{T}_{\mathrm{FR}}(x)$ with the discrete-time
    firing-rate update $\mathcal{T}_{\mathrm{FR}}$ (\cref{ctds:eq:firing-rate-dt}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(10.2). -/)]
def firingRateField (c : ι → ℝ) (A : Matrix ι ι ℝ) (φ : ι → ℝ → ℝ) (u x : ι → ℝ) : ι → ℝ :=
  -(diagonal c *ᵥ x) + firingRateMap A φ u x

/-- **The Persidskii-type field** `x ↦ A Φ(x)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.6 (i). -/
@[blueprint "ctds:ex:neural-other-models:Persidskii:model"
  (title := "Persidskii-type network model")
  (statement := /-- The \emph{Persidskii-type model} is $\dot x = A \Phi(x)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.6 (i). -/)]
def persidskiiField (A : Matrix ι ι ℝ) (φ : ι → ℝ → ℝ) (x : ι → ℝ) : ι → ℝ :=
  A *ᵥ elementwiseMap φ x

/-- **The network with nonlinear dissipation** `x ↦ A x - C Φ(x)`, with `C = [c]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.6 (ii). -/
@[blueprint "ctds:ex:neural-other-models:dissipation:model"
  (title := "Network model with nonlinear dissipation")
  (statement := /-- For a diagonal $C = [c]$, the \emph{model with nonlinear dissipation} is
    $\dot x = A x - C \Phi(x)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.6 (ii). -/)]
def dissipationField (c : ι → ℝ) (A : Matrix ι ι ℝ) (φ : ι → ℝ → ℝ) (x : ι → ℝ) : ι → ℝ :=
  A *ᵥ x - diagonal c *ᵥ elementwiseMap φ x

/-- **The network with activation functions on the synapses**
`ẋᵢ = Σⱼ aᵢⱼ φᵢⱼ(xⱼ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.6 (iii). -/
@[blueprint "ctds:ex:neural-other-models:synapses:model"
  (title := "Network model with activation functions on the synapses")
  (statement := /-- With an activation function $\varphi_{ij}$ for each pair $(i, j)$, the model
    with \emph{activation functions on the synapses} is
    $\dot x_i = \sum_{j} a_{ij} \varphi_{ij}(x_j)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.6 (iii). -/)]
def synapticField (A : Matrix ι ι ℝ) (φ : ι → ι → ℝ → ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i => ∑ j, A i j * φ i j (x j)

/-- **The firing-rate decision network** `f_{FR,ν}(x) = -Dx + νΦ(Ax)`, `D = [A 𝟙]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.7. -/
@[blueprint "ctds:ex:multi-agent-decision:firing-rate-model"
  (title := "Firing-rate decision network")
  (statement := /-- For a nonnegative adjacency matrix $A$ with out-degree matrix
    $D = [A \mathbb{1}_n]$, activation functions with elementwise map $\Phi$ and an activation
    parameter $\nu \ge 0$, $f_{\mathrm{FR},\nu}(x) = -D x + \nu \Phi(A x)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.7. -/)]
def decisionFiringRateField (A : Matrix ι ι ℝ) (φ : ι → ℝ → ℝ) (ν : ℝ) (x : ι → ℝ) : ι → ℝ :=
  firingRateField (A *ᵥ 1) A (fun i y => ν * φ i y) 0 x

/-- **The Hopfield decision network** `f_{HNN,ν}(x) = -Dx + νAΦ(x)`, `D = [A 𝟙]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (10.28). -/
@[blueprint "ctds:ex:multi-agent-decision:Hopfield-model"
  (title := "Hopfield decision network")
  (statement := /-- In the notation of \cref{ctds:ex:multi-agent-decision:firing-rate-model},
    $f_{\mathrm{HNN},\nu}(x) = -D x + \nu A \Phi(x)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(10.28). -/)]
def decisionHopfieldField (A : Matrix ι ι ℝ) (φ : ι → ℝ → ℝ) (ν : ℝ) (x : ι → ℝ) : ι → ℝ :=
  hopfieldField (A *ᵥ 1) A (fun i y => ν * φ i y) 0 x

/-- The quadratic cost `E(x) = ½ xᵀ (I - A) x - uᵀ x` of a firing-rate network.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.2. -/
@[blueprint "ctds:ex:firing-rate-proximal-gradient:cost"
  (title := "Quadratic cost of a firing-rate network")
  (statement := /-- For a symmetric $A$ and $u \in \mathbb{R}^n$,
    $\mathcal{E}(x) = \frac12 x^\top (I_n - A) x - u^\top x$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.2. -/)]
noncomputable def firingRateCost (A : Matrix ι ι ℝ) (u x : ι → ℝ) : ℝ :=
  x ⬝ᵥ ((1 - A) *ᵥ x) / 2 - u ⬝ᵥ x

/-! ### Sparse reconstruction networks -/

/-- The two **sparse reconstruction problems**: the LASSO, over `ℝⁿ` with soft thresholding, and
the nonnegative LASSO, over `ℝⁿ_{≥0}` with the shifted ReLU.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 10.5.1. -/
@[blueprint "ctds:eq:neural-sparse-cost:variant"
  (title := "The two sparse reconstruction problems")
  (statement := /-- A \emph{sparse reconstruction problem} is either the LASSO, with feasible set
    $X = \mathbb{R}^n$ and activation $\operatorname{soft}_\lambda$, or the nonnegative LASSO,
    with $X = \mathbb{R}^n_{\ge 0}$ and activation $z \mapsto \operatorname{relu}(z - \lambda)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~10.5.1. -/)]
inductive SparseVariant
  /-- The LASSO, over `ℝⁿ`, with soft thresholding. -/
  | lasso
  /-- The nonnegative LASSO, over `ℝⁿ_{≥0}`, with the shifted ReLU. -/
  | nonnegLasso

namespace SparseVariant

/-- The feasible set: `ℝⁿ` for the LASSO, `ℝⁿ_{≥0}` for the nonnegative LASSO. -/
@[blueprint "def:neural-sparseVariant-domain"
  (title := "Feasible set of a sparse reconstruction problem")
  (statement := /-- The feasible set $X$ of a sparse reconstruction problem
    (\cref{ctds:eq:neural-sparse-cost:variant}): $\mathbb{R}^n$ for the LASSO and
    $\mathbb{R}^n_{\ge 0}$ for the nonnegative LASSO. -/)]
def domain : SparseVariant → Set (ι → ℝ)
  | lasso => univ
  | nonnegLasso => {x | ∀ i, 0 ≤ x i}

/-- The activation: `soft_λ` for the LASSO, `z ↦ relu (z - λ)` for the nonnegative LASSO. -/
@[blueprint "def:neural-sparseVariant-activation"
  (title := "Activation of a sparse reconstruction network")
  (statement := /-- The activation of a sparse reconstruction problem
    (\cref{ctds:eq:neural-sparse-cost:variant}): $\operatorname{soft}_\lambda$
    (\cref{ctds:eq:soft-thresholding}) for the LASSO and
    $z \mapsto \operatorname{relu}(z - \lambda)$ (\cref{def:shiftedReLU}) for the nonnegative
    LASSO. -/)]
noncomputable def activation (lam : ℝ) : SparseVariant → ℝ → ℝ
  | lasso => softThreshold lam
  | nonnegLasso => shiftedReLU lam

/-- The correlations at `x`: `s = |Hᵀ(b - Hx)|` (componentwise) for the LASSO, `s = Hᵀ(b - Hx)`
for the nonnegative LASSO.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.14. -/
@[blueprint "ctds:thm:neural-sparse:correlation"
  (title := "Correlations with the residual")
  (statement := /-- At $x^\star$, $s = |H^\top(b - H x^\star)|$, componentwise, for the LASSO,
    and $s = H^\top(b - H x^\star)$ for the nonnegative LASSO.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.14. -/)]
def correlation {m : Type*} [Fintype m] (H : Matrix m ι ℝ) (b : m → ℝ) (x : ι → ℝ) :
    SparseVariant → ι → ℝ
  | lasso => fun i => |(Hᵀ *ᵥ (b - H *ᵥ x)) i|
  | nonnegLasso => Hᵀ *ᵥ (b - H *ᵥ x)

end SparseVariant

variable {m : Type*} [Fintype m]

/-- **The sparse reconstruction cost** `½ ‖Hx - b‖₂² + λ ‖x‖₁`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (10.19). -/
@[blueprint "ctds:eq:neural-sparse-cost"
  (title := "Sparse reconstruction cost")
  (statement := /-- For a dictionary $H \in \mathbb{R}^{m \times n}$, a measurement
    $b \in \mathbb{R}^m$ and $\lambda > 0$, the sparse reconstruction problem is
    $\min_{x \in X} \frac12 \|Hx - b\|_2^2 + \lambda \|x\|_1$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(10.19). -/)]
noncomputable def sparseCost (H : Matrix m ι ℝ) (b : m → ℝ) (lam : ℝ) (x : ι → ℝ) : ℝ :=
  (∑ k, (H *ᵥ x - b) k ^ 2) / 2 + lam * ∑ i, |x i|

/-- **The sparse reconstruction network** `F(x) = -x + Φ((I - HᵀH) x + Hᵀ b)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (10.20). -/
@[blueprint "ctds:eq:neural-sparse-flow"
  (title := "Sparse reconstruction network")
  (statement := /-- The \emph{sparse reconstruction network} is the firing-rate model
    (\cref{ctds:eq:firing-rate}) with $C = I_n$, $A = I_n - H^\top H$, $u = H^\top b$ and the
    activation of the problem (\cref{def:neural-sparseVariant-activation}):
    $\dot x = \mathsf{F}(x) = -x + \Phi((I_n - H^\top H) x + H^\top b)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(10.20). -/)]
noncomputable def sparseField (V : SparseVariant) (H : Matrix m ι ℝ) (b : m → ℝ) (lam : ℝ)
    (x : ι → ℝ) : ι → ℝ :=
  firingRateField 1 (1 - Hᵀ * H) (fun _ => V.activation lam) (Hᵀ *ᵥ b) x

/-- **The equicorrelation set** `E = {i | sᵢ = λ}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.14. -/
@[blueprint "ctds:thm:neural-sparse:equicorrelation"
  (title := "Equicorrelation set")
  (statement := /-- The \emph{equicorrelation set} at $x^\star$ is
    $E = \{i : s_i = \lambda\}$, with $s$ the correlations
    (\cref{ctds:thm:neural-sparse:correlation}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.14. -/)]
def equicorrelationSet (V : SparseVariant) (H : Matrix m ι ℝ) (b : m → ℝ) (lam : ℝ)
    (x : ι → ℝ) : Set ι :=
  {i | V.correlation H b x i = lam}

/-! ### Reservoir computing -/

/-- **The echo state network update** `x ↦ (1 - h) x + h Φ(A x + B u + b)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (10.24). -/
@[blueprint "ctds:eq:neural-reservoir"
  (title := "Echo state network")
  (statement := /-- For a leak rate $h \in (0, 1]$, a synaptic matrix $A$, an input matrix
    $B \in \mathbb{R}^{n \times m}$, a bias $b$ and activation functions with elementwise map
    $\Phi$ (\cref{def:elementwiseMap}), the \emph{echo state network} is
    $x(k+1) = (1 - h) x(k) + h \Phi(A x(k) + B u(k) + b)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(10.24). -/)]
def echoStateMap [Fintype κ] (h : ℝ) (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (b : ι → ℝ)
    (φ : ι → ℝ → ℝ) (x : ι → ℝ) (u : κ → ℝ) : ι → ℝ :=
  (1 - h) • x + h • elementwiseMap φ (A *ᵥ x + B *ᵥ u + b)

/-- The echo state network as a reservoir update between `ℝⁿ` carrying the norm `N` and `ℝᵐ`
carrying the norm `NU`. -/
@[blueprint "def:neural-echoStateReservoir"
  (title := "Echo state network between normed spaces")
  (statement := /-- The update of the echo state network (\cref{ctds:eq:neural-reservoir}) as a
    map $\mathsf{T} : \mathbb{R}^n \times \mathbb{R}^m \to \mathbb{R}^n$, with $\mathbb{R}^n$
    carrying a norm $N$ and $\mathbb{R}^m$ a norm $N_{\mathcal{U}}$
    (\cref{def:withVectorNorm}). -/)]
def echoStateReservoir [Fintype κ] (N : VectorNorm ℝ (ι → ℝ)) (NU : VectorNorm ℝ (κ → ℝ))
    (h : ℝ) (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (b : ι → ℝ) (φ : ι → ℝ → ℝ)
    (x : WithVectorNorm N) (u : WithVectorNorm NU) : WithVectorNorm N :=
  WithVectorNorm.of N (echoStateMap h A B b φ x.vec u.vec)

section Reservoir

variable {E V : Type*}

/-- `x : ℤ → E` **solves the reservoir iteration** `x(k + 1) = T(x(k), u(k))` on `ℤ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (10.25). -/
@[blueprint "ctds:eq:reservoir-iteration"
  (title := "Reservoir iteration")
  (statement := /-- Given an update map $\mathsf{T} : E \times \mathcal{U} \to E$ and an input
    sequence $u : \mathbb{Z} \to \mathcal{U}$, a \emph{solution} of the reservoir iteration is a
    sequence $x : \mathbb{Z} \to E$ with $x(k+1) = \mathsf{T}(x(k), u(k))$ for all
    $k \in \mathbb{Z}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(10.25). -/)]
def IsReservoirSolution (T : E → V → E) (u : ℤ → V) (x : ℤ → E) : Prop :=
  ∀ k, x (k + 1) = T (x k) (u k)

/-- `x` is an **echo** of `u`: a bounded solution on `ℤ` of the reservoir iteration.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Definition 10.16. -/
@[blueprint "ctds:def:echo-state-property:echo"
  (title := "Echo of an input sequence")
  (statement := /-- An \emph{echo} of an input sequence $u$ is a bounded solution
    $x_u : \mathbb{Z} \to E$ of the reservoir iteration (\cref{ctds:eq:reservoir-iteration}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Definition~10.16. -/)]
def IsEcho [PseudoMetricSpace E] (T : E → V → E) (u : ℤ → V) (x : ℤ → E) : Prop :=
  IsReservoirSolution T u x ∧ Bornology.IsBounded (range x)

/-- **The echo state property**: every bounded input sequence `u` with values in `𝒰` has an echo
`x_u`, and every solution bounded as `k → -∞` (on `(-∞, 0]`) coincides with `x_u`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Definition 10.16. -/
@[blueprint "ctds:def:echo-state-property"
  (title := "Echo state property")
  (statement := /-- The reservoir iteration (\cref{ctds:eq:reservoir-iteration}) has the
    \emph{echo state property} if, for each bounded input sequence
    $u : \mathbb{Z} \to \mathcal{U}$, it has a bounded solution $x_u$
    (\cref{ctds:def:echo-state-property:echo}) and every solution bounded as $k \to -\infty$, that
    is, on $\{k \le 0\}$, coincides with $x_u$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Definition~10.16. -/)]
def HasEchoStateProperty [PseudoMetricSpace E] [PseudoMetricSpace V] (T : E → V → E)
    (𝒰 : Set V) : Prop :=
  ∀ u : ℤ → V, (∀ k, u k ∈ 𝒰) → Bornology.IsBounded (range u) →
    ∃ xu : ℤ → E, IsEcho T u xu ∧
      ∀ x : ℤ → E, IsReservoirSolution T u x → Bornology.IsBounded (x '' Iic 0) → x = xu

/-- **Fading memory** with nonnegative summable weights `w j`, `j ≥ 1` (`w 0` is not used): the
iteration has the echo state property, and the echoes of bounded input sequences `u`, `v` satisfy
`‖x_u(k) - x_v(k)‖ ≤ Σ_{j ≥ 1} w j ‖u(k - j) - v(k - j)‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (10.26). -/
@[blueprint "ctds:eq:reservoir-fading-memory"
  (title := "Fading memory")
  (statement := /-- Given nonnegative weights $(w_j)_{j \ge 1}$ with finite sum, an iteration with
    the echo state property (\cref{ctds:def:echo-state-property}) has
    \emph{fading memory} if the echoes of any two bounded input sequences $u$, $v$ satisfy
    \[ \|x_u(k) - x_v(k)\| \le \sum_{j=1}^{\infty} w_j \|u(k-j) - v(k-j)\|_{\mathcal{U}},
      \qquad k \in \mathbb{Z}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(10.26). -/)]
def HasFadingMemory [SeminormedAddCommGroup E] [SeminormedAddCommGroup V] (T : E → V → E)
    (𝒰 : Set V) (w : ℕ → ℝ) : Prop :=
  (∀ j, 0 ≤ w j) ∧ Summable w ∧ HasEchoStateProperty T 𝒰 ∧
    ∀ (u v : ℤ → V) (xu xv : ℤ → E), (∀ k, u k ∈ 𝒰) → (∀ k, v k ∈ 𝒰) →
      Bornology.IsBounded (range u) → Bornology.IsBounded (range v) →
      IsEcho T u xu → IsEcho T v xv →
        ∀ k : ℤ, ‖xu k - xv k‖ ≤
          ∑' j : ℕ, w (j + 1) * ‖u (k - (j + 1 : ℕ)) - v (k - (j + 1 : ℕ))‖

/-- **The echo map operator** `(𝖲 g)(z) = 𝖳(g(𝖦⁻¹(z)), ω(𝖦⁻¹(z)))` of a reservoir driven by
`z(k + 1) = 𝖦(z(k))` through `u(k) = ω(z(k))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.20. -/
@[blueprint "ctds:ex:generalized-synchronization:operator"
  (title := "Echo map operator")
  (statement := /-- For a homeomorphism $\mathsf{G}$ of a compact set $K$, a map
    $\omega : K \to \mathcal{U}$ and a reservoir update $\mathsf{T}$, the operator
    $(\mathsf{S} g)(z) = \mathsf{T}\bigl(g(\mathsf{G}^{-1}(z)), \omega(\mathsf{G}^{-1}(z))\bigr)$
    on maps $g : K \to \mathbb{R}^n$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.20. -/)]
def echoMapOperator {Z : Type*} [TopologicalSpace Z] (G : Z ≃ₜ Z) (ω : Z → V) (T : E → V → E)
    (g : Z → E) (z : Z) : E :=
  T (g (G.symm z)) (ω (G.symm z))

end Reservoir

section Deep

variable {L : ℕ} {d : ℕ → ℕ}

/-- The input of layer `i` of a deep reservoir: the external input for the first layer, and the
state of the previous layer otherwise. -/
@[blueprint "def:neural-layerInput"
  (title := "Input of a layer of a deep reservoir")
  (statement := /-- In a deep reservoir (\cref{ctds:ex:deep-reservoirs:map}), the input of the
    first layer is $x^{(0)} = u$, and the input of layer $i \ge 2$ is the state $x^{(i-1)}$. -/)]
def layerInput (x : ∀ i : Fin L, Fin (d ((i : ℕ) + 1)) → ℝ) (u : Fin (d 0) → ℝ) :
    ∀ i : Fin L, Fin (d i) → ℝ
  | ⟨0, _⟩ => u
  | ⟨k + 1, hk⟩ => x ⟨k, by omega⟩

/-- **The deep reservoir update**: layer `i` follows an echo state network driven by the input
of the layer, `x⁽ⁱ⁾ ↦ (1 - hᵢ) x⁽ⁱ⁾ + hᵢ Φ(A⁽ⁱ⁾ x⁽ⁱ⁾ + B⁽ⁱ⁾ x⁽ⁱ⁻¹⁾ + b⁽ⁱ⁾)`.  Layer `i` (from `0`)
has dimension `d (i + 1)`, and the external input has dimension `d 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.19. -/
@[blueprint "ctds:ex:deep-reservoirs:map"
  (title := "Deep reservoir")
  (statement := /-- A \emph{deep reservoir} stacks $L$ echo state networks
    (\cref{ctds:eq:neural-reservoir}): with $x^{(0)}(k) = u(k)$,
    \[ x^{(i)}(k+1) = (1 - h_i) x^{(i)}(k)
      + h_i \Phi\bigl(A^{(i)} x^{(i)}(k) + B^{(i)} x^{(i-1)}(k) + b^{(i)}\bigr),
      \qquad i \in \{1, \dots, L\}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.19. -/)]
def deepReservoirMap (h : Fin L → ℝ)
    (A : ∀ i : Fin L, Matrix (Fin (d ((i : ℕ) + 1))) (Fin (d ((i : ℕ) + 1))) ℝ)
    (B : ∀ i : Fin L, Matrix (Fin (d ((i : ℕ) + 1))) (Fin (d i)) ℝ)
    (b : ∀ i : Fin L, Fin (d ((i : ℕ) + 1)) → ℝ)
    (φ : ∀ i : Fin L, Fin (d ((i : ℕ) + 1)) → ℝ → ℝ)
    (x : ∀ i : Fin L, Fin (d ((i : ℕ) + 1)) → ℝ) (u : Fin (d 0) → ℝ) :
    ∀ i : Fin L, Fin (d ((i : ℕ) + 1)) → ℝ :=
  fun i => (1 - h i) • x i +
    h i • elementwiseMap (φ i) (A i *ᵥ x i + B i *ᵥ layerInput x u i + b i)

end Deep

end Neural
