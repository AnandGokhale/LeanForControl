/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import ControlLib.NeuralNetworks.Models
public import ControlLib.MatrixAlgebra.Spectrum
public import Mathlib.Analysis.Matrix.Order

/-!
# Recurrent neural networks: contraction notions

The vertex matrices of the Hopfield and firing-rate models, the mixed-slope matrix, the
nonnegative majorant, the matrices with bounded worst-case log norm, the eight Euclidean
contraction certificates, the shifted square-root weight, the direct parametrization of
contracting synaptic matrices, and the local rate and radius of a sparse reconstruction network.
The network models themselves are in `ControlLib.NeuralNetworks.Models`.

The dissipation matrix is the diagonal matrix `C = [c]` of a vector `c : ι → ℝ`; the theorems
assume `c` nonnegative (or positive).
-/

@[expose] public section

open Matrix Set
open scoped MatrixOrder

namespace Neural

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Vertex matrices, majorants and the worst-case set -/

/-- **The Hopfield vertex matrix** `J_HNN(d) = -C + A [d]`, with `C = [c]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (10.5). -/
@[blueprint "ctds:eq:neural-vertex-matrices:Hopfield"
  (title := "Hopfield vertex matrix")
  (statement := /-- For $d \in \mathbb{R}^n$ and $C = [c]$, the \emph{Hopfield vertex matrix} is
    $J_{\mathrm{HNN}}(d) = -C + A [d]$; the vertices are $d \in \{d_{\min}, d_{\max}\}^n$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(10.5). -/)]
def hopfieldVertex (c : ι → ℝ) (A : Matrix ι ι ℝ) (d : ι → ℝ) : Matrix ι ι ℝ :=
  -diagonal c + A * diagonal d

/-- **The firing-rate vertex matrix** `J_FR(d) = -C + [d] A`, with `C = [c]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (10.5). -/
@[blueprint "ctds:eq:neural-vertex-matrices:firing-rate"
  (title := "Firing-rate vertex matrix")
  (statement := /-- For $d \in \mathbb{R}^n$ and $C = [c]$, the \emph{firing-rate vertex matrix}
    is $J_{\mathrm{FR}}(d) = -C + [d] A$; the vertices are $d \in \{d_{\min}, d_{\max}\}^n$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(10.5). -/)]
def firingRateVertex (c : ι → ℝ) (A : Matrix ι ι ℝ) (d : ι → ℝ) : Matrix ι ι ℝ :=
  -diagonal c + diagonal d * A

/-- **The mixed-slope matrix** `Â = d_max A - (d_max - d_min)(I ∘ A)`: diagonal entries
`d_min aᵢᵢ`, off-diagonal entries `d_max aᵢⱼ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.4. -/
@[blueprint "ctds:ex:neural-non-Euclidean-dual:hat"
  (title := "Mixed-slope matrix")
  (statement := /-- For $d_{\min} \le d_{\max}$, the matrix $\widehat A = d_{\max} A -
    (d_{\max} - d_{\min}) (I_n \circ A)$ has diagonal entries $d_{\min} a_{ii}$ and off-diagonal
    entries $d_{\max} a_{ij}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.4. -/)]
def mixedSlopeMatrix (dmin dmax : ℝ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j => if i = j then dmin * A i j else dmax * A i j

/-- **The nonnegative majorant** `⌈A⌉₊`: diagonal entries `(aᵢᵢ)₊`, off-diagonal entries `|aᵢⱼ|`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.3. -/
@[blueprint "ctds:ex:lognorm-diagonal-uncertainty-monotonic:majorant"
  (title := "Nonnegative majorant")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$, the nonnegative matrix
    $\lceil A \rceil_+$ has diagonal entries $(a_{ii})_+ = \max\{a_{ii}, 0\}$ and off-diagonal
    entries $|a_{ij}|$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.3. -/)]
def nonnegMajorant (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j => if i = j then max (A i i) 0 else |A i j|

/-- **The matrices with worst case at most `δ`**: the synaptic matrices `B` with
`μ₂(-C + [d]B) ≤ δ` at every vertex `d ∈ {d_min, d_max}ⁿ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.13 (iii). -/
@[blueprint "ctds:ex:neural-worst-vertex:nearest:set"
  (title := "Synaptic matrices with a prescribed worst case")
  (statement := /-- For a diagonal $C = [c]$, $d_{\min} < d_{\max}$ and $\delta \in \mathbb{R}$,
    $\mathcal{K}_\delta = \{B : \mu_2(-C + [d] B) \le \delta \text{ for all }
    d \in \{d_{\min}, d_{\max}\}^n\}$ (\cref{def:vectorNorm-logNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.13 (iii). -/)]
def worstCaseSet (c : ι → ℝ) (dmin dmax δ : ℝ) : Set (Matrix ι ι ℝ) :=
  {B | ∀ d : ι → ℝ, (∀ i, d i = dmin ∨ d i = dmax) →
    (VectorNorm.lpNorm ℝ 2).logNorm (-diagonal c + diagonal d * B) ≤ δ}

/-! ### Euclidean contraction certificates

Each certificate is the negative semidefiniteness of a `2n × 2n` block matrix in a matrix `P`
and a diagonal matrix `Λ = [lam]`.  In continuous time the dissipation matrix is `C = [γ]`, since
`c` denotes the rate; the theorems assume `P ≻ 0`, `lam > 0` and `γ > 0`. -/

/-- **Firing-rate certificate, `1`-Lipschitz activations, continuous time**:
`[2cP - PC - CP + AᵀΛA, P; P, -Λ] ⪯ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (10.11). -/
@[blueprint "ctds:eq:neural-certificates:firing-rate-Lipschitz-ct"
  (title := "Firing-rate certificate, $1$-Lipschitz, continuous time")
  (statement := /-- With $C = [\gamma]$,
    \[ \begin{bmatrix} 2cP - PC - CP + A^\top \Lambda A & P \\ P & -\Lambda
    \end{bmatrix} \preceq 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(10.11). -/)]
def IsFiringRateLipschitzCTCertificate (γ : ι → ℝ) (A P : Matrix ι ι ℝ) (lam : ι → ℝ) (c : ℝ) :
    Prop :=
  (-fromBlocks ((2 * c) • P - P * diagonal γ - diagonal γ * P + Aᵀ * diagonal lam * A) P P
    (-diagonal lam)).PosSemidef

/-- **Firing-rate certificate, `1`-Lipschitz activations, discrete time**:
`[AᵀΛA - ℓ²P, 0; 0, P - Λ] ⪯ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (10.12). -/
@[blueprint "ctds:eq:neural-certificates:firing-rate-Lipschitz-dt"
  (title := "Firing-rate certificate, $1$-Lipschitz, discrete time")
  (statement := /-- \[ \begin{bmatrix} A^\top \Lambda A - \ell^2 P & 0 \\ 0 & P - \Lambda
    \end{bmatrix} \preceq 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(10.12). -/)]
def IsFiringRateLipschitzDTCertificate (A P : Matrix ι ι ℝ) (lam : ι → ℝ) (ℓ : ℝ) : Prop :=
  (-fromBlocks (Aᵀ * diagonal lam * A - (ℓ ^ 2) • P) 0 0 (P - diagonal lam)).PosSemidef

/-- **Firing-rate certificate, `(0, 1)` slope-restricted activations, continuous time**:
`[2cP - PC - CP, P + AᵀΛ; P + ΛA, -2Λ] ⪯ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (10.13). -/
@[blueprint "ctds:eq:neural-certificates:firing-rate-slope-ct"
  (title := "Firing-rate certificate, $(0,1)$ slope-restricted, continuous time")
  (statement := /-- With $C = [\gamma]$,
    \[ \begin{bmatrix} 2cP - PC - CP & P + A^\top \Lambda \\ P + \Lambda A &
    -2\Lambda \end{bmatrix} \preceq 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(10.13). -/)]
def IsFiringRateSlopeCTCertificate (γ : ι → ℝ) (A P : Matrix ι ι ℝ) (lam : ι → ℝ) (c : ℝ) :
    Prop :=
  (-fromBlocks ((2 * c) • P - P * diagonal γ - diagonal γ * P) (P + Aᵀ * diagonal lam)
    (P + diagonal lam * A)
    (-(2 : ℝ) • diagonal lam)).PosSemidef

/-- **Firing-rate certificate, `(0, 1)` slope-restricted activations, discrete time**:
`[-ℓ²P, AᵀΛ; ΛA, P - 2Λ] ⪯ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (10.14). -/
@[blueprint "ctds:eq:neural-certificates:firing-rate-slope-dt"
  (title := "Firing-rate certificate, $(0,1)$ slope-restricted, discrete time")
  (statement := /-- \[ \begin{bmatrix} -\ell^2 P & A^\top \Lambda \\ \Lambda A & P - 2\Lambda
    \end{bmatrix} \preceq 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(10.14). -/)]
def IsFiringRateSlopeDTCertificate (A P : Matrix ι ι ℝ) (lam : ι → ℝ) (ℓ : ℝ) : Prop :=
  (-fromBlocks (-(ℓ ^ 2) • P) (Aᵀ * diagonal lam) (diagonal lam * A)
    (P - (2 : ℝ) • diagonal lam)).PosSemidef

/-- **Hopfield certificate, `1`-Lipschitz activations, continuous time**:
`[2cP - PC - CP + Λ, PA; AᵀP, -Λ] ⪯ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (10.15). -/
@[blueprint "ctds:eq:neural-certificates:Hopfield-Lipschitz-ct"
  (title := "Hopfield certificate, $1$-Lipschitz, continuous time")
  (statement := /-- With $C = [\gamma]$,
    \[ \begin{bmatrix} 2cP - PC - CP + \Lambda & PA \\ A^\top P & -\Lambda
    \end{bmatrix} \preceq 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(10.15). -/)]
def IsHopfieldLipschitzCTCertificate (γ : ι → ℝ) (A P : Matrix ι ι ℝ) (lam : ι → ℝ) (c : ℝ) :
    Prop :=
  (-fromBlocks ((2 * c) • P - P * diagonal γ - diagonal γ * P + diagonal lam) (P * A) (Aᵀ * P)
    (-diagonal lam)).PosSemidef

/-- **Hopfield certificate, `1`-Lipschitz activations, discrete time**:
`[Λ - ℓ²P, 0; 0, AᵀPA - Λ] ⪯ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (10.16). -/
@[blueprint "ctds:eq:neural-certificates:Hopfield-Lipschitz-dt"
  (title := "Hopfield certificate, $1$-Lipschitz, discrete time")
  (statement := /-- \[ \begin{bmatrix} \Lambda - \ell^2 P & 0 \\ 0 & A^\top P A - \Lambda
    \end{bmatrix} \preceq 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(10.16). -/)]
def IsHopfieldLipschitzDTCertificate (A P : Matrix ι ι ℝ) (lam : ι → ℝ) (ℓ : ℝ) : Prop :=
  (-fromBlocks (diagonal lam - (ℓ ^ 2) • P) 0 0 (Aᵀ * P * A - diagonal lam)).PosSemidef

/-- **Hopfield certificate, `(0, 1)` slope-restricted activations, continuous time**:
`[2cP - PC - CP, PA + Λ; AᵀP + Λ, -2Λ] ⪯ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (10.17). -/
@[blueprint "ctds:eq:neural-certificates:Hopfield-slope-ct"
  (title := "Hopfield certificate, $(0,1)$ slope-restricted, continuous time")
  (statement := /-- With $C = [\gamma]$,
    \[ \begin{bmatrix} 2cP - PC - CP & PA + \Lambda \\ A^\top P + \Lambda &
    -2\Lambda \end{bmatrix} \preceq 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(10.17). -/)]
def IsHopfieldSlopeCTCertificate (γ : ι → ℝ) (A P : Matrix ι ι ℝ) (lam : ι → ℝ) (c : ℝ) :
    Prop :=
  (-fromBlocks ((2 * c) • P - P * diagonal γ - diagonal γ * P) (P * A + diagonal lam)
    (Aᵀ * P + diagonal lam)
    (-(2 : ℝ) • diagonal lam)).PosSemidef

/-- **Hopfield certificate, `(0, 1)` slope-restricted activations, discrete time**:
`[-ℓ²P, Λ; Λ, AᵀPA - 2Λ] ⪯ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (10.18). -/
@[blueprint "ctds:eq:neural-certificates:Hopfield-slope-dt"
  (title := "Hopfield certificate, $(0,1)$ slope-restricted, discrete time")
  (statement := /-- \[ \begin{bmatrix} -\ell^2 P & \Lambda \\ \Lambda & A^\top P A - 2\Lambda
    \end{bmatrix} \preceq 0. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(10.18). -/)]
def IsHopfieldSlopeDTCertificate (A P : Matrix ι ι ℝ) (lam : ι → ℝ) (ℓ : ℝ) : Prop :=
  (-fromBlocks (-(ℓ ^ 2) • P) (diagonal lam) (diagonal lam)
    (Aᵀ * P * A - (2 : ℝ) • diagonal lam)).PosSemidef

/-- **The shifted square root weight** `Q_a(A) = 2a (I + (I - A/a)^{1/2})`, with the positive
semidefinite square root.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.8. -/
@[blueprint "ctds:ex:symmetric-firing-rate-Euclidean:Q"
  (title := "Shifted square root weight")
  (statement := /-- For a symmetric $A$ and $a > 0$ with $\lambda_{\max}(A) \le a$,
    $Q_a(A) = 2a\bigl(I_n + (I_n - A/a)^{1/2}\bigr)$, with the positive semidefinite square
    root of $I_n - A/a \succeq 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.8. -/)]
noncomputable def shiftedSqrtWeight (a : ℝ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (2 * a) • (1 + CFC.sqrt (1 - a⁻¹ • A))

/-- **The direct parametrization** `𝖠(g, Z) = ρ [exp(-g/2)] Z (I + ZᵀZ)^{-1/2} [exp(g/2)]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.20. -/
@[blueprint "ctds:thm:neural-direct-parametrization:map"
  (title := "Direct parametrization of contracting synaptic matrices")
  (statement := /-- For $\rho \in (0, 1)$, $g \in \mathbb{R}^n$ and $Z \in \mathbb{R}^{n \times n}$,
    \[ \mathsf{A}(g, Z) = \rho [\exp(-g/2)] Z (I_n + Z^\top Z)^{-1/2} [\exp(g/2)], \]
    with $[\exp(g)]$ the diagonal matrix with entries $e^{g_i}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.20. -/)]
noncomputable def directParametrization (ρ : ℝ) (g : ι → ℝ) (Z : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ρ • (diagonal (fun i => Real.exp (-g i / 2)) * Z * (CFC.sqrt (1 + Zᵀ * Z))⁻¹ *
    diagonal (fun i => Real.exp (g i / 2)))

/-! ### Sparse reconstruction networks -/

variable {m : Type*} [Fintype m]

/-- **The local rate** `c = 1 - λ_max((P⁻¹)_{EE})`, `P = I + HᵀH`; it is `1` for `E = ∅`, the
largest eigenvalue of an empty matrix being `0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (10.21a). -/
@[blueprint "ctds:eq:neural-sparse-rate"
  (title := "Local rate of a sparse reconstruction network")
  (statement := /-- With $P = I_n + H^\top H$, $c = 1 - \lambda_{\max}((P^{-1})_{EE})$
    (\cref{def:lambdaMax}), with $c = 1$ if $E = \emptyset$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(10.21a). -/)]
noncomputable def sparseRate (H : Matrix m ι ℝ) (E : Set ι) [DecidablePred (· ∈ E)] : ℝ :=
  1 - ((1 + Hᵀ * H)⁻¹.submatrix (Subtype.val : E → ι) Subtype.val).lambdaMax

/-- **The radius** `r = min_{i ∉ E} (λ - sᵢ) / ‖(I - HᵀH) eᵢ‖_{2,P^{-1/2}}`, over the indices with
nonzero denominator, and `+∞` if there is none.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (10.21b). -/
@[blueprint "ctds:eq:neural-sparse-radius"
  (title := "Radius of local contraction of a sparse reconstruction network")
  (statement := /-- With $P = I_n + H^\top H$ and
    $\|v\|_{2,P^{-1/2}} = (v^\top P^{-1} v)^{1/2}$,
    $r = \min_{i \notin E} (\lambda - s_i) / \|(I_n - H^\top H) e_i\|_{2,P^{-1/2}}$, where the
    minimum omits the indices with zero denominator and $r = +\infty$ if none remains.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(10.21b). -/)]
noncomputable def sparseRadius (V : SparseVariant) (H : Matrix m ι ℝ) (b : m → ℝ) (lam : ℝ)
    (x : ι → ℝ) : EReal :=
  let q : ι → ℝ := fun i => (1 - Hᵀ * H) *ᵥ Pi.single i 1 ⬝ᵥ
    ((1 + Hᵀ * H)⁻¹ *ᵥ ((1 - Hᵀ * H) *ᵥ Pi.single i 1))
  ⨅ (i : ι) (_ : i ∉ equicorrelationSet V H b lam x) (_ : q i ≠ 0),
    (((lam - V.correlation H b x i) / √(q i) : ℝ) : EReal)

end Neural
