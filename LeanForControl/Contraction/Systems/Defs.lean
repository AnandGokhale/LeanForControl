import LeanForControl.Systems.Continuous
import LeanForControl.Contraction.Norms.Defs
import Architect

/-!
# `Contraction.Systems.Defs` — contracting systems

Contraction of a system `ẋ = F(t, x, u(t))` under an input `u`, as a property of its trajectories
and as a condition on its vector field.

| Definition | Meaning |
|---|---|
| `IsContractingOn s u C d c` | `d(x t, y t) ≤ e^{-c(t - t₀)} d(x t₀, y t₀)`, trajectories in `C` |
| `IsInfinitesimallyContractingOn s u C c` | `osL(F(t, ·, u(t))) ≤ -c` on `C`, almost every `t` |

The rate `c` is any real: `c > 0` is strong contraction, `c = 0` nonexpansiveness.  The distance in
`IsContractingOn` is an argument, not the metric of the state space, which carries the norm used for
derivatives: it can be a norm other than that of `E`, or a Riemannian distance.  A norm other than
that of `E` is also reached by changing the state space to `WithVectorNorm N`.

Infinitesimal contractivity is the book's definition, on the vector field.  That it implies
contraction in the norm, `IsContractingOn s u C (fun x y => ‖x - y‖) c`, is a theorem
(`IsInfinitesimallyContractingOn.isContractingOn`, `Contraction/Systems/ContractionBound.lean`).

Trajectories are Carathéodory solutions (`IsTrajectoryOn`), so fields discontinuous in time and
measurable inputs are included.

Reference: F. Bullo, *Contraction Theory for Dynamical Systems* (ed. 1.0, 2022), Chapter 3.
-/

open Set Real
open scoped LogNorm

namespace ContinuousSystem

variable {E U Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Contracting in a distance**: under the input `u`, for every `t₀` and `t₁ > t₀`, any two
trajectories that stay in `C` on `[t₀, t₁]` satisfy `d(x(t), y(t)) ≤ e^{-c(t - t₀)} d(x(t₀), y(t₀))`
on `[t₀, t₁]`.  The rate `c` is any real; `c > 0` is contraction, `c = 0` nonexpansiveness.
In a norm, it is the integral form of infinitesimal contractivity
(`IsInfinitesimallyContractingOn`). -/
@[blueprint "def:continuousSystem-isContractingOn"
  (title := "Contracting system")
  (statement := /-- Let $d$ be a distance on the state space, $C$ a set of states, and
    $c \in \mathbb{R}$.  The system is \emph{contracting with rate $c$ in $d$ on $C$} under the
    input $u$ if, for every $t_0$ and $t_1 > t_0$, any two trajectories $x, y$
    (\cref{def:continuousSystem-isTrajectoryOn}) with values in $C$ on $[t_0, t_1]$ satisfy
    \[ d\bigl(x(t), y(t)\bigr) \le e^{-c (t - t_0)} \, d\bigl(x(t_0), y(t_0)\bigr),
      \qquad t \in [t_0, t_1]. \]
    For $c > 0$ trajectories approach exponentially; for $c = 0$ the system is nonexpansive.
    In a norm, this is the integral form of infinitesimal contractivity
    (\cref{def:continuousSystem-isInfinitesimallyContractingOn}). -/)]
def IsContractingOn (s : ContinuousSystem E U Y) (u : ℝ → U) (C : Set E) (d : E → E → ℝ)
    (c : ℝ) : Prop :=
  ∀ t₀ : ℝ, ∀ t₁ > t₀, ∀ x y : ℝ → E,
    s.IsTrajectoryOn u x (Icc t₀ t₁) → s.IsTrajectoryOn u y (Icc t₀ t₁) →
      (∀ t ∈ Icc t₀ t₁, x t ∈ C) → (∀ t ∈ Icc t₀ t₁, y t ∈ C) →
        ∀ t ∈ Icc t₀ t₁, d (x t) (y t) ≤ exp (-c * (t - t₀)) * d (x t₀) (y t₀)

/-- **Infinitesimally contracting**: under the input `u`, the vector field is one-sided Lipschitz
with `-c` on `C`, `osL(F(t, ·, u(t))) ≤ -c`, for almost every `t`.  The rate `c` is any real;
`c > 0` is strong infinitesimal contractivity, `c = 0` infinitesimal nonexpansiveness. -/
@[blueprint "def:continuousSystem-isInfinitesimallyContractingOn"
  (title := "Infinitesimally contracting system")
  (statement := /-- Let $C$ be a set of states and $c \in \mathbb{R}$.  The system is
    \emph{infinitesimally contracting with rate $c$ on $C$} under the input $u$ if its vector field
    (\cref{def:continuousSystem-vectorField}) satisfies
    \[ \operatorname{osL}\bigl(F(t, \cdot, u(t))\bigr) \le -c \quad \text{on } C \]
    (\cref{def:oneSidedLipschitz}) for almost every $t$.  For $c > 0$ it is strongly
    infinitesimally contracting; for $c = 0$ infinitesimally nonexpansive.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~1.0), Chapter 3. -/)]
def IsInfinitesimallyContractingOn (s : ContinuousSystem E U Y) (u : ℝ → U) (C : Set E)
    (c : ℝ) : Prop :=
  ∀ᵐ t, osL (s.vectorField u t) on C ≤ ((-c : ℝ) : EReal)

end ContinuousSystem
