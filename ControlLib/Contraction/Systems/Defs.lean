/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Systems.Continuous
public import ControlLib.Systems.Discrete
public import ControlLib.Contraction.Norms.RegularPairing
public import ControlLib.Contraction.Norms.OneSidedLipschitz
public import Architect

/-!
# `Contraction.Systems.Defs` — contracting systems

Contraction of a system `ẋ = F(t, x, u(t))` under an input `u`, as a property of its trajectories
and as a condition on its vector field.

| Definition | Meaning |
|---|---|
| `IsContractingOn s u C d c` | `d(x t, y t) ≤ e^{-c(t - t₀)} d(x t₀, y t₀)`, trajectories in `C` |
| `IsInfinitesimallyContractingOn s u C c` | `osL(F(t, ·, u(t))) ≤ -c` on `C`, almost every `t` |
| `IsStrictlyInfinitesimallyContractingOn s u C` | `⟦F(t, x, u(t)) - F(t, y, u(t)); x - y⟧ < 0` |
| `DiscreteSystem.IsContractingOn s u C ρ` | `Lip(F(k, ·, u(k))) ≤ ρ` on `C`, every `k` |
| `DiscreteSystem.IsStrictlyContractingOn s u C` | every `F(k, ·, u(k))` strictly contracting |

The rate `c` is any real: `c > 0` is strong contraction, `c = 0` nonexpansiveness.  Between the
two lies the strict grade, `IsStrictlyInfinitesimallyContractingOn`, for a norm differentiable away
from `0`.  In discrete time the factor `ρ` plays the role of the rate: `ρ < 1` is strong
contraction, `ρ = 1` nonexpansiveness.

The distance in `IsContractingOn` is an argument, not the metric of the state space, which carries
the norm used for derivatives: it can be a norm other than that of `E`, or a Riemannian distance.
A norm other than that of `E` is also reached by changing the state space to `WithVectorNorm N`.

Infinitesimal contractivity is a condition on the vector field.  That it implies
contraction in the norm, `IsContractingOn s u C (fun x y => ‖x - y‖) c`, is a theorem
(`IsInfinitesimallyContractingOn.isContractingOn`, `Contraction/Systems/ContractionBound.lean`).

Trajectories are Carathéodory solutions (`IsTrajectoryOn`), so fields discontinuous in time and
measurable inputs are included.
-/

@[expose] public section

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
    infinitesimally contracting; for $c = 0$ infinitesimally nonexpansive. -/)]
def IsInfinitesimallyContractingOn (s : ContinuousSystem E U Y) (u : ℝ → U) (C : Set E)
    (c : ℝ) : Prop :=
  ∀ᵐ t, osL (s.vectorField u t) on C ≤ ((-c : ℝ) : EReal)

omit [CompleteSpace E] in
/-- Infinitesimal contractivity with rate `c` on `C` is the bound `osL(F(t, ·, u(t))) ≤ -c` on `C`
for almost every `t`. -/
theorem isInfinitesimallyContractingOn_iff {s : ContinuousSystem E U Y} {u : ℝ → U} {C : Set E}
    {c : ℝ} :
    s.IsInfinitesimallyContractingOn u C c ↔
      ∀ᵐ t, osL (s.vectorField u t) on C ≤ ((-c : ℝ) : EReal) :=
  Iff.rfl

end ContinuousSystem

/-! ## The three grades of contractivity

In continuous time the nonexpansive and the strong grade are `IsInfinitesimallyContractingOn` at
`c = 0` and at `c > 0`; the strict grade is `IsStrictlyInfinitesimallyContractingOn`.  In discrete
time, `DiscreteSystem.IsContractingOn s u C ρ` is the nonexpansive grade at `ρ = 1` and the strong
grade at `ρ < 1`; the strict grade is `DiscreteSystem.IsStrictlyContractingOn`. -/

namespace ContinuousSystem

section Grades

variable {E U Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Strictly infinitesimally contracting**: the norm is differentiable at every nonzero point
and, under the input `u`, at every time `t` the vector field satisfies
`⟦F(t, x, u(t)) - F(t, y, u(t)); x - y⟧ < 0` for all distinct `x, y ∈ C`, for the pairing of the
norm.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Definition 4.14 (ii). -/
@[blueprint "ctds:fact:strong-contractivity:strict"
  (title := "Strictly infinitesimally contracting system")
  (statement := /-- Let $C$ be a set of states.  The system is \emph{strictly infinitesimally
    contracting} on $C$ under the input $u$ if the norm is differentiable at every nonzero point
    and its vector field (\cref{def:continuousSystem-vectorField}) satisfies
    \[ \pair{F(t, x, u(t)) - F(t, y, u(t))}{x - y} < 0 \]
    for every $t$ and all distinct $x, y \in C$, for the regular pairing of the norm
    (\cref{def:regularPairing-ofNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Definition~4.14 (ii). -/)]
def IsStrictlyInfinitesimallyContractingOn (s : ContinuousSystem E U Y) (u : ℝ → U)
    (C : Set E) : Prop :=
  (∀ x : E, x ≠ 0 → DifferentiableAt ℝ (fun y => ‖y‖) x) ∧
    ∀ t, ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
      ⟦s.vectorField u t x - s.vectorField u t y; x - y⟧ < 0

variable {s : ContinuousSystem E U Y} {u : ℝ → U} {C : Set E} {c : ℝ}

/-- **A time-invariant field with a one-sided Lipschitz bound is infinitesimally contracting**: if
`F(t, x, u(t)) = f(x)` for all `t` and `x` and `osL(f) ≤ -c` on `C`, the system is infinitesimally
contracting with rate `c` on `C`.  At `c = 0`: `osL(f) ≤ 0` on `C` makes it infinitesimally
nonexpansive on `C`. -/
@[blueprint "lem:continuousSystem-isInfinitesimallyContractingOn-of-oneSidedLipschitz-le"
  (title := "A time-invariant one-sided Lipschitz field is infinitesimally contracting")
  (latexEnv := "lemma")
  (statement := /-- If $F(t, x, u(t)) = f(x)$ for all $t$ and $x$, and
    $\operatorname{osL}(f) \le -c$ on $C$ (\cref{def:oneSidedLipschitz}), the system is
    infinitesimally contracting with rate $c$ on $C$ under $u$
    (\cref{def:continuousSystem-isInfinitesimallyContractingOn}).  In particular
    $\operatorname{osL}(f) \le 0$ on $C$ makes it infinitesimally nonexpansive on $C$. -/)
  (proof := /-- The vector field is $f$ at every time. -/)]
theorem isInfinitesimallyContractingOn_of_oneSidedLipschitz_le {f : E → E}
    (hF : ∀ t x, s.F t x (u t) = f x)
    (hf : osL f on C ≤ ((-c : ℝ) : EReal)) :
    s.IsInfinitesimallyContractingOn u C c :=
  .of_forall fun t => vectorField_eq_of_timeInvariant hF t ▸ hf

/-- **A time-invariant field is infinitesimally contracting exactly under a one-sided Lipschitz
bound**: if `F(t, x, u(t)) = f(x)` for all `t` and `x`, the system is infinitesimally contracting
with rate `c` on `C` if and only if `osL(f) ≤ -c` on `C`. -/
@[blueprint "lem:continuousSystem-isInfinitesimallyContractingOn-iff-oneSidedLipschitz-le"
  (title := "Infinitesimal contractivity of a time-invariant field")
  (latexEnv := "lemma")
  (statement := /-- If $F(t, x, u(t)) = f(x)$ for all $t$ and $x$, the system is infinitesimally
    contracting with rate $c$ on $C$ under $u$
    (\cref{def:continuousSystem-isInfinitesimallyContractingOn}) if and only if
    $\operatorname{osL}(f) \le -c$ on $C$ (\cref{def:oneSidedLipschitz}). -/)
  (proof := /-- The vector field is $f$ at every time, and a bound holding at almost every time
    holds at some time. -/)]
theorem isInfinitesimallyContractingOn_iff_oneSidedLipschitz_le {f : E → E}
    (hF : ∀ t x, s.F t x (u t) = f x) :
    s.IsInfinitesimallyContractingOn u C c ↔ osL f on C ≤ ((-c : ℝ) : EReal) := by
  refine ⟨fun h => ?_, isInfinitesimallyContractingOn_of_oneSidedLipschitz_le hF⟩
  -- the field is `f` at every time, and the bound holds at some time
  obtain ⟨t, ht⟩ := h.exists
  rwa [vectorField_eq_of_timeInvariant hF] at ht

/-- **The Jacobian form of infinitesimal contractivity**: on a convex set `C` with nonempty
interior, if for almost every `t` the vector field is differentiable at every point of `C`, with
derivative `DF t` continuous on `C`, the system is infinitesimally contracting with rate `c` on
`C` exactly when `μ(DF t x) ≤ -c` for all `x ∈ C`, for almost every `t`.  At `c = 0` this is the
nonexpansive grade, at `c > 0` the strong grade.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Definition 4.14. -/
@[blueprint "ctds:def:strong-contractivity:jacobian"
  (title := "Infinitesimal contractivity from the Jacobian")
  (statement := /-- Let $E$ be nontrivial and $C$ convex with nonempty interior.  Suppose that,
    for almost every $t$, $x \mapsto F(t, x, u(t))$ is differentiable at every point of $C$, with
    derivative $DF(t, x)$ continuous in $x$ on $C$.  The system is infinitesimally contracting
    with rate $c$ on $C$ (\cref{def:continuousSystem-isInfinitesimallyContractingOn}) if and only
    if, for almost every $t$,
    \[ \mu\bigl(DF(t, x)\bigr) \le -c \quad \text{for all } x \in C \]
    (\cref{def:logNorm}).  At $c = 0$ this characterizes infinitesimal nonexpansiveness, at
    $c > 0$ strong infinitesimal contractivity.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Definition~4.14. -/)
  (proof := /-- At every $t$ where both hypotheses hold, the Jacobian test
    (\cref{ctds:eq:osLip:norm-Jacobian}) for the regular pairing of the norm gives
    $\operatorname{osL}(F(t, \cdot, u(t))) = \sup_{x \in C} \mu(DF(t, x))$ on $C$, so
    $\operatorname{osL}(F(t, \cdot, u(t))) \le -c$ if and only if $\mu(DF(t, x)) \le -c$ for all
    $x \in C$.  Both sides hold at almost every $t$ together, intersecting with the full-measure
    set of the hypotheses. -/)]
theorem isInfinitesimallyContractingOn_iff_logNorm_le [Nontrivial E]
    {DF : ℝ → E → E →L[ℝ] E}
    (hCc : Convex ℝ C)
    (hCi : (interior C).Nonempty)
    (hF : ∀ᵐ t, ∀ x ∈ C, HasFDerivAt (s.vectorField u t) (DF t x) x)
    (hDF : ∀ᵐ t, ContinuousOn (DF t) C) :
    s.IsInfinitesimallyContractingOn u C c ↔ ∀ᵐ t, ∀ x ∈ C, μ (DF t x) ≤ -c := by
  -- at almost every `t`, the Jacobian test computes `osL` as the supremum of the log norms
  have hosL : ∀ᵐ t, osL (s.vectorField u t) on C = ⨆ x ∈ C, (μ (DF t x) : EReal) := by
    filter_upwards [hF, hDF] with t hFt hDFt
    exact (RegularPairing.ofNorm E).oneSidedLipschitz_eq_iSup_logNorm hCc hCi hFt hDFt
  -- so at almost every `t`, `osL ≤ -c` says that every log norm is at most `-c`
  refine Filter.eventually_congr (hosL.mono fun t hosLt => ?_)
  rw [hosLt]
  simp only [iSup₂_le_iff, EReal.coe_le_coe_iff]

/-- **Infinitesimal contractivity on `ℝⁿ` carrying a norm**: for a system on `ℝⁿ` carrying the
norm `N`, with vector field `f(x, v)` in coordinates, infinitesimal contractivity with rate `c` on
`C` under the input `u` is the bound `osL(f(·, u(t))) ≤ -c` on `C` in `N` for almost every `t`. -/
@[blueprint "thm:continuousSystem-isInfinitesimallyContractingOn-iff-vectorNorm"
  (title := "Infinitesimal contractivity on $\\mathbb{R}^n$ carrying a norm")
  (statement := /-- Let $N$ be a norm on $\mathbb{R}^n$ (\cref{def:vectorNorm}) and consider a
    system on $\mathbb{R}^n$ carrying $N$ (\cref{def:withVectorNorm}) whose vector field is
    $F(t, x, v) = f(x, v)$ in coordinates.  The system is infinitesimally contracting with rate
    $c$ on $C \subseteq \mathbb{R}^n$ under the input $u$
    (\cref{def:continuousSystem-isInfinitesimallyContractingOn}) if and only if, for almost
    every $t$, the one-sided Lipschitz constant in $N$ (\cref{def:vectorNorm-oneSidedLipschitz})
    satisfies $\operatorname{osL}(f(\cdot, u(t))) \le -c$ on $C$. -/)
  (proof := /-- In coordinates the vector field at time $t$ is $x \mapsto f(x, u(t))$, and the
    one-sided Lipschitz constant in $N$ is, by definition, the one on $\mathbb{R}^n$ carrying
    $N$. -/)]
theorem isInfinitesimallyContractingOn_iff_vectorNorm {n : Type*} {N : VectorNorm ℝ (n → ℝ)}
    {s : ContinuousSystem (WithVectorNorm N) U Y}
    {f : (n → ℝ) → U → n → ℝ}
    (hF : ∀ t x v, (s.F t x v).vec = f x.vec v)
    {u : ℝ → U} {C : Set (n → ℝ)} {c : ℝ} :
    s.IsInfinitesimallyContractingOn u (WithVectorNorm.of N '' C) c ↔
      ∀ᵐ t, N.oneSidedLipschitz C (fun x => f x (u t)) ≤ ((-c : ℝ) : EReal) := by
  -- in coordinates the vector field at time `t` is `x ↦ f(x, u(t))`
  have hv (t : ℝ) : s.vectorField u t = fun x => WithVectorNorm.of N (f x.vec (u t)) :=
    funext fun x => WithVectorNorm.ext (hF t x (u t))
  simp only [isInfinitesimallyContractingOn_iff, hv]
  rfl

/-- **Trajectories in a space carrying a norm, in coordinates**: on a finite-dimensional space `E`,
if a system `s` on `E` carrying the norm `N` reads in coordinates as the system `s₀` on `E`, then
`x` is a trajectory of `s` exactly when `x.vec` is a trajectory of `s₀`. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-withVectorNorm-iff"
  (title := "Trajectories in a space carrying a norm, in coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $E$ be a finite-dimensional real normed space, $N$ a norm on $E$
    (\cref{def:vectorNorm}), $s$ a system on $E$ carrying $N$ (\cref{def:withVectorNorm}) and
    $s_0$ a system on $E$ with the same vector field in coordinates:
    $F(t, x, v) = F_0(t, x, v)$.  Then $x$ is a trajectory of $s$ on $I$ under the input $u$
    (\cref{def:continuousSystem-isTrajectoryOn}) if and only if it is a trajectory of $s_0$ on
    $I$ under $u$. -/)
  (proof := /-- The identity of $E$ onto $E$ carrying $N$ is a continuous linear equivalence
    (\cref{def:withVectorNorm-continuousLinearEquiv}); it and its inverse carry trajectories to
    trajectories (\cref{lem:continuousSystem-isTrajectoryOn-semiconj}). -/)]
theorem isTrajectoryOn_withVectorNorm_iff [FiniteDimensional ℝ E] {N : VectorNorm ℝ E}
    {s : ContinuousSystem (WithVectorNorm N) U Y}
    {Y₀ : Type*} {s₀ : ContinuousSystem E U Y₀}
    (hF : ∀ t x v, (s.F t x v).vec = s₀.F t x.vec v)
    {u : ℝ → U} {x : ℝ → WithVectorNorm N} {I : Set ℝ} :
    s.IsTrajectoryOn u x I ↔ s₀.IsTrajectoryOn u (fun t => (x t).vec) I := by
  -- the coordinates `x ↦ x.vec` are a continuous linear equivalence, which carries trajectories
  let e := WithVectorNorm.continuousLinearEquiv N
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · exact (hx.semiconj (e.symm : WithVectorNorm N →L[ℝ] E) 0 fun t x => by
      rw [zero_add, ← hF]; rfl).congr fun _ _ => zero_add _
  · exact (hx.semiconj (e : E →L[ℝ] WithVectorNorm N) 0 fun t z =>
      WithVectorNorm.ext (by rw [zero_add, hF]; rfl)).congr fun _ _ => zero_add _

/-- **Infinitesimal contractivity of a time-varying system on `ℝⁿ` carrying a norm**: a system
on `ℝⁿ` carrying the norm `N`, with vector field `f(t, x, v)` in coordinates, is infinitesimally
contracting with rate `c` on `ℝⁿ` under the input `w` if `osL(f(t, ·, w(t))) ≤ -c` in `N` at
every time `t`. -/
@[blueprint "lem:continuousSystem-isInfinitesimallyContractingOn-of-forall-oneSidedLipschitz-le"
  (title := "Infinitesimal contractivity of a time-varying system on $\\mathbb{R}^n$")
  (latexEnv := "lemma")
  (statement := /-- Let $N$ be a norm on $\mathbb{R}^n$ (\cref{def:vectorNorm}) and consider a
    system on $\mathbb{R}^n$ carrying $N$ (\cref{def:withVectorNorm}) whose vector field is
    $F(t, x, v) = f(t, x, v)$ in coordinates.  If, at every time $t$, the one-sided Lipschitz
    constant in $N$ (\cref{def:vectorNorm-oneSidedLipschitz}) satisfies
    $\operatorname{osL}(f(t, \cdot, w(t))) \le -c$ on $\mathbb{R}^n$, then the system is
    infinitesimally contracting with rate $c$ on $\mathbb{R}^n$ under the input $w$
    (\cref{def:continuousSystem-isInfinitesimallyContractingOn}). -/)
  (proof := /-- In coordinates the vector field at time $t$ is $x \mapsto f(t, x, w(t))$, and
    the coordinate map carries $\mathbb{R}^n$ onto the whole space carrying $N$, so the bound
    holds at every time, in particular at almost every time. -/)]
theorem isInfinitesimallyContractingOn_of_forall_oneSidedLipschitz_le
    {n : Type*} {N : VectorNorm ℝ (n → ℝ)}
    (s : ContinuousSystem (WithVectorNorm N) U Y)
    {f : ℝ → (n → ℝ) → U → n → ℝ} (hF : ∀ t x v, (s.F t x v).vec = f t x.vec v)
    {w : ℝ → U} {c : ℝ}
    (hf : ∀ t, N.oneSidedLipschitz Set.univ (fun x => f t x (w t)) ≤ ((-c : ℝ) : EReal)) :
    s.IsInfinitesimallyContractingOn w Set.univ c := by
  refine Filter.Eventually.of_forall fun t => ?_
  -- at time `t`, the vector field is `x ↦ f(t, x, w(t))` in coordinates
  have hv : s.vectorField w t = fun x => WithVectorNorm.of _ (f t x.vec (w t)) :=
    funext fun x => WithVectorNorm.ext (hF t x (w t))
  have himage : WithVectorNorm.of N '' Set.univ = Set.univ :=
    Set.image_univ_of_surjective fun x => ⟨x.vec, rfl⟩
  rw [hv, ← himage]
  exact hf t

/-- **Trajectories on `ℝⁿ` carrying a norm, in coordinates**: if a system `s` on `ℝⁿ` carrying the
norm `N` reads in coordinates as the system `s₀` on `ℝⁿ`, then `x` is a trajectory of `s` exactly
when its coordinates `x.vec` are a trajectory of `s₀`. -/
@[blueprint "thm:continuousSystem-isTrajectoryOn-iff-vectorNorm"
  (title := "Trajectories on $\\mathbb{R}^n$ carrying a norm, in coordinates")
  (statement := /-- Let $N$ be a norm on $\mathbb{R}^n$ (\cref{def:vectorNorm}), $s$ a system on
    $\mathbb{R}^n$ carrying $N$ (\cref{def:withVectorNorm}) and $s_0$ a system on $\mathbb{R}^n$
    with the same vector field in coordinates: $F(t, x, v) = F_0(t, x, v)$.  Then $x$ is a
    trajectory of $s$ on $I$ under the input $u$ (\cref{def:continuousSystem-isTrajectoryOn}) if
    and only if it is a trajectory of $s_0$ on $I$ under $u$. -/)
  (proof := /-- \Cref{lem:continuousSystem-isTrajectoryOn-withVectorNorm-iff} with
    $E = \mathbb{R}^n$. -/)]
theorem isTrajectoryOn_iff_vectorNorm {n : Type*} [Fintype n] {N : VectorNorm ℝ (n → ℝ)}
    {s : ContinuousSystem (WithVectorNorm N) U Y}
    {Y₀ : Type*} {s₀ : ContinuousSystem (n → ℝ) U Y₀}
    (hF : ∀ t x v, (s.F t x v).vec = s₀.F t x.vec v)
    {u : ℝ → U} {x : ℝ → WithVectorNorm N} {I : Set ℝ} :
    s.IsTrajectoryOn u x I ↔ s₀.IsTrajectoryOn u (fun t => (x t).vec) I :=
  isTrajectoryOn_withVectorNorm_iff hF

/-- **Forward invariance in a space carrying a norm, in coordinates**: on a finite-dimensional
space `E`, if a system `s` on `E` carrying the norm `N` reads in coordinates as the system `s₀` on
`E`, then `C` is forward invariant for `s₀` exactly when it is for `s`. -/
@[blueprint "lem:continuousSystem-isForwardInvariant-withVectorNorm-iff"
  (title := "Forward invariance in a space carrying a norm, in coordinates")
  (latexEnv := "lemma")
  (statement := /-- With $s$ and $s_0$ as in
    \cref{lem:continuousSystem-isTrajectoryOn-withVectorNorm-iff}, a set $C \subseteq E$ is
    forward invariant for $s$ under the input $u$
    (\cref{def:continuousSystem-isForwardInvariant}) if and only if it is forward invariant for
    $s_0$ under $u$. -/)
  (proof := /-- The two systems have the same trajectories
    (\cref{lem:continuousSystem-isTrajectoryOn-withVectorNorm-iff}). -/)]
theorem isForwardInvariant_withVectorNorm_iff [FiniteDimensional ℝ E] {N : VectorNorm ℝ E}
    {s : ContinuousSystem (WithVectorNorm N) U Y}
    {Y₀ : Type*} {s₀ : ContinuousSystem E U Y₀}
    (hF : ∀ t x v, (s.F t x v).vec = s₀.F t x.vec v)
    {u : ℝ → U} {C : Set E} :
    s.IsForwardInvariant u (WithVectorNorm.of N '' C) ↔ s₀.IsForwardInvariant u C := by
  -- trajectories correspond through the coordinates, and `x ∈ of N '' C` means `x.vec ∈ C`
  simp only [IsForwardInvariant, WithVectorNorm.mem_image_of_iff]
  refine ⟨fun h t₀ t₁ z hz hz₀ t ht => ?_, fun h t₀ t₁ x hx hx₀ t ht => ?_⟩
  · exact h t₀ t₁ (fun t => WithVectorNorm.of N (z t))
      ((isTrajectoryOn_withVectorNorm_iff hF).2 hz) hz₀ t ht
  · exact h t₀ t₁ _ ((isTrajectoryOn_withVectorNorm_iff hF).1 hx) hx₀ t ht

/-- **Forward invariance on `ℝⁿ` carrying a norm, in coordinates**: if a system `s` on `ℝⁿ`
carrying the norm `N` reads in coordinates as the system `s₀` on `ℝⁿ`, then `C` is forward
invariant for `s₀` exactly when it is for `s`. -/
@[blueprint "thm:continuousSystem-isForwardInvariant-iff-vectorNorm"
  (title := "Forward invariance on $\\mathbb{R}^n$ carrying a norm, in coordinates")
  (statement := /-- With $s$ and $s_0$ as in
    \cref{thm:continuousSystem-isTrajectoryOn-iff-vectorNorm}, a set $C \subseteq \mathbb{R}^n$
    is forward invariant for $s$ under the input $u$
    (\cref{def:continuousSystem-isForwardInvariant}) if and only if it is forward invariant for
    $s_0$ under $u$. -/)
  (proof := /-- \Cref{lem:continuousSystem-isForwardInvariant-withVectorNorm-iff} with
    $E = \mathbb{R}^n$. -/)]
theorem isForwardInvariant_iff_vectorNorm {n : Type*} [Fintype n] {N : VectorNorm ℝ (n → ℝ)}
    {s : ContinuousSystem (WithVectorNorm N) U Y}
    {Y₀ : Type*} {s₀ : ContinuousSystem (n → ℝ) U Y₀}
    (hF : ∀ t x v, (s.F t x v).vec = s₀.F t x.vec v)
    {u : ℝ → U} {C : Set (n → ℝ)} :
    s.IsForwardInvariant u (WithVectorNorm.of N '' C) ↔ s₀.IsForwardInvariant u C :=
  isForwardInvariant_withVectorNorm_iff hF

/-- **Forward completeness in a space carrying a norm, in coordinates**: on a finite-dimensional
space `E`, if a system `s` on `E` carrying the norm `N` reads in coordinates as the system `s₀` on
`E`, then `s₀` is forward complete from `C` exactly when `s` is. -/
@[blueprint "lem:continuousSystem-isForwardCompleteOn-withVectorNorm-iff"
  (title := "Forward completeness in a space carrying a norm, in coordinates")
  (latexEnv := "lemma")
  (statement := /-- With $s$ and $s_0$ as in
    \cref{lem:continuousSystem-isTrajectoryOn-withVectorNorm-iff}, $s$ is forward complete from
    $C \subseteq E$ at time $t_0$ under the input $u$
    (\cref{def:continuousSystem-isForwardCompleteOn}) if and only if $s_0$ is. -/)
  (proof := /-- The two systems have the same trajectories
    (\cref{lem:continuousSystem-isTrajectoryOn-withVectorNorm-iff}), so a segment of one extends
    to $[t_0, \infty)$ exactly when it does for the other. -/)]
theorem isForwardCompleteOn_withVectorNorm_iff [FiniteDimensional ℝ E] {N : VectorNorm ℝ E}
    {s : ContinuousSystem (WithVectorNorm N) U Y}
    {Y₀ : Type*} {s₀ : ContinuousSystem E U Y₀}
    (hF : ∀ t x v, (s.F t x v).vec = s₀.F t x.vec v)
    {u : ℝ → U} {t₀ : ℝ} {C : Set E} :
    s.IsForwardCompleteOn u t₀ (WithVectorNorm.of N '' C) ↔ s₀.IsForwardCompleteOn u t₀ C := by
  -- trajectories, and their extensions, correspond through the coordinates
  refine ⟨fun h t₁ z ht₁ hz hz₀ => ?_, fun h t₁ x ht₁ hx hx₀ => ?_⟩
  · obtain ⟨y, hy, hyz⟩ := h t₁ (fun t => WithVectorNorm.of N (z t)) ht₁
      ((isTrajectoryOn_withVectorNorm_iff hF).2 hz) ⟨z t₀, hz₀, rfl⟩
    exact ⟨fun t => (y t).vec, (isTrajectoryOn_withVectorNorm_iff hF).1 hy,
      fun t ht => congrArg WithVectorNorm.vec (hyz ht)⟩
  · obtain ⟨y, hy, hyx⟩ := h t₁ _ ht₁ ((isTrajectoryOn_withVectorNorm_iff hF).1 hx)
      (WithVectorNorm.mem_image_of_iff.1 hx₀)
    exact ⟨fun t => WithVectorNorm.of N (y t), (isTrajectoryOn_withVectorNorm_iff hF).2 hy,
      fun t ht => congrArg (WithVectorNorm.of N) (hyx ht)⟩

/-- **Forward completeness on `ℝⁿ` carrying a norm, in coordinates**: if a system `s` on `ℝⁿ`
carrying the norm `N` reads in coordinates as the system `s₀` on `ℝⁿ`, then `s₀` is forward
complete from `C` exactly when `s` is. -/
@[blueprint "thm:continuousSystem-isForwardCompleteOn-iff-vectorNorm"
  (title := "Forward completeness on $\\mathbb{R}^n$ carrying a norm, in coordinates")
  (statement := /-- With $s$ and $s_0$ as in
    \cref{thm:continuousSystem-isTrajectoryOn-iff-vectorNorm}, $s$ is forward complete from
    $C \subseteq \mathbb{R}^n$ at time $t_0$ under the input $u$
    (\cref{def:continuousSystem-isForwardCompleteOn}) if and only if $s_0$ is. -/)
  (proof := /-- \Cref{lem:continuousSystem-isForwardCompleteOn-withVectorNorm-iff} with
    $E = \mathbb{R}^n$. -/)]
theorem isForwardCompleteOn_iff_vectorNorm {n : Type*} [Fintype n] {N : VectorNorm ℝ (n → ℝ)}
    {s : ContinuousSystem (WithVectorNorm N) U Y}
    {Y₀ : Type*} {s₀ : ContinuousSystem (n → ℝ) U Y₀}
    (hF : ∀ t x v, (s.F t x v).vec = s₀.F t x.vec v)
    {u : ℝ → U} {t₀ : ℝ} {C : Set (n → ℝ)} :
    s.IsForwardCompleteOn u t₀ (WithVectorNorm.of N '' C) ↔ s₀.IsForwardCompleteOn u t₀ C :=
  isForwardCompleteOn_withVectorNorm_iff hF

/-- **Strong implies strict**: if the norm is differentiable at every nonzero point and the vector
field is continuous in time at every point of `C`, a system infinitesimally contracting with a rate
`c > 0` on `C` is strictly infinitesimally contracting on `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 4.17 (i). -/
@[blueprint "ctds:fact:three-grades:ordering:strong-strict"
  (title := "Strong infinitesimal contractivity implies strict")
  (latexEnv := "lemma")
  (statement := /-- Suppose the norm is differentiable at every nonzero point and
    $t \mapsto F(t, x, u(t))$ is continuous for every $x \in C$.  If the system is infinitesimally
    contracting with rate $c > 0$ on $C$
    (\cref{def:continuousSystem-isInfinitesimallyContractingOn}), it is strictly infinitesimally
    contracting on $C$ (\cref{ctds:fact:strong-contractivity:strict}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~4.17 (i). -/)
  (proof := /-- Fix distinct $x, y \in C$.  By \cref{thm:oneSidedLipschitz-le-iff}, the set of $t$
    with $\pair{F(t, x, u(t)) - F(t, y, u(t))}{x - y} \le -c \|x - y\|^2$ has full measure.  It is
    closed: the pairing is continuous in its first argument
    (\cref{lem:regularPairing-continuous-left}) and $t \mapsto F(t, x, u(t)) - F(t, y, u(t))$ is
    continuous.  Its complement is open and null, hence empty, so at every $t$ the pairing is at
    most $-c \|x - y\|^2 < 0$. -/)]
theorem IsInfinitesimallyContractingOn.isStrictlyInfinitesimallyContractingOn
    (hs : s.IsInfinitesimallyContractingOn u C c)
    (hc : 0 < c)
    (hnorm : ∀ x : E, x ≠ 0 → DifferentiableAt ℝ (fun y => ‖y‖) x)
    (hF : ∀ x ∈ C, Continuous fun t => s.vectorField u t x) :
    s.IsStrictlyInfinitesimallyContractingOn u C := by
  refine ⟨hnorm, fun t x hx y hy hxy => ?_⟩
  -- at almost every time the pairing is at most `-c ‖x - y‖²`
  have hae : ∀ᵐ t, ⟦s.vectorField u t x - s.vectorField u t y; x - y⟧ ≤ -c * ‖x - y‖ ^ 2 := by
    filter_upwards [hs] with t ht
    simpa using (oneSidedLipschitz_le_iff (-c)).1 ht x hx y hy
  -- the times where it holds form a closed set: the pairing is continuous in its first argument,
  -- and the vector field is continuous in time
  have hclosed : IsClosed {t | ⟦s.vectorField u t x - s.vectorField u t y; x - y⟧ ≤
      -c * ‖x - y‖ ^ 2} :=
    isClosed_le (((RegularPairing.ofNorm E).continuous_left (x - y)).comp
      ((hF x hx).sub (hF y hy))) continuous_const
  -- a closed set of full measure is dense, hence everything: the bound holds at every time
  have hle : ⟦s.vectorField u t x - s.vectorField u t y; x - y⟧ ≤ -c * ‖x - y‖ ^ 2 :=
    eq_univ_iff_forall.1 (hclosed.dense_iff.1 (MeasureTheory.Measure.dense_of_ae hae)) t
  nlinarith [pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hxy)) 2]

/-- **Strict implies nonexpansive**: a strictly infinitesimally contracting system on `C` is
infinitesimally nonexpansive on `C`, `osL(F(t, ·, u(t))) ≤ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 4.17 (i). -/
@[blueprint "ctds:fact:three-grades:ordering:strict-nonexpansive"
  (title := "Strict infinitesimal contractivity implies nonexpansiveness")
  (latexEnv := "lemma")
  (statement := /-- A system strictly infinitesimally contracting on $C$
    (\cref{ctds:fact:strong-contractivity:strict}) is infinitesimally contracting with rate $0$ on
    $C$ (\cref{def:continuousSystem-isInfinitesimallyContractingOn}), that is, infinitesimally
    nonexpansive.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~4.17 (i). -/)
  (proof := /-- At every $t$, each pairing $\pair{F(t, x, u(t)) - F(t, y, u(t))}{x - y}$ with
    $x \ne y$ in $C$ is negative, hence at most $0 \cdot \|x - y\|^2$, and at $x = y$ the
    pairing is $\pair{0}{0} = 0$; by
    \cref{thm:oneSidedLipschitz-le-iff}, $\operatorname{osL}(F(t, \cdot, u(t))) \le 0$ on $C$. -/)]
theorem IsStrictlyInfinitesimallyContractingOn.isInfinitesimallyContractingOn
    (hs : s.IsStrictlyInfinitesimallyContractingOn u C) :
    s.IsInfinitesimallyContractingOn u C 0 := by
  refine Filter.Eventually.of_forall fun t => ?_
  rw [neg_zero]
  refine (oneSidedLipschitz_le_iff 0).2 fun x hx y hy => ?_
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · simpa using (hs.2 t x hx y hy hxy).le

/-- **A strictly decreasing scalar field is strictly infinitesimally contracting**: for a system
on `ℝ` with `F(t, x, u(t)) = f(x)` and `f` strictly decreasing on `C`, the system is strictly
infinitesimally contracting on `C`, since `(f(x) - f(y)) (x - y) < 0` for distinct `x, y ∈ C`. -/
@[blueprint "lem:continuousSystem-isStrictlyInfinitesimallyContractingOn-of-strictAntiOn"
  (title := "A strictly decreasing scalar field is strictly infinitesimally contracting")
  (latexEnv := "lemma")
  (statement := /-- Consider a system on $\mathbb{R}$ with $F(t, x, u(t)) = f(x)$ for all $t$ and
    $x$.  If $f$ is strictly decreasing on $C \subseteq \mathbb{R}$, the system is strictly
    infinitesimally contracting on $C$ under $u$
    (\cref{ctds:fact:strong-contractivity:strict}). -/)
  (proof := /-- The absolute value is differentiable away from $0$, and on $\mathbb{R}$ the
    pairing of the norm is the product (\cref{lem:normPairing-eq-inner}).  For
    distinct $x, y \in C$, $f(x) - f(y)$ and $x - y$ have opposite signs, so
    $\pair{f(x) - f(y)}{x - y} = (f(x) - f(y))(x - y) < 0$. -/)]
theorem isStrictlyInfinitesimallyContractingOn_of_strictAntiOn {s : ContinuousSystem ℝ U Y}
    {C : Set ℝ}
    {f : ℝ → ℝ}
    (hF : ∀ t x, s.F t x (u t) = f x)
    (hf : StrictAntiOn f C) :
    s.IsStrictlyInfinitesimallyContractingOn u C := by
  refine ⟨fun x hx => DifferentiableAt.norm ℝ differentiableAt_id hx,
    fun t x hx y hy hxy => ?_⟩
  -- the pairing of `|·|` is the product, and `f(x) - f(y)` has the sign of `y - x`
  simp only [vectorField_apply, hF]
  rw [RegularPairing.normPairing_eq_inner, Real.inner_apply]
  rcases hxy.lt_or_gt with h | h
  · exact mul_neg_of_pos_of_neg (sub_pos.2 (hf hx hy h)) (sub_neg.2 h)
  · exact mul_neg_of_neg_of_pos (sub_neg.2 (hf hy hx h)) (sub_pos.2 h)

/-- **The norm does not increase when the field points inward**: if `⟦F(t, y, u(t)); y⟧_p ≤ 0`
for every `t` and every `y ∈ C`, for some regular pairing `p`, then along a trajectory on `[a, b]`
with values in `C` the norm `‖x(t)‖` does not increase.  For a scalar system and the pairing
`r s` of `|·|`, the condition is `y F(t, y) ≤ 0`. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-antitoneOn-norm-of-pairing-nonpos"
  (title := "The norm does not increase when the field points inward")
  (latexEnv := "lemma")
  (statement := /-- Let $\pair{\cdot}{\cdot}$ be a regular pairing (\cref{def:regularPairing})
    and suppose $\pair{F(t, y, u(t))}{y} \le 0$ for every $t$ and every $y \in C$.  Along every
    trajectory $x$ on $[a, b]$ (\cref{def:continuousSystem-isTrajectoryOn}) with values in $C$,
    $t \mapsto \|x(t)\|$ is nonincreasing. -/)
  (proof := /-- On every segment $[t_0, t_1] \subseteq [a, b]$, $x$ is absolutely continuous
    with derivative $F(r, x(r), u(r))$ at almost every $r$, and
    $\pair{F(r, x(r), u(r))}{x(r)} \le 0 \cdot \|x(r)\|^2$.  The exponential bound from a pairing
    bound (\cref{thm:norm-le-exp-integral-of-pairing-le}) with rate $0$ gives
    $\|x(t_1)\| \le \|x(t_0)\|$. -/)]
theorem IsTrajectoryOn.antitoneOn_norm_of_pairing_nonpos [CompleteSpace E] (p : RegularPairing E)
    {x : ℝ → E} {a b : ℝ}
    (hF : ∀ t, ∀ y ∈ C, ⟦s.vectorField u t y; y⟧_p ≤ 0)
    (hx : s.IsTrajectoryOn u x (Icc a b))
    (hxC : MapsTo x (Icc a b) C) :
    AntitoneOn (fun t => ‖x t‖) (Icc a b) := by
  intro t₀ ht₀ t₁ ht₁ ht
  have hsub : Icc t₀ t₁ ⊆ Icc a b := Icc_subset_Icc ht₀.1 ht₁.2
  -- the exponential bound with rate `0` on `[t₀, t₁]`
  simpa using p.norm_le_exp_integral_of_pairing_le (b := 0) intervalIntegrable_const
    ((hx.mono hsub).absolutelyContinuousOnInterval (uIcc_of_le ht ▸ subset_rfl))
    (by simpa only [interior_Icc] using (hx.mono hsub).ae_hasDerivAt)
    (.of_forall fun r hr => by
      simpa using hF r (x r) (hxC (hsub (Ioo_subset_Icc_self hr))))
    t₁ ⟨ht, le_rfl⟩

/-- **A smaller rate**: a system infinitesimally contracting with rate `c` on `C` is
infinitesimally contracting with every rate `c' ≤ c`; in particular strong infinitesimal
contractivity implies nonexpansiveness, for every norm.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 4.17 (i). -/
@[blueprint "ctds:fact:three-grades:ordering:strong-nonexpansive"
  (title := "Strong infinitesimal contractivity implies nonexpansiveness")
  (latexEnv := "lemma")
  (statement := /-- If the system is infinitesimally contracting with rate $c$ on $C$
    (\cref{def:continuousSystem-isInfinitesimallyContractingOn}) and $c' \le c$, it is
    infinitesimally contracting with rate $c'$ on $C$.  In particular, for every norm, strong
    infinitesimal contractivity ($c > 0$) implies infinitesimal nonexpansiveness ($c' = 0$).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~4.17 (i). -/)
  (proof := /-- $\operatorname{osL}(F(t, \cdot, u(t))) \le -c \le -c'$ for almost every $t$. -/)]
theorem IsInfinitesimallyContractingOn.weaken {c' : ℝ}
    (hs : s.IsInfinitesimallyContractingOn u C c)
    (hc : c' ≤ c) :
    s.IsInfinitesimallyContractingOn u C c' := by
  filter_upwards [hs] with t ht
  exact ht.trans (EReal.coe_le_coe_iff.2 (neg_le_neg hc))

end Grades

end ContinuousSystem

namespace DiscreteSystem

open scoped NNReal Lipschitz

section Grades

variable {E U Y : Type*} [MetricSpace E]

/-- **Contracting with factor `ρ`**: under the input sequence `u`, every next-state map
`x ↦ F(k, x, u(k))` has `Lip ≤ ρ` on `C`.  At `ρ = 1` the system is nonexpansive (weakly
contracting) on `C`, at `ρ < 1` strongly contracting with contraction factor `ρ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Definition 4.15. -/
@[blueprint "ctds:def:discrete-contractivity"
  (title := "Contracting discrete-time system")
  (statement := /-- Let $C$ be a set of states and $\rho \ge 0$.  The discrete-time system is
    \emph{contracting with factor $\rho$} on $C$ under the input sequence $u$ if its next-state
    maps (\cref{def:discreteSystem-vectorField}) satisfy
    \[ \operatorname{Lip}\bigl(F(k, \cdot, u(k))\bigr) \le \rho \quad \text{on } C,
      \qquad \text{for all } k \in \mathbb{N} \]
    (\cref{def:lipschitzConstant}).  For $\rho = 1$ the system is \emph{nonexpansive}, also
    called \emph{weakly contracting}, on $C$; for $\rho < 1$ it is \emph{strongly contracting}
    on $C$ with \emph{contraction factor} $\rho$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Definition~4.15. -/)]
def IsContractingOn (s : DiscreteSystem E U Y) (u : ℕ → U) (C : Set E) (ρ : ℝ≥0) : Prop :=
  ∀ k, Lip (s.vectorField u k) on C ≤ ρ

/-- **Strictly contracting**: under the input sequence `u`, every next-state map
`x ↦ F(k, x, u(k))` is strictly contracting on `C`, `d(F(k, x, u(k)), F(k, y, u(k))) < d(x, y)`
for distinct `x, y ∈ C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Definition 4.15 (ii). -/
@[blueprint "ctds:fact:discrete-contractivity:strict"
  (title := "Strictly contracting discrete-time system")
  (statement := /-- Let $C$ be a set of states.  The discrete-time system is \emph{strictly
    contracting} on $C$ under the input sequence $u$ if every next-state map
    $F(k, \cdot, u(k))$ (\cref{def:discreteSystem-vectorField}) is strictly contracting on $C$
    (\cref{def:strictlyContractingOn}):
    \[ d\bigl(F(k, x, u(k)), F(k, y, u(k))\bigr) < d(x, y), \qquad
      \text{for all } k \in \mathbb{N} \text{ and all distinct } x, y \in C. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Definition~4.15 (ii). -/)]
def IsStrictlyContractingOn (s : DiscreteSystem E U Y) (u : ℕ → U) (C : Set E) : Prop :=
  ∀ k, StrictlyContractingOn (s.vectorField u k) C

variable {s : DiscreteSystem E U Y} {u : ℕ → U} {C : Set E} {ρ : ℝ≥0}

/-- **Strong implies strict**: a system contracting with a factor `ρ < 1` on `C` is strictly
contracting on `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 4.17 (i). -/
@[blueprint "ctds:fact:three-grades:ordering:discrete-strong-strict"
  (title := "Strong contractivity implies strict, discrete time")
  (latexEnv := "lemma")
  (statement := /-- If the discrete-time system is contracting with factor $\rho < 1$ on $C$
    (\cref{ctds:def:discrete-contractivity}), it is strictly contracting on $C$
    (\cref{ctds:fact:discrete-contractivity:strict}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~4.17 (i). -/)
  (proof := /-- For distinct $x, y \in C$, \cref{lem:lipschitzConstant-le-iff} gives
    $d(F(k, x, u(k)), F(k, y, u(k))) \le \rho\, d(x, y) < d(x, y)$, since $d(x, y) > 0$. -/)]
theorem IsContractingOn.isStrictlyContractingOn
    (hs : s.IsContractingOn u C ρ)
    (hρ : ρ < 1) :
    s.IsStrictlyContractingOn u C := by
  intro k x hx y hy hxy
  calc dist (s.vectorField u k x) (s.vectorField u k y)
      ≤ ρ * dist x y := (lipschitzConstant_le_iff.1 (hs k)).dist_le_mul x hx y hy
    _ < dist x y := mul_lt_of_lt_one_left (dist_pos.2 hxy) hρ

/-- **Strict implies nonexpansive**: a strictly contracting system on `C` is contracting with
factor `1` on `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 4.17 (i). -/
@[blueprint "ctds:fact:three-grades:ordering:discrete-strict-nonexpansive"
  (title := "Strict contractivity implies nonexpansiveness, discrete time")
  (latexEnv := "lemma")
  (statement := /-- A discrete-time system strictly contracting on $C$
    (\cref{ctds:fact:discrete-contractivity:strict}) is contracting with factor $1$ on $C$
    (\cref{ctds:def:discrete-contractivity}), that is, nonexpansive.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~4.17 (i). -/)
  (proof := /-- $d(F(k, x, u(k)), F(k, y, u(k))) < d(x, y)$ for distinct $x, y \in C$, with
    equality for $x = y$; so $1$ is a Lipschitz constant of every $F(k, \cdot, u(k))$ on $C$
    (\cref{lem:lipschitzConstant-le-iff}). -/)]
theorem IsStrictlyContractingOn.isContractingOn (hs : s.IsStrictlyContractingOn u C) :
    s.IsContractingOn u C 1 := by
  refine fun k => lipschitzConstant_le_iff.2 (LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_)
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · simpa using (hs k x hx y hy hxy).le

/-- **A larger factor**: a system contracting with factor `ρ` on `C` is contracting with every
factor `ρ' ≥ ρ`; in particular strong contractivity implies nonexpansiveness.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 4.17 (i). -/
@[blueprint "ctds:fact:three-grades:ordering:discrete-strong-nonexpansive"
  (title := "Strong contractivity implies nonexpansiveness, discrete time")
  (latexEnv := "lemma")
  (statement := /-- If the discrete-time system is contracting with factor $\rho$ on $C$
    (\cref{ctds:def:discrete-contractivity}) and $\rho \le \rho'$, it is contracting with factor
    $\rho'$ on $C$.  In particular strong contractivity ($\rho < 1$) implies nonexpansiveness
    ($\rho' = 1$).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~4.17 (i). -/)
  (proof := /-- $\operatorname{Lip}(F(k, \cdot, u(k))) \le \rho \le \rho'$ for every $k$. -/)]
theorem IsContractingOn.weaken {ρ' : ℝ≥0}
    (hs : s.IsContractingOn u C ρ)
    (hρ : ρ ≤ ρ') :
    s.IsContractingOn u C ρ' :=
  fun k => (hs k).trans (ENNReal.coe_le_coe.2 hρ)

/-- **A time-invariant Lipschitz map is contracting**: if `F(k, x, u(k)) = T(x)` for all `k` and
`x` and `T` is `ρ`-Lipschitz on `C`, the system is contracting with factor `ρ` on `C`.  At
`ρ = 1`: a map nonexpansive on `C` makes the system nonexpansive on `C`. -/
@[blueprint "lem:discreteSystem-isContractingOn-of-lipschitzOnWith"
  (title := "A time-invariant Lipschitz map is contracting")
  (latexEnv := "lemma")
  (statement := /-- If $F(k, x, u(k)) = T(x)$ for all $k$ and $x$, and $T$ is Lipschitz with
    constant $\rho$ on $C$, the discrete-time system is contracting with factor $\rho$ on $C$
    under $u$ (\cref{ctds:def:discrete-contractivity}).  In particular a $T$ nonexpansive on $C$
    makes the system nonexpansive on $C$. -/)
  (proof := /-- The next-state map is $T$ at every time, and a Lipschitz constant of $T$ on $C$
    bounds $\operatorname{Lip}(T)$ on $C$ (\cref{lem:lipschitzConstant-le-iff}). -/)]
theorem isContractingOn_of_lipschitzOnWith {T : E → E}
    (hF : ∀ k x, s.F k x (u k) = T x)
    (hT : LipschitzOnWith ρ T C) :
    s.IsContractingOn u C ρ := fun k => by
  rw [vectorField_eq_of_timeInvariant hF]
  exact lipschitzConstant_le_iff.2 hT

/-- **Strongly contracting as contractions**: for `ρ < 1` and next-state maps sending `C` into
`C`, the system is contracting with factor `ρ` on `C` exactly when every next-state map, restricted
to `C`, is a contraction of `C` with factor `ρ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 4.17 (iv). -/
@[blueprint "ctds:fact:three-grades:classical:contraction"
  (title := "Strongly contracting discrete-time systems and contractions")
  (latexEnv := "lemma")
  (statement := /-- Let $\rho < 1$, and suppose every next-state map $F(k, \cdot, u(k))$ maps $C$
    into $C$.  The discrete-time system is contracting with factor $\rho$ on $C$
    (\cref{ctds:def:discrete-contractivity}) if and only if, for every $k$, the restriction of
    $F(k, \cdot, u(k))$ to the metric space $C$ is a contraction with contraction factor $\rho$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~4.17 (iv). -/)
  (proof := /-- A map sending $C$ into $C$ is Lipschitz with constant $\rho$ on $C$ exactly when
    its restriction to $C$ is Lipschitz with constant $\rho$; with $\rho < 1$ the restriction is a
    contraction.  Conclude by \cref{lem:lipschitzConstant-le-iff} at each $k$. -/)]
theorem isContractingOn_iff_contractingWith
    (hρ : ρ < 1)
    (hC : ∀ k, MapsTo (s.vectorField u k) C C) :
    s.IsContractingOn u C ρ ↔
      ∀ k, ContractingWith ρ ((hC k).restrict (s.vectorField u k) C C) := by
  simp only [IsContractingOn, ContractingWith, hρ, true_and, lipschitzConstant_le_iff,
    (hC _).lipschitzOnWith_iff_restrict]

end Grades

section Jacobian

variable {E U Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : DiscreteSystem E U Y} {u : ℕ → U} {C : Set E} {ρ : ℝ≥0}

/-- **The Jacobian form of contractivity in discrete time**: on a convex set `C` with nonempty
interior, if every next-state map is differentiable at every point of `C`, with derivative `DF k`
continuous on `C`, the system is contracting with factor `ρ` on `C` exactly when
`‖DF k x‖ ≤ ρ` for all `k` and all `x ∈ C`.  At `ρ = 1` this is the nonexpansive grade, at
`ρ < 1` the strong grade.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Definition 4.15. -/
@[blueprint "ctds:def:discrete-contractivity:jacobian"
  (title := "Contractivity in discrete time from the Jacobian")
  (statement := /-- Let $E$ be a real normed space and $C \subseteq E$ convex with nonempty
    interior.  Suppose every next-state map $x \mapsto F(k, x, u(k))$ is differentiable at every
    point of $C$, with derivative $DF(k, x)$ continuous in $x$ on $C$.  The discrete-time system
    is contracting with factor $\rho$ on $C$ (\cref{ctds:def:discrete-contractivity}) if and only
    if
    \[ \bigl\|DF(k, x)\bigr\| \le \rho \quad \text{for all } k \in \mathbb{N}
      \text{ and } x \in C. \]
    At $\rho = 1$ this characterizes nonexpansiveness, at $\rho < 1$ strong contractivity.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Definition~4.15. -/)
  (proof := /-- At each $k$, the Jacobian test (\cref{ctds:eq:Lip:norm-Jacobian}) gives
    $\operatorname{Lip}(F(k, \cdot, u(k))) = \sup_{x \in C} \|DF(k, x)\|$ on $C$, which is at
    most $\rho$ if and only if $\|DF(k, x)\| \le \rho$ for all $x \in C$. -/)]
theorem isContractingOn_iff_norm_le {DF : ℕ → E → E →L[ℝ] E}
    (hCc : Convex ℝ C)
    (hCi : (interior C).Nonempty)
    (hF : ∀ k, ∀ x ∈ C, HasFDerivAt (s.vectorField u k) (DF k x) x)
    (hDF : ∀ k, ContinuousOn (DF k) C) :
    s.IsContractingOn u C ρ ↔ ∀ k, ∀ x ∈ C, ‖DF k x‖ ≤ ρ := by
  simp only [IsContractingOn, lipschitzConstant_eq_iSup_norm hCc hCi (hF _) (hDF _), iSup₂_le_iff,
    ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff ρ.coe_nonneg]

end Jacobian

end DiscreteSystem
