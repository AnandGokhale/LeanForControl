/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Function
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Interval.Set.Basic
public import Architect

/-!
# `Systems.Discrete` — the general discrete-time system

The most general discrete-time system the library considers,

* `DiscreteSystem E U Y` — `x⁺ = F(k, x, u)`, `y = h(k, x, u)`, with `k ∈ ℕ`,

with state space `E`, input space `U` and output space `Y`.  The linear systems of
`LinearSystems.Discrete` are special cases.

This is the discrete-time counterpart of `ContinuousSystem` in `Systems.Continuous`, which
explains the design: why the two time domains are separate objects, how the special cases
(time invariance drops `k`, autonomy drops `u`) are constructors with matching predicates, and
that "autonomous" means *without input*.  The API here carries the same names.

## Trajectories

`IsTrajectoryOn s u x I` is the recursion `x(k+1) = F(k, x(k), u(k))` for every `k ∈ I`.
Membership constrains the step *out of* `k`, so `I = Set.Ici k₀` is the forward recursion from
`k₀`, and the horizon `[k₀, k₁]` corresponds to `I = Set.Ico k₀ k₁`.  Unlike continuous time
there is no derivative, so neither the choice of `I` nor regularity of the input raises any
subtlety, and nothing beyond the bare types is needed.
-/

@[expose] public section

/-- A discrete-time system: the data `(F, h)` of

    x(k+1) = F(k, x(k), u(k)),    y(k) = h(k, x(k), u(k))

with states in `E`, inputs in `U` and outputs in `Y`.  The structure is only the data. -/
@[ext, blueprint "def:discreteSystem"
  (title := "Discrete-time system")
  (statement := /-- A \emph{discrete-time system} with state space $E$, input space $U$ and output
    space $Y$ is the data of two maps
    \[
      F : \mathbb{N} \times E \times U \to E, \qquad h : \mathbb{N} \times E \times U \to Y,
    \]
    to be read as $x^{+} = F(k, x, u)$, $y = h(k, x, u)$.  The same data as
    \cref{def:continuousSystem} with time in $\mathbb{N}$; what differs is the reading, a shift
    rather than a derivative. -/)]
structure DiscreteSystem (E U Y : Type*) where
  /-- State equation: `x⁺ = F(k, x, u)`. -/
  F : ℕ → E → U → E
  /-- Output equation: `y = h(k, x, u)`. -/
  h : ℕ → E → U → Y

namespace DiscreteSystem

variable {E U Y : Type*}

/-- The time-invariant system `x⁺ = f(x, u)`, `y = g(x, u)`. -/
@[blueprint "def:discreteSystem-timeInvariant"
  (title := "Time-invariant discrete-time system")
  (statement := /-- The discrete-time system $x^{+} = f(x, u)$, $y = g(x, u)$, whose equations do
    not depend on time. -/)]
def timeInvariant (f : E → U → E) (g : E → U → Y) : DiscreteSystem E U Y where
  F := fun _ => f
  h := fun _ => g

@[simp] lemma timeInvariant_F (f : E → U → E) (g : E → U → Y) (k : ℕ) :
    (timeInvariant f g).F k = f := rfl

@[simp] lemma timeInvariant_h (f : E → U → E) (g : E → U → Y) (k : ℕ) :
    (timeInvariant f g).h k = g := rfl

/-- The system is *time-invariant*: its equations take the same form at every time. -/
@[blueprint "def:discreteSystem-isTimeInvariant"
  (title := "Time invariance, discrete-time system")
  (statement := /-- A discrete-time system is \emph{time-invariant} when $F(k, \cdot, \cdot)$ and
    $h(k, \cdot, \cdot)$ are the same for every $k$. -/)]
def IsTimeInvariant (s : DiscreteSystem E U Y) : Prop :=
  ∀ k k' : ℕ, s.F k = s.F k' ∧ s.h k = s.h k'

/-- A system built by `timeInvariant` is time-invariant. -/
@[simp, blueprint "lem:discreteSystem-isTimeInvariant-timeInvariant"
  (title := "Time-invariant discrete-time systems are time-invariant")
  (latexEnv := "lemma")
  (statement := /-- The system of \cref{def:discreteSystem-timeInvariant} is time-invariant
    (\cref{def:discreteSystem-isTimeInvariant}). -/)]
theorem isTimeInvariant_timeInvariant (f : E → U → E) (g : E → U → Y) :
    (timeInvariant f g).IsTimeInvariant :=
  fun _ _ => ⟨rfl, rfl⟩

/-- A time-invariant system is built by `timeInvariant`. -/
@[blueprint "lem:discreteSystem-isTimeInvariant-exists-eq"
  (title := "Time-invariant discrete-time systems come from time-free data")
  (latexEnv := "lemma")
  (statement := /-- A time-invariant discrete-time system
    (\cref{def:discreteSystem-isTimeInvariant}) is $\operatorname{timeInvariant} f\,g$ for some $f$
    and $g$.  The converse of \cref{lem:discreteSystem-isTimeInvariant-timeInvariant}. -/)
  (proof := /-- Read $f$ and $g$ off at $k = 0$; time invariance says every other time agrees with
    it. -/)]
theorem IsTimeInvariant.exists_eq {s : DiscreteSystem E U Y} (hs : s.IsTimeInvariant) :
    ∃ (f : E → U → E) (g : E → U → Y), s = timeInvariant f g :=
  ⟨s.F 0, s.h 0,
    DiscreteSystem.ext (funext fun k => (hs k 0).1) (funext fun k => (hs k 0).2)⟩

/-- The autonomous (input-free) system `x⁺ = f(k, x)`, `y = g(k, x)`, with input space `Unit`. -/
@[blueprint "def:discreteSystem-autonomous"
  (title := "Autonomous discrete-time system")
  (statement := /-- The discrete-time system $x^{+} = f(k, x)$, $y = g(k, x)$, which has no input:
    its input space is the one-point type. -/)]
def autonomous (f : ℕ → E → E) (g : ℕ → E → Y) : DiscreteSystem E Unit Y where
  F := fun k x _ => f k x
  h := fun k x _ => g k x

@[simp] lemma autonomous_F (f : ℕ → E → E) (g : ℕ → E → Y) (k : ℕ) (x : E) (u : Unit) :
    (autonomous f g).F k x u = f k x := rfl

@[simp] lemma autonomous_h (f : ℕ → E → E) (g : ℕ → E → Y) (k : ℕ) (x : E) (u : Unit) :
    (autonomous f g).h k x u = g k x := rfl

/-- The system is *autonomous*: its equations do not depend on the input. -/
@[blueprint "def:discreteSystem-isAutonomous"
  (title := "Autonomy, discrete-time system")
  (statement := /-- A discrete-time system is \emph{autonomous} when $F(k, x, u)$ and $h(k, x, u)$
    do not depend on $u$. -/)]
def IsAutonomous (s : DiscreteSystem E U Y) : Prop :=
  ∀ (k : ℕ) (x : E) (u u' : U), s.F k x u = s.F k x u' ∧ s.h k x u = s.h k x u'

/-- A system built by `autonomous` is autonomous. -/
@[simp, blueprint "lem:discreteSystem-isAutonomous-autonomous"
  (title := "Autonomous discrete-time systems are autonomous")
  (latexEnv := "lemma")
  (statement := /-- The system of \cref{def:discreteSystem-autonomous} is autonomous
    (\cref{def:discreteSystem-isAutonomous}). -/)]
theorem isAutonomous_autonomous (f : ℕ → E → E) (g : ℕ → E → Y) :
    (autonomous f g).IsAutonomous :=
  fun _ _ _ _ => ⟨rfl, rfl⟩

/-- An autonomous system is input-free data in disguise: its equations are those of some `f` and
`g` that do not take an input.  It equals `autonomous f g` only up to the input space, which is
`U` rather than `Unit`. -/
@[blueprint "lem:discreteSystem-isAutonomous-exists"
  (title := "Autonomous discrete-time systems come from input-free data")
  (latexEnv := "lemma")
  (statement := /-- If a discrete-time system is autonomous
    (\cref{def:discreteSystem-isAutonomous}) and its input space is nonempty, there are $f$ and
    $g$ with $F(k, x, u) = f(k, x)$ and $h(k, x, u) = g(k, x)$ for every input $u$. -/)
  (proof := /-- Fix any input $u_0$ and read $f$ and $g$ off at it. -/)]
theorem IsAutonomous.exists_eq [Nonempty U] {s : DiscreteSystem E U Y} (hs : s.IsAutonomous) :
    ∃ (f : ℕ → E → E) (g : ℕ → E → Y), ∀ k x u, s.F k x u = f k x ∧ s.h k x u = g k x := by
  obtain ⟨u₀⟩ := ‹Nonempty U›
  exact ⟨fun k x => s.F k x u₀, fun k x => s.h k x u₀, fun k x u => hs k x u u₀⟩

/-! ### Semantics -/

/-- The right-hand side of the state equation under the input sequence `u`,
`(k, x) ↦ F(k, x, u(k))`: the next-state map at each time. -/
@[blueprint "def:discreteSystem-vectorField"
  (title := "State equation of a discrete-time system")
  (statement := /-- Under an input sequence $u : \mathbb{N} \to U$, the right-hand side of the
    state equation is the time-dependent next-state map $(k, x) \mapsto F(k, x, u(k))$.  The same
    expression as \cref{def:continuousSystem-vectorField}; what differs is what a trajectory does
    with it, a shift rather than a derivative. -/)]
def vectorField (s : DiscreteSystem E U Y) (u : ℕ → U) : ℕ → E → E :=
  fun k x => s.F k x (u k)

/-- The output equation under the input sequence `u`, `(k, x) ↦ h(k, x, u(k))`. -/
@[blueprint "def:discreteSystem-outputMap"
  (title := "Output equation of a discrete-time system")
  (statement := /-- Under an input sequence $u$, the output equation is
    $(k, x) \mapsto h(k, x, u(k))$. -/)]
def outputMap (s : DiscreteSystem E U Y) (u : ℕ → U) : ℕ → E → Y :=
  fun k x => s.h k x (u k)

@[simp] lemma vectorField_apply (s : DiscreteSystem E U Y) (u : ℕ → U) (k : ℕ) (x : E) :
    s.vectorField u k x = s.F k x (u k) := rfl

@[simp] lemma outputMap_apply (s : DiscreteSystem E U Y) (u : ℕ → U) (k : ℕ) (x : E) :
    s.outputMap u k x = s.h k x (u k) := rfl

/-- `x` is a trajectory of `s` under the input `u` on the set `I`:
`x(k+1) = F(k, x(k), u(k))` for every `k ∈ I`.

Membership constrains the step *out of* `k`, so `I = Set.Ici k₀` is the forward recursion from
`k₀`, and a trajectory over the horizon `[k₀, k₁]` is one on `Set.Ico k₀ k₁`. -/
@[blueprint "def:discreteSystem-isTrajectoryOn"
  (title := "Trajectory of a discrete-time system")
  (statement := /-- A sequence $x : \mathbb{N} \to E$ is a \emph{trajectory} of $s$ under the
    input $u$ on a set $I \subseteq \mathbb{N}$ when
    \[
      x(k+1) = F(k, x(k), u(k)), \qquad \forall\, k \in I.
    \]
    Membership constrains the step \emph{out of} $k$, so $I = [k_0, \infty)$ is the forward
    recursion from $k_0$, and the horizon $[k_0, k_1]$ corresponds to $I = [k_0, k_1)$. -/)]
def IsTrajectoryOn (s : DiscreteSystem E U Y) (u : ℕ → U) (x : ℕ → E) (I : Set ℕ) : Prop :=
  ∀ k ∈ I, x (k + 1) = s.vectorField u k (x k)

/-- `x` is a trajectory of `s` under the input `u` at every time. -/
@[blueprint "def:discreteSystem-isTrajectory"
  (title := "Trajectory for all time of a discrete-time system")
  (statement := /-- A trajectory (\cref{def:discreteSystem-isTrajectoryOn}) satisfying the
    recursion at every $k \in \mathbb{N}$. -/)]
def IsTrajectory (s : DiscreteSystem E U Y) (u : ℕ → U) (x : ℕ → E) : Prop :=
  ∀ k : ℕ, x (k + 1) = s.vectorField u k (x k)

@[blueprint "lem:discreteSystem-isTrajectoryOn-univ"
  (title := "Trajectories of a discrete-time system on the whole domain")
  (latexEnv := "lemma")
  (statement := /-- \cref{def:discreteSystem-isTrajectoryOn} at $I = \mathbb{N}$ is
    \cref{def:discreteSystem-isTrajectory}. -/)]
lemma isTrajectoryOn_univ {s : DiscreteSystem E U Y} {u : ℕ → U} {x : ℕ → E} :
    s.IsTrajectoryOn u x Set.univ ↔ s.IsTrajectory u x :=
  ⟨fun h k => h k (Set.mem_univ k), fun h k _ => h k⟩

@[blueprint "lem:discreteSystem-isTrajectory-isTrajectoryOn"
  (title := "Restriction of a trajectory of a discrete-time system")
  (latexEnv := "lemma")
  (statement := /-- A trajectory at every time is a trajectory on every set. -/)]
lemma IsTrajectory.isTrajectoryOn {s : DiscreteSystem E U Y} {u : ℕ → U} {x : ℕ → E}
    (h : s.IsTrajectory u x) (I : Set ℕ) : s.IsTrajectoryOn u x I :=
  fun k _ => h k

/-! ### Existence and uniqueness

Unlike continuous time, solutions need no hypothesis to exist or to be unique: the recursion
defines the trajectory from any initial time and state, for all later times.  In particular no
discrete-time solution escapes in finite time, so the forward-completeness conditions of
continuous-time stability have no counterpart here. -/

/-- The trajectory from the state `x₀` at time `k₀`, by recursion: `x₀` up to `k₀`, then
`x(k+1) = F(k, x(k), u(k))`.

For `k ≥ k₀`, `x₀ ↦ s.trajectoryFrom u k₀ x₀ k` is the *transition map* `ψ_{k₀,k}`, the
composition `F(k - 1, ·, u(k - 1)) ∘ ⋯ ∘ F(k₀, ·, u(k₀))`, with `ψ_{k₀,k₀}` the identity. -/
@[blueprint "def:discreteSystem-trajectoryFrom"
  (title := "Trajectory from an initial state; transition map")
  (statement := /-- The \emph{trajectory from} the state $x_0$ at time $k_0$ under the input $u$
    is the sequence equal to $x_0$ up to time $k_0$ and then defined by the recursion
    $x(k+1) = F(k, x(k), u(k))$ (\cref{def:discreteSystem-vectorField}).  For $k \ge k_0$, its
    value at $k$ as a function of $x_0$ is the \emph{transition map}
    \[ \psi_{k_0,k} = F(k - 1, \cdot, u(k - 1)) \circ \cdots \circ F(k_0, \cdot, u(k_0)),
      \qquad \psi_{k_0,k_0} = \mathrm{id}. \] -/)]
def trajectoryFrom (s : DiscreteSystem E U Y) (u : ℕ → U) (k₀ : ℕ) (x₀ : E) : ℕ → E :=
  fun k => Nat.rec (motive := fun _ => E) x₀
    (fun n xn => s.vectorField u (k₀ + n) xn) (k - k₀)

/-- The trajectory from `x₀` at time `k₀` takes the value `x₀` at `k₀`: `ψ_{k₀,k₀}` is the
identity. -/
@[simp, blueprint "lem:discreteSystem-trajectoryFrom-self"
  (title := "The transition map over zero steps is the identity")
  (latexEnv := "lemma")
  (statement := /-- The trajectory from $x_0$ at time $k_0$
    (\cref{def:discreteSystem-trajectoryFrom}) takes the value $x_0$ at $k_0$; that is,
    $\psi_{k_0,k_0} = \mathrm{id}$. -/)
  (proof := /-- The recursion runs for $k_0 - k_0 = 0$ steps. -/)]
lemma trajectoryFrom_self (s : DiscreteSystem E U Y) (u : ℕ → U) (k₀ : ℕ) (x₀ : E) :
    s.trajectoryFrom u k₀ x₀ k₀ = x₀ := by
  simp [trajectoryFrom]

/-- The trajectory from `x₀` at time `k₀` is a trajectory on `[k₀, ∞)`. -/
@[blueprint "lem:discreteSystem-isTrajectoryOn-trajectoryFrom"
  (title := "The trajectory from an initial state is a trajectory")
  (latexEnv := "lemma")
  (statement := /-- The trajectory from $x_0$ at time $k_0$
    (\cref{def:discreteSystem-trajectoryFrom}) is a trajectory
    (\cref{def:discreteSystem-isTrajectoryOn}) on $[k_0, \infty)$. -/)
  (proof := /-- For $k \ge k_0$, the recursion runs for $k + 1 - k_0 = (k - k_0) + 1$ steps, the
    last of which applies $F(k, \cdot, u(k))$. -/)]
lemma isTrajectoryOn_trajectoryFrom (s : DiscreteSystem E U Y) (u : ℕ → U) (k₀ : ℕ) (x₀ : E) :
    s.IsTrajectoryOn u (s.trajectoryFrom u k₀ x₀) (Set.Ici k₀) := by
  intro k hk
  rw [Set.mem_Ici] at hk
  simp only [trajectoryFrom, show k + 1 - k₀ = (k - k₀) + 1 by omega, vectorField_apply,
    Nat.add_sub_cancel' hk]

/-- Every initial time and state starts a trajectory on `[k₀, ∞)`. -/
@[blueprint "lem:discreteSystem-exists-isTrajectoryOn"
  (title := "Trajectories of a discrete-time system exist")
  (latexEnv := "lemma")
  (statement := /-- For every input $u$, initial time $k_0$ and state $x_0$ there is a trajectory
    (\cref{def:discreteSystem-isTrajectoryOn}) on $[k_0, \infty)$ with $x(k_0) = x_0$. -/)
  (proof := /-- The trajectory from $x_0$ at time $k_0$
    (\cref{lem:discreteSystem-isTrajectoryOn-trajectoryFrom},
    \cref{lem:discreteSystem-trajectoryFrom-self}). -/)]
lemma exists_isTrajectoryOn (s : DiscreteSystem E U Y) (u : ℕ → U) (k₀ : ℕ) (x₀ : E) :
    ∃ x : ℕ → E, s.IsTrajectoryOn u x (Set.Ici k₀) ∧ x k₀ = x₀ :=
  ⟨s.trajectoryFrom u k₀ x₀, s.isTrajectoryOn_trajectoryFrom u k₀ x₀, s.trajectoryFrom_self u k₀ x₀⟩

/-- Two trajectories on `[k₀, ∞)` that agree at `k₀` agree from then on. -/
@[blueprint "lem:discreteSystem-isTrajectoryOn-eq"
  (title := "Trajectories of a discrete-time system are unique")
  (latexEnv := "lemma")
  (statement := /-- Two trajectories (\cref{def:discreteSystem-isTrajectoryOn}) on
    $[k_0, \infty)$ under the same input with $x(k_0) = y(k_0)$ satisfy $x(k) = y(k)$ for every
    $k \ge k_0$. -/)
  (proof := /-- Induction on $k$. -/)]
lemma IsTrajectoryOn.eq {s : DiscreteSystem E U Y} {u : ℕ → U} {x y : ℕ → E} {k₀ : ℕ}
    (hx : s.IsTrajectoryOn u x (Set.Ici k₀)) (hy : s.IsTrajectoryOn u y (Set.Ici k₀))
    (h₀ : x k₀ = y k₀) {k : ℕ} (hk : k₀ ≤ k) : x k = y k := by
  induction k, hk using Nat.le_induction with
  | base => exact h₀
  | succ k hk ih => rw [hx k hk, hy k hk, ih]

/-- A trajectory on `[k₀, ∞)` is the trajectory from its value at `k₀`:
`x(k) = ψ_{k₀,k}(x(k₀))` for `k ≥ k₀`. -/
@[blueprint "lem:discreteSystem-isTrajectoryOn-eq-trajectoryFrom"
  (title := "Trajectories of a discrete-time system are given by the transition map")
  (latexEnv := "lemma")
  (statement := /-- Every trajectory (\cref{def:discreteSystem-isTrajectoryOn}) on
    $[k_0, \infty)$ satisfies $x(k) = \psi_{k_0,k}(x(k_0))$ for every $k \ge k_0$, where
    $\psi_{k_0,k}$ is the transition map (\cref{def:discreteSystem-trajectoryFrom}). -/)
  (proof := /-- Both sides are trajectories on $[k_0, \infty)$
    (\cref{lem:discreteSystem-isTrajectoryOn-trajectoryFrom}) with the value $x(k_0)$ at $k_0$
    (\cref{lem:discreteSystem-trajectoryFrom-self}); they agree by
    \cref{lem:discreteSystem-isTrajectoryOn-eq}. -/)]
lemma IsTrajectoryOn.eq_trajectoryFrom {s : DiscreteSystem E U Y} {u : ℕ → U} {x : ℕ → E}
    {k₀ : ℕ}
    (hx : s.IsTrajectoryOn u x (Set.Ici k₀))
    {k : ℕ}
    (hk : k₀ ≤ k) :
    x k = s.trajectoryFrom u k₀ (x k₀) k := by
  exact hx.eq (s.isTrajectoryOn_trajectoryFrom u k₀ (x k₀))
    (s.trajectoryFrom_self u k₀ (x k₀)).symm hk

/-- **The composition property of the transition map**: `ψ_{k₁,k₂} ∘ ψ_{k₀,k₁} = ψ_{k₀,k₂}` for
`k₀ ≤ k₁ ≤ k₂`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 5.3. -/
@[blueprint "ctds:eq:discrete-transition-map:composition"
  (title := "Composition property of the transition map")
  (latexEnv := "lemma")
  (statement := /-- For $k_0 \le k_1 \le k_2$ and every state $x_0$, the transition map
    (\cref{def:discreteSystem-trajectoryFrom}) satisfies
    \[ \psi_{k_1,k_2}\bigl(\psi_{k_0,k_1}(x_0)\bigr) = \psi_{k_0,k_2}(x_0). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~5.3. -/)
  (proof := /-- The trajectory from $x_0$ at time $k_0$, restricted to $[k_1, \infty)$, is a
    trajectory there (\cref{lem:discreteSystem-isTrajectoryOn-trajectoryFrom}) with the value
    $\psi_{k_0,k_1}(x_0)$ at $k_1$; by \cref{lem:discreteSystem-isTrajectoryOn-eq-trajectoryFrom}
    it equals the trajectory from that value at time $k_1$ at every $k_2 \ge k_1$. -/)]
lemma trajectoryFrom_trajectoryFrom (s : DiscreteSystem E U Y) (u : ℕ → U) (x₀ : E)
    {k₀ k₁ k₂ : ℕ}
    (h₀₁ : k₀ ≤ k₁)
    (h₁₂ : k₁ ≤ k₂) :
    s.trajectoryFrom u k₁ (s.trajectoryFrom u k₀ x₀ k₁) k₂ = s.trajectoryFrom u k₀ x₀ k₂ := by
  exact (IsTrajectoryOn.eq_trajectoryFrom (fun k hk => s.isTrajectoryOn_trajectoryFrom u k₀ x₀ k
    (le_trans h₀₁ hk)) h₁₂).symm

/-- If every next-state map sends `C` into itself, so does every transition map. -/
@[blueprint "lem:discreteSystem-mapsTo-trajectoryFrom"
  (title := "Transition maps of a forward invariant set")
  (latexEnv := "lemma")
  (statement := /-- If $F(k, C, u(k)) \subseteq C$ for every $k \in \mathbb{N}$, then the
    trajectory from $x_0$ at time $k_0$ (\cref{def:discreteSystem-trajectoryFrom}) takes its
    values in $C$ whenever $x_0 \in C$: every transition map sends $C$ into $C$. -/)
  (proof := /-- Induction on the number of steps of the recursion. -/)]
lemma mapsTo_trajectoryFrom {s : DiscreteSystem E U Y} {u : ℕ → U} {C : Set E}
    (hC : ∀ k, Set.MapsTo (s.vectorField u k) C C)
    (k₀ k : ℕ) :
    Set.MapsTo (fun x₀ => s.trajectoryFrom u k₀ x₀ k) C C := by
  intro x₀ hx₀
  simp only [trajectoryFrom]
  induction k - k₀ with
  | zero => exact hx₀
  | succ n ih => exact hC _ ih

/-- **Trajectories stay in a set that the next-state maps preserve**: if every next-state map
from time `k₀` on sends `C` into `C`, a trajectory on `[k₀, ∞)` that starts in `C` stays in `C`. -/
@[blueprint "lem:discreteSystem-isTrajectoryOn-mapsTo-of-mapsTo-vectorField"
  (title := "Trajectories stay in a set that the next-state maps preserve")
  (latexEnv := "lemma")
  (statement := /-- If $F(k, C, u(k)) \subseteq C$ for every $k \ge k_0$, every trajectory $x$ on
    $[k_0, \infty)$ (\cref{def:discreteSystem-isTrajectoryOn}) with $x(k_0) \in C$ satisfies
    $x(k) \in C$ for every $k \ge k_0$. -/)
  (proof := /-- Induction on $k$: $x(k + 1) = F(k, x(k), u(k)) \in C$ when $x(k) \in C$. -/)]
lemma IsTrajectoryOn.mapsTo_of_mapsTo_vectorField {s : DiscreteSystem E U Y} {u : ℕ → U}
    {C : Set E} {x : ℕ → E} {k₀ : ℕ}
    (hx : s.IsTrajectoryOn u x (Set.Ici k₀))
    (hC : ∀ k ≥ k₀, Set.MapsTo (s.vectorField u k) C C)
    (hx₀ : x k₀ ∈ C) :
    Set.MapsTo x (Set.Ici k₀) C := fun k (hk : k₀ ≤ k) => by
  induction k, hk using Nat.le_induction with
  | base => exact hx₀
  | succ k hk ih => exact (hx k hk).symm ▸ hC k hk ih

/-- A time-invariant system: if `F(k, x, u(k)) = f(x)` for all `k` and `x`, the next-state map
at every time is `f`. -/
@[blueprint "lem:discreteSystem-vectorField-eq-of-timeInvariant"
  (title := "The next-state map of a time-invariant system")
  (latexEnv := "lemma")
  (statement := /-- If $F(k, x, u(k)) = f(x)$ for all $k$ and $x$, then the next-state map
    $F(k, \cdot, u(k))$ (\cref{def:discreteSystem-vectorField}) is $f$ at every time $k$. -/)
  (proof := /-- Function extensionality. -/)]
lemma vectorField_eq_of_timeInvariant {s : DiscreteSystem E U Y} {u : ℕ → U} {f : E → E}
    (hF : ∀ k x, s.F k x (u k) = f x)
    (k : ℕ) :
    s.vectorField u k = f :=
  funext (hF k)

/-- A trajectory of a time-invariant system is the sequence of iterates of its map. -/
@[blueprint "lem:discreteSystem-isTrajectoryOn-eq-iterate"
  (title := "Trajectories of a time-invariant discrete-time system are iterates")
  (latexEnv := "lemma")
  (statement := /-- If $F(k, x, u(k)) = f(x)$ for all $k$ and $x$, every trajectory
    (\cref{def:discreteSystem-isTrajectoryOn}) on $[k_0, \infty)$ satisfies
    $x(k_0 + n) = f^{n}(x(k_0))$ for every $n \in \mathbb{N}$. -/)
  (proof := /-- Induction on $n$. -/)]
lemma IsTrajectoryOn.eq_iterate {s : DiscreteSystem E U Y} {u : ℕ → U} {f : E → E}
    (hF : ∀ k x, s.vectorField u k x = f x) {x : ℕ → E} {k₀ : ℕ}
    (hx : s.IsTrajectoryOn u x (Set.Ici k₀)) (n : ℕ) : x (k₀ + n) = f^[n] (x k₀) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, hx _ (Nat.le_add_right k₀ n), hF, ih, Function.iterate_succ_apply']

/-- The iterates of the map of a time-invariant system, started at time `k₀`, are a trajectory. -/
lemma isTrajectoryOn_iterate {s : DiscreteSystem E U Y} {u : ℕ → U} {f : E → E}
    (hF : ∀ k x, s.vectorField u k x = f x) (k₀ : ℕ) (x₀ : E) :
    s.IsTrajectoryOn u (fun k => f^[k - k₀] x₀) (Set.Ici k₀) := fun k hk => by
  have hk' : k + 1 - k₀ = (k - k₀) + 1 := by rw [Set.mem_Ici] at hk; omega
  simp only [hk', hF, Function.iterate_succ_apply']

/-! ### The unforced system -/

section ZeroInput

variable [Zero U]

/-- The *unforced* system: the input held at `0`, as an autonomous system `x⁺ = F(k, x, 0)`,
`y = h(k, x, 0)`.  Stability of a system with input is stability of this system. -/
@[blueprint "def:discreteSystem-zeroInput"
  (title := "The unforced discrete-time system")
  (statement := /-- The autonomous system (\cref{def:discreteSystem-autonomous})
    $x^{+} = F(k, x, 0)$, $y = h(k, x, 0)$ obtained by holding the input at $0$.  Stability of a
    system with input means stability of this system. -/)]
def zeroInput (s : DiscreteSystem E U Y) : DiscreteSystem E Unit Y :=
  autonomous (fun k x => s.F k x 0) (fun k x => s.h k x 0)

@[simp] lemma zeroInput_F (s : DiscreteSystem E U Y) (k : ℕ) (x : E) (v : Unit) :
    s.zeroInput.F k x v = s.F k x 0 := rfl

/-- The output equation of the unforced system is `h(k, x, 0)`. -/
@[simp] lemma zeroInput_h (s : DiscreteSystem E U Y) (k : ℕ) (x : E) (v : Unit) :
    s.zeroInput.h k x v = s.h k x 0 := rfl

/-- The trajectories of the unforced system are those of the system under the zero input. -/
@[blueprint "lem:discreteSystem-zeroInput-isTrajectoryOn-iff"
  (title := "Trajectories of the unforced discrete-time system")
  (latexEnv := "lemma")
  (statement := /-- A sequence is a trajectory of the unforced system
    (\cref{def:discreteSystem-zeroInput}) on $I$ exactly when it is a trajectory of $s$ under the
    zero input on $I$. -/)]
lemma zeroInput_isTrajectoryOn_iff (s : DiscreteSystem E U Y) {x : ℕ → E} {I : Set ℕ} :
    s.zeroInput.IsTrajectoryOn (fun _ => ()) x I ↔ s.IsTrajectoryOn (fun _ => 0) x I :=
  Iff.rfl

end ZeroInput

end DiscreteSystem
