/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import ControlLib.Analysis.SetValued
public import ControlLib.Analysis.Filippov
public import ControlLib.Analysis.Nonsmooth.Regular
public import ControlLib.Analysis.Nonsmooth.SetValuedLieDerivative
public import ControlLib.Systems.Continuous
public import Architect

/-!
# `Systems.DifferentialInclusion` — time-invariant differential inclusions

A differential inclusion `ẋ ∈ F(x)` on a normed space `E` has a set-valued right-hand side
`F : E → Set E`.  It models discontinuous differential equations, whose solutions are those of an
associated inclusion, and uncertain or nondeterministic dynamics, where `F(x)` collects the
admissible velocities at `x`.  Solutions need not exist and need not be unique; properties that
hold for at least one solution starting at each point are *weak*, and those that hold for all
solutions are *strong*.

## Main declarations

* `DifferentialInclusion E` — the inclusion `ẋ ∈ F(x)`; `ofVectorField X` is the differential
  equation `ẋ = X(x)`, as the inclusion `ẋ ∈ {X(x)}`.
* `DifferentialInclusion.filippov X` — the Filippov inclusion `ẋ ∈ 𝓕[X](x)` of a possibly
  discontinuous vector field, whose solutions are the Filippov solutions of `ẋ = X(x)`.  For
  continuous `X` it is `ofVectorField X` (`filippov_eq_ofVectorField_of_continuous`).
* `DifferentialInclusion.IsSolutionOn` — a Carathéodory solution on a set of times: an integral of
  a velocity that lies in `F(x(t))` at almost every time.
  `isSolutionOn_iff_ae_hasDerivAt` relates it to the classical formulation, an absolutely
  continuous curve with derivative in `F(x(t))` at almost every time, and
  `isSolutionOn_ofVectorField_iff_isTrajectoryOn` to the trajectories of `Systems.Continuous`.
* `IsSolutionOn.mono`, `.comp_add`, `.of_forall_subset`, `.continuousOn`, `.lipschitzOnWith`, and
  `isSolutionOn_const` at an equilibrium — basic properties of solutions.
* `IsWeaklyInvariant`, `IsStronglyInvariant` — invariance of a set for some, respectively every,
  solution, and `largestWeaklyInvariantSubset`, the union of the weakly invariant subsets of a set.
* `IsSolutionOn.ae_differentiableAt_comp`, `IsSolutionOn.ae_deriv_comp_mem_setValuedLieDerivative`
  and `IsSolutionOn.antitoneOn_comp` — a locally Lipschitz regular function along a solution:
  its derivative lies in the set-valued Lie derivative almost everywhere, so it is nonincreasing
  when that Lie derivative is nonpositive.

## Conventions

* Solutions are defined on arbitrary sets of times, as the trajectories of `Systems.Continuous`
  are.  Weak invariance asks for a solution on `[0, ∞)`; strong invariance quantifies over
  solutions on segments `[0, T]`, so that a solution leaving the set in finite time is never
  excluded.
* The inclusion is time-invariant: `F` does not depend on time, so solutions can be shifted in
  time (`IsSolutionOn.comp_add`) and invariance is stated from time `0`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal Pointwise

/-- A **differential inclusion** `ẋ ∈ F(x)` on `E`: at each state `x`, the set `F(x)` collects
the admissible velocities.  The inclusion is time-invariant.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
equation (63). -/
@[ext, blueprint "def:differentialInclusion"
  (title := "Differential inclusion")
  (statement := /-- A \emph{differential inclusion} on a set $E$ is given by a map $F$ from $E$ to
    the subsets of $E$, and written
    \[ \dot x \in F(x). \]
    At each state $x$, the set $F(x)$ collects the admissible velocities.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), equation (63). -/)]
structure DifferentialInclusion (E : Type*) where
  /-- The set-valued right-hand side: the inclusion is `ẋ ∈ F(x)`. -/
  F : E → Set E

namespace DifferentialInclusion

section Basic

variable {E : Type*}

/-- The differential equation `ẋ = X(x)` as the inclusion `ẋ ∈ {X(x)}`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
equation (10). -/
@[simps, blueprint "def:differentialInclusion-ofVectorField"
  (title := "A differential equation as a differential inclusion")
  (statement := /-- The differential equation $\dot x = X(x)$, for a map $X : E \to E$, is the
    differential inclusion (\cref{def:differentialInclusion}) $\dot x \in \{X(x)\}$.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), equation (10). -/)]
def ofVectorField (X : E → E) : DifferentialInclusion E where
  F y := {X y}

end Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A state `p` is an **equilibrium** of the inclusion when `0 ∈ F(p)`: the constant curve at `p`
is then a solution (`isSolutionOn_const`).

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
equilibria of differential inclusions. -/
@[blueprint "def:differentialInclusion-isEquilibrium"
  (title := "Equilibrium of a differential inclusion")
  (statement := /-- A state $p \in E$ is an \emph{equilibrium} of $\dot x \in F(x)$
    (\cref{def:differentialInclusion}) when $0 \in F(p)$.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), equilibria of differential inclusions. -/)]
def IsEquilibrium (S : DifferentialInclusion E) (p : E) : Prop :=
  0 ∈ S.F p

/-! ## The Filippov inclusion of a vector field -/

section Filippov

variable [MeasureSpace E]

/-- The **Filippov inclusion** `ẋ ∈ 𝓕[X](x)` of a vector field `X : E → E`, whose right-hand side
is the Filippov set-valued map `filippovMap X`.  Its solutions (`IsSolutionOn`) are the Filippov
solutions of `ẋ = X(x)`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
equation (21). -/
@[simps, blueprint "def:differentialInclusion-filippov"
  (title := "Filippov inclusion of a vector field")
  (statement := /-- Let $E$ be a normed space with a measure.  The \emph{Filippov inclusion} of a
    map $X : E \to E$ is the differential inclusion (\cref{def:differentialInclusion})
    \[ \dot x \in \mathcal F[X](x), \]
    with $\mathcal F[X]$ the Filippov set-valued map (\cref{def:filippovMap}).  Its solutions
    (\cref{def:differentialInclusion-isSolutionOn}) are the \emph{Filippov solutions} of
    $\dot x = X(x)$.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), equation (21). -/)]
def filippov (X : E → E) : DifferentialInclusion E where
  F := filippovMap X

/-- For a continuous vector field, the Filippov inclusion is the differential equation itself, when
nonempty open sets have positive measure: Filippov solutions are Carathéodory solutions. -/
@[blueprint "lem:differentialInclusion-filippov-eq-ofVectorField-of-continuous"
  (title := "Filippov inclusion of a continuous vector field")
  (latexEnv := "lemma")
  (statement := /-- Let the measure on $E$ be positive on nonempty open sets.  If $X$ is
    continuous, the Filippov inclusion of $X$ (\cref{def:differentialInclusion-filippov}) is
    $\dot x \in \{X(x)\}$ (\cref{def:differentialInclusion-ofVectorField}). -/)
  (proof := /-- $\mathcal F[X](y) = \{X(y)\}$ at every $y$
    (\cref{lem:filippovMap-eq-singleton-of-continuousAt}). -/)]
lemma filippov_eq_ofVectorField_of_continuous [(volume : Measure E).IsOpenPosMeasure] {X : E → E}
    (hX : Continuous X) : filippov X = ofVectorField X :=
  DifferentialInclusion.ext <| funext fun _ =>
    filippovMap_eq_singleton_of_continuousAt hX.continuousAt

end Filippov

/-! ## Solutions -/

/-- `x` is a **solution** of `ẋ ∈ F(x)` on a set `I` of times, in the sense of Carathéodory, when
there is a velocity `v` with `v t ∈ F(x t)` at almost every `t ∈ I` and, on every segment
`[a, b] ⊆ I`, `v` is integrable and `x b - x a = ∫ t in a..b, v t`.  The curve `x` need not be
differentiable; `isSolutionOn_iff_ae_hasDerivAt` gives the equivalent formulation with an
absolutely continuous `x`.

`E` is complete, as for `ContinuousSystem.IsTrajectoryOn`: without completeness the Bochner
integral is `0` by convention.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Carathéodory solutions of differential inclusions. -/
@[blueprint "def:differentialInclusion-isSolutionOn"
  (title := "Solution of a differential inclusion")
  (statement := /-- Let $E$ be a Banach space.  A map $x : \mathbb{R} \to E$ is a \emph{solution}
    of $\dot x \in F(x)$ (\cref{def:differentialInclusion}) on a set $I \subseteq \mathbb{R}$
    when there is a map $v : \mathbb{R} \to E$ with $v(t) \in F(x(t))$ for almost every
    $t \in I$ such that, for every segment $[a, b] \subseteq I$, $v$ is integrable on $[a, b]$
    and
    \[ x(b) - x(a) = \int_a^b v(t)\,\mathrm{d}t . \]
    This is the Carath\'eodory notion of solution: $x$ need not be differentiable.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Carath\'eodory solutions of differential inclusions. -/),
  -- `CompleteSpace E` is unused in the body on purpose: see the docstring
  nolint unusedArguments]
def IsSolutionOn [CompleteSpace E] (S : DifferentialInclusion E) (x : ℝ → E) (I : Set ℝ) :
    Prop :=
  ∃ v : ℝ → E, (∀ᵐ t, t ∈ I → v t ∈ S.F (x t)) ∧
    ∀ a b, a ≤ b → Icc a b ⊆ I →
      IntervalIntegrable v volume a b ∧ x b - x a = ∫ t in a..b, v t

variable [CompleteSpace E] {S T : DifferentialInclusion E} {x : ℝ → E} {I J : Set ℝ}

/-- At an equilibrium `p` the constant curve is a solution on every set of times. -/
@[blueprint "lem:differentialInclusion-isSolutionOn-const"
  (title := "Constant solutions at an equilibrium")
  (latexEnv := "lemma")
  (statement := /-- If $p$ is an equilibrium (\cref{def:differentialInclusion-isEquilibrium}),
    the constant curve $t \mapsto p$ is a solution
    (\cref{def:differentialInclusion-isSolutionOn}) on every set of times. -/)
  (proof := /-- Take the velocity $v = 0$. -/)]
lemma isSolutionOn_const {p : E} (hp : S.IsEquilibrium p) (I : Set ℝ) :
    S.IsSolutionOn (fun _ => p) I :=
  ⟨0, ae_of_all _ fun _ _ => hp, fun _ _ _ _ => ⟨intervalIntegrable_const, by simp⟩⟩

/-- A solution on `I` is one on every subset of `I`. -/
@[blueprint "lem:differentialInclusion-isSolutionOn-mono"
  (title := "Restriction of a solution")
  (latexEnv := "lemma")
  (statement := /-- A solution on $I$ (\cref{def:differentialInclusion-isSolutionOn}) is a
    solution on every subset of $I$. -/)]
lemma IsSolutionOn.mono (h : S.IsSolutionOn x I) (hJI : J ⊆ I) : S.IsSolutionOn x J := by
  obtain ⟨v, hvF, hv⟩ := h
  exact ⟨v, hvF.mono fun t ht htJ => ht (hJI htJ), fun a b hab hJ => hv a b hab (hJ.trans hJI)⟩

/-- **Time invariance.** Shifting a solution in time gives a solution on the shifted set. -/
@[blueprint "lem:differentialInclusion-isSolutionOn-comp-add"
  (title := "Time shift of a solution")
  (latexEnv := "lemma")
  (statement := /-- If $x$ is a solution on $I$ (\cref{def:differentialInclusion-isSolutionOn})
    and $d \in \mathbb{R}$, then $t \mapsto x(t + d)$ is a solution on $I - d$. -/)
  (proof := /-- The velocity $t \mapsto v(t + d)$ works: translation preserves Lebesgue measure,
    and the substitution $t \mapsto t + d$ transforms the integral equation. -/)]
lemma IsSolutionOn.comp_add (h : S.IsSolutionOn x I) (d : ℝ) :
    S.IsSolutionOn (fun t => x (t + d)) (-d +ᵥ I) := by
  obtain ⟨v, hvF, hv⟩ := h
  have hmem : ∀ t, t ∈ -d +ᵥ I ↔ t + d ∈ I := fun t => by
    rw [mem_neg_vadd_set_iff, vadd_eq_add, add_comm]
  refine ⟨fun t => v (t + d), ?_, fun a b hab hJ => ?_⟩
  · filter_upwards [(measurePreserving_add_right volume d).quasiMeasurePreserving.ae hvF]
      with t ht htI using ht ((hmem t).1 htI)
  · obtain ⟨h_int, h_eq⟩ := hv (a + d) (b + d) (by linarith) fun τ hτ => by
      simpa using (hmem (τ - d)).1 (hJ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
    refine ⟨by simpa using h_int.comp_add_right d, ?_⟩
    rw [intervalIntegral.integral_comp_add_right v d]
    exact h_eq

/-- A solution of `ẋ ∈ F(x)` is a solution of `ẋ ∈ G(x)` whenever `F(x(t)) ⊆ G(x(t))` along it. -/
@[blueprint "lem:differentialInclusion-isSolutionOn-of-forall-subset"
  (title := "Solutions of a larger inclusion")
  (latexEnv := "lemma")
  (statement := /-- If $x$ is a solution of $\dot x \in F(x)$ on $I$
    (\cref{def:differentialInclusion-isSolutionOn}) and $F(x(t)) \subseteq G(x(t))$ for every
    $t \in I$, then $x$ is a solution of $\dot x \in G(x)$ on $I$. -/)]
lemma IsSolutionOn.of_forall_subset (h : S.IsSolutionOn x I)
    (hST : ∀ t ∈ I, S.F (x t) ⊆ T.F (x t)) : T.IsSolutionOn x I := by
  obtain ⟨v, hvF, hv⟩ := h
  exact ⟨v, hvF.mono fun t ht htI => hST t htI (ht htI), hv⟩

/-- A solution is continuous on an interval. -/
@[blueprint "lem:differentialInclusion-isSolutionOn-continuousOn"
  (title := "Solutions are continuous")
  (latexEnv := "lemma")
  (statement := /-- A solution (\cref{def:differentialInclusion-isSolutionOn}) on an interval $I$
    is continuous on $I$. -/)
  (proof := /-- The curve $x$ is a trajectory of $\dot x = v(t)$
    (\cref{def:continuousSystem-isTrajectoryOn}), and trajectories are continuous on intervals
    (\cref{lem:continuousSystem-isTrajectoryOn-continuousOn}). -/)]
lemma IsSolutionOn.continuousOn (h : S.IsSolutionOn x I) (hI : I.OrdConnected) :
    ContinuousOn x I := by
  obtain ⟨v, -, hv⟩ := h
  -- `x` is a trajectory of `ẋ = v(t)`
  exact (show (ContinuousSystem.autonomous (fun t _ => v t) fun _ _ => ()).IsTrajectoryOn
    (fun _ => ()) x I from hv).continuousOn hI

/-- **A solution with bounded velocities is Lipschitz**: if every velocity available along the
solution has norm at most `M`, the solution is `M`-Lipschitz on the interval. -/
@[blueprint "lem:differentialInclusion-isSolutionOn-lipschitzOnWith"
  (title := "Solutions with bounded velocities are Lipschitz")
  (latexEnv := "lemma")
  (statement := /-- Let $x$ be a solution on an interval $I$
    (\cref{def:differentialInclusion-isSolutionOn}) and $M \ge 0$ with $\|w\| \le M$ for every
    $t \in I$ and $w \in F(x(t))$.  Then $\|x(t) - x(s)\| \le M |t - s|$ for all $s, t \in I$. -/)
  (proof := /-- For $s \le t$ in $I$, $[s, t] \subseteq I$, so
    $x(t) - x(s) = \int_s^t v$ with $\|v\| \le M$ almost everywhere on $[s, t]$. -/)]
lemma IsSolutionOn.lipschitzOnWith (h : S.IsSolutionOn x I) (hI : I.OrdConnected) {M : ℝ≥0}
    (hM : ∀ t ∈ I, ∀ w ∈ S.F (x t), ‖w‖ ≤ M) : LipschitzOnWith M x I := by
  obtain ⟨v, hvF, hv⟩ := h
  refine LipschitzOnWith.of_dist_le_mul fun t ht s hs => ?_
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm t]
    exact this s hs t ht (le_of_not_ge hst)
  have hJ : Icc s t ⊆ I := hI.out hs ht
  rw [dist_eq_norm, (hv s t hst hJ).2, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hst)]
  have hbound : ∀ᵐ τ, τ ∈ uIoc s t → ‖v τ‖ ≤ M := by
    filter_upwards [hvF] with τ hτ hτst
    rw [uIoc_of_le hst] at hτst
    exact hM τ (hJ (Ioc_subset_Icc_self hτst)) _ (hτ (hJ (Ioc_subset_Icc_self hτst)))
  simpa [abs_of_nonneg (sub_nonneg.2 hst)] using
    intervalIntegral.norm_integral_le_of_norm_le_const_ae hbound

/-- **Solutions in the classical sense.**  On an interval of a finite-dimensional space, `x` is a
solution if and only if it is absolutely continuous on every segment of the interval and has, at
almost every time `t`, a derivative in `F(x(t))`. -/
@[blueprint "thm:differentialInclusion-isSolutionOn-iff-ae-hasDerivAt"
  (title := "Solutions are absolutely continuous curves with admissible derivatives")
  (statement := /-- Let $E$ be a finite-dimensional real normed space and $I$ an interval.  A map
    $x : \mathbb{R} \to E$ is a solution of $\dot x \in F(x)$ on $I$
    (\cref{def:differentialInclusion-isSolutionOn}) if and only if $x$ is absolutely continuous
    on every segment $[a, b] \subseteq I$ and, for almost every $t \in I$, $x$ is differentiable
    at $t$ with $\dot x(t) \in F(x(t))$.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Carath\'eodory solutions of differential inclusions. -/)
  (proof := /-- A solution is a trajectory of $\dot x = v(t)$, hence absolutely continuous on
    segments (\cref{lem:continuousSystem-isTrajectoryOn-absolutelyContinuousOnInterval}) with
    derivative $v(t)$ at almost every interior time
    (\cref{lem:continuousSystem-isTrajectoryOn-ae-hasDerivAt}), and almost every time of an
    interval is interior (\cref{lem:ordConnected-ae-mem-interior}).  Conversely, take
    $v = \dot x$: it is integrable on each segment
    (\cref{lem:absolutelyContinuousOnInterval-intervalIntegrable-deriv}) with integral
    $x(b) - x(a)$ (\cref{thm:absolutelyContinuousOnInterval-integral-deriv-eq-sub}). -/)]
theorem isSolutionOn_iff_ae_hasDerivAt [FiniteDimensional ℝ E] (hI : I.OrdConnected) :
    S.IsSolutionOn x I ↔
      (∀ a b, a ≤ b → Icc a b ⊆ I → AbsolutelyContinuousOnInterval x a b) ∧
        ∀ᵐ t, t ∈ I → ∃ w ∈ S.F (x t), HasDerivAt x w t := by
  constructor
  · rintro ⟨v, hvF, hv⟩
    -- `x` is a trajectory of `ẋ = v(t)`
    have htraj : (ContinuousSystem.autonomous (fun t _ => v t) fun _ _ => ()).IsTrajectoryOn
        (fun _ => ()) x I := hv
    refine ⟨fun a b hab hJ => htraj.absolutelyContinuousOnInterval (by rwa [uIcc_of_le hab]), ?_⟩
    filter_upwards [hvF, hI.ae_mem_interior, htraj.ae_hasDerivAt] with t hF hint hder htI
    exact ⟨v t, hF htI, hder (hint htI)⟩
  · rintro ⟨hAC, hder⟩
    refine ⟨deriv x, ?_, fun a b hab hJ =>
      ⟨(hAC a b hab hJ).intervalIntegrable_deriv_of_finiteDimensional,
        (hAC a b hab hJ).integral_deriv_eq_sub_of_finiteDimensional.symm⟩⟩
    filter_upwards [hder] with t ht htI
    obtain ⟨w, hw, hd⟩ := ht htI
    rwa [hd.deriv]

/-- **Solutions of a differential equation are its Carathéodory trajectories**: `x` is a
solution of `ẋ ∈ {X(x)}` on `I` if and only if it is a trajectory on `I` of any continuous-time
system whose vector field is `X`. -/
@[blueprint "lem:differentialInclusion-isSolutionOn-ofVectorField-iff-isTrajectoryOn"
  (title := "Solutions of a differential equation as an inclusion")
  (latexEnv := "lemma")
  (statement := /-- Let $X : E \to E$ and let $\dot x = F(t, x, u)$ be a continuous-time system
    with $F(t, y, u(t)) = X(y)$ for all $t$ and $y$.  Then $x$ is a solution of
    $\dot x \in \{X(x)\}$ (\cref{def:differentialInclusion-ofVectorField},
    \cref{def:differentialInclusion-isSolutionOn}) on $I$ if and only if it is a trajectory of the
    system under $u$ on $I$ (\cref{def:continuousSystem-isTrajectoryOn}), that is,
    \[ x(b) - x(a) = \int_a^b X(x(t))\,\mathrm{d}t \]
    for every segment $[a, b] \subseteq I$.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), equation (16). -/)
  (proof := /-- A velocity $v$ with $v(t) \in \{X(x(t))\}$ almost everywhere equals
    $t \mapsto X(x(t))$ almost everywhere on $I$, so the two integral equations agree.
    Conversely, take $v(t) = X(x(t))$. -/)]
lemma isSolutionOn_ofVectorField_iff_isTrajectoryOn {U Y : Type*} {s : ContinuousSystem E U Y}
    {u : ℝ → U} {X : E → E} (hs : ∀ t y, s.vectorField u t y = X y) :
    (ofVectorField X).IsSolutionOn x I ↔ s.IsTrajectoryOn u x I := by
  constructor
  · rintro ⟨v, hvF, hv⟩ a b hab hJ
    have hae : ∀ᵐ t, t ∈ uIoc a b → v t = s.vectorField u t (x t) := by
      filter_upwards [hvF] with t ht htab
      rw [uIoc_of_le hab] at htab
      rw [hs]
      exact ht (hJ (Ioc_subset_Icc_self htab))
    obtain ⟨h_int, h_eq⟩ := hv a b hab hJ
    refine ⟨intervalIntegrable_iff.2 ((intervalIntegrable_iff.1 h_int).congr ?_), ?_⟩
    · rwa [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    · rw [h_eq, intervalIntegral.integral_congr_ae hae]
  · intro h
    refine ⟨fun t => X (x t), ae_of_all _ fun t _ => mem_singleton _, fun a b hab hJ => ?_⟩
    simpa only [hs] using h a b hab hJ

/-! ## Invariance -/

/-- A set `M` is **weakly invariant** when from each of its points some solution on `[0, ∞)`
starts and stays in `M`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
weakly invariant sets. -/
@[blueprint "def:differentialInclusion-isWeaklyInvariant"
  (title := "Weakly invariant set")
  (statement := /-- A set $M \subseteq E$ is \emph{weakly invariant} for $\dot x \in F(x)$ when
    for every $x_0 \in M$ there is a solution $x$ on $[0, \infty)$
    (\cref{def:differentialInclusion-isSolutionOn}) with $x(0) = x_0$ and $x(t) \in M$ for all
    $t \ge 0$.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), weakly invariant sets. -/)]
def IsWeaklyInvariant (S : DifferentialInclusion E) (M : Set E) : Prop :=
  ∀ x₀ ∈ M, ∃ x : ℝ → E, x 0 = x₀ ∧ S.IsSolutionOn x (Ici 0) ∧ ∀ t, 0 ≤ t → x t ∈ M

/-- A set `M` is **strongly invariant** when every solution starting in `M` stays in `M`.
Solutions are quantified on segments `[0, T]`, so that a solution leaving `M` in finite time
counts against invariance whether or not it extends to `[0, ∞)`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
strongly invariant sets. -/
@[blueprint "def:differentialInclusion-isStronglyInvariant"
  (title := "Strongly invariant set")
  (statement := /-- A set $M \subseteq E$ is \emph{strongly invariant} for $\dot x \in F(x)$ when
    every solution $x$ on a segment $[0, T]$ (\cref{def:differentialInclusion-isSolutionOn}) with
    $x(0) \in M$ satisfies $x(t) \in M$ for all $t \in [0, T]$.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), strongly invariant sets. -/)]
def IsStronglyInvariant (S : DifferentialInclusion E) (M : Set E) : Prop :=
  ∀ (T : ℝ) (x : ℝ → E), S.IsSolutionOn x (Icc 0 T) → x 0 ∈ M → ∀ t ∈ Icc 0 T, x t ∈ M

/-- The **largest weakly invariant subset** of `N`: the union of all weakly invariant subsets of
`N`. -/
@[blueprint "def:differentialInclusion-largestWeaklyInvariantSubset"
  (title := "Largest weakly invariant subset")
  (statement := /-- The \emph{largest weakly invariant subset} of $N \subseteq E$ is the union of
    all subsets of $N$ that are weakly invariant
    (\cref{def:differentialInclusion-isWeaklyInvariant}). -/)]
def largestWeaklyInvariantSubset (S : DifferentialInclusion E) (N : Set E) : Set E :=
  ⋃₀ {M | M ⊆ N ∧ S.IsWeaklyInvariant M}

variable {M N : Set E}

/-- The largest weakly invariant subset of `N` lies in `N`. -/
@[blueprint "lem:differentialInclusion-largestWeaklyInvariantSubset-subset"
  (title := "The largest weakly invariant subset lies in the set")
  (latexEnv := "lemma")
  (statement := /-- The largest weakly invariant subset of $N$
    (\cref{def:differentialInclusion-largestWeaklyInvariantSubset}) is contained in $N$. -/)]
lemma largestWeaklyInvariantSubset_subset : S.largestWeaklyInvariantSubset N ⊆ N :=
  sUnion_subset fun _ hM => hM.1

/-- The largest weakly invariant subset of `N` is weakly invariant. -/
@[blueprint "lem:differentialInclusion-isWeaklyInvariant-largestWeaklyInvariantSubset"
  (title := "The largest weakly invariant subset is weakly invariant")
  (latexEnv := "lemma")
  (statement := /-- The largest weakly invariant subset of $N$
    (\cref{def:differentialInclusion-largestWeaklyInvariantSubset}) is weakly invariant
    (\cref{def:differentialInclusion-isWeaklyInvariant}). -/)
  (proof := /-- A point of the union lies in some weakly invariant $M \subseteq N$, and a
    solution from it that stays in $M$ stays in the union. -/)]
lemma isWeaklyInvariant_largestWeaklyInvariantSubset :
    S.IsWeaklyInvariant (S.largestWeaklyInvariantSubset N) := by
  rintro x₀ ⟨M, hM, hx₀⟩
  obtain ⟨x, h0, hx, hxM⟩ := hM.2 x₀ hx₀
  exact ⟨x, h0, hx, fun t ht => ⟨M, hM, hxM t ht⟩⟩

/-- Every weakly invariant subset of `N` lies in the largest one. -/
@[blueprint "lem:differentialInclusion-isWeaklyInvariant-subset-largestWeaklyInvariantSubset"
  (title := "The largest weakly invariant subset is the largest")
  (latexEnv := "lemma")
  (statement := /-- If $M \subseteq N$ is weakly invariant
    (\cref{def:differentialInclusion-isWeaklyInvariant}), then $M$ is contained in the largest
    weakly invariant subset of $N$
    (\cref{def:differentialInclusion-largestWeaklyInvariantSubset}). -/)]
lemma IsWeaklyInvariant.subset_largestWeaklyInvariantSubset (hM : S.IsWeaklyInvariant M)
    (hMN : M ⊆ N) : M ⊆ S.largestWeaklyInvariantSubset N :=
  subset_sUnion_of_mem ⟨hMN, hM⟩

/-! ## Locally Lipschitz functions along solutions -/

/-- **A locally Lipschitz function along a solution is differentiable almost everywhere.**  If
`f` is locally Lipschitz on a set `D` containing a solution on `[a, b]`, then `t ↦ f (x t)` is
differentiable at almost every `t ∈ [a, b]`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Proposition 10. -/
@[blueprint "thm:differentialInclusion-isSolutionOn-ae-differentiableAt-comp"
  (title := "Locally Lipschitz functions along solutions")
  (statement := /-- Let $E$ be finite-dimensional, $x$ a solution of $\dot x \in F(x)$ on
    $[a, b]$ (\cref{def:differentialInclusion-isSolutionOn}) with values in $D$, and
    $f : E \to \mathbb{R}$ locally Lipschitz on $D$.  Then $t \mapsto f(x(t))$ is differentiable
    at almost every $t \in [a, b]$.

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Proposition 10. -/)
  (proof := /-- The solution is absolutely continuous on $[a, b]$
    (\cref{thm:differentialInclusion-isSolutionOn-iff-ae-hasDerivAt}), so $f \circ x$ is
    absolutely continuous (\cref{lem:locallyLipschitzOn-comp-absolutelyContinuousOnInterval}),
    and a real absolutely continuous function is differentiable almost everywhere. -/)]
theorem IsSolutionOn.ae_differentiableAt_comp [FiniteDimensional ℝ E] {f : E → ℝ} {D : Set E}
    {a b : ℝ} (h : S.IsSolutionOn x (Icc a b)) (hf : LocallyLipschitzOn D f)
    (hxD : MapsTo x (Icc a b) D) :
    ∀ᵐ t, t ∈ Icc a b → DifferentiableAt ℝ (fun s => f (x s)) t := by
  rcases le_or_gt a b with hab | hab
  · have hx := ((isSolutionOn_iff_ae_hasDerivAt ordConnected_Icc).1 h).1 a b hab subset_rfl
    have hfx := hf.comp_absolutelyContinuousOnInterval (by rwa [uIcc_of_le hab]) hx
    filter_upwards [hfx.ae_differentiableAt] with t ht htI
    exact ht (by rwa [uIcc_of_le hab])
  · exact ae_of_all _ fun t ht => absurd (ht.1.trans ht.2) (not_le.2 hab)

section Inner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [FiniteDimensional ℝ H]

/-- **The derivative of a regular function along a solution lies in the set-valued Lie
derivative.**  If `f` is locally Lipschitz and regular on an open set `D` containing a solution on
`[a, b]`, then at almost every `t ∈ [a, b]` the derivative of `t ↦ f (x t)` belongs to the
set-valued Lie derivative of `f` along `F` at `x t`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Proposition 10. -/
@[blueprint "thm:differentialInclusion-isSolutionOn-ae-deriv-comp-mem-setValuedLieDerivative"
  (title := "Regular functions along solutions")
  (statement := /-- Let $E$ be a finite-dimensional real inner product space, $D \subseteq E$
    open, $f : E \to \mathbb{R}$ locally Lipschitz on $D$ and regular at every point of $D$
    (\cref{def:isClarkeRegularAt}), and $x$ a solution of $\dot x \in F(x)$ on $[a, b]$
    (\cref{def:differentialInclusion-isSolutionOn}) with values in $D$.  Then, for almost every
    $t \in [a, b]$,
    \[ \frac{\mathrm{d}}{\mathrm{d}t} f(x(t)) \in \widetilde{\mathcal{L}}_F f(x(t)) \]
    (\cref{def:setValuedLieDerivative}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Proposition 10. -/)
  (proof := /-- At almost every $t$, $x$ has a derivative $w \in F(x(t))$
    (\cref{thm:differentialInclusion-isSolutionOn-iff-ae-hasDerivAt}) and $f \circ x$ is
    differentiable
    (\cref{thm:differentialInclusion-isSolutionOn-ae-differentiableAt-comp}).  At such $t$,
    $\langle \zeta, w \rangle = (f \circ x)'(t)$ for every $\zeta \in \partial f(x(t))$
    (\cref{lem:isClarkeRegularAt-inner-eq-of-hasDerivAt}), so $w$ witnesses the membership. -/)]
theorem IsSolutionOn.ae_deriv_comp_mem_setValuedLieDerivative {S : DifferentialInclusion H}
    {x : ℝ → H} {f : H → ℝ} {D : Set H} {a b : ℝ} (h : S.IsSolutionOn x (Icc a b))
    (hD : IsOpen D) (hf : LocallyLipschitzOn D f) (hreg : ∀ y ∈ D, IsClarkeRegularAt f y)
    (hxD : MapsTo x (Icc a b) D) :
    ∀ᵐ t, t ∈ Icc a b → deriv (fun s => f (x s)) t ∈ setValuedLieDerivative S.F f (x t) := by
  filter_upwards [h.ae_differentiableAt_comp hf hxD,
    ((isSolutionOn_iff_ae_hasDerivAt ordConnected_Icc).1 h).2] with t hdiff hder ht
  obtain ⟨w, hwF, hw⟩ := hder ht
  have hxt := hxD ht
  obtain ⟨K, U, hU, hK⟩ := hf hxt
  rw [hD.nhdsWithin_eq hxt] at hU
  exact ⟨w, hwF, fun ζ hζ =>
    (hreg _ hxt).inner_eq_of_hasDerivAt hU hK hw (hdiff ht).hasDerivAt hζ⟩

/-- **A function with nonpositive set-valued Lie derivative decreases along solutions.**  If `f`
is locally Lipschitz and regular on an open set `D`, and every element of its set-valued Lie
derivative along `F` is nonpositive on `D`, then `t ↦ f (x t)` is nonincreasing along every
solution on `[a, b]` with values in `D`. -/
@[blueprint "lem:differentialInclusion-isSolutionOn-antitoneOn-comp"
  (title := "Nonpositive set-valued Lie derivative")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of
    \cref{thm:differentialInclusion-isSolutionOn-ae-deriv-comp-mem-setValuedLieDerivative}, if
    every element of $\widetilde{\mathcal{L}}_F f(y)$ is nonpositive for every $y \in D$, then
    $t \mapsto f(x(t))$ is nonincreasing on $[a, b]$. -/)
  (proof := /-- $f \circ x$ is absolutely continuous on $[a, b]$
    (\cref{lem:locallyLipschitzOn-comp-absolutelyContinuousOnInterval}), and its derivative is
    nonpositive almost everywhere by
    \cref{thm:differentialInclusion-isSolutionOn-ae-deriv-comp-mem-setValuedLieDerivative}, so
    \cref{lem:absolutelyContinuousOnInterval-antitoneOn-of-deriv-nonpos} applies. -/)]
lemma IsSolutionOn.antitoneOn_comp {S : DifferentialInclusion H} {x : ℝ → H} {f : H → ℝ}
    {D : Set H} {a b : ℝ} (h : S.IsSolutionOn x (Icc a b)) (hD : IsOpen D)
    (hf : LocallyLipschitzOn D f) (hreg : ∀ y ∈ D, IsClarkeRegularAt f y)
    (hle : ∀ y ∈ D, ∀ c ∈ setValuedLieDerivative S.F f y, c ≤ 0) (hxD : MapsTo x (Icc a b) D) :
    AntitoneOn (fun s => f (x s)) (Icc a b) := by
  rcases le_or_gt a b with hab | hab
  · have hx := ((isSolutionOn_iff_ae_hasDerivAt ordConnected_Icc).1 h).1 a b hab subset_rfl
    have hfx := hf.comp_absolutelyContinuousOnInterval (by rwa [uIcc_of_le hab]) hx
    refine hfx.antitoneOn_of_deriv_nonpos ?_
    filter_upwards [h.ae_deriv_comp_mem_setValuedLieDerivative hD hf hreg hxD] with t ht htI
    exact hle _ (hxD (Ioo_subset_Icc_self htI)) _ (ht (Ioo_subset_Icc_self htI))
  · intro s hs
    exact absurd (hs.1.trans hs.2) (not_le.2 hab)

end Inner

end DifferentialInclusion
