/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import ControlLib.Stability.Inclusion.LyapunovFunctions
public import ControlLib.Analysis.Continuity
public import Architect

/-!
# `Stability.Inclusion.LyapunovTheorems` — the nonsmooth Lyapunov theorem

A nonsmooth Lyapunov function (`IsNonsmoothLyapunovFunctionOn`) for an equilibrium of a
differential inclusion on a finite-dimensional inner product space makes the equilibrium strongly
stable: every solution starting near the equilibrium stays near it.

## Main results

* `IsNonsmoothLyapunovFunctionOn.stronglyStable`: the stability part of the nonsmooth Lyapunov
  theorem.
-/

@[expose] public section

open Set Filter Topology Metric

namespace DifferentialInclusion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {S : DifferentialInclusion E} {f : E → ℝ} {D : Set E} {x_eq : E}

/-- **Nonsmooth Lyapunov theorem, stability.**  An equilibrium with a nonsmooth Lyapunov function
is strongly stable.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
Theorem 1. -/
@[blueprint "thm:differentialInclusion-isNonsmoothLyapunovFunctionOn-stronglyStable"
  (title := "Nonsmooth Lyapunov theorem, stability")
  (statement := /-- Let $E$ be a finite-dimensional real inner product space.  If $f$ is a
    nonsmooth Lyapunov function for $x_{\mathrm{eq}}$ on $D$
    (\cref{def:differentialInclusion-isNonsmoothLyapunovFunctionOn}), then $x_{\mathrm{eq}}$ is
    strongly stable (\cref{def:differentialInclusion-stronglyStable}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), Theorem 1. -/)
  (proof := /-- Given $\varepsilon > 0$, choose $0 < r < \varepsilon$ with
    $\bar B(x_{\mathrm{eq}}, r) \subseteq D$.  The sphere of radius $r$ is compact and $f$ is
    continuous and positive on it, so $f \ge m$ there for some $m > 0$.  By continuity choose
    $\delta \le r$ with $f < m$ on $B(x_{\mathrm{eq}}, \delta)$.  If a solution starting in that
    ball reached distance $\varepsilon$, it would first meet the sphere at a time $\tau$
    (\cref{thm:exists-first-sphere-hit}) while staying in $\bar B(x_{\mathrm{eq}}, r)$ before,
    and $f \circ x$ is nonincreasing on $[0, \tau]$
    (\cref{lem:differentialInclusion-isSolutionOn-antitoneOn-comp}), so
    $m \le f(x(\tau)) \le f(x(0)) < m$. -/)]
theorem IsNonsmoothLyapunovFunctionOn.stronglyStable
    (hV : S.IsNonsmoothLyapunovFunctionOn f D x_eq) : S.StronglyStable x_eq := by
  intro ε hε
  -- a closed ball of radius `r < ε` inside `D`
  obtain ⟨ρ, hρ, hρD⟩ := Metric.isOpen_iff.1 hV.isOpen x_eq hV.mem
  set r := min (ρ / 2) (ε / 2) with hr_def
  have hr : 0 < r := lt_min (half_pos hρ) (half_pos hε)
  have hrε : r < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  have hrD : closedBall x_eq r ⊆ D :=
    (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hρ))).trans hρD
  have hcont : ContinuousOn f D := hV.locallyLipschitzOn.continuousOn
  -- a positive lower bound `m` of `f` on the sphere of radius `r`
  have hsphD : sphere x_eq r ⊆ D := sphere_subset_closedBall.trans hrD
  obtain ⟨m, hm, hmf⟩ : ∃ m > (0 : ℝ), ∀ y ∈ sphere x_eq r, m ≤ f y := by
    rcases (sphere x_eq r).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_sphere x_eq r).exists_isMinOn hne (hcont.mono hsphD)
    have hne₀ : y₀ ≠ x_eq := by
      intro h
      rw [h, mem_sphere, dist_self] at hy₀
      exact hr.ne hy₀
    exact ⟨f y₀, hV.pos y₀ (hsphD hy₀) hne₀, fun y hy => hmin hy⟩
  -- `f < m` near `x_eq`
  obtain ⟨δ', hδ', hδ'f⟩ := Metric.continuousAt_iff.1
    (hcont.continuousAt (hV.isOpen.mem_nhds hV.mem)) m hm
  refine ⟨min δ' r, lt_min hδ' hr, fun T x hx hx0 t ht => ?_⟩
  by_contra hfar
  rw [not_lt] at hfar
  obtain ⟨τ, hτ, hτr, hbefore⟩ := exists_first_sphere_hit (hx.continuousOn ordConnected_Icc)
    (hx0.trans_le (min_le_right _ _)) ht (hrε.le.trans hfar)
  have hmaps : MapsTo x (Icc 0 τ) D := fun s hs =>
    hrD (by rw [mem_closedBall, dist_eq_norm]; exact hbefore s hs)
  have hanti := (hx.mono (Icc_subset_Icc le_rfl hτ.2)).antitoneOn_comp hV.isOpen
    hV.locallyLipschitzOn hV.isClarkeRegularAt hV.lie_nonpos hmaps
  have h1 : f (x τ) ≤ f (x 0) := hanti ⟨le_rfl, hτ.1⟩ ⟨hτ.1, le_rfl⟩ hτ.1
  have h2 : f (x 0) < m := by
    have h := hδ'f (by rw [dist_eq_norm]; exact hx0.trans_le (min_le_left _ _))
    rw [hV.apply_eq_zero, Real.dist_eq, sub_zero] at h
    exact (abs_lt.1 h).2
  have h3 : m ≤ f (x τ) := hmf _ (by rw [mem_sphere, dist_eq_norm]; exact hτr)
  linarith

end DifferentialInclusion
