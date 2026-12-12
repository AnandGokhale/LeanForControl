/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import ControlLib.Analysis.Nonsmooth.ClarkeGradient
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Architect

/-!
# Regular functions

A function `f : E → ℝ` is **regular** at `x` (in the sense of Clarke) when, in every direction
`v`, the right directional derivative `lim_{h → 0⁺} (f (x + h • v) - f x) / h` exists and equals
the generalized directional derivative `clarkeDirDeriv f x v`.  Continuously differentiable and
convex functions are regular, `-|x|` is not.

## Main results

* `IsClarkeRegularAt.eq_clarkeDirDeriv_of_hasDerivAt`: along a curve `γ` with `γ′(t) = w`, if
  `f` is Lipschitz near `γ t` and regular there, the derivative of `f ∘ γ` at `t` is
  `clarkeDirDeriv f (γ t) w`.
* `IsClarkeRegularAt.inner_eq_of_hasDerivAt`: the same derivative equals `⟪ζ, w⟫` for every `ζ`
  in the generalized gradient of `f` at `γ t`.  This is the pointwise core of the monotonicity
  of nonsmooth Lyapunov functions along solutions of differential inclusions.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped NNReal

variable {E : Type*}

section Normed

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E} {K : ℝ≥0} {U : Set E}

/-- A function `f` is **regular** at `x` when, for every direction `v`, the right directional
derivative `lim_{h → 0⁺} (f (x + h • v) - f x) / h` exists and equals the generalized
directional derivative `clarkeDirDeriv f x v`.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
regular functions. -/
@[blueprint "def:isClarkeRegularAt"
  (title := "Regular function")
  (statement := /-- A function $f : E \to \mathbb{R}$ is \emph{regular} at $x$ when, for every
    $v \in E$, the right directional derivative
    \[ f'(x; v) = \lim_{h \to 0^+} \frac{f(x + h v) - f(x)}{h} \]
    exists and equals $f^\circ(x; v)$ (\cref{def:clarkeDirDeriv}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), regular functions. -/)]
def IsClarkeRegularAt (f : E → ℝ) (x : E) : Prop :=
  ∀ v, Tendsto (fun h : ℝ => (f (x + h • v) - f x) / h) (𝓝[>] 0) (𝓝 (clarkeDirDeriv f x v))

/-- **Strictly differentiable functions are regular**, in particular continuously differentiable
ones.

Reference: Cortés, *Discontinuous dynamical systems* (IEEE Control Systems Magazine, 2008),
regular functions. -/
@[blueprint "lem:isClarkeRegularAt-of-hasStrictFDerivAt"
  (title := "Strictly differentiable functions are regular")
  (latexEnv := "lemma")
  (statement := /-- If $f$ is strictly differentiable at $x$, then $f$ is regular at $x$
    (\cref{def:isClarkeRegularAt}).

    Reference: Cort\'es, \emph{Discontinuous dynamical systems} (IEEE Control Systems Magazine,
    2008), regular functions. -/)
  (proof := /-- The difference quotients converge to $f'(v)$ as $y \to x$ and $h \to 0^+$
    (\cref{lem:hasStrictFDerivAt-tendsto-sub-div}), hence also along $y = x$, and $f'(v)$ is
    $f^\circ(x; v)$ (\cref{lem:clarkeDirDeriv-eq-of-hasStrictFDerivAt}). -/)]
lemma isClarkeRegularAt_of_hasStrictFDerivAt {f' : E →L[ℝ] ℝ} (hf : HasStrictFDerivAt f f' x) :
    IsClarkeRegularAt f x := fun v => by
  rw [clarkeDirDeriv_eq_of_hasStrictFDerivAt hf]
  exact (hf.tendsto_sub_div v).comp (tendsto_const_nhds.prodMk tendsto_id)

/-- **Derivative along a curve.**  If `f` is Lipschitz near `γ t` and regular there, and the
curve `γ` and the composition `f ∘ γ` have derivatives `w` and `d` at `t`, then
`d = clarkeDirDeriv f (γ t) w`. -/
@[blueprint "lem:isClarkeRegularAt-eq-clarkeDirDeriv-of-hasDerivAt"
  (title := "Derivative of a regular function along a curve")
  (latexEnv := "lemma")
  (statement := /-- Let $f$ be Lipschitz on a neighborhood of $\gamma(t)$ and regular at
    $\gamma(t)$ (\cref{def:isClarkeRegularAt}).  If $\gamma'(t) = w$ and
    $(f \circ \gamma)'(t) = d$, then $d = f^\circ(\gamma(t); w)$. -/)
  (proof := /-- For small $h > 0$, $f(\gamma(t + h))$ and $f(\gamma(t) + h w)$ differ by at most
    $K \|\gamma(t + h) - \gamma(t) - h w\|$, which is $o(h)$.  So the right difference
    quotients of $f$ at $\gamma(t)$ in the direction $w$ converge to $d$, and by regularity
    also to $f^\circ(\gamma(t); w)$. -/)]
lemma IsClarkeRegularAt.eq_clarkeDirDeriv_of_hasDerivAt {γ : ℝ → E} {t d : ℝ} {w : E}
    (hreg : IsClarkeRegularAt f (γ t)) (hU : U ∈ 𝓝 (γ t)) (hf : LipschitzOnWith K f U)
    (hγ : HasDerivAt γ w t) (hd : HasDerivAt (fun s => f (γ s)) d t) :
    d = clarkeDirDeriv f (γ t) w := by
  set p := γ t with hp
  have h1 : Tendsto (fun h : ℝ => h⁻¹ • (f (γ (t + h)) - f p)) (𝓝[>] 0) (𝓝 d) :=
    hd.tendsto_slope_zero_right
  have hγs : Tendsto (fun h : ℝ => ‖h⁻¹ • (γ (t + h) - p) - w‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hγ.tendsto_slope_zero_right.sub_const w).norm
  have hc1 : Tendsto (fun h : ℝ => γ (t + h)) (𝓝[>] 0) (𝓝 p) :=
    hγ.continuousAt.tendsto.comp
      (((continuous_const.add continuous_id).tendsto' 0 t (by simp)).mono_left nhdsWithin_le_nhds)
  have hc2 : Tendsto (fun h : ℝ => p + h • w) (𝓝[>] 0) (𝓝 p) :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 p
      (by simp [hp])).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun h : ℝ => (f (γ (t + h)) - f (p + h • w)) / h) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hγs.const_mul (K : ℝ))
    filter_upwards [hc1 hU, hc2 hU, self_mem_nhdsWithin] with h hh1 hh2 hh3
    have hh : 0 < h := hh3
    have hdist := hf.dist_le_mul _ hh1 _ hh2
    have hab : γ (t + h) - (p + h • w) = h • (h⁻¹ • (γ (t + h) - p) - w) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
      abel
    rw [Real.dist_eq, dist_eq_norm, hab, norm_smul, Real.norm_of_nonneg hh.le] at hdist
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hh, div_le_iff₀ hh]
    calc |f (γ (t + h)) - f (p + h • w)| ≤ K * (h * ‖h⁻¹ • (γ (t + h) - p) - w‖) := hdist
      _ = K * ‖h⁻¹ • (γ (t + h) - p) - w‖ * h := by ring
  have h3 : Tendsto (fun h : ℝ => (f (p + h • w) - f p) / h) (𝓝[>] 0) (𝓝 (d - 0)) := by
    refine (h1.sub h2).congr fun h => ?_
    simp only [smul_eq_mul, div_eq_inv_mul]
    ring
  exact tendsto_nhds_unique (by simpa using h3) (hreg w)

end Normed

section Inner

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {K : ℝ≥0} {U : Set E}

/-- **Derivative along a curve, with generalized gradients.**  If `f` is Lipschitz near `γ t` and
regular there, and `γ` and `f ∘ γ` have derivatives `w` and `d` at `t`, then `⟪ζ, w⟫ = d` for
every `ζ` in the generalized gradient of `f` at `γ t`. -/
@[blueprint "lem:isClarkeRegularAt-inner-eq-of-hasDerivAt"
  (title := "Generalized gradients along a curve")
  (latexEnv := "lemma")
  (statement := /-- Let $f$ be Lipschitz on a neighborhood of $\gamma(t)$ and regular at
    $\gamma(t)$ (\cref{def:isClarkeRegularAt}).  If $\gamma'(t) = w$ and
    $(f \circ \gamma)'(t) = d$, then $\langle \zeta, w \rangle = d$ for every
    $\zeta \in \partial f(\gamma(t))$ (\cref{def:clarkeGradient}). -/)
  (proof := /-- By \cref{lem:isClarkeRegularAt-eq-clarkeDirDeriv-of-hasDerivAt} applied to
    $\gamma$ and to $s \mapsto \gamma(-s)$ at $-t$, $d = f^\circ(\gamma(t); w)$ and
    $-d = f^\circ(\gamma(t); -w)$.  For $\zeta \in \partial f(\gamma(t))$ the first gives
    $\langle \zeta, w \rangle \le d$ and the second $-\langle \zeta, w \rangle \le -d$. -/)]
lemma IsClarkeRegularAt.inner_eq_of_hasDerivAt {γ : ℝ → E} {t d : ℝ} {w ζ : E}
    (hreg : IsClarkeRegularAt f (γ t)) (hU : U ∈ 𝓝 (γ t)) (hf : LipschitzOnWith K f U)
    (hγ : HasDerivAt γ w t) (hd : HasDerivAt (fun s => f (γ s)) d t)
    (hζ : ζ ∈ clarkeGradient f (γ t)) : inner ℝ ζ w = d := by
  have hA := hreg.eq_clarkeDirDeriv_of_hasDerivAt hU hf hγ hd
  have hγ' : HasDerivAt (fun s => γ (-s)) (-w) (-t) := by
    have h := HasDerivAt.scomp (-t) (h := fun s : ℝ => -s)
      (by rwa [neg_neg] : HasDerivAt γ w (-(-t))) (hasDerivAt_neg (-t))
    simpa [Function.comp_def] using h
  have hd' : HasDerivAt (fun s => f (γ (-s))) (-d) (-t) := by
    have h := HasDerivAt.scomp (-t) (h := fun s : ℝ => -s)
      (by rwa [neg_neg] : HasDerivAt (fun s => f (γ s)) d (-(-t))) (hasDerivAt_neg (-t))
    simpa [Function.comp_def] using h
  have hB := IsClarkeRegularAt.eq_clarkeDirDeriv_of_hasDerivAt (γ := fun s => γ (-s)) (t := -t)
    (by simpa using hreg) (by simpa using hU) hf hγ' hd'
  simp only [neg_neg] at hB
  have h1 := hζ w
  have h2 := hζ (-w)
  rw [inner_neg_right, ← hB] at h2
  rw [← hA] at h1
  linarith

end Inner
