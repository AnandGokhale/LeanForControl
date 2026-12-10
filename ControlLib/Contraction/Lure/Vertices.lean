/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import ControlLib.Contraction.Lure.Defs
public import ControlLib.Contraction.Norms.RegularPairing
public import ControlLib.Contraction.Systems.Defs
import ControlLib.Contraction.Norms.OneSidedLipschitz

/-!
# The exact vertex criterion

For a Lur'e vector field with elementwise slope-restricted nonlinearities, the one-sided
Lipschitz constant (in any norm on a real normed space) and the Lipschitz constant are the
largest ones over the vertex systems.  Consequences: the weighted Euclidean criterion and the
skew-symmetric feedback interconnections.
-/

@[expose] public section

open Matrix
open VectorNorm (lpNorm lpNorm_two_nonneg lpNorm_two_sq_eq_dotProduct
  abs_apply_le_lpNorm_two abs_dotProduct_le_lpNorm_two)
open scoped LogNorm

namespace Lure

variable {m n p q : ℕ}

section Vertex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The increments of an elementwise `(σ₁, σ₂)` slope-restricted map are diagonal gains:
for all `y₁, y₂` there is `d ∈ [σ₁, σ₂]ᵐ` with `ψ(y₁) - ψ(y₂) = [d](y₁ - y₂)`.  A component
with `y₁ᵢ = y₂ᵢ` admits any slope in the interval.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), proof of
Theorem 9.10. -/
@[blueprint "ctds:thm:Lure-vertices:increment"
  (title := "Increments of elementwise slope-restricted maps")
  (latexEnv := "lemma")
  (statement := /-- Let $\sigma_1 \le \sigma_2$ and let each $\psi_i : \mathbb{R} \to \mathbb{R}$,
    $i \in \{1, \dots, m\}$, be $(\sigma_1, \sigma_2)$ slope-restricted
    (\cref{ctds:eq:Corless-slope-restricted:increment}).  Write
    $\psi(y) = \bigl(\psi_1(y_1), \dots, \psi_m(y_m)\bigr)$.  For all $y, z \in \mathbb{R}^m$ there
    exists $d \in [\sigma_1, \sigma_2]^m$ such that
    \[ \psi(y) - \psi(z) = [d] (y - z), \]
    where $[d]$ is the diagonal matrix with diagonal $d$.  A component with $y_i = z_i$ admits any
    slope in the interval.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    proof of Theorem~9.10. -/)]
theorem exists_diagonal_increment
    {σ₁ σ₂ : ℝ} {ψ : Fin m → ℝ → ℝ}
    (hσ : σ₁ ≤ σ₂)
    (hψ : ∀ i, SlopeRestricted σ₁ σ₂ (ψ i))
    (y₁ y₂ : Fin m → ℝ) :
    ∃ d : Fin m → ℝ, (∀ i, d i ∈ Set.Icc σ₁ σ₂) ∧
      (fun i ↦ ψ i (y₁ i) - ψ i (y₂ i)) = diagonal d *ᵥ (y₁ - y₂) := by
  -- componentwise: each scalar increment is a slope in `[σ₁, σ₂]` times the input increment
  have hsc : ∀ i, ∃ s ∈ Set.Icc σ₁ σ₂,
      ψ i (y₁ i) - ψ i (y₂ i) = s * (y₁ i - y₂ i) := by
    intro i
    rcases eq_or_ne (y₁ i) (y₂ i) with h | h
    · -- the increment vanishes: any slope in the interval may be chosen
      refine ⟨σ₁, ⟨le_rfl, hσ⟩, ?_⟩
      rw [h]
      simp
    · -- otherwise the slope is the difference quotient
      have hne : y₁ i - y₂ i ≠ 0 := sub_ne_zero.2 h
      have hpos : 0 < (y₁ i - y₂ i) ^ 2 :=
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
      obtain ⟨h₁, h₂⟩ := hψ i (y₁ i) (y₂ i)
      obtain ⟨s, hs⟩ : ∃ s : ℝ, s * (y₁ i - y₂ i) = ψ i (y₁ i) - ψ i (y₂ i) :=
        ⟨(ψ i (y₁ i) - ψ i (y₂ i)) / (y₁ i - y₂ i), (eq_div_iff hne).1 rfl⟩
      -- `s Δy² = Δψ Δy`
      have e : s * (y₁ i - y₂ i) ^ 2 = (ψ i (y₁ i) - ψ i (y₂ i)) * (y₁ i - y₂ i) := by
        rw [pow_two, ← mul_assoc, hs]
      refine ⟨s, ⟨?_, ?_⟩, hs.symm⟩
      · exact le_of_mul_le_mul_right (h₁.trans_eq e.symm) hpos
      · exact le_of_mul_le_mul_right (e.trans_le h₂) hpos
  choose d hd hd' using hsc
  refine ⟨d, hd, funext fun i ↦ ?_⟩
  show ψ i (y₁ i) - ψ i (y₂ i) = (diagonal d *ᵥ (y₁ - y₂)) i
  rw [mulVec_diagonal, Pi.sub_apply]
  exact hd' i

/-- A convex function on `ℝᵐ` attains its maximum over the box `[σ₁, σ₂]ᵐ` at a vertex.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), proof of
Theorem 9.10. -/
@[blueprint "ctds:thm:Lure-vertices:convex"
  (title := "Maximum of a convex function over a box")
  (latexEnv := "lemma")
  (statement := /-- Let $g : \mathbb{R}^m \to \mathbb{R}$ be convex and let $d \in [\sigma_1,
    \sigma_2]^m$. Then there exists a vertex $d' \in \{\sigma_1, \sigma_2\}^m$ of the box such that
    $g(d) \le g(d')$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    proof of Theorem~9.10. -/)]
theorem exists_vertex_ge_of_convexOn
    {σ₁ σ₂ : ℝ} {g : (Fin m → ℝ) → ℝ} {d : Fin m → ℝ}
    (hg : ConvexOn ℝ Set.univ g)
    (hd : ∀ i, d i ∈ Set.Icc σ₁ σ₂) :
    ∃ d' : Fin m → ℝ, (∀ i, d' i = σ₁ ∨ d' i = σ₂) ∧ g d ≤ g d' := by
  -- One coordinate: if `e a ∈ [σ₁, σ₂]`, then `e` is a convex combination of the two points
  -- obtained by moving coordinate `a` to an endpoint, so `g` is at least `g e` at one of them.
  have step : ∀ (e : Fin m → ℝ) (a : Fin m), σ₁ ≤ e a → e a ≤ σ₂ →
      ∃ v : ℝ, (v = σ₁ ∨ v = σ₂) ∧ g e ≤ g (Function.update e a v) := by
    intro e a h₁ h₂
    rcases eq_or_lt_of_le (h₁.trans h₂) with hσ | hσ
    · -- degenerate interval: `e a = σ₁` already
      have hea : e a = σ₁ := le_antisymm (h₂.trans hσ.ge) h₁
      have hupd : Function.update e a σ₁ = e := by
        rw [← hea, Function.update_eq_self]
      exact ⟨σ₁, Or.inl rfl, (congrArg g hupd).ge⟩
    · have hpos : 0 < σ₂ - σ₁ := sub_pos.2 hσ
      -- barycentric coordinates of `e a` in `[σ₁, σ₂]`
      obtain ⟨t, s, ht0, hs0, hts, hta⟩ :
          ∃ t s : ℝ, 0 ≤ t ∧ 0 ≤ s ∧ t + s = 1 ∧ t * σ₁ + s * σ₂ = e a := by
        refine ⟨(σ₂ - e a) / (σ₂ - σ₁), (e a - σ₁) / (σ₂ - σ₁),
          div_nonneg (sub_nonneg.2 h₂) hpos.le, div_nonneg (sub_nonneg.2 h₁) hpos.le, ?_, ?_⟩
        · rw [← add_div, div_eq_iff hpos.ne']
          ring
        · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hpos.ne']
          ring
      have hcomb : t • Function.update e a σ₁ + s • Function.update e a σ₂ = e := by
        funext i
        rcases eq_or_ne i a with rfl | hi
        · simp only [Pi.add_apply, Pi.smul_apply, Function.update_self, smul_eq_mul]
          exact hta
        · simp only [Pi.add_apply, Pi.smul_apply, Function.update_of_ne hi, smul_eq_mul]
          rw [← add_mul, hts, one_mul]
      have hconv := hg.2 (Set.mem_univ (Function.update e a σ₁))
        (Set.mem_univ (Function.update e a σ₂)) ht0 hs0 hts
      rw [hcomb] at hconv
      simp only [smul_eq_mul] at hconv
      rcases le_total (g (Function.update e a σ₁)) (g (Function.update e a σ₂)) with hle | hle
      · refine ⟨σ₂, Or.inr rfl, ?_⟩
        calc g e ≤ t * g (Function.update e a σ₁) + s * g (Function.update e a σ₂) := hconv
          _ ≤ t * g (Function.update e a σ₂) + s * g (Function.update e a σ₂) := by
              linarith [mul_le_mul_of_nonneg_left hle ht0]
          _ = g (Function.update e a σ₂) := by rw [← add_mul, hts, one_mul]
      · refine ⟨σ₁, Or.inl rfl, ?_⟩
        calc g e ≤ t * g (Function.update e a σ₁) + s * g (Function.update e a σ₂) := hconv
          _ ≤ t * g (Function.update e a σ₁) + s * g (Function.update e a σ₁) := by
              linarith [mul_le_mul_of_nonneg_left hle hs0]
          _ = g (Function.update e a σ₁) := by rw [← add_mul, hts, one_mul]
  -- Induction on the set of coordinates already moved to an endpoint.
  have main : ∀ s : Finset (Fin m), ∃ d' : Fin m → ℝ,
      (∀ i ∈ s, d' i = σ₁ ∨ d' i = σ₂) ∧ (∀ i, i ∉ s → d' i = d i) ∧ g d ≤ g d' := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨d, fun i hi ↦ by simp at hi, fun _ _ ↦ rfl, le_rfl⟩
    | insert a s ha ih =>
      obtain ⟨e, he₁, he₂, he₃⟩ := ih
      have hea : e a = d a := he₂ a ha
      obtain ⟨v, hv, hge⟩ := step e a ((hd a).1.trans hea.ge) (hea.le.trans (hd a).2)
      refine ⟨Function.update e a v, fun i hi ↦ ?_, fun i hi ↦ ?_, he₃.trans hge⟩
      · rcases eq_or_ne i a with rfl | hia
        · rw [Function.update_self]
          exact hv
        · rw [Function.update_of_ne hia]
          exact he₁ i ((Finset.mem_insert.1 hi).resolve_left hia)
      · have hia : i ≠ a := by
          rintro rfl
          exact hi (Finset.mem_insert_self _ _)
        rw [Function.update_of_ne hia]
        exact he₂ i fun h ↦ hi (Finset.mem_insert_of_mem h)
  obtain ⟨d', h₁, -, h₃⟩ := main Finset.univ
  exact ⟨d', fun i ↦ h₁ i (Finset.mem_univ i), h₃⟩

/-- The difference quotient `(‖v + h w‖ - ‖v‖) / h` is nondecreasing in `h > 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (3.59). -/
@[blueprint "ctds:thm:Lure-vertices:quotient"
  (title := "Monotone difference quotient of a norm")
  (latexEnv := "lemma")
  (statement := /-- On a real normed space $E$, for $v, w \in E$ and $0 < h \le h'$,
    \[ \frac{\|v + h w\| - \|v\|}{h} \le \frac{\|v + h' w\| - \|v\|}{h'}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(3.59). -/)]
theorem norm_add_smul_quotient_mono
    (v w : E) {h h' : ℝ}
    (hh : 0 < h)
    (hhh' : h ≤ h') :
    (‖v + h • w‖ - ‖v‖) / h ≤ (‖v + h' • w‖ - ‖v‖) / h' := by
  have hh' : 0 < h' := hh.trans_le hhh'
  -- `v + h w` is a convex combination of `v + h' w` and `v`, scaled by `h'`:
  -- `h' (v + h w) = h (v + h' w) + (h' - h) v`
  have hcomb : h' • (v + h • w) = h • (v + h' • w) + (h' - h) • v := by
    module
  -- the triangle inequality gives `h' ‖v + h w‖ ≤ h ‖v + h' w‖ + (h' - h) ‖v‖`
  have hnorm : h' * ‖v + h • w‖ ≤ h * ‖v + h' • w‖ + (h' - h) * ‖v‖ := by
    calc h' * ‖v + h • w‖ = ‖h' • (v + h • w)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hh'.le]
      _ = ‖h • (v + h' • w) + (h' - h) • v‖ := by rw [hcomb]
      _ ≤ ‖h • (v + h' • w)‖ + ‖(h' - h) • v‖ := norm_add_le _ _
      _ = h * ‖v + h' • w‖ + (h' - h) * ‖v‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hh.le,
            Real.norm_of_nonneg (sub_nonneg.2 hhh')]
  -- clear the positive denominators and rearrange
  rw [div_le_div_iff₀ hh hh']
  linarith

/-- `osL F ≤ b` through the pairing-free formula: for all `x, y` and `ε > 0`, some `h > 0`
satisfies `‖(x - y) + h (F x - F y)‖ - ‖x - y‖ ≤ h (b ‖x - y‖ + ε)`.  The difference quotient
is nondecreasing in `h`, so its limit as `h → 0⁺`, the right derivative in the pairing of the
norm, is its infimum. -/
@[blueprint "lem:lure-oneSidedLipschitz-le-iff-quotient"
  (title := "One-sided Lipschitz bounds through difference quotients")
  (latexEnv := "lemma")
  (statement := /-- On a real normed space $E$, let $F : E \to E$ and $b \in \mathbb{R}$.  Then
    $\operatorname{osL}(F) \le b$ (\cref{def:oneSidedLipschitz}) if and only if for all
    $x, y \in E$ and $\varepsilon > 0$ some $h > 0$ satisfies
    \[ \bigl\|(x - y) + h (F(x) - F(y))\bigr\| - \|x - y\|
      \le h \bigl(b \|x - y\| + \varepsilon\bigr). \] -/)
  (proof := /-- Use the pairing characterization (\cref{thm:oneSidedLipschitz-le-iff}): the
    pairing of the norm at $(F(x) - F(y), x - y)$ is $\|x - y\|$ times the right derivative at
    $0$ of $h \mapsto \|(x - y) + h (F(x) - F(y))\|$.  Its difference quotients are nondecreasing
    in $h > 0$ (\cref{ctds:thm:Lure-vertices:quotient}), so the right derivative is their
    infimum, and it is at most $b \|x - y\|$ if and only if every $\varepsilon > 0$ admits a
    quotient below $b \|x - y\| + \varepsilon$. -/)]
theorem oneSidedLipschitz_le_iff_quotient {F : E → E} {b : ℝ} :
    osL F ≤ b ↔ ∀ x y : E, ∀ ε > 0, ∃ h > 0,
      ‖(x - y) + h • (F x - F y)‖ - ‖x - y‖ ≤ h * (b * ‖x - y‖ + ε) := by
  rw [oneSidedLipschitz_le_iff]
  simp only [Set.mem_univ, forall_const]
  refine forall₂_congr fun x y ↦ ?_
  rcases eq_or_ne x y with rfl | hxy
  · -- at `x = y` both sides hold
    simp only [sub_self, smul_zero, add_zero, norm_zero, mul_zero, zero_add]
    exact ⟨fun _ ε hε ↦ ⟨1, one_pos, by positivity⟩, fun _ ↦ by
      rw [RegularPairing.ofNorm_apply, norm_zero, zero_mul]; norm_num⟩
  have hw : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  -- the slopes of `h ↦ ‖(x - y) + h (F x - F y)‖` at `0⁺` tend to the right derivative `D`
  set D := derivWithin (fun h : ℝ ↦ ‖(x - y) + h • (F x - F y)‖) (Set.Ioi 0) 0
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' (x := (0 : ℝ)) (s := Set.Ioi 0)
    (lt_irrefl (0 : ℝ))).1 (hasDerivWithinAt_norm_add_smul (F x - F y) (x - y))
  have hsl : ∀ h : ℝ, slope (fun h : ℝ ↦ ‖(x - y) + h • (F x - F y)‖) 0 h =
      (‖(x - y) + h • (F x - F y)‖ - ‖x - y‖) / h := fun h ↦ by
    simp [slope_def_field]
  rw [RegularPairing.ofNorm_apply, show b * ‖x - y‖ ^ 2 = ‖x - y‖ * (b * ‖x - y‖) by ring,
    mul_le_mul_iff_of_pos_left hw]
  constructor
  · -- slopes near `0⁺` are below `D + ε ≤ b ‖x - y‖ + ε`
    intro hD ε hε
    obtain ⟨h, hlt, hh⟩ := ((hslope.eventually (gt_mem_nhds (lt_add_of_pos_right D hε))).and
      self_mem_nhdsWithin).exists
    rw [hsl] at hlt
    refine ⟨h, hh, ?_⟩
    have := (div_lt_iff₀ (Set.mem_Ioi.1 hh)).1 hlt
    nlinarith [Set.mem_Ioi.1 hh]
  · -- `D` is at most every slope, since the slopes decrease as `h ↓ 0`
    intro H
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨h, hh, hle⟩ := H ε hε
    refine le_of_tendsto hslope ?_
    filter_upwards [Ioo_mem_nhdsGT hh] with h' hh'
    rw [hsl]
    have hq : (‖(x - y) + h • (F x - F y)‖ - ‖x - y‖) / h ≤ b * ‖x - y‖ + ε :=
      (div_le_iff₀ hh).2 (by linarith)
    exact (norm_add_smul_quotient_mono _ _ hh'.1 hh'.2.le).trans hq

/-- The vertex of the box `[σ₁, σ₂]ᵐ` with Boolean pattern `s`. -/
@[blueprint "def:lure-vertexOf"
  (title := "Vertex of a box")
  (statement := /-- For $\sigma_1, \sigma_2 \in \mathbb{R}$ and a Boolean pattern $s \in
    \{0, 1\}^m$, the vertex of the box $[\sigma_1, \sigma_2]^m$ with entries $\sigma_2$ where $s_i =
    1$ and $\sigma_1$ where $s_i = 0$. -/)]
def vertexOf (σ₁ σ₂ : ℝ) (s : Fin m → Bool) : Fin m → ℝ :=
  fun i ↦ if s i then σ₂ else σ₁

/-- Every `vertexOf σ₁ σ₂ s` is a vertex of the box. -/
private theorem vertexOf_mem
    {σ₁ σ₂ : ℝ}
    (s : Fin m → Bool)
    (i : Fin m) :
    vertexOf σ₁ σ₂ s i = σ₁ ∨ vertexOf σ₁ σ₂ s i = σ₂ := by
  by_cases h : s i <;> simp [vertexOf, h]

/-- Every vertex of the box has a Boolean pattern. -/
private theorem exists_vertexOf
    {σ₁ σ₂ : ℝ} {d : Fin m → ℝ}
    (hd : ∀ i, d i = σ₁ ∨ d i = σ₂) :
    ∃ s : Fin m → Bool, d = vertexOf σ₁ σ₂ s := by
  refine ⟨fun i ↦ decide (d i = σ₂), funext fun i ↦ ?_⟩
  by_cases h : d i = σ₂
  · simp [vertexOf, h]
  · simp [vertexOf, (hd i).resolve_right h]

/-- A vertex coordinate lies in `[σ₁, σ₂]`. -/
private theorem mem_box_of_vertex
    {σ₁ σ₂ a : ℝ}
    (hσ : σ₁ ≤ σ₂)
    (h : a = σ₁ ∨ a = σ₂) :
    a ∈ Set.Icc σ₁ σ₂ := by
  rcases h with rfl | rfl
  · exact ⟨le_rfl, hσ⟩
  · exact ⟨hσ, le_rfl⟩

/-- The increment of a Lur'e field with elementwise `(σ₁, σ₂)` slope-restricted `ψ` is
`f(x) - f(y) = (A + B[d]C)(x - y)` for some `d ∈ [σ₁, σ₂]ᵐ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), proof of
Theorem 9.10. -/
@[blueprint "ctds:thm:Lure-vertices:increment-field"
  (title := "Increments of the Lur'e vector field")
  (latexEnv := "lemma")
  (statement := /-- On a real normed space $E$, let $A : E \to E$, $B : \mathbb{R}^m \to E$ and
    $C : E \to \mathbb{R}^m$ be linear, let $\sigma_1 \le \sigma_2$, and let each
    $\psi_i : \mathbb{R} \to \mathbb{R}$ be $(\sigma_1, \sigma_2)$ slope-restricted
    (\cref{ctds:eq:Corless-slope-restricted:increment}).  For the Lur'e vector field
    $f(x) = A x + B \psi(C x)$ (\cref{ctds:eq:vector-field:Lure}) and all $x, y \in E$ there exists
    $d \in [\sigma_1, \sigma_2]^m$ such that
    \[ f(x) - f(y) = (A + B [d] C)(x - y), \]
    with the vertex map $A + B [d] C$ (\cref{def:lure-vertexMap}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    proof of Theorem~9.10. -/)]
theorem exists_lureField_sub
    {A : E →ₗ[ℝ] E} {B : (Fin m → ℝ) →ₗ[ℝ] E} {C : E →ₗ[ℝ] (Fin m → ℝ)}
    {σ₁ σ₂ : ℝ} {ψ : Fin m → ℝ → ℝ}
    (hσ : σ₁ ≤ σ₂)
    (hψ : ∀ i, SlopeRestricted σ₁ σ₂ (ψ i))
    (x y : E) :
    ∃ d : Fin m → ℝ, (∀ i, d i ∈ Set.Icc σ₁ σ₂) ∧
      lureField A B C ψ x - lureField A B C ψ y = vertexMap A B C d (x - y) := by
  -- the increment of `ψ` is a diagonal gain in the slope box
  obtain ⟨d, hd, hinc⟩ := exists_diagonal_increment hσ hψ (C x) (C y)
  refine ⟨d, hd, ?_⟩
  have h1 : (fun i ↦ ψ i (C x i)) - (fun i ↦ ψ i (C y i)) =
      fun i ↦ d i * C (x - y) i := by
    funext i
    have hi := congrFun hinc i
    rw [mulVec_diagonal, Pi.sub_apply] at hi
    rw [Pi.sub_apply, map_sub, Pi.sub_apply]
    exact hi
  calc lureField A B C ψ x - lureField A B C ψ y
      = A (x - y) + B ((fun i ↦ ψ i (C x i)) - (fun i ↦ ψ i (C y i))) := by
        simp only [lureField, map_sub]
        abel
    _ = vertexMap A B C d (x - y) := by rw [h1, vertexMap_apply]

/-- For fixed `v`, `w` and `h`, the function `d ↦ ‖w + h (A + B[d]C) v‖` is convex: it is a
norm composed with an affine map of `d`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), proof of
Theorem 9.10. -/
@[blueprint "ctds:thm:Lure-vertices:convex-norm"
  (title := "Convexity in the vertex parameter")
  (latexEnv := "lemma")
  (statement := /-- On a real normed space $E$, let $A : E \to E$, $B : \mathbb{R}^m \to E$ and
    $C : E \to \mathbb{R}^m$ be linear, let $v, w \in E$ and $h \in \mathbb{R}$.  The function
    \[ d \mapsto \bigl\|w + h (A + B [d] C) v\bigr\| \]
    is convex on $\mathbb{R}^m$, as a norm composed with an affine map of $d$
    (\cref{def:lure-vertexMap}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    proof of Theorem~9.10. -/)]
theorem convexOn_norm_add_smul_vertexMap
    (A : E →ₗ[ℝ] E) (B : (Fin m → ℝ) →ₗ[ℝ] E) (C : E →ₗ[ℝ] (Fin m → ℝ))
    (v w : E)
    (h : ℝ) :
    ConvexOn ℝ Set.univ (fun d : Fin m → ℝ ↦ ‖w + h • vertexMap A B C d v‖) := by
  refine ⟨convex_univ, fun d₁ _ d₂ _ a c ha hc hac ↦ ?_⟩
  -- `d ↦ w + h (A + B[d]C) v` is affine
  have e1 : (fun i ↦ (a • d₁ + c • d₂) i * C v i) =
      a • (fun i ↦ d₁ i * C v i : Fin m → ℝ) + c • (fun i ↦ d₂ i * C v i : Fin m → ℝ) := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have e : w + h • vertexMap A B C (a • d₁ + c • d₂) v =
      a • (w + h • vertexMap A B C d₁ v) + c • (w + h • vertexMap A B C d₂ v) := by
    obtain rfl : c = 1 - a := by linarith
    rw [vertexMap_apply, vertexMap_apply, vertexMap_apply, e1, map_add, map_smul, map_smul]
    module
  change ‖w + h • vertexMap A B C (a • d₁ + c • d₂) v‖ ≤
    a * ‖w + h • vertexMap A B C d₁ v‖ + c * ‖w + h • vertexMap A B C d₂ v‖
  rw [e]
  calc ‖a • (w + h • vertexMap A B C d₁ v) + c • (w + h • vertexMap A B C d₂ v)‖
      ≤ ‖a • (w + h • vertexMap A B C d₁ v)‖ + ‖c • (w + h • vertexMap A B C d₂ v)‖ :=
        norm_add_le _ _
    _ = a * ‖w + h • vertexMap A B C d₁ v‖ + c * ‖w + h • vertexMap A B C d₂ v‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc]

/-- Exact vertex criterion: in any norm, every Lur'e vector field `x ↦ Ax + Bψ(Cx)` with
elementwise `(σ₁, σ₂)` slope-restricted `ψ` has one-sided Lipschitz constant at most `b` if
and only if every vertex map `A + B[d]C`, `d ∈ {σ₁, σ₂}ᵐ`, has log norm at most `b`.
For each `b` this gives the equality `sup_ψ osL(f) = max_d μ(A + B[d]C)`, and absolute
contractivity with rate `c` is the case `b = -c`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 9.10. -/
@[blueprint "ctds:thm:Lure-vertices:i"
  (title := "Exact vertex criterion")
  (statement := /-- On a real normed space $E$, let $A : E \to E$, $B : \mathbb{R}^m \to E$ and
    $C : E \to \mathbb{R}^m$ be linear, and let $\sigma_1 \le \sigma_2$ and $b \in \mathbb{R}$.
    The following statements are equivalent:
    \begin{enumerate}
    \item for every elementwise map $\psi$ whose components are $(\sigma_1, \sigma_2)$
      slope-restricted (\cref{ctds:eq:Corless-slope-restricted:increment}), the Lur'e vector field
      $f(x) = A x + B \psi(C x)$ (\cref{ctds:eq:vector-field:Lure}) has one-sided Lipschitz
      constant at most $b$ (\cref{def:oneSidedLipschitz})
    \item for every $d \in \{\sigma_1, \sigma_2\}^m$, the vertex map $A + B [d] C$
      (\cref{def:lure-vertexMap}) has one-sided Lipschitz constant at most $b$, that is, log norm
      at most $b$.
    \end{enumerate}
    For each $b$ this is the equality
    $\sup_\psi \operatorname{osL}(f) = \max_{d \in \{\sigma_1, \sigma_2\}^m} \mu(A + B [d] C)$, and
    absolute contractivity with rate $c$ is the case $b = -c$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~9.10. -/)]
theorem lure_osL_le_iff_vertices
    {A : E →ₗ[ℝ] E} {B : (Fin m → ℝ) →ₗ[ℝ] E} {C : E →ₗ[ℝ] (Fin m → ℝ)}
    {σ₁ σ₂ b : ℝ}
    (hσ : σ₁ ≤ σ₂) :
    (∀ ψ : Fin m → ℝ → ℝ, (∀ i, SlopeRestricted σ₁ σ₂ (ψ i)) →
        osL (lureField A B C ψ) ≤ b) ↔
      ∀ d : Fin m → ℝ, (∀ i, d i = σ₁ ∨ d i = σ₂) →
        osL (⇑(vertexMap A B C d)) ≤ b := by
  simp only [oneSidedLipschitz_le_iff_quotient]
  constructor
  · -- each vertex is realized by the linear member `ψᵢ(t) = dᵢ t` of the class
    intro H d hd
    rw [← lureField_const_mul]
    exact H _ fun i ↦ slopeRestricted_const_mul (mem_box_of_vertex hσ (hd i))
  · intro H ψ hψ x y ε hε
    -- the increment of the Lur'e field is `(A + B[d]C)(x - y)` with `d` in the slope box
    obtain ⟨d, hd, hΔ⟩ := exists_lureField_sub hσ hψ x y
    -- each vertex, with Boolean pattern `s`, bounds the difference quotient at `x - y`
    -- for some step `τ s`
    have hBool : ∀ s : Fin m → Bool, ∃ h > 0,
        ‖(x - y) + h • vertexMap A B C (vertexOf σ₁ σ₂ s) (x - y)‖ - ‖x - y‖ ≤
          h * (b * ‖x - y‖ + ε) := by
      intro s
      obtain ⟨h, hh, hle⟩ := H _ (vertexOf_mem s) (x - y) 0 ε hε
      simp only [map_zero, sub_zero] at hle
      exact ⟨h, hh, hle⟩
    choose τ hτ hτbd using hBool
    -- the smallest of the finitely many steps works for every vertex
    obtain ⟨s₀, hs₀⟩ := Finite.exists_min τ
    refine ⟨τ s₀, hτ s₀, ?_⟩
    rw [hΔ]
    -- at this step, the convex function `d ↦ ‖(x - y) + τ (A + B[d]C)(x - y)‖` is largest
    -- at a vertex
    obtain ⟨d', hd', hle⟩ := exists_vertex_ge_of_convexOn
      (convexOn_norm_add_smul_vertexMap A B C (x - y) (x - y) (τ s₀)) hd
    obtain ⟨s, rfl⟩ := exists_vertexOf hd'
    have hle' : ‖(x - y) + τ s₀ • vertexMap A B C d (x - y)‖ ≤
        ‖(x - y) + τ s₀ • vertexMap A B C (vertexOf σ₁ σ₂ s) (x - y)‖ := hle
    -- the difference quotient at that vertex is nondecreasing in the step
    have hmono := norm_add_smul_quotient_mono (x - y)
      (vertexMap A B C (vertexOf σ₁ σ₂ s) (x - y)) (hτ s₀) (hs₀ s)
    have hquot : (‖(x - y) + τ s • vertexMap A B C (vertexOf σ₁ σ₂ s) (x - y)‖ -
        ‖x - y‖) / τ s ≤ b * ‖x - y‖ + ε := by
      rw [div_le_iff₀ (hτ s), mul_comm (b * ‖x - y‖ + ε) (τ s)]
      exact hτbd s
    have hstep := (div_le_iff₀ (hτ s₀)).1 (hmono.trans hquot)
    linarith

/-- Discrete-time vertex criterion: in any norm, every map `x ↦ Ax + Bψ(Cx)` with
elementwise `(σ₁, σ₂)` slope-restricted `ψ` is Lipschitz with constant `ρ` if and only if
every vertex map `A + B[d]C`, `d ∈ {σ₁, σ₂}ᵐ`, has induced norm at most `ρ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 9.11(iii). -/
@[blueprint "ctds:rem:Lure-vertices:discrete"
  (title := "Vertex criterion in discrete time")
  (statement := /-- In the setting of \cref{ctds:thm:Lure-vertices:i}, let $\rho \in \mathbb{R}$.
    The following statements are equivalent:
    \begin{enumerate}
    \item for every elementwise map $\psi$ whose components are $(\sigma_1, \sigma_2)$
      slope-restricted, the map $f(x) = A x + B \psi(C x)$ satisfies
      $\|f(x) - f(y)\| \le \rho \|x - y\|$ for all $x, y \in E$
    \item for every $d \in \{\sigma_1, \sigma_2\}^m$, the vertex map satisfies
      $\|(A + B [d] C) v\| \le \rho \|v\|$ for all $v \in E$.
    \end{enumerate}

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~9.11 (iii). -/)]
theorem lure_lipschitz_iff_vertices
    {A : E →ₗ[ℝ] E} {B : (Fin m → ℝ) →ₗ[ℝ] E} {C : E →ₗ[ℝ] (Fin m → ℝ)}
    {σ₁ σ₂ ρ : ℝ}
    (hσ : σ₁ ≤ σ₂) :
    (∀ ψ : Fin m → ℝ → ℝ, (∀ i, SlopeRestricted σ₁ σ₂ (ψ i)) →
        ∀ x y : E, ‖lureField A B C ψ x - lureField A B C ψ y‖ ≤ ρ * ‖x - y‖) ↔
      ∀ d : Fin m → ℝ, (∀ i, d i = σ₁ ∨ d i = σ₂) →
        ∀ v : E, ‖vertexMap A B C d v‖ ≤ ρ * ‖v‖ := by
  constructor
  · -- the linear members `ψᵢ(t) = dᵢ t` of the class realize the vertex maps
    intro H d hd v
    have hv := H _ (fun i ↦ slopeRestricted_const_mul (mem_box_of_vertex hσ (hd i))) v 0
    rw [lureField_const_mul, map_zero, sub_zero, sub_zero] at hv
    exact hv
  · intro H ψ hψ x y
    -- the increment is `(A + B[d]C)(x - y)` with `d` in the slope box
    obtain ⟨d, hd, hΔ⟩ := exists_lureField_sub hσ hψ x y
    -- the convex function `d ↦ ‖(A + B[d]C)(x - y)‖` is largest at a vertex
    have hconv := convexOn_norm_add_smul_vertexMap A B C (x - y) 0 1
    simp only [zero_add, one_smul] at hconv
    obtain ⟨d', hd', hle⟩ := exists_vertex_ge_of_convexOn hconv hd
    rw [hΔ]
    exact hle.trans (H d' hd' (x - y))

end Vertex

/-- In the Euclidean norm, the one-sided Lipschitz bound `osL₂(f) ≤ b` on `ℝⁿ` is the
inner-product inequality `(f x₁ - f x₂)ᵀ (x₁ - x₂) ≤ b ‖x₁ - x₂‖₂²`. -/
@[blueprint "lem:vectorNorm-oneSidedLipschitz-lpNorm-two-le-iff"
  (title := "Euclidean one-sided Lipschitz bounds")
  (latexEnv := "lemma")
  (statement := /-- For $f : \mathbb{R}^n \to \mathbb{R}^n$ and $b \in \mathbb{R}$, the one-sided
    Lipschitz constant of $f$ on $\mathbb{R}^n$ in the Euclidean norm
    (\cref{def:vectorNorm-oneSidedLipschitz}, \cref{def:vectorNorm-lpNorm}) satisfies
    $\operatorname{osL}_2(f) \le b$ if and only if
    $\bigl(f(x_1) - f(x_2)\bigr)^\top (x_1 - x_2) \le b \|x_1 - x_2\|_2^2$ for all
    $x_1, x_2 \in \mathbb{R}^n$. -/)]
theorem _root_.VectorNorm.oneSidedLipschitz_lpNorm_two_le_iff
    {f : (Fin n → ℝ) → Fin n → ℝ} {b : ℝ} :
    (lpNorm ℝ 2).oneSidedLipschitz Set.univ f ≤ b ↔
      ∀ x₁ x₂ : Fin n → ℝ, (f x₁ - f x₂) ⬝ᵥ (x₁ - x₂) ≤ b * lpNorm ℝ 2 (x₁ - x₂) ^ 2 := by
  -- `‖v‖₂² = vᵀv`, and the Euclidean norm is the weighted Euclidean norm of the identity
  simp only [lpNorm_two_sq_eq_dotProduct]
  rw [← VectorNorm.weightedEuclidean_one, VectorNorm.oneSidedLipschitz_weightedEuclidean_le_iff]
  simp only [Set.mem_univ, forall_const, one_mulVec]

/-- Vertex criterion in a weighted Euclidean norm: every Lur'e vector field with
elementwise `(σ₁, σ₂)` slope-restricted `ψ` satisfies
`(f x₁ - f x₂)ᵀ P (x₁ - x₂) ≤ -c (x₁ - x₂)ᵀ P (x₁ - x₂)` if and only if
`PJ_d + J_dᵀP ⪯ -2cP` for every vertex `J_d = A + B[d]C`, `d ∈ {σ₁, σ₂}ᵐ`.
Only the symmetry of `P` is used.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 9.11(i). -/
@[blueprint "ctds:rem:Lure-vertices:metric"
  (title := "Vertex criterion in a weighted Euclidean norm")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$, $B \in \mathbb{R}^{n \times m}$,
    $C \in \mathbb{R}^{m \times n}$, let $\sigma_1 \le \sigma_2$ and $c \in \mathbb{R}$, and let
    $P \in \mathbb{R}^{n \times n}$ be symmetric.  The following statements are equivalent:
    \begin{enumerate}
    \item for every elementwise map $\psi$ whose components are $(\sigma_1, \sigma_2)$
      slope-restricted (\cref{ctds:eq:Corless-slope-restricted:increment}), the Lur'e vector field
      $f(x) = A x + B \psi(C x)$ (\cref{ctds:eq:vector-field:Lure}) satisfies
      \[ \bigl(f(x_1) - f(x_2)\bigr)^\top P (x_1 - x_2) \le -c (x_1 - x_2)^\top P (x_1 - x_2)
        \qquad \text{for all } x_1, x_2 \in \mathbb{R}^n \]
    \item $P J_d + J_d^\top P \preceq -2 c P$ for every vertex matrix $J_d = A + B [d] C$,
      $d \in \{\sigma_1, \sigma_2\}^m$.
    \end{enumerate}
    For $P \succ 0$, the first statement is strong infinitesimal contractivity with rate $c$ in
    $\|\cdot\|_{2,P^{1/2}}$ of every system in the class.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~9.11 (i). -/)]
theorem lure_metric_iff_vertices
    {A P : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {σ₁ σ₂ c : ℝ}
    (hσ : σ₁ ≤ σ₂)
    (hP : P.IsSymm) :
    (∀ ψ : Fin m → ℝ → ℝ, (∀ i, SlopeRestricted σ₁ σ₂ (ψ i)) →
        ∀ x₁ x₂ : Fin n → ℝ,
          (lureField A.mulVecLin B.mulVecLin C.mulVecLin ψ x₁ -
              lureField A.mulVecLin B.mulVecLin C.mulVecLin ψ x₂) ⬝ᵥ (P *ᵥ (x₁ - x₂)) ≤
            -c * ((x₁ - x₂) ⬝ᵥ (P *ᵥ (x₁ - x₂)))) ↔
      ∀ d : Fin m → ℝ, (∀ i, d i = σ₁ ∨ d i = σ₂) →
        (-(P * (A + B * diagonal d * C) + (A + B * diagonal d * C)ᵀ * P +
            (2 * c) • P)).PosSemidef := by
  constructor
  · -- each vertex is realized by the linear member `ψᵢ(t) = dᵢ t` of the class
    intro H d hd
    have hlin : ∀ x : Fin n → ℝ,
        lureField A.mulVecLin B.mulVecLin C.mulVecLin (fun i t ↦ d i * t) x =
          (A + B * diagonal d * C) *ᵥ x := by
      intro x
      rw [lureField_mulVecLin, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
        show diagonal d *ᵥ (C *ᵥ x) = fun i ↦ d i * (C *ᵥ x) i from funext (mulVec_diagonal d _)]
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_of_isSymm (isSymm_lyapunov hP _ c).neg) fun v ↦ ?_
    -- the contraction inequality of the linear member at `x₁ = v`, `x₂ = 0`
    have h := H (fun i t ↦ d i * t)
      (fun i ↦ slopeRestricted_const_mul (mem_box_of_vertex hσ (hd i))) v 0
    simp only [hlin, mulVec_zero, sub_zero] at h
    rw [star_trivial, neg_mulVec, dotProduct_neg, dotProduct_lyapunov_mulVec hP]
    linarith
  · intro H
    -- every gain `d` in the slope box satisfies the inequality of the vertices
    have hvert : ∀ d : Fin m → ℝ, (∀ i, d i ∈ Set.Icc σ₁ σ₂) → ∀ v : Fin n → ℝ,
        ((A + B * diagonal d * C) *ᵥ v) ⬝ᵥ (P *ᵥ v) ≤ -c * (v ⬝ᵥ (P *ᵥ v)) := by
      intro d hd v
      -- `e ↦ (J_e v)ᵀ P v` is affine in `e`, hence convex
      have haff : ∀ e : Fin m → ℝ, ((A + B * diagonal e * C) *ᵥ v) ⬝ᵥ (P *ᵥ v) =
          (A *ᵥ v) ⬝ᵥ (P *ᵥ v) + e ⬝ᵥ (fun i ↦ (C *ᵥ v) i * (Bᵀ *ᵥ (P *ᵥ v)) i) := by
        intro e
        rw [add_mulVec, add_dotProduct, ← mulVec_mulVec, ← mulVec_mulVec, ← vecMul_transpose B,
          ← dotProduct_mulVec]
        simp only [dotProduct, mulVec_diagonal]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hconv : ConvexOn ℝ Set.univ
          (fun e : Fin m → ℝ ↦ ((A + B * diagonal e * C) *ᵥ v) ⬝ᵥ (P *ᵥ v)) := by
        refine ⟨convex_univ, fun d₁ _ d₂ _ a b _ _ hab ↦ le_of_eq ?_⟩
        simp only [haff, add_dotProduct, smul_dotProduct, smul_eq_mul]
        linear_combination (-((A *ᵥ v) ⬝ᵥ (P *ᵥ v))) * hab
      -- so it is largest at a vertex, where the matrix inequality applies
      obtain ⟨d', hd', hle⟩ := exists_vertex_ge_of_convexOn hconv hd
      have hpsd := (H d' hd').dotProduct_mulVec_nonneg v
      have hle' : ((A + B * diagonal d * C) *ᵥ v) ⬝ᵥ (P *ᵥ v) ≤
          ((A + B * diagonal d' * C) *ᵥ v) ⬝ᵥ (P *ᵥ v) := hle
      rw [star_trivial, neg_mulVec, dotProduct_neg, dotProduct_lyapunov_mulVec hP] at hpsd
      linarith
    intro ψ hψ x₁ x₂
    -- the increment of `ψ` is a diagonal gain in the slope box, so the increment of the
    -- field is `(A + B[d]C)(x₁ - x₂)`
    obtain ⟨d, hd, hinc⟩ := exists_diagonal_increment hσ hψ (C *ᵥ x₁) (C *ᵥ x₂)
    have hΔ : lureField A.mulVecLin B.mulVecLin C.mulVecLin ψ x₁ -
        lureField A.mulVecLin B.mulVecLin C.mulVecLin ψ x₂ =
          (A + B * diagonal d * C) *ᵥ (x₁ - x₂) := by
      rw [lureField_mulVecLin, lureField_mulVecLin, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
        mulVec_sub C, ← hinc]
      exact mulVec_add_mulVec_sub A B x₁ x₂ _ _
    rw [hΔ]
    exact hvert d hd (x₁ - x₂)

/-- The increment of `f(x) = -x + ψ(Kx)` paired with `Δx` is `-ΔxᵀΔx + ΔψᵀΔx`. -/
private theorem lureSkew_field_sub_dotProduct
    (K : Matrix (Fin n) (Fin n) ℝ)
    (ψ : Fin n → ℝ → ℝ)
    (x₁ x₂ : Fin n → ℝ) :
    (lureField (-LinearMap.id) LinearMap.id K.mulVecLin ψ x₁ -
        lureField (-LinearMap.id) LinearMap.id K.mulVecLin ψ x₂) ⬝ᵥ (x₁ - x₂) =
      -((x₁ - x₂) ⬝ᵥ (x₁ - x₂)) +
        (fun i ↦ ψ i ((K *ᵥ x₁) i) - ψ i ((K *ᵥ x₂) i)) ⬝ᵥ (x₁ - x₂) := by
  have e : lureField (-LinearMap.id) LinearMap.id K.mulVecLin ψ x₁ -
      lureField (-LinearMap.id) LinearMap.id K.mulVecLin ψ x₂ =
      -(x₁ - x₂) + fun i ↦ ψ i ((K *ᵥ x₁) i) - ψ i ((K *ᵥ x₂) i) := by
    funext i
    simp only [lureField, LinearMap.neg_apply, LinearMap.id_apply, Matrix.mulVecLin_apply,
      Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
    ring
  rw [e, add_dotProduct, neg_dotProduct]

/-- The gain bound `([d]Kx)ᵀx ≤ (b + 1) xᵀx`, for every gain `d ∈ [0,1]ⁿ`, bounds every
off-diagonal block: `‖K_{S,Sᶜ}‖₂ ≤ 2(b + 1)`.  The vertex `d = 1_S` at `x = ‖w‖₂ v + ‖v‖₂ w`
gives the block bound at `(v, w)`. -/
private theorem offBlockNormLe_of_gain_bound
    {K : Matrix (Fin n) (Fin n) ℝ} {b : ℝ}
    (hn : 0 < n)
    (hK : Kᵀ = -K)
    (hgain : ∀ d : Fin n → ℝ, (∀ i, 0 ≤ d i ∧ d i ≤ 1) → ∀ x : Fin n → ℝ,
      (fun i ↦ d i * (K *ᵥ x) i) ⬝ᵥ x ≤ (b + 1) * (x ⬝ᵥ x))
    (S : Finset (Fin n)) :
    OffBlockNormLe K S (2 * (b + 1)) := by
  have hskew := dotProduct_mulVec_self_of_skew hK
  -- a vector of Euclidean norm zero vanishes
  have hzero : ∀ u : Fin n → ℝ, lpNorm ℝ 2 u = 0 → u = 0 := fun u h0 ↦
    dotProduct_self_eq_zero.1 (by rw [← lpNorm_two_sq_eq_dotProduct, h0]; ring)
  -- the gain `d = 0` gives `b + 1 ≥ 0`, since `n ≥ 1`
  have hb : 0 ≤ b + 1 := by
    simpa using hgain 0 (fun _ ↦ ⟨le_rfl, zero_le_one⟩) (Pi.single ⟨0, hn⟩ 1)
  refine ⟨by linarith, fun v w hv hw ↦ ?_⟩
  -- the vertex `d = 1_S`
  obtain ⟨d, hd1, hd0⟩ : ∃ d : Fin n → ℝ, (∀ i, i ∈ S → d i = 1) ∧ (∀ i, i ∉ S → d i = 0) :=
    ⟨fun i ↦ if i ∈ S then 1 else 0, fun i hi ↦ by simp [hi], fun i hi ↦ by simp [hi]⟩
  have hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1 := fun i ↦ by
    by_cases hi : i ∈ S <;> simp [hd1 i, hd0 i, hi]
  -- `[d](αv + βw) = αv`, since `v` lives on `S` and `w` on `Sᶜ`
  have hpair : ∀ (y : Fin n → ℝ) (α β : ℝ),
      (fun i ↦ d i * y i) ⬝ᵥ (α • v + β • w) = α * (v ⬝ᵥ y) := by
    intro y α β
    simp only [dotProduct, Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ S
    · rw [hd1 i hi, hw i hi]
      ring
    · rw [hd0 i hi, hv i hi]
      ring
  have hvw : v ⬝ᵥ w = 0 := dotProduct_eq_zero_of_disjoint hv hw
  -- the vertex inequality at `x = αv + βw`: `αβ vᵀKw ≤ (b+1)(α² vᵀv + β² wᵀw)`
  have hquad : ∀ α β : ℝ, α * β * (v ⬝ᵥ (K *ᵥ w)) ≤
      (b + 1) * (α ^ 2 * (v ⬝ᵥ v) + β ^ 2 * (w ⬝ᵥ w)) := by
    intro α β
    have e1 : v ⬝ᵥ (K *ᵥ (α • v + β • w)) = β * (v ⬝ᵥ (K *ᵥ w)) := by
      simp only [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
      linear_combination α * hskew v
    have e2 : (α • v + β • w) ⬝ᵥ (α • v + β • w) =
        α ^ 2 * (v ⬝ᵥ v) + β ^ 2 * (w ⬝ᵥ w) := by
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, dotProduct_comm w v]
      linear_combination (2 * α * β) * hvw
    have h := hgain d hd (α • v + β • w)
    rw [hpair (K *ᵥ (α • v + β • w)) α β, e1, e2] at h
    linarith
  -- the choice `α = ‖w‖₂`, `β = ‖v‖₂`
  have h := hquad (lpNorm ℝ 2 w) (lpNorm ℝ 2 v)
  rw [← lpNorm_two_sq_eq_dotProduct v, ← lpNorm_two_sq_eq_dotProduct w] at h
  rcases (mul_nonneg (lpNorm_two_nonneg v) (lpNorm_two_nonneg w)).eq_or_lt with h0 | hpos
  · -- one of the two vectors vanishes
    rw [← h0, mul_zero]
    rcases mul_eq_zero.1 h0.symm with hv0 | hw0
    · rw [hzero v hv0, zero_dotProduct]
    · rw [hzero w hw0, mulVec_zero, dotProduct_zero]
  · -- divide by `‖v‖₂ ‖w‖₂ > 0`
    by_contra hc
    push Not at hc
    nlinarith [mul_pos hpos (sub_pos.2 hc)]

/-- Conversely, the block bounds `‖K_{S,Sᶜ}‖₂ ≤ 2(b + 1)` give the gain bound
`([d]Kv)ᵀv ≤ (b + 1) vᵀv` for every gain `d ∈ [0,1]ⁿ`.  The worst vertex is the indicator of
`S = {i : (Kv)ᵢ vᵢ > 0}`. -/
private theorem gain_bound_of_offBlockNormLe
    {K : Matrix (Fin n) (Fin n) ℝ} {b : ℝ}
    (hK : Kᵀ = -K)
    (H : ∀ S : Finset (Fin n), OffBlockNormLe K S (2 * (b + 1)))
    {d : Fin n → ℝ}
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1)
    (v : Fin n → ℝ) :
    (fun i ↦ d i * (K *ᵥ v) i) ⬝ᵥ v ≤ (b + 1) * (v ⬝ᵥ v) := by
  have hskew := dotProduct_mulVec_self_of_skew hK
  have hb : 0 ≤ b + 1 := by linarith [(H ∅).1]
  -- the worst vertex: `S` collects the indices with `(Kv)ᵢ vᵢ > 0`
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin n), ∀ i, i ∈ S ↔ 0 < (K *ᵥ v) i * v i :=
    ⟨Finset.filter (fun i ↦ 0 < (K *ᵥ v) i * v i) Finset.univ, fun i ↦ by simp⟩
  -- split `v = p + q` with `p` supported on `S` and `q` on `Sᶜ`
  obtain ⟨p, hp1, hp0⟩ : ∃ p : Fin n → ℝ,
      (∀ i, i ∈ S → p i = v i) ∧ (∀ i, i ∉ S → p i = 0) :=
    ⟨fun i ↦ if i ∈ S then v i else 0, fun i hi ↦ by simp [hi], fun i hi ↦ by simp [hi]⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin n → ℝ, q = v - p := ⟨_, rfl⟩
  have hq0 : ∀ i, i ∈ S → q i = 0 := fun i hi ↦ by
    rw [hq, Pi.sub_apply, hp1 i hi, sub_self]
  have hvpq : v = p + q := by rw [hq]; abel
  have hpq : p ⬝ᵥ q = 0 := dotProduct_eq_zero_of_disjoint hp0 hq0
  have hvv : v ⬝ᵥ v = p ⬝ᵥ p + q ⬝ᵥ q := by
    rw [hvpq]
    simp only [add_dotProduct, dotProduct_add, dotProduct_comm q p]
    linear_combination 2 * hpq
  -- termwise: `dᵢ (Kv)ᵢ vᵢ ≤ max((Kv)ᵢ vᵢ, 0) = pᵢ (Kv)ᵢ`
  have hsum : (fun i ↦ d i * (K *ᵥ v) i) ⬝ᵥ v ≤ p ⬝ᵥ (K *ᵥ v) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    change d i * (K *ᵥ v) i * v i ≤ p i * (K *ᵥ v) i
    by_cases hi : i ∈ S
    · have hc : 0 < (K *ᵥ v) i * v i := (hS i).1 hi
      rw [hp1 i hi]
      nlinarith [mul_nonneg (sub_nonneg.2 (hd i).2) hc.le]
    · have hc : (K *ᵥ v) i * v i ≤ 0 := not_lt.1 fun h ↦ hi ((hS i).2 h)
      rw [hp0 i hi, zero_mul]
      nlinarith [mul_nonneg (hd i).1 (sub_nonneg.2 hc)]
  -- `pᵀKv = pᵀKq`, by skew-symmetry
  have hpK : p ⬝ᵥ (K *ᵥ v) = p ⬝ᵥ (K *ᵥ q) := by
    rw [hvpq, mulVec_add, dotProduct_add, hskew p, zero_add]
  -- the bound on the block `K_{S,Sᶜ}`
  have hblk := (H S).2 p q hp0 hq0
  -- `2‖p‖₂‖q‖₂ ≤ ‖p‖₂² + ‖q‖₂² = ‖v‖₂²`
  have hamgm : 2 * (b + 1) * (lpNorm ℝ 2 p * lpNorm ℝ 2 q) ≤ (b + 1) * (v ⬝ᵥ v) := by
    rw [hvv, ← lpNorm_two_sq_eq_dotProduct p, ← lpNorm_two_sq_eq_dotProduct q]
    nlinarith [mul_nonneg hb (sq_nonneg (lpNorm ℝ 2 p - lpNorm ℝ 2 q))]
  linarith

/-- Skew-symmetric feedback: for `Kᵀ = -K`, every field `x ↦ -x + ψ(Kx)` with elementwise
`(0, 1)` slope-restricted `ψ` has Euclidean one-sided Lipschitz constant at most `b` if and
only if `‖K_{S,Sᶜ}‖₂ ≤ 2(b + 1)` for every `S ⊆ {1, …, n}`.  For each `b` this gives the
equality `sup_ψ osL₂(f) = -1 + ½ max_S ‖K_{S,Sᶜ}‖₂`.  The statement assumes `n ≥ 1`; for
`n = 0` the left side holds for every `b`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 9.12(i). -/
@[blueprint "ctds:cor:Lure-skew:i"
  (title := "Skew-symmetric feedback: worst-case one-sided Lipschitz bound")
  (latexEnv := "corollary")
  (statement := /-- Let $n \ge 1$, let $K \in \mathbb{R}^{n \times n}$ satisfy $K^\top = -K$, and
    let $b \in \mathbb{R}$. Every vector field $f(x) = -x + \psi(K x)$
    (\cref{ctds:eq:vector-field:Lure}) with $\psi$ elementwise and $(0, 1)$ slope-restricted
    (\cref{ctds:eq:Corless-slope-restricted:increment}) has Euclidean one-sided Lipschitz constant
    at most $b$ (\cref{def:vectorNorm-oneSidedLipschitz}) if and only if
    \[ \|K_{S,S^c}\|_2 \le 2 (b + 1) \qquad \text{for every } S \subseteq \{1, \dots, n\} \]
    (\cref{def:lure-offBlockNormLe}).  For each $b$ this is the equality
    $\sup_\psi \operatorname{osL}_2(f) = -1 + \frac{1}{2} \max_S \|K_{S,S^c}\|_2$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~9.12 (i). -/)]
theorem lureSkew_osL_le_iff
    {K : Matrix (Fin n) (Fin n) ℝ} {b : ℝ}
    (hn : 0 < n)
    (hK : Kᵀ = -K) :
    (∀ ψ : Fin n → ℝ → ℝ, (∀ i, SlopeRestricted 0 1 (ψ i)) →
        (lpNorm ℝ 2).oneSidedLipschitz Set.univ
          (lureField (-LinearMap.id) LinearMap.id K.mulVecLin ψ) ≤ b) ↔
      ∀ S : Finset (Fin n), OffBlockNormLe K S (2 * (b + 1)) := by
  -- the Euclidean one-sided Lipschitz bound as an inner-product inequality
  simp only [VectorNorm.oneSidedLipschitz_lpNorm_two_le_iff]
  -- both sides are equivalent to the gain bound `([d]Kx)ᵀx ≤ (b + 1) xᵀx`, `d ∈ [0,1]ⁿ`
  constructor
  · -- the linear member `ψᵢ(t) = dᵢ t` of the class, tested at `x₁ = x`, `x₂ = 0`
    intro H
    refine offBlockNormLe_of_gain_bound hn hK fun d hd x ↦ ?_
    have h := H (fun i t ↦ d i * t) (fun i ↦ slopeRestricted_const_mul (hd i)) x 0
    rw [lureSkew_field_sub_dotProduct, lpNorm_two_sq_eq_dotProduct] at h
    simp only [mulVec_zero, Pi.zero_apply, mul_zero, sub_zero] at h
    linarith
  · -- the increment of `ψ` is a diagonal gain `d ∈ [0,1]ⁿ`
    intro H ψ hψ x₁ x₂
    obtain ⟨d, hd, hinc⟩ :=
      exists_diagonal_increment (zero_le_one : (0 : ℝ) ≤ 1) hψ (K *ᵥ x₁) (K *ᵥ x₂)
    have hcomp : (fun i ↦ ψ i ((K *ᵥ x₁) i) - ψ i ((K *ᵥ x₂) i)) =
        fun i ↦ d i * (K *ᵥ (x₁ - x₂)) i := by
      funext i
      have hi := congrFun hinc i
      rw [mulVec_diagonal, ← mulVec_sub] at hi
      exact hi
    rw [lureSkew_field_sub_dotProduct, lpNorm_two_sq_eq_dotProduct, hcomp]
    linarith [gain_bound_of_offBlockNormLe hK H hd (x₁ - x₂)]

/-- Skew-symmetric feedback: the class is strongly infinitesimally contracting in the
Euclidean norm, with a common rate `c > 0`, if and only if `max_S ‖K_{S,Sᶜ}‖₂ < 2`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 9.12(ii). -/
@[blueprint "ctds:cor:Lure-skew:ii"
  (title := "Skew-symmetric feedback: absolute contractivity")
  (latexEnv := "corollary")
  (statement := /-- In the setting of \cref{ctds:cor:Lure-skew:i}, there exists $c > 0$ such that
    every vector field $f(x) = -x + \psi(K x)$ with $\psi$ elementwise and $(0, 1)$
    slope-restricted has Euclidean one-sided Lipschitz constant at most $-c$
    (\cref{def:vectorNorm-oneSidedLipschitz}) if and only if there exists $r < 2$ with
    $\|K_{S,S^c}\|_2 \le r$ for every $S \subseteq \{1, \dots, n\}$
    (\cref{def:lure-offBlockNormLe}). Thus the class is strongly infinitesimally
    contracting in the Euclidean norm with a common rate exactly when $\max_S \|K_{S,S^c}\|_2 < 2$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~9.12 (ii). -/)]
theorem lureSkew_contracting_iff
    {K : Matrix (Fin n) (Fin n) ℝ}
    (hn : 0 < n)
    (hK : Kᵀ = -K) :
    (∃ c > (0 : ℝ), ∀ ψ : Fin n → ℝ → ℝ, (∀ i, SlopeRestricted 0 1 (ψ i)) →
        (lpNorm ℝ 2).oneSidedLipschitz Set.univ
          (lureField (-LinearMap.id) LinearMap.id K.mulVecLin ψ) ≤ ((-c : ℝ) : EReal)) ↔
      ∃ r < (2 : ℝ), ∀ S : Finset (Fin n), OffBlockNormLe K S r := by
  -- by statement (i) with `b = -c`, the class has the common rate `c` exactly when
  -- `‖K_{S,Sᶜ}‖₂ ≤ 2(1 - c)` for every `S`
  constructor
  · -- a common rate `c > 0` gives the bound `r = 2(1 - c) < 2`
    rintro ⟨c, hc, h⟩
    exact ⟨2 * (-c + 1), by linarith, (lureSkew_osL_le_iff hn hK).1 h⟩
  · -- a bound `r < 2` gives the common rate `c = (2 - r)/2 > 0`
    rintro ⟨r, hr, h⟩
    have e : 2 * (-((2 - r) / 2) + 1) = r := by ring
    refine ⟨(2 - r) / 2, by linarith, (lureSkew_osL_le_iff hn hK).2 ?_⟩
    intro S
    rw [e]
    exact h S

/-- Skew-symmetric feedback in three dimensions: the one-sided Lipschitz bound `b` holds for
the whole class if and only if every row `kᵢ` of `K` has `‖kᵢ‖₂ ≤ 2(b + 1)`, that is,
`sup_ψ osL₂(f) = -1 + ½ maxᵢ ‖kᵢ‖₂`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 9.12(iii). -/
@[blueprint "ctds:cor:Lure-skew:iii"
  (title := "Skew-symmetric feedback in three dimensions")
  (latexEnv := "corollary")
  (statement := /-- Let $K \in \mathbb{R}^{3 \times 3}$ satisfy $K^\top = -K$, with rows $k_1^\top$,
    $k_2^\top$, $k_3^\top$, and let $b \in \mathbb{R}$. Every vector field $f(x) = -x + \psi(K x)$
    (\cref{ctds:eq:vector-field:Lure}) with $\psi$ elementwise and $(0, 1)$ slope-restricted
    (\cref{ctds:eq:Corless-slope-restricted:increment}) has Euclidean one-sided Lipschitz constant
    at most $b$ (\cref{def:vectorNorm-oneSidedLipschitz}) if and only if $\|k_i\|_2 \le 2 (b + 1)$
    (\cref{def:vectorNorm-lpNorm}) for $i \in \{1, 2, 3\}$. That is,
    $\sup_\psi \operatorname{osL}_2(f) = -1 + \frac{1}{2} \max_i \|k_i\|_2$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~9.12 (iii). -/)]
theorem lureSkew_three_osL_le_iff
    {K : Matrix (Fin 3) (Fin 3) ℝ} {b : ℝ}
    (hK : Kᵀ = -K) :
    (∀ ψ : Fin 3 → ℝ → ℝ, (∀ i, SlopeRestricted 0 1 (ψ i)) →
        (lpNorm ℝ 2).oneSidedLipschitz Set.univ
          (lureField (-LinearMap.id) LinearMap.id K.mulVecLin ψ) ≤ b) ↔
      ∀ i, lpNorm ℝ 2 (K i) ≤ 2 * (b + 1) := by
  -- by statement (i), the bound is `‖K_{S,Sᶜ}‖₂ ≤ 2(b + 1)` for every `S ⊆ {1, 2, 3}`
  rw [lureSkew_osL_le_iff (by norm_num) hK]
  -- the diagonal of a skew-symmetric matrix vanishes
  have hdiag : ∀ i, K i i = 0 := fun i ↦ by
    have h := congrFun (congrFun hK i) i
    rw [transpose_apply, Matrix.neg_apply] at h
    linarith
  -- a vector supported on the single index `i` pairs through its `i`th coordinate
  have hsupp : ∀ (i : Fin 3) (v u : Fin 3 → ℝ), (∀ k, k ≠ i → v k = 0) →
      v ⬝ᵥ u = v i * u i := fun i v u hv ↦
    Finset.sum_eq_single i (fun k _ hk ↦ by rw [hv k hk, zero_mul]) (by simp)
  -- for `n = 3`, every subset or its complement is contained in a singleton
  have hpig : ∀ S : Finset (Fin 3), ∃ i : Fin 3,
      (∀ k, k ≠ i → k ∉ S) ∨ (∀ k, k ≠ i → k ∈ S) := by
    decide
  constructor
  · -- the singleton `S = {i}`, tested at `v = eᵢ` and `w = kᵢ` (allowed since `Kᵢᵢ = 0`)
    intro H i
    have h := (H {i}).2 (Pi.single i 1) (K i)
      (fun k hk ↦ Pi.single_eq_of_ne (by simpa using hk) 1)
      (fun j hj ↦ by rw [Finset.mem_singleton.1 hj]; exact hdiag i)
    -- `eᵢᵀ K kᵢ = ‖kᵢ‖₂²` and `‖eᵢ‖₂ = 1`
    have e1 : (K *ᵥ K i) i = lpNorm ℝ 2 (K i) ^ 2 := by
      rw [lpNorm_two_sq_eq_dotProduct]
      rfl
    have hn1 : lpNorm ℝ 2 (Pi.single i (1 : ℝ)) = 1 :=
      (pow_left_inj₀ (lpNorm_two_nonneg _) zero_le_one two_ne_zero).1
        (by rw [lpNorm_two_sq_eq_dotProduct]; simp)
    rw [single_dotProduct, one_mul, e1, hn1, one_mul] at h
    -- `‖kᵢ‖₂² ≤ r ‖kᵢ‖₂` gives `‖kᵢ‖₂ ≤ r`
    nlinarith [(H {i}).1, lpNorm_two_nonneg (K i)]
  · intro hrows S
    -- if `v` is supported on `{i}`, then `|vᵀKw| = |vᵢ| |kᵢᵀw| ≤ ‖v‖₂ ‖kᵢ‖₂ ‖w‖₂`
    have hrow : ∀ (i : Fin 3) (v w : Fin 3 → ℝ), (∀ k, k ≠ i → v k = 0) →
        |v ⬝ᵥ (K *ᵥ w)| ≤ 2 * (b + 1) * (lpNorm ℝ 2 v * lpNorm ℝ 2 w) := by
      intro i v w hv
      have e : v ⬝ᵥ (K *ᵥ w) = v i * (K i ⬝ᵥ w) := hsupp i v (K *ᵥ w) hv
      calc |v ⬝ᵥ (K *ᵥ w)| = |v i| * |K i ⬝ᵥ w| := by rw [e, abs_mul]
        _ ≤ lpNorm ℝ 2 v * (lpNorm ℝ 2 (K i) * lpNorm ℝ 2 w) :=
            mul_le_mul (abs_apply_le_lpNorm_two v i) (abs_dotProduct_le_lpNorm_two _ _)
              (abs_nonneg _)
              (lpNorm_two_nonneg v)
        _ ≤ lpNorm ℝ 2 v * (2 * (b + 1) * lpNorm ℝ 2 w) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hrows i) (lpNorm_two_nonneg w)) (lpNorm_two_nonneg v)
        _ = 2 * (b + 1) * (lpNorm ℝ 2 v * lpNorm ℝ 2 w) := by ring
    refine ⟨(lpNorm_two_nonneg (K 0)).trans (hrows 0), fun v w hv hw ↦ ?_⟩
    obtain ⟨i, hi | hi⟩ := hpig S
    · -- `S ⊆ {i}`: the submatrix is part of row `i`
      exact (le_abs_self _).trans (hrow i v w fun k hk ↦ hv k (hi k hk))
    · -- `Sᶜ ⊆ {i}`: by skew-symmetry, the submatrix is part of minus row `i`
      rw [dotProduct_mulVec_of_skew hK, mul_comm (lpNorm ℝ 2 v)]
      exact (neg_le_abs _).trans (hrow i w v fun k hk ↦ hw k (hi k hk))

end Lure

/-! ### The vertex criterion in the language of systems -/

namespace ContinuousSystem

open Lure

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Vertex criterion for systems: if every vertex map `A + B[d]C`, `d ∈ {σ₁, σ₂}ᵐ`, has
one-sided Lipschitz constant at most `-c`, then every system whose state equation is a Lur'e
vector field `x ↦ Ax + Bψ(Cx)` with elementwise `(σ₁, σ₂)` slope-restricted `ψ` is
infinitesimally contracting with rate `c`, under every input. -/
@[blueprint "cor:lure-vertices-system"
  (title := "Absolute contractivity from the vertices")
  (latexEnv := "corollary")
  (statement := /-- In the setting of \cref{ctds:thm:Lure-vertices:i}, let every vertex map
    $A + B [d] C$, $d \in \{\sigma_1, \sigma_2\}^m$, have one-sided Lipschitz
    constant at most $-c$ (\cref{def:oneSidedLipschitz}).  Then every continuous-time system
    (\cref{def:continuousSystem}) on $E$ with state equation $\dot x = A x + B \psi(C x)$
    (\cref{ctds:eq:vector-field:Lure}), $\psi$ elementwise $(\sigma_1, \sigma_2)$
    slope-restricted, is infinitesimally contracting with rate $c$ on $E$ under every input
    (\cref{def:continuousSystem-isInfinitesimallyContractingOn}). -/)]
theorem isInfinitesimallyContractingOn_of_lure_vertices
    {A : E →ₗ[ℝ] E} {B : (Fin m → ℝ) →ₗ[ℝ] E} {C : E →ₗ[ℝ] (Fin m → ℝ)}
    {σ₁ σ₂ c : ℝ}
    (hσ : σ₁ ≤ σ₂)
    (hv : ∀ d : Fin m → ℝ, (∀ i, d i = σ₁ ∨ d i = σ₂) →
      osL (⇑(vertexMap A B C d)) ≤ ((-c : ℝ) : EReal))
    {ψ : Fin m → ℝ → ℝ} (hψ : ∀ i, SlopeRestricted σ₁ σ₂ (ψ i))
    {U Y : Type*} (s : ContinuousSystem E U Y)
    (hF : ∀ t x v, s.F t x v = lureField A B C ψ x)
    (w : ℝ → U) :
    s.IsInfinitesimallyContractingOn w Set.univ c := by
  refine Filter.Eventually.of_forall fun t ↦ ?_
  -- at every time the vector field is the Lur'e vector field
  have hfield : s.vectorField w t = lureField A B C ψ := funext fun x ↦ hF t x (w t)
  rw [hfield]
  exact (lure_osL_le_iff_vertices hσ).2 hv ψ hψ

end ContinuousSystem

namespace DiscreteSystem

open Lure

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Discrete-time vertex criterion for systems: if every vertex map `A + B[d]C`,
`d ∈ {σ₁, σ₂}ᵐ`, has induced
norm at most `ρ`, then every discrete-time system whose next-state map is a Lur'e map
`x ↦ Ax + Bψ(Cx)` with elementwise `(σ₁, σ₂)` slope-restricted `ψ` is contracting with factor
`ρ`, under every input sequence. -/
@[blueprint "cor:lure-vertices-discrete-system"
  (title := "Discrete-time contractivity from the vertices")
  (latexEnv := "corollary")
  (statement := /-- In the setting of \cref{ctds:rem:Lure-vertices:discrete}, let $\rho \ge 0$
    and let every vertex map satisfy $\|(A + B [d] C) v\| \le \rho \|v\|$ for all $v \in E$.
    Then every discrete-time system (\cref{def:discreteSystem}) on $E$ with next-state map
    $x \mapsto A x + B \psi(C x)$ (\cref{ctds:eq:vector-field:Lure}), $\psi$ elementwise
    $(\sigma_1, \sigma_2)$ slope-restricted, is contracting with factor $\rho$ on $E$ under every
    input sequence (\cref{ctds:def:discrete-contractivity}). -/)]
theorem isContractingOn_of_lure_vertices
    {A : E →ₗ[ℝ] E} {B : (Fin m → ℝ) →ₗ[ℝ] E} {C : E →ₗ[ℝ] (Fin m → ℝ)}
    {σ₁ σ₂ : ℝ} {ρ : NNReal}
    (hσ : σ₁ ≤ σ₂)
    (hv : ∀ d : Fin m → ℝ, (∀ i, d i = σ₁ ∨ d i = σ₂) →
      ∀ v : E, ‖vertexMap A B C d v‖ ≤ ρ * ‖v‖)
    {ψ : Fin m → ℝ → ℝ} (hψ : ∀ i, SlopeRestricted σ₁ σ₂ (ψ i))
    {U Y : Type*} (s : DiscreteSystem E U Y)
    (hF : ∀ k x v, s.F k x v = lureField A B C ψ x)
    (w : ℕ → U) :
    s.IsContractingOn w Set.univ ρ := by
  intro k
  rw [lipschitzConstant_le_iff]
  refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  simpa only [DiscreteSystem.vectorField, hF] using
    (lure_lipschitz_iff_vertices hσ).2 hv ψ hψ x y

end DiscreteSystem
