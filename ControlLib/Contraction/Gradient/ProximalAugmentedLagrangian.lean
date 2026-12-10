/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Analysis.ConvexAnalysis.MoreauEnvelope
public import ControlLib.Analysis.FrechetDerivative
public import ControlLib.Contraction.Gradient.PrimalDual
public import ControlLib.Contraction.Norms.WeightedNorm
public import ControlLib.Systems.Continuous
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Architect
import ControlLib.Analysis.ConvexAnalysis.CocoerciveGradient
import ControlLib.Contraction.Norms.LipschitzAlmostEverywhere
import ControlLib.Contraction.Properties.Equilibrium

/-!
# Proximal augmented Lagrangian dynamics

For the composite problem `min_x E(x) + R(A x)`, with `E : X → ℝ` smooth, `R : Λ → EReal` closed,
convex and proper, and `A : X →L[ℝ] Λ`, the *proximal augmented Lagrangian* with penalty
parameter `γ > 0` is

    L_prox(x, λ) = E(x) + M_{γR}(A x + γλ) - (γ/2) ‖λ‖²,

the minimum over the slack `y` of the augmented Lagrangian of the constraint `A x = y`.  Its
primal-dual field on `X × Λ` with the `ℓ²` product norm, with dual time constant `τ > 0`, is

    ẋ = -∇E(x) - A† ∇M_{γR}(A x + γλ),   τ λ̇ = γ (∇M_{γR}(A x + γλ) - λ).

It needs only the proximal operator of `R`, not of `R ∘ A`.  Its equilibria are the KKT pairs
`∇E(x⋆) + A† λ⋆ = 0`, `λ⋆ ∈ ∂R(A x⋆)`, and under curvature bounds on `E` and `A A† ⪰ a_min I` it
is strongly infinitesimally contracting in a weighted Euclidean norm, for every `γ > 0`.

## Main definitions

* `proximalAugmentedLagrangian γ E R A` — the proximal augmented Lagrangian `L_prox`.
* `proximalAugmentedLagrangianField γ τ E R A` — its primal-dual field.
* `augmentedSaddleOperator γ τ A B G` — the augmented saddle operator `S_aug`, the Jacobian of the
  field at almost every point.

The common weight `P_γ` that certifies contraction is the saddle weight
`PrimalDual.saddleWeight τ (2 * c) A` of the primal-dual dynamics at `ζ = 2c`, `c` the rate.

## Main results

* `smul_baseWeight_le_saddleWeight_augmented`, `saddleWeight_le_smul_baseWeight_augmented`,
  `isStrictlyPositive_saddleWeight_augmented`, `augmentedSaddleOperator_lmi` — the weight lies
  between `½ diag(I, τI)` and `³⁄₂ diag(I, τI)`, is positive definite, and
  `S_aug† P + P S_aug ⪯ -2c P` for every admissible `B` and `G`.
* `proximalAugmentedLagrangianField_eq_zero_iff` — equilibria are KKT pairs.
* `oneSidedLipschitz_proximalAugmentedLagrangianField_le` — contraction in the weighted norm.
* `existsUnique_kkt_of_proximalAugmentedLagrangian`,
  `IsTrajectoryOn.weightedInner_sub_le_of_proximalAugmentedLagrangian` — the unique KKT pair and
  exponential convergence to it.
* The inequality-constrained case `R = ι_{y ≤ b}`: forward invariance of `λ ≥ 0`, the
  constrained minimizer and its multiplier, and the piecewise-constant Jacobian.
-/

@[expose] public section

open Set MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace Gradient

variable {X Λ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ] [FiniteDimensional ℝ Λ]

/-! ### The augmented saddle operator and its common weight -/

section SaddleOperator

/-- **The augmented saddle operator**
`S_aug = [[-B - γ⁻¹ A† G A, -A† G], [τ⁻¹ G A, -τ⁻¹ γ (I - G)]]` on `X × Λ` with the `ℓ²` product
norm.  For `B` the Hessian of `E` and `G = I - D prox_{γR}` it is the Jacobian of the proximal
augmented Lagrangian field.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equations (8.68) and
(8.110). -/
@[blueprint "ctds:eq:prox-saddle"
  (title := "Augmented saddle operator")
  (statement := /-- Let $X$, $\Lambda$ be finite-dimensional real inner product spaces,
    $A : X \to \Lambda$, $B : X \to X$ and $G : \Lambda \to \Lambda$ linear, and
    $\gamma, \tau \in \mathbb{R}$.  The \emph{augmented saddle operator} on $X \times \Lambda$
    with the $\ell^2$ product inner product is the block operator
    (\cref{def:continuousLinearMap-fromBlocks})
    \[ \mathcal{S}_{\mathrm{aug}} = \begin{bmatrix}
        -B - \gamma^{-1} A^\top G A & -A^\top G \\
        \tau^{-1} G A & -\tau^{-1} \gamma (I - G)
      \end{bmatrix}, \]
    where $A^\top$ is the adjoint of $A$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), equations~(8.68)
    and~(8.110). -/)]
noncomputable def augmentedSaddleOperator (γ τ : ℝ) (A : X →L[ℝ] Λ) (B : X →L[ℝ] X)
    (G : Λ →L[ℝ] Λ) : WithLp 2 (X × Λ) →L[ℝ] WithLp 2 (X × Λ) :=
  fromBlocks (-B - γ⁻¹ • (adjoint A ∘L G ∘L A)) (-(adjoint A ∘L G)) (τ⁻¹ • (G ∘L A))
    (-(τ⁻¹ * γ) • (1 - G))

variable {A : X →L[ℝ] Λ} {γ τ c a_min b_min b_max : ℝ}

/-- The rate `c = min{b_min/4, a_min/(8τ b_max), γ/(5τ), ½√(b_min a_min/γ)}` is positive and below
each of the four bounds. -/
private lemma rate_bounds
    (hγ : 0 < γ)
    (hτ : 0 < τ)
    (hb_min : 0 < b_min)
    (hb : b_min ≤ b_max)
    (ha_min : 0 < a_min)
    (hc : c = min (min (min (b_min / 4) (a_min / (8 * τ * b_max))) (γ / (5 * τ)))
      (√(b_min * a_min / γ) / 2)) :
    0 < c ∧ c ≤ b_min / 4 ∧ c ≤ a_min / (8 * τ * b_max) ∧ c ≤ γ / (5 * τ) ∧
      c ≤ √(b_min * a_min / γ) / 2 := by
  have hb_max : 0 < b_max := hb_min.trans_le hb
  subst hc
  refine ⟨lt_min (lt_min (lt_min (by positivity) (by positivity)) (by positivity))
    (by positivity), (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
    (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩

/-- The coupling `ζ = 2c` of the common weight satisfies `4 τ ζ² ≤ a_min`:
`16 τ c² ≤ 16 τ (b_min/4) (a_min/(8τ b_max)) = b_min a_min / (2 b_max) ≤ a_min`. -/
private lemma four_mul_sq_two_mul_rate_le
    (hγ : 0 < γ)
    (hτ : 0 < τ)
    (hb_min : 0 < b_min)
    (hb : b_min ≤ b_max)
    (ha_min : 0 < a_min)
    (hc : c = min (min (min (b_min / 4) (a_min / (8 * τ * b_max))) (γ / (5 * τ)))
      (√(b_min * a_min / γ) / 2)) :
    4 * τ * (2 * c) ^ 2 ≤ a_min := by
  have hb_max : 0 < b_max := hb_min.trans_le hb
  obtain ⟨hc₀, hc₁, hc₂, -, -⟩ := rate_bounds hγ hτ hb_min hb ha_min hc
  have h : c * c ≤ b_min / 4 * (a_min / (8 * τ * b_max)) :=
    mul_le_mul hc₁ hc₂ hc₀.le (by positivity)
  calc 4 * τ * (2 * c) ^ 2 = 16 * τ * (c * c) := by ring
    _ ≤ 16 * τ * (b_min / 4 * (a_min / (8 * τ * b_max))) := by gcongr
    _ = a_min * (b_min / (2 * b_max)) := by field_simp; ring
    _ ≤ a_min * 1 := by
        gcongr
        rw [div_le_one (by positivity)]
        linarith
    _ = a_min := mul_one a_min

/-- **Sandwich bounds for the common weight, lower bound**: with
`c = min{b_min/4, a_min/(8τ b_max), γ/(5τ), ½√(b_min a_min/γ)}` and `A A† ⪰ a_min I`, the common
weight `P_γ = [[I, 2τc A⁺], [2τc (A⁺)†, τI]]`, the saddle weight at `ζ = 2c`, satisfies
`½ diag(I, τI) ⪯ P_γ` in the Loewner order.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E8.15 (i). -/
@[blueprint "ctds:ex:lognorm-proximal-saddle:i:lower"
  (title := "Common weight: lower Loewner bound")
  (latexEnv := "lemma")
  (statement := /-- Let $X$, $\Lambda$ be finite-dimensional real inner product spaces,
    $A : X \to \Lambda$ linear, $\gamma, \tau > 0$, $0 < b_{\min} \le b_{\max}$ and
    $a_{\min} > 0$ with $A A^\top \succeq a_{\min} I$, and
    \[ c = \min\Bigl\{ \frac{b_{\min}}{4},\ \frac{a_{\min}}{8 \tau b_{\max}},\
      \frac{\gamma}{5 \tau},\ \frac12 \sqrt{\frac{b_{\min} a_{\min}}{\gamma}} \Bigr\}. \]
    Then the \emph{common weight}
    \[ P_\gamma = \begin{bmatrix} I & 2 \tau c A^{+} \\ 2 \tau c (A^{+})^\top & \tau I
      \end{bmatrix}, \qquad A^{+} = A^\top (A A^\top)^{-1}, \]
    the weight of \cref{ctds:ex:lognorm-saddle-pinv:weight} with $\zeta = 2c$, satisfies
    \[ \frac12 P_0 \preceq P_\gamma \]
    in the Loewner order of operators on $X \times \Lambda$, with
    $P_0 = \operatorname{diag}(I, \tau I)$ the base weight (\cref{def:primalDual-baseWeight}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E8.15~(i). -/)
  (proof := /-- By \cref{lem:primalDual-smul-baseWeight-le-saddleWeight-of-sq-le} with
    $\zeta = 2c$ it suffices that $4 \tau (2c)^2 \le a_{\min}$.  Here $c > 0$, and using
    $c \le b_{\min}/4$ and $c \le a_{\min}/(8 \tau b_{\max})$ once each,
    $16 \tau c^2 \le 16 \tau \frac{b_{\min}}{4} \frac{a_{\min}}{8 \tau b_{\max}}
    = \frac{b_{\min}}{2 b_{\max}} a_{\min} \le a_{\min}$. -/)]
theorem smul_baseWeight_le_saddleWeight_augmented
    (hγ : 0 < γ)
    (hτ : 0 < τ)
    (hb_min : 0 < b_min)
    (hb : b_min ≤ b_max)
    (ha_min : 0 < a_min)
    (hA : a_min • 1 ≤ A ∘L adjoint A)
    (hc : c = min (min (min (b_min / 4) (a_min / (8 * τ * b_max))) (γ / (5 * τ)))
      (√(b_min * a_min / γ) / 2)) :
    (1 / 2 : ℝ) • PrimalDual.baseWeight τ ≤ PrimalDual.saddleWeight τ (2 * c) A :=
  PrimalDual.smul_baseWeight_le_saddleWeight_of_sq_le hτ ha_min hA
    (four_mul_sq_two_mul_rate_le hγ hτ hb_min hb ha_min hc)

/-- **Sandwich bounds for the common weight, upper bound**: under the hypotheses of
`smul_baseWeight_le_saddleWeight_augmented`, `P_γ ⪯ ³⁄₂ diag(I, τI)` in the Loewner order.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E8.15 (i). -/
@[blueprint "ctds:ex:lognorm-proximal-saddle:i:upper"
  (title := "Common weight: upper Loewner bound")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of \cref{ctds:ex:lognorm-proximal-saddle:i:lower},
    \[ P_\gamma \preceq \frac32 P_0 \]
    in the Loewner order of operators on $X \times \Lambda$, with
    $P_0 = \operatorname{diag}(I, \tau I)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E8.15~(i). -/)
  (proof := /-- \cref{lem:primalDual-saddleWeight-le-smul-baseWeight-of-sq-le} with
    $\zeta = 2c$, since $4 \tau (2c)^2 \le a_{\min}$ as in
    \cref{ctds:ex:lognorm-proximal-saddle:i:lower}. -/)]
theorem saddleWeight_le_smul_baseWeight_augmented
    (hγ : 0 < γ)
    (hτ : 0 < τ)
    (hb_min : 0 < b_min)
    (hb : b_min ≤ b_max)
    (ha_min : 0 < a_min)
    (hA : a_min • 1 ≤ A ∘L adjoint A)
    (hc : c = min (min (min (b_min / 4) (a_min / (8 * τ * b_max))) (γ / (5 * τ)))
      (√(b_min * a_min / γ) / 2)) :
    PrimalDual.saddleWeight τ (2 * c) A ≤ (3 / 2 : ℝ) • PrimalDual.baseWeight τ :=
  PrimalDual.saddleWeight_le_smul_baseWeight_of_sq_le hτ ha_min hA
    (four_mul_sq_two_mul_rate_le hγ hτ hb_min hb ha_min hc)

/-- **The common weight is positive definite**: under the hypotheses of
`smul_baseWeight_le_saddleWeight_augmented`, the weight `P_γ` is strictly positive.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E8.15 (i). -/
@[blueprint "ctds:ex:lognorm-proximal-saddle:i"
  (title := "The common weight is positive definite")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of \cref{ctds:ex:lognorm-proximal-saddle:i:lower}, the
    common weight $P_\gamma$ is positive definite:
    $P_\gamma \succeq 0$ and $P_\gamma$ is invertible.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E8.15~(i). -/)
  (proof := /-- $P_\gamma \succeq \frac12 P_0$ with $P_0 = \operatorname{diag}(I, \tau I)$
    (\cref{ctds:ex:lognorm-proximal-saddle:i:lower}), and $P_0$ is strictly positive
    (\cref{lem:primalDual-isStrictlyPositive-baseWeight}), so $P_\gamma \succeq 0$.  If
    $P_\gamma z = 0$, then $\langle P_0 z, z \rangle \le 2 \langle P_\gamma z, z \rangle = 0$, so
    $\|z\|_0 = 0$ and $z = 0$ (\cref{def:vectorNorm-weightedInner}): $P_\gamma$ is injective,
    hence invertible on the finite-dimensional space $X \times \Lambda$. -/)]
theorem isStrictlyPositive_saddleWeight_augmented
    (hγ : 0 < γ)
    (hτ : 0 < τ)
    (hb_min : 0 < b_min)
    (hb : b_min ≤ b_max)
    (ha_min : 0 < a_min)
    (hA : a_min • 1 ≤ A ∘L adjoint A)
    (hc : c = min (min (min (b_min / 4) (a_min / (8 * τ * b_max))) (γ / (5 * τ)))
      (√(b_min * a_min / γ) / 2)) :
    IsStrictlyPositive (PrimalDual.saddleWeight τ (2 * c) A) := by
  set P := PrimalDual.saddleWeight τ (2 * c) A
  have hlow : (1 / 2 : ℝ) • PrimalDual.baseWeight τ ≤ P :=
    smul_baseWeight_le_saddleWeight_augmented hγ hτ hb_min hb ha_min hA hc
  have hP₀ := PrimalDual.isStrictlyPositive_baseWeight (X := X) (Λ := Λ) hτ
  -- `P ⪰ ½ P₀ ⪰ 0`
  refine ⟨(smul_nonneg (by norm_num) hP₀.nonneg).trans hlow, isUnit_iff_bijective.2 ?_⟩
  -- `P` is injective: `P z = 0` gives `⟪P₀ z, z⟫ ≤ 2 ⟪P z, z⟫ = 0`, so `‖z‖₀ = 0`
  have hinj : Function.Injective P := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    have h := (le_def.1 hlow).inner_nonneg_left z
    rw [sub_apply, smul_apply, inner_sub_left, real_inner_smul_left, hz, inner_zero_left] at h
    refine (VectorNorm.weightedInner hP₀).eq_zero_of_map_eq_zero' z ?_
    change √⟪PrimalDual.baseWeight τ z, z⟫ = 0
    exact Real.sqrt_eq_zero'.2 (by linarith)
  -- and invertible in finite dimension
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (P : WithLp 2 (X × Λ) →ₗ[ℝ] WithLp 2 (X × Λ)))).1 hinj⟩

/-- The scalar core of the augmented LMI: with `p = ⟪T x, x⟫`, `q = ‖T x‖`, `y = ⟪T x, A⁺ λ⟫`,
`k = ‖A⁺ λ‖`, `T = B - c I`, the `G`-free remainder
`p + 2cτ y + cτ (1 - cτ/γ) ‖λ‖² - c²γ ‖u‖²` is nonnegative for the rate `c`. -/
private lemma rate_remainder_nonneg {p q y k l u x : ℝ}
    (hγ : 0 < γ) (hτ : 0 < τ) (hb_min : 0 < b_min) (ha_min : 0 < a_min) (hc₀ : 0 < c)
    (hc₁ : c ≤ b_min / 4) (hc₂ : c ≤ a_min / (8 * τ * b_max)) (hc₃ : c ≤ γ / (5 * τ))
    (hc₄ : 4 * c ^ 2 * γ ≤ b_min * a_min) (hb : b_min ≤ b_max)
    (hy : -(q * k) ≤ y) (hkl : a_min * k ^ 2 ≤ l)
    (hux : a_min * u ≤ x) (hqp : q ^ 2 ≤ b_max * p) (hpx : (b_min - c) * x ≤ p) (hx : 0 ≤ x) :
    0 ≤ γ * (p + 2 * c * τ * y - c ^ 2 * γ * u) + c * τ * (γ - c * τ) * l := by
  have hb_max : 0 < b_max := hb_min.trans_le hb
  -- `h = γ - cτ ≥ (4/5) γ` and `cτ b_max ≤ a_min / 8`
  have hh : 4 * γ ≤ 5 * (γ - c * τ) := by
    have := (le_div_iff₀ (by positivity)).1 hc₃; nlinarith
  have hcb : 8 * (c * τ * b_max) ≤ a_min := by
    have := (le_div_iff₀ (by positivity)).1 hc₂; nlinarith
  have hD : 0 < γ - c * τ := by linarith
  have hcτ : 0 ≤ c * τ := by positivity
  -- with `D = γ - cτ`, Young's inequality `0 ≤ (D a_min k - γ q)²` in the cross term gives
  -- `D a_min T ≥ γ p (D a_min - cτγ b_max) - c²γ² D x`
  have h1 : γ * p * ((γ - c * τ) * a_min - c * τ * γ * b_max) - c ^ 2 * γ ^ 2 * (γ - c * τ) * x ≤
      (γ - c * τ) * a_min * (γ * (p + 2 * c * τ * y - c ^ 2 * γ * u) +
        c * τ * (γ - c * τ) * l) := by
    nlinarith [mul_le_mul_of_nonneg_left hkl
        (by positivity : 0 ≤ c * τ * (γ - c * τ) ^ 2 * a_min),
      mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 2 * c * τ * γ * (γ - c * τ) * a_min),
      mul_nonneg hcτ (sq_nonneg ((γ - c * τ) * a_min * k - γ * q)),
      mul_le_mul_of_nonneg_left hqp (by positivity : 0 ≤ c * τ * γ ^ 2),
      mul_le_mul_of_nonneg_left hux (by positivity : 0 ≤ c ^ 2 * γ ^ 2 * (γ - c * τ))]
  -- and `p ≥ (3/4) b_min x`, `D a_min - cτγ b_max ≥ (27/40) γ a_min`, `4c²γ ≤ b_min a_min`
  have hp : 3 / 4 * b_min * x ≤ p := by nlinarith
  have hfac : 27 / 40 * γ * a_min ≤ (γ - c * τ) * a_min - c * τ * γ * b_max := by nlinarith
  have h2 : 0 ≤ γ * p * ((γ - c * τ) * a_min - c * τ * γ * b_max) -
      c ^ 2 * γ ^ 2 * (γ - c * τ) * x := by
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul hp hfac (by positivity) (by nlinarith))
        hγ.le,
      mul_le_mul_of_nonneg_left hc₄ (by positivity : 0 ≤ γ ^ 2 * x),
      mul_nonneg (by positivity : 0 ≤ γ ^ 2 * a_min * b_min) hx,
      mul_le_mul_of_nonneg_left hcτ (by positivity : 0 ≤ c ^ 2 * γ ^ 2 * x)]
  exact (mul_nonneg_iff_of_pos_left (by positivity)).1 (h2.trans h1)

/-- **Uniform contractivity LMI for augmented saddle operators**: for every
`B` with `b_min I ⪯ B ⪯ b_max I` and every `G` with `0 ⪯ G ⪯ I`,
`S_aug† P_γ + P_γ S_aug ⪯ -2c P_γ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E8.15 (ii). -/
@[blueprint "ctds:ex:lognorm-proximal-saddle:ii"
  (title := "Uniform contractivity of augmented saddle operators")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of \cref{ctds:ex:lognorm-proximal-saddle:i:lower}, let
    $B : X \to X$ and $G : \Lambda \to \Lambda$ be linear with
    $b_{\min} I \preceq B \preceq b_{\max} I$ and $0 \preceq G \preceq I$ (so both are
    self-adjoint).  Then the augmented saddle operator $\mathcal{S}_{\mathrm{aug}}$
    (\cref{ctds:eq:prox-saddle}) and the common weight $P_\gamma$
    (\cref{ctds:ex:lognorm-proximal-saddle:i:lower}) satisfy
    \[ \mathcal{S}_{\mathrm{aug}}^\top P_\gamma + P_\gamma \mathcal{S}_{\mathrm{aug}}
      \preceq -2 c P_\gamma. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E8.15~(ii). -/)
  (proof := /-- Write $P = P_\gamma$, $\mathcal{S} = \mathcal{S}_{\mathrm{aug}}$ and
    $A^{+} = A^\top (A A^\top)^{-1}$, so $A A^{+} = I$
    (\cref{lem:primalDual-apply-pinv-apply}).  The quadratic form of
    $-2cP - \mathcal{S}^\top P - P \mathcal{S}$ at $z = (x, \lambda)$ is $2 Q$ with
    $Q = -\langle P z, \mathcal{S} z \rangle - c \langle P z, z \rangle$, so it suffices that
    $Q \ge 0$.  Put $v = A x$, $u = (A^{+})^\top x$, $T = B - cI$ and
    $|w|_H^2 = \langle H w, w \rangle$ for $H \succeq 0$.  Expanding the blocks
    (\cref{lem:primalDual-inner-saddleWeight-apply-self}) and completing one square weighted by
    $G$ and one by $I - G$ gives the identity
    \[ \gamma Q = \gamma R + |v + c \tau \lambda - c \gamma u|_G^2
      + |(\gamma - c \tau) \lambda + c \gamma u|_{I - G}^2, \]
    \[ R = \langle T x, x \rangle + 2 c \tau \langle T x, A^{+} \lambda \rangle - c^2 \gamma \|u\|^2
      + c \tau (1 - c \tau / \gamma) \|\lambda\|^2. \]
    The squares are nonnegative since $0 \preceq G \preceq I$; it remains that $R \ge 0$.  Here
    $0 \preceq T \preceq (b_{\max} - c) I$, so $\|T x\|^2 \le b_{\max} \langle T x, x \rangle$
    (\cref{lem:continuousLinearMap-norm-apply-sq-le-mul-inner}), and
    $\langle T x, x \rangle \ge (b_{\min} - c) \|x\|^2 \ge \frac34 b_{\min} \|x\|^2$.  Also
    $a_{\min} \|A^{+} \lambda\|^2 \le \|\lambda\|^2$
    (\cref{lem:primalDual-mul-norm-pinv-apply-sq-le}), hence $a_{\min} \|u\|^2 \le \|x\|^2$ from
    $\|u\|^2 = \langle x, A^{+} u \rangle \le \|x\| \|A^{+} u\|$.  With
    $D = \gamma - c \tau \ge \frac45 \gamma$, Cauchy--Schwarz on the cross term and Young's
    inequality give
    \[ D a_{\min} \gamma R \ge \gamma \langle T x, x \rangle (D a_{\min} - c \tau \gamma b_{\max})
      - c^2 \gamma^2 D \|x\|^2. \]
    Finally the bounds defining $c$ give $D a_{\min} - c \tau \gamma b_{\max} \ge
    \frac{27}{40} \gamma a_{\min}$ and $4 c^2 \gamma \le b_{\min} a_{\min}$, so the right side is
    at least $(\frac{81}{160} - \frac14) \gamma^2 a_{\min} b_{\min} \|x\|^2 \ge 0$. -/)]
theorem augmentedSaddleOperator_lmi {B : X →L[ℝ] X} {G : Λ →L[ℝ] Λ}
    (hγ : 0 < γ)
    (hτ : 0 < τ)
    (hb_min : 0 < b_min)
    (hb : b_min ≤ b_max)
    (ha_min : 0 < a_min)
    (hA : a_min • 1 ≤ A ∘L adjoint A)
    (hc : c = min (min (min (b_min / 4) (a_min / (8 * τ * b_max))) (γ / (5 * τ)))
      (√(b_min * a_min / γ) / 2))
    (hB_min : b_min • 1 ≤ B)
    (hB_max : B ≤ b_max • 1)
    (hG₀ : 0 ≤ G)
    (hG₁ : G ≤ 1) :
    adjoint (augmentedSaddleOperator γ τ A B G) ∘L PrimalDual.saddleWeight τ (2 * c) A +
        PrimalDual.saddleWeight τ (2 * c) A ∘L augmentedSaddleOperator γ τ A B G ≤
      (2 * -c) • PrimalDual.saddleWeight τ (2 * c) A := by
  obtain ⟨hc₀, hc₁, hc₂, hc₃, hc₄⟩ := rate_bounds hγ hτ hb_min hb ha_min hc
  set P := PrimalDual.saddleWeight τ (2 * c) A
  set S := augmentedSaddleOperator γ τ A B G
  obtain ⟨K, hK⟩ : ∃ K, K = adjoint A ∘L Ring.inverse (A ∘L adjoint A) := ⟨_, rfl⟩
  have hP : IsSelfAdjoint P := (nonneg_iff_isPositive.1 (isStrictlyPositive_saddleWeight_augmented
    hγ hτ hb_min hb ha_min hA hc).nonneg).isSelfAdjoint
  refine le_def.2 ((isPositive_iff' _).2 ⟨?_, fun z => ?_⟩)
  · -- both sides are self-adjoint
    have hL : adjoint S ∘L P + P ∘L S = adjoint S ∘L P + star (adjoint S ∘L P) := by
      rw [star_eq_adjoint, adjoint_comp, adjoint_adjoint, hP.adjoint_eq]
    exact ((IsSelfAdjoint.all _).smul hP).sub (hL ▸ IsSelfAdjoint.add_star_self _)
  have hGs : ∀ p q, ⟪G p, q⟫ = ⟪G q, p⟫ := fun p q => by
    rw [← adjoint_inner_right, (nonneg_iff_isPositive.1 hG₀).isSelfAdjoint.adjoint_eq,
      real_inner_comm]
  -- with `v = A x` and `u = K† x`: the quadratic form of `P S`
  set x := z.fst
  set lam := z.snd
  set u := adjoint K x
  have hPS : ⟪P z, S z⟫ = -⟪B x, x⟫ - γ⁻¹ * ⟪G (A x), A x⟫ + 2 * c * ⟪G (A x), u⟫ -
      2 * c * γ * ⟪lam, u⟫ + 2 * c * γ * ⟪G lam, u⟫ - 2 * c * τ * ⟪B x, K lam⟫ -
      2 * c * τ * γ⁻¹ * ⟪G lam, A x⟫ - 2 * c * τ * ⟪G lam, lam⟫ - γ * ‖lam‖ ^ 2 +
      γ * ⟪G lam, lam⟫ := by
    simp only [P, S, PrimalDual.saddleWeight, augmentedSaddleOperator, fromBlocks_apply,
      WithLp.prod_inner_apply, one_apply_eq_self, smul_apply,
      sub_apply, neg_apply, comp_apply, inner_add_left, inner_add_right,
      inner_sub_right, inner_neg_right, inner_smul_left, inner_smul_right, conj_trivial,
      adjoint_inner_left, adjoint_inner_right]
    have hAK' : ∀ l, A (adjoint A (Ring.inverse (A ∘L adjoint A) l)) = l := fun l => by
      simpa only [comp_apply] using PrimalDual.apply_pinv_apply ha_min hA l
    simp only [u, hK, adjoint_comp, comp_apply, adjoint_inner_right, map_add, map_smul, hAK', x,
      lam, inner_add_left, inner_smul_left, conj_trivial, adjoint_inner_left,
      real_inner_self_eq_norm_sq]
    set M := Ring.inverse (A ∘L adjoint A)
    rw [real_inner_comm (B z.fst) z.fst, real_inner_comm (G (A z.fst)) (A z.fst),
      real_inner_comm (G (A z.fst)) z.snd, hGs (A z.fst) z.snd,
      real_inner_comm (G z.snd) (A z.fst), real_inner_comm (G z.snd) z.snd,
      real_inner_comm (M (G (A z.fst))) (A z.fst), real_inner_comm (M z.snd) (A z.fst),
      real_inner_comm (M (G z.snd)) (A z.fst), real_inner_comm (M z.snd) (A (B z.fst))]
    field_simp
    ring
  have hPz : ⟪P z, z⟫ = ‖x‖ ^ 2 + 2 * (τ * (2 * c)) * ⟪x, K lam⟫ + τ * ‖lam‖ ^ 2 := by
    rw [hK]; exact PrimalDual.inner_saddleWeight_apply_self (2 * c) z
  have hlu : ⟪lam, u⟫ = ⟪x, K lam⟫ := by rw [adjoint_inner_right, real_inner_comm]
  -- the quadratic form: `⟪(-2c P - S† P - P S) z, z⟫ = -2c ⟪P z, z⟫ - 2 ⟪P z, S z⟫`
  rw [sub_apply, smul_apply, add_apply, comp_apply, comp_apply, inner_sub_left, inner_add_left,
    real_inner_smul_left, adjoint_inner_left, ← adjoint_inner_right P (S z) z, hP.adjoint_eq,
    real_inner_comm (P z) (S z), hPS, hPz, hlu]
  -- the bounds feeding the scalar core
  have hy := neg_le_of_abs_le (abs_real_inner_le_norm (B x - c • x) (K lam))
  rw [inner_sub_left, real_inner_smul_left] at hy
  have hkl : a_min * ‖K lam‖ ^ 2 ≤ ‖lam‖ ^ 2 := by
    rw [hK]; exact PrimalDual.mul_norm_pinv_apply_sq_le ha_min hA lam
  have hux : a_min * ‖u‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h1 : ‖u‖ ^ 2 ≤ ‖x‖ * ‖K u‖ :=
      calc ‖u‖ ^ 2 = ⟪adjoint K x, u⟫ := (real_inner_self_eq_norm_sq u).symm
        _ = ⟪x, K u⟫ := adjoint_inner_left _ _ _
        _ ≤ ‖x‖ * ‖K u‖ := real_inner_le_norm _ _
    have h2 : a_min * ‖K u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [hK]; exact PrimalDual.mul_norm_pinv_apply_sq_le ha_min hA u
    have h3 : ‖K u‖ * (a_min * ‖K u‖ - ‖x‖) ≤ 0 := by linarith
    nlinarith [sq_nonneg (‖x‖ - a_min * ‖K u‖), mul_le_mul_of_nonneg_left h3 ha_min.le,
      mul_le_mul_of_nonneg_left h1 ha_min.le]
  have hpx := (le_def.1 hB_min).inner_nonneg_left x
  rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, sub_nonneg] at hpx
  have hC₀ : 0 ≤ B - c • (1 : X →L[ℝ] X) :=
    (smul_nonneg (by linarith : (0 : ℝ) ≤ b_min - c) zero_le_one).trans
      (by rw [sub_smul]; exact sub_le_sub_right hB_min _)
  have hCβ : B - c • (1 : X →L[ℝ] X) ≤ (b_max - c) • 1 := by
    rw [sub_smul]; exact sub_le_sub_right hB_max _
  have hqp := ContinuousLinearMap.norm_apply_sq_le_mul_inner (β := b_max - c) (by linarith) hC₀
    hCβ x
  simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, RCLike.re_to_real] at hqp
  have hc₄' : 4 * c ^ 2 * γ ≤ b_min * a_min := by
    have h := pow_le_pow_left₀ (by positivity) (by linarith : 2 * c ≤ √(b_min * a_min / γ)) 2
    rw [Real.sq_sqrt (by positivity), le_div_iff₀ hγ] at h
    linarith
  have hp0 : 0 ≤ ⟪B x, x⟫ - c * ‖x‖ ^ 2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ b_min - c) (sq_nonneg ‖x‖)]
  have hR := rate_remainder_nonneg (p := ⟪B x, x⟫ - c * ‖x‖ ^ 2) (q := ‖B x - c • x‖)
    (k := ‖K lam‖) hγ hτ hb_min ha_min hc₀ hc₁ hc₂ hc₃ hc₄' hb hy hkl hux
    (by linarith [mul_nonneg hc₀.le hp0]) (by linarith) (sq_nonneg _)
  -- the two squares weighted by `G` and by `I - G`
  have hSG := (nonneg_iff_isPositive.1 hG₀).inner_nonneg_left (A x + (c * τ) • lam - (c * γ) • u)
  have hSI := (le_def.1 hG₁).inner_nonneg_left ((γ - c * τ) • lam + (c * γ) • u)
  simp only [sub_apply, one_apply_eq_self, map_add, map_sub, map_smul, inner_add_left,
    inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hGs (A x) lam, hGs u (A x), hGs u lam, real_inner_comm lam u,
    hlu] at hSG hSI
  -- `γ ⟪Q z, z⟫` is the sum of the scalar core and the two squares
  field_simp
  linarith only [hR, hSG, hSI]

end SaddleOperator

/-! ### The proximal augmented Lagrangian and its field -/

section Lagrangian

/-- **The proximal augmented Lagrangian** `L_prox(x, λ) = E(x) + M_{γR}(A x + γλ) - (γ/2) ‖λ‖²`
of the problem `min_x E(x) + R(A x)`, with penalty parameter `γ`: the minimum over the slack `y`
of the augmented Lagrangian of the constraint `A x = y`
(`isMinOn_augmentedLagrangian_prox`, `augmentedLagrangian_prox_eq`).

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (8.63). -/
@[blueprint "ctds:eq:pal"
  (title := "Proximal augmented Lagrangian")
  (statement := /-- Let $X$, $\Lambda$ be finite-dimensional real inner product spaces,
    $E : X \to \mathbb{R}$, $R : \Lambda \to \mathbb{R} \cup \{+\infty\}$, $A : X \to \Lambda$
    linear and $\gamma \in \mathbb{R}$.  The \emph{proximal augmented Lagrangian} of the problem
    $\min_{x} E(x) + R(A x)$ is
    \[ \mathcal{L}_{\mathrm{prox},\gamma}(x, \lambda) = E(x) + M_{\gamma R}(A x + \gamma \lambda)
      - \frac{\gamma}{2} \|\lambda\|^2, \]
    with $M_{\gamma R}$ the Moreau envelope (\cref{ctds:eq:Moreau-envelope}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(8.63). -/)]
noncomputable def proximalAugmentedLagrangian (γ : ℝ) (E : X → ℝ) (R : Λ → EReal)
    (A : X →L[ℝ] Λ) (x : X) (lam : Λ) : ℝ :=
  E x + moreauEnvelope γ R (A x + γ • lam) - γ / 2 * ‖lam‖ ^ 2

/-- **The proximal augmented Lagrangian field** on `X × Λ` with the `ℓ²` product norm:
`(-∇E(x) - A† ∇M_{γR}(A x + γλ), τ⁻¹ γ (∇M_{γR}(A x + γλ) - λ))`, with dual time constant `τ`.
It descends `L_prox` in `x` and ascends it in `λ`
(`proximalAugmentedLagrangianField_eq_gradient`).

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (8.64). -/
@[blueprint "ctds:eq:pal-dynamics"
  (title := "Proximal augmented Lagrangian field")
  (statement := /-- Let $X$, $\Lambda$ be finite-dimensional real inner product spaces,
    $E : X \to \mathbb{R}$, $R : \Lambda \to \mathbb{R} \cup \{+\infty\}$, $A : X \to \Lambda$
    linear and $\gamma, \tau \in \mathbb{R}$.  The \emph{proximal augmented Lagrangian field}
    $\mathsf{F}_{\mathrm{pal},\gamma}$ on $X \times \Lambda$, with the $\ell^2$ product norm, is
    \[ \mathsf{F}_{\mathrm{pal},\gamma}(x, \lambda) = \Bigl( -\nabla E(x) - A^\top \nabla
      M_{\gamma R}(A x + \gamma \lambda),\ \tau^{-1} \gamma \bigl(\nabla M_{\gamma R}(A x +
      \gamma \lambda) - \lambda\bigr) \Bigr), \]
    with $M_{\gamma R}$ the Moreau envelope (\cref{ctds:eq:Moreau-envelope}).  The
    \emph{proximal augmented Lagrangian dynamics} are
    $(\dot x, \dot \lambda) = \mathsf{F}_{\mathrm{pal},\gamma}(x, \lambda)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(8.64). -/)]
noncomputable def proximalAugmentedLagrangianField (γ τ : ℝ) (E : X → ℝ) (R : Λ → EReal)
    (A : X →L[ℝ] Λ) (z : WithLp 2 (X × Λ)) : WithLp 2 (X × Λ) :=
  WithLp.toLp 2 (-∇ E z.fst - adjoint A (∇ (moreauEnvelope γ R) (A z.fst + γ • z.snd)),
    τ⁻¹ • (γ • (∇ (moreauEnvelope γ R) (A z.fst + γ • z.snd) - z.snd)))

variable {E : X → ℝ} {R : Λ → EReal} {A : X →L[ℝ] Λ} {γ τ ν : ℝ}

omit [FiniteDimensional ℝ Λ] in
/-- Completing the square: the multiplier and penalty terms of the augmented Lagrangian are the
proximal quadratic at `u + γλ`, minus `γ/2 ‖λ‖²`. -/
private lemma inner_add_norm_sq_div_eq (hγ : γ ≠ 0) (u y lam : Λ) :
    ⟪lam, u - y⟫ + ‖u - y‖ ^ 2 / (2 * γ) =
      ‖y - (u + γ • lam)‖ ^ 2 / (2 * γ) - γ / 2 * ‖lam‖ ^ 2 := by
  rw [show y - (u + γ • lam) = -((u - y) + γ • lam) by abel, norm_neg, norm_add_sq_real,
    norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_comm lam (u - y)]
  field_simp
  ring

omit [FiniteDimensional ℝ X] in
/-- **The slack minimizes the augmented Lagrangian at the proximal point**: for fixed `x` and
`λ`, `y ↦ E(x) + R(y) + ⟪λ, A x - y⟫ + ‖A x - y‖² / (2γ)` is minimized at
`y = prox_{γR}(A x + γλ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (8.63). -/
@[blueprint "ctds:eq:pal:isMinOn"
  (title := "The augmented Lagrangian is minimized at the proximal point")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real inner product space, $\Lambda$ a finite-dimensional real
    inner product space, $E : X \to \mathbb{R}$, $R : \Lambda \to \mathbb{R} \cup \{+\infty\}$
    proper, lower semicontinuous and convex, $A : X \to \Lambda$ linear and $\gamma > 0$.  For
    every $x$ and $\lambda$, the \emph{augmented Lagrangian}
    \[ \mathcal{L}_\gamma(x, y, \lambda) = E(x) + R(y) + \lambda^\top (A x - y)
      + \frac{1}{2\gamma} \|A x - y\|^2 \]
    is minimized over $y \in \Lambda$ at $y = \operatorname{prox}_{\gamma R}(A x + \gamma
    \lambda)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(8.63). -/)
  (proof := /-- Completing the square,
    $\lambda^\top (A x - y) + \frac{1}{2\gamma} \|A x - y\|^2
    = \frac{1}{2\gamma} \|y - (A x + \gamma \lambda)\|^2 - \frac{\gamma}{2} \|\lambda\|^2$.  So,
    up to terms independent of $y$, $\mathcal{L}_\gamma(x, \cdot, \lambda)$ is the proximal
    objective $R(y) + \frac{1}{2\gamma} \|y - v\|^2$ at $v = A x + \gamma \lambda$, which the
    proximal point minimizes. -/)]
theorem isMinOn_augmentedLagrangian_prox (hR : IsClosedConvexProper R) (hγ : 0 < γ) (x : X)
    (lam : Λ) :
    IsMinOn (fun y => (E x : EReal) + R y + ((⟪lam, A x - y⟫ + ‖A x - y‖ ^ 2 / (2 * γ) : ℝ) :
      EReal)) univ (prox γ R (A x + γ • lam)) := by
  -- up to the constants `E x` and `-γ/2 ‖λ‖²`, the objective is the proximal one at `A x + γλ`
  have key : ∀ z, (E x : EReal) + R z +
      ((⟪lam, A x - z⟫ + ‖A x - z‖ ^ 2 / (2 * γ) : ℝ) : EReal) =
        (E x : EReal) + (R z + ((‖z - (A x + γ • lam)‖ ^ 2 / (2 * γ) : ℝ) : EReal)) +
          ((-(γ / 2 * ‖lam‖ ^ 2) : ℝ) : EReal) := fun z => by
    rw [inner_add_norm_sq_div_eq hγ.ne', sub_eq_add_neg, EReal.coe_add, ← add_assoc,
      ← add_assoc]
  refine isMinOn_univ_iff.2 fun y => ?_
  rw [key, key]
  exact add_le_add_left
    (add_le_add_right (isMinOn_univ_iff.1 (isMinOn_prox hR hγ (A x + γ • lam)) y) _) _

omit [FiniteDimensional ℝ X] in
/-- **The minimum of the augmented Lagrangian is the proximal augmented Lagrangian**: at the
proximal point `y = prox_{γR}(A x + γλ)` the augmented Lagrangian equals `L_prox(x, λ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (8.63). -/
@[blueprint "ctds:eq:pal:prox"
  (title := "The minimum of the augmented Lagrangian")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of \cref{ctds:eq:pal:isMinOn}, for every $x$ and
    $\lambda$,
    \[ \min_{y \in \Lambda} \mathcal{L}_\gamma(x, y, \lambda)
      = \mathcal{L}_\gamma\bigl(x, \operatorname{prox}_{\gamma R}(A x + \gamma \lambda),
      \lambda\bigr) = \mathcal{L}_{\mathrm{prox},\gamma}(x, \lambda) \]
    (\cref{ctds:eq:pal}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(8.63). -/)
  (proof := /-- The first equality is \cref{ctds:eq:pal:isMinOn}.  For the second, complete the
    square as there and use $M_{\gamma R}(v) = R(\operatorname{prox}_{\gamma R}(v))
    + \frac{1}{2\gamma} \|\operatorname{prox}_{\gamma R}(v) - v\|^2$
    (\cref{ctds:eq:Moreau-envelope:prox}) at $v = A x + \gamma \lambda$; both terms are finite. -/)]
theorem augmentedLagrangian_prox_eq (hR : IsClosedConvexProper R) (hγ : 0 < γ) (x : X)
    (lam : Λ) :
    (E x : EReal) + R (prox γ R (A x + γ • lam)) +
        ((⟪lam, A x - prox γ R (A x + γ • lam)⟫ +
          ‖A x - prox γ R (A x + γ • lam)‖ ^ 2 / (2 * γ) : ℝ) : EReal) =
      (proximalAugmentedLagrangian γ E R A x lam : EReal) := by
  rw [← hR.isProper.coe_toReal (prox_mem hR hγ (A x + γ • lam)), ← EReal.coe_add,
    ← EReal.coe_add, EReal.coe_eq_coe_iff, inner_add_norm_sq_div_eq hγ.ne',
    proximalAugmentedLagrangian, moreauEnvelope_eq hR hγ]
  ring

omit [FiniteDimensional ℝ X] in
/-- **The proximal augmented Lagrangian is continuously differentiable** when `E` is.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 8.4.3. -/
@[blueprint "ctds:eq:pal:contDiff"
  (title := "The proximal augmented Lagrangian is continuously differentiable")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real inner product space, $\Lambda$ a finite-dimensional real
    inner product space, $E : X \to \mathbb{R}$ continuously differentiable,
    $R : \Lambda \to \mathbb{R} \cup \{+\infty\}$ proper, lower semicontinuous and convex,
    $A : X \to \Lambda$ linear and $\gamma > 0$.  Then $\mathcal{L}_{\mathrm{prox},\gamma}$
    (\cref{ctds:eq:pal}) is continuously differentiable on $X \times \Lambda$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~8.4.3. -/)
  (proof := /-- $M_{\gamma R}$ is continuously differentiable
    (\cref{ctds:lemma:Moreau-envelope:i:contDiff}) and $(x, \lambda) \mapsto A x + \gamma \lambda$
    is linear, so the composition is; $E$ and $\lambda \mapsto \frac{\gamma}{2} \|\lambda\|^2$ are
    continuously differentiable. -/)]
theorem contDiff_proximalAugmentedLagrangian (hE : ContDiff ℝ 1 E) (hR : IsClosedConvexProper R)
    (hγ : 0 < γ) :
    ContDiff ℝ 1 (Function.uncurry (proximalAugmentedLagrangian γ E R A)) := by
  change ContDiff ℝ 1 fun p : X × Λ =>
    E p.1 + moreauEnvelope γ R (A p.1 + γ • p.2) - γ / 2 * ‖p.2‖ ^ 2
  exact ((hE.comp contDiff_fst).add ((contDiff_moreauEnvelope hR hγ).comp (by fun_prop))).sub
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_snd))

omit [FiniteDimensional ℝ X] in
/-- **The proximal augmented Lagrangian is `ν`-strongly convex in `x`** when `E` is.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 8.4.3. -/
@[blueprint "ctds:eq:pal:strongConvexOn"
  (title := "The proximal augmented Lagrangian is strongly convex in the primal variable")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real inner product space, $\Lambda$ a finite-dimensional real
    inner product space, $E : X \to \mathbb{R}$ $\nu$-strongly convex,
    $R : \Lambda \to \mathbb{R} \cup \{+\infty\}$ proper, lower semicontinuous and convex,
    $A : X \to \Lambda$ linear and $\gamma > 0$.  Then
    $x \mapsto \mathcal{L}_{\mathrm{prox},\gamma}(x, \lambda)$ (\cref{ctds:eq:pal}) is
    $\nu$-strongly convex for every $\lambda$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~8.4.3. -/)
  (proof := /-- $M_{\gamma R}$ is convex (\cref{ctds:lemma:Moreau-envelope:i:convex}), so its
    composition with the affine map $x \mapsto A x + \gamma \lambda$ is convex; adding the
    $\nu$-strongly convex $E$ and the constant $-\frac{\gamma}{2} \|\lambda\|^2$ gives a
    $\nu$-strongly convex function. -/)]
theorem strongConvexOn_proximalAugmentedLagrangian (hE : StrongConvexOn univ ν E)
    (hR : IsClosedConvexProper R) (hγ : 0 < γ) (lam : Λ) :
    StrongConvexOn univ ν fun x => proximalAugmentedLagrangian γ E R A x lam := by
  -- `x ↦ M(A x + γλ) - γ/2 ‖λ‖²` is convex: the envelope is convex and `x ↦ A x + γλ` affine
  have hg : ConvexOn ℝ univ fun x => moreauEnvelope γ R (A x + γ • lam) - γ / 2 * ‖lam‖ ^ 2 := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have h := (convexOn_moreauEnvelope hR hγ).2 (mem_univ (A x + γ • lam))
      (mem_univ (A y + γ • lam)) ha hb hab
    rw [show a • (A x + γ • lam) + b • (A y + γ • lam) = A (a • x + b • y) + γ • lam by
      rw [map_add, map_smul, map_smul, smul_add, smul_add, add_add_add_comm, ← add_smul, hab,
        one_smul]] at h
    obtain rfl : b = 1 - a := by linarith
    simp only [smul_eq_mul] at h ⊢
    linarith
  rw [show (fun x => proximalAugmentedLagrangian γ E R A x lam) =
      E + fun x => moreauEnvelope γ R (A x + γ • lam) - γ / 2 * ‖lam‖ ^ 2 from
    funext fun x => by simp only [proximalAugmentedLagrangian, Pi.add_apply]; ring]
  have h := hE.add hg.uniformConvexOn_zero
  rw [add_zero] at h
  exact h

omit [FiniteDimensional ℝ X] in
/-- **The proximal augmented Lagrangian is concave in `λ`.**

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 8.4.3. -/
@[blueprint "ctds:eq:pal:concaveOn"
  (title := "The proximal augmented Lagrangian is concave in the dual variable")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a real inner product space, $\Lambda$ a finite-dimensional real
    inner product space, $E : X \to \mathbb{R}$,
    $R : \Lambda \to \mathbb{R} \cup \{+\infty\}$ proper, lower semicontinuous and convex,
    $A : X \to \Lambda$ linear and $\gamma > 0$.  Then
    $\lambda \mapsto \mathcal{L}_{\mathrm{prox},\gamma}(x, \lambda)$ (\cref{ctds:eq:pal}) is
    concave for every $x$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~8.4.3. -/)
  (proof := /-- Let $g(\lambda) = M_{\gamma R}(A x + \gamma \lambda)$, differentiable with
    $\nabla g(\lambda) = \gamma \nabla M_{\gamma R}(A x + \gamma \lambda)$
    (\cref{ctds:eq:Moreau-gradient}).  The quadratic upper bound
    (\cref{ctds:lemma:Moreau-envelope:i:upper-bound}) at $v = A x + \gamma \lambda$,
    $w = A x + \gamma \lambda'$, with $w - v = \gamma (\lambda' - \lambda)$, reads
    $g(\lambda') \le g(\lambda) + \langle \nabla g(\lambda), \lambda' - \lambda \rangle
    + \frac{\gamma}{2} \|\lambda' - \lambda\|^2$.  Since
    $\frac{\gamma}{2} \|\lambda'\|^2 = \frac{\gamma}{2} \|\lambda\|^2
    + \gamma \langle \lambda, \lambda' - \lambda \rangle
    + \frac{\gamma}{2} \|\lambda' - \lambda\|^2$, the function
    $h = g - \frac{\gamma}{2} \|\cdot\|^2$ satisfies
    $h(\lambda') \le h(\lambda) + \langle \nabla h(\lambda), \lambda' - \lambda \rangle$: it lies
    below its tangent affine functions, so it is concave, and so is
    $\mathcal{L}_{\mathrm{prox},\gamma}(x, \cdot) = E(x) + h$.  Explicitly, at
    $m = \theta \lambda_1 + (1 - \theta) \lambda_2$ the tangent terms
    $\theta \langle \nabla h(m), \lambda_1 - m \rangle
    + (1 - \theta) \langle \nabla h(m), \lambda_2 - m \rangle$ cancel. -/)]
theorem concaveOn_proximalAugmentedLagrangian (hR : IsClosedConvexProper R) (hγ : 0 < γ)
    (x : X) :
    ConcaveOn ℝ univ (proximalAugmentedLagrangian γ E R A x) := by
  -- the tangent upper bound `h(λ') ≤ h(λ) + ⟪γ ∇M(A x + γλ) - γλ, λ' - λ⟫`, from the quadratic
  -- upper bound of the envelope
  have htan : ∀ l l' : Λ, proximalAugmentedLagrangian γ E R A x l' ≤
      proximalAugmentedLagrangian γ E R A x l +
        ⟪γ • (∇ (moreauEnvelope γ R) (A x + γ • l) - l), l' - l⟫ := by
    intro l l'
    have h := moreauEnvelope_le_add_inner_add hR hγ (A x + γ • l) (A x + γ • l')
    rw [show A x + γ • l' - (A x + γ • l) = γ • (l' - l) by rw [smul_sub]; abel,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right,
      show γ ^ 2 * ‖l' - l‖ ^ 2 / (2 * γ) = γ / 2 * ‖l' - l‖ ^ 2 by field_simp] at h
    have hn : ‖l'‖ ^ 2 = ‖l‖ ^ 2 + 2 * ⟪l, l' - l⟫ + ‖l' - l‖ ^ 2 := by
      rw [← norm_add_sq_real, add_sub_cancel]
    simp only [proximalAugmentedLagrangian, real_inner_smul_left, inner_sub_left]
    rw [hn]
    linarith
  refine ⟨convex_univ, fun l₁ _ l₂ _ a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  set m := a • l₁ + (1 - a) • l₂
  set G := γ • (∇ (moreauEnvelope γ R) (A x + γ • m) - m)
  -- the tangent terms at `m` cancel: `a (l₁ - m) + (1 - a) (l₂ - m) = 0`
  have hG : a * ⟪G, l₁ - m⟫ + (1 - a) * ⟪G, l₂ - m⟫ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right,
      show a • (l₁ - m) + (1 - a) • (l₂ - m) = 0 by simp only [m]; module, inner_zero_right]
  simp only [smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (htan m l₁) ha, mul_le_mul_of_nonneg_left (htan m l₂) hb]

/-- **The field is the primal-dual gradient field of `L_prox`**:
`F_pal(x, λ) = (-∇ₓ L_prox(x, λ), τ⁻¹ ∇_λ L_prox(x, λ))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (8.64). -/
@[blueprint "ctds:eq:pal-dynamics:gradient"
  (title := "The proximal augmented Lagrangian field descends in x and ascends in lambda")
  (latexEnv := "lemma")
  (statement := /-- Let $X$, $\Lambda$ be finite-dimensional real inner product spaces,
    $E : X \to \mathbb{R}$ differentiable, $R : \Lambda \to \mathbb{R} \cup \{+\infty\}$ proper,
    lower semicontinuous and convex, $A : X \to \Lambda$ linear and $\gamma > 0$, $\tau \in
    \mathbb{R}$.  Then, for all $(x, \lambda)$ (\cref{ctds:eq:pal-dynamics}, \cref{ctds:eq:pal}),
    \[ \mathsf{F}_{\mathrm{pal},\gamma}(x, \lambda) = \bigl( -\nabla_x
      \mathcal{L}_{\mathrm{prox},\gamma}(x, \lambda),\ \tau^{-1} \nabla_\lambda
      \mathcal{L}_{\mathrm{prox},\gamma}(x, \lambda) \bigr). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(8.64). -/)
  (proof := /-- $M_{\gamma R}$ is differentiable (\cref{ctds:eq:Moreau-gradient}).  By the chain
    rule, the gradient of $x \mapsto M_{\gamma R}(A x + \gamma \lambda)$ is
    $A^\top \nabla M_{\gamma R}(A x + \gamma \lambda)$ and that of
    $\lambda \mapsto M_{\gamma R}(A x + \gamma \lambda)$ is
    $\gamma \nabla M_{\gamma R}(A x + \gamma \lambda)$; the gradient of
    $\frac{\gamma}{2} \|\lambda\|^2$ is $\gamma \lambda$. -/)]
theorem proximalAugmentedLagrangianField_eq_gradient (hE : Differentiable ℝ E)
    (hR : IsClosedConvexProper R) (hγ : 0 < γ) (x : X) (lam : Λ) :
    proximalAugmentedLagrangianField γ τ E R A (WithLp.toLp 2 (x, lam)) =
      WithLp.toLp 2 (-∇ (fun x' => proximalAugmentedLagrangian γ E R A x' lam) x,
        τ⁻¹ • ∇ (proximalAugmentedLagrangian γ E R A x) lam) := by
  set g := ∇ (moreauEnvelope γ R) (A x + γ • lam)
  have hM : HasFDerivAt (moreauEnvelope γ R) (InnerProductSpace.toDual ℝ Λ g)
      (A x + γ • lam) :=
    hasGradientAt_iff_hasFDerivAt.1
      (hasGradientAt_moreauEnvelope hR hγ _).differentiableAt.hasGradientAt
  -- the chain rule through `x ↦ A x + γλ`: the gradient in `x` is `∇E(x) + A† ∇M`
  have hx : HasGradientAt (fun x' => proximalAugmentedLagrangian γ E R A x' lam)
      (∇ E x + adjoint A g) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (((hasGradientAt_iff_hasFDerivAt.1 (hE x).hasGradientAt).add
      (hM.comp x (A.hasFDerivAt.add_const (γ • lam)))).sub_const
      (γ / 2 * ‖lam‖ ^ 2)).congr_fderiv ?_
    ext w
    simp [adjoint_inner_left]
  -- the chain rule through `λ ↦ A x + γλ`: the gradient in `λ` is `γ ∇M - γλ`
  have hl : HasGradientAt (proximalAugmentedLagrangian γ E R A x) (γ • (g - lam)) lam := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (((hasFDerivAt_const (E x) lam).add (hM.comp lam
      (((hasFDerivAt_id lam).const_smul γ).const_add (A x)))).sub
      ((hasFDerivAt_id lam).norm_sq.const_mul (γ / 2))).congr_fderiv ?_
    ext w
    simp
    ring
  rw [proximalAugmentedLagrangianField, hx.gradient, hl.gradient, neg_add']
  rfl

/-- **The field through the slack**: with `y = prox_{γR}(A x + γλ)`,
`F_pal(x, λ) = (-∇E(x) - A† λ - γ⁻¹ A† (A x - y), τ⁻¹ (A x - y))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (8.65). -/
@[blueprint "ctds:eq:pal-dynamics-slack"
  (title := "The proximal augmented Lagrangian field through the slack")
  (latexEnv := "lemma")
  (statement := /-- Let $X$, $\Lambda$ be finite-dimensional real inner product spaces,
    $E : X \to \mathbb{R}$, $R : \Lambda \to \mathbb{R} \cup \{+\infty\}$ proper, lower
    semicontinuous and convex, $A : X \to \Lambda$ linear, $\gamma > 0$ and $\tau \in
    \mathbb{R}$.  With $y = \operatorname{prox}_{\gamma R}(A x + \gamma \lambda)$, the field
    (\cref{ctds:eq:pal-dynamics}) is
    \[ \mathsf{F}_{\mathrm{pal},\gamma}(x, \lambda) = \Bigl( -\nabla E(x) - A^\top \lambda
      - \frac{1}{\gamma} A^\top (A x - y),\ \tau^{-1} (A x - y) \Bigr). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(8.65). -/)
  (proof := /-- With $v = A x + \gamma \lambda$, $\nabla M_{\gamma R}(v) = (v - y)/\gamma
    = \lambda + (A x - y)/\gamma$ (\cref{ctds:eq:Moreau-gradient}); substitute in both
    components. -/)]
theorem proximalAugmentedLagrangianField_eq_prox (hR : IsClosedConvexProper R) (hγ : 0 < γ)
    (x : X) (lam : Λ) :
    proximalAugmentedLagrangianField γ τ E R A (WithLp.toLp 2 (x, lam)) =
      WithLp.toLp 2 (-∇ E x - adjoint A lam -
          γ⁻¹ • adjoint A (A x - prox γ R (A x + γ • lam)),
        τ⁻¹ • (A x - prox γ R (A x + γ • lam))) := by
  rw [proximalAugmentedLagrangianField, WithLp.toLp_fst, WithLp.toLp_snd,
    (hasGradientAt_moreauEnvelope hR hγ _).gradient]
  congr 2
  · simp only [map_smul, map_sub, map_add, smul_sub, smul_add, smul_smul,
      inv_mul_cancel₀ hγ.ne', one_smul]
    abel
  · rw [smul_sub γ, smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]
    congr 1
    abel

/-- **Equality constraints**: for `R = ι_{b}` the field is the primal-dual field of `A x = b`
with the penalty `γ⁻¹ A† (A x - b)`:
`F_pal(x, λ) = (-∇E(x) - A† λ - γ⁻¹ A† (A x - b), τ⁻¹ (A x - b))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 8.4.3. -/
@[blueprint "ctds:eq:pal-dynamics-slack:equality"
  (title := "Proximal augmented Lagrangian field for equality constraints")
  (latexEnv := "lemma")
  (statement := /-- Let $X$, $\Lambda$ be finite-dimensional real inner product spaces,
    $E : X \to \mathbb{R}$, $A : X \to \Lambda$ linear, $b \in \Lambda$, $\gamma > 0$ and
    $\tau \in \mathbb{R}$.  For $R = \iota_{\{b\}}$, the field (\cref{ctds:eq:pal-dynamics}) is
    \[ \mathsf{F}_{\mathrm{pal},\gamma}(x, \lambda) = \Bigl( -\nabla E(x) - A^\top \lambda
      - \frac{1}{\gamma} A^\top (A x - b),\ \tau^{-1} (A x - b) \Bigr). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~8.4.3. -/)
  (proof := /-- $\iota_{\{b\}}$ is proper, lower semicontinuous and convex, and its proximal
    operator maps every point to $b$ (\cref{ctds:table:prox-catalog:proj-point}); substitute in
    \cref{ctds:eq:pal-dynamics-slack}. -/)]
theorem proximalAugmentedLagrangianField_convexIndicator_singleton (hγ : 0 < γ) (b : Λ) (x : X)
    (lam : Λ) :
    proximalAugmentedLagrangianField γ τ E ({b} : Set Λ).convexIndicator A
        (WithLp.toLp 2 (x, lam)) =
      WithLp.toLp 2 (-∇ E x - adjoint A lam - γ⁻¹ • adjoint A (A x - b), τ⁻¹ • (A x - b)) := by
  rw [proximalAugmentedLagrangianField_eq_prox (isClosedConvexProper_convexIndicator
    (singleton_nonempty b) (convex_singleton b) isClosed_singleton) hγ,
    prox_convexIndicator_singleton hγ]

/-- **Proximal augmented Lagrangian dynamics for inequality constraints**: for
`R = ι_{D_b}`, `D_b = {y | y ≤ b}`, the field is
`(-∇E(x) - γ⁻¹ A† relu(A x + γλ - b), τ⁻¹ (relu(A x + γλ - b) - γλ))`, with `relu` applied
componentwise.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (8.66). -/
@[blueprint "ctds:eq:pal-inequality"
  (title := "Proximal augmented Lagrangian field for inequality constraints")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space,
    $E : X \to \mathbb{R}$, $A : X \to \mathbb{R}^m$ linear, $b \in \mathbb{R}^m$,
    $\gamma > 0$, $\tau \in \mathbb{R}$ and $D_b = \{y : y \le b\}$.  For $R = \iota_{D_b}$, with
    $r = \operatorname{relu}(A x + \gamma \lambda - b)$, that is,
    $r_i = \max\{0, (A x + \gamma \lambda - b)_i\}$, the field (\cref{ctds:eq:pal-dynamics}) is
    \[ \mathsf{F}_{\mathrm{pal},\gamma}(x, \lambda) = \Bigl( -\nabla E(x) - \frac{1}{\gamma}
      A^\top r,\ \tau^{-1} (r - \gamma \lambda) \Bigr). \]
    The index set is any finite type.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(8.66). -/)
  (proof := /-- By \cref{ctds:eq:Moreau-negative-orthant-gradient},
    $\nabla M_{\gamma \iota_{D_b}}(v) = \gamma^{-1} \operatorname{relu}(v - b)$; substitute
    $v = A x + \gamma \lambda$ in the field. -/)]
theorem proximalAugmentedLagrangianField_convexIndicator_le {ι : Type*} [Fintype ι]
    {A : X →L[ℝ] EuclideanSpace ℝ ι} (hγ : 0 < γ) (b : EuclideanSpace ℝ ι) (x : X)
    (lam : EuclideanSpace ℝ ι) :
    proximalAugmentedLagrangianField γ τ E
        (Set.convexIndicator {y : EuclideanSpace ℝ ι | ∀ j, y j ≤ b j}) A
        (WithLp.toLp 2 (x, lam)) =
      WithLp.toLp 2
        (-∇ E x - γ⁻¹ • adjoint A (WithLp.toLp 2 fun i => max 0 ((A x + γ • lam - b) i)),
          τ⁻¹ • ((WithLp.toLp 2 fun i => max 0 ((A x + γ • lam - b) i)) - γ • lam)) := by
  -- `∇M_{γ ι_{D_b}}(v) = γ⁻¹ relu(v - b)` at `v = A x + γλ`
  have hg : ∇ (moreauEnvelope γ (Set.convexIndicator {y : EuclideanSpace ℝ ι | ∀ j, y j ≤ b j}))
      (A x + γ • lam) =
        γ⁻¹ • WithLp.toLp 2 fun i => max 0 ((A x + γ • lam - b) i) := by
    ext i
    simp [gradient_moreauEnvelope_convexIndicator_le_apply hγ]
  rw [proximalAugmentedLagrangianField, WithLp.toLp_fst, WithLp.toLp_snd, hg, map_smul,
    smul_sub γ, smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]

omit [FiniteDimensional ℝ Λ] in
/-- **Equality constraints**: the second KKT condition `λ ∈ ∂ι_{b}(y)` says `y = b`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 8.4.3. -/
@[blueprint "ctds:eq:pal-KKT:equality"
  (title := "The KKT conditions for equality constraints")
  (latexEnv := "lemma")
  (statement := /-- Let $\Lambda$ be a real inner product space and $b, y, \lambda \in \Lambda$.
    Then $\lambda \in \partial \iota_{\{b\}}(y)$ if and only if $y = b$.  So, for
    $R = \iota_{\{b\}}$, the KKT conditions $\nabla E(x^\star) + A^\top \lambda^\star = 0$,
    $\lambda^\star \in \partial R(A x^\star)$ of the problem $\min_x E(x) + R(A x)$ are those of
    the equality-constrained problem: $\nabla E(x^\star) + A^\top \lambda^\star = 0$ and
    $A x^\star = b$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~8.4.3. -/)
  (proof := /-- If $y \ne b$, then $\iota_{\{b\}}(y) = +\infty$ and the subgradient inequality
    at $b$ fails, since $+\infty \le 0$ is false.  If $y = b$, every $\lambda$ is a subgradient:
    the inequality $0 + \langle \lambda, y' - b \rangle \le \iota_{\{b\}}(y')$ holds at $y' = b$
    with equality and trivially elsewhere. -/)]
theorem mem_subdifferential_convexIndicator_singleton_iff {b y lam : Λ} :
    lam ∈ subdifferential ({b} : Set Λ).convexIndicator y ↔ y = b := by
  constructor
  · intro h
    by_contra hy
    have h' := h b
    rw [Set.convexIndicator_of_notMem (by simpa using hy), Set.convexIndicator_of_mem rfl,
      EReal.top_add_coe] at h'
    exact absurd h' (by simp)
  · rintro rfl
    refine mem_subdifferential_iff.2 fun y' hy' => ?_
    rw [effectiveDomain_convexIndicator, mem_singleton_iff] at hy'
    simp [hy']

end Lagrangian

/-! ### Equilibria -/

section Equilibria

variable {E : X → ℝ} {R : Λ → EReal} {A : X →L[ℝ] Λ} {γ τ ν : ℝ}

/-- **Equilibria are KKT pairs**: `F_pal(x, λ) = 0` if and only if `∇E(x) + A† λ = 0` and
`λ ∈ ∂R(A x)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.29 (i). -/
@[blueprint "ctds:prop:pal-equilibria:i"
  (title := "Equilibria of the proximal augmented Lagrangian dynamics are KKT pairs")
  (latexEnv := "lemma")
  (statement := /-- Let $X$, $\Lambda$ be finite-dimensional real inner product spaces,
    $E : X \to \mathbb{R}$, $R : \Lambda \to \mathbb{R} \cup \{+\infty\}$ proper, lower
    semicontinuous and convex, $A : X \to \Lambda$ linear and $\gamma, \tau > 0$.  Then
    $(x^\star, \lambda^\star)$ is an equilibrium of the proximal augmented Lagrangian dynamics,
    $\mathsf{F}_{\mathrm{pal},\gamma}(x^\star, \lambda^\star) = 0$ (\cref{ctds:eq:pal-dynamics}),
    if and only if it is a \emph{KKT pair} of $\min_x E(x) + R(A x)$:
    \[ \nabla E(x^\star) + A^\top \lambda^\star = 0 \quad \text{and} \quad
      \lambda^\star \in \partial R(A x^\star). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.29~(i). -/)
  (proof := /-- Let $v = A x^\star + \gamma \lambda^\star$.  Since $\tau, \gamma \ne 0$, the dual
    component vanishes if and only if $\lambda^\star = \nabla M_{\gamma R}(v)
    = (v - \operatorname{prox}_{\gamma R}(v))/\gamma$ (\cref{ctds:eq:Moreau-gradient}), that is,
    $\operatorname{prox}_{\gamma R}(v) = A x^\star$; by the proximal optimality condition this
    holds if and only if $(v - A x^\star)/\gamma = \lambda^\star \in \partial R(A x^\star)$.
    Given this, $\nabla M_{\gamma R}(v) = \lambda^\star$, and the primal component vanishes if
    and only if $\nabla E(x^\star) + A^\top \lambda^\star = 0$. -/)]
theorem proximalAugmentedLagrangianField_eq_zero_iff (hR : IsClosedConvexProper R) (hγ : 0 < γ)
    (hτ : 0 < τ) (x : X) (lam : Λ) :
    proximalAugmentedLagrangianField γ τ E R A (WithLp.toLp 2 (x, lam)) = 0 ↔
      ∇ E x + adjoint A lam = 0 ∧ lam ∈ subdifferential R (A x) := by
  -- the dual component vanishes iff `A x` is the proximal point, iff `λ ∈ ∂R(A x)`
  have hp : A x = prox γ R (A x + γ • lam) ↔ lam ∈ subdifferential R (A x) := by
    rw [eq_prox_iff hR hγ, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]
  rw [proximalAugmentedLagrangianField_eq_prox hR hγ, WithLp.toLp_eq_zero, Prod.mk_eq_zero,
    smul_eq_zero_iff_right (inv_ne_zero hτ.ne'), sub_eq_zero (a := A x), ← hp]
  constructor
  · rintro ⟨h₁, h₂⟩
    rw [← h₂, sub_self, map_zero, smul_zero, sub_zero, ← neg_add', neg_eq_zero] at h₁
    exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    rw [← h₂, sub_self, map_zero, smul_zero, sub_zero, ← neg_add', h₁, neg_zero]
    exact ⟨rfl, rfl⟩

/-- **The primal component of a KKT pair is the unique minimizer** of `E + R ∘ A`, for strongly
convex differentiable `E`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.29 (ii). -/
@[blueprint "ctds:prop:pal-equilibria:ii"
  (title := "The primal component of a KKT pair is the unique minimizer")
  (latexEnv := "lemma")
  (statement := /-- Let $X$, $\Lambda$ be finite-dimensional real inner product spaces,
    $E : X \to \mathbb{R}$ differentiable and $\nu$-strongly convex with $\nu > 0$,
    $R : \Lambda \to \mathbb{R} \cup \{+\infty\}$ proper, lower semicontinuous and convex, and
    $A : X \to \Lambda$ linear.  If $(x^\star, \lambda^\star)$ is a KKT pair,
    $\nabla E(x^\star) + A^\top \lambda^\star = 0$ and $\lambda^\star \in \partial R(A x^\star)$
    (\cref{ctds:prop:pal-equilibria:i}), then $x^\star$ is the unique minimizer of
    $E + R \circ A$: for every $x$, $x$ minimizes $E + R \circ A$ if and only if $x = x^\star$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.29~(ii). -/)
  (proof := /-- For every $x$, $E(x) \ge E(x^\star) + \langle \nabla E(x^\star), x - x^\star
    \rangle + \frac{\nu}{2} \|x - x^\star\|^2$ by strong convexity
    (\cref{lem:strongConvexOn-add-inner-gradient-add-le}) and
    $R(A x) \ge R(A x^\star) + \langle \lambda^\star, A x - A x^\star \rangle$ by the subgradient
    inequality, where $R(A x^\star)$ is finite since $R$ is proper and has a subgradient there.
    Adding, the cross terms sum to
    $\langle \nabla E(x^\star) + A^\top \lambda^\star, x - x^\star \rangle = 0$, so
    $E(x) + R(A x) \ge E(x^\star) + R(A x^\star) + \frac{\nu}{2} \|x - x^\star\|^2$.  Hence
    $x^\star$ is a minimizer, and any minimizer $x$ has $\frac{\nu}{2} \|x - x^\star\|^2 \le 0$,
    that is, $x = x^\star$. -/)]
theorem isMinOn_add_comp_iff_of_kkt {xstar : X} {lamstar : Λ}
    (hE : Differentiable ℝ E)
    (hEν : StrongConvexOn univ ν E)
    (hν : 0 < ν)
    (hR : IsClosedConvexProper R)
    (hkkt : ∇ E xstar + adjoint A lamstar = 0)
    (hlamstar : lamstar ∈ subdifferential R (A xstar))
    (x : X) :
    IsMinOn (fun x => (E x : EReal) + R (A x)) univ x ↔ x = xstar := by
  -- `R(A x⋆)` is finite, as `R` has a subgradient there
  set r := (R (A xstar)).toReal
  have hr : (r : EReal) = R (A xstar) :=
    hR.isProper.coe_toReal (mem_effectiveDomain_of_mem_subdifferential hR.isProper hlamstar)
  -- the strong first-order inequality for `E` plus the subgradient inequality for `R`:
  -- `E y + R(A y) ≥ E x⋆ + R(A x⋆) + ν/2 ‖y - x⋆‖²`, the cross terms cancel by the KKT condition
  have key : ∀ y, ((E xstar + r + ν / 2 * ‖y - xstar‖ ^ 2 : ℝ) : EReal) ≤
      (E y : EReal) + R (A y) := by
    intro y
    have hsub := hlamstar (A y)
    rw [← hr, ← EReal.coe_add] at hsub
    have hE₁ := hEν.add_inner_gradient_add_le (mem_univ xstar) (hE xstar) (mem_univ y)
    rw [eq_neg_of_add_eq_zero_left hkkt, inner_neg_left, adjoint_inner_left, map_sub] at hE₁
    calc ((E xstar + r + ν / 2 * ‖y - xstar‖ ^ 2 : ℝ) : EReal)
        ≤ ((E y + (r + ⟪lamstar, A y - A xstar⟫) : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.2 (by linarith [hE₁])
      _ = (E y : EReal) + ((r + ⟪lamstar, A y - A xstar⟫ : ℝ) : EReal) := EReal.coe_add _ _
      _ ≤ (E y : EReal) + R (A y) := by gcongr
  constructor
  · intro hmin
    have h := (key x).trans (isMinOn_univ_iff.1 hmin xstar)
    rw [← hr, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    have hsq : ‖x - xstar‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖x - xstar‖]
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm hsq (sq_nonneg _))))
  · rintro rfl
    refine isMinOn_univ_iff.2 fun y => le_trans ?_ (key y)
    rw [← hr, ← EReal.coe_add, EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg ‖y - x‖]

/-- **The dual component of a KKT pair is unique**, for `A` of full row rank (onto).

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.29 (ii). -/
@[blueprint "ctds:prop:pal-equilibria:ii:dual"
  (title := "The dual component of a KKT pair is unique")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of \cref{ctds:prop:pal-equilibria:ii}, let $A$ have full
    row rank ($A$ onto).  If $(x_1, \lambda_1)$ and $(x_2, \lambda_2)$ are KKT pairs, then
    $\lambda_1 = \lambda_2$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.29~(ii). -/)
  (proof := /-- By \cref{ctds:prop:pal-equilibria:ii}, $x_1$ and $x_2$ are both the unique
    minimizer, so $x_1 = x_2$, and then $A^\top \lambda_1 = -\nabla E(x_1) = A^\top \lambda_2$.
    Since $A$ is onto, $A^\top$ is injective (its kernel is the orthogonal complement of the
    range of $A$), so $\lambda_1 = \lambda_2$; equivalently
    $\lambda^\star = -(A A^\top)^{-1} A \nabla E(x^\star)$. -/)]
theorem dual_eq_of_kkt {x₁ x₂ : X} {lam₁ lam₂ : Λ}
    (hE : Differentiable ℝ E)
    (hEν : StrongConvexOn univ ν E)
    (hν : 0 < ν)
    (hR : IsClosedConvexProper R)
    (hA : Function.Surjective A)
    (hkkt₁ : ∇ E x₁ + adjoint A lam₁ = 0)
    (hlam₁ : lam₁ ∈ subdifferential R (A x₁))
    (hkkt₂ : ∇ E x₂ + adjoint A lam₂ = 0)
    (hlam₂ : lam₂ ∈ subdifferential R (A x₂)) :
    lam₁ = lam₂ := by
  -- both primal components are the unique minimizer
  obtain rfl : x₁ = x₂ := (isMinOn_add_comp_iff_of_kkt hE hEν hν hR hkkt₂ hlam₂ x₁).1
    ((isMinOn_add_comp_iff_of_kkt hE hEν hν hR hkkt₁ hlam₁ x₁).2 rfl)
  -- so `A† (λ₁ - λ₂) = 0`, and `A†` is injective as `A` is onto
  have h : adjoint A (lam₁ - lam₂) = 0 := by
    rw [map_sub, add_left_cancel (hkkt₁.trans hkkt₂.symm), sub_self]
  obtain ⟨u, hu⟩ := hA (lam₁ - lam₂)
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), ← hu, ← adjoint_inner_right, hu, h,
    inner_zero_right]

/-- **The KKT conditions for inequality constraints**: `λ ∈ ∂ι_{D_b}(y)`, with
`D_b = {y | y ≤ b}`, if and only if `y ≤ b`, `λ ≥ 0` and `⟪λ, y - b⟫ = 0` (feasibility, dual
feasibility, complementary slackness).

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.29 (iii). -/
@[blueprint "ctds:prop:pal-equilibria:iii"
  (title := "KKT conditions for inequality constraints")
  (latexEnv := "lemma")
  (statement := /-- Let $b \in \mathbb{R}^m$ and $D_b = \{y \in \mathbb{R}^m : y \le b\}$
    (componentwise).  For $y, \lambda \in \mathbb{R}^m$,
    \[ \lambda \in \partial \iota_{D_b}(y) \iff y \le b, \quad \lambda \ge 0 \quad \text{and}
      \quad \lambda^\top (y - b) = 0. \]
    So, for $R = \iota_{D_b}$, the KKT conditions (\cref{ctds:prop:pal-equilibria:i}) read
    $\nabla E(x^\star) + A^\top \lambda^\star = 0$, $A x^\star \le b$, $\lambda^\star \ge 0$ and
    $(\lambda^\star)^\top (A x^\star - b) = 0$.  The index set is any finite type.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.29~(iii). -/)
  (proof := /-- ($\Rightarrow$) A point with a subgradient lies in the effective domain
    (\cref{ctds:sec:composite-optimization:subdifferential-empty}), which for $\iota_{D_b}$ is
    $D_b$, so $y \le b$.  There the subgradient inequality reads
    $\langle \lambda, y' - y \rangle \le 0$ for all $y' \le b$.  Taking $y' = y - e_i$ gives
    $\lambda_i \ge 0$; taking $y' = b$ gives $\langle \lambda, b - y \rangle \le 0$, which with
    $\lambda \ge 0$ and $b - y \ge 0$ forces $\langle \lambda, y - b \rangle = 0$.
    ($\Leftarrow$) If $y \le b$, $\lambda \ge 0$ and $\langle \lambda, y - b \rangle = 0$, then
    $\iota_{D_b}(y) = 0$ and for $y' \le b$,
    $\langle \lambda, y' - y \rangle = \langle \lambda, y' - b \rangle \le 0$; for $y' \notin D_b$
    the subgradient inequality holds trivially. -/)]
theorem mem_subdifferential_convexIndicator_le_iff {ι : Type*} [Fintype ι]
    {b y lam : EuclideanSpace ℝ ι} :
    lam ∈ subdifferential (Set.convexIndicator {y : EuclideanSpace ℝ ι | ∀ j, y j ≤ b j}) y ↔
      (∀ i, y i ≤ b i) ∧ (∀ i, 0 ≤ lam i) ∧ ⟪lam, y - b⟫ = 0 := by
  set D := {y : EuclideanSpace ℝ ι | ∀ j, y j ≤ b j}
  -- `⟪λ, v⟫ ≤ 0` for `λ ≥ 0` and `v ≤ 0`, term by term
  have hsum : ∀ v : EuclideanSpace ℝ ι, (∀ i, 0 ≤ lam i) → (∀ i, v i ≤ 0) → ⟪lam, v⟫ ≤ 0 :=
    fun v hl hv => by
      rw [PiLp.inner_apply]
      exact Finset.sum_nonpos fun i _ => by
        simpa [RCLike.inner_apply] using mul_nonpos_of_nonpos_of_nonneg (hv i) (hl i)
  constructor
  · intro h
    -- a point with a subgradient lies in the effective domain `D_b`
    have hy : y ∈ D := by
      by_contra hy
      have h' := h b
      rw [Set.convexIndicator_of_notMem hy, Set.convexIndicator_of_mem fun j => le_rfl,
        EReal.top_add_coe] at h'
      exact absurd h' (by simp)
    -- on `D_b` the subgradient inequality reads `⟪λ, y' - y⟫ ≤ 0`
    have hD : ∀ y' ∈ D, ⟪lam, y' - y⟫ ≤ 0 := fun y' hy' => by
      have h' := h y'
      rw [Set.convexIndicator_of_mem hy, Set.convexIndicator_of_mem hy', zero_add] at h'
      exact_mod_cast h'
    -- `y' = y - eᵢ` gives `λᵢ ≥ 0`
    have hl : ∀ i, 0 ≤ lam i := fun i => by
      classical
      have h' := hD (y - EuclideanSpace.single i (1 : ℝ)) fun j => by
        have := hy j
        simp only [PiLp.sub_apply, PiLp.single_apply]
        split_ifs <;> linarith
      simpa [EuclideanSpace.inner_single_right] using h'
    -- `y' = b` gives `⟪λ, b - y⟫ ≤ 0`, and `⟪λ, y - b⟫ ≤ 0` term by term
    refine ⟨hy, hl, ?_⟩
    have h₁ := hD b fun j => le_rfl
    have h₂ := hsum (y - b) hl fun i => by simpa using hy i
    rw [← neg_sub, inner_neg_right] at h₁
    linarith
  · rintro ⟨hy, hl, hs⟩
    refine mem_subdifferential_iff.2 fun y' hy' => ?_
    rw [effectiveDomain_convexIndicator] at hy'
    rw [Set.convexIndicator_of_mem hy, Set.convexIndicator_of_mem hy', zero_add,
      show y' - y = (y' - b) - (y - b) by abel, inner_sub_right, hs, sub_zero]
    exact_mod_cast hsum (y' - b) hl fun i => by simpa using hy' i

end Equilibria

/-! ### Jacobian and contraction -/

section Contraction

variable {E : X → ℝ} {R : Λ → EReal} {A : X →L[ℝ] Λ} {γ τ ν ℓ a_min c : ℝ}

/-- **The chain rule for the field**: if `∇E` has derivative `B` at `x` and `∇M_{γR}` has
derivative `γ⁻¹ G` at `A x + γλ`, the field has derivative `S_aug` at `(x, λ)`. -/
private lemma hasFDerivAt_proximalAugmentedLagrangianField_of {B : X →L[ℝ] X} {G : Λ →L[ℝ] Λ}
    {x : X} {lam : Λ} (hγ : γ ≠ 0) (hE : HasFDerivAt (∇ E) B x)
    (hM : HasFDerivAt (∇ (moreauEnvelope γ R)) (γ⁻¹ • G) (A x + γ • lam)) :
    HasFDerivAt (proximalAugmentedLagrangianField γ τ E R A) (augmentedSaddleOperator γ τ A B G)
      (WithLp.toLp 2 (x, lam)) := by
  -- the field is `(f, g)` read on the `ℓ²` product through the coordinate maps
  set e := WithLp.prodContinuousLinearEquiv 2 ℝ X Λ
  set z := WithLp.toLp 2 (x, lam)
  have h₁ : HasFDerivAt (fun w : WithLp 2 (X × Λ) => w.fst)
      (fst ℝ X Λ ∘L (e : WithLp 2 (X × Λ) →L[ℝ] X × Λ)) z :=
    (fst ℝ X Λ ∘L (e : WithLp 2 (X × Λ) →L[ℝ] X × Λ)).hasFDerivAt
  have h₂ : HasFDerivAt (fun w : WithLp 2 (X × Λ) => w.snd)
      (snd ℝ X Λ ∘L (e : WithLp 2 (X × Λ) →L[ℝ] X × Λ)) z :=
    (snd ℝ X Λ ∘L (e : WithLp 2 (X × Λ) →L[ℝ] X × Λ)).hasFDerivAt
  have hv := hM.comp z ((A.hasFDerivAt.comp z h₁).add (h₂.const_smul γ))
  have hf := (hE.comp z h₁).neg.sub ((adjoint A).hasFDerivAt.comp z hv)
  have hg := ((hv.sub h₂).const_smul γ).const_smul τ⁻¹
  refine (e.symm.hasFDerivAt.comp z (hf.prodMk hg)).congr_fderiv ?_
  ext w : 1
  simp only [augmentedSaddleOperator, e]
  simp [smul_add, smul_sub, smul_smul, mul_inv_cancel₀ hγ]
  constructor <;> abel

/-- **The Jacobian of the field is an augmented saddle operator almost everywhere**: at almost
every `z = (x, λ)`, `F_pal` is differentiable with Jacobian `S_aug` for `B = D∇E(x)` and
`G = I - D prox_{γR}(A x + γλ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (8.68). -/
@[blueprint "ctds:eq:pal-Jacobian"
  (title := "Jacobian of the proximal augmented Lagrangian field")
  (latexEnv := "lemma")
  (statement := /-- Let $X$, $\Lambda$ be finite-dimensional real inner product spaces, $\mu$ an
    additive Haar measure on $X \times \Lambda$, $E : X \to \mathbb{R}$ with $\nabla E$
    differentiable, $R : \Lambda \to \mathbb{R} \cup \{+\infty\}$ proper, lower semicontinuous
    and convex, $A : X \to \Lambda$ linear, $\gamma > 0$ and $\tau \in \mathbb{R}$.  Then at
    $\mu$-almost every $z = (x, \lambda)$ the field $\mathsf{F}_{\mathrm{pal},\gamma}$
    (\cref{ctds:eq:pal-dynamics}) is differentiable with Jacobian
    \[ D\mathsf{F}_{\mathrm{pal},\gamma}(z) = \mathcal{S}_{\mathrm{aug}}, \qquad
      B = D \nabla E(x), \quad
      G = I - D\operatorname{prox}_{\gamma R}(A x + \gamma \lambda) \]
    (\cref{ctds:eq:prox-saddle}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(8.68). -/)
  (proof := /-- The map $L(x, \lambda) = A x + \gamma \lambda$ is linear, so
    $\varphi = \operatorname{prox}_{\gamma R} \circ L$ is Lipschitz
    (\cref{ctds:lemma:prox:iii:lipschitz}) and, by Rademacher's theorem, differentiable at
    $\mu$-almost every $z$.  At such a $z$ the proximal operator is differentiable at
    $v = L z$: $\operatorname{prox}_{\gamma R}(w) = \varphi\bigl(z + (0, \gamma^{-1}(w - v))\bigr)$
    for every $w$, a composition with an affine map.  So $\nabla M_{\gamma R}$ is differentiable
    at $v$ with Jacobian $\gamma^{-1} G$ (\cref{ctds:lemma:Moreau-envelope:iii:jacobian}).  By the
    chain rule, the primal component $-\nabla E(x) - A^\top \nabla M_{\gamma R}(v)$ has partial
    derivatives $-B - \gamma^{-1} A^\top G A$ in $x$ and $-A^\top G$ in $\lambda$, and the dual
    component $\tau^{-1} \gamma (\nabla M_{\gamma R}(v) - \lambda)$ has $\tau^{-1} G A$ in $x$
    and $\tau^{-1} \gamma (G - I)$ in $\lambda$. -/)]
theorem ae_hasFDerivAt_proximalAugmentedLagrangianField [MeasurableSpace (WithLp 2 (X × Λ))]
    [BorelSpace (WithLp 2 (X × Λ))] (μ : Measure (WithLp 2 (X × Λ))) [μ.IsAddHaarMeasure]
    (hE : Differentiable ℝ (∇ E))
    (hR : IsClosedConvexProper R)
    (hγ : 0 < γ) :
    ∀ᵐ z ∂μ, HasFDerivAt (proximalAugmentedLagrangianField γ τ E R A)
      (augmentedSaddleOperator γ τ A (fderiv ℝ (∇ E) z.fst)
        (1 - fderiv ℝ (prox γ R) (A z.fst + γ • z.snd))) z := by
  -- `φ(z) = prox(A z.1 + γ z.2)` is Lipschitz, hence differentiable almost everywhere
  set e := WithLp.prodContinuousLinearEquiv 2 ℝ X Λ
  set L : WithLp 2 (X × Λ) →L[ℝ] Λ :=
    A ∘L fst ℝ X Λ ∘L (e : WithLp 2 (X × Λ) →L[ℝ] X × Λ) +
      γ • (snd ℝ X Λ ∘L (e : WithLp 2 (X × Λ) →L[ℝ] X × Λ))
  filter_upwards [((lipschitzWith_prox hR hγ).comp L.lipschitzWith).ae_differentiableAt (μ := μ)]
    with z hz
  -- so `prox` is differentiable at `L z`: `prox w = φ(z + (0, γ⁻¹ (w - L z)))`
  have hp : DifferentiableAt ℝ (prox γ R) (A z.fst + γ • z.snd) := by
    have h : prox γ R = (prox γ R ∘ L) ∘
        fun w => z + e.symm (0, γ⁻¹ • (w - (A z.fst + γ • z.snd))) := by
      funext w
      simp [L, e, smul_smul, mul_inv_cancel₀ hγ.ne']
      congr 1
      abel
    rw [h]
    refine DifferentiableAt.comp _ ?_ ((e.symm.differentiableAt.comp _
      ((differentiableAt_const _).prodMk
        ((differentiableAt_id.sub_const _).const_smul _))).const_add z)
    simpa [Prod.mk_zero_zero] using hz
  exact hasFDerivAt_proximalAugmentedLagrangianField_of hγ.ne' (hE z.fst).hasFDerivAt
    ((hasFDerivAt_gradient_moreauEnvelope hR hγ hp).congr_fderiv rfl)

/-- The field is globally Lipschitz when `∇E` is: `∇M_{γR}` is `γ⁻¹`-Lipschitz. -/
private lemma lipschitzWith_proximalAugmentedLagrangianField_of {K : NNReal}
    (hR : IsClosedConvexProper R) (hγ : 0 < γ) (hE : LipschitzWith K (∇ E)) :
    ∃ K', LipschitzWith K' (proximalAugmentedLagrangianField γ τ E R A) := by
  -- the field is `(f, g)` read on the `ℓ²` product through the coordinate maps
  set e := WithLp.prodContinuousLinearEquiv 2 ℝ X Λ
  have h₁ := (fst ℝ X Λ ∘L (e : WithLp 2 (X × Λ) →L[ℝ] X × Λ)).lipschitzWith
  have h₂ := (snd ℝ X Λ ∘L (e : WithLp 2 (X × Λ) →L[ℝ] X × Λ)).lipschitzWith
  have hv := (lipschitzWith_gradient_moreauEnvelope hR hγ).comp
    ((A ∘L fst ℝ X Λ ∘L (e : WithLp 2 (X × Λ) →L[ℝ] X × Λ) +
      γ • (snd ℝ X Λ ∘L (e : WithLp 2 (X × Λ) →L[ℝ] X × Λ))).lipschitzWith)
  have hf := ((hE.comp h₁).neg.sub ((adjoint A).lipschitzWith.comp hv))
  have hg := (τ⁻¹ • γ • ContinuousLinearMap.id ℝ Λ).lipschitzWith.comp (hv.sub h₂)
  exact ⟨_, (e.symm : X × Λ →L[ℝ] WithLp 2 (X × Λ)).lipschitzWith.comp (hf.prodMk hg)⟩

/-- Under `ν I ⪯ D∇E ⪯ ℓ I` the field is globally Lipschitz, as `∇E` is `ℓ`-Lipschitz. -/
private lemma lipschitzWith_proximalAugmentedLagrangianField (hR : IsClosedConvexProper R)
    (hE : Differentiable ℝ E) (hE' : Differentiable ℝ (∇ E)) (hν : 0 < ν) (hνℓ : ν ≤ ℓ)
    (hB_min : ∀ x u, ν * ‖u‖ ^ 2 ≤ ⟪fderiv ℝ (∇ E) x u, u⟫)
    (hB_max : ∀ x u, ⟪fderiv ℝ (∇ E) x u, u⟫ ≤ ℓ * ‖u‖ ^ 2) (hγ : 0 < γ) :
    ∃ K, LipschitzWith K (proximalAugmentedLagrangianField γ τ E R A) :=
  lipschitzWith_proximalAugmentedLagrangianField_of hR hγ
    ((lipschitzWith_gradient_iff_abs_inner_fderiv_gradient_le (ℓ := ℓ.toNNReal) hE hE').2
      fun x u => by
        rw [Real.coe_toNNReal _ (hν.le.trans hνℓ), abs_le]
        exact ⟨by nlinarith [hB_min x u, sq_nonneg ‖u‖], hB_max x u⟩)

/-- **Contractivity of the proximal augmented Lagrangian dynamics**: under `ν I ⪯ D∇E ⪯ ℓ I` and
`A A† ⪰ a_min I`, the field is strongly infinitesimally contracting with rate
`c_pal = min{ν/4, a_min/(8τℓ), γ/(5τ), ½√(ν a_min/γ)}` in the `P_γ`-weighted Euclidean norm.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.30 (i). -/
@[blueprint "ctds:thm:pal-contractivity:i"
  (title := "Contractivity of the proximal augmented Lagrangian dynamics")
  (statement := /-- Let $X$, $\Lambda$ be finite-dimensional real inner product spaces,
    $R : \Lambda \to \mathbb{R} \cup \{+\infty\}$ proper, lower semicontinuous and convex,
    $E : X \to \mathbb{R}$ differentiable with $\nabla E$ differentiable and
    $\nu \|u\|^2 \le \langle D \nabla E(x) u, u \rangle \le \ell \|u\|^2$ for all $x$ and $u$,
    where $0 < \nu \le \ell$, and
    $A : X \to \Lambda$ linear with $A A^\top \succeq a_{\min} I$, $a_{\min} > 0$.  Let
    $\gamma, \tau > 0$ and
    \[ c_{\mathrm{pal},\gamma} = \min\Bigl\{ \frac{\nu}{4},\ \frac{a_{\min}}{8 \tau \ell},\
      \frac{\gamma}{5 \tau},\ \frac12 \sqrt{\frac{\nu a_{\min}}{\gamma}} \Bigr\}, \]
    and let $P_\gamma$ be the common weight with rate $c_{\mathrm{pal},\gamma}$, the weight of
    \cref{ctds:ex:lognorm-saddle-pinv:weight} with $\zeta = 2 c_{\mathrm{pal},\gamma}$, positive
    definite with $\frac12 \operatorname{diag}(I, \tau I) \preceq P_\gamma \preceq \frac32
    \operatorname{diag}(I, \tau I)$ (\cref{ctds:ex:lognorm-proximal-saddle:i},
    \cref{ctds:ex:lognorm-proximal-saddle:i:lower}, \cref{ctds:ex:lognorm-proximal-saddle:i:upper}
    with $b_{\min} = \nu$, $b_{\max} = \ell$).  Then the
    field $\mathsf{F}_{\mathrm{pal},\gamma}$ (\cref{ctds:eq:pal-dynamics}) is strongly
    infinitesimally contracting with rate $c_{\mathrm{pal},\gamma}$ with respect to
    $\|z\|_{P_\gamma} = \sqrt{\langle P_\gamma z, z \rangle}$ (\cref{def:vectorNorm-weightedInner}):
    \[ \operatorname{osL}(\mathsf{F}_{\mathrm{pal},\gamma}) \le -c_{\mathrm{pal},\gamma} \]
    in that norm (\cref{def:vectorNorm-oneSidedLipschitz}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.30~(i). -/)
  (proof := /-- The field is globally Lipschitz: $\nabla E$ is $\ell$-Lipschitz, by the mean value
    inequality and $\|D \nabla E(x)\| \le \ell$ (\cref{ctds:lemma:smoothness:nonconvex}), and
    $\nabla M_{\gamma R}$ is $\gamma^{-1}$-Lipschitz
    (\cref{ctds:lemma:Moreau-envelope:ii:lipschitz}); here
    $D \nabla E(x)$ is self-adjoint (\cref{lem:differentiableAt-isSelfAdjoint-fderiv-gradient}),
    so the curvature bounds say
    $\nu I \preceq D \nabla E(x) \preceq \ell I$.  At almost every $z$ its Jacobian is
    $\mathcal{S}_{\mathrm{aug}}$ with $B = D \nabla E(x)$, $\nu I \preceq B \preceq \ell I$,
    and $G = I - D\operatorname{prox}_{\gamma R}(A x + \gamma \lambda)$
    (\cref{ctds:eq:pal-Jacobian}); $0 \preceq G \preceq I$ since
    $0 \preceq D\operatorname{prox}_{\gamma R} \preceq I$
    (\cref{ctds:lemma:Moreau-envelope:iii:nonneg}, \cref{ctds:lemma:Moreau-envelope:iii:le-one}).
    The LMI of \cref{ctds:ex:lognorm-proximal-saddle:ii} with
    $b_{\min} = \nu$ and $b_{\max} = \ell$ gives
    $\mathcal{S}_{\mathrm{aug}}^\top P_\gamma + P_\gamma \mathcal{S}_{\mathrm{aug}} \preceq
    -2 c_{\mathrm{pal},\gamma} P_\gamma$ at every such $z$.  For a locally Lipschitz field,
    $\operatorname{osL} \le -c$ in $\|\cdot\|_{P}$ if and only if the Jacobian satisfies the LMI
    $DF^\top P + P DF \preceq -2c P$ almost everywhere
    (\cref{thm:oneSidedLipschitz-weightedInner-le-iff-ae-lmi}, the almost-everywhere Jacobian
    characterization \cref{ctds:eq:osL-ae-Jacobian-appendix} in the weighted norm). -/)]
theorem oneSidedLipschitz_proximalAugmentedLagrangianField_le
    (hR : IsClosedConvexProper R)
    (hE : Differentiable ℝ E)
    (hE' : Differentiable ℝ (∇ E))
    (hν : 0 < ν)
    (hνℓ : ν ≤ ℓ)
    (hB_min : ∀ x u, ν * ‖u‖ ^ 2 ≤ ⟪fderiv ℝ (∇ E) x u, u⟫)
    (hB_max : ∀ x u, ⟪fderiv ℝ (∇ E) x u, u⟫ ≤ ℓ * ‖u‖ ^ 2)
    (ha_min : 0 < a_min)
    (hA : a_min • 1 ≤ A ∘L adjoint A)
    (hγ : 0 < γ)
    (hτ : 0 < τ)
    (hc : c = min (min (min (ν / 4) (a_min / (8 * τ * ℓ))) (γ / (5 * τ)))
      (√(ν * a_min / γ) / 2)) :
    (VectorNorm.weightedInner
        (isStrictlyPositive_saddleWeight_augmented hγ hτ hν hνℓ ha_min hA hc)).oneSidedLipschitz
      univ (proximalAugmentedLagrangianField γ τ E R A) ≤ ((-c : ℝ) : EReal) := by
  obtain ⟨K, hK⟩ := lipschitzWith_proximalAugmentedLagrangianField (τ := τ) (A := A) hR hE hE'
    hν hνℓ hB_min hB_max hγ
  -- the Hessian is self-adjoint and lies between `ν I` and `ℓ I` in the Loewner order
  have hB : ∀ x, IsSelfAdjoint (fderiv ℝ (∇ E) x) := fun x =>
    (hE' x).isSelfAdjoint_fderiv_gradient (.of_forall hE)
  have hB₁ : ∀ x, ν • (1 : X →L[ℝ] X) ≤ fderiv ℝ (∇ E) x := fun x => by
    rw [le_def, isPositive_iff']
    refine ⟨(hB x).sub ((IsSelfAdjoint.all ν).smul (IsSelfAdjoint.one _)), fun u => ?_⟩
    simp [inner_sub_left, real_inner_smul_left]
    linarith [hB_min x u]
  have hB₂ : ∀ x, fderiv ℝ (∇ E) x ≤ ℓ • (1 : X →L[ℝ] X) := fun x => by
    rw [le_def, isPositive_iff']
    refine ⟨((IsSelfAdjoint.all ℓ).smul (IsSelfAdjoint.one _)).sub (hB x), fun u => ?_⟩
    simp [inner_sub_left, real_inner_smul_left]
    linarith [hB_max x u]
  -- `G = I - D prox` lies between `0` and `I`, also where `prox` is not differentiable
  have hG : ∀ v, 0 ≤ 1 - fderiv ℝ (prox γ R) v ∧ 1 - fderiv ℝ (prox γ R) v ≤ 1 := fun v => by
    by_cases hv : DifferentiableAt ℝ (prox γ R) v
    · exact ⟨sub_nonneg.2 (fderiv_prox_le_one hR hγ hv),
        sub_le_self _ (zero_le_fderiv_prox hR hγ hv)⟩
    · rw [fderiv_zero_of_not_differentiableAt hv, sub_zero]
      exact ⟨zero_le_one, le_rfl⟩
  -- the LMI at almost every point, by the Jacobian of the field
  let : MeasurableSpace (WithLp 2 (X × Λ)) := borel _
  have : BorelSpace (WithLp 2 (X × Λ)) := ⟨rfl⟩
  refine (VectorNorm.oneSidedLipschitz_weightedInner_le_iff_ae_lmi (ν := Measure.addHaar) _ (-c)
    convex_univ (by simp) hK.locallyLipschitz.locallyLipschitzOn).2 ?_
  rw [interior_univ, Measure.restrict_univ]
  filter_upwards [ae_hasFDerivAt_proximalAugmentedLagrangianField (τ := τ) (A := A)
    Measure.addHaar hE' hR hγ] with z hz
  rw [hz.fderiv]
  exact augmentedSaddleOperator_lmi hγ hτ hν hνℓ ha_min hA hc (hB₁ z.fst) (hB₂ z.fst)
    (hG _).1 (hG _).2

/-- **The problem has a unique KKT pair**: under the hypotheses of
`oneSidedLipschitz_proximalAugmentedLagrangianField_le` there is exactly
one `(x⋆, λ⋆)` with `∇E(x⋆) + A† λ⋆ = 0` and `λ⋆ ∈ ∂R(A x⋆)`; it is the unique equilibrium of
the field (`proximalAugmentedLagrangianField_eq_zero_iff`).

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.30 (ii). -/
@[blueprint "ctds:thm:pal-contractivity:ii"
  (title := "The proximal augmented Lagrangian problem has a unique KKT pair")
  (statement := /-- Under the hypotheses of \cref{ctds:thm:pal-contractivity:i} (the rate plays
    no role), the problem $\min_x E(x) + R(A x)$ has a unique KKT pair $(x^\star, \lambda^\star)$:
    $\nabla E(x^\star) + A^\top \lambda^\star = 0$ and $\lambda^\star \in \partial R(A x^\star)$.
    It is the unique equilibrium of the proximal augmented Lagrangian dynamics
    (\cref{ctds:prop:pal-equilibria:i}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.30~(ii). -/)
  (proof := /-- The field is continuous (it is Lipschitz, as in the proof of
    \cref{ctds:thm:pal-contractivity:i}) and strongly infinitesimally contracting in
    $\|\cdot\|_{P_\gamma}$ (\cref{ctds:thm:pal-contractivity:i}), so it has a unique zero on the
    finite-dimensional space $X \times \Lambda$
    (\cref{ctds:thm:main-contractivity-result:ii:equilibrium:whole-space:vectorNorm}).  By
    \cref{ctds:prop:pal-equilibria:i} the zeros of the field are exactly the KKT pairs. -/)]
theorem existsUnique_kkt_of_proximalAugmentedLagrangian
    (hR : IsClosedConvexProper R)
    (hE : Differentiable ℝ E)
    (hE' : Differentiable ℝ (∇ E))
    (hν : 0 < ν)
    (hνℓ : ν ≤ ℓ)
    (hB_min : ∀ x u, ν * ‖u‖ ^ 2 ≤ ⟪fderiv ℝ (∇ E) x u, u⟫)
    (hB_max : ∀ x u, ⟪fderiv ℝ (∇ E) x u, u⟫ ≤ ℓ * ‖u‖ ^ 2)
    (ha_min : 0 < a_min)
    (hA : a_min • 1 ≤ A ∘L adjoint A)
    (hγ : 0 < γ)
    (hτ : 0 < τ) :
    ∃! p : X × Λ, ∇ E p.1 + adjoint A p.2 = 0 ∧ p.2 ∈ subdifferential R (A p.1) := by
  -- the field is continuous and strongly infinitesimally contracting, so it has a unique zero
  obtain ⟨K, hK⟩ := lipschitzWith_proximalAugmentedLagrangianField (τ := τ) (A := A) hR hE hE'
    hν hνℓ hB_min hB_max hγ
  obtain ⟨zstar, hzstar, huniq⟩ := existsUnique_eq_zero_of_vectorNorm_oneSidedLipschitz_le
    hK.continuous (oneSidedLipschitz_proximalAugmentedLagrangianField_le hR hE hE' hν hνℓ hB_min
      hB_max ha_min hA hγ hτ rfl) (rate_bounds hγ hτ hν hνℓ ha_min rfl).1
  -- and its zeros are the KKT pairs
  refine ⟨WithLp.ofLp zstar,
    (proximalAugmentedLagrangianField_eq_zero_iff hR hγ hτ zstar.fst zstar.snd).1 hzstar,
    fun p hp => ?_⟩
  rw [← huniq (WithLp.toLp 2 p)
    ((proximalAugmentedLagrangianField_eq_zero_iff hR hγ hτ p.1 p.2).2 hp)]

/-- **Exponential convergence to the KKT pair**: under the hypotheses of
`oneSidedLipschitz_proximalAugmentedLagrangianField_le`, every
solution `z` of the proximal augmented Lagrangian dynamics on `[0, t]` satisfies
`‖z(t) - z⋆‖_{P_γ} ≤ e^{-c t} ‖z(0) - z⋆‖_{P_γ}`, where `z⋆` is the KKT pair.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 8.30 (ii). -/
@[blueprint "ctds:thm:pal-contractivity:ii:estimate"
  (title := "Exponential convergence of the proximal augmented Lagrangian dynamics")
  (statement := /-- Under the hypotheses of \cref{ctds:thm:pal-contractivity:i}, consider a
    system on $X \times \Lambda$ whose vector field is $\mathsf{F}_{\mathrm{pal},\gamma}$
    (\cref{ctds:eq:pal-dynamics}) at every time, and let $z^\star = (x^\star, \lambda^\star)$ be
    the KKT pair (\cref{ctds:thm:pal-contractivity:ii}).  Then every trajectory $z$ on $[0, t]$,
    $t \ge 0$ (\cref{def:continuousSystem-isTrajectoryOn}), satisfies
    \[ \|z(t) - z^\star\|_{P_\gamma} \le e^{-c_{\mathrm{pal},\gamma} t}
      \|z(0) - z^\star\|_{P_\gamma}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~8.30~(ii). -/)
  (proof := /-- The KKT pair is an equilibrium (\cref{ctds:prop:pal-equilibria:i}), so its
    constant trajectory is a trajectory.  The field is strongly infinitesimally contracting with
    rate $c_{\mathrm{pal},\gamma}$ in $\|\cdot\|_{P_\gamma}$
    (\cref{ctds:thm:pal-contractivity:i}); the contraction bound in that norm
    (\cref{ctds:thm:main-contractivity-result:i:vectorNorm}), applied to $z$ and the constant
    trajectory on $[0, t]$, gives the estimate. -/)]
theorem ContinuousSystem.IsTrajectoryOn.weightedInner_sub_le_of_proximalAugmentedLagrangian
    {Y : Type*} {s : ContinuousSystem (WithLp 2 (X × Λ)) Unit Y} {z : ℝ → WithLp 2 (X × Λ)}
    {t : ℝ} {xstar : X} {lamstar : Λ}
    (hF : ∀ t z, s.F t z () = proximalAugmentedLagrangianField γ τ E R A z)
    (hR : IsClosedConvexProper R)
    (hE : Differentiable ℝ E)
    (hE' : Differentiable ℝ (∇ E))
    (hν : 0 < ν)
    (hνℓ : ν ≤ ℓ)
    (hB_min : ∀ x u, ν * ‖u‖ ^ 2 ≤ ⟪fderiv ℝ (∇ E) x u, u⟫)
    (hB_max : ∀ x u, ⟪fderiv ℝ (∇ E) x u, u⟫ ≤ ℓ * ‖u‖ ^ 2)
    (ha_min : 0 < a_min)
    (hA : a_min • 1 ≤ A ∘L adjoint A)
    (hγ : 0 < γ)
    (hτ : 0 < τ)
    (hc : c = min (min (min (ν / 4) (a_min / (8 * τ * ℓ))) (γ / (5 * τ)))
      (√(ν * a_min / γ) / 2))
    (hkkt : ∇ E xstar + adjoint A lamstar = 0)
    (hlamstar : lamstar ∈ subdifferential R (A xstar))
    (hz : s.IsTrajectoryOn (fun _ => ()) z (Icc 0 t))
    (ht : 0 ≤ t) :
    VectorNorm.weightedInner (isStrictlyPositive_saddleWeight_augmented hγ hτ hν hνℓ ha_min hA hc)
        (z t - WithLp.toLp 2 (xstar, lamstar)) ≤
      Real.exp (-c * t) *
        VectorNorm.weightedInner
          (isStrictlyPositive_saddleWeight_augmented hγ hτ hν hνℓ ha_min hA hc)
          (z 0 - WithLp.toLp 2 (xstar, lamstar)) := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [mul_zero, Real.exp_zero, one_mul]
  -- the contraction bound for `z` and the constant trajectory at the KKT pair
  have hcontr := ContinuousSystem.IsContractingOn.of_vectorNorm_oneSidedLipschitz_le
    (s := s) (u := fun _ => ()) (C := univ) (.of_forall fun t => by
      rw [ContinuousSystem.vectorField_eq_of_timeInvariant hF]
      exact oneSidedLipschitz_proximalAugmentedLagrangianField_le hR hE hE' hν hνℓ hB_min hB_max
        ha_min hA hγ hτ hc)
  have h := hcontr 0 t ht z _ hz (ContinuousSystem.isTrajectoryOn_const fun t => by
      rw [ContinuousSystem.vectorField_eq_of_timeInvariant hF,
        (proximalAugmentedLagrangianField_eq_zero_iff hR hγ hτ xstar lamstar).2 ⟨hkkt, hlamstar⟩])
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) t ⟨ht.le, le_rfl⟩
  rwa [sub_zero] at h

end Contraction

/-! ### Inequality constraints -/

section Inequality

variable {ι : Type*} [Fintype ι] {E : X → ℝ} {A : X →L[ℝ] EuclideanSpace ℝ ι}
  {b : EuclideanSpace ℝ ι} {γ τ ν : ℝ}

/-- Along a trajectory of the dynamics for `Ax ≤ b` on `[t₀, t₁]`, each dual variable decays at
most exponentially: `λᵢ(t) ≥ e^{-γ(t - t₀)/τ} λᵢ(t₀)`. -/
private lemma exp_mul_le_dual_of_isTrajectoryOn {Y : Type*}
    {s : ContinuousSystem (WithLp 2 (X × EuclideanSpace ℝ ι)) Unit Y}
    {z : ℝ → WithLp 2 (X × EuclideanSpace ℝ ι)} {t₀ t₁ : ℝ}
    (hF : ∀ t z, s.F t z () = proximalAugmentedLagrangianField γ τ E
      (Set.convexIndicator {y : EuclideanSpace ℝ ι | ∀ j, y j ≤ b j}) A z)
    (hγ : 0 < γ) (hτ : 0 < τ) (hz : s.IsTrajectoryOn (fun _ => ()) z (Icc t₀ t₁)) (i : ι) :
    ∀ t ∈ Icc t₀ t₁, Real.exp (-(γ / τ) * (t - t₀)) * (z t₀).snd i ≤ (z t).snd i := by
  -- `V(z) = -λᵢ` is linear, with `V̇ = -τ⁻¹ (relu(A x + γλ - b)ᵢ - γ λᵢ) ≤ -(γ/τ) V`
  set e := WithLp.prodContinuousLinearEquiv 2 ℝ X (EuclideanSpace ℝ ι)
  set L : WithLp 2 (X × EuclideanSpace ℝ ι) →L[ℝ] ℝ :=
    -(EuclideanSpace.proj i ∘L snd ℝ X (EuclideanSpace ℝ ι) ∘L
      (e : WithLp 2 (X × EuclideanSpace ℝ ι) →L[ℝ] X × EuclideanSpace ℝ ι))
  have hL : ∀ w, L w = -w.snd i := fun w => rfl
  have h := hz.le_mul_exp_of_lieDerivative_le (V := fun _ => L) (S := univ) (c := γ / τ)
    (L ∘L snd ℝ ℝ _).lipschitzWith.locallyLipschitz.locallyLipschitzOn (fun _ _ => mem_univ _)
    (.of_forall fun t _ => (L ∘L snd ℝ ℝ _).differentiableAt) (.of_forall fun t _ => by
      rw [ContinuousSystem.lieDerivative_eq_fderiv _ _ L.differentiableAt, L.fderiv, hF, hL, hL]
      have hFz := proximalAugmentedLagrangianField_convexIndicator_le (E := E) (τ := τ)
        (A := A) hγ b (z t).fst (z t).snd
      rw [show WithLp.toLp 2 ((z t).fst, (z t).snd) = z t from rfl] at hFz
      rw [hFz]
      simp only [WithLp.toLp_snd, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [div_eq_inv_mul]
      nlinarith [mul_nonneg (inv_nonneg.2 hτ.le)
        (le_max_left 0 ((A (z t).fst + γ • (z t).snd) i - b i))])
  intro t ht
  have h' := h t ht
  rw [hL, hL] at h'
  linarith [mul_comm (Real.exp (-(γ / τ) * (t - t₀))) ((z t₀).snd i)]

/-- **The nonnegative dual orthant is forward invariant, with a decay floor**: along every
solution of the dynamics for `Ax ≤ b`, `λᵢ(t) ≥ e^{-γt/τ} λᵢ(0)` for each `i` and `t ≥ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.31 (i). -/
@[blueprint "ctds:prop:pal-inequality:i"
  (title := "Dual variables of the inequality-constrained dynamics decay at most exponentially")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space,
    $E : X \to \mathbb{R}$, $A : X \to \mathbb{R}^m$ linear, $b \in \mathbb{R}^m$, $D_b = \{y : y
    \le b\}$ and $\gamma, \tau > 0$.  Consider a system on $X \times \mathbb{R}^m$ whose vector
    field is $\mathsf{F}_{\mathrm{pal},\gamma}$ for $R = \iota_{D_b}$
    (\cref{ctds:eq:pal-dynamics}, \cref{ctds:eq:pal-inequality}) at every time.  Then every
    trajectory $z = (x, \lambda)$ on $[0, t_1]$ (\cref{def:continuousSystem-isTrajectoryOn})
    satisfies
    \[ \lambda_i(t) \ge e^{-\gamma t / \tau} \lambda_i(0) \qquad \text{for each } i \text{ and }
      t \in [0, t_1]. \]
    The index set is any finite type.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.31~(i). -/)
  (proof := /-- By \cref{ctds:eq:pal-inequality},
    $\tau \dot\lambda_i = \operatorname{relu}(A x + \gamma \lambda - b)_i - \gamma \lambda_i
    \ge -\gamma \lambda_i$, since $\operatorname{relu} \ge 0$.  So the linear function
    $V(x, \lambda) = -\lambda_i$ has derivative along the system
    $\dot V \le -(\gamma / \tau) V$, and the exponential bound along a trajectory
    (\cref{lem:continuousSystem-isTrajectoryOn-le-mul-exp-of-lieDerivative-le}) gives
    $-\lambda_i(t) \le -e^{-\gamma t / \tau} \lambda_i(0)$.  The same argument on any segment
    $[t_0, t_1]$ gives $\lambda_i(t) \ge e^{-\gamma (t - t_0) / \tau} \lambda_i(t_0)$. -/)]
theorem ContinuousSystem.IsTrajectoryOn.exp_mul_le_dual_of_proximalAugmentedLagrangian
    {Y : Type*} {s : ContinuousSystem (WithLp 2 (X × EuclideanSpace ℝ ι)) Unit Y}
    {z : ℝ → WithLp 2 (X × EuclideanSpace ℝ ι)} {t₁ : ℝ}
    (hF : ∀ t z, s.F t z () = proximalAugmentedLagrangianField γ τ E
      (Set.convexIndicator {y : EuclideanSpace ℝ ι | ∀ j, y j ≤ b j}) A z)
    (hγ : 0 < γ)
    (hτ : 0 < τ)
    (hz : s.IsTrajectoryOn (fun _ => ()) z (Icc 0 t₁)) :
    ∀ t ∈ Icc 0 t₁, ∀ i, Real.exp (-γ * t / τ) * (z 0).snd i ≤ (z t).snd i := by
  intro t ht i
  have h := exp_mul_le_dual_of_isTrajectoryOn hF hγ hτ hz i t ht
  rwa [sub_zero, show -(γ / τ) * t = -γ * t / τ by ring] at h

/-- **The nonnegative dual orthant is forward invariant** for the dynamics for `Ax ≤ b`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.31 (i). -/
@[blueprint "ctds:prop:pal-inequality:i:invariant"
  (title := "The nonnegative dual orthant is forward invariant")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of \cref{ctds:prop:pal-inequality:i}, the set
    $\{(x, \lambda) : \lambda \ge 0\}$ is forward invariant
    (\cref{def:continuousSystem-isForwardInvariant}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.31~(i). -/)
  (proof := /-- For a trajectory on $[t_0, t_1]$ with $\lambda(t_0) \ge 0$, the argument of
    \cref{ctds:prop:pal-inequality:i} on $[t_0, t_1]$ gives
    $\lambda_i(t) \ge e^{-\gamma (t - t_0) / \tau} \lambda_i(t_0) \ge 0$. -/)]
theorem isForwardInvariant_dual_nonneg_of_proximalAugmentedLagrangian
    {Y : Type*} {s : ContinuousSystem (WithLp 2 (X × EuclideanSpace ℝ ι)) Unit Y}
    (hF : ∀ t z, s.F t z () = proximalAugmentedLagrangianField γ τ E
      (Set.convexIndicator {y : EuclideanSpace ℝ ι | ∀ j, y j ≤ b j}) A z)
    (hγ : 0 < γ)
    (hτ : 0 < τ) :
    s.IsForwardInvariant (fun _ => ()) {z | ∀ i, 0 ≤ z.snd i} :=
  fun _ _ _ hz hz₀ t ht i => (mul_nonneg (Real.exp_pos _).le (hz₀ i)).trans
    (exp_mul_le_dual_of_isTrajectoryOn hF hγ hτ hz i t ht)

omit [Fintype ι] in
/-- The indicator of `D_b = {y | y ≤ b}` is closed, convex and proper. -/
private lemma isClosedConvexProper_convexIndicator_le (b : EuclideanSpace ℝ ι) :
    IsClosedConvexProper (Set.convexIndicator {y : EuclideanSpace ℝ ι | ∀ j, y j ≤ b j}) := by
  refine isClosedConvexProper_convexIndicator ⟨b, fun j => le_rfl⟩ ?_ ?_
  · intro x hx y hy a c ha hc hac j
    obtain rfl : c = 1 - a := by linarith
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left (hx j) ha, mul_le_mul_of_nonneg_left (hy j) hc]
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const

/-- **The equilibrium solves the constrained problem**: if `(x⋆, λ⋆)` is an equilibrium of the
dynamics for `Ax ≤ b` and `E` has curvature at least `ν > 0`, then `x⋆` is the unique minimizer of
`E` on `{x | A x ≤ b}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.31 (ii). -/
@[blueprint "ctds:prop:pal-inequality:ii"
  (title := "The equilibrium of the inequality-constrained dynamics is the constrained minimizer")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space,
    $E : X \to \mathbb{R}$ differentiable with $\nabla E$ differentiable and
    $\nu \|u\|^2 \le \langle D \nabla E(x) u, u \rangle$ for all $x$ and $u$, $\nu > 0$,
    $A : X \to \mathbb{R}^m$ linear, $b \in \mathbb{R}^m$, $D_b = \{y : y \le b\}$ and
    $\gamma, \tau > 0$.  If
    $(x^\star, \lambda^\star)$ is an equilibrium of $\mathsf{F}_{\mathrm{pal},\gamma}$ for
    $R = \iota_{D_b}$ (\cref{ctds:eq:pal-dynamics}), then $x^\star$ is the unique minimizer of
    $E$ on $\{x : A x \le b\}$: for every $x$, $x$ is feasible and minimizes $E$ over the
    feasible set if and only if $x = x^\star$.  The index set is any finite type.  Existence and
    uniqueness of the equilibrium, under the hypotheses of \cref{ctds:thm:pal-contractivity:i},
    are \cref{ctds:thm:pal-contractivity:ii} for $R = \iota_{D_b}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.31~(ii). -/)
  (proof := /-- $\iota_{D_b}$ is proper, lower semicontinuous and convex, as $D_b$ is nonempty,
    closed and convex.  The equilibrium is a KKT pair (\cref{ctds:prop:pal-equilibria:i}).  The
    curvature bound makes $E$ $\nu$-strongly convex
    (\cref{ctds:lemma:convexity+Demidovich:C1-iff-C5}).  So $x^\star$ is the unique
    minimizer of $E + \iota_{D_b} \circ A$ (\cref{ctds:prop:pal-equilibria:ii}), whose finite
    values are those of $E$ on the feasible set $\{x : A x \in D_b\}$. -/)]
theorem isMinOn_iff_of_proximalAugmentedLagrangianField_convexIndicator_le_eq_zero
    {xstar : X} {lamstar : EuclideanSpace ℝ ι}
    (hE : Differentiable ℝ E)
    (hE' : Differentiable ℝ (∇ E))
    (hν : 0 < ν)
    (hB_min : ∀ x u, ν * ‖u‖ ^ 2 ≤ ⟪fderiv ℝ (∇ E) x u, u⟫)
    (hγ : 0 < γ)
    (hτ : 0 < τ)
    (heq : proximalAugmentedLagrangianField γ τ E
      (Set.convexIndicator {y : EuclideanSpace ℝ ι | ∀ j, y j ≤ b j}) A
      (WithLp.toLp 2 (xstar, lamstar)) = 0)
    (x : X) :
    ((∀ i, A x i ≤ b i) ∧ IsMinOn E {x' | ∀ i, A x' i ≤ b i} x) ↔ x = xstar := by
  set D := {y : EuclideanSpace ℝ ι | ∀ j, y j ≤ b j}
  obtain ⟨hkkt, hlam⟩ := (proximalAugmentedLagrangianField_eq_zero_iff
    (isClosedConvexProper_convexIndicator_le b) hγ hτ xstar lamstar).1 heq
  have hEν : StrongConvexOn univ ν E :=
    (strongConvexOn_iff_mul_norm_sq_le_inner_fderiv_gradient isOpen_univ convex_univ
      (fun x _ => hE x) fun x _ => hE' x).2 fun x _ u => hB_min x u
  rw [← isMinOn_add_comp_iff_of_kkt hE hEν hν (isClosedConvexProper_convexIndicator_le b) hkkt
    hlam x]
  -- the finite values of `E + ι_{D_b} ∘ A` are those of `E` on the feasible set
  have hxstar : A xstar ∈ D := (mem_subdifferential_convexIndicator_le_iff.1 hlam).1
  constructor
  · rintro ⟨hx, hmin⟩
    refine isMinOn_univ_iff.2 fun y => ?_
    rw [Set.convexIndicator_of_mem (show A x ∈ D from hx), add_zero]
    by_cases hy : A y ∈ D
    · rw [Set.convexIndicator_of_mem hy, add_zero, EReal.coe_le_coe_iff]
      exact hmin hy
    · rw [Set.convexIndicator_of_notMem hy, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  · intro hmin
    have hx : A x ∈ D := by
      by_contra hx
      have h := isMinOn_univ_iff.1 hmin xstar
      rw [Set.convexIndicator_of_notMem hx, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        Set.convexIndicator_of_mem hxstar, add_zero] at h
      exact EReal.coe_ne_top _ (top_le_iff.1 h)
    refine ⟨hx, fun y hy => ?_⟩
    have h := isMinOn_univ_iff.1 hmin y
    rw [Set.convexIndicator_of_mem hx, Set.convexIndicator_of_mem (show A y ∈ D from hy),
      add_zero, add_zero, EReal.coe_le_coe_iff] at h
    exact h

/-- **The dual component of the equilibrium is nonnegative**: if `(x⋆, λ⋆)` is an equilibrium of
the dynamics for `Ax ≤ b`, then `λ⋆ ≥ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.31 (ii). -/
@[blueprint "ctds:prop:pal-inequality:ii:nonneg"
  (title := "The dual equilibrium of the inequality-constrained dynamics is nonnegative")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space,
    $E : X \to \mathbb{R}$, $A : X \to \mathbb{R}^m$ linear, $b \in \mathbb{R}^m$,
    $D_b = \{y : y \le b\}$ and $\gamma, \tau > 0$.  If $(x^\star, \lambda^\star)$ is an
    equilibrium of $\mathsf{F}_{\mathrm{pal},\gamma}$ for $R = \iota_{D_b}$
    (\cref{ctds:eq:pal-dynamics}), then $\lambda^\star \ge 0$.  The index set is any finite
    type.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.31~(ii). -/)
  (proof := /-- The equilibrium is a KKT pair (\cref{ctds:prop:pal-equilibria:i}), so
    $\lambda^\star \in \partial \iota_{D_b}(A x^\star)$, which gives $\lambda^\star \ge 0$
    (\cref{ctds:prop:pal-equilibria:iii}). -/)]
theorem dual_nonneg_of_proximalAugmentedLagrangianField_convexIndicator_le_eq_zero
    {xstar : X} {lamstar : EuclideanSpace ℝ ι}
    (hγ : 0 < γ)
    (hτ : 0 < τ)
    (heq : proximalAugmentedLagrangianField γ τ E
      (Set.convexIndicator {y : EuclideanSpace ℝ ι | ∀ j, y j ≤ b j}) A
      (WithLp.toLp 2 (xstar, lamstar)) = 0) :
    ∀ i, 0 ≤ lamstar i :=
  (mem_subdifferential_convexIndicator_le_iff.1 ((proximalAugmentedLagrangianField_eq_zero_iff
    (isClosedConvexProper_convexIndicator_le b) hγ hτ xstar lamstar).1 heq).2).2.1

/-- **Complementary slackness at the equilibrium**: if `(x⋆, λ⋆)` is an equilibrium of the
dynamics for `Ax ≤ b`, then `λ⋆ᵢ = 0` whenever `(A x⋆ - b)ᵢ < 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.31 (ii). -/
@[blueprint "ctds:prop:pal-inequality:ii:slackness"
  (title := "Complementary slackness at the equilibrium of the inequality-constrained dynamics")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of \cref{ctds:prop:pal-inequality:ii:nonneg}, if
    $(x^\star, \lambda^\star)$ is an equilibrium of $\mathsf{F}_{\mathrm{pal},\gamma}$ for
    $R = \iota_{D_b}$ (\cref{ctds:eq:pal-dynamics}), then $\lambda^\star_i = 0$ whenever
    $(A x^\star - b)_i < 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.31~(ii). -/)
  (proof := /-- The equilibrium is a KKT pair (\cref{ctds:prop:pal-equilibria:i}), so
    $\lambda^\star \in \partial \iota_{D_b}(A x^\star)$, that is, $A x^\star \le b$,
    $\lambda^\star \ge 0$ and $\sum_i \lambda^\star_i (A x^\star - b)_i = 0$
    (\cref{ctds:prop:pal-equilibria:iii}).  Every term of the sum is $\le 0$, so every term
    vanishes, and $\lambda^\star_i = 0$ where $(A x^\star - b)_i \ne 0$. -/)]
theorem dual_eq_zero_of_proximalAugmentedLagrangianField_convexIndicator_le_eq_zero
    {xstar : X} {lamstar : EuclideanSpace ℝ ι}
    (hγ : 0 < γ)
    (hτ : 0 < τ)
    (heq : proximalAugmentedLagrangianField γ τ E
      (Set.convexIndicator {y : EuclideanSpace ℝ ι | ∀ j, y j ≤ b j}) A
      (WithLp.toLp 2 (xstar, lamstar)) = 0)
    {i : ι}
    (hi : A xstar i < b i) :
    lamstar i = 0 := by
  obtain ⟨hy, hl, hs⟩ := mem_subdifferential_convexIndicator_le_iff.1
    ((proximalAugmentedLagrangianField_eq_zero_iff (isClosedConvexProper_convexIndicator_le b)
      hγ hτ xstar lamstar).1 heq).2
  -- every term of `⟪λ⋆, A x⋆ - b⟫ = 0` is `≤ 0`, so every term vanishes
  have hs' : ∑ j, lamstar j * (A xstar j - b j) = 0 := by
    simpa [PiLp.inner_apply, mul_comm] using hs
  have h := (Finset.sum_eq_zero_iff_of_nonpos fun j _ =>
    mul_nonpos_of_nonneg_of_nonpos (hl j) (sub_nonpos.2 (hy j))).1 hs' i (Finset.mem_univ i)
  exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hi.ne)

/-- **Piecewise-constant Jacobian for inequality constraints**: wherever no component of
`A x + γλ - b` vanishes, the field is differentiable with Jacobian `S_aug` for `B = D∇E(x)` and
`G = diag(d)`, `dᵢ = 1` if `(A x + γλ - b)ᵢ > 0` and `dᵢ = 0` otherwise.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.31 (iv). -/
@[blueprint "ctds:prop:pal-inequality:iv"
  (title := "Jacobian of the inequality-constrained dynamics")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space,
    $E : X \to \mathbb{R}$, $A : X \to \mathbb{R}^m$ linear, $b \in \mathbb{R}^m$,
    $D_b = \{y : y \le b\}$, $\gamma > 0$ and $\tau \in \mathbb{R}$.  Let $(x, \lambda)$ be such
    that $\nabla E$ is differentiable at $x$ and no component of $A x + \gamma \lambda - b$
    vanishes, and let $d \in \{0, 1\}^m$ with $d_i = 1$ if and only if
    $(A x + \gamma \lambda - b)_i > 0$.  Then $\mathsf{F}_{\mathrm{pal},\gamma}$ for
    $R = \iota_{D_b}$ (\cref{ctds:eq:pal-dynamics}) is differentiable at $(x, \lambda)$ with
    Jacobian $\mathcal{S}_{\mathrm{aug}}$ (\cref{ctds:eq:prox-saddle}) for $B = D \nabla E(x)$
    and $G = \operatorname{diag}(d)$.  The index set is any finite type.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.31~(iv). -/)
  (proof := /-- By \cref{ctds:eq:Moreau-negative-orthant-gradient},
    $\nabla M_{\gamma \iota_{D_b}}(w) = \gamma^{-1} \operatorname{relu}(w - b)$.  Near a $v$ with
    no vanishing component of $v - b$ no component of $w - b$ changes sign, so there
    $\nabla M_{\gamma \iota_{D_b}}(w) = \gamma^{-1} \operatorname{diag}(d) (w - b)$, which is
    differentiable at $v$ with Jacobian $\gamma^{-1} \operatorname{diag}(d) = \gamma^{-1} G$.
    The chain-rule computation of \cref{ctds:eq:pal-Jacobian} at $v = A x + \gamma \lambda$
    gives the Jacobian. -/)]
theorem hasFDerivAt_proximalAugmentedLagrangianField_convexIndicator_le [DecidableEq ι]
    {x : X} {lam : EuclideanSpace ℝ ι}
    (hE : DifferentiableAt ℝ (∇ E) x)
    (hγ : 0 < γ)
    (hb : ∀ i, (A x + γ • lam - b) i ≠ 0) :
    HasFDerivAt (proximalAugmentedLagrangianField γ τ E
        (Set.convexIndicator {y : EuclideanSpace ℝ ι | ∀ j, y j ≤ b j}) A)
      (augmentedSaddleOperator γ τ A (fderiv ℝ (∇ E) x)
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (Matrix.diagonal fun i => if 0 < (A x + γ • lam - b) i then 1 else 0)))
      (WithLp.toLp 2 (x, lam)) := by
  set v := A x + γ • lam
  set d : ι → ℝ := fun i => if 0 < (v - b) i then 1 else 0
  set D := Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d)
  refine hasFDerivAt_proximalAugmentedLagrangianField_of hγ.ne' hE.hasFDerivAt ?_
  -- near `v` no component of `w - b` changes sign
  have hev : ∀ i, ∀ᶠ w in nhds v, (0 < (w - b) i ↔ 0 < (v - b) i) := fun i => by
    have hc : Continuous fun w : EuclideanSpace ℝ ι => (w - b) i := by fun_prop
    rcases (hb i).lt_or_gt with h | h
    · filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h] with w hw
      exact iff_of_false (not_lt.2 hw.le) (not_lt.2 h.le)
    · filter_upwards [continuousAt_const.eventually_lt hc.continuousAt h] with w hw
      exact iff_of_true hw h
  -- so there `∇M(w) = γ⁻¹ diag(d) (w - b)`
  have hloc : (fun w => (γ⁻¹ • D) (w - b)) =ᶠ[nhds v]
      ∇ (moreauEnvelope γ (Set.convexIndicator {y : EuclideanSpace ℝ ι | ∀ j, y j ≤ b j})) := by
    filter_upwards [Filter.eventually_all.2 hev] with w hw
    ext i
    rw [gradient_moreauEnvelope_convexIndicator_le_apply hγ]
    have h := hw i
    simp only [D, d, smul_apply, PiLp.smul_apply, Matrix.ofLp_toEuclideanCLM,
      Matrix.mulVec_diagonal, smul_eq_mul]
    by_cases h' : 0 < (v - b) i
    · rw [ite_eq_left h', one_mul, ← PiLp.sub_apply, max_eq_right (h.2 h').le]
    · rw [ite_eq_right h', zero_mul, ← PiLp.sub_apply, max_eq_left (not_lt.1 (mt h.1 h'))]
  have hD : HasFDerivAt (fun w => (γ⁻¹ • D) (w - b)) (γ⁻¹ • D) v :=
    ((γ⁻¹ • D).hasFDerivAt.comp v ((hasFDerivAt_id v).sub_const b)).congr_fderiv (comp_id _)
  exact hD.congr_of_eventuallyEq hloc.symm

/-- **Contraction from finitely many LMIs for quadratic costs**: if `E` is quadratic with Hessian
`H`, the dynamics for `Ax ≤ b` are strongly infinitesimally contracting with rate `c` in the norm
`√⟪P z, z⟫` of a given `P ≻ 0` as soon as the `2ᵐ` LMIs `J_d† P + P J_d ⪯ -2c P` hold, with
`J_d` the augmented saddle operator for `B = H` and `G = diag(d)`, `d ∈ {0, 1}ᵐ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Proposition 8.31 (iv). -/
@[blueprint "ctds:prop:pal-inequality:iv:lmi"
  (title := "Contraction of the inequality-constrained dynamics from finitely many LMIs")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ be a finite-dimensional real inner product space,
    $E : X \to \mathbb{R}$ quadratic with Hessian $H$ ($D \nabla E(x) = H$ for every $x$),
    $A : X \to \mathbb{R}^m$ linear, $b \in \mathbb{R}^m$, $D_b = \{y : y \le b\}$,
    $\gamma > 0$, $\tau, c \in \mathbb{R}$, and $P$ a positive definite operator on
    $X \times \mathbb{R}^m$.  For $d \in \{0, 1\}^m$ let $J_d$ be the augmented saddle operator
    (\cref{ctds:eq:prox-saddle}) with $B = H$ and $G = \operatorname{diag}(d)$.  If
    \[ J_d^\top P + P J_d \preceq -2 c P \qquad \text{for all } d \in \{0, 1\}^m, \]
    then $\mathsf{F}_{\mathrm{pal},\gamma}$ for $R = \iota_{D_b}$ (\cref{ctds:eq:pal-dynamics})
    is strongly infinitesimally contracting with rate $c$ with respect to
    $\|z\|_P = \sqrt{\langle P z, z \rangle}$ (\cref{def:vectorNorm-weightedInner}):
    $\operatorname{osL}(\mathsf{F}_{\mathrm{pal},\gamma}) \le -c$ in that norm
    (\cref{def:vectorNorm-oneSidedLipschitz}).  The index set is any finite type.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Proposition~8.31~(iv). -/)
  (proof := /-- The field is Lipschitz: $\nabla E$ is affine and $\nabla M_{\gamma \iota_{D_b}}$
    is $\gamma^{-1}$-Lipschitz (\cref{ctds:lemma:Moreau-envelope:ii:lipschitz}).  The set where
    the $i$-th component of $A x + \gamma \lambda - b$ vanishes is a translate of the kernel of
    the linear functional $(x, \lambda) \mapsto (A x + \gamma \lambda)_i$, which is nonzero
    (its value at $(0, e_i)$ is $\gamma$); a proper subspace is null for a Haar measure, so the
    set where some component vanishes is null.  Off it the Jacobian is $J_d$ for some
    $d \in \{0, 1\}^m$ (\cref{ctds:prop:pal-inequality:iv}), so the LMI
    $J_d^\top P + P J_d \preceq -2c P$ holds at almost every point.  For a locally Lipschitz
    field this almost-everywhere LMI is equivalent to $\operatorname{osL} \le -c$ in
    $\|\cdot\|_P$ (\cref{thm:oneSidedLipschitz-weightedInner-le-iff-ae-lmi}). -/)]
theorem oneSidedLipschitz_proximalAugmentedLagrangianField_convexIndicator_le_of_lmi
    [DecidableEq ι] {H : X →L[ℝ] X} {c : ℝ}
    {P : WithLp 2 (X × EuclideanSpace ℝ ι) →L[ℝ] WithLp 2 (X × EuclideanSpace ℝ ι)}
    (hE : ∀ x, HasFDerivAt (∇ E) H x)
    (hγ : 0 < γ)
    (hP : IsStrictlyPositive P)
    (hlmi : ∀ d : ι → ℝ, (∀ i, d i = 0 ∨ d i = 1) →
      adjoint (augmentedSaddleOperator γ τ A H
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d))) ∘L P +
        P ∘L augmentedSaddleOperator γ τ A H
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d)) ≤
        (2 * -c) • P) :
    (VectorNorm.weightedInner hP).oneSidedLipschitz univ
      (proximalAugmentedLagrangianField γ τ E
        (Set.convexIndicator {y : EuclideanSpace ℝ ι | ∀ j, y j ≤ b j}) A) ≤
      ((-c : ℝ) : EReal) := by
  -- the field is Lipschitz, as `∇E` is affine
  obtain ⟨K, hK⟩ := lipschitzWith_proximalAugmentedLagrangianField_of (τ := τ) (A := A)
    (isClosedConvexProper_convexIndicator_le b) hγ
    (lipschitzWith_of_nnNorm_fderiv_le (fun x => (hE x).differentiableAt) fun x => by
      rw [(hE x).fderiv])
  let : MeasurableSpace (WithLp 2 (X × EuclideanSpace ℝ ι)) := borel _
  have : BorelSpace (WithLp 2 (X × EuclideanSpace ℝ ι)) := ⟨rfl⟩
  -- at almost every point no component of `A x + γλ - b` vanishes: the zero set of a component
  -- is a translate of the kernel of a nonzero linear functional
  set e := WithLp.prodContinuousLinearEquiv 2 ℝ X (EuclideanSpace ℝ ι)
  have hnull : ∀ i, ∀ᵐ z ∂(Measure.addHaar : Measure (WithLp 2 (X × EuclideanSpace ℝ ι))),
      (A z.fst + γ • z.snd - b) i ≠ 0 := fun i => by
    set ℓ : WithLp 2 (X × EuclideanSpace ℝ ι) →L[ℝ] ℝ := EuclideanSpace.proj i ∘L
      (A ∘L fst ℝ X (EuclideanSpace ℝ ι) ∘L
          (e : WithLp 2 (X × EuclideanSpace ℝ ι) →L[ℝ] X × EuclideanSpace ℝ ι) +
        γ • (snd ℝ X (EuclideanSpace ℝ ι) ∘L
          (e : WithLp 2 (X × EuclideanSpace ℝ ι) →L[ℝ] X × EuclideanSpace ℝ ι)))
    have hker : LinearMap.ker (ℓ : WithLp 2 (X × EuclideanSpace ℝ ι) →ₗ[ℝ] ℝ) ≠ ⊤ := fun h => by
      have h' : WithLp.toLp 2 (0, EuclideanSpace.single i 1) ∈
          LinearMap.ker (ℓ : WithLp 2 (X × EuclideanSpace ℝ ι) →ₗ[ℝ] ℝ) := h ▸ Submodule.mem_top
      have hγi : ℓ (WithLp.toLp 2 (0, EuclideanSpace.single i 1)) = γ := by simp [ℓ, e]
      exact hγ.ne' (hγi.symm.trans (LinearMap.mem_ker.1 h'))
    have h0 := Measure.addHaar_submodule Measure.addHaar _ hker
    rw [← measure_preimage_add_right _ (-WithLp.toLp 2 (0, γ⁻¹ • b))] at h0
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with z hz h
    refine hz (LinearMap.mem_ker.2 ?_)
    rw [← h]
    simp [ℓ, e, mul_add, mul_inv_cancel_left₀ hγ.ne', sub_eq_add_neg, add_assoc]
  -- there the Jacobian is `J_d` for `d ∈ {0, 1}ᵐ`, and the LMI holds
  refine (VectorNorm.oneSidedLipschitz_weightedInner_le_iff_ae_lmi (ν := Measure.addHaar) hP (-c)
    convex_univ (by simp) hK.locallyLipschitz.locallyLipschitzOn).2 ?_
  rw [interior_univ, Measure.restrict_univ]
  filter_upwards [ae_all_iff.2 hnull] with z hz
  have hJ : HasFDerivAt _ _ z := hasFDerivAt_proximalAugmentedLagrangianField_convexIndicator_le
    (E := E) (τ := τ) (x := z.fst) (lam := z.snd) (hE z.fst).differentiableAt hγ hz
  rw [hJ.fderiv, (hE z.fst).fderiv]
  exact hlmi _ fun i => by split_ifs <;> simp

end Inequality
