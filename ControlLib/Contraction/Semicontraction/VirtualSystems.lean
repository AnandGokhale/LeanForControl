/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import ControlLib.Contraction.Norms.Defs
public import ControlLib.Contraction.Semicontraction.Defs
public import ControlLib.Systems.Continuous
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import ControlLib.Contraction.Semicontraction.PartialContraction
import ControlLib.Contraction.Systems.ContractionBound
import Mathlib.Analysis.Convex.Integral
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Order.CompletePartialOrder

/-!
# The virtual system approach

Infinitesimal pseudocontraction toward an equilibrium, the average-Jacobian factorization of a
vector field, nonlinear observer design, and synchronization of all-to-all coupled systems, each
proved by a contraction argument for a suitable virtual system.
-/

@[expose] public section

open Matrix Set Filter Topology VectorNorm
open scoped MatrixOrder

namespace Semicontraction

variable {ι κ κ₁ κ₂ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]

/-- Infinitesimal pseudocontraction: if `μ(A(z)) ≤ -c` on a set `C`, then every trajectory of
`ẋ = A(x)(x - x*)` on `[0, T]` that stays in `C` satisfies
`‖x(t) - x*‖ ≤ e^{-ct} ‖x(0) - x*‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.26. -/
@[blueprint "ctds:lemma:equilibrium-contraction:bound"
  (title := "Infinitesimal pseudocontraction")
  (statement := /-- Let $\|\cdot\|$ be a norm on $\mathbb{R}^n$ with log norm $\mu$, let
    $A : \mathbb{R}^n \to \mathbb{R}^{n \times n}$, $x^* \in \mathbb{R}^n$ and
    $C \subseteq \mathbb{R}^n$, and assume $\mu(A(z)) \le -c$ for all $z \in C$. Then every
    trajectory $x$ of $\dot{x} = A(x)(x - x^*)$ (\cref{def:semicontraction-ode}) on $[0, T]$ with
    $x(t) \in C$ for all $t \in [0, T]$ satisfies
    \[ \|x(t) - x^*\| \le e^{-c t} \|x(0) - x^*\| \qquad \text{for } 0 \le t \le T. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~11.26. -/)
  (proof := /-- The error $x(t) - x^*$ is absolutely continuous with derivative
    $A(x(t))(x(t) - x^*)$ almost everywhere. Lumer's inequality bounds the pairing of this
    derivative with the error by $-c \|x(t) - x^*\|^2$, and the Gr\"onwall-type bound for regular
    pairings gives the estimate. -/)]
theorem pseudocontraction
    (N : VectorNorm ℝ (ι → ℝ))
    {A : (ι → ℝ) → Matrix ι ι ℝ} {C : Set (ι → ℝ)} {xs : ι → ℝ} {c : ℝ}
    (hC : ∀ z ∈ C, N.logNorm (A z) ≤ -c)
    {x : ℝ → ι → ℝ} {T : ℝ}
    (hx : (ode fun _ z ↦ A z *ᵥ (z - xs)).IsTrajectoryOn (fun _ ↦ ()) x (Icc 0 T))
    (hxC : ∀ t ∈ Icc 0 T, x t ∈ C) :
    ∀ t ∈ Icc 0 T, N (x t - xs) ≤ Real.exp (-c * t) * N (x 0 - xs) := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hI : uIcc 0 T ⊆ Icc 0 T := (uIcc_of_le hT).subset
  -- the error `x(t) - x*`, in `ℝⁿ` carrying `N`
  let e : (ι → ℝ) →L[ℝ] WithVectorNorm N := WithVectorNorm.continuousLinearEquiv N
  have hac : AbsolutelyContinuousOnInterval (fun r ↦ e (x r - xs)) 0 T :=
    e.lipschitzWith.comp_absolutelyContinuousOnInterval ((hx.absolutelyContinuousOnInterval hI).sub
      (LipschitzWith.const (α := ℝ) xs).lipschitzOnWith.absolutelyContinuousOnInterval)
  have hderiv : ∀ᵐ r, r ∈ Ioo 0 T → HasDerivAt (fun r ↦ e (x r - xs))
      (N.toContinuousLinearMap (A (x r)) (e (x r - xs))) r := by
    filter_upwards [hx.ae_hasDerivAt] with r hr hmem
    exact e.hasFDerivAt.comp_hasDerivAt r ((hr (by rwa [interior_Icc])).sub_const xs)
  -- Lumer's inequality with `μ(A(x(r))) ≤ -c`
  have hpair : ∀ᵐ r, r ∈ Ioo 0 T →
      (RegularPairing.ofNorm (WithVectorNorm N)) (N.toContinuousLinearMap (A (x r)) (e (x r - xs)))
        (e (x r - xs)) ≤ -c * ‖e (x r - xs)‖ ^ 2 :=
    .of_forall fun r hr ↦ ((RegularPairing.ofNorm _).pairing_le_logNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hC _ (hxC r (Ioo_subset_Icc_self hr))) (sq_nonneg _))
  have h := (RegularPairing.ofNorm _).norm_le_exp_integral_of_pairing_le (b := fun _ ↦ -c)
    intervalIntegrable_const hac hderiv hpair t ht
  rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm t] at h

/-- The average-Jacobian factorization: a continuously differentiable `F` with `F(x*) = 0`
satisfies `F(x) = A(x)(x - x*)` with the average Jacobian `A`.

Reference: Bullo, *Contraction Theory for Dynamical Systems*
(ed. 2), the second paragraph after Lemma 11.26. -/
@[blueprint "ctds:lemma:equilibrium-contraction:average-jacobian:factorization"
  (title := "Average-Jacobian factorization")
  (statement := /-- Let $F : \mathbb{R}^n \to \mathbb{R}^n$ have a continuous Jacobian $J$ and an
    equilibrium $x^*$, and let $A(x) = \int_0^1 J(x^* + s (x - x^*))\, ds$ be the average
    Jacobian (\cref{def:semicontraction-avgJacobian}). Then $F(x) = A(x)(x - x^*)$ for all
    $x \in \mathbb{R}^n$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), the second paragraph after Lemma~11.26. -/)
  (proof := /-- The fundamental theorem of calculus along the segment from $x^*$ to $x$
    (\cref{lem:semicontraction-hasDerivAt-line-of-hasJacobianAt}), one component at a
    time. -/)]
theorem eq_avgJacobian_mulVec_sub
    {F : (ι → ℝ) → ι → ℝ} {J : (ι → ℝ) → Matrix ι ι ℝ} {xs : ι → ℝ}
    (hF : ∀ x, HasJacobianAt F (J x) x)
    (hJ : Continuous J)
    (hFxs : F xs = 0)
    (x : ι → ℝ) :
    F x = avgJacobian J xs x *ᵥ (x - xs) := by
  -- along the segment from `x*` to `x` the Jacobian is continuous
  have hseg : Continuous fun s : ℝ ↦ J (xs + s • (x - xs)) :=
    hJ.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hent : ∀ i j,
      IntervalIntegrable (fun s : ℝ ↦ J (xs + s • (x - xs)) i j) MeasureTheory.volume 0 1 :=
    fun i j ↦ (hseg.matrix_elem i j).intervalIntegrable 0 1
  -- fundamental theorem of calculus along the segment, one component at a time
  have hint : IntervalIntegrable (fun s : ℝ ↦ J (xs + s • (x - xs)) *ᵥ (x - xs))
      MeasureTheory.volume 0 1 :=
    (hseg.matrix_mulVec continuous_const).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_line_of_hasJacobianAt hF xs (x - xs) s) hint
  simp only [one_smul, add_sub_cancel, zero_smul, add_zero, hFxs, sub_zero] at hftc
  rw [← hftc]
  ext i
  have hi := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).intervalIntegral_comp_comm
    hint
  simp only [ContinuousLinearMap.proj_apply] at hi
  rw [← hi]
  simp only [Matrix.mulVec, dotProduct, avgJacobian, Matrix.of_apply]
  simp only [intervalIntegral.integral_of_le zero_le_one]
  rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ (hent i j).1.mul_const _]
  simp only [MeasureTheory.integral_mul_const]

/-- Log-norm bound for the average Jacobian: on a convex set `C ∋ x*` where `μ(J(z)) ≤ b`, the
average Jacobian satisfies `μ(A(x)) ≤ b`.

Reference: Bullo, *Contraction Theory for Dynamical Systems*
(ed. 2), the second paragraph after Lemma 11.26. -/
@[blueprint "ctds:lemma:equilibrium-contraction:average-jacobian:log-norm"
  (title := "Log norm of the average Jacobian")
  (statement := /-- Let $\|\cdot\|$ be a norm on $\mathbb{R}^n$ with log norm $\mu$, let
    $J : \mathbb{R}^n \to \mathbb{R}^{n \times n}$ be continuous, let $C \subseteq \mathbb{R}^n$
    be convex with $x^* \in C$, and assume $\mu(J(z)) \le b$ for all $z \in C$. Then the average
    Jacobian $A(x) = \int_0^1 J(x^* + s (x - x^*))\, ds$
    (\cref{def:semicontraction-avgJacobian}) satisfies $\mu(A(x)) \le b$ for all $x \in C$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), the second paragraph after Lemma~11.26. -/)
  (proof := /-- Jensen's inequality for the convex function $\mu$ under the uniform measure on
    $[0, 1]$, since the segment from $x^*$ to $x$ stays in $C$. -/)]
theorem logNorm_avgJacobian_le
    (N : VectorNorm ℝ (ι → ℝ))
    {J : (ι → ℝ) → Matrix ι ι ℝ} {xs : ι → ℝ}
    {C : Set (ι → ℝ)} {b : ℝ}
    (hJ : Continuous J)
    (hCc : Convex ℝ C)
    (hxsC : xs ∈ C)
    (hb : ∀ z ∈ C, N.logNorm (J z) ≤ b)
    {x : ι → ℝ}
    (hx : x ∈ C) :
    N.logNorm (avgJacobian J xs x) ≤ b := by
  -- along the segment from `x*` to `x` the Jacobian is continuous
  have hseg : Continuous fun s : ℝ ↦ J (xs + s • (x - xs)) :=
    hJ.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hent : ∀ i j,
      IntervalIntegrable (fun s : ℝ ↦ J (xs + s • (x - xs)) i j) MeasureTheory.volume 0 1 :=
    fun i j ↦ (hseg.matrix_elem i j).intervalIntegrable 0 1
  -- Jensen's inequality for the convex log norm, under the uniform measure on `(0, 1]`
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Subsingleton.elim (avgJacobian J xs x) (J xs)]
    exact hb xs hxsC
  have : Nontrivial (WithVectorNorm N) := (WithVectorNorm.equiv N).injective.nontrivial
  let f : ℝ → WithVectorNorm N →L[ℝ] WithVectorNorm N :=
    fun s ↦ N.toContinuousLinearMap (J (xs + s • (x - xs)))
  have hΦ : Continuous (N.toContinuousLinearMap.toLinearMap) :=
    LinearMap.continuous_of_finiteDimensional _
  have hf : Continuous f := hΦ.comp hseg
  have hg : Continuous fun s ↦ _root_.logNorm (f s) := lipschitzWith_logNorm.continuous.comp hf
  have : MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume.restrict (Ioc (0 : ℝ) 1)) :=
    ⟨by simp⟩
  have hjensen := (convexOn_logNorm (E := WithVectorNorm N)).map_integral_le
    (μ := MeasureTheory.volume.restrict (Ioc (0 : ℝ) 1)) (f := f)
    lipschitzWith_logNorm.continuous.continuousOn isClosed_univ (.of_forall fun _ ↦ mem_univ _)
    (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  -- the integral of the operators is the operator of the average Jacobian
  have hint : ∫ s in Ioc (0 : ℝ) 1, f s = N.toContinuousLinearMap (avgJacobian J xs x) := by
    -- expand each matrix in the matrix units
    have hsum : ∀ M : Matrix ι ι ℝ, N.toContinuousLinearMap M =
        ∑ i, ∑ j, M i j • N.toContinuousLinearMap (Matrix.single i j 1) := fun M ↦ by
      conv_lhs => rw [Matrix.matrix_eq_sum_single M]
      simp only [map_sum, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
    have hfs : f = fun s ↦ ∑ i, ∑ j, J (xs + s • (x - xs)) i j •
        N.toContinuousLinearMap (Matrix.single i j 1) :=
      funext fun s ↦ hsum _
    rw [hfs, hsum (avgJacobian J xs x)]
    rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
      MeasureTheory.integrable_finsetSum _ fun j _ ↦ ((hent i j).1).smul_const _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ ((hent i j).1).smul_const _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_smul_const, avgJacobian, Matrix.of_apply,
      intervalIntegral.integral_of_le zero_le_one]
  -- the log norm along the segment, which stays in `C`, is at most `b`
  have hle : ∫ s in Ioc (0 : ℝ) 1, _root_.logNorm (f s) ≤ ∫ _ in Ioc (0 : ℝ) 1, b :=
    MeasureTheory.setIntegral_mono_on (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (MeasureTheory.integrableOn_const (by simp)) measurableSet_Ioc fun s hs ↦
      hb _ (hCc.add_smul_sub_mem hxsC hx ⟨hs.1.le, hs.2⟩)
  have hvol : MeasureTheory.volume.real (Ioc (0 : ℝ) 1) = 1 := by simp
  rw [MeasureTheory.setIntegral_const, hvol, one_smul] at hle
  rw [VectorNorm.logNorm, ← hint]
  exact hjensen.trans hle

omit [DecidableEq κ] in
/-- Nonlinear observer design: if `μ(J_F(x, u) + K J_h(x)) ≤ -c` for all `u ∈ 𝒰` and `x`,
then, along a trajectory `x` of `ẋ = F(x, u(t))` with `u(t) ∈ 𝒰`, every trajectory of the
observer `ẏ = F(y, u(t)) + K (h(y) - h(x(t)))` on `[0, T]` satisfies
`‖y(t) - x(t)‖ ≤ e^{-ct} ‖y(0) - x(0)‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.27. -/
@[blueprint "ctds:lemma:observer-design"
  (title := "Nonlinear observer design")
  (statement := /-- Let $\|\cdot\|$ be a norm on $\mathbb{R}^n$ with log norm $\mu$, let
    $F(\cdot, u)$ have Jacobian $J_F(x, u)$ and $h : \mathbb{R}^n \to \mathbb{R}^m$ have Jacobian
    $J_h(x)$, let $K \in \mathbb{R}^{n \times m}$, and assume
    $\mu(J_F(x, u) + K J_h(x)) \le -c$ for all $u \in \mathcal{U}$ and $x \in \mathbb{R}^n$.
    Let $u(t) \in \mathcal{U}$ for all $t$, let $x$ be a trajectory of $\dot{x} = F(x, u(t))$ and
    $y$ a trajectory of $\dot{y} = F(y, u(t)) + K (h(y) - h(x(t)))$ on $[0, T]$
    (\cref{def:semicontraction-ode}). Then
    \[ \|y(t) - x(t)\| \le e^{-c t} \|y(0) - x(0)\| \qquad \text{for } 0 \le t \le T. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Lemma~11.27. -/)
  (proof := /-- The plant trajectory $x$ is also a trajectory of the observer, whose correction
    vanishes along $x$. The observer has Jacobian $J_F + K J_h$, so it is contracting with rate
    $c$, and its two trajectories $x$ and $y$ approach each other at that rate. -/)]
theorem observer_design
    {U : Type*}
    (N : VectorNorm ℝ (ι → ℝ))
    {F : (ι → ℝ) → U → ι → ℝ} {JF : (ι → ℝ) → U → Matrix ι ι ℝ}
    {h : (ι → ℝ) → κ → ℝ} {Jh : (ι → ℝ) → Matrix κ ι ℝ} {K : Matrix ι κ ℝ}
    {𝒰 : Set U} {c : ℝ}
    (hF : ∀ u x, HasJacobianAt (F · u) (JF x u) x)
    (hh : ∀ x, HasFDerivAt h (LinearMap.toContinuousLinearMap (Jh x).mulVecLin) x)
    (hcond : ∀ u ∈ 𝒰, ∀ x, N.logNorm (JF x u + K * Jh x) ≤ -c)
    {u : ℝ → U} {x y : ℝ → ι → ℝ} {T : ℝ}
    (hu : ∀ t, u t ∈ 𝒰)
    (hx : (ode fun t z ↦ F z (u t)).IsTrajectoryOn (fun _ ↦ ()) x (Icc 0 T))
    (hy : (ode fun t z ↦ F z (u t) + K *ᵥ (h z - h (x t))).IsTrajectoryOn (fun _ ↦ ()) y
      (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, N (y t - x t) ≤ Real.exp (-c * t) * N (y 0 - x 0) := by
  intro t ht
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Subsingleton.elim (y t - x t) 0, Subsingleton.elim (y 0 - x 0) 0]
  rcases (ht.1.trans ht.2).eq_or_lt with rfl | hT
  · obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    simp
  -- `x` is also a trajectory of the observer, whose correction vanishes along `x`
  let S := ode fun t z ↦ F z (u t) + K *ᵥ (h z - h (x t))
  have hxS : S.IsTrajectoryOn (fun _ ↦ ()) x (Icc 0 T) :=
    hx.congr_vectorField fun τ _ ↦ by
      simp [S, ContinuousSystem.vectorField]
  -- the observer has Jacobian `J_F + K J_h`
  have hJac : ∀ τ z, HasJacobianAt (S.vectorField (fun _ ↦ ()) τ) (JF z (u τ) + K * Jh z) z := by
    intro τ z
    have hK : HasFDerivAt (fun z ↦ K *ᵥ (h z - h (x τ)))
        ((LinearMap.toContinuousLinearMap K.mulVecLin).comp
          (LinearMap.toContinuousLinearMap (Jh z).mulVecLin)) z :=
      (LinearMap.toContinuousLinearMap K.mulVecLin).hasFDerivAt.comp z ((hh z).sub_const _)
    refine ((hF (u τ) z).add hK).congr_fderiv ?_
    ext v : 1
    simp [add_mulVec, mulVec_mulVec]
  have hc := ContinuousSystem.IsContractingOn.of_logNorm (s := S) (u := fun _ ↦ ())
    (J := fun τ z ↦ JF z (u τ) + K * Jh z) N isOpen_univ convex_univ
    (.of_forall fun τ z _ ↦ hJac τ z) (.of_forall fun τ z _ ↦ hcond _ (hu τ) z)
  simpa using hc 0 T hT y x hy hxS (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) t ht

omit [DecidableEq ι] in
/-- Synchronization of all-to-all coupled systems: if `μ(J_F(t, x) - n J_g(x)) ≤ -c`, then every
trajectory of `ẋᵢ = F(t, xᵢ) + Σⱼ (g(xⱼ) - g(xᵢ))` on `[0, T]` satisfies
`‖xᵢ(t) - xⱼ(t)‖ ≤ e^{-ct} ‖xᵢ(0) - xⱼ(0)‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 11.28. -/
@[blueprint "ctds:thm:sync-all-to-all"
  (title := "Synchronization of all-to-all coupled systems")
  (statement := /-- Let $\|\cdot\|$ be a norm on $\mathbb{R}^d$ with log norm $\mu$, let
    $F(t, \cdot)$ have Jacobian $J_F(t, x)$ and $g$ have Jacobian $J_g(x)$, and assume
    $\mu(J_F(t, x) - n J_g(x)) \le -c$ for all $t, x$. Then every trajectory of the $n$ coupled
    systems $\dot{x}_i = F(t, x_i) + \sum_{j=1}^n (g(x_j) - g(x_i))$ on $[0, T]$
    (\cref{def:semicontraction-ode}) satisfies, for all $i, j$,
    \[ \|x_i(t) - x_j(t)\| \le e^{-c t} \|x_i(0) - x_j(0)\| \qquad
      \text{for } 0 \le t \le T. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Theorem~11.28. -/)
  (proof := /-- Each agent follows the virtual system
    $\dot{z} = F(t, z) - n g(z) + \sum_k g(x_k(t))$, whose Jacobian $J_F - n J_g$ has log norm at
    most $-c$. Two trajectories of this contracting system approach each other at rate $c$. -/)]
theorem sync_allToAll
    (N : VectorNorm ℝ (κ → ℝ))
    {F : ℝ → (κ → ℝ) → κ → ℝ} {JF : ℝ → (κ → ℝ) → Matrix κ κ ℝ}
    {g : (κ → ℝ) → κ → ℝ} {Jg : (κ → ℝ) → Matrix κ κ ℝ} {c : ℝ}
    (hF : ∀ t x, HasJacobianAt (F t) (JF t x) x)
    (hg : ∀ x, HasJacobianAt g (Jg x) x)
    (hcond : ∀ t x, N.logNorm (JF t x - (Fintype.card ι : ℝ) • Jg x) ≤ -c)
    {X : ℝ → ι → κ → ℝ} {T : ℝ}
    (hX : (ode fun t (Z : ι → κ → ℝ) i ↦ F t (Z i) + ∑ j, (g (Z j) - g (Z i))).IsTrajectoryOn
      (fun _ ↦ ()) X (Icc 0 T))
    (i j : ι) :
    ∀ t ∈ Icc 0 T, N (X t i - X t j) ≤ Real.exp (-c * t) * N (X 0 i - X 0 j) := by
  intro t ht
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp [Subsingleton.elim (X t i - X t j) 0, Subsingleton.elim (X 0 i - X 0 j) 0]
  rcases (ht.1.trans ht.2).eq_or_lt with rfl | hT
  · obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    simp
  -- each agent follows the virtual system `ż = F(t, z) - n g(z) + Σₖ g(xₖ(t))`
  let S := ode fun τ z ↦ F τ z - (Fintype.card ι : ℝ) • g z + ∑ k, g (X τ k)
  have hfield : ∀ τ (Z : ι → κ → ℝ) l, F τ (Z l) + ∑ k, (g (Z k) - g (Z l)) =
      F τ (Z l) - (Fintype.card ι : ℝ) • g (Z l) + ∑ k, g (Z k) := by
    intro τ Z l
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
    abel
  have hcomp : ∀ l, S.IsTrajectoryOn (fun _ ↦ ()) (fun τ ↦ X τ l) (Icc 0 T) := by
    intro l a b hab hI
    obtain ⟨hint, heq⟩ := hX a b hab hI
    let P : (ι → κ → ℝ) →L[ℝ] κ → ℝ := ContinuousLinearMap.proj l
    have hfun : (fun τ ↦ S.vectorField (fun _ ↦ ()) τ (X τ l)) = fun τ ↦
        P ((ode fun τ (Z : ι → κ → ℝ) l ↦ F τ (Z l) + ∑ k, (g (Z k) - g (Z l))).vectorField
          (fun _ ↦ ()) τ (X τ)) := by
      funext τ
      exact (hfield τ (X τ) l).symm
    rw [hfun]
    refine ⟨⟨P.integrable_comp hint.1, P.integrable_comp hint.2⟩, ?_⟩
    rw [P.intervalIntegral_comp_comm hint, ← heq]
    rfl
  -- the virtual system has Jacobian `J_F - n J_g`
  have hJac : ∀ τ z, HasJacobianAt (S.vectorField (fun _ ↦ ()) τ)
      (JF τ z - (Fintype.card ι : ℝ) • Jg z) z := by
    intro τ z
    refine (((hF τ z).sub ((hg z).const_smul (Fintype.card ι : ℝ))).add_const _).congr_fderiv ?_
    ext v : 1
    simp [sub_mulVec, smul_mulVec]
  have hc := ContinuousSystem.IsContractingOn.of_logNorm (s := S) (u := fun _ ↦ ())
    (J := fun τ z ↦ JF τ z - (Fintype.card ι : ℝ) • Jg z) N isOpen_univ convex_univ
    (.of_forall fun τ z _ ↦ hJac τ z) (.of_forall fun τ z _ ↦ hcond τ z)
  simpa using hc 0 T hT _ _ (hcomp i) (hcomp j) (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) t ht

end Semicontraction
