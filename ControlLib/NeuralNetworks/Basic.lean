/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import ControlLib.NeuralNetworks.Models
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Recurrent neural networks: basic facts

Facts about the network models of `ControlLib.NeuralNetworks.Models` that involve no notion of
contraction: secant slopes, derivatives, Lipschitz constants and analyticity of elementwise maps,
the forward Euler steps of the continuous-time models, continuity of the vector fields, equilibria
at the origin, rewritings of the models, and the
linearization of the `tanh` echo state network at the origin.
-/

@[expose] public section

open Matrix Set
open scoped NNReal

namespace Neural

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Continuous- and discrete-time models -/

/-- **Forward Euler step of the Hopfield model**: a forward Euler step of step size `1` of the
Hopfield field is the discrete-time Hopfield update plus `(I - C) x`.  For `c = 1` it is the
discrete-time Hopfield update itself. -/
@[blueprint "lem:neural-add-hopfieldField"
  (title := "Forward Euler step of the Hopfield model")
  (latexEnv := "lemma")
  (statement := /-- For $c \in \mathbb{R}^n$ with $C = [c]$, and for all $u$ and $x$,
    \[ x + f_{\mathrm{HNN}}(x, u) = (I_n - C) x + \mathcal{T}_{\mathrm{H}}(x), \]
    with the Hopfield field $f_{\mathrm{HNN}}$ (\cref{ctds:eq:Hopfield}) and the discrete-time
    Hopfield update $\mathcal{T}_{\mathrm{H}}$ (\cref{ctds:eq:Hopfield-dt}). -/)
  (proof := /-- Direct computation from the definition
    $f_{\mathrm{HNN}}(x, u) = -C x + \mathcal{T}_{\mathrm{H}}(x)$. -/)]
theorem add_hopfieldField (c : ι → ℝ) (A : Matrix ι ι ℝ) (φ : ι → ℝ → ℝ) (u x : ι → ℝ) :
    x + hopfieldField c A φ u x = diagonal (1 - c) *ᵥ x + hopfieldMap A φ u x := by
  ext i
  simp only [hopfieldField, hopfieldMap, Pi.add_apply, Pi.neg_apply, mulVec_diagonal, Pi.sub_apply,
    Pi.one_apply]
  ring

/-- **Forward Euler step of the firing-rate model**: a forward Euler step of step size `1` of the
firing-rate field is the discrete-time firing-rate update plus `(I - C) x`.  For `c = 1` it is
the discrete-time firing-rate update itself. -/
@[blueprint "lem:neural-add-firingRateField"
  (title := "Forward Euler step of the firing-rate model")
  (latexEnv := "lemma")
  (statement := /-- For $c \in \mathbb{R}^n$ with $C = [c]$, and for all $u$ and $x$,
    \[ x + f_{\mathrm{FR}}(x, u) = (I_n - C) x + \mathcal{T}_{\mathrm{FR}}(x), \]
    with the firing-rate field $f_{\mathrm{FR}}$ (\cref{ctds:eq:firing-rate}) and the
    discrete-time firing-rate update $\mathcal{T}_{\mathrm{FR}}$
    (\cref{ctds:eq:firing-rate-dt}). -/)
  (proof := /-- Direct computation from the definition
    $f_{\mathrm{FR}}(x, u) = -C x + \mathcal{T}_{\mathrm{FR}}(x)$. -/)]
theorem add_firingRateField (c : ι → ℝ) (A : Matrix ι ι ℝ) (φ : ι → ℝ → ℝ) (u x : ι → ℝ) :
    x + firingRateField c A φ u x = diagonal (1 - c) *ᵥ x + firingRateMap A φ u x := by
  ext i
  simp only [firingRateField, firingRateMap, Pi.add_apply, Pi.neg_apply, mulVec_diagonal,
    Pi.sub_apply,
    Pi.one_apply]
  ring

/-! ### Elementwise maps -/

omit [Fintype ι] [DecidableEq ι] in
/-- The increment of an elementwise map is a diagonal matrix of secant slopes, taken in a set `S`
that contains every secant slope, times the increment of the argument. -/
@[blueprint "lem:neural-exists-diagonal-secant"
  (title := "Increments of an elementwise map through secant slopes")
  (latexEnv := "lemma")
  (statement := /-- Let $S \subseteq \mathbb{R}$ be nonempty and let every secant slope
    $(\varphi_i(y_1) - \varphi_i(y_2))/(y_1 - y_2)$, $y_1 \ne y_2$, lie in $S$.  For all $x, y \in
    \mathbb{R}^n$ there is $d \in S^n$ with $\varphi_i(x_i) - \varphi_i(y_i) = d_i (x_i - y_i)$
    for every $i$, that is, $\Phi(x) - \Phi(y) = [d] (x - y)$. -/)
  (proof := /-- Take $d_i$ the secant slope at $(x_i, y_i)$ when $x_i \ne y_i$ and any element of
    $S$ otherwise. -/)]
theorem exists_diagonal_secant {φ : ι → ℝ → ℝ} {S : Set ℝ} (hS : S.Nonempty)
    (hφ : ∀ i y₁ y₂, y₁ ≠ y₂ → (φ i y₁ - φ i y₂) / (y₁ - y₂) ∈ S) (x y : ι → ℝ) :
    ∃ d : ι → ℝ, (∀ i, d i ∈ S) ∧ ∀ i, φ i (x i) - φ i (y i) = d i * (x i - y i) := by
  obtain ⟨s, hs⟩ := hS
  refine ⟨fun i => if x i = y i then s else (φ i (x i) - φ i (y i)) / (x i - y i),
    fun i => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact hs
    · exact hφ i _ _ h
  · intro i
    dsimp only
    split_ifs with h
    · simp [h]
    · field_simp [sub_ne_zero.2 h]

/-- An elementwise map of differentiable functions has the diagonal matrix of derivatives as
derivative. -/
@[blueprint "lem:neural-hasFDerivAt-elementwiseMap"
  (title := "Derivative of an elementwise map")
  (latexEnv := "lemma")
  (statement := /-- If $\varphi_i'(y_i) = d_i$ for all $i$, then $\Phi$ has derivative $[d]$ at $y$.
    -/)
  (proof := /-- Differentiate componentwise. -/)]
theorem hasFDerivAt_elementwiseMap {ψ : ι → ℝ → ℝ} {d y : ι → ℝ}
    (h : ∀ i, HasDerivAt (ψ i) (d i) (y i)) :
    HasFDerivAt (elementwiseMap ψ) (LinearMap.toContinuousLinearMap (toLin' (diagonal d))) y := by
  refine hasFDerivAt_pi'.2 fun i => ?_
  have := (h i).hasFDerivAt.comp (g := ψ i) (f := fun f : ι → ℝ => f i) y
    (hasFDerivAt_apply (𝕜 := ℝ) i y)
  refine this.congr_fderiv ?_
  ext z
  simp [mulVec_diagonal, mul_comm]

omit [DecidableEq ι] in
/-- An elementwise map of `K`-Lipschitz functions is `K`-Lipschitz in the sup norm. -/
@[blueprint "lem:neural-lipschitzWith-elementwiseMap"
  (title := "Lipschitz constant of an elementwise map")
  (latexEnv := "lemma")
  (statement := /-- If every $\psi_i$ is $K$-Lipschitz, then $x \mapsto (\psi_i(x_i))_i$ is
    $K$-Lipschitz with respect to $\|\cdot\|_\infty$. -/)
  (proof := /-- $|\psi_i(x_i) - \psi_i(y_i)| \le K |x_i - y_i| \le K \|x - y\|_\infty$. -/)]
theorem lipschitzWith_elementwiseMap {ψ : ι → ℝ → ℝ} {K : ℝ≥0}
    (h : ∀ i, LipschitzWith K (ψ i)) : LipschitzWith K (elementwiseMap ψ) :=
  LipschitzWith.of_dist_le_mul fun x y => (dist_pi_le_iff (by positivity)).2 fun i =>
    ((h i).dist_le_mul (x i) (y i)).trans (by gcongr; exact dist_le_pi_dist x y i)

omit [DecidableEq ι] in
/-- An elementwise map of analytic functions is analytic. -/
@[blueprint "lem:neural-analyticOnNhd-elementwiseMap"
  (title := "Analyticity of an elementwise map")
  (latexEnv := "lemma")
  (statement := /-- If every $\psi_i$ is analytic on $\mathbb{R}$, then
    $x \mapsto (\psi_i(x_i))_i$ is analytic on $\mathbb{R}^n$. -/)
  (proof := /-- Each component is the composition of $\psi_i$ with a coordinate projection. -/)]
theorem analyticOnNhd_elementwiseMap {ψ : ι → ℝ → ℝ}
    (h : ∀ i, AnalyticOnNhd ℝ (ψ i) univ) : AnalyticOnNhd ℝ (elementwiseMap ψ) univ :=
  fun y _ => analyticAt_pi_iff.2 fun i =>
    (h i (y i) (mem_univ _)).comp (f := fun x : ι → ℝ => x i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).analyticAt y)

omit [DecidableEq ι] in
/-- An elementwise map of `C^k` functions is `C^k`. -/
@[blueprint "lem:neural-contDiff-elementwiseMap"
  (title := "Smoothness of an elementwise map")
  (latexEnv := "lemma")
  (statement := /-- If every $\psi_i$ is $C^k$, then $x \mapsto (\psi_i(x_i))_i$ is $C^k$. -/)
  (proof := /-- Each component is the composition of $\psi_i$ with a coordinate projection. -/)]
theorem contDiff_elementwiseMap {ψ : ι → ℝ → ℝ} {k : WithTop ℕ∞}
    (h : ∀ i, ContDiff ℝ k (ψ i)) : ContDiff ℝ k (elementwiseMap ψ) :=
  contDiff_pi.2 fun i =>
    (h i).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).contDiff

omit [Fintype ι] [DecidableEq ι] in
/-- The elementwise hyperbolic tangent has derivative the identity at the origin. -/
@[blueprint "lem:neural-hasFDerivAt-elementwiseMap-tanh-zero"
  (title := "Derivative of the elementwise hyperbolic tangent at the origin")
  (latexEnv := "lemma")
  (statement := /-- The elementwise map (\cref{def:elementwiseMap}) of $\tanh$ has derivative
    $I_n$ at $0 \in \mathbb{R}^n$. -/)
  (proof := /-- Entry $i$ is $x \mapsto \tanh(x_i)$, with derivative
    $(1 - \tanh(0)^2) e_i^\top = e_i^\top$ at $0$. -/)]
theorem hasFDerivAt_elementwiseMap_tanh_zero [Finite ι] :
    HasFDerivAt (elementwiseMap (fun _ : ι => Real.tanh)) (ContinuousLinearMap.id ℝ (ι → ℝ)) 0 := by
  cases nonempty_fintype ι
  rw [hasFDerivAt_pi']
  intro i
  have := (Real.hasDerivAt_tanh 0).comp_hasFDerivAt_of_eq (0 : ι → ℝ)
    (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : ι => ℝ) i 0) (by simp)
  simp only [Real.tanh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    one_smul] at this
  exact this

/-- For `λ ≥ 0`, `soft_λ(z) = max (z - λ) 0 + min (z + λ) 0`. -/
@[blueprint "lem:neural-sparse-softThreshold-eq-max-add-min"
  (title := "Soft thresholding as a sum of a maximum and a minimum")
  (latexEnv := "lemma")
  (statement := /-- For $\lambda \ge 0$ and $z \in \mathbb{R}$, $\operatorname{soft}_\lambda(z) =
    \max\{z - \lambda, 0\} + \min\{z + \lambda, 0\}$. -/)
  (proof := /-- Case analysis on the sign of $z$. -/)]
theorem softThreshold_eq_max_add_min {lam : ℝ} (hlam : 0 ≤ lam) (z : ℝ) :
    softThreshold lam z = max (z - lam) 0 + min (z + lam) 0 := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [softThreshold, Real.sign_of_neg hz, abs_of_neg hz]
    simp only [max_def, min_def]; split_ifs <;> linarith
  · simp [softThreshold, hlam]
  · rw [softThreshold, Real.sign_of_pos hz, abs_of_pos hz]
    simp only [max_def, min_def]; split_ifs <;> linarith

/-! ### Hopfield, firing-rate and decision networks -/

/-- With continuous activation functions the Hopfield field is continuous. -/
@[blueprint "lem:neural-continuous-hopfieldField"
  (title := "Continuity of the Hopfield field")
  (latexEnv := "lemma")
  (statement := /-- If every $\varphi_i$ is continuous, $f_{\mathrm{HNN}}$ is continuous. -/)
  (proof := /-- Compositions of continuous maps. -/)]
theorem continuous_hopfieldField (c : ι → ℝ) (A : Matrix ι ι ℝ) {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, Continuous (φ i)) (u : ι → ℝ) : Continuous (hopfieldField c A φ u) := by
  have hΦ : Continuous (elementwiseMap φ) := continuous_pi fun i => (hφ i).comp (continuous_apply i)
  exact (continuous_const.matrix_mulVec continuous_id).neg.add
    ((continuous_const.matrix_mulVec hΦ).add continuous_const)

/-- With continuous activation functions the firing-rate field is continuous. -/
@[blueprint "lem:neural-continuous-firingRateField"
  (title := "Continuity of the firing-rate field")
  (latexEnv := "lemma")
  (statement := /-- If every $\varphi_i$ is continuous, $f_{\mathrm{FR}}$ is continuous. -/)
  (proof := /-- Compositions of continuous maps. -/)]
theorem continuous_firingRateField (c : ι → ℝ) (A : Matrix ι ι ℝ) {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, Continuous (φ i)) (u : ι → ℝ) : Continuous (firingRateField c A φ u) := by
  have hΦ : Continuous (elementwiseMap φ) := continuous_pi fun i => (hφ i).comp (continuous_apply i)
  exact (continuous_const.matrix_mulVec continuous_id).neg.add
    (hΦ.comp ((continuous_const.matrix_mulVec continuous_id).add continuous_const))

/-- The Persidskii-type model is the Hopfield model with `C = 0` and `u = 0`. -/
@[blueprint "lem:neural-persidskiiField-eq"
  (title := "The Persidskii-type model as a Hopfield model")
  (latexEnv := "lemma")
  (statement := /-- $A \Phi(x) = f_{\mathrm{HNN}}(x)$ with $C = 0$ and $u = 0$. -/)
  (proof := /-- Expand. -/)]
theorem persidskiiField_eq (A : Matrix ι ι ℝ) (φ : ι → ℝ → ℝ) :
    persidskiiField A φ = hopfieldField 0 A φ 0 := by
  funext x
  simp [persidskiiField, hopfieldField, hopfieldMap]

/-- If every `φᵢ(0) = 0`, the origin is an equilibrium of the firing-rate decision network. -/
@[blueprint "lem:neural-decisionFiringRateField-zero"
  (title := "The origin is an equilibrium of the firing-rate decision network")
  (latexEnv := "lemma")
  (statement := /-- If $\varphi_i(0) = 0$ for all $i$, then $f_{\mathrm{FR},\nu}(0) = 0$. -/)
  (proof := /-- Evaluate. -/)]
theorem decisionFiringRateField_zero {A : Matrix ι ι ℝ} {φ : ι → ℝ → ℝ}
    (hφ0 : ∀ i, φ i 0 = 0) (ν : ℝ) : decisionFiringRateField A φ ν 0 = 0 := by
  have h : elementwiseMap (fun i y => ν * φ i y) 0 = 0 := by
    ext i
    simp [elementwiseMap_apply, hφ0]
  simp [decisionFiringRateField, firingRateField, firingRateMap, h]

/-- If every `φᵢ(0) = 0`, the origin is an equilibrium of the Hopfield decision network. -/
@[blueprint "lem:neural-decisionHopfieldField-zero"
  (title := "The origin is an equilibrium of the Hopfield decision network")
  (latexEnv := "lemma")
  (statement := /-- If $\varphi_i(0) = 0$ for all $i$, then $f_{\mathrm{HNN},\nu}(0) = 0$. -/)
  (proof := /-- Evaluate. -/)]
theorem decisionHopfieldField_zero {A : Matrix ι ι ℝ} {φ : ι → ℝ → ℝ}
    (hφ0 : ∀ i, φ i 0 = 0) (ν : ℝ) : decisionHopfieldField A φ ν 0 = 0 := by
  have h : elementwiseMap (fun i y => ν * φ i y) 0 = 0 := by
    ext i
    simp [elementwiseMap_apply, hφ0]
  simp [decisionHopfieldField, hopfieldField, hopfieldMap, h]

/-- The firing-rate decision field as a sum of continuous linear maps and an elementwise map. -/
@[blueprint "lem:neural-decisionFiringRateField-eq-clm"
  (title := "Firing-rate decision field through linear maps")
  (latexEnv := "lemma")
  (statement := /-- $f_{\mathrm{FR},\nu}(x) = -D x + \Phi_\nu(A x)$ with
    $\Phi_\nu(y) = (\nu \varphi_i(y_i))_i$. -/)
  (proof := /-- Unfold the definitions. -/)]
theorem decisionFiringRateField_eq_clm (A : Matrix ι ι ℝ) (φ : ι → ℝ → ℝ) (ν : ℝ) :
    decisionFiringRateField A φ ν = fun x => -LinearMap.toContinuousLinearMap
      (toLin' (diagonal (A *ᵥ 1))) x +
        elementwiseMap (fun i y => ν * φ i y) (LinearMap.toContinuousLinearMap (toLin' A) x) := by
  funext x
  simp [decisionFiringRateField, firingRateField, firingRateMap]

/-- The Hopfield decision field as a sum of continuous linear maps and an elementwise map. -/
@[blueprint "lem:neural-decisionHopfieldField-eq-clm"
  (title := "Hopfield decision field through linear maps")
  (latexEnv := "lemma")
  (statement := /-- $f_{\mathrm{HNN},\nu}(x) = -D x + A \Phi_\nu(x)$ with
    $\Phi_\nu(y) = (\nu \varphi_i(y_i))_i$. -/)
  (proof := /-- Unfold the definitions. -/)]
theorem decisionHopfieldField_eq_clm (A : Matrix ι ι ℝ) (φ : ι → ℝ → ℝ) (ν : ℝ) :
    decisionHopfieldField A φ ν = fun x => -LinearMap.toContinuousLinearMap
      (toLin' (diagonal (A *ᵥ 1))) x +
        LinearMap.toContinuousLinearMap (toLin' A) (elementwiseMap (fun i y => ν * φ i y) x) := by
  funext x
  simp [decisionHopfieldField, hopfieldField, hopfieldMap]

/-! ### Sparse reconstruction networks -/

section Sparse

variable {m : Type*} [Fintype m]

/-- `F(x)ᵢ = -xᵢ + φ(xᵢ + (Hᵀ(b - Hx))ᵢ)`. -/
@[blueprint "lem:neural-sparse-sparseField-apply"
  (title := "Components of the sparse reconstruction network")
  (latexEnv := "lemma")
  (statement := /-- The $i$-th component of the network (\cref{ctds:eq:neural-sparse-flow}) is
    $F_i(x) = -x_i + \varphi(x_i + (H^\top (b - H x))_i)$. -/)
  (proof := /-- $(I_n - H^\top H) x + H^\top b = x + H^\top (b - H x)$. -/)]
theorem sparseField_apply (V : SparseVariant) (H : Matrix m ι ℝ) (b : m → ℝ) (lam : ℝ)
    (x : ι → ℝ) (i : ι) :
    sparseField V H b lam x i = -x i + V.activation lam (x i + (Hᵀ *ᵥ (b - H *ᵥ x)) i) := by
  simp [sparseField, firingRateField, firingRateMap, sub_mulVec, mulVec_sub, Matrix.one_mulVec]
  ring_nf

omit [DecidableEq ι] in
/-- `z(x) - z(y) = (x - y) - HᵀH (x - y)`. -/
@[blueprint "lem:neural-sparse-input-sub"
  (title := "Differences of the activation inputs")
  (latexEnv := "lemma")
  (statement := /-- With $z(x) = x + H^\top (b - H x)$, $z(x) - z(y) = (I_n - H^\top H)(x - y)$. -/)
  (proof := /-- Linearity. -/)]
theorem input_sub (H : Matrix m ι ℝ) (b : m → ℝ) (x y : ι → ℝ) :
    (x + Hᵀ *ᵥ (b - H *ᵥ x)) - (y + Hᵀ *ᵥ (b - H *ᵥ y)) = (x - y) - (Hᵀ * H) *ᵥ (x - y) := by
  simp only [mulVec_sub, ← mulVec_mulVec]; abel

/-- `Fᵢ(x) - Fᵢ(y)` through the activation inputs. -/
@[blueprint "lem:neural-sparse-sparseField-sub-apply"
  (title := "Componentwise differences of the network")
  (latexEnv := "lemma")
  (statement := /-- $F_i(x) - F_i(y) = -(x_i - y_i) + \varphi(z_i(x)) - \varphi(z_i(y))$, with $z(x)
    = x + H^\top (b - H x)$. -/)
  (proof := /-- \cref{lem:neural-sparse-sparseField-apply}. -/)]
theorem sparseField_sub_apply (V : SparseVariant) (H : Matrix m ι ℝ) (b : m → ℝ) (lam : ℝ)
    (x y : ι → ℝ) (i : ι) :
    sparseField V H b lam x i - sparseField V H b lam y i = -(x i - y i) +
      (V.activation lam ((x + Hᵀ *ᵥ (b - H *ᵥ x)) i) -
        V.activation lam ((y + Hᵀ *ᵥ (b - H *ᵥ y)) i)) := by
  rw [sparseField_apply, sparseField_apply]; simp only [Pi.add_apply]; ring

/-- The activation of either variant is continuous for `λ ≥ 0`. -/
@[blueprint "lem:neural-sparse-activation-continuous"
  (title := "The sparse activations are continuous")
  (latexEnv := "lemma")
  (statement := /-- For $\lambda \ge 0$, the activation (\cref{def:neural-sparseVariant-activation})
    is continuous. -/)
  (proof := /-- \cref{lem:neural-sparse-softThreshold-eq-max-add-min} and continuity of $\max$ and
    $\min$. -/)]
theorem SparseVariant.continuous_activation (V : SparseVariant) {lam : ℝ} (hlam : 0 ≤ lam) :
    Continuous (V.activation lam) := by
  cases V
  · simp only [SparseVariant.activation]
    rw [show softThreshold lam = fun z => max (z - lam) 0 + min (z + lam) 0 from
      funext (softThreshold_eq_max_add_min hlam)]
    fun_prop
  · change Continuous fun z : ℝ => max 0 (z - lam)
    fun_prop

/-- The network vector field is continuous for `λ ≥ 0`. -/
@[blueprint "lem:neural-sparse-sparseField-continuous"
  (title := "The sparse reconstruction network is continuous")
  (latexEnv := "lemma")
  (statement := /-- For $\lambda \ge 0$ the vector field $F$ (\cref{ctds:eq:neural-sparse-flow}) is
    continuous. -/)
  (proof := /-- \cref{lem:neural-sparse-sparseField-apply} and
    \cref{lem:neural-sparse-activation-continuous}. -/)]
theorem continuous_sparseField (V : SparseVariant) (H : Matrix m ι ℝ) (b : m → ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) : Continuous (sparseField V H b lam) := by
  have hφ := V.continuous_activation hlam
  have hl : Continuous fun x : ι → ℝ => x + Hᵀ *ᵥ (b - H *ᵥ x) := by
    exact continuous_id.add (continuous_const.matrix_mulVec
      (continuous_const.sub (continuous_const.matrix_mulVec continuous_id)))
  refine continuous_pi fun i => ?_
  simp only [sparseField_apply]
  exact (continuous_apply i).neg.add (hφ.comp ((continuous_apply i).comp hl))

end Sparse

/-! ### Echo state networks -/

omit [DecidableEq ι] in
/-- With `Φ = tanh` and `b = 0`, the origin is a fixed point of the echo state network for zero
input.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 10.19 (i). -/
@[blueprint "ctds:rem:reservoir-design:necessity:fixed-point"
  (title := "The origin is a fixed point")
  (latexEnv := "lemma")
  (statement := /-- For $\Phi = \tanh$, $b = 0$ and the zero input sequence, the origin is a fixed
    point of the echo
    state network (\cref{ctds:eq:neural-reservoir}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~10.19 (i). -/)
  (proof := /-- $\tanh(0) = 0$. -/)]
theorem echoStateMap_tanh_zero [Fintype κ] (h : ℝ) (A : Matrix ι ι ℝ) (u : κ → ℝ) :
    echoStateMap h A (0 : Matrix ι κ ℝ) 0 (fun _ => Real.tanh) 0 u = 0 := by
  have h0 : elementwiseMap (fun _ => Real.tanh) (0 : ι → ℝ) = 0 := by
    funext i
    simp [elementwiseMap]
  simp [echoStateMap, h0]

/-- The linearization at the origin is `(1 - h)I + hA`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 10.19 (i). -/
@[blueprint "ctds:rem:reservoir-design:necessity:linearization"
  (title := "Linearization at the origin")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:rem:reservoir-design:necessity:fixed-point}, the
    linearization at the
    origin is $(1 - h) I_n + h A$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~10.19 (i). -/)
  (proof := /-- $\tanh'(0) = 1$. -/)]
theorem hasFDerivAt_echoStateMap_tanh_zero [Fintype κ] (h : ℝ) (A : Matrix ι ι ℝ)
    (u : κ → ℝ) :
    HasFDerivAt (fun x => echoStateMap h A (0 : Matrix ι κ ℝ) 0 (fun _ => Real.tanh) x u)
      (LinearMap.toContinuousLinearMap (toLin' ((1 - h) • 1 + h • A))) 0 := by
  have hfun : (fun x => echoStateMap h A (0 : Matrix ι κ ℝ) 0 (fun _ => Real.tanh) x u) =
      fun x => (1 - h) • x + h • elementwiseMap (fun _ => Real.tanh)
        (LinearMap.toContinuousLinearMap (toLin' A) x) := by
    funext x
    simp [echoStateMap]
  rw [hfun]
  have hA := (LinearMap.toContinuousLinearMap (toLin' A)).hasFDerivAt (x := (0 : ι → ℝ))
  have hG : HasFDerivAt (elementwiseMap (fun _ : ι => Real.tanh))
      (ContinuousLinearMap.id ℝ (ι → ℝ)) (LinearMap.toContinuousLinearMap (toLin' A) 0) := by
    rw [map_zero]
    exact hasFDerivAt_elementwiseMap_tanh_zero
  have := ((hasFDerivAt_id (0 : ι → ℝ)).const_smul (1 - h)).add ((hG.comp 0 hA).const_smul h)
  convert this using 1
  · ext x i
    simp
  · ext x i
    simp

section Reservoir

variable {E V : Type*} [PseudoMetricSpace E]

/-- **Time invariance**: the echo of the shifted input `k ↦ u(k + s)` is `k ↦ x_u(k + s)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.17 (iv). -/
@[blueprint "ctds:thm:contracting-reservoirs:shift"
  (title := "Echoes of shifted inputs")
  (statement := /-- For each $s \in \mathbb{Z}$, if $x_u$ is the echo of $u$, then $k \mapsto x_u(k
    + s)$ is the echo
    of $k \mapsto u(k + s)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.17 (iv). -/)
  (proof := /-- Substitute $k + s$ for $k$ in the iteration. -/)]
theorem isEcho_shift {T : E → V → E} {u : ℤ → V} {xu : ℤ → E}
    (hxu : IsEcho T u xu) (s : ℤ) :
    IsEcho T (fun k => u (k + s)) (fun k => xu (k + s)) := by
  refine ⟨fun k => ?_, ?_⟩
  · simpa [add_right_comm] using hxu.1 (k + s)
  · exact hxu.2.subset (by rintro _ ⟨k, rfl⟩; exact ⟨k + s, rfl⟩)

end Reservoir

end Neural
