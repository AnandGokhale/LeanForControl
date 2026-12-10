/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Analysis.DiniDeriv
public import ControlLib.Contraction.Norms.RegularPairing
public import ControlLib.LinearSystems.Stability.DefsStability
public import ControlLib.MatrixAlgebra.Metzler
public import ControlLib.MatrixAlgebra.Spectrum
public import ControlLib.Stability.Continuous.Defs
public import ControlLib.Stability.Discrete.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Order.SaddlePoint
public import Architect
import ControlLib.Analysis.ConvexAnalysis.Subdifferential
import ControlLib.Contraction.Systems.ContractionBound
import ControlLib.Contraction.Norms.CurveNormDerivative
import ControlLib.Contraction.Norms.LipschitzAlmostEverywhere
import ControlLib.Contraction.Norms.LogNorm
import ControlLib.Contraction.Norms.OneSidedLipschitz
import ControlLib.Contraction.Interconnection.Network
import ControlLib.Contraction.Properties.Equilibrium
import ControlLib.Contraction.Properties.Tracking
import ControlLib.LinearSystems.Stability.Continuous.Hurwitz
import ControlLib.LinearSystems.Stability.Continuous.HurwitzLogNorm
import ControlLib.LinearSystems.Stability.Discrete.Schur
import ControlLib.MatrixAlgebra.Exponential
import ControlLib.ODEs.ComparisonLemma

/-!
# Two-time-scale interconnections of contracting systems

A slow state `x ∈ X` and a fast state `z ∈ Z` (normed spaces) interact through
`F : X → Z → X` and `G : X → Z → Z`.

## Continuous time

The interconnection `ẋ = F(x, z)`, `ε ż = G(x, z)`, `ε > 0`, is a time-invariant
`ContinuousSystem (X × Z) Unit Y` whose field is `(x, z) ↦ (F(x, z), ε⁻¹ G(x, z))`; statements
about it take a system `s` and the hypothesis `∀ t p, s.F t p () = (F p.1 p.2, ε⁻¹ • G p.1 p.2)`.
The standing assumptions are hypotheses of the theorems that use them:

* the fast subsystem contracts, `osL(G(x, ·)) ≤ -c_g < 0` for every `x`;
* the interconnections are Lipschitz, `F(x, ·)` with constant `ℓ_fz` and `G(·, z)` with `ℓ_gx`;
* the slow manifold `zstar : X → Z`, `G(x, zstar x) = 0`, is `ℓ_zstar`-Lipschitz (it exists,
  is unique and is `ℓ_gx / c_g`-Lipschitz by `parametrized_infinitesimal_contraction`);
* the reduced vector field `f_r = fun x => F x (zstar x)` contracts, `osL(f_r) ≤ -c_fred < 0`,
  and is `ℓ_fred`-Lipschitz.

This file holds:

* `TwoTimescale.gainMatrix` — the `2 × 2` gain matrix
  `M_ε = !![-c_fred, ℓ_fz; ℓ_zstar ℓ_fred, ℓ_zstar ℓ_fz - c_g / ε]`, and
  `TwoTimescale.isMetzler_gainMatrix`;
* `TwoTimescale.equilibrium_iff` — if `x⋆` is a zero of the reduced field, `(x⋆, zstar x⋆)` is
  the only equilibrium of the interconnection;
* `TwoTimescale.diniDerivRight_norm_sub_xstar_le`, `TwoTimescale.diniDerivRight_norm_sub_zstar_le`
  — along every trajectory, the Dini derivatives of the slow error `‖x - x⋆‖` and of the fast
  error `‖z - zstar x‖` are bounded by the rows of `M_ε`;
* `TwoTimescale.ae_deriv_le_gainMatrix_mulVec` — hence `ė ≤ M_ε e` almost everywhere for the
  error vector `e = (‖x - x⋆‖, ‖z - zstar x‖)`, and `TwoTimescale.errors_le_exp_mulVec` —
  `e(t) ≤ e^{M_ε (t - t₀)} e(t₀)`;
* `TwoTimescale.isHurwitz_gainMatrix` — `M_ε` is Hurwitz for every time-scale ratio below an
  explicit threshold, and `TwoTimescale.tendsto_neg_spectralAbscissa_fast_limit` — its rate
  `-α(M_ε)` tends to `c_fred` as `ε → 0⁺`;
* `TwoTimescale.globallyExponentiallyStableWithRate` — `(x⋆, zstar x⋆)` is globally
  exponentially stable with every rate `c < -α(M_ε)`, and
  `TwoTimescale.isForwardComplete` — every solution exists for all forward time.

Comparison with the Network Contraction Theorem, which treats the interconnection as two
subsystems with fields `F` and `ε⁻¹ G`:

* `TwoTimescale.network_contraction` — if moreover `osL(F(·, z)) ≤ -c_f` for every `z` and
  `ℓ_fz ℓ_gx < c_f c_g`, the interconnection is strongly infinitesimally contracting, for every
  `ε > 0`, in a norm on `X × Z` that depends on `ε`;
* `TwoTimescale.oneSidedLipschitz_reducedField_le`, `TwoTimescale.lipschitzWith_reducedField` —
  under the same conditions the reduced field contracts with rate `c_f - ℓ_fz ℓ_gx / c_g` and is
  `(ℓ_fx + ℓ_fz ℓ_gx / c_g)`-Lipschitz;
* `TwoTimescale.existsUnique_reducedField_eq_zero`,
  `TwoTimescale.globallyExponentiallyStableWithRate_of_contracting` — if the interconnection
  contracts in some norm, the reduced field has exactly one zero `x⋆`, and `(x⋆, zstar x⋆)` is
  globally exponentially stable with the contraction rate;
* `TwoTimescale.globallyExponentiallyStable_of_reducedField_contracting` — if the reduced field
  contracts, `(x⋆, zstar x⋆)` is globally exponentially stable below an explicit time-scale
  ratio.

## Discrete time

The interconnection `x(k+1) = (1 - δ) x(k) + δ F(x(k), z(k))`,
`z(k+1) = G(x(k+1), ·)^[n] (z(k))`, with `n` fast iterations per slow step and relaxation
parameter `δ ∈ (0, 1]`, is a time-invariant `DiscreteSystem (X × Z) Unit Y`. The fast map
`G(x, ·)` is a `γ_g`-contraction, the reduced map `f_r` a `γ_f`-contraction, and `ℓ_res` bounds
the Lipschitz constant of `f_r - id`.

* `TwoTimescale.discreteGainMatrix` — the nonnegative gain matrix `M_{n,δ}`
  (`TwoTimescale.isNonnegative_discreteGainMatrix`);
* `TwoTimescale.isSchur_discreteGainMatrix_iff` — `M_{n,δ}` is Schur iff
  `δ γ_gⁿ / (1 - γ_gⁿ) ℓ_zstar ℓ_fz (1 - γ_f + ℓ_res) < 1 - γ_f`;
* `TwoTimescale.discrete_schur_condition_of_computable` — that condition follows from the same
  inequality with `ℓ_zstar` replaced by its bound `ℓ_gx / (1 - γ_g)`;
* `TwoTimescale.discrete_computable_condition_of_fast_iterations`,
  `TwoTimescale.discrete_computable_condition_of_relaxation` — the computable condition holds for
  `δ = 1` and every `n` above a logarithmic threshold, and for `n = 1` and every `δ` below an
  explicit threshold (stated multiplied out);
* `TwoTimescale.norm_sub_xstar_succ_le`, `TwoTimescale.norm_sub_zstar_succ_le` — along every
  trajectory, one step bounds the slow and fast errors by the rows of `M_{n,δ}`;
* `TwoTimescale.discrete_globallyExponentiallyStableWithFactor` — `(x⋆, zstar x⋆)` is globally
  exponentially stable with every factor `q > ρ(M_{n,δ})`;
* `TwoTimescale.isSchur_updateOrder_iff` — the Schur condition when the fast iterations use the
  previous slow state `x(k)` instead of `x(k+1)`.

## Applications

Three closed loops are two-time-scale interconnections, and the Two-Time-Scale Interconnection
Theorem gives their global exponential stability below an explicit time-scale ratio.

* Online feedback optimization (`TwoTimescale.OnlineFeedbackOptimization`): an LTI plant
  `ż = A z + B u + E w`, `μ(A) < 0`, driven by the negative gradient of the composite objective
  `u ↦ φ(u) + ψ(Z_u u + Z_w w)`, with `A Z_u = -B` and `A Z_w = -E`. The reduced field is that
  negative gradient (`reducedField_eq_neg_gradient`). It is strongly contracting
  (`oneSidedLipschitz_reducedField_le`), and its zero is the unique minimizer
  (`existsUnique_isMinOn`). The closed loop is globally exponentially stable
  (`globallyExponentiallyStable`, `globallyExponentiallyStableWithRate`). With Euclidean norms the
  constants are explicit (`lipschitzWith_interconnection`, `lipschitzWith_reducedField`; the plant
  condition is `logNorm_neg_of_inner_symmetricPart_neg` in `Contraction.Norms.LogNorm`).
  The term `Z_uᵀ ∇ψ(z)` is written `(toDual ℝ U).symm ((fderiv ℝ ψ z).comp Z_u)`, the vector of `U`
  that represents `v ↦ Dψ(z) (Z_u v)`.  Only the inner product of `U` enters: on `Z = ℝ^{n_z}`
  with any norm it is the transpose of `Z_u` times the vector of partial derivatives of `ψ`, and
  when `Z` is an inner product space it is `adjoint Z_u (∇ψ z)`.
* Low-gain integral control (`TwoTimescale.IntegralControl`): a contracting plant
  `ẋ = f_plant(x, κ(η))` with integral action `η̇ = -ε h(x, κ(η))` is globally exponentially
  stable for small `ε` (`globallyExponentiallyStable`), and the error vanishes at every
  equilibrium (`error_eq_zero`).
* Primal-dual dynamics (`TwoTimescale.PrimalDual`): `λ̇ = ∇_λ L(x, λ)`, `ε ẋ = -∇_x L(x, λ)` has
  a unique primal-dual equilibrium (`gradient_eq_zero_iff`). That equilibrium is globally
  exponentially stable for small `ε` (`globallyExponentiallyStable`), and for convex–concave `L`
  it is the unique saddle point (`isSaddlePointOn_iff`).
-/

@[expose] public section

open Set Matrix LinearSystems

open scoped NNReal LogNorm

namespace TwoTimescale

/-! ## Continuous time -/

/-- **The gain matrix of a two-time-scale interconnection**:
`M_ε = !![-c_fred, ℓ_fz; ℓ_zstar ℓ_fred, ℓ_zstar ℓ_fz - c_g / ε]`, built from the contraction rate
`c_fred` and Lipschitz constant `ℓ_fred` of the reduced vector field, the contraction rate `c_g` of
the fast subsystem, the interconnection gain `ℓ_fz`, the Lipschitz constant `ℓ_zstar` of the slow
manifold and the time-scale ratio `ε`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (7.9). -/
@[blueprint "ctds:eq:ct-gain-matrix"
  (title := "Gain matrix of a two-time-scale interconnection")
  (statement := /-- For real numbers $c_{\mathsf{F}_{\mathrm{red}}}$, $c_{\mathsf{G}}$,
    $\ell_{\mathsf{F},z}$, $\ell_{\mathsf{F}_{\mathrm{red}}}$, $\ell_{z^\star}$ and $\varepsilon$,
    the \emph{gain matrix}
    \[
      M_\varepsilon :=
      \begin{bmatrix}
        -c_{\mathsf{F}_{\mathrm{red}}} & \ell_{\mathsf{F},z} \\
        \ell_{z^\star} \ell_{\mathsf{F}_{\mathrm{red}}} &
          \ell_{z^\star} \ell_{\mathsf{F},z} - c_{\mathsf{G}} / \varepsilon
      \end{bmatrix} \in \mathbb{R}^{2 \times 2}.
    \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(7.9). -/)]
noncomputable def gainMatrix (c_fred c_g ℓ_fz ℓ_fred ℓ_zstar ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-c_fred, ℓ_fz; ℓ_zstar * ℓ_fred, ℓ_zstar * ℓ_fz - c_g / ε]

/-- **The gain matrix is Metzler** when its off-diagonal entries `ℓ_fz` and `ℓ_zstar ℓ_fred` are
nonnegative.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (7.9). -/
@[blueprint "ctds:eq:ct-gain-matrix:metzler"
  (title := "The two-time-scale gain matrix is Metzler")
  (latexEnv := "lemma")
  (statement := /-- If $\ell_{\mathsf{F},z} \ge 0$ and
    $\ell_{z^\star} \ell_{\mathsf{F}_{\mathrm{red}}} \ge 0$, the gain matrix $M_\varepsilon$
    (\cref{ctds:eq:ct-gain-matrix}) is Metzler (\cref{def:isMetzler}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(7.9). -/)
  (proof := /-- The off-diagonal entries are $\ell_{\mathsf{F},z}$ and
    $\ell_{z^\star} \ell_{\mathsf{F}_{\mathrm{red}}}$. -/)]
theorem isMetzler_gainMatrix {c_fred c_g ℓ_fz ℓ_fred ℓ_zstar ε : ℝ}
    (hℓ_fz : 0 ≤ ℓ_fz)
    (hℓ_zstar_fred : 0 ≤ ℓ_zstar * ℓ_fred) :
    IsMetzler (gainMatrix c_fred c_g ℓ_fz ℓ_fred ℓ_zstar ε) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simpa [gainMatrix]

section Equilibrium

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z] {F : X → Z → X} {G : X → Z → Z} {zstar : X → Z} {xstar : X}
  {c_g c_fred : ℝ≥0}

/-- **The unique equilibrium of a two-time-scale interconnection**: if the fast subsystem
contracts (`osL(G(x, ·)) ≤ -c_g`, `c_g > 0`), `zstar` is a slow manifold (`G(x, zstar x) = 0`),
the reduced vector field `x ↦ F(x, zstar x)` contracts (`osL ≤ -c_fred`, `c_fred > 0`) and `x⋆`
is its zero, then `F(x, z) = 0` and `G(x, z) = 0` exactly at `(x, z) = (x⋆, zstar x⋆)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 7.4.2. -/
@[blueprint "ctds:sec:two-timescale:equilibrium"
  (title := "Unique equilibrium of a two-time-scale interconnection")
  (statement := /-- Let $\mathsf{F} : X \times Z \to X$ and $\mathsf{G} : X \times Z \to Z$,
    $c_{\mathsf{G}} > 0$ and $c_{\mathsf{F}_{\mathrm{red}}} > 0$.  Assume that
    $\operatorname{osL}\bigl(\mathsf{G}(x, \cdot)\bigr) \le -c_{\mathsf{G}}$ for every $x \in X$
    (\cref{def:oneSidedLipschitz}), that $z^\star : X \to Z$ satisfies
    $\mathsf{G}(x, z^\star(x)) = 0$ for every $x$, that the reduced vector field
    $\mathsf{F}_{\mathrm{red}}(x) := \mathsf{F}(x, z^\star(x))$ satisfies
    $\operatorname{osL}(\mathsf{F}_{\mathrm{red}}) \le -c_{\mathsf{F}_{\mathrm{red}}}$, and that
    $\mathsf{F}_{\mathrm{red}}(x^\star) = 0$.  Then for all $x \in X$ and $z \in Z$,
    \[
      \mathsf{F}(x, z) = 0 \text{ and } \mathsf{G}(x, z) = 0
      \iff (x, z) = \bigl(x^\star, z^\star(x^\star)\bigr).
    \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~7.4.2. -/)
  (proof := /-- A map $H$ with $\operatorname{osL}(H) \le -c < 0$ is injective
    (\cref{ctds:eq:osLip:Lip-inv-prop:injective}), so it has at most one zero.
    ($\Leftarrow$) $\mathsf{G}(x^\star, z^\star(x^\star)) = 0$ by the definition of $z^\star$ and
    $\mathsf{F}(x^\star, z^\star(x^\star)) = \mathsf{F}_{\mathrm{red}}(x^\star) = 0$.
    ($\Rightarrow$) $\mathsf{G}(x, \cdot)$ has the two zeros $z$ and $z^\star(x)$, so
    $z = z^\star(x)$; then
    $\mathsf{F}_{\mathrm{red}}(x) = \mathsf{F}(x, z) = 0 = \mathsf{F}_{\mathrm{red}}(x^\star)$, so
    $x = x^\star$. -/)]
theorem equilibrium_iff
    (hG : ∀ x, osL (G x) ≤ ((-c_g : ℝ) : EReal))
    (hc_g : 0 < c_g)
    (hzstar : ∀ x, G x (zstar x) = 0)
    (hf_r : osL (fun x => F x (zstar x)) ≤ ((-c_fred : ℝ) : EReal))
    (hc_fred : 0 < c_fred)
    (hxstar : F xstar (zstar xstar) = 0)
    (x : X) (z : Z) :
    F x z = 0 ∧ G x z = 0 ↔ (x, z) = (xstar, zstar xstar) := by
  refine ⟨fun ⟨hF, hGz⟩ => ?_, fun h => ?_⟩
  · -- `z` and `zstar x` are zeros of `G x`, which is injective as `osL(G x) < 0`
    obtain rfl : z = zstar x := (RegularPairing.ofNorm Z).injOn_of_min_oneSidedLipschitz_neg
      (min_lt_of_left_lt ((hG x).trans_lt (by exact_mod_cast neg_lt_zero.2 hc_g))) trivial trivial
      (hGz.trans (hzstar x).symm)
    -- `x` and `x⋆` are zeros of the reduced field, which is injective as `osL < 0`
    obtain rfl : x = xstar := (RegularPairing.ofNorm X).injOn_of_min_oneSidedLipschitz_neg
      (min_lt_of_left_lt (hf_r.trans_lt (by exact_mod_cast neg_lt_zero.2 hc_fred))) trivial trivial
      (hF.trans hxstar.symm)
    rfl
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨hxstar, hzstar x⟩

end Equilibrium

/-- **A computable threshold on the time-scale ratio**: if `c_fred, c_g, ε > 0`,
`ℓ_fz, ℓ_fred ≥ 0`, `ℓ_zstar ≤ ℓ_gx / c_g` and `ε ℓ_gx ℓ_fz (ℓ_fred + c_fred) < c_fred c_g²`,
then the gain matrix `M_ε` is Hurwitz.  For `ℓ_gx ℓ_fz > 0` the last condition is
`ε < ε⋆ := c_fred c_g² / (ℓ_gx ℓ_fz (ℓ_fred + c_fred))`; for `ℓ_gx ℓ_fz = 0` it always holds.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 7.6 (ii). -/
@[blueprint "ctds:thm:ct-two-timescale:ii"
  (title := "Two-Time-Scale Interconnection Theorem: computable threshold")
  (statement := /-- Let $c_{\mathsf{F}_{\mathrm{red}}}, c_{\mathsf{G}}, \varepsilon > 0$,
    $\ell_{\mathsf{F},z}, \ell_{\mathsf{F}_{\mathrm{red}}} \ge 0$ and
    $\ell_{z^\star} \le \ell_{\mathsf{G},x} / c_{\mathsf{G}}$.  If
    \[
      \varepsilon\, \ell_{\mathsf{G},x}\, \ell_{\mathsf{F},z}
        \bigl(\ell_{\mathsf{F}_{\mathrm{red}}} + c_{\mathsf{F}_{\mathrm{red}}}\bigr)
        < c_{\mathsf{F}_{\mathrm{red}}}\, c_{\mathsf{G}}^2,
    \]
    then the gain matrix $M_\varepsilon$ (\cref{ctds:eq:ct-gain-matrix}) is Hurwitz
    (\cref{def:stability-isHurwitz}).  For $\ell_{\mathsf{G},x} \ell_{\mathsf{F},z} > 0$ the
    condition reads $\varepsilon < \varepsilon^\star := c_{\mathsf{F}_{\mathrm{red}}}
    c_{\mathsf{G}}^2 / \bigl(\ell_{\mathsf{G},x} \ell_{\mathsf{F},z}
    (\ell_{\mathsf{F}_{\mathrm{red}}} + c_{\mathsf{F}_{\mathrm{red}}})\bigr)$; for
    $\ell_{\mathsf{G},x} \ell_{\mathsf{F},z} = 0$ it holds for every $\varepsilon > 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~7.6~(ii). -/)
  (proof := /-- By \cref{ctds:ex:2x2-Hurwitz:i}, $M_\varepsilon$ is Hurwitz if and only if
    $\det(M_\varepsilon) > 0$ and $\operatorname{tr}(M_\varepsilon) < 0$.  Write
    $K := \ell_{\mathsf{F},z} (\ell_{\mathsf{F}_{\mathrm{red}}} + c_{\mathsf{F}_{\mathrm{red}}})
    \ge 0$.

    \emph{Determinant.}  $\det(M_\varepsilon) = c_{\mathsf{F}_{\mathrm{red}}} c_{\mathsf{G}} /
    \varepsilon - \ell_{z^\star} K$.  Since $K \ge 0$ and
    $\ell_{z^\star} \le \ell_{\mathsf{G},x} / c_{\mathsf{G}}$, and dividing the hypothesis by
    $\varepsilon c_{\mathsf{G}} > 0$,
    \[
      \ell_{z^\star} K \le \frac{\ell_{\mathsf{G},x}}{c_{\mathsf{G}}} K
        < \frac{c_{\mathsf{F}_{\mathrm{red}}}\, c_{\mathsf{G}}}{\varepsilon},
    \]
    so $\det(M_\varepsilon) > 0$.

    \emph{Trace.}  $\operatorname{tr}(M_\varepsilon) = -c_{\mathsf{F}_{\mathrm{red}}}
    + \ell_{z^\star} \ell_{\mathsf{F},z} - c_{\mathsf{G}} / \varepsilon$.  If
    $\ell_{z^\star} \ell_{\mathsf{F},z} \le 0$ it is negative.  Otherwise, as
    $\ell_{\mathsf{F}_{\mathrm{red}}} \ge 0$,
    $c_{\mathsf{F}_{\mathrm{red}}}\, \ell_{z^\star} \ell_{\mathsf{F},z} \le \ell_{z^\star} K
    < c_{\mathsf{F}_{\mathrm{red}}}\, c_{\mathsf{G}} / \varepsilon$ by the determinant step;
    dividing by $c_{\mathsf{F}_{\mathrm{red}}} > 0$ gives
    $\ell_{z^\star} \ell_{\mathsf{F},z} < c_{\mathsf{G}} / \varepsilon$, so the trace is
    negative. -/)]
theorem isHurwitz_gainMatrix {c_fred c_g ℓ_fz ℓ_gx ℓ_fred ℓ_zstar ε : ℝ}
    (hc_fred : 0 < c_fred)
    (hc_g : 0 < c_g)
    (hε : 0 < ε)
    (hℓ_fz : 0 ≤ ℓ_fz)
    (hℓ_fred : 0 ≤ ℓ_fred)
    (hℓ_zstar : ℓ_zstar ≤ ℓ_gx / c_g)
    (h : ε * ℓ_gx * ℓ_fz * (ℓ_fred + c_fred) < c_fred * c_g ^ 2) :
    IsHurwitz (gainMatrix c_fred c_g ℓ_fz ℓ_fred ℓ_zstar ε) := by
  rw [gainMatrix, isHurwitz_fin_two_iff, det_fin_two_of, trace_fin_two_of]
  -- `ℓ_zstar K < c_fred c_g / ε` with `K = ℓ_fz (ℓ_fred + c_fred) ≥ 0`
  have hdet : ℓ_zstar * (ℓ_fz * (ℓ_fred + c_fred)) < c_fred * (c_g / ε) :=
    calc ℓ_zstar * (ℓ_fz * (ℓ_fred + c_fred))
        ≤ ℓ_gx / c_g * (ℓ_fz * (ℓ_fred + c_fred)) :=
          mul_le_mul_of_nonneg_right hℓ_zstar (by positivity)
      _ = ε * ℓ_gx * ℓ_fz * (ℓ_fred + c_fred) / (ε * c_g) := by field_simp
      _ < c_fred * c_g ^ 2 / (ε * c_g) := div_lt_div_of_pos_right h (by positivity)
      _ = c_fred * (c_g / ε) := by field_simp
  refine ⟨by linear_combination hdet, ?_⟩
  rcases le_or_gt (ℓ_zstar * ℓ_fz) 0 with h0 | h0
  · linarith [div_pos hc_g hε]
  · -- `c_fred ℓ_zstar ℓ_fz ≤ ℓ_zstar K < c_fred c_g / ε`
    have : ℓ_zstar * ℓ_fz < c_g / ε := lt_of_mul_lt_mul_left (a := c_fred)
      (by nlinarith [mul_nonneg h0.le hℓ_fred]) hc_fred.le
    linarith

open Filter Topology in
/-- **The rate in the fast limit**: for the gain matrix `M_ε` of a two-time-scale
interconnection, the rate `-α(M_ε)` tends to `c_fred` as `ε → 0⁺`.  Only `c_g > 0` is needed.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E7.8. -/
@[blueprint "ctds:ex:fast-limit"
  (title := "Convergence rate in the fast limit")
  (statement := /-- Let $c_{\mathsf{G}} > 0$ and $c_{\mathsf{F}_{\mathrm{red}}}$,
    $\ell_{\mathsf{F},z}$, $\ell_{\mathsf{F}_{\mathrm{red}}}$, $\ell_{z^\star} \in \mathbb{R}$, and
    for $\varepsilon > 0$ let $M_\varepsilon$ be the gain matrix
    (\cref{ctds:eq:ct-gain-matrix}).  Then, with $\alpha$ the spectral abscissa
    (\cref{ctds:sec:spectral:spectral-abscissa}),
    \[
      -\alpha(M_\varepsilon) \to c_{\mathsf{F}_{\mathrm{red}}}
      \quad\text{as } \varepsilon \to 0^{+}.
    \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E7.8. -/)
  (proof := /-- Write $t_\varepsilon = \operatorname{tr}(M_\varepsilon)$ and
    $D_\varepsilon = \det(M_\varepsilon)$.  Then $\varepsilon t_\varepsilon = a\varepsilon
    - c_{\mathsf{G}}$ and $\varepsilon D_\varepsilon = c_{\mathsf{F}_{\mathrm{red}}} c_{\mathsf{G}}
    + b\varepsilon$, with $a = \ell_{z^\star}\ell_{\mathsf{F},z} - c_{\mathsf{F}_{\mathrm{red}}}$
    and $b = -\ell_{z^\star}\ell_{\mathsf{F},z}(\ell_{\mathsf{F}_{\mathrm{red}}}
    + c_{\mathsf{F}_{\mathrm{red}}})$, and $\varepsilon^{2}\Delta_\varepsilon =
    (\varepsilon t_\varepsilon)^{2} - 4\varepsilon(\varepsilon D_\varepsilon)$ for the
    discriminant $\Delta_\varepsilon = t_\varepsilon^{2} - 4 D_\varepsilon$.  These three
    expressions are polynomials in $\varepsilon$, with values $-c_{\mathsf{G}}$,
    $c_{\mathsf{F}_{\mathrm{red}}} c_{\mathsf{G}}$ and $c_{\mathsf{G}}^{2} > 0$ at
    $\varepsilon = 0$.  So for small $\varepsilon > 0$ the discriminant is positive, and
    $\varepsilon t_\varepsilon - \sqrt{\varepsilon^{2}\Delta_\varepsilon}$, which tends to
    $-2c_{\mathsf{G}}$, is negative.  With a nonnegative discriminant,
    $\alpha(M_\varepsilon) = \bigl(t_\varepsilon + \sqrt{\Delta_\varepsilon}\bigr)/2$
    (\cref{lem:spectralAbscissa-fin-two-of-discrim-nonneg}).  Hence, as
    $(t + \sqrt{\Delta})(t - \sqrt{\Delta}) = 4D$,
    \[
      \alpha(M_\varepsilon) = \frac{t_\varepsilon + \sqrt{\Delta_\varepsilon}}{2}
      = \frac{2\,\varepsilon D_\varepsilon}
        {\varepsilon t_\varepsilon - \sqrt{\varepsilon^{2}\Delta_\varepsilon}}
      \to \frac{2 c_{\mathsf{F}_{\mathrm{red}}} c_{\mathsf{G}}}{-2 c_{\mathsf{G}}}
      = -c_{\mathsf{F}_{\mathrm{red}}}
      \quad\text{as } \varepsilon \to 0^{+}.
    \] -/)]
theorem tendsto_neg_spectralAbscissa_fast_limit {c_fred c_g ℓ_fz ℓ_fred ℓ_zstar : ℝ}
    (hc_g : 0 < c_g) :
    Tendsto (fun ε : ℝ => -(gainMatrix c_fred c_g ℓ_fz ℓ_fred ℓ_zstar ε).spectralAbscissa)
      (𝓝[>] 0) (𝓝 c_fred) := by
  -- `ε t_ε = a ε - c_g`, `ε D_ε = c_fred c_g + b ε` and `ε² Δ_ε = q ε` are polynomials in `ε`
  set a := ℓ_zstar * ℓ_fz - c_fred
  set b := -(ℓ_zstar * ℓ_fz * (ℓ_fred + c_fred))
  set q := fun ε => (a * ε - c_g) ^ 2 - 4 * ε * (c_fred * c_g + b * ε)
  have hq : Tendsto q (𝓝[>] 0) (𝓝 (c_g ^ 2)) :=
    tendsto_nhdsWithin_of_tendsto_nhds <|
      (by fun_prop : Continuous q).tendsto' 0 _ (by simp [q])
  have hden : Tendsto (fun ε => a * ε - c_g - √(q ε)) (𝓝[>] 0) (𝓝 (-2 * c_g)) :=
    tendsto_nhdsWithin_of_tendsto_nhds <| (by fun_prop : Continuous fun ε =>
      a * ε - c_g - √(q ε)).tendsto' 0 _ (by simp [q, Real.sqrt_sq hc_g.le]; ring)
  -- `α(M_ε) = 2 ε D_ε / (ε t_ε - √(ε² Δ_ε)) → 2 c_fred c_g / (-2 c_g)`
  have hlim := (((tendsto_const_nhds (x := c_fred * c_g)).add
    ((tendsto_const_nhds (x := b)).mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))).const_mul
      2).div hden (by linarith) |>.neg
  rw [show -(2 * (c_fred * c_g + b * 0) / (-2 * c_g)) = c_fred by field_simp; ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hq.eventually (lt_mem_nhds (by positivity)),
    hden.eventually (gt_mem_nhds (show -2 * c_g < 0 by linarith))]
    with ε (hε : 0 < ε) hqε hdenε
  set M := gainMatrix c_fred c_g ℓ_fz ℓ_fred ℓ_zstar ε
  have ht : a * ε - c_g = ε * M.trace := by
    simp only [M, gainMatrix, trace_fin_two_of, a]; field_simp; ring
  have hD : c_fred * c_g + b * ε = ε * M.det := by
    simp only [M, gainMatrix, det_fin_two_of, b]; field_simp; ring
  have hqe : q ε = ε ^ 2 * (M.trace ^ 2 - 4 * M.det) := by
    simp only [q]; rw [ht, hD]; ring
  have hΔ : 0 ≤ M.trace ^ 2 - 4 * M.det := (pos_of_mul_pos_right (hqe ▸ hqε) (by positivity)).le
  have hs := Real.sq_sqrt hΔ
  rw [hqe, ht, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le] at hdenε
  dsimp only [Pi.div_apply, id]
  rw [hqe, ht, hD, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le,
    spectralAbscissa_fin_two_of_discrim_nonneg M hΔ, neg_inj, div_eq_iff hdenε.ne]
  linear_combination (ε / 2) * hs

section TwoTimescaleTheorem

variable {X Z Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {s : ContinuousSystem (X × Z) Unit Y} {F : X → Z → X} {G : X → Z → Z} {zstar : X → Z}
  {xstar : X} {c_g c_fred ℓ_fz ℓ_fred ℓ_zstar : ℝ≥0} {ε : ℝ} {x : ℝ → X} {z : ℝ → Z}
  {I : Set ℝ}

/-- Along a trajectory on an interval `I`, at almost every `t ∈ I` the time `t` is interior and
`ẋ = F(x, z)`, `ż = ε⁻¹ G(x, z)`. -/
private lemma ae_hasDerivAt
    (hs : ∀ t p, s.F t p () = (F p.1 p.2, ε⁻¹ • G p.1 p.2))
    (hI : I.OrdConnected)
    (hxz : s.IsTrajectoryOn (fun _ => ()) (fun t => (x t, z t)) I) :
    ∀ᵐ t, t ∈ I → t ∈ interior I ∧ HasDerivAt x (F (x t) (z t)) t ∧
      HasDerivAt z (ε⁻¹ • G (x t) (z t)) t := by
  filter_upwards [hxz.ae_hasDerivAt, hI.ae_mem_interior] with t hd hint htI
  have hint := hint htI
  have hd := hd hint
  simp only [ContinuousSystem.vectorField_apply, hs] at hd
  exact ⟨hint, by simpa [Function.comp_def] using hasFDerivAt_fst.comp_hasDerivAt t hd,
    by simpa [Function.comp_def] using hasFDerivAt_snd.comp_hasDerivAt t hd⟩

/-- With `F` and `G` continuous, a trajectory on an interval is locally Lipschitz there. -/
private lemma locallyLipschitzOn_trajectory
    (hs : ∀ t p, s.F t p () = (F p.1 p.2, ε⁻¹ • G p.1 p.2))
    (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G))
    (hI : I.OrdConnected)
    (hxz : s.IsTrajectoryOn (fun _ => ()) (fun t => (x t, z t)) I) :
    LocallyLipschitzOn I (fun t => (x t, z t)) := by
  have hc := hxz.continuousOn hI
  refine hxz.locallyLipschitzOn hI ?_
  simp only [ContinuousSystem.vectorField_apply, hs]
  exact (hF.comp_continuousOn hc).prodMk ((hG.comp_continuousOn hc).const_smul ε⁻¹)

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] in
/-- The error vector `(‖x - x⋆‖, ‖z - zstar x‖)` is a `(1 + ℓ_zstar)`-Lipschitz function of the
state. -/
private lemma lipschitzWith_errors (hℓ_zstar : LipschitzWith ℓ_zstar zstar) :
    LipschitzWith (1 + ℓ_zstar)
      (fun q : X × Z => ![‖q.1 - xstar‖, ‖q.2 - zstar q.1‖]) := by
  refine LipschitzWith.of_dist_le_mul fun q q' => (dist_pi_le_iff (by positivity)).2 fun i => ?_
  have h₁ : ‖q.1 - q'.1‖ ≤ dist q q' := by
    simpa [dist_eq_norm] using norm_fst_le (q - q')
  have h₂ : ‖q.2 - q'.2‖ ≤ dist q q' := by
    simpa [dist_eq_norm] using norm_snd_le (q - q')
  fin_cases i
  · simp only [Fin.zero_eta, cons_val_zero, Real.dist_eq]
    calc |‖q.1 - xstar‖ - ‖q'.1 - xstar‖| ≤ ‖q.1 - xstar - (q'.1 - xstar)‖ :=
          abs_norm_sub_norm_le _ _
      _ = ‖q.1 - q'.1‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ (1 + ℓ_zstar) * dist q q' :=
          h₁.trans (le_mul_of_one_le_left dist_nonneg (by simp))
  · simp only [Fin.mk_one, cons_val_one, cons_val_fin_one, Real.dist_eq]
    calc |‖q.2 - zstar q.1‖ - ‖q'.2 - zstar q'.1‖|
        ≤ ‖q.2 - zstar q.1 - (q'.2 - zstar q'.1)‖ := abs_norm_sub_norm_le _ _
      _ = ‖(q.2 - q'.2) - (zstar q.1 - zstar q'.1)‖ := by congr 1; abel
      _ ≤ ‖q.2 - q'.2‖ + ‖zstar q.1 - zstar q'.1‖ := norm_sub_le _ _
      _ ≤ dist q q' + ℓ_zstar * dist q q' :=
          add_le_add h₂ ((hℓ_zstar.norm_sub_le _ _).trans (by gcongr))
      _ = (1 + ℓ_zstar) * dist q q' := by ring

/-- With `F` and `G` continuous and `zstar` Lipschitz, the error vector
`(‖x - x⋆‖, ‖z - zstar x‖)` along a trajectory on an interval `I` is locally Lipschitz there. -/
private lemma locallyLipschitzOn_errors
    (hs : ∀ t p, s.F t p () = (F p.1 p.2, ε⁻¹ • G p.1 p.2))
    (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G))
    (hℓ_zstar : LipschitzWith ℓ_zstar zstar)
    (hI : I.OrdConnected)
    (hxz : s.IsTrajectoryOn (fun _ => ()) (fun t => (x t, z t)) I) :
    LocallyLipschitzOn I (fun τ => ![‖x τ - xstar‖, ‖z τ - zstar (x τ)‖]) := fun t ht => by
  obtain ⟨K, V, hV, hK⟩ := locallyLipschitzOn_trajectory hs hF hG hI hxz ht
  have hΦ := (lipschitzWith_errors (xstar := xstar) hℓ_zstar).comp_lipschitzOnWith hK
  exact ⟨_, V, hV, hΦ⟩

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] in
/-- From the state to the errors: at distance `d` from `(x⋆, zstar x⋆)` (max norm of `X × Z`),
`‖x - x⋆‖ ≤ d` and `‖z - zstar x‖ ≤ (1 + ℓ_zstar) d`, as
`‖z - zstar x‖ ≤ ‖z - zstar x⋆‖ + ℓ_zstar ‖x - x⋆‖`. -/
private lemma errors_le_norm_sub_equilibrium (hℓ_zstar : LipschitzWith ℓ_zstar zstar)
    (p : X × Z) :
    ‖p.1 - xstar‖ ≤ ‖p - (xstar, zstar xstar)‖ ∧
      ‖p.2 - zstar p.1‖ ≤ (1 + ℓ_zstar) * ‖p - (xstar, zstar xstar)‖ := by
  have hd₁ : ‖p.1 - xstar‖ ≤ ‖p - (xstar, zstar xstar)‖ := norm_fst_le (p - (xstar, zstar xstar))
  have hd₂ : ‖p.2 - zstar xstar‖ ≤ ‖p - (xstar, zstar xstar)‖ :=
    norm_snd_le (p - (xstar, zstar xstar))
  refine ⟨hd₁, ?_⟩
  calc ‖p.2 - zstar p.1‖ ≤ ‖p.2 - zstar xstar‖ + ‖zstar p.1 - zstar xstar‖ := by
        rw [norm_sub_rev (zstar p.1)]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖p - (xstar, zstar xstar)‖ + ℓ_zstar * ‖p - (xstar, zstar xstar)‖ :=
        add_le_add hd₂ ((hℓ_zstar.norm_sub_le _ _).trans (by gcongr))
    _ = (1 + ℓ_zstar) * ‖p - (xstar, zstar xstar)‖ := by ring

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] in
/-- From the errors back to the state: if `‖x - x⋆‖ ≤ B` and `‖z - zstar x‖ ≤ B`, then `(x, z)`
is within `(1 + ℓ_zstar) B` of `(x⋆, zstar x⋆)` (max norm of `X × Z`), as
`‖z - zstar x⋆‖ ≤ ‖z - zstar x‖ + ℓ_zstar ‖x - x⋆‖`. -/
private lemma norm_sub_equilibrium_le_of_errors_le (hℓ_zstar : LipschitzWith ℓ_zstar zstar)
    {p : X × Z} {B : ℝ}
    (hx : ‖p.1 - xstar‖ ≤ B)
    (hz : ‖p.2 - zstar p.1‖ ≤ B) :
    ‖p - (xstar, zstar xstar)‖ ≤ (1 + ℓ_zstar) * B := by
  refine norm_prod_le_iff.2 ⟨hx.trans (le_mul_of_one_le_left ((norm_nonneg _).trans hx)
    (by simp)), ?_⟩
  calc ‖(p - (xstar, zstar xstar)).2‖ ≤ ‖p.2 - zstar p.1‖ + ‖zstar p.1 - zstar xstar‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ B + ℓ_zstar * B := add_le_add hz ((hℓ_zstar.norm_sub_le _ _).trans (by gcongr))
    _ = (1 + ℓ_zstar) * B := by ring

/-- **Bound on the slow error**: along a trajectory `t ↦ (x(t), z(t))` of the two-time-scale
interconnection on an interval `I`, with every `F(x, ·)` `ℓ_fz`-Lipschitz, the
reduced field `x ↦ F(x, zstar x)` one-sided Lipschitz with `-c_fred`, and `x⋆` its zero, at
almost every `t ∈ I` with `x(t) ≠ x⋆`,
`D⁺‖x - x⋆‖(t) ≤ -c_fred ‖x(t) - x⋆‖ + ℓ_fz ‖z(t) - zstar(x(t))‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (7.12). -/
@[blueprint "ctds:eq:ct-ex-bound"
  (title := "Two-time-scale interconnection: bound on the slow error")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ and $Z$ be finite-dimensional real normed spaces,
    $\varepsilon \in \mathbb{R}$, $\mathsf{F} : X \times Z \to X$ and
    $\mathsf{G} : X \times Z \to Z$, and let $(x, z)$ be a trajectory
    (\cref{def:continuousSystem-isTrajectoryOn}) on an interval $I$ of the two-time-scale
    interconnection $\dot x = \mathsf{F}(x, z)$, $\dot z = \varepsilon^{-1} \mathsf{G}(x, z)$.
    Let $c_{\mathsf{F}_{\mathrm{red}}}, \ell_{\mathsf{F},z} \ge 0$, $z^\star : X \to Z$ and
    $x^\star \in X$, and assume that
    $\|\mathsf{F}(x, z) - \mathsf{F}(x, z')\| \le \ell_{\mathsf{F},z} \|z - z'\|$ for all
    $x \in X$ and $z, z' \in Z$, that the reduced vector field
    $\mathsf{F}_{\mathrm{red}}(x) := \mathsf{F}(x, z^\star(x))$ satisfies
    $\operatorname{osL}(\mathsf{F}_{\mathrm{red}}) \le -c_{\mathsf{F}_{\mathrm{red}}}$
    (\cref{def:oneSidedLipschitz}), and that $\mathsf{F}_{\mathrm{red}}(x^\star) = 0$.  Then the
    slow error $e_x(t) := \|x(t) - x^\star\|$ satisfies, at almost every $t \in I$ with
    $e_x(t) > 0$,
    \[
      D^{+} e_x(t) \le -c_{\mathsf{F}_{\mathrm{red}}}\, e_x(t)
        + \ell_{\mathsf{F},z}\, \bigl\|z(t) - z^\star(x(t))\bigr\|
    \]
    (\cref{def:diniDerivRight}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(7.12). -/)
  (proof := /-- Almost every $t \in I$ is an interior point of $I$ (the other points of $I$ are
    its least and greatest elements), at which $x$ is differentiable with
    $\dot x(t) = \mathsf{F}(x(t), z(t))$
    (\cref{lem:continuousSystem-isTrajectoryOn-ae-hasDerivAt}); no continuity is needed for this.
    Since $\mathsf{F}_{\mathrm{red}}(x^\star) = 0$,
    \[
      \dot x = \bigl(\mathsf{F}_{\mathrm{red}}(x) - \mathsf{F}_{\mathrm{red}}(x^\star)\bigr)
        + \bigl(\mathsf{F}(x, z) - \mathsf{F}(x, z^\star(x))\bigr).
    \]
    By the upper pairing along a curve (\cref{ctds:eq:upper-pairing-curve}), applied to
    $x - x^\star$, $e_x D^{+} e_x = \pair{\dot x}{x - x^\star}$ at such $t$, for the pairing
    $\pair{\cdot}{\cdot}$ of the norm of $X$.
    Subadditivity of the pairing (\cref{ctds:def:regular-pairing}), the one-sided Lipschitz bound
    (\cref{thm:regularPairing-pairing-le-of-oneSidedLipschitz-le}), the Cauchy--Schwarz
    inequality (\cref{lem:regularPairing-abs-le-norm-mul-norm}) and the Lipschitz bound on
    $\mathsf{F}(x, \cdot)$ give
    \[
      e_x D^{+} e_x
      \le \pair{\mathsf{F}_{\mathrm{red}}(x) - \mathsf{F}_{\mathrm{red}}(x^\star)}{x - x^\star}
        + \pair{\mathsf{F}(x, z) - \mathsf{F}(x, z^\star(x))}{x - x^\star}
      \le -c_{\mathsf{F}_{\mathrm{red}}}\, e_x^2
        + \ell_{\mathsf{F},z}\, \bigl\|z - z^\star(x)\bigr\|\, e_x .
    \]
    Divide by $e_x > 0$. -/)]
theorem diniDerivRight_norm_sub_xstar_le
    (hs : ∀ t p, s.F t p () = (F p.1 p.2, ε⁻¹ • G p.1 p.2))
    (hℓ_fz : ∀ x, LipschitzWith ℓ_fz (F x))
    (hf_r : osL (fun x => F x (zstar x)) ≤ ((-c_fred : ℝ) : EReal))
    (hxstar : F xstar (zstar xstar) = 0)
    (hI : I.OrdConnected)
    (hxz : s.IsTrajectoryOn (fun _ => ()) (fun t => (x t, z t)) I) :
    ∀ᵐ t, t ∈ I → 0 < ‖x t - xstar‖ →
      D⁺ (fun τ => ‖x τ - xstar‖) t ≤
        ((-c_fred * ‖x t - xstar‖ + ℓ_fz * ‖z t - zstar (x t)‖ : ℝ) : EReal) := by
  -- `ẋ = F(x, z)` at almost every `t ∈ I`; no continuity is needed for this
  filter_upwards [ae_hasDerivAt hs hI hxz] with t ht htI hpos
  refine RegularPairing.diniDerivRight_norm_le_of_pairing_le
    ((ht htI).2.1.sub_const xstar).hasDerivWithinAt hpos ?_
  -- `ẋ = (f_r(x) - f_r(x⋆)) + (F(x, z) - F(x, zstar x))`: subadditivity, the one-sided Lipschitz
  -- bound and Cauchy–Schwarz
  calc ⟦F (x t) (z t); x t - xstar⟧
      = ⟦(F (x t) (zstar (x t)) - F xstar (zstar xstar)) +
          (F (x t) (z t) - F (x t) (zstar (x t))); x t - xstar⟧ := by
        rw [hxstar, sub_zero, add_sub_cancel]
    _ ≤ ⟦F (x t) (zstar (x t)) - F xstar (zstar xstar); x t - xstar⟧ +
          ⟦F (x t) (z t) - F (x t) (zstar (x t)); x t - xstar⟧ :=
        (RegularPairing.ofNorm X).add_left_le _ _ _
    _ ≤ -c_fred * ‖x t - xstar‖ ^ 2 +
          ‖F (x t) (z t) - F (x t) (zstar (x t))‖ * ‖x t - xstar‖ :=
        add_le_add ((RegularPairing.ofNorm X).pairing_le_of_oneSidedLipschitz_le hf_r
          (mem_univ _) (mem_univ _)) ((RegularPairing.ofNorm X).le_norm_mul_norm _ _)
    _ ≤ -c_fred * ‖x t - xstar‖ ^ 2 + ℓ_fz * ‖z t - zstar (x t)‖ * ‖x t - xstar‖ := by
        gcongr
        exact (hℓ_fz _).norm_sub_le _ _
    _ = (-c_fred * ‖x t - xstar‖ + ℓ_fz * ‖z t - zstar (x t)‖) * ‖x t - xstar‖ := by ring

/-- **Bound on the fast error**: along a trajectory `t ↦ (x(t), z(t))` of the two-time-scale
interconnection on an interval `I`, with `ε > 0`, `F` and `G` continuous, every `G(x, ·)`
one-sided Lipschitz with `-c_g`, every `F(x, ·)` `ℓ_fz`-Lipschitz, `zstar` an `ℓ_zstar`-Lipschitz
slow manifold, the reduced field `ℓ_fred`-Lipschitz and `x⋆` its zero, at almost every `t ∈ I`
with `z(t) ≠ zstar(x(t))`,
`D⁺‖z - zstar(x)‖(t) ≤ ℓ_zstar ℓ_fred ‖x(t) - x⋆‖ + (ℓ_zstar ℓ_fz - c_g / ε) ‖z(t) - zstar(x(t))‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (7.13). -/
@[blueprint "ctds:eq:ct-ez-bound"
  (title := "Two-time-scale interconnection: bound on the fast error")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ and $Z$ be finite-dimensional real normed spaces,
    $\varepsilon > 0$, $\mathsf{F} : X \times Z \to X$ and $\mathsf{G} : X \times Z \to Z$
    continuous, and let $(x, z)$ be a trajectory (\cref{def:continuousSystem-isTrajectoryOn}) on
    an interval $I$ of the two-time-scale interconnection $\dot x = \mathsf{F}(x, z)$,
    $\dot z = \varepsilon^{-1} \mathsf{G}(x, z)$.  Let
    $c_{\mathsf{G}}, \ell_{\mathsf{F},z}, \ell_{\mathsf{F}_{\mathrm{red}}}, \ell_{z^\star} \ge 0$,
    and assume that $\operatorname{osL}\bigl(\mathsf{G}(x, \cdot)\bigr) \le -c_{\mathsf{G}}$
    (\cref{def:oneSidedLipschitz}) and
    $\|\mathsf{F}(x, z) - \mathsf{F}(x, z')\| \le \ell_{\mathsf{F},z} \|z - z'\|$ for all
    $x \in X$ and $z, z' \in Z$, that $z^\star : X \to Z$ is $\ell_{z^\star}$-Lipschitz with
    $\mathsf{G}(x, z^\star(x)) = 0$ for every $x$, that the reduced vector field
    $\mathsf{F}_{\mathrm{red}}(x) := \mathsf{F}(x, z^\star(x))$ is
    $\ell_{\mathsf{F}_{\mathrm{red}}}$-Lipschitz, and that
    $\mathsf{F}_{\mathrm{red}}(x^\star) = 0$.  Then the fast error
    $e_z(t) := \|z(t) - z^\star(x(t))\|$ satisfies, at almost every $t \in I$ with $e_z(t) > 0$,
    \[
      D^{+} e_z(t) \le \ell_{z^\star} \ell_{\mathsf{F}_{\mathrm{red}}}\, \|x(t) - x^\star\|
        + \Bigl(\ell_{z^\star} \ell_{\mathsf{F},z} - \frac{c_{\mathsf{G}}}{\varepsilon}\Bigr)
          e_z(t)
    \]
    (\cref{def:diniDerivRight}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(7.13). -/)
  (proof := /-- Almost every $t \in I$ is an interior point of $I$ at which $x$ and $z$ are
    differentiable with $\dot x = \mathsf{F}(x, z)$ and
    $\dot z = \varepsilon^{-1} \mathsf{G}(x, z)$
    (\cref{lem:continuousSystem-isTrajectoryOn-ae-hasDerivAt}).  The maps
    $t \mapsto \mathsf{F}(x(t), z(t))$ and $t \mapsto \varepsilon^{-1} \mathsf{G}(x(t), z(t))$
    are continuous, so $(x, z)$ is locally Lipschitz on $I$
    (\cref{lem:continuousSystem-isTrajectoryOn-locallyLipschitzOn}), and so is
    $t \mapsto z^\star(x(t))$, as $z^\star$ is Lipschitz.  By Rademacher's theorem
    (\cref{lem:locallyLipschitzOn-ae-differentiableWithinAt}) it is differentiable at almost
    every $t$, and there
    $\|\tfrac{d}{dt} z^\star(x)\| \le \ell_{z^\star} \|\dot x\|$: divide
    $\|z^\star(x(r)) - z^\star(x(t))\| \le \ell_{z^\star} \|x(r) - x(t)\|$ by $|r - t|$ and
    let $r \to t$.
    Since $\mathsf{G}(x, z^\star(x)) = 0$,
    \[
      \frac{d}{dt}\bigl(z - z^\star(x)\bigr)
      = \varepsilon^{-1} \bigl(\mathsf{G}(x, z) - \mathsf{G}(x, z^\star(x))\bigr)
        - \frac{d}{dt} z^\star(x).
    \]
    By the upper pairing along a curve (\cref{ctds:eq:upper-pairing-curve}),
    $e_z D^{+} e_z = \pair{\tfrac{d}{dt}(z - z^\star(x))}{z - z^\star(x)}$ at such $t$, for the
    pairing $\pair{\cdot}{\cdot}$ of the norm of $Z$.  Subadditivity and weak homogeneity of the
    pairing
    (\cref{ctds:def:regular-pairing}, with $\varepsilon^{-1} > 0$), the one-sided Lipschitz bound
    on $\mathsf{G}(x, \cdot)$ (\cref{thm:regularPairing-pairing-le-of-oneSidedLipschitz-le}) and
    the Cauchy--Schwarz inequality (\cref{lem:regularPairing-abs-le-norm-mul-norm}) give
    \[
      e_z D^{+} e_z \le -\frac{c_{\mathsf{G}}}{\varepsilon}\, e_z^2
        + \ell_{z^\star} \|\dot x\|\, e_z .
    \]
    Since $\mathsf{F}_{\mathrm{red}}(x^\star) = 0$, $\dot x = \bigl(\mathsf{F}_{\mathrm{red}}(x)
    - \mathsf{F}_{\mathrm{red}}(x^\star)\bigr) + \bigl(\mathsf{F}(x, z) - \mathsf{F}(x,
    z^\star(x))\bigr)$, so
    $\|\dot x\| \le \ell_{\mathsf{F}_{\mathrm{red}}} \|x - x^\star\| + \ell_{\mathsf{F},z} e_z$.
    Substitute and divide by $e_z > 0$. -/)]
theorem diniDerivRight_norm_sub_zstar_le
    (hs : ∀ t p, s.F t p () = (F p.1 p.2, ε⁻¹ • G p.1 p.2))
    (hε : 0 < ε)
    (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G))
    (hosL : ∀ x, osL (G x) ≤ ((-c_g : ℝ) : EReal))
    (hℓ_fz : ∀ x, LipschitzWith ℓ_fz (F x))
    (hzstar : ∀ x, G x (zstar x) = 0)
    (hℓ_zstar : LipschitzWith ℓ_zstar zstar)
    (hℓ_fred : LipschitzWith ℓ_fred (fun x => F x (zstar x)))
    (hxstar : F xstar (zstar xstar) = 0)
    (hI : I.OrdConnected)
    (hxz : s.IsTrajectoryOn (fun _ => ()) (fun t => (x t, z t)) I) :
    ∀ᵐ t, t ∈ I → 0 < ‖z t - zstar (x t)‖ →
      D⁺ (fun τ => ‖z τ - zstar (x τ)‖) t ≤
        ((ℓ_zstar * ℓ_fred * ‖x t - xstar‖ +
          (ℓ_zstar * ℓ_fz - c_g / ε) * ‖z t - zstar (x t)‖ : ℝ) : EReal) := by
  -- `x` is locally Lipschitz on `I`, so is `zstar ∘ x`, which is differentiable almost everywhere
  have hzs : LocallyLipschitzOn I (fun τ => zstar (x τ)) := fun t ht => by
    obtain ⟨K, V, hV, hK⟩ := locallyLipschitzOn_trajectory hs hF hG hI hxz ht
    exact ⟨ℓ_zstar * K, V, hV, by
      simpa [Function.comp_def] using
        (hℓ_zstar.comp LipschitzWith.prod_fst).comp_lipschitzOnWith hK⟩
  filter_upwards [ae_hasDerivAt hs hI hxz,
    hzs.ae_differentiableWithinAt_of_mem (ν := MeasureTheory.volume)] with t ht hzt htI hpos
  obtain ⟨hint, hx, hz⟩ := ht htI
  have hzd := ((hzt htI).differentiableAt (mem_interior_iff_mem_nhds.1 hint)).hasDerivAt
  set d := deriv (fun τ => zstar (x τ)) t
  -- the speed of `zstar ∘ x` is at most `ℓ_zstar ‖ẋ‖`, as `zstar` is `ℓ_zstar`-Lipschitz
  have hd : ‖d‖ ≤ ℓ_zstar * ‖F (x t) (z t)‖ := by
    refine le_of_tendsto_of_tendsto (hasDerivAt_iff_tendsto_slope.1 hzd).norm
      ((hasDerivAt_iff_tendsto_slope.1 hx).norm.const_mul (ℓ_zstar : ℝ))
      (Filter.Eventually.of_forall fun r => ?_)
    simp only [slope_def_module, norm_smul]
    rw [mul_left_comm]
    gcongr
    exact hℓ_zstar.norm_sub_le _ _
  -- `‖ẋ‖ ≤ ℓ_fred ‖x - x⋆‖ + ℓ_fz ‖z - zstar x‖`, as `f_r(x⋆) = 0`
  have hF' : ‖F (x t) (z t)‖ ≤ ℓ_fred * ‖x t - xstar‖ + ℓ_fz * ‖z t - zstar (x t)‖ :=
    calc ‖F (x t) (z t)‖
        = ‖(F (x t) (zstar (x t)) - F xstar (zstar xstar)) +
            (F (x t) (z t) - F (x t) (zstar (x t)))‖ := by
          rw [hxstar, sub_zero, add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans
          (add_le_add (hℓ_fred.norm_sub_le _ _) ((hℓ_fz _).norm_sub_le _ _))
  refine RegularPairing.diniDerivRight_norm_le_of_pairing_le (hz.sub hzd).hasDerivWithinAt hpos ?_
  -- `d/dt (z - zstar x) = ε⁻¹ (G(x, z) - G(x, zstar x)) - d`: subadditivity, homogeneity, the
  -- one-sided Lipschitz bound and Cauchy–Schwarz
  set w := z t - zstar (x t)
  calc ⟦ε⁻¹ • G (x t) (z t) - d; w⟧
      = ⟦ε⁻¹ • (G (x t) (z t) - G (x t) (zstar (x t))) + -d; w⟧ := by
        rw [hzstar, sub_zero, sub_eq_add_neg]
    _ ≤ ⟦ε⁻¹ • (G (x t) (z t) - G (x t) (zstar (x t))); w⟧ + ⟦-d; w⟧ :=
        (RegularPairing.ofNorm Z).add_left_le _ _ _
    _ = ε⁻¹ * ⟦G (x t) (z t) - G (x t) (zstar (x t)); w⟧ + ⟦-d; w⟧ := by
        rw [(RegularPairing.ofNorm Z).smul_left _ (inv_nonneg.2 hε.le)]
    _ ≤ ε⁻¹ * (-c_g * ‖w‖ ^ 2) + ‖d‖ * ‖w‖ := by
        gcongr
        · exact (RegularPairing.ofNorm Z).pairing_le_of_oneSidedLipschitz_le (hosL (x t))
            (mem_univ _) (mem_univ _)
        · simpa using (RegularPairing.ofNorm Z).le_norm_mul_norm (-d) w
    _ ≤ ε⁻¹ * (-c_g * ‖w‖ ^ 2) +
          ℓ_zstar * (ℓ_fred * ‖x t - xstar‖ + ℓ_fz * ‖w‖) * ‖w‖ := by
        gcongr
        exact hd.trans (by gcongr)
    _ = (ℓ_zstar * ℓ_fred * ‖x t - xstar‖ + (ℓ_zstar * ℓ_fz - c_g / ε) * ‖w‖) * ‖w‖ := by
        ring

/-- **The gain matrix inequality**: under the hypotheses of the two error bounds, the error
vector `e = (‖x - x⋆‖, ‖z - zstar(x)‖)` satisfies `ė ≤ M_ε e` componentwise at almost every
`t ∈ I`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (7.14). -/
@[blueprint "ctds:eq:ct-matrix-bound"
  (title := "Two-time-scale interconnection: the gain matrix inequality")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of \cref{ctds:eq:ct-ex-bound} and
    \cref{ctds:eq:ct-ez-bound}, with $c_{\mathsf{F}_{\mathrm{red}}} \ge 0$, the error vector
    $e(t) := \bigl(\|x(t) - x^\star\|, \|z(t) - z^\star(x(t))\|\bigr) \in \mathbb{R}^2$
    satisfies
    \[
      \dot e(t) \le M_\varepsilon\, e(t)
    \]
    componentwise at almost every $t \in I$, with the gain matrix $M_\varepsilon$
    (\cref{ctds:eq:ct-gain-matrix}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(7.14). -/)
  (proof := /-- Write $e = (e_x, e_z)$.  Both components are locally Lipschitz on $I$: $x$ and
    $z$ are (\cref{lem:continuousSystem-isTrajectoryOn-locallyLipschitzOn}), $z^\star$ is
    Lipschitz, and the norm is $1$-Lipschitz.  So at almost every $t$ in the interior of $I$ both
    are differentiable, where the Dini derivatives are the derivatives
    (\cref{lem:diniDerivRight-of-hasDerivWithinAt}), and the bounds of
    \cref{ctds:eq:ct-ex-bound} and \cref{ctds:eq:ct-ez-bound} hold.  Fix such a $t$.  If
    $e_x(t) > 0$, the first row is \cref{ctds:eq:ct-ex-bound}.  If $e_x(t) = 0$, the nonnegative
    $e_x$ has a minimum at the interior point $t$, so
    $\dot e_x(t) = 0 \le \ell_{\mathsf{F},z} e_z(t)$, which is the first row at $t$.  The second
    row is \cref{ctds:eq:ct-ez-bound} if $e_z(t) > 0$, and
    $\dot e_z(t) = 0 \le \ell_{z^\star} \ell_{\mathsf{F}_{\mathrm{red}}} e_x(t)$ if
    $e_z(t) = 0$. -/)]
theorem ae_deriv_le_gainMatrix_mulVec
    (hs : ∀ t p, s.F t p () = (F p.1 p.2, ε⁻¹ • G p.1 p.2))
    (hε : 0 < ε)
    (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G))
    (hosL : ∀ x, osL (G x) ≤ ((-c_g : ℝ) : EReal))
    (hℓ_fz : ∀ x, LipschitzWith ℓ_fz (F x))
    (hzstar : ∀ x, G x (zstar x) = 0)
    (hℓ_zstar : LipschitzWith ℓ_zstar zstar)
    (hf_r : osL (fun x => F x (zstar x)) ≤ ((-c_fred : ℝ) : EReal))
    (hℓ_fred : LipschitzWith ℓ_fred (fun x => F x (zstar x)))
    (hxstar : F xstar (zstar xstar) = 0)
    (hI : I.OrdConnected)
    (hxz : s.IsTrajectoryOn (fun _ => ()) (fun t => (x t, z t)) I) :
    ∀ᵐ t, t ∈ I →
      deriv (fun τ => ![‖x τ - xstar‖, ‖z τ - zstar (x τ)‖]) t ≤
        gainMatrix c_fred c_g ℓ_fz ℓ_fred ℓ_zstar ε *ᵥ ![‖x t - xstar‖, ‖z t - zstar (x t)‖] := by
  -- the error vector is locally Lipschitz on `I`, so differentiable at almost every `t ∈ I`
  filter_upwards [ae_hasDerivAt hs hI hxz,
    (locallyLipschitzOn_errors (xstar := xstar) hs hF hG hℓ_zstar hI
      hxz).ae_differentiableWithinAt_of_mem (ν := MeasureTheory.volume),
    diniDerivRight_norm_sub_xstar_le hs hℓ_fz hf_r hxstar hI hxz,
    diniDerivRight_norm_sub_zstar_le hs hε hF hG hosL hℓ_fz hzstar hℓ_zstar hℓ_fred hxstar hI hxz]
    with t ht hdt hx hz htI
  have hde := ((hdt htI).differentiableAt (mem_interior_iff_mem_nhds.1 (ht htI).1)).hasDerivAt
  have hdx : HasDerivAt (fun τ => ‖x τ - xstar‖)
      (deriv (fun τ => ![‖x τ - xstar‖, ‖z τ - zstar (x τ)‖]) t 0) t := by
    simpa using hasDerivAt_pi.1 hde 0
  have hdz : HasDerivAt (fun τ => ‖z τ - zstar (x τ)‖)
      (deriv (fun τ => ![‖x τ - xstar‖, ‖z τ - zstar (x τ)‖]) t 1) t := by
    simpa using hasDerivAt_pi.1 hde 1
  intro i
  fin_cases i
  · -- first row: the bound on the slow error where `e_x > 0`
    simp only [gainMatrix, Fin.zero_eta, mulVec, dotProduct, Fin.sum_univ_two, of_apply,
      cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    rcases (norm_nonneg (x t - xstar)).eq_or_lt with h | h
    · -- at a zero of `‖x - x⋆‖`, a minimum, the derivative vanishes
      rw [(IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun τ => by
        rw [← h]; exact norm_nonneg _) hdx), ← h]
      simp only [mul_zero, zero_add]
      positivity
    · exact EReal.coe_le_coe_iff.1
        ((diniDerivRight_of_hasDerivWithinAt hdx.hasDerivWithinAt).symm.trans_le (hx htI h))
  · -- second row: the bound on the fast error where `e_z > 0`
    simp only [gainMatrix, Fin.mk_one, mulVec, dotProduct, Fin.sum_univ_two, of_apply,
      cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    rcases (norm_nonneg (z t - zstar (x t))).eq_or_lt with h | h
    · -- at a zero of `‖z - zstar x‖`, a minimum, the derivative vanishes
      rw [(IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun τ => by
        rw [← h]; exact norm_nonneg _) hdz), ← h]
      simp only [mul_zero, add_zero]
      positivity
    · exact EReal.coe_le_coe_iff.1
        ((diniDerivRight_of_hasDerivWithinAt hdz.hasDerivWithinAt).symm.trans_le (hz htI h))

/-- **Comparison of the errors with the gain matrix**: under the hypotheses of the two error
bounds, along a trajectory on `[t₀, t₁]` the error vector `e = (‖x - x⋆‖, ‖z - zstar(x)‖)`
satisfies `e(t) ≤ e^{M_ε (t - t₀)} e(t₀)` componentwise for every `t ∈ [t₀, t₁]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 7.6 (i). -/
@[blueprint "ctds:thm:ct-two-timescale:i:comparison"
  (title := "Two-time-scale interconnection: comparison of the errors")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of \cref{ctds:eq:ct-matrix-bound}, let $(x, z)$ be a
    trajectory on a segment $[t_0, t_1]$.  Then the error vector
    $e(t) = \bigl(\|x(t) - x^\star\|, \|z(t) - z^\star(x(t))\|\bigr)$ satisfies
    \[
      e(t) \le e^{M_\varepsilon (t - t_0)}\, e(t_0), \qquad t \in [t_0, t_1],
    \]
    componentwise, with the gain matrix $M_\varepsilon$ (\cref{ctds:eq:ct-gain-matrix}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~7.6~(i). -/)
  (proof := /-- The matrix $M_\varepsilon$ is Metzler (\cref{ctds:eq:ct-gain-matrix:metzler}),
    as its off-diagonal entries $\ell_{\mathsf{F},z}$ and
    $\ell_{z^\star} \ell_{\mathsf{F}_{\mathrm{red}}}$ are nonnegative.  The error vector $e$ is
    locally Lipschitz on $[t_0, t_1]$ ($x$, $z$ by
    \cref{lem:continuousSystem-isTrajectoryOn-locallyLipschitzOn}, $z^\star$ Lipschitz) and
    satisfies $\dot e \le M_\varepsilon e + 0$ at almost every $t$
    (\cref{ctds:eq:ct-matrix-bound}).  The comparison lemma for cooperative systems
    (\cref{ctds:ex:comparison-lemma-linear:iii}) on $[t_0, t_1)$ with zero forcing gives
    $e(t) \le e^{M_\varepsilon (t - t_0)} e(t_0)$ for $t \in [t_0, t_1)$; at $t = t_1$ the
    inequality follows by continuity of both sides. -/)]
theorem errors_le_exp_mulVec
    (hs : ∀ t p, s.F t p () = (F p.1 p.2, ε⁻¹ • G p.1 p.2))
    (hε : 0 < ε)
    (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G))
    (hosL : ∀ x, osL (G x) ≤ ((-c_g : ℝ) : EReal))
    (hℓ_fz : ∀ x, LipschitzWith ℓ_fz (F x))
    (hzstar : ∀ x, G x (zstar x) = 0)
    (hℓ_zstar : LipschitzWith ℓ_zstar zstar)
    (hf_r : osL (fun x => F x (zstar x)) ≤ ((-c_fred : ℝ) : EReal))
    (hℓ_fred : LipschitzWith ℓ_fred (fun x => F x (zstar x)))
    (hxstar : F xstar (zstar xstar) = 0)
    {t₀ t₁ : ℝ}
    (hxz : s.IsTrajectoryOn (fun _ => ()) (fun t => (x t, z t)) (Icc t₀ t₁)) :
    ∀ t ∈ Icc t₀ t₁, ![‖x t - xstar‖, ‖z t - zstar (x t)‖] ≤
      NormedSpace.exp ((t - t₀) • gainMatrix c_fred c_g ℓ_fz ℓ_fred ℓ_zstar ε) *ᵥ
        ![‖x t₀ - xstar‖, ‖z t₀ - zstar (x t₀)‖] := by
  set M := gainMatrix c_fred c_g ℓ_fz ℓ_fred ℓ_zstar ε
  set e : ℝ → Fin 2 → ℝ := fun τ => ![‖x τ - xstar‖, ‖z τ - zstar (x τ)‖]
  -- the error vector is locally Lipschitz on `[t₀, t₁]`
  have he : LocallyLipschitzOn (Icc t₀ t₁) e :=
    locallyLipschitzOn_errors hs hF hG hℓ_zstar ordConnected_Icc hxz
  -- the comparison lemma for the Metzler matrix `M_ε` with zero forcing, on `[t₀, t₁)`
  have hlt : ∀ t ∈ Ico t₀ t₁, e t ≤ NormedSpace.exp ((t - t₀) • M) *ᵥ e t₀ := fun t ht => by
    simpa using cooperative_comparison (u := 0)
      (isMetzler_gainMatrix ℓ_fz.2 (mul_nonneg ℓ_zstar.2 ℓ_fred.2))
      (he.mono Ico_subset_Icc_self) continuousOn_const
      ((ae_deriv_le_gainMatrix_mulVec hs hε hF hG hosL hℓ_fz hzstar hℓ_zstar hf_r hℓ_fred hxstar
        ordConnected_Icc hxz).mono fun τ hτ hτI => by
          simpa using hτ (Ico_subset_Icc_self hτI)) t ht
  intro t ht
  rcases ht.2.lt_or_eq with h | rfl
  · exact hlt t ⟨ht.1, h⟩
  rcases ht.1.lt_or_eq with h | h
  · -- at `t₁`, by continuity of both sides
    have hc : Continuous fun τ : ℝ => NormedSpace.exp ((τ - t₀) • M) *ᵥ e t₀ := by
      open scoped Matrix.Norms.Operator in
      exact (NormedSpace.exp_continuous.comp
        ((continuous_id.sub continuous_const).smul continuous_const)).matrix_mulVec
        continuous_const
    rw [← closure_Ico h.ne] at ht
    exact le_on_closure hlt (he.continuousOn.mono (closure_Ico h.ne).subset) hc.continuousOn ht
  · subst h
    simp

/-- **The Two-Time-Scale Interconnection Theorem, exponential stability**: if `ε > 0`, `F` and
`G` are continuous, every `G(x, ·)` is one-sided Lipschitz with `-c_g`, every `F(x, ·)` is
`ℓ_fz`-Lipschitz, `zstar` is an `ℓ_zstar`-Lipschitz slow manifold, the reduced field
`x ↦ F(x, zstar x)` is one-sided Lipschitz with `-c_fred` and `ℓ_fred`-Lipschitz, and `x⋆` is
its zero, then `(x⋆, zstar x⋆)` is globally exponentially stable with every rate `c < -α(M_ε)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 7.6 (i). -/
@[blueprint "ctds:thm:ct-two-timescale:i"
  (title := "Two-Time-Scale Interconnection Theorem: exponential stability")
  (statement := /-- Let $X$ and $Z$ be finite-dimensional real normed spaces,
    $\varepsilon > 0$, $\mathsf{F} : X \times Z \to X$ and $\mathsf{G} : X \times Z \to Z$
    continuous, and consider the two-time-scale interconnection
    $\dot x = \mathsf{F}(x, z)$, $\varepsilon \dot z = \mathsf{G}(x, z)$ on $X \times Z$.  Let
    $c_{\mathsf{G}}, c_{\mathsf{F}_{\mathrm{red}}}, \ell_{\mathsf{F},z},
    \ell_{\mathsf{F}_{\mathrm{red}}}, \ell_{z^\star} \ge 0$ and assume
    \begin{enumerate}
    \item[(B1)] $\operatorname{osL}\bigl(\mathsf{G}(x, \cdot)\bigr) \le -c_{\mathsf{G}}$
      (\cref{def:oneSidedLipschitz}) for every $x \in X$;
    \item[(B2)] $\|\mathsf{F}(x, z) - \mathsf{F}(x, z')\| \le \ell_{\mathsf{F},z} \|z - z'\|$ for
      all $x \in X$ and $z, z' \in Z$;
    \item[(B3)] the reduced vector field
      $\mathsf{F}_{\mathrm{red}}(x) := \mathsf{F}(x, z^\star(x))$ satisfies
      $\operatorname{osL}(\mathsf{F}_{\mathrm{red}}) \le -c_{\mathsf{F}_{\mathrm{red}}}$ and is
      $\ell_{\mathsf{F}_{\mathrm{red}}}$-Lipschitz,
    \end{enumerate}
    where the slow manifold map $z^\star : X \to Z$ is $\ell_{z^\star}$-Lipschitz with
    $\mathsf{G}(x, z^\star(x)) = 0$ for every $x$, and let
    $\mathsf{F}_{\mathrm{red}}(x^\star) = 0$.  Then, for every
    $c < -\alpha(M_\varepsilon)$, with the gain matrix $M_\varepsilon$
    (\cref{ctds:eq:ct-gain-matrix}) and its spectral abscissa
    (\cref{ctds:sec:spectral:spectral-abscissa}), the equilibrium $(x^\star, z^\star(x^\star))$
    is globally exponentially stable with rate $c$
    (\cref{def:continuousSystem-globallyExponentiallyStableWithRate}).  In particular, if
    $M_\varepsilon$ is Hurwitz, it is globally exponentially stable with any rate smaller than
    $|\alpha(M_\varepsilon)|$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~7.6~(i). -/)
  (proof := /-- Write $p^\star = (x^\star, z^\star(x^\star))$.  Since
    $\alpha(M_\varepsilon) < -c$, the matrix $M_\varepsilon$ is Hurwitz with decay rate $c$
    (\cref{thm:isHurwitzWithRate-iff-spectralAbscissa-lt}), so there is $k > 0$ with
    $\|e^{M_\varepsilon s}\|_2 \le k e^{-cs}$ for $s \ge 0$
    (\cref{thm:isHurwitzWithRate-exists-norm-toEuclideanCLM-exp-le}).

    Let $t_0 \ge 0$ and let $(x, z)$ be a trajectory on $[t_0, t_1]$, with error vector
    $e = (e_x, e_z)$, $e_x = \|x - x^\star\|$, $e_z = \|z - z^\star(x)\|$.  By
    \cref{ctds:thm:ct-two-timescale:i:comparison},
    $0 \le e(t) \le e^{M_\varepsilon (t - t_0)} e(t_0)$ componentwise, so each component of
    $e(t)$ is at most
    \[
      \bigl\|e^{M_\varepsilon (t - t_0)} e(t_0)\bigr\|_2
      \le k\, e^{-c (t - t_0)} \bigl(e_x(t_0) + e_z(t_0)\bigr).
    \]
    Now $\|x(t) - x^\star\| = e_x(t)$ and, since $z^\star$ is $\ell_{z^\star}$-Lipschitz,
    $\|z(t) - z^\star(x^\star)\| \le e_z(t) + \ell_{z^\star} e_x(t)$ and
    $e_z(t_0) \le \|z(t_0) - z^\star(x^\star)\| + \ell_{z^\star} e_x(t_0)$.  With the max norm of
    $X \times Z$ this gives
    \[
      \|(x(t), z(t)) - p^\star\|
      \le k (1 + \ell_{z^\star})(2 + \ell_{z^\star})\, e^{-c (t - t_0)}\,
        \|(x(t_0), z(t_0)) - p^\star\|,
    \]
    with a constant independent of $t_0$ and of the trajectory.

    The last sentence: if $M_\varepsilon$ is Hurwitz, then $\alpha(M_\varepsilon) < 0$
    (\cref{ctds:sec:spectral:isHurwitz-iff}) and $|\alpha(M_\varepsilon)|
    = -\alpha(M_\varepsilon)$. -/)]
theorem globallyExponentiallyStableWithRate
    (hs : ∀ t p, s.F t p () = (F p.1 p.2, ε⁻¹ • G p.1 p.2))
    (hε : 0 < ε)
    (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G))
    (hosL : ∀ x, osL (G x) ≤ ((-c_g : ℝ) : EReal))
    (hℓ_fz : ∀ x, LipschitzWith ℓ_fz (F x))
    (hzstar : ∀ x, G x (zstar x) = 0)
    (hℓ_zstar : LipschitzWith ℓ_zstar zstar)
    (hf_r : osL (fun x => F x (zstar x)) ≤ ((-c_fred : ℝ) : EReal))
    (hℓ_fred : LipschitzWith ℓ_fred (fun x => F x (zstar x)))
    (hxstar : F xstar (zstar xstar) = 0)
    {c : ℝ}
    (hc : c < -(gainMatrix c_fred c_g ℓ_fz ℓ_fred ℓ_zstar ε).spectralAbscissa) :
    s.GloballyExponentiallyStableWithRate (xstar, zstar xstar) c := by
  set M := gainMatrix c_fred c_g ℓ_fz ℓ_fred ℓ_zstar ε
  -- `‖e^{M s}‖₂ ≤ k e^{-c s}` for `s ≥ 0`, as `α(M) < -c`
  obtain ⟨k, hk, hbd⟩ := ((isHurwitzWithRate_iff_spectralAbscissa_lt c M).2
    (by linarith)).exists_norm_toEuclideanCLM_exp_le
  refine ⟨k * (1 + ℓ_zstar) * (2 + ℓ_zstar), by positivity, fun t₀ _ t₁ p hp _ t ht => ?_⟩
  set d := ‖p t₀ - (xstar, zstar xstar)‖
  set e₀ : Fin 2 → ℝ := ![‖(p t₀).1 - xstar‖, ‖(p t₀).2 - zstar (p t₀).1‖]
  -- the comparison of the errors, `e(t) ≤ e^{M (t - t₀)} e(t₀)`
  have hcmp := errors_le_exp_mulVec (x := fun t => (p t).1) (z := fun t => (p t).2) hs hε hF hG
    hosL hℓ_fz hzstar hℓ_zstar hf_r hℓ_fred hxstar hp t ht
  -- the errors at `t₀`, from the state: `‖e(t₀)‖₂ ≤ e_x(t₀) + e_z(t₀) ≤ (2 + ℓ_zstar) d`
  obtain ⟨hx₀, hz₀⟩ := errors_le_norm_sub_equilibrium hℓ_zstar (p t₀)
  have he₀ : ‖WithLp.toLp 2 e₀‖ ≤ (2 + ℓ_zstar) * d :=
    calc ‖WithLp.toLp 2 e₀‖ ≤ ‖(p t₀).1 - xstar‖ + ‖(p t₀).2 - zstar (p t₀).1‖ := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left (by positivity)]
          simp only [e₀, cons_val_zero, cons_val_one, cons_val_fin_one, Real.norm_eq_abs, sq_abs]
          nlinarith [norm_nonneg ((p t₀).1 - xstar), norm_nonneg ((p t₀).2 - zstar (p t₀).1)]
      _ ≤ d + (1 + ℓ_zstar) * d := add_le_add hx₀ hz₀
      _ = (2 + ℓ_zstar) * d := by ring
  -- each component of `e^{M (t - t₀)} e(t₀)` is at most `‖e^{M (t - t₀)}‖₂ ‖e(t₀)‖₂ ≤ B`
  set B := k * Real.exp (-c * (t - t₀)) * ((2 + ℓ_zstar) * d)
  have hB (i : Fin 2) : (NormedSpace.exp ((t - t₀) • M) *ᵥ e₀) i ≤ B :=
    calc (NormedSpace.exp ((t - t₀) • M) *ᵥ e₀) i
        ≤ ‖WithLp.toLp 2 (NormedSpace.exp ((t - t₀) • M) *ᵥ e₀)‖ :=
          (le_abs_self _).trans (by
            simpa using PiLp.norm_apply_le (WithLp.toLp 2 (NormedSpace.exp ((t - t₀) • M) *ᵥ
              e₀)) i)
      _ = ‖toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (NormedSpace.exp ((t - t₀) • M))
            (WithLp.toLp 2 e₀)‖ := by rw [toEuclideanCLM_toLp]
      _ ≤ ‖toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (NormedSpace.exp ((t - t₀) • M))‖ *
            ‖WithLp.toLp 2 e₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ B := mul_le_mul (hbd _ (sub_nonneg.2 ht.1)) he₀ (norm_nonneg _) (by positivity)
  -- back to the state
  calc ‖p t - (xstar, zstar xstar)‖
      ≤ (1 + ℓ_zstar) * B := norm_sub_equilibrium_le_of_errors_le hℓ_zstar
        ((hcmp 0).trans (hB 0)) ((hcmp 1).trans (hB 1))
    _ = k * (1 + ℓ_zstar) * (2 + ℓ_zstar) * d * Real.exp (-c * (t - t₀)) := by ring

/-- **Theorem 7.6 with the slow manifold of equilibrium tracking**: if moreover every
`G(·, z)` is `ℓ_gx`-Lipschitz and `ε ℓ_gx ℓ_fz (ℓ_fred + c_fred) < c_fred c_g²`, the equilibrium
`(x⋆, zstar x⋆)` is globally exponentially stable with some positive rate. -/
private lemma exists_pos_globallyExponentiallyStableWithRate {ℓ_gx : ℝ≥0}
    (hs : ∀ t p, s.F t p () = (F p.1 p.2, ε⁻¹ • G p.1 p.2))
    (hε : 0 < ε)
    (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G))
    (hosL : ∀ x, osL (G x) ≤ ((-c_g : ℝ) : EReal))
    (hc_g : 0 < c_g)
    (hℓ_fz : ∀ x, LipschitzWith ℓ_fz (F x))
    (hℓ_gx : ∀ z, LipschitzWith ℓ_gx fun x => G x z)
    (hzstar : ∀ x, G x (zstar x) = 0)
    (hf_r : osL (fun x => F x (zstar x)) ≤ ((-c_fred : ℝ) : EReal))
    (hc_fred : 0 < c_fred)
    (hℓ_fred : LipschitzWith ℓ_fred (fun x => F x (zstar x)))
    (hxstar : F xstar (zstar xstar) = 0)
    (hεstar : ε * ℓ_gx * ℓ_fz * (ℓ_fred + c_fred) < c_fred * c_g ^ 2) :
    ∃ c > 0, s.GloballyExponentiallyStableWithRate (xstar, zstar xstar) c := by
  -- the slow manifold is `ℓ_gx / c_g`-Lipschitz (equilibrium tracking)
  have hℓ_zstar : LipschitzWith (ℓ_gx / c_g) zstar := lipschitzOnWith_univ.1
    (lipschitzOnWith_equilibrium_of_oneSidedLipschitz_le (F := fun z x => G x z)
      (fun x _ => hosL x) hc_g (fun z => (hℓ_gx z).lipschitzOnWith) fun x _ => hzstar x)
  -- so `M_ε` is Hurwitz (Theorem 7.6 (ii)), and any `0 < c < -α(M_ε)` is a rate
  have hα := (isHurwitz_iff_spectralAbscissa_neg _).1 (isHurwitz_gainMatrix (ℓ_gx := ℓ_gx)
    (ℓ_zstar := ((ℓ_gx / c_g : ℝ≥0) : ℝ)) (by exact_mod_cast hc_fred) (by exact_mod_cast hc_g)
    hε ℓ_fz.2 ℓ_fred.2 (by rw [NNReal.coe_div]) hεstar)
  exact ⟨_, half_pos (neg_pos.2 hα), globallyExponentiallyStableWithRate hs hε hF hG hosL hℓ_fz
    hzstar hℓ_zstar hf_r hℓ_fred hxstar (half_lt_self (neg_pos.2 hα))⟩

/-- **The Two-Time-Scale Interconnection Theorem, global existence**: under the hypotheses of
`TwoTimescale.globallyExponentiallyStableWithRate` (without any condition on `M_ε`), every
solution of the two-time-scale interconnection exists for all forward time.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 7.6 (i). -/
@[blueprint "ctds:thm:ct-two-timescale:i:forward-complete"
  (title := "Two-Time-Scale Interconnection Theorem: solutions exist for all time")
  (statement := /-- Under the hypotheses of \cref{ctds:thm:ct-two-timescale:i}, with no
    condition on $M_\varepsilon$, the two-time-scale interconnection is forward complete
    (\cref{def:continuousSystem-isForwardComplete}): every trajectory on a segment
    $[t_0, t_1]$ extends to a trajectory on $[t_0, \infty)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~7.6~(i). -/)
  (proof := /-- The field $(x, z) \mapsto (\mathsf{F}(x, z), \varepsilon^{-1}
    \mathsf{G}(x, z))$ is continuous and $X \times Z$ is finite-dimensional, so by
    \cref{thm:continuousSystem-isForwardCompleteOn-of-forall-mapsTo-isCompact} it suffices
    that, for every initial time $t_0$, initial state $p_0$ and horizon $T$, all trajectory
    segments from $p_0$ at $t_0$ ending before $T$ lie in one compact set.  Let $(x, z)$ be such
    a segment on $[t_0, t_1]$, $t_1 \le T$, with error vector $e = (e_x, e_z)$.  By
    \cref{ctds:thm:ct-two-timescale:i:comparison},
    $0 \le e(t) \le e^{M_\varepsilon (t - t_0)} e(t_0)$, and $e(t_0)$ depends only on $p_0$.
    The continuous map $s \mapsto e^{M_\varepsilon s}$ is bounded on $[0, T - t_0]$, say by $B$,
    so $e_x(t), e_z(t) \le B \bigl(e_x(t_0) + e_z(t_0)\bigr) =: R$.  Then
    $\|x(t) - x^\star\| \le R$ and
    $\|z(t) - z^\star(x^\star)\| \le e_z(t) + \ell_{z^\star} e_x(t) \le (1 + \ell_{z^\star}) R$:
    the segment lies in the closed ball of radius $(1 + \ell_{z^\star}) R$ about
    $(x^\star, z^\star(x^\star))$, which is compact in finite dimension. -/)]
theorem isForwardComplete
    (hs : ∀ t p, s.F t p () = (F p.1 p.2, ε⁻¹ • G p.1 p.2))
    (hε : 0 < ε)
    (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G))
    (hosL : ∀ x, osL (G x) ≤ ((-c_g : ℝ) : EReal))
    (hℓ_fz : ∀ x, LipschitzWith ℓ_fz (F x))
    (hzstar : ∀ x, G x (zstar x) = 0)
    (hℓ_zstar : LipschitzWith ℓ_zstar zstar)
    (hf_r : osL (fun x => F x (zstar x)) ≤ ((-c_fred : ℝ) : EReal))
    (hℓ_fred : LipschitzWith ℓ_fred (fun x => F x (zstar x)))
    (hxstar : F xstar (zstar xstar) = 0) :
    s.IsForwardComplete (fun _ => ()) := by
  intro t₀
  refine ContinuousSystem.isForwardCompleteOn_of_forall_mapsTo_isCompact ?_ fun p₀ _ T => ?_
  · -- the field `(x, z) ↦ (F(x, z), ε⁻¹ G(x, z))` is continuous
    have hfield : Function.uncurry (s.vectorField fun _ => ()) =
        fun q : ℝ × (X × Z) => (F q.2.1 q.2.2, ε⁻¹ • G q.2.1 q.2.2) := by
      funext ⟨τ, q⟩
      simp [hs]
    rw [hfield]
    exact ((hF.comp continuous_snd).prodMk ((hG.comp continuous_snd).const_smul ε⁻¹)).continuousOn
  -- `‖e^{M s} e(t₀)‖ ≤ B` for `s ∈ [0, T - t₀]`
  set M := gainMatrix c_fred c_g ℓ_fz ℓ_fred ℓ_zstar ε
  set e₀ : Fin 2 → ℝ := ![‖p₀.1 - xstar‖, ‖p₀.2 - zstar p₀.1‖]
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T - t₀)).exists_bound_of_continuousOn
    (f := fun r : ℝ => NormedSpace.exp (r • M) *ᵥ e₀) (by
      open scoped Matrix.Norms.Operator in
      exact ((NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).matrix_mulVec
        continuous_const).continuousOn)
  -- so every segment from `p₀` ending before `T` stays in a closed ball about `(x⋆, zstar x⋆)`
  refine ⟨Metric.closedBall (xstar, zstar xstar) ((1 + ℓ_zstar) * B), isCompact_closedBall _ _,
    fun t₁ ht₁ p hp hp₀ t ht => ?_⟩
  have hcmp := errors_le_exp_mulVec (x := fun t => (p t).1) (z := fun t => (p t).2) hs hε hF hG
    hosL hℓ_fz hzstar hℓ_zstar hf_r hℓ_fred hxstar hp t ht
  rw [hp₀] at hcmp
  -- each component of `e^{M (t - t₀)} e(t₀)` is at most `B`
  have hb := hB (t - t₀) ⟨sub_nonneg.2 ht.1, by linarith [ht.2]⟩
  have hcomp (i : Fin 2) : (NormedSpace.exp ((t - t₀) • M) *ᵥ e₀) i ≤ B :=
    (le_abs_self _).trans ((norm_le_pi_norm _ i).trans hb)
  -- back to the state
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact norm_sub_equilibrium_le_of_errors_le hℓ_zstar ((hcmp 0).trans (hcomp 0))
    ((hcmp 1).trans (hcomp 1))

end TwoTimescaleTheorem

/-! ### Comparison with the Network Contraction Theorem -/

section NetworkComparison

variable {X Z Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z] {s : ContinuousSystem (X × Z) Unit Y} {F : X → Z → X} {G : X → Z → Z}
  {zstar : X → Z} {xstar : X} {c_f c_g c_fred ℓ_fx ℓ_fz ℓ_gx : ℝ≥0} {ε : ℝ}

/-- **Two-time-scale interconnections and the Network Contraction Theorem**: if the fast
subsystem contracts (`osL(G(x, ·)) ≤ -c_g` for every `x`), the slow subsystem contracts at each
fixed fast state (`osL(F(·, z)) ≤ -c_f` for every `z`), `F(x, ·)` is `ℓ_fz`-Lipschitz, `G(·, z)` is
`ℓ_gx`-Lipschitz, and the small-gain condition `ℓ_fz ℓ_gx < c_f c_g` holds, then for every
`ε > 0` the interconnection `ẋ = F(x, z)`, `ż = ε⁻¹ G(x, z)` is strongly infinitesimally
contracting in some norm on `X × Z`, which depends on `ε`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 7.8. -/
@[blueprint "ctds:lemma:NCT-vs-two-timescale:top"
  (title := "Two-time-scale interconnections: contraction by the Network Contraction Theorem")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ and $Z$ be finite-dimensional real normed spaces,
    $\varepsilon > 0$, $\mathsf{F} : X \times Z \to X$ and $\mathsf{G} : X \times Z \to Z$
    continuous, and consider the interconnection $\dot x = \mathsf{F}(x, z)$,
    $\dot z = \varepsilon^{-1} \mathsf{G}(x, z)$ on $X \times Z$.  Let
    $c_{\mathsf{F}}, c_{\mathsf{G}}, \ell_{\mathsf{F},z}, \ell_{\mathsf{G},x} \ge 0$ and assume
    \begin{enumerate}
    \item[(B1)] $\operatorname{osL}\bigl(\mathsf{G}(x, \cdot)\bigr) \le -c_{\mathsf{G}}$
      (\cref{def:oneSidedLipschitz}) for every $x \in X$;
    \item[(B2)] $\mathsf{F}(x, \cdot)$ is $\ell_{\mathsf{F},z}$-Lipschitz for every $x \in X$ and
      $\mathsf{G}(\cdot, z)$ is $\ell_{\mathsf{G},x}$-Lipschitz for every $z \in Z$;
    \end{enumerate}
    and $\operatorname{osL}\bigl(\mathsf{F}(\cdot, z)\bigr) \le -c_{\mathsf{F}}$ for every
    $z \in Z$.  If $c_{\mathsf{F}}\, c_{\mathsf{G}} > \ell_{\mathsf{F},z}\, \ell_{\mathsf{G},x}$,
    there are a norm $N$ on $X \times Z$ (\cref{def:vectorNorm}) and $c > 0$ such that the vector
    field satisfies $\operatorname{osL}_N \le -c$ at every time
    (\cref{def:vectorNorm-oneSidedLipschitz}): the interconnection is strongly infinitesimally
    contracting in a norm that depends on $\varepsilon$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~7.8. -/)
  (proof := /-- View the interconnection as two subsystems with fields $\mathsf{F}_1 = \mathsf{F}$
    and $\mathsf{F}_2 = \varepsilon^{-1} \mathsf{G}$.  Their constants are
    $\operatorname{osL}\bigl(\mathsf{F}_1(\cdot, z)\bigr) \le -c_{\mathsf{F}}$,
    $\operatorname{osL}\bigl(\mathsf{F}_2(x, \cdot)\bigr)
    = \varepsilon^{-1} \operatorname{osL}\bigl(\mathsf{G}(x, \cdot)\bigr)
    \le -c_{\mathsf{G}} / \varepsilon$ (\cref{ctds:eq:osLip:scaling}), $\mathsf{F}_1(x, \cdot)$ is
    $\ell_{\mathsf{F},z}$-Lipschitz and $\mathsf{F}_2(\cdot, z)$ is
    $\ell_{\mathsf{G},x} / \varepsilon$-Lipschitz.  The gain matrix
    (\cref{ctds:eq:gain-matrix}) with these constants is
    \[
      \Gamma_\varepsilon =
      \begin{bmatrix}
        -c_{\mathsf{F}} & \ell_{\mathsf{F},z} \\
        \ell_{\mathsf{G},x} / \varepsilon & -c_{\mathsf{G}} / \varepsilon
      \end{bmatrix}.
    \]
    The small-gain condition gives $c_{\mathsf{F}}\, c_{\mathsf{G}} > 0$, so
    $c_{\mathsf{F}}, c_{\mathsf{G}} / \varepsilon > 0$, and
    $\ell_{\mathsf{F},z} \cdot \ell_{\mathsf{G},x} / \varepsilon
    < c_{\mathsf{F}} \cdot c_{\mathsf{G}} / \varepsilon$: $\Gamma_\varepsilon$ is Hurwitz
    (\cref{ctds:thm:contractivity-interconnected:two}), that is $\alpha(\Gamma_\varepsilon) < 0$
    (\cref{ctds:sec:spectral:isHurwitz-iff}).  Take $c = -\alpha(\Gamma_\varepsilon) / 2 > 0$.
    The Network Contraction Theorem for two subsystems (\cref{thm:network-contraction-prod}),
    with $\alpha(\Gamma_\varepsilon) + c = -c$ in place of its $\varepsilon$, gives a norm $N$ on
    $X \times Z$ with $\operatorname{osL}_N \le \alpha(\Gamma_\varepsilon) + c = -c$ at every
    time. -/)]
theorem network_contraction [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z]
    (hs : ∀ t p, s.F t p () = (F p.1 p.2, ε⁻¹ • G p.1 p.2))
    (hε : 0 < ε)
    (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G))
    (hosL : ∀ x, osL (G x) ≤ ((-c_g : ℝ) : EReal))
    (hℓ_fz : ∀ x, LipschitzWith ℓ_fz (F x))
    (hℓ_gx : ∀ z, LipschitzWith ℓ_gx (fun x => G x z))
    (hosL_F : ∀ z, osL (fun x => F x z) ≤ ((-c_f : ℝ) : EReal))
    (h : ℓ_fz * ℓ_gx < c_f * c_g) :
    ∃ (N : VectorNorm ℝ (X × Z)) (c : ℝ), 0 < c ∧
      ∀ t, N.oneSidedLipschitz univ (s.vectorField (fun _ => ()) t) ≤ ((-c : ℝ) : EReal) := by
  -- the two subsystems: rates `c_f`, `c_g / ε` and gains `ℓ_fz`, `ℓ_gx / ε`
  obtain ⟨hc_f, hc_g⟩ := CanonicallyOrderedAdd.mul_pos.1 (pos_of_gt h)
  set c : Fin 2 → ℝ := ![c_f, c_g / ε]
  set ℓ : Fin 2 → Fin 2 → ℝ≥0 := ![![0, ℓ_fz], ![‖ε⁻¹‖₊ * ℓ_gx, 0]]
  -- (OL1) for the fast block: `osL(ε⁻¹ G(x, ·)) = ε⁻¹ osL(G(x, ·)) ≤ -c_g / ε`
  have hosL_ε (x : X) : osL (fun z => ε⁻¹ • G x z) ≤ ((-c 1 : ℝ) : EReal) := by
    rcases (univ : Set Z).subsingleton_or_nontrivial with hZ | hZ
    · exact oneSidedLipschitz_le_of_forall fun z _ z' _ hzz' => absurd (hZ trivial trivial) hzz'
    change (RegularPairing.ofNorm Z).oneSidedLipschitz univ (ε⁻¹ • G x) ≤ _
    rw [RegularPairing.oneSidedLipschitz_smul _ hZ, abs_of_pos (inv_pos.2 hε),
      Real.sign_of_pos (inv_pos.2 hε), one_smul]
    calc ((ε⁻¹ : ℝ) : EReal) * osL (G x)
        ≤ ((ε⁻¹ : ℝ) : EReal) * ((-c_g : ℝ) : EReal) :=
          mul_le_mul_of_nonneg_left (hosL x) (EReal.coe_nonneg.2 (inv_pos.2 hε).le)
      _ = ((-c 1 : ℝ) : EReal) := by
          rw [← EReal.coe_mul]
          congr 1
          simp only [c, cons_val_one, cons_val_zero]
          ring
  -- the gain matrix is Hurwitz by the small-gain condition: `ℓ_fz ℓ_gx / ε < c_f c_g / ε`
  have hα : (Network.gainMatrix c ℓ).spectralAbscissa < 0 := by
    refine (isHurwitz_iff_spectralAbscissa_neg _).1
      ((Network.isHurwitz_gainMatrix_fin_two_iff (Fin.forall_fin_two.2
        ⟨by exact_mod_cast hc_f, div_pos (by exact_mod_cast hc_g) hε⟩) ℓ).2 ?_)
    simp only [ℓ, c, cons_val_one, cons_val_zero, NNReal.coe_mul, coe_nnNorm, norm_inv,
      Real.norm_of_nonneg hε.le]
    calc (ℓ_fz : ℝ) * (ε⁻¹ * ℓ_gx) = ℓ_fz * ℓ_gx / ε := by ring
      _ < c_f * c_g / ε := div_lt_div_of_pos_right (by exact_mod_cast h) hε
      _ = c_f * (c_g / ε) := by ring
  -- the Network Contraction Theorem with slack `-α(Γ_ε) / 2`
  obtain ⟨N, hN⟩ := Network.network_contraction_prod (F₁ := fun _ => F)
    (F₂ := fun _ x z => ε⁻¹ • G x z) (c := c) (ℓ := ℓ) hs (fun _ => hF)
    (fun _ => hG.const_smul _) (fun _ z => hosL_F z) (fun _ x => hosL_ε x) (fun _ x => hℓ_fz x)
    (fun _ z => (lipschitzWith_smul ε⁻¹).comp (hℓ_gx z)) (half_pos (neg_pos.2 hα))
  refine ⟨N, _, half_pos (neg_pos.2 hα), fun t => (hN t).trans_eq ?_⟩
  congr 1
  ring

/-- **The reduced vector field contracts**: if the fast subsystem contracts
(`osL(G(x, ·)) ≤ -c_g`, `c_g > 0`), `G(·, z)` is `ℓ_gx`-Lipschitz, `zstar` is the slow manifold
(`G(x, zstar x) = 0`), `F(x, ·)` is `ℓ_fz`-Lipschitz and `osL(F(·, z)) ≤ -c_f` for every `z`, then
the reduced vector field `x ↦ F(x, zstar x)` satisfies `osL ≤ -(c_f - ℓ_fz ℓ_gx / c_g)`.  Under
the small-gain condition `ℓ_fz ℓ_gx < c_f c_g` this rate is positive.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 7.8. -/
@[blueprint "ctds:lemma:NCT-vs-two-timescale:left"
  (title := "Two-time-scale interconnections: the reduced vector field contracts")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ and $Z$ be real normed spaces, $\mathsf{F} : X \times Z \to X$ and
    $\mathsf{G} : X \times Z \to Z$, $c_{\mathsf{G}} > 0$ and
    $c_{\mathsf{F}}, \ell_{\mathsf{F},z}, \ell_{\mathsf{G},x} \ge 0$.  Assume (B1)
    $\operatorname{osL}\bigl(\mathsf{G}(x, \cdot)\bigr) \le -c_{\mathsf{G}}$
    (\cref{def:oneSidedLipschitz}) for every $x$, (B2) $\mathsf{F}(x, \cdot)$ is
    $\ell_{\mathsf{F},z}$-Lipschitz for every $x$ and $\mathsf{G}(\cdot, z)$ is
    $\ell_{\mathsf{G},x}$-Lipschitz for every $z$, and
    $\operatorname{osL}\bigl(\mathsf{F}(\cdot, z)\bigr) \le -c_{\mathsf{F}}$ for every $z$.  Let
    $z^\star : X \to Z$ satisfy $\mathsf{G}(x, z^\star(x)) = 0$ for every $x$.  Then the reduced
    vector field $\mathsf{F}_{\mathrm{red}}(x) := \mathsf{F}(x, z^\star(x))$ satisfies
    \[
      \operatorname{osL}(\mathsf{F}_{\mathrm{red}})
        \le -\Bigl(c_{\mathsf{F}}
          - \frac{\ell_{\mathsf{F},z}\, \ell_{\mathsf{G},x}}{c_{\mathsf{G}}}\Bigr).
    \]
    If $c_{\mathsf{F}}\, c_{\mathsf{G}} > \ell_{\mathsf{F},z}\, \ell_{\mathsf{G},x}$, this rate
    is positive.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~7.8. -/)
  (proof := /-- By (B1), (B2) and $\mathsf{G}(x, z^\star(x)) = 0$, the slow manifold is
    $\ell_{z^\star}$-Lipschitz with
    $\ell_{z^\star} = \ell_{\mathsf{G},x} / c_{\mathsf{G}}$
    (\cref{ctds:thm:equilibrium-tracking:i}).  Fix $x, y \in X$ and split the pairing of the norm
    through $\mathsf{F}(y, z^\star(x))$
    (\cref{thm:regularPairing-pairing-sub-le-of-oneSidedLipschitz-le}), with
    $f = \mathsf{F}(\cdot, z^\star(x))$, $\operatorname{osL}(f) \le -c_{\mathsf{F}}$, and
    $g = \mathsf{F}(\cdot, z^\star(y))$:
    \begin{align*}
      \pair{\mathsf{F}_{\mathrm{red}}(x) - \mathsf{F}_{\mathrm{red}}(y)}{x - y}
      &\le -c_{\mathsf{F}} \|x - y\|^2
        + \|\mathsf{F}(y, z^\star(x)) - \mathsf{F}(y, z^\star(y))\|\, \|x - y\| \\
      &\le -c_{\mathsf{F}} \|x - y\|^2
        + \ell_{\mathsf{F},z} \|z^\star(x) - z^\star(y)\|\, \|x - y\| \\
      &\le -\Bigl(c_{\mathsf{F}}
          - \frac{\ell_{\mathsf{F},z}\, \ell_{\mathsf{G},x}}{c_{\mathsf{G}}}\Bigr)
        \|x - y\|^2,
    \end{align*}
    by (B2) and the Lipschitz bound on $z^\star$.  This bound for all $x, y$ is the claim
    (\cref{thm:oneSidedLipschitz-le-iff}).  Finally, dividing
    $c_{\mathsf{F}}\, c_{\mathsf{G}} > \ell_{\mathsf{F},z}\, \ell_{\mathsf{G},x}$ by
    $c_{\mathsf{G}} > 0$ gives $c_{\mathsf{F}_{\mathrm{red}}} > 0$. -/)]
theorem oneSidedLipschitz_reducedField_le
    (hosL : ∀ x, osL (G x) ≤ ((-c_g : ℝ) : EReal))
    (hc_g : 0 < c_g)
    (hℓ_fz : ∀ x, LipschitzWith ℓ_fz (F x))
    (hℓ_gx : ∀ z, LipschitzWith ℓ_gx (fun x => G x z))
    (hzstar : ∀ x, G x (zstar x) = 0)
    (hosL_F : ∀ z, osL (fun x => F x z) ≤ ((-c_f : ℝ) : EReal)) :
    osL (fun x => F x (zstar x)) ≤ ((-(c_f - ℓ_fz * ℓ_gx / c_g) : ℝ) : EReal) := by
  -- the slow manifold is `ℓ_gx / c_g`-Lipschitz (equilibrium tracking)
  have hℓ_zstar : LipschitzWith (ℓ_gx / c_g) zstar := lipschitzOnWith_univ.1
    (lipschitzOnWith_equilibrium_of_oneSidedLipschitz_le (F := fun z x => G x z)
      (fun x _ => hosL x) hc_g (fun z => (hℓ_gx z).lipschitzOnWith) fun x _ => hzstar x)
  rw [oneSidedLipschitz_le_iff]
  intro x _ y _
  -- split the pairing through `F(y, zstar x)`
  calc ⟦F x (zstar x) - F y (zstar y); x - y⟧
      ≤ -c_f * ‖x - y‖ ^ 2 + ‖F y (zstar x) - F y (zstar y)‖ * ‖x - y‖ :=
        (RegularPairing.ofNorm X).pairing_sub_le_of_oneSidedLipschitz_le
          (g := fun x' => F x' (zstar y)) (hosL_F (zstar x)) (mem_univ x) (mem_univ y)
    _ ≤ -c_f * ‖x - y‖ ^ 2 + ℓ_fz * (ℓ_gx / c_g * ‖x - y‖) * ‖x - y‖ := by
        gcongr
        exact ((hℓ_fz y).norm_sub_le _ _).trans
          (by gcongr; exact_mod_cast hℓ_zstar.norm_sub_le x y)
    _ = -(c_f - ℓ_fz * ℓ_gx / c_g) * ‖x - y‖ ^ 2 := by ring

omit [NormedSpace ℝ X] in
/-- **The reduced vector field is Lipschitz**: if the fast subsystem contracts
(`osL(G(x, ·)) ≤ -c_g`, `c_g > 0`), `G(·, z)` is `ℓ_gx`-Lipschitz, `zstar` is the slow manifold,
`F(·, z)` is `ℓ_fx`-Lipschitz and `F(x, ·)` is `ℓ_fz`-Lipschitz, then the reduced vector field
`x ↦ F(x, zstar x)` is `(ℓ_fx + ℓ_fz ℓ_gx / c_g)`-Lipschitz.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 7.8. -/
@[blueprint "ctds:lemma:NCT-vs-two-timescale:left:lipschitz"
  (title := "Two-time-scale interconnections: the reduced vector field is Lipschitz")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ and $Z$ be real normed spaces, $\mathsf{F} : X \times Z \to X$ and
    $\mathsf{G} : X \times Z \to Z$, $c_{\mathsf{G}} > 0$ and
    $\ell_{\mathsf{F},x}, \ell_{\mathsf{F},z}, \ell_{\mathsf{G},x} \ge 0$.  Assume (B1)
    $\operatorname{osL}\bigl(\mathsf{G}(x, \cdot)\bigr) \le -c_{\mathsf{G}}$
    (\cref{def:oneSidedLipschitz}) for every $x$, (B2) $\mathsf{F}(x, \cdot)$ is
    $\ell_{\mathsf{F},z}$-Lipschitz for every $x$ and $\mathsf{G}(\cdot, z)$ is
    $\ell_{\mathsf{G},x}$-Lipschitz for every $z$, and that $\mathsf{F}(\cdot, z)$ is
    $\ell_{\mathsf{F},x}$-Lipschitz for every $z$.  Let $z^\star : X \to Z$ satisfy
    $\mathsf{G}(x, z^\star(x)) = 0$ for every $x$.  Then the reduced vector field
    $\mathsf{F}_{\mathrm{red}}(x) := \mathsf{F}(x, z^\star(x))$ is Lipschitz with constant
    \[
      \ell_{\mathsf{F}_{\mathrm{red}}} := \ell_{\mathsf{F},x}
        + \frac{\ell_{\mathsf{F},z}\, \ell_{\mathsf{G},x}}{c_{\mathsf{G}}}.
    \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~7.8. -/)
  (proof := /-- The slow manifold is $\ell_{\mathsf{G},x} / c_{\mathsf{G}}$-Lipschitz
    (\cref{ctds:thm:equilibrium-tracking:i}).  By the triangle inequality, for $x, y \in X$,
    \begin{align*}
      \|\mathsf{F}_{\mathrm{red}}(x) - \mathsf{F}_{\mathrm{red}}(y)\|
      &\le \|\mathsf{F}(x, z^\star(x)) - \mathsf{F}(y, z^\star(x))\|
        + \|\mathsf{F}(y, z^\star(x)) - \mathsf{F}(y, z^\star(y))\| \\
      &\le \ell_{\mathsf{F},x} \|x - y\|
        + \ell_{\mathsf{F},z} \|z^\star(x) - z^\star(y)\|
      \le \Bigl(\ell_{\mathsf{F},x}
        + \frac{\ell_{\mathsf{F},z}\, \ell_{\mathsf{G},x}}{c_{\mathsf{G}}}\Bigr) \|x - y\|.
    \end{align*} -/)]
theorem lipschitzWith_reducedField
    (hosL : ∀ x, osL (G x) ≤ ((-c_g : ℝ) : EReal))
    (hc_g : 0 < c_g)
    (hℓ_fz : ∀ x, LipschitzWith ℓ_fz (F x))
    (hℓ_gx : ∀ z, LipschitzWith ℓ_gx (fun x => G x z))
    (hzstar : ∀ x, G x (zstar x) = 0)
    (hℓ_fx : ∀ z, LipschitzWith ℓ_fx (fun x => F x z)) :
    LipschitzWith (ℓ_fx + ℓ_fz * ℓ_gx / c_g) (fun x => F x (zstar x)) := by
  -- the slow manifold is `ℓ_gx / c_g`-Lipschitz (equilibrium tracking)
  have hℓ_zstar : LipschitzWith (ℓ_gx / c_g) zstar := lipschitzOnWith_univ.1
    (lipschitzOnWith_equilibrium_of_oneSidedLipschitz_le (F := fun z x => G x z)
      (fun x _ => hosL x) hc_g (fun z => (hℓ_gx z).lipschitzOnWith) fun x _ => hzstar x)
  -- the triangle inequality through `F(y, zstar x)`
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  calc dist (F x (zstar x)) (F y (zstar y))
      ≤ dist (F x (zstar x)) (F y (zstar x)) + dist (F y (zstar x)) (F y (zstar y)) :=
        dist_triangle _ _ _
    _ ≤ ℓ_fx * dist x y + ℓ_fz * (ℓ_gx / c_g * dist x y) := by
        gcongr
        · exact (hℓ_fx _).dist_le_mul x y
        · exact ((hℓ_fz y).dist_le_mul _ _).trans
            (by gcongr; exact_mod_cast hℓ_zstar.dist_le_mul x y)
    _ = ↑(ℓ_fx + ℓ_fz * ℓ_gx / c_g) * dist x y := by
        push_cast
        ring

/-- **A contracting two-time-scale interconnection determines the reduced equilibrium**: if, for
some norm on `X × Z` and `c > 0`, the interconnection `ẋ = F(x, z)`, `ż = ε⁻¹ G(x, z)`, `ε > 0`,
with `F` and `G` continuous, satisfies `osL ≤ -c`, the fast subsystem contracts
(`osL(G(x, ·)) ≤ -c_g`, `c_g > 0`) and `zstar` is the slow manifold, then the reduced vector field
`x ↦ F(x, zstar x)` has exactly one zero.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 7.8. -/
@[blueprint "ctds:lemma:NCT-vs-two-timescale:right:equilibrium"
  (title := "Contracting two-time-scale interconnections: the reduced equilibrium")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ and $Z$ be finite-dimensional real normed spaces,
    $\varepsilon > 0$, $\mathsf{F} : X \times Z \to X$ and $\mathsf{G} : X \times Z \to Z$
    continuous, and consider the interconnection $\dot x = \mathsf{F}(x, z)$,
    $\dot z = \varepsilon^{-1} \mathsf{G}(x, z)$ on $X \times Z$.  Let $N$ be a norm on
    $X \times Z$ (\cref{def:vectorNorm}) and $c > 0$ such that the vector field satisfies
    $\operatorname{osL}_N \le -c$ at every time (\cref{def:vectorNorm-oneSidedLipschitz}).  Assume
    (B1) $\operatorname{osL}\bigl(\mathsf{G}(x, \cdot)\bigr) \le -c_{\mathsf{G}}$
    (\cref{def:oneSidedLipschitz}) for every $x$, with $c_{\mathsf{G}} > 0$, and let
    $z^\star : X \to Z$ satisfy $\mathsf{G}(x, z^\star(x)) = 0$ for every $x$.  Then the reduced
    vector field $\mathsf{F}_{\mathrm{red}}(x) := \mathsf{F}(x, z^\star(x))$ has a unique zero
    $x^\star$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~7.8. -/)
  (proof := /-- Read the vector field
    $\Phi(x, z) = (\mathsf{F}(x, z), \varepsilon^{-1} \mathsf{G}(x, z))$ on $X \times Z$ carrying
    $N$ (\cref{def:withVectorNorm}); it is continuous, since $X \times Z$ is finite-dimensional,
    and $\operatorname{osL}(\Phi) \le -c < 0$.  So $\Phi$ has a unique zero $(\bar x, \bar z)$
    (\cref{ctds:thm:main-contractivity-result:ii:equilibrium:whole-space}).

    \emph{Existence.}  $\mathsf{G}(\bar x, \bar z) = 0$ since $\varepsilon \ne 0$.  By (B1) the map
    $\mathsf{G}(\bar x, \cdot)$ is injective (\cref{ctds:eq:osLip:Lip-inv-prop:injective}), and
    $\bar z$ and $z^\star(\bar x)$ are both zeros of it, so $\bar z = z^\star(\bar x)$.  Then
    $\mathsf{F}_{\mathrm{red}}(\bar x) = \mathsf{F}(\bar x, \bar z) = 0$.

    \emph{Uniqueness.}  If $\mathsf{F}_{\mathrm{red}}(x') = 0$, then $(x', z^\star(x'))$ is a zero
    of $\Phi$, as $\mathsf{G}(x', z^\star(x')) = 0$; so $(x', z^\star(x')) = (\bar x, \bar z)$ and
    $x' = \bar x$. -/)]
theorem existsUnique_reducedField_eq_zero [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z]
    (hs : ∀ t p, s.F t p () = (F p.1 p.2, ε⁻¹ • G p.1 p.2))
    (hε : 0 < ε)
    (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G))
    {N : VectorNorm ℝ (X × Z)}
    {c : ℝ}
    (hN : ∀ t, N.oneSidedLipschitz univ (s.vectorField (fun _ => ()) t) ≤ ((-c : ℝ) : EReal))
    (hc : 0 < c)
    (hosL : ∀ x, osL (G x) ≤ ((-c_g : ℝ) : EReal))
    (hc_g : 0 < c_g)
    (hzstar : ∀ x, G x (zstar x) = 0) :
    ∃! xstar, F xstar (zstar xstar) = 0 := by
  -- the vector field `Φ(x, z) = (F(x, z), ε⁻¹ G(x, z))`, read on `X × Z` carrying `N`
  let Φ : WithVectorNorm N → WithVectorNorm N :=
    fun w => WithVectorNorm.equiv N (s.vectorField (fun _ => ()) 0 w.vec)
  have hΦ (p : X × Z) :
      Φ (WithVectorNorm.of N p) = WithVectorNorm.of N (F p.1 p.2, ε⁻¹ • G p.1 p.2) := by
    simp [Φ, ContinuousSystem.vectorField, hs]
  have hcont : Continuous Φ := by
    have h : Continuous fun p : X × Z => (F p.1 p.2, ε⁻¹ • G p.1 p.2) :=
      hF.prodMk (hG.const_smul _)
    convert (WithVectorNorm.continuousLinearEquiv N).continuous.comp
      (h.comp (WithVectorNorm.continuousLinearEquiv N).symm.continuous) using 1
    funext w
    exact hΦ w.vec
  have hosLΦ : osL Φ ≤ ((-c : ℝ) : EReal) := by
    have h := hN 0
    rwa [VectorNorm.oneSidedLipschitz,
      image_univ_of_surjective (WithVectorNorm.equiv N).surjective] at h
  -- `Φ` has a unique zero `(x̄, z̄)` (Theorem 5.1 (ii))
  obtain ⟨⟨xbar, zbar⟩, hzero, huniq⟩ := existsUnique_eq_zero_of_oneSidedLipschitz_le hcont hosLΦ hc
  rw [hΦ] at hzero
  obtain ⟨hFzero, hGzero⟩ : F xbar zbar = 0 ∧ ε⁻¹ • G xbar zbar = 0 :=
    Prod.ext_iff.1 (congrArg WithVectorNorm.vec hzero)
  rw [smul_eq_zero_iff_right (inv_ne_zero hε.ne')] at hGzero
  -- `z̄` and `zstar x̄` are zeros of `G(x̄, ·)`, which is injective by (B1)
  obtain rfl : zbar = zstar xbar := (RegularPairing.ofNorm Z).injOn_of_min_oneSidedLipschitz_neg
    (min_lt_of_left_lt ((hosL xbar).trans_lt (by exact_mod_cast neg_lt_zero.2 hc_g)))
    trivial trivial
    (hGzero.trans (hzstar xbar).symm)
  refine ⟨xbar, hFzero, fun x' hx' => ?_⟩
  -- `(x', zstar x')` is a zero of `Φ`, so it is `(x̄, z̄)`
  have h := huniq (WithVectorNorm.of N (x', zstar x')) (by
    beta_reduce
    rw [hΦ]
    simp only [show F x' (zstar x') = 0 from hx', hzstar, smul_zero]
    rfl)
  exact congrArg (fun w => w.vec.1) h

/-- **A contracting two-time-scale interconnection is globally exponentially stable**: if, for
some norm on `X × Z`, the interconnection `ẋ = F(x, z)`, `ż = ε⁻¹ G(x, z)` satisfies `osL ≤ -c`,
`zstar` is the slow manifold and `x⋆` is a zero of the reduced vector field `x ↦ F(x, zstar x)`,
then `(x⋆, zstar x⋆)` is globally exponentially stable with rate `c`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 7.8. -/
@[blueprint "ctds:lemma:NCT-vs-two-timescale:right"
  (title := "Two-time-scale interconnections: contraction gives global exponential stability")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ and $Z$ be finite-dimensional real normed spaces,
    $\varepsilon \in \mathbb{R}$, $\mathsf{F} : X \times Z \to X$ and
    $\mathsf{G} : X \times Z \to Z$, and consider the interconnection
    $\dot x = \mathsf{F}(x, z)$, $\dot z = \varepsilon^{-1} \mathsf{G}(x, z)$ on $X \times Z$.
    Let $N$ be a norm on $X \times Z$ (\cref{def:vectorNorm}) and $c \in \mathbb{R}$ such that the
    vector field satisfies $\operatorname{osL}_N \le -c$ at every time
    (\cref{def:vectorNorm-oneSidedLipschitz}).  Let $z^\star : X \to Z$ satisfy
    $\mathsf{G}(x, z^\star(x)) = 0$ for every $x$, and let $x^\star$ be a zero of the reduced vector
    field, $\mathsf{F}(x^\star, z^\star(x^\star)) = 0$.  Then $(x^\star, z^\star(x^\star))$ is
    globally exponentially stable with rate $c$
    (\cref{def:continuousSystem-globallyExponentiallyStableWithRate}).  In particular, if the
    interconnection is strongly infinitesimally contracting ($c > 0$) for every
    $\varepsilon > 0$, this equilibrium is globally exponentially stable for every
    $\varepsilon > 0$
    (\cref{lem:continuousSystem-globallyExponentiallyStableOn-iff-exists-withRateOn}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~7.8. -/)
  (proof := /-- Write $p^\star = (x^\star, z^\star(x^\star))$; it is an equilibrium, as
    $\mathsf{F}(x^\star, z^\star(x^\star)) = 0$ and $\mathsf{G}(x^\star, z^\star(x^\star)) = 0$,
    so its constant trajectory is a trajectory
    (\cref{lem:continuousSystem-isTrajectoryOn-const}).  Let $e$ be the identity of $X \times Z$,
    read as a map to $X \times Z$ carrying $N$ (\cref{def:withVectorNorm-continuousLinearEquiv});
    it is continuous and linear with continuous inverse, since $X \times Z$ is
    finite-dimensional, and the vector field conjugated by $e$ is the vector field read in $N$.
    The contraction bound in a change of coordinates
    (\cref{thm:continuousSystem-isContractingOn-of-oneSidedLipschitz-conj}) applied to a
    trajectory $p$ on $[t_0, t_1]$ and the constant trajectory at $p^\star$ gives
    $N(p(t) - p^\star) \le e^{-c(t - t_0)} N(p(t_0) - p^\star)$.  On the finite-dimensional space
    $X \times Z$ there are $a, b > 0$ with $a \|q\| \le N(q) \le b \|q\|$, so
    $\|p(t) - p^\star\| \le (b / a)\, \|p(t_0) - p^\star\|\, e^{-c(t - t_0)}$: the exponential
    estimate with constant $b / a$ and rate $c$.

    The last sentence: for $c > 0$ this is global exponential stability; the hypothesis holds
    for each $\varepsilon > 0$ separately, and so does the conclusion. -/)]
theorem globallyExponentiallyStableWithRate_of_contracting
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z]
    (hs : ∀ t p, s.F t p () = (F p.1 p.2, ε⁻¹ • G p.1 p.2))
    {N : VectorNorm ℝ (X × Z)}
    {c : ℝ}
    (hN : ∀ t, N.oneSidedLipschitz univ (s.vectorField (fun _ => ()) t) ≤ ((-c : ℝ) : EReal))
    (hzstar : ∀ x, G x (zstar x) = 0)
    (hxstar : F xstar (zstar xstar) = 0) :
    s.GloballyExponentiallyStableWithRate (xstar, zstar xstar) c := by
  -- `p⋆ = (x⋆, zstar x⋆)` is an equilibrium, so its constant trajectory is a trajectory
  have hpstar (t : ℝ) : s.vectorField (fun _ => ()) t (xstar, zstar xstar) = 0 := by
    simp [ContinuousSystem.vectorField, hs, hxstar, hzstar]
  -- contraction in `N`, through the identity `e` onto `X × Z` carrying `N`
  set e := WithVectorNorm.continuousLinearEquiv N
  have : CompleteSpace (X × Z) := FiniteDimensional.completeSpace ℝ _
  have hcontr : s.IsContractingOn (fun _ => ()) univ (fun p q => ‖e (p - q)‖) c :=
    ContinuousSystem.IsContractingOn.of_oneSidedLipschitz_conj e
      (Filter.Eventually.of_forall fun t => hN t)
  -- norm equivalence: `‖q‖ ≤ ‖e⁻¹‖ ‖e q‖` and `‖e q‖ ≤ ‖e‖ ‖q‖`
  set k := max (‖(e.symm : WithVectorNorm N →L[ℝ] X × Z)‖ * ‖(e : X × Z →L[ℝ] WithVectorNorm N)‖) 1
  refine ⟨k, by positivity, fun t₀ _ t₁ p hp _ t ht => ?_⟩
  rcases ht.1.eq_or_lt with rfl | ht₀
  · rw [sub_self, mul_zero, Real.exp_zero, mul_one]
    exact le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _)
  have h := hcontr t₀ t₁ (ht₀.trans_le ht.2) p _ hp (ContinuousSystem.isTrajectoryOn_const hpstar)
    (fun _ _ => trivial) (fun _ _ => trivial) t ht
  calc ‖p t - (xstar, zstar xstar)‖
      = ‖e.symm (e (p t - (xstar, zstar xstar)))‖ := by rw [e.symm_apply_apply]
    _ ≤ ‖(e.symm : WithVectorNorm N →L[ℝ] X × Z)‖ * ‖e (p t - (xstar, zstar xstar))‖ :=
        (e.symm : WithVectorNorm N →L[ℝ] X × Z).le_opNorm _
    _ ≤ ‖(e.symm : WithVectorNorm N →L[ℝ] X × Z)‖ * (Real.exp (-c * (t - t₀)) *
          (‖(e : X × Z →L[ℝ] WithVectorNorm N)‖ * ‖p t₀ - (xstar, zstar xstar)‖)) := by
        gcongr
        exact h.trans (by gcongr; exact (e : X × Z →L[ℝ] WithVectorNorm N).le_opNorm _)
    _ = ‖(e.symm : WithVectorNorm N →L[ℝ] X × Z)‖ * ‖(e : X × Z →L[ℝ] WithVectorNorm N)‖ *
          ‖p t₀ - (xstar, zstar xstar)‖ * Real.exp (-c * (t - t₀)) := by ring
    _ ≤ k * ‖p t₀ - (xstar, zstar xstar)‖ * Real.exp (-c * (t - t₀)) := by
        gcongr
        exact le_max_left _ _

/-- **Two-time-scale interconnections and the Two-Time-Scale Interconnection Theorem**: if the
fast subsystem contracts (`osL(G(x, ·)) ≤ -c_g`, `c_g > 0`), `F(·, z)` is `ℓ_fx`-Lipschitz,
`F(x, ·)` is `ℓ_fz`-Lipschitz, `G(·, z)` is `ℓ_gx`-Lipschitz, `zstar` is the slow manifold, the
reduced vector field contracts (`osL ≤ -c_fred`, `c_fred > 0`) with zero `x⋆`, and
`ε ℓ_gx ℓ_fz (ℓ_fx + ℓ_fz ℓ_gx / c_g + c_fred) < c_fred c_g²`, then `(x⋆, zstar x⋆)` is globally
exponentially stable.  For `ℓ_gx ℓ_fz > 0` the condition is `ε < ε⋆` with
`ε⋆ = c_fred c_g² / (ℓ_gx ℓ_fz (ℓ_fx + ℓ_fz ℓ_gx / c_g + c_fred))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 7.8. -/
@[blueprint "ctds:lemma:NCT-vs-two-timescale:bottom"
  (title := "Two-time-scale interconnections: stability below a threshold")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ and $Z$ be finite-dimensional real normed spaces,
    $\varepsilon > 0$, $\mathsf{F} : X \times Z \to X$ and $\mathsf{G} : X \times Z \to Z$
    continuous, and consider the interconnection $\dot x = \mathsf{F}(x, z)$,
    $\dot z = \varepsilon^{-1} \mathsf{G}(x, z)$ on $X \times Z$.  Let
    $c_{\mathsf{G}}, c_{\mathsf{F}_{\mathrm{red}}} > 0$ and
    $\ell_{\mathsf{F},x}, \ell_{\mathsf{F},z}, \ell_{\mathsf{G},x} \ge 0$, and assume (B1)
    $\operatorname{osL}\bigl(\mathsf{G}(x, \cdot)\bigr) \le -c_{\mathsf{G}}$
    (\cref{def:oneSidedLipschitz}) for every $x$, (B2) $\mathsf{F}(x, \cdot)$ is
    $\ell_{\mathsf{F},z}$-Lipschitz for every $x$ and $\mathsf{G}(\cdot, z)$ is
    $\ell_{\mathsf{G},x}$-Lipschitz for every $z$, and that $\mathsf{F}(\cdot, z)$ is
    $\ell_{\mathsf{F},x}$-Lipschitz for every $z$.  Let $z^\star : X \to Z$ satisfy
    $\mathsf{G}(x, z^\star(x)) = 0$ for every $x$, let the reduced vector field
    $\mathsf{F}_{\mathrm{red}}(x) := \mathsf{F}(x, z^\star(x))$ satisfy
    $\operatorname{osL}(\mathsf{F}_{\mathrm{red}}) \le -c_{\mathsf{F}_{\mathrm{red}}}$, and let
    $\mathsf{F}_{\mathrm{red}}(x^\star) = 0$.  If
    \[
      \varepsilon\, \ell_{\mathsf{G},x}\, \ell_{\mathsf{F},z}
        \Bigl(\ell_{\mathsf{F},x}
          + \frac{\ell_{\mathsf{F},z}\, \ell_{\mathsf{G},x}}{c_{\mathsf{G}}}
          + c_{\mathsf{F}_{\mathrm{red}}}\Bigr)
        < c_{\mathsf{F}_{\mathrm{red}}}\, c_{\mathsf{G}}^2,
    \]
    that is, $\varepsilon < \varepsilon^\star$ for the threshold $\varepsilon^\star$ of
    \cref{ctds:thm:ct-two-timescale:ii} with
    $\ell_{\mathsf{F}_{\mathrm{red}}} = \ell_{\mathsf{F},x}
    + \ell_{\mathsf{F},z} \ell_{\mathsf{G},x} / c_{\mathsf{G}}$, then
    $(x^\star, z^\star(x^\star))$ is globally exponentially stable
    (\cref{def:continuousSystem-globallyExponentiallyStable}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~7.8. -/)
  (proof := /-- Let $\ell_{\mathsf{F}_{\mathrm{red}}} := \ell_{\mathsf{F},x}
    + \ell_{\mathsf{F},z} \ell_{\mathsf{G},x} / c_{\mathsf{G}}$ and
    $\ell_{z^\star} := \ell_{\mathsf{G},x} / c_{\mathsf{G}}$.  The slow manifold is
    $\ell_{z^\star}$-Lipschitz (\cref{ctds:thm:equilibrium-tracking:i}) and
    $\mathsf{F}_{\mathrm{red}}$ is $\ell_{\mathsf{F}_{\mathrm{red}}}$-Lipschitz
    (\cref{ctds:lemma:NCT-vs-two-timescale:left:lipschitz}), so (B1)--(B3) hold.  The hypothesis
    is the threshold of \cref{ctds:thm:ct-two-timescale:ii} for this
    $\ell_{\mathsf{F}_{\mathrm{red}}}$, so the gain matrix $M_\varepsilon$
    (\cref{ctds:eq:ct-gain-matrix}) is Hurwitz, that is $\alpha(M_\varepsilon) < 0$
    (\cref{ctds:sec:spectral:isHurwitz-iff}).  With $c = -\alpha(M_\varepsilon) / 2 > 0$,
    \cref{ctds:thm:ct-two-timescale:i} makes $(x^\star, z^\star(x^\star))$ globally exponentially
    stable with rate $c$, hence globally exponentially stable
    (\cref{lem:continuousSystem-globallyExponentiallyStableOn-iff-exists-withRateOn}). -/)]
theorem globallyExponentiallyStable_of_reducedField_contracting
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z]
    (hs : ∀ t p, s.F t p () = (F p.1 p.2, ε⁻¹ • G p.1 p.2))
    (hε : 0 < ε)
    (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G))
    (hosL : ∀ x, osL (G x) ≤ ((-c_g : ℝ) : EReal))
    (hc_g : 0 < c_g)
    (hℓ_fz : ∀ x, LipschitzWith ℓ_fz (F x))
    (hℓ_gx : ∀ z, LipschitzWith ℓ_gx (fun x => G x z))
    (hℓ_fx : ∀ z, LipschitzWith ℓ_fx (fun x => F x z))
    (hzstar : ∀ x, G x (zstar x) = 0)
    (hf_r : osL (fun x => F x (zstar x)) ≤ ((-c_fred : ℝ) : EReal))
    (hc_fred : 0 < c_fred)
    (hxstar : F xstar (zstar xstar) = 0)
    (hεstar : ε * ℓ_gx * ℓ_fz * (ℓ_fx + ℓ_fz * ℓ_gx / c_g + c_fred) < c_fred * c_g ^ 2) :
    s.GloballyExponentiallyStable (xstar, zstar xstar) := by
  -- (B1)--(B3) with `ℓ_fred = ℓ_fx + ℓ_fz ℓ_gx / c_g` (the reduced field is `ℓ_fred`-Lipschitz),
  -- and the threshold of Theorem 7.6 (ii) for this `ℓ_fred`: stability with some rate `c > 0`
  obtain ⟨c, hc, k, hk, hest⟩ := exists_pos_globallyExponentiallyStableWithRate hs hε hF hG hosL
    hc_g hℓ_fz hℓ_gx hzstar hf_r hc_fred
    (lipschitzWith_reducedField hosL hc_g hℓ_fz hℓ_gx hzstar hℓ_fx) hxstar
    (by exact_mod_cast hεstar)
  exact ⟨k, hk, c, hc, hest⟩

end NetworkComparison

/-! ## Discrete time -/

/-- **The gain matrix of a discrete-time two-time-scale interconnection**:
`M_{n,δ} = !![1 - δ (1 - γ_f), δ ℓ_fz; δ γ_gⁿ ℓ_zstar ℓ_res, γ_gⁿ (1 + δ ℓ_zstar ℓ_fz)]`, built
from the contraction factors `γ_f` of the reduced map and `γ_g` of the fast map, the
interconnection gain `ℓ_fz`, a Lipschitz constant `ℓ_res` of the increment of the reduced map, the
Lipschitz constant `ℓ_zstar` of the slow manifold, the relaxation parameter `δ` and the number `n`
of fast iterations.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (7.38). -/
@[blueprint "ctds:eq:dt-gain-matrix"
  (title := "Gain matrix of a discrete-time two-time-scale interconnection")
  (statement := /-- For real numbers $\gamma_f$, $\gamma_g$, $\ell_{fz}$,
    $\ell_{\mathrm{res}}$, $\ell_{z^\star}$, $\delta$ and $n \in \mathbb{N}$, the
    \emph{discrete-time gain matrix}
    \[
      M_{n,\delta} :=
      \begin{bmatrix}
        1 - \delta (1 - \gamma_f) & \delta \ell_{fz} \\
        \delta \gamma_g^n \ell_{z^\star} \ell_{\mathrm{res}} &
          \gamma_g^n (1 + \delta \ell_{z^\star} \ell_{fz})
      \end{bmatrix} \in \mathbb{R}^{2 \times 2}.
    \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(7.38). -/)]
noncomputable def discreteGainMatrix (γ_f γ_g ℓ_fz ℓ_res ℓ_zstar δ : ℝ) (n : ℕ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - δ * (1 - γ_f), δ * ℓ_fz;
    δ * γ_g ^ n * ℓ_zstar * ℓ_res, γ_g ^ n * (1 + δ * ℓ_zstar * ℓ_fz)]

/-- **The discrete-time gain matrix is nonnegative** for nonnegative constants and
`0 ≤ δ ≤ 1`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (7.38). -/
@[blueprint "ctds:eq:dt-gain-matrix:nonnegative"
  (title := "The discrete-time two-time-scale gain matrix is nonnegative")
  (latexEnv := "lemma")
  (statement := /-- If $\gamma_f, \gamma_g, \ell_{fz}, \ell_{\mathrm{res}}, \ell_{z^\star} \ge 0$
    and $0 \le \delta \le 1$, the gain matrix $M_{n,\delta}$ (\cref{ctds:eq:dt-gain-matrix}) is
    nonnegative (\cref{def:isNonnegative}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(7.38). -/)
  (proof := /-- The entry $1 - \delta(1 - \gamma_f) = (1 - \delta) + \delta \gamma_f$ is
    nonnegative because $\delta \le 1$ and $\delta \gamma_f \ge 0$; the other three entries are
    products of nonnegative numbers. -/)]
theorem isNonnegative_discreteGainMatrix {γ_f γ_g ℓ_fz ℓ_res ℓ_zstar δ : ℝ} {n : ℕ}
    (hγ_f : 0 ≤ γ_f)
    (hγ_g : 0 ≤ γ_g)
    (hℓ_fz : 0 ≤ ℓ_fz)
    (hℓ_res : 0 ≤ ℓ_res)
    (hℓ_zstar : 0 ≤ ℓ_zstar)
    (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ ≤ 1) :
    IsNonnegative (discreteGainMatrix γ_f γ_g ℓ_fz ℓ_res ℓ_zstar δ n) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [discreteGainMatrix, of_apply, cons_val',
    cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Fin.zero_eta, Fin.mk_one]
  · -- `1 - δ (1 - γ_f) = (1 - δ) + δ γ_f`
    nlinarith [mul_nonneg hδ₀ hγ_f]
  all_goals positivity

/-- **Schur condition for the discrete-time gain matrix**: with `0 ≤ γ_f < 1`, `0 ≤ γ_g < 1`,
`n ≥ 1`, `0 < δ ≤ 1` and nonnegative `ℓ_fz`, `ℓ_res`, `ℓ_zstar`, the gain matrix `M_{n,δ}` is
Schur iff `δ γ_gⁿ / (1 - γ_gⁿ) ℓ_zstar ℓ_fz (1 - γ_f + ℓ_res) < 1 - γ_f`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 7.18 (ii). -/
@[blueprint "ctds:thm:dt-two-timescale:ii"
  (title := "Discrete-time two-time-scale interconnection: Schur condition")
  (statement := /-- Let $0 \le \gamma_f < 1$, $0 \le \gamma_g < 1$, $n \ge 1$,
    $0 < \delta \le 1$ and $\ell_{fz}, \ell_{\mathrm{res}}, \ell_{z^\star} \ge 0$.  The gain
    matrix $M_{n,\delta}$ (\cref{ctds:eq:dt-gain-matrix}) is Schur
    (\cref{def:stability-isSchur}) if and only if
    \[
      \frac{\delta \gamma_g^n}{1 - \gamma_g^n}\, \ell_{z^\star} \ell_{fz}
        \bigl(1 - \gamma_f + \ell_{\mathrm{res}}\bigr) < 1 - \gamma_f.
    \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~7.18~(ii). -/)
  (proof := /-- Write $M_{n,\delta} = \begin{bmatrix} a & b \\ c & d \end{bmatrix}$.  It is
    nonnegative (\cref{ctds:eq:dt-gain-matrix:nonnegative}), so by \cref{ctds:ex:2x2-Schur:ii} it
    is Schur if and only if $(1 - a)(1 - d) > bc$ and $a + d < 2$.  Here
    $1 - a = \delta(1 - \gamma_f) > 0$ and $bc \ge 0$, so $(1 - a)(1 - d) > bc$ forces
    $1 - d > 0$; with $a < 1$ this gives $a + d < 2$, and the trace condition is redundant.
    Finally
    \[
      (1 - a)(1 - d) - bc = \delta \Bigl( (1 - \gamma_f)(1 - \gamma_g^n)
        - \delta \gamma_g^n \ell_{z^\star} \ell_{fz} (1 - \gamma_f + \ell_{\mathrm{res}}) \Bigr),
    \]
    and dividing by $\delta (1 - \gamma_g^n) > 0$ (as $n \ge 1$ and $\gamma_g < 1$) turns
    $(1 - a)(1 - d) > bc$ into the stated inequality. -/)]
theorem isSchur_discreteGainMatrix_iff {γ_f γ_g ℓ_fz ℓ_res ℓ_zstar δ : ℝ} {n : ℕ}
    (hγ_f₀ : 0 ≤ γ_f)
    (hγ_f₁ : γ_f < 1)
    (hγ_g₀ : 0 ≤ γ_g)
    (hγ_g₁ : γ_g < 1)
    (hn : 0 < n)
    (hℓ_fz : 0 ≤ ℓ_fz)
    (hℓ_res : 0 ≤ ℓ_res)
    (hℓ_zstar : 0 ≤ ℓ_zstar)
    (hδ₀ : 0 < δ)
    (hδ₁ : δ ≤ 1) :
    IsSchur (discreteGainMatrix γ_f γ_g ℓ_fz ℓ_res ℓ_zstar δ n) ↔
      δ * γ_g ^ n / (1 - γ_g ^ n) * ℓ_zstar * ℓ_fz * (1 - γ_f + ℓ_res) < 1 - γ_f := by
  have hA := isNonnegative_discreteGainMatrix (n := n) hγ_f₀ hγ_g₀ hℓ_fz hℓ_res hℓ_zstar hδ₀.le hδ₁
  unfold discreteGainMatrix at hA ⊢
  rw [isSchur_fin_two_iff_of_isNonnegative hA]
  set g := γ_g ^ n
  have hg : 0 < 1 - g := sub_pos.2 (pow_lt_one₀ hγ_g₀ hγ_g₁ hn.ne')
  -- `(1 - a)(1 - d) - bc = δ ((1 - γ_f)(1 - γ_gⁿ) - δ γ_gⁿ ℓ_zstar ℓ_fz (1 - γ_f + ℓ_res))`
  have hdet : (1 - (1 - δ * (1 - γ_f))) * (1 - g * (1 + δ * ℓ_zstar * ℓ_fz)) -
      δ * ℓ_fz * (δ * g * ℓ_zstar * ℓ_res) =
      δ * ((1 - γ_f) * (1 - g) - δ * g * ℓ_zstar * ℓ_fz * (1 - γ_f + ℓ_res)) := by ring
  rw [show δ * g / (1 - g) * ℓ_zstar * ℓ_fz * (1 - γ_f + ℓ_res) =
      δ * g * ℓ_zstar * ℓ_fz * (1 - γ_f + ℓ_res) / (1 - g) by ring, div_lt_iff₀ hg]
  refine ⟨fun ⟨h, _⟩ => ?_, fun h => ?_⟩
  · -- divide `(1 - a)(1 - d) - bc > 0` by `δ > 0`
    have := pos_of_mul_pos_right (hdet ▸ sub_pos.2 h) hδ₀.le
    linarith
  · have h₁ := sub_pos.1 (hdet ▸ mul_pos hδ₀ (sub_pos.2 h))
    refine ⟨h₁, ?_⟩
    -- `1 - a = δ (1 - γ_f) > 0` and `bc ≥ 0`, so `(1 - a)(1 - d) > bc` forces `d < 1`
    have ha : 0 < 1 - (1 - δ * (1 - γ_f)) := by nlinarith
    have hbc : 0 ≤ δ * ℓ_fz * (δ * g * ℓ_zstar * ℓ_res) := by positivity
    have hd : g * (1 + δ * ℓ_zstar * ℓ_fz) < 1 := by
      by_contra! hd
      nlinarith [mul_nonneg ha.le (sub_nonneg.2 hd)]
    linarith

/-- **Computable Schur condition**: for `n ≥ 1` fast iterations, if `ℓ_zstar ≤ ℓ_gx / (1 - γ_g)`
and `δ γ_gⁿ / (1 - γ_gⁿ) ℓ_fz ℓ_gx (1 - γ_f + ℓ_res) < (1 - γ_f) (1 - γ_g)`, then
`δ γ_gⁿ / (1 - γ_gⁿ) ℓ_zstar ℓ_fz (1 - γ_f + ℓ_res) < 1 - γ_f`.  (No hypothesis on `n` is
needed: for `n = 0` both quotients are `0`, by `x / 0 = 0`.)

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 7.18 (iii). -/
@[blueprint "ctds:thm:dt-two-timescale:iii"
  (title := "Discrete-time two-time-scale interconnection: computable Schur condition")
  (statement := /-- Let $n \ge 1$, $0 \le \gamma_g < 1$, $\gamma_f < 1$, $\delta \ge 0$,
    $\ell_{fz}, \ell_{\mathrm{res}} \ge 0$ and $\ell_{z^\star} \le \ell_{gx} / (1 - \gamma_g)$.
    If
    \[
      \frac{\delta \gamma_g^n}{1 - \gamma_g^n}\, \ell_{fz} \ell_{gx}
        \bigl(1 - \gamma_f + \ell_{\mathrm{res}}\bigr) < (1 - \gamma_f)(1 - \gamma_g),
    \]
    then the Schur condition of \cref{ctds:thm:dt-two-timescale:ii} holds:
    \[
      \frac{\delta \gamma_g^n}{1 - \gamma_g^n}\, \ell_{z^\star} \ell_{fz}
        \bigl(1 - \gamma_f + \ell_{\mathrm{res}}\bigr) < 1 - \gamma_f.
    \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~7.18~(iii). -/)
  (proof := /-- The factor
    $\frac{\delta \gamma_g^n}{1 - \gamma_g^n} \ell_{fz} (1 - \gamma_f + \ell_{\mathrm{res}})$ is
    nonnegative, so the bound on $\ell_{z^\star}$ gives
    \[
      \frac{\delta \gamma_g^n}{1 - \gamma_g^n}\, \ell_{z^\star} \ell_{fz}
        \bigl(1 - \gamma_f + \ell_{\mathrm{res}}\bigr)
      \le \frac{1}{1 - \gamma_g} \cdot \frac{\delta \gamma_g^n}{1 - \gamma_g^n}\,
        \ell_{fz} \ell_{gx} \bigl(1 - \gamma_f + \ell_{\mathrm{res}}\bigr)
      < 1 - \gamma_f. \qedhere
    \] -/)]
theorem discrete_schur_condition_of_computable {γ_f γ_g ℓ_fz ℓ_gx ℓ_res ℓ_zstar δ : ℝ} {n : ℕ}
    (hγ_f : γ_f < 1)
    (hγ_g₀ : 0 ≤ γ_g)
    (hγ_g₁ : γ_g < 1)
    (hℓ_fz : 0 ≤ ℓ_fz)
    (hℓ_res : 0 ≤ ℓ_res)
    (hδ : 0 ≤ δ)
    (hℓ_zstar : ℓ_zstar ≤ ℓ_gx / (1 - γ_g))
    (h : δ * γ_g ^ n / (1 - γ_g ^ n) * ℓ_fz * ℓ_gx * (1 - γ_f + ℓ_res) <
      (1 - γ_f) * (1 - γ_g)) :
    δ * γ_g ^ n / (1 - γ_g ^ n) * ℓ_zstar * ℓ_fz * (1 - γ_f + ℓ_res) < 1 - γ_f := by
  have hK : 0 ≤ δ * γ_g ^ n / (1 - γ_g ^ n) * ℓ_fz * (1 - γ_f + ℓ_res) :=
    mul_nonneg (mul_nonneg (div_nonneg (by positivity)
      (sub_nonneg.2 (pow_le_one₀ hγ_g₀ hγ_g₁.le))) hℓ_fz) (by linarith)
  calc δ * γ_g ^ n / (1 - γ_g ^ n) * ℓ_zstar * ℓ_fz * (1 - γ_f + ℓ_res)
      = δ * γ_g ^ n / (1 - γ_g ^ n) * ℓ_fz * (1 - γ_f + ℓ_res) * ℓ_zstar := by ring
    _ ≤ δ * γ_g ^ n / (1 - γ_g ^ n) * ℓ_fz * (1 - γ_f + ℓ_res) * (ℓ_gx / (1 - γ_g)) :=
        mul_le_mul_of_nonneg_left hℓ_zstar hK
    _ = δ * γ_g ^ n / (1 - γ_g ^ n) * ℓ_fz * ℓ_gx * (1 - γ_f + ℓ_res) / (1 - γ_g) := by ring
    _ < 1 - γ_f := by rwa [div_lt_iff₀ (sub_pos.2 hγ_g₁)]

/-- **Enough fast iterations**: with `δ = 1`, the computable Schur condition holds for every
number `n` of fast iterations with
`n > (log(1 - γ_f) - log(1 - γ_f + ℓ_fz ℓ_gx (1 - γ_f + ℓ_res) / (1 - γ_g))) / log γ_g`.
The threshold is `0` when `γ_g ℓ_fz ℓ_gx = 0`, by the conventions `log 0 = 0` and `x / 0 = 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 7.18 (iii). -/
@[blueprint "ctds:thm:dt-two-timescale:iii:nstar"
  (title := "Discrete-time two-time-scale interconnection: number of fast iterations")
  (statement := /-- Let $\gamma_f < 1$, $0 \le \gamma_g < 1$ and
    $\ell_{fz}, \ell_{gx}, \ell_{\mathrm{res}} \ge 0$, and let
    \[
      n^\star := \frac{\log(1 - \gamma_f) - \log\Bigl(1 - \gamma_f
        + \dfrac{\ell_{fz} \ell_{gx} (1 - \gamma_f + \ell_{\mathrm{res}})}{1 - \gamma_g}\Bigr)}
        {\log \gamma_g},
    \]
    with $n^\star = 0$ when $\gamma_g \ell_{fz} \ell_{gx} = 0$.  Every $n \in \mathbb{N}$ with
    $n > n^\star$ satisfies the condition of \cref{ctds:thm:dt-two-timescale:iii} with
    $\delta = 1$:
    \[
      \frac{\gamma_g^n}{1 - \gamma_g^n}\, \ell_{fz} \ell_{gx}
        \bigl(1 - \gamma_f + \ell_{\mathrm{res}}\bigr) < (1 - \gamma_f)(1 - \gamma_g).
    \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~7.18~(iii). -/)
  (proof := /-- Write $K := \ell_{fz} \ell_{gx} (1 - \gamma_f + \ell_{\mathrm{res}})
    / (1 - \gamma_g) \ge 0$.  If $\gamma_g = 0$ or $K = 0$, then $n^\star = 0$, so $n \ge 1$,
    and the left-hand side is $0 < (1 - \gamma_f)(1 - \gamma_g)$.  Otherwise
    $0 < \gamma_g < 1$, so $\log \gamma_g < 0$, and $K > 0$, so the numerator of $n^\star$ is the
    logarithm of $(1 - \gamma_f) / (1 - \gamma_f + K) < 1$, negative; hence $n^\star > 0$ and
    $n \ge 1$.  Now $n > n^\star$ reads
    $n \log \gamma_g < \log(1 - \gamma_f) - \log(1 - \gamma_f + K)$, that is,
    $\gamma_g^n (1 - \gamma_f + K) < 1 - \gamma_f$.  This is
    $\gamma_g^n K < (1 - \gamma_f)(1 - \gamma_g^n)$; divide by $1 - \gamma_g^n > 0$ (as
    $n \ge 1$) and multiply by $1 - \gamma_g > 0$. -/)]
theorem discrete_computable_condition_of_fast_iterations {γ_f γ_g ℓ_fz ℓ_gx ℓ_res : ℝ} {n : ℕ}
    (hγ_f : γ_f < 1)
    (hγ_g₀ : 0 ≤ γ_g)
    (hγ_g₁ : γ_g < 1)
    (hℓ_fz : 0 ≤ ℓ_fz)
    (hℓ_gx : 0 ≤ ℓ_gx)
    (hℓ_res : 0 ≤ ℓ_res)
    (hn : (Real.log (1 - γ_f) -
        Real.log (1 - γ_f + ℓ_fz * ℓ_gx * (1 - γ_f + ℓ_res) / (1 - γ_g))) / Real.log γ_g < n) :
    γ_g ^ n / (1 - γ_g ^ n) * ℓ_fz * ℓ_gx * (1 - γ_f + ℓ_res) < (1 - γ_f) * (1 - γ_g) := by
  have hf : 0 < 1 - γ_f := sub_pos.2 hγ_f
  have hg : 0 < 1 - γ_g := sub_pos.2 hγ_g₁
  rw [show γ_g ^ n / (1 - γ_g ^ n) * ℓ_fz * ℓ_gx * (1 - γ_f + ℓ_res) =
    γ_g ^ n * (ℓ_fz * ℓ_gx * (1 - γ_f + ℓ_res)) / (1 - γ_g ^ n) by ring]
  set K := ℓ_fz * ℓ_gx * (1 - γ_f + ℓ_res) / (1 - γ_g) with hK_def
  rw [show ℓ_fz * ℓ_gx * (1 - γ_f + ℓ_res) = K * (1 - γ_g) by
    rw [hK_def, div_mul_cancel₀ _ hg.ne']]
  have hK : 0 ≤ K := div_nonneg (mul_nonneg (mul_nonneg hℓ_fz hℓ_gx) (by linarith)) hg.le
  rcases hK.eq_or_lt with hK0 | hKpos
  · -- `K = 0`: the left-hand side vanishes
    rw [← hK0, zero_mul, mul_zero, zero_div]
    exact mul_pos hf hg
  rcases hγ_g₀.eq_or_lt with hg0 | hgpos
  · -- `γ_g = 0`: the threshold is `0`, so `n ≥ 1` and `γ_gⁿ = 0`
    subst hg0
    rw [Real.log_zero, div_zero, Nat.cast_pos] at hn
    rw [zero_pow hn.ne', zero_mul, zero_div]
    exact mul_pos hf hg
  -- `n > n⋆` with `log γ_g < 0` reads `γ_gⁿ (1 - γ_f + K) < 1 - γ_f`
  rw [div_lt_iff_of_neg (Real.log_neg hgpos hγ_g₁)] at hn
  have hlt : γ_g ^ n * (1 - γ_f + K) < 1 - γ_f := by
    rw [← Real.log_lt_log_iff (mul_pos (pow_pos hgpos n) (by linarith)) hf,
      Real.log_mul (pow_pos hgpos n).ne' (by linarith), Real.log_pow]
    linarith
  -- that is `γ_gⁿ K < (1 - γ_f)(1 - γ_gⁿ)`, with `1 - γ_gⁿ > 0`
  have hgn : 0 < 1 - γ_g ^ n := by
    nlinarith [pow_nonneg hγ_g₀ n, mul_nonneg (pow_nonneg hγ_g₀ n) hKpos.le]
  rw [div_lt_iff₀ hgn]
  nlinarith [mul_lt_mul_of_pos_right hlt hg]

/-- **Small relaxation parameter**: with one fast iteration (`n = 1`), the computable Schur
condition holds for every relaxation parameter `δ` with
`δ γ_g ℓ_fz ℓ_gx (1 - γ_f + ℓ_res) < (1 - γ_f) (1 - γ_g)²`, that is (for `0 ≤ γ_g`, `γ_f < 1`
and nonnegative `ℓ`'s), `δ` below the threshold
`(1 - γ_f) (1 - γ_g)² / (γ_g ℓ_fz ℓ_gx (1 - γ_f + ℓ_res))` (no constraint when
`γ_g ℓ_fz ℓ_gx = 0`).

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 7.18 (iii). -/
@[blueprint "ctds:thm:dt-two-timescale:iii:deltastar"
  (title := "Discrete-time two-time-scale interconnection: relaxation parameter")
  (statement := /-- Let $\gamma_g < 1$ and
    \[
      \delta\, \gamma_g \ell_{fz} \ell_{gx} \bigl(1 - \gamma_f + \ell_{\mathrm{res}}\bigr)
        < (1 - \gamma_f)(1 - \gamma_g)^2,
    \]
    which for $0 \le \gamma_g$, $\gamma_f < 1$ and $\ell_{fz}, \ell_{gx}, \ell_{\mathrm{res}} \ge 0$
    (so that the denominator below is nonnegative) is
    $\delta < \delta^\star := (1 - \gamma_f)(1 - \gamma_g)^2 / \bigl(\gamma_g \ell_{fz}
    \ell_{gx} (1 - \gamma_f + \ell_{\mathrm{res}})\bigr)$, with $\delta^\star = +\infty$ when
    the denominator vanishes.  Then the condition of \cref{ctds:thm:dt-two-timescale:iii} holds
    with $n = 1$:
    \[
      \frac{\delta \gamma_g}{1 - \gamma_g}\, \ell_{fz} \ell_{gx}
        \bigl(1 - \gamma_f + \ell_{\mathrm{res}}\bigr) < (1 - \gamma_f)(1 - \gamma_g).
    \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~7.18~(iii). -/)
  (proof := /-- Divide the hypothesis by $1 - \gamma_g > 0$. -/)]
theorem discrete_computable_condition_of_relaxation {γ_f γ_g ℓ_fz ℓ_gx ℓ_res δ : ℝ}
    (hγ_g : γ_g < 1)
    (hδ : δ * γ_g * ℓ_fz * ℓ_gx * (1 - γ_f + ℓ_res) < (1 - γ_f) * (1 - γ_g) ^ 2) :
    δ * γ_g / (1 - γ_g) * ℓ_fz * ℓ_gx * (1 - γ_f + ℓ_res) < (1 - γ_f) * (1 - γ_g) := by
  have hg : 0 < 1 - γ_g := sub_pos.2 hγ_g
  calc δ * γ_g / (1 - γ_g) * ℓ_fz * ℓ_gx * (1 - γ_f + ℓ_res)
      = δ * γ_g * ℓ_fz * ℓ_gx * (1 - γ_f + ℓ_res) / (1 - γ_g) := by ring
    _ < (1 - γ_f) * (1 - γ_g) ^ 2 / (1 - γ_g) := div_lt_div_of_pos_right hδ hg
    _ = (1 - γ_f) * (1 - γ_g) := by field_simp

section DiscreteTwoTimescaleTheorem

variable {X Z Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z] {s : DiscreteSystem (X × Z) Unit Y} {F : X → Z → X} {G : X → Z → Z}
  {zstar : X → Z} {xstar : X} {γ_f γ_g ℓ_fz ℓ_res ℓ_zstar : ℝ≥0} {δ : ℝ} {n : ℕ}
  {x : ℕ → X} {z : ℕ → Z} {I : Set ℕ} {k : ℕ}

omit [NormedSpace ℝ Z] in
/-- **One-step bound on the slow error**: along a trajectory `k ↦ (x(k), z(k))` of the
discrete-time two-time-scale interconnection, with `0 ≤ δ ≤ 1`, every `F(x, ·)` `ℓ_fz`-Lipschitz,
the reduced map `x ↦ F(x, zstar x)` `γ_f`-Lipschitz and `x⋆` its fixed point,
`‖x(k+1) - x⋆‖ ≤ (1 - δ (1 - γ_f)) ‖x(k) - x⋆‖ + δ ℓ_fz ‖z(k) - zstar(x(k))‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (7.43). -/
@[blueprint "ctds:eq:dt-ex-bound"
  (title := "Discrete-time two-time-scale interconnection: bound on the slow error")
  (latexEnv := "lemma")
  (statement := /-- Let $X$ and $Z$ be real normed spaces, $n \in \mathbb{N}$,
    $0 \le \delta \le 1$, $\mathsf{F} : X \times Z \to X$ and $\mathsf{G} : X \times Z \to Z$, and
    let $(x, z)$ be a trajectory (\cref{def:discreteSystem-isTrajectoryOn}) on a set $I$ of
    times of the discrete-time two-time-scale interconnection
    \[
      x(k+1) = (1 - \delta)\, x(k) + \delta\, \mathsf{F}(x(k), z(k)), \qquad
      z(k+1) = \mathsf{G}^n\bigl(x(k+1), z(k)\bigr),
    \]
    where $\mathsf{G}^n(x, \cdot)$ is the $n$-th iterate of $\mathsf{G}(x, \cdot)$.  Let
    $\gamma_f, \ell_{fz} \ge 0$, $z^\star : X \to Z$ and $x^\star \in X$, and assume that
    $\|\mathsf{F}(x, z) - \mathsf{F}(x, z')\| \le \ell_{fz} \|z - z'\|$ for all $x, z, z'$, that
    the reduced map $\mathsf{F}_{\mathrm{red}}(x) := \mathsf{F}(x, z^\star(x))$ is
    $\gamma_f$-Lipschitz, and that $\mathsf{F}_{\mathrm{red}}(x^\star) = x^\star$.  Then for
    every $k \in I$
    \[
      \|x(k+1) - x^\star\| \le \bigl(1 - \delta (1 - \gamma_f)\bigr) \|x(k) - x^\star\|
        + \delta\, \ell_{fz}\, \bigl\|z(k) - z^\star(x(k))\bigr\|.
    \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(7.43). -/)
  (proof := /-- Since $x^\star = \mathsf{F}_{\mathrm{red}}(x^\star)$,
    \[
      x(k+1) - x^\star = (1 - \delta)\bigl(x(k) - x^\star\bigr)
        + \delta \bigl(\mathsf{F}_{\mathrm{red}}(x(k)) - \mathsf{F}_{\mathrm{red}}(x^\star)\bigr)
        + \delta \bigl(\mathsf{F}(x(k), z(k)) - \mathsf{F}(x(k), z^\star(x(k)))\bigr).
    \]
    By the triangle inequality, with $1 - \delta \ge 0$ and $\delta \ge 0$, and the two Lipschitz
    bounds, the norm is at most
    $(1 - \delta) \|x(k) - x^\star\| + \delta \gamma_f \|x(k) - x^\star\|
    + \delta \ell_{fz} \|z(k) - z^\star(x(k))\|$. -/)]
theorem norm_sub_xstar_succ_le
    (hs : ∀ k p, s.F k p () = ((1 - δ) • p.1 + δ • F p.1 p.2,
      (G ((1 - δ) • p.1 + δ • F p.1 p.2))^[n] p.2))
    (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ ≤ 1)
    (hℓ_fz : ∀ x, LipschitzWith ℓ_fz (F x))
    (hf_r : LipschitzWith γ_f (fun x => F x (zstar x)))
    (hxstar : F xstar (zstar xstar) = xstar)
    (hxz : s.IsTrajectoryOn (fun _ => ()) (fun k => (x k, z k)) I)
    (hk : k ∈ I) :
    ‖x (k + 1) - xstar‖ ≤
      (1 - δ * (1 - γ_f)) * ‖x k - xstar‖ + δ * ℓ_fz * ‖z k - zstar (x k)‖ := by
  have hx : x (k + 1) = (1 - δ) • x k + δ • F (x k) (z k) := by
    simpa [hs] using congrArg Prod.fst (hxz k hk)
  calc ‖x (k + 1) - xstar‖
      = ‖(1 - δ) • (x k - xstar) +
          δ • (F (x k) (zstar (x k)) - F xstar (zstar xstar)) +
          δ • (F (x k) (z k) - F (x k) (zstar (x k)))‖ := by
        rw [hx, hxstar]; congr 1; module
    _ ≤ (1 - δ) * ‖x k - xstar‖ + δ * (γ_f * ‖x k - xstar‖) +
          δ * (ℓ_fz * ‖z k - zstar (x k)‖) := by
        refine (norm_add₃_le).trans ?_
        rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hδ₁),
          Real.norm_of_nonneg hδ₀]
        gcongr
        exacts [hf_r.norm_sub_le _ _, (hℓ_fz _).norm_sub_le _ _]
    _ = _ := by ring

omit [NormedSpace ℝ Z] in
/-- **One-step bound on the fast error**: along a trajectory `k ↦ (x(k), z(k))` of the
discrete-time two-time-scale interconnection, with `δ ≥ 0`, every `G(x, ·)` `γ_g`-Lipschitz,
every `F(x, ·)` `ℓ_fz`-Lipschitz, `zstar` an `ℓ_zstar`-Lipschitz map of fixed points of the
`G(x, ·)`, `x ↦ F(x, zstar x) - x` `ℓ_res`-Lipschitz and `x⋆` a fixed point of the reduced map,
`‖z(k+1) - zstar(x(k+1))‖ ≤ δ γ_gⁿ ℓ_zstar ℓ_res ‖x(k) - x⋆‖ +
γ_gⁿ (1 + δ ℓ_zstar ℓ_fz) ‖z(k) - zstar(x(k))‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (7.44). -/
@[blueprint "ctds:eq:dt-ez-bound"
  (title := "Discrete-time two-time-scale interconnection: bound on the fast error")
  (latexEnv := "lemma")
  (statement := /-- Let $X$, $Z$, $n$, $\mathsf{F}$, $\mathsf{G}$, the interconnection and the
    trajectory $(x, z)$ on $I$ be as in \cref{ctds:eq:dt-ex-bound}, but with $\delta \ge 0$ in
    place of $0 \le \delta \le 1$.  Let $\ell_{fz}, \gamma_g, \ell_{z^\star}, \ell_{\mathrm{res}}
    \ge 0$, $z^\star : X \to Z$ and $x^\star \in X$, and assume
    that every $\mathsf{G}(x, \cdot)$ is $\gamma_g$-Lipschitz, that
    $\|\mathsf{F}(x, z) - \mathsf{F}(x, z')\| \le \ell_{fz} \|z - z'\|$ for all $x, z, z'$, that
    $z^\star$ is $\ell_{z^\star}$-Lipschitz with $\mathsf{G}(x, z^\star(x)) = z^\star(x)$ for
    every $x$, that $\mathsf{F}_{\mathrm{red}} - \mathrm{id}$ is
    $\ell_{\mathrm{res}}$-Lipschitz, and that $\mathsf{F}_{\mathrm{red}}(x^\star) = x^\star$.
    Then for every $k \in I$
    \[
      \bigl\|z(k+1) - z^\star(x(k+1))\bigr\|
      \le \delta \gamma_g^n \ell_{z^\star} \ell_{\mathrm{res}}\, \|x(k) - x^\star\|
        + \gamma_g^n \bigl(1 + \delta \ell_{z^\star} \ell_{fz}\bigr)
          \bigl\|z(k) - z^\star(x(k))\bigr\|.
    \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(7.44). -/)
  (proof := /-- Write $x' = x(k+1)$.  The point $z^\star(x')$ is a fixed point of
    $\mathsf{G}(x', \cdot)$, hence of its $n$-th iterate, which is $\gamma_g^n$-Lipschitz.  So
    \[
      \bigl\|z(k+1) - z^\star(x')\bigr\|
      = \bigl\|\mathsf{G}^n(x', z(k)) - \mathsf{G}^n(x', z^\star(x'))\bigr\|
      \le \gamma_g^n \bigl(\|z(k) - z^\star(x(k))\| + \ell_{z^\star} \|x(k) - x'\|\bigr),
    \]
    by the triangle inequality and the Lipschitz bound on $z^\star$.  Since
    $\mathsf{F}_{\mathrm{red}}(x^\star) = x^\star$, the step of the slow state is
    \[
      x' - x(k) = \delta \bigl(\mathsf{F}(x(k), z(k)) - \mathsf{F}(x(k), z^\star(x(k)))\bigr)
        + \delta \Bigl(\bigl(\mathsf{F}_{\mathrm{red}}(x(k)) - x(k)\bigr)
          - \bigl(\mathsf{F}_{\mathrm{red}}(x^\star) - x^\star\bigr)\Bigr),
    \]
    so $\|x' - x(k)\| \le \delta \ell_{\mathrm{res}} \|x(k) - x^\star\|
    + \delta \ell_{fz} \|z(k) - z^\star(x(k))\|$, as $\delta \ge 0$.  Substitute. -/)]
theorem norm_sub_zstar_succ_le
    (hs : ∀ k p, s.F k p () = ((1 - δ) • p.1 + δ • F p.1 p.2,
      (G ((1 - δ) • p.1 + δ • F p.1 p.2))^[n] p.2))
    (hδ₀ : 0 ≤ δ)
    (hG : ∀ x, LipschitzWith γ_g (G x))
    (hℓ_fz : ∀ x, LipschitzWith ℓ_fz (F x))
    (hzstar : ∀ x, G x (zstar x) = zstar x)
    (hℓ_zstar : LipschitzWith ℓ_zstar zstar)
    (hℓ_res : LipschitzWith ℓ_res (fun x => F x (zstar x) - x))
    (hxstar : F xstar (zstar xstar) = xstar)
    (hxz : s.IsTrajectoryOn (fun _ => ()) (fun k => (x k, z k)) I)
    (hk : k ∈ I) :
    ‖z (k + 1) - zstar (x (k + 1))‖ ≤
      δ * γ_g ^ n * ℓ_zstar * ℓ_res * ‖x k - xstar‖ +
        γ_g ^ n * (1 + δ * ℓ_zstar * ℓ_fz) * ‖z k - zstar (x k)‖ := by
  have hxz' := hxz k hk
  simp only [DiscreteSystem.vectorField_apply, hs, Prod.mk.injEq] at hxz'
  obtain ⟨hx, hz⟩ := hxz'
  rw [← hx] at hz
  -- the slow step, `x(k+1) - x(k) = δ (F(x, z) - F(x, zstar x)) + δ (h(x) - h(x⋆))` with
  -- `h = f_r - id`
  have hstep : ‖x (k + 1) - x k‖ ≤
      δ * ℓ_res * ‖x k - xstar‖ + δ * ℓ_fz * ‖z k - zstar (x k)‖ :=
    calc ‖x (k + 1) - x k‖
        = ‖δ • (F (x k) (z k) - F (x k) (zstar (x k))) +
            δ • ((F (x k) (zstar (x k)) - x k) - (F xstar (zstar xstar) - xstar))‖ := by
          rw [hx, hxstar]; congr 1; module
      _ ≤ δ * (ℓ_fz * ‖z k - zstar (x k)‖) + δ * (ℓ_res * ‖x k - xstar‖) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hδ₀]
          gcongr
          exacts [(hℓ_fz _).norm_sub_le _ _, hℓ_res.norm_sub_le _ _]
      _ = _ := by ring
  -- `zstar(x(k+1))` is a fixed point of the `γ_gⁿ`-Lipschitz map `G(x(k+1), ·)^[n]`
  calc ‖z (k + 1) - zstar (x (k + 1))‖
      = ‖(G (x (k + 1)))^[n] (z k) - (G (x (k + 1)))^[n] (zstar (x (k + 1)))‖ := by
        rw [hz, ((Function.IsFixedPt.iterate (hzstar (x (k + 1))) n)).eq]
    _ ≤ γ_g ^ n * ‖z k - zstar (x (k + 1))‖ := by
        simpa using ((hG _).iterate n).norm_sub_le _ _
    _ ≤ γ_g ^ n * (‖z k - zstar (x k)‖ + ℓ_zstar * ‖x (k + 1) - x k‖) := by
        gcongr
        refine (norm_sub_le_norm_sub_add_norm_sub _ (zstar (x k)) _).trans ?_
        rw [norm_sub_rev (x (k + 1))]
        gcongr
        exact hℓ_zstar.norm_sub_le _ _
    _ ≤ γ_g ^ n * (‖z k - zstar (x k)‖ +
          ℓ_zstar * (δ * ℓ_res * ‖x k - xstar‖ + δ * ℓ_fz * ‖z k - zstar (x k)‖)) := by
        gcongr
    _ = _ := by ring

omit [NormedSpace ℝ Z] in
open scoped Matrix.Norms.Operator in
/-- **The Discrete-time Two-Time-Scale Interconnection Theorem, exponential stability**: if
`0 ≤ δ ≤ 1`, every `G(x, ·)` is `γ_g`-Lipschitz, every `F(x, ·)` is `ℓ_fz`-Lipschitz, `zstar` is
an `ℓ_zstar`-Lipschitz map of fixed points of the `G(x, ·)`, the reduced map `x ↦ F(x, zstar x)`
is `γ_f`-Lipschitz, `x ↦ F(x, zstar x) - x` is `ℓ_res`-Lipschitz and `x⋆` is a fixed point of the
reduced map, then `(x⋆, zstar x⋆)` is globally exponentially stable with every factor
`q > ρ(M_{n,δ})`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 7.18 (i). -/
@[blueprint "ctds:thm:dt-two-timescale:i"
  (title := "Discrete-time Two-Time-Scale Interconnection Theorem: exponential stability")
  (statement := /-- Let $X$ and $Z$ be real normed spaces, $n \in \mathbb{N}$,
    $0 \le \delta \le 1$, $\mathsf{F} : X \times Z \to X$ and $\mathsf{G} : X \times Z \to Z$,
    and consider the discrete-time two-time-scale interconnection
    $x(k+1) = (1 - \delta)\, x(k) + \delta\, \mathsf{F}(x(k), z(k))$,
    $z(k+1) = \mathsf{G}^n(x(k+1), z(k))$ on $X \times Z$.  Let
    $\gamma_f, \gamma_g, \ell_{fz}, \ell_{z^\star}, \ell_{\mathrm{res}} \ge 0$ and assume
    \begin{enumerate}
    \item[(B1-DT)] every $\mathsf{G}(x, \cdot)$ is $\gamma_g$-Lipschitz;
    \item[(B2-DT)] $\|\mathsf{F}(x, z) - \mathsf{F}(x, z')\| \le \ell_{fz} \|z - z'\|$ for all
      $x \in X$ and $z, z' \in Z$;
    \item[(B3-DT)] the reduced map $\mathsf{F}_{\mathrm{red}}(x) := \mathsf{F}(x, z^\star(x))$
      is $\gamma_f$-Lipschitz,
    \end{enumerate}
    where $z^\star : X \to Z$ is $\ell_{z^\star}$-Lipschitz with
    $\mathsf{G}(x, z^\star(x)) = z^\star(x)$ for every $x$; let
    $\mathsf{F}_{\mathrm{red}} - \mathrm{id}$ be $\ell_{\mathrm{res}}$-Lipschitz and
    $\mathsf{F}_{\mathrm{red}}(x^\star) = x^\star$.  Then, for every
    $q > \rho(M_{n,\delta})$, with the gain matrix $M_{n,\delta}$
    (\cref{ctds:eq:dt-gain-matrix}) and its spectral radius
    (\cref{ctds:sec:spectral:spectral-radius}), the equilibrium $(x^\star, z^\star(x^\star))$
    is globally exponentially stable with factor $q$
    (\cref{def:discreteSystem-globallyExponentiallyStableWithFactor}).  In particular, if
    $M_{n,\delta}$ is Schur, it is globally exponentially stable with any factor
    $q \in (\rho(M_{n,\delta}), 1)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~7.18~(i). -/)
  (proof := /-- Write $M = M_{n,\delta}$ and $p^\star = (x^\star, z^\star(x^\star))$.  By
    \cref{thm:exists-norm-pow-le-of-realSpectralRadius-lt} there is $C$ with
    $\|M^m\|_\infty \le C q^m$ for all $m$; as $q > \rho(M) \ge 0$, we may take $C \ge 1$.

    Let $(x, z)$ be a trajectory on $[k_0, \infty)$, with error vector
    $e(k) = (e_x(k), e_z(k))$, $e_x = \|x - x^\star\|$, $e_z = \|z - z^\star(x)\|$.  By
    \cref{ctds:eq:dt-ex-bound} and \cref{ctds:eq:dt-ez-bound}, $e(k+1) \le M e(k)$
    componentwise for $k \ge k_0$.  The matrix $M$ is nonnegative
    (\cref{ctds:eq:dt-gain-matrix:nonnegative}), so the discrete comparison
    (\cref{lem:isNonnegative-le-pow-mulVec}), applied to $m \mapsto e(k_0 + m)$, gives
    $0 \le e(k_0 + m) \le M^m e(k_0)$.  Hence
    $\max\bigl(e_x, e_z\bigr)(k_0 + m) \le \|M^m e(k_0)\|_\infty
    \le C q^m \max\bigl(e_x, e_z\bigr)(k_0)$.  Since $z^\star$ is $\ell_{z^\star}$-Lipschitz,
    $\|z(k) - z^\star(x^\star)\| \le e_z(k) + \ell_{z^\star} e_x(k)$ and
    $e_z(k_0) \le \|z(k_0) - z^\star(x^\star)\| + \ell_{z^\star} e_x(k_0)$.  With the max norm of
    $X \times Z$,
    \[
      \|(x(k), z(k)) - p^\star\| \le C (1 + \ell_{z^\star})^2\, q^{k - k_0}\,
        \|(x(k_0), z(k_0)) - p^\star\|, \qquad k \ge k_0. \qedhere
    \] -/)]
theorem discrete_globallyExponentiallyStableWithFactor
    (hs : ∀ k p, s.F k p () = ((1 - δ) • p.1 + δ • F p.1 p.2,
      (G ((1 - δ) • p.1 + δ • F p.1 p.2))^[n] p.2))
    (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ ≤ 1)
    (hG : ∀ x, LipschitzWith γ_g (G x))
    (hℓ_fz : ∀ x, LipschitzWith ℓ_fz (F x))
    (hzstar : ∀ x, G x (zstar x) = zstar x)
    (hℓ_zstar : LipschitzWith ℓ_zstar zstar)
    (hf_r : LipschitzWith γ_f (fun x => F x (zstar x)))
    (hℓ_res : LipschitzWith ℓ_res (fun x => F x (zstar x) - x))
    (hxstar : F xstar (zstar xstar) = xstar)
    {q : ℝ}
    (hq : (discreteGainMatrix γ_f γ_g ℓ_fz ℓ_res ℓ_zstar δ n).realSpectralRadius < q) :
    s.GloballyExponentiallyStableWithFactor (xstar, zstar xstar) q := by
  set M := discreteGainMatrix γ_f γ_g ℓ_fz ℓ_res ℓ_zstar δ n
  -- `‖Mᵐ‖∞ ≤ C qᵐ` for all `m`, as `ρ(M) < q`; we may take `C ≥ 1`
  obtain ⟨C, hC⟩ := M.exists_norm_pow_le_of_realSpectralRadius_lt hq
  have hq0 : 0 < q := M.realSpectralRadius_nonneg.trans_lt hq
  refine ⟨max C 1 * (1 + ℓ_zstar) ^ 2, by positivity, fun k₀ p hp _ k hk => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  set d := ‖p k₀ - (xstar, zstar xstar)‖
  set e : ℕ → Fin 2 → ℝ := fun m =>
    ![‖(p (k₀ + m)).1 - xstar‖, ‖(p (k₀ + m)).2 - zstar (p (k₀ + m)).1‖]
  -- the comparison of the errors, `e(m) ≤ Mᵐ e(0)`: the one-step bounds are the rows of
  -- `e(m + 1) ≤ M e(m)`, and `M` is nonnegative
  have hstep (m : ℕ) : e (m + 1) ≤ M *ᵥ e m := by
    have hm : k₀ + m ∈ Ici k₀ := Nat.le_add_right _ _
    intro i
    fin_cases i
    · -- first row: the bound on the slow error
      simp only [M, e, discreteGainMatrix, mulVec, dotProduct, Fin.sum_univ_two, of_apply,
        cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Fin.zero_eta]
      exact norm_sub_xstar_succ_le (x := fun k => (p k).1) (z := fun k => (p k).2) hs hδ₀ hδ₁
        hℓ_fz hf_r hxstar hp hm
    · -- second row: the bound on the fast error
      simp only [M, e, discreteGainMatrix, mulVec, dotProduct, Fin.sum_univ_two, of_apply,
        cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Fin.mk_one]
      exact norm_sub_zstar_succ_le (x := fun k => (p k).1) (z := fun k => (p k).2) hs hδ₀ hG
        hℓ_fz hzstar hℓ_zstar hℓ_res hxstar hp hm
  have hcmp := (isNonnegative_discreteGainMatrix γ_f.2 γ_g.2 ℓ_fz.2 ℓ_res.2 ℓ_zstar.2 hδ₀
    hδ₁).le_pow_mulVec_of_succ_le_mulVec hstep m
  -- the errors at `k₀`, from the state: `‖e(0)‖∞ ≤ (1 + ℓ_zstar) d`
  obtain ⟨hx₀, hz₀⟩ := errors_le_norm_sub_equilibrium hℓ_zstar (p k₀)
  have he₀ : ‖e 0‖ ≤ (1 + ℓ_zstar) * d := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    fin_cases i
    · simpa [e] using hx₀.trans (le_mul_of_one_le_left (norm_nonneg _) (by simp))
    · simpa [e] using hz₀
  -- each component of `Mᵐ e(0)` is at most `‖Mᵐ‖∞ ‖e(0)‖∞ ≤ B`
  set B := max C 1 * q ^ m * ((1 + ℓ_zstar) * d)
  have hB (i : Fin 2) : (M ^ m *ᵥ e 0) i ≤ B :=
    calc (M ^ m *ᵥ e 0) i ≤ ‖M ^ m *ᵥ e 0‖ :=
          (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm _ i))
      _ ≤ ‖M ^ m‖ * ‖e 0‖ := Matrix.linfty_opNorm_mulVec _ _
      _ ≤ B := mul_le_mul ((hC m).trans (by gcongr; exact le_max_left _ _)) he₀
          (norm_nonneg _) (by positivity)
  -- back to the state
  calc ‖p (k₀ + m) - (xstar, zstar xstar)‖
      ≤ (1 + ℓ_zstar) * B := norm_sub_equilibrium_le_of_errors_le hℓ_zstar
        ((hcmp 0).trans (hB 0)) ((hcmp 1).trans (hB 1))
    _ = max C 1 * (1 + ℓ_zstar) ^ 2 * d * q ^ m := by ring

end DiscreteTwoTimescaleTheorem

/-- **Schur condition for the other update order**: if the fast iterations use the previous slow
state, `z(k+1) = G(x(k), ·)^[n] (z(k))`, the second row of the gain matrix becomes
`(δ ℓ_zstar ℓ_res, γ_gⁿ + δ ℓ_zstar ℓ_fz)`; with `0 ≤ γ_f < 1`, `0 ≤ γ_g < 1`, `n ≥ 1`,
`0 < δ ≤ 1` and nonnegative `ℓ_fz`, `ℓ_res`, `ℓ_zstar`, that matrix is Schur iff
`δ / (1 - γ_gⁿ) ℓ_zstar ℓ_fz (1 - γ_f + ℓ_res) < 1 - γ_f`: the Schur condition of
`TwoTimescale.isSchur_discreteGainMatrix_iff` with `δ γ_gⁿ / (1 - γ_gⁿ)` replaced by
`δ / (1 - γ_gⁿ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 7.19. -/
@[blueprint "ctds:rem:dt-update-order"
  (title := "Discrete-time two-time-scale interconnection: the other update order")
  (statement := /-- Let $0 \le \gamma_f < 1$, $0 \le \gamma_g < 1$, $n \ge 1$,
    $0 < \delta \le 1$ and $\ell_{fz}, \ell_{\mathrm{res}}, \ell_{z^\star} \ge 0$.  The gain
    matrix of the interconnection whose fast iterations use the previous slow state,
    $z(k+1) = \mathsf{G}^n(x(k), z(k))$,
    \[
      M'_{n,\delta} :=
      \begin{bmatrix}
        1 - \delta (1 - \gamma_f) & \delta \ell_{fz} \\
        \delta \ell_{z^\star} \ell_{\mathrm{res}} & \gamma_g^n + \delta \ell_{z^\star} \ell_{fz}
      \end{bmatrix},
    \]
    is Schur (\cref{def:stability-isSchur}) if and only if
    \[
      \frac{\delta}{1 - \gamma_g^n}\, \ell_{z^\star} \ell_{fz}
        \bigl(1 - \gamma_f + \ell_{\mathrm{res}}\bigr) < 1 - \gamma_f,
    \]
    the condition of \cref{ctds:thm:dt-two-timescale:ii} with
    $\delta \gamma_g^n / (1 - \gamma_g^n)$ replaced by $\delta / (1 - \gamma_g^n)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~7.19. -/)
  (proof := /-- As for \cref{ctds:thm:dt-two-timescale:ii}.  Write
    $M'_{n,\delta} = \begin{bmatrix} a & b \\ c & d \end{bmatrix}$.  Its entries are nonnegative
    ($a = (1 - \delta) + \delta \gamma_f$), so by \cref{ctds:ex:2x2-Schur:ii} it is Schur if
    and only if $(1 - a)(1 - d) > bc$ and $a + d < 2$.  Here $1 - a = \delta (1 - \gamma_f) > 0$
    and $bc \ge 0$, so $(1 - a)(1 - d) > bc$ forces $d < 1$, and with $a < 1$ the trace
    condition follows.  Finally
    \[
      (1 - a)(1 - d) - bc = \delta \Bigl( (1 - \gamma_f)(1 - \gamma_g^n)
        - \delta \ell_{z^\star} \ell_{fz} (1 - \gamma_f + \ell_{\mathrm{res}}) \Bigr),
    \]
    and dividing by $\delta (1 - \gamma_g^n) > 0$ turns $(1 - a)(1 - d) > bc$ into the stated
    inequality. -/)]
theorem isSchur_updateOrder_iff {γ_f γ_g ℓ_fz ℓ_res ℓ_zstar δ : ℝ} {n : ℕ}
    (hγ_f₀ : 0 ≤ γ_f)
    (hγ_f₁ : γ_f < 1)
    (hγ_g₀ : 0 ≤ γ_g)
    (hγ_g₁ : γ_g < 1)
    (hn : 0 < n)
    (hℓ_fz : 0 ≤ ℓ_fz)
    (hℓ_res : 0 ≤ ℓ_res)
    (hℓ_zstar : 0 ≤ ℓ_zstar)
    (hδ₀ : 0 < δ)
    (hδ₁ : δ ≤ 1) :
    IsSchur !![1 - δ * (1 - γ_f), δ * ℓ_fz;
      δ * ℓ_zstar * ℓ_res, γ_g ^ n + δ * ℓ_zstar * ℓ_fz] ↔
      δ / (1 - γ_g ^ n) * ℓ_zstar * ℓ_fz * (1 - γ_f + ℓ_res) < 1 - γ_f := by
  set g := γ_g ^ n
  have hg₀ : 0 ≤ g := pow_nonneg hγ_g₀ n
  have hg : 0 < 1 - g := sub_pos.2 (pow_lt_one₀ hγ_g₀ hγ_g₁ hn.ne')
  -- the entries are nonnegative, with `1 - δ (1 - γ_f) = (1 - δ) + δ γ_f`
  have hA : IsNonnegative !![1 - δ * (1 - γ_f), δ * ℓ_fz; δ * ℓ_zstar * ℓ_res,
      g + δ * ℓ_zstar * ℓ_fz] := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [of_apply, cons_val', cons_val_zero, cons_val_one,
      empty_val', cons_val_fin_one, Fin.zero_eta, Fin.mk_one]
    · nlinarith [mul_nonneg hδ₀.le hγ_f₀]
    all_goals positivity
  rw [isSchur_fin_two_iff_of_isNonnegative hA]
  -- `(1 - a)(1 - d) - bc = δ ((1 - γ_f)(1 - γ_gⁿ) - δ ℓ_zstar ℓ_fz (1 - γ_f + ℓ_res))`
  have hdet : (1 - (1 - δ * (1 - γ_f))) * (1 - (g + δ * ℓ_zstar * ℓ_fz)) -
      δ * ℓ_fz * (δ * ℓ_zstar * ℓ_res) =
      δ * ((1 - γ_f) * (1 - g) - δ * ℓ_zstar * ℓ_fz * (1 - γ_f + ℓ_res)) := by ring
  rw [show δ / (1 - g) * ℓ_zstar * ℓ_fz * (1 - γ_f + ℓ_res) =
      δ * ℓ_zstar * ℓ_fz * (1 - γ_f + ℓ_res) / (1 - g) by ring, div_lt_iff₀ hg]
  refine ⟨fun ⟨h, _⟩ => ?_, fun h => ?_⟩
  · -- divide `(1 - a)(1 - d) - bc > 0` by `δ > 0`
    have := pos_of_mul_pos_right (hdet ▸ sub_pos.2 h) hδ₀.le
    linarith
  · have h₁ := sub_pos.1 (hdet ▸ mul_pos hδ₀ (sub_pos.2 h))
    refine ⟨h₁, ?_⟩
    -- `1 - a = δ (1 - γ_f) > 0` and `bc ≥ 0`, so `(1 - a)(1 - d) > bc` forces `d < 1`
    have ha : 0 < 1 - (1 - δ * (1 - γ_f)) := by nlinarith
    have hbc : 0 ≤ δ * ℓ_fz * (δ * ℓ_zstar * ℓ_res) := by positivity
    have hd : g + δ * ℓ_zstar * ℓ_fz < 1 := by
      by_contra! hd
      nlinarith [mul_nonneg ha.le (sub_nonneg.2 hd)]
    linarith

/-! ## Applications -/

/-! ### Online feedback optimization -/

namespace OnlineFeedbackOptimization

open InnerProductSpace
open scoped Gradient RealInnerProductSpace

variable {U Z W Y : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {A : Z →L[ℝ] Z} {B : U →L[ℝ] Z} {E : W →L[ℝ] Z} {Z_u : U →L[ℝ] Z} {Z_w : W →L[ℝ] Z} {w : W}
  {φ : U → ℝ} {ψ : Z → ℝ}

/-- **The reduced field of online feedback optimization is a negative gradient**: for
differentiable `φ` and `ψ`, the reduced vector field `u ↦ -∇φ(u) - Z_uᵀ ∇ψ(Z_u u + Z_w w)` is
the negative gradient of the composite objective `u ↦ φ(u) + ψ(Z_u u + Z_w w)`.  Here
`Z_uᵀ ∇ψ(z)` is `(toDual ℝ U).symm ((fderiv ℝ ψ z).comp Z_u)`, the vector of `U` that represents
the linear functional `v ↦ Dψ(z) (Z_u v)`; it needs no inner product on `Z`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 7.5.1. -/
@[blueprint "ctds:sec:OFO:reduced-gradient"
  (title := "Online feedback optimization: the reduced field is a negative gradient")
  (latexEnv := "lemma")
  (statement := /-- Let $U$ be a finite-dimensional real inner product space, $Z$ and $W$ real
    normed spaces, $Z_u : U \to Z$ and $Z_w : W \to Z$ bounded linear maps, $w \in W$, and
    $\phi : U \to \mathbb{R}$, $\psi : Z \to \mathbb{R}$ differentiable.  For $z \in Z$ let
    $Z_u^\top \nabla\psi(z) \in U$ be the vector that represents the linear functional
    $v \mapsto D\psi(z)\, Z_u v$; only the inner product of $U$ enters, so on
    $Z = \mathbb{R}^{n_z}$ with any norm it is the transpose of $Z_u$ applied to the vector of
    partial derivatives of $\psi$.  Then for every $u \in U$
    \[
      -\nabla\phi(u) - Z_u^\top \nabla\psi(Z_u u + Z_w w)
        = -\nabla\bigl(\phi + \psi(Z_u\,\cdot + Z_w w)\bigr)(u).
    \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~7.5.1. -/)
  (proof := /-- By the chain rule, the derivative of $u \mapsto \psi(Z_u u + Z_w w)$ at $u$ is
    $D\psi(Z_u u + Z_w w) \circ Z_u$, and the vector that represents it is
    $Z_u^\top \nabla\psi(Z_u u + Z_w w)$.  The gradient of a sum is the sum of the gradients. -/)]
theorem reducedField_eq_neg_gradient
    (hφ : Differentiable ℝ φ)
    (hψ : Differentiable ℝ ψ)
    (u : U) :
    -∇ φ u - (toDual ℝ U).symm ((fderiv ℝ ψ (Z_u u + Z_w w)).comp Z_u) =
      -∇ (fun u => φ u + ψ (Z_u u + Z_w w)) u := by
  -- the chain rule for `u ↦ ψ(Z_u u + Z_w w)`, and the gradient of a sum
  have hcomp : HasFDerivAt (fun u => ψ (Z_u u + Z_w w))
      ((fderiv ℝ ψ (Z_u u + Z_w w)).comp Z_u) u :=
    (hψ _).hasFDerivAt.comp u (Z_u.hasFDerivAt.add_const (Z_w w))
  have hJ : HasFDerivAt (fun u => φ u + ψ (Z_u u + Z_w w))
      (fderiv ℝ φ u + (fderiv ℝ ψ (Z_u u + Z_w w)).comp Z_u) u :=
    (hφ u).hasFDerivAt.add hcomp
  simp only [gradient, hJ.fderiv, map_add, neg_add']

omit [FiniteDimensional ℝ U] in
/-- The composite objective `u ↦ φ(u) + ψ(Z_u u + Z_w w)` of a `ν`-strongly convex `φ` and a
convex `ψ` is `ν`-strongly convex. -/
private lemma strongConvexOn_objective {ν : ℝ}
    (hφ : StrongConvexOn univ ν φ)
    (hψ : ConvexOn ℝ univ ψ) :
    StrongConvexOn univ ν fun u => φ u + ψ (Z_u u + Z_w w) := by
  -- `ψ` composed with the affine map `u ↦ Z_u u + Z_w w` is convex
  have h := hψ.comp_affineMap (Z_u.toLinearMap.toAffineMap + AffineMap.const ℝ U (Z_w w))
  rw [preimage_univ] at h
  have hJ := hφ.add (uniformConvexOn_zero.2 h)
  rw [add_zero] at hJ
  exact hJ

/-- **The reduced field of online feedback optimization is strongly contracting**: if `φ` is
`ν`-strongly convex and `ψ` convex, both differentiable, the reduced vector field
`u ↦ -∇φ(u) - Z_uᵀ ∇ψ(Z_u u + Z_w w)` satisfies `osL ≤ -ν`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 7.5.1. -/
@[blueprint "ctds:sec:OFO:reduced-contract"
  (title := "Online feedback optimization: the reduced field is strongly contracting")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:sec:OFO:reduced-gradient}, let $\phi$ be
    $\nu$-strongly convex and $\psi$ convex.  Then the reduced vector field
    $\mathsf{F}_{\mathrm{red}}(u) = -\nabla\phi(u) - Z_u^\top \nabla\psi(Z_u u + Z_w w)$ satisfies
    $\operatorname{osL}(\mathsf{F}_{\mathrm{red}}) \le -\nu$ (\cref{def:oneSidedLipschitz}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~7.5.1. -/)
  (proof := /-- The composite objective $J(u) = \phi(u) + \psi(Z_u u + Z_w w)$ is the sum of the
    $\nu$-strongly convex $\phi$ and of $\psi$ composed with an affine map, which is convex; so
    $J$ is $\nu$-strongly convex, and it is differentiable.  By
    \cref{ctds:sec:OFO:reduced-gradient}, $\mathsf{F}_{\mathrm{red}} = -\nabla J$, and
    $\operatorname{osL}(-\nabla J) \le -\nu$ by
    \cref{thm:strongConvexOn-oneSidedLipschitz-neg-gradient-le}. -/)]
theorem oneSidedLipschitz_reducedField_le {ν : ℝ}
    (hφ : StrongConvexOn univ ν φ)
    (hψ : ConvexOn ℝ univ ψ)
    (hφd : Differentiable ℝ φ)
    (hψd : Differentiable ℝ ψ) :
    osL (fun u => -∇ φ u - (toDual ℝ U).symm ((fderiv ℝ ψ (Z_u u + Z_w w)).comp Z_u)) ≤
      ((-ν : ℝ) : EReal) := by
  -- the reduced field is `-∇J` for the `ν`-strongly convex objective `J`
  have hJd : Differentiable ℝ fun u => φ u + ψ (Z_u u + Z_w w) :=
    hφd.add (hψd.comp (Z_u.differentiable.add_const _))
  simp_rw [reducedField_eq_neg_gradient hφd hψd]
  exact (strongConvexOn_objective hφ hψ).oneSidedLipschitz_neg_gradient_le fun u _ => hJd u

/-- **The optimization problem of online feedback optimization has a unique minimizer**: if `φ`
is `ν`-strongly convex with `ν > 0` and `ψ` convex, both differentiable, the composite objective
`u ↦ φ(u) + ψ(Z_u u + Z_w w)` has exactly one minimizer `u⋆(w)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 7.9. -/
@[blueprint "ctds:cor:OFO:minimizer"
  (title := "Online feedback optimization: the unique minimizer")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:sec:OFO:reduced-gradient}, let $\phi$ be
    $\nu$-strongly convex with $\nu > 0$ and $\psi$ convex.  Then the problem
    \[
      \operatorname{argmin}_{\bar u \in U} \; \phi(\bar u) + \psi(Z_u \bar u + Z_w w)
    \]
    has exactly one solution $u^\star(w)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~7.9. -/)
  (proof := /-- The composite objective $J$ is differentiable and $\nu$-strongly convex (proof
    of \cref{ctds:sec:OFO:reduced-contract}), so it has exactly one minimizer by
    \cref{lem:strongConvexOn-existsUnique-isMinOn}. -/)]
theorem existsUnique_isMinOn {ν : ℝ}
    (hφ : StrongConvexOn univ ν φ)
    (hν : 0 < ν)
    (hψ : ConvexOn ℝ univ ψ)
    (hφd : Differentiable ℝ φ)
    (hψd : Differentiable ℝ ψ) :
    ∃! ustar, IsMinOn (fun u => φ u + ψ (Z_u u + Z_w w)) univ ustar := by
  exact (strongConvexOn_objective hφ hψ).existsUnique_isMinOn hν
    (hφd.add (hψd.comp (Z_u.differentiable.add_const _)))

/-- **Global exponential stability of online feedback optimization, with rate**: consider the
closed loop `u̇ = -∇φ(u) - Z_uᵀ ∇ψ(z)`, `ε ż = A z + B u + E w` with `ε > 0`, where `A Z_u = -B`
and `A Z_w = -E`.  Assume that `μ(A) ≤ -c_g`, that `z ↦ Z_uᵀ ∇ψ(z)` is `ℓ_fz`-Lipschitz, that `φ`
is `ν`-strongly convex and `ψ` convex, both differentiable, and that the reduced field is
`ℓ_fred`-Lipschitz.  Let `u⋆` minimize `u ↦ φ(u) + ψ(Z_u u + Z_w w)`.  Then
`(u⋆, Z_u u⋆ + Z_w w)` is globally exponentially stable with every rate `c < -α(M_ε)`, where
`M_ε` is the gain matrix with `c_fred = ν` and `ℓ_zstar = ‖Z_u‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 7.9. -/
@[blueprint "ctds:cor:OFO:rate"
  (title := "Online feedback optimization: exponential stability with rate")
  (statement := /-- Let $U$ be a finite-dimensional real inner product space, $Z$ a
    finite-dimensional real normed space and $W$ a real normed space; let $A : Z \to Z$,
    $B : U \to Z$, $E : W \to Z$, $Z_u : U \to Z$ and $Z_w : W \to Z$ be linear with
    $A Z_u = -B$ and $A Z_w = -E$, and let $w \in W$, $\varepsilon > 0$ and
    $c_{\mathsf{G}}, \nu, \ell_{\mathsf{F},z}, \ell_{\mathsf{F}_{\mathrm{red}}} \ge 0$.  With
    $Z_u^\top \nabla\psi$ as in \cref{ctds:sec:OFO:reduced-gradient}, consider the closed loop
    \[
      \dot u = -\nabla\phi(u) - Z_u^\top \nabla\psi(z), \qquad
      \varepsilon \dot z = A z + B u + E w
    \]
    on $U \times Z$.  Assume
    \begin{enumerate}
    \item $\mu(A) \le -c_{\mathsf{G}}$ (\cref{def:logNorm});
    \item $z \mapsto Z_u^\top \nabla\psi(z)$ is $\ell_{\mathsf{F},z}$-Lipschitz;
    \item $\phi$ is $\nu$-strongly convex and $\psi$ is convex, both differentiable, and the
      reduced vector field $\mathsf{F}_{\mathrm{red}}(u) = -\nabla\phi(u)
      - Z_u^\top \nabla\psi(Z_u u + Z_w w)$ is $\ell_{\mathsf{F}_{\mathrm{red}}}$-Lipschitz.
    \end{enumerate}
    Let $u^\star$ minimize $\phi(u) + \psi(Z_u u + Z_w w)$, and let $M_\varepsilon$ be the gain
    matrix (\cref{ctds:eq:ct-gain-matrix}) with $c_{\mathsf{F}_{\mathrm{red}}} = \nu$ and
    $\ell_{z^\star} = \|Z_u\|$.  Then for every $c < -\alpha(M_\varepsilon)$
    (\cref{ctds:sec:spectral:spectral-abscissa}) the equilibrium
    $(u^\star, Z_u u^\star + Z_w w)$ is globally exponentially stable with rate $c$
    (\cref{def:continuousSystem-globallyExponentiallyStableWithRate}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~7.9. -/)
  (proof := /-- Apply \cref{ctds:thm:ct-two-timescale:i} with slow state $u$, fast state $z$,
    $\mathsf{F}(u, z) = -\nabla\phi(u) - Z_u^\top \nabla\psi(z)$,
    $\mathsf{G}(u, z) = A z + B u + E w$ and slow manifold $z^\star(u) = Z_u u + Z_w w$.
    \begin{itemize}
    \item \emph{Continuity.} $\mathsf{G}$ is affine.  The map $z \mapsto Z_u^\top \nabla\psi(z)$
      is Lipschitz, and
      $\nabla\phi(u) = -\mathsf{F}_{\mathrm{red}}(u) - Z_u^\top \nabla\psi(Z_u u + Z_w w)$ is
      continuous, so $\mathsf{F}$ is continuous.
    \item \emph{(B1).} $\mathsf{G}(u, \cdot)$ is affine with linear part $A$, so by Lumer's
      inequality (\cref{thm:regularPairing-pairing-le-logNorm}) for the pairing of the norm,
      $\pair{\mathsf{G}(u, z) - \mathsf{G}(u, z')}{z - z'} = \pair{A (z - z')}{z - z'} \le
      \mu(A) \|z - z'\|^2 \le -c_{\mathsf{G}} \|z - z'\|^2$, that is
      $\operatorname{osL}(\mathsf{G}(u, \cdot)) \le -c_{\mathsf{G}}$
      (\cref{thm:oneSidedLipschitz-le-iff}).
    \item \emph{(B2).} $\mathsf{F}(u, \cdot)$ is $\ell_{\mathsf{F},z}$-Lipschitz by (ii).
    \item \emph{Slow manifold.} $\mathsf{G}(u, Z_u u + Z_w w) = (A Z_u + B) u + (A Z_w + E) w = 0$,
      and $u \mapsto Z_u u + Z_w w$ is $\|Z_u\|$-Lipschitz.
    \item \emph{(B3).} $\operatorname{osL}(\mathsf{F}_{\mathrm{red}}) \le -\nu$ by
      \cref{ctds:sec:OFO:reduced-contract}, and $\mathsf{F}_{\mathrm{red}}$ is
      $\ell_{\mathsf{F}_{\mathrm{red}}}$-Lipschitz by (iii).
    \item \emph{Equilibrium.} The minimizer $u^\star$ of the differentiable composite
      objective $J$ is a local minimizer, so $\nabla J(u^\star) = 0$, and
      $\mathsf{F}_{\mathrm{red}}(u^\star) = -\nabla J(u^\star) = 0$ by
      \cref{ctds:sec:OFO:reduced-gradient}.
    \end{itemize} -/)]
theorem globallyExponentiallyStableWithRate [FiniteDimensional ℝ Z]
    {s : ContinuousSystem (U × Z) Unit Y} {ε : ℝ} {c_g ν ℓ_fz ℓ_fred : ℝ≥0} {ustar : U}
    (hs : ∀ t p, s.F t p () = (-∇ φ p.1 - (toDual ℝ U).symm ((fderiv ℝ ψ p.2).comp Z_u),
      ε⁻¹ • (A p.2 + B p.1 + E w)))
    (hε : 0 < ε)
    (hA : μ A ≤ -(c_g : ℝ))
    (hZ_u : A ∘L Z_u = -B)
    (hZ_w : A ∘L Z_w = -E)
    (hℓ_fz : LipschitzWith ℓ_fz fun z => (toDual ℝ U).symm ((fderiv ℝ ψ z).comp Z_u))
    (hφ : StrongConvexOn univ ν φ)
    (hψ : ConvexOn ℝ univ ψ)
    (hφd : Differentiable ℝ φ)
    (hψd : Differentiable ℝ ψ)
    (hℓ_fred : LipschitzWith ℓ_fred fun u =>
      -∇ φ u - (toDual ℝ U).symm ((fderiv ℝ ψ (Z_u u + Z_w w)).comp Z_u))
    (hustar : IsMinOn (fun u => φ u + ψ (Z_u u + Z_w w)) univ ustar)
    {c : ℝ}
    (hc : c < -(gainMatrix ν c_g ℓ_fz ℓ_fred ‖Z_u‖ ε).spectralAbscissa) :
    s.GloballyExponentiallyStableWithRate (ustar, Z_u ustar + Z_w w) c := by
  -- Theorem 7.6 (i) with slow state `u`, fast state `z`, `F(u, z) = -∇φ(u) - Z_uᵀ ∇ψ(z)`,
  -- `G(u, z) = A z + B u + E w`, slow manifold `zstar(u) = Z_u u + Z_w w`, and the constants
  -- `c_g`, `ℓ_fz`, `ℓ_zstar = ‖Z_u‖`, `c_fred = ν` and `ℓ_fred`
  -- continuity: `∇φ = -F_red - Z_uᵀ ∇ψ(Z_u · + Z_w w)` is continuous, so `F` is; `G` is affine
  have hgrad : Continuous (∇ φ) := by
    have h : ∇ φ = fun u => -(-∇ φ u - (toDual ℝ U).symm ((fderiv ℝ ψ (Z_u u + Z_w w)).comp Z_u)) -
        (toDual ℝ U).symm ((fderiv ℝ ψ (Z_u u + Z_w w)).comp Z_u) := by
      funext u
      abel
    rw [h]
    exact hℓ_fred.continuous.neg.sub
      (hℓ_fz.continuous.comp (Z_u.continuous.add continuous_const))
  -- (B1): `G(u, ·)` is affine with linear part `A`, and `μ(A) ≤ -c_g` (Lumer's inequality)
  have hosL (u : U) : osL (fun z => A z + B u + E w) ≤ ((-c_g : ℝ) : EReal) := by
    refine (oneSidedLipschitz_le_iff _).2 fun z _ z' _ => ?_
    rw [show A z + B u + E w - (A z' + B u + E w) = A (z - z') by rw [map_sub]; abel]
    exact ((RegularPairing.ofNorm Z).pairing_le_logNorm A _).trans
      (mul_le_mul_of_nonneg_right hA (sq_nonneg _))
  -- (B2): `F(u, ·)` is `ℓ_fz`-Lipschitz, by (ii)
  have hF_z (u : U) :
      LipschitzWith ℓ_fz fun z => -∇ φ u - (toDual ℝ U).symm ((fderiv ℝ ψ z).comp Z_u) :=
    LipschitzWith.of_dist_le_mul fun z z' => by
      rw [dist_sub_left]
      exact hℓ_fz.dist_le_mul z z'
  -- slow manifold: `G(u, Z_u u + Z_w w) = (A Z_u + B) u + (A Z_w + E) w = 0`, and
  -- `u ↦ Z_u u + Z_w w` is `‖Z_u‖`-Lipschitz
  have hzstar (u : U) : A (Z_u u + Z_w w) + B u + E w = 0 := by
    have h₁ := ContinuousLinearMap.ext_iff.1 hZ_u u
    have h₂ := ContinuousLinearMap.ext_iff.1 hZ_w w
    simp only [ContinuousLinearMap.comp_apply, neg_apply] at h₁ h₂
    rw [map_add, h₁, h₂]
    abel
  have hℓ_zstar : LipschitzWith ‖Z_u‖₊ fun u => Z_u u + Z_w w :=
    LipschitzWith.of_dist_le_mul fun u u' => by
      rw [dist_add_right]
      exact Z_u.lipschitzWith.dist_le_mul u u'
  -- (B3): `osL(F_red) ≤ -ν` by strong convexity, and `F_red` is `ℓ_fred`-Lipschitz by (iii)
  have hf_r := oneSidedLipschitz_reducedField_le (Z_u := Z_u) (Z_w := Z_w) (w := w) hφ hψ hφd hψd
  -- equilibrium: `F_red(u⋆) = -∇J(u⋆) = 0` at the minimizer `u⋆` of `J`
  have hxstar : -∇ φ ustar - (toDual ℝ U).symm ((fderiv ℝ ψ (Z_u ustar + Z_w w)).comp Z_u) = 0 := by
    rw [reducedField_eq_neg_gradient hφd hψd, neg_eq_zero, gradient,
      (hustar.isLocalMin Filter.univ_mem).fderiv_eq_zero, map_zero]
  exact TwoTimescale.globallyExponentiallyStableWithRate
    (F := fun u z => -∇ φ u - (toDual ℝ U).symm ((fderiv ℝ ψ z).comp Z_u))
    (G := fun u z => A z + B u + E w) (zstar := fun u => Z_u u + Z_w w)
    hs hε ((hgrad.comp continuous_fst).neg.sub (hℓ_fz.continuous.comp continuous_snd))
    (by fun_prop) hosL hF_z hzstar hℓ_zstar hf_r hℓ_fred hxstar hc

/-- **Global exponential stability of online feedback optimization**: under the hypotheses of
`OnlineFeedbackOptimization.globallyExponentiallyStableWithRate`, with `c_g > 0`, `ν > 0` and the
time-scale ratio below the threshold `ε ‖B‖ ℓ_fz (ℓ_fred + ν) < ν c_g²`, the equilibrium
`(u⋆, Z_u u⋆ + Z_w w)` is globally exponentially stable.  For `‖B‖ ℓ_fz > 0` the threshold reads
`ε < ε⋆ = ν c_g² / (‖B‖ ℓ_fz (ℓ_fred + ν))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 7.9. -/
@[blueprint "ctds:cor:OFO"
  (title := "Global exponential stability of online feedback optimization")
  (statement := /-- In the setting of \cref{ctds:cor:OFO:rate}, with its hypotheses (i)--(iii),
    let moreover $c_{\mathsf{G}} > 0$ and $\nu > 0$.  If
    \[
      \varepsilon\, \|B\|\, \ell_{\mathsf{F},z} \bigl(\ell_{\mathsf{F}_{\mathrm{red}}} + \nu\bigr)
        < \nu\, c_{\mathsf{G}}^2,
    \]
    that is, $\varepsilon < \varepsilon^\star = \nu c_{\mathsf{G}}^2 / \bigl(\|B\|
    \ell_{\mathsf{F},z} (\ell_{\mathsf{F}_{\mathrm{red}}} + \nu)\bigr)$ when
    $\|B\| \ell_{\mathsf{F},z} > 0$, then the equilibrium $(u^\star, Z_u u^\star + Z_w w)$ is
    globally exponentially stable (\cref{def:continuousSystem-globallyExponentiallyStable}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~7.9. -/)
  (proof := /-- First $\|Z_u\| \le \|B\| / c_{\mathsf{G}}$: by the product property
    (\cref{lem:neg-logNorm-mul-norm-le}) and $A Z_u = -B$, for every $v$,
    $c_{\mathsf{G}} \|Z_u v\| \le -\mu(A) \|Z_u v\| \le \|A Z_u v\| = \|B v\| \le
    \|B\| \|v\|$.  So the gain matrix
    $M_\varepsilon$ with $c_{\mathsf{F}_{\mathrm{red}}} = \nu$, $\ell_{z^\star} = \|Z_u\|$ and
    $\ell_{\mathsf{G},x} = \|B\|$ is Hurwitz by \cref{ctds:thm:ct-two-timescale:ii}, that is
    $\alpha(M_\varepsilon) < 0$ (\cref{ctds:sec:spectral:isHurwitz-iff}).  Take
    $c = -\alpha(M_\varepsilon)/2 > 0$: by \cref{ctds:cor:OFO:rate} the equilibrium is globally
    exponentially stable with the positive rate $c$, hence globally exponentially stable
    (\cref{lem:continuousSystem-globallyExponentiallyStableOn-iff-exists-withRateOn}). -/)]
theorem globallyExponentiallyStable [FiniteDimensional ℝ Z]
    {s : ContinuousSystem (U × Z) Unit Y} {ε : ℝ} {c_g ν ℓ_fz ℓ_fred : ℝ≥0} {ustar : U}
    (hs : ∀ t p, s.F t p () = (-∇ φ p.1 - (toDual ℝ U).symm ((fderiv ℝ ψ p.2).comp Z_u),
      ε⁻¹ • (A p.2 + B p.1 + E w)))
    (hε : 0 < ε)
    (hA : μ A ≤ -(c_g : ℝ))
    (hc_g : 0 < c_g)
    (hZ_u : A ∘L Z_u = -B)
    (hZ_w : A ∘L Z_w = -E)
    (hℓ_fz : LipschitzWith ℓ_fz fun z => (toDual ℝ U).symm ((fderiv ℝ ψ z).comp Z_u))
    (hφ : StrongConvexOn univ ν φ)
    (hν : 0 < ν)
    (hψ : ConvexOn ℝ univ ψ)
    (hφd : Differentiable ℝ φ)
    (hψd : Differentiable ℝ ψ)
    (hℓ_fred : LipschitzWith ℓ_fred fun u =>
      -∇ φ u - (toDual ℝ U).symm ((fderiv ℝ ψ (Z_u u + Z_w w)).comp Z_u))
    (hustar : IsMinOn (fun u => φ u + ψ (Z_u u + Z_w w)) univ ustar)
    (hεstar : ε * ‖B‖ * ℓ_fz * (ℓ_fred + ν) < ν * c_g ^ 2) :
    s.GloballyExponentiallyStable (ustar, Z_u ustar + Z_w w) := by
  -- `‖Z_u‖ ≤ ‖B‖ / c_g`: by the product property, `c_g ‖Z_u v‖ ≤ ‖A Z_u v‖ = ‖B v‖`
  have hZ_u_le : ‖Z_u‖ ≤ ‖B‖ / c_g := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast hc_g)]
    have h := neg_logNorm_mul_norm_le A (Z_u v)
    rw [← ContinuousLinearMap.comp_apply, hZ_u, neg_apply, norm_neg] at h
    calc ‖Z_u v‖ * c_g ≤ -μ A * ‖Z_u v‖ := by
          rw [mul_comm]
          gcongr
          linarith
      _ ≤ ‖B v‖ := h
      _ ≤ ‖B‖ * ‖v‖ := B.le_opNorm v
  -- so `M_ε` is Hurwitz by Theorem 7.6 (ii) with `c_fred = ν`, `ℓ_gx = ‖B‖` and
  -- `ℓ_zstar = ‖Z_u‖`, and any `0 < c < -α(M_ε)` is a rate
  have hα := (isHurwitz_iff_spectralAbscissa_neg _).1 (isHurwitz_gainMatrix (ℓ_gx := ‖B‖)
    (by exact_mod_cast hν) (by exact_mod_cast hc_g) hε ℓ_fz.2 ℓ_fred.2 hZ_u_le hεstar)
  obtain ⟨k, hk, hest⟩ := globallyExponentiallyStableWithRate hs hε hA hZ_u hZ_w hℓ_fz hφ hψ
    hφd hψd hℓ_fred hustar (half_lt_self (neg_pos.2 hα))
  exact ⟨k, hk, _, half_pos (neg_pos.2 hα), hest⟩

/-- **The interconnection gain of online feedback optimization**: if the derivative of `ψ` is
`ℓ_ψ`-Lipschitz, then `z ↦ Z_uᵀ ∇ψ(z)` is `‖Z_u‖ ℓ_ψ`-Lipschitz, so one may take
`ℓ_fz = ‖Z_u‖ ℓ_ψ`.  For a Euclidean plant state, `Lip(Dψ) = Lip(∇ψ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remarks 7.10 (i). -/
@[blueprint "ctds:cor:OFO:euclidean-lfz"
  (title := "Online feedback optimization: a bound on the interconnection gain")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:sec:OFO:reduced-gradient}, if the derivative
    $D\psi : Z \to Z^*$ is $\ell_\psi$-Lipschitz (for a Euclidean $Z$: the gradient
    $\nabla\psi$ is $\ell_\psi$-Lipschitz), then $z \mapsto Z_u^\top \nabla\psi(z)$ is
    $\|Z_u\| \ell_\psi$-Lipschitz: $\ell_{\mathsf{F},z} \le \|Z_u\| \ell_\psi$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remarks~7.10~(i). -/)
  (proof := /-- The representation of linear functionals on $U$ by vectors is a linear isometry,
    so $\|Z_u^\top \nabla\psi(z) - Z_u^\top \nabla\psi(z')\| = \|(D\psi(z) - D\psi(z')) \circ
    Z_u\| \le \|D\psi(z) - D\psi(z')\| \|Z_u\| \le \ell_\psi \|Z_u\| \|z - z'\|$. -/)]
theorem lipschitzWith_interconnection {ℓ_ψ : ℝ≥0}
    (hψ : LipschitzWith ℓ_ψ (fderiv ℝ ψ)) :
    LipschitzWith (‖Z_u‖₊ * ℓ_ψ) fun z => (toDual ℝ U).symm ((fderiv ℝ ψ z).comp Z_u) := by
  -- `(toDual ℝ U).symm` is an isometry and `‖L ∘ Z_u‖ ≤ ‖L‖ ‖Z_u‖`
  refine LipschitzWith.of_dist_le_mul fun z z' => ?_
  rw [(toDual ℝ U).symm.dist_map, dist_eq_norm, ← ContinuousLinearMap.sub_comp, NNReal.coe_mul,
    coe_nnNorm]
  calc ‖(fderiv ℝ ψ z - fderiv ℝ ψ z').comp Z_u‖
      ≤ ‖fderiv ℝ ψ z - fderiv ℝ ψ z'‖ * ‖Z_u‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ℓ_ψ * dist z z' * ‖Z_u‖ := by
        gcongr
        rw [← dist_eq_norm]
        exact hψ.dist_le_mul z z'
    _ = ‖Z_u‖ * ℓ_ψ * dist z z' := by ring

/-- **The Lipschitz constant of the reduced field of online feedback optimization**: if `∇φ` is
`ℓ_φ`-Lipschitz and the derivative of `ψ` is `ℓ_ψ`-Lipschitz, then the reduced vector field
`u ↦ -∇φ(u) - Z_uᵀ ∇ψ(Z_u u + Z_w w)` is `(ℓ_φ + ‖Z_u‖² ℓ_ψ)`-Lipschitz.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remarks 7.10 (i). -/
@[blueprint "ctds:cor:OFO:euclidean-lfr"
  (title := "Online feedback optimization: a bound on the Lipschitz constant of the reduced field")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:sec:OFO:reduced-gradient}, if $\nabla\phi$ is
    $\ell_\phi$-Lipschitz and $D\psi$ is $\ell_\psi$-Lipschitz (for a Euclidean $Z$: the
    gradient $\nabla\psi$), then the reduced vector field
    $\mathsf{F}_{\mathrm{red}}(u) = -\nabla\phi(u) - Z_u^\top \nabla\psi(Z_u u + Z_w w)$ is
    $(\ell_\phi + \|Z_u\|^2 \ell_\psi)$-Lipschitz:
    $\ell_{\mathsf{F}_{\mathrm{red}}} \le \ell_\phi + \|Z_u\|^2 \ell_\psi$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remarks~7.10~(i). -/)
  (proof := /-- The first term is $\ell_\phi$-Lipschitz.  The second is the
    $\|Z_u\| \ell_\psi$-Lipschitz map of \cref{ctds:cor:OFO:euclidean-lfz} composed with the
    $\|Z_u\|$-Lipschitz map $u \mapsto Z_u u + Z_w w$.  Lipschitz constants add under sums and
    multiply under composition. -/)]
theorem lipschitzWith_reducedField {ℓ_φ ℓ_ψ : ℝ≥0}
    (hφ : LipschitzWith ℓ_φ (∇ φ))
    (hψ : LipschitzWith ℓ_ψ (fderiv ℝ ψ)) :
    LipschitzWith (ℓ_φ + ‖Z_u‖₊ ^ 2 * ℓ_ψ) fun u =>
      -∇ φ u - (toDual ℝ U).symm ((fderiv ℝ ψ (Z_u u + Z_w w)).comp Z_u) := by
  -- the `‖Z_u‖ ℓ_ψ`-Lipschitz interconnection composed with the `‖Z_u‖`-Lipschitz map
  -- `u ↦ Z_u u + Z_w w`; constants add over the difference
  have h := hφ.neg.sub ((lipschitzWith_interconnection (Z_u := Z_u) hψ).comp
    (Z_u.lipschitzWith.add (LipschitzWith.const (Z_w w))))
  convert h using 1
  · ring
  · rfl

end OnlineFeedbackOptimization

/-! ### Low-gain integral control -/

namespace IntegralControl

variable {E X U Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X]
  [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U] {s : ContinuousSystem (E × X) Unit Y}
  {f_plant : X → U → X} {h : X → U → E} {κ : E → U} {ε : ℝ}

omit [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U] in
/-- **The error vanishes at every equilibrium of integral control**: for the closed loop
`η̇ = -ε h(x, κ(η))`, `ẋ = f_plant(x, κ(η))` with `ε ≠ 0`, at every point where the vector field
vanishes the error `h(x, κ(η))` is zero.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 7.11. -/
@[blueprint "ctds:cor:integral-control:error"
  (title := "Low-gain integral control: zero error at equilibrium")
  (latexEnv := "lemma")
  (statement := /-- Let $E$, $X$, $U$ be real normed spaces, $f_{\mathrm{plant}} : X \times U
    \to X$, $h : X \times U \to E$, $\kappa : E \to U$ and $\varepsilon \ne 0$, and consider the
    integral control loop
    \[
      \dot\eta = -\varepsilon\, h\bigl(x, \kappa(\eta)\bigr), \qquad
      \dot x = f_{\mathrm{plant}}\bigl(x, \kappa(\eta)\bigr)
    \]
    on $E \times X$.  At every equilibrium $(\eta, x)$ the error vanishes:
    $e = h(x, \kappa(\eta)) = 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~7.11. -/)
  (proof := /-- At an equilibrium $\dot\eta = -\varepsilon h(x, \kappa(\eta)) = 0$, and
    $\varepsilon \ne 0$. -/)]
theorem error_eq_zero
    (hs : ∀ t p, s.F t p () = (-ε • h p.2 (κ p.1), f_plant p.2 (κ p.1)))
    (hε : ε ≠ 0)
    {t : ℝ} {p : E × X}
    (hp : s.F t p () = 0) :
    h p.2 (κ p.1) = 0 := by
  -- the first component of the field, `-ε h(x, κ(η))`, vanishes
  have h₁ : -ε • h p.2 (κ p.1) = 0 := congrArg Prod.fst ((hs t p).symm.trans hp)
  exact (smul_eq_zero.1 h₁).resolve_left (neg_ne_zero.2 hε)

omit [NormedSpace ℝ U] in
/-- **Global exponential stability of low-gain integral control**: consider the closed loop
`η̇ = -ε h(x, κ(η))`, `ẋ = f_plant(x, κ(η))`, `ε > 0`, with `f_plant`, `h`, `κ` continuous.  Assume
that every plant `f_plant(·, u)` is one-sided Lipschitz with `-c_g < 0`, that every `h(·, u)` is
`ℓ_fz`-Lipschitz and every `η ↦ f_plant(x, κ(η))` is `ℓ_gx`-Lipschitz, that `x⋆(η)` is the plant
equilibrium, and that the reduced field `η ↦ -h(x⋆(η), κ(η))` is one-sided Lipschitz with
`-c_fred < 0`, `ℓ_fred`-Lipschitz, with zero `η⋆`.  If
`ε ℓ_gx ℓ_fz (ℓ_fred + c_fred) < c_fred c_g²`, then `(η⋆, x⋆(η⋆))` is globally exponentially
stable.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 7.11. -/
@[blueprint "ctds:cor:integral-control"
  (title := "Low-gain integral control")
  (statement := /-- Let $E$, $X$ be finite-dimensional real normed spaces and $U$ a real normed
    space, let $f_{\mathrm{plant}} : X \times U \to X$, $h : X \times U \to E$ and
    $\kappa : E \to U$ be continuous, $\varepsilon > 0$, and consider the integral control loop
    \[
      \dot\eta = -\varepsilon\, h\bigl(x, \kappa(\eta)\bigr), \qquad
      \dot x = f_{\mathrm{plant}}\bigl(x, \kappa(\eta)\bigr)
    \]
    on $E \times X$.  Let $c_{\mathsf{G}}, c_{\mathsf{F}_{\mathrm{red}}} > 0$ and
    $\ell_{\mathsf{F},z}, \ell_{\mathsf{G},x}, \ell_{\mathsf{F}_{\mathrm{red}}} \ge 0$, and
    assume
    \begin{enumerate}
    \item $\operatorname{osL}\bigl(f_{\mathrm{plant}}(\cdot, u)\bigr) \le -c_{\mathsf{G}}$ for
      every $u \in U$ (\cref{def:oneSidedLipschitz});
    \item $h(\cdot, u)$ is $\ell_{\mathsf{F},z}$-Lipschitz for every $u$, and
      $\eta \mapsto f_{\mathrm{plant}}(x, \kappa(\eta))$ is $\ell_{\mathsf{G},x}$-Lipschitz for
      every $x$;
    \item with $x^\star : E \to X$ the plant equilibria,
      $f_{\mathrm{plant}}(x^\star(\eta), \kappa(\eta)) = 0$ for every $\eta$, the reduced vector
      field $\mathsf{F}_{\mathrm{red}}(\eta) = -h(x^\star(\eta), \kappa(\eta))$ satisfies
      $\operatorname{osL}(\mathsf{F}_{\mathrm{red}}) \le -c_{\mathsf{F}_{\mathrm{red}}}$ and is
      $\ell_{\mathsf{F}_{\mathrm{red}}}$-Lipschitz.
    \end{enumerate}
    Let $\mathsf{F}_{\mathrm{red}}(\eta^\star) = 0$.  If
    \[
      \varepsilon\, \ell_{\mathsf{G},x}\, \ell_{\mathsf{F},z}
        \bigl(\ell_{\mathsf{F}_{\mathrm{red}}} + c_{\mathsf{F}_{\mathrm{red}}}\bigr)
        < c_{\mathsf{F}_{\mathrm{red}}}\, c_{\mathsf{G}}^2,
    \]
    that is, $\varepsilon < \varepsilon^\star = c_{\mathsf{F}_{\mathrm{red}}} c_{\mathsf{G}}^2 /
    \bigl(\ell_{\mathsf{G},x} \ell_{\mathsf{F},z} (\ell_{\mathsf{F}_{\mathrm{red}}}
    + c_{\mathsf{F}_{\mathrm{red}}})\bigr)$ when $\ell_{\mathsf{G},x} \ell_{\mathsf{F},z} > 0$,
    then the equilibrium $(\eta^\star, x^\star(\eta^\star))$ is globally exponentially stable
    (\cref{def:continuousSystem-globallyExponentiallyStable}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~7.11. -/)
  (proof := /-- In the time $\tau = \varepsilon t$ the loop is the two-time-scale
    interconnection $\eta' = \mathsf{F}(\eta, x)$, $\varepsilon x' = \mathsf{G}(\eta, x)$ with
    slow state $\eta$, fast state $x$, $\mathsf{F}(\eta, x) = -h(x, \kappa(\eta))$ and
    $\mathsf{G}(\eta, x) = f_{\mathrm{plant}}(x, \kappa(\eta))$, both continuous.  Its hypotheses:
    (B1) is (i) at $u = \kappa(\eta)$; (B2) is (ii) at $u = \kappa(\eta)$; the slow manifold is
    $x^\star$, which is $\ell_{\mathsf{G},x} / c_{\mathsf{G}}$-Lipschitz by
    \cref{ctds:thm:equilibrium-tracking:i} applied to $(x, \eta) \mapsto
    f_{\mathrm{plant}}(x, \kappa(\eta))$ with (i) and (ii); (B3) is (iii).  So the gain matrix
    $M_\varepsilon$ (\cref{ctds:eq:ct-gain-matrix}) with $\ell_{z^\star} = \ell_{\mathsf{G},x} /
    c_{\mathsf{G}}$ is Hurwitz by \cref{ctds:thm:ct-two-timescale:ii}, and with
    $c = -\alpha(M_\varepsilon)/2 > 0$ \cref{ctds:thm:ct-two-timescale:i} makes
    $(\eta^\star, x^\star(\eta^\star))$ globally exponentially stable with rate $c$ in the time
    $\tau$.  The field of the loop is $\varepsilon$ times the field of the interconnection in
    the time $\tau$, so by
    \cref{lem:continuousSystem-globallyExponentiallyStableWithRateOn-of-time-rescaling} the
    equilibrium is globally exponentially stable with rate $\varepsilon c > 0$ for the loop
    (\cref{lem:continuousSystem-globallyExponentiallyStableOn-iff-exists-withRateOn}). -/)]
theorem globallyExponentiallyStable [FiniteDimensional ℝ E] [FiniteDimensional ℝ X]
    {xstar : E → X} {ηstar : E} {c_g c_fred ℓ_fz ℓ_gx ℓ_fred : ℝ≥0}
    (hs : ∀ t p, s.F t p () = (-ε • h p.2 (κ p.1), f_plant p.2 (κ p.1)))
    (hε : 0 < ε)
    (hf_plant : Continuous (Function.uncurry f_plant))
    (hh : Continuous (Function.uncurry h))
    (hκ : Continuous κ)
    (hosL : ∀ u, osL (fun x => f_plant x u) ≤ ((-c_g : ℝ) : EReal))
    (hc_g : 0 < c_g)
    (hℓ_fz : ∀ u, LipschitzWith ℓ_fz fun x => h x u)
    (hℓ_gx : ∀ x, LipschitzWith ℓ_gx fun η => f_plant x (κ η))
    (hxstar : ∀ η, f_plant (xstar η) (κ η) = 0)
    (hf_r : osL (fun η => -h (xstar η) (κ η)) ≤ ((-c_fred : ℝ) : EReal))
    (hc_fred : 0 < c_fred)
    (hℓ_fred : LipschitzWith ℓ_fred fun η => -h (xstar η) (κ η))
    (hηstar : h (xstar ηstar) (κ ηstar) = 0)
    (hεstar : ε * ℓ_gx * ℓ_fz * (ℓ_fred + c_fred) < c_fred * c_g ^ 2) :
    s.GloballyExponentiallyStable (ηstar, xstar ηstar) := by
  -- in the time `τ = ε t` the loop is the two-time-scale interconnection with slow state `η`,
  -- fast state `x`, `F(η, x) = -h(x, κ(η))` and `G(η, x) = f_plant(x, κ(η))`
  let sτ : ContinuousSystem (E × X) Unit Unit := ContinuousSystem.timeInvariant
    (fun p _ => (-h p.2 (κ p.1), ε⁻¹ • f_plant p.2 (κ p.1))) fun _ _ => ()
  -- Theorem 7.6 with the constants `c_g`, `ℓ_fz = Lip_x(h)`, `ℓ_gx`, `c_fred`, `ℓ_fred`
  obtain ⟨c, hc, hrate⟩ := exists_pos_globallyExponentiallyStableWithRate (s := sτ)
    (F := fun η x => -h x (κ η)) (G := fun η x => f_plant x (κ η)) (fun _ _ => rfl) hε
    -- continuity
    (hh.comp (continuous_snd.prodMk (hκ.comp continuous_fst))).neg
    (hf_plant.comp (continuous_snd.prodMk (hκ.comp continuous_fst)))
    -- (B1) is (i) at `u = κ(η)`
    (fun η => hosL (κ η)) hc_g
    -- (B2) is (ii) at `u = κ(η)`
    (fun η => (hℓ_fz (κ η)).neg) hℓ_gx
    -- slow manifold `x⋆`, and (B3) is (iii)
    hxstar hf_r hc_fred hℓ_fred
    -- equilibrium `η⋆`, and the threshold
    (by rw [hηstar, neg_zero]) hεstar
  -- the field of the loop is `ε` times the field in the time `τ`: rate `ε c` in the time `t`
  obtain ⟨k, hk, hest⟩ := ContinuousSystem.GloballyExponentiallyStableWithRateOn.of_time_rescaling
    (s := sτ) hε (fun t p => by
      rw [hs]
      simp [sτ, smul_smul, mul_inv_cancel₀ hε.ne', neg_smul, smul_neg]) hrate
  exact ⟨k, hk, ε * c, mul_pos hε hc, hest⟩

end IntegralControl

/-! ### Primal-dual dynamics -/

namespace PrimalDual

open scoped Gradient

variable {X Λ Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ] [FiniteDimensional ℝ Λ] {L : X → Λ → ℝ}
  {xstar : Λ → X} {lamstar : Λ} {c_g c_fred : ℝ≥0}

/-- **The unique primal-dual equilibrium**: if every `-∇_x L(·, λ)` is one-sided Lipschitz with
`-c_g < 0`, `x⋆(λ)` is its zero, the reduced field `λ ↦ ∇_λ L(x⋆(λ), λ)` is one-sided Lipschitz
with `-c_fred < 0` and `λ⋆` is its zero, then `(x⋆(λ⋆), λ⋆)` is the only primal-dual equilibrium:
`∇_x L(x, λ) = 0` and `∇_λ L(x, λ) = 0` exactly at `(x, λ) = (x⋆(λ⋆), λ⋆)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 7.13. -/
@[blueprint "ctds:cor:pd-re:unique"
  (title := "Primal-dual dynamics: the unique primal-dual equilibrium")
  (latexEnv := "lemma")
  (statement := /-- Let $X$, $\Lambda$ be finite-dimensional real inner product spaces,
    $\mathcal{L} : X \times \Lambda \to \mathbb{R}$, and $c_{\mathsf{G}},
    c_{\mathsf{F}_{\mathrm{red}}} > 0$.  Assume
    $\operatorname{osL}\bigl(-\nabla_x \mathcal{L}(\cdot, \lambda)\bigr) \le -c_{\mathsf{G}}$
    for every $\lambda$ (\cref{def:oneSidedLipschitz}), let $x^\star : \Lambda \to X$ satisfy
    $\nabla_x \mathcal{L}(x^\star(\lambda), \lambda) = 0$ for every $\lambda$, assume the reduced
    vector field $\mathsf{F}_{\mathrm{red}}(\lambda) = \nabla_\lambda \mathcal{L}(x^\star(\lambda),
    \lambda)$ satisfies $\operatorname{osL}(\mathsf{F}_{\mathrm{red}}) \le
    -c_{\mathsf{F}_{\mathrm{red}}}$, and let $\mathsf{F}_{\mathrm{red}}(\lambda^\star) = 0$.  Then
    for all $(x, \lambda)$,
    \[
      \nabla_x \mathcal{L}(x, \lambda) = 0 \text{ and } \nabla_\lambda \mathcal{L}(x, \lambda) = 0
      \iff (x, \lambda) = \bigl(x^\star(\lambda^\star), \lambda^\star\bigr).
    \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~7.13. -/)
  (proof := /-- \cref{ctds:sec:two-timescale:equilibrium} with slow state $\lambda$, fast state
    $x$, $\mathsf{F}(\lambda, x) = \nabla_\lambda \mathcal{L}(x, \lambda)$,
    $\mathsf{G}(\lambda, x) = -\nabla_x \mathcal{L}(x, \lambda)$ and slow manifold $x^\star$;
    $\mathsf{G}(\lambda, x) = 0$ if and only if $\nabla_x \mathcal{L}(x, \lambda) = 0$. -/)]
theorem gradient_eq_zero_iff
    (hosL : ∀ lam, osL (fun x => -∇ (fun y => L y lam) x) ≤ ((-c_g : ℝ) : EReal))
    (hc_g : 0 < c_g)
    (hxstar : ∀ lam, ∇ (fun x => L x lam) (xstar lam) = 0)
    (hf_r : osL (fun lam => ∇ (L (xstar lam)) lam) ≤ ((-c_fred : ℝ) : EReal))
    (hc_fred : 0 < c_fred)
    (hlamstar : ∇ (L (xstar lamstar)) lamstar = 0)
    (x : X) (lam : Λ) :
    ∇ (fun y => L y lam) x = 0 ∧ ∇ (L x) lam = 0 ↔ (x, lam) = (xstar lamstar, lamstar) := by
  -- the unique equilibrium of the interconnection with slow state `λ` and fast state `x`
  have h := TwoTimescale.equilibrium_iff (F := fun lam x => ∇ (L x) lam)
    (G := fun lam x => -∇ (fun y => L y lam) x) hosL hc_g (fun lam => by simp [hxstar lam])
    hf_r hc_fred hlamstar lam x
  simp only [neg_eq_zero, Prod.mk.injEq] at h ⊢
  rw [and_comm, h, and_comm]

/-- **Global exponential stability of primal-dual dynamics**: consider
`λ̇ = ∇_λ L(x, λ)`, `ε ẋ = -∇_x L(x, λ)`, `ε > 0`, with `L` continuously differentiable.  Assume
that every `-∇_x L(·, λ)` is one-sided Lipschitz with `-c_g < 0`, that every
`x ↦ ∇_λ L(x, λ)` is `ℓ_fz`-Lipschitz and every `λ ↦ -∇_x L(x, λ)` is `ℓ_gx`-Lipschitz, that
`x⋆(λ)` is the zero of `∇_x L(·, λ)`, and that the reduced field `λ ↦ ∇_λ L(x⋆(λ), λ)` is
one-sided Lipschitz with `-c_fred < 0`, `ℓ_fred`-Lipschitz, with zero `λ⋆`.  If
`ε ℓ_gx ℓ_fz (ℓ_fred + c_fred) < c_fred c_g²`, then `(λ⋆, x⋆(λ⋆))` is globally exponentially
stable.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 7.13. -/
@[blueprint "ctds:cor:pd-re"
  (title := "Global exponential stability of primal-dual dynamics")
  (statement := /-- Let $X$, $\Lambda$ be finite-dimensional real inner product spaces,
    $\mathcal{L} : X \times \Lambda \to \mathbb{R}$ continuously differentiable,
    $\varepsilon > 0$, and consider the primal-dual dynamics
    \[
      \dot\lambda = \nabla_\lambda \mathcal{L}(x, \lambda), \qquad
      \varepsilon \dot x = -\nabla_x \mathcal{L}(x, \lambda)
    \]
    on $\Lambda \times X$.  Let $c_{\mathsf{G}}, c_{\mathsf{F}_{\mathrm{red}}} > 0$ and
    $\ell_{\mathsf{F},z}, \ell_{\mathsf{G},x}, \ell_{\mathsf{F}_{\mathrm{red}}} \ge 0$, and
    assume
    \begin{enumerate}
    \item $\operatorname{osL}\bigl(-\nabla_x \mathcal{L}(\cdot, \lambda)\bigr) \le
      -c_{\mathsf{G}}$ for every $\lambda$ (\cref{def:oneSidedLipschitz});
    \item $x \mapsto \nabla_\lambda \mathcal{L}(x, \lambda)$ is $\ell_{\mathsf{F},z}$-Lipschitz
      for every $\lambda$, and $\lambda \mapsto -\nabla_x \mathcal{L}(x, \lambda)$ is
      $\ell_{\mathsf{G},x}$-Lipschitz for every $x$;
    \item with $x^\star : \Lambda \to X$, $\nabla_x \mathcal{L}(x^\star(\lambda), \lambda) = 0$
      for every $\lambda$, the reduced vector field $\mathsf{F}_{\mathrm{red}}(\lambda) =
      \nabla_\lambda \mathcal{L}(x^\star(\lambda), \lambda)$ satisfies
      $\operatorname{osL}(\mathsf{F}_{\mathrm{red}}) \le -c_{\mathsf{F}_{\mathrm{red}}}$ and is
      $\ell_{\mathsf{F}_{\mathrm{red}}}$-Lipschitz.
    \end{enumerate}
    Let $\mathsf{F}_{\mathrm{red}}(\lambda^\star) = 0$.  If
    \[
      \varepsilon\, \ell_{\mathsf{G},x}\, \ell_{\mathsf{F},z}
        \bigl(\ell_{\mathsf{F}_{\mathrm{red}}} + c_{\mathsf{F}_{\mathrm{red}}}\bigr)
        < c_{\mathsf{F}_{\mathrm{red}}}\, c_{\mathsf{G}}^2,
    \]
    that is, $\varepsilon < \varepsilon^\star_{\mathrm{pd}}$ when
    $\ell_{\mathsf{G},x} \ell_{\mathsf{F},z} > 0$, then the primal-dual equilibrium
    $(\lambda^\star, x^\star(\lambda^\star))$, the only one by \cref{ctds:cor:pd-re:unique}, is
    globally exponentially stable (\cref{def:continuousSystem-globallyExponentiallyStable}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~7.13. -/)
  (proof := /-- Apply the Two-Time-Scale Interconnection Theorem with slow state $\lambda$, fast
    state $x$, $\mathsf{F}(\lambda, x) = \nabla_\lambda \mathcal{L}(x, \lambda)$,
    $\mathsf{G}(\lambda, x) = -\nabla_x \mathcal{L}(x, \lambda)$ and slow manifold $x^\star$.  Both
    fields are continuous, since $\mathcal{L}$ is continuously differentiable.  (B1), (B2) and
    (B3) are (i), (ii) and (iii).  The slow manifold is $\ell_{\mathsf{G},x} /
    c_{\mathsf{G}}$-Lipschitz by \cref{ctds:thm:equilibrium-tracking:i}, by (i) and (ii).  So the
    gain matrix $M_\varepsilon$ (\cref{ctds:eq:ct-gain-matrix}) with $\ell_{z^\star} =
    \ell_{\mathsf{G},x} / c_{\mathsf{G}}$ is Hurwitz by \cref{ctds:thm:ct-two-timescale:ii}.  With
    $c = -\alpha(M_\varepsilon)/2 > 0$, \cref{ctds:thm:ct-two-timescale:i} gives global
    exponential stability with rate $c$
    (\cref{lem:continuousSystem-globallyExponentiallyStableOn-iff-exists-withRateOn}). -/)]
theorem globallyExponentiallyStable {s : ContinuousSystem (Λ × X) Unit Y} {ε : ℝ}
    {ℓ_fz ℓ_gx ℓ_fred : ℝ≥0}
    (hs : ∀ t p, s.F t p () = (∇ (L p.2) p.1, ε⁻¹ • -∇ (fun x => L x p.1) p.2))
    (hε : 0 < ε)
    (hL : ContDiff ℝ 1 (Function.uncurry L))
    (hosL : ∀ lam, osL (fun x => -∇ (fun y => L y lam) x) ≤ ((-c_g : ℝ) : EReal))
    (hc_g : 0 < c_g)
    (hℓ_fz : ∀ lam, LipschitzWith ℓ_fz fun x => ∇ (L x) lam)
    (hℓ_gx : ∀ x, LipschitzWith ℓ_gx fun lam => -∇ (fun y => L y lam) x)
    (hxstar : ∀ lam, ∇ (fun x => L x lam) (xstar lam) = 0)
    (hf_r : osL (fun lam => ∇ (L (xstar lam)) lam) ≤ ((-c_fred : ℝ) : EReal))
    (hc_fred : 0 < c_fred)
    (hℓ_fred : LipschitzWith ℓ_fred fun lam => ∇ (L (xstar lam)) lam)
    (hlamstar : ∇ (L (xstar lamstar)) lamstar = 0)
    (hεstar : ε * ℓ_gx * ℓ_fz * (ℓ_fred + c_fred) < c_fred * c_g ^ 2) :
    s.GloballyExponentiallyStable (lamstar, xstar lamstar) := by
  -- the partial gradients are continuous, as `L` is continuously differentiable
  have hd := hL.differentiable one_ne_zero
  have hc := hL.continuous_fderiv one_ne_zero
  have hF : Continuous fun p : Λ × X => ∇ (L p.2) p.1 := by
    have h : (fun p : Λ × X => ∇ (L p.2) p.1) = fun p => (InnerProductSpace.toDual ℝ Λ).symm
        ((fderiv ℝ (Function.uncurry L) p.swap).comp (ContinuousLinearMap.inr ℝ X Λ)) := by
      funext p
      rw [gradient, fderiv_eq_fderiv_uncurry_comp_inr (hd _)]
      rfl
    rw [h]
    exact (InnerProductSpace.toDual ℝ Λ).symm.continuous.comp
      ((hc.comp continuous_swap).clm_comp continuous_const)
  have hG : Continuous fun p : Λ × X => -∇ (fun x => L x p.1) p.2 := by
    have h : (fun p : Λ × X => -∇ (fun x => L x p.1) p.2) = fun p =>
        -(InnerProductSpace.toDual ℝ X).symm
          ((fderiv ℝ (Function.uncurry L) p.swap).comp (ContinuousLinearMap.inl ℝ X Λ)) := by
      funext p
      rw [gradient, fderiv_eq_fderiv_uncurry_comp_inl (hd _)]
      rfl
    rw [h]
    exact ((InnerProductSpace.toDual ℝ X).symm.continuous.comp
      ((hc.comp continuous_swap).clm_comp continuous_const)).neg
  -- Theorem 7.6 with slow state `λ`, fast state `x`, `F(λ, x) = ∇_λ L(x, λ)`,
  -- `G(λ, x) = -∇_x L(x, λ)`, slow manifold `x⋆`, and the constants `c_g`, `ℓ_fz`, `ℓ_gx`,
  -- `c_fred`, `ℓ_fred`
  obtain ⟨c, hc, k, hk, hest⟩ := exists_pos_globallyExponentiallyStableWithRate (s := s)
    (F := fun lam x => ∇ (L x) lam) (G := fun lam x => -∇ (fun y => L y lam) x) hs hε hF hG
    -- (B1) is (i), (B2) is (ii)
    hosL hc_g hℓ_fz hℓ_gx
    -- slow manifold `x⋆`, and (B3) is (iii)
    (fun lam => by simp [hxstar lam]) hf_r hc_fred hℓ_fred
    -- equilibrium `λ⋆`, and the threshold
    hlamstar hεstar
  exact ⟨k, hk, c, hc, hest⟩

/-- **The primal-dual equilibrium is the unique saddle point**: under the hypotheses of
`PrimalDual.gradient_eq_zero_iff`, if `L` is differentiable, convex in `x` and concave in `λ`,
then `(x⋆(λ⋆), λ⋆)` is the unique saddle point of `min_x max_λ L(x, λ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 7.13. -/
@[blueprint "ctds:cor:pd-re:saddle"
  (title := "Primal-dual dynamics: the unique saddle point")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:cor:pd-re:unique}, let moreover $\mathcal{L}$ be
    differentiable, $x \mapsto \mathcal{L}(x, \lambda)$ convex for every $\lambda$ and
    $\lambda \mapsto \mathcal{L}(x, \lambda)$ concave for every $x$.  Then
    $(x^\star(\lambda^\star), \lambda^\star)$ is the unique saddle point of
    $\min_{x \in X} \max_{\lambda \in \Lambda} \mathcal{L}(x, \lambda)$: for all $(x, \lambda)$,
    \[
      \mathcal{L}(x, \lambda') \le \mathcal{L}(x, \lambda) \le \mathcal{L}(x', \lambda)
      \text{ for all } x' \in X,\ \lambda' \in \Lambda
      \iff (x, \lambda) = \bigl(x^\star(\lambda^\star), \lambda^\star\bigr).
    \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~7.13. -/)
  (proof := /-- By \cref{thm:isSaddlePointOn-univ-iff-gradient-eq-zero}, $(x, \lambda)$ is a
    saddle point if and only if $\nabla_x \mathcal{L}(x, \lambda) = 0$ and
    $\nabla_\lambda \mathcal{L}(x, \lambda) = 0$, which by \cref{ctds:cor:pd-re:unique} holds
    exactly at $(x^\star(\lambda^\star), \lambda^\star)$. -/)]
theorem isSaddlePointOn_iff
    (hL : Differentiable ℝ (Function.uncurry L))
    (hconv : ∀ lam, ConvexOn ℝ univ fun x => L x lam)
    (hconc : ∀ x, ConcaveOn ℝ univ (L x))
    (hosL : ∀ lam, osL (fun x => -∇ (fun y => L y lam) x) ≤ ((-c_g : ℝ) : EReal))
    (hc_g : 0 < c_g)
    (hxstar : ∀ lam, ∇ (fun x => L x lam) (xstar lam) = 0)
    (hf_r : osL (fun lam => ∇ (L (xstar lam)) lam) ≤ ((-c_fred : ℝ) : EReal))
    (hc_fred : 0 < c_fred)
    (hlamstar : ∇ (L (xstar lamstar)) lamstar = 0)
    (x : X) (lam : Λ) :
    IsSaddlePointOn univ univ L x lam ↔ (x, lam) = (xstar lamstar, lamstar) := by
  -- saddle points are the stationary points, and the stationary point is unique
  rw [isSaddlePointOn_univ_iff_gradient_eq_zero (hconv lam) (hconc x)
    ((hL _).comp x (differentiableAt_id.prodMk (differentiableAt_const lam)))
    ((hL _).comp lam ((differentiableAt_const x).prodMk differentiableAt_id))]
  exact gradient_eq_zero_iff hosL hc_g hxstar hf_r hc_fred hlamstar x lam

end PrimalDual

end TwoTimescale
