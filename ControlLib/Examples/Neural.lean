/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import ControlLib.Contraction.Neural.NonEuclidean
import ControlLib.Examples.Lipschitz

/-!
# Examples of recurrent neural networks

The two-neuron Hopfield model with `tanh` activations and its Perron weight, and a two-neuron
firing-rate network that is contracting in a weighted `ℓ∞` norm but not in the unweighted one.
-/

@[expose] public section

open Matrix Set

namespace Neural

/-! ### The two-neuron Hopfield model -/

/-- For `a, b > 0`, `η = (√a, √b)` is an eigenvector of `A = [0, a; b, 0]` for `√(ab)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 10.3. -/
@[blueprint "ctds:exa:two-neuron-Hopfield-revisited:perron"
  (title := "Perron weight of the two-neuron synaptic matrix")
  (latexEnv := "example")
  (statement := /-- For $a, b > 0$ and $A = \left[\begin{smallmatrix} 0 & a \\ b & 0
    \end{smallmatrix}\right]$,
    $A \eta = \sqrt{ab}\, \eta$ with $\eta = (\sqrt a, \sqrt b)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Example~10.3. -/)
  (proof := /-- $a \sqrt b = \sqrt{ab} \sqrt a$ and $b \sqrt a = \sqrt{ab} \sqrt b$. -/)]
theorem two_neuron_mulVec {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    !![(0 : ℝ), a; b, 0] *ᵥ ![√a, √b] = √(a * b) • ![√a, √b] := by
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, Real.sqrt_mul ha.le]
  · linear_combination (-√b) * Real.mul_self_sqrt ha.le
  · linear_combination (-√a) * Real.mul_self_sqrt hb.le

/-- The two-neuron Hopfield model with `C = I`, `Φ = (tanh, tanh)` has
`osL_{∞,[η]⁻¹} = -1 + √(ab)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 10.3. -/
@[blueprint "ctds:exa:two-neuron-Hopfield-revisited:osL"
  (title := "One-sided Lipschitz constant of the two-neuron Hopfield model")
  (latexEnv := "example")
  (statement := /-- With $C = I_2$, $\Phi = (\tanh, \tanh)$ and $A$ as in
    \cref{ctds:exa:two-neuron-Hopfield-revisited:perron}, the Hopfield model
    (\cref{ctds:eq:Hopfield}) satisfies $\operatorname{osL}_{\infty,[\eta]^{-1}}(f_{\mathrm{HNN}})
    = -1 + \sqrt{ab}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Example~10.3. -/)
  (proof := /-- Jacobian $-I_2 + A[d]$, $d \in (0, 1]^2$, and the weighted row sums with the Perron
    weight. -/)]
theorem oneSidedLipschitz_two_neuron {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hη : ∀ i, 0 < ![√a, √b] i) (u : Fin 2 → ℝ) :
    (VectorNorm.weightedLinfty hη).oneSidedLipschitz univ
      (hopfieldField 1 !![(0 : ℝ), a; b, 0] (fun _ => Real.tanh) u) =
      ((-1 + √(a * b) : ℝ) : EReal) := by
  have hF : hopfieldField 1 !![(0 : ℝ), a; b, 0] (fun _ => Real.tanh) u =
      fun x => twoNeuronHopfield a b Real.tanh x u := by
    funext x
    rw [hopfieldField, hopfieldMap, twoNeuronHopfield,
      show Matrix.diagonal (1 : Fin 2 → ℝ) = 1 from diagonal_one, one_mulVec, ← add_assoc]
    rfl
  have h := RegularPairing.oneSidedLipschitzVec_twoNeuronHopfield_tanh ha hb hη
    (RegularPairing.ofNorm _) u
  rw [RegularPairing.ofNorm_oneSidedLipschitzVec] at h
  rw [hF, h]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [max_hopfield_terms_at_sqrt_weight ha hb]

/-- For `a, b > 0` with `ab < 1`, the Metzler majorant of `A = [0, a; b, 0]` has spectral
abscissa below `1`. -/
@[blueprint "lem:neural-spectralAbscissa-metzlerMajorant-two-neuron-lt"
  (title := "Spectral abscissa of the two-neuron synaptic matrix")
  (latexEnv := "lemma")
  (statement := /-- For $a, b > 0$ with $ab < 1$ and
    $A = \left[\begin{smallmatrix} 0 & a \\ b & 0 \end{smallmatrix}\right]$, the Metzler
    majorant of $A$ has spectral abscissa less than $1$. -/)
  (proof := /-- The Metzler majorant is $A$ itself.  With $\eta = (\sqrt a, \sqrt b)$,
    $A \eta = \sqrt{ab}\, \eta$ (\cref{ctds:exa:two-neuron-Hopfield-revisited:perron}), so the
    log norm of $A$ in $\|\cdot\|_{\infty,[\eta]^{-1}}$ is at most $\sqrt{ab}$, which bounds the
    spectral abscissa, and $\sqrt{ab} < 1$. -/)]
theorem spectralAbscissa_metzlerMajorant_two_neuron_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a * b < 1) :
    (metzlerMajorant !![(0 : ℝ), a; b, 0]).spectralAbscissa < 1 := by
  have hM : metzlerMajorant !![(0 : ℝ), a; b, 0] = !![(0 : ℝ), a; b, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [abs_of_pos ha, abs_of_pos hb]
  have hη : ∀ i, 0 < ![√a, √b] i := fun i => by
    fin_cases i
    · exact Real.sqrt_pos.2 ha
    · exact Real.sqrt_pos.2 hb
  have hμ : (VectorNorm.weightedLinfty hη).logNorm (metzlerMajorant !![(0 : ℝ), a; b, 0]) ≤
      √(a * b) := by
    rw [logNorm_linfty_diagonal_le_iff, hM, hM]
    intro i
    have h := congrFun (two_neuron_mulVec ha hb) i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    exact h.le
  have hs : √(a * b) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith
  exact ((spectralAbscissa_le_logNorm _ _).trans hμ).trans_lt hs

/-- For `ab < 1`, the two-neuron Hopfield model has a unique equilibrium for every constant input.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 10.3. -/
@[blueprint "ctds:exa:two-neuron-Hopfield-revisited:equilibrium"
  (title := "Unique equilibrium of the two-neuron Hopfield model")
  (latexEnv := "example")
  (statement := /-- If $ab < 1$, the two-neuron Hopfield model has a unique equilibrium for every
    constant input.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Example~10.3. -/)
  (proof := /-- Strong contractivity with rate $1 - \sqrt{ab}$
    (\cref{ctds:exa:two-neuron-Hopfield-revisited:osL}). -/)]
theorem existsUnique_two_neuron {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b < 1)
    (u : Fin 2 → ℝ) : ∃! x, hopfieldField 1 !![(0 : ℝ), a; b, 0] (fun _ => Real.tanh) u x = 0 :=
  existsUnique_hopfieldField_eq_zero_of_metzlerMajorant
    (spectralAbscissa_metzlerMajorant_two_neuron_lt ha hb hab)
    (fun _ => slopeRestricted_tanh) u

/-- For `ab < 1`, the equilibrium is globally exponentially stable.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 10.3. -/
@[blueprint "ctds:exa:two-neuron-Hopfield-revisited:GES"
  (title := "Exponential stability of the two-neuron Hopfield model")
  (latexEnv := "example")
  (statement := /-- If $ab < 1$, the equilibrium is globally exponentially stable, with contraction
    rate
    $1 - \sqrt{ab}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Example~10.3. -/)
  (proof := /-- \cref{ctds:exa:two-neuron-Hopfield-revisited:osL} and
    \cref{ctds:thm:main-contractivity-result:ii:equilibrium}. -/)]
theorem globallyExponentiallyStable_two_neuron {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a * b < 1) {u xe : Fin 2 → ℝ}
      (hxe : hopfieldField 1 !![(0 : ℝ), a; b, 0] (fun _ => Real.tanh) u xe = 0) :
    (ContinuousSystem.timeInvariant
        (fun z _ => hopfieldField 1 !![(0 : ℝ), a; b, 0] (fun _ => Real.tanh) u z)
        fun _ _ => ()).GloballyExponentiallyStable xe :=
  globallyExponentiallyStable_hopfieldField_of_metzlerMajorant
    (spectralAbscissa_metzlerMajorant_two_neuron_lt ha hb hab) (fun _ => slopeRestricted_tanh) hxe

/-- For `a = b = 1` and `u = 0`, the model is infinitesimally nonexpansive.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 10.3. -/
@[blueprint "ctds:exa:two-neuron-Hopfield-revisited:critical"
  (title := "The critical two-neuron Hopfield model is nonexpansive")
  (latexEnv := "example")
  (statement := /-- For $a = b = 1$ and $u = 0$, the two-neuron Hopfield model is infinitesimally
    nonexpansive with
    respect to $\|\cdot\|_{\infty,[\eta]^{-1}}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Example~10.3. -/)
  (proof := /-- \cref{ctds:exa:two-neuron-Hopfield-revisited:osL} with $ab = 1$. -/)]
theorem oneSidedLipschitz_two_neuron_critical
    (hη : ∀ i, 0 < ![√(1 : ℝ), √1] i) :
    (VectorNorm.weightedLinfty hη).oneSidedLipschitz univ
      (hopfieldField 1 !![(0 : ℝ), 1; 1, 0] (fun _ => Real.tanh) 0) ≤ 0 := by
  rw [oneSidedLipschitz_two_neuron one_pos one_pos hη 0]
  norm_num

/-! ### A two-neuron firing-rate network -/

/-- The Metzler majorant of `A = [-0.1, -1.3; -0.4, 0.1]` is `[-0.1, 1.3; 0.4, 0.1]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 10.10. -/
@[blueprint "ctds:exa:firing-rate-weighted-infinity:majorant"
  (title := "Metzler majorant of the two-neuron firing-rate network")
  (latexEnv := "example")
  (statement := /-- For $A = \left[\begin{smallmatrix} -0.1 & -1.3 \\ -0.4 & 0.1
    \end{smallmatrix}\right]$,
    $\lceil A \rceil_{\mathrm{Mzr}} = \left[\begin{smallmatrix} -0.1 & 1.3 \\ 0.4 & 0.1
    \end{smallmatrix}\right]$ (\cref{def:metzlerMajorant}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Example~10.10. -/)
  (proof := /-- Entrywise. -/)]
theorem metzlerMajorant_example : metzlerMajorant !![(-1 / 10 : ℝ), -13 / 10; -4 / 10, 1 / 10] =
    !![(-1 / 10 : ℝ), 13 / 10; 4 / 10, 1 / 10] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [metzlerMajorant_apply]

/-- `μ_∞(-I₂ + A) = max {-1.1 + 1.3, 0.4 - 0.9} = 0.2`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 10.10. -/
@[blueprint "ctds:exa:firing-rate-weighted-infinity:lognorm"
  (title := "Unweighted log norm of the two-neuron firing-rate network")
  (latexEnv := "example")
  (statement := /-- $\mu_\infty(-I_2 + A) = \max\{-1.1 + 1.3, 0.4 - 0.9\} = 0.2$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Example~10.10. -/)
  (proof := /-- The row-sum formula for $\mu_\infty$. -/)]
theorem logNorm_lpNorm_top_example :
    (VectorNorm.lpNorm ℝ ⊤).logNorm (-1 + !![(-1 / 10 : ℝ), -13 / 10; -4 / 10, 1 / 10]) = 2 / 10 :=
      by
  rw [logNorm_linfty]
  simp [Fin.univ_succ]
  norm_num

/-- **Jacobian of the `tanh` firing-rate field**: with `C = I`, the field
`x ↦ -x + tanh(Ax + u)` has Jacobian `-I + [1 - tanh²(Ax + u)] A` at `x`. -/
@[blueprint "lem:neural-hasJacobianAt-firingRateField-tanh"
  (title := "Jacobian of the $\\tanh$ firing-rate field")
  (latexEnv := "lemma")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$ and $u, x \in \mathbb{R}^n$, the firing-rate
    field $x \mapsto -x + \Phi(A x + u)$ (\cref{ctds:eq:firing-rate}, $C = I_n$) with
    $\Phi = (\tanh, \dots, \tanh)$ has at $x$ the Jacobian matrix (\cref{def:hasJacobianAt})
    $-I_n + [d] A$, with $d_i = 1 - \tanh^2((A x + u)_i)$. -/)
  (proof := /-- $\tanh' = 1 - \tanh^2$, so $\Phi$ has derivative $[d]$ at $A x + u$; apply the chain
    rule to $x \mapsto A x + u$. -/)]
theorem hasJacobianAt_firingRateField_tanh {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (u x : ι → ℝ) :
    HasJacobianAt (firingRateField 1 A (fun _ => Real.tanh) u)
      (-1 + Matrix.diagonal (fun i => 1 - Real.tanh ((A *ᵥ x + u) i) ^ 2) * A) x := by
  set d : ι → ℝ := fun i => 1 - Real.tanh ((A *ᵥ x + u) i) ^ 2
  have hΦ : HasFDerivAt (fun y => elementwiseMap (fun _ => Real.tanh) y)
      (Matrix.diagonal d).toCLM (A *ᵥ x + u) := by
    rw [hasFDerivAt_pi']
    intro i
    refine ((Real.hasDerivAt_tanh _).comp_hasFDerivAt (A *ᵥ x + u)
      (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ => ℝ) i (A *ᵥ x + u))).congr_fderiv ?_
    ext v
    simp [mulVec_diagonal, d]
  have hL : HasFDerivAt (fun y => A *ᵥ y + u) A.toCLM x :=
    A.toCLM.hasFDerivAt.add_const u
  have hf : firingRateField 1 A (fun _ => Real.tanh) u =
      -id + (fun y => elementwiseMap (fun _ => Real.tanh) y) ∘ fun y => A *ᵥ y + u := by
    funext y
    rw [firingRateField, firingRateMap, show Matrix.diagonal (1 : ι → ℝ) = 1 from diagonal_one,
      one_mulVec]
    rfl
  rw [HasJacobianAt, hf]
  refine (((hasFDerivAt_id x).neg).add (hΦ.comp x hL)).congr_fderiv ?_
  ext v i
  simp [mulVec_mulVec, add_mulVec, neg_mulVec]

/-- With `C = I₂`, `Φ = (tanh, tanh)` and `u = (0, -1)`, `osL_∞(f_FR) = 0.2 > 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 10.10. -/
@[blueprint "ctds:exa:firing-rate-weighted-infinity:osL"
  (title := "The two-neuron firing-rate network is not contracting in the unweighted norm")
  (latexEnv := "example")
  (statement := /-- With $C = I_2$, $\Phi = (\tanh, \tanh)$ and $u = (0, -1)$,
    $\operatorname{osL}_\infty(f_{\mathrm{FR}}) = 0.2 > 0$: the model is not strongly
    infinitesimally
    contracting with respect to $\|\cdot\|_\infty$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Example~10.10. -/)
  (proof := /-- Upper bound from \cref{ctds:thm:neural-non-Euclidean:bounds:firing-rate}; at the
    point
    with $A x + u = 0$ the Jacobian is $-I_2 + A$. -/)]
theorem oneSidedLipschitz_lpNorm_top_example :
    (VectorNorm.lpNorm ℝ ⊤).oneSidedLipschitz univ
      (firingRateField 1 !![(-1 / 10 : ℝ), -13 / 10; -4 / 10, 1 / 10] (fun _ => Real.tanh)
      ![0, -1]) = ((2 / 10 : ℝ) : EReal) := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := !![(-1 / 10 : ℝ), -13 / 10; -4 / 10, 1 / 10]
  rw [VectorNorm.oneSidedLipschitz_eq_iSup_logNorm _ isOpen_univ convex_univ
    (fun x _ => hasJacobianAt_firingRateField_tanh A ![0, -1] x)]
  refine le_antisymm (iSup₂_le fun x _ => EReal.coe_le_coe_iff.2 ?_)
    (le_iSup₂_of_le ![-130 / 53, 10 / 53] (mem_univ _) (le_of_eq ?_))
  · -- the slopes `dᵢ = 1 - tanh²` lie in `[0, 1]`, and the row terms are `-1 + 1.2 d₀`,
    -- `-1 + 0.5 d₁`
    set d : Fin 2 → ℝ := fun i => 1 - Real.tanh ((A *ᵥ x + (![0, -1] : Fin 2 → ℝ)) i) ^ 2
    have hd0 : ∀ i, 0 ≤ d i := fun i => sub_nonneg.2 (Real.tanh_sq_lt_one _).le
    have hd1 : ∀ i, d i ≤ 1 := fun i => by
      simp only [d]
      nlinarith [sq_nonneg (Real.tanh ((A *ᵥ x + (![0, -1] : Fin 2 → ℝ)) i))]
    rw [logNorm_linfty]
    refine Finset.sup'_le _ _ fun i _ => ?_
    fin_cases i
    · norm_num [A, Fin.univ_succ, abs_of_nonneg (hd0 0)]
      linarith [hd1 0]
    · norm_num [A, Fin.univ_succ, abs_of_nonneg (hd0 1)]
      linarith [hd1 1]
  · have hx : A *ᵥ ![-130 / 53, 10 / 53] + ![0, -1] = 0 := by
      ext i
      fin_cases i <;> simp [A] <;> norm_num
    simp only [hx, Pi.zero_apply, Real.tanh_zero]
    norm_num
    rw [logNorm_lpNorm_top_example]
    norm_num

/-- `α(M) = √0.53`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 10.10. -/
@[blueprint "ctds:exa:firing-rate-weighted-infinity:abscissa"
  (title := "Spectral abscissa of the majorant")
  (latexEnv := "example")
  (statement := /-- $\alpha(M) = \sqrt{0.53} \approx 0.728$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Example~10.10. -/)
  (proof := /-- The eigenvalues of $M$ are $\pm\sqrt{0.01 + 0.52}$. -/)]
theorem spectralAbscissa_majorant_example :
    !![(-1 / 10 : ℝ), 13 / 10; 4 / 10, 1 / 10].spectralAbscissa = √(53 / 100) := by
  have ht : (!![(-1 / 10 : ℝ), 13 / 10; 4 / 10, 1 / 10]).trace = 0 := by
    simp [trace_fin_two]
    norm_num
  have hd : (!![(-1 / 10 : ℝ), 13 / 10; 4 / 10, 1 / 10]).det = -53 / 100 := by
    simp [det_fin_two]
    norm_num
  rw [spectralAbscissa_fin_two_of_discrim_nonneg _ (by rw [ht, hd]; norm_num), ht, hd,
    show (0 : ℝ) ^ 2 - 4 * (-53 / 100) = 2 ^ 2 * (53 / 100) by norm_num,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

/-- `v = ((√0.53 - 0.1)/0.4, 1) ≈ (1.570, 1)` is a right eigenvector of `M` for `√0.53`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 10.10. -/
@[blueprint "ctds:exa:firing-rate-weighted-infinity:eigenvector"
  (title := "Right dominant eigenvector of the majorant")
  (latexEnv := "example")
  (statement := /-- $v = ((\sqrt{0.53} - 0.1)/0.4, 1) \approx (1.570, 1)$ satisfies $M v =
    \sqrt{0.53}\, v$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Example~10.10. -/)
  (proof := /-- Direct computation with $(\sqrt{0.53})^2 = 0.53$. -/)]
theorem majorant_mulVec_example :
    !![(-1 / 10 : ℝ), 13 / 10; 4 / 10, 1 / 10] *ᵥ ![(√(53 / 100) - 1 / 10) / (4 / 10), 1] =
      √(53 / 100) • ![(√(53 / 100) - 1 / 10) / (4 / 10), 1] := by
  have key : ∀ s : ℝ, s * s = 53 / 100 →
      !![(-1 / 10 : ℝ), 13 / 10; 4 / 10, 1 / 10] *ᵥ ![(s - 1 / 10) / (4 / 10), 1] =
        s • ![(s - 1 / 10) / (4 / 10), 1] := fun s hs => by
    ext i
    fin_cases i
    · simp [mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination (-5 / 2) * hs
    · simp [mulVec, dotProduct, Fin.sum_univ_two]
      ring
  exact key _ (Real.mul_self_sqrt (by norm_num))

/-- The model is strongly infinitesimally contracting with respect to `‖·‖_{∞,[v]⁻¹}`, with rate
`1 - √0.53 ≈ 0.272`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Example 10.10. -/
@[blueprint "ctds:exa:firing-rate-weighted-infinity:contracting"
  (title := "The two-neuron firing-rate network is contracting in a weighted norm")
  (latexEnv := "example")
  (statement := /-- The model is strongly infinitesimally contracting with respect to
    $\|\cdot\|_{\infty,[v]^{-1}}$,
    with rate $1 - \sqrt{0.53} \approx 0.272$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Example~10.10. -/)
  (proof := /-- \cref{lem:neural-Metzler-firing-rate-of-eigenvector} with
    \cref{ctds:exa:firing-rate-weighted-infinity:majorant},
    \cref{ctds:exa:firing-rate-weighted-infinity:abscissa} and
    \cref{ctds:exa:firing-rate-weighted-infinity:eigenvector}. -/)]
theorem oneSidedLipschitz_weightedLinfty_example
    (hv : ∀ i, 0 < ![(√(53 / 100) - 1 / 10) / (4 / 10), 1] i) :
    (VectorNorm.weightedLinfty hv).oneSidedLipschitz univ
      (firingRateField 1 !![(-1 / 10 : ℝ), -13 / 10; -4 / 10, 1 / 10] (fun _ => Real.tanh) ![0, -1])
      ≤
      ((-(1 - √(53 / 100)) : ℝ) : EReal) := by
  have hα : (metzlerMajorant !![(-1 / 10 : ℝ), -13 / 10; -4 / 10, 1 / 10]).spectralAbscissa =
      √(53 / 100) := by
    rw [metzlerMajorant_example, spectralAbscissa_majorant_example]
  have hs : √(53 / 100) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    norm_num
  have h := oneSidedLipschitz_firingRateField_le_of_metzlerMajorant hv
    (by rw [hα, metzlerMajorant_example, majorant_mulVec_example])
    (fun _ => slopeRestricted_tanh) ![0, -1]
  rwa [hα, max_eq_right (Real.sqrt_nonneg _)] at h

end Neural
