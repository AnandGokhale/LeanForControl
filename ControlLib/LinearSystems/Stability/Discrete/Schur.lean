/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Analysis.SpectralRadius
public import ControlLib.LinearSystems.Stability.DefsStability
public import ControlLib.MatrixAlgebra.Complexify
public import ControlLib.MatrixAlgebra.Spectrum
public import ControlLib.Contraction.Norms.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Architect

/-!
# `LinearSystems.Stability.Discrete.Schur`

The Schur condition (every eigenvalue in the open unit disc) as a condition on the powers of
`A`: it is equivalent to `Aᵏ → 0` and to a geometric envelope `‖Aᵏ‖ ≤ C ρᵏ` with `ρ < 1`.  The
discrete-time counterpart of `LinearSystems.Stability.Continuous.Hurwitz`, with `Aᵏ` in place of
`e^{At}`; no system semantics appear.

* `IsSchur.exists_norm_pow_le` — Schur gives a geometric envelope.  The spectral radius of `A`
  over `ℂ` is below `1`, so by Gelfand's formula some power `Aᵐ` contracts, and the contraction
  per block of `m` steps spreads to a geometric rate.
* `isSchur_of_tendsto_pow` — conversely, if `Aᵏ → 0` then `A` is Schur: an eigenvector with
  `|μ| ≥ 1` would have `‖Aᵏ v‖ = |μ|ᵏ ‖v‖ ≥ ‖v‖`.
* `isSchur_fin_two_iff`, `isSchur_fin_two_iff_of_isNonnegative` — the `2 × 2` Schur test by
  trace and determinant, and its form for nonnegative matrices.
* `Matrix.exists_norm_pow_le_of_realSpectralRadius_lt` — `‖Aᵐ‖ ≤ k qᵐ` for every `q > ρ(A)`.

Norms are the `L∞` operator norm, as on the continuous side.

Reference: Hespanha, *Linear Systems Theory* (2nd ed.), Chapter 8, Theorem 8.3.
-/

@[expose] public section

namespace LinearSystems

open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ## Schur gives a geometric envelope -/

omit [DecidableEq X] in
/-- **A Schur matrix has spectral radius below one** over `ℂ`. -/
lemma IsSchur.spectralRadius_lt_one [Nonempty X] {A : Matrix X X ℝ} (hA : IsSchur A) :
    spectralRadius ℂ A.complexify < 1 := by
  classical
  refine spectrum.spectralRadius_lt_of_forall_lt _ fun z hz => ?_
  obtain ⟨v, hv, hAv⟩ := (Matrix.mem_spectrum_iff_exists_eigenpair _ _).1 hz
  exact_mod_cast hA z v hv hAv

/-- Under the Schur condition some positive power of `A` is a strict contraction. -/
private lemma IsSchur.exists_pow_norm_lt_one {A : Matrix X X ℝ} (hA : IsSchur A) :
    ∃ m : ℕ, 0 < m ∧ ‖A ^ m‖ < 1 := by
  rcases isEmpty_or_nonempty X with _ | _
  · refine ⟨1, one_pos, ?_⟩
    rw [Subsingleton.elim (A ^ 1) 0]
    simp
  · obtain ⟨m, hm0, hm⟩ := exists_pow_norm_lt_one_of_spectralRadius_lt_one A.complexify
      hA.spectralRadius_lt_one
    refine ⟨m, hm0, ?_⟩
    calc ‖A ^ m‖ = ‖(A ^ m).complexify‖ := (Matrix.linfty_opNorm_complexify _).symm
      _ = ‖A.complexify ^ m‖ := by rw [Matrix.complexify_pow]
      _ < 1 := hm

/-- **Schur implies a geometric envelope.**  If every eigenvalue of `A` lies in the open unit
disc, then `‖Aᵏ‖ ≤ C ρᵏ` for some `C > 0` and `0 ≤ ρ < 1`.

Some power `Aᵐ` contracts, `‖Aᵐ‖ ≤ c < 1`.  Writing `k = r + m q` with `r < m`,
`‖Aᵏ‖ ≤ ‖Aʳ‖ ‖Aᵐ‖^q ≤ M c^q`, with `M` the largest `‖Aʳ‖`, `r < m`; and `c^q = ρ^{mq}` for
`ρ = c^{1/m}`, which costs one factor `c⁻¹` against `ρᵏ`.

Reference: Hespanha, *Linear Systems Theory* (2nd ed.), Chapter 8, Theorem 8.3. -/
@[blueprint "thm:isSchur-exists-norm-pow-le"
  (title := "A Schur matrix has geometrically decaying powers")
  (statement := /-- If $A$ is Schur (\cref{def:stability-isSchur}) then there are $C > 0$ and
    $0 \le \rho < 1$ with
    \[
      \|A^{k}\| \le C\,\rho^{k}, \qquad \forall\, k \in \mathbb{N}.
    \]

    Reference: Hespanha, \emph{Linear Systems Theory} (2nd ed.), Chapter 8, Theorem 8.3.
  -/)
  (proof := /-- The spectral radius of $A_{\mathbb C}$ is below $1$, so by Gelfand's formula
    (\cref{lem:exists-pow-norm-lt-one}) some power has $\|A^{m}\| < 1$; fix
    $\|A^{m}\| \le c < 1$ with $c > 0$, and let $M$ bound $\|A^{r}\|$ for $r < m$.  Writing
    $k = r + mq$ with $r < m$, submultiplicativity gives $\|A^{k}\| \le M c^{q}$, and with
    $\rho = c^{1/m}$, $c^{q} = \rho^{mq} \le \rho^{k}/c$. -/)]
theorem IsSchur.exists_norm_pow_le {A : Matrix X X ℝ} (hA : IsSchur A) :
    ∃ C > (0 : ℝ), ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ k : ℕ, ‖A ^ k‖ ≤ C * ρ ^ k := by
  obtain ⟨m, hm0, hmc⟩ := hA.exists_pow_norm_lt_one
  -- The contraction factor `c`, kept away from `0`, and the per-step rate `ρ = c^{1/m}`.
  set c := max ‖A ^ m‖ (1 / 2) with hc_def
  have hc0 : 0 < c := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hc1 : c < 1 := max_lt hmc (by norm_num)
  have hAm : ‖A ^ m‖ ≤ c := le_max_left _ _
  have hm0' : (0 : ℝ) < m := by exact_mod_cast hm0
  set ρ := c ^ ((m : ℝ)⁻¹) with hρ_def
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hc0 _
  have hρ1 : ρ < 1 := Real.rpow_lt_one hc0.le hc1 (inv_pos.mpr hm0')
  have hρm : ρ ^ m = c := by
    rw [hρ_def, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le, inv_mul_cancel₀ hm0'.ne',
      Real.rpow_one]
  -- `M` bounds one block.
  set M := ∑ r ∈ Finset.range m, ‖A ^ r‖ with hM_def
  have hM : ∀ r < m, ‖A ^ r‖ ≤ M := fun r hr =>
    Finset.single_le_sum (f := fun r => ‖A ^ r‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.mpr hr)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨M / c + 1, by positivity, ρ, hρ0.le, hρ1, fun k => ?_⟩
  -- Split `k = r + m q` with `r < m`.
  set q := k / m with hq_def
  set r := k % m with hr_def
  have hk : k = r + m * q := (Nat.mod_add_div k m).symm
  have hr : r < m := Nat.mod_lt k hm0
  -- `‖Aᵏ‖ ≤ M c^q`.
  have hblock : ‖A ^ k‖ ≤ M * c ^ q := by
    rw [hk, pow_add, pow_mul]
    rcases Nat.eq_zero_or_pos q with hq0 | hqpos
    · rw [hq0, pow_zero, mul_one, pow_zero, mul_one]
      exact hM r hr
    · calc ‖A ^ r * (A ^ m) ^ q‖ ≤ ‖A ^ r‖ * ‖(A ^ m) ^ q‖ := norm_mul_le _ _
        _ ≤ M * c ^ q := by
          refine mul_le_mul (hM r hr) ((norm_pow_le' _ hqpos).trans ?_) (norm_nonneg _) hM0
          exact pow_le_pow_left₀ (norm_nonneg _) hAm q
  -- `c · c^q ≤ ρᵏ`, since `c^q = ρ^{mq}` and `ρ^m ≤ ρ^r`.
  have hcq : c * c ^ q ≤ ρ ^ k := by
    calc c * c ^ q = ρ ^ m * ρ ^ (m * q) := by rw [hρm, pow_mul, hρm]
      _ ≤ ρ ^ r * ρ ^ (m * q) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hρ0.le hρ1.le hr.le) (by positivity)
      _ = ρ ^ k := by rw [← pow_add, ← hk]
  have hMρ : M * c ^ q ≤ M / c * ρ ^ k := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc0]
    nlinarith [mul_le_mul_of_nonneg_left hcq hM0]
  calc ‖A ^ k‖ ≤ M / c * ρ ^ k := hblock.trans hMρ
    _ ≤ (M / c + 1) * ρ ^ k := by nlinarith [pow_nonneg hρ0.le k]

/-- The geometric envelope applied to a state. -/
@[blueprint "thm:isSchur-exists-norm-pow-mulVec-le"
  (title := "Geometric decay of the state under a Schur matrix")
  (statement := /-- If $A$ is Schur (\cref{def:stability-isSchur}) then there are $C > 0$ and
    $0 \le \rho < 1$ with $\|A^{k}x\| \le C\,\rho^{k}\,\|x\|$ for every $k$ and $x$. -/)
  (proof := /-- \cref{thm:isSchur-exists-norm-pow-le} and
    $\|Ax\|_{\infty} \le \|A\|_{\infty}\|x\|_{\infty}$. -/)]
theorem IsSchur.exists_norm_pow_mulVec_le {A : Matrix X X ℝ} (hA : IsSchur A) :
    ∃ C > (0 : ℝ), ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ (k : ℕ) (x : X → ℝ),
      ‖A ^ k *ᵥ x‖ ≤ C * ρ ^ k * ‖x‖ := by
  obtain ⟨C, hC, ρ, hρ0, hρ1, h⟩ := hA.exists_norm_pow_le
  exact ⟨C, hC, ρ, hρ0, hρ1, fun k x =>
    (Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right (h k) (norm_nonneg x))⟩

/-! ## Decay forces the Schur condition -/

section Matrices

variable (A : Matrix X X ℝ)

/-- **Decay implies Schur.**  If `Aᵏ → 0` then every eigenvalue of `A` lies in the open unit
disc: an eigenvector `v` with `|μ| ≥ 1` has `‖Aᵏ v‖ = |μ|ᵏ ‖v‖ ≥ ‖v‖ > 0`. -/
@[blueprint "thm:isSchur-of-tendsto-pow"
  (title := "Decay of the matrix powers forces the Schur condition")
  (statement := /-- If $A^{k} \to 0$ as $k \to \infty$ then $A$ is Schur
    (\cref{def:stability-isSchur}).

    Reference: Hespanha, \emph{Linear Systems Theory} (2nd ed.), Chapter 8, Theorem 8.3.
  -/)
  (proof := /-- Suppose $|\mu| \ge 1$ for an eigenpair $(\mu, v)$ of $A_{\mathbb C}$ with
    $v \ne 0$.  Complexification is continuous, so $A^{k}_{\mathbb C}v \to 0$; but
    $A^{k}_{\mathbb C}v = \mu^{k}v$ (\cref{lem:pow-mulVec-eigenpair}) has norm
    $|\mu|^{k}\|v\| \ge \|v\| > 0$. -/)]
theorem isSchur_of_tendsto_pow (hmat : Tendsto (fun k : ℕ => A ^ k) atTop (𝓝 0)) :
    IsSchur A := by
  intro μ v hv hAv
  by_contra hμ
  push Not at hμ
  -- Complexifying and applying to `v` is continuous, so the limit carries across to `ℂ`.
  have hcx : Tendsto (fun k : ℕ => ‖(A ^ k).complexify *ᵥ v‖) atTop (𝓝 0) := by
    have hcont : Continuous fun M : Matrix X X ℝ => M.complexify *ᵥ v :=
      Continuous.matrix_mulVec
        (continuous_id.matrix_map (by simpa using Complex.continuous_ofReal)) continuous_const
    simpa using ((hcont.tendsto 0).comp hmat).norm
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  obtain ⟨k, hlt⟩ := (hcx.eventually_lt_const hv0).exists
  refine absurd hlt (not_lt.2 ?_)
  calc ‖v‖ = 1 * ‖v‖ := (one_mul _).symm
    _ ≤ ‖μ‖ ^ k * ‖v‖ := mul_le_mul_of_nonneg_right (one_le_pow₀ hμ) (norm_nonneg v)
    _ = ‖(A ^ k).complexify *ᵥ v‖ := by
        rw [Matrix.complexify_pow, Matrix.pow_mulVec_of_mulVec_eq_smul hAv, norm_smul,
          norm_pow]

/-- Pointwise decay of `Aᵏ x` on real states upgrades to decay of `Aᵏ`: the standard basis
vectors return its columns. -/
private lemma tendsto_pow_of_tendsto_pow_mulVec
    (h : ∀ x : X → ℝ, Tendsto (fun k : ℕ => A ^ k *ᵥ x) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => A ^ k) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have hcol := tendsto_pi_nhds.1 (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one, Matrix.col_apply] using hcol

/-- Pointwise decay of the state on real initial conditions forces the Schur condition. -/
@[blueprint "thm:isSchur-of-tendsto-pow-mulVec"
  (title := "Pointwise decay of the state forces the Schur condition")
  (statement := /-- If $A^{k}x \to 0$ as $k \to \infty$ for every real state $x$, then $A$ is
    Schur (\cref{def:stability-isSchur}). -/)
  (proof := /-- The standard basis vectors return the columns of $A^{k}$, so $A^{k} \to 0$;
    apply \cref{thm:isSchur-of-tendsto-pow}. -/)]
theorem isSchur_of_tendsto_pow_mulVec
    (h : ∀ x : X → ℝ, Tendsto (fun k : ℕ => A ^ k *ᵥ x) atTop (𝓝 0)) : IsSchur A :=
  isSchur_of_tendsto_pow A (tendsto_pow_of_tendsto_pow_mulVec A h)

/-! ## The equivalences -/

/-- A geometric envelope for `‖Aᵏ‖` makes `Aᵏ` vanish. -/
private lemma tendsto_pow_of_norm_pow_le {C ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hbd : ∀ k : ℕ, ‖A ^ k‖ ≤ C * ρ ^ k) : Tendsto (fun k : ℕ => A ^ k) atTop (𝓝 0) :=
  squeeze_zero_norm hbd (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul C)

/-- `A` is Schur exactly when `Aᵏ → 0`. -/
@[blueprint "thm:isSchur-iff-tendsto-pow"
  (title := "Schur is decay of the matrix powers")
  (statement := /-- A real square matrix $A$ is Schur (\cref{def:stability-isSchur}) if and only
    if $A^{k} \to 0$ as $k \to \infty$. -/)
  (proof := /-- Forwards, \cref{thm:isSchur-exists-norm-pow-le} supplies a geometric envelope;
    backwards is \cref{thm:isSchur-of-tendsto-pow}. -/)]
theorem isSchur_iff_tendsto_pow : IsSchur A ↔ Tendsto (fun k : ℕ => A ^ k) atTop (𝓝 0) := by
  refine ⟨fun hA => ?_, isSchur_of_tendsto_pow A⟩
  obtain ⟨C, -, ρ, hρ0, hρ1, hbd⟩ := hA.exists_norm_pow_le
  exact tendsto_pow_of_norm_pow_le A hρ0 hρ1 hbd

/-- `A` is Schur exactly when `‖Aᵏ‖` admits a geometric envelope. -/
@[blueprint "thm:isSchur-iff-exists-norm-pow-le"
  (title := "Schur is a geometric envelope for the matrix powers")
  (statement := /-- A real square matrix $A$ is Schur (\cref{def:stability-isSchur}) if and only
    if there are $C > 0$ and $0 \le \rho < 1$ with $\|A^{k}\| \le C\rho^{k}$ for all $k$. -/)
  (proof := /-- Forwards is \cref{thm:isSchur-exists-norm-pow-le}; backwards, the envelope
    forces $A^{k} \to 0$ and \cref{thm:isSchur-iff-tendsto-pow} applies. -/)]
theorem isSchur_iff_exists_norm_pow_le :
    IsSchur A ↔ ∃ C > (0 : ℝ), ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ k : ℕ, ‖A ^ k‖ ≤ C * ρ ^ k := by
  refine ⟨fun hA => hA.exists_norm_pow_le, ?_⟩
  rintro ⟨C, -, ρ, hρ0, hρ1, hbd⟩
  exact (isSchur_iff_tendsto_pow A).2 (tendsto_pow_of_norm_pow_le A hρ0 hρ1 hbd)

end Matrices

/-! ## The `2 × 2` Schur test

A real `2 × 2` matrix is Schur exactly when three inequalities in its trace and determinant hold;
for a nonnegative matrix two inequalities in the entries suffice. -/

section TwoByTwo

/-- **The `2 × 2` Schur test**: a real `2 × 2` matrix `A` is Schur if and only if
`1 - tr A + det A > 0`, `1 + tr A + det A > 0` and `det A < 1`.  For `A = !![a, b; c, d]`
these are `(1 - a)(1 - d) > b c`, `(1 + a)(1 + d) > b c` and `a d - b c < 1`
(`Matrix.det_fin_two_of`, `Matrix.trace_fin_two_of`).

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E3.2 (i). -/
@[blueprint "ctds:ex:2x2-Schur:i"
  (title := "Schur test for $2 \\times 2$ matrices")
  (statement := /-- A matrix $A \in \mathbb{R}^{2 \times 2}$ is Schur
    (\cref{def:stability-isSchur}) if and only if
    \[
      1 - \operatorname{tr}(A) + \det(A) > 0, \quad 1 + \operatorname{tr}(A) + \det(A) > 0
      \quad\text{and}\quad 1 - \det(A) > 0;
    \]
    for $A = \begin{bmatrix} a & b \\ c & d \end{bmatrix}$ these read $(1 - a)(1 - d) > bc$,
    $(1 + a)(1 + d) > bc$ and $1 > ad - bc$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E3.2~(i). -/)
  (proof := /-- The eigenvalues $\lambda_1, \lambda_2$ of $A$, the roots of its characteristic
    polynomial $s^2 - \operatorname{tr}(A) s + \det(A)$ counted with multiplicity
    (these roots are exactly the eigenvalues, \cref{lem:exists-eigenpair-fin-two-iff}), satisfy
    \[
      1 - \operatorname{tr}(A) + \det(A) = (1 - \lambda_1)(1 - \lambda_2), \quad
      1 + \operatorname{tr}(A) + \det(A) = (1 + \lambda_1)(1 + \lambda_2), \quad
      1 - \det(A) = 1 - \lambda_1 \lambda_2.
    \]
    If they are real, the first two products are positive if and only if both eigenvalues lie
    in $(-1, 1)$, both exceed $1$, or both are below $-1$; in the last two cases
    $\lambda_1 \lambda_2 > 1$, so with the third inequality the conditions hold if and only if
    both lie in $(-1, 1)$.  Otherwise $\lambda_2 = \overline{\lambda_1} \notin \mathbb{R}$: the
    first two products are $|1 \mp \lambda_1|^2 > 0$, and $1 - \det(A) = 1 - |\lambda_1|^2$ is
    positive if and only if $|\lambda_1| = |\lambda_2| < 1$. -/)]
theorem isSchur_fin_two_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsSchur A ↔ 0 < 1 - A.trace + A.det ∧ 0 < 1 + A.trace + A.det ∧ A.det < 1 := by
  -- `A` is Schur when every root of `s² - t s + D` lies in the open unit disc
  have hroot : IsSchur A ↔ ∀ μ : ℂ, μ ^ 2 - A.trace * μ + A.det = 0 → ‖μ‖ < 1 :=
    ⟨fun h μ hμ => by
      obtain ⟨v, hv, hAv⟩ := (exists_eigenpair_fin_two_iff A μ).2 hμ
      exact h μ v hv hAv,
    fun h μ v hv hAv => h μ ((exists_eigenpair_fin_two_iff A μ).1 ⟨v, hv, hAv⟩)⟩
  rw [hroot]
  set t := A.trace
  set D := A.det
  constructor
  · intro h
    rcases le_or_gt 0 (t ^ 2 - 4 * D) with hΔ | hΔ
    · -- two real roots `λ₁,₂ = (t ± √(t² - 4D)) / 2` in `(-1, 1)`, with `λ₁ + λ₂ = t` and
      -- `λ₁ λ₂ = D`
      have hs := Real.sq_sqrt hΔ
      set s := √(t ^ 2 - 4 * D)
      have h₁ := h ((t + s) / 2 : ℝ) (by
        exact_mod_cast (by linear_combination hs / 4 :
          ((t + s) / 2) ^ 2 - t * ((t + s) / 2) + D = 0))
      have h₂ := h ((t - s) / 2 : ℝ) (by
        exact_mod_cast (by linear_combination hs / 4 :
          ((t - s) / 2) ^ 2 - t * ((t - s) / 2) + D = 0))
      rw [Complex.norm_real, Real.norm_eq_abs, abs_lt] at h₁ h₂
      refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · -- a conjugate pair `t / 2 ± i √(4D - t²) / 2`, of modulus `√D`
      have hw := Real.sq_sqrt (by linarith : 0 ≤ 4 * D - t ^ 2)
      set w := √(4 * D - t ^ 2)
      have hμ := h ⟨t / 2, w / 2⟩ <| Complex.ext
        (by simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re]
            linear_combination -hw / 4)
        (by simp only [sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im]
            ring)
      rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_mk] at hμ
      refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨h₁, h₂, hD⟩ μ hμ
    have hre : μ.re * μ.re - μ.im * μ.im - t * μ.re + D = 0 := by
      simpa [sq] using congrArg Complex.re hμ
    have him : μ.re * μ.im + μ.im * μ.re - t * μ.im = 0 := by
      simpa [sq] using congrArg Complex.im hμ
    rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    rcases eq_or_ne μ.im 0 with hy | hy
    · -- a real root `x`; the other root is `t - x`, and `x (t - x) = D`
      rw [hy] at hre ⊢
      set x := μ.re
      have hprod : (1 - t + D) * (1 + t + D) = (1 - x ^ 2) * (1 - (t - x) ^ 2) := by
        rw [show D = x * (t - x) by linear_combination hre]
        ring
      have hpos := hprod ▸ mul_pos h₁ h₂
      by_contra! hx
      -- both roots lie outside `[-1, 1]`, so `D² > 1`, while `-1 < D < 1`
      have hy2 : 1 < (t - x) ^ 2 := by nlinarith
      have hD2 : 1 < D ^ 2 := by
        rw [show D = x * (t - x) by linear_combination hre, mul_pow]
        nlinarith
      nlinarith
    · -- a non-real root has `Re μ = t / 2` and `|μ|² = D`
      have hx : μ.im * (2 * μ.re - t) = 0 := by linear_combination him
      have hx' := (mul_eq_zero.1 hx).resolve_left hy
      nlinarith

/-- **The `2 × 2` Schur test for nonnegative matrices**: a nonnegative matrix `!![a, b; c, d]`
is Schur if and only if `(1 - a)(1 - d) > b c` and `a + d < 2`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E3.2 (ii). -/
@[blueprint "ctds:ex:2x2-Schur:ii"
  (title := "Schur test for $2 \\times 2$ nonnegative matrices")
  (statement := /-- Let $A = \begin{bmatrix} a & b \\ c & d \end{bmatrix} \in
    \mathbb{R}^{2 \times 2}$ be nonnegative (\cref{def:isNonnegative}).  Then $A$ is Schur
    (\cref{def:stability-isSchur}) if and only if
    \[
      (1 - a)(1 - d) > bc \quad\text{and}\quad a + d < 2.
    \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E3.2~(ii). -/)
  (proof := /-- Note $1 - \operatorname{tr}(A) + \det(A) = (1 - a)(1 - d) - bc$ and
    $1 + \operatorname{tr}(A) + \det(A) = (1 + a)(1 + d) - bc$.  If $A$ is Schur,
    \cref{ctds:ex:2x2-Schur:i} gives $(1 - a)(1 - d) > bc$ and
    $a + d = \operatorname{tr}(A) < 1 + \det(A) < 2$.  Conversely, $bc \ge 0$ forces
    $(1 - a)(1 - d) > 0$, and $a + d < 2$ excludes $a, d \ge 1$, so $0 \le a, d < 1$.  Then
    $\det(A) = ad - bc \le ad < 1$, and $(1 + a)(1 + d) - (1 - a)(1 - d) = 2(a + d) \ge 0$ gives
    $(1 + a)(1 + d) > bc$; \cref{ctds:ex:2x2-Schur:i} applies. -/)]
theorem isSchur_fin_two_iff_of_isNonnegative {a b c d : ℝ}
    (hA : IsNonnegative !![a, b; c, d]) :
    IsSchur !![a, b; c, d] ↔ b * c < (1 - a) * (1 - d) ∧ a + d < 2 := by
  have ha : 0 ≤ a := by simpa using hA 0 0
  have hb : 0 ≤ b := by simpa using hA 0 1
  have hc : 0 ≤ c := by simpa using hA 1 0
  have hd : 0 ≤ d := by simpa using hA 1 1
  rw [isSchur_fin_two_iff, det_fin_two_of, trace_fin_two_of]
  refine ⟨fun ⟨h₁, _, hdet⟩ => ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ => ?_⟩
  have hbc := mul_nonneg hb hc
  -- `(1 - a)(1 - d) > 0` and `a + d < 2` give `a, d < 1`
  have ha1 : a < 1 := by by_contra! h; nlinarith
  have hd1 : d < 1 := by by_contra! h; nlinarith
  refine ⟨by linarith, by nlinarith, by nlinarith⟩

end TwoByTwo

end LinearSystems

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **A Schur matrix is one with spectral radius below one**: `A` is Schur if and only if
`ρ(A) < 1`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.3.4. -/
@[blueprint "ctds:sec:spectral:isSchur-iff"
  (title := "Schur matrices through the spectral radius")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$, $A$ is Schur
    (\cref{def:stability-isSchur}) if and only if its spectral radius
    (\cref{ctds:sec:spectral:spectral-radius}) is less than one: $\rho(A) < 1$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.3.4. -/)
  (proof := /-- The eigenvalues of $A$ are the elements of its complex spectrum
    (\cref{lem:mem-spectrum-iff-exists-eigenpair}).  If every eigenvalue has modulus less than
    one, then either the spectrum is empty and $\rho(A) = 0$, or $\rho(A)$ is the modulus of one of
    the finitely many eigenvalues; in both cases $\rho(A) < 1$.  Conversely every eigenvalue has
    modulus at most $\rho(A)$ (\cref{lem:norm-le-realSpectralRadius}). -/)]
theorem isSchur_iff_realSpectralRadius_lt_one (A : Matrix n n ℝ) :
    LinearSystems.IsSchur A ↔ A.realSpectralRadius < 1 := by
  refine ⟨fun hA => ?_, fun hρ ν v hv hAv => ?_⟩
  · -- `ρ(A)` is `0` on an empty state space, and otherwise the modulus of an eigenvalue `ν`
    cases isEmpty_or_nonempty n
    · simp
    obtain ⟨ν, hν, hρ⟩ := A.exists_mem_spectrum_norm_eq_realSpectralRadius
    obtain ⟨v, hv, hAv⟩ := (mem_spectrum_iff_exists_eigenpair _ _).1 hν
    rw [← hρ]
    exact hA ν v hv hAv
  · -- every eigenvalue has modulus at most `ρ(A)`
    exact (norm_le_realSpectralRadius A
      ((mem_spectrum_iff_exists_eigenpair _ _).2 ⟨v, hv, hAv⟩)).trans_lt hρ

omit [DecidableEq n] in
/-- **`A B` and `B A` are Schur together**: the two products have the same nonzero eigenvalues. -/
@[blueprint "lem:isSchur-mul-comm"
  (title := "The products in either order are Schur together")
  (latexEnv := "lemma")
  (statement := /-- For $A, B \in \mathbb{R}^{n \times n}$, $A B$ is Schur
    (\cref{def:stability-isSchur}) if and only if $B A$ is. -/)
  (proof := /-- By symmetry it suffices to show that $B A$ is Schur when $A B$ is.  Let
    $B A v = \nu v$ with $v \in \mathbb{C}^n \setminus \{0\}$; if $\nu = 0$ there is nothing
    to show.  Otherwise $A v \ne 0$, since $A v = 0$ would give $\nu v = B A v = 0$, and
    $A B (A v) = A (\nu v) = \nu A v$, so $|\nu| < 1$. -/)]
theorem isSchur_mul_comm (A B : Matrix n n ℝ) :
    LinearSystems.IsSchur (A * B) ↔ LinearSystems.IsSchur (B * A) := by
  suffices ∀ A B : Matrix n n ℝ, LinearSystems.IsSchur (A * B) → LinearSystems.IsSchur (B * A)
    from ⟨this A B, this B A⟩
  intro A B h ν v hv hBAv
  rcases eq_or_ne ν 0 with rfl | hν
  · simp
  -- `A v` is an eigenvector of `A B` for `ν`
  rw [complexify_mul, ← mulVec_mulVec] at hBAv
  refine h ν (A.complexify *ᵥ v) (fun hAv => hv ?_) ?_
  · rw [hAv, mulVec_zero] at hBAv
    exact (smul_eq_zero.1 hBAv.symm).resolve_left hν
  · rw [complexify_mul, ← mulVec_mulVec, hBAv, mulVec_smul]

/-- **A matrix with induced norm less than one is Schur**, in any norm on `ℝⁿ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 3.3.4. -/
@[blueprint "ctds:thm:spectrum-norm+monotonicity:schur"
  (title := "Induced norm less than one implies Schur")
  (statement := /-- For every norm $N$ on $\mathbb{R}^n$ (\cref{def:vectorNorm}) and
    $A \in \mathbb{R}^{n \times n}$, if the induced norm (\cref{def:vectorNorm-opNorm}) is less
    than one, $\|A\| < 1$, then $A$ is Schur (\cref{def:stability-isSchur}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~3.3.4. -/)
  (proof := /-- Every eigenvalue $\lambda$ of $A$ (\cref{lem:mem-spectrum-iff-exists-eigenpair})
    satisfies $|\lambda| \le \rho(A) \le \|A\| < 1$ (\cref{lem:norm-le-realSpectralRadius},
    \cref{ctds:eq:rho-norm}). -/)]
theorem isSchur_of_opNorm_lt_one (N : VectorNorm ℝ (n → ℝ)) {A : Matrix n n ℝ}
    (hA : N.opNorm A < 1) :
    LinearSystems.IsSchur A :=
  fun _ v hv hAv =>
  ((norm_le_realSpectralRadius A ((mem_spectrum_iff_exists_eigenpair _ _).2 ⟨v, hv, hAv⟩)).trans
    (realSpectralRadius_le_opNorm N A)).trans_lt hA

open scoped Matrix.Norms.Operator in
/-- **Geometric bound on the powers at any rate above the spectral radius**: for every
`q > ρ(A)` there is `k` with `‖Aᵐ‖ ≤ k qᵐ` for all `m`, in the `L∞` operator norm. -/
@[blueprint "thm:exists-norm-pow-le-of-realSpectralRadius-lt"
  (title := "Geometric bound on matrix powers above the spectral radius")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$ and $q > \rho(A)$
    (\cref{ctds:sec:spectral:spectral-radius}).  Then there is $k$ with
    \[
      \|A^{m}\|_{\infty} \le k\, q^{m}, \qquad \forall\, m \in \mathbb{N}.
    \] -/)
  (proof := /-- As $\rho(A) \ge 0$, $q > 0$.  Every eigenpair $(\mu, v)$ of $q^{-1} A$ gives the
    eigenpair $(q\mu, v)$ of $A$, so $|q\mu| \le \rho(A) < q$ and $|\mu| < 1$: $q^{-1} A$ is
    Schur (\cref{def:stability-isSchur}).  By \cref{thm:isSchur-exists-norm-pow-le} there are
    $C > 0$ and $0 \le \rho < 1$ with $\|(q^{-1} A)^{m}\| \le C \rho^{m} \le C$, so
    $\|A^{m}\| = q^{m} \|(q^{-1} A)^{m}\| \le C q^{m}$. -/)]
theorem exists_norm_pow_le_of_realSpectralRadius_lt (A : Matrix n n ℝ) {q : ℝ}
    (hq : A.realSpectralRadius < q) :
    ∃ k : ℝ, ∀ m : ℕ, ‖A ^ m‖ ≤ k * q ^ m := by
  have hq0 : 0 < q := A.realSpectralRadius_nonneg.trans_lt hq
  -- `q⁻¹ A` is Schur: an eigenpair `(μ, v)` of it gives the eigenpair `(q μ, v)` of `A`
  have hS : LinearSystems.IsSchur (q⁻¹ • A) := by
    intro μ v hv hAv
    rw [complexify_smul, smul_mulVec] at hAv
    have hAv' : A.complexify *ᵥ v = ((q : ℂ) * μ) • v := by
      calc A.complexify *ᵥ v = (q : ℂ) • ((q⁻¹ : ℝ) : ℂ) • A.complexify *ᵥ v := by
            rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hq0.ne', Complex.ofReal_one,
              one_smul]
        _ = ((q : ℂ) * μ) • v := by rw [hAv, smul_smul]
    have hqμ := (norm_le_realSpectralRadius A
      ((mem_spectrum_iff_exists_eigenpair _ _).2 ⟨v, hv, hAv'⟩)).trans_lt hq
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le] at hqμ
    exact (mul_lt_iff_lt_one_right hq0).1 hqμ
  obtain ⟨C, hC, ρ, hρ0, hρ1, hbd⟩ := hS.exists_norm_pow_le
  refine ⟨C, fun m => ?_⟩
  calc ‖A ^ m‖ = ‖(q • (q⁻¹ • A)) ^ m‖ := by rw [smul_smul, mul_inv_cancel₀ hq0.ne', one_smul]
    _ = q ^ m * ‖(q⁻¹ • A) ^ m‖ := by
        rw [smul_pow, norm_smul, norm_pow, Real.norm_of_nonneg hq0.le]
    _ ≤ q ^ m * (C * ρ ^ m) := by gcongr; exact hbd m
    _ ≤ q ^ m * C := by gcongr; exact mul_le_of_le_one_right hC.le (pow_le_one₀ hρ0 hρ1.le)
    _ = C * q ^ m := mul_comm _ _

end Matrix
