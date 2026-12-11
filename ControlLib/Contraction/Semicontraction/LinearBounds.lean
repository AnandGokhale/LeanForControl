/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import ControlLib.MatrixAlgebra.Pseudoinverse
public import ControlLib.MatrixAlgebra.Spectrum
public import ControlLib.Systems.Continuous
public import ControlLib.Systems.Discrete
public import ControlLib.Contraction.Semicontraction.Defs
public import ControlLib.Contraction.Semicontraction.Seminorms
public import ControlLib.Contraction.Semicontraction.InducedSeminorm
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import ControlLib.ODEs.ComparisonLemma
import ControlLib.ODEs.GronwallBellman

/-!
# Linear systems in seminorms

Bounds for linear systems in a seminorm `p` with kernel `K`, and formulas for induced seminorms:

* the conditional Coppel inequality `‖e^{tA}‖ ≤ e^{t μ(A)}` if `A K ⊆ K`,
* forced bounds for the trajectories of `x(k+1) = A x(k) + u(k)` and `ẋ = A x + u(t)`, and their
  variant for trajectories in `Kᗮ`,
* the induced seminorm and log seminorm in coordinates, for weighted seminorms `v ↦ N (R v)` and
  for Euclidean projection seminorms,
* the spectrum decomposition for an invariant kernel and the spectral bounds.

The proofs rest on a forced bound for a seminorm along a classical solution, obtained from a
Dini-derivative estimate and the Grönwall-Bellman Comparison Lemma.
-/

@[expose] public section

open Matrix Set Filter Topology VectorNorm

namespace Semicontraction

variable {ι κ κ₁ κ₂ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]

/-! ### Seminorms and kernel vectors -/

omit [Fintype ι] [DecidableEq ι] in
/-- Adding a vector of the kernel does not change a seminorm. -/
@[blueprint "lem:semicontraction-seminorm-add-eq-of-eq-zero"
  (title := "Adding a kernel vector does not change a seminorm")
  (latexEnv := "lemma")
  (statement := /-- For a seminorm $p$ on $\mathbb{R}^n$ and $a, b \in \mathbb{R}^n$ with
    $p(b) = 0$, $p(a + b) = p(a)$. -/)
  (proof := /-- The triangle inequality gives $p(a + b) \le p(a) + p(b) = p(a)$ and
    $p(a) \le p(a + b) + p(b) = p(a + b)$. -/)]
theorem seminorm_add_eq_of_eq_zero
    (p : Seminorm ℝ (ι → ℝ))
    (a : ι → ℝ) {b : ι → ℝ}
    (hb : p b = 0) :
    p (a + b) = p a := by
  apply le_antisymm
  · calc p (a + b) ≤ p a + p b := map_add_le_add p a b
      _ = p a := by rw [hb, add_zero]
  · calc p a = p ((a + b) - b) := by rw [add_sub_cancel_right]
      _ ≤ p (a + b) + p b := map_sub_le_add p _ _
      _ = p (a + b) := by rw [hb, add_zero]

/-! ### The forced bound for a seminorm -/

/-- **Dini estimate for a seminorm**: along a curve with right derivative `A x(t) + w` at `t`, if
`p (x(t) + h A x(t)) ≤ ‖I + h A‖ p (x(t))` for `h > 0`, then `D⁺ p(x(t)) ≤ μ(A) p(x(t)) + p(w)`. -/
@[blueprint "lem:semicontraction-diniDerivRight-seminorm-le"
  (title := "Dini derivative of a seminorm along a curve")
  (latexEnv := "lemma")
  (statement := /-- Let $p \neq 0$ be a seminorm on $\mathbb{R}^n$, let
    $A \in \mathbb{R}^{n \times n}$ and $w \in \mathbb{R}^n$, and let
    $x : \mathbb{R} \to \mathbb{R}^n$ have right derivative $A x(t) + w$ at $t$. If
    $p(x(t) + h A x(t)) \le \|I_n + h A\|\, p(x(t))$ for every $h > 0$
    (\cref{ctds:def:induced-norm:seminorm}), then the upper right Dini derivative satisfies
    \[ D^{+} p(x(t)) \le \mu(A)\, p(x(t)) + p(w) \]
    (\cref{ctds:def:induced-norm:log-seminorm}). -/)
  (proof := /-- For $h > 0$ write $x(t + h) = x(t) + h A x(t) + h w + h r(h)$ with
    $p(r(h)) \to 0$ as $h \to 0^+$. The triangle inequality and the hypothesis give
    $p(x(t + h)) - p(x(t)) \le (\|I_n + h A\| - 1)\, p(x(t)) + h\, p(w) + h\, p(r(h))$.
    Divide by $h$ and use $h^{-1} (\|I_n + h A\| - 1) \to \mu(A)$ as $h \to 0^+$. -/)]
theorem diniDerivRight_seminorm_le
    {p : Seminorm ℝ (ι → ℝ)}
    (hp : p ≠ 0)
    {A : Matrix ι ι ℝ} {x : ℝ → ι → ℝ} {t : ℝ} {w : ι → ℝ}
    (hv : HasDerivWithinAt x (A *ᵥ x t + w) (Ici t) t)
    (hstep : ∀ h : ℝ, 0 < h → p (x t + h • (A *ᵥ x t)) ≤ inducedSeminorm p (1 + h • A) * p (x t)) :
    D⁺ (fun τ => p (x τ)) t ≤ ((logSeminorm p A * p (x t) + p w : ℝ) : EReal) := by
  have hpc : Continuous p := seminorm_continuous p
  have hμ : Tendsto (fun h : ℝ => h⁻¹ * (inducedSeminorm p (1 + h • A) - 1))
      (𝓝[>] 0) (𝓝 (logSeminorm p A)) := by
    have := (hasDerivWithinAt_Ioi_iff_Ici.1
      (hasDerivWithinAt_logSeminorm p A)).tendsto_slope_zero_right
    simpa [inducedSeminorm_one hp] using this
  have hr : Tendsto (fun h : ℝ => p (h⁻¹ • (x (t + h) - x t) - (A *ᵥ x t + w)))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 := tendsto_sub_nhds_zero_iff.2 hv.tendsto_slope_zero_right
    have h2 := (hpc.tendsto 0).comp h1
    rw [map_zero] at h2
    exact h2
  rw [diniDerivRight_le_iff]
  intro ε hε
  have hlim := ((hμ.mul_const (p (x t))).add_const (p w)).add hr
  filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)), self_mem_nhdsWithin]
    with h hh (hpos : 0 < h)
  set S := inducedSeminorm p (1 + h • A)
  set r := h⁻¹ • (x (t + h) - x t) - (A *ᵥ x t + w)
  have hdecomp : x (t + h) = (x t + h • (A *ᵥ x t)) + h • w + h • r := by
    simp only [r, smul_sub, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, smul_add]
    abel
  have hbound : p (x (t + h)) ≤ S * p (x t) + h * p w + h * p r := by
    rw [hdecomp]
    refine (map_add_le_add p _ _).trans (add_le_add
      ((map_add_le_add p _ _).trans (add_le_add (hstep h hpos) ?_)) ?_) <;>
      rw [map_smul_eq_mul, Real.norm_of_nonneg hpos.le]
  have hh' : h⁻¹ * (S - 1) * p (x t) + p w + p r < logSeminorm p A * p (x t) + p w + ε := by
    linarith [hh]
  have e : h * (h⁻¹ * (S - 1) * p (x t) + p w + p r) =
      S * p (x t) - p (x t) + h * p w + h * p r := by
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    ring
  rw [div_le_iff₀ hpos]
  calc p (x (t + h)) - p (x t)
      ≤ h * (h⁻¹ * (S - 1) * p (x t) + p w + p r) := by rw [e]; linarith
    _ ≤ (logSeminorm p A * p (x t) + p w + ε) * h := by
        rw [mul_comm _ h]
        exact (mul_lt_mul_of_pos_left hh' hpos).le

/-- **Forced bound for a seminorm** along a classical solution of `ẋ = A x + u(t)` on `[0, T]`
on which `p (x + h A x) ≤ ‖I + h A‖ p x`:
`p (x t) ≤ e^{μ(A) t} p (x 0) + ∫₀ᵗ e^{(t-τ) μ(A)} p (u τ) dτ`. -/
@[blueprint "lem:semicontraction-seminorm-le-of-hasDerivWithinAt"
  (title := "Forced bound for a seminorm along a classical solution")
  (latexEnv := "lemma")
  (statement := /-- Let $p \neq 0$ be a seminorm on $\mathbb{R}^n$, let
    $A \in \mathbb{R}^{n \times n}$, let $u : \mathbb{R} \to \mathbb{R}^n$ be continuous and
    let $T \in \mathbb{R}$. Let $x$ satisfy $\dot x(t) = A x(t) + u(t)$ for every
    $t \in [0, T]$, with derivatives taken within $[0, T]$, and let
    $p(x(t) + h A x(t)) \le \|I_n + h A\|\, p(x(t))$ for every $h > 0$ and every $t$ with
    $0 \le t < T$ (\cref{ctds:def:induced-norm:seminorm}). Then, for every $t \in [0, T]$,
    \[ p(x(t)) \le e^{\mu(A) t} p(x(0)) + \int_0^t e^{(t - \tau) \mu(A)} p(u(\tau))\,
      \mathrm{d}\tau \]
    (\cref{ctds:def:induced-norm:log-seminorm}). -/)
  (proof := /-- For $0 \le t < T$, the upper right Dini derivative of $p(x(t))$ is at most
    $\mu(A)\, p(x(t)) + p(u(t))$ (\cref{lem:semicontraction-diniDerivRight-seminorm-le}).
    Conclude with \cref{lem:le-exp-mul-add-integral-of-diniDerivRight-le}. -/)]
theorem seminorm_le_of_hasDerivWithinAt
    {p : Seminorm ℝ (ι → ℝ)}
    (hp : p ≠ 0)
    {A : Matrix ι ι ℝ} {x u : ℝ → ι → ℝ} {T : ℝ}
    (hu : Continuous u)
    (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (A *ᵥ x t + u t) (Icc 0 T) t)
    (hstep : ∀ t ∈ Ico 0 T, ∀ h : ℝ, 0 < h →
      p (x t + h • (A *ᵥ x t)) ≤ inducedSeminorm p (1 + h • A) * p (x t)) :
    ∀ t ∈ Icc 0 T, p (x t) ≤ Real.exp (logSeminorm p A * t) * p (x 0) +
      ∫ τ in (0 : ℝ)..t, Real.exp ((t - τ) * logSeminorm p A) * p (u τ) := by
  have hpc : Continuous p := seminorm_continuous p
  refine le_exp_mul_add_integral_of_diniDerivRight_le
    (hpc.comp_continuousOn fun t ht => (hx t ht).continuousWithinAt) (hpc.comp hu) ?_
  intro t ht
  have hv : HasDerivWithinAt x (A *ᵥ x t + u t) (Ici t) t :=
    (hx t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
  exact diniDerivRight_seminorm_le hp hv (hstep t ht)

/-- If `A K ⊆ K`, then `p (y + h A y) ≤ ‖I + h A‖ p y` for every `y`. -/
@[blueprint "lem:semicontraction-seminorm-add-smul-mulVec-le"
  (title := "One Euler step in a seminorm")
  (latexEnv := "lemma")
  (statement := /-- For a seminorm $p$ on $\mathbb{R}^n$ with kernel $K$
    (\cref{ctds:sec:seminorms:kernel}) and $A \in \mathbb{R}^{n \times n}$ with
    $A K \subseteq K$, every $h \in \mathbb{R}$ and $y \in \mathbb{R}^n$ satisfy
    \[ p(y + h A y) \le \|I_n + h A\|\, p(y) \]
    (\cref{ctds:def:induced-norm:seminorm}). -/)
  (proof := /-- The matrix $I_n + h A$ maps $K$ into $K$, and
    \cref{ctds:eq:induced-matrix-seminorm:submultiplicativity-vector} applies to it. -/)]
theorem seminorm_add_smul_mulVec_le
    {p : Seminorm ℝ (ι → ℝ)}
    {A : Matrix ι ι ℝ}
    (hA : ∀ v ∈ kernel p, A *ᵥ v ∈ kernel p)
    (h : ℝ)
    (y : ι → ℝ) :
    p (y + h • (A *ᵥ y)) ≤ inducedSeminorm p (1 + h • A) * p y := by
  have hinv : ∀ k ∈ kernel p, (1 + h • A) *ᵥ k ∈ kernel p := fun k hk => by
    rw [add_mulVec, one_mulVec, smul_mulVec]
    exact add_mem hk (Submodule.smul_mem _ h (hA k hk))
  have := le_inducedSeminorm_of_invariant hinv y
  rwa [add_mulVec, one_mulVec, smul_mulVec] at this

/-! ### The conditional Coppel inequality -/

/-- Conditional Coppel inequality: if `A K ⊆ K`, then `‖e^{At}‖ ≤ e^{t μ(A)}` for `t ≥ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.5(ii). -/
@[blueprint "ctds:eq:induced-matrix-log-seminorm:Coppel"
  (title := "Conditional Coppel inequality")
  (statement := /-- For a nonzero seminorm $p$ on $\mathbb{R}^n$ with kernel $K$
    (\cref{ctds:sec:seminorms:kernel}), $A \in \mathbb{R}^{n \times n}$ with
    $A K \subseteq K$, and $t \ge 0$,
    \[ \|e^{t A}\| \le e^{t \mu(A)} \]
    (\cref{ctds:def:induced-norm:seminorm}, \cref{ctds:def:induced-norm:log-seminorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.5 (ii). -/)
  (proof := /-- For $v \in \mathbb{R}^n$, the curve $x(s) = e^{s A} v$ solves $\dot x = A x$, and
    $A K \subseteq K$ gives $p(x + h A x) \le \|I_n + h A\|\, p(x)$
    (\cref{lem:semicontraction-seminorm-add-smul-mulVec-le}). The forced bound
    \cref{lem:semicontraction-seminorm-le-of-hasDerivWithinAt} with $u = 0$ gives
    $p(e^{t A} v) \le e^{t \mu(A)} p(v)$. Conclude with
    \cref{lem:semicontraction-inducedSeminorm-le}. -/)]
theorem inducedSeminorm_exp_le
    {p : Seminorm ℝ (ι → ℝ)}
    (hp : p ≠ 0)
    {A : Matrix ι ι ℝ}
    (hA : ∀ v ∈ kernel p, A *ᵥ v ∈ kernel p)
    {t : ℝ}
    (ht : 0 ≤ t) :
    inducedSeminorm p (NormedSpace.exp (t • A)) ≤ Real.exp (t * logSeminorm p A) := by
  refine inducedSeminorm_le p _ (Real.exp_pos _).le fun v _ => ?_
  have hb := seminorm_le_of_hasDerivWithinAt hp (u := fun _ => 0)
    (x := fun s => NormedSpace.exp (s • A) *ᵥ v) (T := t) continuous_const
    (fun s _ => by simpa using (Matrix.hasDerivAt_exp_smul_mulVec A v s).hasDerivWithinAt)
    (fun s _ h _ => seminorm_add_smul_mulVec_le hA h _) t ⟨ht, le_rfl⟩
  rw [mul_comm t]
  simp only [zero_smul, NormedSpace.exp_zero, one_mulVec, map_zero, mul_zero,
    intervalIntegral.integral_zero, add_zero] at hb
  exact hb

/-! ### Forced bounds for linear systems -/

omit [DecidableEq ι] in
/-- Discrete-time forced bound: for every seminorm `p` and every `A` with `A K ⊆ K`, every
trajectory of `x(k+1) = A x(k) + u(k)` satisfies
`p (x k) ≤ ‖A‖ᵏ p (x 0) + Σ_{s<k} ‖A‖^{k-s-1} p (u s)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems*
(ed. 2), equations (11.10) and (11.11). -/
@[blueprint "ctds:eq:linear-bounds:dt-solution"
  (title := "Discrete-time linear systems in a seminorm")
  (statement := /-- For a seminorm $p$ on $\mathbb{R}^n$ with kernel $K$
    (\cref{ctds:sec:seminorms:kernel}) and $A \in \mathbb{R}^{n \times n}$ with
    $A K \subseteq K$, every trajectory (\cref{def:discreteSystem-isTrajectory}) of the
    time-invariant system (\cref{def:discreteSystem-timeInvariant})
    $x(k+1) = A x(k) + u(k)$ satisfies, for every $k \in \mathbb{N}$,
    \[ p(x(k)) \le \|A\|^k p(x(0)) + \sum_{s=0}^{k-1} \|A\|^{k-s-1} p(u(s)) \]
    (\cref{ctds:def:induced-norm:seminorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), equations~(11.10) and~(11.11). -/)
  (proof := /-- By \cref{ctds:eq:induced-matrix-seminorm:submultiplicativity-vector} and the
    triangle inequality, $p(x(k+1)) \le \|A\|\, p(x(k)) + p(u(k))$. The scalar recursion bound
    \cref{ctds:rem:discrete-time-bounds-sequences:trajectory} gives the bound. -/)]
theorem linear_dt_bound
    {p : Seminorm ℝ (ι → ℝ)}
    {A : Matrix ι ι ℝ}
    (hA : ∀ v ∈ kernel p, A *ᵥ v ∈ kernel p)
    {x u : ℕ → ι → ℝ}
    (hx : (DiscreteSystem.timeInvariant (fun y w ↦ A *ᵥ y + w) (fun _ _ ↦ ())).IsTrajectory u x)
    (k : ℕ) :
    p (x k) ≤ inducedSeminorm p A ^ k * p (x 0) +
      ∑ s ∈ Finset.range k, inducedSeminorm p A ^ (k - s - 1) * p (u s) := by
  classical
  have hstep : ∀ n, p (x (n + 1)) ≤ inducedSeminorm p A * p (x n) + p (u n) := fun n => by
    have h := hx n
    simp only [DiscreteSystem.vectorField_apply, DiscreteSystem.timeInvariant_F] at h
    rw [h]
    exact (map_add_le_add p _ _).trans (by gcongr; exact le_inducedSeminorm_of_invariant hA _)
  refine (discrete_gronwall_pow_sum (p := fun n => p (x n)) (q := fun n => p (u n))
    (inducedSeminorm_nonneg p A) fun n _ => hstep n).trans_eq ?_
  refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
  rw [Nat.sub_right_comm]

/-- Continuous-time differential bound: if `A K ⊆ K` and `u` is continuous, every trajectory of
`ẋ = A x + u(t)` on `[0, T]` satisfies `D⁺ p(x(t)) ≤ μ(A) p(x(t)) + p(u(t))` for `0 ≤ t < T`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (11.12). -/
@[blueprint "ctds:eq:linear-bounds:ct-differential"
  (title := "Continuous-time linear systems in a seminorm: the differential bound")
  (statement := /-- For a nonzero seminorm $p$ on $\mathbb{R}^n$ with kernel $K$
    (\cref{ctds:sec:seminorms:kernel}), $A \in \mathbb{R}^{n \times n}$ with
    $A K \subseteq K$, a continuous input $u$ and $T \in \mathbb{R}$, every trajectory on
    $[0, T]$ (\cref{def:continuousSystem-isTrajectoryOn}) of the time-invariant system
    (\cref{def:continuousSystem-timeInvariant}) $\dot x = A x + u(t)$ satisfies, for every
    $t$ with $0 \le t < T$,
    \[ D^{+} p(x(t)) \le \mu(A)\, p(x(t)) + p(u(t)) \]
    (\cref{ctds:def:induced-norm:log-seminorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), equation~(11.12). -/)
  (proof := /-- With a continuous input, the trajectory is a classical solution
    (\cref{lem:continuousSystem-isTrajectoryOn-hasDerivWithinAt-mulVec-add}), so
    it has right derivative $A x(t) + u(t)$ at $t$. By
    \cref{lem:semicontraction-seminorm-add-smul-mulVec-le},
    $p(x + h A x) \le \|I_n + h A\|\, p(x)$, and
    \cref{lem:semicontraction-diniDerivRight-seminorm-le} applies. -/)]
theorem linear_ct_diniDerivRight_le
    {p : Seminorm ℝ (ι → ℝ)}
    (hp : p ≠ 0)
    {A : Matrix ι ι ℝ}
    (hA : ∀ v ∈ kernel p, A *ᵥ v ∈ kernel p)
    {x u : ℝ → ι → ℝ} {T : ℝ}
    (hu : Continuous u)
    (hx : (ContinuousSystem.timeInvariant (fun y w ↦ A *ᵥ y + w) (fun _ _ ↦ ())).IsTrajectoryOn
      u x (Icc 0 T)) :
    ∀ t ∈ Ico 0 T, D⁺ (fun τ => p (x τ)) t ≤
      ((logSeminorm p A * p (x t) + p (u t) : ℝ) : EReal) := by
  intro t ht
  have hv : HasDerivWithinAt x (A *ᵥ x t + u t) (Ici t) t :=
    (hx.hasDerivWithinAt_mulVec_add hu ordConnected_Icc t
      (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
  exact diniDerivRight_seminorm_le hp hv fun h _ => seminorm_add_smul_mulVec_le hA h _

/-- Continuous-time forced bound: if `A K ⊆ K` and `u` is continuous, every trajectory of
`ẋ = A x + u(t)` on `[0, T]` satisfies
`p (x t) ≤ e^{μ(A) t} p (x 0) + ∫₀ᵗ e^{(t-τ) μ(A)} p (u τ) dτ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (11.13). -/
@[blueprint "ctds:eq:linear-bounds:ct-solution"
  (title := "Continuous-time linear systems in a seminorm")
  (statement := /-- For a nonzero seminorm $p$ on $\mathbb{R}^n$ with kernel $K$
    (\cref{ctds:sec:seminorms:kernel}), $A \in \mathbb{R}^{n \times n}$ with
    $A K \subseteq K$, a continuous input $u$ and $T \in \mathbb{R}$, every trajectory on
    $[0, T]$ (\cref{def:continuousSystem-isTrajectoryOn}) of the time-invariant system
    (\cref{def:continuousSystem-timeInvariant}) $\dot x = A x + u(t)$ satisfies, for every
    $t \in [0, T]$,
    \[ p(x(t)) \le e^{\mu(A) t} p(x(0)) + \int_0^t e^{(t - \tau) \mu(A)} p(u(\tau))\,
      \mathrm{d}\tau \]
    (\cref{ctds:def:induced-norm:log-seminorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), equation~(11.13). -/)
  (proof := /-- The trajectory is continuous, and its seminorm satisfies the differential bound
    \cref{ctds:eq:linear-bounds:ct-differential}. Conclude with
    \cref{lem:le-exp-mul-add-integral-of-diniDerivRight-le}. -/)]
theorem linear_ct_bound
    {p : Seminorm ℝ (ι → ℝ)}
    (hp : p ≠ 0)
    {A : Matrix ι ι ℝ}
    (hA : ∀ v ∈ kernel p, A *ᵥ v ∈ kernel p)
    {x u : ℝ → ι → ℝ} {T : ℝ}
    (hu : Continuous u)
    (hx : (ContinuousSystem.timeInvariant (fun y w ↦ A *ᵥ y + w) (fun _ _ ↦ ())).IsTrajectoryOn
      u x (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, p (x t) ≤ Real.exp (logSeminorm p A * t) * p (x 0) +
      ∫ τ in (0 : ℝ)..t, Real.exp ((t - τ) * logSeminorm p A) * p (u τ) :=
  le_exp_mul_add_integral_of_diniDerivRight_le
    ((seminorm_continuous p).comp_continuousOn (hx.continuousOn ordConnected_Icc))
    ((seminorm_continuous p).comp hu) (linear_ct_diniDerivRight_le hp hA hu hx)

/-! ### Induced seminorms in coordinates -/

/-- With `kernel p = image Vp`, every vector `Vq w` is perpendicular to the kernel. -/
@[blueprint "lem:semicontraction-orthSplit-mulVec-mem-perp"
  (title := "The complementary block is perpendicular to the kernel")
  (latexEnv := "lemma")
  (statement := /-- Let $V_p \in \mathbb{R}^{n \times k_1}$ and
    $V_q \in \mathbb{R}^{n \times k_2}$ be such that $[V_p\ V_q]$ is orthonormal
    (\cref{def:semicontraction-isOrthSplit}), and let $p$ be a seminorm on $\mathbb{R}^n$ whose
    kernel (\cref{ctds:sec:seminorms:kernel}) is the image of $V_p$. Then
    $V_q w \in (\ker p)^\perp$ (\cref{def:semicontraction-perp}) for every
    $w \in \mathbb{R}^{k_2}$. -/)
  (proof := /-- For $z \in \mathbb{R}^{k_1}$, $(V_q w)^\top V_p z = w^\top V_q^\top V_p z = 0$,
    since $V_p^\top V_q = 0$. -/)]
theorem orthSplit_mulVec_mem_perp
    {p : Seminorm ℝ (ι → ℝ)} {Vp : Matrix ι κ₁ ℝ} {Vq : Matrix ι κ₂ ℝ}
    (hV : IsOrthSplit Vp Vq)
    (hker : kernel p = LinearMap.range Vp.mulVecLin)
    (w : κ₂ → ℝ) :
    Vq *ᵥ w ∈ perp (kernel p) := by
  intro v hv
  rw [hker] at hv
  obtain ⟨z, rfl⟩ := hv
  change (Vq *ᵥ w) ⬝ᵥ (Vp *ᵥ z) = 0
  rw [dotProduct_comm, ← dotProduct_transpose_mulVec, mulVec_mulVec,
    show Vqᵀ * Vp = 0 by rw [← transpose_transpose (Vqᵀ * Vp), transpose_mul,
      transpose_transpose, hV.2.2.1, transpose_zero], zero_mulVec, dotProduct_zero]

/-- With `kernel p = image Vp`, the restricted seminorm `w ↦ p (Vq w)` is a norm. -/
@[blueprint "lem:semicontraction-orthSplit-eq-zero-of-seminorm-eq-zero"
  (title := "The restricted seminorm is a norm")
  (latexEnv := "lemma")
  (statement := /-- Let $V_p \in \mathbb{R}^{n \times k_1}$ and
    $V_q \in \mathbb{R}^{n \times k_2}$ be such that $[V_p\ V_q]$ is orthonormal
    (\cref{def:semicontraction-isOrthSplit}), and let $p$ be a seminorm on $\mathbb{R}^n$ whose
    kernel (\cref{ctds:sec:seminorms:kernel}) is the image of $V_p$. If
    $w \in \mathbb{R}^{k_2}$ satisfies $p(V_q w) = 0$, then $w = \mathbb{0}_{k_2}$. -/)
  (proof := /-- The vector $V_q w$ lies in $\ker p$ and, by
    \cref{lem:semicontraction-orthSplit-mulVec-mem-perp}, in $(\ker p)^\perp$, so
    $V_q w = \mathbb{0}_n$ and $w = V_q^\top V_q w = \mathbb{0}_{k_2}$. -/)]
theorem orthSplit_eq_zero_of_seminorm_eq_zero
    {p : Seminorm ℝ (ι → ℝ)} {Vp : Matrix ι κ₁ ℝ} {Vq : Matrix ι κ₂ ℝ}
    (hV : IsOrthSplit Vp Vq)
    (hker : kernel p = LinearMap.range Vp.mulVecLin)
    {w : κ₂ → ℝ}
    (hw : p (Vq *ᵥ w) = 0) :
    w = 0 := by
  have h2 : Vq *ᵥ w = 0 := dotProduct_self_eq_zero.1 (orthSplit_mulVec_mem_perp hV hker w _ hw)
  rw [← one_mulVec w, ← hV.2.1, ← mulVec_mulVec, h2, mulVec_zero]

/-- Coordinate formula for the induced seminorm: for every seminorm `p` with
`kernel p = image Vp`, `‖A‖ = ‖A_{⊥⊥}‖_⊥`, where `A_{⊥⊥} = Vqᵀ A Vq` and `‖·‖_⊥` is the
restricted perpendicular norm `w ↦ p (Vq w)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.6(i). -/
@[blueprint "ctds:lemma:wellp-seminorms:coordinates:seminorm"
  (title := "Induced seminorms in coordinates")
  (statement := /-- Let $p$ be a seminorm on $\mathbb{R}^n$ and let
    $V_p \in \mathbb{R}^{n \times k_1}$, $V_q \in \mathbb{R}^{n \times k_2}$ be such that
    $[V_p\ V_q]$ is orthonormal (\cref{def:semicontraction-isOrthSplit}) and the kernel of $p$
    (\cref{ctds:sec:seminorms:kernel}) is the image of $V_p$. Let $\|\cdot\|_\perp$ be the
    restricted norm $w \mapsto p(V_q w)$ on $\mathbb{R}^{k_2}$. For every
    $A \in \mathbb{R}^{n \times n}$, with $A_{\perp\perp} = V_q^\top A V_q$,
    \[ \|A\| = \|A_{\perp\perp}\|_\perp, \]
    where both sides are induced seminorms (\cref{ctds:def:induced-norm:seminorm}), of $p$ and
    of $\|\cdot\|_\perp$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.6 (i). -/)
  (proof := /-- Every $v \in \mathbb{R}^n$ satisfies $p(v) = p(V_q V_q^\top v)$, every
    $v \perp \ker p$ equals $V_q V_q^\top v$, and every $V_q w$ is perpendicular to $\ker p$
    (\cref{lem:semicontraction-orthSplit-mulVec-mem-perp}).
    The two bounds of \cref{lem:semicontraction-inducedSeminorm-le} follow from
    \cref{lem:semicontraction-le-inducedSeminorm}. -/)]
theorem inducedSeminorm_eq_of_orthSplit
    {p : Seminorm ℝ (ι → ℝ)} {Vp : Matrix ι κ₁ ℝ} {Vq : Matrix ι κ₂ ℝ}
    (hV : IsOrthSplit Vp Vq)
    (hker : kernel p = LinearMap.range Vp.mulVecLin)
    (A : Matrix ι ι ℝ) :
    inducedSeminorm p A = inducedSeminorm (p.comp Vq.mulVecLin) (Vqᵀ * A * Vq) := by
  have hVqperp := orthSplit_mulVec_mem_perp hV hker
  have hqzero : ∀ {w}, p (Vq *ᵥ w) = 0 → w = 0 := orthSplit_eq_zero_of_seminorm_eq_zero hV hker
  obtain ⟨-, -, -, hsum⟩ := hV
  set q := p.comp Vq.mulVecLin
  have hq : ∀ w, q w = p (Vq *ᵥ w) := fun _ => rfl
  have hmemK : ∀ z, Vp *ᵥ z ∈ kernel p := fun z => by
    rw [hker]; exact ⟨z, rfl⟩
  have hdec : ∀ v, Vp *ᵥ (Vpᵀ *ᵥ v) + Vq *ᵥ (Vqᵀ *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, mulVec_mulVec, ← add_mulVec, hsum, one_mulVec]
  have hpv : ∀ v, p v = p (Vq *ᵥ (Vqᵀ *ᵥ v)) := fun v => by
    conv_lhs => rw [← hdec v, add_comm]
    exact seminorm_add_eq_of_eq_zero p _ (hmemK _)
  have hperp : ∀ v ∈ perp (kernel p), Vq *ᵥ (Vqᵀ *ᵥ v) = v := by
    intro v hv
    have h0 : Vpᵀ *ᵥ v = 0 := by
      have := hv _ (hmemK (Vpᵀ *ᵥ v))
      rw [← dotProduct_transpose_mulVec] at this
      exact dotProduct_self_eq_zero.1 this
    conv_rhs => rw [← hdec v]
    rw [h0, mulVec_zero, zero_add]
  have hqperp : ∀ w, w ∈ perp (kernel q) := by
    intro w v hv
    rw [hqzero hv, dotProduct_zero]
  apply le_antisymm
  · refine inducedSeminorm_le p A (inducedSeminorm_nonneg _ _) fun v hv => ?_
    have hv' := hperp v hv
    calc p (A *ᵥ v) = q ((Vqᵀ * A * Vq) *ᵥ (Vqᵀ *ᵥ v)) := by
          rw [hpv (A *ᵥ v), hq, ← mulVec_mulVec, ← mulVec_mulVec, hv']
      _ ≤ inducedSeminorm q (Vqᵀ * A * Vq) * q (Vqᵀ *ᵥ v) :=
          le_inducedSeminorm q _ (hqperp _)
      _ = inducedSeminorm q (Vqᵀ * A * Vq) * p v := by rw [hq, hv']
  · refine inducedSeminorm_le q _ (inducedSeminorm_nonneg _ _) fun w _ => ?_
    have e : (Vqᵀ * A * Vq) *ᵥ w = Vqᵀ *ᵥ (A *ᵥ (Vq *ᵥ w)) := by
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    calc q ((Vqᵀ * A * Vq) *ᵥ w) = p (A *ᵥ (Vq *ᵥ w)) := by rw [hq, e, ← hpv]
      _ ≤ inducedSeminorm p A * p (Vq *ᵥ w) := le_inducedSeminorm p A (hVqperp w)

/-- Coordinate formula for the log seminorm: for every seminorm `p` with
`kernel p = image Vp`, `μ(A) = μ_⊥(A_{⊥⊥})`, where `A_{⊥⊥} = Vqᵀ A Vq` and `μ_⊥` is the log
seminorm of the restricted perpendicular norm `w ↦ p (Vq w)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.6(i). -/
@[blueprint "ctds:lemma:wellp-seminorms:coordinates:log-seminorm"
  (title := "Log seminorms in coordinates")
  (statement := /-- Let $p$ be a seminorm on $\mathbb{R}^n$ and let
    $V_p \in \mathbb{R}^{n \times k_1}$, $V_q \in \mathbb{R}^{n \times k_2}$ be such that
    $[V_p\ V_q]$ is orthonormal (\cref{def:semicontraction-isOrthSplit}) and the kernel of $p$
    (\cref{ctds:sec:seminorms:kernel}) is the image of $V_p$. Let $\|\cdot\|_\perp$ be the
    restricted norm $w \mapsto p(V_q w)$ on $\mathbb{R}^{k_2}$. For every
    $A \in \mathbb{R}^{n \times n}$, with $A_{\perp\perp} = V_q^\top A V_q$,
    \[ \mu(A) = \mu_\perp(A_{\perp\perp}), \]
    where both sides are log seminorms (\cref{ctds:def:induced-norm:log-seminorm}), of $p$ and
    of $\|\cdot\|_\perp$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.6 (i). -/)
  (proof := /-- Since $V_q^\top V_q = I_{k_2}$, we have
    $V_q^\top (I_n + h A) V_q = I_{k_2} + h A_{\perp\perp}$, so
    \cref{ctds:lemma:wellp-seminorms:coordinates:seminorm} gives
    $\|I_n + h A\| = \|I_{k_2} + h A_{\perp\perp}\|_\perp$ for every $h$. The log seminorms are
    the right derivatives at $0$ of these two functions. -/)]
theorem logSeminorm_eq_of_orthSplit
    {p : Seminorm ℝ (ι → ℝ)} {Vp : Matrix ι κ₁ ℝ} {Vq : Matrix ι κ₂ ℝ}
    (hV : IsOrthSplit Vp Vq)
    (hker : kernel p = LinearMap.range Vp.mulVecLin)
    (A : Matrix ι ι ℝ) :
    logSeminorm p A = logSeminorm (p.comp Vq.mulVecLin) (Vqᵀ * A * Vq) := by
  unfold logSeminorm
  congr 1
  funext h
  rw [inducedSeminorm_eq_of_orthSplit hV hker, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    hV.2.1, Matrix.mul_smul, Matrix.smul_mul]

/-- Weighted seminorms, induced seminorm: for a norm `N` on `ℝᵏ` and a full row-rank
`R ∈ ℝ^{k×n}`, `‖A‖_R = ‖R A R†‖`, in ControlLib's induced norm.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.6(ii). -/
@[blueprint "ctds:lemma:wellp-seminorms:full-rank:seminorm"
  (title := "Induced weighted seminorms")
  (statement := /-- Let $N$ be a norm on $\mathbb{R}^k$ (\cref{def:vectorNorm}) and let
    $R \in \mathbb{R}^{k \times n}$ have full row rank $k$, with Moore--Penrose pseudoinverse
    $R^\dagger$ (\cref{def:pseudoinverse}). For the weighted seminorm $p_R(v) = N(R v)$ and
    every $A \in \mathbb{R}^{n \times n}$,
    \[ \|A\|_R = \|R A R^\dagger\|_N, \]
    where the left-hand side is the induced seminorm of $p_R$
    (\cref{ctds:def:induced-norm:seminorm}) and the right-hand side the induced norm of $N$
    (\cref{def:vectorNorm-opNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.6 (ii). -/)
  (proof := /-- By \cref{lem:mul-pseudoinverse-eq-one-of-rank-eq-card-rows},
    $R R^\dagger = I_k$. The vectors $R^\dagger z$ are
    perpendicular to $\ker p_R = \ker R$, and every $v \perp \ker R$ equals $R^\dagger R v$.
    The two bounds then follow from \cref{lem:semicontraction-le-inducedSeminorm},
    \cref{lem:semicontraction-inducedSeminorm-le} and the corresponding properties of the
    induced norm. -/)]
theorem inducedSeminorm_eq_opNorm_of_rank
    (N : VectorNorm ℝ (κ → ℝ))
    {R : Matrix κ ι ℝ}
    (hR : R.rank = Fintype.card κ)
    (A : Matrix ι ι ℝ) :
    inducedSeminorm (N.toSeminorm.comp R.mulVecLin) A = N.opNorm (R * A * R.pseudoinverse) := by
  set p := N.toSeminorm.comp R.mulVecLin
  set R' := R.pseudoinverse
  have hpN : ∀ v, p v = N (R *ᵥ v) := fun _ => rfl
  have hRR' : R * R' = 1 := mul_pseudoinverse_eq_one_of_rank_eq_card_rows hR
  have hsymm : (R' * R)ᵀ = R' * R := isSymm_pseudoinverse_mul_self R
  have hker : ∀ k, k ∈ kernel p ↔ R *ᵥ k = 0 := fun k => by
    change N (R *ᵥ k) = 0 ↔ _
    exact map_eq_zero_iff_eq_zero N
  have hR'perp : ∀ z, R' *ᵥ z ∈ perp (kernel p) := by
    intro z k hk
    rw [hker] at hk
    have hPen : R' * R * R' = R' := pseudoinverse_mul_self_mul_pseudoinverse R
    rw [← hPen, ← mulVec_mulVec,
      dotProduct_comm, ← dotProduct_transpose_mulVec, hsymm, ← mulVec_mulVec, hk, mulVec_zero,
      dotProduct_zero]
  have hperp : ∀ v ∈ perp (kernel p), R' *ᵥ (R *ᵥ v) = v := by
    intro v hv
    set w := v - R' *ᵥ (R *ᵥ v)
    have hw : w ∈ kernel p := by
      rw [hker, mulVec_sub, mulVec_mulVec, mulVec_mulVec, hRR',
        Matrix.one_mul, sub_self]
    have h1 : v ⬝ᵥ w = 0 := hv w hw
    have h2 : (R' *ᵥ (R *ᵥ v)) ⬝ᵥ w = 0 := hR'perp _ w hw
    have h3 : w ⬝ᵥ w = 0 := by
      rw [show w ⬝ᵥ w = v ⬝ᵥ w - (R' *ᵥ (R *ᵥ v)) ⬝ᵥ w from sub_dotProduct _ _ _, h1, h2,
        sub_zero]
    exact (sub_eq_zero.1 (dotProduct_self_eq_zero.1 h3)).symm
  apply le_antisymm
  · refine inducedSeminorm_le p A (N.opNorm_nonneg _) fun v hv => ?_
    calc p (A *ᵥ v) = N ((R * A * R') *ᵥ (R *ᵥ v)) := by
          rw [hpN, ← mulVec_mulVec, ← mulVec_mulVec, hperp v hv]
      _ ≤ N.opNorm (R * A * R') * N (R *ᵥ v) := N.le_opNorm _ _
  · refine N.opNorm_le_bound _ (inducedSeminorm_nonneg _ _) fun z => ?_
    calc N ((R * A * R') *ᵥ z) = p (A *ᵥ (R' *ᵥ z)) := by
          rw [hpN, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
      _ ≤ inducedSeminorm p A * p (R' *ᵥ z) := le_inducedSeminorm p A (hR'perp z)
      _ = inducedSeminorm p A * N z := by
          rw [hpN, mulVec_mulVec, hRR', one_mulVec]

/-- Weighted seminorms, log seminorm: for a norm `N` on `ℝᵏ` and a full row-rank
`R ∈ ℝ^{k×n}`, `μ_R(A) = μ(R A R†)`, in ControlLib's log norm.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.6(ii). -/
@[blueprint "ctds:lemma:wellp-seminorms:full-rank:log-seminorm"
  (title := "Weighted log seminorms")
  (statement := /-- Let $N$ be a norm on $\mathbb{R}^k$ (\cref{def:vectorNorm}) and let
    $R \in \mathbb{R}^{k \times n}$ have full row rank $k$, with Moore--Penrose pseudoinverse
    $R^\dagger$ (\cref{def:pseudoinverse}). For the weighted seminorm $p_R(v) = N(R v)$ and
    every $A \in \mathbb{R}^{n \times n}$,
    \[ \mu_R(A) = \mu_N(R A R^\dagger), \]
    where the left-hand side is the log seminorm of $p_R$
    (\cref{ctds:def:induced-norm:log-seminorm}) and the right-hand side the log norm of $N$
    (\cref{def:vectorNorm-logNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.6 (ii). -/)
  (proof := /-- By \cref{lem:mul-pseudoinverse-eq-one-of-rank-eq-card-rows},
    $R (I_n + h A) R^\dagger = I_k + h R A R^\dagger$, so
    \cref{ctds:lemma:wellp-seminorms:full-rank:seminorm} gives
    $\|I_n + h A\|_R = \|I_k + h R A R^\dagger\|_N$ for every $h$. The log seminorm and the
    log norm are the right derivatives at $0$ of these two functions. -/)]
theorem logSeminorm_eq_logNorm_of_rank
    (N : VectorNorm ℝ (κ → ℝ))
    {R : Matrix κ ι ℝ}
    (hR : R.rank = Fintype.card κ)
    (A : Matrix ι ι ℝ) :
    logSeminorm (N.toSeminorm.comp R.mulVecLin) A = N.logNorm (R * A * R.pseudoinverse) := by
  rw [logNorm_eq_derivWithin]
  unfold logSeminorm
  congr 1
  funext h
  rw [inducedSeminorm_eq_opNorm_of_rank N hR, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    mul_pseudoinverse_eq_one_of_rank_eq_card_rows hR, Matrix.mul_smul, Matrix.smul_mul]

/-- Euclidean projection seminorm: for every subspace `K`, `‖A‖_{2,Π⊥} = ‖Π⊥ A Π⊥‖₂`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.6(iii). -/
@[blueprint "ctds:lemma:wellp-seminorms:projection"
  (title := "Induced Euclidean projection seminorms")
  (statement := /-- Let $K$ be a subspace of $\mathbb{R}^n$ and let $\Pi^\perp$ be the orthogonal
    projection onto $K^\perp$ (\cref{def:semicontraction-isPerpProj}). For the Euclidean
    projection seminorm $\|v\|_{2,\Pi^\perp} = \|\Pi^\perp v\|_2$ (\cref{def:vectorNorm-lpNorm})
    and every $A \in \mathbb{R}^{n \times n}$,
    \[ \|A\|_{2,\Pi^\perp} = \|\Pi^\perp A \Pi^\perp\|_2, \]
    where the left-hand side is the induced seminorm
    (\cref{ctds:def:induced-norm:seminorm}) and the right-hand side the induced
    $\ell_2$ norm (\cref{def:vectorNorm-opNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.6 (iii). -/)
  (proof := /-- The kernel of the seminorm is $K$, and $\Pi^\perp$ fixes $K^\perp$, so
    $\|\Pi^\perp A v\|_2 = \|\Pi^\perp A \Pi^\perp v\|_2$ for $v \in K^\perp$. This gives
    $\le$ by \cref{lem:semicontraction-inducedSeminorm-le}. For $\ge$, apply
    \cref{lem:semicontraction-le-inducedSeminorm} to $\Pi^\perp x$ and use
    $\|\Pi^\perp x\|_2 \le \|x\|_2$ (Pythagoras). -/)]
theorem inducedSeminorm_projection
    {K : Submodule ℝ (ι → ℝ)} {Pr : Matrix ι ι ℝ}
    (hPr : IsPerpProj K Pr)
    (A : Matrix ι ι ℝ) :
    inducedSeminorm ((lpNorm ℝ 2).toSeminorm.comp Pr.mulVecLin) A =
      (lpNorm ℝ 2).opNorm (Pr * A * Pr) := by
  set N := lpNorm ℝ 2 (n := ι)
  set p := N.toSeminorm.comp Pr.mulVecLin
  have hpN : ∀ v, p v = N (Pr *ᵥ v) := fun _ => rfl
  obtain ⟨hfix, hkill⟩ := hPr.mulVec_eq
  have hidem : Pr * Pr = Pr := hPr.mul_self
  have hker : kernel p = K := by
    ext v
    change N (Pr *ᵥ v) = 0 ↔ v ∈ K
    rw [map_eq_zero_iff_eq_zero N]
    refine ⟨fun h => ?_, hkill v⟩
    simpa [h] using (hPr v).2
  have hsq : ∀ y : ι → ℝ, N y ^ 2 = y ⬝ᵥ y := fun y => by
    rw [lpNorm_two_sq, dotProduct]
    simp [sq]
  have hle : ∀ x, N (Pr *ᵥ x) ≤ N x := by
    intro x
    have horth : (Pr *ᵥ x) ⬝ᵥ (x - Pr *ᵥ x) = 0 := (hPr x).1 _ (hPr x).2
    have hx : x ⬝ᵥ x = (Pr *ᵥ x) ⬝ᵥ (Pr *ᵥ x) + (x - Pr *ᵥ x) ⬝ᵥ (x - Pr *ᵥ x) := by
      have hxab : x = Pr *ᵥ x + (x - Pr *ᵥ x) := by abel
      conv_lhs => rw [hxab]
      rw [add_dotProduct, dotProduct_add, dotProduct_add, horth,
        dotProduct_comm (x - Pr *ᵥ x) (Pr *ᵥ x), horth]
      ring
    have h2 : N (Pr *ᵥ x) ^ 2 ≤ N x ^ 2 := by
      rw [hsq, hsq, hx]
      have := hsq (x - Pr *ᵥ x)
      nlinarith [sq_nonneg (N (x - Pr *ᵥ x))]
    nlinarith [apply_nonneg N (Pr *ᵥ x), apply_nonneg N x]
  apply le_antisymm
  · refine inducedSeminorm_le p A (N.opNorm_nonneg _) fun v hv => ?_
    rw [hker] at hv
    calc p (A *ᵥ v) = N ((Pr * A * Pr) *ᵥ v) := by
          rw [hpN, ← mulVec_mulVec, ← mulVec_mulVec, hfix v hv]
      _ ≤ N.opNorm (Pr * A * Pr) * N v := N.le_opNorm _ _
      _ = N.opNorm (Pr * A * Pr) * p v := by rw [hpN, hfix v hv]
  · refine N.opNorm_le_bound _ (inducedSeminorm_nonneg _ _) fun x => ?_
    have hmem : Pr *ᵥ x ∈ perp (kernel p) := hker ▸ (hPr x).1
    calc N ((Pr * A * Pr) *ᵥ x) = p (A *ᵥ (Pr *ᵥ x)) := by
          rw [hpN, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
      _ ≤ inducedSeminorm p A * p (Pr *ᵥ x) := le_inducedSeminorm p A hmem
      _ ≤ inducedSeminorm p A * N x := by
          rw [hpN, mulVec_mulVec, hidem]
          gcongr
          · exact inducedSeminorm_nonneg _ _
          · exact hle x

/-! ### Forced bounds for trajectories in the perpendicular complement -/

omit [DecidableEq ι] in
/-- Under `A Kᗮ ⊆ Kᗮ`, the forced bound of `linear_dt_bound` holds along the trajectories of
`x(k+1) = A x(k) + u(k)` whose initial state and input lie in `Kᗮ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 11.7. -/
@[blueprint "ctds:rem:conserved-linear:dt"
  (title := "Discrete-time linear bound in the perpendicular complement")
  (statement := /-- Let $p$ be a seminorm on $\mathbb{R}^n$ with kernel $K$
    (\cref{ctds:sec:seminorms:kernel}) and let $A \in \mathbb{R}^{n \times n}$ satisfy
    $A K^\perp \subseteq K^\perp$ (\cref{def:semicontraction-perp}). Every trajectory
    (\cref{def:discreteSystem-isTrajectory}) of $x(k+1) = A x(k) + u(k)$ with
    $x(0) \in K^\perp$ and $u(k) \in K^\perp$ for all $k$ satisfies the bound of
    \cref{ctds:eq:linear-bounds:dt-solution}.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Remark~11.7. -/)
  (proof := /-- The trajectory remains in $K^\perp$ by induction. On $K^\perp$,
    \cref{lem:semicontraction-le-inducedSeminorm} gives $p(A x) \le \|A\|\, p(x)$, and the
    proof of \cref{ctds:eq:linear-bounds:dt-solution} applies. -/)]
theorem linear_dt_bound_of_perp_invariant
    {p : Seminorm ℝ (ι → ℝ)}
    {A : Matrix ι ι ℝ}
    (hA : ∀ v ∈ perp (kernel p), A *ᵥ v ∈ perp (kernel p))
    (x u : ℕ → ι → ℝ)
    (hx : (DiscreteSystem.timeInvariant (fun y w ↦ A *ᵥ y + w) (fun _ _ ↦ ())).IsTrajectory u x)
    (hx0 : x 0 ∈ perp (kernel p))
    (hu : ∀ k, u k ∈ perp (kernel p))
    (k : ℕ) :
    p (x k) ≤ inducedSeminorm p A ^ k * p (x 0) +
      ∑ s ∈ Finset.range k, inducedSeminorm p A ^ (k - s - 1) * p (u s) := by
  have hrec : ∀ k, x (k + 1) = A *ᵥ x k + u k := fun k => by
    have h := hx k
    simp only [DiscreteSystem.vectorField_apply, DiscreteSystem.timeInvariant_F] at h
    exact h
  have hmem : ∀ k, x k ∈ perp (kernel p) := by
    intro k
    induction k with
    | zero => exact hx0
    | succ k ih => rw [hrec]; exact add_mem (hA _ ih) (hu k)
  have hstep : ∀ n, p (x (n + 1)) ≤ inducedSeminorm p A * p (x n) + p (u n) := fun n => by
    rw [hrec]
    exact (map_add_le_add p _ _).trans (by gcongr; exact le_inducedSeminorm p A (hmem n))
  refine (discrete_gronwall_pow_sum (p := fun n => p (x n)) (q := fun n => p (u n))
    (inducedSeminorm_nonneg p A) fun n _ => hstep n).trans_eq ?_
  refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
  rw [Nat.sub_right_comm]

/-- Under `A Kᗮ ⊆ Kᗮ`, the forced bound of `linear_ct_bound` holds along the trajectories of
`ẋ = A x + u(t)` whose initial state and continuous input lie in `Kᗮ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 11.7. -/
@[blueprint "ctds:rem:conserved-linear:ct"
  (title := "Continuous-time linear bound in the perpendicular complement")
  (statement := /-- Let $p$ be a nonzero seminorm on $\mathbb{R}^n$ with kernel $K$
    (\cref{ctds:sec:seminorms:kernel}) and let $A \in \mathbb{R}^{n \times n}$ satisfy
    $A K^\perp \subseteq K^\perp$ (\cref{def:semicontraction-perp}). For $T \in \mathbb{R}$,
    every trajectory on $[0, T]$ (\cref{def:continuousSystem-isTrajectoryOn}) of
    $\dot x = A x + u(t)$ with continuous $u$, $x(0) \in K^\perp$ and $u(t) \in K^\perp$ for
    all $t$ satisfies the bound of \cref{ctds:eq:linear-bounds:ct-solution} on $[0, T]$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Remark~11.7. -/)
  (proof := /-- The trajectory remains in $K^\perp$, because the orthogonal projection of
    $x(t)$ onto $K$ solves $\dot y = Q A y$ with $y(0) = 0$, so it vanishes by the Euclidean
    forced bound (\cref{lem:semicontraction-seminorm-le-of-hasDerivWithinAt}). On
    $K^\perp$, \cref{lem:semicontraction-le-inducedSeminorm} gives
    $p(x + h A x) \le \|I_n + h A\|\, p(x)$, and the proof of
    \cref{ctds:eq:linear-bounds:ct-solution} applies. -/)]
theorem linear_ct_bound_of_perp_invariant
    {p : Seminorm ℝ (ι → ℝ)}
    (hp : p ≠ 0)
    {A : Matrix ι ι ℝ}
    (hA : ∀ v ∈ perp (kernel p), A *ᵥ v ∈ perp (kernel p))
    (x u : ℝ → ι → ℝ) (T : ℝ)
    (hu : Continuous u)
    (hx : (ContinuousSystem.timeInvariant (fun y w ↦ A *ᵥ y + w) (fun _ _ ↦ ())).IsTrajectoryOn
      u x (Icc 0 T))
    (hx0 : x 0 ∈ perp (kernel p))
    (hu' : ∀ t, u t ∈ perp (kernel p)) :
    ∀ t ∈ Icc 0 T, p (x t) ≤ Real.exp (logSeminorm p A * t) * p (x 0) +
      ∫ τ in (0 : ℝ)..t, Real.exp ((t - τ) * logSeminorm p A) * p (u τ) := by
  set K := kernel p
  have hstepperp : ∀ y ∈ perp K, ∀ h : ℝ,
      p (y + h • (A *ᵥ y)) ≤ inducedSeminorm p (1 + h • A) * p y := by
    intro y hy h
    have := le_inducedSeminorm p (1 + h • A) hy
    rwa [add_mulVec, one_mulVec, smul_mulVec] at this
  have hderiv := hx.hasDerivWithinAt_mulVec_add hu ordConnected_Icc
  -- `Q`, the orthogonal projection onto `K`, maps the trajectory to a solution of
  -- `ẏ = Q A y` with `y(0) = 0`
  obtain ⟨Q, hQ⟩ := exists_isPerpProj (perp K)
  obtain ⟨-, hQkill⟩ := hQ.mulVec_eq
  have hQA : ∀ t, Q *ᵥ (A *ᵥ x t + u t) = (Q * A) *ᵥ (Q *ᵥ x t) + 0 := by
    intro t
    have h2 : Q *ᵥ (A *ᵥ (x t - Q *ᵥ x t)) = 0 := hQkill _ (hA _ (hQ (x t)).2)
    rw [mulVec_sub, mulVec_sub, sub_eq_zero] at h2
    rw [mulVec_add, hQkill _ (hu' t), add_zero, add_zero, ← mulVec_mulVec, h2]
  set N := (lpNorm ℝ 2 (n := ι)).toSeminorm
  have hNperp : ∀ v, v ∈ perp (kernel N) := fun v w hw => by
    have : w = 0 := (map_eq_zero_iff_eq_zero (lpNorm ℝ 2 (n := ι))).1 hw
    rw [this, dotProduct_zero]
  have hN0 : N ≠ 0 := by
    obtain ⟨v, hv⟩ : ∃ v, p v ≠ 0 := by
      by_contra! h
      exact hp (Seminorm.ext fun v => by rw [h v]; rfl)
    have hv0 : v ≠ 0 := fun h0 => hv (by rw [h0, map_zero])
    intro hN
    have : lpNorm ℝ 2 v = 0 := by
      change N v = 0
      rw [hN]
      rfl
    exact hv0 ((map_eq_zero_iff_eq_zero (lpNorm ℝ 2 (n := ι))).1 this)
  have hy := seminorm_le_of_hasDerivWithinAt hN0 (A := Q * A) (u := fun _ => 0)
    (x := fun t => Q *ᵥ x t) (T := T) continuous_const
    (fun t ht => by
      have := (LinearMap.toContinuousLinearMap Q.mulVecLin).hasFDerivAt.comp_hasDerivWithinAt t
        (hderiv t ht)
      rw [← hQA t]
      exact this)
    (fun t _ h _ => by
      have := le_inducedSeminorm N (1 + h • (Q * A)) (hNperp (Q *ᵥ x t))
      rwa [add_mulVec, one_mulVec, smul_mulVec] at this)
  have hperp : ∀ t ∈ Icc 0 T, x t ∈ perp K := by
    intro t ht
    have h := hy t ht
    simp only [hQkill _ hx0, map_zero, mul_zero, intervalIntegral.integral_zero,
      add_zero] at h
    have h0 : Q *ᵥ x t = 0 :=
      (map_eq_zero_iff_eq_zero (lpNorm ℝ 2 (n := ι))).1 (le_antisymm h (apply_nonneg _ _))
    simpa [h0] using (hQ (x t)).2
  exact seminorm_le_of_hasDerivWithinAt hp hu hderiv
    (fun t ht h _ => hstepperp _ (hperp t (Ico_subset_Icc_self ht)) h)

/-! ### Spectral bounds -/

/-- Spectrum decomposition: if `K = image Vp` is `A`-invariant, that is,
`A_{⊥∥} = Vqᵀ A Vp = 0`, then `det(λI - A) = det(λI - A_{∥∥}) det(λI - A_{⊥⊥})`, so that
`spec(A) = spec(A|_K) ∪ spec(Aᵀ|_{Kᗮ})`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.8(i). -/
@[blueprint "ctds:lemma:spectral-seminorms:decomposition"
  (title := "Spectrum decomposition for an invariant subspace")
  (statement := /-- Let $V_p \in \mathbb{R}^{n \times k_1}$ and
    $V_q \in \mathbb{R}^{n \times k_2}$ be such that $[V_p\ V_q]$ is orthonormal
    (\cref{def:semicontraction-isOrthSplit}), and let $A \in \mathbb{R}^{n \times n}$ satisfy
    $A_{\perp\parallel} = V_q^\top A V_p = 0$, that is, the image of $V_p$ is $A$-invariant.
    Then, with $A_{\parallel\parallel} = V_p^\top A V_p$ and $A_{\perp\perp} = V_q^\top A V_q$,
    \[ \det(\lambda I_n - A) = \det(\lambda I_{k_1} - A_{\parallel\parallel})\,
      \det(\lambda I_{k_2} - A_{\perp\perp}). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.8 (i). -/)
  (proof := /-- The matrix $U = [V_p\ V_q]$ is orthogonal and $U^\top A U$ is block upper
    triangular with diagonal blocks $A_{\parallel\parallel}$ and $A_{\perp\perp}$. The
    characteristic polynomial of $A = U (U^\top A U) U^\top$ is that of $U^\top A U$, the
    product of those of the diagonal blocks. -/)]
theorem charpoly_eq_of_invariant
    {Vp : Matrix ι κ₁ ℝ} {Vq : Matrix ι κ₂ ℝ}
    (hV : IsOrthSplit Vp Vq)
    {A : Matrix ι ι ℝ}
    (hA : Vqᵀ * A * Vp = 0) :
    A.charpoly = (Vpᵀ * A * Vp).charpoly * (Vqᵀ * A * Vq).charpoly := by
  obtain ⟨hpp, hqq, hpq, hsum⟩ := hV
  set U := fromCols Vp Vq
  have hUt : Uᵀ = fromRows Vpᵀ Vqᵀ := transpose_fromCols Vp Vq
  have hqp : Vqᵀ * Vp = 0 := by
    rw [← transpose_transpose (Vqᵀ * Vp), transpose_mul, transpose_transpose, hpq,
      transpose_zero]
  have h1 : (Uᵀ * A) * U = fromBlocks (Vpᵀ * A * Vp) (Vpᵀ * A * Vq) 0 (Vqᵀ * A * Vq) := by
    rw [hUt, fromRows_mul, fromRows_mul_fromCols, hA]
  have h2 : U * (Uᵀ * A) = A := by
    rw [hUt, fromRows_mul, fromCols_mul_fromRows, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.add_mul, hsum, Matrix.one_mul]
  have hcard : Fintype.card (κ₁ ⊕ κ₂) = Fintype.card ι := by
    have h3 : Uᵀ * U = 1 := by rw [hUt, fromRows_mul_fromCols, hpp, hpq, hqp, hqq, fromBlocks_one]
    have h4 : U * Uᵀ = 1 := by rw [hUt, fromCols_mul_fromRows, hsum]
    have := Matrix.trace_mul_comm Uᵀ U
    rw [h3, h4, trace_one, trace_one] at this
    exact_mod_cast this
  have := charpoly_mul_comm' (Uᵀ * A) U
  rw [h1, h2, hcard, charpoly_fromBlocks_zero₂₁] at this
  exact ((Polynomial.isRegular_X_pow _).left.eq_iff.mp this).symm

/-- Spectral radius bound: for every seminorm `p` with `kernel p = image Vp` and every `A`,
`ρ(A_{⊥⊥}) ≤ ‖A‖`, where `A_{⊥⊥} = Vqᵀ A Vq`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.8(ii). -/
@[blueprint "ctds:lemma:spectral-seminorms:bounds:radius"
  (title := "Spectral radius bound for induced seminorms")
  (statement := /-- Let $p$ be a seminorm on $\mathbb{R}^n$ and let
    $V_p \in \mathbb{R}^{n \times k_1}$, $V_q \in \mathbb{R}^{n \times k_2}$ be such that
    $[V_p\ V_q]$ is orthonormal (\cref{def:semicontraction-isOrthSplit}) and the kernel of $p$
    (\cref{ctds:sec:seminorms:kernel}) is the image of $V_p$. For every
    $A \in \mathbb{R}^{n \times n}$, with $A_{\perp\perp} = V_q^\top A V_q$,
    \[ \rho(A_{\perp\perp}) \le \|A\|, \]
    where $\rho$ is the spectral radius (\cref{ctds:sec:spectral:spectral-radius}) and
    $\|A\|$ the induced seminorm (\cref{ctds:def:induced-norm:seminorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.8 (ii). -/)
  (proof := /-- The restricted seminorm $w \mapsto p(V_q w)$ is a norm, and by
    \cref{ctds:lemma:wellp-seminorms:coordinates:seminorm} and
    \cref{ctds:def:induced-norm:vectorNorm:opNorm}, $\|A\|$ is its induced norm of $A_{\perp\perp}$.
    Conclude with \cref{ctds:eq:rho-norm}. -/)]
theorem realSpectralRadius_le_inducedSeminorm
    {p : Seminorm ℝ (ι → ℝ)} {Vp : Matrix ι κ₁ ℝ} {Vq : Matrix ι κ₂ ℝ}
    (hV : IsOrthSplit Vp Vq)
    (hker : kernel p = LinearMap.range Vp.mulVecLin)
    (A : Matrix ι ι ℝ) :
    (Vqᵀ * A * Vq).realSpectralRadius ≤ inducedSeminorm p A := by
  let Nq : VectorNorm ℝ (κ₂ → ℝ) :=
    { toSeminorm := p.comp Vq.mulVecLin
      eq_zero_of_map_eq_zero' := fun _ hw => orthSplit_eq_zero_of_seminorm_eq_zero hV hker hw }
  rw [inducedSeminorm_eq_of_orthSplit hV hker A]
  have := realSpectralRadius_le_opNorm Nq (Vqᵀ * A * Vq)
  rw [← inducedSeminorm_toSeminorm_eq_opNorm Nq (Vqᵀ * A * Vq)] at this
  exact this

/-- Spectral abscissa bound: for every seminorm `p` with `kernel p = image Vp` and every `A`,
`α(A_{⊥⊥}) ≤ μ(A)`, where `A_{⊥⊥} = Vqᵀ A Vq`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.8(ii). -/
@[blueprint "ctds:lemma:spectral-seminorms:bounds:abscissa"
  (title := "Spectral abscissa bound for log seminorms")
  (statement := /-- Let $p$ be a seminorm on $\mathbb{R}^n$ and let
    $V_p \in \mathbb{R}^{n \times k_1}$, $V_q \in \mathbb{R}^{n \times k_2}$ be such that
    $[V_p\ V_q]$ is orthonormal (\cref{def:semicontraction-isOrthSplit}) and the kernel of $p$
    (\cref{ctds:sec:seminorms:kernel}) is the image of $V_p$. For every
    $A \in \mathbb{R}^{n \times n}$, with $A_{\perp\perp} = V_q^\top A V_q$,
    \[ \alpha(A_{\perp\perp}) \le \mu(A), \]
    where $\alpha$ is the spectral abscissa (\cref{ctds:sec:spectral:spectral-abscissa}) and
    $\mu(A)$ the log seminorm (\cref{ctds:def:induced-norm:log-seminorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.8 (ii). -/)
  (proof := /-- The restricted seminorm $w \mapsto p(V_q w)$ is a norm, and by
    \cref{ctds:lemma:wellp-seminorms:coordinates:log-seminorm} and
    \cref{ctds:def:induced-norm:vectorNorm:logNorm}, $\mu(A)$ is its log norm of $A_{\perp\perp}$.
    Conclude with \cref{ctds:eq:lognorm:abscissa-bounds:upper}. -/)]
theorem spectralAbscissa_le_logSeminorm
    {p : Seminorm ℝ (ι → ℝ)} {Vp : Matrix ι κ₁ ℝ} {Vq : Matrix ι κ₂ ℝ}
    (hV : IsOrthSplit Vp Vq)
    (hker : kernel p = LinearMap.range Vp.mulVecLin)
    (A : Matrix ι ι ℝ) :
    (Vqᵀ * A * Vq).spectralAbscissa ≤ logSeminorm p A := by
  let Nq : VectorNorm ℝ (κ₂ → ℝ) :=
    { toSeminorm := p.comp Vq.mulVecLin
      eq_zero_of_map_eq_zero' := fun _ hw => orthSplit_eq_zero_of_seminorm_eq_zero hV hker hw }
  rw [logSeminorm_eq_of_orthSplit hV hker A]
  have := spectralAbscissa_le_logNorm Nq (Vqᵀ * A * Vq)
  rw [← logSeminorm_toSeminorm_eq_logNorm Nq (Vqᵀ * A * Vq)] at this
  exact this

end Semicontraction
