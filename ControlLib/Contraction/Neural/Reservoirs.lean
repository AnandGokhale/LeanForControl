/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import ControlLib.Contraction.Neural.Certificates
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Recurrent neural networks: reservoir computing and system identification

Reservoir iterations contracting in the state and Lipschitz in the input have the echo state
property, forget their initial state and have fading memory; contracting echo state networks;
necessary conditions; continuous-time reservoirs; the direct parametrization of contracting
synaptic matrices; an example where a small spectral radius fails; deep reservoirs; and
generalized synchronization with a driving system.
-/

@[expose] public section

open Matrix Set
open scoped BoundedContinuousFunction

namespace Neural

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V]

/-! ### Contracting reservoirs -/

omit [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup V] in
/-- Two solutions of a reservoir iteration contracting with factor `ρ` along the input approach
each other geometrically: `‖x(k) - y(k)‖ ≤ ρ^{k - k₀} ‖x(k₀) - y(k₀)‖` for `k ≥ k₀`. -/
@[blueprint "lem:neural-reservoir-solutions-approach"
  (title := "Solutions of a contracting reservoir approach each other")
  (latexEnv := "lemma")
  (statement := /-- Let $\rho \ge 0$ and let $\mathsf{T}(\cdot, u(k))$ be Lipschitz with
    constant $\rho$ for every $k$.  If $x$ and $y$ solve the reservoir iteration
    (\cref{ctds:eq:reservoir-iteration}) from time $k_0$, then
    $\|x(k) - y(k)\| \le \rho^{k - k_0} \|x(k_0) - y(k_0)\|$ for $k \ge k_0$. -/)
  (proof := /-- Induction on $k - k_0$ with the Lipschitz bound of $\mathsf{T}(\cdot, u(k))$. -/)]
theorem norm_sub_le_pow_of_contracting {T : E → V → E} {u : ℤ → V} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hT : ∀ k x y, ‖T x (u k) - T y (u k)‖ ≤ ρ * ‖x - y‖) {x y : ℤ → E} {k₀ : ℤ}
    (hx : ∀ k, k₀ ≤ k → x (k + 1) = T (x k) (u k))
    (hy : ∀ k, k₀ ≤ k → y (k + 1) = T (y k) (u k)) {k : ℤ} (hk : k₀ ≤ k) :
    ‖x k - y k‖ ≤ ρ ^ (k - k₀).toNat * ‖x k₀ - y k₀‖ := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = k₀ + n := ⟨(k - k₀).toNat, by omega⟩
  rw [show (k₀ + n - k₀).toNat = n by omega]
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : k₀ ≤ k₀ + n := by omega
    rw [Nat.cast_succ, ← add_assoc, hx _ hn, hy _ hn, pow_succ']
    calc ‖T (x (k₀ + n)) (u (k₀ + n)) - T (y (k₀ + n)) (u (k₀ + n))‖
        ≤ ρ * ‖x (k₀ + n) - y (k₀ + n)‖ := hT _ _ _
      _ ≤ ρ * (ρ ^ n * ‖x k₀ - y k₀‖) := by gcongr; exact ih hn
      _ = _ := by ring

omit [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup V] in
/-- For a reservoir iteration contracting along the input, two solutions bounded on `k ≤ 0`
coincide. -/
@[blueprint "lem:neural-reservoir-solutions-unique"
  (title := "Solutions bounded in the past coincide")
  (latexEnv := "lemma")
  (statement := /-- Let $\rho \in [0, 1)$ and let $\mathsf{T}(\cdot, u(k))$ be Lipschitz with
    constant $\rho$ for every $k$.  Two solutions of the reservoir iteration
    (\cref{ctds:eq:reservoir-iteration}) on $\mathbb{Z}$ that are bounded on $\{k \le 0\}$
    coincide. -/)
  (proof := /-- By \cref{lem:neural-reservoir-solutions-approach} from a time $k_0 \le \min(k, 0)$,
    $\|x(k) - y(k)\| \le \rho^{k - k_0} M$ with $M$ a bound of $\|x - y\|$ on $\{k \le 0\}$; let
    $k_0 \to -\infty$. -/)]
theorem eq_of_isReservoirSolution_of_contracting {T : E → V → E} {u : ℤ → V} {ρ : ℝ}
    (hρ : ρ ∈ Ico (0 : ℝ) 1)
    (hT : ∀ k x y, ‖T x (u k) - T y (u k)‖ ≤ ρ * ‖x - y‖) {x y : ℤ → E}
    (hx : IsReservoirSolution T u x) (hy : IsReservoirSolution T u y)
    (hxb : Bornology.IsBounded (x '' Iic 0)) (hyb : Bornology.IsBounded (y '' Iic 0)) :
    x = y := by
  obtain ⟨Cx, hCx⟩ := hxb.exists_norm_le
  obtain ⟨Cy, hCy⟩ := hyb.exists_norm_le
  have hM : ∀ j ≤ 0, ‖x j - y j‖ ≤ Cx + Cy := fun j hj =>
    (norm_sub_le _ _).trans (add_le_add (hCx _ ⟨j, hj, rfl⟩) (hCy _ ⟨j, hj, rfl⟩))
  funext k
  have hlim : Filter.Tendsto (fun n : ℕ => ρ ^ n * (Cx + Cy)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1 hρ.2).mul_const (Cx + Cy)
  have hle : ∀ n : ℕ, ‖x k - y k‖ ≤ ρ ^ n * (Cx + Cy) := fun n => by
    set k₀ := min k 0 - n
    have h1 := norm_sub_le_pow_of_contracting hρ.1 hT (k₀ := k₀) (fun j _ => hx j)
      (fun j _ => hy j) (k := k) (by omega)
    have h2 : ρ ^ (k - k₀).toNat ≤ ρ ^ n :=
      pow_le_pow_of_le_one hρ.1 hρ.2.le (by omega)
    have h3 := hM k₀ (by omega)
    calc ‖x k - y k‖ ≤ ρ ^ (k - k₀).toNat * ‖x k₀ - y k₀‖ := h1
      _ ≤ ρ ^ n * (Cx + Cy) := by
        gcongr
        · exact pow_nonneg hρ.1 _
  have h0 : ‖x k - y k‖ ≤ 0 := ge_of_tendsto' hlim hle
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

omit [NormedSpace ℝ E] in
/-- A reservoir iteration contracting along a bounded input, and Lipschitz in the input at the
origin, has a bounded solution on `ℤ`. -/
@[blueprint "lem:neural-reservoir-exists-echo"
  (title := "Contracting reservoirs have echoes")
  (latexEnv := "lemma")
  (statement := /-- Let $E$ be complete, $\rho \in [0, 1)$, $\ell \ge 0$, and $u$ a bounded input
    sequence such that $\mathsf{T}(\cdot, u(k))$ is Lipschitz with constant $\rho$ for every $k$
    and $\|\mathsf{T}(0, u(k)) - \mathsf{T}(0, u(0))\| \le \ell \|u(k) - u(0)\|$.  Then the
    reservoir iteration (\cref{ctds:eq:reservoir-iteration}) has a bounded solution on
    $\mathbb{Z}$ (\cref{ctds:def:echo-state-property:echo}). -/)
  (proof := /-- The map $x \mapsto (k \mapsto \mathsf{T}(x(k - 1), u(k - 1)))$ sends bounded
    sequences to bounded sequences and is a contraction with factor $\rho$ in the supremum norm;
    its fixed point (Banach contraction theorem) is a bounded solution. -/)]
theorem exists_isEcho_of_contracting {T : E → V → E} {u : ℤ → V} {ρ ℓ : ℝ}
    (hρ : ρ ∈ Ico (0 : ℝ) 1) (hℓ : 0 ≤ ℓ)
    (hT : ∀ k x y, ‖T x (u k) - T y (u k)‖ ≤ ρ * ‖x - y‖)
    (hTu : ∀ k, ‖T 0 (u k) - T 0 (u 0)‖ ≤ ℓ * ‖u k - u 0‖)
    (hub : Bornology.IsBounded (range u)) : ∃ x, IsEcho T u x := by
  obtain ⟨R, hR⟩ := hub.exists_norm_le
  have hbd : ∀ (x : ℤ →ᵇ E) k, ‖T (x (k - 1)) (u (k - 1))‖ ≤
      ρ * ‖x‖ + (ℓ * (R + R) + ‖T 0 (u 0)‖) := fun x k => by
    have h1 := hT (k - 1) (x (k - 1)) 0
    have h2 := hTu (k - 1)
    have h3 : ‖u (k - 1) - u 0‖ ≤ R + R :=
      (norm_sub_le _ _).trans (add_le_add (hR _ ⟨_, rfl⟩) (hR _ ⟨_, rfl⟩))
    have h4 : ‖x (k - 1)‖ ≤ ‖x‖ := x.norm_coe_le_norm _
    calc ‖T (x (k - 1)) (u (k - 1))‖
        ≤ ‖T (x (k - 1)) (u (k - 1)) - T 0 (u (k - 1))‖ + ‖T 0 (u (k - 1)) - T 0 (u 0)‖ +
          ‖T 0 (u 0)‖ := by
          have := norm_add₃_le (a := T (x (k - 1)) (u (k - 1)) - T 0 (u (k - 1)))
            (b := T 0 (u (k - 1)) - T 0 (u 0)) (c := T 0 (u 0))
          simpa using this
      _ ≤ ρ * ‖x (k - 1)‖ + ℓ * (R + R) + ‖T 0 (u 0)‖ := by
        gcongr
        · simpa using h1
        · exact h2.trans (by gcongr)
      _ ≤ _ := by nlinarith [hρ.1]
  let F : (ℤ →ᵇ E) → (ℤ →ᵇ E) := fun x =>
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (fun k => T (x (k - 1)) (u (k - 1))) _ (hbd x)
  have hF : ContractingWith ⟨ρ, hρ.1⟩ F := by
    refine ⟨hρ.2, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    refine (BoundedContinuousFunction.dist_le (mul_nonneg hρ.1 dist_nonneg)).2 fun k => ?_
    simp only [F, BoundedContinuousFunction.ofNormedAddCommGroupDiscrete, dist_eq_norm,
      BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    refine (hT _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hρ.1)
    simpa using (x - y).norm_coe_le_norm (k - 1)
  obtain ⟨x, hx⟩ : ∃ x, F x = x := ⟨_, hF.fixedPoint_isFixedPt (f := F)⟩
  refine ⟨x, fun k => ?_, x.isBounded_range⟩
  conv_lhs => rw [← hx]
  simp [F, BoundedContinuousFunction.ofNormedAddCommGroupDiscrete]

omit [NormedSpace ℝ E] in
/-- **Echoes**: a reservoir iteration contracting in the state and Lipschitz in the input has the
echo state property.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.17 (i). -/
@[blueprint "ctds:thm:contracting-reservoirs:echo"
  (title := "Contracting reservoirs have the echo state property")
  (statement := /-- Let $\mathsf{T}(\cdot, u)$ be strongly contracting with factor $\rho \in [0, 1)$
    for every
    $u \in \mathcal{U}$, and $\mathsf{T}(x, \cdot)$ be $\ell$-Lipschitz on $\mathcal{U}$ for every
    $x$.  Then the reservoir iteration (\cref{ctds:eq:reservoir-iteration}) has the echo state
    property (\cref{ctds:def:echo-state-property}): the echo of each bounded input
    sequence is its only solution on $\mathbb{Z}$ bounded as $k \to -\infty$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.17 (i). -/)
  (proof := /-- The discrete-time input-to-state stability estimate
    (\cref{ctds:cor:discrete-ISS:i}) along the solutions started at times $k_0 \to -\infty$ gives a
    Cauchy family whose limit is the echo; two solutions bounded in the past differ by at most
    $\rho^{k - k_0}$ times a bounded quantity. -/)]
theorem hasEchoStateProperty_of_contracting {T : E → V → E} {𝒰 : Set V} {ρ ℓ : ℝ}
    (hρ : ρ ∈ Ico (0 : ℝ) 1) (hℓ : 0 ≤ ℓ)
    (hT : ∀ u ∈ 𝒰, ∀ x y, ‖T x u - T y u‖ ≤ ρ * ‖x - y‖)
    (hTu : ∀ x, ∀ u ∈ 𝒰, ∀ v ∈ 𝒰, ‖T x u - T x v‖ ≤ ℓ * ‖u - v‖) :
    HasEchoStateProperty T 𝒰 := by
  intro u hu hub
  obtain ⟨x, hx⟩ := exists_isEcho_of_contracting hρ hℓ (fun k => hT _ (hu k))
    (fun k => hTu 0 _ (hu k) _ (hu 0)) hub
  exact ⟨x, hx, fun y hy hyb => eq_of_isReservoirSolution_of_contracting hρ
    (fun k => hT _ (hu k)) hy hx.1 hyb (hx.2.subset (image_subset_range _ _))⟩

omit [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup V] in
/-- **Forgetting of the initial state**: every solution from time `k₀` approaches the echo
geometrically with factor `ρ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.17 (ii). -/
@[blueprint "ctds:thm:contracting-reservoirs:forgetting"
  (title := "Contracting reservoirs forget the initial state")
  (statement := /-- Let $\mathsf{T}(\cdot, u)$ be strongly contracting with factor $\rho \in [0, 1)$
    for every
    $u \in \mathcal{U}$, and $\mathsf{T}(x, \cdot)$ be $\ell$-Lipschitz on $\mathcal{U}$ for every
    $x$.  For each bounded input sequence $u$ with echo $x_u$, every solution $x$ from a time $k_0$
    satisfies $\|x(k) - x_u(k)\| \le \rho^{k - k_0} \|x(k_0) - x_u(k_0)\|$ for $k \ge k_0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.17 (ii). -/)
  (proof := /-- Induction on $k$ with the contraction of $\mathsf{T}(\cdot, u(k))$. -/)]
theorem norm_sub_echo_le {T : E → V → E} {𝒰 : Set V} {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1)
    (hT : ∀ u ∈ 𝒰, ∀ x y, ‖T x u - T y u‖ ≤ ρ * ‖x - y‖)
    {u : ℤ → V} (hu : ∀ k, u k ∈ 𝒰)
      {xu : ℤ → E} (hxu : IsEcho T u xu) {x : ℤ → E}
    {k₀ : ℤ} (hx : ∀ k, k₀ ≤ k → x (k + 1) = T (x k) (u k)) {k : ℤ} (hk : k₀ ≤ k) :
    ‖x k - xu k‖ ≤ ρ ^ (k - k₀).toNat * ‖x k₀ - xu k₀‖ := by
  exact norm_sub_le_pow_of_contracting hρ.1 (fun j => hT _ (hu j)) hx (fun j _ => hxu.1 j) hk

/-- A sequence bounded above with `e(k + 1) ≤ ρ e(k) + a(k)`, `ρ ∈ [0, 1)` and `a ≥ 0` bounded,
satisfies `e(k) ≤ Σ_{j ≥ 0} ρ^j a(k - j - 1)`. -/
@[blueprint "lem:neural-le-tsum-of-recursive-bound"
  (title := "Convolution bound from a one-step bound")
  (latexEnv := "lemma")
  (statement := /-- Let $\rho \in [0, 1)$, $a : \mathbb{Z} \to \mathbb{R}_{\ge 0}$ bounded and
    $e : \mathbb{Z} \to \mathbb{R}$ bounded above with $e(k + 1) \le \rho e(k) + a(k)$ for all
    $k$.  Then $e(k) \le \sum_{j=0}^\infty \rho^j a(k - j - 1)$ for all $k$. -/)
  (proof := /-- Iterating the bound $n$ times gives
    $e(k) \le \rho^n e(k - n) + \sum_{j < n} \rho^j a(k - j - 1)$; the partial sums are at most
    the convergent series, and $\rho^n e(k - n)$ is at most $\rho^n$ times an upper bound of $e$,
    which tends to $0$. -/)]
theorem le_tsum_of_le_mul_add {e a : ℤ → ℝ} {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1)
    (he : BddAbove (range e)) (ha₀ : ∀ k, 0 ≤ a k) (ha : BddAbove (range a))
    (hrec : ∀ k, e (k + 1) ≤ ρ * e k + a k) (k : ℤ) :
    e k ≤ ∑' j : ℕ, ρ ^ j * a (k - (j + 1 : ℕ)) := by
  obtain ⟨C, hC⟩ := he
  obtain ⟨A, hA⟩ := ha
  have hs : Summable fun j : ℕ => ρ ^ j * a (k - (j + 1 : ℕ)) := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (pow_nonneg hρ.1 j) (ha₀ _))
      (fun j => mul_le_mul_of_nonneg_left (hA ⟨_, rfl⟩) (pow_nonneg hρ.1 j)) ?_
    exact (summable_geometric_of_lt_one hρ.1 hρ.2).mul_right A
  have hn : ∀ n : ℕ, e k ≤ ρ ^ n * e (k - n) +
      ∑ j ∈ Finset.range n, ρ ^ j * a (k - (j + 1 : ℕ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hrec (k - (n + 1 : ℕ))
      rw [show k - ((n + 1 : ℕ) : ℤ) + 1 = k - n by push_cast; ring] at h1
      rw [Finset.sum_range_succ]
      calc e k ≤ ρ ^ n * e (k - n) + ∑ j ∈ Finset.range n, ρ ^ j * a (k - (j + 1 : ℕ)) := ih
        _ ≤ ρ ^ n * (ρ * e (k - (n + 1 : ℕ)) + a (k - (n + 1 : ℕ))) +
            ∑ j ∈ Finset.range n, ρ ^ j * a (k - (j + 1 : ℕ)) := by
          gcongr
          exact pow_nonneg hρ.1 n
        _ = _ := by push_cast; ring
  have hlim : Filter.Tendsto (fun n : ℕ => ρ ^ n * C + ∑' j : ℕ, ρ ^ j * a (k - (j + 1 : ℕ)))
      Filter.atTop (nhds (∑' j : ℕ, ρ ^ j * a (k - (j + 1 : ℕ)))) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1 hρ.2).mul_const C).add_const
      (∑' j : ℕ, ρ ^ j * a (k - (j + 1 : ℕ)))
  refine ge_of_tendsto' hlim fun n => (hn n).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left (hC ⟨_, rfl⟩) (pow_nonneg hρ.1 n)
  · exact hs.sum_le_tsum _ fun j _ => mul_nonneg (pow_nonneg hρ.1 j) (ha₀ _)

omit [NormedSpace ℝ E] in
/-- **Fading memory**: the iteration has fading memory with weights `w_j = ℓ ρ^{j-1}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.17 (iii). -/
@[blueprint "ctds:thm:contracting-reservoirs:memory"
  (title := "Contracting reservoirs have fading memory")
  (statement := /-- Let $\mathsf{T}(\cdot, u)$ be strongly contracting with factor $\rho \in [0, 1)$
    for every
    $u \in \mathcal{U}$, and $\mathsf{T}(x, \cdot)$ be $\ell$-Lipschitz on $\mathcal{U}$ for every
    $x$.  Then the iteration has fading memory (\cref{ctds:eq:reservoir-fading-memory}) with
    weights $w_j = \ell \rho^{j-1}$, $j \ge 1$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.17 (iii). -/)
  (proof := /-- The convolution bound of discrete-time input-to-state stability
    (\cref{ctds:cor:discrete-ISS:i}) applied to two echoes, started in the far past. -/)]
theorem hasFadingMemory_of_contracting {T : E → V → E} {𝒰 : Set V} {ρ ℓ : ℝ}
    (hρ : ρ ∈ Ico (0 : ℝ) 1) (hℓ : 0 ≤ ℓ)
    (hT : ∀ u ∈ 𝒰, ∀ x y, ‖T x u - T y u‖ ≤ ρ * ‖x - y‖)
    (hTu : ∀ x, ∀ u ∈ 𝒰, ∀ v ∈ 𝒰, ‖T x u - T x v‖ ≤ ℓ * ‖u - v‖) :
    HasFadingMemory T 𝒰 (fun j => ℓ * ρ ^ (j - 1)) := by
  refine ⟨fun j => mul_nonneg hℓ (pow_nonneg hρ.1 _), ?_,
    hasEchoStateProperty_of_contracting hρ hℓ hT hTu, ?_⟩
  · refine (summable_nat_add_iff 1).1 ?_
    simpa using (summable_geometric_of_lt_one hρ.1 hρ.2).mul_left ℓ
  intro u v xu xv hu hv hub hvb hxu hxv k
  obtain ⟨Cu, hCu⟩ := hxu.2.exists_norm_le
  obtain ⟨Cv, hCv⟩ := hxv.2.exists_norm_le
  obtain ⟨Ru, hRu⟩ := hub.exists_norm_le
  obtain ⟨Rv, hRv⟩ := hvb.exists_norm_le
  have key := le_tsum_of_le_mul_add (e := fun k => ‖xu k - xv k‖)
    (a := fun k => ℓ * ‖u k - v k‖) hρ ⟨Cu + Cv, ?_⟩ (fun k => mul_nonneg hℓ (norm_nonneg _))
    ⟨ℓ * (Ru + Rv), ?_⟩ ?_ k
  · refine key.trans (le_of_eq (tsum_congr fun j => ?_))
    simp only [Nat.add_sub_cancel]
    ring
  · rintro _ ⟨j, rfl⟩
    exact (norm_sub_le _ _).trans (add_le_add (hCu _ ⟨j, rfl⟩) (hCv _ ⟨j, rfl⟩))
  · rintro _ ⟨j, rfl⟩
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (hRu _ ⟨j, rfl⟩) (hRv _ ⟨j, rfl⟩))) hℓ
  · intro j
    simp only [hxu.1 j, hxv.1 j]
    calc ‖T (xu j) (u j) - T (xv j) (v j)‖
        ≤ ‖T (xu j) (u j) - T (xv j) (u j)‖ + ‖T (xv j) (u j) - T (xv j) (v j)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ρ * ‖xu j - xv j‖ + ℓ * ‖u j - v j‖ :=
          add_le_add (hT _ (hu j) _ _) (hTu _ _ (hu j) _ (hv j))

/-- The weights `ℓ ρ^{j-1}`, `j ≥ 1`, have sum `ℓ / (1 - ρ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.17 (iii). -/
@[blueprint "ctds:thm:contracting-reservoirs:memory:sum"
  (title := "Sum of the fading-memory weights")
  (latexEnv := "lemma")
  (statement := /-- For $\rho \in [0, 1)$, $\sum_{j=1}^\infty \ell \rho^{j-1} = \ell / (1 - \rho)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.17 (iii). -/)
  (proof := /-- Geometric series. -/)]
theorem tsum_fading_weights {ρ ℓ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    ∑' j : ℕ, ℓ * ρ ^ j = ℓ / (1 - ρ) := by
  rw [tsum_mul_left, tsum_geometric_of_lt_one hρ.1 hρ.2, div_eq_mul_inv]

omit [NormedSpace ℝ E] in
/-- `x_u(k)` depends only on the inputs `u(j)`, `j < k`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.17 (iii). -/
@[blueprint "ctds:thm:contracting-reservoirs:memory:causal"
  (title := "Echoes depend only on past inputs")
  (statement := /-- Let $\mathsf{T}(\cdot, u)$ be strongly contracting with factor $\rho \in [0, 1)$
    for every
    $u \in \mathcal{U}$, and $\mathsf{T}(x, \cdot)$ be $\ell$-Lipschitz on $\mathcal{U}$ for every
    $x$.  If two bounded input sequences agree before time $k$, their echoes agree at time $k$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.17 (iii). -/)
  (proof := /-- The fading-memory bound (\cref{ctds:thm:contracting-reservoirs:memory}) at time $k$
    involves
    only $u(j) - v(j)$ with $j < k$. -/)]
theorem echo_eq_of_eqOn_Iio {T : E → V → E} {𝒰 : Set V} {ρ ℓ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1)
    (hℓ : 0 ≤ ℓ)
    (hT : ∀ u ∈ 𝒰, ∀ x y, ‖T x u - T y u‖ ≤ ρ * ‖x - y‖)
    (hTu : ∀ x, ∀ u ∈ 𝒰, ∀ v ∈ 𝒰, ‖T x u - T x v‖ ≤ ℓ * ‖u - v‖) {u : ℤ → V} (hu : ∀ k, u k ∈ 𝒰)
      (hub : Bornology.IsBounded (range u)) {v : ℤ → V} (hv : ∀ k, v k ∈ 𝒰)
    (hvb : Bornology.IsBounded (range v)) {xu xv : ℤ → E} (hxu : IsEcho T u xu)
    (hxv : IsEcho T v xv) {k : ℤ} (huv : ∀ j < k, u j = v j) : xu k = xv k := by
  have h := (hasFadingMemory_of_contracting hρ hℓ hT hTu).2.2.2 u v xu xv hu hv hub hvb hxu hxv k
  have h0 : ∀ j : ℕ, ℓ * ρ ^ (j + 1 - 1) * ‖u (k - (j + 1 : ℕ)) - v (k - (j + 1 : ℕ))‖ = 0 :=
    fun j => by rw [huv _ (by omega), sub_self, norm_zero, mul_zero]
  simp only [h0, tsum_zero] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

omit [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup V] in
/-- **Entrainment**: a `p`-periodic input sequence has a `p`-periodic echo.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.17 (iv). -/
@[blueprint "ctds:thm:contracting-reservoirs:shift:periodic"
  (title := "Periodic inputs have periodic echoes")
  (statement := /-- Let $\mathsf{T}(\cdot, u)$ be strongly contracting with factor $\rho \in [0, 1)$
    for every
    $u \in \mathcal{U}$, and $\mathsf{T}(x, \cdot)$ be $\ell$-Lipschitz on $\mathcal{U}$ for every
    $x$.  A $p$-periodic bounded input sequence has a $p$-periodic echo.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.17 (iv). -/)
  (proof := /-- \cref{ctds:thm:contracting-reservoirs:shift} with $s = p$ and uniqueness of the echo
    (\cref{ctds:thm:contracting-reservoirs:echo}). -/)]
theorem echo_periodic {T : E → V → E} {𝒰 : Set V} {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1)
    (hT : ∀ u ∈ 𝒰, ∀ x y, ‖T x u - T y u‖ ≤ ρ * ‖x - y‖)
    {u : ℤ → V} (hu : ∀ k, u k ∈ 𝒰)
      {xu : ℤ → E} (hxu : IsEcho T u xu) {p : ℤ}
    (hp : ∀ k, u (k + p) = u k) (k : ℤ) : xu (k + p) = xu k := by
  have hs := isEcho_shift hxu p
  have hup : (fun k => u (k + p)) = u := funext hp
  rw [hup] at hs
  have := eq_of_isReservoirSolution_of_contracting hρ (fun j => hT _ (hu j)) hs.1 hxu.1
    (hs.2.subset (image_subset_range _ _)) (hxu.2.subset (image_subset_range _ _))
  exact congrFun this k

omit [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup V] in
/-- A constant input `ub` has a constant echo, the fixed point of `T(·, ub)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.17 (iv). -/
@[blueprint "ctds:thm:contracting-reservoirs:shift:constant"
  (title := "Constant inputs have constant echoes")
  (statement := /-- Let $\mathsf{T}(\cdot, u)$ be strongly contracting with factor $\rho \in [0, 1)$
    for every
    $u \in \mathcal{U}$, and $\mathsf{T}(x, \cdot)$ be $\ell$-Lipschitz on $\mathcal{U}$ for every
    $x$.  The echo of a constant input sequence $u(k) \equiv \bar u$ is constant, equal to the
    fixed point of $\mathsf{T}(\cdot, \bar u)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.17 (iv). -/)
  (proof := /-- The constant sequence $\bar x$ is a bounded solution; uniqueness of the echo. -/)]
theorem echo_const {T : E → V → E} {𝒰 : Set V} {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1)
    (hT : ∀ u ∈ 𝒰, ∀ x y, ‖T x u - T y u‖ ≤ ρ * ‖x - y‖)
    {ub : V} (hub : ub ∈ 𝒰) {xb : E}
      (hxb : T xb ub = xb)
    {xu : ℤ → E} (hxu : IsEcho T (fun _ => ub) xu) (k : ℤ) : xu k = xb := by
  have hc : IsReservoirSolution T (fun _ => ub) (fun _ => xb) := fun _ => hxb.symm
  have := eq_of_isReservoirSolution_of_contracting hρ (u := fun _ => ub) (fun _ => hT _ hub)
    hxu.1 hc (hxu.2.subset (image_subset_range _ _))
    ((Set.finite_singleton xb).isBounded.subset (by rintro _ ⟨_, _, rfl⟩; rfl))
  exact congrFun this k

/-! ### Contracting echo state networks -/

omit [Fintype ι] [DecidableEq ι] in
/-- In a monotonic norm, an elementwise map with `1`-Lipschitz activation functions is
nonexpansive. -/
@[blueprint "lem:neural-elementwiseMap-nonexpansive-of-isMonotone"
  (title := "Elementwise maps of $1$-Lipschitz functions in a monotonic norm")
  (latexEnv := "lemma")
  (statement := /-- Let $N$ be a monotonic norm on $\mathbb{R}^n$
    (\cref{ctds:fact:weighted-norm:monotonic}) and each $\varphi_i$ be $1$-Lipschitz.  The
    elementwise map $\Phi$ (\cref{def:elementwiseMap}) satisfies
    $N(\Phi(x) - \Phi(y)) \le N(x - y)$. -/)
  (proof := /-- $|\varphi_i(x_i) - \varphi_i(y_i)| \le |x_i - y_i|$ for each $i$, and $N$ is
    monotonic. -/)]
theorem norm_elementwiseMap_sub_le_of_isMonotone {N : VectorNorm ℝ (ι → ℝ)} (hN : N.IsMonotone)
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, LipschitzWith 1 (φ i)) (x y : ι → ℝ) :
    N (elementwiseMap φ x - elementwiseMap φ y) ≤ N (x - y) :=
  hN _ _ fun i => by
    simpa [elementwiseMap, Real.dist_eq] using (hφ i).dist_le_mul (x i) (y i)

/-- **Increment bound of the echo state network**: in a monotonic norm with `‖A‖ ≤ ρ` and
`1`-Lipschitz activations, `N(T(x, u) - T(y, v)) ≤ (1 - h(1 - ρ)) N(x - y) + h N(B(u - v))`. -/
@[blueprint "lem:neural-echoStateMap-increment"
  (title := "Increment bound of the echo state network")
  (latexEnv := "lemma")
  (statement := /-- Let $N$ be a monotonic norm on $\mathbb{R}^n$
    (\cref{ctds:fact:weighted-norm:monotonic}) with $\|A\| \le \rho$, let $h \in [0, 1]$ and let
    the activation functions be $1$-Lipschitz.  The update $\mathsf{T}$ of the echo state network
    (\cref{ctds:eq:neural-reservoir}) satisfies
    $N(\mathsf{T}(x, u) - \mathsf{T}(y, v)) \le (1 - h(1 - \rho)) N(x - y) + h N(B(u - v))$. -/)
  (proof := /-- Triangle inequality; the elementwise map does not increase $N$
    (\cref{lem:neural-elementwiseMap-nonexpansive-of-isMonotone}), and
    $N(A(x - y)) \le \rho N(x - y)$. -/)]
theorem norm_echoStateMap_sub_le [Fintype κ] {N : VectorNorm ℝ (ι → ℝ)} (hN : N.IsMonotone)
    {A : Matrix ι ι ℝ} {ρ : ℝ} (hA : N.opNorm A ≤ ρ) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1)
    (B : Matrix ι κ ℝ) (b : ι → ℝ) {φ : ι → ℝ → ℝ} (hφ : ∀ i, LipschitzWith 1 (φ i))
    (x y : ι → ℝ) (u v : κ → ℝ) :
    N (echoStateMap h A B b φ x u - echoStateMap h A B b φ y v) ≤
      (1 - h * (1 - ρ)) * N (x - y) + h * N (B *ᵥ (u - v)) := by
  have h1 : 0 ≤ 1 - h := by linarith [hh.2]
  have hdiff : echoStateMap h A B b φ x u - echoStateMap h A B b φ y v =
      (1 - h) • (x - y) + h • (elementwiseMap φ (A *ᵥ x + B *ᵥ u + b) -
        elementwiseMap φ (A *ᵥ y + B *ᵥ v + b)) := by
    simp only [echoStateMap, smul_sub]
    abel
  have harg : A *ᵥ x + B *ᵥ u + b - (A *ᵥ y + B *ᵥ v + b) = A *ᵥ (x - y) + B *ᵥ (u - v) := by
    simp only [mulVec_sub]
    abel
  have hΦ := norm_elementwiseMap_sub_le_of_isMonotone hN hφ (A *ᵥ x + B *ᵥ u + b)
    (A *ᵥ y + B *ᵥ v + b)
  rw [harg] at hΦ
  have hAx := (N.le_opNorm A (x - y)).trans (mul_le_mul_of_nonneg_right hA (apply_nonneg N _))
  rw [hdiff]
  calc N ((1 - h) • (x - y) + h • (elementwiseMap φ (A *ᵥ x + B *ᵥ u + b) -
        elementwiseMap φ (A *ᵥ y + B *ᵥ v + b)))
      ≤ (1 - h) * N (x - y) + h * N (elementwiseMap φ (A *ᵥ x + B *ᵥ u + b) -
        elementwiseMap φ (A *ᵥ y + B *ᵥ v + b)) := by
        refine (map_add_le_add N _ _).trans (le_of_eq ?_)
        rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1,
          abs_of_nonneg hh.1]
    _ ≤ (1 - h) * N (x - y) + h * (N (A *ᵥ (x - y)) + N (B *ᵥ (u - v))) := by
        gcongr
        · exact hh.1
        · exact hΦ.trans (map_add_le_add N _ _)
    _ ≤ (1 - h) * N (x - y) + h * (ρ * N (x - y) + N (B *ᵥ (u - v))) := by
        gcongr
        exact hh.1
    _ = _ := by ring

/-- **Contracting echo state networks**: if `‖A‖ ≤ ρ < 1` in a monotonic norm and the activations
are `1`-Lipschitz, the update is strongly contracting with factor `1 - h(1 - ρ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 10.18. -/
@[blueprint "ctds:cor:firing-rate-reservoirs:contracting"
  (title := "Echo state networks are contracting")
  (latexEnv := "corollary")
  (statement := /-- Consider the echo state network (\cref{ctds:eq:neural-reservoir}) with
    $1$-Lipschitz activation
    functions.  If $\|A\| \le \rho < 1$ for a monotonic norm on $\mathbb{R}^n$
    (\cref{ctds:fact:weighted-norm:monotonic}), then for each $u$ the map
    $x \mapsto (1 - h) x + h \Phi(A x + B u + b)$ is strongly contracting with factor
    $1 - h(1 - \rho)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~10.18. -/)
  (proof := /-- $\|[d] A\| \le \|A\| \le \rho$ for $|d_i| \le 1$ in a monotonic norm
    (\cref{ctds:rem:neural-discrete-monotonic:firing-rate}); average with the identity. -/)]
theorem lipschitzConstant_echoStateMap_le [Fintype κ] {N : VectorNorm ℝ (ι → ℝ)} (hN : N.IsMonotone)
    {A : Matrix ι ι ℝ} {ρ : ℝ} (hA : N.opNorm A ≤ ρ) (hρ : ρ < 1) {h : ℝ}
    (hh : h ∈ Ioc (0 : ℝ) 1) (B : Matrix ι κ ℝ) (b : ι → ℝ) {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, LipschitzWith 1 (φ i)) (u : κ → ℝ) :
    N.lipschitzConstant univ (fun x => echoStateMap h A B b φ x u) ≤
      ENNReal.ofReal (1 - h * (1 - ρ)) := by
  have hρ₀ : 0 ≤ ρ := (N.opNorm_nonneg A).trans hA
  have hr : 0 ≤ 1 - h * (1 - ρ) := by nlinarith [hh.1, hh.2]
  rw [ENNReal.ofReal]
  refine N.lipschitzConstant_le_iff.2 fun x _ y _ => ?_
  rw [Real.coe_toNNReal _ hr]
  simpa using norm_echoStateMap_sub_le hN hA ⟨hh.1.le, hh.2⟩ B b hφ x y u u

/-- The echo state network has the echo state property, with fading-memory weights
`w_j = h ‖B‖ (1 - h(1 - ρ))^{j-1}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 10.18. -/
@[blueprint "ctds:cor:firing-rate-reservoirs:memory"
  (title := "Echo state networks have fading memory")
  (latexEnv := "corollary")
  (statement := /-- In the setting of \cref{ctds:cor:firing-rate-reservoirs:contracting}, with a
    norm
    $N_{\mathcal{U}}$ on $\mathbb{R}^m$ (\cref{def:neural-echoStateReservoir}), the network has the
    echo
    state property and fading memory with weights $w_j = h \|B\| (1 - h(1 - \rho))^{j-1}$, with
    $\|B\|$ induced by $N_{\mathcal{U}}$ and $N$ (\cref{ctds:eq:j-to-i-induced-norm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~10.18. -/)
  (proof := /-- \cref{ctds:thm:contracting-reservoirs:memory} with factor $1 - h(1 - \rho)$ and
    input
    Lipschitz constant $h \|B\|$. -/)]
theorem hasFadingMemory_echoStateReservoir [DecidableEq κ] [Fintype κ] {N : VectorNorm ℝ (ι → ℝ)}
    (hN : N.IsMonotone) (NU : VectorNorm ℝ (κ → ℝ))
    {A : Matrix ι ι ℝ} {ρ : ℝ} (hA : N.opNorm A ≤ ρ) (hρ : ρ < 1) {h : ℝ}
    (hh : h ∈ Ioc (0 : ℝ) 1) (B : Matrix ι κ ℝ) (b : ι → ℝ) {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, LipschitzWith 1 (φ i)) :
    HasFadingMemory (echoStateReservoir N NU h A B b φ) univ
      (fun j => h * VectorNorm.opNormFromTo NU N B * (1 - h * (1 - ρ)) ^ (j - 1)) := by
  have hρ₀ : 0 ≤ ρ := (N.opNorm_nonneg A).trans hA
  have : CompleteSpace (WithVectorNorm N) := FiniteDimensional.completeSpace ℝ _
  have hh' : h ∈ Icc (0 : ℝ) 1 := ⟨hh.1.le, hh.2⟩
  refine hasFadingMemory_of_contracting ⟨by nlinarith [hh.1, hh.2], leaky_factor_lt_one hρ hh.1⟩
    (mul_nonneg hh.1.le (VectorNorm.opNormFromTo_nonneg _ _ _)) ?_ ?_
  · intro u _ x y
    simpa [WithVectorNorm.norm_def, echoStateReservoir] using
      norm_echoStateMap_sub_le hN hA hh' B b hφ x.vec y.vec u.vec u.vec
  · intro x u _ v _
    have h1 := norm_echoStateMap_sub_le hN hA hh' B b hφ x.vec x.vec u.vec v.vec
    have h2 := VectorNorm.le_opNormFromTo NU N B (u.vec - v.vec)
    simp only [sub_self, map_zero, mul_zero, zero_add] at h1
    simp only [WithVectorNorm.norm_def, echoStateReservoir, WithVectorNorm.vec_sub]
    calc N ((WithVectorNorm.of N (echoStateMap h A B b φ x.vec u.vec)).vec -
          (WithVectorNorm.of N (echoStateMap h A B b φ x.vec v.vec)).vec)
        ≤ h * N (B *ᵥ (u.vec - v.vec)) := h1
      _ ≤ h * (VectorNorm.opNormFromTo NU N B * NU (u.vec - v.vec)) := by gcongr; exact hh.1.le
      _ = _ := by ring

/-- The weights `h ‖B‖ (1 - h(1 - ρ))^{j-1}` have sum `‖B‖ / (1 - ρ)`, independent of `h`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 10.18. -/
@[blueprint "ctds:cor:firing-rate-reservoirs:sum"
  (title := "The fading-memory sum does not depend on the leak rate")
  (latexEnv := "corollary")
  (statement := /-- The weights of \cref{ctds:cor:firing-rate-reservoirs:memory} have sum $\|B\| /
    (1 - \rho)$,
    independent of the leak rate $h$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~10.18. -/)
  (proof := /-- Geometric series with ratio $1 - h(1 - \rho) \in [0, 1)$. -/)]
theorem tsum_echoState_weights {ρ h β : ℝ} (hρ : ρ < 1) (hh : h ∈ Ioc (0 : ℝ) 1)
    (hρ₀ : 0 ≤ ρ) :
    ∑' j : ℕ, h * β * (1 - h * (1 - ρ)) ^ j = β / (1 - ρ) := by
  have hr₀ : 0 ≤ 1 - h * (1 - ρ) := by nlinarith [hh.1, hh.2]
  have hr₁ : 1 - h * (1 - ρ) < 1 := leaky_factor_lt_one hρ hh.1
  have hne : h * (1 - ρ) ≠ 0 := (mul_pos hh.1 (by linarith)).ne'
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr₀ hr₁, sub_sub_cancel]
  field_simp
  exact mul_div_cancel_left₀ β hh.1.ne'

/-! ### Necessary conditions -/

/-- If the spectral radius of `(1 - h)I + hA` exceeds `1`, the network with `Φ = tanh` and `b = 0`
does not have the echo state property for the zero input.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 10.19 (i). -/
@[blueprint "ctds:rem:reservoir-design:necessity"
  (title := "A large linearization excludes the echo state property")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:rem:reservoir-design:necessity:fixed-point}, if
    $\rho((1 - h) I_n + h A) > 1$ (\cref{ctds:sec:spectral:spectral-radius}), the network does not
    have
    the echo state property.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~10.19 (i). -/)
  (proof := /-- The origin is an unstable fixed point; a solution on its unstable manifold is
    bounded in the
    past and differs from the echo $0$. -/)]
theorem not_hasEchoStateProperty_of_realSpectralRadius [Fintype κ] {h : ℝ}
    (hh : h ∈ Ioc (0 : ℝ) 1) {A : Matrix ι ι ℝ}
    (hA : 1 < ((1 - h) • 1 + h • A).realSpectralRadius) :
    ¬ HasEchoStateProperty
      (fun x (u : κ → ℝ) => echoStateMap h A (0 : Matrix ι κ ℝ) 0 (fun _ => Real.tanh) x u) {0} :=
      by
  sorry

/-- A real eigenpair of a real matrix gives a complex eigenvalue of its complexification. -/
@[blueprint "lem:neural-ofReal-mem-spectrum-complexify"
  (title := "Real eigenvalues are complex eigenvalues")
  (latexEnv := "lemma")
  (statement := /-- If $A \in \mathbb{R}^{n \times n}$, $v \in \mathbb{R}^n \setminus \{0\}$ and
    $A v = \mu v$ with $\mu \in \mathbb{R}$, then $\mu$ is an eigenvalue of $A$ seen as a complex
    matrix. -/)
  (proof := /-- $v$, seen in $\mathbb{C}^n$, is a nonzero eigenvector
    (\cref{lem:mem-spectrum-iff-exists-eigenpair}). -/)]
theorem ofReal_mem_spectrum_complexify_of_mulVec_eq {A : Matrix ι ι ℝ} {μ : ℝ} {v : ι → ℝ}
    (hv : v ≠ 0) (hAv : A *ᵥ v = μ • v) : (μ : ℂ) ∈ spectrum ℂ A.complexify := by
  refine (mem_spectrum_iff_exists_eigenpair _ _).2 ⟨fun i => (v i : ℂ), ?_, ?_⟩
  · intro h
    exact hv (funext fun i => by simpa using congrFun h i)
  · ext i
    simpa [mulVec, dotProduct, Complex.ofReal_sum] using congrArg (fun w => ((w i : ℝ) : ℂ)) hAv

/-- For a nonnegative `A` and `n ≥ 1`, `ρ((1 - h)I + hA) = 1 - h + hρ(A)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 10.19 (ii). -/
@[blueprint "ctds:rem:reservoir-design:nonnegative:radius"
  (title := "Spectral radius for nonnegative synaptic matrices")
  (latexEnv := "lemma")
  (statement := /-- For $n \ge 1$, a nonnegative $A$ and $h \in (0, 1]$,
    $\rho((1 - h) I_n + h A) = 1 - h + h \rho(A)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~10.19 (ii). -/)
  (proof := /-- A nonnegative Perron eigenvector $v$ of $A$ for $\rho(A)$ (\cref{ctds:thm:pf:ii})
    is an eigenvector of $(1 - h) I_n + h A$ for $1 - h + h \rho(A)$, so this number is at most
    the spectral radius.  Conversely, $(1 - h) I_n + h A$ is nonnegative; a Perron eigenvector $w$
    for its spectral radius $r$ is an eigenvector of $A$ for $(r - 1 + h) / h$, which is therefore
    at most $\rho(A)$. -/)]
theorem realSpectralRadius_leaky_of_nonneg [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsNonnegative) {h : ℝ} (hh : h ∈ Ioc (0 : ℝ) 1) :
    ((1 - h) • 1 + h • A).realSpectralRadius = 1 - h + h * A.realSpectralRadius := by
  set M : Matrix ι ι ℝ := (1 - h) • 1 + h • A with hMdef
  have h1 : 0 ≤ 1 - h := by linarith [hh.2]
  have hMv : ∀ v : ι → ℝ, M *ᵥ v = (1 - h) • v + h • (A *ᵥ v) := fun v => by
    simp [hMdef, add_mulVec, smul_mulVec]
  have hM : M.IsNonnegative := fun i j => by
    simp only [hMdef, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · nlinarith [hA i j, hh.1]
    · nlinarith [hA i j, hh.1]
  apply le_antisymm
  · obtain ⟨w, hw0, -, hMw⟩ := perron_frobenius_exists_nonneg_eigenvector hM
    have hAw : A *ᵥ w = ((M.realSpectralRadius - (1 - h)) / h) • w := by
      have h2 := (hMv w).symm.trans hMw
      ext i
      have h3 := congrFun h2 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h3 ⊢
      rw [div_mul_eq_mul_div, eq_div_iff hh.1.ne']
      linarith
    have h4 := norm_le_realSpectralRadius A (ofReal_mem_spectrum_complexify_of_mulVec_eq hw0 hAw)
    rw [Complex.norm_real, Real.norm_eq_abs] at h4
    have h5 := (le_abs_self _).trans h4
    rw [div_le_iff₀ hh.1] at h5
    linarith
  · obtain ⟨v, hv0, -, hAv⟩ := perron_frobenius_exists_nonneg_eigenvector hA
    have hMv' : M *ᵥ v = (1 - h + h * A.realSpectralRadius) • v := by
      rw [hMv, hAv, smul_smul, ← add_smul]
    have h4 := norm_le_realSpectralRadius M (ofReal_mem_spectrum_complexify_of_mulVec_eq hv0 hMv')
    rw [Complex.norm_real, Real.norm_eq_abs] at h4
    exact (le_abs_self _).trans h4


/-- For a nonnegative `A` with `ρ(A) < 1` and `1`-Lipschitz activations, the network has the echo
state property, through a weighted `ℓ∞` norm.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 10.19 (ii). -/
@[blueprint "ctds:rem:reservoir-design:nonnegative:echo"
  (title := "Nonnegative synaptic matrices with small spectral radius")
  (latexEnv := "lemma")
  (statement := /-- For a nonnegative $A$ with $\rho(A) < 1$ and $1$-Lipschitz activation functions,
    some weighted
    $\ell_\infty$ norm satisfies $\|A\| < 1$, and the network has the echo state property with the
    fading-memory weights of \cref{ctds:cor:firing-rate-reservoirs:memory}.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~10.19 (ii). -/)
  (proof := /-- \cref{ctds:rem:neural-discrete-monotonic:weights-linfty} and
    \cref{ctds:cor:firing-rate-reservoirs:memory}. -/)]
theorem hasFadingMemory_of_nonneg [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ}
    (hA : A.IsNonnegative) (hρ : A.realSpectralRadius < 1) (NU : VectorNorm ℝ (κ → ℝ)) {h : ℝ}
    (hh : h ∈ Ioc (0 : ℝ) 1) (B : Matrix ι κ ℝ) (b : ι → ℝ) {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, LipschitzWith 1 (φ i)) :
    ∃ (η : ι → ℝ) (hη : ∀ i, 0 < η i), ∃ ρ < 1,
      HasFadingMemory (echoStateReservoir (VectorNorm.weightedLinfty hη) NU h A B b φ) univ
        (fun j => h * VectorNorm.opNormFromTo NU (VectorNorm.weightedLinfty hη) B *
          (1 - h * (1 - ρ)) ^ (j - 1)) := by
  obtain ⟨η, hη, hle⟩ := exists_opNorm_weightedLinfty_le A (half_pos (sub_pos.2 hρ))
  rw [show (A.map fun a => |a|) = A from Matrix.ext fun i j => abs_of_nonneg (hA i j)] at hle
  have hlt : (VectorNorm.weightedLinfty hη).opNorm A < 1 := hle.trans_lt (by linarith)
  refine ⟨η, hη, _, hlt, ?_⟩
  exact hasFadingMemory_echoStateReservoir (VectorNorm.isMonotone_weighted_lpNorm_diagonal ⊤ _)
    NU le_rfl hlt hh B b hφ

/-- For a nonnegative `A` with `ρ(A) > 1`, `Φ = tanh` and `b = 0`, the network does not have the
echo state property.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 10.19 (ii). -/
@[blueprint "ctds:rem:reservoir-design:nonnegative:no-echo"
  (title := "Nonnegative synaptic matrices with large spectral radius")
  (latexEnv := "lemma")
  (statement := /-- For a nonnegative $A$ with $\rho(A) > 1$, $\Phi = \tanh$ and $b = 0$, the
    network does not have
    the echo state property.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~10.19 (ii). -/)
  (proof := /-- \cref{ctds:rem:reservoir-design:nonnegative:radius} and
    \cref{ctds:rem:reservoir-design:necessity}. -/)]
theorem not_hasEchoStateProperty_of_nonneg [Fintype κ] {A : Matrix ι ι ℝ}
    (hA : A.IsNonnegative) (hρ : 1 < A.realSpectralRadius) {h : ℝ} (hh : h ∈ Ioc (0 : ℝ) 1) :
    ¬ HasEchoStateProperty
      (fun x (u : κ → ℝ) => echoStateMap h A (0 : Matrix ι κ ℝ) 0 (fun _ => Real.tanh) x u) {0} :=
      by
  have hι : Nonempty ι := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    rw [realSpectralRadius_of_isEmpty] at hρ
    linarith
  refine not_hasEchoStateProperty_of_realSpectralRadius hh ?_
  rw [realSpectralRadius_leaky_of_nonneg hA hh]
  nlinarith [hh.1]

/-- **Continuous-time reservoirs**: for `(0, 1)` slope-restricted activations and `α(M) < 1`, each
bounded continuous input has exactly one bounded solution on `ℝ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 10.19 (iv). -/
@[blueprint "ctds:rem:reservoir-design:continuous"
  (title := "Continuous-time reservoirs have unique bounded solutions")
  (latexEnv := "lemma")
  (statement := /-- For $\dot x = -x + \Phi(A x + B u(t) + b)$ with $(0, 1)$ slope-restricted
    activation functions and
    $\alpha(\lceil A \rceil_{\mathrm{Mzr}}) < 1$, each bounded continuous input
    $u : \mathbb{R} \to \mathbb{R}^m$ has exactly one bounded solution on $\mathbb{R}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~10.19 (iv). -/)
  (proof := /-- Contractivity in a weighted $\ell_\infty$ norm
    (\cref{ctds:cor:neural-Metzler:reducible:firing-rate})
    and the convolution bound of continuous-time input-to-state stability. -/)]
theorem existsUnique_bounded_solution_firingRate [Fintype κ] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {b : ι → ℝ} {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, SlopeRestricted 0 1 (φ i)) (hα : (metzlerMajorant A).spectralAbscissa < 1)
      {u : ℝ → κ → ℝ}
    (huc : Continuous u) (hub : Bornology.IsBounded (range u)) :
    ∃! x : ℝ → ι → ℝ, Bornology.IsBounded (range x) ∧
      ∀ t, HasDerivAt x (-x t + elementwiseMap φ (A *ᵥ x t + B *ᵥ u t + b)) t := by
  sorry

/-- Two solutions of the continuous-time firing-rate reservoir with `C = I` under inputs `u`, `v`,
in a weighted `ℓ∞` norm in which the field is contracting with rate `c` for every input, satisfy
`D⁺‖x_u - x_v‖ ≤ -c ‖x_u - x_v‖ + ‖B‖ NU(u - v)`. -/
@[blueprint "lem:neural-diniDerivRight-norm-sub-firingRate-le"
  (title := "Differential inequality for two firing-rate reservoir solutions")
  (latexEnv := "lemma")
  (statement := /-- Let the activation functions be $(0, 1)$ slope-restricted and let
    $\operatorname{osL}_{\infty,[\eta]^{-1}}\bigl(f_{\mathrm{FR}}(\cdot, B v + b)\bigr) \le -c$
    for every $v$, with $C = I_n$. If $x_u$ and $x_v$ are differentiable at $t$ with
    $\dot x_w = -x_w + \Phi(A x_w + B w(t) + b)$, then
    $D^{+}\|x_u - x_v\|(t) \le -c \|x_u(t) - x_v(t)\| + \|B\| \, N_U(u(t) - v(t))$, with
    $\|\cdot\| = \|\cdot\|_{\infty,[\eta]^{-1}}$ and $\|B\|$ the induced norm from $N_U$. -/)
  (proof := /-- If $x_u(t) \ne x_v(t)$, bound the pairing of the derivative with
    $x_u(t) - x_v(t)$ by the one-sided Lipschitz constant of the field at the input $u(t)$ plus
    the change of the field with the input, which is at most $\|B\| N_U(u(t) - v(t))$ since
    the activations are $1$-Lipschitz and the norm is monotonic
    (\cref{lem:diniDerivRight-norm-le-of-pairing-le}). If $x_u(t) = x_v(t)$, the Dini
    derivative is at most the norm of the derivative, the same input term. -/)]
theorem diniDerivRight_norm_sub_firingRate_le [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ}
    {B : Matrix ι κ ℝ} {b : ι → ℝ} {φ : ι → ℝ → ℝ} (hφ : ∀ i, SlopeRestricted 0 1 (φ i))
    {η : ι → ℝ} (hη : ∀ i, 0 < η i) (NU : VectorNorm ℝ (κ → ℝ)) {c : ℝ}
    (hcon : ∀ v : κ → ℝ, (VectorNorm.weightedLinfty hη).oneSidedLipschitz univ
      (firingRateField 1 A φ (B *ᵥ v + b)) ≤ ((-c : ℝ) : EReal))
    {u v : ℝ → κ → ℝ} {xu xv : ℝ → ι → ℝ} {t : ℝ}
    (hxu : HasDerivAt xu (-xu t + elementwiseMap φ (A *ᵥ xu t + B *ᵥ u t + b)) t)
    (hxv : HasDerivAt xv (-xv t + elementwiseMap φ (A *ᵥ xv t + B *ᵥ v t + b)) t) :
    D⁺ (fun r => (VectorNorm.weightedLinfty hη) (xu r - xv r)) t ≤
      ((-c * (VectorNorm.weightedLinfty hη) (xu t - xv t) +
        VectorNorm.opNormFromTo NU (VectorNorm.weightedLinfty hη) B * NU (u t - v t) : ℝ) :
          EReal) := by
  set N := VectorNorm.weightedLinfty hη
  set K := VectorNorm.opNormFromTo NU N B
  -- the field at the input `w`, on `ℝⁿ` carrying `N`
  set f : (κ → ℝ) → WithVectorNorm N → WithVectorNorm N := fun w z =>
    WithVectorNorm.of N (firingRateField 1 A φ (B *ᵥ w + b) z.vec)
  have hf (w : κ → ℝ) (z : ι → ℝ) : (f w (WithVectorNorm.of N z)).vec =
      -z + elementwiseMap φ (A *ᵥ z + B *ᵥ w + b) := by
    simp [f, firingRateField, firingRateMap, add_assoc]
  -- the input enters through `B` and the `1`-Lipschitz activations
  have hin (z : ι → ℝ) : ‖f (u t) (WithVectorNorm.of N z) - f (v t) (WithVectorNorm.of N z)‖ ≤
      K * NU (u t - v t) := by
    rw [WithVectorNorm.norm_def, WithVectorNorm.vec_sub, hf, hf,
      show ∀ p q r : ι → ℝ, (-p + q) - (-p + r) = q - r from fun p q r => by abel]
    refine (norm_elementwiseMap_sub_le_of_isMonotone (isMonotone_weightedLinfty hη)
      (fun i => by simpa using (hφ i).lipschitzWith) _ _).trans (le_of_eq_of_le ?_
        (VectorNorm.le_opNormFromTo NU N B (u t - v t)))
    congr 1
    rw [mulVec_sub]
    abel
  have hf' (w : κ → ℝ) (z : ι → ℝ) : f w (WithVectorNorm.of N z) =
      WithVectorNorm.of N (-z + elementwiseMap φ (A *ᵥ z + B *ᵥ w + b)) := by
    simp [f, firingRateField, firingRateMap, add_assoc]
  set w : ℝ → WithVectorNorm N := fun r => WithVectorNorm.of N (xu r - xv r)
  have hw : HasDerivWithinAt w (f (u t) (WithVectorNorm.of N (xu t)) -
      f (v t) (WithVectorNorm.of N (xv t))) (Ioi t) t := by
    rw [hf', hf', ← WithVectorNorm.of_sub]
    exact (HasFDerivAt.comp_hasDerivAt t
      (WithVectorNorm.continuousLinearEquiv N : (ι → ℝ) →L[ℝ] WithVectorNorm N).hasFDerivAt
      (hxu.sub hxv)).hasDerivWithinAt
  have hosL : oneSidedLipschitz univ (f (u t)) ≤ ((-c : ℝ) : EReal) := by
    have := hcon (u t)
    rwa [VectorNorm.oneSidedLipschitz_univ] at this
  have hnw (r : ℝ) : ‖w r‖ = N (xu r - xv r) := rfl
  simp_rw [← hnw]
  rcases eq_or_ne (w t) 0 with h0 | h0
  · -- equal states: only the input difference drives the distance
    have hxx : WithVectorNorm.of N (xu t) = WithVectorNorm.of N (xv t) := by
      rw [← sub_eq_zero, ← WithVectorNorm.of_sub]; exact h0
    refine (diniDerivRight_le_norm_of_hasDerivWithinAt
      (hasDerivWithinAt_Ioi_iff_Ici.1 hw) fun s => ?_).trans ?_
    · exact norm_sub_norm_le _ _
    · rw [hxx, h0, norm_zero, mul_zero, zero_add]
      exact EReal.coe_le_coe_iff.2 (hin _)
  · refine RegularPairing.diniDerivRight_norm_le_of_pairing_le hw (norm_pos_iff.2 h0) ?_
    have hwt : w t = WithVectorNorm.of N (xu t) - WithVectorNorm.of N (xv t) :=
      WithVectorNorm.of_sub _ _
    rw [hwt]
    refine ((RegularPairing.ofNorm _).pairing_sub_le_of_oneSidedLipschitz_le (g := f (v t)) hosL
      (mem_univ _) (mem_univ _)).trans ?_
    rw [add_mul, pow_two, ← mul_assoc]
    gcongr
    exact hin _

open Filter Topology MeasureTheory in
/-- The bounded solutions of a contracting continuous-time reservoir have fading memory with weight
`‖B‖ e^{-cs}` for the input at time `t - s`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remark 10.19 (iv). -/
@[blueprint "ctds:rem:reservoir-design:continuous:memory"
  (title := "Fading memory of continuous-time reservoirs")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:rem:reservoir-design:continuous}, with a weighted
    $\ell_\infty$ norm and
    a rate $c$ of \cref{ctds:cor:neural-Metzler:reducible:firing-rate}, the bounded solutions $x_u$,
    $x_v$
    of two bounded continuous inputs satisfy
    $\|x_u(t) - x_v(t)\| \le \int_0^\infty \|B\| e^{-cs} \|u(t - s) - v(t - s)\| \, ds$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remark~10.19 (iv). -/)
  (proof := /-- The convolution bound of continuous-time input-to-state stability for contracting
    systems,
    started in the far past. -/)]
theorem norm_sub_le_integral_firingRate [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ}
    {B : Matrix ι κ ℝ} {b : ι → ℝ} {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, SlopeRestricted 0 1 (φ i))
    {η : ι → ℝ} (hη : ∀ i, 0 < η i) (NU : VectorNorm ℝ (κ → ℝ)) {c : ℝ} (hc : 0 < c)
    (hcon : ∀ v : κ → ℝ, (VectorNorm.weightedLinfty hη).oneSidedLipschitz univ
      (firingRateField 1 A φ (B *ᵥ v + b)) ≤ ((-c : ℝ) : EReal))
    {u v : ℝ → κ → ℝ} (hu : Continuous u) (hv : Continuous v) {xu xv : ℝ → ι → ℝ}
    (hxu : Bornology.IsBounded (range xu))
    (hxu' : ∀ t, HasDerivAt xu (-xu t + elementwiseMap φ (A *ᵥ xu t + B *ᵥ u t + b)) t)
    (hxv : Bornology.IsBounded (range xv))
    (hxv' : ∀ t, HasDerivAt xv (-xv t + elementwiseMap φ (A *ᵥ xv t + B *ᵥ v t + b)) t)
    (huv : Bornology.IsBounded (range fun t => NU (u t - v t))) (t : ℝ) :
    (VectorNorm.weightedLinfty hη) (xu t - xv t) ≤
      ∫ s in Ioi (0 : ℝ), VectorNorm.opNormFromTo NU (VectorNorm.weightedLinfty hη) B *
        Real.exp (-c * s) * NU (u (t - s) - v (t - s)) := by
  set N := VectorNorm.weightedLinfty hη
  set K := VectorNorm.opNormFromTo NU N B
  have hK : 0 ≤ K := VectorNorm.opNormFromTo_nonneg NU N B
  have hNU : Continuous fun w : κ → ℝ => NU w :=
    continuous_norm.comp (WithVectorNorm.continuousLinearEquiv NU).continuous
  have hN : Continuous fun w : ι → ℝ => N w :=
    continuous_norm.comp (WithVectorNorm.continuousLinearEquiv N).continuous
  have hg : Continuous fun τ => K * NU (u τ - v τ) :=
    continuous_const.mul (hNU.comp (hu.sub hv))
  have hX : Continuous fun r => N (xu r - xv r) :=
    hN.comp ((continuous_iff_continuousAt.2 fun r => (hxu' r).continuousAt).sub
      (continuous_iff_continuousAt.2 fun r => (hxv' r).continuousAt))
  -- a bound on the distance and on the input difference
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 (hxu.union hxv)
  set M := ‖(WithVectorNorm.continuousLinearEquiv N : (ι → ℝ) →L[ℝ] WithVectorNorm N)‖ * (R + R)
  have hM (r : ℝ) : N (xu r - xv r) ≤ M := by
    refine (VectorNorm.le_mul_norm (N := N) _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (norm_sub_le _ _).trans (add_le_add (hR _ (Or.inl (mem_range_self r)))
      (hR _ (Or.inr (mem_range_self r))))
  obtain ⟨U, hU⟩ := isBounded_iff_forall_norm_le.1 huv
  have hU' (r : ℝ) : NU (u r - v r) ≤ U := by
    simpa [Real.norm_of_nonneg (norm_nonneg (WithVectorNorm.of NU (u r - v r)))] using
      hU _ (mem_range_self r)
  -- the integrand: continuous, nonnegative, bounded by `K U e^{-cs}`
  set G : ℝ → ℝ := fun s => K * Real.exp (-c * s) * NU (u (t - s) - v (t - s))
  have hG0 (s : ℝ) : 0 ≤ G s :=
    mul_nonneg (mul_nonneg hK (Real.exp_pos _).le) (norm_nonneg (WithVectorNorm.of NU _))
  have hGc : Continuous G := (continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul continuous_id))).mul (hNU.comp ((hu.sub hv).comp
      (continuous_const.sub continuous_id)))
  have hGi : IntegrableOn G (Ioi 0) := by
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hc).const_mul (K * U))
      hGc.aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (hG0 s), show K * U * Real.exp (-c * s) =
      K * Real.exp (-c * s) * U by ring]
    exact mul_le_mul_of_nonneg_left (hU' _) (mul_nonneg hK (Real.exp_pos _).le)
  -- the convolution bound from every initial time `t₀ < t`
  have hbound (t₀ : ℝ) (ht₀ : t₀ < t) :
      N (xu t - xv t) ≤ Real.exp (-c * (t - t₀)) * M + ∫ s in Ioi (0 : ℝ), G s := by
    have h := gronwall_bellman_comparison (a := fun _ => -c)
      (b := fun τ => K * NU (u τ - v τ)) (x := fun r => N (xu r - xv r)) (T := t + 1)
      continuousOn_const hg.continuousOn hX.continuousOn
      (fun τ _ => diniDerivRight_norm_sub_firingRate_le hφ hη NU hcon (hxu' τ) (hxv' τ)) t
      ⟨ht₀.le, lt_add_one t⟩
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h
    refine h.trans (add_le_add ?_ ?_)
    · rw [mul_comm (t - t₀)]
      exact mul_le_mul_of_nonneg_left (hM t₀) (Real.exp_pos _).le
    · have hsub : (∫ τ in t₀..t, Real.exp ((t - τ) * -c) * (K * NU (u τ - v τ))) =
          ∫ s in (0 : ℝ)..t - t₀, G s := by
        have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := t - t₀)
          (fun τ => Real.exp ((t - τ) * -c) * (K * NU (u τ - v τ))) t
        simp only [sub_sub_cancel, sub_zero] at e
        rw [← e]
        exact intervalIntegral.integral_congr fun s _ => by
          simp only [G]; rw [mul_comm (-c) s]; ring
      rw [hsub, intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_mono_set hGi (Filter.Eventually.of_forall hG0)
        (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
  -- let `t₀ → -∞`
  have hlim : Tendsto (fun t₀ => Real.exp (-c * (t - t₀)) * M + ∫ s in Ioi (0 : ℝ), G s) atBot
      (𝓝 (0 * M + ∫ s in Ioi (0 : ℝ), G s)) := by
    refine ((Real.tendsto_exp_atBot.comp ?_).mul_const M).add_const _
    have : Tendsto (fun t₀ : ℝ => c * t₀ + -c * t) atBot atBot :=
      tendsto_atBot_add_const_right _ _ (tendsto_id.const_mul_atBot hc)
    exact this.congr fun t₀ => by ring
  rw [zero_mul, zero_add] at hlim
  exact ge_of_tendsto hlim ((eventually_lt_atBot t).mono fun t₀ ht₀ => hbound t₀ ht₀)

/-! ### Direct parametrization -/

/-- The direct parametrization `𝖠` is smooth.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.20. -/
@[blueprint "ctds:thm:neural-direct-parametrization:smooth"
  (title := "The direct parametrization is smooth")
  (statement := /-- The map $\mathsf{A}$ of \cref{ctds:thm:neural-direct-parametrization:map} is
    smooth.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.20. -/)
  (proof := /-- $I_n + Z^\top Z \succeq I_n$, and the inverse square root is smooth on positive
    definite
    matrices. -/)]
theorem contDiff_directParametrization (ρ : ℝ) :
    ContDiff ℝ ⊤ (fun p : (ι → ℝ) × (ι → ι → ℝ) =>
      fun i j => directParametrization ρ p.1 (Matrix.of p.2) i j) := by
  sorry

omit [DecidableEq ι] in
/-- `‖Z w‖₂² ≤ (∑ᵢⱼ Zᵢⱼ²) ‖w‖₂²`. -/
@[blueprint "lem:neural-dotProduct-mulVec-self-le-sum-sq"
  (title := "Frobenius bound on a matrix-vector product")
  (latexEnv := "lemma")
  (statement := /-- For $Z \in \mathbb{R}^{n \times n}$ and $w \in \mathbb{R}^n$,
    $\|Z w\|_2^2 \le \bigl(\sum_{i,j} Z_{ij}^2\bigr) \|w\|_2^2$. -/)
  (proof := /-- The Cauchy--Schwarz inequality on each row,
    $(\sum_j Z_{ij} w_j)^2 \le (\sum_j Z_{ij}^2) \|w\|_2^2$, summed over $i$. -/)]
theorem dotProduct_mulVec_self_le_sum_sq (Z : Matrix ι ι ℝ) (w : ι → ℝ) :
    (Z *ᵥ w) ⬝ᵥ (Z *ᵥ w) ≤ (∑ i, ∑ j, Z i j ^ 2) * (w ⬝ᵥ w) := by
  simp only [dotProduct, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => Z i j) w
  calc (Z *ᵥ w) i * (Z *ᵥ w) i = (∑ j, Z i j * w j) ^ 2 := by
        simp [mulVec, dotProduct, pow_two]
    _ ≤ _ := h.trans_eq (by simp [pow_two, Finset.sum_mul])

/-- `[exp(g/2)] [exp(-g/2)] = I`. -/
@[blueprint "lem:neural-diagonal-exp-half-mul-neg"
  (title := "A diagonal exponential times its inverse")
  (latexEnv := "lemma")
  (statement := /-- For $g \in \mathbb{R}^n$, $[\exp(g/2)]\,[\exp(-g/2)] = I_n$. -/)
  (proof := /-- Entrywise, $e^{g_i/2} e^{-g_i/2} = 1$. -/)]
theorem diagonal_exp_half_mul_neg (g : ι → ℝ) :
    diagonal (fun i => Real.exp (g i / 2)) * diagonal (fun i => Real.exp (-g i / 2)) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i; rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]

/-- `[exp(-g/2)] [exp(g/2)] = I`. -/
@[blueprint "lem:neural-diagonal-exp-neg-mul-half"
  (title := "The inverse of a diagonal exponential times it")
  (latexEnv := "lemma")
  (statement := /-- For $g \in \mathbb{R}^n$, $[\exp(-g/2)]\,[\exp(g/2)] = I_n$. -/)
  (proof := /-- Entrywise, $e^{-g_i/2} e^{g_i/2} = 1$. -/)]
theorem diagonal_exp_neg_mul_half (g : ι → ℝ) :
    diagonal (fun i => Real.exp (-g i / 2)) * diagonal (fun i => Real.exp (g i / 2)) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i; rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]

/-- `[exp(g)] = [exp(g/2)] [exp(g/2)]`. -/
@[blueprint "lem:neural-diagonal-exp-eq-mul"
  (title := "A diagonal exponential is the square of its half")
  (latexEnv := "lemma")
  (statement := /-- For $g \in \mathbb{R}^n$, $[\exp(g)] = [\exp(g/2)]\,[\exp(g/2)]$. -/)
  (proof := /-- Entrywise, $e^{g_i} = e^{g_i/2} e^{g_i/2}$. -/)]
theorem diagonal_exp_eq_mul (g : ι → ℝ) : (diagonal fun i => Real.exp (g i)) =
    diagonal (fun i => Real.exp (g i / 2)) * diagonal (fun i => Real.exp (g i / 2)) := by
  rw [diagonal_mul_diagonal]
  congr 1; funext i; rw [← Real.exp_add]; ring_nf

open scoped MatrixOrder in
/-- With `K = ∑ᵢⱼ Zᵢⱼ²` and `P = [exp(g)]`, `(𝖠x)ᵀ P (𝖠x) ≤ ρ² K / (1 + K) xᵀ P x`. -/
@[blueprint "lem:neural-dotProduct-directParametrization-le"
  (title := "Quadratic bound for the direct parametrization")
  (latexEnv := "lemma")
  (statement := /-- Let $A = \rho [\exp(-g/2)]\, Z (I_n + Z^\top Z)^{-1/2} [\exp(g/2)]$
    (\cref{ctds:thm:neural-direct-parametrization:map}), $P = [\exp(g)]$ and
    $K = \sum_{i,j} Z_{ij}^2$.  Then
    for all $x$, $(A x)^\top P (A x) \le \rho^2 \frac{K}{1 + K}\, x^\top P x$. -/)
  (proof := /-- With $R = (I_n + Z^\top Z)^{1/2}$, $y = [\exp(g/2)] x$ and $w = R^{-1} y$, one has
    $(A x)^\top P (A x) = \rho^2 \|Z w\|_2^2$, $x^\top P x = \|y\|_2^2$ and
    $\|y\|_2^2 = w^\top R^2 w = \|w\|_2^2 + \|Z w\|_2^2$.  Since $\|Z w\|_2^2 \le K \|w\|_2^2$
    (\cref{lem:neural-dotProduct-mulVec-self-le-sum-sq}), $\|w\|_2^2 \ge \|y\|_2^2 / (1 + K)$,
    so $\|Z w\|_2^2 \le \frac{K}{1+K} \|y\|_2^2$. -/)]
theorem dotProduct_directParametrization_le (ρ : ℝ) (g : ι → ℝ) (Z : Matrix ι ι ℝ)
    (x : ι → ℝ) :
    (directParametrization ρ g Z *ᵥ x) ⬝ᵥ
        ((diagonal fun i => Real.exp (g i)) *ᵥ (directParametrization ρ g Z *ᵥ x)) ≤
      ρ ^ 2 * ((∑ i, ∑ j, Z i j ^ 2) / (1 + ∑ i, ∑ j, Z i j ^ 2)) *
        (x ⬝ᵥ ((diagonal fun i => Real.exp (g i)) *ᵥ x)) := by
  set S : Matrix ι ι ℝ := 1 + Zᵀ * Z with hSdef
  have hZ : (Zᵀ * Z).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self Z
  have hS : S.PosDef := PosDef.one.add_posSemidef hZ
  set R := CFC.sqrt S with hRdef
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hRT : Rᵀ = R := by
    have := (CFC.sqrt_nonneg S).isSelfAdjoint
    simpa [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  have hdet : IsUnit R.det :=
    (isUnit_iff_isUnit_det _).1 ((CFC.isUnit_sqrt_iff S hS.posSemidef.nonneg).2 hS.isUnit)
  have hRi : R * R⁻¹ = 1 := mul_nonsing_inv R hdet
  set K := ∑ i, ∑ j, Z i j ^ 2 with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  set D : Matrix ι ι ℝ := diagonal fun i => Real.exp (g i / 2) with hD
  have hDD := diagonal_exp_half_mul_neg g
  have hDT : Dᵀ = D := by rw [hD, diagonal_transpose]
  have hq : ∀ v, v ⬝ᵥ ((diagonal fun i => Real.exp (g i)) *ᵥ v) = (D *ᵥ v) ⬝ᵥ (D *ᵥ v) := by
    intro v
    rw [diagonal_exp_eq_mul, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hDT,
      dotProduct_comm]
  rw [hq, hq]
  set y := D *ᵥ x
  set w := R⁻¹ *ᵥ y
  have hDM : D *ᵥ (directParametrization ρ g Z *ᵥ x) = ρ • (Z *ᵥ w) := by
    simp only [directParametrization, smul_mulVec, mulVec_smul, mulVec_mulVec, w, y]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← hD, ← Matrix.mul_assoc D, hDD, Matrix.one_mul]
  have hy : y = R *ᵥ w := by rw [mulVec_mulVec, hRi, one_mulVec]
  have hyy : y ⬝ᵥ y = w ⬝ᵥ w + (Z *ᵥ w) ⬝ᵥ (Z *ᵥ w) := by
    rw [hy, dotProduct_mulVec, ← mulVec_transpose, hRT, mulVec_mulVec, hRR, hSdef, add_mulVec,
      one_mulVec, add_dotProduct, ← mulVec_mulVec]
    congr 1
    rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose]
  have hZw := dotProduct_mulVec_self_le_sum_sq Z w
  have hww : 0 ≤ w ⬝ᵥ w := by
    simpa [dotProduct, ← pow_two] using Finset.sum_nonneg fun i _ => sq_nonneg (w i)
  rw [hDM, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_two,
    mul_assoc]
  gcongr
  rw [hyy, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  nlinarith

open scoped MatrixOrder in
/-- **Contractivity**: `‖𝖠(g, Z)‖_{2,[exp(g/2)]} < ρ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.20 (i). -/
@[blueprint "ctds:thm:neural-direct-parametrization:contractivity"
  (title := "The direct parametrization is contracting")
  (statement := /-- For all $g$ and $Z$, $\|\mathsf{A}(g, Z)\|_{2,[\exp(g/2)]} < \rho$, in the
    weighted Euclidean norm
    $\sqrt{x^\top [\exp(g)] x}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.20 (i). -/)
  (proof := /-- $\|Z (I_n + Z^\top Z)^{-1/2}\|_2 < 1$, and the diagonal similarity transports the
    norm. -/)]
theorem opNorm_directParametrization_lt {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) {g : ι → ℝ}
    (hg : (diagonal fun i => Real.exp (g i)).PosDef)
    (Z : Matrix ι ι ℝ) :
    (VectorNorm.weightedEuclidean hg).opNorm (directParametrization ρ g Z) < ρ := by
  set K := ∑ i, ∑ j, Z i j ^ 2 with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hb : 0 ≤ ρ * √(K / (1 + K)) := mul_nonneg hρ.1.le (Real.sqrt_nonneg _)
  refine lt_of_le_of_lt (VectorNorm.opNorm_le_bound _ _ hb fun x => ?_) ?_
  · refine VectorNorm.weightedEuclidean_le_of_sq_le hg hb ?_
    refine (dotProduct_directParametrization_le ρ g Z x).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (div_nonneg hK0 (by linarith))]
  · have h1 : √(K / (1 + K)) < 1 := by
      rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (by linarith)]
      linarith
    nlinarith [hρ.1]

/-- The echo state network with `A = 𝖠(g, Z)` and `1`-Lipschitz activations has the echo state
property, with the fading-memory weights of the contracting echo state networks.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.20 (i). -/
@[blueprint "ctds:thm:neural-direct-parametrization:echo"
  (title := "Echo state networks with the direct parametrization")
  (statement := /-- For all $g$, $Z$, leak rates $h \in (0, 1]$, input matrices and biases, the echo
    state network with
    $A = \mathsf{A}(g, Z)$ and $1$-Lipschitz activation functions has the echo state property, with
    the
    fading-memory weights of \cref{ctds:cor:firing-rate-reservoirs:memory} in
    $\|\cdot\|_{2,[\exp(g/2)]}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.20 (i). -/)
  (proof := /-- \cref{ctds:thm:neural-direct-parametrization:contractivity}; a diagonally weighted
    Euclidean
    norm is monotonic; \cref{ctds:cor:firing-rate-reservoirs:memory}. -/)]
theorem hasFadingMemory_directParametrization [Fintype κ] [DecidableEq κ] {ρ : ℝ}
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) {g : ι → ℝ} (hg : (diagonal fun i => Real.exp (g i)).PosDef)
      (Z : Matrix ι ι ℝ) (NU : VectorNorm ℝ (κ → ℝ)) {h : ℝ}
    (hh : h ∈ Ioc (0 : ℝ) 1) (B : Matrix ι κ ℝ) (b : ι → ℝ) {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, LipschitzWith 1 (φ i)) :
    HasFadingMemory
      (echoStateReservoir (VectorNorm.weightedEuclidean hg) NU h (directParametrization ρ g Z) B b
        φ)
      univ (fun j => h * VectorNorm.opNormFromTo NU (VectorNorm.weightedEuclidean hg) B *
        (1 - h * (1 - ρ)) ^ (j - 1)) := by
  exact hasFadingMemory_echoStateReservoir (VectorNorm.isMonotone_weightedEuclidean_diagonal hg) NU
    (opNorm_directParametrization_lt hρ hg Z).le hρ.2 hh B b hφ

open scoped MatrixOrder in
/-- **Surjectivity**: `Aᵀ[exp(g)]A ≺ ρ²[exp(g)]` if and only if `A = 𝖠(g, Z)` for some `Z`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 10.20 (ii). -/
@[blueprint "ctds:thm:neural-direct-parametrization:surjectivity"
  (title := "The direct parametrization is surjective")
  (statement := /-- For all $g$, $A^\top [\exp(g)] A \prec \rho^2 [\exp(g)]$ if and only if $A =
    \mathsf{A}(g, Z)$ for
    some $Z$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~10.20 (ii). -/)
  (proof := /-- With $W = \rho^{-1} [\exp(g/2)] A [\exp(-g/2)]$, $\|W\|_2 < 1$; take
    $Z = W (I_n - W^\top W)^{-1/2}$. -/)]
theorem posDef_iff_exists_directParametrization {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (g : ι → ℝ) (A : Matrix ι ι ℝ) :
    (-(Aᵀ * diagonal (fun i => Real.exp (g i)) * A -
        (ρ ^ 2) • diagonal (fun i => Real.exp (g i)))).PosDef ↔
      ∃ Z, A = directParametrization ρ g Z := by
  set P : Matrix ι ι ℝ := diagonal fun i => Real.exp (g i) with hPdef
  set D : Matrix ι ι ℝ := diagonal fun i => Real.exp (g i / 2) with hD
  set D' : Matrix ι ι ℝ := diagonal fun i => Real.exp (-g i / 2) with hD'
  have hDD : D * D' = 1 := diagonal_exp_half_mul_neg g
  have hDD' : D' * D = 1 := diagonal_exp_neg_mul_half g
  have hDT : Dᵀ = D := by rw [hD, diagonal_transpose]
  have hDT' : D'ᵀ = D' := by rw [hD', diagonal_transpose]
  have hP : P = D * D := diagonal_exp_eq_mul g
  have hρ0 : ρ ≠ 0 := hρ.1.ne'
  constructor
  · intro hA
    set W : Matrix ι ι ℝ := ρ⁻¹ • (D * A * D') with hW
    have hQ : (1 - Wᵀ * W).PosDef := by
      have h1 : (D'ᴴ * -(Aᵀ * P * A - ρ ^ 2 • P) * D').PosDef :=
        hA.conjTranspose_mul_mul_same fun a b hab => by
          have := congrArg (D *ᵥ ·) hab
          simpa [mulVec_mulVec, hDD] using this
      have h2 := h1.smul (inv_pos.2 (pow_pos hρ.1 2))
      convert h2 using 1
      rw [conjTranspose_eq_transpose_of_trivial, hDT', hW, transpose_smul, smul_mul_smul,
        neg_sub, Matrix.mul_sub, Matrix.sub_mul, smul_sub, hP]
      simp only [transpose_mul, hDT, hDT', Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul]
      rw [← Matrix.mul_assoc D' D, hDD', Matrix.one_mul, hDD, smul_smul, inv_mul_cancel₀
        (pow_ne_zero 2 hρ0), one_smul, ← pow_two, inv_pow]
    set T := CFC.sqrt (1 - Wᵀ * W) with hTdef
    have hT0 : 0 ≤ T := CFC.sqrt_nonneg _
    have hTT : T * T = 1 - Wᵀ * W := CFC.sqrt_mul_sqrt_self _ hQ.posSemidef.nonneg
    have hTT' : Tᵀ = T := by
      have := hT0.isSelfAdjoint
      simpa [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
        using this
    have hdet : IsUnit T.det :=
      (isUnit_iff_isUnit_det _).1 ((CFC.isUnit_sqrt_iff _ hQ.posSemidef.nonneg).2 hQ.isUnit)
    have hTi : T * T⁻¹ = 1 := mul_nonsing_inv T hdet
    have hiT : T⁻¹ * T = 1 := nonsing_inv_mul T hdet
    have hTiT : T⁻¹ᵀ = T⁻¹ := by rw [transpose_nonsing_inv, hTT']
    have hTi0 : 0 ≤ T⁻¹ := (nonneg_iff_posSemidef.1 hT0).inv.nonneg
    refine ⟨W * T⁻¹, ?_⟩
    have hS : 1 + (W * T⁻¹)ᵀ * (W * T⁻¹) = T⁻¹ * T⁻¹ := by
      have hWW : Wᵀ * W = 1 - T * T := by rw [hTT]; abel
      rw [transpose_mul, hTiT, Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ, hWW, Matrix.sub_mul,
        Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc T, hTi, Matrix.mul_one, hiT]
      abel
    rw [directParametrization, hS, CFC.sqrt_mul_self _ hTi0, nonsing_inv_nonsing_inv T hdet,
      ← hD, ← hD', hW]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hρ0, one_smul,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T⁻¹ T, hiT, Matrix.one_mul, hDD', Matrix.mul_one, ← Matrix.mul_assoc,
      hDD', Matrix.one_mul]
  · rintro ⟨Z, rfl⟩
    set A := directParametrization ρ g Z with hAdef
    set K := ∑ i, ∑ j, Z i j ^ 2 with hK
    have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hPh : P.IsHermitian := isHermitian_diagonal _
    refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx => ?_⟩
    · refine IsHermitian.neg (IsHermitian.sub ?_ (hPh.smul (IsSelfAdjoint.all _)))
      simpa [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_mul A hPh
    · have hxP : 0 < x ⬝ᵥ (P *ᵥ x) := by
        have := (posDef_diagonal_iff.2 fun i => Real.exp_pos (g i)).dotProduct_mulVec_pos hx
        simpa using this
      have hle := dotProduct_directParametrization_le ρ g Z x
      have hc : K / (1 + K) < 1 := by rw [div_lt_one (by linarith)]; linarith
      have hρ2 : 0 < ρ ^ 2 := pow_pos hρ.1 2
      rw [star_trivial, neg_sub, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
        smul_eq_mul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Aᵀ, vecMul_transpose,
        sub_pos]
      calc _ ≤ ρ ^ 2 * (K / (1 + K)) * (x ⬝ᵥ (P *ᵥ x)) := hle
        _ < ρ ^ 2 * (x ⬝ᵥ (P *ᵥ x)) := by
          rw [mul_assoc]
          exact mul_lt_mul_of_pos_left (mul_lt_of_lt_one_left hxP hc) hρ2

/-! ### The spectral radius does not certify the echo state property -/

/-- The complex eigenvalues of a real `2 × 2` matrix are the roots of `s² - tr(A) s + det(A)`. -/
@[blueprint "lem:neural-mem-spectrum-complexify-fin-two-iff"
  (title := "Spectrum of a $2 \\times 2$ matrix")
  (latexEnv := "lemma")
  (statement := /-- For $A \in \mathbb{R}^{2 \times 2}$ and $\mu \in \mathbb{C}$, $\mu$ is an
    eigenvalue of $A$ if and only if $\mu^2 - \operatorname{tr}(A) \mu + \det(A) = 0$. -/)
  (proof := /-- \cref{lem:mem-spectrum-iff-exists-eigenpair} and
    \cref{lem:exists-eigenpair-fin-two-iff}. -/)]
theorem mem_spectrum_complexify_fin_two_iff (A : Matrix (Fin 2) (Fin 2) ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ A.complexify ↔ μ ^ 2 - A.trace * μ + A.det = 0 := by
  rw [mem_spectrum_iff_exists_eigenpair]
  exact exists_eigenpair_fin_two_iff A μ

/-- `ρ(A) = 9/10` for `A = (9/10)[2, 3; -3, -4]`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.18 (i). -/
@[blueprint "ctds:ex:reservoir-spectral-radius:spectrum:radius"
  (title := "Spectral radius of the example")
  (latexEnv := "lemma")
  (statement := /-- For $A = \frac{9}{10} \left[\begin{smallmatrix} 2 & 3 \\ -3 & -4
    \end{smallmatrix}\right]$,
    $\rho(A) = 9/10$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.18 (i). -/)
  (proof := /-- The characteristic polynomial of $\left[\begin{smallmatrix} 2 & 3 \\ -3 & -4
    \end{smallmatrix}\right]$ is $(s + 1)^2$. -/)]
theorem realSpectralRadius_example : ((9 / 10 : ℝ) • !![(2 : ℝ), 3; -3, -4]).realSpectralRadius = 9
    / 10 := by
  have hs : spectrum ℂ ((9 / 10 : ℝ) • !![(2 : ℝ), 3; -3, -4]).complexify = {(-9 / 10 : ℂ)} := by
    ext μ
    have htr : ((9 / 10 : ℝ) • !![(2 : ℝ), 3; -3, -4]).trace = -9 / 5 := by
      simp [Matrix.trace_fin_two]
      norm_num
    have hdet : ((9 / 10 : ℝ) • !![(2 : ℝ), 3; -3, -4]).det = 81 / 100 := by
      simp [Matrix.det_fin_two]
      norm_num
    rw [mem_spectrum_complexify_fin_two_iff, Set.mem_singleton_iff, htr, hdet]
    push_cast
    constructor
    · intro h
      have h2 : (μ + 9 / 10) ^ 2 = 0 := by linear_combination h
      linear_combination pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
    · rintro rfl
      ring
  rw [realSpectralRadius, hs, Set.image_singleton, csSup_singleton]
  simp only [norm_div, norm_neg]
  norm_num

/-- Some norm on `ℝ²` gives `‖A‖ < 1`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.18 (i). -/
@[blueprint "ctds:ex:reservoir-spectral-radius:spectrum:norm"
  (title := "A norm with small induced norm")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:ex:reservoir-spectral-radius:spectrum:radius},
    $\|A\| < 1$ in some norm
    on $\mathbb{R}^2$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.18 (i). -/)
  (proof := /-- Spectral radius below $1$ (\cref{ctds:fact:optimal-norms-Jordan:epsilon-optimal}).
    -/)]
theorem exists_opNorm_example_lt : ∃ N : VectorNorm ℝ (Fin 2 → ℝ), N.opNorm
    ((9 / 10 : ℝ) • !![(2 : ℝ), 3; -3, -4]) < 1 := by
  set W : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 60, 60] with hW
  set W' : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 60; -1, 0] with hW'
  have h1 : W' * W = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hW, hW', Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : W * W' = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hW, hW', Matrix.mul_apply, Fin.sum_univ_two]
  let hinv : Invertible W := ⟨W', h1, h2⟩
  refine ⟨VectorNorm.induced (W.toLinearEquiv' hinv), lt_of_le_of_lt
    (VectorNorm.opNorm_le_bound _ _ (b := 189 / 200) (by norm_num) fun x => ?_) (by norm_num)⟩
  change ‖W *ᵥ (((9 / 10 : ℝ) • !![(2 : ℝ), 3; -3, -4]) *ᵥ x)‖ ≤ 189 / 200 * ‖W *ᵥ x‖
  have e0 : (W *ᵥ x) 0 = -x 1 := by simp [hW, mulVec, dotProduct, Fin.sum_univ_two]
  have e1 : (W *ᵥ x) 1 = 60 * x 0 + 60 * x 1 := by
    simp [hW, mulVec, dotProduct, Fin.sum_univ_two]
  have hy0 := norm_le_pi_norm (W *ᵥ x) 0
  have hy1 := norm_le_pi_norm (W *ᵥ x) 1
  rw [e0, Real.norm_eq_abs, abs_neg] at hy0
  rw [e1, Real.norm_eq_abs] at hy1
  set M := ‖W *ᵥ x‖
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs, abs_le]
  have a0 := abs_le.1 hy0
  have a1 := abs_le.1 hy1
  fin_cases i <;> simp [hW, mulVec, dotProduct, Fin.sum_univ_two] <;> constructor <;> linarith

/-- `ρ(|A|) > 1`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.18 (i). -/
@[blueprint "ctds:ex:reservoir-spectral-radius:spectrum:abs"
  (title := "The absolute value has large spectral radius")
  (latexEnv := "lemma")
  (statement := /-- In the same setting, $\rho(|A|) > 1$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.18 (i). -/)
  (proof := /-- $|A| \mathbb{1}_2 \ge \frac{9}{2} \mathbb{1}_2$ entrywise. -/)]
theorem one_lt_realSpectralRadius_abs_example :
    1 < (((9 / 10 : ℝ) • !![(2 : ℝ), 3; -3, -4]).map fun a => |a|).realSpectralRadius := by
  set s : ℝ := √(81 / 10) with hs
  have hs2 : s ^ 2 = 81 / 10 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hmem : (((27 / 10 : ℝ) + s : ℝ) : ℂ) ∈
      spectrum ℂ (((9 / 10 : ℝ) • !![(2 : ℝ), 3; -3, -4]).map fun a => |a|).complexify := by
    have htr : (((9 / 10 : ℝ) • !![(2 : ℝ), 3; -3, -4]).map fun a => |a|).trace = 27 / 5 := by
      simp [Matrix.trace_fin_two]
      norm_num
    have hdet : (((9 / 10 : ℝ) • !![(2 : ℝ), 3; -3, -4]).map fun a => |a|).det = -81 / 100 := by
      simp [Matrix.det_fin_two]
      norm_num
    rw [mem_spectrum_complexify_fin_two_iff, htr, hdet]
    have hc : ((s : ℂ)) ^ 2 = 81 / 10 := by rw [← Complex.ofReal_pow, hs2]; push_cast; ring
    push_cast
    linear_combination hc
  have h := norm_le_realSpectralRadius _ hmem
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
  linarith

/-- `A` is not Schur diagonally stable.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.18 (i). -/
@[blueprint "ctds:ex:reservoir-spectral-radius:spectrum:schur"
  (title := "The example is not Schur diagonally stable")
  (latexEnv := "lemma")
  (statement := /-- In the same setting, $A$ is not Schur diagonally stable
    (\cref{ctds:sec:stability-notions:schur-diagonally-stable}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.18 (i). -/)
  (proof := /-- Diagonal stability would give $\|[d] A\| < 1$ in a diagonally weighted Euclidean
    norm, contradicting
    \cref{ctds:ex:reservoir-spectral-radius:vertex}. -/)]
theorem not_isSchurDiagonallyStable_example : ¬
    ((9 / 10 : ℝ) • !![(2 : ℝ), 3; -3, -4]).IsSchurDiagonallyStable := by
  rintro ⟨p, hp, hP⟩
  have h := hP.diag_pos (i := 0)
  simp [Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply] at h
  nlinarith [hp 0, hp 1]

/-- For `D = diag(1, 0)`, `ρ(DA) = 9/5`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.18 (ii). -/
@[blueprint "ctds:ex:reservoir-spectral-radius:vertex"
  (title := "A vertex with large spectral radius")
  (latexEnv := "lemma")
  (statement := /-- For $D = \operatorname{diag}(1, 0)$, $\rho(D A) = 9/5$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.18 (ii). -/)
  (proof := /-- $DA$ is upper triangular with diagonal $(9/5, 0)$. -/)]
theorem realSpectralRadius_vertex_example :
    (diagonal ![(1 : ℝ), 0] * ((9 / 10 : ℝ) • !![(2 : ℝ), 3; -3, -4])).realSpectralRadius = 9 / 5 :=
      by
  have hs : spectrum ℂ
      (diagonal ![(1 : ℝ), 0] * ((9 / 10 : ℝ) • !![(2 : ℝ), 3; -3, -4])).complexify =
      {0, (9 / 5 : ℂ)} := by
    ext μ
    have htr : (diagonal ![(1 : ℝ), 0] * ((9 / 10 : ℝ) • !![(2 : ℝ), 3; -3, -4])).trace =
        9 / 5 := by
      simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    have hdet : (diagonal ![(1 : ℝ), 0] * ((9 / 10 : ℝ) • !![(2 : ℝ), 3; -3, -4])).det = 0 := by
      simp [Matrix.det_fin_two]
    rw [mem_spectrum_complexify_fin_two_iff, htr, hdet, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    push_cast
    constructor
    · intro h
      have h2 : μ * (μ - 9 / 5) = 0 := by linear_combination h
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact Or.inl h3
      · exact Or.inr (sub_eq_zero.1 h3)
    · rintro (rfl | rfl) <;> ring
  rw [realSpectralRadius, hs, Set.image_pair, csSup_pair]
  norm_num

/-- In every norm, the worst-case Lipschitz constant over the `(0, 1)` slope-restricted activations
exceeds `1`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.18 (ii). -/
@[blueprint "ctds:ex:reservoir-spectral-radius:vertex:no-contraction"
  (title := "No contraction for the class")
  (latexEnv := "lemma")
  (statement := /-- In every norm, the worst-case Lipschitz constant of the update over the $(0, 1)$
    slope-restricted
    activation functions exceeds $1$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.18 (ii). -/)
  (proof := /-- \cref{ctds:cor:neural-vertices:firing-rate-dt} and $\|DA\| \ge \rho(DA) = 9/5$. -/)]
theorem one_lt_iSup_lipschitzConstant_example (N : VectorNorm ℝ (Fin 2 → ℝ))
    (u : Fin 2 → ℝ) :
    1 < ⨆ (φ : Fin 2 → ℝ → ℝ) (_ : ∀ i, SlopeRestricted 0 1 (φ i)),
      N.lipschitzConstant univ (firingRateMap ((9 / 10 : ℝ) • !![(2 : ℝ), 3; -3, -4]) φ u) := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := (9 / 10 : ℝ) • !![(2 : ℝ), 3; -3, -4] with hA
  set φ : Fin 2 → ℝ → ℝ := fun i t => if i = 0 then t else 0 with hφ
  have hφs : ∀ i, SlopeRestricted 0 1 (φ i) := fun i y₁ y₂ => by
    by_cases hi : i = 0
    · simp only [hφ, hi, ite_true]
      constructor <;> nlinarith [sq_nonneg (y₁ - y₂)]
    · simp only [hφ, hi, ite_false]
      constructor <;> nlinarith [sq_nonneg (y₁ - y₂)]
  refine lt_of_lt_of_le ?_ (le_iSup₂_of_le φ hφs le_rfl)
  by_contra hle
  have hle := not_lt.1 hle
  have h := (N.lipschitzConstant_le_iff (ℓ := 1)).1 (by simpa using hle) (Pi.single 0 1)
    (mem_univ _) 0 (mem_univ _)
  have hd : firingRateMap A φ u (Pi.single 0 1) - firingRateMap A φ u 0 =
      (9 / 5 : ℝ) • Pi.single 0 1 := by
    ext i
    fin_cases i <;> simp [firingRateMap, elementwiseMap, hφ, hA]
    norm_num
  rw [hd, map_smul_eq_mul, sub_zero, NNReal.coe_one, one_mul] at h
  have hpos : 0 < N (Pi.single 0 1 : Fin 2 → ℝ) :=
    lt_of_le_of_ne (apply_nonneg N _) (fun h0 => by
      have := eq_zero_of_map_eq_zero N h0.symm
      simpa using congrFun this 0)
  rw [Real.norm_eq_abs, abs_of_pos (by norm_num)] at h
  linarith

/-- With the unit saturation, `![1, 1]` is a fixed point.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.18 (iii). -/
@[blueprint "ctds:ex:reservoir-spectral-radius:fixed-points:plus"
  (title := "A fixed point of the saturated example, $(1, 1)$")
  (latexEnv := "lemma")
  (statement := /-- For the unit saturation (\cref{def:unitSaturation}), $h = 1$, zero input and
    bias $b = (-2.7, 8)$,
    the point $(1, 1)$ is a fixed point.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.18 (iii). -/)
  (proof := /-- Direct computation. -/)]
theorem fixedPoint_example_one_one : firingRateMap ((9 / 10 : ℝ) • !![(2 : ℝ), 3; -3, -4])
    (fun _ => unitSaturation) ![-2.7, 8] ![1, 1] = ![1, 1] := by
  ext i
  fin_cases i <;> simp [firingRateMap, elementwiseMap, unitSaturation,
    symmetricSaturation_eq_min_max] <;> norm_num

/-- With the unit saturation, `![-1, 1]` is a fixed point.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.18 (iii). -/
@[blueprint "ctds:ex:reservoir-spectral-radius:fixed-points:minus"
  (title := "A fixed point of the saturated example, $(-1, 1)$")
  (latexEnv := "lemma")
  (statement := /-- For the unit saturation (\cref{def:unitSaturation}), $h = 1$, zero input and
    bias $b = (-2.7, 8)$,
    the point $(-1, 1)$ is a fixed point.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.18 (iii). -/)
  (proof := /-- Direct computation. -/)]
theorem fixedPoint_example_neg_one_one : firingRateMap ((9 / 10 : ℝ) • !![(2 : ℝ), 3; -3, -4])
    (fun _ => unitSaturation) ![-2.7, 8] ![-1, 1] = ![-1, 1] := by
  ext i
  fin_cases i <;> simp [firingRateMap, elementwiseMap, unitSaturation,
    symmetricSaturation_eq_min_max] <;> norm_num

/-- With two fixed points, the network does not have the echo state property.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.18 (iii). -/
@[blueprint "ctds:ex:reservoir-spectral-radius:fixed-points"
  (title := "The saturated example has no echo state property")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:ex:reservoir-spectral-radius:fixed-points:plus},
    the network does not have
    the echo state property.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.18 (iii). -/)
  (proof := /-- The two constant solutions are distinct bounded solutions for the zero input. -/)]
theorem not_hasEchoStateProperty_example :
    ¬ HasEchoStateProperty
      (fun x (_ : Fin 1 → ℝ) => firingRateMap ((9 / 10 : ℝ) • !![(2 : ℝ), 3; -3, -4])
      (fun _ => unitSaturation) ![-2.7, 8] x) {0} := by
  intro h
  obtain ⟨xu, -, huniq⟩ := h (fun _ => 0) (fun _ => rfl)
    ((Set.finite_singleton (0 : Fin 1 → ℝ)).isBounded.subset (by rintro _ ⟨_, rfl⟩; rfl))
  have h1 := huniq (fun _ => ![1, 1]) (fun _ => fixedPoint_example_one_one.symm)
    ((Set.finite_singleton _).isBounded.subset (by rintro _ ⟨_, _, rfl⟩; rfl))
  have h2 := huniq (fun _ => ![-1, 1]) (fun _ => fixedPoint_example_neg_one_one.symm)
    ((Set.finite_singleton _).isBounded.subset (by rintro _ ⟨_, _, rfl⟩; rfl))
  have h3 := congrFun (congrFun (h1.trans h2.symm) 0) 0
  norm_num at h3

/-- A nonnegative `A` with `ρ(A) < 1` has `‖A‖ < 1` in some weighted `ℓ∞` norm.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.18 (iv). -/
@[blueprint "ctds:ex:reservoir-spectral-radius:nonnegative"
  (title := "Nonnegative synaptic matrices admit a weighted norm")
  (latexEnv := "lemma")
  (statement := /-- If $A$ is nonnegative with $\rho(A) < 1$, then $\|A\|_{\infty,[\eta]^{-1}} < 1$
    for some $\eta > 0$, so
    that \cref{ctds:cor:firing-rate-reservoirs:contracting} applies in a weighted $\ell_\infty$
    norm.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.18 (iv). -/)
  (proof := /-- \cref{ctds:rem:neural-discrete-monotonic:weights-linfty} with $|A| = A$. -/)]
theorem exists_opNorm_weightedLinfty_lt {A : Matrix ι ι ℝ} (hA : A.IsNonnegative)
    (hρ : A.realSpectralRadius < 1) :
    ∃ (η : ι → ℝ) (hη : ∀ i, 0 < η i), (VectorNorm.weightedLinfty hη).opNorm A < 1 := by
  obtain ⟨η, hη, hle⟩ := exists_opNorm_weightedLinfty_le A (half_pos (sub_pos.2 hρ))
  rw [show (A.map fun a => |a|) = A from Matrix.ext fun i j => abs_of_nonneg (hA i j)] at hle
  exact ⟨η, hη, hle.trans_lt (by linarith)⟩

/-! ### Deep reservoirs -/

/-- **Contractivity of deep reservoirs**: in the norm `‖x‖_ε = maxᵢ ε^{i-1} ‖x⁽ⁱ⁾‖₍ᵢ₎`, the update
is
Lipschitz in the state with constant `maxᵢ (γᵢ + εℓᵢ)`, `γᵢ = 1 - hᵢ(1 - ρᵢ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.19 (i). -/
@[blueprint "ctds:ex:deep-reservoirs:contraction"
  (title := "Lipschitz constant of a deep reservoir")
  (latexEnv := "lemma")
  (statement := /-- For a deep reservoir (\cref{ctds:ex:deep-reservoirs:map}) with $1$-Lipschitz
    activation functions,
    $\|A^{(i)}\|_{(i)} \le \rho_i < 1$ in monotonic norms, $\gamma_i = 1 - h_i(1 - \rho_i)$,
    $\ell_1 = 0$ and $\ell_i$ bounding the mixed induced norm of $h_i B^{(i)}$ for $i \ge 2$, the
    update
    is Lipschitz in the state with constant $\max_i(\gamma_i + \varepsilon \ell_i)$ with respect to
    $\|x\|_\varepsilon = \max_i \varepsilon^{i-1} \|x^{(i)}\|_{(i)}$, for every input.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.19 (i). -/)
  (proof := /-- Layer $i$ contracts with factor $\gamma_i$ in its own state
    (\cref{ctds:cor:firing-rate-reservoirs:contracting}) and is $\ell_i$-Lipschitz in the previous
    layer;
    the weights $\varepsilon^{i-1}$ absorb the lower triangular coupling. -/)]
theorem deepReservoirMap_lipschitz {L : ℕ} {d : ℕ → ℕ}
    {N : ∀ k : ℕ, VectorNorm ℝ (Fin (d k) → ℝ)}
    (hN : ∀ k, (N k).IsMonotone) {h ρ ℓ : Fin L → ℝ} (hh : ∀ i : Fin L, h i ∈ Ioc (0 : ℝ) 1)
    {A : ∀ i : Fin L, Matrix (Fin (d ((i : ℕ) + 1))) (Fin (d ((i : ℕ) + 1))) ℝ}
    (hA : ∀ i : Fin L, (N ((i : ℕ) + 1)).opNorm (A i) ≤ ρ i)
    {B : ∀ i : Fin L, Matrix (Fin (d ((i : ℕ) + 1))) (Fin (d i)) ℝ}
    (hℓ₀ : ∀ i : Fin L, 0 ≤ ℓ i)
    (hB : ∀ i : Fin L, 1 ≤ (i : ℕ) → ∀ v, N ((i : ℕ) + 1) (h i • (B i *ᵥ v)) ≤ ℓ i * N i v)
    (b : ∀ i : Fin L, Fin (d ((i : ℕ) + 1)) → ℝ) {φ : ∀ i : Fin L, Fin (d ((i : ℕ) + 1)) → ℝ → ℝ}
    (hφ : ∀ (i : Fin L) j, LipschitzWith 1 (φ i j)) {ε : ℝ} (hε : 0 < ε)
    (x y : ∀ i : Fin L, Fin (d ((i : ℕ) + 1)) → ℝ) (u : Fin (d 0) → ℝ) :
    ⨆ i : Fin L, ε ^ (i : ℕ) * N ((i : ℕ) + 1)
      (deepReservoirMap h A B b φ x u i - deepReservoirMap h A B b φ y u i) ≤
      (⨆ i : Fin L, (1 - h i * (1 - ρ i) + ε * ℓ i)) * ⨆ i : Fin L, ε ^ (i : ℕ) * N ((i : ℕ) + 1)
        (x i - y i) := by
  set D : Fin L → ℝ := fun i => ε ^ (i : ℕ) * N ((i : ℕ) + 1) (x i - y i) with hDdef
  set M := ⨆ i, D i with hMdef
  have hD0 : ∀ i, 0 ≤ D i := fun i => mul_nonneg (pow_nonneg hε.le _) (apply_nonneg _ _)
  have hM0 : 0 ≤ M := Real.iSup_nonneg hD0
  have hDM : ∀ i, D i ≤ M := fun i => le_ciSup (Finite.bddAbove_range D) i
  have hγ0 : ∀ i, 0 ≤ 1 - h i * (1 - ρ i) := fun i => by
    have := (VectorNorm.opNorm_nonneg _ _).trans (hA i)
    nlinarith [(hh i).1, (hh i).2]
  set c : Fin L → ℝ := fun i => 1 - h i * (1 - ρ i) + ε * ℓ i with hcdef
  have hc0 : ∀ i, 0 ≤ c i := fun i => add_nonneg (hγ0 i) (mul_nonneg hε.le (hℓ₀ i))
  have hcS : ∀ i, c i ≤ ⨆ i, c i := fun i => le_ciSup (Finite.bddAbove_range c) i
  have hin : ∀ i : Fin L, ε ^ (i : ℕ) *
      (h i * N ((i : ℕ) + 1) (B i *ᵥ (layerInput x u i - layerInput y u i))) ≤ ε * ℓ i * M := by
    rintro ⟨k, hk⟩
    cases k with
    | zero =>
      simp only [layerInput, sub_self, mulVec_zero, map_zero, mul_zero]
      exact mul_nonneg (mul_nonneg hε.le (hℓ₀ _)) hM0
    | succ k =>
      have hk' : k < L := Nat.lt_of_succ_lt hk
      have h1 := hB ⟨k + 1, hk⟩ (by simp) (x ⟨k, hk'⟩ - y ⟨k, hk'⟩)
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (hh _).1] at h1
      have h2 := hDM ⟨k, hk'⟩
      simp only [hDdef] at h2
      simp only [layerInput]
      calc ε ^ (k + 1) * (h ⟨k + 1, hk⟩ * N (k + 1 + 1)
            (B ⟨k + 1, hk⟩ *ᵥ (x ⟨k, hk'⟩ - y ⟨k, hk'⟩)))
          ≤ ε ^ (k + 1) * (ℓ ⟨k + 1, hk⟩ * N (k + 1) (x ⟨k, hk'⟩ - y ⟨k, hk'⟩)) := by
            gcongr
        _ = ε * ℓ ⟨k + 1, hk⟩ * (ε ^ k * N (k + 1) (x ⟨k, hk'⟩ - y ⟨k, hk'⟩)) := by
            ring
        _ ≤ ε * ℓ ⟨k + 1, hk⟩ * M := by
            gcongr
            exact mul_nonneg hε.le (hℓ₀ _)
  refine Real.iSup_le (fun i => ?_) (mul_nonneg (Real.iSup_nonneg hc0) hM0)
  have key := norm_echoStateMap_sub_le (hN _) (hA i) ⟨(hh i).1.le, (hh i).2⟩ (B i) (b i) (hφ i)
    (x i) (y i) (layerInput x u i) (layerInput y u i)
  change ε ^ (i : ℕ) * N ((i : ℕ) + 1) (echoStateMap (h i) (A i) (B i) (b i) (φ i) (x i)
    (layerInput x u i) - echoStateMap (h i) (A i) (B i) (b i) (φ i) (y i) (layerInput y u i)) ≤ _
  calc _ ≤ ε ^ (i : ℕ) * ((1 - h i * (1 - ρ i)) * N ((i : ℕ) + 1) (x i - y i) +
        h i * N ((i : ℕ) + 1) (B i *ᵥ (layerInput x u i - layerInput y u i))) := by
        gcongr
    _ = (1 - h i * (1 - ρ i)) * D i + ε ^ (i : ℕ) *
        (h i * N ((i : ℕ) + 1) (B i *ᵥ (layerInput x u i - layerInput y u i))) := by
        simp only [hDdef]; ring
    _ ≤ (1 - h i * (1 - ρ i)) * M + ε * ℓ i * M :=
        add_le_add (mul_le_mul_of_nonneg_left (hDM i) (hγ0 i)) (hin i)
    _ = c i * M := by simp only [hcdef]; ring
    _ ≤ (⨆ i, c i) * M := by gcongr; exact hcS i

/-- For every `c ∈ (maxᵢ γᵢ, 1)`, the deep reservoir is strongly contracting with factor `c` in
`‖·‖_ε` for `ε` small enough.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.19 (i). -/
@[blueprint "ctds:ex:deep-reservoirs:contraction:factor"
  (title := "Deep reservoirs are contracting")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:ex:deep-reservoirs:contraction}, for all input
    matrices and every
    $c \in (\max_i \gamma_i, 1)$, the deep reservoir is strongly contracting with factor $c$ with
    respect to
    $\|\cdot\|_\varepsilon$ for some $\varepsilon > 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.19 (i). -/)
  (proof := /-- Choose $\varepsilon$ with $\varepsilon \max_i \ell_i \le c - \max_i \gamma_i$. -/)]
theorem exists_eps_deepReservoirMap_lipschitz {L : ℕ} {d : ℕ → ℕ}
    {N : ∀ k : ℕ, VectorNorm ℝ (Fin (d k) → ℝ)}
    (hN : ∀ k, (N k).IsMonotone) {h ρ ℓ : Fin L → ℝ} (hh : ∀ i : Fin L, h i ∈ Ioc (0 : ℝ) 1)
    {A : ∀ i : Fin L, Matrix (Fin (d ((i : ℕ) + 1))) (Fin (d ((i : ℕ) + 1))) ℝ}
    (hA : ∀ i : Fin L, (N ((i : ℕ) + 1)).opNorm (A i) ≤ ρ i)
    {B : ∀ i : Fin L, Matrix (Fin (d ((i : ℕ) + 1))) (Fin (d i)) ℝ}
    (hℓ₀ : ∀ i : Fin L, 0 ≤ ℓ i)
    (hB : ∀ i : Fin L, 1 ≤ (i : ℕ) → ∀ v, N ((i : ℕ) + 1) (h i • (B i *ᵥ v)) ≤ ℓ i * N i v)
    (b : ∀ i : Fin L, Fin (d ((i : ℕ) + 1)) → ℝ) {φ : ∀ i : Fin L, Fin (d ((i : ℕ) + 1)) → ℝ → ℝ}
    (hφ : ∀ (i : Fin L) j, LipschitzWith 1 (φ i j)) {c : ℝ}
    (hc : (⨆ i : Fin L, (1 - h i * (1 - ρ i))) < c) (hc₁ : c < 1) :
    ∃ ε > 0, ∀ (x y : ∀ i : Fin L, Fin (d ((i : ℕ) + 1)) → ℝ) (u : Fin (d 0) → ℝ),
      ⨆ i : Fin L, ε ^ (i : ℕ) * N ((i : ℕ) + 1)
        (deepReservoirMap h A B b φ x u i - deepReservoirMap h A B b φ y u i) ≤
        c * ⨆ i : Fin L, ε ^ (i : ℕ) * N ((i : ℕ) + 1) (x i - y i) := by
  set γ : Fin L → ℝ := fun i => 1 - h i * (1 - ρ i) with hγdef
  have hγ0 : ∀ i, 0 ≤ γ i := fun i => by
    have := (VectorNorm.opNorm_nonneg _ _).trans (hA i)
    simp only [hγdef]
    nlinarith [(hh i).1, (hh i).2]
  have hΓ0 : 0 ≤ ⨆ i, γ i := Real.iSup_nonneg hγ0
  have hΛ0 : 0 ≤ ⨆ i, ℓ i := Real.iSup_nonneg hℓ₀
  have hε : 0 < (c - ⨆ i, γ i) / ((⨆ i, ℓ i) + 1) := div_pos (by linarith) (by linarith)
  refine ⟨_, hε, fun x y u => ?_⟩
  set ε := (c - ⨆ i, γ i) / ((⨆ i, ℓ i) + 1) with hεdef
  have hsup : (⨆ i, (1 - h i * (1 - ρ i) + ε * ℓ i)) ≤ c := by
    refine Real.iSup_le (fun i => ?_) (by linarith)
    have h1 : γ i ≤ ⨆ i, γ i := le_ciSup (Finite.bddAbove_range γ) i
    have h2 : ℓ i ≤ ⨆ i, ℓ i := le_ciSup (Finite.bddAbove_range ℓ) i
    have h3 : ε * ℓ i ≤ c - ⨆ i, γ i := by
      calc ε * ℓ i ≤ ε * ((⨆ i, ℓ i) + 1) := by gcongr; linarith
        _ = c - ⨆ i, γ i := by rw [hεdef]; field_simp
    simp only [hγdef] at h1
    linarith
  have hM0 : 0 ≤ ⨆ i : Fin L, ε ^ (i : ℕ) * N ((i : ℕ) + 1) (x i - y i) :=
    Real.iSup_nonneg fun i => mul_nonneg (pow_nonneg hε.le _) (apply_nonneg _ _)
  exact (deepReservoirMap_lipschitz hN hh hA hℓ₀ hB b hφ hε x y u).trans
    (mul_le_mul_of_nonneg_right hsup hM0)

/-- For finitely many norms `Nᵢ` on spaces `Xᵢ` and positive weights `wᵢ`,
`x ↦ maxᵢ wᵢ Nᵢ(xᵢ)` is a norm on the product. -/
@[blueprint "lem:neural-exists-vectorNorm-iSup"
  (title := "Weighted maximum of norms on a product")
  (latexEnv := "lemma")
  (statement := /-- For finitely many norms $N_i$ on vector spaces $X_i$
    (\cref{def:vectorNorm}) and weights $w_i > 0$, the map
    $x \mapsto \max_i w_i N_i(x_i)$ is a norm on $\prod_i X_i$. -/)
  (proof := /-- Each $x \mapsto w_i N_i(x_i)$ is a seminorm, and a maximum of finitely many
    seminorms is a seminorm; if the maximum vanishes, each $N_i(x_i)$ does, so $x = 0$. -/)]
theorem exists_vectorNorm_iSup {m : Type*} [Finite m] {X : m → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)] (N : ∀ i, VectorNorm ℝ (X i)) {w : m → ℝ}
    (hw : ∀ i, 0 < w i) :
    ∃ M : VectorNorm ℝ (∀ i, X i), ∀ x, M x = ⨆ i, w i * N i (x i) := by
  have hnn : ∀ x : ∀ i, X i, ∀ i, 0 ≤ w i * N i (x i) := fun x i =>
    mul_nonneg (hw i).le (apply_nonneg _ _)
  have hle : ∀ x : ∀ i, X i, ∀ i, w i * N i (x i) ≤ ⨆ i, w i * N i (x i) := fun x i =>
    le_ciSup (f := fun i => w i * N i (x i)) (Finite.bddAbove_range _) i
  refine ⟨{ toFun := fun x => ⨆ i, w i * N i (x i)
            map_zero' := by simp
            add_le' := fun x y => ?_
            neg' := fun x => by simp
            smul' := fun a x => ?_
            eq_zero_of_map_eq_zero' := fun x hx => ?_ }, fun x => rfl⟩
  · refine Real.iSup_le (fun i => ?_)
      (add_nonneg (Real.iSup_nonneg (hnn x)) (Real.iSup_nonneg (hnn y)))
    calc w i * N i ((x + y) i) ≤ w i * N i (x i) + w i * N i (y i) := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (map_add_le_add _ _ _) (hw i).le
      _ ≤ _ := add_le_add (hle x i) (hle y i)
  · simp only [Pi.smul_apply, map_smul_eq_mul, mul_left_comm (w _)]
    exact (Real.mul_iSup_of_nonneg (norm_nonneg a) _).symm
  · funext i
    have h1 : w i * N i (x i) ≤ 0 := (hle x i).trans hx.le
    have h2 : N i (x i) = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h1 (hw i)) (apply_nonneg _ _)
    exact eq_zero_of_map_eq_zero _ h2

/-- The echo state property transfers along a linear homeomorphism conjugating the updates. -/
@[blueprint "lem:neural-hasEchoStateProperty-of-continuousLinearEquiv"
  (title := "The echo state property under a change of norm")
  (latexEnv := "lemma")
  (statement := /-- Let $e : E \to F$ be a linear homeomorphism of normed spaces and
    $\mathsf{T}'(e(x), u) = e(\mathsf{T}(x, u))$ for all $x$, $u$.  If the reservoir iteration
    of $\mathsf{T}'$ has the echo state property (\cref{ctds:def:echo-state-property}), so does
    that of $\mathsf{T}$. -/)
  (proof := /-- $e$ and $e^{-1}$ map solutions to solutions and bounded sets to bounded sets. -/)]
theorem hasEchoStateProperty_of_continuousLinearEquiv {E F V : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [PseudoMetricSpace V]
    (e : E ≃L[ℝ] F) {T : E → V → E} {T' : F → V → F} (hT : ∀ x u, T' (e x) u = e (T x u))
    {𝒰 : Set V} (h : HasEchoStateProperty T' 𝒰) : HasEchoStateProperty T 𝒰 := by
  intro u hu hub
  obtain ⟨xu', ⟨hsol, hbd⟩, huniq⟩ := h u hu hub
  refine ⟨fun k => e.symm (xu' k), ⟨fun k => ?_, ?_⟩, fun x hx hxb => ?_⟩
  · simp only
    rw [hsol k, ← e.apply_symm_apply (xu' k), hT, e.symm_apply_apply, e.symm_apply_apply]
  · rw [show range (fun k => e.symm (xu' k)) = e.symm '' range xu' from (range_comp _ _)]
    exact (e.symm : F →L[ℝ] E).lipschitzWith.isBounded_image hbd
  · have hx' : IsReservoirSolution T' u fun k => e (x k) := fun k => by
      simp only
      rw [hx k, hT]
    have hb' : Bornology.IsBounded ((fun k => e (x k)) '' Iic 0) := by
      rw [show (fun k => e (x k)) '' Iic 0 = e '' (x '' Iic 0) from (image_image _ _ _).symm]
      exact (e : E →L[ℝ] F).lipschitzWith.isBounded_image hxb
    have := huniq _ hx' hb'
    funext k
    rw [← this]
    simp

/-- The deep reservoir has the echo state property.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.19 (i). -/
@[blueprint "ctds:ex:deep-reservoirs:contraction:echo"
  (title := "Deep reservoirs have the echo state property")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:ex:deep-reservoirs:contraction}, the deep reservoir
    has the echo state
    property.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.19 (i). -/)
  (proof := /-- \cref{ctds:ex:deep-reservoirs:contraction:factor} and
    \cref{ctds:thm:contracting-reservoirs:echo}, all norms on a finite-dimensional space being
    equivalent. -/)]
theorem hasEchoStateProperty_deepReservoirMap {L : ℕ} {d : ℕ → ℕ}
    {N : ∀ k : ℕ, VectorNorm ℝ (Fin (d k) → ℝ)}
    (hN : ∀ k, (N k).IsMonotone) {h ρ ℓ : Fin L → ℝ} (hh : ∀ i : Fin L, h i ∈ Ioc (0 : ℝ) 1)
    (hρ : ∀ i : Fin L, ρ i < 1)
    {A : ∀ i : Fin L, Matrix (Fin (d ((i : ℕ) + 1))) (Fin (d ((i : ℕ) + 1))) ℝ}
    (hA : ∀ i : Fin L, (N ((i : ℕ) + 1)).opNorm (A i) ≤ ρ i)
    {B : ∀ i : Fin L, Matrix (Fin (d ((i : ℕ) + 1))) (Fin (d i)) ℝ}
    (hℓ₀ : ∀ i : Fin L, 0 ≤ ℓ i)
    (hB : ∀ i : Fin L, 1 ≤ (i : ℕ) → ∀ v, N ((i : ℕ) + 1) (h i • (B i *ᵥ v)) ≤ ℓ i * N i v)
    (b : ∀ i : Fin L, Fin (d ((i : ℕ) + 1)) → ℝ) {φ : ∀ i : Fin L, Fin (d ((i : ℕ) + 1)) → ℝ → ℝ}
    (hφ : ∀ (i : Fin L) j, LipschitzWith 1 (φ i j)) :
    HasEchoStateProperty (deepReservoirMap h A B b φ) univ := by
  set γ : Fin L → ℝ := fun i => 1 - h i * (1 - ρ i) with hγdef
  have hγ0 : ∀ i, 0 ≤ γ i := fun i => by
    have := (VectorNorm.opNorm_nonneg _ _).trans (hA i)
    simp only [hγdef]
    nlinarith [(hh i).1, (hh i).2]
  have hΓ0 : 0 ≤ ⨆ i, γ i := Real.iSup_nonneg hγ0
  have hΓ1 : (⨆ i, γ i) < 1 := by
    rcases isEmpty_or_nonempty (Fin L) with hL | hL
    · rw [Real.iSup_of_isEmpty]
      exact one_pos
    · obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := γ)
      rw [← hi]
      exact leaky_factor_lt_one (hρ i) (hh i).1
  obtain ⟨ε, hε, hcon⟩ := exists_eps_deepReservoirMap_lipschitz hN hh hA hℓ₀ hB b hφ
    (c := ((⨆ i, γ i) + 1) / 2) (by linarith) (by linarith)
  obtain ⟨Nε, hNε⟩ := exists_vectorNorm_iSup (fun i : Fin L => N ((i : ℕ) + 1))
    (w := fun i => ε ^ (i : ℕ)) fun i => pow_pos hε _
  have : CompleteSpace (WithVectorNorm Nε) := FiniteDimensional.completeSpace ℝ _
  -- input Lipschitz constants of the layers
  let Bop : ∀ i : Fin L, (Fin (d i) → ℝ) →L[ℝ] WithVectorNorm (N ((i : ℕ) + 1)) := fun i =>
    LinearMap.toContinuousLinearMap
      ((WithVectorNorm.equiv (N ((i : ℕ) + 1))).toLinearMap ∘ₗ (B i).toLin')
  have hBop : ∀ (i : Fin L) w, N ((i : ℕ) + 1) (B i *ᵥ w) ≤ ‖Bop i‖ * ‖w‖ := fun i w =>
    (Bop i).le_opNorm w
  set ℓin := ⨆ i : Fin L, h i * ‖Bop i‖ with hℓin
  have hℓin0 : 0 ≤ ℓin := Real.iSup_nonneg fun i => mul_nonneg (hh i).1.le (norm_nonneg _)
  refine hasEchoStateProperty_of_continuousLinearEquiv (WithVectorNorm.continuousLinearEquiv Nε)
    (T' := fun x u => WithVectorNorm.of Nε (deepReservoirMap h A B b φ x.vec u))
    (fun _ _ => rfl) ?_
  refine hasEchoStateProperty_of_contracting (ρ := ((⨆ i, γ i) + 1) / 2) (ℓ := ℓin)
    ⟨by linarith, by linarith⟩ hℓin0 (fun u _ x y => ?_) (fun x u _ v _ => ?_)
  · simp only [WithVectorNorm.norm_def, WithVectorNorm.vec_sub, hNε, Pi.sub_apply]
    exact hcon x.vec y.vec u
  · simp only [WithVectorNorm.norm_def, WithVectorNorm.vec_sub, hNε, Pi.sub_apply]
    refine Real.iSup_le (fun i => ?_) (mul_nonneg hℓin0 (norm_nonneg _))
    obtain ⟨k, hk⟩ := i
    cases k with
    | zero =>
      have key := norm_echoStateMap_sub_le (hN _) (hA ⟨0, hk⟩)
        ⟨(hh ⟨0, hk⟩).1.le, (hh ⟨0, hk⟩).2⟩ (B ⟨0, hk⟩) (b ⟨0, hk⟩) (hφ ⟨0, hk⟩)
        (x.vec ⟨0, hk⟩) (x.vec ⟨0, hk⟩) u v
      simp only [sub_self, map_zero, mul_zero, zero_add] at key
      have h1 : h ⟨0, hk⟩ * ‖Bop ⟨0, hk⟩‖ ≤ ℓin :=
        le_ciSup (f := fun i : Fin L => h i * ‖Bop i‖) (Finite.bddAbove_range _) ⟨0, hk⟩
      change (ε ^ 0) * N (0 + 1) (echoStateMap _ _ _ _ _ _ u - echoStateMap _ _ _ _ _ _ v) ≤ _
      rw [pow_zero, one_mul]
      calc _ ≤ h ⟨0, hk⟩ * N (0 + 1) (B ⟨0, hk⟩ *ᵥ (u - v)) := key
        _ ≤ h ⟨0, hk⟩ * (‖Bop ⟨0, hk⟩‖ * ‖u - v‖) := by
          gcongr
          · exact (hh _).1.le
          · exact hBop ⟨0, hk⟩ (u - v)
        _ ≤ ℓin * ‖u - v‖ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    | succ k =>
      change ε ^ (k + 1) * N (k + 1 + 1) (echoStateMap _ _ _ _ _ _ (x.vec ⟨k, by omega⟩) -
        echoStateMap _ _ _ _ _ _ (x.vec ⟨k, by omega⟩)) ≤ _
      rw [sub_self, map_zero, mul_zero]
      exact mul_nonneg hℓin0 (norm_nonneg _)

/-! ### Generalized synchronization -/

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- `𝖲 g` is continuous for continuous `g`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.20. -/
@[blueprint "ctds:ex:generalized-synchronization:continuous"
  (title := "The echo map operator preserves continuity")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{ctds:ex:generalized-synchronization:operator},
    $\mathsf{S} g$ is continuous
    for every continuous $g$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.20. -/)
  (proof := /-- $\mathsf{T}$ is jointly Lipschitz on the relevant set, and $\mathsf{G}^{-1}$, $g$,
    $\omega$
    are continuous. -/)]
theorem continuous_echoMapOperator {Z : Type*} [TopologicalSpace Z] (G : Z ≃ₜ Z)
    {ω : Z → V} (hω : Continuous ω) {T : E → V → E} {ρ ℓ : ℝ}
    (hT : ∀ z x y, ‖T x (ω z) - T y (ω z)‖ ≤ ρ * ‖x - y‖)
    (hTu : ∀ x z₁ z₂, ‖T x (ω z₁) - T x (ω z₂)‖ ≤ ℓ * ‖ω z₁ - ω z₂‖) (g : C(Z, E)) :
    Continuous (echoMapOperator G ω T g) := by
  have hF : Continuous fun w => T (g w) (ω w) := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have hb : ∀ w', ‖T (g w') (ω w') - T (g w) (ω w)‖ ≤
        ρ * ‖g w' - g w‖ + ℓ * ‖ω w' - ω w‖ := fun w' =>
      (norm_sub_le_norm_sub_add_norm_sub _ (T (g w) (ω w')) _).trans
        (add_le_add (hT _ _ _) (hTu _ _ _))
    refine squeeze_zero (fun _ => norm_nonneg _) hb ?_
    have h1 : Filter.Tendsto (fun w' => ‖g w' - g w‖) (nhds w) (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 (g.continuous.tendsto w)
    have h2 : Filter.Tendsto (fun w' => ‖ω w' - ω w‖) (nhds w) (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 (hω.tendsto w)
    simpa using (h1.const_mul ρ).add (h2.const_mul ℓ)
  exact hF.comp G.symm.continuous

omit [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup V] in
/-- **Contraction**: `𝖲` is a contraction with factor `ρ` in the maximum norm.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.20 (i). -/
@[blueprint "ctds:ex:generalized-synchronization:contraction"
  (title := "The echo map operator is a contraction")
  (latexEnv := "lemma")
  (statement := /-- $\mathsf{S}$ is a contraction with factor $\rho$ with respect to
    $\|g\|_{\max} = \max_{z \in K} \|g(z)\|$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.20 (i). -/)
  (proof := /-- Pointwise contraction of $\mathsf{T}(\cdot, \omega(\mathsf{G}^{-1} z))$. -/)]
theorem norm_echoMapOperator_sub_le {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] (G : Z ≃ₜ Z)
    {ω : Z → V}
    {T : E → V → E} {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1)
    (hT : ∀ z x y, ‖T x (ω z) - T y (ω z)‖ ≤ ρ * ‖x - y‖)
    (g₁ g₂ : C(Z, E)) (z : Z) :
    ‖echoMapOperator G ω T g₁ z - echoMapOperator G ω T g₂ z‖ ≤ ρ * ‖g₁ - g₂‖ := by
  refine (hT _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hρ.1)
  simpa using (g₁ - g₂).norm_coe_le_norm (G.symm z)

omit [NormedSpace ℝ E] in
/-- **Echo map**: `𝖲` has exactly one continuous fixed point `f`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.20 (ii). -/
@[blueprint "ctds:ex:generalized-synchronization:map"
  (title := "The echo map exists and is unique")
  (latexEnv := "lemma")
  (statement := /-- $\mathsf{S}$ has exactly one fixed point $f$ among the continuous maps, the
    \emph{echo map}.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.20 (ii). -/)
  (proof := /-- Banach contraction theorem (\cref{ctds:thm:BCT:i}) on the complete space of
    continuous maps. -/)]
theorem existsUnique_echoMap {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] (G : Z ≃ₜ Z)
    {ω : Z → V}
    (hω : Continuous ω) {T : E → V → E} {ρ ℓ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1)
    (hT : ∀ z x y, ‖T x (ω z) - T y (ω z)‖ ≤ ρ * ‖x - y‖)
    (hTu : ∀ x z₁ z₂, ‖T x (ω z₁) - T x (ω z₂)‖ ≤ ℓ * ‖ω z₁ - ω z₂‖) :
    ∃! f : C(Z, E), ∀ z, f z = echoMapOperator G ω T f z := by
  let S : C(Z, E) → C(Z, E) := fun g =>
    ⟨echoMapOperator G ω T g, continuous_echoMapOperator G hω hT hTu g⟩
  have hS : ContractingWith ⟨ρ, hρ.1⟩ S := by
    refine ⟨hρ.2, LipschitzWith.of_dist_le_mul fun g₁ g₂ => ?_⟩
    refine (ContinuousMap.dist_le (mul_nonneg hρ.1 dist_nonneg)).2 fun z => ?_
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_echoMapOperator_sub_le G hρ hT g₁ g₂ z
  have hfix : ∀ f : C(Z, E), (∀ z, f z = echoMapOperator G ω T f z) ↔
      Function.IsFixedPt S f := fun f => by
    refine ⟨fun h => ContinuousMap.ext fun z => (h z).symm, fun h z => ?_⟩
    exact (congrArg (fun g : C(Z, E) => g z) h).symm
  refine ⟨ContractingWith.fixedPoint _ hS, (hfix _).2 (hS.fixedPoint_isFixedPt), ?_⟩
  exact fun f hf => hS.fixedPoint_unique ((hfix f).1 hf)

omit [NormedSpace ℝ E] in
/-- A continuous `g` satisfies `g(𝖦(z)) = 𝖳(g(z), ω(z))` for all `z` if and only if `g = f`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.20 (ii). -/
@[blueprint "ctds:ex:generalized-synchronization:map:characterization"
  (title := "Characterization of the echo map")
  (latexEnv := "lemma")
  (statement := /-- A continuous $g$ satisfies $g(\mathsf{G}(z)) = \mathsf{T}(g(z), \omega(z))$ for
    all $z \in K$ if
    and only if $g = f$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.20 (ii). -/)
  (proof := /-- The identity is the fixed-point equation evaluated at $\mathsf{G}(z)$. -/)]
theorem eq_echoMap_iff {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] (G : Z ≃ₜ Z) {ω : Z → V}
    (hω : Continuous ω) {T : E → V → E} {ρ ℓ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1)
    (hT : ∀ z x y, ‖T x (ω z) - T y (ω z)‖ ≤ ρ * ‖x - y‖)
    (hTu : ∀ x z₁ z₂, ‖T x (ω z₁) - T x (ω z₂)‖ ≤ ℓ * ‖ω z₁ - ω z₂‖) {f : C(Z, E)}
      (hf : ∀ z, f z = echoMapOperator G ω T f z) (g : C(Z, E)) :
    (∀ z, g (G z) = T (g z) (ω z)) ↔ g = f := by
  constructor
  · intro hg
    refine (existsUnique_echoMap G hω hρ hT hTu).unique (fun z => ?_) hf
    simpa [echoMapOperator] using hg (G.symm z)
  · rintro rfl z
    rw [hf (G z)]
    simp [echoMapOperator]

omit [NormedSpace ℝ E] in
/-- **Synchronization**: the echo of the input generated by `z₀` is `x_u(k) = f(z(k))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.20 (iii). -/
@[blueprint "ctds:ex:generalized-synchronization:sync"
  (title := "The echo is a function of the driving state")
  (latexEnv := "lemma")
  (statement := /-- For each $z_0 \in K$, the echo of the input sequence $u(k) =
    \omega(\mathsf{G}^k(z_0))$ is
    $x_u(k) = f(\mathsf{G}^k(z_0))$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.20 (iii). -/)
  (proof := /-- \cref{ctds:ex:generalized-synchronization:map:characterization} and compactness of
    the
    range of $f$. -/)]
theorem isEcho_echoMap {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] (G : Z ≃ₜ Z) {ω : Z → V}
    (hω : Continuous ω) {T : E → V → E} {ρ ℓ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1)
    (hT : ∀ z x y, ‖T x (ω z) - T y (ω z)‖ ≤ ρ * ‖x - y‖)
    (hTu : ∀ x z₁ z₂, ‖T x (ω z₁) - T x (ω z₂)‖ ≤ ℓ * ‖ω z₁ - ω z₂‖) {f : C(Z, E)}
      (hf : ∀ z, f z = echoMapOperator G ω T f z) (z₀ : Z) :
    IsEcho T (fun k : ℤ => ω ((G ^ k) z₀)) (fun k => f ((G ^ k) z₀)) := by
  have hrec := (eq_echoMap_iff G hω hρ hT hTu hf f).2 rfl
  refine ⟨fun k => ?_, ?_⟩
  · simp only
    rw [add_comm, _root_.zpow_one_add, Homeomorph.mul_apply, hrec]
  · exact (isCompact_range f.continuous).isBounded.subset (by rintro _ ⟨k, rfl⟩; exact ⟨_, rfl⟩)

omit [NormedSpace ℝ E] in
/-- Every solution from time `k₀` approaches `f(z(k))` geometrically.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.20 (iii). -/
@[blueprint "ctds:ex:generalized-synchronization:sync:forgetting"
  (title := "Solutions synchronize with the echo map")
  (latexEnv := "lemma")
  (statement := /-- Every solution $x$ of the reservoir with input $u(k) =
    \omega(\mathsf{G}^k(z_0))$ from a time $k_0$
    satisfies $\|x(k) - f(z(k))\| \le \rho^{k - k_0} \|x(k_0) - f(z(k_0))\|$ for $k \ge k_0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.20 (iii). -/)
  (proof := /-- \cref{ctds:ex:generalized-synchronization:sync} and
    \cref{ctds:thm:contracting-reservoirs:forgetting}. -/)]
theorem norm_sub_echoMap_le {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] (G : Z ≃ₜ Z)
    {ω : Z → V}
    (hω : Continuous ω) {T : E → V → E} {ρ ℓ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1)
    (hT : ∀ z x y, ‖T x (ω z) - T y (ω z)‖ ≤ ρ * ‖x - y‖)
    (hTu : ∀ x z₁ z₂, ‖T x (ω z₁) - T x (ω z₂)‖ ≤ ℓ * ‖ω z₁ - ω z₂‖) {f : C(Z, E)}
      (hf : ∀ z, f z = echoMapOperator G ω T f z) (z₀ : Z)
    {x : ℤ → E} {k₀ : ℤ}
    (hx : ∀ k, k₀ ≤ k → x (k + 1) = T (x k) (ω ((G ^ k) z₀))) {k : ℤ} (hk : k₀ ≤ k) :
    ‖x k - f ((G ^ k) z₀)‖ ≤ ρ ^ (k - k₀).toNat * ‖x k₀ - f ((G ^ k₀) z₀)‖ := by
  have he := (isEcho_echoMap G hω hρ hT hTu hf z₀).1
  exact norm_sub_le_pow_of_contracting hρ.1 (u := fun k => ω ((G ^ k) z₀)) (fun _ => hT _) hx
    (y := fun k => f ((G ^ k) z₀)) (fun j _ => he j) hk

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- **Lipschitz echo map**: if `𝖦⁻¹` and `ω` are Lipschitz and `ρ Lip(𝖦⁻¹) < 1`, the echo map is
Lipschitz with constant `ℓ Lip(ω) Lip(𝖦⁻¹) / (1 - ρ Lip(𝖦⁻¹))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E10.20 (iv). -/
@[blueprint "ctds:ex:generalized-synchronization:Lipschitz"
  (title := "The echo map is Lipschitz")
  (latexEnv := "lemma")
  (statement := /-- For a metric on $K$, if $\mathsf{G}^{-1}$ and $\omega$ are Lipschitz and
    $\rho \operatorname{Lip}(\mathsf{G}^{-1}) < 1$, then $f$ is Lipschitz with
    $\operatorname{Lip}(f) \le \ell \operatorname{Lip}(\omega) \operatorname{Lip}(\mathsf{G}^{-1}) /
    (1 - \rho \operatorname{Lip}(\mathsf{G}^{-1}))$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Exercise~E10.20 (iv). -/)
  (proof := /-- $\mathsf{S}$ maps Lipschitz maps with constant $L$ to Lipschitz maps with constant
    $(\rho L + \ell \operatorname{Lip}(\omega)) \operatorname{Lip}(\mathsf{G}^{-1})$; the fixed
    point
    of this affine bound. -/)]
theorem norm_echoMap_sub_le [MetricSpace Z] [CompactSpace Z] (G : Z ≃ₜ Z) {ω : Z → V}
    {T : E → V → E} {ρ ℓ LG Lω : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) (hℓ : 0 ≤ ℓ)
    (hT : ∀ z x y, ‖T x (ω z) - T y (ω z)‖ ≤ ρ * ‖x - y‖)
    (hTu : ∀ x z₁ z₂, ‖T x (ω z₁) - T x (ω z₂)‖ ≤ ℓ * ‖ω z₁ - ω z₂‖)
    (hG : ∀ z₁ z₂, dist (G.symm z₁) (G.symm z₂) ≤ LG * dist z₁ z₂)
    (hω : ∀ z₁ z₂, ‖ω z₁ - ω z₂‖ ≤ Lω * dist z₁ z₂) (hLG : 0 ≤ LG) (hLω : 0 ≤ Lω)
    (hsmall : ρ * LG < 1) {f : C(Z, E)} (hf : ∀ z, f z = echoMapOperator G ω T f z) (z₁ z₂ : Z) :
    ‖f z₁ - f z₂‖ ≤ ℓ * Lω * LG / (1 - ρ * LG) * dist z₁ z₂ := by
  set r := ρ * LG with hr
  have hr₀ : 0 ≤ r := mul_nonneg hρ.1 hLG
  set c := ℓ * Lω * LG with hc
  have hc₀ : 0 ≤ c := mul_nonneg (mul_nonneg hℓ hLω) hLG
  have hstep : ∀ z₁ z₂, ‖f z₁ - f z₂‖ ≤
      ρ * ‖f (G.symm z₁) - f (G.symm z₂)‖ + c * dist z₁ z₂ := fun z₁ z₂ => by
    rw [hf z₁, hf z₂]
    simp only [echoMapOperator]
    calc ‖T (f (G.symm z₁)) (ω (G.symm z₁)) - T (f (G.symm z₂)) (ω (G.symm z₂))‖
        ≤ ‖T (f (G.symm z₁)) (ω (G.symm z₁)) - T (f (G.symm z₂)) (ω (G.symm z₁))‖ +
          ‖T (f (G.symm z₂)) (ω (G.symm z₁)) - T (f (G.symm z₂)) (ω (G.symm z₂))‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ρ * ‖f (G.symm z₁) - f (G.symm z₂)‖ + ℓ * (Lω * (LG * dist z₁ z₂)) := by
          gcongr
          · exact hT _ _ _
          · refine (hTu _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hℓ)
            exact (hω _ _).trans (mul_le_mul_of_nonneg_left (hG _ _) hLω)
      _ = _ := by rw [hc]; ring
  have hbd : ∀ z₁ z₂, ‖f z₁ - f z₂‖ ≤ 2 * ‖f‖ := fun z₁ z₂ =>
    (norm_sub_le _ _).trans (by linarith [f.norm_coe_le_norm z₁, f.norm_coe_le_norm z₂])
  have hn : ∀ n : ℕ, ∀ z₁ z₂, ‖f z₁ - f z₂‖ ≤
      ρ ^ n * (2 * ‖f‖) + c * (∑ j ∈ Finset.range n, r ^ j) * dist z₁ z₂ := by
    intro n
    induction n with
    | zero => simpa using hbd
    | succ n ih =>
      intro z₁ z₂
      have h1 := ih (G.symm z₁) (G.symm z₂)
      have h2 := hG z₁ z₂
      have hS : 0 ≤ ∑ j ∈ Finset.range n, r ^ j :=
        Finset.sum_nonneg fun j _ => pow_nonneg hr₀ j
      calc ‖f z₁ - f z₂‖ ≤ ρ * ‖f (G.symm z₁) - f (G.symm z₂)‖ + c * dist z₁ z₂ := hstep _ _
        _ ≤ ρ * (ρ ^ n * (2 * ‖f‖) + c * (∑ j ∈ Finset.range n, r ^ j) * (LG * dist z₁ z₂)) +
            c * dist z₁ z₂ := by
          gcongr
          · exact hρ.1
          · exact h1.trans (by gcongr)
        _ = ρ ^ (n + 1) * (2 * ‖f‖) +
            c * (r * ∑ j ∈ Finset.range n, r ^ j + 1) * dist z₁ z₂ := by rw [hr]; ring
        _ = _ := by rw [geom_sum_succ]
  have hsum : ∀ n : ℕ, ∑ j ∈ Finset.range n, r ^ j ≤ (1 - r)⁻¹ := fun n => by
    rw [← tsum_geometric_of_lt_one hr₀ hsmall]
    exact (summable_geometric_of_lt_one hr₀ hsmall).sum_le_tsum _
      fun j _ => pow_nonneg hr₀ j
  have hlim : Filter.Tendsto (fun n : ℕ => ρ ^ n * (2 * ‖f‖) + c * (1 - r)⁻¹ * dist z₁ z₂)
      Filter.atTop (nhds (c * (1 - r)⁻¹ * dist z₁ z₂)) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1 hρ.2).mul_const
      (2 * ‖f‖)).add_const (c * (1 - r)⁻¹ * dist z₁ z₂)
  have key : ‖f z₁ - f z₂‖ ≤ c * (1 - r)⁻¹ * dist z₁ z₂ :=
    ge_of_tendsto' hlim fun n => (hn n z₁ z₂).trans (by gcongr; exact hsum n)
  calc ‖f z₁ - f z₂‖ ≤ c * (1 - r)⁻¹ * dist z₁ z₂ := key
    _ = _ := by rw [hc, hr, div_eq_mul_inv]

end Neural
