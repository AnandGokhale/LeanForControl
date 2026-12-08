module

public import LeanForControl.Contraction.Systems.Defs
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Dynamics.FixedPoints.Basic
public import Architect
import Mathlib.Analysis.ODE.DiscreteGronwall

/-!
# Robustness of contracting systems to unmodeled dynamics

A perturbation that is small in a Lipschitz sense keeps a strongly contracting system strongly
contracting, and moves its trajectories, equilibria and periodic solutions by an amount
proportional to its size.

## Discrete time

For a nominal system `x⁺ = T_k(x)` with `Lip(T_k) ≤ ρ` and a perturbed system
`x⁺ = T_k(x) + G_k(x)`, written as two systems `s`, `s'` with
`F'(k, x, u(k)) = F(k, x, u(k)) + G(k, x)`:

* `DiscreteSystem.IsContractingOn.of_perturbation` — `Lip(G_k) ≤ ℓ_G` gives factor `ρ + ℓ_G`;
* `DiscreteSystem.IsTrajectory.norm_sub_le_of_perturbation` — nominal versus perturbed
  trajectories, when `‖G_k(x(k))‖ ≤ ε₀ + ε₁ ‖x(k) - x̂(k)‖`;
* `LipschitzWith.norm_sub_le_of_isFixedPt_add` — the shift of the fixed point under a
  time-invariant perturbation;
* `DiscreteSystem.IsTrajectory.norm_sub_le_of_periodic_perturbation` — the distance of the
  periodic solution under a periodic perturbation from the nominal fixed point.
-/

@[expose] public section

open Set Function

open scoped NNReal

/-! ## Discrete time -/

namespace DiscreteSystem

variable {E U Y : Type*} [NormedAddCommGroup E] {s s' : DiscreteSystem E U Y} {u : ℕ → U}
  {G : ℕ → E → E} {ρ ℓG : ℝ≥0}

/-- **Contractivity under perturbations**: if the nominal system is contracting with factor `ρ`
and the perturbed system adds to it maps `G_k` with `Lip(G_k) ≤ ℓ_G`, the perturbed system is
contracting with factor `ρ + ℓ_G`; strongly contracting when `ρ + ℓ_G < 1`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.23 (i). -/
@[blueprint "ctds:thm:discrete-robustness:i"
  (title := "Contractivity under perturbations, discrete time")
  (statement := /-- Consider the nominal system $x(k+1) = T_k(x(k))$ and the perturbed system
    $x(k+1) = T_k(x(k)) + G_k(x(k))$, where the $T_k$ are the next-state maps of the nominal
    system (\cref{def:discreteSystem-vectorField}) and the $G_k$ map the state space into
    itself.  If $\operatorname{Lip}(T_k) \le \rho$ and $\operatorname{Lip}(G_k) \le \ell_G$ for
    all $k \in \mathbb{N}$, then the perturbed sequence $H_k = T_k + G_k$ satisfies
    \[ \|H_k(x) - H_k(y)\| \le (\rho + \ell_G)\, \|x - y\|, \qquad k \in \mathbb{N}: \]
    the perturbed system is contracting with factor $\rho + \ell_G$
    (\cref{ctds:def:discrete-contractivity}), strongly contracting when $\rho + \ell_G < 1$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.23 (i). -/)
  (proof := /-- Subadditivity of the Lipschitz constant (\cref{ctds:eq:Lip:subadditivity}):
    $\operatorname{Lip}(H_k) \le \operatorname{Lip}(T_k) + \operatorname{Lip}(G_k)
    \le \rho + \ell_G$. -/)]
theorem IsContractingOn.of_perturbation
    (hs' : ∀ k x, s'.vectorField u k x = s.vectorField u k x + G k x)
    (hs : s.IsContractingOn u univ ρ)
    (hG : ∀ k, LipschitzWith ℓG (G k)) :
    s'.IsContractingOn u univ (ρ + ℓG) := by
  intro k
  rw [show s'.vectorField u k = s.vectorField u k + G k from funext (hs' k), ENNReal.coe_add]
  exact (lipschitzConstant_add_le _ _).trans
    (add_le_add (hs k) (lipschitzConstant_le_iff.2 (hG k).lipschitzOnWith))

/-- **Nominal versus perturbed trajectories**: if a perturbed trajectory `x` and a nominal one
`x̂` satisfy `‖G_k(x(k))‖ ≤ ε₀ + ε₁ ‖x(k) - x̂(k)‖` with `ρ + ε₁ < 1`, then
`‖x(k) - x̂(k)‖ ≤ (ρ + ε₁)^k ‖x(0) - x̂(0)‖ + ε₀ / (1 - ρ - ε₁) (1 - (ρ + ε₁)^k)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.23 (ii). -/
@[blueprint "ctds:thm:discrete-robustness:ii"
  (title := "Nominal versus perturbed trajectories, discrete time")
  (statement := /-- In the setting of \cref{ctds:thm:discrete-robustness:i}, with
    $\operatorname{Lip}(T_k) \le \rho$ for all $k$, let $\hat{x}$ be a trajectory of the nominal
    system and $x$ one of the perturbed system (\cref{def:discreteSystem-isTrajectory}) such that
    \[ \|G_k(x(k))\| \le \varepsilon_0 + \varepsilon_1 \|x(k) - \hat{x}(k)\|,
      \qquad k \in \mathbb{N}, \]
    with $\varepsilon_0, \varepsilon_1 \ge 0$ and $\rho + \varepsilon_1 < 1$.  Then, for all
    $k \in \mathbb{N}$,
    \[ \|x(k) - \hat{x}(k)\| \le (\rho + \varepsilon_1)^k \|x(0) - \hat{x}(0)\|
      + \frac{\varepsilon_0}{1 - \rho - \varepsilon_1}\bigl(1 - (\rho + \varepsilon_1)^k\bigr). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.23 (ii). -/)
  (proof := /-- With $e(k) = x(k) - \hat{x}(k)$, the triangle inequality, the Lipschitz bound on
    $T_k$ and the bound on $G_k$ give
    $\|e(k+1)\| \le \|T_k(x(k)) - T_k(\hat{x}(k))\| + \|G_k(x(k))\|
    \le (\rho + \varepsilon_1)\|e(k)\| + \varepsilon_0$.  By induction (the discrete Gr\"onwall
    inequality at the constant rate $\rho + \varepsilon_1$),
    $\|e(k)\| \le (\rho + \varepsilon_1)^k \|e(0)\| + \varepsilon_0 \sum_{s=0}^{k-1}
    (\rho + \varepsilon_1)^s$; sum the geometric series. -/)]
theorem IsTrajectory.norm_sub_le_of_perturbation {x xhat : ℕ → E} {ε₀ ε₁ : ℝ}
    (hs' : ∀ k x, s'.vectorField u k x = s.vectorField u k x + G k x)
    (hs : s.IsContractingOn u univ ρ)
    (hx : s'.IsTrajectory u x)
    (hxhat : s.IsTrajectory u xhat)
    (hε₀ : 0 ≤ ε₀)
    (hε₁ : 0 ≤ ε₁)
    (hρε : ρ + ε₁ < 1)
    (hG : ∀ k, ‖G k (x k)‖ ≤ ε₀ + ε₁ * ‖x k - xhat k‖)
    (k : ℕ) :
    ‖x k - xhat k‖ ≤
      (ρ + ε₁) ^ k * ‖x 0 - xhat 0‖ + ε₀ / (1 - ρ - ε₁) * (1 - (ρ + ε₁) ^ k) := by
  -- the one-step bound `‖e(n+1)‖ ≤ (ρ + ε₁) ‖e(n)‖ + ε₀`
  have hstep : ∀ n, ‖x (n + 1) - xhat (n + 1)‖ ≤ (ρ + ε₁) * ‖x n - xhat n‖ + ε₀ := fun n => by
    rw [hx n, hxhat n, hs' n]
    calc ‖s.vectorField u n (x n) + G n (x n) - s.vectorField u n (xhat n)‖
        ≤ ‖s.vectorField u n (x n) - s.vectorField u n (xhat n)‖ + ‖G n (x n)‖ := by
          rw [add_sub_right_comm]
          exact norm_add_le _ _
      _ ≤ ρ * ‖x n - xhat n‖ + (ε₀ + ε₁ * ‖x n - xhat n‖) :=
          add_le_add ((lipschitzOnWith_univ.1 (lipschitzConstant_le_iff.1 (hs n))).norm_sub_le _ _)
            (hG n)
      _ = (ρ + ε₁) * ‖x n - xhat n‖ + ε₀ := by ring
  -- iterate (Mathlib's discrete Grönwall at the constant rate `ρ + ε₁`) and sum the series
  have h := discrete_gronwall_prod_general (u := fun k => ‖x k - xhat k‖) (c := fun _ => ρ + ε₁)
    (b := fun _ => ε₀) (n₀ := 0) (fun n _ => hstep n) (fun _ _ => by positivity) (Nat.zero_le k)
  simp only [Finset.prod_const, Nat.card_Ico, ← Finset.range_eq_Ico, Finset.card_range,
    ← Finset.mul_sum] at h
  refine h.trans_eq ?_
  rw [Finset.sum_congr rfl fun j hj => show (ρ + ε₁ : ℝ) ^ (k - (j + 1)) = (ρ + ε₁) ^ (k - 1 - j)
      by rw [show k - (j + 1) = k - 1 - j by omega],
    Finset.sum_range_reflect (fun j => ((ρ : ℝ) + ε₁) ^ j) k, geom_sum_eq hρε.ne k]
  have h1 : (1 : ℝ) - ρ - ε₁ ≠ 0 := by linarith
  have h2 : (ρ : ℝ) + ε₁ - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- **Periodic solution under periodic perturbations**: let `T` be `ρ`-Lipschitz with fixed
point `x⋆`, the maps `G_k` be `ℓ_G`-Lipschitz and `N`-periodic in `k`, `ρ + ℓ_G < 1`, and `x̄` an
`N`-periodic trajectory of `x⁺ = T(x) + G_k(x)`.  If `‖G_k(x⋆)‖ ≤ β₁` and `‖G_k(x̄(k))‖ ≤ β₂`
for `k < N`, then `‖x̄(k) - x⋆‖ ≤ min (β₁ / (1 - ρ - ℓ_G)) (β₂ / (1 - ρ))` for every `k`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.23 (iv). -/
@[blueprint "ctds:thm:discrete-robustness:iv"
  (title := "Periodic solution under periodic perturbations, discrete time")
  (statement := /-- Let the nominal map $T$ be time invariant with
    $\operatorname{Lip}(T) \le \rho$ and fixed point $x^\star_T$, and let the perturbations
    $G_k$ satisfy $\operatorname{Lip}(G_k) \le \ell_G$, with $\rho + \ell_G < 1$, and be
    $N$-periodic: $G_{k+N} = G_k$ for all $k$, for some $N \ge 1$.  Let $\bar{x}$ be an
    $N$-periodic trajectory (\cref{def:discreteSystem-isTrajectory}) of the perturbed system
    $x(k+1) = T(x(k)) + G_k(x(k))$; on a complete space it exists, is unique and is globally
    exponentially stable
    (\cref{ctds:thm:discrete-periodic-orbits}, \cref{ctds:thm:discrete-periodic-orbits:bound},
    with \cref{ctds:thm:discrete-robustness:i}).  If $\|G_k(x^\star_T)\| \le \beta_1$ and
    $\|G_k(\bar{x}(k))\| \le \beta_2$ for $k \in \{0, \dots, N - 1\}$, then
    \[ \sup_{k \in \mathbb{N}} \|\bar{x}(k) - x^\star_T\| \le
      \min\Bigl\{ \frac{\beta_1}{1 - \rho - \ell_G}, \frac{\beta_2}{1 - \rho} \Bigr\}; \]
    with $\beta_1 = \max_{k < N} \|G_k(x^\star_T)\|$ and
    $\beta_2 = \max_{k < N} \|G_k(\bar{x}(k))\|$ this is the bound with the two maxima.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.23 (iv). -/)
  (proof := /-- Both terms come from \cref{ctds:thm:discrete-robustness:ii} with
    $\varepsilon_1 = 0$; the error is $N$-periodic, and periodicity extends the bounds $\beta_1$,
    $\beta_2$ to every $k$.  Evaluating the bound at $j + mN$ and letting $m \to +\infty$ gives
    $\|e(j)\| \le \varepsilon_0/(1 - q)$, with $q$ the factor of the nominal maps.  First term:
    the nominal maps $T + G_k$ (factor $\rho + \ell_G$ by \cref{ctds:thm:discrete-robustness:i})
    with nominal trajectory $\bar{x}$, perturbations $-G_k$, perturbed trajectory
    $x \equiv x^\star_T$, and $\varepsilon_0 = \beta_1$.  Second term: the nominal map $T$
    (factor $\rho$) with nominal trajectory $x^\star_T$, perturbations $G_k$, perturbed trajectory
    $\bar{x}$, and $\varepsilon_0 = \beta_2$. -/)]
theorem IsTrajectory.norm_sub_le_of_periodic_perturbation {T : E → E} {N : ℕ} {xstar : E}
    {xbar : ℕ → E} {β₁ β₂ : ℝ}
    (hs' : ∀ k x, s'.vectorField u k x = T x + G k x)
    (hT : LipschitzWith ρ T)
    (hG : ∀ k, LipschitzWith ℓG (G k))
    (hρG : ρ + ℓG < 1)
    (hN : 0 < N)
    (hG_per : Periodic G N)
    (hxstar : IsFixedPt T xstar)
    (hxbar : s'.IsTrajectory u xbar)
    (hxbar_per : Periodic xbar N)
    (hβ₁ : ∀ k < N, ‖G k xstar‖ ≤ β₁)
    (hβ₂ : ∀ k < N, ‖G k (xbar k)‖ ≤ β₂)
    (k : ℕ) :
    ‖xbar k - xstar‖ ≤ min (β₁ / (1 - ρ - ℓG)) (β₂ / (1 - ρ)) := by
  have hρ1 : (ρ : ℝ) + ℓG < 1 := by exact_mod_cast hρG
  have hG_mod : ∀ k z, G k z = G (k % N) z := fun k z => congrFun (hG_per.map_mod_nat k).symm z
  -- the nominal map `T` as a system, with the constant trajectory `x⋆`
  let s₀ : DiscreteSystem E U Y := ⟨fun _ z _ => T z, s'.h⟩
  have hs₀ : s₀.IsContractingOn u univ ρ := fun _ => lipschitzConstant_le_iff.2 hT.lipschitzOnWith
  have hxstar₀ : s₀.IsTrajectory u fun _ => xstar := fun _ => hxstar.symm
  -- a bound `q^n ‖x̄(0) - x⋆‖ + c (1 - q^n)` with `q ∈ [0, 1)` on the periodic error, evaluated
  -- along `k + m N` with `m → ∞`, gives `‖x̄(k) - x⋆‖ ≤ c`
  have hlim : ∀ {q c : ℝ}, 0 ≤ q → q < 1 →
      (∀ n, ‖xbar n - xstar‖ ≤ q ^ n * ‖xbar 0 - xstar‖ + c * (1 - q ^ n)) →
      ‖xbar k - xstar‖ ≤ c := by
    intro q c hq₀ hq hbound
    have h0 : Filter.Tendsto (fun m : ℕ => q ^ (k + m * N)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq).comp
        (Filter.tendsto_atTop_mono (fun m => le_add_left (Nat.le_mul_of_pos_right m hN))
          Filter.tendsto_id)
    have h1 := (h0.mul_const ‖xbar 0 - xstar‖).add ((h0.const_sub 1).const_mul c)
    simp only [zero_mul, sub_zero, mul_one, zero_add] at h1
    refine ge_of_tendsto' h1 fun m => ?_
    rw [← show xbar (k + m * N) = xbar k by simpa using (hxbar_per.nat_mul m) k]
    exact hbound _
  refine le_min ?_ ?_
  · -- nominal maps `T + G_k`, trajectory `x̄`; perturbations `-G_k`, perturbed trajectory `x⋆`
    have hs₀' : ∀ k z, s₀.vectorField u k z = s'.vectorField u k z + -G k z := fun k z => by
      rw [hs', add_neg_cancel_right]
      rfl
    have hbound := IsTrajectory.norm_sub_le_of_perturbation (ε₁ := 0) hs₀'
      (IsContractingOn.of_perturbation (fun k z => hs' k z) hs₀ hG) hxstar₀ hxbar
      ((norm_nonneg _).trans (hβ₁ 0 hN)) le_rfl (by push_cast; linarith)
      (fun k => by simpa [hG_mod k] using hβ₁ _ (Nat.mod_lt k hN))
    refine hlim (by positivity) hρ1 fun n => ?_
    have h := hbound n
    simp only [NNReal.coe_add, add_zero, sub_zero, ← sub_sub, norm_sub_rev xstar] at h
    exact h
  · -- nominal map `T`, trajectory `x⋆`; perturbations `G_k`, perturbed trajectory `x̄`
    have hbound := IsTrajectory.norm_sub_le_of_perturbation (ε₁ := 0) (fun k z => hs' k z) hs₀
      hxbar hxstar₀ ((norm_nonneg _).trans (hβ₂ 0 hN)) le_rfl
      (by linarith [NNReal.coe_nonneg ℓG])
      (fun k => by
        simpa [hG_mod k, (hxbar_per.map_mod_nat k).symm] using hβ₂ _ (Nat.mod_lt k hN))
    refine hlim ρ.coe_nonneg (by linarith [NNReal.coe_nonneg ℓG]) fun n => ?_
    have h := hbound n
    simp only [add_zero, sub_zero] at h
    exact h

end DiscreteSystem

namespace LipschitzWith

variable {E : Type*} [NormedAddCommGroup E] {ρ ℓG : ℝ≥0}

/-- **Fixed point under time-invariant perturbations**: if `T` is `ρ`-Lipschitz with fixed point
`x⋆_T`, `G` is `ℓ_G`-Lipschitz, `ρ + ℓ_G < 1`, and `x⋆_{T+G}` is a fixed point of `T + G`, then
`‖x⋆_{T+G} - x⋆_T‖ ≤ min (‖G(x⋆_T)‖ / (1 - ρ - ℓ_G)) (‖G(x⋆_{T+G})‖ / (1 - ρ))`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 5.23 (iii). -/
@[blueprint "ctds:thm:discrete-robustness:iii"
  (title := "Fixed point under time-invariant perturbations, discrete time")
  (statement := /-- Let $\operatorname{Lip}(T) \le \rho$ and $\operatorname{Lip}(G) \le \ell_G$
    with $\rho + \ell_G < 1$, let $x^\star_T$ be a fixed point of $T$ and $x^\star_{T+G}$ a fixed
    point of $T + G$; on a complete space both exist, are unique and are globally exponentially
    stable (\cref{ctds:thm:BCT:i}, \cref{ctds:thm:discrete-main-contractivity:ii},
    \cref{ctds:thm:discrete-robustness:i}).  Then
    \[ \|x^\star_{T+G} - x^\star_T\| \le
      \min\Bigl\{ \frac{\|G(x^\star_T)\|}{1 - \rho - \ell_G},
        \frac{\|G(x^\star_{T+G})\|}{1 - \rho} \Bigr\}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~5.23 (iii). -/)
  (proof := /-- First term: $x^\star_T = (T + G)(x^\star_T) - G(x^\star_T)$, so
    $\|x^\star_T - x^\star_{T+G}\| \le (\rho + \ell_G)\|x^\star_T - x^\star_{T+G}\|
    + \|G(x^\star_T)\|$.  Second term: $x^\star_{T+G} = T(x^\star_{T+G}) + G(x^\star_{T+G})$, so
    $\|x^\star_{T+G} - x^\star_T\| \le \rho \|x^\star_{T+G} - x^\star_T\|
    + \|G(x^\star_{T+G})\|$.  Rearrange each.  This is
    \cref{ctds:thm:discrete-robustness:ii} with $\varepsilon_1 = 0$ for constant trajectories. -/)]
theorem norm_sub_le_of_isFixedPt_add {T G : E → E} {xstarT xstarTG : E}
    (hT : LipschitzWith ρ T)
    (hG : LipschitzWith ℓG G)
    (hρG : ρ + ℓG < 1)
    (hxT : IsFixedPt T xstarT)
    (hxTG : IsFixedPt (T + G) xstarTG) :
    ‖xstarTG - xstarT‖ ≤ min (‖G xstarT‖ / (1 - ρ - ℓG)) (‖G xstarTG‖ / (1 - ρ)) := by
  have hρ1 : (ρ : ℝ) + ℓG < 1 := by exact_mod_cast hρG
  have hxT' : T xstarT = xstarT := hxT
  have hxTG' : T xstarTG + G xstarTG = xstarTG := hxTG
  refine le_min ((le_div_iff₀ (by linarith)).2 ?_)
    ((le_div_iff₀ (by linarith [NNReal.coe_nonneg ℓG])).2 ?_)
  · -- `x⋆_T = (T + G)(x⋆_T) - G(x⋆_T)`
    have hL := (hT.add hG).norm_sub_le xstarTG xstarT
    simp only [NNReal.coe_add] at hL
    have h : ‖xstarTG - xstarT‖ ≤
        ‖T xstarTG + G xstarTG - (T xstarT + G xstarT)‖ + ‖G xstarT‖ := by
      calc ‖xstarTG - xstarT‖
          = ‖T xstarTG + G xstarTG - (T xstarT + G xstarT) + G xstarT‖ := by
            rw [hxTG', hxT', sub_add_eq_sub_sub, sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    nlinarith
  · -- `x⋆_{T+G} = T(x⋆_{T+G}) + G(x⋆_{T+G})`
    have h : ‖xstarTG - xstarT‖ ≤ ‖T xstarTG - T xstarT‖ + ‖G xstarTG‖ := by
      calc ‖xstarTG - xstarT‖ = ‖T xstarTG - T xstarT + G xstarTG‖ := by
            rw [sub_add_eq_add_sub, hxTG', hxT']
        _ ≤ _ := norm_add_le _ _
    nlinarith [hT.norm_sub_le xstarTG xstarT]

end LipschitzWith
